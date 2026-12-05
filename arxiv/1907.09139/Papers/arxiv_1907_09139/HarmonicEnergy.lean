module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrihari Sridharan, Sharvari Neetin
   Tikekar, "A Laplacian on the Full Shift Space", arXiv:1907.09139v5 (updated 2021-05-25),
   https://arxiv.org/abs/1907.09139. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09139.DifferenceOperator
public import PaperLib.Analysis.DirichletForm.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Harmonic Extensions, Energy, and Effective Resistance

This module formalizes Sections 4 and 5 of Sridharan and Tikekar, *A Laplacian on the Full Shift
Space* (`arXiv:1907.09139v5`, updated 2021-05-25):

1. **Harmonic extensions (`harmExtStep`, `harmExtLevel`, `harmExtInf`) (Section 4)**:
   explicit one-step discrete harmonic extension of `u` from `VSet N m` to `VSet N (m + 1)`
   satisfying `diffOp N (m + 1) ũ p = 0` on `VNew N (m + 1)`, uniqueness of harmonic extensions
   (`eq_harmExtStep_of_diffOp_eq_zero`), maximum principle (`maximum_principle_harmExtLevel`),
   and continuous global extension `harmExtInf` on `ShiftSpace N`.
2. **Bilinear and quadratic discrete energies `energyForm`, `energy`, `dirichletEnergy`
   (Sections 4 and 5)**: `E_m(u, v) = -∑ p ∈ VSet N m, u p * diffOp N m v p`, symmetry,
   nonnegativity, monotonicity `E_m(u) ≤ E_{m+1}(u)`, Markov contraction (`energy_unitCutoff_le`
   via `Analysis.unitCutoff`), harmonic energy minimality (`energy_harmExtStep_eq`,
   `energy_harmExtStep_le`), limiting energy `dirichletEnergy N u = sup_m E_m(u)`, and
   `domEnergy N`.
3. **Effective resistance `effResMetric` (Section 5)**: variational resistance
   `effResMetric N x y = (inf { dirichletEnergy N u | u ∈ domEnergy N, u x = 0, u y = 1 })⁻¹`,
   symmetry, exact value `(4 * m + 2) / N` between alternating level-`m` vertices `altZero` and
   `altOne`, and unboundedness of `VStar N` under `effResMetric N` for all `2 ≤ N`.

## Main declarations

- `Papers.arxiv_1907_09139.harmExtStep`, `harmExtLevel`, `harmExtInf`.
- `Papers.arxiv_1907_09139.diffOp_harmExtStep_of_mem_VNew`,
  `Papers.arxiv_1907_09139.diffOp_harmExtStep_of_mem`,
  `Papers.arxiv_1907_09139.eq_harmExtStep_of_diffOp_eq_zero`,
  `Papers.arxiv_1907_09139.maximum_principle_harmExtLevel`.
- `Papers.arxiv_1907_09139.energyForm`, `energy`, `dirichletEnergy`, `domEnergy`.
- `Papers.arxiv_1907_09139.energy_harmExtStep_eq`, `energy_le_energy_succ`,
  `energy_harmExtStep_le`, `energy_unitCutoff_le`.
- `Papers.arxiv_1907_09139.effRes`, `effResMetric`, `effResMetric_self`,
  `Papers.arxiv_1907_09139.effResMetric_symm`, `effResMetric_altZero_altOne`,
  `Papers.arxiv_1907_09139.exists_effResMetric_gt_VStar`.

## Source correspondence

- Compiled source: `main.tex` (`arXiv:1907.09139v5`, Sections 4 and 5: Proposition 4.1,
  Corollary 4.2, Theorem 4.3, Theorem 4.4, Definitions 5.1–5.2).

## Formalization notes

- Section 5 (`effResMetric_altZero_altOne`, `exists_effResMetric_gt_VStar`): for alternating
  points `a, b ∈ V_m \ V_{m-1}`, the exact variational effective resistance is `(4 * m + 2) / N`,
  so the claimed intermediate bound `R(a, b) > m + 1` fails for `N ≥ 4` (`m ≥ 1`) and `N = 3,
  m = 1`, and the `δ_1^2 + δ_2^2` upper bound in the proof is negative at `m = 1` (see
  `README.md`, `## Formalization Notes`); unboundedness of `V_*` still holds for all `N ≥ 2`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped ENNReal

namespace Papers.arxiv_1907_09139

/-! ### Harmonic Extensions, Discrete Dirichlet Problem, and Maximum Principle -/

section HarmonicExtension

/-- One-step harmonic extension of `u : ShiftSpace N → ℝ` from `VSet N m` to `VSet N (m + 1)`.
On `p ∈ VSet N m`, it preserves `u p`; on `p ∉ VSet N m`, it assigns `u (mParent (m + 1) p)`. -/
noncomputable def harmExtStep (N m : ℕ) (u : ShiftSpace N → ℝ) (p : ShiftSpace N) : ℝ := by
  classical exact if p ∈ VSet N m then u p else u (mParent (m + 1) p)

/-- Definitional expansion of `harmExtStep`. -/
theorem harmExtStep_def (N m : ℕ) (u : ShiftSpace N → ℝ) (p : ShiftSpace N) :
    harmExtStep N m u p = by
      classical exact if p ∈ VSet N m then u p else u (mParent (m + 1) p) :=
  rfl

/-- On `p ∈ VSet N m`, `harmExtStep N m u p = u p`. -/
theorem harmExtStep_of_mem {N m : ℕ} (u : ShiftSpace N → ℝ) {p : ShiftSpace N} (hp : p ∈ VSet N m) :
    harmExtStep N m u p = u p := by classical rw [harmExtStep_def, ite_eq_left hp]

/-- On `p ∉ VSet N m`, `harmExtStep N m u p = u (mParent (m + 1) p)`. -/
theorem harmExtStep_of_notMem {N m : ℕ} (u : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∉ VSet N m) : harmExtStep N m u p = u (mParent (m + 1) p) := by
  classical rw [harmExtStep_def, ite_eq_right hp]

/-- For `q ∈ delNbhd N (m + 1) p` with `p ∈ VSet N m`, `mParent (m + 1) q = p`. -/
theorem mParent_eq_of_mem_delNbhd_succ {N m : ℕ} {p q : ShiftSpace N}
    (hp : p ∈ VSet N m) (hq : q ∈ delNbhd N (m + 1) p) : mParent (m + 1) q = p := by
  refine eq_of_mem_VSet_of_eq_prefix (mParent_mem_VSet (Nat.succ_pos m) q) hp fun i hi ↦ ?_
  have him : i < m + 1 := Nat.lt_succ_of_le hi
  rw [mParent_apply_of_lt (m + 1) q him]
  exact ((mem_delNbhd_iff.mp hq).2.2 i him).symm

/-- For `p, q ∈ VNew N (m + 1)` with `q ∈ newDelNbhd N (m + 1) p`, `mParent (m + 1) q =
mParent (m + 1) p`. -/
theorem mParent_eq_of_mem_newDelNbhd {N m : ℕ} {p q : ShiftSpace N}
    (hq : q ∈ newDelNbhd N (m + 1) p) : mParent (m + 1) q = mParent (m + 1) p := by
  refine eq_of_mem_VSet_of_eq_prefix (mParent_mem_VSet (Nat.succ_pos m) q)
    (mParent_mem_VSet (Nat.succ_pos m) p) fun i hi ↦ ?_
  have him : i < m + 1 := Nat.lt_succ_of_le hi
  rw [mParent_apply_of_lt (m + 1) q him, mParent_apply_of_lt (m + 1) p him]
  exact ((mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hq).1).2.2 i him).symm

/-- For `ũ = harmExtStep N m u`, `diffOp N (m + 1) ũ p = 0` for all `p ∈ VNew N (m + 1)`
and `diffOp N (m + 1) ũ p = diffOp N m u p` for all `p ∈ VSet N m`. -/
theorem diffOp_harmExtStep_of_mem_VNew {N m : ℕ} (u : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VNew N (m + 1)) :
    diffOp N (m + 1) (harmExtStep N m u) p = 0 := by
  rw [diffOp_of_mem_VNew_succ _ hp]
  have hp_sdiff := mem_VNew_succ_iff.mp hp
  have hsum : ∑ q ∈ delNbhd N (m + 1) p, harmExtStep N m u q =
      ∑ _q ∈ delNbhd N (m + 1) p, u (mParent (m + 1) p) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    by_cases hqm : q ∈ VSet N m
    · have hpar : q = mParent (m + 1) p := by
        refine eq_of_mem_VSet_of_eq_prefix hqm (mParent_mem_VSet (Nat.succ_pos m) p) fun i hi ↦ ?_
        have him : i < m + 1 := Nat.lt_succ_of_le hi
        rw [mParent_apply_of_lt (m + 1) p him]
        exact ((mem_delNbhd_iff.mp hq).2.2 i him).symm
      rw [harmExtStep_of_mem u hqm, hpar]
    · rw [harmExtStep_of_notMem u hqm,
        mParent_eq_of_mem_newDelNbhd (mem_newDelNbhd_iff.mpr ⟨hq, hqm⟩)]
  rw [harmExtStep_of_notMem u hp_sdiff.2, hsum, Finset.sum_const, nsmul_eq_mul,
    card_delNbhd hp_sdiff.1]
  ring

/-- On `p ∈ VSet N m`, `diffOp N (m + 1) (harmExtStep N m u) p = diffOp N m u p` (the discrete
harmonic extension preserves the difference operator on `VSet N m`). -/
theorem diffOp_harmExtStep_of_mem {N m : ℕ} (u : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VSet N m) :
    diffOp N (m + 1) (harmExtStep N m u) p = diffOp N m u p := by
  rw [diffOp_succ_of_mem _ hp]
  have hprev : diffOp N m (harmExtStep N m u) p = diffOp N m u p := by
    rw [diffOp_eq_sum_sub _ hp, diffOp_eq_sum_sub _ hp]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    rw [harmExtStep_of_mem u (mem_VSet_of_mem_delNbhd (Finset.mem_Icc.mp hi).2 hq),
      harmExtStep_of_mem u hp]
  have hnew : -((N - 1 : ℕ) : ℝ) * harmExtStep N m u p +
      ∑ q ∈ delNbhd N (m + 1) p, harmExtStep N m u q = 0 := by
    have hsum : ∑ q ∈ delNbhd N (m + 1) p, harmExtStep N m u q =
        ∑ _q ∈ delNbhd N (m + 1) p, u p :=
      Finset.sum_congr rfl fun q hq ↦ by
        rw [harmExtStep_of_notMem u (mem_VNew_succ_iff.mp (delNbhd_succ_subset_VNew hp hq)).2,
          mParent_eq_of_mem_delNbhd_succ hp hq]
    rw [harmExtStep_of_mem u hp, hsum, Finset.sum_const, nsmul_eq_mul,
      card_delNbhd (VSet_subset_succ N m hp)]
    ring
  rw [hprev, hnew, add_zero]

/-- Uniqueness of the one-step harmonic extension: if `2 ≤ N`, `v` agrees with `u` on `VSet N m`,
and `diffOp N (m + 1) v p = 0` for all `p ∈ VNew N (m + 1)`, then
`v p = harmExtStep N m u p` for all `p ∈ VSet N (m + 1)`. -/
theorem eq_harmExtStep_of_diffOp_eq_zero {N : ℕ} (hN : 2 ≤ N) (m : ℕ)
    {u v : ShiftSpace N → ℝ}
    (hagree : ∀ p ∈ VSet N m, v p = u p)
    (hharm : ∀ p ∈ VNew N (m + 1), diffOp N (m + 1) v p = 0) :
    ∀ p ∈ VSet N (m + 1), v p = harmExtStep N m u p := by
  classical
  let w : ShiftSpace N → ℝ := fun p ↦ v p - harmExtStep N m u p
  have hw0 : ∀ p ∈ VSet N m, w p = 0 := fun p hp ↦ by
    simp [w, hagree p hp, harmExtStep_of_mem u hp]
  have hw_harm : ∀ p ∈ VNew N (m + 1), diffOp N (m + 1) w p = 0 := fun p hp ↦ by
    have h1 := hharm p hp
    have h2 := diffOp_harmExtStep_of_mem_VNew u hp
    rw [diffOp_of_mem_VNew_succ _ hp] at h1 h2 ⊢
    dsimp [w]; simp_rw [Finset.sum_sub_distrib]; linarith
  have hw_X : ∀ p ∈ VNew N (m + 1),
      ∑ q ∈ VNew N (m + 1), XMat N (m + 1) p q * w q = 0 := by
    intro p hp
    have hdiff := hw_harm p hp
    rw [diffOp_of_mem_VNew_succ _ hp,
      delNbhd_eq_insert_newDelNbhd (Nat.succ_pos m) (mem_VNew_succ_iff.mp hp),
      Finset.sum_insert (mParent_notMem_newDelNbhd (Nat.succ_pos m) p),
      hw0 _ (mParent_mem_VSet (Nat.succ_pos m) p), zero_add] at hdiff
    rw [← Finset.add_sum_erase (VNew N (m + 1)) (fun q ↦ XMat N (m + 1) p q * w q) hp,
      XMat_apply hp hp, ite_eq_left rfl]
    have hsub : newDelNbhd N (m + 1) p ⊆ (VNew N (m + 1)).erase p := fun q hq ↦
      Finset.mem_erase.mpr ⟨fun hEq ↦ (mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hq).1).2.1 hEq,
        newDelNbhd_subset_VNew (Nat.succ_pos m) p hq⟩
    have hterm : ∀ q ∈ (VNew N (m + 1)).erase p,
        XMat N (m + 1) p q * w q = if q ∈ newDelNbhd N (m + 1) p then w q else 0 := by
      intro q hq; rcases Finset.mem_erase.mp hq with ⟨hqp, hqV⟩
      rw [XMat_apply hp hqV, ite_eq_right hqp.symm]; split_ifs <;> simp
    have hfilt : ((VNew N (m + 1)).erase p).filter (fun q ↦ q ∈ newDelNbhd N (m + 1) p) =
        newDelNbhd N (m + 1) p := by
      ext q; simp only [Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨hsub h, h⟩⟩
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt]
    exact hdiff
  have hw_new : ∀ r ∈ VNew N (m + 1), w r = 0 := by
    intro r hr
    have hsum : ∑ p ∈ VNew N (m + 1), (-GMat N (m + 1) r p) *
        ∑ q ∈ VNew N (m + 1), XMat N (m + 1) p q * w q = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [hw_X p hp, mul_zero]
    have hrearr :
        ∑ p ∈ VNew N (m + 1), (-GMat N (m + 1) r p) *
          ∑ q ∈ VNew N (m + 1), XMat N (m + 1) p q * w q =
        ∑ q ∈ VNew N (m + 1),
          (∑ p ∈ VNew N (m + 1), XMat N (m + 1) q p * (-GMat N (m + 1) p r)) * w q := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [XMat_symm N (m + 1) p q, GMat_symm N m r p]; ring
    rw [hrearr] at hsum
    have hterm : ∀ q ∈ VNew N (m + 1),
        (∑ p ∈ VNew N (m + 1), XMat N (m + 1) q p * (-GMat N (m + 1) p r)) * w q =
          if q = r then w r else 0 := fun q hq ↦ by
      rw [XMat_mul_neg_GMat hN m hq hr]; split_ifs with hqr <;> [subst hqr; skip] <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hr] at hsum
    exact hsum
  intro p hp
  by_cases hpm : p ∈ VSet N m
  · exact hagree p hpm |>.trans (harmExtStep_of_mem u hpm).symm
  · linarith [hw_new p (mem_VNew_succ_iff.mpr ⟨hp, hpm⟩),
      show w p = v p - harmExtStep N m u p from rfl]

/-- Inductive harmonic extension from `VSet N 0` to `VSet N m`: assigns `u₀ (fixedPt (p 0))`
on `VSet N m`. -/
noncomputable def harmExtLevel (N : ℕ) (u₀ : ShiftSpace N → ℝ) : ℕ → ShiftSpace N → ℝ
  | 0 => fun p ↦ by classical exact if p ∈ VSet N 0 then u₀ p else u₀ (fixedPt (p 0))
  | m + 1 => harmExtStep N m (harmExtLevel N u₀ m)

/-- Base case evaluation of `harmExtLevel`. -/
@[simp, grind =]
theorem harmExtLevel_zero (N : ℕ) (u₀ : ShiftSpace N → ℝ) (p : ShiftSpace N) :
    harmExtLevel N u₀ 0 p =
      by classical exact if p ∈ VSet N 0 then u₀ p else u₀ (fixedPt (p 0)) :=
  rfl

/-- Inductive step expansion of `harmExtLevel`. -/
@[simp, grind =]
theorem harmExtLevel_succ (N : ℕ) (u₀ : ShiftSpace N → ℝ) (m : ℕ) :
    harmExtLevel N u₀ (m + 1) = harmExtStep N m (harmExtLevel N u₀ m) :=
  rfl

/-- Closed-form formula for `harmExtLevel N u₀ m p` on `p ∈ VSet N m`:
for every `p ∈ VSet N m`, `harmExtLevel N u₀ m p = u₀ (fixedPt (p 0))`. -/
theorem harmExtLevel_eq_of_mem {N m : ℕ} (u₀ : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VSet N m) : harmExtLevel N u₀ m p = u₀ (fixedPt (p 0)) := by
  induction m generalizing p with
  | zero =>
    classical rw [harmExtLevel_zero, ite_eq_left hp]
    obtain ⟨l, rfl⟩ := mem_VSet_zero.mp hp; rfl
  | succ m ih =>
    rw [harmExtLevel_succ]
    by_cases hpm : p ∈ VSet N m
    · rw [harmExtStep_of_mem _ hpm, ih hpm]
    · rw [harmExtStep_of_notMem _ hpm, ih (mParent_mem_VSet (Nat.succ_pos m) p),
        mParent_apply_zero]

/-- `harmExtLevel N u₀ m` is harmonic on `VSet N m \ VSet N 0`:
for all `p ∈ VSet N m \ VSet N 0`, `diffOp N m (harmExtLevel N u₀ m) p = 0`. -/
theorem diffOp_harmExtLevel_eq_zero {N m : ℕ} (u₀ : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VSet N m) (hp0 : p ∉ VSet N 0) :
    diffOp N m (harmExtLevel N u₀ m) p = 0 := by
  rw [diffOp_eq_sum_sub _ hp]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun q hq ↦ ?_
  have hi_le : i ≤ m := (Finset.mem_Icc.mp hi).2
  rw [harmExtLevel_eq_of_mem u₀ (mem_VSet_of_mem_delNbhd hi_le hq),
    harmExtLevel_eq_of_mem u₀ hp]
  have hb_pos : 1 ≤ birthLevel N p := by
    by_contra! h0; have hb0 : birthLevel N p = 0 := by omega
    exact hp0 (hb0 ▸ mem_VSet_birthLevel (mem_VStar_iff.mpr ⟨m, hp⟩))
  rw [(mem_delNbhd_iff.mp hq).2.2 0 (lt_of_lt_of_le hb_pos (Finset.mem_Icc.mp hi).1), sub_self]

/-- The global harmonic extension `harmExtInf u₀ x = u₀ (fixedPt (x 0))` on `ShiftSpace N`
(locally constant on each length-1 cylinder `[l]`). -/
def harmExtInf {N : ℕ} (u₀ : ShiftSpace N → ℝ) (x : ShiftSpace N) : ℝ :=
  u₀ (fixedPt (x 0))

/-- Definitional expansion of `harmExtInf`. -/
theorem harmExtInf_def {N : ℕ} (u₀ : ShiftSpace N → ℝ) :
    harmExtInf u₀ = fun x ↦ u₀ (fixedPt (x 0)) :=
  rfl

/-- Pointwise evaluation of `harmExtInf`. -/
@[simp, grind =]
theorem harmExtInf_apply {N : ℕ} (u₀ : ShiftSpace N → ℝ) (x : ShiftSpace N) :
    harmExtInf u₀ x = u₀ (fixedPt (x 0)) :=
  rfl

/-- `harmExtInf u₀` agrees with `harmExtLevel N u₀ m` on `VSet N m`. -/
theorem harmExtInf_eq_harmExtLevel {N m : ℕ} (u₀ : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VSet N m) :
    harmExtInf u₀ p = harmExtLevel N u₀ m p :=
  (harmExtLevel_eq_of_mem u₀ hp).symm

/-- `harmExtInf u₀` is continuous on `ShiftSpace N`. -/
theorem continuous_harmExtInf {N : ℕ} (u₀ : ShiftSpace N → ℝ) :
    Continuous (harmExtInf u₀) :=
  (continuous_of_discreteTopology (f := fun l : Fin N ↦ u₀ (fixedPt l))).comp (continuous_apply 0)

/-- Maximum and minimum principle for `harmExtLevel N u₀ m` on `VSet N m`. -/
theorem maximum_principle_harmExtLevel {N m : ℕ} (u₀ : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VSet N m) :
    (∃ q ∈ VSet N 0, u₀ q ≤ harmExtLevel N u₀ m p) ∧
      (∃ r ∈ VSet N 0, harmExtLevel N u₀ m p ≤ u₀ r) := by
  rw [harmExtLevel_eq_of_mem u₀ hp]
  exact ⟨⟨fixedPt (p 0), mem_VSet_zero.mpr ⟨p 0, rfl⟩, le_rfl⟩,
    ⟨fixedPt (p 0), mem_VSet_zero.mpr ⟨p 0, rfl⟩, le_rfl⟩⟩

end HarmonicExtension

/-! ### Discrete Bilinear Energy `E_m`, Monotonicity, and Limit Energy `E` -/

section Energy

/-- The discrete bilinear energy form `E_m(u, v) = -∑ p ∈ VSet N m, u p * diffOp N m v p`. -/
noncomputable def energyForm (N m : ℕ) (u v : ShiftSpace N → ℝ) : ℝ :=
  -(∑ p ∈ VSet N m, u p * diffOp N m v p)

/-- Definitional expansion of `energyForm`. -/
theorem energyForm_def (N m : ℕ) (u v : ShiftSpace N → ℝ) :
    energyForm N m u v = -(∑ p ∈ VSet N m, u p * diffOp N m v p) :=
  rfl

/-- The discrete quadratic energy `E_m(u) = E_m(u, u)`. -/
noncomputable def energy (N m : ℕ) (u : ShiftSpace N → ℝ) : ℝ := energyForm N m u u

/-- Definitional expansion of `energy`. -/
theorem energy_def (N m : ℕ) (u : ShiftSpace N → ℝ) :
    energy N m u = energyForm N m u u :=
  rfl

/-- Symmetry of `energyForm N m`. -/
theorem energyForm_symm (N m : ℕ) (u v : ShiftSpace N → ℝ) :
    energyForm N m u v = energyForm N m v u := by
  rw [energyForm_def, energyForm_def, neg_sum_mul_diffOp_eq, neg_sum_mul_diffOp_eq]
  exact congrArg ((1 / 2 : ℝ) * ·)
    (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring)

/-- `energyForm N m u v` expressed as a sum over off-diagonal pairs. -/
theorem energyForm_eq_sum {N m : ℕ} (u v : ShiftSpace N → ℝ) :
    energyForm N m u v =
      (1 / 2 : ℝ) * ∑ p ∈ VSet N m, ∑ q ∈ VSet N m, HMat N m p q * (u p - u q) * (v p - v q) :=
  neg_sum_mul_diffOp_eq u v

/-- `energy N m u` expressed as a sum over pairs in `VSet N m`. -/
theorem energy_eq_sum {N m : ℕ} (u : ShiftSpace N → ℝ) :
    energy N m u =
      (1 / 2 : ℝ) * ∑ p ∈ VSet N m, ∑ q ∈ VSet N m, HMat N m p q * (u p - u q) * (u p - u q) :=
  energyForm_eq_sum u u

/-- Agreement of two functions on `VSet N m` implies equal level-`m` energies. -/
theorem energy_congr {N m : ℕ} {u v : ShiftSpace N → ℝ}
    (h : ∀ p ∈ VSet N m, u p = v p) :
    energy N m u = energy N m v := by
  rw [energy_eq_sum, energy_eq_sum]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun p hp ↦
    Finset.sum_congr rfl fun q hq ↦ by rw [h p hp, h q hq])

private lemma energy_zero_eq_half_sum (N : ℕ) (u : ShiftSpace N → ℝ) :
    energy N 0 u = (1 / 2 : ℝ) * ∑ p ∈ VSet N 0, ∑ q ∈ VSet N 0, (u p - u q) ^ 2 := by
  rw [energy_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  rcases eq_or_ne p q with rfl | hne
  · simp
  · have hH1 : HMat N 0 p q = 1 :=
      (HMat_ne_eq_one_iff hp hq hne).mpr ⟨0, Finset.mem_Icc.mpr
        ⟨by simp [birthLevel_le hp], le_rfl⟩, mem_delNbhd_iff.mpr ⟨hq, hne.symm, by simp⟩⟩
    rw [hH1, one_mul, sq]

/-- Nonnegativity of `energy N m u`. -/
theorem energy_nonneg (N m : ℕ) (u : ShiftSpace N → ℝ) : 0 ≤ energy N m u := by
  rw [energy_def, energyForm_def]; linarith [sum_mul_diffOp_nonpos N m u]

/-- `energy N m u = 0` iff `u` is constant on `VSet N m`. -/
theorem energy_eq_zero_iff_const (N m : ℕ) (u : ShiftSpace N → ℝ) :
    energy N m u = 0 ↔ ∃ c : ℝ, ∀ p ∈ VSet N m, u p = c := by
  rw [← diffOp_eq_zero_iff_const]
  constructor
  · intro h p hp
    have hsum : ∑ p ∈ VSet N m, ∑ q ∈ VSet N m, HMat N m p q * (u p - u q) * (u p - u q) = 0 := by
      have h1 := energy_eq_sum (N := N) (m := m) u
      rw [h] at h1
      linarith
    have hterm : ∀ q ∈ VSet N m, HMat N m p q * (u p - u q) * (u p - u q) = 0 := by
      intro q hq
      have hrow : ∑ q' ∈ VSet N m, HMat N m p q' * (u p - u q') * (u p - u q') = 0 := by
        refine (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦ ?_).mp hsum p hp
        refine Finset.sum_nonneg fun q' _ ↦ ?_
        rcases eq_or_ne p' q' with rfl | hne
        · simp
        · rw [mul_assoc]
          exact mul_nonneg (HMat_offDiag_nonneg hne) (mul_self_nonneg _)
      refine (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦ ?_).mp hrow q hq
      rcases eq_or_ne p q' with rfl | hne
      · simp
      · rw [mul_assoc]
        exact mul_nonneg (HMat_offDiag_nonneg hne) (mul_self_nonneg _)
    rw [diffOp_eq_sum_sub u hp]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    have hqm : q ∈ VSet N m := mem_VSet_of_mem_delNbhd (Finset.mem_Icc.mp hi).2 hq
    have hne : p ≠ q := (mem_delNbhd_iff.mp hq).2.1.symm
    have hH1 : HMat N m p q = 1 :=
      (HMat_ne_eq_one_iff hp hqm hne).mpr ⟨i, hi, hq⟩
    have ht := hterm q hqm
    rw [hH1, one_mul] at ht
    rcases mul_eq_zero.mp ht with hz | hz <;> linarith
  · intro h
    rw [energy_def, energyForm_def]
    exact neg_eq_zero.mpr (Finset.sum_eq_zero fun p hp ↦ by rw [h p hp, mul_zero])

/-- Key identity relating `energy N (m + 1) u` and `energy N m u`:
`E_{m+1}(u) = E_m(u) + (1/2) * ∑ p ∈ VSet N (m + 1), ∑ q ∈ delNbhd N (m + 1) p, (u p - u q)^2`. -/
theorem energy_succ_eq (N m : ℕ) (u : ShiftSpace N → ℝ) :
    energy N (m + 1) u =
      energy N m u +
        (1 / 2 : ℝ) * ∑ p ∈ VSet N (m + 1), ∑ q ∈ delNbhd N (m + 1) p, (u p - u q) ^ 2 := by
  classical
  rw [energy_def, energyForm_def, energy_def, energyForm_def]
  have huni : VSet N (m + 1) = VSet N m ∪ VNew N (m + 1) := by
    ext p; simp only [Finset.mem_union, mem_VNew_succ_iff]
    exact ⟨fun hp ↦ if h : p ∈ VSet N m then Or.inl h else Or.inr ⟨hp, h⟩,
      Or.rec (fun hp ↦ VSet_subset_succ N m hp) And.left⟩
  have hdisj : Disjoint (VSet N m) (VNew N (m + 1)) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ (mem_VNew_succ_iff.mp hp2).2 hp1
  have hsplit : ∑ p ∈ VSet N (m + 1), u p * diffOp N (m + 1) u p =
      ∑ p ∈ VSet N m, u p * diffOp N (m + 1) u p +
        ∑ p ∈ VNew N (m + 1), u p * diffOp N (m + 1) u p := by
    rw [huni, Finset.sum_union hdisj]
  have h1 : ∑ p ∈ VSet N m, u p * diffOp N (m + 1) u p =
      ∑ p ∈ VSet N m, u p * diffOp N m u p +
        ∑ p ∈ VSet N m, u p * ∑ q ∈ delNbhd N (m + 1) p, (u q - u p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [diffOp_succ_of_mem u hp, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      card_delNbhd (VSet_subset_succ N m hp)]
    ring
  have h2 : ∑ p ∈ VNew N (m + 1), u p * diffOp N (m + 1) u p =
      ∑ p ∈ VNew N (m + 1), u p * ∑ q ∈ delNbhd N (m + 1) p, (u q - u p) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [diffOp_of_mem_VNew_succ u hp, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      card_delNbhd (VNew_subset_VSet N (m + 1) hp)]
    ring
  have hcomb :
      ∑ p ∈ VSet N m, u p * ∑ q ∈ delNbhd N (m + 1) p, (u q - u p) +
        ∑ p ∈ VNew N (m + 1), u p * ∑ q ∈ delNbhd N (m + 1) p, (u q - u p) =
      ∑ p ∈ VSet N (m + 1), u p * ∑ q ∈ delNbhd N (m + 1) p, (u q - u p) := by
    rw [huni, Finset.sum_union hdisj]
  have hsymm :
      -(∑ p ∈ VSet N (m + 1), u p * ∑ q ∈ delNbhd N (m + 1) p, (u q - u p)) =
        (1 / 2 : ℝ) * ∑ p ∈ VSet N (m + 1), ∑ q ∈ delNbhd N (m + 1) p, (u p - u q) ^ 2 := by
    have hsum_filt (f : ShiftSpace N → ShiftSpace N → ℝ) :
        ∑ p ∈ VSet N (m + 1), ∑ q ∈ delNbhd N (m + 1) p, f p q =
        ∑ p ∈ VSet N (m + 1), ∑ q ∈ VSet N (m + 1),
          (if q ∈ delNbhd N (m + 1) p then f p q else 0) :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext q; simp only [Finset.mem_filter]; exact
          ⟨fun hq ↦ ⟨(mem_delNbhd_iff.mp hq).1, hq⟩, And.right⟩) (fun _ _ ↦ rfl)
    have h1 := hsum_filt fun p q ↦ u p * (u q - u p)
    simp_rw [← Finset.mul_sum] at h1
    have h2 := hsum_filt fun p q ↦ (u p - u q) ^ 2
    have hswap :
        ∑ p ∈ VSet N (m + 1), ∑ q ∈ VSet N (m + 1),
          (if q ∈ delNbhd N (m + 1) p then u p * (u q - u p) else 0) =
        ∑ p ∈ VSet N (m + 1), ∑ q ∈ VSet N (m + 1),
          (if q ∈ delNbhd N (m + 1) p then u q * (u p - u q) else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun p hp ↦ by
        simp only [mem_delNbhd_comm hq hp]
    have hid :
        ∑ p ∈ VSet N (m + 1), ∑ q ∈ VSet N (m + 1),
          (if q ∈ delNbhd N (m + 1) p then (u p - u q) ^ 2 else 0) =
        -(∑ p ∈ VSet N (m + 1), ∑ q ∈ VSet N (m + 1),
            (if q ∈ delNbhd N (m + 1) p then u p * (u q - u p) else 0) +
          ∑ p ∈ VSet N (m + 1), ∑ q ∈ VSet N (m + 1),
            (if q ∈ delNbhd N (m + 1) p then u q * (u p - u q) else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
    linarith [h1, h2, hswap, hid]
  rw [hsplit, h1, h2]
  linarith [hcomb, hsymm]

/-- Monotonicity of discrete energy: `E_m(u) ≤ E_{m+1}(u)`. -/
theorem energy_le_energy_succ (N m : ℕ) (u : ShiftSpace N → ℝ) :
    energy N m u ≤ energy N (m + 1) u := by
  rw [energy_succ_eq]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Monotonicity of discrete energy for arbitrary `m ≤ n`: `E_m(u) ≤ E_n(u)`. -/
theorem energy_mono {N m n : ℕ} (hmn : m ≤ n) (u : ShiftSpace N → ℝ) :
    energy N m u ≤ energy N n u := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (energy_le_energy_succ N _ u)

/-- The one-step harmonic extension preserves discrete energy:
`energy N (m + 1) (harmExtStep N m u) = energy N m u`. -/
theorem energy_harmExtStep_eq (N m : ℕ) (u : ShiftSpace N → ℝ) :
    energy N (m + 1) (harmExtStep N m u) = energy N m u := by
  rw [energy_succ_eq]
  have hprev : energy N m (harmExtStep N m u) = energy N m u :=
    energy_congr fun p hp ↦ harmExtStep_of_mem u hp
  have hzero : ∑ p ∈ VSet N (m + 1), ∑ q ∈ delNbhd N (m + 1) p,
      (harmExtStep N m u p - harmExtStep N m u q) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    have heq : harmExtStep N m u p = harmExtStep N m u q := by
      by_cases hpm : p ∈ VSet N m
      · rw [harmExtStep_of_mem u hpm,
          harmExtStep_of_notMem u (mem_VNew_succ_iff.mp (delNbhd_succ_subset_VNew hpm hq)).2,
          mParent_eq_of_mem_delNbhd_succ hpm hq]
      · by_cases hqm : q ∈ VSet N m
        · have hpar : q = mParent (m + 1) p := by
            refine eq_of_mem_VSet_of_eq_prefix hqm (mParent_mem_VSet (Nat.succ_pos m) p)
              fun i hi ↦ ?_
            have him : i < m + 1 := Nat.lt_succ_of_le hi
            rw [mParent_apply_of_lt (m + 1) p him]
            exact ((mem_delNbhd_iff.mp hq).2.2 i him).symm
          rw [harmExtStep_of_notMem u hpm, harmExtStep_of_mem u hqm, hpar]
        · rw [harmExtStep_of_notMem u hpm, harmExtStep_of_notMem u hqm,
            mParent_eq_of_mem_newDelNbhd (mem_newDelNbhd_iff.mpr ⟨hq, hqm⟩)]
    rw [heq, sub_self, sq, zero_mul]
  rw [hprev, hzero, mul_zero, add_zero]

/-- Harmonic extension minimizes energy among all functions agreeing on `VSet N m`:
if `v` agrees with `u` on `VSet N m`, then
`energy N (m + 1) (harmExtStep N m u) ≤ energy N (m + 1) v`. -/
theorem energy_harmExtStep_le (N m : ℕ) {u v : ShiftSpace N → ℝ}
    (hagree : ∀ p ∈ VSet N m, v p = u p) :
    energy N (m + 1) (harmExtStep N m u) ≤ energy N (m + 1) v := by
  rw [energy_harmExtStep_eq, ← energy_congr hagree]
  exact energy_le_energy_succ N m v

/-- Energy of `harmExtLevel N u₀ m` equals `energy N 0 u₀`. -/
theorem energy_harmExtLevel_eq (N m : ℕ) (u₀ : ShiftSpace N → ℝ) :
    energy N m (harmExtLevel N u₀ m) = energy N 0 u₀ := by
  induction m with
  | zero =>
    exact energy_congr fun p hp ↦ by classical simp [harmExtLevel_zero, hp]
  | succ m ih => rw [harmExtLevel_succ, energy_harmExtStep_eq, ih]

/-- Energy of `harmExtInf u₀` at every level `m` equals `energy N 0 u₀`. -/
theorem energy_harmExtInf_eq (N m : ℕ) (u₀ : ShiftSpace N → ℝ) :
    energy N m (harmExtInf u₀) = energy N 0 u₀ := by
  rw [← energy_harmExtLevel_eq N m u₀]
  exact energy_congr fun p hp ↦ harmExtInf_eq_harmExtLevel u₀ hp

/-- The limiting Dirichlet energy `E(u) = sup_m E_m(u) ∈ ℝ≥0∞`. -/
noncomputable def dirichletEnergy (N : ℕ) (u : ShiftSpace N → ℝ) : ℝ≥0∞ :=
  ⨆ m : ℕ, ENNReal.ofReal (energy N m u)

/-- Definitional expansion of `dirichletEnergy`. -/
theorem dirichletEnergy_def (N : ℕ) (u : ShiftSpace N → ℝ) :
    dirichletEnergy N u = ⨆ m : ℕ, ENNReal.ofReal (energy N m u) :=
  rfl

/-- Complement symmetry of `dirichletEnergy`:
`dirichletEnergy N (fun z ↦ 1 - u z) = dirichletEnergy N u`. -/
theorem dirichletEnergy_one_sub (N : ℕ) (u : ShiftSpace N → ℝ) :
    dirichletEnergy N (fun z ↦ 1 - u z) = dirichletEnergy N u := by
  have heq : ∀ m : ℕ, energy N m (fun z ↦ 1 - u z) = energy N m u := fun m ↦ by
    rw [energy_eq_sum, energy_eq_sum]
    exact congrArg ((1 / 2 : ℝ) * ·)
      (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring)
  simp_rw [dirichletEnergy_def, heq]

/-- Any locally constant function on cylinders of length `M + 1` is continuous on
`ShiftSpace N`. -/
theorem continuous_of_locally_constant {N M : ℕ} {u : ShiftSpace N → ℝ}
    (hconst : ∀ x y : ShiftSpace N, (∀ i < M + 1, x i = y i) → u x = u y) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  have hopen : IsOpen (PiNat.cylinder x (M + 1)) := by
    rw [← PiNat.wordCylinder_reverse_res]
    exact PiNat.isClopen_wordCylinder _ |>.isOpen
  refine ContinuousAt.congr (f := fun _ ↦ u x) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds (PiNat.self_mem_cylinder x (M + 1))] with y hy
  exact hconst x y (fun i hi ↦ (PiNat.mem_cylinder_iff.mp hy i hi).symm)

/-- The domain of finite-energy functions `domEnergy N = { u | Continuous u ∧ E(u) < ∞ }`. -/
def domEnergy (N : ℕ) : Set (ShiftSpace N → ℝ) :=
  { u | Continuous u ∧ dirichletEnergy N u < ⊤ }

/-- Definitional expansion of `domEnergy`. -/
theorem domEnergy_def (N : ℕ) :
    domEnergy N = { u | Continuous u ∧ dirichletEnergy N u < ⊤ } :=
  rfl

/-- Membership characterization for `domEnergy N`. -/
@[simp, grind =]
theorem mem_domEnergy_iff {N : ℕ} {u : ShiftSpace N → ℝ} :
    u ∈ domEnergy N ↔ Continuous u ∧ dirichletEnergy N u < ⊤ :=
  Iff.rfl

/-- `harmExtInf u₀` belongs to `domEnergy N` for every `u₀`. -/
theorem harmExtInf_mem_domEnergy (N : ℕ) (u₀ : ShiftSpace N → ℝ) :
    harmExtInf u₀ ∈ domEnergy N := by
  refine ⟨continuous_harmExtInf u₀, ?_⟩
  rw [dirichletEnergy_def]
  simp_rw [energy_harmExtInf_eq N _ u₀]
  exact iSup_le (fun _ ↦ le_rfl) |>.trans_lt ENNReal.ofReal_lt_top

/-- Any locally constant function on cylinders of length `M + 1` has finite Dirichlet energy
(in fact `energy N m u = energy N M u` for all `m ≥ M`). -/
theorem energy_eq_of_locally_constant {N M : ℕ} {u : ShiftSpace N → ℝ}
    (hconst : ∀ x y : ShiftSpace N, (∀ i < M + 1, x i = y i) → u x = u y) :
    ∀ m ≥ M, energy N m u = energy N M u := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [energy_succ_eq, ih]
    have hzero : ∑ p ∈ VSet N (k + 1), ∑ q ∈ delNbhd N (k + 1) p, (u p - u q) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
      rw [hconst p q fun i hi ↦ (mem_delNbhd_iff.mp hq).2.2 i (lt_of_lt_of_le hi (by omega)),
        sub_self, sq, zero_mul]
    rw [hzero, mul_zero, add_zero]

end Energy

/-! ### Effective Resistance Metric `R(x, y)` -/

section EffectiveResistance

/-- The variational effective conductance
`inf { dirichletEnergy N u | u ∈ domEnergy N ∧ u x = 0 ∧ u y = 1 }` in `ℝ≥0∞`. -/
noncomputable def effRes (N : ℕ) (x y : ShiftSpace N) : ℝ≥0∞ :=
  ⨅ u ∈ { u : ShiftSpace N → ℝ | u ∈ domEnergy N ∧ u x = 0 ∧ u y = 1 }, dirichletEnergy N u

/-- Definitional expansion of `effRes`. -/
theorem effRes_def (N : ℕ) (x y : ShiftSpace N) :
    effRes N x y =
      ⨅ u ∈ { u : ShiftSpace N → ℝ | u ∈ domEnergy N ∧ u x = 0 ∧ u y = 1 },
        dirichletEnergy N u :=
  rfl

/-- The variational effective resistance `R(x, y) = (effRes N x y)⁻¹` between points
`x, y ∈ ShiftSpace N` in `ℝ≥0∞`. -/
noncomputable def effResMetric (N : ℕ) (x y : ShiftSpace N) : ℝ≥0∞ :=
  (effRes N x y)⁻¹

/-- Definitional expansion of `effResMetric`. -/
theorem effResMetric_def (N : ℕ) (x y : ShiftSpace N) :
    effResMetric N x y = (effRes N x y)⁻¹ :=
  rfl

/-- `effResMetric N x x = 0`. -/
@[simp, grind =]
theorem effResMetric_self (N : ℕ) (x : ShiftSpace N) : effResMetric N x x = 0 := by
  have hemp : { u : ShiftSpace N → ℝ | u ∈ domEnergy N ∧ u x = 0 ∧ u x = 1 } = ∅ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h0, h1⟩; linarith
  rw [effResMetric_def, effRes_def, hemp, iInf_emptyset]; simp

/-- Symmetry of effective resistance: `effResMetric N x y = effResMetric N y x`. -/
theorem effResMetric_symm (N : ℕ) (x y : ShiftSpace N) :
    effResMetric N x y = effResMetric N y x := by
  have hle : ∀ a b : ShiftSpace N, effRes N a b ≤ effRes N b a := fun a b ↦ by
    refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
    have hdir := dirichletEnergy_one_sub N u
    refine iInf_le_of_le (fun z ↦ 1 - u z) (iInf_le_of_le
      ⟨⟨continuous_const.sub hu.1.1, hdir ▸ hu.1.2⟩,
        by linarith [hu.2.2], by linarith [hu.2.1]⟩ ?_)
    rw [hdir]
  rw [effResMetric_def, effResMetric_def, le_antisymm (hle y x) (hle x y)]

/-- Markov contraction property of `energy N m`:
`energy N m (Analysis.unitCutoff ∘ u) ≤ energy N m u`. -/
theorem energy_unitCutoff_le (N m : ℕ) (u : ShiftSpace N → ℝ) :
    energy N m (Analysis.unitCutoff ∘ u) ≤ energy N m u := by
  rw [energy_eq_sum, energy_eq_sum]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_) (by positivity)
  rcases eq_or_ne p q with rfl | hne
  · simp
  · have hsq : (Analysis.unitCutoff (u p) - Analysis.unitCutoff (u q)) *
          (Analysis.unitCutoff (u p) - Analysis.unitCutoff (u q)) ≤
        (u p - u q) * (u p - u q) := by
      rw [← sq, ← sq]
      exact Analysis.sq_unitCutoff_sub_le (u p) (u q)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq (HMat_offDiag_nonneg hne)

/-- Among all `v` agreeing with `u₀` on `VSet N 0`, `harmExtInf u₀` minimizes `dirichletEnergy`. -/
theorem dirichletEnergy_harmExtInf_le (N : ℕ) {u₀ v : ShiftSpace N → ℝ}
    (hagree : ∀ p ∈ VSet N 0, v p = u₀ p) :
    dirichletEnergy N (harmExtInf u₀) ≤ dirichletEnergy N v := by
  rw [dirichletEnergy_def, dirichletEnergy_def]
  refine iSup_le fun m ↦ ?_
  rw [energy_harmExtInf_eq, energy_congr (fun p hp ↦ (hagree p hp).symm)]
  exact (ENNReal.ofReal_le_ofReal (energy_mono (Nat.zero_le m) v)).trans
    (le_iSup (fun m ↦ ENNReal.ofReal (energy N m v)) m)

/-- Energy decomposition by level:
`energy N m u` equals `energy N 0 u` plus `(1/2)` times the sum over `i ∈ Icc 1 m` of
`∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (u p - u q)^2`. -/
theorem energy_eq_sum_Icc (N m : ℕ) (u : ShiftSpace N → ℝ) :
    energy N m u = energy N 0 u +
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 m,
        ∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [energy_succ_eq, ih, hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring

private lemma sum_mClass_delNbhd_eq (N i : ℕ) (c : ShiftSpace N) (f : ShiftSpace N → ℝ) :
    ∑ a ∈ mClass N i c, ∑ b ∈ delNbhd N i a, (f a - f b) ^ 2 =
    ∑ a ∈ mClass N i c, ∑ b ∈ mClass N i c, (f a - f b) ^ 2 := by
  classical
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hdel : delNbhd N i a = (mClass N i c).erase a := by
    ext b; simp only [Finset.mem_erase, mem_delNbhd_iff, mem_mClass_iff]
    have ha' := mem_mClass_iff.mp ha
    exact ⟨fun ⟨hbV, hba, hrel⟩ ↦ ⟨hba, hbV, fun k hk ↦ (ha'.2 k hk).trans (hrel k hk)⟩,
      fun ⟨hba, hbV, hrel⟩ ↦ ⟨hbV, hba, fun k hk ↦ (ha'.2 k hk).symm.trans (hrel k hk)⟩⟩
  rw [hdel, ← Finset.add_sum_erase (mClass N i c) (fun b ↦ (f a - f b) ^ 2) ha,
    sub_self, sq, zero_mul, zero_add]

/-- Clique energy lower bound on `mClass N i p`: for any `x, y ∈ mClass N i p` with `x ≠ y`,
`(1/2) * ∑ a ∈ mClass N i p, ∑ b ∈ delNbhd N i a, (u a - u b)^2 ≥ (N / 2) * (u x - u y)^2`. -/
theorem clique_energy_ge {N i : ℕ} {p x y : ShiftSpace N}
    (hx : x ∈ mClass N i p) (hy : y ∈ mClass N i p) (hxy : x ≠ y) (u : ShiftSpace N → ℝ) :
    (N : ℝ) / 2 * (u x - u y) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ a ∈ mClass N i p, ∑ b ∈ delNbhd N i a, (u a - u b) ^ 2 := by
  classical
  rw [sum_mClass_delNbhd_eq]
  have hy' : y ∈ (mClass N i p).erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  let E := ((mClass N i p).erase x).erase y
  have hsplit_m (g : ShiftSpace N → ℝ) :
      ∑ b ∈ mClass N i p, g b = g x + g y + ∑ b ∈ E, g b := by
    have h1 := Finset.add_sum_erase (mClass N i p) g hx
    have h2 := Finset.add_sum_erase ((mClass N i p).erase x) g hy'
    linarith
  have hrow_sum := hsplit_m fun a ↦ ∑ b ∈ mClass N i p, (u a - u b) ^ 2
  have hrx : ∑ b ∈ mClass N i p, (u x - u b) ^ 2 =
      (u x - u y) ^ 2 + ∑ b ∈ E, (u x - u b) ^ 2 := by
    have h := hsplit_m fun b ↦ (u x - u b) ^ 2
    rw [sub_self, zero_pow two_ne_zero, zero_add] at h
    exact h
  have hry : ∑ b ∈ mClass N i p, (u y - u b) ^ 2 =
      (u x - u y) ^ 2 + ∑ b ∈ E, (u b - u y) ^ 2 := by
    have h := hsplit_m fun b ↦ (u y - u b) ^ 2
    rw [sub_self, zero_pow two_ne_zero, add_zero] at h
    have hcongr : ∑ b ∈ E, (u y - u b) ^ 2 = ∑ b ∈ E, (u b - u y) ^ 2 :=
      Finset.sum_congr rfl fun b _ ↦ by ring
    linarith [hcongr, show (u x - u y) ^ 2 = (u y - u x) ^ 2 by ring]
  have hrest : ∑ a ∈ E, ((u x - u a) ^ 2 + (u a - u y) ^ 2) ≤
      ∑ a ∈ E, ∑ b ∈ mClass N i p, (u a - u b) ^ 2 := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have ha := hsplit_m fun b ↦ (u a - u b) ^ 2
    have hnn : 0 ≤ ∑ b ∈ E, (u a - u b) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [show (u a - u x) ^ 2 = (u x - u a) ^ 2 by ring]
  have hcard_rest : E.card = N - 2 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, card_mClass]; omega
  have hN2 : 2 ≤ N := by
    have := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩; rw [card_mClass] at this; omega
  have hbound_rest : ((N : ℝ) - 2) * ((1 / 2 : ℝ) * (u x - u y) ^ 2) ≤
      ∑ b ∈ E, ((u x - u b) ^ 2 + (u b - u y) ^ 2) := by
    have hcast : ((E.card : ℕ) : ℝ) = (N : ℝ) - 2 := by
      rw [hcard_rest, Nat.cast_sub hN2]; norm_num
    rw [← hcast, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun b _ ↦ by nlinarith [sq_nonneg (u x + u y - 2 * u b)]
  have hsq_xy : ∑ b ∈ E, (u x - u b) ^ 2 + ∑ b ∈ E, (u b - u y) ^ 2 =
      ∑ b ∈ E, ((u x - u b) ^ 2 + (u b - u y) ^ 2) := Finset.sum_add_distrib.symm
  linarith

/-- General alternating binary sequence of length `m` starting with bit `c0 : Fin N` and
flipping between `c0` and `c1` (`altZero` / `altOne` unify via this). -/
def altSeq {N : ℕ} (c0 c1 : Fin N) (m : ℕ) : ShiftSpace N :=
  fun k ↦ if k < m then (if k % 2 = 0 then c0 else c1) else (if m % 2 = 0 then c0 else c1)

/-- Definitional expansion of `altSeq`. -/
theorem altSeq_def {N : ℕ} (c0 c1 : Fin N) (m : ℕ) :
    altSeq c0 c1 m =
      fun k ↦ if k < m then (if k % 2 = 0 then c0 else c1) else (if m % 2 = 0 then c0 else c1) :=
  rfl

/-- Coordinate evaluation of `altSeq c0 c1 m` for indices `< m`. -/
@[simp, grind =]
theorem altSeq_apply_of_lt {N : ℕ} (c0 c1 : Fin N) {m k : ℕ} (hk : k < m) :
    altSeq c0 c1 m k = if k % 2 = 0 then c0 else c1 := by
  simp [altSeq_def, hk]

/-- Coordinate evaluation of `altSeq c0 c1 m` for indices `m ≤ k`. -/
@[simp, grind =]
theorem altSeq_apply_of_ge {N : ℕ} (c0 c1 : Fin N) {m k : ℕ} (hk : m ≤ k) :
    altSeq c0 c1 m k = if m % 2 = 0 then c0 else c1 := by
  simp [altSeq_def, not_lt.mpr hk]

/-- At coordinate `0`, `altSeq c0 c1 m 0 = c0`. -/
theorem altSeq_apply_zero {N : ℕ} (c0 c1 : Fin N) (m : ℕ) :
    altSeq c0 c1 m 0 = c0 := by
  cases m with
  | zero => simp [altSeq_apply_of_ge]
  | succ m => simp [altSeq_apply_of_lt]

/-- Adjacent step inequality for `altSeq`: `altSeq c0 c1 m j ≠ altSeq c0 c1 m (j + 1)` when
`c0 ≠ c1` and `j < m`. -/
theorem altSeq_step_ne {N : ℕ} {c0 c1 : Fin N} (hc : c0 ≠ c1) {m j : ℕ} (hj : j < m) :
    altSeq c0 c1 m j ≠ altSeq c0 c1 m (j + 1) := by
  rw [altSeq_apply_of_lt c0 c1 hj]
  by_cases hj1 : j + 1 < m
  · rw [altSeq_apply_of_lt c0 c1 hj1]
    by_cases hmod : j % 2 = 0
    · rw [ite_eq_left hmod, ite_eq_right (by omega)]; exact hc
    · rw [ite_eq_right hmod, ite_eq_left (by omega)]; exact hc.symm
  · have hm : j + 1 = m := by omega
    rw [hm, altSeq_apply_of_ge c0 c1 le_rfl]
    by_cases hmod : j % 2 = 0
    · rw [ite_eq_left hmod, ite_eq_right (by omega)]; exact hc
    · rw [ite_eq_right hmod, ite_eq_left (by omega)]; exact hc.symm

/-- Membership of `altSeq c0 c1 m` in `VNew N m` for `1 ≤ m` and `c0 ≠ c1`. -/
theorem altSeq_mem_VNew {N : ℕ} {c0 c1 : Fin N} (hc : c0 ≠ c1) {m : ℕ} (hm : 1 ≤ m) :
    altSeq c0 c1 m ∈ VNew N m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k, mem_VNew_succ_iff, mem_VSet_succ_and_notMem_VSet_iff]
  refine ⟨mem_VSet_iff.mpr fun j hj ↦ ?_, altSeq_step_ne hc (Nat.lt_succ_self k)⟩
  rw [altSeq_apply_of_ge c0 c1 hj, altSeq_apply_of_ge c0 c1 le_rfl]

/-- Explicit alternating point at level `m ≥ 1` starting with `0` (`altZero hN m ∈ VNew N m`). -/
def altZero {N : ℕ} (hN : 2 ≤ N) (m : ℕ) : ShiftSpace N :=
  altSeq ⟨0, by omega⟩ ⟨1, by omega⟩ m

/-- Definitional expansion of `altZero`. -/
theorem altZero_def {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    altZero hN m = altSeq ⟨0, by omega⟩ ⟨1, by omega⟩ m :=
  rfl

/-- Mirror alternating point starting with `1` (`altOne hN m ∈ VNew N m`). -/
def altOne {N : ℕ} (hN : 2 ≤ N) (m : ℕ) : ShiftSpace N :=
  altSeq ⟨1, by omega⟩ ⟨0, by omega⟩ m

/-- Definitional expansion of `altOne`. -/
theorem altOne_def {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    altOne hN m = altSeq ⟨1, by omega⟩ ⟨0, by omega⟩ m :=
  rfl

/-- `altZero hN m ∈ VNew N m` for `1 ≤ m`. -/
theorem altZero_mem_VNew {N : ℕ} (hN : 2 ≤ N) {m : ℕ} (hm : 1 ≤ m) :
    altZero hN m ∈ VNew N m :=
  altSeq_mem_VNew (by intro h; have := congrArg Fin.val h; norm_num at this) hm

/-- `altOne hN m ∈ VNew N m` for `1 ≤ m`. -/
theorem altOne_mem_VNew {N : ℕ} (hN : 2 ≤ N) {m : ℕ} (hm : 1 ≤ m) :
    altOne hN m ∈ VNew N m :=
  altSeq_mem_VNew (by intro h; have := congrArg Fin.val h; norm_num at this) hm

/-- Lower bound on `energy N m u` for any `u` with `u (altZero hN m) = 0` and
`u (altOne hN m) = 1`: `N / (4 * m + 2) ≤ energy N m u`. -/
theorem div_le_energy_of_alt {N : ℕ} (hN : 2 ≤ N) (m : ℕ) {u : ShiftSpace N → ℝ}
    (hu0 : u (altZero hN m) = 0) (hu1 : u (altOne hN m) = 1) :
    (N : ℝ) / (4 * (m : ℝ) + 2) ≤ energy N m u := by
  classical
  let a := altZero hN m
  let b := altOne hN m
  have ha0 : a 0 = ⟨0, by omega⟩ := by dsimp [a, altZero]; exact altSeq_apply_zero _ _ m
  have hb0 : b 0 = ⟨1, by omega⟩ := by dsimp [b, altOne]; exact altSeq_apply_zero _ _ m
  have ha0_ne_hb0 : fixedPt (a 0) ≠ fixedPt (b 0) := by
    intro h; have h0 := congrArg Fin.val (congrFun h 0)
    rw [fixedPt_apply, fixedPt_apply, ha0, hb0] at h0; norm_num at h0
  let pA : ℕ → ShiftSpace N := fun i ↦ if i = 0 then fixedPt (a 0) else chainPoint a (i - 1)
  let pB : ℕ → ShiftSpace N := fun i ↦ if i = 0 then fixedPt (b 0) else chainPoint b (i - 1)
  have hpA_m : pA m = a := by
    rcases m with rfl | m'
    · ext k; simp [pA, a, altZero_def]
    · change (if m' + 1 = 0 then fixedPt (a 0) else chainPoint a (m' + 1 - 1)) = a
      rw [ite_eq_right (Nat.succ_ne_zero m'), Nat.add_one_sub_one]
      exact chainPoint_self_of_mem_VSet
        (VNew_subset_VSet N (m' + 1) (altZero_mem_VNew hN (Nat.succ_pos m')))
  have hpB_m : pB m = b := by
    rcases m with rfl | m'
    · ext k; simp [pB, b, altOne_def]
    · change (if m' + 1 = 0 then fixedPt (b 0) else chainPoint b (m' + 1 - 1)) = b
      rw [ite_eq_right (Nat.succ_ne_zero m'), Nat.add_one_sub_one]
      exact chainPoint_self_of_mem_VSet
        (VNew_subset_VSet N (m' + 1) (altOne_mem_VNew hN (Nat.succ_pos m')))
  have hE0 : (N : ℝ) / 2 * (u (pB 0) - u (pA 0)) ^ 2 ≤ energy N 0 u := by
    have hx : pA 0 ∈ mClass N 0 (fixedPt (a 0)) := by simp [pA, mem_mClass_iff, mem_VSet_zero]
    have hy : pB 0 ∈ mClass N 0 (fixedPt (a 0)) := by simp [pB, mem_mClass_iff, mem_VSet_zero]
    have hcl := clique_energy_ge hx hy ha0_ne_hb0 u
    have hmc_eq : mClass N 0 (fixedPt (a 0)) = VSet N 0 := by ext q; simp [mem_mClass_iff]
    rw [sum_mClass_delNbhd_eq, hmc_eq] at hcl
    rw [energy_zero_eq_half_sum]
    linarith [hcl, show (u (pA 0) - u (pB 0)) ^ 2 = (u (pB 0) - u (pA 0)) ^ 2 by ring]
  have hchain_step : ∀ c : ShiftSpace N, (∀ j < m, c j ≠ c (j + 1)) →
      ∀ i ∈ Finset.Icc 1 m,
      let pC : ℕ → ShiftSpace N := fun k ↦ if k = 0 then fixedPt (c 0) else chainPoint c (k - 1)
      (N : ℝ) / 2 * (u (pC (i - 1)) - u (pC i)) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ p ∈ mClass N i (pC i), ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2 := by
    intro c hcdiff i hi pC
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    have hc_ne : c (i - 1) ≠ c i := by
      simpa [Nat.sub_add_cancel hi1] using hcdiff (i - 1) (by omega)
    have hp_i_mem : pC i ∈ VSet N i := by
      dsimp [pC]; rw [ite_eq_right (by omega)]
      rw [show i = i - 1 + 1 by omega]; exact chainPoint_mem_VSet c (i - 1)
    have hp_prev_mem : pC (i - 1) ∈ mClass N i (pC i) := by
      rw [mem_mClass_iff]
      rcases eq_or_lt_of_le hi1 with rfl | hgt
      · refine ⟨VSet_mono (Nat.zero_le 1) (mem_VSet_zero.mpr ⟨c 0, rfl⟩), fun k hk ↦ ?_⟩
        have hk0 : k = 0 := by omega
        subst hk0; simp [pC]
      · have hprev_V : pC (i - 1) ∈ VSet N (i - 1) := by
          dsimp [pC]; rw [ite_eq_right (by omega)]
          rw [show i - 1 = i - 1 - 1 + 1 by omega]; exact chainPoint_mem_VSet c (i - 1 - 1)
        refine ⟨VSet_mono (Nat.sub_le i 1) hprev_V, fun k hk ↦ ?_⟩
        dsimp [pC]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rcases (show k ≤ i - 1 - 1 ∨ k = i - 1 by omega) with hk2 | rfl
        · simp [show k ≤ i - 1 by omega, hk2]
        · rw [chainPoint_apply_of_le c le_rfl, chainPoint_apply_of_gt c (by omega),
            show i - 1 - 1 + 1 = i - 1 by omega]
    have hp_ne : pC (i - 1) ≠ pC i := by
      intro hEq; have hi_coord := congrFun hEq i
      rcases eq_or_lt_of_le hi1 with rfl | hgt
      · have hc01 : c 0 ≠ c 1 := by simpa using hc_ne
        have hp0 : pC 0 1 = c 0 := rfl
        have hp1 : pC 1 1 = c 1 := by simp [pC]
        rw [Nat.sub_self, hp0, hp1] at hi_coord; exact hc01 hi_coord
      · dsimp [pC] at hi_coord; rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hi_coord
        rw [chainPoint_apply_of_gt c (by omega), chainPoint_apply_of_gt c (by omega)] at hi_coord
        rw [show i - 1 - 1 + 1 = i - 1 by omega, show i - 1 + 1 = i by omega] at hi_coord
        exact hc_ne hi_coord
    exact clique_energy_ge hp_prev_mem (mem_mClass_iff.mpr ⟨hp_i_mem, fun _ _ ↦ rfl⟩) hp_ne u
  have ha_diff : ∀ j < m, a j ≠ a (j + 1) := fun j hj ↦
    altSeq_step_ne (by intro h; have := congrArg Fin.val h; norm_num at this) hj
  have hb_diff : ∀ j < m, b j ≠ b (j + 1) := fun j hj ↦
    altSeq_step_ne (by intro h; have := congrArg Fin.val h; norm_num at this) hj
  have hEi : ∀ i ∈ Finset.Icc 1 m,
      (N : ℝ) / 2 * ((u (pA (i - 1)) - u (pA i)) ^ 2 + (u (pB (i - 1)) - u (pB i)) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hdisj : Disjoint (mClass N i (pA i)) (mClass N i (pB i)) := by
      rw [Finset.disjoint_left]; intro q hqA hqB
      have h1 := (mem_mClass_iff.mp hqA).2 0 hi1
      have h2 := (mem_mClass_iff.mp hqB).2 0 hi1
      have hpA0 : pA i 0 = a 0 := by
        dsimp [pA]; rw [ite_eq_right (by omega)]; exact chainPoint_apply_zero a (i - 1)
      have hpB0 : pB i 0 = b 0 := by
        dsimp [pB]; rw [ite_eq_right (by omega)]; exact chainPoint_apply_zero b (i - 1)
      have hEq : (a 0).val = (b 0).val :=
        congrArg Fin.val (hpA0.symm.trans (h1.trans (h2.symm.trans hpB0)))
      rw [ha0, hb0] at hEq; norm_num at hEq
    have hsubU : mClass N i (pA i) ∪ mClass N i (pB i) ⊆ VSet N i :=
      Finset.union_subset (fun q hq ↦ (mem_mClass_iff.mp hq).1)
        (fun q hq ↦ (mem_mClass_iff.mp hq).1)
    have hsplit_V :
        ∑ p ∈ mClass N i (pA i), ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2 +
        ∑ p ∈ mClass N i (pB i), ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2 ≤
        ∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2 := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubU fun p _ _ ↦
        Finset.sum_nonneg fun q _ ↦ sq_nonneg _
    have hclA := hchain_step a ha_diff i hi
    have hclB := hchain_step b hb_diff i hi
    linarith
  have hsum_all :
      (N : ℝ) / 2 * ((u (pB 0) - u (pA 0)) ^ 2 +
        ∑ i ∈ Finset.Icc 1 m, ((u (pA (i - 1)) - u (pA i)) ^ 2 + (u (pB (i - 1)) - u (pB i)) ^ 2)) ≤
      energy N m u := by
    rw [energy_eq_sum_Icc]
    have hIcc_sum :
        (N : ℝ) / 2 * ∑ i ∈ Finset.Icc 1 m,
            ((u (pA (i - 1)) - u (pA i)) ^ 2 + (u (pB (i - 1)) - u (pB i)) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 m,
            ∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ hEi i hi
    linarith
  have htelesc :
      (u (pB 0) - u (pA 0)) +
        ∑ i ∈ Finset.Icc 1 m, ((u (pA (i - 1)) - u (pA i)) + (u (pB i) - u (pB (i - 1)))) =
      u b - u a := by
    have ht : ∀ f : ℕ → ℝ, ∀ k : ℕ,
        ∑ i ∈ Finset.Icc 1 k, (f i - f (i - 1)) = f k - f 0 := by
      intro f k; induction k with
      | zero => simp
      | succ k ih =>
        have hk : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hk, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_one_sub_one]
        ring
    have hA := ht (fun i ↦ u (pA i)) m
    have hB := ht (fun i ↦ u (pB i)) m
    rw [hpA_m] at hA; rw [hpB_m] at hB
    rw [Finset.sum_add_distrib]
    have hA' : ∑ i ∈ Finset.Icc 1 m, (u (pA (i - 1)) - u (pA i)) = -(u a - u (pA 0)) := by
      rw [← hA, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hA', hB]; ring
  have hcs :
      ((u (pB 0) - u (pA 0)) +
        ∑ i ∈ Finset.Icc 1 m, ((u (pA (i - 1)) - u (pA i)) + (u (pB i) - u (pB (i - 1))))) ^ 2 ≤
      (2 * (m : ℝ) + 1) *
        ((u (pB 0) - u (pA 0)) ^ 2 +
          ∑ i ∈ Finset.Icc 1 m,
            ((u (pA (i - 1)) - u (pA i)) ^ 2 + (u (pB (i - 1)) - u (pB i)) ^ 2)) := by
    let S₁ : ℝ := ∑ i ∈ Finset.Icc 1 m, (u (pA (i - 1)) - u (pA i))
    let S₂ : ℝ := ∑ i ∈ Finset.Icc 1 m, (u (pB i) - u (pB (i - 1)))
    have hcs₁ : S₁ ^ 2 ≤ (m : ℝ) * ∑ i ∈ Finset.Icc 1 m, (u (pA (i - 1)) - u (pA i)) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 m)
        (f := fun i ↦ u (pA (i - 1)) - u (pA i))
      simp only [Nat.card_Icc, Nat.add_one_sub_one] at h
      exact h
    have hcs₂ : S₂ ^ 2 ≤ (m : ℝ) * ∑ i ∈ Finset.Icc 1 m, (u (pB (i - 1)) - u (pB i)) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 m)
        (f := fun i ↦ u (pB i) - u (pB (i - 1)))
      simp only [Nat.card_Icc, Nat.add_one_sub_one] at h
      exact h.trans_eq (by congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring)
    have h_quad :
        (2 * (m : ℝ) + 1) * ((u (pB 0) - u (pA 0)) ^ 2 * (m : ℝ) + S₁ ^ 2 + S₂ ^ 2) ≥
        ((u (pB 0) - u (pA 0) + (S₁ + S₂)) ^ 2) * (m : ℝ) := by
      nlinarith [sq_nonneg ((m : ℝ) * (u (pB 0) - u (pA 0)) - S₁),
        sq_nonneg ((m : ℝ) * (u (pB 0) - u (pA 0)) - S₂), sq_nonneg (S₁ - S₂)]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      change (u (pB 0) - u (pA 0) + (S₁ + S₂)) ^ 2 ≤ _
      exact le_of_mul_le_mul_right (by nlinarith [hcs₁, hcs₂, h_quad])
        (Nat.cast_pos.mpr hmpos : (0 : ℝ) < m)
  have hdiff : u b - u a = 1 := by rw [hu0, hu1, sub_zero]
  rw [htelesc, hdiff] at hcs
  have hpos : (0 : ℝ) < 4 * (m : ℝ) + 2 := by positivity
  rw [div_le_iff₀ hpos]; nlinarith [hsum_all, hcs]

/-- Branch potential along the alternating chain from `fixedPt (a 0)` to `a`. -/
noncomputable def altTestBranch {N : ℕ} (m : ℕ) (a x : ShiftSpace N) : ℝ := by
  classical
  exact if h : ∃ r, 1 ≤ r ∧ r ≤ m ∧ x r ≠ a r then
    let r := Nat.find h
    if x r = a (r - 1) then (m : ℝ) - ((r - 1 : ℕ) : ℝ)
    else (m : ℝ) - ((r - 1 : ℕ) : ℝ) - 1 / 2
  else 0

/-- Definitional expansion of `altTestBranch`. -/
theorem altTestBranch_def {N : ℕ} (m : ℕ) (a x : ShiftSpace N) :
    altTestBranch m a x = by
      classical
      exact if h : ∃ r, 1 ≤ r ∧ r ≤ m ∧ x r ≠ a r then
        let r := Nat.find h
        if x r = a (r - 1) then (m : ℝ) - ((r - 1 : ℕ) : ℝ)
        else (m : ℝ) - ((r - 1 : ℕ) : ℝ) - 1 / 2
      else 0 :=
  rfl

/-- Optimal test function separating `altZero hN m` (`0`) and `altOne hN m` (`1`) with exact
Dirichlet energy `N / (4 * m + 2)`. -/
noncomputable def altTestFn {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (x : ShiftSpace N) : ℝ :=
  let a := altZero hN m
  let b := altOne hN m
  let raw : ℝ :=
    if x 0 = a 0 then altTestBranch m a x
    else if x 0 = b 0 then 2 * (m : ℝ) + 1 - altTestBranch m b x
    else (m : ℝ) + 1 / 2
  raw / (2 * (m : ℝ) + 1)

/-- Definitional expansion of `altTestFn`. -/
theorem altTestFn_def {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (x : ShiftSpace N) :
    altTestFn hN m x =
      (if x 0 = altZero hN m 0 then altTestBranch m (altZero hN m) x
      else if x 0 = altOne hN m 0 then 2 * (m : ℝ) + 1 - altTestBranch m (altOne hN m) x
      else (m : ℝ) + 1 / 2) / (2 * (m : ℝ) + 1) :=
  rfl

/-- `altTestFn hN m (altZero hN m) = 0`. -/
theorem altTestFn_altZero {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    altTestFn hN m (altZero hN m) = 0 := by
  classical
  dsimp [altTestFn, altTestBranch]
  rw [ite_eq_left rfl, dite_eq_right]
  · simp
  · rintro ⟨r, _, _, hne⟩; exact hne rfl

/-- `altTestFn hN m (altOne hN m) = 1`. -/
theorem altTestFn_altOne {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    altTestFn hN m (altOne hN m) = 1 := by
  classical
  dsimp [altTestFn, altTestBranch]
  have hne : altOne hN m 0 ≠ altZero hN m 0 := by
    dsimp [altOne, altZero, altSeq]; rcases Nat.eq_zero_or_pos m with rfl | hm <;> simp [*]
  rw [ite_eq_right hne, ite_eq_left rfl, dite_eq_right]
  · have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]; ring
  · rintro ⟨r, _, _, hr⟩; exact hr rfl

/-- `altTestFn hN m` is locally constant on cylinders of length `m + 1`. -/
theorem altTestFn_locally_constant {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    ∀ x y : ShiftSpace N, (∀ i < m + 1, x i = y i) →
      altTestFn hN m x = altTestFn hN m y := by
  classical
  intro x y hxy
  have h0 : x 0 = y 0 := hxy 0 (Nat.succ_pos m)
  have hbr : ∀ a : ShiftSpace N, altTestBranch m a x = altTestBranch m a y := by
    intro a; dsimp [altTestBranch]
    have hiff : (∃ r, 1 ≤ r ∧ r ≤ m ∧ x r ≠ a r) ↔
        (∃ r, 1 ≤ r ∧ r ≤ m ∧ y r ≠ a r) :=
      ⟨fun ⟨r, hr1, hr2, hne⟩ ↦ ⟨r, hr1, hr2, (hxy r (by omega)).symm ▸ hne⟩,
        fun ⟨r, hr1, hr2, hne⟩ ↦ ⟨r, hr1, hr2, (hxy r (by omega)) ▸ hne⟩⟩
    by_cases h₁ : ∃ r, 1 ≤ r ∧ r ≤ m ∧ x r ≠ a r
    · have h₂ := hiff.mp h₁
      rw [dite_eq_left h₁, dite_eq_left h₂]
      have hfind : Nat.find h₁ = Nat.find h₂ := by
        apply Nat.find_congr'
        intro r
        exact ⟨fun ⟨h1, h2, hne⟩ ↦ ⟨h1, h2, (hxy r (by omega)).symm ▸ hne⟩,
          fun ⟨h1, h2, hne⟩ ↦ ⟨h1, h2, (hxy r (by omega)) ▸ hne⟩⟩
      have hr : Nat.find h₁ ≤ m := (Nat.find_spec h₁).2.1
      rw [hfind, hxy (Nat.find h₂) (by omega)]
    · rw [dite_eq_right h₁, dite_eq_right (fun h ↦ h₁ (hiff.mpr h))]
  dsimp [altTestFn]
  rw [h0, hbr (altZero hN m), hbr (altOne hN m)]

/-- Clique energy identity for a clique of size `N` where one vertex has value `v₀`,
one vertex has value `v₀ + 1`, and the remaining `N - 2` vertices have value `v₀ + 1 / 2`. -/
theorem clique_energy_eq_half_N {α : Type*} (C : Finset α)
    {x₀ x₁ : α} (hx₀ : x₀ ∈ C) (hx₁ : x₁ ∈ C) (hne : x₀ ≠ x₁)
    (f : α → ℝ) (v₀ : ℝ) (hf₀ : f x₀ = v₀) (hf₁ : f x₁ = v₀ + 1)
    (hmid : ∀ z ∈ C, z ≠ x₀ → z ≠ x₁ → f z = v₀ + 1 / 2) :
    (1 / 2 : ℝ) * ∑ p ∈ C, ∑ q ∈ C, (f p - f q) ^ 2 = (C.card : ℝ) / 2 := by
  classical
  have hx₁' : x₁ ∈ C.erase x₀ := Finset.mem_erase.mpr ⟨hne.symm, hx₁⟩
  have hcard_er : ((C.erase x₀).erase x₁).card = C.card - 2 := by
    rw [Finset.card_erase_of_mem hx₁', Finset.card_erase_of_mem hx₀]; omega
  have hC2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨x₀, hx₀, x₁, hx₁, hne⟩
  have hsum_row : ∀ p ∈ C, ∑ q ∈ C, (f p - f q) ^ 2 =
      if p = x₀ ∨ p = x₁ then ((C.card : ℝ) - 2) / 4 + 1 else 1 / 2 := by
    intro p hp
    have hsplit : ∑ q ∈ C, (f p - f q) ^ 2 =
        (f p - f x₀) ^ 2 + (f p - f x₁) ^ 2 +
          ∑ q ∈ (C.erase x₀).erase x₁, (f p - f q) ^ 2 := by
      have h1 := Finset.add_sum_erase C (fun q ↦ (f p - f q) ^ 2) hx₀
      have h2 := Finset.add_sum_erase (C.erase x₀) (fun q ↦ (f p - f q) ^ 2) hx₁'
      linarith
    have hrem : ∑ q ∈ (C.erase x₀).erase x₁, (f p - f q) ^ 2 =
        ((C.card : ℝ) - 2) * (f p - (v₀ + 1 / 2)) ^ 2 := by
      have hcongr : ∑ q ∈ (C.erase x₀).erase x₁, (f p - f q) ^ 2 =
          ∑ _q ∈ (C.erase x₀).erase x₁, (f p - (v₀ + 1 / 2)) ^ 2 :=
        Finset.sum_congr rfl fun q hq ↦ by
          rw [hmid q (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
            (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 (Finset.mem_erase.mp hq).1]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_er, Nat.cast_sub hC2]; norm_num
    rw [hsplit, hrem]
    by_cases hp0 : p = x₀
    · subst hp0; rw [ite_eq_left (Or.inl rfl), hf₀, hf₁]; ring
    · by_cases hp1 : p = x₁
      · subst hp1; rw [ite_eq_left (Or.inr rfl), hf₀, hf₁]; ring
      · rw [ite_eq_right (by tauto), hf₀, hf₁, hmid p hp hp0 hp1]; ring
  rw [Finset.sum_congr rfl hsum_row]
  let g : α → ℝ := fun p ↦ if p = x₀ ∨ p = x₁ then ((C.card : ℝ) - 2) / 4 + 1 else 1 / 2
  have h1 := Finset.add_sum_erase C g hx₀
  have h2 := Finset.add_sum_erase (C.erase x₀) g hx₁'
  have hrem : ∑ p ∈ (C.erase x₀).erase x₁, g p = ((C.card : ℝ) - 2) * (1 / 2) := by
    have hcongr : ∑ p ∈ (C.erase x₀).erase x₁, g p =
        ∑ _p ∈ (C.erase x₀).erase x₁, (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun p hp ↦ ite_eq_right (by
        push Not; exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1,
          (Finset.mem_erase.mp hp).1⟩)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_er, Nat.cast_sub hC2]; norm_num
  have hg0 : g x₀ = ((C.card : ℝ) - 2) / 4 + 1 := ite_eq_left (Or.inl rfl)
  have hg1 : g x₁ = ((C.card : ℝ) - 2) / 4 + 1 := ite_eq_left (Or.inr rfl)
  linarith

/-- Exact energy of `altTestFn hN m`: `energy N m (altTestFn hN m) = N / (4 * m + 2)`. -/
theorem energy_altTestFn_eq {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    energy N m (altTestFn hN m) = (N : ℝ) / (4 * (m : ℝ) + 2) := by
  classical
  let a := altZero hN m
  let b := altOne hN m
  let u := altTestFn hN m
  let raw : ShiftSpace N → ℝ := fun x ↦
    if x 0 = a 0 then altTestBranch m a x
    else if x 0 = b 0 then 2 * (m : ℝ) + 1 - altTestBranch m b x
    else (m : ℝ) + 1 / 2
  have ha0 : a 0 = ⟨0, by omega⟩ := by
    dsimp [a, altZero, altSeq]; rcases Nat.eq_zero_or_pos m with rfl | hm <;> simp [*]
  have hb0 : b 0 = ⟨1, by omega⟩ := by
    dsimp [b, altOne, altSeq]; rcases Nat.eq_zero_or_pos m with rfl | hm <;> simp [*]
  have ha0_ne_hb0 : a 0 ≠ b 0 := by
    rw [ha0, hb0]; intro h; have := congrArg Fin.val h; norm_num at this
  have hraw0 : energy N 0 raw = (N : ℝ) / 2 := by
    rw [energy_zero_eq_half_sum N raw]
    have hx₀ : fixedPt (a 0) ∈ VSet N 0 := mem_VSet_zero.mpr ⟨a 0, rfl⟩
    have hx₁ : fixedPt (b 0) ∈ VSet N 0 := mem_VSet_zero.mpr ⟨b 0, rfl⟩
    have hfx_ne : fixedPt (a 0) ≠ fixedPt (b 0) := fun h ↦ ha0_ne_hb0 (congrFun h 0)
    have hbr_V0 : ∀ (c : ShiftSpace N), (1 ≤ m → c 0 ≠ c 1) → ∀ l : Fin N,
        c 0 = l → altTestBranch m c (fixedPt l) = (m : ℝ) := by
      intro c h01 l hl
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · dsimp only [altTestBranch]; rw [dite_eq_right]
        · simp
        · rintro ⟨r, hr1, hr0, _⟩; omega
      · dsimp only [altTestBranch]
        have hne_l : fixedPt l 1 ≠ c 1 := by simpa [hl] using h01 hm1
        have hex : ∃ r, 1 ≤ r ∧ r ≤ m ∧ fixedPt l r ≠ c r := ⟨1, le_rfl, hm1, hne_l⟩
        rw [dite_eq_left hex]
        have hr1 : Nat.find hex = 1 :=
          le_antisymm (Nat.find_min' hex ⟨le_rfl, hm1, hne_l⟩) (Nat.find_spec hex).1
        rw [hr1, Nat.sub_self, ite_eq_left (by simp [hl])]; simp
    have hf0 : raw (fixedPt (a 0)) = (m : ℝ) := by
      dsimp only [raw]; rw [ite_eq_left (by simp : fixedPt (a 0) 0 = a 0)]
      exact hbr_V0 a (fun hm1 ↦ altSeq_step_ne
        (by intro h; have := congrArg Fin.val h; norm_num at this) hm1) (a 0) rfl
    have hf1 : raw (fixedPt (b 0)) = (m : ℝ) + 1 := by
      dsimp only [raw]
      rw [ite_eq_right (by simpa using ha0_ne_hb0.symm : fixedPt (b 0) 0 ≠ a 0),
        ite_eq_left (by simp : fixedPt (b 0) 0 = b 0), hbr_V0 b (fun hm1 ↦ altSeq_step_ne
          (by intro h; have := congrArg Fin.val h; norm_num at this) hm1) (b 0) rfl]
      ring
    have hmid : ∀ z ∈ VSet N 0, z ≠ fixedPt (a 0) → z ≠ fixedPt (b 0) →
        raw z = (m : ℝ) + 1 / 2 := by
      intro z hz hza hzb; obtain ⟨l, rfl⟩ := mem_VSet_zero.mp hz; dsimp only [raw]
      rw [ite_eq_right (fun h : fixedPt l 0 = a 0 ↦ hza (congrArg fixedPt (by simpa using h))),
        ite_eq_right (fun h : fixedPt l 0 = b 0 ↦ hzb (congrArg fixedPt (by simpa using h)))]
    have hcl := clique_energy_eq_half_N (VSet N 0) hx₀ hx₁ hfx_ne raw (m : ℝ) hf0 hf1 hmid
    rw [card_VSet, pow_one] at hcl; exact hcl
  have hu_raw : ∀ x : ShiftSpace N, u x = raw x / (2 * (m : ℝ) + 1) := fun _ ↦ rfl
  have hscale : energy N m u = energy N m raw / (2 * (m : ℝ) + 1) ^ 2 := by
    rw [energy_eq_sum, energy_eq_sum]
    have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hsum_pt :
        ∑ p ∈ VSet N m, ∑ q ∈ VSet N m, HMat N m p q * (u p - u q) * (u p - u q) =
        ∑ p ∈ VSet N m, ∑ q ∈ VSet N m,
          (HMat N m p q * (raw p - raw q) * (raw p - raw q) / (2 * (m : ℝ) + 1) ^ 2) :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [hu_raw p, hu_raw q]; field_simp [hpos]
    rw [hsum_pt]; simp_rw [← Finset.sum_div]; ring
  have hraw_lvl : ∀ i ∈ Finset.Icc 1 m,
      (1 / 2 : ℝ) * ∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (raw p - raw q) ^ 2 = (N : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    have ha_ne_b_cls : Disjoint (mClass N i a) (mClass N i b) := by
      rw [Finset.disjoint_left]; intro q hqA hqB
      exact ha0_ne_hb0 ((mem_mClass_iff.mp hqA).2 0 hi1 |>.trans
        ((mem_mClass_iff.mp hqB).2 0 hi1).symm)
    have hother_br : ∀ c : ShiftSpace N, ∀ p ∈ VSet N i, p ∉ mClass N i c → p 0 = c 0 →
        ∀ q ∈ delNbhd N i p, altTestBranch m c p = altTestBranch m c q := by
      intro c p hp hpC hpc0 q hq
      have hrel := (mem_delNbhd_iff.mp hq).2.2
      have hne_idx : ∃ j < i, p j ≠ c j := by
        by_contra! hall; exact hpC (mem_mClass_iff.mpr ⟨hp, fun j hj ↦ (hall j hj).symm⟩)
      dsimp [altTestBranch]
      obtain ⟨j, hj, hne⟩ := hne_idx
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun hz ↦ hne (hz ▸ hpc0)
      have hp_ex : ∃ r, 1 ≤ r ∧ r ≤ m ∧ p r ≠ c r := ⟨j, hj1, hj.le.trans him, hne⟩
      have hq_ex : ∃ r, 1 ≤ r ∧ r ≤ m ∧ q r ≠ c r :=
        ⟨j, hj1, hj.le.trans him, (hrel j hj).symm ▸ hne⟩
      rw [dite_eq_left hp_ex, dite_eq_left hq_ex]
      have hr_lt : Nat.find hp_ex < i :=
        lt_of_le_of_lt (Nat.find_min' hp_ex ⟨hj1, hj.le.trans him, hne⟩) hj
      have hfind : Nat.find hp_ex = Nat.find hq_ex := by
        apply le_antisymm
        · apply Nat.find_min' hp_ex
          have hsp := Nat.find_spec hq_ex
          by_cases hlt : Nat.find hq_ex < i
          · exact ⟨hsp.1, hsp.2.1, (hrel _ hlt) ▸ hsp.2.2⟩
          · exact absurd (Nat.find_min' hq_ex ⟨(Nat.find_spec hp_ex).1, (Nat.find_spec hp_ex).2.1,
              (hrel _ hr_lt).symm ▸ (Nat.find_spec hp_ex).2.2⟩) (by omega)
        · apply Nat.find_min' hq_ex
          exact ⟨(Nat.find_spec hp_ex).1, (Nat.find_spec hp_ex).2.1,
            (hrel _ hr_lt).symm ▸ (Nat.find_spec hp_ex).2.2⟩
      rw [← hfind, hrel _ hr_lt]
    have hother : ∀ p ∈ VSet N i, p ∉ mClass N i a → p ∉ mClass N i b →
        ∀ q ∈ delNbhd N i p, raw p = raw q := by
      intro p hp hpA hpB q hq
      have h0 : p 0 = q 0 := (mem_delNbhd_iff.mp hq).2.2 0 hi1
      by_cases hpa0 : p 0 = a 0
      · dsimp [raw]; rw [ite_eq_left hpa0, ite_eq_left (h0.symm.trans hpa0)]
        exact hother_br a p hp hpA hpa0 q hq
      · by_cases hpb0 : p 0 = b 0
        · dsimp [raw]
          rw [ite_eq_right hpa0, ite_eq_right (fun h ↦ hpa0 (h0.trans h)),
            ite_eq_left hpb0, ite_eq_left (h0.symm.trans hpb0),
            hother_br b p hp hpB hpb0 q hq]
        · dsimp [raw]
          rw [ite_eq_right hpa0, ite_eq_right hpb0, ite_eq_right (fun h ↦ hpa0 (h0.trans h)),
            ite_eq_right (fun h ↦ hpb0 (h0.trans h))]
    have hsplit_sum :
        ∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (raw p - raw q) ^ 2 =
        ∑ p ∈ mClass N i a, ∑ q ∈ delNbhd N i p, (raw p - raw q) ^ 2 +
        ∑ p ∈ mClass N i b, ∑ q ∈ delNbhd N i p, (raw p - raw q) ^ 2 := by
      have hsub : mClass N i a ∪ mClass N i b ⊆ VSet N i :=
        Finset.union_subset (fun p hp ↦ (mem_mClass_iff.mp hp).1)
          (fun p hp ↦ (mem_mClass_iff.mp hp).1)
      rw [← Finset.sum_union ha_ne_b_cls, ← Finset.sum_sdiff hsub]
      have hrem_zero : ∑ p ∈ VSet N i \ (mClass N i a ∪ mClass N i b),
          ∑ q ∈ delNbhd N i p, (raw p - raw q) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hp
        rw [hother p hp.1 hp.2.1 hp.2.2 q hq, sub_self, sq, zero_mul]
      rw [hrem_zero, zero_add]
    have hcl_gen : ∀ (c : ShiftSpace N), (∀ j < m, c j ≠ c (j + 1)) →
        (∀ p ∈ mClass N i c, ∀ l : Fin N, p = mClassPoint i c l →
          altTestBranch m c p =
            if l = c i then (m : ℝ) - (i : ℝ)
            else if l = c (i - 1) then (m : ℝ) - ((i - 1 : ℕ) : ℝ)
            else (m : ℝ) - ((i - 1 : ℕ) : ℝ) - 1 / 2) := by
      intro c hcdiff p hp l hpl; subst hpl
      have hpref : ∀ r, 1 ≤ r → r < i → mClassPoint i c l r = c r :=
        fun r _ hr ↦ mClassPoint_apply_of_lt i c l hr
      have hpi : ∀ k ≥ i, mClassPoint i c l k = l :=
        fun k hk ↦ mClassPoint_apply_of_ge i c l hk
      dsimp [altTestBranch]
      by_cases hl_ci : l = c i
      · subst hl_ci
        by_cases him_eq : i = m
        · subst him_eq; rw [dite_eq_right]
          · simp
          · rintro ⟨r, hr1, hrm, hne⟩
            rcases lt_or_eq_of_le hrm with hlt | rfl
            · exact hne (hpref r hr1 hlt)
            · exact hne (hpi _ le_rfl)
        · have him_lt : i < m := lt_of_le_of_ne him him_eq
          have hne_i1 : mClassPoint i c (c i) (i + 1) ≠ c (i + 1) := by
            rw [hpi (i + 1) (by omega)]; exact hcdiff i him_lt
          have hex : ∃ r, 1 ≤ r ∧ r ≤ m ∧ mClassPoint i c (c i) r ≠ c r :=
            ⟨i + 1, by omega, by omega, hne_i1⟩
          rw [dite_eq_left hex]
          have hfind : Nat.find hex = i + 1 := by
            apply le_antisymm
            · exact Nat.find_min' hex ⟨by omega, by omega, hne_i1⟩
            · by_contra! hlt; have hsp := Nat.find_spec hex
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
              · exact hsp.2.2 (hpref _ hsp.1 hlt')
              · exact absurd (hsp.2.2) (not_not.mpr (by rw [heq]; exact hpi i le_rfl))
          rw [hfind, Nat.add_one_sub_one, ite_eq_left (hpi (i + 1) (by omega)), ite_eq_left rfl]
      · have hex : ∃ r, 1 ≤ r ∧ r ≤ m ∧ mClassPoint i c l r ≠ c r :=
          ⟨i, hi1, him, by rw [hpi i le_rfl]; exact hl_ci⟩
        rw [dite_eq_left hex]
        have hfind : Nat.find hex = i := by
          apply le_antisymm
          · exact Nat.find_min' hex ⟨hi1, him, by rw [hpi i le_rfl]; exact hl_ci⟩
          · by_contra! hlt; exact (Nat.find_spec hex).2.2 (hpref _ (Nat.find_spec hex).1 hlt)
        rw [hfind, ite_eq_right hl_ci, hpi i le_rfl]
    have ha_diff : ∀ j < m, a j ≠ a (j + 1) := fun j hj ↦
      altSeq_step_ne (by intro h; have := congrArg Fin.val h; norm_num at this) hj
    have hb_diff : ∀ j < m, b j ≠ b (j + 1) := fun j hj ↦
      altSeq_step_ne (by intro h; have := congrArg Fin.val h; norm_num at this) hj
    have hsum_A :
        (1 / 2 : ℝ) * ∑ p ∈ mClass N i a, ∑ q ∈ delNbhd N i p, (raw p - raw q) ^ 2 =
          (N : ℝ) / 2 := by
      rw [sum_mClass_delNbhd_eq]
      have hx₀ : mClassPoint i a (a i) ∈ mClass N i a := mClassPoint_mem_mClass i a (a i)
      have hx₁ : mClassPoint i a (a (i - 1)) ∈ mClass N i a :=
        mClassPoint_mem_mClass i a (a (i - 1))
      have ha_step_ne : a (i - 1) ≠ a i := by
        simpa [Nat.sub_add_cancel hi1] using ha_diff (i - 1) (by omega)
      have hne : mClassPoint i a (a i) ≠ mClassPoint i a (a (i - 1)) := fun h ↦
        ha_step_ne.symm (by simpa using congrFun h i)
      have hval : ∀ z ∈ mClass N i a, raw z = altTestBranch m a z := fun z hz ↦ by
        dsimp [raw]; rw [ite_eq_left ((mem_mClass_iff.mp hz).2 0 hi1).symm]
      have hf₀ : raw (mClassPoint i a (a i)) = (m : ℝ) - (i : ℝ) := by
        rw [hval _ hx₀, hcl_gen a ha_diff _ hx₀ (a i) rfl, ite_eq_left rfl]
      have hf₁ : raw (mClassPoint i a (a (i - 1))) = ((m : ℝ) - (i : ℝ)) + 1 := by
        rw [hval _ hx₁, hcl_gen a ha_diff _ hx₁ (a (i - 1)) rfl,
          ite_eq_right ha_step_ne, ite_eq_left rfl, Nat.cast_sub hi1]; norm_num; ring
      have hmid : ∀ z ∈ mClass N i a, z ≠ mClassPoint i a (a i) →
          z ≠ mClassPoint i a (a (i - 1)) → raw z = ((m : ℝ) - (i : ℝ)) + 1 / 2 := by
        intro z hz hzi hzp; have hz_eq := eq_mClassPoint_of_mem_mClass hz
        rw [hval _ hz, hcl_gen a ha_diff _ hz (z i) hz_eq,
          ite_eq_right (fun h ↦ hzi (hz_eq.trans (congrArg (mClassPoint i a) h))),
          ite_eq_right (fun h ↦ hzp (hz_eq.trans (congrArg (mClassPoint i a) h))),
          Nat.cast_sub hi1]; norm_num; ring
      have hcl := clique_energy_eq_half_N (mClass N i a) hx₀ hx₁ hne raw ((m : ℝ) - (i : ℝ))
        hf₀ hf₁ hmid
      rw [card_mClass] at hcl; exact hcl
    have hsum_B :
        (1 / 2 : ℝ) * ∑ p ∈ mClass N i b, ∑ q ∈ delNbhd N i p, (raw p - raw q) ^ 2 =
          (N : ℝ) / 2 := by
      rw [sum_mClass_delNbhd_eq]
      have hx₀ : mClassPoint i b (b (i - 1)) ∈ mClass N i b :=
        mClassPoint_mem_mClass i b (b (i - 1))
      have hx₁ : mClassPoint i b (b i) ∈ mClass N i b := mClassPoint_mem_mClass i b (b i)
      have hb_step_ne : b (i - 1) ≠ b i := by
        simpa [Nat.sub_add_cancel hi1] using hb_diff (i - 1) (by omega)
      have hne : mClassPoint i b (b (i - 1)) ≠ mClassPoint i b (b i) := fun h ↦
        hb_step_ne (by simpa using congrFun h i)
      have hval : ∀ z ∈ mClass N i b, raw z = 2 * (m : ℝ) + 1 - altTestBranch m b z :=
        fun z hz ↦ by
          have hz0 : z 0 = b 0 := ((mem_mClass_iff.mp hz).2 0 hi1).symm
          dsimp [raw]
          rw [ite_eq_right (fun h : z 0 = a 0 ↦ ha0_ne_hb0 (h.symm.trans hz0)), ite_eq_left hz0]
      have hf₀ : raw (mClassPoint i b (b (i - 1))) = (m : ℝ) + (i : ℝ) := by
        rw [hval _ hx₀, hcl_gen b hb_diff _ hx₀ (b (i - 1)) rfl,
          ite_eq_right hb_step_ne, ite_eq_left rfl, Nat.cast_sub hi1]; norm_num; ring
      have hf₁ : raw (mClassPoint i b (b i)) = ((m : ℝ) + (i : ℝ)) + 1 := by
        rw [hval _ hx₁, hcl_gen b hb_diff _ hx₁ (b i) rfl, ite_eq_left rfl]; ring
      have hmid : ∀ z ∈ mClass N i b, z ≠ mClassPoint i b (b (i - 1)) →
          z ≠ mClassPoint i b (b i) → raw z = ((m : ℝ) + (i : ℝ)) + 1 / 2 := by
        intro z hz hzp hzi; have hz_eq := eq_mClassPoint_of_mem_mClass hz
        rw [hval _ hz, hcl_gen b hb_diff _ hz (z i) hz_eq,
          ite_eq_right (fun h ↦ hzi (hz_eq.trans (congrArg (mClassPoint i b) h))),
          ite_eq_right (fun h ↦ hzp (hz_eq.trans (congrArg (mClassPoint i b) h))),
          Nat.cast_sub hi1]; norm_num; ring
      have hcl := clique_energy_eq_half_N (mClass N i b) hx₀ hx₁ hne raw ((m : ℝ) + (i : ℝ))
        hf₀ hf₁ hmid
      rw [card_mClass] at hcl; exact hcl
    linarith [hsplit_sum, hsum_A, hsum_B]
  have hraw_m : energy N m raw = (N : ℝ) * ((m : ℝ) + 1 / 2) := by
    rw [energy_eq_sum_Icc, hraw0, Finset.mul_sum,
      Finset.sum_congr rfl fun i hi ↦ hraw_lvl i hi, Finset.sum_const, Nat.card_Icc,
      Nat.add_one_sub_one, nsmul_eq_mul]
    ring
  rw [hscale, hraw_m]
  have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- Exact Dirichlet energy of `altTestFn hN m`:
`dirichletEnergy N (altTestFn hN m) = ENNReal.ofReal (N / (4 * m + 2))`. -/
theorem dirichletEnergy_altTestFn_eq {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    dirichletEnergy N (altTestFn hN m) = ENNReal.ofReal ((N : ℝ) / (4 * (m : ℝ) + 2)) := by
  rw [dirichletEnergy_def]
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · rcases le_total n m with hnm | hmn
    · exact ENNReal.ofReal_le_ofReal ((energy_mono hnm (altTestFn hN m)).trans
        (energy_altTestFn_eq hN m).le)
    · rw [energy_eq_of_locally_constant (altTestFn_locally_constant hN m) n hmn,
        energy_altTestFn_eq hN m]
  · rw [← energy_altTestFn_eq hN m]
    exact le_iSup (fun n ↦ ENNReal.ofReal (energy N n (altTestFn hN m))) m

/-- Exact value of the effective resistance between `altZero hN m` and `altOne hN m`:
`effResMetric N (altZero hN m) (altOne hN m) = ENNReal.ofReal ((4 * m + 2) / N)`. -/
theorem effResMetric_altZero_altOne {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    effResMetric N (altZero hN m) (altOne hN m) =
      ENNReal.ofReal ((4 * (m : ℝ) + 2) / N) := by
  have hdom : altTestFn hN m ∈ domEnergy N :=
    ⟨continuous_of_locally_constant (altTestFn_locally_constant hN m),
      (dirichletEnergy_altTestFn_eq hN m).symm ▸ ENNReal.ofReal_lt_top⟩
  have heff : effRes N (altZero hN m) (altOne hN m) =
      ENNReal.ofReal ((N : ℝ) / (4 * (m : ℝ) + 2)) := by
    rw [effRes]
    refine le_antisymm ?_ ?_
    · refine iInf_le_of_le (altTestFn hN m)
        (iInf_le_of_le ⟨hdom, altTestFn_altZero hN m, altTestFn_altOne hN m⟩
          (dirichletEnergy_altTestFn_eq hN m).le)
    · refine le_iInf fun u ↦ le_iInf fun ⟨_, hu0, hu1⟩ ↦ ?_
      exact (ENNReal.ofReal_le_ofReal (div_le_energy_of_alt hN m hu0 hu1)).trans
        (le_iSup (fun n ↦ ENNReal.ofReal (energy N n u)) m)
  rw [effResMetric, heff, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]

/-- Unboundedness of `VStar N` with respect to the effective resistance metric:
for any `N ≥ 2` and any bound `C : ℝ`, there exist `a, b ∈ VStar N` with
`ENNReal.ofReal C < effResMetric N a b`. -/
theorem exists_effResMetric_gt_VStar {N : ℕ} (hN : 2 ≤ N) (C : ℝ) :
    ∃ a ∈ VStar N, ∃ b ∈ VStar N, ENNReal.ofReal C < effResMetric N a b := by
  obtain ⟨m, hm⟩ := exists_nat_gt (C * (N : ℝ) / 4)
  refine ⟨altZero hN (m + 1), mem_VStar_iff.mpr ⟨m + 1, VNew_subset_VSet N (m + 1)
    (altZero_mem_VNew hN (Nat.succ_pos m))⟩,
    altOne hN (m + 1), mem_VStar_iff.mpr ⟨m + 1, VNew_subset_VSet N (m + 1)
    (altOne_mem_VNew hN (Nat.succ_pos m))⟩, ?_⟩
  rw [effResMetric_altZero_altOne hN (m + 1), ENNReal.ofReal_lt_ofReal_iff (by positivity),
    lt_div_iff₀ (by positivity)]
  push_cast
  linarith [hm]

end EffectiveResistance

end Papers.arxiv_1907_09139
