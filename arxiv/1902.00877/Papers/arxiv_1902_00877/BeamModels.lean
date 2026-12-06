module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vittorio Latorre, "Topology Optimization with Bilevel Knapsack: An Efficient 51 Lines MATLAB Code",
arXiv:1902.00877 (v1), https://arxiv.org/abs/1902.00877v1. Original paper copyright (c) 2019
Vittorio Latorre, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1902_00877.ElasticDiscretization
public import Papers.arxiv_1902_00877.UnitKnapsack

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Two-Dimensional Benchmark Beam Models and Vertical Reflection Symmetry

Concrete 2D finite-element boundary value problems, stiffness coercivity theorems, and vertical
reflection symmetry analysis for Vittorio Latorre, *"Topology Optimization with Bilevel Knapsack:
An Efficient 51 Lines MATLAB Code"*, `arXiv:1902.00877v1`: 2D cantilever beam boundary conditions,
load, stiffness coercivity, vertical reflection intertwining, even/odd-`nely` load parity,
even-`nely` odd-budget symmetry obstruction, and half-domain reflection; and half-MBB boundary
conditions, load, discrete rigid-motion elimination, and coercivity.

## Main declarations

- **2D cantilever & symmetry**: `Papers.arxiv_1902_00877.nodeDof2DEquiv`,
  `Papers.arxiv_1902_00877.cantileverFixedDofs2D`,
  `Papers.arxiv_1902_00877.card_cantileverFixedDofs2D`,
  `Papers.arxiv_1902_00877.cantileverLoadNodeY`,
  `Papers.arxiv_1902_00877.cantileverLoadNodeY_one_based`,
  `Papers.arxiv_1902_00877.cantileverLoadDof2D`,
  `Papers.arxiv_1902_00877.cantileverLoadDof2D_one_based`,
  `Papers.arxiv_1902_00877.cantileverLoad2D`,
  `Papers.arxiv_1902_00877.cantileverLoadDof2D_notMem_cantileverFixedDofs2D`,
  `Papers.arxiv_1902_00877.exists_admissible_dotProduct_cantileverLoad2D_ne_zero`,
  `Papers.arxiv_1902_00877.pos_quad_cantilever2D`, `Papers.arxiv_1902_00877.reflectElemY`,
  `Papers.arxiv_1902_00877.reflectDofPerm2D`, `Papers.arxiv_1902_00877.reflectDofSigned2D`,
  `Papers.arxiv_1902_00877.reflectDofSigned2D_transpose`,
  `Papers.arxiv_1902_00877.reflectDofSigned2D_mul_self`,
  `Papers.arxiv_1902_00877.q1LocalToGlobal2D_reflectElemY_mul_reflectDofSigned2D`,
  `Papers.arxiv_1902_00877.reflectDofSigned2D_conj_assembledStiffness`,
  `Papers.arxiv_1902_00877.elemStrainEnergy_reflectElemY_of_mulVec_eq_neg`,
  `Papers.arxiv_1902_00877.reflectDofSigned2D_mulVec_cantileverLoad2D_of_even`,
  `Papers.arxiv_1902_00877.reflectDofSigned2D_mulVec_cantileverLoad2D_ne_neg_of_odd`,
  `Papers.arxiv_1902_00877.even_card_solidSupport_of_reflectElemY`,
  `Papers.arxiv_1902_00877.not_forall_reflectElemY_eq_of_odd_card_solidSupport`,
  `Papers.arxiv_1902_00877.cantileverFig2_iter2_budget_odd`,
  `Papers.arxiv_1902_00877.symmetrizeDesignY`,
  `Papers.arxiv_1902_00877.symmetrizeDesignY_reflectElemY`,
  `Papers.arxiv_1902_00877.isBinaryVec_symmetrizeDesignY`.
- **Half-MBB beam**: `Papers.arxiv_1902_00877.mbbRollerDof2D`,
  `Papers.arxiv_1902_00877.mbbFixedDofs2D`, `Papers.arxiv_1902_00877.card_mbbFixedDofs2D`,
  `Papers.arxiv_1902_00877.mbbLoadDof2D`, `Papers.arxiv_1902_00877.mbbLoad2D`,
  `Papers.arxiv_1902_00877.mbbLoadDof2D_notMem_mbbFixedDofs2D`,
  `Papers.arxiv_1902_00877.exists_admissible_dotProduct_mbbLoad2D_ne_zero`,
  `Papers.arxiv_1902_00877.eq_zero_of_mbbFixedDofs2D_of_forall_q1StrainEnergy_zero`,
  `Papers.arxiv_1902_00877.pos_quad_mbb2D`.

## Source correspondence

- `TOSSE1.tex` (`arXiv:1902.00877v1`): Section 4 (Figure 1(a)–(b), Table 1, lines 201–225) and
  Section 5.1 (Table 4, Figure 2, lines 372–428).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1902_00877

open Matrix MeasureTheory

/-! ### Global 2D Nodal DOF Equivalence -/

section DofEquiv2D

/-- Canonical bijection between `((Fin (nelx + 1) × Fin (nely + 1)) × Fin 2)` and global 2D nodal
DOFs `Fin (dofCount2D nelx nely)` induced by `nodeDof2D`. -/
def nodeDof2DEquiv (nelx nely : ℕ) :
    ((Fin (nelx + 1) × Fin (nely + 1)) × Fin 2) ≃ Fin (dofCount2D nelx nely) where
  toFun p := nodeDof2D nelx nely p.1 p.2
  invFun g :=
    have hg : g.val < 2 * (nelx + 1) * (nely + 1) := by rw [← dofCount2D_def]; exact g.isLt
    have hg_lt : g.val / 2 < (nelx + 1) * (nely + 1) :=
      (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by nlinarith)
    ((⟨(g.val / 2) / (nely + 1), (Nat.div_lt_iff_lt_mul (by positivity)).mpr hg_lt⟩,
      ⟨(g.val / 2) % (nely + 1), Nat.mod_lt _ (by positivity)⟩),
      ⟨g.val % 2, Nat.mod_lt _ (by positivity)⟩)
  left_inv p := by
    rcases p with ⟨⟨nx, ny⟩, dir⟩
    have hny := ny.isLt; have hdir := dir.isLt
    have hval := nodeDof2D_val nelx nely (nx, ny) dir
    have hdiv2 : (2 * (nx.val * (nely + 1) + ny.val) + dir.val) / 2 =
        nx.val * (nely + 1) + ny.val := by omega
    have hmod2 : (2 * (nx.val * (nely + 1) + ny.val) + dir.val) % 2 = dir.val := by omega
    have h1 : nx.val * (nely + 1) + ny.val = ny.val + (nely + 1) * nx.val := by ring
    have hdivY : (nx.val * (nely + 1) + ny.val) / (nely + 1) = nx.val := by
      rw [h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hny, zero_add]
    have hmodY : (nx.val * (nely + 1) + ny.val) % (nely + 1) = ny.val := by
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hny]
    ext <;> dsimp <;> simp only [hval, hdiv2, hmod2, hdivY, hmodY]
  right_inv g := by
    apply Fin.ext; rw [nodeDof2D_val]
    have hdiv : (g.val / 2) / (nely + 1) * (nely + 1) + (g.val / 2) % (nely + 1) = g.val / 2 := by
      simpa [Nat.mul_comm] using Nat.div_add_mod (g.val / 2) (nely + 1)
    dsimp; rw [hdiv]; omega

@[simp, grind =] theorem nodeDof2DEquiv_apply (nelx nely : ℕ)
    (p : (Fin (nelx + 1) × Fin (nely + 1)) × Fin 2) :
    nodeDof2DEquiv nelx nely p = nodeDof2D nelx nely p.1 p.2 := by rfl

/-- Injectivity of `nodeDof2D` in both grid node and displacement component. -/
theorem nodeDof2D_eq_iff {nelx nely : ℕ} {node₁ node₂ : Fin (nelx + 1) × Fin (nely + 1)}
    {dir₁ dir₂ : Fin 2} :
    nodeDof2D nelx nely node₁ dir₁ = nodeDof2D nelx nely node₂ dir₂ ↔
      node₁ = node₂ ∧ dir₁ = dir₂ := by
  rw [← nodeDof2DEquiv_apply nelx nely (node₁, dir₁),
    ← nodeDof2DEquiv_apply nelx nely (node₂, dir₂), Equiv.apply_eq_iff_eq, Prod.mk.injEq]

end DofEquiv2D

/-! ### 2D Cantilever Beam Boundary Conditions, Load, Coercivity, and Vertical Symmetry -/

section Cantilever2D

private lemma card_filter_val_lt {m k : ℕ} (hle : k ≤ m) :
    (Finset.univ.filter fun g : Fin m ↦ g.val < k).card = k := by
  conv_rhs => rw [← Fintype.card_fin k, ← Finset.card_univ]
  symm
  exact Finset.card_bij (fun (i : Fin k) _ ↦ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun g hg ↦ ⟨⟨g.val, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)

private lemma exists_admissible_dotProduct_ne_zero {m : ℕ} {fixed : Finset (Fin m)}
    {f : Fin m → ℝ} {g₀ : Fin m} (hg₀ : g₀ ∉ fixed) (hf : f g₀ ≠ 0) :
    ∃ v : Fin m → ℝ, (∀ g ∈ fixed, v g = 0) ∧ dotProduct v f ≠ 0 :=
  ⟨fun g ↦ if g = g₀ then 1 else 0,
    fun g hg ↦ by have hne : g ≠ g₀ := fun h ↦ hg₀ (h ▸ hg); simp [hne],
    by simpa [dotProduct] using hf⟩

private lemma pos_quad_assembledStiffness_of_strain_zero {E : Type*} [Fintype E] {dLoc m : ℕ}
    {L : E → Matrix (Fin dLoc) (Fin m) ℝ} {Ke : Matrix (Fin dLoc) (Fin dLoc) ℝ}
    (hpsd : Ke.PosSemidef) {w : E → ℝ} (hw : ∀ e, 0 < w e) {u : Fin m → ℝ} (hu : u ≠ 0)
    (huniq : (∀ e : E, elemStrainEnergy Ke (elemDisp L u e) = 0) → u = 0) :
    0 < dotProduct u ((assembledStiffness L (fun _ ↦ Ke) w).mulVec u) := by
  rw [quad_assembledStiffness_eq_sum]
  have hterm : ∀ e : E, 0 ≤ w e * elemStrainEnergy Ke (elemDisp L u e) :=
    fun e ↦ mul_nonneg (hw e).le (elemStrainEnergy_nonneg hpsd _)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun e _ ↦ hterm e) fun hzero ↦ hu ?_
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hterm e).mp hzero.symm
  exact huniq fun e ↦ (mul_eq_zero.mp (hall e (Finset.mem_univ e))).resolve_left (hw e).ne'

/-- Clamped left-edge global DOFs `{g | g.val < 2 * (nely + 1)}` for the 2D cantilever beam. -/
def cantileverFixedDofs2D (nelx nely : ℕ) : Finset (Fin (dofCount2D nelx nely)) :=
  Finset.univ.filter fun g ↦ g.val < 2 * (nely + 1)
theorem cantileverFixedDofs2D_def (nelx nely : ℕ) : cantileverFixedDofs2D nelx nely =
    Finset.univ.filter fun g ↦ g.val < 2 * (nely + 1) := by rfl
@[simp, grind =] theorem mem_cantileverFixedDofs2D_iff {nelx nely : ℕ}
    {g : Fin (dofCount2D nelx nely)} :
    g ∈ cantileverFixedDofs2D nelx nely ↔ g.val < 2 * (nely + 1) := by
  simp [cantileverFixedDofs2D_def]

/-- The 2D cantilever left edge clamps `2 * (nely + 1)` global DOFs. -/
theorem card_cantileverFixedDofs2D (nelx nely : ℕ) :
    (cantileverFixedDofs2D nelx nely).card = 2 * (nely + 1) :=
  card_filter_val_lt (by rw [dofCount2D_def]; nlinarith)

/-- Zero-based vertical node index `(nely + 1) / 2` of the 2D cantilever point load. -/
def cantileverLoadNodeY (nely : ℕ) : Fin (nely + 1) := ⟨(nely + 1) / 2, by omega⟩
theorem cantileverLoadNodeY_def (nely : ℕ) :
    cantileverLoadNodeY nely = ⟨(nely + 1) / 2, by omega⟩ := by rfl
@[simp, grind =] theorem cantileverLoadNodeY_val (nely : ℕ) :
    (cantileverLoadNodeY nely).val = (nely + 1) / 2 := by rfl

/-- Exact equality `⌈(nely : ℝ) / 2⌉₊ = (nely + 1) / 2` for every `nely : ℕ`. -/
theorem natCeil_half_eq (nely : ℕ) : ⌈(nely : ℝ) / 2⌉₊ = (nely + 1) / 2 := by
  rcases Nat.even_or_odd' nely with ⟨k, rfl | rfl⟩
  · have hdiv : ((2 * k : ℕ) : ℝ) / 2 = ((k : ℕ) : ℝ) := by push_cast; ring
    rw [hdiv, Nat.ceil_natCast]; omega
  · rw [show ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉₊ = k + 1 from le_antisymm
      (Nat.ceil_le.mpr (by push_cast; linarith)) (Nat.lt_ceil.mpr (by push_cast; linarith))]
    omega

/-- One-based vertical node index of `cantileverLoadNodeY nely`, matching `⌈nely / 2⌉₊ + 1`. -/
theorem cantileverLoadNodeY_one_based (nely : ℕ) :
    (cantileverLoadNodeY nely).val + 1 = (nely + 1) / 2 + 1 ∧
      (cantileverLoadNodeY nely).val + 1 = ⌈(nely : ℝ) / 2⌉₊ + 1 :=
  ⟨rfl, by rw [cantileverLoadNodeY_val, natCeil_half_eq]⟩

/-- Global vertical (`dir = 1`) DOF index at the right-edge node
`(nelx, cantileverLoadNodeY nely)`. -/
def cantileverLoadDof2D (nelx nely : ℕ) : Fin (dofCount2D nelx nely) :=
  nodeDof2D nelx nely (Fin.last nelx, cantileverLoadNodeY nely) 1
theorem cantileverLoadDof2D_def (nelx nely : ℕ) : cantileverLoadDof2D nelx nely =
    nodeDof2D nelx nely (Fin.last nelx, cantileverLoadNodeY nely) 1 := by rfl

/-- One-based global DOF formula for `cantileverLoadDof2D`, matching MATLAB's
`2 * ((nely + 1) * nelx + (ceil(nely / 2) + 1))`. -/
theorem cantileverLoadDof2D_one_based (nelx nely : ℕ) :
    (cantileverLoadDof2D nelx nely).val + 1 = 2 * ((nely + 1) * nelx + ((nely + 1) / 2 + 1)) ∧
      (cantileverLoadDof2D nelx nely).val + 1 =
        2 * ((nely + 1) * nelx + (⌈(nely : ℝ) / 2⌉₊ + 1)) := by
  rw [cantileverLoadDof2D_def, nodeDof2D_val, Fin.val_last, cantileverLoadNodeY_val, Fin.val_one,
    natCeil_half_eq]
  constructor <;> ring

/-- Global downward unit load vector `-1` at `cantileverLoadDof2D nelx nely` for the 2D cantilever
beam. -/
def cantileverLoad2D (nelx nely : ℕ) : Fin (dofCount2D nelx nely) → ℝ :=
  fun g ↦ if g = cantileverLoadDof2D nelx nely then -1 else 0
theorem cantileverLoad2D_def (nelx nely : ℕ) : cantileverLoad2D nelx nely =
    fun g ↦ if g = cantileverLoadDof2D nelx nely then -1 else 0 := by rfl
@[simp, grind =] theorem cantileverLoad2D_apply (nelx nely : ℕ) (g : Fin (dofCount2D nelx nely)) :
    cantileverLoad2D nelx nely g = if g = cantileverLoadDof2D nelx nely then -1 else 0 := by rfl

/-- For `1 ≤ nelx`, the right-edge cantilever load DOF is disjoint from the clamped left-edge
DOFs. -/
theorem cantileverLoadDof2D_notMem_cantileverFixedDofs2D {nelx : ℕ} (hnelx : 1 ≤ nelx) (nely : ℕ) :
    cantileverLoadDof2D nelx nely ∉ cantileverFixedDofs2D nelx nely := by
  rw [mem_cantileverFixedDofs2D_iff, cantileverLoadDof2D_def, nodeDof2D_lt_leftEdge_iff,
    Fin.val_last]; omega

/-- For `1 ≤ nelx`, there exists a kinematically admissible displacement pairing nontrivially with
`cantileverLoad2D nelx nely`. -/
theorem exists_admissible_dotProduct_cantileverLoad2D_ne_zero {nelx : ℕ} (hnelx : 1 ≤ nelx)
    (nely : ℕ) : ∃ v : Fin (dofCount2D nelx nely) → ℝ,
      (∀ g ∈ cantileverFixedDofs2D nelx nely, v g = 0) ∧
        dotProduct v (cantileverLoad2D nelx nely) ≠ 0 :=
  exists_admissible_dotProduct_ne_zero
    (cantileverLoadDof2D_notMem_cantileverFixedDofs2D hnelx nely) (by simp)

/-- Unconditional positive definiteness of the assembled $Q_1$ stiffness quadratic form on the
2D cantilever beam with strictly positive element weights `∀ p, 0 < w p`. -/
theorem pos_quad_cantilever2D {nelx nely : ℕ} (hnely : 1 ≤ nely) {E₀ ν : ℝ}
    (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) {w : Fin nelx × Fin nely → ℝ}
    (hw : ∀ p, 0 < w p) {u : Fin (dofCount2D nelx nely) → ℝ}
    (hfix : ∀ g ∈ cantileverFixedDofs2D nelx nely, u g = 0) (hu : u ≠ 0) :
    0 < dotProduct u ((assembledStiffness (q1LocalToGlobal2D nelx nely)
      (fun _ ↦ q1ElemStiffness E₀ ν) w).mulVec u) :=
  pos_quad_assembledStiffness_of_strain_zero (posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt) hw hu
    (eq_zero_of_fixedLeftEdge_of_forall_q1StrainEnergy_zero hnely hE₀ hν_gt hν_lt
      fun g hg ↦ hfix g (mem_cantileverFixedDofs2D_iff.mpr hg))

/-! ### Vertical Reflection Symmetry, Load Parity, and Odd-Budget Tie-Breaking -/

/-- Vertical element-grid reflection `(ix, iy) ↦ (ix, iy.rev)` on `Fin nelx × Fin nely`. -/
def reflectElemY {nelx nely : ℕ} : Fin nelx × Fin nely ≃ Fin nelx × Fin nely where
  toFun p := (p.1, p.2.rev)
  invFun p := (p.1, p.2.rev)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
theorem reflectElemY_def {nelx nely : ℕ} (p : Fin nelx × Fin nely) :
    reflectElemY p = (p.1, p.2.rev) := by rfl
@[simp, grind =] theorem reflectElemY_apply {nelx nely : ℕ} (p : Fin nelx × Fin nely) :
    reflectElemY p = (p.1, p.2.rev) := by rfl
@[simp, grind =] theorem reflectElemY_symm {nelx nely : ℕ} :
    (@reflectElemY nelx nely).symm = reflectElemY := by rfl
@[grind =] theorem reflectElemY_involutive {nelx nely : ℕ} (p : Fin nelx × Fin nely) :
    reflectElemY (reflectElemY p) = p := by ext <;> simp

/-- Unsigned global nodal DOF permutation induced by vertical node reflection
`(ix, iy, dir) ↦ (ix, iy.rev, dir)`. -/
def reflectDofPerm2D (nelx nely : ℕ) :
    Fin (dofCount2D nelx nely) ≃ Fin (dofCount2D nelx nely) :=
  (nodeDof2DEquiv nelx nely).symm.trans <|
    (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) Fin.revPerm) (Equiv.refl _)).trans
      (nodeDof2DEquiv nelx nely)
theorem reflectDofPerm2D_def (nelx nely : ℕ) :
    reflectDofPerm2D nelx nely =
      (nodeDof2DEquiv nelx nely).symm.trans
        ((Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) Fin.revPerm) (Equiv.refl _)).trans
          (nodeDof2DEquiv nelx nely)) := by rfl
@[simp, grind =] theorem reflectDofPerm2D_nodeDof2D (nelx nely : ℕ)
    (node : Fin (nelx + 1) × Fin (nely + 1)) (dir : Fin 2) :
    reflectDofPerm2D nelx nely (nodeDof2D nelx nely node dir) =
      nodeDof2D nelx nely (node.1, node.2.rev) dir := by
  change nodeDof2DEquiv nelx nely
    ((Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) Fin.revPerm) (Equiv.refl _))
      ((nodeDof2DEquiv nelx nely).symm (nodeDof2DEquiv nelx nely (node, dir)))) = _
  rw [Equiv.symm_apply_apply]; rfl
@[simp, grind =] theorem reflectDofPerm2D_involutive (nelx nely : ℕ)
    (g : Fin (dofCount2D nelx nely)) :
    reflectDofPerm2D nelx nely (reflectDofPerm2D nelx nely g) = g := by
  obtain ⟨⟨⟨ix, iy⟩, dir⟩, rfl⟩ := (nodeDof2DEquiv nelx nely).surjective g; simp

private lemma reflectDofPerm2D_mod_two (nelx nely : ℕ) (g : Fin (dofCount2D nelx nely)) :
    (reflectDofPerm2D nelx nely g).val % 2 = g.val % 2 := by
  obtain ⟨⟨⟨ix, iy⟩, dir⟩, rfl⟩ := (nodeDof2DEquiv nelx nely).surjective g
  simp only [nodeDof2DEquiv_apply, reflectDofPerm2D_nodeDof2D, nodeDof2D_val]; omega

/-- Clamped left-edge cantilever DOFs are invariant under `reflectDofPerm2D`. -/
@[grind =] theorem mem_cantileverFixedDofs2D_reflectDofPerm2D (nelx nely : ℕ)
    (g : Fin (dofCount2D nelx nely)) :
    reflectDofPerm2D nelx nely g ∈ cantileverFixedDofs2D nelx nely ↔
      g ∈ cantileverFixedDofs2D nelx nely := by
  obtain ⟨⟨⟨ix, iy⟩, dir⟩, rfl⟩ := (nodeDof2DEquiv nelx nely).surjective g
  simp only [nodeDof2DEquiv_apply, reflectDofPerm2D_nodeDof2D, mem_cantileverFixedDofs2D_iff,
    nodeDof2D_lt_leftEdge_iff]

/-- Global signed vertical reflection matrix on `Fin (dofCount2D nelx nely)`, mapping
`nodeDof2D nelx nely (ix, iy) dir` to `(if dir = 0 then 1 else -1)` at
`nodeDof2D nelx nely (ix, iy.rev) dir`. -/
def reflectDofSigned2D (nelx nely : ℕ) :
    Matrix (Fin (dofCount2D nelx nely)) (Fin (dofCount2D nelx nely)) ℝ :=
  Matrix.of fun g₁ g₂ ↦
    if g₂ = reflectDofPerm2D nelx nely g₁ then if g₁.val % 2 = 0 then 1 else -1 else 0
theorem reflectDofSigned2D_def (nelx nely : ℕ) :
    reflectDofSigned2D nelx nely = Matrix.of fun g₁ g₂ ↦
      if g₂ = reflectDofPerm2D nelx nely g₁ then if g₁.val % 2 = 0 then 1 else -1 else 0 := by rfl
@[simp, grind =] theorem reflectDofSigned2D_apply (nelx nely : ℕ)
    (g₁ g₂ : Fin (dofCount2D nelx nely)) :
    reflectDofSigned2D nelx nely g₁ g₂ =
      if g₂ = reflectDofPerm2D nelx nely g₁ then if g₁.val % 2 = 0 then 1 else -1 else 0 := by rfl

@[simp] theorem reflectDofSigned2D_mulVec_apply (nelx nely : ℕ) (u : Fin (dofCount2D nelx nely) → ℝ)
    (g : Fin (dofCount2D nelx nely)) :
    ((reflectDofSigned2D nelx nely).mulVec u) g =
      (if g.val % 2 = 0 then 1 else -1) * u (reflectDofPerm2D nelx nely g) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (reflectDofPerm2D nelx nely g)
    (fun h _ hh ↦ by simp [reflectDofSigned2D_apply, hh]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [reflectDofSigned2D_apply]

/-- Action of `reflectDofSigned2D` on a nodal displacement vector at `(node, dir)`. -/
theorem reflectDofSigned2D_mulVec_nodeDof2D (nelx nely : ℕ)
    (u : Fin (dofCount2D nelx nely) → ℝ) (node : Fin (nelx + 1) × Fin (nely + 1)) (dir : Fin 2) :
    ((reflectDofSigned2D nelx nely).mulVec u) (nodeDof2D nelx nely node dir) =
      (if dir = 0 then 1 else -1) * u (nodeDof2D nelx nely (node.1, node.2.rev) dir) := by
  rw [reflectDofSigned2D_mulVec_apply, reflectDofPerm2D_nodeDof2D, nodeDof2D_val]
  fin_cases dir <;> simp

/-- `reflectDofSigned2D` is symmetric. -/
theorem reflectDofSigned2D_transpose (nelx nely : ℕ) :
    (reflectDofSigned2D nelx nely)ᵀ = reflectDofSigned2D nelx nely := by
  ext g₁ g₂; simp only [Matrix.transpose_apply, reflectDofSigned2D_apply]
  have heq : (g₁ = reflectDofPerm2D nelx nely g₂) ↔ (g₂ = reflectDofPerm2D nelx nely g₁) :=
    ⟨fun h ↦ by rw [h, reflectDofPerm2D_involutive],
     fun h ↦ by rw [h, reflectDofPerm2D_involutive]⟩
  by_cases h : g₂ = reflectDofPerm2D nelx nely g₁
  · rw [ite_eq_left (heq.mpr h), ite_eq_left h, h, reflectDofPerm2D_mod_two]
  · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]

/-- `reflectDofSigned2D` is an orthogonal involution (`R^2 = 1`). -/
theorem reflectDofSigned2D_mul_self (nelx nely : ℕ) :
    reflectDofSigned2D nelx nely * reflectDofSigned2D nelx nely = 1 := by
  ext g₁ g₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (reflectDofPerm2D nelx nely g₁)
    (fun k _ hk ↦ by rw [reflectDofSigned2D_apply, ite_eq_right hk, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), reflectDofSigned2D_apply, ite_eq_left rfl,
    reflectDofSigned2D_apply, reflectDofPerm2D_involutive, reflectDofPerm2D_mod_two]
  by_cases hg : g₂ = g₁
  · subst hg; rw [ite_eq_left rfl, Matrix.one_apply_eq]
    by_cases hm : g₂.val % 2 = 0 <;> simp [hm]
  · rw [ite_eq_right hg, Matrix.one_apply_ne (Ne.symm hg), mul_zero]

/-- `reflectDofSigned2D` preserves the subspace of displacement vectors vanishing on
`cantileverFixedDofs2D nelx nely`. -/
theorem cantileverFixedDofs2D_mulVec_reflectDofSigned2D_iff (nelx nely : ℕ)
    (u : Fin (dofCount2D nelx nely) → ℝ) :
    (∀ g ∈ cantileverFixedDofs2D nelx nely, ((reflectDofSigned2D nelx nely).mulVec u) g = 0) ↔
      ∀ g ∈ cantileverFixedDofs2D nelx nely, u g = 0 := by
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · have h' := h (reflectDofPerm2D nelx nely g)
      ((mem_cantileverFixedDofs2D_reflectDofPerm2D nelx nely g).mpr hg)
    rw [reflectDofSigned2D_mulVec_apply, reflectDofPerm2D_involutive] at h'
    rcases mul_eq_zero.mp h' with hsgn | hu
    · split_ifs at hsgn <;> norm_num at hsgn
    · exact hu
  · rw [reflectDofSigned2D_mulVec_apply,
      h _ ((mem_cantileverFixedDofs2D_reflectDofPerm2D nelx nely g).mpr hg), mul_zero]

private def q1ReflectIdxLocal : Fin 8 → Fin 8 := ![6, 7, 4, 5, 2, 3, 0, 1]

private lemma reflectDofPerm2D_q1LocalDof2D_reflectElemY (nelx nely : ℕ)
    (p : Fin nelx × Fin nely) (i : Fin 8) :
    reflectDofPerm2D nelx nely (q1LocalDof2D nelx nely (reflectElemY p) i) =
      q1LocalDof2D nelx nely p (q1ReflectIdxLocal i) := by
  have hy := p.2.isLt; rw [q1LocalDof2D_def, q1LocalDof2D_def, reflectDofPerm2D_nodeDof2D]
  fin_cases i <;> simp only [Fin.isValue, q1CornerNode2D_def, reflectElemY_apply,
    q1ReflectIdxLocal] <;> exact congrArg (fun node ↦ nodeDof2D nelx nely node _)
      (Prod.ext rfl (Fin.ext (by simp [Fin.val_rev]; omega)))

private lemma q1ReflectY_eq_zero_of_ne_idx {i k : Fin 8} (hk : k ≠ q1ReflectIdxLocal i) :
    q1ReflectY i k = 0 := by
  fin_cases i <;> fin_cases k <;> simp_all [q1ReflectY_apply, q1ReflectIdxLocal]

/-- Exact intertwining between element-grid reflection `reflectElemY`, global signed DOF
reflection `reflectDofSigned2D`, and local element reflection `q1ReflectY`. -/
theorem q1LocalToGlobal2D_reflectElemY_mul_reflectDofSigned2D (nelx nely : ℕ)
    (p : Fin nelx × Fin nely) :
    q1LocalToGlobal2D nelx nely (reflectElemY p) * reflectDofSigned2D nelx nely =
      q1ReflectY * q1LocalToGlobal2D nelx nely p := by
  ext i g
  have hL : (q1LocalToGlobal2D nelx nely (reflectElemY p) * reflectDofSigned2D nelx nely) i g =
      reflectDofSigned2D nelx nely (q1LocalDof2D nelx nely (reflectElemY p) i) g := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (q1LocalDof2D nelx nely (reflectElemY p) i)
      (fun h _ hh ↦ by rw [q1LocalToGlobal2D_apply, ite_eq_right hh, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h), q1LocalToGlobal2D_apply, ite_eq_left rfl, one_mul]
  have hR : (q1ReflectY * q1LocalToGlobal2D nelx nely p) i g =
      q1ReflectY i (q1ReflectIdxLocal i) *
        q1LocalToGlobal2D nelx nely p (q1ReflectIdxLocal i) g := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (q1ReflectIdxLocal i)
      (fun k _ hk ↦ by rw [q1ReflectY_eq_zero_of_ne_idx hk, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [hL, hR, reflectDofSigned2D_apply, reflectDofPerm2D_q1LocalDof2D_reflectElemY,
    q1LocalToGlobal2D_apply]
  have hsgn : (if (q1LocalDof2D nelx nely (reflectElemY p) i).val % 2 = 0 then (1 : ℝ) else -1) =
      q1ReflectY i (q1ReflectIdxLocal i) := by
    rw [q1LocalDof2D_def, nodeDof2D_val]; fin_cases i <;> simp [q1ReflectIdxLocal, q1ReflectY_apply]
  by_cases hg : g = q1LocalDof2D nelx nely p (q1ReflectIdxLocal i)
  · rw [ite_eq_left hg, ite_eq_left hg, hsgn, mul_one]
  · rw [ite_eq_right hg, ite_eq_right hg, mul_zero]

/-- For any `reflectElemY`-invariant element weight `w`, the assembled 2D $Q_1$ stiffness matrix is
invariant under conjugation by `reflectDofSigned2D nelx nely`. -/
theorem reflectDofSigned2D_conj_assembledStiffness {nelx nely : ℕ} (E₀ ν : ℝ)
    {w : Fin nelx × Fin nely → ℝ} (hw : ∀ p, w (reflectElemY p) = w p) :
    (reflectDofSigned2D nelx nely)ᵀ *
        assembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) w *
        reflectDofSigned2D nelx nely =
      assembledStiffness (q1LocalToGlobal2D nelx nely) (fun _ ↦ q1ElemStiffness E₀ ν) w := by
  let R := reflectDofSigned2D nelx nely; let L := q1LocalToGlobal2D nelx nely
  let Ke := q1ElemStiffness E₀ ν
  change Rᵀ * assembledStiffness L (fun _ ↦ Ke) w * R = assembledStiffness L (fun _ ↦ Ke) w
  rw [assembledStiffness_def, Matrix.mul_sum, Matrix.sum_mul,
    ← Equiv.sum_comp reflectElemY (fun p ↦ Rᵀ * (w p • ((L p)ᵀ * Ke * L p)) * R)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hint : L (reflectElemY p) * R = q1ReflectY * L p :=
    q1LocalToGlobal2D_reflectElemY_mul_reflectDofSigned2D nelx nely p
  have hintT : Rᵀ * (L (reflectElemY p))ᵀ = (L p)ᵀ * q1ReflectYᵀ := by
    rw [← Matrix.transpose_mul, hint, Matrix.transpose_mul]
  rw [hw p, Matrix.mul_smul, Matrix.smul_mul]; congr 1
  calc Rᵀ * ((L (reflectElemY p))ᵀ * Ke * L (reflectElemY p)) * R
      = (Rᵀ * (L (reflectElemY p))ᵀ) * Ke * (L (reflectElemY p) * R) := by
          simp only [Matrix.mul_assoc]
    _ = (L p)ᵀ * (q1ReflectYᵀ * Ke * q1ReflectY) * L p := by
          rw [hintT, hint]; simp only [Matrix.mul_assoc]
    _ = (L p)ᵀ * Ke * L p := by rw [q1ReflectY_conj_q1ElemStiffness E₀ ν]

/-- If `u` is anti-symmetric under `reflectDofSigned2D` (`R *ᵥ u = -u`), then its element strain
energy is vertically symmetric across all pairs `(p, reflectElemY p)`. -/
theorem elemStrainEnergy_reflectElemY_of_mulVec_eq_neg {nelx nely : ℕ} (E₀ ν : ℝ)
    {u : Fin (dofCount2D nelx nely) → ℝ}
    (hu : (reflectDofSigned2D nelx nely).mulVec u = -u) (p : Fin nelx × Fin nely) :
    elemStrainEnergy (q1ElemStiffness E₀ ν)
        (elemDisp (q1LocalToGlobal2D nelx nely) u (reflectElemY p)) =
      elemStrainEnergy (q1ElemStiffness E₀ ν) (elemDisp (q1LocalToGlobal2D nelx nely) u p) := by
  let R := reflectDofSigned2D nelx nely; let L := q1LocalToGlobal2D nelx nely
  have hLR : L (reflectElemY p) = (q1ReflectY * L p) * R := calc
    L (reflectElemY p) = (L (reflectElemY p) * R) * R := by
      rw [Matrix.mul_assoc, reflectDofSigned2D_mul_self, Matrix.mul_one]
    _ = (q1ReflectY * L p) * R := by rw [q1LocalToGlobal2D_reflectElemY_mul_reflectDofSigned2D]
  have hdisp : elemDisp L u (reflectElemY p) = (-1 : ℝ) • (q1ReflectY.mulVec (elemDisp L u p)) := by
    rw [elemDisp_def, elemDisp_def, hLR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu,
      Matrix.mulVec_neg, Matrix.mulVec_neg, neg_one_smul]
  change elemStrainEnergy (q1ElemStiffness E₀ ν) (elemDisp L u (reflectElemY p)) =
    elemStrainEnergy (q1ElemStiffness E₀ ν) (elemDisp L u p)
  rw [hdisp, elemStrainEnergy_smul_right]
  have hquad : elemStrainEnergy (q1ElemStiffness E₀ ν) (q1ReflectY.mulVec (elemDisp L u p)) =
      elemStrainEnergy (q1ElemStiffness E₀ ν) (elemDisp L u p) := by
    rw [elemStrainEnergy_def, elemStrainEnergy_def]
    conv_rhs => rw [← q1ReflectY_conj_q1ElemStiffness E₀ ν]
    symm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [hquad]; ring

/-- When `Even nely`, `cantileverLoadNodeY nely` lies on the horizontal midline and is fixed by
`Fin.rev`. -/
theorem cantileverLoadNodeY_rev_eq_self_of_even {nely : ℕ} (hnely : Even nely) :
    (cantileverLoadNodeY nely).rev = cantileverLoadNodeY nely := by
  rcases hnely with ⟨k, rfl⟩; apply Fin.ext; rw [Fin.val_rev, cantileverLoadNodeY_val]; omega

/-- When `Even nely`, the 2D cantilever load vector is anti-symmetric under `reflectDofSigned2D`:
`R *ᵥ f = -f`. -/
theorem reflectDofSigned2D_mulVec_cantileverLoad2D_of_even (nelx : ℕ) {nely : ℕ}
    (hnely : Even nely) :
    (reflectDofSigned2D nelx nely).mulVec (cantileverLoad2D nelx nely) =
      -cantileverLoad2D nelx nely := by
  have hfix : reflectDofPerm2D nelx nely (cantileverLoadDof2D nelx nely) =
      cantileverLoadDof2D nelx nely := by
    rw [cantileverLoadDof2D_def, reflectDofPerm2D_nodeDof2D,
      cantileverLoadNodeY_rev_eq_self_of_even hnely]
  ext g
  rw [reflectDofSigned2D_mulVec_apply, Pi.neg_apply, cantileverLoad2D_apply, cantileverLoad2D_apply]
  have heq : reflectDofPerm2D nelx nely g = cantileverLoadDof2D nelx nely ↔
      g = cantileverLoadDof2D nelx nely :=
    ⟨fun h ↦ by rw [← reflectDofPerm2D_involutive nelx nely g, h, hfix], fun h ↦ by rw [h, hfix]⟩
  by_cases hg : g = cantileverLoadDof2D nelx nely
  · rw [ite_eq_left (heq.mpr hg), ite_eq_left hg, hg, cantileverLoadDof2D_def, nodeDof2D_val]
    have hmod : (2 * ((Fin.last nelx).val * (nely + 1) + (cantileverLoadNodeY nely).val) +
        (1 : Fin 2).val) % 2 = 1 := by simp
    rw [hmod]; norm_num
  · rw [ite_eq_right (mt heq.mp hg), ite_eq_right hg, mul_zero, neg_zero]

/-- When `Odd nely`, no grid node lies on the midline, so `(cantileverLoadNodeY nely).rev` is
strictly offset from `cantileverLoadNodeY nely`. -/
theorem cantileverLoadNodeY_rev_ne_self_of_odd {nely : ℕ} (hnely : Odd nely) :
    (cantileverLoadNodeY nely).rev ≠ cantileverLoadNodeY nely := by
  rcases hnely with ⟨k, rfl⟩; intro h
  have hval := congrArg Fin.val h; rw [Fin.val_rev, cantileverLoadNodeY_val] at hval; omega

/-- When `Odd nely`, `cantileverLoad2D nelx nely` fails vertical reflection anti-symmetry
(`R *ᵥ f ≠ -f`), producing a genuinely asymmetric force distribution. -/
theorem reflectDofSigned2D_mulVec_cantileverLoad2D_ne_neg_of_odd (nelx : ℕ) {nely : ℕ}
    (hnely : Odd nely) :
    (reflectDofSigned2D nelx nely).mulVec (cantileverLoad2D nelx nely) ≠
      -cantileverLoad2D nelx nely := by
  intro h; have hg := congrFun h (cantileverLoadDof2D nelx nely)
  rw [reflectDofSigned2D_mulVec_apply, Pi.neg_apply, cantileverLoad2D_apply,
    cantileverLoad2D_apply, ite_eq_left rfl] at hg
  have hne : reflectDofPerm2D nelx nely (cantileverLoadDof2D nelx nely) ≠
      cantileverLoadDof2D nelx nely := by
    rw [cantileverLoadDof2D_def, reflectDofPerm2D_nodeDof2D, ne_eq, nodeDof2D_eq_iff]
    rintro ⟨hnode, -⟩; exact cantileverLoadNodeY_rev_ne_self_of_odd hnely (congrArg Prod.snd hnode)
  rw [ite_eq_right hne, mul_zero] at hg; norm_num at hg

/-- When `Even nely`, vertical element reflection `reflectElemY` has no fixed points. -/
theorem reflectElemY_ne_self_of_even {nelx nely : ℕ} (hnely : Even nely)
    (p : Fin nelx × Fin nely) : reflectElemY p ≠ p := by
  rcases hnely with ⟨k, rfl⟩; intro h; have hy := p.2.isLt
  have hval := congrArg (fun q : Fin nelx × Fin (k + k) ↦ q.2.val) h
  simp only [reflectElemY_apply, Fin.val_rev] at hval; omega

/-- When `Even nely`, any vertically symmetric design `ρ` (`∀ p, ρ (reflectElemY p) = ρ p`) has an
even number of solid elements `(solidSupport ρ).card`. -/
theorem even_card_solidSupport_of_reflectElemY {nelx nely : ℕ} (hnely : Even nely)
    {ρ : Fin nelx × Fin nely → ℝ} (hρ : ∀ p, ρ (reflectElemY p) = ρ p) :
    Even (solidSupport ρ).card := by
  let Slo := (solidSupport ρ).filter fun p ↦ p.2.val < p.2.rev.val
  let Shi := (solidSupport ρ).filter fun p ↦ ¬ p.2.val < p.2.rev.val
  have hpart : Slo.card + Shi.card = (solidSupport ρ).card :=
    Finset.card_filter_add_card_filter_not _
  have hbij : Slo.card = Shi.card := by
    refine Finset.card_bij (fun p _ ↦ reflectElemY p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ reflectElemY.injective h)
      (fun q hq ↦ ⟨reflectElemY q, ?_, reflectElemY_involutive q⟩)
    · rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
      refine Finset.mem_filter.mpr ⟨?_, by simp only [reflectElemY_apply, Fin.rev_rev]; omega⟩
      rw [mem_solidSupport_iff, hρ p]; exact mem_solidSupport_iff.mp hpS
    · rcases Finset.mem_filter.mp hq with ⟨hqS, hnlt⟩
      have hne_val := Fin.val_ne_of_ne (fun heq : q.2.rev = q.2 ↦
        reflectElemY_ne_self_of_even hnely q (Prod.ext rfl heq))
      refine Finset.mem_filter.mpr ⟨?_, by simp only [reflectElemY_apply, Fin.rev_rev]; omega⟩
      rw [mem_solidSupport_iff, hρ q]; exact mem_solidSupport_iff.mp hqS
  exact ⟨Slo.card, by omega⟩

/-- Parity obstruction for even `nely`: for any odd cardinality budget `Odd K`, no design with
`(solidSupport ρ).card = K` can be vertically symmetric under `reflectElemY`. -/
theorem not_forall_reflectElemY_eq_of_odd_card_solidSupport {nelx nely K : ℕ}
    (hnely : Even nely) (hK : Odd K) {ρ : Fin nelx × Fin nely → ℝ}
    (hcard : (solidSupport ρ).card = K) : ¬ ∀ p, ρ (reflectElemY p) = ρ p := fun hsymm ↦
  (Nat.not_even_iff_odd.mpr hK) (hcard ▸ even_card_solidSupport_of_reflectElemY hnely hsymm)

/-- Binary-sum form of the even-`nely` odd-budget symmetry obstruction: no binary design with odd
integer mass `∑ p, ρ p = K` can satisfy `∀ p, ρ (reflectElemY p) = ρ p`. -/
theorem not_forall_reflectElemY_eq_of_odd_sum_isBinaryVec {nelx nely K : ℕ}
    (hnely : Even nely) (hK : Odd K) {ρ : Fin nelx × Fin nely → ℝ}
    (hbin : Optimization.IsBinaryVec ρ) (hsum : ∑ p : Fin nelx × Fin nely, ρ p = (K : ℝ)) :
    ¬ ∀ p, ρ (reflectElemY p) = ρ p := by
  rw [sum_eq_card_solidSupport_of_isBinaryVec hbin] at hsum
  exact not_forall_reflectElemY_eq_of_odd_card_solidSupport hnely hK (Nat.cast_injective hsum)

/-- Concrete benchmark parity check for `nelx = 300`, `nely = 100`, and `μ = 97 / 100`: at
iteration `2`, the integer knapsack capacity `⌊(300 * 100) * (97 / 100) ^ 2⌋₊ = 28227` is odd, so
every greedy top-`K` design must break vertical symmetry regardless of tie-breaking order. -/
theorem cantileverFig2_iter2_budget_odd :
    ⌊(300 * 100 : ℝ) * (97 / 100 : ℝ) ^ 2⌋₊ = 28227 ∧ Odd 28227 ∧
      ∀ σ : Fin (300 * 100) ≃ Fin 300 × Fin 100,
        ¬ ∀ p, greedyUnitKnapsackDesign σ ((300 * 100 : ℝ) * (97 / 100 : ℝ) ^ 2)
          (reflectElemY p) =
            greedyUnitKnapsackDesign σ ((300 * 100 : ℝ) * (97 / 100 : ℝ) ^ 2) p := by
  have hval : (300 * 100 : ℝ) * (97 / 100 : ℝ) ^ 2 = ((28227 : ℕ) : ℝ) := by norm_num
  have hfloor : ⌊(300 * 100 : ℝ) * (97 / 100 : ℝ) ^ 2⌋₊ = 28227 := by rw [hval, Nat.floor_natCast]
  have hodd : Odd 28227 := ⟨14113, by norm_num⟩
  refine ⟨hfloor, hodd, fun σ ↦ not_forall_reflectElemY_eq_of_odd_card_solidSupport
    (⟨50, by norm_num⟩ : Even 100) hodd ?_⟩
  rw [greedyUnitKnapsackDesign_def, card_solidSupport_greedyTopKDesign, hfloor]; norm_num

/-- Post-knapsack vertical symmetrization copying the lower-index half (`p.2.val ≤ p.2.rev.val`)
onto its `reflectElemY` partner. -/
def symmetrizeDesignY {nelx nely : ℕ} (ρ : Fin nelx × Fin nely → ℝ)
    (p : Fin nelx × Fin nely) : ℝ :=
  if p.2.val ≤ p.2.rev.val then ρ p else ρ (reflectElemY p)
theorem symmetrizeDesignY_def {nelx nely : ℕ} (ρ : Fin nelx × Fin nely → ℝ)
    (p : Fin nelx × Fin nely) :
    symmetrizeDesignY ρ p = if p.2.val ≤ p.2.rev.val then ρ p else ρ (reflectElemY p) := by rfl
@[simp, grind =] theorem symmetrizeDesignY_apply {nelx nely : ℕ} (ρ : Fin nelx × Fin nely → ℝ)
    (p : Fin nelx × Fin nely) :
    symmetrizeDesignY ρ p = if p.2.val ≤ p.2.rev.val then ρ p else ρ (reflectElemY p) := by rfl

/-- `symmetrizeDesignY ρ` is invariant under `reflectElemY` for every `nelx` and `nely`. -/
theorem symmetrizeDesignY_reflectElemY {nelx nely : ℕ} (ρ : Fin nelx × Fin nely → ℝ)
    (p : Fin nelx × Fin nely) :
    symmetrizeDesignY ρ (reflectElemY p) = symmetrizeDesignY ρ p := by
  rcases lt_trichotomy p.2.val p.2.rev.val with hlt | heq | hgt
  · simp only [symmetrizeDesignY_apply, reflectElemY_apply, Fin.rev_rev, Nat.not_le.mpr hlt,
      hlt.le, ↓reduceIte]
  · rw [show reflectElemY p = p from Prod.ext rfl (Fin.ext heq.symm)]
  · simp only [symmetrizeDesignY_apply, reflectElemY_apply, Fin.rev_rev, hgt.le,
      Nat.not_le.mpr hgt, ↓reduceIte]

/-- `symmetrizeDesignY` preserves binary `{0, 1}` design vectors. -/
theorem isBinaryVec_symmetrizeDesignY {nelx nely : ℕ} {ρ : Fin nelx × Fin nely → ℝ}
    (hρ : Optimization.IsBinaryVec ρ) : Optimization.IsBinaryVec (symmetrizeDesignY ρ) := by
  refine Optimization.isBinaryVec_iff.mpr fun p ↦ ?_; rw [symmetrizeDesignY_apply]
  split_ifs <;> [exact Optimization.isBinaryVec_iff.mp hρ p;
    exact Optimization.isBinaryVec_iff.mp hρ (reflectElemY p)]

end Cantilever2D

/-! ### Half-MBB Beam Boundary Conditions, Load, and Stiffness Coercivity -/

section HalfMBB2D

/-- Vertical (`dir = 1`) roller support DOF at the bottom-right corner `(nelx, 0)` of the half-MBB
beam (`iy = 0` bottom, `iy = nely` top orientation). -/
def mbbRollerDof2D (nelx nely : ℕ) : Fin (dofCount2D nelx nely) :=
  nodeDof2D nelx nely (Fin.last nelx, 0) 1
theorem mbbRollerDof2D_def (nelx nely : ℕ) :
    mbbRollerDof2D nelx nely = nodeDof2D nelx nely (Fin.last nelx, 0) 1 := by rfl

/-- Fixed DOFs of the 2D half-MBB beam: horizontal (`dir = 0`) symmetry DOFs along the left edge
`(0, iy)` for all `iy : Fin (nely + 1)` together with the bottom-right vertical roller support
`mbbRollerDof2D nelx nely`. -/
def mbbFixedDofs2D (nelx nely : ℕ) : Finset (Fin (dofCount2D nelx nely)) :=
  insert (mbbRollerDof2D nelx nely)
    (Finset.univ.image fun iy : Fin (nely + 1) ↦ nodeDof2D nelx nely (0, iy) 0)
theorem mbbFixedDofs2D_def (nelx nely : ℕ) : mbbFixedDofs2D nelx nely =
    insert (mbbRollerDof2D nelx nely)
      (Finset.univ.image fun iy : Fin (nely + 1) ↦ nodeDof2D nelx nely (0, iy) 0) := by rfl
@[simp, grind =] theorem mem_mbbFixedDofs2D_iff {nelx nely : ℕ} {g : Fin (dofCount2D nelx nely)} :
    g ∈ mbbFixedDofs2D nelx nely ↔
      g = mbbRollerDof2D nelx nely ∨ ∃ iy : Fin (nely + 1), g = nodeDof2D nelx nely (0, iy) 0 := by
  simp [mbbFixedDofs2D_def, eq_comm]

/-- The half-MBB boundary conditions constrain `nely + 2` global DOFs. -/
theorem card_mbbFixedDofs2D (nelx nely : ℕ) : (mbbFixedDofs2D nelx nely).card = nely + 2 := by
  have hnotMem : mbbRollerDof2D nelx nely ∉
      Finset.univ.image (fun iy : Fin (nely + 1) ↦ nodeDof2D nelx nely (0, iy) 0) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; intro iy h
    exact absurd (nodeDof2D_eq_iff.mp (h.trans (mbbRollerDof2D_def nelx nely))).2 (by decide)
  have hinj : Function.Injective (fun iy : Fin (nely + 1) ↦ nodeDof2D nelx nely (0, iy) 0) :=
    fun _ _ h ↦ (Prod.mk.inj ((nodeDof2D_eq_iff.mp h).1)).2
  rw [mbbFixedDofs2D_def, Finset.card_insert_of_notMem hnotMem,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Vertical (`dir = 1`) load DOF at the top-left corner `(0, nely)` of the half-MBB beam (`iy = 0`
bottom, `iy = nely` top orientation). -/
def mbbLoadDof2D (nelx nely : ℕ) : Fin (dofCount2D nelx nely) :=
  nodeDof2D nelx nely (0, Fin.last nely) 1
theorem mbbLoadDof2D_def (nelx nely : ℕ) :
    mbbLoadDof2D nelx nely = nodeDof2D nelx nely (0, Fin.last nely) 1 := by rfl

/-- Downward unit point load `-1` at `mbbLoadDof2D nelx nely` for the half-MBB beam. -/
def mbbLoad2D (nelx nely : ℕ) : Fin (dofCount2D nelx nely) → ℝ :=
  fun g ↦ if g = mbbLoadDof2D nelx nely then -1 else 0
theorem mbbLoad2D_def (nelx nely : ℕ) :
    mbbLoad2D nelx nely = fun g ↦ if g = mbbLoadDof2D nelx nely then -1 else 0 := by rfl
@[simp, grind =] theorem mbbLoad2D_apply (nelx nely : ℕ) (g : Fin (dofCount2D nelx nely)) :
    mbbLoad2D nelx nely g = if g = mbbLoadDof2D nelx nely then -1 else 0 := by rfl

/-- Whenever `1 ≤ nelx ∨ 1 ≤ nely`, the top-left vertical load DOF `mbbLoadDof2D nelx nely` is
not constrained by `mbbFixedDofs2D nelx nely`. -/
theorem mbbLoadDof2D_notMem_mbbFixedDofs2D {nelx nely : ℕ} (h : 1 ≤ nelx ∨ 1 ≤ nely) :
    mbbLoadDof2D nelx nely ∉ mbbFixedDofs2D nelx nely := by
  rw [mem_mbbFixedDofs2D_iff]; rintro (hrol | ⟨iy, hsym⟩)
  · rw [mbbLoadDof2D_def, mbbRollerDof2D_def, nodeDof2D_eq_iff, Prod.mk.injEq] at hrol
    have hx : 0 = nelx := by simpa using congrArg Fin.val hrol.1.1
    have hy : nely = 0 := by simpa using congrArg Fin.val hrol.1.2
    omega
  · rw [mbbLoadDof2D_def, nodeDof2D_eq_iff] at hsym; exact absurd hsym.2 (by decide)

/-- Whenever `1 ≤ nelx ∨ 1 ≤ nely`, there exists an `mbbFixedDofs2D`-admissible displacement
pairing nontrivially with `mbbLoad2D nelx nely`. -/
theorem exists_admissible_dotProduct_mbbLoad2D_ne_zero {nelx nely : ℕ} (h : 1 ≤ nelx ∨ 1 ≤ nely) :
    ∃ v : Fin (dofCount2D nelx nely) → ℝ,
      (∀ g ∈ mbbFixedDofs2D nelx nely, v g = 0) ∧ dotProduct v (mbbLoad2D nelx nely) ≠ 0 :=
  exists_admissible_dotProduct_ne_zero (mbbLoadDof2D_notMem_mbbFixedDofs2D h) (by simp)

private lemma q1CellRigid2D {nelx nely : ℕ} {E₀ ν : ℝ} (hE₀ : 0 < E₀) (hν_gt : -1 < ν)
    (hν_lt : ν < 1) {u : Fin (dofCount2D nelx nely) → ℝ} (p : Fin nelx × Fin nely)
    (h : elemStrainEnergy (q1ElemStiffness E₀ ν) (elemDisp (q1LocalToGlobal2D nelx nely) u p) = 0) :
    ∃ a₀ b₀ ω : ℝ,
      u (nodeDof2D nelx nely (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) 0) = a₀ ∧
      u (nodeDof2D nelx nely (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) 1) = b₀ ∧
      u (nodeDof2D nelx nely (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, by omega⟩) 0) = a₀ ∧
      u (nodeDof2D nelx nely (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, by omega⟩) 1) = b₀ - ω ∧
      u (nodeDof2D nelx nely (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩) 0) = a₀ + ω ∧
      u (nodeDof2D nelx nely (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩) 1) = b₀ - ω ∧
      u (nodeDof2D nelx nely (⟨p.1.val, by omega⟩, ⟨p.2.val + 1, by omega⟩) 0) = a₀ + ω ∧
      u (nodeDof2D nelx nely (⟨p.1.val, by omega⟩, ⟨p.2.val + 1, by omega⟩) 1) = b₀ := by
  simpa [elemDisp_q1LocalToGlobal2D_apply, q1LocalDof2D_def, q1CornerNode2D_def] using
    (elemStrainEnergy_q1ElemStiffness_eq_zero_iff hE₀ hν_gt hν_lt _).mp h

/-- Discrete Korn/rigid-motion uniqueness theorem for the half-MBB beam on a `nelx × nely` mesh
with `1 ≤ nelx`, `1 ≤ nely`, `0 < E₀`, and `-1 < ν < 1`: left-edge horizontal symmetry plus the
bottom-right vertical roller eliminates all global rigid motions. -/
theorem eq_zero_of_mbbFixedDofs2D_of_forall_q1StrainEnergy_zero {nelx nely : ℕ}
    (hnelx : 1 ≤ nelx) (hnely : 1 ≤ nely) {E₀ ν : ℝ} (hE₀ : 0 < E₀)
    (hν_gt : -1 < ν) (hν_lt : ν < 1) {u : Fin (dofCount2D nelx nely) → ℝ}
    (hfix : ∀ g ∈ mbbFixedDofs2D nelx nely, u g = 0)
    (hstrain : ∀ p : Fin nelx × Fin nely,
      elemStrainEnergy (q1ElemStiffness E₀ ν) (elemDisp (q1LocalToGlobal2D nelx nely) u p) = 0) :
    u = 0 := by
  have hux : ∀ (nx : ℕ) (hnx : nx < nelx + 1) (ny : Fin (nely + 1)),
      u (nodeDof2D nelx nely (⟨nx, hnx⟩, ny) 0) = 0 := by
    intro nx; induction nx with
    | zero =>
      intro hnx ny; rw [show (⟨0, hnx⟩ : Fin (nelx + 1)) = 0 from rfl]
      exact hfix _ (mem_mbbFixedDofs2D_iff.mpr (Or.inr ⟨ny, rfl⟩))
    | succ nx ih =>
      intro hnx ny
      let iy : ℕ := min ny.val (nely - 1)
      let p : Fin nelx × Fin nely := (⟨nx, by omega⟩, ⟨iy, by omega⟩)
      obtain ⟨a₀, b₀, ω, e0, -, e2, -, e4, -, e6, -⟩ :=
        q1CellRigid2D hE₀ hν_gt hν_lt p (hstrain p)
      dsimp [p] at e0 e2 e4 e6
      by_cases hny : ny.val < nely
      · rw [show ny = ⟨iy, by omega⟩ from Fin.ext (by dsimp [iy]; omega)]
        have hprev := ih (by omega) ⟨iy, by omega⟩; linarith
      · rw [show ny = ⟨iy + 1, by omega⟩ from Fin.ext (by dsimp [iy]; have := ny.isLt; omega)]
        have hprev := ih (by omega) ⟨iy + 1, by omega⟩; linarith
  have hcell_y : ∀ p : Fin nelx × Fin nely, ∃ b₀ : ℝ,
      u (nodeDof2D nelx nely (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) 1) = b₀ ∧
      u (nodeDof2D nelx nely (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, by omega⟩) 1) = b₀ ∧
      u (nodeDof2D nelx nely (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩) 1) = b₀ ∧
      u (nodeDof2D nelx nely (⟨p.1.val, by omega⟩, ⟨p.2.val + 1, by omega⟩) 1) = b₀ := fun p ↦ by
    obtain ⟨a₀, b₀, ω, e0, e1, -, e3, -, e5, e6, e7⟩ := q1CellRigid2D hE₀ hν_gt hν_lt p (hstrain p)
    have hx0 := hux p.1.val (by omega) ⟨p.2.val, by omega⟩
    have hx6 := hux p.1.val (by omega) ⟨p.2.val + 1, by omega⟩
    exact ⟨b₀, e1, by linarith, by linarith, e7⟩
  have huy_bot : ∀ (k : ℕ) (hk : k ≤ nelx),
      u (nodeDof2D nelx nely (⟨nelx - k, by omega⟩, 0) 1) = 0 := by
    intro k; induction k with
    | zero =>
      intro _; rw [show (⟨nelx - 0, by omega⟩ : Fin (nelx + 1)) = Fin.last nelx from
        Fin.ext (by simp)]
      exact hfix _ (mem_mbbFixedDofs2D_iff.mpr (Or.inl (mbbRollerDof2D_def nelx nely).symm))
    | succ k ih =>
      intro hk; let p : Fin nelx × Fin nely := (⟨nelx - (k + 1), by omega⟩, ⟨0, hnely⟩)
      obtain ⟨b₀, hy0, hy1, -, -⟩ := hcell_y p
      have hstep : (⟨(nelx - (k + 1)) + 1, by omega⟩ : Fin (nelx + 1)) = ⟨nelx - k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp [p] at hy0 hy1; have hih := ih (by omega); rw [← hstep] at hih; linarith
  have huy : ∀ (nx : ℕ) (hnx : nx < nelx + 1) (ny : ℕ) (hny : ny < nely + 1),
      u (nodeDof2D nelx nely (⟨nx, hnx⟩, ⟨ny, hny⟩) 1) = 0 := by
    intro nx hnx ny; induction ny with
    | zero =>
      intro hny
      rw [show (⟨nx, hnx⟩ : Fin (nelx + 1)) = ⟨nelx - (nelx - nx), by omega⟩ from
        Fin.ext (by dsimp; omega), show (⟨0, hny⟩ : Fin (nely + 1)) = 0 from rfl]
      exact huy_bot (nelx - nx) (Nat.sub_le _ _)
    | succ ny ih =>
      intro hny; let ix : ℕ := min nx (nelx - 1)
      let p : Fin nelx × Fin nely := (⟨ix, by omega⟩, ⟨ny, by omega⟩)
      obtain ⟨b₀, hy0, hy1, hy2, hy3⟩ := hcell_y p
      dsimp [p] at hy0 hy1 hy2 hy3; have hprev := ih (by omega)
      by_cases hlt : nx < nelx
      · have hnx_eq : (⟨nx, hnx⟩ : Fin (nelx + 1)) = ⟨ix, by omega⟩ :=
          Fin.ext (by dsimp [ix]; omega)
        rw [hnx_eq] at hprev ⊢; linarith
      · have hnx_eq : (⟨nx, hnx⟩ : Fin (nelx + 1)) = ⟨ix + 1, by omega⟩ :=
          Fin.ext (by dsimp [ix]; omega)
        rw [hnx_eq] at hprev ⊢; linarith
  ext g; obtain ⟨⟨⟨nx, ny⟩, dir⟩, rfl⟩ := (nodeDof2DEquiv nelx nely).surjective g
  fin_cases dir <;> [exact hux nx.val nx.isLt ny; exact huy nx.val nx.isLt ny.val ny.isLt]

/-- Unconditional positive definiteness of the assembled $Q_1$ stiffness quadratic form on the 2D
half-MBB beam for `1 ≤ nelx`, `1 ≤ nely`, `0 < E₀`, `-1 < ν < 1`, and `∀ p, 0 < w p`. -/
theorem pos_quad_mbb2D {nelx nely : ℕ} (hnelx : 1 ≤ nelx) (hnely : 1 ≤ nely) {E₀ ν : ℝ}
    (hE₀ : 0 < E₀) (hν_gt : -1 < ν) (hν_lt : ν < 1) {w : Fin nelx × Fin nely → ℝ}
    (hw : ∀ p, 0 < w p) {u : Fin (dofCount2D nelx nely) → ℝ}
    (hfix : ∀ g ∈ mbbFixedDofs2D nelx nely, u g = 0) (hu : u ≠ 0) :
    0 < dotProduct u ((assembledStiffness (q1LocalToGlobal2D nelx nely)
      (fun _ ↦ q1ElemStiffness E₀ ν) w).mulVec u) :=
  pos_quad_assembledStiffness_of_strain_zero (posSemidef_q1ElemStiffness hE₀ hν_gt hν_lt) hw hu
    (eq_zero_of_mbbFixedDofs2D_of_forall_q1StrainEnergy_zero hnelx hnely hE₀ hν_gt hν_lt hfix)

end HalfMBB2D

end Papers.arxiv_1902_00877
