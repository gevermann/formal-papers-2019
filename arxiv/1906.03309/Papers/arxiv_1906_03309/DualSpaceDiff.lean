module

public import Papers.arxiv_1906_03309.DualSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Subdifferential

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Yan Xu, "An optimal
   transport problem with backward martingale constraints motivated by insider trading",
   arXiv:1906.03309, https://arxiv.org/abs/1906.03309, DOI: https://doi.org/10.1214/21-aap1678.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Differentiability of the Dual Function $\phi_G$ (`arXiv:1906.03309`, Appendix B Part 2)

Formalizes Appendix B Part 2 (`\label{lem:21}`–`\label{lem:25}`, `\label{th:9}`) of Kramkov–Xu:
- Classical and boundary-extended gradients `HasClassicPhiGradAt`, `domClassicGradPhi`,
  `classicPhiGrad`, `HasPhiGradAt`, `domGradPhi`, `phiGrad`, `DcPhi`, measurability, full measure
  and closure of `domClassicGradPhi`, and slice representation of `G \ udomArg G` (`eq:33`).
- Interior subdifferential characterization (`lemma_21`), segment propagation (`lemma_22`),
  non-intersection (`lemma_23`), and non-$G$ uniqueness (`lemma_24`).
- Boundary face decomposition `bdFace`, finiteness (`≤ 2`) of `udomArg G \ domGradPhi G`
  (`lemma_25`), and structural summary (`theorem_9_expanded`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

/-! ### 0. Internal Monotonicity, Reflection, and Linear Helpers -/

private theorem mono_cost {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {r s : ℝ × ℝ}
    (hr : r ∈ G) (hs : s ∈ G) : 0 ≤ cost r s :=
  (isMonotoneSet_def G).1 ((isMaximalMonotoneSet_def G).1 hG).1 r hr s hs

private theorem monotone_pair_order {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {a b : ℝ × ℝ} (ha : a ∈ G) (hb : b ∈ G) :
    (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2) := by
  have hc := mono_cost hG ha hb; rw [cost_apply] at hc
  rcases le_or_gt a.1 b.1 with h1 | h1 <;> rcases le_or_gt a.2 b.2 with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · rcases eq_or_lt_of_le h1 with h1e | _ <;> [exact Or.inr ⟨h1e.ge, h2.le⟩; nlinarith]
  · rcases eq_or_lt_of_le h2 with h2e | _ <;> [exact Or.inr ⟨h1.le, h2e.ge⟩; nlinarith]
  · exact Or.inr ⟨h1.le, h2.le⟩

private theorem mem_interior_iff_of_ordConnected {P : Set ℝ} (hP : P.OrdConnected) {y : ℝ} :
    y ∈ interior P ↔ (∃ u ∈ P, u < y) ∧ (∃ v ∈ P, y < v) := by
  refine ⟨fun hy ↦ ?_, fun ⟨⟨u, hu, huy⟩, ⟨v, hv, hyv⟩⟩ ↦
    mem_interior.2 ⟨Ioo u v, Ioo_subset_Icc_self.trans (hP.out hu hv), isOpen_Ioo, huy, hyv⟩⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  refine ⟨⟨y - ε / 2, hb ?_, by linarith⟩, ⟨y + ε / 2, hb ?_, by linarith⟩⟩ <;>
    · simp [abs_of_pos hε]; linarith

private theorem clm_eq_grad_lin (L : (ℝ × ℝ) →L[ℝ] ℝ) :
    L = L (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      L (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ := ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by
  have hv : (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  (conv_lhs => rw [hv, map_add, map_smul, map_smul]); simp [smul_eq_mul, mul_comm]

private def euclidBilinear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ euclidInner
  (fun _ _ _ ↦ by simp [euclidInner_apply]; ring) (fun _ _ _ ↦ by simp [euclidInner_apply]; ring)
  (fun _ _ _ ↦ by simp [euclidInner_apply]; ring) (fun _ _ _ ↦ by simp [euclidInner_apply]; ring)
private theorem euclidBilinear_apply (u v : ℝ × ℝ) : euclidBilinear u v = euclidInner u v := rfl

private theorem neg_preimage_isMaximalMonotoneSet {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) : IsMaximalMonotoneSet ((fun x ↦ -x) ⁻¹' G) :=
  (isMaximalMonotoneSet_iff_pointwise _).2
    ⟨(isMonotoneSet_def _).2 fun _ hr _ hs ↦
      (mono_cost hG hr hs).trans_eq (by simp [cost_apply]; ring),
     fun z hz ↦ ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (-z) fun r hr ↦
      (hz (-r) (by simpa using hr)).trans_eq (by simp [cost_apply]; ring)⟩

private theorem phiG_neg_preimage (G : Set (ℝ × ℝ)) (w : ℝ × ℝ) :
    phiG ((fun x ↦ -x) ⁻¹' G) w = phiG G (-w) := by
  refine le_antisymm ?_ ?_ <;> exact le_phiG_iff.2 fun x hx ↦
    (phiG_le_cost (x := -x) (by simpa using hx)).trans_eq
      (congrArg (Coe.coe : ℝ → EReal) (by simp [cost_apply]; ring))

private theorem mem_ArgG_neg_preimage (G : Set (ℝ × ℝ)) (x y : ℝ × ℝ) :
    x ∈ ArgG ((fun x ↦ -x) ⁻¹' G) y ↔ -x ∈ ArgG G (-y) := by
  simp only [mem_ArgG_iff, mem_preimage, phiG_neg_preimage, cost_apply, Prod.fst_neg,
    Prod.snd_neg, show (-x.1 - -y.1) * (-x.2 - -y.2) = (x.1 - y.1) * (x.2 - y.2) from by ring]

/-! ### 1. Classical and Boundary Gradients, $D^c \phi$, and Measurability -/

/-- Classical Fréchet differentiability of $\phi_G$ at an interior point
$y \in \mathrm{int}(\mathrm{dom}\,\phi_G)$ with gradient $g$. -/
def HasClassicPhiGradAt (G : Set (ℝ × ℝ)) (y g : ℝ × ℝ) : Prop :=
  y ∈ interior (domPhi G) ∧ HasFDerivAt (fun z ↦ (phiG G z).toReal)
    (g.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + g.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y
theorem hasClassicPhiGradAt_def (G : Set (ℝ × ℝ)) (y g : ℝ × ℝ) :
    HasClassicPhiGradAt G y g ↔ y ∈ interior (domPhi G) ∧ HasFDerivAt (fun z ↦ (phiG G z).toReal)
      (g.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + g.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := Iff.rfl
theorem HasClassicPhiGradAt.mem_interior {G : Set (ℝ × ℝ)} {y g : ℝ × ℝ}
    (h : HasClassicPhiGradAt G y g) : y ∈ interior (domPhi G) := h.1
theorem HasClassicPhiGradAt.hasFDerivAt {G : Set (ℝ × ℝ)} {y g : ℝ × ℝ}
    (h : HasClassicPhiGradAt G y g) : HasFDerivAt (fun z ↦ (phiG G z).toReal)
      (g.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + g.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := h.2
theorem HasClassicPhiGradAt.unique {G : Set (ℝ × ℝ)} {y g₁ g₂ : ℝ × ℝ}
    (h₁ : HasClassicPhiGradAt G y g₁) (h₂ : HasClassicPhiGradAt G y g₂) : g₁ = g₂ :=
  have heq := h₁.hasFDerivAt.unique h₂.hasFDerivAt
  Prod.ext (by simpa using DFunLike.congr_fun heq (1, 0))
    (by simpa using DFunLike.congr_fun heq (0, 1))

/-- Interior classical gradient domain
$\mathrm{int}(\mathrm{dom}\,\phi_G) \cap \mathrm{dom}(\nabla \phi_G)$. -/
def domClassicGradPhi (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {y ∈ interior (domPhi G) | ∃ g, HasClassicPhiGradAt G y g}
theorem domClassicGradPhi_def (G : Set (ℝ × ℝ)) :
    domClassicGradPhi G = {y ∈ interior (domPhi G) | ∃ g, HasClassicPhiGradAt G y g} := (rfl)
@[simp] theorem mem_domClassicGradPhi_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ domClassicGradPhi G ↔ y ∈ interior (domPhi G) ∧ ∃ g, HasClassicPhiGradAt G y g := Iff.rfl
theorem mem_domClassicGradPhi_iff_exists {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ domClassicGradPhi G ↔ ∃ g, HasClassicPhiGradAt G y g :=
  ⟨fun h ↦ h.2, fun ⟨g, hg⟩ ↦ ⟨hg.mem_interior, g, hg⟩⟩
theorem domClassicGradPhi_subset_interior (G : Set (ℝ × ℝ)) :
    domClassicGradPhi G ⊆ interior (domPhi G) := fun _ h ↦ h.1
theorem mem_domClassicGradPhi_iff_differentiableAt {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ domClassicGradPhi G ↔
      y ∈ interior (domPhi G) ∧ DifferentiableAt ℝ (fun z ↦ (phiG G z).toReal) y :=
  ⟨fun ⟨hy, _, hg⟩ ↦ ⟨hy, hg.hasFDerivAt.differentiableAt⟩, fun ⟨hy, hd⟩ ↦
    ⟨hy, (fderiv ℝ (fun z ↦ (phiG G z).toReal) y (1, 0),
      fderiv ℝ (fun z ↦ (phiG G z).toReal) y (0, 1)), hy, (clm_eq_grad_lin _) ▸ hd.hasFDerivAt⟩⟩

/-- Classical gradient $\nabla \phi_G(y)$ on `domClassicGradPhi G` (and `(0, 0)` outside). -/
def classicPhiGrad (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ × ℝ := by
  classical exact if h : ∃ g, HasClassicPhiGradAt G y g then Classical.choose h else (0, 0)
theorem classicPhiGrad_def (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : classicPhiGrad G y = by
    classical exact if h : ∃ g, HasClassicPhiGradAt G y g then Classical.choose h else (0, 0) :=
  (rfl)
theorem classicPhiGrad_eq_of_hasClassicPhiGradAt {G : Set (ℝ × ℝ)} {y g : ℝ × ℝ}
    (h : HasClassicPhiGradAt G y g) : classicPhiGrad G y = g := by
  classical rw [classicPhiGrad_def]; split_ifs with hex
  exacts [(Classical.choose_spec hex).unique h, absurd ⟨g, h⟩ hex]
theorem hasClassicPhiGradAt_classicPhiGrad {G : Set (ℝ × ℝ)} {y : ℝ × ℝ}
    (hy : y ∈ domClassicGradPhi G) : HasClassicPhiGradAt G y (classicPhiGrad G y) :=
  let ⟨_, hg⟩ := hy.2; (classicPhiGrad_eq_of_hasClassicPhiGradAt hg).symm ▸ hg
theorem classicPhiGrad_eq_zero_of_notMem {G : Set (ℝ × ℝ)} {y : ℝ × ℝ}
    (hy : y ∉ domClassicGradPhi G) : classicPhiGrad G y = (0, 0) := by
  classical rw [classicPhiGrad_def]; split_ifs with hex
  exacts [absurd (mem_domClassicGradPhi_iff_exists.2 hex) hy, rfl]
theorem classicPhiGrad_eq_fderiv {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} (hy : y ∈ domClassicGradPhi G) :
    classicPhiGrad G y = (fderiv ℝ (fun z ↦ (phiG G z).toReal) y (1, 0),
        fderiv ℝ (fun z ↦ (phiG G z).toReal) y (0, 1)) := by
  have hf := (hasClassicPhiGradAt_classicPhiGrad hy).hasFDerivAt.fderiv; ext <;> simp [hf]
theorem measurableSet_domClassicGradPhi (G : Set (ℝ × ℝ)) :
    MeasurableSet (domClassicGradPhi G) :=
  (show domClassicGradPhi G = interior (domPhi G) ∩
      {y | DifferentiableAt ℝ (fun z ↦ (phiG G z).toReal) y} from
    Set.ext fun _ ↦ mem_domClassicGradPhi_iff_differentiableAt) ▸
  isOpen_interior.measurableSet.inter (measurableSet_of_differentiableAt ℝ _)
theorem measurable_classicPhiGrad (G : Set (ℝ × ℝ)) : Measurable (classicPhiGrad G) := by
  classical
  exact (show classicPhiGrad G = fun y ↦ if y ∈ domClassicGradPhi G then
      (fderiv ℝ (fun z ↦ (phiG G z).toReal) y (1, 0),
        fderiv ℝ (fun z ↦ (phiG G z).toReal) y (0, 1)) else (0, 0) from funext fun y ↦ by
    split_ifs with hy
    exacts [classicPhiGrad_eq_fderiv hy, classicPhiGrad_eq_zero_of_notMem hy]) ▸
    ((measurable_fderiv_apply_const ℝ _ (1, 0)).prodMk
      (measurable_fderiv_apply_const ℝ _ (0, 1))).ite
      (measurableSet_domClassicGradPhi G) measurable_const

/-- Extended gradient $\nabla \phi_G(y)$ on $\mathrm{dom}\,\phi_G$: classical Fréchet gradient on
$\mathrm{int}(\mathrm{dom}\,\phi_G)$ and uniform interior-sequence limit on
$\partial(\mathrm{dom}\,\phi_G)$. -/
def HasPhiGradAt (G : Set (ℝ × ℝ)) (y g : ℝ × ℝ) : Prop :=
  y ∈ domPhi G ∧ ((y ∈ interior (domPhi G) ∧ HasClassicPhiGradAt G y g) ∨
    (y ∈ relBoundary (domPhi G) ∧ y ∈ closure (domClassicGradPhi G) ∧
      ∀ yn : ℕ → ℝ × ℝ, (∀ n, yn n ∈ domClassicGradPhi G) →
        Tendsto yn atTop (𝓝 y) → Tendsto (fun n ↦ classicPhiGrad G (yn n)) atTop (𝓝 g)))
theorem hasPhiGradAt_def (G : Set (ℝ × ℝ)) (y g : ℝ × ℝ) :
    HasPhiGradAt G y g ↔ y ∈ domPhi G ∧ ((y ∈ interior (domPhi G) ∧ HasClassicPhiGradAt G y g) ∨
      (y ∈ relBoundary (domPhi G) ∧ y ∈ closure (domClassicGradPhi G) ∧
        ∀ yn : ℕ → ℝ × ℝ, (∀ n, yn n ∈ domClassicGradPhi G) →
          Tendsto yn atTop (𝓝 y) → Tendsto (fun n ↦ classicPhiGrad G (yn n)) atTop (𝓝 g))) :=
  Iff.rfl
theorem HasPhiGradAt.mem_domPhi {G : Set (ℝ × ℝ)} {y g : ℝ × ℝ} (h : HasPhiGradAt G y g) :
    y ∈ domPhi G := h.1
private theorem disjoint_interior_relBoundary (A : Set (ℝ × ℝ)) :
    Disjoint (interior A) (relBoundary A) := Set.disjoint_left.2 fun _ hy hbd ↦
  (mem_relBoundary_iff.1 hbd).2 (interior_subset_intrinsicInterior hy)
theorem HasPhiGradAt.unique {G : Set (ℝ × ℝ)} {y g₁ g₂ : ℝ × ℝ}
    (h₁ : HasPhiGradAt G y g₁) (h₂ : HasPhiGradAt G y g₂) : g₁ = g₂ := by
  rcases h₁.2 with ⟨hy, hg₁⟩ | ⟨hbd, hcl, hlim₁⟩ <;>
    rcases h₂.2 with ⟨hy', hg₂⟩ | ⟨hbd', _, hlim₂⟩
  exacts [hg₁.unique hg₂, absurd hbd' (Set.disjoint_left.1 (disjoint_interior_relBoundary _) hy),
    absurd hbd (Set.disjoint_left.1 (disjoint_interior_relBoundary _) hy'),
    let ⟨yn, hyn_mem, hyn_lim⟩ := mem_closure_iff_seq_limit.1 hcl
    tendsto_nhds_unique (hlim₁ yn hyn_mem hyn_lim) (hlim₂ yn hyn_mem hyn_lim)]
theorem hasPhiGradAt_iff_hasClassicPhiGradAt_of_mem_interior {G : Set (ℝ × ℝ)} {y g : ℝ × ℝ}
    (hy : y ∈ interior (domPhi G)) : HasPhiGradAt G y g ↔ HasClassicPhiGradAt G y g :=
  ⟨fun h ↦ h.2.elim And.right fun ⟨hbd, _⟩ ↦
      absurd hbd (Set.disjoint_left.1 (disjoint_interior_relBoundary _) hy),
   fun h ↦ ⟨interior_subset hy, Or.inl ⟨hy, h⟩⟩⟩

/-- Gradient domain $\mathrm{dom}(\nabla \phi_G)$. -/
def domGradPhi (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {y ∈ domPhi G | ∃ g, HasPhiGradAt G y g}
theorem domGradPhi_def (G : Set (ℝ × ℝ)) :
    domGradPhi G = {y ∈ domPhi G | ∃ g, HasPhiGradAt G y g} := (rfl)
theorem mem_domGradPhi_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ domGradPhi G ↔ y ∈ domPhi G ∧ ∃ g, HasPhiGradAt G y g := Iff.rfl
@[simp] theorem mem_domGradPhi_iff_exists {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ domGradPhi G ↔ ∃ g, HasPhiGradAt G y g :=
  ⟨fun h ↦ h.2, fun ⟨g, hg⟩ ↦ ⟨hg.mem_domPhi, g, hg⟩⟩
theorem domGradPhi_subset_domPhi (G : Set (ℝ × ℝ)) : domGradPhi G ⊆ domPhi G := fun _ h ↦ h.1
theorem domClassicGradPhi_subset_domGradPhi (G : Set (ℝ × ℝ)) :
    domClassicGradPhi G ⊆ domGradPhi G := fun _ hy ↦
  ⟨interior_subset hy.1, classicPhiGrad G _, interior_subset hy.1,
    Or.inl ⟨hy.1, hasClassicPhiGradAt_classicPhiGrad hy⟩⟩
theorem domGradPhi_inter_interior_eq (G : Set (ℝ × ℝ)) :
    domGradPhi G ∩ interior (domPhi G) = domClassicGradPhi G :=
  Set.ext fun _ ↦ ⟨fun ⟨⟨_, g, hg⟩, hyI⟩ ↦ mem_domClassicGradPhi_iff_exists.2
      ⟨g, (hasPhiGradAt_iff_hasClassicPhiGradAt_of_mem_interior hyI).1 hg⟩,
    fun hy ↦ ⟨domClassicGradPhi_subset_domGradPhi G hy, hy.1⟩⟩

/-- Gradient $\nabla \phi_G(y)$ on `domGradPhi G` (and `(0, 0)` outside). -/
def phiGrad (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ × ℝ := by
  classical exact if h : ∃ g, HasPhiGradAt G y g then Classical.choose h else (0, 0)
theorem phiGrad_def (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : phiGrad G y = by
    classical exact if h : ∃ g, HasPhiGradAt G y g then Classical.choose h else (0, 0) := (rfl)
theorem phiGrad_eq_of_hasPhiGradAt {G : Set (ℝ × ℝ)} {y g : ℝ × ℝ}
    (h : HasPhiGradAt G y g) : phiGrad G y = g := by
  classical rw [phiGrad_def]; split_ifs with hex
  exacts [(Classical.choose_spec hex).unique h, absurd ⟨g, h⟩ hex]
theorem hasPhiGradAt_phiGrad {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} (hy : y ∈ domGradPhi G) :
    HasPhiGradAt G y (phiGrad G y) :=
  let ⟨_, hg⟩ := hy.2; (phiGrad_eq_of_hasPhiGradAt hg).symm ▸ hg
theorem phiGrad_eq_zero_of_notMem {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} (hy : y ∉ domGradPhi G) :
    phiGrad G y = (0, 0) := by
  classical rw [phiGrad_def]; split_ifs with hex
  exacts [absurd (mem_domGradPhi_iff_exists.2 hex) hy, rfl]
theorem phiGrad_eq_classicPhiGrad {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} (hy : y ∈ interior (domPhi G)) :
    phiGrad G y = classicPhiGrad G y := by
  by_cases h : y ∈ domClassicGradPhi G
  · exact phiGrad_eq_of_hasPhiGradAt ((hasPhiGradAt_iff_hasClassicPhiGradAt_of_mem_interior hy).2
      (hasClassicPhiGradAt_classicPhiGrad h))
  · rw [phiGrad_eq_zero_of_notMem fun hg ↦ h ((domGradPhi_inter_interior_eq G).subset ⟨hg, hy⟩),
      classicPhiGrad_eq_zero_of_notMem h]

/-- The $c$-differential operator
$D^c \phi_G(y) = (y_1 - \partial_2 \phi_G(y), y_2 - \partial_1 \phi_G(y))$. -/
def DcPhi (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ × ℝ := (y.1 - (phiGrad G y).2, y.2 - (phiGrad G y).1)
theorem DcPhi_def (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    DcPhi G y = (y.1 - (phiGrad G y).2, y.2 - (phiGrad G y).1) := (rfl)
@[simp] theorem DcPhi_apply (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    DcPhi G y = (y.1 - (phiGrad G y).2, y.2 - (phiGrad G y).1) := (rfl)

theorem measurableSet_relBoundary (A : Set (ℝ × ℝ)) : MeasurableSet (relBoundary A) := by
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.1
    (isOpen_interior (s := ((↑) ⁻¹' A : Set (affineSpan ℝ A))))
  refine (show relBoundary A = closure A \ (U ∩ affineSpan ℝ A) from Set.ext fun x ↦ by
    simp only [mem_relBoundary_iff, Set.mem_sdiff, mem_intrinsicInterior, mem_inter_iff,
      SetLike.mem_coe]
    exact and_congr_right fun _ ↦ not_congr
      ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨by simpa only [← hU_eq, mem_preimage] using hy, y.2⟩,
       fun ⟨hxU, hxA⟩ ↦ ⟨⟨x, hxA⟩, by simpa only [← hU_eq, mem_preimage] using hxU, rfl⟩⟩) ▸
    isClosed_closure.measurableSet.diff (hU_open.measurableSet.inter
      (AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ A)).measurableSet)

private def oscGood (S : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  ⋂ k : ℕ, ⋃ m : ℕ, {y : ℝ × ℝ | ∀ z₁ ∈ S, ∀ z₂ ∈ S, dist z₁ y < 1 / ((m : ℝ) + 1) →
    dist z₂ y < 1 / ((m : ℝ) + 1) → dist (F z₁) (F z₂) ≤ 1 / ((k : ℝ) + 1)}

private theorem measurableSet_oscGood (S : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ) :
    MeasurableSet (oscGood S F) :=
  MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦ IsClosed.measurableSet <| by
    rw [← isOpen_compl_iff, show ({y : ℝ × ℝ | ∀ z₁ ∈ S, ∀ z₂ ∈ S,
        dist z₁ y < 1 / ((m : ℝ) + 1) → dist z₂ y < 1 / ((m : ℝ) + 1) →
          dist (F z₁) (F z₂) ≤ 1 / ((k : ℝ) + 1)})ᶜ = ⋃ z₁ ∈ S, ⋃ z₂ ∈ S,
        ⋃ (_ : 1 / ((k : ℝ) + 1) < dist (F z₁) (F z₂)),
          (Metric.ball z₁ (1 / ((m : ℝ) + 1)) ∩ Metric.ball z₂ (1 / ((m : ℝ) + 1))) from by
      ext y; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le, mem_iUnion,
        mem_inter_iff, Metric.mem_ball, exists_prop, dist_comm y]
      exact ⟨fun ⟨a, ha, b, hb, h1, h2, hd⟩ ↦ ⟨a, ha, b, hb, hd, h1, h2⟩,
        fun ⟨a, ha, b, hb, hd, h1, h2⟩ ↦ ⟨a, ha, b, hb, h1, h2, hd⟩⟩]
    exact isOpen_biUnion fun _ _ ↦ isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦
      Metric.isOpen_ball.inter Metric.isOpen_ball

private theorem mem_closure_inter_oscGood_iff {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} {y : ℝ × ℝ} :
    y ∈ closure S ∩ oscGood S F ↔ y ∈ closure S ∧ ∃ g : ℝ × ℝ, ∀ yn : ℕ → ℝ × ℝ,
      (∀ n, yn n ∈ S) → Tendsto yn atTop (𝓝 y) → Tendsto (fun n ↦ F (yn n)) atTop (𝓝 g) := by
  refine ⟨fun ⟨hy, hosc⟩ ↦ ?_, fun ⟨hy, g, hlim⟩ ↦ ⟨hy, mem_iInter.2 fun k ↦ ?_⟩⟩
  · obtain ⟨wn, hwn_mem, hwn_lim⟩ := mem_closure_iff_seq_limit.1 hy
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦
      let ⟨k, hk⟩ := exists_nat_one_div_lt hε; let ⟨m, hm⟩ := mem_iUnion.1 (mem_iInter.1 hosc k)
      let ⟨N, hN⟩ := Metric.tendsto_atTop.1 hwn_lim (1 / ((m : ℝ) + 1)) (by positivity)
      ⟨N, fun p hp q hq ↦ (hm _ (hwn_mem p) _ (hwn_mem q) (hN p hp) (hN q hq)).trans_lt hk⟩)
    refine ⟨hy, g, fun yn hyn_mem hyn_lim ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨m, hm⟩ := mem_iUnion.1 (mem_iInter.1 hosc k)
    have hball := Metric.ball_mem_nhds y (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
    filter_upwards [hyn_lim hball, hwn_lim hball, hg (Metric.ball_mem_nhds g (half_pos hε))] with
      n h1 h2 h3
    exact (dist_triangle _ (F (wn n)) g).trans_lt (by
      linarith [hk, hm _ (hyn_mem n) _ (hwn_mem n) (Metric.mem_ball.1 h1) (Metric.mem_ball.1 h2),
        Metric.mem_ball.1 h3])
  · by_contra hnot; simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_forall, not_le] at hnot
    choose z₁ hz₁ z₂ hz₂ hd₁ hd₂ hdist using hnot
    have mk_lim (w : ℕ → ℝ × ℝ) (hd : ∀ n, dist (w n) y < 1 / ((n : ℝ) + 1)) :
        Tendsto w atTop (𝓝 y) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
      (fun _ ↦ dist_nonneg) (fun n ↦ (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.1 ((hlim z₁ hz₁ (mk_lim z₁ hd₁)).dist
      (hlim z₂ hz₂ (mk_lim z₂ hd₂))) (1 / ((k : ℝ) + 1)) (by positivity)).exists
    rw [Real.dist_eq, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at hN
    exact absurd hN (not_lt_of_gt (hdist N))

theorem measurableSet_domGradPhi (G : Set (ℝ × ℝ)) : MeasurableSet (domGradPhi G) :=
  (show domGradPhi G = domClassicGradPhi G ∪ ({y | (⊥ : EReal) < phiG G y} ∩
      relBoundary (domPhi G) ∩ (closure (domClassicGradPhi G) ∩
        oscGood (domClassicGradPhi G) (classicPhiGrad G))) from by
    ext y; refine ⟨fun ⟨hy_dom, g, hg⟩ ↦ hg.2.elim
        (fun ⟨_, hc⟩ ↦ Or.inl (mem_domClassicGradPhi_iff_exists.2 ⟨g, hc⟩))
        fun ⟨hbd, hcl, hlim⟩ ↦ Or.inr ⟨⟨mem_domPhi_iff.1 hy_dom, hbd⟩,
          mem_closure_inter_oscGood_iff.2 ⟨hcl, g, hlim⟩⟩,
      fun h ↦ h.elim (fun h' ↦ domClassicGradPhi_subset_domGradPhi G h')
        fun ⟨⟨hy_dom, hbd⟩, hosc⟩ ↦ let ⟨hcl, g, hlim⟩ := mem_closure_inter_oscGood_iff.1 hosc
          ⟨mem_domPhi_iff.2 hy_dom, g, mem_domPhi_iff.2 hy_dom, Or.inr ⟨hbd, hcl, hlim⟩⟩⟩) ▸
  (measurableSet_domClassicGradPhi G).union (((measurableSet_lt measurable_const
    (measurable_phiG G)).inter (measurableSet_relBoundary (domPhi G))).inter
    (isClosed_closure.measurableSet.inter
      (measurableSet_oscGood (domClassicGradPhi G) (classicPhiGrad G))))

theorem measurable_phiGrad (G : Set (ℝ × ℝ)) : Measurable (phiGrad G) := by
  classical
  let S := domClassicGradPhi G; let B := domGradPhi G ∩ relBoundary (domPhi G)
  by_cases hSne : S.Nonempty; swap
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    exact (show phiGrad G = fun _ ↦ (0, 0) from funext fun y ↦
      phiGrad_eq_zero_of_notMem fun hy ↦ (hasPhiGradAt_phiGrad hy).2.elim
        (fun ⟨_, hg⟩ ↦ by simpa [S, hSne] using mem_domClassicGradPhi_iff_exists.2 ⟨_, hg⟩)
        fun ⟨_, hcl, _⟩ ↦ by simp [S, hSne] at hcl) ▸ measurable_const
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (↥S)
  obtain ⟨d₀, hd₀, _⟩ := Metric.mem_closure_iff.1 (hD₀_dense ⟨_, hSne.some_mem⟩) 1 zero_lt_one
  obtain ⟨d, hd_surj⟩ := hD₀_cnt.exists_surjective ⟨d₀, hd₀⟩
  let u k := (d k).1.1; let ball (n k : ℕ) := Metric.ball (u k) (1 / ((n : ℝ) + 1))
  have hfind (n : ℕ) {y : ℝ × ℝ} (hy : y ∈ closure S) : ∃ k, y ∈ ball n k :=
    let ⟨z, hzS, hdz⟩ := Metric.mem_closure_iff.1 hy (1 / (2 * ((n : ℝ) + 1))) (by positivity)
    let ⟨a, ha, had⟩ :=
      Metric.mem_closure_iff.1 (hD₀_dense ⟨z, hzS⟩) (1 / (2 * ((n : ℝ) + 1))) (by positivity)
    let ⟨k, hk⟩ := hd_surj ⟨a, ha⟩
    ⟨k, Metric.mem_ball.2 <| by simpa only [u, hk] using
      (dist_triangle y z a.1).trans_lt ((add_lt_add hdz had).trans_eq (by field_simp; ring))⟩
  let idx (n : ℕ) y := if h : ∃ k, y ∈ ball n k then Nat.find h else 0
  have hidx_meas n : Measurable (idx n) := measurable_to_countable' fun k ↦ by
    have hb m : MeasurableSet (ball n m) := Metric.isOpen_ball.measurableSet
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show idx n ⁻¹' {0} = ball n 0 ∪ (⋃ m, ball n m)ᶜ from Set.ext fun y ↦ by
        by_cases h : ∃ m, y ∈ ball n m <;>
          [simp [idx, h, Nat.find_eq_zero]; simp [idx, not_exists.1 h]]]
      exact (hb 0).union (MeasurableSet.iUnion hb).compl
    · rw [show idx n ⁻¹' {k} = ball n k ∩ ⋂ j < k, (ball n j)ᶜ from Set.ext fun y ↦ by
        by_cases h : ∃ m, y ∈ ball n m <;>
          [simp [idx, h, Nat.find_eq_iff]; simp [idx, not_exists.1 h, hk0.symm]]]
      exact (hb k).inter (MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ (hb _).compl)
  have hbd_meas : Measurable (fun y ↦ if y ∈ B then phiGrad G y else (0, 0)) :=
    measurable_of_tendsto_metrizable
      (f := fun n y ↦ if y ∈ B then classicPhiGrad G (u (idx n y)) else (0, 0))
      (fun n ↦ ((measurable_from_top (f := fun k ↦ classicPhiGrad G (u k))).comp
        (hidx_meas n)).ite ((measurableSet_domGradPhi G).inter
          (measurableSet_relBoundary (domPhi G))) measurable_const)
      (tendsto_pi_nhds.2 fun y ↦ by
        by_cases hy : y ∈ B; swap; · simp only [hy, ↓reduceIte]; exact tendsto_const_nhds
        rcases (hasPhiGradAt_phiGrad hy.1).2 with ⟨hyI, _⟩ | ⟨_, hcl, hlim⟩
        · exact absurd hy.2 (Set.disjoint_left.1 (disjoint_interior_relBoundary _) hyI)
        · simpa only [hy, ↓reduceIte] using
            hlim _ (fun n ↦ (d (idx n y)).1.2) <| tendsto_iff_dist_tendsto_zero.2 <|
              squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by
                rw [dist_comm]; exact (Metric.mem_ball.1 <| by
                  dsimp only [idx]; split_ifs with h
                  exacts [Nat.find_spec h, absurd (hfind n hcl) h]).le)
                tendsto_one_div_add_atTop_nhds_zero_nat)
  exact (show phiGrad G = fun y ↦ if y ∈ S then classicPhiGrad G y else
      if y ∈ B then phiGrad G y else (0, 0) from funext fun y ↦ by
    split_ifs with hyS hyB
    exacts [phiGrad_eq_classicPhiGrad hyS.1, rfl, phiGrad_eq_zero_of_notMem fun hyG ↦
      (hasPhiGradAt_phiGrad hyG).2.elim (fun ⟨_, hg⟩ ↦ hyS (mem_domClassicGradPhi_iff_exists.2
        ⟨_, hg⟩)) fun ⟨hbd, _⟩ ↦ hyB ⟨hyG, hbd⟩]) ▸
    (measurable_classicPhiGrad G).ite (measurableSet_domClassicGradPhi G) hbd_meas

theorem measurable_DcPhi (G : Set (ℝ × ℝ)) : Measurable (DcPhi G) :=
  (measurable_fst.sub (measurable_snd.comp (measurable_phiGrad G))).prodMk
    (measurable_snd.sub (measurable_fst.comp (measurable_phiGrad G)))

/-! ### 2. Full Measure, Closure of `domClassicGradPhi`, Line Cases, and Slices -/

theorem interior_domPhi_eq_empty_of_vertical {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hv : IsVerticalLine G) : interior (domPhi G) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ by
    obtain ⟨a₁, ha₁⟩ := (isVerticalLine_def G).1 hv
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
    have h1 : (y.1 + ε / 2, y.2) ∈ domPhi G := hb (Metric.mem_ball.2 <| by
      simp [Prod.dist_eq, abs_of_pos hε, hε])
    have h2 := hb (Metric.mem_ball_self hε)
    rw [domPhi_eq_of_vertical hG hv, ha₁, mem_ofPred_eq] at h1 h2; linarith

theorem interior_domPhi_eq_empty_of_horizontal {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hh : IsHorizontalLine G) : interior (domPhi G) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ by
    obtain ⟨a₂, ha₂⟩ := (isHorizontalLine_def G).1 hh
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
    have h1 : (y.1, y.2 + ε / 2) ∈ domPhi G := hb (Metric.mem_ball.2 <| by
      simp [Prod.dist_eq, abs_of_pos hε, hε])
    have h2 := hb (Metric.mem_ball_self hε)
    rw [domPhi_eq_of_horizontal hG hh, ha₂, mem_ofPred_eq] at h1 h2; linarith

theorem domGradPhi_eq_empty_of_line {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (h : IsVerticalLine G ∨ IsHorizontalLine G) : domGradPhi G = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, _, c⟩ ↦ c.elim
    (fun ⟨hyI, _⟩ ↦ by
      rw [h.elim (interior_domPhi_eq_empty_of_vertical hG)
        (interior_domPhi_eq_empty_of_horizontal hG)] at hyI; exact hyI)
    fun ⟨hyB, _⟩ ↦ by
      rw [h.elim (relBoundary_domPhi_eq_empty_of_vertical hG)
        (relBoundary_domPhi_eq_empty_of_horizontal hG)] at hyB; exact hyB

theorem udomArg_eq_empty_of_line {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (h : IsVerticalLine G ∨ IsHorizontalLine G) : udomArg G = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ by
    obtain ⟨x, hx, huniq⟩ := mem_udomArg_iff.1 hy
    have hy_dom := mem_domPhi_of_mem_domArg (mem_domArg_iff.2 ⟨x, hx⟩)
    rcases h with hv | hh
    · obtain ⟨a₁, ha₁⟩ := (isVerticalLine_def G).1 hv
      have hyG : y ∈ G := by rwa [domPhi_eq_of_vertical hG hv] at hy_dom
      have mk t : (a₁, t) ∈ ArgG G y := mem_ArgG_iff.2 ⟨ha₁.symm ▸ rfl, by
        simp [(phiG_eq_zero_iff hG).2 hyG, cost_apply, show y.1 = a₁ by rwa [ha₁] at hyG]⟩
      linarith [congrArg Prod.snd ((huniq _ (mk y.2)).trans (huniq _ (mk (y.2 + 1))).symm)]
    · obtain ⟨a₂, ha₂⟩ := (isHorizontalLine_def G).1 hh
      have hyG : y ∈ G := by rwa [domPhi_eq_of_horizontal hG hh] at hy_dom
      have mk t : (t, a₂) ∈ ArgG G y := mem_ArgG_iff.2 ⟨ha₂.symm ▸ rfl, by
        simp [(phiG_eq_zero_iff hG).2 hyG, cost_apply, show y.2 = a₂ by rwa [ha₂] at hyG]⟩
      linarith [congrArg Prod.fst ((huniq _ (mk y.1)).trans (huniq _ (mk (y.1 + 1))).symm)]

theorem ae_mem_domClassicGradPhi_of_interior {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), y ∈ interior (domPhi G) → y ∈ domClassicGradPhi G := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hepi : Convex ℝ {p : (Fin 2 → ℝ) × ℝ | psiG G (e p.1) ≤ (p.2 : EReal)} := by
    rintro ⟨v₁, r₁⟩ h₁ ⟨v₂, r₂⟩ h₂ a b ha hb hab
    simpa [map_add, map_smul] using
      convex_epigraph_psiG G (show (e v₁, r₁) ∈ _ from h₁) (show (e v₂, r₂) ∈ _ from h₂) ha hb hab
  have hae : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), psiG G y ≠ ⊤ →
      DifferentiableAt ℝ (fun z ↦ (psiG G z).toReal) y := by
    filter_upwards [(volume_preserving_finTwoArrow ℝ).symm.quasiMeasurePreserving.ae
      (TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal
        (μ := (volume : Measure (Fin 2 → ℝ))) hepi fun v ↦ psiG_ne_bot hG.nonempty (e v))]
      with y hy hnt
    rw [show (MeasurableEquiv.finTwoArrow (α := ℝ)).symm y = e.symm y from by
      ext i; fin_cases i <;> rfl] at hy
    rw [show (fun z : ℝ × ℝ ↦ (psiG G z).toReal) =
      (fun w : Fin 2 → ℝ ↦ (psiG G (e w)).toReal) ∘ e.symm from funext fun _ ↦ by simp]
    exact (hy (by simpa using hnt)).2.comp y e.symm.differentiableAt
  filter_upwards [hae] with y hy hyI
  exact mem_domClassicGradPhi_iff_differentiableAt.2 ⟨hyI,
    ((differentiableAt_fst.mul differentiableAt_snd).sub
      (hy (mem_domPsi_iff.1 ((domPhi_eq_domPsi hG) ▸ interior_subset hyI)).ne))
      |>.congr_of_eventuallyEq (Eventually.mono (isOpen_interior.mem_nhds hyI) fun z hz ↦
        toReal_phiG_eq_sub_toReal_psiG hG (interior_subset hz))⟩

theorem closure_domClassicGradPhi_eq {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hnv : ¬ IsVerticalLine G) (hnh : ¬ IsHorizontalLine G) :
    closure (domClassicGradPhi G) = closure (domPhi G) := by
  refine Subset.antisymm
    (closure_mono ((domClassicGradPhi_subset_interior G).trans interior_subset)) ?_
  have hint_sub : interior (domPhi G) ⊆ closure (domClassicGradPhi G) := fun y hyI ↦
    Metric.mem_closure_iff.2 fun ε hε ↦ by_contra fun hnot ↦ by
      push Not at hnot
      exact ((Metric.isOpen_ball.inter isOpen_interior).measure_pos volume
        ⟨y, Metric.mem_ball_self hε, hyI⟩).ne' (measure_mono_null (fun z ⟨hzB, hzI⟩ ↦
          show z ∈ interior (domPhi G) \ domClassicGradPhi G from ⟨hzI, fun hzD ↦
            absurd (hnot z hzD) (not_le.2 (by simpa [dist_comm] using Metric.mem_ball.1 hzB))⟩)
        (measure_eq_zero_iff_ae_notMem.2 <| (ae_mem_domClassicGradPhi_of_interior hG).mono
          fun _ hz hzd ↦ hzd.2 (hz hzd.1)))
  rw [((convex_domPhi hG).closure_interior_eq_closure_of_nonempty_interior
    (interior_domPhi_nonempty hG hnv hnh)).symm]
  exact (closure_mono hint_sub).trans_eq isClosed_closure.closure_eq

theorem iUnion_EVert_union_EHoriz_eq_G_sdiff_udomArg {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) :
    (⋃ t ∈ TVert G, EVert G t) ∪ (⋃ t ∈ THoriz G, EHoriz G t) = G \ udomArg G := by
  ext y; refine ⟨fun hy ↦ ?_, fun ⟨hyG, hnu⟩ ↦ ?_⟩
  · have not_u {a b : ℝ × ℝ} (hyG : y ∈ G) (ha : a ∈ G) (hb : b ∈ G) (hab : a ≠ b)
        (hca : cost a y = 0) (hcb : cost b y = 0) (hu : y ∈ udomArg G) : False :=
      let ⟨_, _, huniq⟩ := mem_udomArg_iff.1 hu; have hp := (phiG_eq_zero_iff hG).2 hyG
      hab ((huniq a (mem_ArgG_iff.2 ⟨ha, by rw [hp, hca, EReal.coe_zero]⟩)).trans
        (huniq b (mem_ArgG_iff.2 ⟨hb, by rw [hp, hcb, EReal.coe_zero]⟩)).symm)
    rcases hy with hy | hy <;> obtain ⟨_, ht, hyE⟩ := mem_iUnion₂.1 hy
    · obtain ⟨hyG, rfl⟩ := mem_EVert_iff.1 hyE; obtain ⟨a, ha, b, hb, hab⟩ := mem_TVert_iff.1 ht
      exact ⟨hyG, fun hu ↦ not_u hyG (mem_EVert_iff.1 ha).1 (mem_EVert_iff.1 hb).1 hab
        (by simp [cost_apply, (mem_EVert_iff.1 ha).2])
        (by simp [cost_apply, (mem_EVert_iff.1 hb).2]) hu⟩
    · obtain ⟨hyG, rfl⟩ := mem_EHoriz_iff.1 hyE; obtain ⟨a, ha, b, hb, hab⟩ := mem_THoriz_iff.1 ht
      exact ⟨hyG, fun hu ↦ not_u hyG (mem_EHoriz_iff.1 ha).1 (mem_EHoriz_iff.1 hb).1 hab
        (by simp [cost_apply, (mem_EHoriz_iff.1 ha).2])
        (by simp [cost_apply, (mem_EHoriz_iff.1 hb).2]) hu⟩
  · have hphi := (phiG_eq_zero_iff hG).2 hyG
    obtain ⟨x, hxA, hxy⟩ : ∃ x ∈ ArgG G y, x ≠ y := by_contra fun hnot ↦ hnu (mem_udomArg_iff.2
      ⟨y, mem_ArgG_iff.2 ⟨hyG, by simp [hphi]⟩, by push Not at hnot; exact hnot⟩)
    obtain ⟨hxG, hxphi⟩ := mem_ArgG_iff.1 hxA
    rw [hphi, ← EReal.coe_zero, EReal.coe_eq_coe_iff, cost_apply, eq_comm, mul_eq_zero,
      sub_eq_zero, sub_eq_zero] at hxphi
    exact hxphi.elim
      (fun h ↦ Or.inl (mem_iUnion₂.2 ⟨y.1, mem_TVert_iff.2 ⟨x, mem_EVert_iff.2 ⟨hxG, h⟩,
        y, mem_EVert_iff.2 ⟨hyG, rfl⟩, hxy⟩, mem_EVert_iff.2 ⟨hyG, rfl⟩⟩))
      fun h ↦ Or.inr (mem_iUnion₂.2 ⟨y.2, mem_THoriz_iff.2 ⟨x, mem_EHoriz_iff.2 ⟨hxG, h⟩,
        y, mem_EHoriz_iff.2 ⟨hyG, rfl⟩, hxy⟩, mem_EHoriz_iff.2 ⟨hyG, rfl⟩⟩)

theorem measurableSet_iUnion_EVert_union_EHoriz {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) :
    MeasurableSet ((⋃ t ∈ TVert G, EVert G t) ∪ (⋃ t ∈ THoriz G, EHoriz G t)) :=
  (MeasurableSet.biUnion (countable_TVert ((isMaximalMonotoneSet_def G).1 hG).1) fun t _ ↦
    (isClosed_EVert hG t).measurableSet).union
    (MeasurableSet.biUnion (countable_THoriz ((isMaximalMonotoneSet_def G).1 hG).1) fun t _ ↦
      (isClosed_EHoriz hG t).measurableSet)

/-! ### 3. Interior Subdifferential Characterization (`lemma_21`) -/

private theorem exists_ArgG_in_box {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {x0 x1 y : ℝ × ℝ} (hx0 : x0 ∈ G) (hx1 : x1 ∈ G) (h01 : x0.1 < y.1) (hy1 : y.1 < x1.1)
    (h02 : x0.2 < y.2) (hy2 : y.2 < x1.2) :
    ∃ x ∈ ArgG G y, x ∈ G ∩ (Icc x0.1 x1.1 ×ˢ Icc x0.2 x1.2) := by
  obtain ⟨x, hxK, hmin⟩ := ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (hG.isClosed.inter (isClosed_Icc.prod isClosed_Icc)) inter_subset_right).exists_isMinOn
    ⟨x0, hx0, ⟨le_rfl, (h01.trans hy1).le⟩, ⟨le_rfl, (h02.trans hy2).le⟩⟩
    (continuous_cost.comp (Continuous.prodMk_left y)).continuousOn
  have hmc : cost (mintyLeft G (y.1 + y.2), mintyRight G (y.1 + y.2)) y ≤ 0 := by
    rw [cost_apply, show mintyRight G (y.1 + y.2) - y.2 = -(mintyLeft G (y.1 + y.2) - y.1)
      from by linarith [mintyLeft_add_mintyRight G (y.1 + y.2)]]
    nlinarith [sq_nonneg (mintyLeft G (y.1 + y.2) - y.1)]
  have hle0 := (hmin ⟨hG.minty_mem _, mem_Icc_of_box_of_cost_nonpos hG hx0 hx1 h01 hy1 h02 hy2
    (hG.minty_mem _) hmc⟩).trans hmc
  exact ⟨x, mem_ArgG_iff.2 ⟨hxK.1, le_antisymm (phiG_le_cost hxK.1) <| le_phiG_iff.2 fun z hz ↦
    EReal.coe_le_coe_iff.2 <| (le_or_gt (cost z y) 0).elim
      (fun hzn ↦ hmin ⟨hz, mem_Icc_of_box_of_cost_nonpos hG hx0 hx1 h01 hy1 h02 hy2 hz hzn⟩)
      (fun hzp ↦ hle0.trans hzp.le)⟩, hxK⟩

theorem mem_domArg_of_mem_interior {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∈ interior (domPhi G)) : y ∈ domArg G := by
  rw [interior_domPhi_eq_prod hG] at hy
  obtain ⟨x0, hx0, x1, hx1, h01, hy1, h02, hy2⟩ :=
    exists_box_of_mem_interior_proj_prod hG hy.1 hy.2
  let ⟨x, hxA, _⟩ := exists_ArgG_in_box hG hx0 hx1 h01 hy1 h02 hy2
  exact mem_domArg_iff.2 ⟨x, hxA⟩

private theorem swap_mem_subdifferential_of_mem_ArgG {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y x : ℝ × ℝ} (hx : x ∈ ArgG G y) :
    x.swap ∈ TauCeti.subdifferential euclidBilinear (psiG G) y := by
  have hy_dom := mem_domPhi_of_mem_domArg (mem_domArg_iff.2 ⟨x, hx⟩)
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le euclidBilinear
    (fun u ↦ psiG_ne_bot hG.nonempty u)
    (mem_domPsi_iff.1 ((domPhi_eq_domPsi hG) ▸ hy_dom)).ne).2 fun u hu ↦ ?_
  have hy := toReal_psiG_eq_sub_toReal_phiG hG hy_dom
  rw [(mem_ArgG_iff.1 hx).2, EReal.toReal_coe, cost_eq_sub_linear] at hy
  have hle : x.1 * u.2 + x.2 * u.1 - x.1 * x.2 ≤ (psiG G u).toReal := by
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal (le_psiG (y := u) (mem_ArgG_iff.1 hx).1) (EReal.coe_ne_bot _) hu
  simp only [euclidBilinear_apply, euclidInner_apply, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_swap, Prod.snd_swap]; linarith

private theorem tendsto_of_mem_ArgG_eventually_mem_box {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y x x0 x1 : ℝ × ℝ} (hy_dom : y ∈ domPhi G)
    (huniq : ∀ x' ∈ ArgG G y, x' = x) {zn un : ℕ → ℝ × ℝ} (hz_dom : ∀ n, zn n ∈ domPhi G)
    (hz_lim : Tendsto zn atTop (𝓝 y)) (huA : ∀ n, un n ∈ ArgG G (zn n))
    (hu_box : ∀ᶠ n in atTop, un n ∈ Icc x0.1 x1.1 ×ˢ Icc x0.2 x1.2) :
    Tendsto un atTop (𝓝 x) := Metric.tendsto_atTop.2 fun ε hε ↦ by
  by_contra hnot; push Not at hnot; obtain ⟨M, hM⟩ := eventually_atTop.1 hu_box
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop (P := fun n ↦
    un n ∈ G ∩ (Icc x0.1 x1.1 ×ˢ Icc x0.2 x1.2) ∧ ε ≤ dist (un n) x)
    (frequently_atTop.2 fun N ↦ let ⟨n, hn, hfar⟩ := hnot (max N M)
      ⟨n, (le_max_left _ _).trans hn,
        ⟨(mem_ArgG_iff.1 (huA n)).1, hM n ((le_max_right _ _).trans hn)⟩, hfar⟩)
  obtain ⟨x', hx'K, ψ, hψ_mono, hψ_lim⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hG.isClosed.inter (isClosed_Icc.prod isClosed_Icc)) inter_subset_right).isSeqCompact
      fun k ↦ (hφ_prop k).1
  have hsub := hz_lim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hphi_x' : (phiG G y).toReal = cost x' y := tendsto_nhds_unique
    (((continuousOn_toReal_phiG_domPhi hG y hy_dom).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub
        (Eventually.of_forall fun k ↦ hz_dom (φ (ψ k))))).congr fun k ↦ by
      dsimp; rw [(mem_ArgG_iff.1 (huA (φ (ψ k)))).2, EReal.toReal_coe])
    (continuous_cost.continuousAt.tendsto.comp (hψ_lim.prodMk_nhds hsub))
  have hx'_eq := huniq x' (mem_ArgG_iff.2 ⟨hx'K.1, by
    rw [← EReal.coe_toReal (phiG_ne_top hG.nonempty y) (ne_of_gt (mem_domPhi_iff.1 hy_dom)),
      hphi_x']⟩)
  linarith [ge_of_tendsto (hψ_lim.dist tendsto_const_nhds)
    (Eventually.of_forall fun k ↦ (hφ_prop (ψ k)).2), show dist x' x = 0 by simp [hx'_eq]]

private theorem hasFDerivAt_fst_mul_snd_sub {F : ℝ × ℝ → ℝ} {y : ℝ × ℝ} {a₁ a₂ : ℝ}
    (hF : HasFDerivAt F
      (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) y) :
    HasFDerivAt (fun z ↦ z.1 * z.2 - F z)
      ((y.2 - a₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (y.1 - a₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  have hsub : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * z.2 - F z) _ y :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y))).sub hF
  convert hsub using 1; refine ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_; simp; ring

/-- **Lemma 21 (`\label{lem:21}`)**: for $y \in \mathrm{int}(\mathrm{dom}\,\phi_G)$,
$y \in \mathrm{dom}(\nabla \phi_G)$ if and only if $y \in \widehat{\mathrm{dom}}(\mathrm{Arg}_G)$,
and in that case $\mathrm{Arg}_G(y) = \{D^c \phi_G(y)\}$. -/
theorem lemma_21 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ}
    (hy : y ∈ interior (domPhi G)) :
    (y ∈ domGradPhi G ↔ y ∈ udomArg G) ∧ (y ∈ domGradPhi G → ArgG G y = {DcPhi G y}) := by
  have fwd : y ∈ domGradPhi G → y ∈ udomArg G ∧ ArgG G y = {DcPhi G y} := fun hyG ↦ by
    have hgc :=
      hasClassicPhiGradAt_classicPhiGrad ((domGradPhi_inter_interior_eq G).subset ⟨hyG, hy⟩)
    have hpsi_fd := (hasFDerivAt_fst_mul_snd_sub hgc.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.mono (isOpen_interior.mem_nhds hy) fun z hz ↦
        toReal_psiG_eq_sub_toReal_phiG hG (interior_subset hz))
    have hdom_psi : ∀ᶠ z in 𝓝 y, psiG G z ≠ ⊤ := Eventually.mono (isOpen_interior.mem_nhds hy)
      fun z hz ↦ (mem_domPsi_iff.1 ((domPhi_eq_domPsi hG) ▸ interior_subset hz)).ne
    have huniq x (hx : x ∈ ArgG G y) : x = DcPhi G y := by
      have hpt v := TauCeti.hasFDerivAt_apply_eq_of_mem_subdifferential euclidBilinear
        (swap_mem_subdifferential_of_mem_ArgG hG hx) hdom_psi hpsi_fd v
      have h1 := hpt (1, 0); have h2 := hpt (0, 1)
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
        euclidBilinear_apply, euclidInner_apply, Prod.fst_swap, Prod.snd_swap] at h1 h2
      ext <;> simp only [DcPhi_apply, phiGrad_eq_classicPhiGrad hy] <;> linarith
    obtain ⟨x₀, hx₀⟩ := mem_domArg_iff.1 (mem_domArg_of_mem_interior hG hy)
    exact ⟨mem_udomArg_iff.2 ⟨DcPhi G y, (huniq x₀ hx₀) ▸ hx₀, huniq⟩,
      Set.eq_singleton_iff_unique_mem.2 ⟨(huniq x₀ hx₀) ▸ hx₀, huniq⟩⟩
  refine ⟨⟨fun h ↦ (fwd h).1, fun hyU ↦ ?_⟩, fun h ↦ (fwd h).2⟩
  obtain ⟨x, hx, huniq⟩ := mem_udomArg_iff.1 hyU
  have hyP : y ∈ interior (proj1 G) ×ˢ interior (proj2 G) := interior_domPhi_eq_prod hG ▸ hy
  obtain ⟨x0, hx0, x1, hx1, h01, hy1, h02, hy2⟩ :=
    exists_box_of_mem_interior_proj_prod hG hyP.1 hyP.2
  let U := Ioo x0.1 x1.1 ×ˢ Ioo x0.2 x1.2; have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_sub : U ⊆ interior (domPhi G) := interior_maximal (fun z hz ↦
    let ⟨w, hw, _⟩ := exists_ArgG_in_box hG hx0 hx1 hz.1.1 hz.1.2 hz.2.1 hz.2.2
    mem_domPhi_of_mem_domArg (mem_domArg_iff.2 ⟨w, hw⟩)) hU_open
  classical
  let w z := if hz : z ∈ U then
    Classical.choose (exists_ArgG_in_box hG hx0 hx1 hz.1.1 hz.1.2 hz.2.1 hz.2.2) else x
  have hwA z (hz : z ∈ U) : w z ∈ ArgG G z ∧ w z ∈ G ∩ (Icc x0.1 x1.1 ×ˢ Icc x0.2 x1.2) := by
    simpa only [w, hz, ↓reduceDIte] using
      Classical.choose_spec (exists_ArgG_in_box hG hx0 hx1 hz.1.1 hz.1.2 hz.2.1 hz.2.2)
  have hw_lim : Tendsto w (𝓝 y) (𝓝 x) := Metric.tendsto_nhds_nhds.2 fun ε hε ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.1 hU_open y ⟨⟨h01, hy1⟩, ⟨h02, hy2⟩⟩
    choose zn hzn_b hzn_f using fun n : ℕ ↦
      hnot (min δ (1 / ((n : ℝ) + 1))) (lt_min hδ (by positivity))
    have hznU n : zn n ∈ U := hballU (Metric.mem_ball.2 ((hzn_b n).trans_le (min_le_left _ _)))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_of_mem_ArgG_eventually_mem_box hG
      (interior_subset hy) huniq (fun n ↦ interior_subset (hU_sub (hznU n)))
      (tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ ((hzn_b n).trans_le (min_le_right _ _)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ (hwA _ (hznU n)).1) (Eventually.of_forall fun n ↦ (hwA _ (hznU n)).2.2)) ε hε
    linarith [hN N le_rfl, hzn_f N]
  have hpsi_fd : HasFDerivAt (fun z ↦ (psiG G z).toReal)
      (x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
    HasFDerivAt.of_isLittleO (Asymptotics.IsLittleO.of_bound fun ε hε ↦ by
      filter_upwards [hU_open.mem_nhds ⟨⟨h01, hy1⟩, ⟨h02, hy2⟩⟩,
        hw_lim (Metric.closedBall_mem_nhds x (half_pos hε))] with z hzU hzw
      have hlow := TauCeti.toReal_add_le_toReal_of_mem_subdifferential euclidBilinear
        (swap_mem_subdifferential_of_mem_ArgG hG hx)
        (mem_domPsi_iff.1 ((domPhi_eq_domPsi hG) ▸ interior_subset (hU_sub hzU))).ne
      have hhigh := TauCeti.toReal_add_le_toReal_of_mem_subdifferential euclidBilinear
        (swap_mem_subdifferential_of_mem_ArgG hG (hwA z hzU).1)
        (mem_domPsi_iff.1 ((domPhi_eq_domPsi hG) ▸ interior_subset hy)).ne
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, euclidBilinear_apply, euclidInner_apply,
        Prod.fst_sub, Prod.snd_sub, Prod.fst_swap, Prod.snd_swap] at hlow hhigh ⊢
      have hnorm (a b : ℝ × ℝ) : |a.1 - b.1| ≤ ‖a - b‖ ∧ |a.2 - b.2| ≤ ‖a - b‖ := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
        exact ⟨le_max_left _ _, le_max_right _ _⟩
      rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hzw
      rw [Real.norm_of_nonneg (by linarith)]
      have hmul {a b : ℝ} (ha : |a| ≤ ‖z - y‖) (hb : |b| ≤ ε / 2) :
          a * b ≤ ‖z - y‖ * (ε / 2) := (le_abs_self _).trans
        ((abs_mul a b).symm ▸ mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _))
      linarith [hmul (hnorm z y).1 ((hnorm (w z) x).2.trans hzw),
        hmul (hnorm z y).2 ((hnorm (w z) x).1.trans hzw)])
  exact domClassicGradPhi_subset_domGradPhi G ⟨hy, (y.2 - x.2, y.1 - x.1), hy,
    (hasFDerivAt_fst_mul_snd_sub hpsi_fd).congr_of_eventuallyEq
      (Eventually.mono (isOpen_interior.mem_nhds hy) fun z hz ↦
        toReal_phiG_eq_sub_toReal_psiG hG (interior_subset hz))⟩

/-! ### 4. Propagation Along Open Segments and Non-Intersection (`lemma_22`, `lemma_23`) -/

private theorem cost_neg_of_mem_ArgG {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x : ℝ × ℝ} (hy : y ∉ G) (hx : x ∈ ArgG G y) : cost x y < 0 := by
  have hlt := (phiG_lt_zero_iff hG).2 hy
  rwa [(mem_ArgG_iff.1 hx).2, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt

private theorem mem_interior_ordConnected_of_mem_closure {P : Set ℝ} (hP : P.OrdConnected)
    {p q t : ℝ} (hp : p ∈ P) (hq : q ∈ closure P) (ht : (p < t ∧ t < q) ∨ (q < t ∧ t < p)) :
    t ∈ interior P := by
  rw [mem_interior_iff_of_ordConnected hP]; rcases ht with ⟨hpt, htq⟩ | ⟨hqt, htp⟩
  · obtain ⟨u, huP, hdu⟩ := Metric.mem_closure_iff.1 hq (q - t) (sub_pos.2 htq)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdu; exact ⟨⟨p, hp, hpt⟩, ⟨u, huP, by linarith⟩⟩
  · obtain ⟨u, huP, hdu⟩ := Metric.mem_closure_iff.1 hq (t - q) (sub_pos.2 hqt)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdu; exact ⟨⟨u, huP, by linarith⟩, ⟨p, hp, htp⟩⟩

private theorem mem_interior_domPhi_of_openSegment {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y x z : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hx : x ∈ ArgG G y)
    (hz : z ∈ openSegment ℝ x y) : z ∈ interior (domPhi G) := by
  have hcost := cost_neg_of_mem_ArgG hG hy.2 hx
  have hy_cl := domPhi_subset_closure_proj_prod hG (mem_domPhi_of_mem_domArg hy.1)
  obtain ⟨a, b, ha, hb, hab, hz_eq⟩ := hz
  have hz1 : z.1 = (1 - b) * x.1 + b * y.1 := by rw [← hz_eq, show a = 1 - b by linarith]; rfl
  have hz2 : z.2 = (1 - b) * x.2 + b * y.2 := by rw [← hz_eq, show a = 1 - b by linarith]; rfl
  rw [interior_domPhi_eq_prod hG]
  refine ⟨mem_interior_ordConnected_of_mem_closure (ordConnected_proj1 hG)
      (fst_mem_proj1 (mem_ArgG_iff.1 hx).1) hy_cl.1 ?_,
    mem_interior_ordConnected_of_mem_closure (ordConnected_proj2 hG)
      (snd_mem_proj2 (mem_ArgG_iff.1 hx).1) hy_cl.2 ?_⟩ <;> rw [cost_apply] at hcost <;>
    rcases mul_neg_iff.1 hcost with ⟨_, _⟩ | ⟨_, _⟩ <;>
    first | exact Or.inl ⟨by nlinarith, by nlinarith⟩ | exact Or.inr ⟨by nlinarith, by nlinarith⟩

private theorem quad_amgm_eq {a b u₁ u₂ v₁ v₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (huv : v₁ * v₂ ≤ u₁ * u₂)
    (hquad : (b * u₁ + a * v₁) * (b * u₂ + a * v₂) ≤ (a + b) ^ 2 * (v₁ * v₂)) :
    u₁ = v₁ ∧ u₂ = v₂ := by
  have hamgm : 0 ≤ u₁ * v₂ + u₂ * v₁ - 2 * (v₁ * v₂) := nonneg_of_mul_nonneg_left
    (show 0 ≤ (u₁ * v₂ + u₂ * v₁ - 2 * (v₁ * v₂)) * (u₁ * v₂ + u₂ * v₁ + 2 * (v₁ * v₂)) by
      have := mul_nonneg (mul_pos hv₁ hv₂).le (sub_nonneg.2 huv)
      linarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]) (by positivity)
  have heq2 : u₁ * v₂ + u₂ * v₁ = 2 * (v₁ * v₂) := sub_eq_zero.1 ((mul_eq_zero.1 (by
    linarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 huv), mul_nonneg (mul_pos ha hb).le hamgm] :
      a * b * _ = 0)).resolve_left (mul_pos ha hb).ne')
  have heq1 : u₁ * u₂ = v₁ * v₂ := sub_eq_zero.1 ((mul_eq_zero.1 (by
    linarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 huv), mul_nonneg (mul_pos ha hb).le hamgm] :
      b ^ 2 * _ = 0)).resolve_left (pow_pos hb 2).ne')
  have huv_eq : u₁ * v₂ = u₂ * v₁ := sub_eq_zero.1 <| sq_eq_zero_iff.1 <| by
    rw [show (u₁ * v₂ - u₂ * v₁) ^ 2 =
      (u₁ * v₂ + u₂ * v₁) ^ 2 - 4 * (u₁ * u₂) * (v₁ * v₂) from by ring, heq2, heq1]; ring
  exact ⟨mul_right_cancel₀ hv₂.ne' (by linarith), mul_left_cancel₀ hv₁.ne' (by linarith)⟩

private theorem ArgG_eq_singleton_openSegment_isAbove {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) {y x z : ℝ × ℝ} (hy : y ∈ domArg G \ G)
    (ha_abv : IsAbove G y) (hx : x ∈ ArgG G y) (hz : z ∈ openSegment ℝ x y) :
    ArgG G z = {x} := by
  obtain ⟨hxG, hphi⟩ := mem_ArgG_iff.1 hx
  obtain ⟨hy1x1, hx2y2⟩ := ha_abv.lt_of_cost_neg hG hxG (cost_neg_of_mem_ArgG hG hy.2 hx)
  obtain ⟨a, b, ha, hb, hab, hz_eq⟩ := hz; have ha_eq : a = 1 - b := by linarith
  have hz1 : z.1 = (1 - b) * x.1 + b * y.1 := by rw [← hz_eq, ha_eq]; rfl
  have hz2 : z.2 = (1 - b) * x.2 + b * y.2 := by rw [← hz_eq, ha_eq]; rfl
  have hzx1 : z.1 < x.1 := by nlinarith
  have hxz2 : x.2 < z.2 := by nlinarith
  have hz_abv := (isAbove_iff_exists hG).2 ⟨x, hxG, hzx1, hxz2⟩
  have huniq w (hw : w ∈ ArgG G z) : w = x := by
    obtain ⟨hwG, hw_phi⟩ := mem_ArgG_iff.1 hw
    have hw_le_x : cost w z ≤ cost x z := EReal.coe_le_coe_iff.1 (hw_phi ▸ phiG_le_cost hxG)
    obtain ⟨hzw1, hwz2⟩ := hz_abv.lt_of_cost_neg hG hwG (hw_le_x.trans_lt
      (by rw [cost_apply]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)))
    have hwy : cost x y ≤ cost w y := EReal.coe_le_coe_iff.1 (hphi ▸ phiG_le_cost hwG)
    rw [cost_apply, cost_apply] at hwy hw_le_x
    have hquad : (b * (w.1 - z.1) + a * (x.1 - z.1)) * (b * (z.2 - w.2) + a * (z.2 - x.2)) ≤
        (a + b) ^ 2 * ((x.1 - z.1) * (z.2 - x.2)) := by
      rw [show b * (w.1 - z.1) + a * (x.1 - z.1) = b * (w.1 - y.1) from by rw [hz1, ha_eq]; ring,
        show b * (z.2 - w.2) + a * (z.2 - x.2) = b * (y.2 - w.2) from by rw [hz2, ha_eq]; ring,
        hab, one_pow, one_mul, show x.1 - z.1 = b * (x.1 - y.1) from by rw [hz1]; ring,
        show z.2 - x.2 = b * (y.2 - x.2) from by rw [hz2]; ring]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith :
        (w.1 - y.1) * (y.2 - w.2) ≤ (x.1 - y.1) * (y.2 - x.2)) (sq_nonneg b)]
    obtain ⟨_, _⟩ := quad_amgm_eq ha hb (sub_pos.2 hzw1) (sub_pos.2 hwz2)
      (sub_pos.2 hzx1) (sub_pos.2 hxz2) (by linarith) hquad
    exact Prod.ext (by linarith) (by linarith)
  obtain ⟨x', hx'⟩ := mem_domArg_iff.1 (mem_domArg_of_mem_interior hG
    (mem_interior_domPhi_of_openSegment hG hy hx ⟨a, b, ha, hb, hab, hz_eq⟩))
  exact Set.eq_singleton_iff_unique_mem.2 ⟨(huniq x' hx') ▸ hx', huniq⟩

private theorem ArgG_eq_singleton_openSegment {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x z : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hx : x ∈ ArgG G y)
    (hz : z ∈ openSegment ℝ x y) : ArgG G z = {x} := by
  rcases isAbove_or_isBelow_of_not_mem hG hy.2 with ha | hb
  · exact ArgG_eq_singleton_openSegment_isAbove hG hy ha hx hz
  · let G' := (fun u ↦ -u) ⁻¹' G; have hG' := neg_preimage_isMaximalMonotoneSet hG
    have hx' : -x ∈ ArgG G' (-y) := (mem_ArgG_neg_preimage G (-x) (-y)).2 (by simpa using hx)
    have ha' : IsAbove G' (-y) := let ⟨r, hrG, _⟩ := (isBelow_iff_exists hG).1 hb
      (isAbove_iff_exists hG').2 ⟨-r, by simpa using hrG, by simp; linarith, by simp; linarith⟩
    have hz' : -z ∈ openSegment ℝ (-x) (-y) := let ⟨a, b, ha_p, hb_p, hab, hze⟩ := hz
      ⟨a, b, ha_p, hb_p, hab, by simp only [smul_neg, ← neg_add, hze]⟩
    have heq := ArgG_eq_singleton_openSegment_isAbove hG'
      ⟨mem_domArg_iff.2 ⟨_, hx'⟩, fun hm ↦ hy.2 (by simpa using hm)⟩ ha' hx' hz'
    ext w; rw [show w ∈ ArgG G z ↔ -w ∈ ArgG G' (-z) from by
      simpa [G'] using (mem_ArgG_neg_preimage G (-w) (-z)).symm, heq, mem_singleton_iff,
      mem_singleton_iff]
    exact neg_inj

theorem openSegment_subset_domClassicGradPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hx : x ∈ ArgG G y) :
    openSegment ℝ x y ⊆ domClassicGradPhi G := fun z hz ↦ by
  have hz_int := mem_interior_domPhi_of_openSegment hG hy hx hz
  have hz_sing := ArgG_eq_singleton_openSegment hG hy hx hz
  exact (domGradPhi_inter_interior_eq G).subset ⟨((lemma_21 hG hz_int).1).2 <| mem_udomArg_iff.2
    ⟨x, hz_sing ▸ rfl, fun w hw ↦ by rwa [hz_sing, mem_singleton_iff] at hw⟩, hz_int⟩

/-- **Lemma 22 (`\label{lem:22}`)**: for $y \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G$ and
$x \in \mathrm{Arg}_G(y)$, the open segment $(x, y)$ lies in $\mathrm{dom}(\nabla \phi_G)$,
satisfies $D^c \phi_G(z) = x$, and has constant negative slope. -/
theorem lemma_22 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y x : ℝ × ℝ}
    (hy : y ∈ domArg G \ G) (hx : x ∈ ArgG G y) :
    openSegment ℝ x y ⊆ domGradPhi G ∧
      ∀ z ∈ openSegment ℝ x y, DcPhi G z = x ∧
        (y.2 - x.2) / (y.1 - x.1) = (z.2 - x.2) / (z.1 - x.1) ∧
        (z.2 - x.2) / (z.1 - x.1) = (phiGrad G z).1 ^ 2 / (phiG G z).toReal ∧
        (phiGrad G z).1 ^ 2 / (phiG G z).toReal = (phiG G z).toReal / (phiGrad G z).2 ^ 2 ∧
        (y.2 - x.2) / (y.1 - x.1) < 0 := by
  have hsub := (openSegment_subset_domClassicGradPhi hG hy hx).trans
    (domClassicGradPhi_subset_domGradPhi G)
  refine ⟨hsub, fun z hz ↦ ?_⟩
  have hsing := ArgG_eq_singleton_openSegment hG hy hx hz
  have hdc : DcPhi G z = x := (singleton_eq_singleton_iff.1 <| hsing.symm.trans <|
    (lemma_21 hG (mem_interior_domPhi_of_openSegment hG hy hx hz)).2 (hsub hz)).symm
  have hphi_z : (phiG G z).toReal = cost x z := by
    rw [(mem_ArgG_iff.1 (by rw [hsing]; rfl : x ∈ ArgG G z)).2, EReal.toReal_coe]
  have hcost_xy := cost_neg_of_mem_ArgG hG hy.2 hx; rw [cost_apply] at hcost_xy
  obtain ⟨a, b, _, hb, hab, hz_eq⟩ := hz; have ha_eq : a = 1 - b := by linarith
  have hz1 : z.1 - x.1 = b * (y.1 - x.1) := by rw [← hz_eq, ha_eq]; simp; ring
  have hz2 : z.2 - x.2 = b * (y.2 - x.2) := by rw [← hz_eq, ha_eq]; simp; ring
  have hyx1 : y.1 - x.1 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.1 h, sub_self, zero_mul] at hcost_xy; exact hcost_xy.false
  have hyx2 : y.2 - x.2 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.1 h, sub_self, mul_zero] at hcost_xy; exact hcost_xy.false
  have hzx1 : z.1 - x.1 ≠ 0 := hz1 ▸ mul_ne_zero hb.ne' hyx1
  have hzx2 : z.2 - x.2 ≠ 0 := hz2 ▸ mul_ne_zero hb.ne' hyx2
  have hg := hdc; simp only [DcPhi_apply, Prod.ext_iff] at hg
  have hphi_prod : (phiG G z).toReal = (z.1 - x.1) * (z.2 - x.2) := by
    rw [hphi_z, cost_apply]; ring
  have hneg : (y.2 - x.2) / (y.1 - x.1) < 0 :=
    (mul_neg_iff.1 (by nlinarith : (y.1 - x.1) * (y.2 - x.2) < 0)).elim
      (fun ⟨h1, h2⟩ ↦ div_neg_of_neg_of_pos h2 h1) (fun ⟨h1, h2⟩ ↦ div_neg_of_pos_of_neg h2 h1)
  exact ⟨hdc, by rw [hz1, hz2, mul_div_mul_left _ _ hb.ne'],
    by
      rw [show (phiGrad G z).1 = z.2 - x.2 by linarith [hg.2], hphi_prod]
      field_simp [hzx1, hzx2],
    by rw [show (phiGrad G z).1 = z.2 - x.2 by linarith [hg.2],
      show (phiGrad G z).2 = z.1 - x.1 by linarith [hg.1], hphi_prod]; field_simp [hzx1, hzx2],
    hneg⟩

private theorem mem_segment_cases {x y z : ℝ × ℝ} (hz : z ∈ segment ℝ x y) :
    z = x ∨ z = y ∨ z ∈ openSegment ℝ x y := by
  obtain ⟨a, b, ha, hb, hab, hze⟩ := hz
  rcases eq_or_lt_of_le ha with rfl | hap
  · exact Or.inr (Or.inl (by rw [show b = 1 by linarith] at hze; simpa using hze.symm))
  · rcases eq_or_lt_of_le hb with rfl | hbp
    · exact Or.inl (by rw [show a = 1 by linarith] at hze; simpa using hze.symm)
    · exact Or.inr (Or.inr ⟨a, b, hap, hbp, hab, hze⟩)

/-- Open-segment version of **Lemma 23 (`\label{lem:23}`)**: for
$y^0, y^1 \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G$ and $x^i \in \mathrm{Arg}_G(y^i)$,
either $x^0 = x^1$ or the open segments $(x^0, y^0)$ and $(x^1, y^1)$ are disjoint. -/
theorem lemma_23_open {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y0 y1 x0 x1 : ℝ × ℝ}
    (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G)
    (hx0 : x0 ∈ ArgG G y0) (hx1 : x1 ∈ ArgG G y1) :
    x0 = x1 ∨ Disjoint (openSegment ℝ x0 y0) (openSegment ℝ x1 y1) :=
  (em (Disjoint (openSegment ℝ x0 y0) (openSegment ℝ x1 y1))).elim Or.inr fun hdis ↦
    let ⟨z, hz0, hz1⟩ := Set.not_disjoint_iff.1 hdis
    Or.inl (((lemma_22 hG hy0 hx0).2 z hz0).1.symm.trans ((lemma_22 hG hy1 hx1).2 z hz1).1)

/-- **Lemma 23 (`\label{lem:23}`)**: for distinct
$y^0, y^1 \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G$ and $x^i \in \mathrm{Arg}_G(y^i)$,
either $x^0 = x^1$ or the closed segments $[x^0, y^0]$ and $[x^1, y^1]$ are disjoint. -/
theorem lemma_23 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y0 y1 x0 x1 : ℝ × ℝ}
    (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G) (hne : y0 ≠ y1)
    (hx0 : x0 ∈ ArgG G y0) (hx1 : x1 ∈ ArgG G y1) :
    x0 = x1 ∨ Disjoint (segment ℝ x0 y0) (segment ℝ x1 y1) := by
  by_cases hdis : Disjoint (segment ℝ x0 y0) (segment ℝ x1 y1); · exact Or.inr hdis
  obtain ⟨z, hz0, hz1⟩ := Set.not_disjoint_iff.1 hdis
  have not_G_open y x w (hy : y ∈ domArg G \ G) (hx : x ∈ ArgG G y)
      (hw : w ∈ openSegment ℝ x y) (hwG : w ∈ G) : False := by
    obtain ⟨_, _, h2, _, hlt⟩ := (lemma_22 hG hy hx).2 w hw
    rw [(phiG_eq_zero_iff hG).2 hwG, EReal.toReal_zero, div_zero] at h2; linarith
  have mem_open_eq {y₀ y₁ x₀ x₁ : ℝ × ℝ} (hy₁ : y₁ ∈ domArg G \ G) (hx₀ : x₀ ∈ ArgG G y₀)
      (hx₁ : x₁ ∈ ArgG G y₁) (ho : y₀ ∈ openSegment ℝ x₁ y₁) : x₁ = x₀ := by
    have harg := (lemma_21 hG (mem_interior_domPhi_of_openSegment hG hy₁ hx₁ ho)).2
      ((lemma_22 hG hy₁ hx₁).1 ho)
    rw [((lemma_22 hG hy₁ hx₁).2 _ ho).1] at harg; exact (mem_singleton_iff.1 (harg ▸ hx₀)).symm
  refine Or.inl ?_
  rcases mem_segment_cases hz0 with h0 | h0 | hz0o <;>
    rcases mem_segment_cases hz1 with h1 | h1 | hz1o
  exacts [h0.symm.trans h1, absurd ((h0.symm.trans h1) ▸ (mem_ArgG_iff.1 hx0).1) hy1.2,
    absurd (mem_ArgG_iff.1 hx0).1 (not_G_open y1 x1 x0 hy1 hx1 (h0 ▸ hz1o)),
    absurd ((h1.symm.trans h0) ▸ (mem_ArgG_iff.1 hx1).1) hy0.2, absurd (h0.symm.trans h1) hne,
    (mem_open_eq hy1 hx0 hx1 (h0 ▸ hz1o)).symm,
    absurd (mem_ArgG_iff.1 hx1).1 (not_G_open y0 x0 x1 hy0 hx0 (h1 ▸ hz0o)),
    mem_open_eq hy0 hx1 hx0 (h1 ▸ hz0o),
    ((lemma_22 hG hy0 hx0).2 z hz0o).1.symm.trans ((lemma_22 hG hy1 hx1).2 z hz1o).1]

/-! ### 5. Uniqueness on Non-$G$ Gradient Points (`lemma_24`) -/

/-- **Lemma 24 (`\label{lem:24}`)**: for any $y \in \mathrm{dom}(\nabla \phi_G) \setminus G$,
$D^c \phi_G(y)$ is the unique element of $\mathrm{Arg}_G(y)$. -/
theorem lemma_24 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ}
    (hy : y ∈ domGradPhi G \ G) : ArgG G y = {DcPhi G y} := by
  rcases (hasPhiGradAt_phiGrad hy.1).2 with ⟨hyI, _⟩ | ⟨_, hcl, hlim⟩
  · exact (lemma_21 hG hyI).2 hy.1
  · obtain ⟨yn, hyn_mem, hyn_lim⟩ := mem_closure_iff_seq_limit.1 hcl
    have mk_dc_lim (zn : ℕ → ℝ × ℝ) (hzn : ∀ n, zn n ∈ domClassicGradPhi G)
        (hzlim : Tendsto zn atTop (𝓝 y)) :
        Tendsto (fun n ↦ DcPhi G (zn n)) atTop (𝓝 (DcPhi G y)) := by
      rw [show (fun n ↦ DcPhi G (zn n)) = fun n ↦ ((zn n).1 - (classicPhiGrad G (zn n)).2,
          (zn n).2 - (classicPhiGrad G (zn n)).1) from funext fun n ↦ by
        simp only [DcPhi_apply, phiGrad_eq_classicPhiGrad (hzn n).1], DcPhi_apply]
      exact ((continuous_fst.continuousAt.tendsto.comp hzlim).sub
        (continuous_snd.continuousAt.tendsto.comp (hlim zn hzn hzlim))).prodMk_nhds
        ((continuous_snd.continuousAt.tendsto.comp hzlim).sub
          (continuous_fst.continuousAt.tendsto.comp (hlim zn hzn hzlim)))
    have hdc_lim := mk_dc_lim yn hyn_mem hyn_lim
    have hyn_dc n : DcPhi G (yn n) ∈ ArgG G (yn n) := by
      rw [(lemma_21 hG (hyn_mem n).1).2 (domClassicGradPhi_subset_domGradPhi G (hyn_mem n))]; rfl
    have hdc_G := hG.isClosed.mem_of_tendsto hdc_lim
      (Eventually.of_forall fun n ↦ (mem_ArgG_iff.1 (hyn_dc n)).1)
    have hphi_lim := (continuousOn_toReal_phiG_domPhi hG y hy.1.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyn_lim
        (Eventually.of_forall fun n ↦ interior_subset (hyn_mem n).1))
    have hphi_dc : phiG G y = (cost (DcPhi G y) y : EReal) := by
      rw [← EReal.coe_toReal (phiG_ne_top hG.nonempty y) (ne_of_gt (mem_domPhi_iff.1 hy.1.1))]
      exact congrArg (Coe.coe : ℝ → EReal) (tendsto_nhds_unique (hphi_lim.congr fun n ↦ by
          dsimp; rw [(mem_ArgG_iff.1 (hyn_dc n)).2, EReal.toReal_coe])
        (continuous_cost.continuousAt.tendsto.comp (hdc_lim.prodMk_nhds hyn_lim)))
    refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_ArgG_iff.2 ⟨hdc_G, hphi_dc⟩, fun x hx ↦ ?_⟩
    let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2); let zn n := t n • x + (1 - t n) • y
    have hzn_open n : zn n ∈ openSegment ℝ x y := ⟨t n, 1 - t n, by positivity,
      by dsimp only [t]; rw [sub_pos, div_lt_one (by positivity)]; linarith, by ring, rfl⟩
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hzn_lim : Tendsto zn atTop (𝓝 y) := by
      simpa [sub_zero, zn] using
        (ht_lim.smul_const x).add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).smul_const y)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦
      ((lemma_22 hG ⟨mem_domArg_iff.2 ⟨x, hx⟩, hy.2⟩ hx).2 (zn n) (hzn_open n)).1.symm)
      (mk_dc_lim zn (fun n ↦ openSegment_subset_domClassicGradPhi hG
        ⟨mem_domArg_iff.2 ⟨x, hx⟩, hy.2⟩ hx (hzn_open n)) hzn_lim)

/-! ### 6. Boundary Faces and Finiteness (`lemma_25`) -/

/-- The four closed linear boundary faces of $\partial(\mathrm{dom}\,\phi_G)$:
`0` = left ($y_1 = \inf P_1$), `1` = right ($y_1 = \sup P_1$),
`2` = bottom ($y_2 = \inf P_2$), `3` = top ($y_2 = \sup P_2$). -/
def bdFace (G : Set (ℝ × ℝ)) : Fin 4 → Set (ℝ × ℝ)
  | 0 => {y ∈ relBoundary (domPhi G) | ∀ x ∈ proj1 G, y.1 ≤ x}
  | 1 => {y ∈ relBoundary (domPhi G) | ∀ x ∈ proj1 G, x ≤ y.1}
  | 2 => {y ∈ relBoundary (domPhi G) | ∀ x ∈ proj2 G, y.2 ≤ x}
  | 3 => {y ∈ relBoundary (domPhi G) | ∀ x ∈ proj2 G, x ≤ y.2}
theorem mem_bdFace_zero {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ bdFace G 0 ↔ y ∈ relBoundary (domPhi G) ∧ ∀ x ∈ proj1 G, y.1 ≤ x := Iff.rfl
theorem mem_bdFace_one {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ bdFace G 1 ↔ y ∈ relBoundary (domPhi G) ∧ ∀ x ∈ proj1 G, x ≤ y.1 := Iff.rfl
theorem mem_bdFace_two {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ bdFace G 2 ↔ y ∈ relBoundary (domPhi G) ∧ ∀ x ∈ proj2 G, y.2 ≤ x := Iff.rfl
theorem mem_bdFace_three {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y ∈ bdFace G 3 ↔ y ∈ relBoundary (domPhi G) ∧ ∀ x ∈ proj2 G, x ≤ y.2 := Iff.rfl

/-- Relative interior of the `i`-th linear boundary face of $\partial(\mathrm{dom}\,\phi_G)$. -/
def openBdFace (G : Set (ℝ × ℝ)) (i : Fin 4) : Set (ℝ × ℝ) :=
  bdFace G i \ ⋃ (j : Fin 4) (_ : j ≠ i), bdFace G j
theorem openBdFace_def (G : Set (ℝ × ℝ)) (i : Fin 4) :
    openBdFace G i = bdFace G i \ ⋃ (j : Fin 4) (_ : j ≠ i), bdFace G j := (rfl)
@[simp] theorem mem_openBdFace_iff {G : Set (ℝ × ℝ)} {i : Fin 4} {y : ℝ × ℝ} :
    y ∈ openBdFace G i ↔ y ∈ bdFace G i ∧ ∀ j ≠ i, y ∉ bdFace G j := by simp [openBdFace_def]

private theorem bdFace_subset_relBoundary {G : Set (ℝ × ℝ)} {i : Fin 4} :
    bdFace G i ⊆ relBoundary (domPhi G) := fun _ hy ↦ by fin_cases i <;> exact hy.1

private theorem not_line_of_mem_relBoundary {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∈ relBoundary (domPhi G)) : ¬ IsVerticalLine G ∧ ¬ IsHorizontalLine G :=
  ⟨fun hv ↦ by rw [relBoundary_domPhi_eq_empty_of_vertical hG hv] at hy; exact hy,
   fun hh ↦ by rw [relBoundary_domPhi_eq_empty_of_horizontal hG hh] at hy; exact hy⟩

private theorem closure_diff_interior_ordConnected {P : Set ℝ} (hP : P.OrdConnected) {t : ℝ}
    (ht : t ∈ closure P \ interior P) : (∀ x ∈ P, t ≤ x) ∨ (∀ x ∈ P, x ≤ t) := by
  by_contra hnot; push Not at hnot; obtain ⟨⟨u, hu, hut⟩, ⟨v, hv, htv⟩⟩ := hnot
  exact ht.2 ((mem_interior_iff_of_ordConnected hP).2 ⟨⟨u, hu, hut⟩, ⟨v, hv, htv⟩⟩)

private theorem closure_extremal_le_eq {P : Set ℝ} {y z : ℝ} (hy : y ∈ closure P)
    (hz : z ∈ closure P) (hy_le : ∀ x ∈ P, y ≤ x) (hz_le : ∀ x ∈ P, z ≤ x) : y = z :=
  le_antisymm (closure_minimal (show P ⊆ Ici y from hy_le) isClosed_Ici hz)
    (closure_minimal (show P ⊆ Ici z from hz_le) isClosed_Ici hy)

private theorem closure_extremal_ge_eq {P : Set ℝ} {y z : ℝ} (hy : y ∈ closure P)
    (hz : z ∈ closure P) (hy_ge : ∀ x ∈ P, x ≤ y) (hz_ge : ∀ x ∈ P, x ≤ z) : y = z :=
  le_antisymm (closure_minimal (show P ⊆ Iic z from hz_ge) isClosed_Iic hy)
    (closure_minimal (show P ⊆ Iic y from hy_ge) isClosed_Iic hz)

private theorem relBoundary_closure_proj {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∈ relBoundary (domPhi G)) :
    y.1 ∈ closure (proj1 G) ∧ y.2 ∈ closure (proj2 G) :=
  let ⟨hnv, hnh⟩ := not_line_of_mem_relBoundary hG hy
  ((relBoundary_domPhi_eq_of_not_line hG hnv hnh) ▸ hy).1

private theorem bdFace_exhaust {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ}
    (hy : y ∈ relBoundary (domPhi G)) : ∃ i : Fin 4, y ∈ bdFace G i := by
  obtain ⟨hnv, hnh⟩ := not_line_of_mem_relBoundary hG hy; have hy' := hy
  rw [relBoundary_domPhi_eq_of_not_line hG hnv hnh, Set.mem_sdiff, mem_prod, mem_prod,
    not_and_or] at hy'
  exact hy'.2.elim
    (fun hy1 ↦ (closure_diff_interior_ordConnected (ordConnected_proj1 hG) ⟨hy'.1.1, hy1⟩).elim
      (fun h ↦ ⟨0, hy, h⟩) fun h ↦ ⟨1, hy, h⟩)
    fun hy2 ↦ (closure_diff_interior_ordConnected (ordConnected_proj2 hG) ⟨hy'.1.2, hy2⟩).elim
      (fun h ↦ ⟨2, hy, h⟩) fun h ↦ ⟨3, hy, h⟩

private theorem bdFace_disjoint_zero_one {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    Disjoint (bdFace G 0) (bdFace G 1) := Set.disjoint_left.2 fun _ h0 h1 ↦
  (not_line_of_mem_relBoundary hG h0.1).1 ((isVerticalLine_iff_subsingleton_proj1 hG).2
    fun u hu v hv ↦ (le_antisymm (h1.2 u hu) (h0.2 u hu)).trans
      (le_antisymm (h1.2 v hv) (h0.2 v hv)).symm)

private theorem bdFace_disjoint_two_three {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    Disjoint (bdFace G 2) (bdFace G 3) := Set.disjoint_left.2 fun _ h2 h3 ↦
  (not_line_of_mem_relBoundary hG h2.1).2 ((isHorizontalLine_iff_subsingleton_proj2 hG).2
    fun u hu v hv ↦ (le_antisymm (h3.2 u hu) (h2.2 u hu)).trans
      (le_antisymm (h3.2 v hv) (h2.2 v hv)).symm)

private theorem bdFace_zero_ne_empty_imp_two_empty {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (h0 : (bdFace G 0).Nonempty) : bdFace G 2 = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun y2 h2 ↦ let ⟨y0, h0'⟩ := h0; by
    linarith [h0'.2 _ (fst_mem_proj1 (hG.minty_mem (y0.1 + y2.2 - 1))),
      h2.2 _ (snd_mem_proj2 (hG.minty_mem (y0.1 + y2.2 - 1))),
      mintyLeft_add_mintyRight G (y0.1 + y2.2 - 1)]

private theorem bdFace_one_ne_empty_imp_three_empty {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) (h1 : (bdFace G 1).Nonempty) : bdFace G 3 = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun y3 h3 ↦ let ⟨y1, h1'⟩ := h1; by
    linarith [h1'.2 _ (fst_mem_proj1 (hG.minty_mem (y1.1 + y3.2 + 1))),
      h3.2 _ (snd_mem_proj2 (hG.minty_mem (y1.1 + y3.2 + 1))),
      mintyLeft_add_mintyRight G (y1.1 + y3.2 + 1)]

private theorem bdFace_zero_three_subsingleton {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    (bdFace G 0 ∩ bdFace G 3).Subsingleton := fun _ ⟨hy0, hy3⟩ _ ⟨hz0, hz3⟩ ↦
  let cl {y} (hy : y ∈ relBoundary (domPhi G)) := relBoundary_closure_proj hG hy
  Prod.ext (closure_extremal_le_eq (cl hy0.1).1 (cl hz0.1).1 hy0.2 hz0.2)
    (closure_extremal_ge_eq (cl hy0.1).2 (cl hz0.1).2 hy3.2 hz3.2)

private theorem bdFace_one_two_subsingleton {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    (bdFace G 1 ∩ bdFace G 2).Subsingleton := fun _ ⟨hy1, hy2⟩ _ ⟨hz1, hz2⟩ ↦
  let cl {y} (hy : y ∈ relBoundary (domPhi G)) := relBoundary_closure_proj hG hy
  Prod.ext (closure_extremal_ge_eq (cl hy1.1).1 (cl hz1.1).1 hy1.2 hz1.2)
    (closure_extremal_le_eq (cl hy1.1).2 (cl hz1.1).2 hy2.2 hz2.2)

private theorem openBdFace_01_mem_interior_proj2 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {i : Fin 4} (hi : i = 0 ∨ i = 1) {y : ℝ × ℝ} (hy : y ∈ openBdFace G i) :
    y.2 ∈ interior (proj2 G) := by_contra fun hy2 ↦
  let ⟨hbd, hnot⟩ := mem_openBdFace_iff.1 hy
  (closure_diff_interior_ordConnected (ordConnected_proj2 hG)
    ⟨(relBoundary_closure_proj hG (bdFace_subset_relBoundary hbd)).2, hy2⟩).elim
    (fun h ↦ hnot 2 (by rcases hi with rfl | rfl <;> decide) ⟨bdFace_subset_relBoundary hbd, h⟩)
    (fun h ↦ hnot 3 (by rcases hi with rfl | rfl <;> decide) ⟨bdFace_subset_relBoundary hbd, h⟩)

private theorem openBdFace_23_mem_interior_proj1 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {i : Fin 4} (hi : i = 2 ∨ i = 3) {y : ℝ × ℝ} (hy : y ∈ openBdFace G i) :
    y.1 ∈ interior (proj1 G) := by_contra fun hy1 ↦
  let ⟨hbd, hnot⟩ := mem_openBdFace_iff.1 hy
  (closure_diff_interior_ordConnected (ordConnected_proj1 hG)
    ⟨(relBoundary_closure_proj hG (bdFace_subset_relBoundary hbd)).1, hy1⟩).elim
    (fun h ↦ hnot 0 (by rcases hi with rfl | rfl <;> decide) ⟨bdFace_subset_relBoundary hbd, h⟩)
    (fun h ↦ hnot 1 (by rcases hi with rfl | rfl <;> decide) ⟨bdFace_subset_relBoundary hbd, h⟩)

private theorem le_of_mem_ArgG_of_lt {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y z x u : ℝ × ℝ} (hx : x ∈ ArgG G y) (hu : u ∈ ArgG G z)
    (h1 : y.1 < z.1) (h2 : y.2 < z.2) : x.1 ≤ u.1 ∧ x.2 ≤ u.2 := by
  have hxG := (mem_ArgG_iff.1 hx).1; have huG := (mem_ArgG_iff.1 hu).1
  rcases monotone_pair_order hG hxG huG with hle | hge; · exact hle
  have hcy := EReal.coe_le_coe_iff.1 ((mem_ArgG_iff.1 hx).2 ▸ phiG_le_cost huG)
  have hcz := EReal.coe_le_coe_iff.1 ((mem_ArgG_iff.1 hu).2 ▸ phiG_le_cost hxG)
  have hid : (cost u y - cost x y) - (cost u z - cost x z) =
      (z.1 - y.1) * (u.2 - x.2) + (z.2 - y.2) * (u.1 - x.1) := by simp [cost_apply]; ring
  have hz1 : (z.1 - y.1) * (u.2 - x.2) = 0 := by nlinarith
  have hz2 : (z.2 - y.2) * (u.1 - x.1) = 0 := by nlinarith
  exact ⟨by linarith [(mul_eq_zero.1 hz2).resolve_left (sub_pos.2 h2).ne'],
    by linarith [(mul_eq_zero.1 hz1).resolve_left (sub_pos.2 h1).ne']⟩

private theorem mem_ArgG_self {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {w : ℝ × ℝ}
    (hw : w ∈ G) : w ∈ ArgG G w := mem_ArgG_iff.2 ⟨hw, by simp [(phiG_eq_zero_iff hG).2 hw]⟩

private theorem exists_gt_of_nontrivial_le {P : Set ℝ} (hP : P.Nontrivial) {t : ℝ}
    (ht : ∀ x ∈ P, t ≤ x) : ∃ u ∈ P, t < u := let ⟨p, hp, q, hq, hpq⟩ := hP
  (eq_or_ne p t).elim (fun h ↦ ⟨q, hq, (ht q hq).lt_of_ne' (h ▸ hpq.symm)⟩)
    fun h ↦ ⟨p, hp, (ht p hp).lt_of_ne' h⟩

private theorem exists_lt_of_nontrivial_ge {P : Set ℝ} (hP : P.Nontrivial) {t : ℝ}
    (ht : ∀ x ∈ P, x ≤ t) : ∃ u ∈ P, u < t := let ⟨p, hp, q, hq, hpq⟩ := hP
  (eq_or_ne p t).elim (fun h ↦ ⟨q, hq, (ht q hq).lt_of_ne (h ▸ hpq.symm)⟩)
    fun h ↦ ⟨p, hp, (ht p hp).lt_of_ne h⟩

private theorem exists_gt_in_G_of_proj {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} {u₁ v₂ : ℝ} (hu : u₁ ∈ proj1 G) (hv : v₂ ∈ proj2 G)
    (hy1 : y.1 < u₁) (hy2 : y.2 < v₂) : ∃ w ∈ G, y.1 < w.1 ∧ y.2 < w.2 :=
  let ⟨_, hp⟩ := mem_proj1_iff.1 hu; let ⟨_, hq⟩ := mem_proj2_iff.1 hv
  (monotone_pair_order hG hp hq).elim (fun ⟨h1, _⟩ ↦ ⟨(_, v₂), hq, hy1.trans_le h1, hy2⟩)
    fun ⟨_, h2⟩ ↦ ⟨(u₁, _), hp, hy1, hy2.trans_le h2⟩

private theorem exists_lt_in_G_of_proj {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} {u₁ v₂ : ℝ} (hu : u₁ ∈ proj1 G) (hv : v₂ ∈ proj2 G)
    (hy1 : u₁ < y.1) (hy2 : v₂ < y.2) : ∃ w ∈ G, w.1 < y.1 ∧ w.2 < y.2 :=
  let ⟨_, hp⟩ := mem_proj1_iff.1 hu; let ⟨_, hq⟩ := mem_proj2_iff.1 hv
  (monotone_pair_order hG hp hq).elim (fun ⟨_, h2⟩ ↦ ⟨(u₁, _), hp, hy1, h2.trans_lt hy2⟩)
    fun ⟨h1, _⟩ ↦ ⟨(_, v₂), hq, h1.trans_lt hy1, hy2⟩

private theorem mem_domGradPhi_of_open_box {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y y_lo y_hi : ℝ × ℝ} (hy_bd : y ∈ relBoundary (domPhi G)) (hy_u : y ∈ udomArg G)
    (hlo : y_lo ∈ domArg G) (hhi : y_hi ∈ domArg G)
    (h1 : y_lo.1 < y.1 ∨ ∀ p ∈ proj1 G, y_lo.1 ≤ p)
    (h2 : y_lo.2 < y.2 ∨ ∀ q ∈ proj2 G, y_lo.2 ≤ q)
    (h3 : y.1 < y_hi.1 ∨ ∀ p ∈ proj1 G, p ≤ y_hi.1)
    (h4 : y.2 < y_hi.2 ∨ ∀ q ∈ proj2 G, q ≤ y_hi.2) : y ∈ domGradPhi G := by
  obtain ⟨hnv, hnh⟩ := not_line_of_mem_relBoundary hG hy_bd
  obtain ⟨x, hxA, huniq⟩ := mem_udomArg_iff.1 hy_u
  obtain ⟨x0, hx0⟩ := mem_domArg_iff.1 hlo; obtain ⟨x1, hx1⟩ := mem_domArg_iff.1 hhi
  have hy_dom := mem_domPhi_of_mem_domArg (mem_domArg_iff.2 ⟨x, hxA⟩)
  have hy_cl : y ∈ closure (domClassicGradPhi G) :=
    (closure_domClassicGradPhi_eq hG hnv hnh).symm ▸ subset_closure hy_dom
  refine ⟨hy_dom, (y.2 - x.2, y.1 - x.1), hy_dom, Or.inr ⟨hy_bd, hy_cl, fun yn hyn hlim ↦ ?_⟩⟩
  have ev_lt {c : ℝ} {f : ℝ × ℝ → ℝ} {P : Set ℝ} (hf : Continuous f) (hP : P.OrdConnected)
      (hfn : ∀ n, f (yn n) ∈ interior P) (h : c < f y ∨ ∀ p ∈ P, c ≤ p) :
      ∀ᶠ n in atTop, c < f (yn n) :=
    h.elim (fun h' ↦ hlim ((isOpen_lt continuous_const hf).mem_nhds h')) fun h' ↦
      Eventually.of_forall fun n ↦ let ⟨⟨p, hp, hpz⟩, _⟩ :=
        (mem_interior_iff_of_ordConnected hP).1 (hfn n); (h' p hp).trans_lt hpz
  have ev_gt {c : ℝ} {f : ℝ × ℝ → ℝ} {P : Set ℝ} (hf : Continuous f) (hP : P.OrdConnected)
      (hfn : ∀ n, f (yn n) ∈ interior P) (h : f y < c ∨ ∀ p ∈ P, p ≤ c) :
      ∀ᶠ n in atTop, f (yn n) < c :=
    h.elim (fun h' ↦ hlim ((isOpen_lt hf continuous_const).mem_nhds h')) fun h' ↦
      Eventually.of_forall fun n ↦ let ⟨_, ⟨p, hp, hzp⟩⟩ :=
        (mem_interior_iff_of_ordConnected hP).1 (hfn n); hzp.trans_le (h' p hp)
  have hzA n : DcPhi G (yn n) ∈ ArgG G (yn n) := by
    rw [(lemma_21 hG (hyn n).1).2 (domClassicGradPhi_subset_domGradPhi G (hyn n))]; rfl
  let p1 n := (interior_domPhi_eq_prod hG ▸ (hyn n).1).1
  let p2 n := (interior_domPhi_eq_prod hG ▸ (hyn n).1).2
  have hdc_lim := tendsto_of_mem_ArgG_eventually_mem_box hG hy_dom huniq
    (fun n ↦ interior_subset (hyn n).1) hlim hzA (by
    filter_upwards [ev_lt continuous_fst (ordConnected_proj1 hG) p1 h1,
      ev_lt continuous_snd (ordConnected_proj2 hG) p2 h2,
      ev_gt continuous_fst (ordConnected_proj1 hG) p1 h3,
      ev_gt continuous_snd (ordConnected_proj2 hG) p2 h4] with n h1' h2' h3' h4'
    have lo := le_of_mem_ArgG_of_lt hG hx0 (hzA n) h1' h2'
    have hi := le_of_mem_ArgG_of_lt hG (hzA n) hx1 h3' h4'
    exact ⟨⟨lo.1, hi.1⟩, ⟨lo.2, hi.2⟩⟩)
  rw [show (fun n ↦ classicPhiGrad G (yn n)) = fun n ↦
    ((yn n).2 - (DcPhi G (yn n)).2, (yn n).1 - (DcPhi G (yn n)).1) from funext fun n ↦ by
      simp only [DcPhi_apply, phiGrad_eq_classicPhiGrad (hyn n).1]; ext <;> dsimp <;> ring]
  exact ((continuous_snd.continuousAt.tendsto.comp hlim).sub
    (continuous_snd.continuousAt.tendsto.comp hdc_lim)).prodMk_nhds
    ((continuous_fst.continuousAt.tendsto.comp hlim).sub
      (continuous_fst.continuousAt.tendsto.comp hdc_lim))

/-- Each open linear boundary face `openBdFace G i` contains at most one point of
$\widehat{\mathrm{dom}}(\mathrm{Arg}_G) \setminus \mathrm{dom}(\nabla \phi_G)$. -/
theorem openBdFace_inter_sdiff_subsingleton {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (i : Fin 4) : (openBdFace G i ∩ (udomArg G \ domGradPhi G)).Subsingleton := by
  intro y0 hy0 y1 hy1
  have toDom {y} (hy : y ∈ udomArg G) :=
    mem_domArg_iff.2 (let ⟨x, hx, _⟩ := mem_udomArg_iff.1 hy; ⟨x, hx⟩)
  have selfA {w} (hw : w ∈ G) := mem_domArg_iff.2 ⟨w, mem_ArgG_self hG hw⟩
  have cl {y} := relBoundary_closure_proj hG (y := y)
  have nl {y} := not_line_of_mem_relBoundary hG (y := y)
  have int1 {t} := (mem_interior_iff_of_ordConnected (ordConnected_proj1 hG) (y := t)).1
  have int2 {t} := (mem_interior_iff_of_ordConnected (ordConnected_proj2 hG) (y := t)).1
  have nt1 hnv :=
    Set.not_subsingleton_iff.1 (mt (isVerticalLine_iff_subsingleton_proj1 hG).2 hnv)
  have nt2 hnh :=
    Set.not_subsingleton_iff.1 (mt (isHorizontalLine_iff_subsingleton_proj2 hG).2 hnh)
  have sym_eq {T : Set (ℝ × ℝ)} {a b : ℝ × ℝ} (ha : a ∈ T) (hb : b ∈ T) (p : ℝ × ℝ → ℝ)
      (hs : ∀ x y, x ∈ T → y ∈ T → p x < p y → False)
      (he : ∀ x y, x ∈ T → y ∈ T → p x = p y → x = y) : a = b :=
    (lt_trichotomy (p a) (p b)).elim (fun h ↦ absurd h (hs a b ha hb))
      fun h ↦ h.elim (he a b ha hb) fun h ↦ absurd h (hs b a hb ha)
  fin_cases i
  · refine sym_eq hy0 hy1 Prod.snd (fun _ _ ha hb hlt ↦ ?_) fun _ _ ha hb he ↦
      Prod.ext (closure_extremal_le_eq (cl ha.1.1.1).1 (cl hb.1.1.1).1 ha.1.1.2 hb.1.1.2) he
    obtain ⟨u₁, hu₁, hbu⟩ := exists_gt_of_nontrivial_le (nt1 (nl hb.1.1.1).1) hb.1.1.2
    obtain ⟨_, ⟨v₂, hv₂, hyv⟩⟩ := int2 (openBdFace_01_mem_interior_proj2 hG (Or.inl rfl) hb.1)
    obtain ⟨_, hwG, hw1, hw2⟩ := exists_gt_in_G_of_proj hG hu₁ hv₂ hbu hyv
    exact hb.2.2 (mem_domGradPhi_of_open_box hG hb.1.1.1 hb.2.1 (toDom ha.2.1) (selfA hwG)
      (Or.inr ha.1.1.2) (Or.inl hlt) (Or.inl hw1) (Or.inl hw2))
  · refine sym_eq hy0 hy1 Prod.snd (fun _ _ ha hb hlt ↦ ?_) fun _ _ ha hb he ↦
      Prod.ext (closure_extremal_ge_eq (cl ha.1.1.1).1 (cl hb.1.1.1).1 ha.1.1.2 hb.1.1.2) he
    obtain ⟨u₁, hu₁, hub⟩ := exists_lt_of_nontrivial_ge (nt1 (nl ha.1.1.1).1) ha.1.1.2
    obtain ⟨⟨v₂, hv₂, hvy⟩, _⟩ := int2 (openBdFace_01_mem_interior_proj2 hG (Or.inr rfl) ha.1)
    obtain ⟨_, hwG, hw1, hw2⟩ := exists_lt_in_G_of_proj hG hu₁ hv₂ hub hvy
    exact ha.2.2 (mem_domGradPhi_of_open_box hG ha.1.1.1 ha.2.1 (selfA hwG) (toDom hb.2.1)
      (Or.inl hw1) (Or.inl hw2) (Or.inr hb.1.1.2) (Or.inl hlt))
  · refine sym_eq hy0 hy1 Prod.fst (fun _ _ ha hb hlt ↦ ?_) fun _ _ ha hb he ↦
      Prod.ext he (closure_extremal_le_eq (cl ha.1.1.1).2 (cl hb.1.1.1).2 ha.1.1.2 hb.1.1.2)
    obtain ⟨v₂, hv₂, hbv⟩ := exists_gt_of_nontrivial_le (nt2 (nl hb.1.1.1).2) hb.1.1.2
    obtain ⟨_, ⟨u₁, hu₁, hyu⟩⟩ := int1 (openBdFace_23_mem_interior_proj1 hG (Or.inl rfl) hb.1)
    obtain ⟨_, hwG, hw1, hw2⟩ := exists_gt_in_G_of_proj hG hu₁ hv₂ hyu hbv
    exact hb.2.2 (mem_domGradPhi_of_open_box hG hb.1.1.1 hb.2.1 (toDom ha.2.1) (selfA hwG)
      (Or.inl hlt) (Or.inr ha.1.1.2) (Or.inl hw1) (Or.inl hw2))
  · refine sym_eq hy0 hy1 Prod.fst (fun _ _ ha hb hlt ↦ ?_) fun _ _ ha hb he ↦
      Prod.ext he (closure_extremal_ge_eq (cl ha.1.1.1).2 (cl hb.1.1.1).2 ha.1.1.2 hb.1.1.2)
    obtain ⟨v₂, hv₂, hvb⟩ := exists_lt_of_nontrivial_ge (nt2 (nl ha.1.1.1).2) ha.1.1.2
    obtain ⟨⟨u₁, hu₁, huy⟩, _⟩ := int1 (openBdFace_23_mem_interior_proj1 hG (Or.inr rfl) ha.1)
    obtain ⟨_, hwG, hw1, hw2⟩ := exists_lt_in_G_of_proj hG hu₁ hv₂ huy hvb
    exact ha.2.2 (mem_domGradPhi_of_open_box hG ha.1.1.1 ha.2.1 (selfA hwG) (toDom hb.2.1)
      (Or.inl hw1) (Or.inl hw2) (Or.inl hlt) (Or.inr hb.1.1.2))

/-- If both open faces adjacent to the top-left corner `bdFace G 0 ∩ bdFace G 3` meet
$\mathrm{dom}\,\mathrm{Arg}_G$, then the corner point lies in $\mathrm{dom}(\nabla \phi_G)$
whenever it lies in $\widehat{\mathrm{dom}}(\mathrm{Arg}_G)$. -/
theorem corner03_mem_domGradPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y z0 z3 : ℝ × ℝ} (hy : y ∈ bdFace G 0 ∩ bdFace G 3 ∩ udomArg G)
    (hz0 : z0 ∈ openBdFace G 0 ∩ domArg G) (hz3 : z3 ∈ openBdFace G 3 ∩ domArg G) :
    y ∈ domGradPhi G :=
  let ⟨_, ⟨v, hv, hzv⟩⟩ := (mem_interior_iff_of_ordConnected (ordConnected_proj2 hG)).1
    (openBdFace_01_mem_interior_proj2 hG (Or.inl rfl) hz0.1)
  let ⟨⟨u, hu, huz⟩, _⟩ := (mem_interior_iff_of_ordConnected (ordConnected_proj1 hG)).1
    (openBdFace_23_mem_interior_proj1 hG (Or.inr rfl) hz3.1)
  mem_domGradPhi_of_open_box hG hy.1.1.1 hy.2 hz0.2 hz3.2 (Or.inr hz0.1.1.2)
    (Or.inl (hzv.trans_le (hy.1.2.2 v hv))) (Or.inl ((hy.1.1.2 u hu).trans_lt huz))
    (Or.inr hz3.1.1.2)

/-- Symmetric corner lemma for the bottom-right corner `bdFace G 1 ∩ bdFace G 2`. -/
theorem corner12_mem_domGradPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y z1 z2 : ℝ × ℝ} (hy : y ∈ bdFace G 1 ∩ bdFace G 2 ∩ udomArg G)
    (hz1 : z1 ∈ openBdFace G 1 ∩ domArg G) (hz2 : z2 ∈ openBdFace G 2 ∩ domArg G) :
    y ∈ domGradPhi G :=
  let ⟨⟨v, hv, hvz⟩, _⟩ := (mem_interior_iff_of_ordConnected (ordConnected_proj2 hG)).1
    (openBdFace_01_mem_interior_proj2 hG (Or.inr rfl) hz1.1)
  let ⟨_, ⟨u, hu, hzu⟩⟩ := (mem_interior_iff_of_ordConnected (ordConnected_proj1 hG)).1
    (openBdFace_23_mem_interior_proj1 hG (Or.inl rfl) hz2.1)
  mem_domGradPhi_of_open_box hG hy.1.1.1 hy.2 hz2.2 hz1.2
    (Or.inl (hzu.trans_le (hy.1.1.2 u hu))) (Or.inr hz2.1.1.2) (Or.inr hz1.1.1.2)
    (Or.inl ((hy.1.2.2 v hv).trans_lt hvz))

private theorem lemma_25_corner_case {G : Set (ℝ × ℝ)} {i j : Fin 4} (hij : i ≠ j)
    (h_exh : ∀ y ∈ udomArg G \ domGradPhi G, ∃ k : Fin 4, y ∈ bdFace G k)
    (h_only : ∀ y ∈ udomArg G \ domGradPhi G, ∀ k : Fin 4, y ∈ bdFace G k → k = i ∨ k = j)
    (hi_sub : (openBdFace G i ∩ (udomArg G \ domGradPhi G)).Subsingleton)
    (hj_sub : (openBdFace G j ∩ (udomArg G \ domGradPhi G)).Subsingleton)
    (hC_sub : (bdFace G i ∩ bdFace G j).Subsingleton)
    (hcorner : ∀ y ∈ bdFace G i ∩ bdFace G j ∩ udomArg G,
      ∀ z1 ∈ openBdFace G i ∩ domArg G, ∀ z2 ∈ openBdFace G j ∩ domArg G, y ∈ domGradPhi G) :
    (udomArg G \ domGradPhi G).Finite ∧ (udomArg G \ domGradPhi G).ncard ≤ 2 ∧
      ∀ y0 ∈ udomArg G \ domGradPhi G, ∀ y1 ∈ udomArg G \ domGradPhi G, y0 ≠ y1 →
        ∃ a b : Fin 4, a ≠ b ∧ y0 ∈ bdFace G a ∧ y1 ∈ bdFace G b := by
  let S := udomArg G \ domGradPhi G; let A := openBdFace G i ∩ S
  let B := openBdFace G j ∩ S; let C := bdFace G i ∩ bdFace G j ∩ S
  have part_A y (hy : y ∈ S) : y ∈ A ∨ y ∈ B ∨ y ∈ C := by
    obtain ⟨k, hk⟩ := h_exh y hy; rcases h_only y hy k hk with rfl | rfl
    · exact (em (y ∈ bdFace G j)).elim (fun h ↦ Or.inr (Or.inr ⟨⟨hk, h⟩, hy⟩)) fun h ↦
        Or.inl ⟨mem_openBdFace_iff.2 ⟨hk, fun m hm hm' ↦
          (h_only y hy m hm').elim hm (h <| · ▸ hm')⟩, hy⟩
    · exact (em (y ∈ bdFace G i)).elim (fun h ↦ Or.inr (Or.inr ⟨⟨h, hk⟩, hy⟩)) fun h ↦
        Or.inr <| Or.inl ⟨mem_openBdFace_iff.2 ⟨hk, fun m hm hm' ↦
          (h_only y hy m hm').elim (h <| · ▸ hm') hm⟩, hy⟩
  have finish (X Y : Set (ℝ × ℝ)) (hS_sub : S ⊆ X ∪ Y) (hXs : X.Subsingleton)
      (hYs : Y.Subsingleton) (hXS : X ⊆ S) (hYS : Y ⊆ S)
      (hXb : X ⊆ bdFace G i) (hYb : Y ⊆ bdFace G j) :
      S.Finite ∧ S.ncard ≤ 2 ∧ ∀ y0 ∈ S, ∀ y1 ∈ S, y0 ≠ y1 →
        ∃ a b : Fin 4, a ≠ b ∧ y0 ∈ bdFace G a ∧ y1 ∈ bdFace G b := by
    have hS : S = X ∪ Y := Subset.antisymm hS_sub (union_subset hXS hYS)
    have fc {T : Set (ℝ × ℝ)} (hT : T.Subsingleton) : T.Finite ∧ T.ncard ≤ 1 :=
      hT.eq_empty_or_singleton.elim (by rintro rfl; simp) (by rintro ⟨_, rfl⟩; simp)
    refine ⟨hS ▸ (fc hXs).1.union (fc hYs).1,
      hS ▸ (ncard_union_le X Y).trans (by linarith [(fc hXs).2, (fc hYs).2]),
      fun y0 hy0 y1 hy1 hne ↦ ?_⟩
    rw [hS] at hy0 hy1; rcases hy0 with hy0 | hy0 <;> rcases hy1 with hy1 | hy1
    exacts [absurd (hXs hy0 hy1) hne, ⟨i, j, hij, hXb hy0, hYb hy1⟩,
      ⟨j, i, hij.symm, hYb hy0, hXb hy1⟩, absurd (hYs hy0 hy1) hne]
  have obf {k} : openBdFace G k ∩ S ⊆ bdFace G k := fun _ h ↦ (mem_openBdFace_iff.1 h.1).1
  by_cases hC_ne : C.Nonempty
  · obtain ⟨yc, ⟨hci, hcj⟩, hcU, hcG⟩ := hC_ne
    have toD {z} (hz : z ∈ udomArg G) :=
      mem_domArg_iff.2 (let ⟨x, hx, _⟩ := mem_udomArg_iff.1 hz; ⟨x, hx⟩)
    have hnot : ¬ (A.Nonempty ∧ B.Nonempty) := fun ⟨⟨z1, hz1f, hz1U, _⟩, ⟨z2, hz2f, hz2U, _⟩⟩ ↦
      hcG (hcorner yc ⟨⟨hci, hcj⟩, hcU⟩ z1 ⟨hz1f, toD hz1U⟩ z2 ⟨hz2f, toD hz2U⟩)
    exact (not_and_or.1 hnot).elim
      (fun hA0 ↦ finish C B (fun y hy ↦ (part_A y hy).elim (fun ha ↦ absurd ⟨y, ha⟩ hA0)
        (·.symm)) (hC_sub.anti inter_subset_left) hj_sub inter_subset_right inter_subset_right
        (fun _ h ↦ h.1.1) obf)
      (fun hB0 ↦ finish A C (fun y hy ↦ (part_A y hy).elim Or.inl
        fun h ↦ h.elim (fun hb ↦ absurd ⟨y, hb⟩ hB0) Or.inr)
        hi_sub (hC_sub.anti inter_subset_left) inter_subset_right inter_subset_right
        obf fun _ h ↦ h.1.2)
  · exact finish A B (fun y hy ↦ (part_A y hy).elim Or.inl
      fun h ↦ h.elim Or.inr fun hc ↦ absurd ⟨y, hc⟩ hC_ne)
      hi_sub hj_sub inter_subset_right inter_subset_right obf obf

/-- **Lemma 25 (`\label{lem:25}`)**: the exceptional set
$\widehat{\mathrm{dom}}(\mathrm{Arg}_G) \setminus \mathrm{dom}(\nabla \phi_G)$ is finite with at
most two points, and any two distinct points lie on different linear boundary faces of
$\partial(\mathrm{dom}\,\phi_G)$. -/
theorem lemma_25 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    (udomArg G \ domGradPhi G).Finite ∧ (udomArg G \ domGradPhi G).ncard ≤ 2 ∧
      ∀ y0 ∈ udomArg G \ domGradPhi G, ∀ y1 ∈ udomArg G \ domGradPhi G, y0 ≠ y1 →
        ∃ i j : Fin 4, i ≠ j ∧ y0 ∈ bdFace G i ∧ y1 ∈ bdFace G j := by
  by_cases hl : IsVerticalLine G ∨ IsHorizontalLine G
  · rw [udomArg_eq_empty_of_line hG hl, Set.empty_sdiff]
    exact ⟨finite_empty, by simp, fun _ ↦ False.elim⟩
  push Not at hl; let S := udomArg G \ domGradPhi G
  have hS_exh y (hy : y ∈ S) : ∃ i : Fin 4, y ∈ bdFace G i := bdFace_exhaust hG <| by
    rw [mem_relBoundary_iff, intrinsicInterior_domPhi_eq_interior hG hl.1 hl.2]
    exact ⟨subset_closure (mem_domPhi_of_mem_domArg (mem_domArg_iff.2
      (let ⟨x, hx, _⟩ := mem_udomArg_iff.1 hy.1; ⟨x, hx⟩))), fun hyI ↦
      hy.2 (((lemma_21 hG hyI).1).2 hy.1)⟩
  have ec {i j a b : Fin 4} (hk4 : ∀ k : Fin 4, k = i ∨ k = j ∨ k = a ∨ k = b)
      (ha : bdFace G a = ∅) (hb : bdFace G b = ∅) :
      ∀ y ∈ S, ∀ k : Fin 4, y ∈ bdFace G k → k = i ∨ k = j := fun _ _ k hk ↦ by
    rcases hk4 k with rfl | rfl | rfl | rfl <;>
      [exact Or.inl rfl; exact Or.inr rfl; rw [ha] at hk; rw [hb] at hk] <;> exact False.elim hk
  have strip {i j : Fin 4} (hij : i ≠ j) (hdisj : Disjoint (bdFace G i) (bdFace G j))
      (h_only : ∀ y ∈ S, ∀ k : Fin 4, y ∈ bdFace G k → k = i ∨ k = j) :=
    lemma_25_corner_case hij hS_exh h_only (openBdFace_inter_sdiff_subsingleton hG _)
      (openBdFace_inter_sdiff_subsingleton hG _)
      (fun _ h1 _ _ ↦ absurd h1.2 (Set.disjoint_left.1 hdisj h1.1))
      (fun _ h1 ↦ absurd h1.1.2 (Set.disjoint_left.1 hdisj h1.1.1))
  by_cases h0 : (bdFace G 0).Nonempty <;> by_cases h1 : (bdFace G 1).Nonempty
  · exact strip (by decide) (bdFace_disjoint_zero_one hG) (ec (fun k ↦ by fin_cases k <;> decide)
      (bdFace_zero_ne_empty_imp_two_empty hG h0) (bdFace_one_ne_empty_imp_three_empty hG h1))
  · exact lemma_25_corner_case (by decide) hS_exh (ec (fun k ↦ by fin_cases k <;> decide)
      (Set.not_nonempty_iff_eq_empty.1 h1) (bdFace_zero_ne_empty_imp_two_empty hG h0))
      (openBdFace_inter_sdiff_subsingleton hG 0) (openBdFace_inter_sdiff_subsingleton hG 3)
      (bdFace_zero_three_subsingleton hG) (fun _ hy _ hz0 _ hz3 ↦
        corner03_mem_domGradPhi hG hy hz0 hz3)
  · exact lemma_25_corner_case (by decide) hS_exh (ec (fun k ↦ by fin_cases k <;> decide)
      (Set.not_nonempty_iff_eq_empty.1 h0) (bdFace_one_ne_empty_imp_three_empty hG h1))
      (openBdFace_inter_sdiff_subsingleton hG 1) (openBdFace_inter_sdiff_subsingleton hG 2)
      (bdFace_one_two_subsingleton hG) (fun _ hy _ hz1 _ hz2 ↦
        corner12_mem_domGradPhi hG hy hz1 hz2)
  · exact strip (by decide) (bdFace_disjoint_two_three hG) (ec (fun k ↦ by fin_cases k <;> decide)
      (Set.not_nonempty_iff_eq_empty.1 h0) (Set.not_nonempty_iff_eq_empty.1 h1))

/-! ### 7. Main Structural Theorem (`theorem_9_expanded`), Measurability of `udomArg`, and APIs -/

theorem domGradPhi_sdiff_udomArg_subset {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    domGradPhi G \ udomArg G ⊆ relBoundary (domPhi G) ∩ G := fun y ⟨hyG, hyU⟩ ↦
  ⟨(hasPhiGradAt_phiGrad hyG).2.elim (fun ⟨hyI, _⟩ ↦ absurd (((lemma_21 hG hyI).1).1 hyG) hyU)
      And.left,
   not_not.1 fun hy_notG ↦ let harg := lemma_24 hG ⟨hyG, hy_notG⟩
     hyU (mem_udomArg_iff.2 ⟨DcPhi G y, harg ▸ rfl, fun _ hw ↦ by
       rwa [harg, mem_singleton_iff] at hw⟩)⟩

theorem relBoundary_inter_G_eq_relBoundary_inter_iUnion {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) :
    relBoundary (domPhi G) ∩ G =
      relBoundary (domPhi G) ∩ ((⋃ t ∈ TVert G, EVert G t) ∪ (⋃ t ∈ THoriz G, EHoriz G t)) := by
  refine Subset.antisymm (fun y ⟨hbd, hyG⟩ ↦ ⟨hbd, ?_⟩) (fun y ⟨hbd, hyU⟩ ↦ ⟨hbd, ?_⟩)
  · have pt_mem := ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2
    have mk_v z (hz : z ∈ G) (h1 : z.1 = y.1) (hne : z ≠ y) :
        y ∈ (⋃ t ∈ TVert G, EVert G t) ∪ (⋃ t ∈ THoriz G, EHoriz G t) := Or.inl <|
      mem_iUnion₂.2 ⟨y.1, mem_TVert_iff.2 ⟨y, mem_EVert_iff.2 ⟨hyG, rfl⟩,
        z, mem_EVert_iff.2 ⟨hz, h1⟩, hne.symm⟩, mem_EVert_iff.2 ⟨hyG, rfl⟩⟩
    have mk_h z (hz : z ∈ G) (h2 : z.2 = y.2) (hne : z ≠ y) :
        y ∈ (⋃ t ∈ TVert G, EVert G t) ∪ (⋃ t ∈ THoriz G, EHoriz G t) := Or.inr <|
      mem_iUnion₂.2 ⟨y.2, mem_THoriz_iff.2 ⟨y, mem_EHoriz_iff.2 ⟨hyG, rfl⟩,
        z, mem_EHoriz_iff.2 ⟨hz, h2⟩, hne.symm⟩, mem_EHoriz_iff.2 ⟨hyG, rfl⟩⟩
    rcases bdFace_exhaust hG hbd with ⟨i, hi⟩; fin_cases i <;> dsimp only at hi
    · exact mk_v _ (pt_mem (y.1, y.2 - 1) fun r hr ↦ (monotone_pair_order hG hyG hr).elim
        (fun _ ↦ by rw [cost_apply]; nlinarith) fun ⟨h1, _⟩ ↦ by
          rw [cost_apply, le_antisymm h1 (hi.2 r.1 (fst_mem_proj1 hr)), sub_self, zero_mul])
        rfl (by simp [Prod.ext_iff])
    · exact mk_v _ (pt_mem (y.1, y.2 + 1) fun r hr ↦ (monotone_pair_order hG hyG hr).elim
        (fun ⟨h1, _⟩ ↦ by
          rw [cost_apply, le_antisymm (hi.2 r.1 (fst_mem_proj1 hr)) h1, sub_self, zero_mul])
        fun _ ↦ by rw [cost_apply]; nlinarith) rfl (by simp [Prod.ext_iff])
    · exact mk_h _ (pt_mem (y.1 - 1, y.2) fun r hr ↦ (monotone_pair_order hG hyG hr).elim
        (fun _ ↦ by rw [cost_apply]; nlinarith) fun ⟨_, h2⟩ ↦ by
          rw [cost_apply, le_antisymm h2 (hi.2 r.2 (snd_mem_proj2 hr)), sub_self, mul_zero])
        rfl (by simp [Prod.ext_iff])
    · exact mk_h _ (pt_mem (y.1 + 1, y.2) fun r hr ↦ (monotone_pair_order hG hyG hr).elim
        (fun ⟨_, h2⟩ ↦ by
          rw [cost_apply, le_antisymm (hi.2 r.2 (snd_mem_proj2 hr)) h2, sub_self, mul_zero])
        fun _ ↦ by rw [cost_apply]; nlinarith) rfl (by simp [Prod.ext_iff])
  · exact hyU.elim (fun hyV ↦ let ⟨_, _, h⟩ := mem_iUnion₂.1 hyV; (mem_EVert_iff.1 h).1)
      fun hyH ↦ let ⟨_, _, h⟩ := mem_iUnion₂.1 hyH; (mem_EHoriz_iff.1 h).1

theorem measurableSet_udomArg {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    MeasurableSet (udomArg G) :=
  (show udomArg G = (G \ ((⋃ t ∈ TVert G, EVert G t) ∪ (⋃ t ∈ THoriz G, EHoriz G t))) ∪
      (domGradPhi G \ G) ∪ (udomArg G \ domGradPhi G) from by
    rw [iUnion_EVert_union_EHoriz_eq_G_sdiff_udomArg hG]; ext y
    refine ⟨fun hyU ↦ (em (y ∈ G)).elim (fun hyG ↦ Or.inl (Or.inl ⟨hyG, fun h ↦ h.2 hyU⟩))
      (fun hyG ↦ (em (y ∈ domGradPhi G)).elim (fun h ↦ Or.inl (Or.inr ⟨h, hyG⟩))
        fun h ↦ Or.inr ⟨hyU, h⟩), ?_⟩
    rintro ((⟨hyG, hyE⟩ | ⟨hyD, hyG⟩) | ⟨hyU, _⟩)
    exacts [not_not.1 fun hn ↦ hyE ⟨hyG, hn⟩,
      let harg := lemma_24 hG ⟨hyD, hyG⟩
      mem_udomArg_iff.2 ⟨DcPhi G y, harg ▸ rfl, fun _ hw ↦ by
        rwa [harg, mem_singleton_iff] at hw⟩, hyU]) ▸
  ((hG.isClosed.measurableSet.diff (measurableSet_iUnion_EVert_union_EHoriz hG)).union
    ((measurableSet_domGradPhi G).diff hG.isClosed.measurableSet)).union
    (lemma_25 hG).1.measurableSet

/-- **Theorem 9 (`\label{th:9}`)** expressed in terms of the vertical and horizontal slice union
$(\bigcup_{t} E_1^G(t)) \cup (\bigcup_{t} E_2^G(t))$. -/
theorem theorem_9_expanded {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    (domGradPhi G \ udomArg G ⊆ relBoundary (domPhi G) ∩ G ∧
      relBoundary (domPhi G) ∩ G =
        relBoundary (domPhi G) ∩
          ((⋃ t ∈ TVert G, EVert G t) ∪ (⋃ t ∈ THoriz G, EHoriz G t))) ∧
    ((udomArg G \ domGradPhi G).Finite ∧
      (udomArg G \ domGradPhi G).ncard ≤ 2 ∧
      ∀ y0 ∈ udomArg G \ domGradPhi G, ∀ y1 ∈ udomArg G \ domGradPhi G, y0 ≠ y1 →
        ∃ i j : Fin 4, i ≠ j ∧ y0 ∈ bdFace G i ∧ y1 ∈ bdFace G j) ∧
    (∀ y ∈ domGradPhi G ∩ udomArg G,
      ArgG G y = {DcPhi G y} ∧
      phiG G y = (cost (DcPhi G y) y : EReal) ∧
      (phiG G y).toReal = (phiGrad G y).1 * (phiGrad G y).2) := by
  refine ⟨⟨domGradPhi_sdiff_udomArg_subset hG,
      relBoundary_inter_G_eq_relBoundary_inter_iUnion hG⟩, lemma_25 hG, fun y ⟨hyD, hyU⟩ ↦ ?_⟩
  have harg : ArgG G y = {DcPhi G y} := (em (y ∈ G)).elim
    (fun hyG ↦ (hasPhiGradAt_phiGrad hyD).2.elim (fun ⟨hyI, _⟩ ↦ (lemma_21 hG hyI).2 hyD)
      fun ⟨hbd, _⟩ ↦ absurd hyU ((iUnion_EVert_union_EHoriz_eq_G_sdiff_udomArg hG).subset
        ((relBoundary_inter_G_eq_relBoundary_inter_iUnion hG).subset ⟨hbd, hyG⟩).2).2)
    fun hyG ↦ lemma_24 hG ⟨hyD, hyG⟩
  have hphi : phiG G y = (cost (DcPhi G y) y : EReal) := (mem_ArgG_iff.1 (harg ▸ rfl)).2
  exact ⟨harg, hphi, by rw [hphi, EReal.toReal_coe, cost_apply, DcPhi_apply]; dsimp only; ring⟩

theorem ArgG_eq_singleton_DcPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∈ domGradPhi G ∩ udomArg G) : ArgG G y = {DcPhi G y} :=
  ((theorem_9_expanded hG).2.2 y hy).1

theorem DcPhi_mem_G {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∈ domGradPhi G ∩ udomArg G) : DcPhi G y ∈ G :=
  (mem_ArgG_iff.1 (by rw [ArgG_eq_singleton_DcPhi hG hy]; exact rfl)).1

theorem eq_DcPhi_of_mem_ArgG {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x : ℝ × ℝ} (hy : y ∈ domGradPhi G ∩ udomArg G) (hx : x ∈ ArgG G y) : x = DcPhi G y := by
  rwa [ArgG_eq_singleton_DcPhi hG hy, mem_singleton_iff] at hx

theorem toReal_phiG_eq_mul_phiGrad {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∈ domGradPhi G ∩ udomArg G) :
    (phiG G y).toReal = (phiGrad G y).1 * (phiGrad G y).2 :=
  ((theorem_9_expanded hG).2.2 y hy).2.2

/-- **Equation (33)**: the union $E^G$ of nontrivial vertical and horizontal segments of $G$ equals
$G \setminus \widehat{\mathrm{dom}}(\mathrm{Arg}_G)$. -/
theorem ESeg_eq_G_sdiff_udomArg {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    ESeg G = G \ udomArg G :=
  (ESeg_def G).symm ▸ iUnion_EVert_union_EHoriz_eq_G_sdiff_udomArg hG

theorem measurableSet_ESeg {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    MeasurableSet (ESeg G) :=
  (ESeg_def G).symm ▸ measurableSet_iUnion_EVert_union_EHoriz hG

theorem relBoundary_inter_G_eq_relBoundary_inter_ESeg {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) :
    relBoundary (domPhi G) ∩ G = relBoundary (domPhi G) ∩ ESeg G :=
  (ESeg_def G).symm ▸ relBoundary_inter_G_eq_relBoundary_inter_iUnion hG

/-- **Theorem 9 (`\label{th:9}`)**: boundary characterization of
$\mathrm{dom}(\nabla \phi_G) \setminus \widehat{\mathrm{dom}}(\mathrm{Arg}_G)$, finiteness
($\le 2$) of $\widehat{\mathrm{dom}}(\mathrm{Arg}_G) \setminus \mathrm{dom}(\nabla \phi_G)$, and
$c$-gradient identity `\eqref{eq:35}` on $\mathrm{dom}(\nabla \phi_G) \cap
\widehat{\mathrm{dom}}(\mathrm{Arg}_G)$. -/
theorem theorem_9 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    (domGradPhi G \ udomArg G ⊆ relBoundary (domPhi G) ∩ G ∧
      relBoundary (domPhi G) ∩ G = relBoundary (domPhi G) ∩ ESeg G) ∧
    ((udomArg G \ domGradPhi G).Finite ∧
      (udomArg G \ domGradPhi G).ncard ≤ 2 ∧
      ∀ y0 ∈ udomArg G \ domGradPhi G, ∀ y1 ∈ udomArg G \ domGradPhi G, y0 ≠ y1 →
        ∃ i j : Fin 4, i ≠ j ∧ y0 ∈ bdFace G i ∧ y1 ∈ bdFace G j) ∧
    (∀ y ∈ domGradPhi G ∩ udomArg G,
      ArgG G y = {DcPhi G y} ∧
      phiG G y = (cost (DcPhi G y) y : EReal) ∧
      (phiG G y).toReal = (phiGrad G y).1 * (phiGrad G y).2) := by
  have h := theorem_9_expanded hG
  rw [← ESeg_def G] at h
  exact h

end Papers.arxiv_1906_03309
