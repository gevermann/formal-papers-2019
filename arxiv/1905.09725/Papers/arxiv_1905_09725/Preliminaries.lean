module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Radu Miculescu, Alexandru Mihail, and
Silviu-Aurelian Urziceanu, "A new algorithm that generates the image of the attractor of a
generalized iterated function system", arXiv:1905.09725 (v1), https://arxiv.org/abs/1905.09725v1.
Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.GeneralizedAttractor
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Preliminaries on Generalized Iterated Function Systems and Euclidean Grid Quantization

This module formalizes the metric hyperspace preliminaries, generalized iterated function system
(GIFS) fractal operators and attractors, and Euclidean cube and grid quantization primitives from
Radu Miculescu, Alexandru Mihail, and Silviu-Aurelian Urziceanu, *A new algorithm that generates
the image of the attractor of a generalized iterated function system*, `arXiv:1905.09725v1`.

## Main declarations

- `Papers.arxiv_1905_09725.directedHausdorffDist`,
  `Papers.arxiv_1905_09725.dist_eq_max_directedHausdorffDist`: directed distance
  $d(K_1, K_2) = \sup_{x \in K_1} d(x, K_2)$ on `TopologicalSpace.NonemptyCompacts X` and its
  representation of the Hausdorff–Pompeiu metric $h(K_1, K_2) = \max\{d(K_1, K_2), d(K_2, K_1)\}$.
- `Papers.arxiv_1905_09725.lipConst`, `Papers.arxiv_1905_09725.IsMetricContraction`,
  `Papers.arxiv_1905_09725.gifsLipConst`,
  `Papers.arxiv_1905_09725.forall_isMetricContraction_iff_isHyperbolicGIFS`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_gifsLipConst`: optimal Lipschitz constant
  $\mathrm{lip}(g)$,
  metric contractions, maximum constitutive Lipschitz constant
  $C = \max\{\mathrm{lip}(f_1), \dots, \mathrm{lip}(f_L)\} < 1$, and equivalence with
  `Dynamics.IsHyperbolicGIFS`.
- `Papers.arxiv_1905_09725.fractalOp`, `Papers.arxiv_1905_09725.diagFractalOp`,
  `Papers.arxiv_1905_09725.gifsAttractor`,
  `Papers.arxiv_1905_09725.lipschitzWith_diagFractalOp`,
  `Papers.arxiv_1905_09725.contractingWith_diagFractalOp`,
  `Papers.arxiv_1905_09725.existsUnique_fixedPoint_fractalOp`,
  `Papers.arxiv_1905_09725.tendsto_presicSeq_fractalOp`,
  `Papers.arxiv_1905_09725.dist_iterate_diagFractalOp_gifsAttractor_le`: the GIFS fractal operator
  $F_{\mathcal{F}}$, diagonal operator $\mathcal{G}_{\mathcal{F}}$, unique nonempty compact
  attractor $A_{\mathcal{F}}$, Prešić multi-step convergence, and geometric error bound for
  diagonal Picard iterates.
- `Papers.arxiv_1905_09725.euclideanFloor`, `Papers.arxiv_1905_09725.euclideanCube`,
  `Papers.arxiv_1905_09725.EuclideanCube`,
  `Papers.arxiv_1905_09725.diam_euclideanCube`, `Papers.arxiv_1905_09725.gridStepError`,
  `Papers.arxiv_1905_09725.gridQuantizeVec`,
  `Papers.arxiv_1905_09725.gridQuantize`, `Papers.arxiv_1905_09725.improvedGridQuantizeVec`,
  `Papers.arxiv_1905_09725.improvedGridQuantize`:
  coordinatewise floor vector, the Euclidean cube $[0, D]^M$ of diameter $D\sqrt{M}$, and the
  standard and nearest-integer grid quantizers on $[0, D]^M$ with step error bounds
  $\varepsilon = D\sqrt{M}/n$ and $\varepsilon/2$.

## Source correspondence

- Section II (lines 134–155): `Papers.arxiv_1905_09725.directedHausdorffDist`,
  `Papers.arxiv_1905_09725.directedHausdorffDist_nonneg`,
  `Papers.arxiv_1905_09725.infDist_le_directedHausdorffDist`,
  `Papers.arxiv_1905_09725.directedHausdorffDist_le_iff`,
  `Papers.arxiv_1905_09725.dist_eq_max_directedHausdorffDist`.
- Section II, Definition 2.1 & Section III (lines 169–180, 223, 254):
  `Papers.arxiv_1905_09725.lipConst`,
  `Papers.arxiv_1905_09725.lipschitzWith_lipConst_of_exists`,
  `Papers.arxiv_1905_09725.lipConst_le_of_lipschitzWith`,
  `Papers.arxiv_1905_09725.IsMetricContraction`, `Papers.arxiv_1905_09725.gifsLipConst`,
  `Papers.arxiv_1905_09725.forall_isMetricContraction_iff_isHyperbolicGIFS`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_gifsLipConst`,
  `Papers.arxiv_1905_09725.gifsLipConst_lt_one`,
  `Papers.arxiv_1905_09725.gifsLipConst_le`, `Papers.arxiv_1905_09725.fractalOp`.
- Section II, Theorem 2.2 & Definition 2.3 (lines 189–210): `Papers.arxiv_1905_09725.gifsAttractor`,
  `Papers.arxiv_1905_09725.fractalOp_const_gifsAttractor`,
  `Papers.arxiv_1905_09725.diagFractalOp_gifsAttractor`,
  `Papers.arxiv_1905_09725.existsUnique_fixedPoint_fractalOp`,
  `Papers.arxiv_1905_09725.eq_gifsAttractor_of_fractalOp_const_eq`,
  `Papers.arxiv_1905_09725.eq_gifsAttractor_of_diagFractalOp_eq`,
  `Papers.arxiv_1905_09725.tendsto_presicSeq_fractalOp`.
- Section II, Remark 2.4 & Section IV.A (lines 214–224, 379–380):
  `Papers.arxiv_1905_09725.diagFractalOp`,
  `Papers.arxiv_1905_09725.lipschitzWith_diagFractalOp`,
  `Papers.arxiv_1905_09725.contractingWith_diagFractalOp`,
  `Papers.arxiv_1905_09725.contractingWith_gifsLipConst_diagFractalOp`,
  `Papers.arxiv_1905_09725.dist_iterate_diagFractalOp_gifsAttractor_le`.
- Section III & Section IV.B, Remark 4.3 (lines 231–303, 425–430):
  `Papers.arxiv_1905_09725.euclideanFloor`,
  `Papers.arxiv_1905_09725.euclideanCube`, `Papers.arxiv_1905_09725.EuclideanCube`,
  `Papers.arxiv_1905_09725.isCompact_euclideanCube`,
  `Papers.arxiv_1905_09725.euclideanCube_nonempty`, `Papers.arxiv_1905_09725.diam_euclideanCube`,
  `Papers.arxiv_1905_09725.dist_le_diam_euclideanCube`,
  `Papers.arxiv_1905_09725.dist_nonemptyCompacts_euclideanCube_le`,
  `Papers.arxiv_1905_09725.gridStepError`, `Papers.arxiv_1905_09725.gridQuantizeVec`,
  `Papers.arxiv_1905_09725.mapsTo_gridQuantizeVec`,
  `Papers.arxiv_1905_09725.gridQuantize`, `Papers.arxiv_1905_09725.dist_gridQuantizeVec_le`,
  `Papers.arxiv_1905_09725.dist_gridQuantizeVec_lt`,
  `Papers.arxiv_1905_09725.dist_gridQuantize_le`, `Papers.arxiv_1905_09725.dist_gridQuantize_lt`.
- Section V, Remark 5.2 (lines 623–647): `Papers.arxiv_1905_09725.abs_sub_floor_add_half_le`,
  `Papers.arxiv_1905_09725.improvedGridQuantizeVec`,
  `Papers.arxiv_1905_09725.mapsTo_improvedGridQuantizeVec`,
  `Papers.arxiv_1905_09725.improvedGridQuantize`,
  `Papers.arxiv_1905_09725.dist_improvedGridQuantizeVec_le`,
  `Papers.arxiv_1905_09725.dist_improvedGridQuantize_le`.

-/

public section

namespace Papers.arxiv_1905_09725

open Dynamics

/-! ### Directed and Hausdorff–Pompeiu Metric on Nonempty Compact Sets -/

section DirectedHausdorff

open Set TopologicalSpace

variable {X : Type*} [MetricSpace X]

/-- Directed distance $d(K_1, K_2) = \sup_{x \in K_1} \inf_{y \in K_2} d(x, y)$ between nonempty
compact subsets $K_1, K_2$ of a metric space $X$. -/
@[expose]
noncomputable def directedHausdorffDist (K₁ K₂ : NonemptyCompacts X) : ℝ :=
  sSup ((fun x : X ↦ Metric.infDist x (K₂ : Set X)) '' (K₁ : Set X))

/-- Unfolding identity for `Papers.arxiv_1905_09725.directedHausdorffDist`. -/
lemma directedHausdorffDist_def (K₁ K₂ : NonemptyCompacts X) :
    directedHausdorffDist K₁ K₂ =
      sSup ((fun x : X ↦ Metric.infDist x (K₂ : Set X)) '' (K₁ : Set X)) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_1905_09725.directedHausdorffDist` on `NonemptyCompacts X`. -/
theorem directedHausdorffDist_nonneg {K₁ K₂ : NonemptyCompacts X} :
    0 ≤ directedHausdorffDist K₁ K₂ :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ Metric.infDist_nonneg

/-- Point-to-set infimum distance bound $d(x, K_2) \le d(K_1, K_2)$ for $x \in K_1$. -/
theorem infDist_le_directedHausdorffDist {K₁ K₂ : NonemptyCompacts X} {x : X} (hx : x ∈ K₁) :
    Metric.infDist x (K₂ : Set X) ≤ directedHausdorffDist K₁ K₂ :=
  le_csSup (K₁.isCompact.image (Metric.continuous_infDist_pt (K₂ : Set X))).bddAbove ⟨x, hx, rfl⟩

/-- Upper-bound characterization $d(K_1, K_2) \le c \iff \forall x \in K_1,\; d(x, K_2) \le c$ on
`NonemptyCompacts X`. -/
theorem directedHausdorffDist_le_iff {K₁ K₂ : NonemptyCompacts X} {c : ℝ} :
    directedHausdorffDist K₁ K₂ ≤ c ↔ ∀ x ∈ K₁, Metric.infDist x (K₂ : Set X) ≤ c := by
  rw [directedHausdorffDist_def,
    csSup_le_iff (K₁.isCompact.image (Metric.continuous_infDist_pt (K₂ : Set X))).bddAbove
      (K₁.nonempty.image _)]
  simp only [mem_image, SetLike.mem_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- The Hausdorff–Pompeiu metric on `NonemptyCompacts X` equals the maximum of the two directed
distances: $h(K_1, K_2) = \max\{d(K_1, K_2), d(K_2, K_1)\}$. -/
theorem dist_eq_max_directedHausdorffDist (K₁ K₂ : NonemptyCompacts X) :
    dist K₁ K₂ = max (directedHausdorffDist K₁ K₂) (directedHausdorffDist K₂ K₁) := by
  rw [NonemptyCompacts.dist_eq]
  have hfin : Metric.hausdorffEDist (K₁ : Set X) (K₂ : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      K₁.nonempty K₂.nonempty K₁.isCompact.isBounded K₂.isCompact.isBounded
  have hfin' : Metric.hausdorffEDist (K₂ : Set X) (K₁ : Set X) ≠ ⊤ := by
    rwa [Metric.hausdorffEDist_comm]
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_infDist (le_max_of_le_left directedHausdorffDist_nonneg) ?_ ?_
    · exact fun x hx ↦ (infDist_le_directedHausdorffDist hx).trans (le_max_left _ _)
    · exact fun x hx ↦ (infDist_le_directedHausdorffDist hx).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact directedHausdorffDist_le_iff.mpr fun x hx ↦
        Metric.infDist_le_hausdorffDist_of_mem hx hfin
    · rw [Metric.hausdorffDist_comm]
      exact directedHausdorffDist_le_iff.mpr fun x hx ↦
        Metric.infDist_le_hausdorffDist_of_mem hx hfin'

end DirectedHausdorff

/-! ### Minimal Lipschitz Constant and Metric Contractions -/

section LipConstAndContractions

open scoped NNReal

/-- Minimal Lipschitz constant $\mathrm{lip}(g) = \inf\{c \ge 0 \mid \mathrm{LipschitzWith}\;c\;g\}$
of a map between pseudometric spaces. -/
@[expose]
noncomputable def lipConst {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (g : Y → Z) : ℝ≥0 :=
  sInf {c : ℝ≥0 | LipschitzWith c g}

/-- Unfolding identity for `Papers.arxiv_1905_09725.lipConst`. -/
lemma lipConst_def {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z] (g : Y → Z) :
    lipConst g = sInf {c : ℝ≥0 | LipschitzWith c g} :=
  rfl

/-- Any Lipschitz constant $c$ of $g$ is an upper bound on `Papers.arxiv_1905_09725.lipConst g`. -/
lemma lipConst_le_of_lipschitzWith {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {c : ℝ≥0} {g : Y → Z} (hc : LipschitzWith c g) :
    lipConst g ≤ c :=
  csInf_le (OrderBot.bddBelow _) hc

/-- Every Lipschitz map between metric spaces attains its infimal Lipschitz constant
`Papers.arxiv_1905_09725.lipConst g`. -/
theorem lipschitzWith_lipConst_of_exists {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {g : Y → Z}
    (hg : ∃ c, LipschitzWith c g) :
    LipschitzWith (lipConst g) g := by
  obtain ⟨c₀, hc₀⟩ := hg
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | hpos
  · have hg0 : dist (g x) (g y) ≤ 0 := by simpa [← h0] using hc₀.dist_le_mul x y
    rw [← h0, mul_zero]
    exact hg0
  · rw [← div_le_iff₀ hpos]
    let q : ℝ≥0 := ⟨dist (g x) (g y) / dist x y, div_nonneg dist_nonneg hpos.le⟩
    have hq : q ≤ lipConst g :=
      le_csInf ⟨c₀, hc₀⟩ fun c hc ↦
        NNReal.coe_le_coe.mp ((div_le_iff₀ hpos).mpr (hc.dist_le_mul x y))
    exact_mod_cast hq

/-- A map $g : Y \to Z$ between pseudo-extended-metric spaces is a *metric contraction* if it is
$c$-Lipschitz for some contraction factor $c < 1$. -/
@[expose]
def IsMetricContraction {Y Z : Type*} [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
    (g : Y → Z) : Prop :=
  ∃ c : ℝ≥0, c < 1 ∧ LipschitzWith c g

/-- Unfolding identity for `Papers.arxiv_1905_09725.IsMetricContraction`. -/
lemma isMetricContraction_def {Y Z : Type*} [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
    (g : Y → Z) :
    IsMetricContraction g = ∃ c : ℝ≥0, c < 1 ∧ LipschitzWith c g :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_1905_09725.IsMetricContraction`. -/
@[grind =]
lemma isMetricContraction_iff {Y Z : Type*} [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
    {g : Y → Z} :
    IsMetricContraction g ↔ ∃ c : ℝ≥0, c < 1 ∧ LipschitzWith c g :=
  Iff.rfl

/-- Maximum optimal Lipschitz constant $C = \max_{i \in \mathrm{Fin}\,L} \mathrm{lip}(f_i)$ of the
constitutive maps of an $L$-branch GIFS of order $p$ ($L \ge 1$). -/
@[expose]
noncomputable def gifsLipConst {X : Type*} [MetricSpace X] {L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → X) → X) : ℝ≥0 :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ lipConst (f i))

/-- Unfolding identity for `Papers.arxiv_1905_09725.gifsLipConst`. -/
lemma gifsLipConst_def {X : Type*} [MetricSpace X] {L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → X) → X) :
    gifsLipConst f = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ lipConst (f i)) :=
  rfl

/-- For a nonempty finite family $(f_i)_{i \in \mathrm{Fin}\,L}$ ($L \ge 1$) of $p$-ary maps on a
metric space $X$, each $f_i$ is a metric contraction if and only if $f$ is a hyperbolic GIFS. -/
theorem forall_isMetricContraction_iff_isHyperbolicGIFS {X : Type*} [MetricSpace X] {L p : ℕ}
    [NeZero L] {f : Fin L → (Fin p → X) → X} :
    (∀ i, IsMetricContraction (f i)) ↔ IsHyperbolicGIFS f := by
  refine ⟨fun h ↦ ?_,
    fun ⟨C, hC⟩ i ↦ isMetricContraction_iff.mpr ⟨C, hC.lt_one, hC.lipschitzWith i⟩⟩
  choose c hc_lt hc_lip using fun i ↦ isMetricContraction_iff.mp (h i)
  exact ⟨Finset.univ.sup' Finset.univ_nonempty c, isHyperbolicGIFSWith_iff.mpr
    ⟨(Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hc_lt i,
      fun i ↦ (hc_lip i).weaken (Finset.le_sup' c (Finset.mem_univ i))⟩⟩

/-- Any uniform contraction factor $C$ of a hyperbolic GIFS $f$ bounds
`Papers.arxiv_1905_09725.gifsLipConst f`
from above. -/
lemma gifsLipConst_le {X : Type*} [MetricSpace X] {L p : ℕ} [NeZero L] {C : ℝ≥0}
    {f : Fin L → (Fin p → X) → X} (hC : IsHyperbolicGIFSWith C f) :
    gifsLipConst f ≤ C := by
  rw [gifsLipConst_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    lipConst_le_of_lipschitzWith (hC.lipschitzWith i)

/-- For any hyperbolic GIFS $f$ with $L \ge 1$ branches, `Papers.arxiv_1905_09725.gifsLipConst f <
1`. -/
lemma gifsLipConst_lt_one {X : Type*} [MetricSpace X] {L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f) :
    gifsLipConst f < 1 := by
  obtain ⟨C, hC⟩ := isHyperbolicGIFS_iff.mp hf
  exact (gifsLipConst_le hC).trans_lt hC.lt_one

/-- Every hyperbolic GIFS $f$ with $L \ge 1$ branches is hyperbolic with its optimal uniform
Lipschitz constant `Papers.arxiv_1905_09725.gifsLipConst f`. -/
theorem isHyperbolicGIFSWith_gifsLipConst {X : Type*} [MetricSpace X] {L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f) :
    IsHyperbolicGIFSWith (gifsLipConst f) f := by
  obtain ⟨C, hC⟩ := isHyperbolicGIFS_iff.mp hf
  refine isHyperbolicGIFSWith_iff.mpr ⟨gifsLipConst_lt_one hf, fun i ↦ ?_⟩
  have hlip : LipschitzWith (lipConst (f i)) (f i) :=
    lipschitzWith_lipConst_of_exists ⟨C, hC.lipschitzWith i⟩
  exact hlip.weaken (Finset.le_sup' (fun j ↦ lipConst (f j)) (Finset.mem_univ i))

end LipConstAndContractions

/-! ### Fractal Operator, Diagonal Operator, and GIFS Attractor -/

section FractalOperatorsAndAttractor

open Filter Set TopologicalSpace
open TopologicalSpace.NonemptyCompacts
open scoped NNReal Topology

section Metric

variable {X : Type*} [MetricSpace X] {L p : ℕ} [NeZero L]

/-- The fractal operator $F_{\mathcal{F}} : \mathcal{K}(X)^p \to \mathcal{K}(X)$ associated with a
hyperbolic GIFS $f : \mathrm{Fin}\,L \to (\mathrm{Fin}\,p \to X) \to X$, sending
$(K_1, \dots, K_p)$ to $\bigcup_{i=1}^L f_i(K_1 \times \dots \times K_p)$. -/
@[expose]
def fractalOp {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f) :
    (Fin p → NonemptyCompacts X) → NonemptyCompacts X :=
  multiStepHutchinsonOp f hf.continuous

/-- Unfolding identity for `Papers.arxiv_1905_09725.fractalOp`. -/
lemma fractalOp_def {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f) :
    fractalOp hf = multiStepHutchinsonOp f hf.continuous :=
  rfl

/-- Underlying set union formula for `Papers.arxiv_1905_09725.fractalOp`. -/
@[simp, norm_cast, grind =]
lemma coe_fractalOp {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f)
    (K : Fin p → NonemptyCompacts X) :
    (fractalOp hf K : Set X) = ⋃ i : Fin L, f i '' Set.pi Set.univ (fun r ↦ (K r : Set X)) :=
  coe_multiStepHutchinsonOp f hf.continuous K

/-- Membership characterization for `Papers.arxiv_1905_09725.fractalOp`. -/
@[grind =]
lemma mem_fractalOp_iff {f : Fin L → (Fin p → X) → X} {hf : IsHyperbolicGIFS f}
    {K : Fin p → NonemptyCompacts X} {z : X} :
    z ∈ fractalOp hf K ↔ ∃ (i : Fin L) (x : Fin p → X), (∀ r, x r ∈ K r) ∧ f i x = z :=
  TopologicalSpace.NonemptyCompacts.mem_multiStepHutchinsonOp_iff

/-- Diagonal fractal operator $\mathcal{G}_{\mathcal{F}} : \mathcal{K}(X) \to \mathcal{K}(X)$
given by $\mathcal{G}_{\mathcal{F}}(K) = F_{\mathcal{F}}(K, \dots, K) =
\bigcup_{i=1}^L f_i(K \times \dots \times K)$. -/
@[expose]
def diagFractalOp {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f)
    (K : NonemptyCompacts X) : NonemptyCompacts X :=
  fractalOp hf (fun _ ↦ K)

/-- Unfolding identity for `Papers.arxiv_1905_09725.diagFractalOp`. -/
lemma diagFractalOp_def {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f)
    (K : NonemptyCompacts X) :
    diagFractalOp hf K = fractalOp hf (fun _ ↦ K) :=
  rfl

/-- `Papers.arxiv_1905_09725.diagFractalOp` agrees with `presicDiag` of
`Papers.arxiv_1905_09725.fractalOp`. -/
lemma diagFractalOp_eq_presicDiag {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f) :
    diagFractalOp hf = presicDiag (fractalOp hf) :=
  funext fun K ↦ (presicDiag_apply (fractalOp hf) K).symm

/-- Underlying set union formula for `Papers.arxiv_1905_09725.diagFractalOp`. -/
@[simp, norm_cast, grind =]
lemma coe_diagFractalOp {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f)
    (K : NonemptyCompacts X) :
    (diagFractalOp hf K : Set X) =
      ⋃ i : Fin L, f i '' Set.pi Set.univ (fun _ : Fin p ↦ (K : Set X)) :=
  coe_fractalOp hf (fun _ ↦ K)

/-- Membership characterization for `Papers.arxiv_1905_09725.diagFractalOp`. -/
@[grind =]
lemma mem_diagFractalOp_iff {f : Fin L → (Fin p → X) → X} {hf : IsHyperbolicGIFS f}
    {K : NonemptyCompacts X} {z : X} :
    z ∈ diagFractalOp hf K ↔ ∃ (i : Fin L) (x : Fin p → X), (∀ r, x r ∈ K) ∧ f i x = z :=
  mem_fractalOp_iff

/-- If a GIFS $f$ is hyperbolic with factor $C$, then its diagonal operator
`Papers.arxiv_1905_09725.diagFractalOp` is $C$-Lipschitz with respect to the Hausdorff–Pompeiu
metric. -/
theorem lipschitzWith_diagFractalOp {C : ℝ≥0} {f : Fin L → (Fin p → X) → X}
    (hC : IsHyperbolicGIFSWith C f) :
    LipschitzWith C (diagFractalOp hC.isHyperbolicGIFS) := by
  have hOp := hC.isUniformMultiPhiContraction.isMultiStepPhiContraction_multiStepHutchinsonOp
  exact LipschitzWith.of_dist_le_mul fun K₁ K₂ ↦
    hOp.dist_le_of_forall_dist_le dist_nonneg (fun _ ↦ le_rfl)

/-- If a GIFS $f$ is hyperbolic with factor $C < 1$, then its diagonal operator
`Papers.arxiv_1905_09725.diagFractalOp` is a Banach contraction with factor $C$ on `NonemptyCompacts
X`. -/
theorem contractingWith_diagFractalOp {C : ℝ≥0} {f : Fin L → (Fin p → X) → X}
    (hC : IsHyperbolicGIFSWith C f) :
    ContractingWith C (diagFractalOp hC.isHyperbolicGIFS) :=
  ⟨hC.lt_one, lipschitzWith_diagFractalOp hC⟩

/-- For any hyperbolic GIFS $f$ ($L \ge 1$), `Papers.arxiv_1905_09725.diagFractalOp hf` is a Banach
contraction
on `NonemptyCompacts X` with contraction constant `Papers.arxiv_1905_09725.gifsLipConst f < 1`. -/
theorem contractingWith_gifsLipConst_diagFractalOp {f : Fin L → (Fin p → X) → X}
    (hf : IsHyperbolicGIFS f) :
    ContractingWith (gifsLipConst f) (diagFractalOp hf) :=
  contractingWith_diagFractalOp (isHyperbolicGIFSWith_gifsLipConst hf)

end Metric

section CompleteMetric

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {L p : ℕ} [NeZero L]

/-- The unique nonempty compact attractor (fractal) $A_{\mathcal{F}} \in \mathcal{K}(X)$ generated
by a hyperbolic GIFS $f$ on a nonempty complete metric space $X$. -/
@[expose]
noncomputable def gifsAttractor {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f) :
    NonemptyCompacts X :=
  multiStepAttractor hf.isGenMatkowskiContraction

/-- Unfolding identity for `Papers.arxiv_1905_09725.gifsAttractor`. -/
lemma gifsAttractor_def {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f) :
    gifsAttractor hf = multiStepAttractor hf.isGenMatkowskiContraction :=
  rfl

/-- Fixed-point self-similarity equation $F_{\mathcal{F}}(A_{\mathcal{F}}, \dots, A_{\mathcal{F}}) =
A_{\mathcal{F}}$ for `Papers.arxiv_1905_09725.gifsAttractor`. -/
@[simp, grind =]
theorem fractalOp_const_gifsAttractor {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f) :
    fractalOp hf (fun _ ↦ gifsAttractor hf) = gifsAttractor hf :=
  multiStepHutchinsonOp_const_multiStepAttractor hf.isGenMatkowskiContraction

/-- Diagonal self-similarity equation $\mathcal{G}_{\mathcal{F}}(A_{\mathcal{F}}) = A_{\mathcal{F}}$
for `Papers.arxiv_1905_09725.gifsAttractor`. -/
@[simp, grind =]
theorem diagFractalOp_gifsAttractor {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f) :
    diagFractalOp hf (gifsAttractor hf) = gifsAttractor hf :=
  fractalOp_const_gifsAttractor hf

/-- Any nonempty compact set $A$ satisfying $F_{\mathcal{F}}(A, \dots, A) = A$ coincides with
`Papers.arxiv_1905_09725.gifsAttractor hf`. -/
theorem eq_gifsAttractor_of_fractalOp_const_eq {f : Fin L → (Fin p → X) → X}
    (hf : IsHyperbolicGIFS f) {A : NonemptyCompacts X} (hA : fractalOp hf (fun _ ↦ A) = A) :
    A = gifsAttractor hf :=
  eq_multiStepAttractor_of_isPresicFixedPoint hf.isGenMatkowskiContraction
    (isPresicFixedPoint_iff.mpr hA)

/-- Any nonempty compact set $A$ fixed by `Papers.arxiv_1905_09725.diagFractalOp hf` coincides with
`Papers.arxiv_1905_09725.gifsAttractor hf`. -/
theorem eq_gifsAttractor_of_diagFractalOp_eq {f : Fin L → (Fin p → X) → X}
    (hf : IsHyperbolicGIFS f) {A : NonemptyCompacts X} (hA : diagFractalOp hf A = A) :
    A = gifsAttractor hf :=
  eq_gifsAttractor_of_fractalOp_const_eq hf hA

/-- Existence and uniqueness of a nonempty compact subset $A \in \mathcal{K}(X)$ satisfying
$F_{\mathcal{F}}(A, \dots, A) = A$ for a hyperbolic GIFS on a nonempty complete metric space. -/
theorem existsUnique_fixedPoint_fractalOp {f : Fin L → (Fin p → X) → X}
    (hf : IsHyperbolicGIFS f) :
    ∃! A : NonemptyCompacts X, fractalOp hf (fun _ ↦ A) = A :=
  ⟨gifsAttractor hf, fractalOp_const_gifsAttractor hf,
    fun _ hA ↦ eq_gifsAttractor_of_fractalOp_const_eq hf hA⟩

/-- For $p \ge 1$ and every initial $p$-tuple $K : \mathrm{Fin}\,p \to \mathcal{K}(X)$, the
multi-step sequence $K_{n+p} = F_{\mathcal{F}}(K_n, \dots, K_{n+p-1})$ converges in the
Hausdorff–Pompeiu metric to `Papers.arxiv_1905_09725.gifsAttractor hf`. -/
theorem tendsto_presicSeq_fractalOp [NeZero p] {f : Fin L → (Fin p → X) → X}
    (hf : IsHyperbolicGIFS f) (K : Fin p → NonemptyCompacts X) :
    Tendsto (presicSeq (fractalOp hf) K) atTop (𝓝 (gifsAttractor hf)) :=
  tendsto_presicSeq_multiStepHutchinsonOp hf.isGenMatkowskiContraction K

/-- A priori Hausdorff–Pompeiu error bound for the Picard iterates $A_k =
\mathcal{G}_{\mathcal{F}}^{[k]}(K_0)$ of the diagonal fractal operator:
$h(A_k, A_{\mathcal{F}}) \le \frac{h(K_0, \mathcal{G}_{\mathcal{F}}(K_0))}{1 - C} C^k$. -/
theorem dist_iterate_diagFractalOp_gifsAttractor_le {C : ℝ≥0} {f : Fin L → (Fin p → X) → X}
    (hC : IsHyperbolicGIFSWith C f) (K₀ : NonemptyCompacts X) (k : ℕ) :
    dist ((diagFractalOp hC.isHyperbolicGIFS)^[k] K₀) (gifsAttractor hC.isHyperbolicGIFS) ≤
      dist K₀ (diagFractalOp hC.isHyperbolicGIFS K₀) / (1 - (C : ℝ)) * (C : ℝ) ^ k := by
  have : Nonempty (NonemptyCompacts X) := ⟨K₀⟩
  let hcontr := contractingWith_diagFractalOp hC
  have hfp : gifsAttractor hC.isHyperbolicGIFS =
      ContractingWith.fixedPoint (diagFractalOp hC.isHyperbolicGIFS) hcontr :=
    hcontr.fixedPoint_unique (diagFractalOp_gifsAttractor hC.isHyperbolicGIFS)
  rw [hfp, ← mul_div_right_comm]
  exact hcontr.apriori_dist_iterate_fixedPoint_le K₀ k

end CompleteMetric

end FractalOperatorsAndAttractor

/-! ### Euclidean Cube `[0, D]^M`, Floor Vector, and Grid Quantizers -/

section EuclideanCubeAndGridQuantizers

open Set TopologicalSpace

private lemma dist_le_mul_sqrt_of_coord_dist_le {M : ℕ} {x y : EuclideanSpace ℝ (Fin M)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j : Fin M, dist (x j) (y j) ≤ c) :
    dist x y ≤ c * Real.sqrt M := by
  rw [EuclideanSpace.dist_eq]
  refine (Real.sqrt_le_left (mul_nonneg hc (Real.sqrt_nonneg M))).mpr ?_
  calc ∑ j : Fin M, dist (x j) (y j) ^ 2
      ≤ ∑ _ : Fin M, c ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ sq_le_sq₀ dist_nonneg hc |>.mpr (h j)
    _ = (M : ℝ) * c ^ 2 := by simp
    _ = c ^ 2 * (Real.sqrt M) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg M), mul_comm]
    _ = (c * Real.sqrt M) ^ 2 := (mul_pow c (Real.sqrt M) 2).symm

/-- Coordinatewise floor vector $[(x_1, \dots, x_M)] = (\lfloor x_1 \rfloor, \dots,
\lfloor x_M \rfloor)$ in `EuclideanSpace ℝ (Fin M)`. -/
@[expose]
noncomputable def euclideanFloor {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun j ↦ (⌊x j⌋ : ℝ))

/-- Unfolding identity for `Papers.arxiv_1905_09725.euclideanFloor`. -/
lemma euclideanFloor_def {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    euclideanFloor x = WithLp.toLp 2 (fun j ↦ (⌊x j⌋ : ℝ)) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1905_09725.euclideanFloor`. -/
@[simp, grind =]
lemma euclideanFloor_apply {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    euclideanFloor x j = (⌊x j⌋ : ℝ) :=
  rfl

/-- Closed axis-aligned Euclidean cube $[0, D]^M \subseteq \mathbb{R}^M$ equipped with the
Euclidean $L^2$ metric on `EuclideanSpace ℝ (Fin M)`. -/
@[expose]
def euclideanCube (D : ℝ) (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) :=
  {x | ∀ j : Fin M, x j ∈ Set.Icc 0 D}

/-- Unfolding identity for `Papers.arxiv_1905_09725.euclideanCube`. -/
lemma euclideanCube_def (D : ℝ) (M : ℕ) :
    euclideanCube D M = {x | ∀ j : Fin M, x j ∈ Set.Icc 0 D} :=
  rfl

/-- Membership characterization for `Papers.arxiv_1905_09725.euclideanCube`. -/
@[grind =]
lemma mem_euclideanCube_iff {D : ℝ} {M : ℕ} {x : EuclideanSpace ℝ (Fin M)} :
    x ∈ euclideanCube D M ↔ ∀ j : Fin M, x j ∈ Set.Icc 0 D :=
  Iff.rfl

/-- Subtype metric space $[0, D]^M$ induced by `Papers.arxiv_1905_09725.euclideanCube D M` inside
`EuclideanSpace ℝ (Fin M)`. -/
abbrev EuclideanCube (D : ℝ) (M : ℕ) : Type := ↥(euclideanCube D M)

/-- For $D \ge 0$, the Euclidean cube $[0, D]^M$ is compact in `EuclideanSpace ℝ (Fin M)`. -/
theorem isCompact_euclideanCube {D : ℝ} (hD : 0 ≤ D) (M : ℕ) :
    IsCompact (euclideanCube D M) := by
  have hclosed : IsClosed (euclideanCube D M) := by
    have heq : euclideanCube D M = ⋂ j : Fin M, (fun x : EuclideanSpace ℝ (Fin M) ↦ x j) ⁻¹'
        Set.Icc 0 D := by ext x; simp [mem_euclideanCube_iff]
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin M)) (D * Real.sqrt M)).of_isClosed_subset
    hclosed fun x hx ↦ Metric.mem_closedBall.mpr ?_
  refine dist_le_mul_sqrt_of_coord_dist_le hD fun j ↦ ?_
  have hxj := mem_euclideanCube_iff.mp hx j
  rw [PiLp.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg hxj.1]
  exact hxj.2

/-- For $D \ge 0$, the Euclidean cube $[0, D]^M$ is nonempty (containing the origin). -/
theorem euclideanCube_nonempty {D : ℝ} (hD : 0 ≤ D) (M : ℕ) :
    (euclideanCube D M).Nonempty :=
  ⟨0, fun j ↦ by simp [hD]⟩

/-- For $D \ge 0$, the Euclidean diameter of $[0, D]^M$ is $\mathrm{diam}([0, D]^M) = D\sqrt{M}$. -/
theorem diam_euclideanCube {D : ℝ} (hD : 0 ≤ D) (M : ℕ) :
    Metric.diam (euclideanCube D M) = D * Real.sqrt M := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (mul_nonneg hD (Real.sqrt_nonneg M))
      fun x hx y hy ↦ dist_le_mul_sqrt_of_coord_dist_le hD fun j ↦ ?_
    have hxj := mem_euclideanCube_iff.mp hx j
    have hyj := mem_euclideanCube_iff.mp hy j
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hxj.1, hyj.2], by linarith [hxj.2, hyj.1]⟩
  · let z₀ : EuclideanSpace ℝ (Fin M) := 0
    let z₁ : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun _ : Fin M ↦ D)
    have hz₀ : z₀ ∈ euclideanCube D M := fun _ ↦ ⟨le_rfl, hD⟩
    have hz₁ : z₁ ∈ euclideanCube D M := fun _ ↦ ⟨hD, le_rfl⟩
    have hdist : dist z₀ z₁ = D * Real.sqrt M := by
      rw [EuclideanSpace.dist_eq]
      have hsum : (∑ j : Fin M, dist (z₀ j) (z₁ j) ^ 2) = D ^ 2 * (M : ℝ) := by
        simp [z₀, z₁, Real.dist_eq, mul_comm]
      rw [hsum, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (isCompact_euclideanCube hD M).isBounded hz₀ hz₁

/-- Any two points $x, y$ in `Papers.arxiv_1905_09725.EuclideanCube D M` ($D \ge 0$) satisfy
$d(x, y) \le D\sqrt{M}$. -/
theorem dist_le_diam_euclideanCube {D : ℝ} (hD : 0 ≤ D) {M : ℕ} (x y : EuclideanCube D M) :
    dist x y ≤ D * Real.sqrt M := by
  rw [Subtype.dist_eq, ← diam_euclideanCube hD M]
  exact Metric.dist_le_diam_of_mem (isCompact_euclideanCube hD M).isBounded x.2 y.2

/-- Any two nonempty compact subsets $K_1, K_2$ of `Papers.arxiv_1905_09725.EuclideanCube D M` ($D
\ge 0$) satisfy
$h(K_1, K_2) \le D\sqrt{M}$. -/
theorem dist_nonemptyCompacts_euclideanCube_le {D : ℝ} (hD : 0 ≤ D) {M : ℕ}
    (K₁ K₂ : NonemptyCompacts (EuclideanCube D M)) :
    dist K₁ K₂ ≤ D * Real.sqrt M := by
  rw [NonemptyCompacts.dist_eq]
  obtain ⟨x₀, hx₀⟩ := K₁.nonempty
  obtain ⟨y₀, hy₀⟩ := K₂.nonempty
  exact Metric.hausdorffDist_le_of_mem_dist (mul_nonneg hD (Real.sqrt_nonneg M))
    (fun x _ ↦ ⟨y₀, hy₀, dist_le_diam_euclideanCube hD x y₀⟩)
    (fun y _ ↦ ⟨x₀, hx₀, dist_le_diam_euclideanCube hD y x₀⟩)

/-- Nonemptiness instance for `Papers.arxiv_1905_09725.EuclideanCube D M` when $0 \le D$. -/
@[expose]
instance instNonemptyEuclideanCube {D : ℝ} [Fact (0 ≤ D)] {M : ℕ} :
    Nonempty (EuclideanCube D M) :=
  (euclideanCube_nonempty Fact.out M).to_subtype

/-- Compact-space instance for `Papers.arxiv_1905_09725.EuclideanCube D M` when $0 \le D$. -/
@[expose]
instance instCompactSpaceEuclideanCube {D : ℝ} [Fact (0 ≤ D)] {M : ℕ} :
    CompactSpace (EuclideanCube D M) :=
  isCompact_iff_compactSpace.mp (isCompact_euclideanCube Fact.out M)

/-- Single-step Euclidean grid discretization error bound $\varepsilon = \frac{D\sqrt{M}}{n}$ on
$[0, D]^M$ with subdivision count $n$. -/
@[expose]
noncomputable def gridStepError (D : ℝ) (M n : ℕ) : ℝ :=
  D * Real.sqrt M / (n : ℝ)

/-- Unfolding identity for `Papers.arxiv_1905_09725.gridStepError`. -/
lemma gridStepError_def (D : ℝ) (M n : ℕ) :
    gridStepError D M n = D * Real.sqrt M / (n : ℝ) :=
  rfl

/-- Nonnegativity of `Papers.arxiv_1905_09725.gridStepError` for $D \ge 0$. -/
lemma gridStepError_nonneg {D : ℝ} (hD : 0 ≤ D) (M n : ℕ) :
    0 ≤ gridStepError D M n :=
  div_nonneg (mul_nonneg hD (Real.sqrt_nonneg M)) (Nat.cast_nonneg n)

/-- Strict positivity of `Papers.arxiv_1905_09725.gridStepError` when $D > 0$, $M > 0$, and $n > 0$.
-/
lemma gridStepError_pos {D : ℝ} (hD : 0 < D) {M : ℕ} (hM : 0 < M) {n : ℕ} (hn : 0 < n) :
    0 < gridStepError D M n :=
  div_pos (mul_pos hD (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hM))) (Nat.cast_pos.mpr hn)

/-- Ambient floor-based grid quantization operator $x \mapsto \frac{D}{n}\bigl[\frac{n}{D} x\bigr]$
on `EuclideanSpace ℝ (Fin M)`. -/
@[expose]
noncomputable def gridQuantizeVec (D : ℝ) (n : ℕ) {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  (D / (n : ℝ)) • euclideanFloor (((n : ℝ) / D) • x)

/-- Unfolding identity for `Papers.arxiv_1905_09725.gridQuantizeVec`. -/
lemma gridQuantizeVec_def (D : ℝ) (n : ℕ) {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    gridQuantizeVec D n x = (D / (n : ℝ)) • euclideanFloor (((n : ℝ) / D) • x) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1905_09725.gridQuantizeVec`. -/
@[simp, grind =]
lemma gridQuantizeVec_apply (D : ℝ) (n : ℕ) {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    gridQuantizeVec D n x j = (D / (n : ℝ)) * (⌊(n : ℝ) / D * x j⌋ : ℝ) :=
  rfl

/-- For $D > 0$ and $n > 0$, `Papers.arxiv_1905_09725.gridQuantizeVec D n` maps the cube $[0, D]^M$
into itself. -/
theorem mapsTo_gridQuantizeVec {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) (M : ℕ) :
    Set.MapsTo (gridQuantizeVec D n) (euclideanCube D M) (euclideanCube D M) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDn_nonneg : 0 ≤ D / (n : ℝ) := div_nonneg hD.le hn_pos.le
  intro x hx j
  have hxj := mem_euclideanCube_iff.mp hx j
  rw [gridQuantizeVec_apply]
  refine ⟨?_, ?_⟩
  · have hu_nonneg : 0 ≤ (n : ℝ) / D * x j := mul_nonneg (div_nonneg hn_pos.le hD.le) hxj.1
    have hfl_nonneg : (0 : ℝ) ≤ (⌊(n : ℝ) / D * x j⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr hu_nonneg
    exact mul_nonneg hDn_nonneg hfl_nonneg
  · have hu_le : (n : ℝ) / D * x j ≤ (n : ℝ) := by
      calc (n : ℝ) / D * x j
          ≤ (n : ℝ) / D * D := mul_le_mul_of_nonneg_left hxj.2 (div_nonneg hn_pos.le hD.le)
        _ = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hD.ne'
    calc (D / (n : ℝ)) * (⌊(n : ℝ) / D * x j⌋ : ℝ)
        ≤ (D / (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left ((Int.floor_le _).trans hu_le) hDn_nonneg
      _ = D := div_mul_cancel₀ D hn_pos.ne'

/-- Restricted floor-based grid quantization operator on `Papers.arxiv_1905_09725.EuclideanCube D M`
for $D > 0$
and $n > 0$. -/
@[expose]
noncomputable def gridQuantize {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanCube D M) : EuclideanCube D M :=
  ⟨gridQuantizeVec D n x.1, mapsTo_gridQuantizeVec hD hn M x.2⟩

/-- Unfolding identity for `Papers.arxiv_1905_09725.gridQuantize`. -/
lemma gridQuantize_def {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanCube D M) :
    gridQuantize hD hn x = ⟨gridQuantizeVec D n x.1, mapsTo_gridQuantizeVec hD hn M x.2⟩ :=
  rfl

/-- Coercion of `Papers.arxiv_1905_09725.gridQuantize` to `EuclideanSpace ℝ (Fin M)`. -/
@[simp, norm_cast, grind =]
lemma coe_gridQuantize {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanCube D M) :
    (gridQuantize hD hn x : EuclideanSpace ℝ (Fin M)) = gridQuantizeVec D n x.1 :=
  rfl

private lemma dist_gridQuantizeVec_coord_lt {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    dist (gridQuantizeVec D n x j) (x j) < D / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDn_pos : 0 < D / (n : ℝ) := div_pos hD hn_pos
  let u : ℝ := (n : ℝ) / D * x j
  have hxj : x j = (D / (n : ℝ)) * u := by
    dsimp only [u]
    field_simp [hD.ne', hn_pos.ne']
  have habs : |(⌊u⌋ : ℝ) - u| < 1 :=
    abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one u], by linarith [Int.floor_le u]⟩
  have hdiff : gridQuantizeVec D n x j - x j = (D / (n : ℝ)) * ((⌊u⌋ : ℝ) - u) := by
    rw [gridQuantizeVec_apply, show (n : ℝ) / D * x j = u from rfl, hxj, mul_sub]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hDn_pos]
  simpa only [mul_one] using mul_lt_mul_of_pos_left habs hDn_pos

/-- For $D > 0$ and $n > 0$, the Euclidean distance between `Papers.arxiv_1905_09725.gridQuantizeVec
D n x` and
$x \in \mathbb{R}^M$ is at most $\frac{D\sqrt{M}}{n}$. -/
theorem dist_gridQuantizeVec_le {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanSpace ℝ (Fin M)) :
    dist (gridQuantizeVec D n x) x ≤ gridStepError D M n := by
  have hDn : 0 ≤ D / (n : ℝ) := div_nonneg hD.le (Nat.cast_nonneg n)
  calc dist (gridQuantizeVec D n x) x
      ≤ (D / (n : ℝ)) * Real.sqrt M :=
        dist_le_mul_sqrt_of_coord_dist_le hDn fun j ↦ (dist_gridQuantizeVec_coord_lt hD hn x j).le
    _ = gridStepError D M n := by rw [gridStepError_def, div_mul_eq_mul_div]

/-- For $D > 0$, $n > 0$, and $M > 0$, the Euclidean distance between
`Papers.arxiv_1905_09725.gridQuantizeVec D n x` and $x \in \mathbb{R}^M$ is strictly less than
$\frac{D\sqrt{M}}{n}$. -/
theorem dist_gridQuantizeVec_lt {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ} (hM : 0 < M)
    (x : EuclideanSpace ℝ (Fin M)) :
    dist (gridQuantizeVec D n x) x < gridStepError D M n := by
  have : NeZero M := ⟨hM.ne'⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDn_pos : 0 < D / (n : ℝ) := div_pos hD hn_pos
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (gridStepError_nonneg hD.le M n)]
  refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  calc ∑ j : Fin M, dist (gridQuantizeVec D n x j) (x j) ^ 2
      < ∑ _ : Fin M, (D / (n : ℝ)) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
          sq_lt_sq₀ dist_nonneg hDn_pos.le |>.mpr (dist_gridQuantizeVec_coord_lt hD hn x j)
    _ = (M : ℝ) * (D / (n : ℝ)) ^ 2 := by simp
    _ = (D / (n : ℝ)) ^ 2 * (Real.sqrt M) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg M), mul_comm]
    _ = (gridStepError D M n) ^ 2 := by rw [gridStepError_def, ← mul_pow, div_mul_eq_mul_div]

/-- On `Papers.arxiv_1905_09725.EuclideanCube D M` ($D > 0$, $n > 0$),
`Papers.arxiv_1905_09725.gridQuantize` approximates every
point within Euclidean distance $\frac{D\sqrt{M}}{n}$. -/
theorem dist_gridQuantize_le {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanCube D M) :
    dist (gridQuantize hD hn x) x ≤ gridStepError D M n :=
  dist_gridQuantizeVec_le hD hn x.1

/-- On `Papers.arxiv_1905_09725.EuclideanCube D M` ($D > 0$, $n > 0$, $M > 0$),
`Papers.arxiv_1905_09725.gridQuantize`
approximates every point within Euclidean distance strictly less than $\frac{D\sqrt{M}}{n}$. -/
theorem dist_gridQuantize_lt {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ} (hM : 0 < M)
    (x : EuclideanCube D M) :
    dist (gridQuantize hD hn x) x < gridStepError D M n :=
  dist_gridQuantizeVec_lt hD hn hM x.1

/-- Nearest-integer rounding inequality $|u - \lfloor u + \frac{1}{2} \rfloor| \le \frac{1}{2}$ for
every $u \in \mathbb{R}$. -/
theorem abs_sub_floor_add_half_le (u : ℝ) :
    |u - (⌊u + 1 / 2⌋ : ℝ)| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [Int.floor_le (u + 1 / 2)],
    by linarith [Int.lt_floor_add_one (u + 1 / 2)]⟩

/-- Improved nearest-integer ambient grid quantization operator
$x \mapsto \frac{D}{n}\bigl[\frac{n}{D} x + \frac{1}{2}\bigr]$ on `EuclideanSpace ℝ (Fin M)`. -/
@[expose]
noncomputable def improvedGridQuantizeVec (D : ℝ) (n : ℕ) {M : ℕ}
    (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun j ↦ (D / (n : ℝ)) * (⌊(n : ℝ) / D * x j + 1 / 2⌋ : ℝ))

/-- Unfolding identity for `Papers.arxiv_1905_09725.improvedGridQuantizeVec`. -/
lemma improvedGridQuantizeVec_def (D : ℝ) (n : ℕ) {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    improvedGridQuantizeVec D n x =
      WithLp.toLp 2 (fun j ↦ (D / (n : ℝ)) * (⌊(n : ℝ) / D * x j + 1 / 2⌋ : ℝ)) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_1905_09725.improvedGridQuantizeVec`. -/
@[simp, grind =]
lemma improvedGridQuantizeVec_apply (D : ℝ) (n : ℕ) {M : ℕ} (x : EuclideanSpace ℝ (Fin M))
    (j : Fin M) :
    improvedGridQuantizeVec D n x j =
      (D / (n : ℝ)) * (⌊(n : ℝ) / D * x j + 1 / 2⌋ : ℝ) :=
  rfl

/-- For $D > 0$ and $n > 0$, `Papers.arxiv_1905_09725.improvedGridQuantizeVec D n` maps the cube
$[0, D]^M$ into
itself. -/
theorem mapsTo_improvedGridQuantizeVec {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) (M : ℕ) :
    Set.MapsTo (improvedGridQuantizeVec D n) (euclideanCube D M) (euclideanCube D M) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDn_nonneg : 0 ≤ D / (n : ℝ) := div_nonneg hD.le hn_pos.le
  intro x hx j
  have hxj := mem_euclideanCube_iff.mp hx j
  rw [improvedGridQuantizeVec_apply]
  refine ⟨?_, ?_⟩
  · have hu_nonneg : 0 ≤ (n : ℝ) / D * x j + 1 / 2 :=
      add_nonneg (mul_nonneg (div_nonneg hn_pos.le hD.le) hxj.1) (by norm_num)
    have hfl_nonneg : (0 : ℝ) ≤ (⌊(n : ℝ) / D * x j + 1 / 2⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr hu_nonneg
    exact mul_nonneg hDn_nonneg hfl_nonneg
  · have hu_lt : (n : ℝ) / D * x j + 1 / 2 < (((n : ℤ) + 1 : ℤ) : ℝ) := by
      have hu_le : (n : ℝ) / D * x j ≤ (n : ℝ) := by
        calc (n : ℝ) / D * x j
            ≤ (n : ℝ) / D * D := mul_le_mul_of_nonneg_left hxj.2 (div_nonneg hn_pos.le hD.le)
          _ = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hD.ne'
      push_cast
      linarith
    have hfl_lt : ⌊(n : ℝ) / D * x j + 1 / 2⌋ < (n : ℤ) + 1 := Int.floor_lt.mpr hu_lt
    have hfl_le : (⌊(n : ℝ) / D * x j + 1 / 2⌋ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Int.lt_add_one_iff.mp hfl_lt
    calc (D / (n : ℝ)) * (⌊(n : ℝ) / D * x j + 1 / 2⌋ : ℝ)
        ≤ (D / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hfl_le hDn_nonneg
      _ = D := div_mul_cancel₀ D hn_pos.ne'

/-- Restricted nearest-integer grid quantization operator on `Papers.arxiv_1905_09725.EuclideanCube
D M` for
$D > 0$ and $n > 0$. -/
@[expose]
noncomputable def improvedGridQuantize {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanCube D M) : EuclideanCube D M :=
  ⟨improvedGridQuantizeVec D n x.1, mapsTo_improvedGridQuantizeVec hD hn M x.2⟩

/-- Unfolding identity for `Papers.arxiv_1905_09725.improvedGridQuantize`. -/
lemma improvedGridQuantize_def {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanCube D M) :
    improvedGridQuantize hD hn x =
      ⟨improvedGridQuantizeVec D n x.1, mapsTo_improvedGridQuantizeVec hD hn M x.2⟩ :=
  rfl

/-- Coercion of `Papers.arxiv_1905_09725.improvedGridQuantize` to `EuclideanSpace ℝ (Fin M)`. -/
@[simp, norm_cast, grind =]
lemma coe_improvedGridQuantize {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanCube D M) :
    (improvedGridQuantize hD hn x : EuclideanSpace ℝ (Fin M)) =
      improvedGridQuantizeVec D n x.1 :=
  rfl

/-- For $D > 0$ and $n > 0$, `Papers.arxiv_1905_09725.improvedGridQuantizeVec D n x` approximates
any
$x \in \mathbb{R}^M$ within Euclidean distance $\frac{D\sqrt{M}}{2n}$. -/
theorem dist_improvedGridQuantizeVec_le {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanSpace ℝ (Fin M)) :
    dist (improvedGridQuantizeVec D n x) x ≤ gridStepError D M n / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDn_pos : 0 < D / (n : ℝ) := div_pos hD hn_pos
  have hc_nonneg : 0 ≤ D / (n : ℝ) * (1 / 2) := mul_nonneg hDn_pos.le (by norm_num)
  calc dist (improvedGridQuantizeVec D n x) x
      ≤ (D / (n : ℝ) * (1 / 2)) * Real.sqrt M := by
        refine dist_le_mul_sqrt_of_coord_dist_le hc_nonneg fun j ↦ ?_
        let u : ℝ := (n : ℝ) / D * x j
        have hxj : x j = (D / (n : ℝ)) * u := by
          dsimp only [u]
          field_simp [hD.ne', hn_pos.ne']
        have hdiff : improvedGridQuantizeVec D n x j - x j =
            (D / (n : ℝ)) * ((⌊u + 1 / 2⌋ : ℝ) - u) := by
          rw [improvedGridQuantizeVec_apply, show (n : ℝ) / D * x j = u from rfl, hxj, mul_sub]
        rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hDn_pos, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (abs_sub_floor_add_half_le u) hDn_pos.le
    _ = gridStepError D M n / 2 := by
        rw [gridStepError_def]
        ring

/-- On `Papers.arxiv_1905_09725.EuclideanCube D M` ($D > 0$, $n > 0$),
`Papers.arxiv_1905_09725.improvedGridQuantize`
approximates every point within Euclidean distance $\frac{D\sqrt{M}}{2n}$. -/
theorem dist_improvedGridQuantize_le {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n) {M : ℕ}
    (x : EuclideanCube D M) :
    dist (improvedGridQuantize hD hn x) x ≤ gridStepError D M n / 2 :=
  dist_improvedGridQuantizeVec_le hD hn x.1

end EuclideanCubeAndGridQuantizers

end Papers.arxiv_1905_09725
