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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_1905_09725.Complexity
public import Papers.arxiv_1905_09725.Preliminaries
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Deterministic and Grid Algorithms for GIFS Attractors

This module formalizes the deterministic algorithm, the floor-based Euclidean grid algorithm, the
nearest-integer improved grid algorithm, their point-count and Hausdorff–Pompeiu error bounds,
end-to-end convergence under constructive integer-rounded subdivision schedules, and the quadratic
subdivision schedule $n_k = k^2$ from Sections III, IV, V, and VI of Radu Miculescu, Alexandru
Mihail, and Silviu-Aurelian Urziceanu, *A new algorithm that generates the image of the attractor
of a generalized iterated function system* (`arXiv:1905.09725v1`).

## Main declarations

* **Finite-set hyperspace bridge and Euclidean cube attractor**:
  `Papers.arxiv_1905_09725.finiteToCompacts`, `Papers.arxiv_1905_09725.cubeAttractor`,
  `Papers.arxiv_1905_09725.cubeAttractor_eq_gifsAttractor`,
  `Papers.arxiv_1905_09725.fractalOp_const_cubeAttractor`,
  `Papers.arxiv_1905_09725.diagFractalOp_cubeAttractor`.
* **Deterministic GIFS algorithm**:
  `Papers.arxiv_1905_09725.detSetSeq`, `Papers.arxiv_1905_09725.finite_detSetSeq`,
  `Papers.arxiv_1905_09725.nonempty_detSetSeq`,
  `Papers.arxiv_1905_09725.detCompacts`,
  `Papers.arxiv_1905_09725.detCompacts_eq_iterate_diagFractalOp`,
  `Papers.arxiv_1905_09725.ncard_detSetSeq_succ_le`, `Papers.arxiv_1905_09725.ncard_detSetSeq_le`,
  `Papers.arxiv_1905_09725.dist_detCompacts_gifsAttractor_le`,
  `Papers.arxiv_1905_09725.dist_detCompacts_gifsAttractor_le_of_log_lt`,
  `Papers.arxiv_1905_09725.dist_detCompacts_gifsAttractor_lt_of_log_lt`.
* **Floor-based Euclidean grid algorithm and step-evaluation bounds**:
  `Papers.arxiv_1905_09725.gridSetSeq`, `Papers.arxiv_1905_09725.finite_gridSetSeq`,
  `Papers.arxiv_1905_09725.nonempty_gridSetSeq`,
  `Papers.arxiv_1905_09725.gridCompacts`,
  `Papers.arxiv_1905_09725.gridStepBudget_eq_inv_gridStepError_sum`,
  `Papers.arxiv_1905_09725.gridStepBudget_eq_mul_gridCostObjective`,
  `Papers.arxiv_1905_09725.ncard_gridSetSeq_le_succ_pow`,
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_le_succ_pow`,
  `Papers.arxiv_1905_09725.ncard_gridSetSeq_le_pow`,
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_le_pow`.
* **Upper-boundary grid cardinality counterexample on $[0, 1]^2$**:
  `Papers.arxiv_1905_09725.boundaryGridCounterGIFS`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_boundaryGridCounterGIFS`,
  `Papers.arxiv_1905_09725.gifsLipConst_boundaryGridCounterGIFS_pos`,
  `Papers.arxiv_1905_09725.boundaryGridCounterSeed`,
  `Papers.arxiv_1905_09725.ncard_gridSetSeq_boundaryGridCounterGIFS_gt`,
  `Papers.arxiv_1905_09725.stepEvaluations_boundaryGridCounterGIFS_gt`.
* **Grid Hausdorff error propagation and integer-rounded convergence**:
  `Papers.arxiv_1905_09725.dist_gridCompacts_diagFractalOp_le`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_diagFractalOp_lt`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_zero_cubeAttractor_le`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_zero_cubeAttractor_le_diam`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_cubeAttractor_step_le`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_cubeAttractor_le_sum_init`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_cubeAttractor_le`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_cubeAttractor_lt`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_optIntSteps_lt`.
* **Nearest-integer improved grid algorithm and quadratic schedule $n_k = k^2$**:
  `Papers.arxiv_1905_09725.improvedGridSetSeq`, `Papers.arxiv_1905_09725.improvedGridCompacts`,
  `Papers.arxiv_1905_09725.dist_improvedGridCompacts_diagFractalOp_le`,
  `Papers.arxiv_1905_09725.dist_improvedGridCompacts_cubeAttractor_step_le`,
  `Papers.arxiv_1905_09725.dist_improvedGridCompacts_cubeAttractor_le`,
  `Papers.arxiv_1905_09725.quadSubdiv`,
  `Papers.arxiv_1905_09725.quadSubdiv_pos`, `Papers.arxiv_1905_09725.quadSubdiv_eq_sq`,
  `Papers.arxiv_1905_09725.gridConstraintLHS_quadSubdiv_eq`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_lt`.

## Source correspondence

* **Section III** (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 281–353):
  iterates $A_k = \mathcal{G}_{\mathcal{F}}^{[k]}(K_0)$ (`Papers.arxiv_1905_09725.detSetSeq`,
  `Papers.arxiv_1905_09725.detCompacts`,
  `Papers.arxiv_1905_09725.detCompacts_eq_iterate_diagFractalOp`) and quantized iterates
  $\tilde{A}_k$ (`Papers.arxiv_1905_09725.gridSetSeq`, `Papers.arxiv_1905_09725.gridCompacts`).
* **Section IV.A** (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 370–389):
  stepwise bound $x_{k+1} \le L x_k^p$ (`Papers.arxiv_1905_09725.ncard_detSetSeq_succ_le`), eq. (1)
  (`Papers.arxiv_1905_09725.ncard_detSetSeq_le`), and geometric Hausdorff accuracy bounds
  (`Papers.arxiv_1905_09725.dist_detCompacts_gifsAttractor_le`,
  `Papers.arxiv_1905_09725.dist_detCompacts_gifsAttractor_le_of_log_lt`,
  `Papers.arxiv_1905_09725.dist_detCompacts_gifsAttractor_lt_of_log_lt`).
* **Section IV.B** (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 408–456, 595–601):
  Remark 4.1 (`Papers.arxiv_1905_09725.gridStepBudget_eq_inv_gridStepError_sum`,
  `Papers.arxiv_1905_09725.ncard_gridSetSeq_le_succ_pow`,
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_le_succ_pow`,
  `Papers.arxiv_1905_09725.ncard_gridSetSeq_le_pow`,
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_le_pow`), Remark 4.2
  (`Papers.arxiv_1905_09725.dist_gridCompacts_diagFractalOp_le`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_diagFractalOp_lt`),
  Remark 4.3 (`Papers.arxiv_1905_09725.dist_gridCompacts_zero_cubeAttractor_le`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_zero_cubeAttractor_le_diam`), cumulative error
  propagation
  (`Papers.arxiv_1905_09725.dist_gridCompacts_cubeAttractor_step_le`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_cubeAttractor_le_sum_init`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_cubeAttractor_le`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_cubeAttractor_lt`),
  and convergence under integer-rounded parameters
  (`Papers.arxiv_1905_09725.dist_gridCompacts_optIntSteps_lt`).
* **Section V, Remark 5.2** (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 623–647):
  nearest-integer grid iterates (`Papers.arxiv_1905_09725.improvedGridSetSeq`,
  `Papers.arxiv_1905_09725.improvedGridCompacts`,
  `Papers.arxiv_1905_09725.dist_improvedGridCompacts_diagFractalOp_le`,
  `Papers.arxiv_1905_09725.dist_improvedGridCompacts_cubeAttractor_le`).
* **Section VI** (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 684–687):
  quadratic subdivision schedule $n_k = k^2$ and strict error bound
  (`Papers.arxiv_1905_09725.quadSubdiv`, `Papers.arxiv_1905_09725.gridConstraintLHS_quadSubdiv_eq`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_lt`).

## Formalization Notes

* **Section IV.B, Remark 4.1 (`arXiv:1905.09725v1`, lines 408–412)**:
  For a point $y \in [0, D]^M$, the scaled coordinate $\frac{n_k}{D} y_j$ lies in $[0, n_k]$, so
  its floor $\lfloor \frac{n_k}{D} y_j \rfloor$ ranges over $\{0, 1, \dots, n_k\}$ of size
  $n_k + 1$ whenever $y_j = D$ is attained on the upper boundary of $[0, D]^M$. Consequently, on
  $[0, 1]^2$ with $p = 2$, $L = 2$, contraction factor $C = 1/2$, $K_0 = \{(0, 0), (1, 1)\}$, and
  $n_k = 2$, the hyperbolic GIFS `Papers.arxiv_1905_09725.boundaryGridCounterGIFS` satisfies
  $|\tilde{A}_1| \ge 5
  > 2^2 = n_1^M$ (`Papers.arxiv_1905_09725.ncard_gridSetSeq_boundaryGridCounterGIFS_gt`) and $L
  |\tilde{A}_1|^p
  \ge 50 > 32 = L n_1^{p M}$ (`Papers.arxiv_1905_09725.stepEvaluations_boundaryGridCounterGIFS_gt`).
  For general
  GIFSs on $[0, D]^M$, the sharp unconditional bounds are $|\tilde{A}_k| \le (n_k + 1)^M$ and
  $L |\tilde{A}_k|^p \le L (n_k + 1)^{p M}$ (`Papers.arxiv_1905_09725.ncard_gridSetSeq_le_succ_pow`,
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_le_succ_pow`), while the unshifted bounds
  $|\tilde{A}_k| \le
  n_k^M$ and $L |\tilde{A}_k|^p \le L n_k^{p M}$ hold whenever the constitutive maps take values in
  $[0, D)^M$ (`Papers.arxiv_1905_09725.ncard_gridSetSeq_le_pow`,
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_le_pow`).
-/

public section

set_option linter.style.longFile 1700

open scoped BigOperators NNReal Topology

namespace Papers.arxiv_1905_09725

open Dynamics

/-! ### Finite-Set Hyperspace Bridge and Cube Attractor -/

section FiniteBridgeAndCubeAttractor

open Set TopologicalSpace

/-- Bundle a finite nonempty subset $S \subseteq X$ of a topological space as an element of
`TopologicalSpace.NonemptyCompacts X`. -/
@[expose]
def finiteToCompacts {X : Type*} [TopologicalSpace X] {S : Set X} (hfin : S.Finite)
    (hne : S.Nonempty) : NonemptyCompacts X :=
  ⟨⟨S, hfin.isCompact⟩, hne⟩

/-- Unfolding identity for `Papers.arxiv_1905_09725.finiteToCompacts`. -/
lemma finiteToCompacts_def {X : Type*} [TopologicalSpace X] {S : Set X} (hfin : S.Finite)
    (hne : S.Nonempty) :
    finiteToCompacts hfin hne = ⟨⟨S, hfin.isCompact⟩, hne⟩ :=
  rfl

@[simp, norm_cast, grind =]
lemma coe_finiteToCompacts {X : Type*} [TopologicalSpace X] {S : Set X} (hfin : S.Finite)
    (hne : S.Nonempty) :
    (finiteToCompacts hfin hne : Set X) = S :=
  rfl

@[simp, grind =]
lemma mem_finiteToCompacts_iff {X : Type*} [TopologicalSpace X] {S : Set X} {hfin : S.Finite}
    {hne : S.Nonempty} {x : X} :
    x ∈ finiteToCompacts hfin hne ↔ x ∈ S :=
  Iff.rfl

/-- Unique nonempty compact attractor $A_{\mathcal{F}} \in \mathcal{K}([0, D]^M)$ of a hyperbolic
GIFS $f$ on `Papers.arxiv_1905_09725.EuclideanCube D M` for $D \ge 0$. -/
@[expose]
noncomputable def cubeAttractor {D : ℝ} (hD : 0 ≤ D) {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hf : IsHyperbolicGIFS f) : NonemptyCompacts (EuclideanCube D M) :=
  let _ : Fact (0 ≤ D) := ⟨hD⟩
  gifsAttractor hf

/-- Unfolding identity for `Papers.arxiv_1905_09725.cubeAttractor`. -/
lemma cubeAttractor_def {D : ℝ} (hD : 0 ≤ D) {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hf : IsHyperbolicGIFS f) :
    cubeAttractor hD hf = (let _ : Fact (0 ≤ D) := ⟨hD⟩; gifsAttractor hf) :=
  rfl

/-- Agreement between `Papers.arxiv_1905_09725.cubeAttractor` and
`Papers.arxiv_1905_09725.gifsAttractor` when `[Fact (0 ≤ D)]`
is present. -/
theorem cubeAttractor_eq_gifsAttractor {D : ℝ} [Fact (0 ≤ D)] (hD : 0 ≤ D) {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hf : IsHyperbolicGIFS f) :
    cubeAttractor hD hf = gifsAttractor hf :=
  rfl

/-- Self-similarity equation $F_{\mathcal{F}}(A_{\mathcal{F}}, \dots, A_{\mathcal{F}}) =
A_{\mathcal{F}}$ for `Papers.arxiv_1905_09725.cubeAttractor`. -/
@[simp, grind =]
theorem fractalOp_const_cubeAttractor {D : ℝ} (hD : 0 ≤ D) {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hf : IsHyperbolicGIFS f) :
    fractalOp hf (fun _ ↦ cubeAttractor hD hf) = cubeAttractor hD hf := by
  let _ : Fact (0 ≤ D) := ⟨hD⟩
  exact fractalOp_const_gifsAttractor hf

/-- Diagonal fixed-point equation $\mathcal{G}_{\mathcal{F}}(A_{\mathcal{F}}) = A_{\mathcal{F}}$
for `Papers.arxiv_1905_09725.cubeAttractor`. -/
@[simp, grind =]
theorem diagFractalOp_cubeAttractor {D : ℝ} (hD : 0 ≤ D) {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hf : IsHyperbolicGIFS f) :
    diagFractalOp hf (cubeAttractor hD hf) = cubeAttractor hD hf := by
  let _ : Fact (0 ≤ D) := ⟨hD⟩
  exact diagFractalOp_gifsAttractor hf

end FiniteBridgeAndCubeAttractor

/-! ### Private Set-Cardinality and Hausdorff Image Helpers -/

section Helpers

open Set TopologicalSpace

private lemma finite_diagUnionMap {X : Type*} {L p : ℕ} (f : Fin L → (Fin p → X) → X)
    {S : Set X} (hS : S.Finite) :
    (diagUnionMap f S).Finite := by
  rw [diagUnionMap_def]
  exact Set.finite_iUnion fun i ↦ (Set.Finite.pi fun _ ↦ hS).image (f i)

private lemma nonempty_diagUnionMap {X : Type*} {L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → X) → X) {S : Set X} (hS : S.Nonempty) :
    (diagUnionMap f S).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hS
  exact ⟨f 0 (fun _ ↦ x₀), (mem_diagUnionMap_iff f S _).mpr ⟨0, fun _ ↦ x₀, fun _ ↦ hx₀, rfl⟩⟩

private lemma ncard_diagUnionMap_le {X : Type*} {L p : ℕ} (f : Fin L → (Fin p → X) → X)
    {S : Set X} (hS : S.Finite) :
    (diagUnionMap f S).ncard ≤ L * S.ncard ^ p := by
  classical
  have hpi_eq : Set.pi Set.univ (fun _ : Fin p ↦ S) =
      (Fintype.piFinset (fun _ : Fin p ↦ hS.toFinset) : Set (Fin p → X)) := by
    ext u
    simp
  have hpi_fin : (Set.pi Set.univ (fun _ : Fin p ↦ S)).Finite := Set.Finite.pi fun _ ↦ hS
  have hpi_ncard : (Set.pi Set.univ (fun _ : Fin p ↦ S)).ncard = S.ncard ^ p := by
    rw [hpi_eq, Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Set.ncard_eq_toFinset_card S hS]
  rw [diagUnionMap_def]
  calc (⋃ i : Fin L, f i '' Set.pi Set.univ (fun _ : Fin p ↦ S)).ncard
      ≤ ∑ i : Fin L, (f i '' Set.pi Set.univ (fun _ : Fin p ↦ S)).ncard :=
        Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : Fin L, (Set.pi Set.univ (fun _ : Fin p ↦ S)).ncard :=
        Finset.sum_le_sum fun i _ ↦ Set.ncard_image_le hpi_fin
    _ = L * S.ncard ^ p := by simp [hpi_ncard]

private lemma dist_nonemptyCompacts_of_coe_eq_image_le {Y : Type*} [MetricSpace Y]
    {K₁ K₂ : NonemptyCompacts Y} {g : Y → Y} (hcoe : (K₁ : Set Y) = g '' (K₂ : Set Y))
    {c : ℝ} (hc : 0 ≤ c) (hdist : ∀ y ∈ K₂, dist (g y) y ≤ c) :
    dist K₁ K₂ ≤ c := by
  rw [NonemptyCompacts.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist hc ?_ ?_
  · intro x hx
    have hx' : x ∈ g '' (K₂ : Set Y) := hcoe ▸ hx
    obtain ⟨y, hy, rfl⟩ := hx'
    exact ⟨y, hy, hdist y hy⟩
  · intro y hy
    have hgy : g y ∈ (K₁ : Set Y) := hcoe ▸ ⟨y, hy, rfl⟩
    exact ⟨g y, hgy, by rw [dist_comm]; exact hdist y hy⟩

private lemma dist_nonemptyCompacts_of_coe_eq_image_lt {Y : Type*} [MetricSpace Y]
    {K₁ K₂ : NonemptyCompacts Y} {g : Y → Y} (hcoe : (K₁ : Set Y) = g '' (K₂ : Set Y))
    (hfin : (K₂ : Set Y).Finite) {c : ℝ} (hdist : ∀ y ∈ K₂, dist (g y) y < c) :
    dist K₁ K₂ < c := by
  classical
  let S : Finset Y := hfin.toFinset
  have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr K₂.nonempty
  let r : ℝ := S.sup' hSne (fun y ↦ dist (g y) y)
  have hr_lt : r < c := (Finset.sup'_lt_iff hSne).mpr fun y hy ↦
    hdist y (hfin.mem_toFinset.mp hy)
  obtain ⟨y₀, hy₀⟩ := hSne
  have hr_nn : 0 ≤ r := dist_nonneg.trans (Finset.le_sup' (fun y ↦ dist (g y) y) hy₀)
  have hr_le : ∀ y ∈ K₂, dist (g y) y ≤ r := fun y hy ↦
    Finset.le_sup' (fun z ↦ dist (g z) z) (hfin.mem_toFinset.mpr hy)
  exact (dist_nonemptyCompacts_of_coe_eq_image_le hcoe hr_nn hr_le).trans_lt hr_lt

private lemma gridConstraintLHS_succ_eq (C D : ℝ) (M n : ℕ) (εs : ℕ → ℝ) :
    gridConstraintLHS C D M (n + 1) εs =
      εs (n + 1) + C * gridConstraintLHS C D M n εs := by
  rw [gridConstraintLHS_def, gridConstraintLHS_def,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.sub_self, pow_zero, one_mul, mul_add,
    Finset.mul_sum]
  have hsum :
      ∑ k ∈ Finset.Icc 1 n, C ^ (n + 1 - k) * εs k =
        ∑ k ∈ Finset.Icc 1 n, C * (C ^ (n - k) * εs k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  rw [hsum, pow_succ]
  ring

end Helpers

/-! ### Deterministic Algorithm for GIFS Attractors -/

section DeterministicAlgorithm

open Set TopologicalSpace

/-- Deterministic GIFS set sequence $A_k = \mathcal{G}_{\mathcal{F}}^{[k]}(K_0)$ generated by
iterating `Dynamics.diagUnionMap f` from an initial subset
$K_0 \subseteq X$. -/
@[expose]
def detSetSeq {X : Type*} {L p : ℕ} (f : Fin L → (Fin p → X) → X) (K₀ : Set X) : ℕ → Set X :=
  fun k ↦ (diagUnionMap f)^[k] K₀

/-- Unfolding identity for `Papers.arxiv_1905_09725.detSetSeq`. -/
lemma detSetSeq_def {X : Type*} {L p : ℕ} (f : Fin L → (Fin p → X) → X) (K₀ : Set X) (k : ℕ) :
    detSetSeq f K₀ k = (diagUnionMap f)^[k] K₀ :=
  rfl

@[simp, grind =]
lemma detSetSeq_zero {X : Type*} {L p : ℕ} (f : Fin L → (Fin p → X) → X) (K₀ : Set X) :
    detSetSeq f K₀ 0 = K₀ :=
  rfl

@[simp, grind =]
lemma detSetSeq_succ {X : Type*} {L p : ℕ} (f : Fin L → (Fin p → X) → X) (K₀ : Set X) (k : ℕ) :
    detSetSeq f K₀ (k + 1) = diagUnionMap f (detSetSeq f K₀ k) :=
  Function.iterate_succ_apply' (diagUnionMap f) k K₀

/-- Every iterate `Papers.arxiv_1905_09725.detSetSeq f K₀ k` is finite when the seed set $K_0$ is
finite. -/
theorem finite_detSetSeq {X : Type*} {L p : ℕ} (f : Fin L → (Fin p → X) → X) {K₀ : Set X}
    (hfin : K₀.Finite) (k : ℕ) :
    (detSetSeq f K₀ k).Finite := by
  induction k with
  | zero => exact hfin
  | succ k ih =>
    rw [detSetSeq_succ]
    exact finite_diagUnionMap f ih

/-- Every iterate `Papers.arxiv_1905_09725.detSetSeq f K₀ k` is nonempty when $L \ge 1$ and $K_0$ is
nonempty. -/
theorem nonempty_detSetSeq {X : Type*} {L p : ℕ} [NeZero L] (f : Fin L → (Fin p → X) → X)
    {K₀ : Set X} (hne : K₀.Nonempty) (k : ℕ) :
    (detSetSeq f K₀ k).Nonempty := by
  induction k with
  | zero => exact hne
  | succ k ih =>
    rw [detSetSeq_succ]
    exact nonempty_diagUnionMap f ih

/-- Deterministic GIFS sequence $A_k \in \mathcal{K}(X)$ bundled in
`TopologicalSpace.NonemptyCompacts X` for a finite nonempty seed $K_0 \subseteq X$. -/
@[expose]
def detCompacts {X : Type*} [TopologicalSpace X] {L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → X) → X) {K₀ : Set X} (hfin : K₀.Finite) (hne : K₀.Nonempty) (k : ℕ) :
    NonemptyCompacts X :=
  finiteToCompacts (finite_detSetSeq f hfin k) (nonempty_detSetSeq f hne k)

/-- Unfolding identity for `Papers.arxiv_1905_09725.detCompacts`. -/
lemma detCompacts_def {X : Type*} [TopologicalSpace X] {L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → X) → X) {K₀ : Set X} (hfin : K₀.Finite) (hne : K₀.Nonempty) (k : ℕ) :
    detCompacts f hfin hne k =
      finiteToCompacts (finite_detSetSeq f hfin k) (nonempty_detSetSeq f hne k) :=
  rfl

@[simp, norm_cast, grind =]
lemma coe_detCompacts {X : Type*} [TopologicalSpace X] {L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → X) → X) {K₀ : Set X} (hfin : K₀.Finite) (hne : K₀.Nonempty) (k : ℕ) :
    (detCompacts f hfin hne k : Set X) = detSetSeq f K₀ k :=
  rfl

@[simp, grind =]
lemma mem_detCompacts_iff {X : Type*} [TopologicalSpace X] {L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → X) → X} {K₀ : Set X} {hfin : K₀.Finite} {hne : K₀.Nonempty}
    {k : ℕ} {x : X} :
    x ∈ detCompacts f hfin hne k ↔ x ∈ detSetSeq f K₀ k :=
  Iff.rfl

@[simp]
lemma detCompacts_zero {X : Type*} [TopologicalSpace X] {L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → X) → X) {K₀ : Set X} (hfin : K₀.Finite) (hne : K₀.Nonempty) :
    detCompacts f hfin hne 0 = finiteToCompacts hfin hne :=
  rfl

/-- For any hyperbolic GIFS $f$, `Papers.arxiv_1905_09725.detCompacts f hfin hne k` coincides with
the $k$-th
Picard iterate of `Papers.arxiv_1905_09725.diagFractalOp hf` starting from
`Papers.arxiv_1905_09725.finiteToCompacts hfin hne`. -/
theorem detCompacts_eq_iterate_diagFractalOp {X : Type*} [MetricSpace X] {L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f) {K₀ : Set X} (hfin : K₀.Finite)
    (hne : K₀.Nonempty) (k : ℕ) :
    detCompacts f hfin hne k = (diagFractalOp hf)^[k] (finiteToCompacts hfin hne) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply SetLike.ext'
    rw [coe_detCompacts, detSetSeq_succ, Function.iterate_succ_apply', coe_diagFractalOp, ← ih,
      coe_detCompacts, diagUnionMap_def]

/-- One-step point-count bound $|A_{k+1}| \le L |A_k|^p$ for the deterministic GIFS algorithm
started from a finite subset $K_0 \subseteq X$. -/
theorem ncard_detSetSeq_succ_le {X : Type*} {L p : ℕ} (f : Fin L → (Fin p → X) → X)
    {K₀ : Set X} (hfin : K₀.Finite) (k : ℕ) :
    (detSetSeq f K₀ (k + 1)).ncard ≤ L * (detSetSeq f K₀ k).ncard ^ p := by
  rw [detSetSeq_succ]
  exact ncard_diagUnionMap_le f (finite_detSetSeq f hfin k)

/-- Closed-form doubly exponential cardinality upper bound
$|A_k| \le L^{-1/(p-1)} (|K_0| L^{1/(p-1)})^{p^k}$ for the deterministic GIFS algorithm of order
$p \ge 2$ with $L \ge 1$ maps and finite seed $K_0$. -/
theorem ncard_detSetSeq_le {X : Type*} {L p : ℕ} [NeZero L] (hp : 2 ≤ p)
    (f : Fin L → (Fin p → X) → X) {K₀ : Set X} (hfin : K₀.Finite) (k : ℕ) :
    ((detSetSeq f K₀ k).ncard : ℝ) ≤
      (1 / (L : ℝ) ^ (1 / ((p : ℝ) - 1))) *
        ((K₀.ncard : ℝ) * (L : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ (p ^ k) := by
  simpa only [detSetSeq_zero] using
    detRecurrence_bound (NeZero.pos L) hp
      (x := fun m ↦ ((detSetSeq f K₀ m).ncard : ℝ))
      (fun m ↦ Nat.cast_nonneg _)
      (fun m ↦ by exact_mod_cast ncard_detSetSeq_succ_le f hfin m) k

/-- Geometric Hausdorff–Pompeiu error bound
$h(A_k, A_{\mathcal{F}}) \le \frac{h(A_0, A_1)}{1 - C} C^k$ for the deterministic GIFS iterates on
a nonempty complete metric space. -/
theorem dist_detCompacts_gifsAttractor_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {L p : ℕ} [NeZero L] {C : ℝ≥0} {f : Fin L → (Fin p → X) → X}
    (hC : IsHyperbolicGIFSWith C f) {K₀ : Set X} (hfin : K₀.Finite) (hne : K₀.Nonempty) (k : ℕ) :
    dist (detCompacts f hfin hne k) (gifsAttractor hC.isHyperbolicGIFS) ≤
      dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ)) *
        (C : ℝ) ^ k := by
  have h1 : detCompacts f hfin hne 1 =
      diagFractalOp hC.isHyperbolicGIFS (finiteToCompacts hfin hne) := by
    simpa using detCompacts_eq_iterate_diagFractalOp hC.isHyperbolicGIFS hfin hne 1
  rw [detCompacts_eq_iterate_diagFractalOp hC.isHyperbolicGIFS hfin hne k, detCompacts_zero, h1]
  exact dist_iterate_diagFractalOp_gifsAttractor_le hC (finiteToCompacts hfin hne) k

private lemma pow_lt_of_log_div_log_lt {C ε : ℝ} {k : ℕ} (hC0 : 0 < C) (hC1 : C < 1)
    (hε : 0 < ε) (hk : Real.log (1 / ε) / Real.log (1 / C) < (k : ℝ)) :
    C ^ k < ε := by
  have hlogC_pos : 0 < Real.log (1 / C) := Real.log_pos (one_lt_one_div hC0 hC1)
  have hmul : Real.log (1 / ε) < (k : ℝ) * Real.log (1 / C) := (div_lt_iff₀ hlogC_pos).mp hk
  rw [one_div, Real.log_inv, one_div, Real.log_inv] at hmul
  have hlog_lt : (k : ℝ) * Real.log C < Real.log ε := by linarith
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rwa [mul_comm, ← Real.rpow_def_of_pos hC0, Real.rpow_natCast, Real.exp_log hε] at hexp

/-- When $0 < C < 1$, $\varepsilon > 0$, and $k > \log(1/\varepsilon) / \log(1/C)$, the $k$-th
deterministic iterate approximates `Papers.arxiv_1905_09725.gifsAttractor` within Hausdorff distance
at most
$\varepsilon \frac{h(A_0, A_1)}{1 - C}$. -/
theorem dist_detCompacts_gifsAttractor_le_of_log_lt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {L p : ℕ} [NeZero L] {C : ℝ≥0} {f : Fin L → (Fin p → X) → X}
    (hC : IsHyperbolicGIFSWith C f) (hC0 : 0 < (C : ℝ)) {K₀ : Set X} (hfin : K₀.Finite)
    (hne : K₀.Nonempty) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : Real.log (1 / ε) / Real.log (1 / (C : ℝ)) < (k : ℝ)) :
    dist (detCompacts f hfin hne k) (gifsAttractor hC.isHyperbolicGIFS) ≤
      ε * (dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ))) := by
  have hC1 : (C : ℝ) < 1 := by exact_mod_cast hC.lt_one
  have hpow : (C : ℝ) ^ k < ε := pow_lt_of_log_div_log_lt hC0 hC1 hε hk
  have hquot_nn :
      0 ≤ dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ)) :=
    div_nonneg dist_nonneg (sub_pos.mpr hC1).le
  calc dist (detCompacts f hfin hne k) (gifsAttractor hC.isHyperbolicGIFS)
      ≤ dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ)) *
          (C : ℝ) ^ k := dist_detCompacts_gifsAttractor_le hC hfin hne k
    _ ≤ dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ)) * ε :=
        mul_le_mul_of_nonneg_left hpow.le hquot_nn
    _ = ε * (dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ))) :=
        mul_comm _ _

/-- Strict Hausdorff accuracy bound for `Papers.arxiv_1905_09725.detCompacts`: when $h(A_0, A_1) >
0$, $0 < C < 1$,
$\varepsilon > 0$, and $k > \log(1/\varepsilon) / \log(1/C)$, the $k$-th deterministic iterate
satisfies $h(A_k, A_{\mathcal{F}}) < \varepsilon \frac{h(A_0, A_1)}{1 - C}$. -/
theorem dist_detCompacts_gifsAttractor_lt_of_log_lt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {L p : ℕ} [NeZero L] {C : ℝ≥0} {f : Fin L → (Fin p → X) → X}
    (hC : IsHyperbolicGIFSWith C f) (hC0 : 0 < (C : ℝ)) {K₀ : Set X} (hfin : K₀.Finite)
    (hne : K₀.Nonempty) (hd : 0 < dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1))
    {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : Real.log (1 / ε) / Real.log (1 / (C : ℝ)) < (k : ℝ)) :
    dist (detCompacts f hfin hne k) (gifsAttractor hC.isHyperbolicGIFS) <
      ε * (dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ))) := by
  have hC1 : (C : ℝ) < 1 := by exact_mod_cast hC.lt_one
  have hpow : (C : ℝ) ^ k < ε := pow_lt_of_log_div_log_lt hC0 hC1 hε hk
  have hquot_pos :
      0 < dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ)) :=
    div_pos hd (sub_pos.mpr hC1)
  calc dist (detCompacts f hfin hne k) (gifsAttractor hC.isHyperbolicGIFS)
      ≤ dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ)) *
          (C : ℝ) ^ k := dist_detCompacts_gifsAttractor_le hC hfin hne k
    _ < dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ)) * ε :=
        mul_lt_mul_of_pos_left hpow hquot_pos
    _ = ε * (dist (detCompacts f hfin hne 0) (detCompacts f hfin hne 1) / (1 - (C : ℝ))) :=
        mul_comm _ _

end DeterministicAlgorithm

/-! ### Floor-Based Euclidean Grid Algorithm and Cardinality Bounds -/

section GridAlgorithm

open Set TopologicalSpace

/-- Floor-quantized Euclidean grid set sequence $\tilde{A}_k \subseteq [0, D]^M$ defined by
$\tilde{A}_0 = K_0$ and $\tilde{A}_{k+1} = \mathrm{gridQuantize}_{n_{k+1}}(\mathcal{G}_f(
\tilde{A}_k))$. -/
@[expose]
noncomputable def gridSetSeq {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) : ℕ → Set (EuclideanCube D M)
  | 0 => K₀
  | k + 1 => gridQuantize hD (hn (k + 1)) '' diagUnionMap f (gridSetSeq hD f n hn K₀ k)

/-- Unfolding identity for `Papers.arxiv_1905_09725.gridSetSeq`. -/
lemma gridSetSeq_def {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) (k : ℕ) :
    gridSetSeq hD f n hn K₀ k =
      match k with
      | 0 => K₀
      | m + 1 => gridQuantize hD (hn (m + 1)) '' diagUnionMap f (gridSetSeq hD f n hn K₀ m) := by
  cases k <;> rfl

@[simp, grind =]
lemma gridSetSeq_zero {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) :
    gridSetSeq hD f n hn K₀ 0 = K₀ :=
  rfl

@[simp, grind =]
lemma gridSetSeq_succ {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) (k : ℕ) :
    gridSetSeq hD f n hn K₀ (k + 1) =
      gridQuantize hD (hn (k + 1)) '' diagUnionMap f (gridSetSeq hD f n hn K₀ k) :=
  rfl

/-- Every iterate `Papers.arxiv_1905_09725.gridSetSeq hD f n hn K₀ k` is finite when $K_0$ is
finite. -/
theorem finite_gridSetSeq {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (k : ℕ) :
    (gridSetSeq hD f n hn K₀ k).Finite := by
  induction k with
  | zero => exact hfin
  | succ k ih =>
    rw [gridSetSeq_succ]
    exact (finite_diagUnionMap f ih).image _

/-- Every iterate `Papers.arxiv_1905_09725.gridSetSeq hD f n hn K₀ k` is nonempty when $L \ge 1$ and
$K_0$ is
nonempty. -/
theorem nonempty_gridSetSeq {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hne : K₀.Nonempty) (k : ℕ) :
    (gridSetSeq hD f n hn K₀ k).Nonempty := by
  induction k with
  | zero => exact hne
  | succ k ih =>
    rw [gridSetSeq_succ]
    exact (nonempty_diagUnionMap f ih).image _

/-- Floor-quantized Euclidean grid iterates $\tilde{A}_k \in \mathcal{K}([0, D]^M)$ bundled in
`TopologicalSpace.NonemptyCompacts (EuclideanCube D M)`. -/
@[expose]
noncomputable def gridCompacts {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty)
    (k : ℕ) : NonemptyCompacts (EuclideanCube D M) :=
  finiteToCompacts (finite_gridSetSeq hD f n hn hfin k) (nonempty_gridSetSeq hD f n hn hne k)

/-- Unfolding identity for `Papers.arxiv_1905_09725.gridCompacts`. -/
lemma gridCompacts_def {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty)
    (k : ℕ) :
    gridCompacts hD f n hn hfin hne k =
      finiteToCompacts (finite_gridSetSeq hD f n hn hfin k)
        (nonempty_gridSetSeq hD f n hn hne k) :=
  rfl

@[simp, norm_cast, grind =]
lemma coe_gridCompacts {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty)
    (k : ℕ) :
    (gridCompacts hD f n hn hfin hne k : Set (EuclideanCube D M)) =
      gridSetSeq hD f n hn K₀ k :=
  rfl

@[simp, grind =]
lemma mem_gridCompacts_iff {D : ℝ} {hD : 0 < D} {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M} {n : ℕ → ℕ}
    {hn : ∀ k, 0 < n k} {K₀ : Set (EuclideanCube D M)} {hfin : K₀.Finite} {hne : K₀.Nonempty}
    {k : ℕ} {x : EuclideanCube D M} :
    x ∈ gridCompacts hD f n hn hfin hne k ↔ x ∈ gridSetSeq hD f n hn K₀ k :=
  Iff.rfl

@[simp]
lemma gridCompacts_zero {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty) :
    gridCompacts hD f n hn hfin hne 0 = finiteToCompacts hfin hne :=
  rfl

/-- Algebraic identity rewriting $L \sum_{k=1}^N n_k^{pM}$ in terms of reciprocal step errors
$1 / \varepsilon_k = n_k / (D\sqrt{M})$ for $D > 0$ and $M > 0$. -/
theorem gridStepBudget_eq_inv_gridStepError_sum {D : ℝ} (hD : 0 < D) {M : ℕ} (hM : 0 < M)
    (L p N : ℕ) (n : ℕ → ℕ) :
    (L : ℝ) * ∑ k ∈ Finset.Icc 1 N, ((n k : ℝ)) ^ (p * M) =
      (L : ℝ) * (D * Real.sqrt M) ^ (p * M) *
        ∑ k ∈ Finset.Icc 1 N, (1 / gridStepError D M (n k)) ^ (p * M) := by
  have hDM : D * Real.sqrt M ≠ 0 :=
    (mul_pos hD (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hM))).ne'
  have hpow_ne : (D * Real.sqrt M) ^ (p * M) ≠ 0 := pow_ne_zero _ hDM
  have hsum :
      ∑ k ∈ Finset.Icc 1 N, ((n k : ℝ)) ^ (p * M) =
        (D * Real.sqrt M) ^ (p * M) *
          ∑ k ∈ Finset.Icc 1 N, (1 / gridStepError D M (n k)) ^ (p * M) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [gridStepError_def, one_div_div, div_pow, mul_div_cancel₀ _ hpow_ne]
  rw [hsum, ← mul_assoc]

/-- Bridge expressing the step-subdivision sum $L \sum_{k=1}^N n_k^{pM}$ via
`Papers.arxiv_1905_09725.gridCostObjective` applied to `Papers.arxiv_1905_09725.gridStepError`. -/
theorem gridStepBudget_eq_mul_gridCostObjective {D : ℝ} (hD : 0 < D) {M : ℕ} (hM : 0 < M)
    (L p N : ℕ) (n : ℕ → ℕ) :
    (L : ℝ) * ∑ k ∈ Finset.Icc 1 N, ((n k : ℝ)) ^ (p * M) =
      (L : ℝ) * (D * Real.sqrt M) ^ (p * M) *
        gridCostObjective (p * M : ℝ) N (fun k ↦ gridStepError D M (n k)) := by
  rw [gridStepBudget_eq_inv_gridStepError_sum hD hM L p N n, gridCostObjective_def]
  refine congr_arg (((L : ℝ) * (D * Real.sqrt M) ^ (p * M)) * ·)
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Nat.cast_mul, Real.rpow_natCast]

private lemma ncard_image_gridQuantize_le_pow_of_floor_lt {D : ℝ} (hD : 0 < D) {q M B : ℕ}
    (hq : 0 < q) {S : Set (EuclideanCube D M)}
    (hB : ∀ y ∈ S, ∀ j : Fin M, ⌊(q : ℝ) / D * (y : EuclideanSpace ℝ (Fin M)) j⌋ < (B : ℤ)) :
    (gridQuantize hD hq '' S).ncard ≤ B ^ M := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let idx : EuclideanCube D M → Fin M → ℕ :=
    fun z j ↦ (⌊(q : ℝ) / D * (z : EuclideanSpace ℝ (Fin M)) j⌋).toNat
  let T : Finset (Fin M → ℕ) := Fintype.piFinset (fun _ : Fin M ↦ Finset.range B)
  have hrec : ∀ y ∈ S, ∀ j : Fin M,
      ⌊(q : ℝ) / D * (gridQuantize hD hq y : EuclideanSpace ℝ (Fin M)) j⌋ =
        ⌊(q : ℝ) / D * (y : EuclideanSpace ℝ (Fin M)) j⌋ := by
    intro y _ j
    rw [coe_gridQuantize, gridQuantizeVec_apply]
    have hmul :
        (q : ℝ) / D * ((D / (q : ℝ)) * (⌊(q : ℝ) / D * (y : EuclideanSpace ℝ (Fin M)) j⌋ : ℝ)) =
          (⌊(q : ℝ) / D * (y : EuclideanSpace ℝ (Fin M)) j⌋ : ℝ) := by
      field_simp [hD.ne', hq_pos.ne']
    rw [hmul, Int.floor_intCast]
  have hidx (z : EuclideanCube D M) (j : Fin M) :
      idx z j = (⌊(q : ℝ) / D * (z : EuclideanSpace ℝ (Fin M)) j⌋).toNat :=
    rfl
  have hmaps : ∀ z ∈ gridQuantize hD hq '' S, idx z ∈ (T : Set (Fin M → ℕ)) := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro j
    have hy0 : 0 ≤ (y : EuclideanSpace ℝ (Fin M)) j := (mem_euclideanCube_iff.mp y.2 j).1
    have hfl_nn : 0 ≤ ⌊(q : ℝ) / D * (y : EuclideanSpace ℝ (Fin M)) j⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (div_nonneg hq_pos.le hD.le) hy0)
    rw [hidx, hrec y hy j]
    exact (Int.toNat_lt hfl_nn).mpr (hB y hy j)
  have hinj : Set.InjOn idx (gridQuantize hD hq '' S) := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ h_eq
    apply Subtype.ext
    ext j
    have hy₁_nn : 0 ≤ ⌊(q : ℝ) / D * (y₁ : EuclideanSpace ℝ (Fin M)) j⌋ :=
      Int.floor_nonneg.mpr
        (mul_nonneg (div_nonneg hq_pos.le hD.le) (mem_euclideanCube_iff.mp y₁.2 j).1)
    have hy₂_nn : 0 ≤ ⌊(q : ℝ) / D * (y₂ : EuclideanSpace ℝ (Fin M)) j⌋ :=
      Int.floor_nonneg.mpr
        (mul_nonneg (div_nonneg hq_pos.le hD.le) (mem_euclideanCube_iff.mp y₂.2 j).1)
    have hj_nat : idx (gridQuantize hD hq y₁) j = idx (gridQuantize hD hq y₂) j :=
      congr_fun h_eq j
    rw [hidx, hidx, hrec y₁ hy₁ j, hrec y₂ hy₂ j] at hj_nat
    have hj_int :
        ⌊(q : ℝ) / D * (y₁ : EuclideanSpace ℝ (Fin M)) j⌋ =
          ⌊(q : ℝ) / D * (y₂ : EuclideanSpace ℝ (Fin M)) j⌋ := by
      have hcast := congr_arg (Nat.cast : ℕ → ℤ) hj_nat
      rwa [Int.toNat_of_nonneg hy₁_nn, Int.toNat_of_nonneg hy₂_nn] at hcast
    simp only [coe_gridQuantize, gridQuantizeVec_apply, hj_int]
  calc (gridQuantize hD hq '' S).ncard
      ≤ (T : Set (Fin M → ℕ)).ncard :=
        Set.ncard_le_ncard_of_injOn idx hmaps hinj T.finite_toSet
    _ = B ^ M := by
        rw [Set.ncard_coe_finset]
        simp [T]

/-- Unconditional grid cardinality bound $|\tilde{A}_k| \le (n_k + 1)^M$ for every GIFS on
$[0, D]^M$ and every step $k \ge 1$ (accounting for the upper cube boundary $y_j = D$). -/
theorem ncard_gridSetSeq_le_succ_pow {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) {k : ℕ} (hk : 1 ≤ k) :
    (gridSetSeq hD f n hn K₀ k).ncard ≤ (n k + 1) ^ M := by
  cases k with
  | zero => omega
  | succ m =>
    rw [gridSetSeq_succ]
    refine ncard_image_gridQuantize_le_pow_of_floor_lt hD (hn (m + 1)) fun y _ j ↦ ?_
    have hyj := (mem_euclideanCube_iff.mp y.2 j).2
    have hq_nn : 0 ≤ (n (m + 1) : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hD.le
    have hu_le : (n (m + 1) : ℝ) / D * (y : EuclideanSpace ℝ (Fin M)) j ≤ (n (m + 1) : ℝ) := by
      calc (n (m + 1) : ℝ) / D * (y : EuclideanSpace ℝ (Fin M)) j
          ≤ (n (m + 1) : ℝ) / D * D := mul_le_mul_of_nonneg_left hyj hq_nn
        _ = (n (m + 1) : ℝ) := div_mul_cancel₀ _ hD.ne'
    have hfl_le : ⌊(n (m + 1) : ℝ) / D * (y : EuclideanSpace ℝ (Fin M)) j⌋ ≤ (n (m + 1) : ℤ) :=
      Int.floor_le_iff.mpr (hu_le.trans_lt (by push_cast; linarith))
    omega

/-- Unconditional upper bound $L |\tilde{A}_k|^p \le L (n_k + 1)^{pM}$ on the number of
branch-tuple evaluations at step $k + 1$ for any GIFS on $[0, D]^M$ ($k \ge 1$). -/
theorem stepEvaluations_gridSetSeq_le_succ_pow {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) {k : ℕ} (hk : 1 ≤ k) :
    L * (gridSetSeq hD f n hn K₀ k).ncard ^ p ≤ L * (n k + 1) ^ (p * M) := by
  have hcard := Nat.pow_le_pow_left (ncard_gridSetSeq_le_succ_pow hD f n hn K₀ hk) p
  rw [← pow_mul, mul_comm M p] at hcard
  exact Nat.mul_le_mul_left L hcard

/-- Exact unshifted grid cardinality bound $|\tilde{A}_k| \le n_k^M$ for $k \ge 1$ whenever all
constitutive branches avoid the upper coordinate boundary $D$ (i.e. $(f_i(u))_j < D$). -/
theorem ncard_gridSetSeq_le_pow {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hbd : ∀ (i : Fin L) (u : Fin p → EuclideanCube D M) (j : Fin M),
      (f i u : EuclideanSpace ℝ (Fin M)) j < D)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) {k : ℕ} (hk : 1 ≤ k) :
    (gridSetSeq hD f n hn K₀ k).ncard ≤ (n k) ^ M := by
  cases k with
  | zero => omega
  | succ m =>
    rw [gridSetSeq_succ]
    refine ncard_image_gridQuantize_le_pow_of_floor_lt hD (hn (m + 1)) fun y hy j ↦ ?_
    obtain ⟨i, u, -, rfl⟩ := (mem_diagUnionMap_iff f _ y).mp hy
    have hq_pos : (0 : ℝ) < (n (m + 1) : ℝ) := Nat.cast_pos.mpr (hn (m + 1))
    have hu_lt :
        (n (m + 1) : ℝ) / D * (f i u : EuclideanSpace ℝ (Fin M)) j <
          (((n (m + 1) : ℕ) : ℤ) : ℝ) := by
      calc (n (m + 1) : ℝ) / D * (f i u : EuclideanSpace ℝ (Fin M)) j
          < (n (m + 1) : ℝ) / D * D := mul_lt_mul_of_pos_left (hbd i u j) (div_pos hq_pos hD)
        _ = (((n (m + 1) : ℕ) : ℤ) : ℝ) := by
            rw [div_mul_cancel₀ _ hD.ne']
            norm_cast
    exact Int.floor_lt.mpr hu_lt

/-- Exact unshifted upper bound $L |\tilde{A}_k|^p \le L n_k^{pM}$ on the number of branch-tuple
evaluations at step $k + 1$ ($k \ge 1$) when all constitutive branches satisfy $(f_i(u))_j < D$. -/
theorem stepEvaluations_gridSetSeq_le_pow {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hbd : ∀ (i : Fin L) (u : Fin p → EuclideanCube D M) (j : Fin M),
      (f i u : EuclideanSpace ℝ (Fin M)) j < D)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) {k : ℕ} (hk : 1 ≤ k) :
    L * (gridSetSeq hD f n hn K₀ k).ncard ^ p ≤ L * (n k) ^ (p * M) := by
  have hcard := Nat.pow_le_pow_left (ncard_gridSetSeq_le_pow hD hbd n hn K₀ hk) p
  rw [← pow_mul, mul_comm M p] at hcard
  exact Nat.mul_le_mul_left L hcard

end GridAlgorithm

/-! ### Upper-Boundary Grid Cardinality Counterexample on `[0, 1]^2` -/

section BoundaryCounterexample

open Set

private noncomputable def mkCube12 (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : EuclideanCube 1 2 :=
  ⟨WithLp.toLp 2 ![a, b], fun j ↦ by
    fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, ha0, ha1, hb0, hb1]⟩

/-- Two-branch binary ($p = 2, L = 2$) hyperbolic GIFS on $[0, 1]^2$ whose second branch attains
the upper boundary coordinate $1$, witnessing $|\tilde{A}_1| > n_1^M$ and
$L |\tilde{A}_1|^p > L n_1^{pM}$ at $n_1 = 2$. -/
@[expose]
noncomputable def boundaryGridCounterGIFS :
    Fin 2 → (Fin 2 → EuclideanCube 1 2) → EuclideanCube 1 2 :=
  fun i u ↦
    ⟨WithLp.toLp 2 (fun j : Fin 2 ↦
        (2 / 3 : ℝ) * (i : ℝ) + (1 / 3 : ℝ) * (u j : EuclideanSpace ℝ (Fin 2)) j),
      fun j ↦ by
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hi1 : (i : ℝ) ≤ 1 := by fin_cases i <;> norm_num
        have huj := mem_euclideanCube_iff.mp (u j).2 j
        exact ⟨by linarith [huj.1], by linarith [huj.2]⟩⟩

/-- Unfolding identity for `Papers.arxiv_1905_09725.boundaryGridCounterGIFS`. -/
lemma boundaryGridCounterGIFS_def (i : Fin 2) (u : Fin 2 → EuclideanCube 1 2) (j : Fin 2) :
    (boundaryGridCounterGIFS i u : EuclideanSpace ℝ (Fin 2)) j =
      (2 / 3 : ℝ) * (i : ℝ) + (1 / 3 : ℝ) * (u j : EuclideanSpace ℝ (Fin 2)) j :=
  rfl

/-- `Papers.arxiv_1905_09725.boundaryGridCounterGIFS` is a hyperbolic GIFS on $[0, 1]^2$ with
contraction factor
$1/2 < 1$. -/
theorem isHyperbolicGIFSWith_boundaryGridCounterGIFS :
    IsHyperbolicGIFSWith (1 / 2) boundaryGridCounterGIFS := by
  refine isHyperbolicGIFSWith_of_dist_le (r := 1 / 2) (by norm_num) (by norm_num) fun i u v ↦ ?_
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  refine (Real.sqrt_le_left (mul_nonneg (by norm_num) dist_nonneg)).mpr ?_
  have hcoord : ∀ j : Fin 2,
      dist ((boundaryGridCounterGIFS i u : EuclideanSpace ℝ (Fin 2)) j)
        ((boundaryGridCounterGIFS i v : EuclideanSpace ℝ (Fin 2)) j) ≤
        (1 / 3 : ℝ) * dist u v := by
    intro j
    have hdiff :
        (boundaryGridCounterGIFS i u : EuclideanSpace ℝ (Fin 2)) j -
          (boundaryGridCounterGIFS i v : EuclideanSpace ℝ (Fin 2)) j =
          (1 / 3 : ℝ) * ((u j : EuclideanSpace ℝ (Fin 2)) j -
            (v j : EuclideanSpace ℝ (Fin 2)) j) := by
      simp only [boundaryGridCounterGIFS_def]
      ring
    have hj_le :
        dist ((u j : EuclideanSpace ℝ (Fin 2)) j) ((v j : EuclideanSpace ℝ (Fin 2)) j) ≤
          dist (u j) (v j) := by
      rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun k : Fin 2 ↦ dist ((u j : EuclideanSpace ℝ (Fin 2)) k)
          ((v j : EuclideanSpace ℝ (Fin 2)) k) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (hj_le.trans (dist_le_pi_dist u v j)) (by norm_num)
  calc ∑ j : Fin 2,
        dist ((boundaryGridCounterGIFS i u : EuclideanSpace ℝ (Fin 2)) j)
          ((boundaryGridCounterGIFS i v : EuclideanSpace ℝ (Fin 2)) j) ^ 2
      ≤ ∑ _ : Fin 2, ((1 / 3 : ℝ) * dist u v) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)).mpr (hcoord j)
    _ = (2 / 9 : ℝ) * dist u v ^ 2 := by
        rw [Fin.sum_univ_two]
        ring
    _ ≤ ((1 / 2 : ℝ) * dist u v) ^ 2 := by
        nlinarith [sq_nonneg (dist u v)]

/-- The optimal uniform Lipschitz constant `Papers.arxiv_1905_09725.gifsLipConst` of
`Papers.arxiv_1905_09725.boundaryGridCounterGIFS` is strictly positive. -/
theorem gifsLipConst_boundaryGridCounterGIFS_pos :
    0 < gifsLipConst boundaryGridCounterGIFS := by
  have hlip :=
    (isHyperbolicGIFSWith_gifsLipConst
      isHyperbolicGIFSWith_boundaryGridCounterGIFS.isHyperbolicGIFS).lipschitzWith 0
  let p₀ : EuclideanCube 1 2 := mkCube12 0 0 le_rfl zero_le_one le_rfl zero_le_one
  let p₁ : EuclideanCube 1 2 := mkCube12 1 1 zero_le_one le_rfl zero_le_one le_rfl
  by_contra hle
  have hzero : gifsLipConst boundaryGridCounterGIFS = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hdist_le := hlip.dist_le_mul (fun _ ↦ p₀) (fun _ ↦ p₁)
  rw [hzero, NNReal.coe_zero, zero_mul, dist_le_zero] at hdist_le
  have h0 := congr_arg (fun z : EuclideanCube 1 2 ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) hdist_le
  simp [boundaryGridCounterGIFS_def, p₀, p₁, mkCube12] at h0

/-- Two-point corner seed $K_0 = \{(0, 0), (1, 1)\} \subseteq [0, 1]^2$ for
`Papers.arxiv_1905_09725.boundaryGridCounterGIFS`. -/
@[expose]
noncomputable def boundaryGridCounterSeed : Set (EuclideanCube 1 2) :=
  {⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩,
    ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩}

/-- Unfolding identity for `Papers.arxiv_1905_09725.boundaryGridCounterSeed`. -/
lemma boundaryGridCounterSeed_def :
    boundaryGridCounterSeed =
      {⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩,
        ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩} :=
  rfl

/-- `Papers.arxiv_1905_09725.boundaryGridCounterSeed` is finite. -/
theorem finite_boundaryGridCounterSeed : boundaryGridCounterSeed.Finite := by
  rw [boundaryGridCounterSeed_def]
  exact (Set.finite_singleton _).insert _

/-- `Papers.arxiv_1905_09725.boundaryGridCounterSeed` is nonempty. -/
theorem nonempty_boundaryGridCounterSeed : boundaryGridCounterSeed.Nonempty := by
  rw [boundaryGridCounterSeed_def]
  exact Set.insert_nonempty _ _

/-- `Papers.arxiv_1905_09725.boundaryGridCounterSeed` has cardinality $2$. -/
theorem ncard_boundaryGridCounterSeed : boundaryGridCounterSeed.ncard = 2 := by
  rw [boundaryGridCounterSeed_def]
  refine Set.ncard_pair fun h ↦ ?_
  have h0 := congr_arg (fun z : EuclideanCube 1 2 ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h
  simp at h0

/-- Counterexample to $|\tilde{A}_k| \le n_k^M$ on $[0, 1]^2$ when the upper cube boundary is
attained: for `Papers.arxiv_1905_09725.boundaryGridCounterGIFS` with $n_k = 2$ and seed
`Papers.arxiv_1905_09725.boundaryGridCounterSeed`, the first grid iterate satisfies $|\tilde{A}_1| >
2^2$. -/
theorem ncard_gridSetSeq_boundaryGridCounterGIFS_gt :
    (2 : ℕ) ^ 2 <
      (gridSetSeq zero_lt_one boundaryGridCounterGIFS (fun _ ↦ 2) (fun _ ↦ Nat.zero_lt_two)
        boundaryGridCounterSeed 1).ncard := by
  let p₀ : EuclideanCube 1 2 := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let p₁ : EuclideanCube 1 2 :=
    ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  let q₀₀ : EuclideanCube 1 2 := mkCube12 0 0 le_rfl zero_le_one le_rfl zero_le_one
  let q₁₁ : EuclideanCube 1 2 := mkCube12 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  let q₂₁ : EuclideanCube 1 2 := mkCube12 1 (1 / 2) zero_le_one le_rfl (by norm_num) (by norm_num)
  let q₁₂ : EuclideanCube 1 2 := mkCube12 (1 / 2) 1 (by norm_num) (by norm_num) zero_le_one le_rfl
  let q₂₂ : EuclideanCube 1 2 := mkCube12 1 1 zero_le_one le_rfl zero_le_one le_rfl
  let S₁ : Set (EuclideanCube 1 2) :=
    gridSetSeq zero_lt_one boundaryGridCounterGIFS (fun _ ↦ 2) (fun _ ↦ Nat.zero_lt_two)
      boundaryGridCounterSeed 1
  have hp₀ : p₀ ∈ boundaryGridCounterSeed := by
    rw [boundaryGridCounterSeed_def]
    exact Set.mem_insert _ _
  have hp₁ : p₁ ∈ boundaryGridCounterSeed := by
    rw [boundaryGridCounterSeed_def]
    exact Set.mem_insert_of_mem _ rfl
  have hmem_of : ∀ (i : Fin 2) (u₀ u₁ : EuclideanCube 1 2) (q : EuclideanCube 1 2),
      u₀ ∈ boundaryGridCounterSeed → u₁ ∈ boundaryGridCounterSeed →
      (∀ j : Fin 2,
        (gridQuantize zero_lt_one Nat.zero_lt_two (boundaryGridCounterGIFS i ![u₀, u₁]) :
          EuclideanSpace ℝ (Fin 2)) j = (q : EuclideanSpace ℝ (Fin 2)) j) →
      q ∈ S₁ := by
    intro i u₀ u₁ q hu₀ hu₁ hcoord
    refine ⟨boundaryGridCounterGIFS i ![u₀, u₁], ?_, ?_⟩
    · exact (mem_diagUnionMap_iff _ _ _).mpr
        ⟨i, ![u₀, u₁], fun r ↦ by fin_cases r <;> simpa, rfl⟩
    · exact Subtype.ext (PiLp.ext hcoord)
  have hfl0 : ⌊(0 : ℝ)⌋ = 0 := by norm_num
  have hfl43 : ⌊(4 / 3 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfl2 : ⌊(2 : ℝ)⌋ = 2 := by norm_num
  have hq₀₀ : q₀₀ ∈ S₁ := hmem_of 0 p₀ p₀ q₀₀ hp₀ hp₀ fun j ↦ by
    fin_cases j <;>
      simp [coe_gridQuantize, gridQuantizeVec_apply, boundaryGridCounterGIFS_def, p₀, q₀₀,
        mkCube12, hfl0]
  have hq₁₁ : q₁₁ ∈ S₁ := hmem_of 1 p₀ p₀ q₁₁ hp₀ hp₀ fun j ↦ by
    fin_cases j <;>
      · simp only [coe_gridQuantize, gridQuantizeVec_apply, boundaryGridCounterGIFS_def, p₀, q₁₁,
          mkCube12, Fin.val_one, Nat.cast_one]
        norm_num [hfl43]
  have hq₂₁ : q₂₁ ∈ S₁ := hmem_of 1 p₁ p₀ q₂₁ hp₁ hp₀ fun j ↦ by
    fin_cases j
    · simp only [coe_gridQuantize, gridQuantizeVec_apply, boundaryGridCounterGIFS_def, p₁, q₂₁,
        mkCube12, PiLp.toLp_apply, Fin.val_one, Nat.cast_one]
      norm_num [hfl2]
    · simp only [coe_gridQuantize, gridQuantizeVec_apply, boundaryGridCounterGIFS_def, p₀, q₂₁,
        mkCube12, Fin.val_one, Nat.cast_one]
      norm_num [hfl43]
  have hq₁₂ : q₁₂ ∈ S₁ := hmem_of 1 p₀ p₁ q₁₂ hp₀ hp₁ fun j ↦ by
    fin_cases j
    · simp only [coe_gridQuantize, gridQuantizeVec_apply, boundaryGridCounterGIFS_def, p₀, q₁₂,
        mkCube12, Fin.val_one, Nat.cast_one]
      norm_num [hfl43]
    · simp only [coe_gridQuantize, gridQuantizeVec_apply, boundaryGridCounterGIFS_def, p₁, q₁₂,
        mkCube12, PiLp.toLp_apply, Fin.val_one, Nat.cast_one]
      norm_num [hfl2]
  have hq₂₂ : q₂₂ ∈ S₁ := hmem_of 1 p₁ p₁ q₂₂ hp₁ hp₁ fun j ↦ by
    fin_cases j <;>
      · simp only [coe_gridQuantize, gridQuantizeVec_apply, boundaryGridCounterGIFS_def, p₁, q₂₂,
          mkCube12, PiLp.toLp_apply, Fin.val_one, Nat.cast_one]
        norm_num [hfl2]
  let W : Set (EuclideanCube 1 2) := {q₀₀, q₁₁, q₂₁, q₁₂, q₂₂}
  have hW_sub : W ⊆ S₁ := by
    rintro x (rfl | rfl | rfl | rfl | rfl)
    exacts [hq₀₀, hq₁₁, hq₂₁, hq₁₂, hq₂₂]
  have hne_coord : ∀ {a b : EuclideanCube 1 2},
      ((a : EuclideanSpace ℝ (Fin 2)) 0 ≠ (b : EuclideanSpace ℝ (Fin 2)) 0 ∨
        (a : EuclideanSpace ℝ (Fin 2)) 1 ≠ (b : EuclideanSpace ℝ (Fin 2)) 1) → a ≠ b := by
    rintro a b (h0 | h1) hab
    · exact h0 (congr_arg (fun z : EuclideanCube 1 2 ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) hab)
    · exact h1 (congr_arg (fun z : EuclideanCube 1 2 ↦ (z : EuclideanSpace ℝ (Fin 2)) 1) hab)
  have hW_card : W.ncard = 5 := by
    dsimp [W]
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair]
    · exact hne_coord (Or.inl (by simp [q₁₂, q₂₂, mkCube12]))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      push Not
      exact ⟨hne_coord (Or.inl (by simp [q₂₁, q₁₂, mkCube12])),
        hne_coord (Or.inr (by simp [q₂₁, q₂₂, mkCube12]))⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      push Not
      exact ⟨hne_coord (Or.inl (by simp [q₁₁, q₂₁, mkCube12])),
        hne_coord (Or.inr (by simp [q₁₁, q₁₂, mkCube12])),
        hne_coord (Or.inl (by simp [q₁₁, q₂₂, mkCube12]))⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      push Not
      exact ⟨hne_coord (Or.inl (by simp [q₀₀, q₁₁, mkCube12])),
        hne_coord (Or.inl (by simp [q₀₀, q₂₁, mkCube12])),
        hne_coord (Or.inl (by simp [q₀₀, q₁₂, mkCube12])),
        hne_coord (Or.inl (by simp [q₀₀, q₂₂, mkCube12]))⟩
  have hS₁_fin : S₁.Finite :=
    finite_gridSetSeq zero_lt_one boundaryGridCounterGIFS (fun _ ↦ 2) (fun _ ↦ Nat.zero_lt_two)
      finite_boundaryGridCounterSeed 1
  have hle : 5 ≤ S₁.ncard := hW_card ▸ Set.ncard_le_ncard hW_sub hS₁_fin
  dsimp only [S₁] at hle
  omega

/-- Counterexample to the unshifted step-evaluation bound $L |\tilde{A}_k|^p \le L n_k^{pM}$ on
$[0, 1]^2$: for `Papers.arxiv_1905_09725.boundaryGridCounterGIFS` with $n_k = 2$, $2 \cdot 2^{2
\cdot 2} <
2 |\tilde{A}_1|^2$. -/
theorem stepEvaluations_boundaryGridCounterGIFS_gt :
    2 * 2 ^ (2 * 2) <
      2 * (gridSetSeq zero_lt_one boundaryGridCounterGIFS (fun _ ↦ 2) (fun _ ↦ Nat.zero_lt_two)
        boundaryGridCounterSeed 1).ncard ^ 2 := by
  have h5 : 5 ≤ (gridSetSeq zero_lt_one boundaryGridCounterGIFS (fun _ ↦ 2)
      (fun _ ↦ Nat.zero_lt_two) boundaryGridCounterSeed 1).ncard :=
    ncard_gridSetSeq_boundaryGridCounterGIFS_gt
  calc 2 * 2 ^ (2 * 2)
      < 2 * 5 ^ 2 := by decide
    _ ≤ 2 * (gridSetSeq zero_lt_one boundaryGridCounterGIFS (fun _ ↦ 2)
          (fun _ ↦ Nat.zero_lt_two) boundaryGridCounterSeed 1).ncard ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h5 2)

end BoundaryCounterexample

/-! ### Grid Hausdorff Error Propagation and Constructive Integer-Rounded Convergence -/

section GridConvergence

open Set TopologicalSpace

/-- Single-step discretization Hausdorff bound
$h(\tilde{A}_k, \mathcal{G}_{\mathcal{F}}(\tilde{A}_{k-1})) \le \frac{D\sqrt{M}}{n_k}$ for
$k \ge 1$. -/
theorem dist_gridCompacts_diagFractalOp_le {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M} (hf : IsHyperbolicGIFS f)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite)
    (hne : K₀.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    dist (gridCompacts hD f n hn hfin hne k)
      (diagFractalOp hf (gridCompacts hD f n hn hfin hne (k - 1))) ≤
      gridStepError D M (n k) := by
  cases k with
  | zero => omega
  | succ m =>
    have hcoe :
        (gridCompacts hD f n hn hfin hne (m + 1) : Set (EuclideanCube D M)) =
          gridQuantize hD (hn (m + 1)) ''
            (diagFractalOp hf (gridCompacts hD f n hn hfin hne m) : Set (EuclideanCube D M)) := by
      rw [coe_gridCompacts, gridSetSeq_succ, coe_diagFractalOp, coe_gridCompacts, diagUnionMap_def]
    exact dist_nonemptyCompacts_of_coe_eq_image_le hcoe
      (gridStepError_nonneg hD.le M (n (m + 1)))
      fun y _ ↦ dist_gridQuantize_le hD (hn (m + 1)) y

/-- Strict single-step discretization Hausdorff bound
$h(\tilde{A}_k, \mathcal{G}_{\mathcal{F}}(\tilde{A}_{k-1})) < \frac{D\sqrt{M}}{n_k}$ when
$M > 0$ and $k \ge 1$. -/
theorem dist_gridCompacts_diagFractalOp_lt {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (hM : 0 < M) {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hf : IsHyperbolicGIFS f) (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)}
    (hfin : K₀.Finite) (hne : K₀.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    dist (gridCompacts hD f n hn hfin hne k)
      (diagFractalOp hf (gridCompacts hD f n hn hfin hne (k - 1))) <
      gridStepError D M (n k) := by
  cases k with
  | zero => omega
  | succ m =>
    have hcoe_diag :
        (diagFractalOp hf (gridCompacts hD f n hn hfin hne m) : Set (EuclideanCube D M)) =
          diagUnionMap f (gridSetSeq hD f n hn K₀ m) := by
      rw [coe_diagFractalOp, coe_gridCompacts, diagUnionMap_def]
    have hcoe :
        (gridCompacts hD f n hn hfin hne (m + 1) : Set (EuclideanCube D M)) =
          gridQuantize hD (hn (m + 1)) ''
            (diagFractalOp hf (gridCompacts hD f n hn hfin hne m) : Set (EuclideanCube D M)) := by
      rw [coe_gridCompacts, gridSetSeq_succ, hcoe_diag]
    have hfin_diag :
        (diagFractalOp hf (gridCompacts hD f n hn hfin hne m) :
          Set (EuclideanCube D M)).Finite := by
      rw [hcoe_diag]
      exact finite_diagUnionMap f (finite_gridSetSeq hD f n hn hfin m)
    exact dist_nonemptyCompacts_of_coe_eq_image_lt hcoe hfin_diag
      fun y _ ↦ dist_gridQuantize_lt hD (hn (m + 1)) hM y

/-- Initial Hausdorff distance bound $h(\tilde{A}_0, A_{\mathcal{F}}) \le D\sqrt{M}$ on
`Papers.arxiv_1905_09725.EuclideanCube D M`. -/
theorem dist_gridCompacts_zero_cubeAttractor_le {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M} (hf : IsHyperbolicGIFS f)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite)
    (hne : K₀.Nonempty) :
    dist (gridCompacts hD f n hn hfin hne 0) (cubeAttractor hD.le hf) ≤ D * Real.sqrt M :=
  dist_nonemptyCompacts_euclideanCube_le hD.le _ _

/-- Initial Hausdorff distance bound $h(\tilde{A}_0, A_{\mathcal{F}}) \le
\mathrm{diam}([0, D]^M)$ on `Papers.arxiv_1905_09725.EuclideanCube D M`. -/
theorem dist_gridCompacts_zero_cubeAttractor_le_diam {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M} (hf : IsHyperbolicGIFS f)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite)
    (hne : K₀.Nonempty) :
    dist (gridCompacts hD f n hn hfin hne 0) (cubeAttractor hD.le hf) ≤
      Metric.diam (euclideanCube D M) := by
  rw [diam_euclideanCube hD.le M]
  exact dist_gridCompacts_zero_cubeAttractor_le hD hf n hn hfin hne

/-- One-step contraction-discretization inequality
$h(\tilde{A}_k, A_{\mathcal{F}}) \le \varepsilon_k + C h(\tilde{A}_{k-1}, A_{\mathcal{F}})$ for
$k \ge 1$. -/
theorem dist_gridCompacts_cubeAttractor_step_le {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    {C : ℝ≥0} {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hC : IsHyperbolicGIFSWith C f) (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty) {k : ℕ}
    (hk : 1 ≤ k) :
    dist (gridCompacts hD f n hn hfin hne k) (cubeAttractor hD.le hC.isHyperbolicGIFS) ≤
      gridStepError D M (n k) +
        (C : ℝ) * dist (gridCompacts hD f n hn hfin hne (k - 1))
          (cubeAttractor hD.le hC.isHyperbolicGIFS) := by
  let A := cubeAttractor hD.le hC.isHyperbolicGIFS
  let G := diagFractalOp hC.isHyperbolicGIFS
  have hfp : G A = A := diagFractalOp_cubeAttractor hD.le hC.isHyperbolicGIFS
  calc dist (gridCompacts hD f n hn hfin hne k) A
      ≤ dist (gridCompacts hD f n hn hfin hne k)
          (G (gridCompacts hD f n hn hfin hne (k - 1))) +
          dist (G (gridCompacts hD f n hn hfin hne (k - 1))) A :=
        dist_triangle _ _ _
    _ = dist (gridCompacts hD f n hn hfin hne k)
          (G (gridCompacts hD f n hn hfin hne (k - 1))) +
          dist (G (gridCompacts hD f n hn hfin hne (k - 1))) (G A) := by
        rw [hfp]
    _ ≤ gridStepError D M (n k) +
          (C : ℝ) * dist (gridCompacts hD f n hn hfin hne (k - 1)) A :=
        add_le_add (dist_gridCompacts_diagFractalOp_le hD hC.isHyperbolicGIFS n hn hfin hne hk)
          ((lipschitzWith_diagFractalOp hC).dist_le_mul _ _)

/-- Telescoped Hausdorff error bound
$h(\tilde{A}_N, A_{\mathcal{F}}) \le \sum_{k=1}^N C^{N-k} \varepsilon_k + C^N h(\tilde{A}_0,
A_{\mathcal{F}})$ retaining the exact initial distance $h(\tilde{A}_0, A_{\mathcal{F}})$. -/
theorem dist_gridCompacts_cubeAttractor_le_sum_init {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    {C : ℝ≥0} {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hC : IsHyperbolicGIFSWith C f) (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty) (N : ℕ) :
    dist (gridCompacts hD f n hn hfin hne N) (cubeAttractor hD.le hC.isHyperbolicGIFS) ≤
      (∑ k ∈ Finset.Icc 1 N, (C : ℝ) ^ (N - k) * gridStepError D M (n k)) +
        (C : ℝ) ^ N * dist (gridCompacts hD f n hn hfin hne 0)
          (cubeAttractor hD.le hC.isHyperbolicGIFS) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hstep :=
      dist_gridCompacts_cubeAttractor_step_le hD hC n hn hfin hne (by omega : 1 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hstep
    have hmul := mul_le_mul_of_nonneg_left ih C.coe_nonneg
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self, pow_zero, one_mul]
    have hsum :
        ∑ k ∈ Finset.Icc 1 m, (C : ℝ) ^ (m + 1 - k) * gridStepError D M (n k) =
          (C : ℝ) * ∑ k ∈ Finset.Icc 1 m, (C : ℝ) ^ (m - k) * gridStepError D M (n k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsum, pow_succ]
    linarith

/-- Cumulative Hausdorff error bound
$h(\tilde{A}_N, A_{\mathcal{F}}) \le \sum_{k=1}^N C^{N-k} \varepsilon_k + C^N D\sqrt{M}$ via
`Papers.arxiv_1905_09725.gridConstraintLHS`. -/
theorem dist_gridCompacts_cubeAttractor_le {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    {C : ℝ≥0} {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hC : IsHyperbolicGIFSWith C f) (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty) (N : ℕ) :
    dist (gridCompacts hD f n hn hfin hne N) (cubeAttractor hD.le hC.isHyperbolicGIFS) ≤
      gridConstraintLHS (C : ℝ) D M N (fun k ↦ gridStepError D M (n k)) :=
  gridErrorRecurrence_le_gridConstraintLHS C.coe_nonneg M N
    (dist_gridCompacts_zero_cubeAttractor_le hD hC.isHyperbolicGIFS n hn hfin hne)
    fun k hk ↦
      dist_gridCompacts_cubeAttractor_step_le (k := k) hD hC n hn hfin hne (Finset.mem_Icc.mp hk).1

/-- Strict cumulative Hausdorff error bound
$h(\tilde{A}_N, A_{\mathcal{F}}) < \sum_{k=1}^N C^{N-k} \varepsilon_k + C^N D\sqrt{M}$ when
$M > 0$ and $N \ge 1$. -/
theorem dist_gridCompacts_cubeAttractor_lt {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (hM : 0 < M) {C : ℝ≥0} {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hC : IsHyperbolicGIFSWith C f) (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty) {N : ℕ}
    (hN : 1 ≤ N) :
    dist (gridCompacts hD f n hn hfin hne N) (cubeAttractor hD.le hC.isHyperbolicGIFS) <
      gridConstraintLHS (C : ℝ) D M N (fun k ↦ gridStepError D M (n k)) := by
  cases N with
  | zero => omega
  | succ m =>
    let A := cubeAttractor hD.le hC.isHyperbolicGIFS
    let G := diagFractalOp hC.isHyperbolicGIFS
    have hfp : G A = A := diagFractalOp_cubeAttractor hD.le hC.isHyperbolicGIFS
    have hlt :
        dist (gridCompacts hD f n hn hfin hne (m + 1)) (G (gridCompacts hD f n hn hfin hne m)) <
          gridStepError D M (n (m + 1)) := by
      simpa using dist_gridCompacts_diagFractalOp_lt hD hM hC.isHyperbolicGIFS n hn hfin hne
        (by omega : 1 ≤ m + 1)
    have hprev := dist_gridCompacts_cubeAttractor_le hD hC n hn hfin hne m
    rw [gridConstraintLHS_succ_eq]
    calc dist (gridCompacts hD f n hn hfin hne (m + 1)) A
        ≤ dist (gridCompacts hD f n hn hfin hne (m + 1))
            (G (gridCompacts hD f n hn hfin hne m)) +
            dist (G (gridCompacts hD f n hn hfin hne m)) A :=
          dist_triangle _ _ _
      _ = dist (gridCompacts hD f n hn hfin hne (m + 1))
            (G (gridCompacts hD f n hn hfin hne m)) +
            dist (G (gridCompacts hD f n hn hfin hne m)) (G A) := by
          rw [hfp]
      _ < gridStepError D M (n (m + 1)) +
            (C : ℝ) * dist (gridCompacts hD f n hn hfin hne m) A :=
          add_lt_add_of_lt_of_le hlt ((lipschitzWith_diagFractalOp hC).dist_le_mul _ _)
      _ ≤ gridStepError D M (n (m + 1)) +
            (C : ℝ) * gridConstraintLHS (C : ℝ) D M m (fun k ↦ gridStepError D M (n k)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hprev C.coe_nonneg)

/-- End-to-end constructive accuracy guarantee: running the Euclidean grid algorithm for
`N = Papers.arxiv_1905_09725.optIntSteps C D M p ε` steps with integer subdivisions
`n_k = Papers.arxiv_1905_09725.optIntSubdiv C D M p ε k` approximates
`Papers.arxiv_1905_09725.cubeAttractor` within strict
Hausdorff error $h(\tilde{A}_N, A_{\mathcal{F}}) < \varepsilon$ whenever $0 < \varepsilon <
D\sqrt{M}$. -/
theorem dist_gridCompacts_optIntSteps_lt {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (hM : 0 < M) (hp : 0 < p) {C : ℝ≥0}
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hC : IsHyperbolicGIFSWith C f) (hC0 : 0 < (C : ℝ))
    {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hεD : ε < D * Real.sqrt M) :
    dist (gridCompacts hD f (optIntSubdiv (C : ℝ) D M p ε) (optIntSubdiv_pos (C : ℝ) D M p ε)
      hfin hne (optIntSteps (C : ℝ) D M p ε)) (cubeAttractor hD.le hC.isHyperbolicGIFS) < ε := by
  have hC1 : (C : ℝ) < 1 := by exact_mod_cast hC.lt_one
  have hle :=
    dist_gridCompacts_cubeAttractor_le hD hC (optIntSubdiv (C : ℝ) D M p ε)
      (optIntSubdiv_pos (C : ℝ) D M p ε) hfin hne (optIntSteps (C : ℝ) D M p ε)
  have hstep_eq :
      (fun k ↦ gridStepError D M (optIntSubdiv (C : ℝ) D M p ε k)) =
        fun k ↦ D * Real.sqrt M / (optIntSubdiv (C : ℝ) D M p ε k : ℝ) :=
    funext fun k ↦ gridStepError_def D M _
  rw [hstep_eq] at hle
  exact hle.trans_lt (gridConstraintLHS_optIntSubdiv_lt hD hM hp hC0 hC1 hε0 hεD)

end GridConvergence

/-! ### Nearest-Integer Improved Grid Algorithm and Quadratic Schedule `n_k = k^2` -/

section ImprovedGridAndQuadraticSchedule

open Set TopologicalSpace

/-- Nearest-integer Euclidean grid set sequence defined by $\tilde{A}_0^{\mathrm{imp}} = K_0$ and
$\tilde{A}_{k+1}^{\mathrm{imp}} = \mathrm{improvedGridQuantize}_{n_{k+1}}(\mathcal{G}_f(
\tilde{A}_k^{\mathrm{imp}}))$. -/
@[expose]
noncomputable def improvedGridSetSeq {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) : ℕ → Set (EuclideanCube D M)
  | 0 => K₀
  | k + 1 =>
    improvedGridQuantize hD (hn (k + 1)) '' diagUnionMap f (improvedGridSetSeq hD f n hn K₀ k)

/-- Unfolding identity for `Papers.arxiv_1905_09725.improvedGridSetSeq`. -/
lemma improvedGridSetSeq_def {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) (k : ℕ) :
    improvedGridSetSeq hD f n hn K₀ k =
      match k with
      | 0 => K₀
      | m + 1 =>
        improvedGridQuantize hD (hn (m + 1)) ''
          diagUnionMap f (improvedGridSetSeq hD f n hn K₀ m) := by
  cases k <;> rfl

@[simp, grind =]
lemma improvedGridSetSeq_zero {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) :
    improvedGridSetSeq hD f n hn K₀ 0 = K₀ :=
  rfl

@[simp, grind =]
lemma improvedGridSetSeq_succ {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) (K₀ : Set (EuclideanCube D M)) (k : ℕ) :
    improvedGridSetSeq hD f n hn K₀ (k + 1) =
      improvedGridQuantize hD (hn (k + 1)) ''
        diagUnionMap f (improvedGridSetSeq hD f n hn K₀ k) :=
  rfl

/-- Every iterate `Papers.arxiv_1905_09725.improvedGridSetSeq hD f n hn K₀ k` is finite when $K_0$
is finite. -/
theorem finite_improvedGridSetSeq {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (k : ℕ) :
    (improvedGridSetSeq hD f n hn K₀ k).Finite := by
  induction k with
  | zero => exact hfin
  | succ k ih =>
    rw [improvedGridSetSeq_succ]
    exact (finite_diagUnionMap f ih).image _

/-- Every iterate `Papers.arxiv_1905_09725.improvedGridSetSeq hD f n hn K₀ k` is nonempty when $L
\ge 1$ and $K_0$
is nonempty. -/
theorem nonempty_improvedGridSetSeq {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hne : K₀.Nonempty) (k : ℕ) :
    (improvedGridSetSeq hD f n hn K₀ k).Nonempty := by
  induction k with
  | zero => exact hne
  | succ k ih =>
    rw [improvedGridSetSeq_succ]
    exact (nonempty_diagUnionMap f ih).image _

/-- Nearest-integer Euclidean grid iterates bundled in
`TopologicalSpace.NonemptyCompacts (EuclideanCube D M)`. -/
@[expose]
noncomputable def improvedGridCompacts {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty)
    (k : ℕ) : NonemptyCompacts (EuclideanCube D M) :=
  finiteToCompacts (finite_improvedGridSetSeq hD f n hn hfin k)
    (nonempty_improvedGridSetSeq hD f n hn hne k)

/-- Unfolding identity for `Papers.arxiv_1905_09725.improvedGridCompacts`. -/
lemma improvedGridCompacts_def {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty)
    (k : ℕ) :
    improvedGridCompacts hD f n hn hfin hne k =
      finiteToCompacts (finite_improvedGridSetSeq hD f n hn hfin k)
        (nonempty_improvedGridSetSeq hD f n hn hne k) :=
  rfl

@[simp, norm_cast, grind =]
lemma coe_improvedGridCompacts {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty)
    (k : ℕ) :
    (improvedGridCompacts hD f n hn hfin hne k : Set (EuclideanCube D M)) =
      improvedGridSetSeq hD f n hn K₀ k :=
  rfl

@[simp, grind =]
lemma mem_improvedGridCompacts_iff {D : ℝ} {hD : 0 < D} {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M} {n : ℕ → ℕ}
    {hn : ∀ k, 0 < n k} {K₀ : Set (EuclideanCube D M)} {hfin : K₀.Finite} {hne : K₀.Nonempty}
    {k : ℕ} {x : EuclideanCube D M} :
    x ∈ improvedGridCompacts hD f n hn hfin hne k ↔ x ∈ improvedGridSetSeq hD f n hn K₀ k :=
  Iff.rfl

@[simp]
lemma improvedGridCompacts_zero {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M) (n : ℕ → ℕ)
    (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty) :
    improvedGridCompacts hD f n hn hfin hne 0 = finiteToCompacts hfin hne :=
  rfl

/-- Halved single-step discretization Hausdorff bound
$h(\tilde{A}_k^{\mathrm{imp}}, \mathcal{G}_{\mathcal{F}}(\tilde{A}_{k-1}^{\mathrm{imp}})) \le
\frac{D\sqrt{M}}{2 n_k}$ for the nearest-integer grid algorithm ($k \ge 1$). -/
theorem dist_improvedGridCompacts_diagFractalOp_le {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M} (hf : IsHyperbolicGIFS f)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite)
    (hne : K₀.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    dist (improvedGridCompacts hD f n hn hfin hne k)
      (diagFractalOp hf (improvedGridCompacts hD f n hn hfin hne (k - 1))) ≤
      gridStepError D M (n k) / 2 := by
  cases k with
  | zero => omega
  | succ m =>
    have hcoe :
        (improvedGridCompacts hD f n hn hfin hne (m + 1) : Set (EuclideanCube D M)) =
          improvedGridQuantize hD (hn (m + 1)) ''
            (diagFractalOp hf (improvedGridCompacts hD f n hn hfin hne m) :
              Set (EuclideanCube D M)) := by
      rw [coe_improvedGridCompacts, improvedGridSetSeq_succ, coe_diagFractalOp,
        coe_improvedGridCompacts, diagUnionMap_def]
    exact dist_nonemptyCompacts_of_coe_eq_image_le hcoe
      (div_nonneg (gridStepError_nonneg hD.le M (n (m + 1))) zero_le_two)
      fun y _ ↦ dist_improvedGridQuantize_le hD (hn (m + 1)) y

/-- One-step Hausdorff error bound
$h(\tilde{A}_k^{\mathrm{imp}}, A_{\mathcal{F}}) \le \frac{\varepsilon_k}{2} + C
h(\tilde{A}_{k-1}^{\mathrm{imp}}, A_{\mathcal{F}})$ for the nearest-integer grid algorithm
($k \ge 1$). -/
theorem dist_improvedGridCompacts_cubeAttractor_step_le {D : ℝ} (hD : 0 < D) {M L p : ℕ}
    [NeZero L] {C : ℝ≥0} {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hC : IsHyperbolicGIFSWith C f) (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty) {k : ℕ}
    (hk : 1 ≤ k) :
    dist (improvedGridCompacts hD f n hn hfin hne k) (cubeAttractor hD.le hC.isHyperbolicGIFS) ≤
      gridStepError D M (n k) / 2 +
        (C : ℝ) * dist (improvedGridCompacts hD f n hn hfin hne (k - 1))
          (cubeAttractor hD.le hC.isHyperbolicGIFS) := by
  let A := cubeAttractor hD.le hC.isHyperbolicGIFS
  let G := diagFractalOp hC.isHyperbolicGIFS
  have hfp : G A = A := diagFractalOp_cubeAttractor hD.le hC.isHyperbolicGIFS
  calc dist (improvedGridCompacts hD f n hn hfin hne k) A
      ≤ dist (improvedGridCompacts hD f n hn hfin hne k)
          (G (improvedGridCompacts hD f n hn hfin hne (k - 1))) +
          dist (G (improvedGridCompacts hD f n hn hfin hne (k - 1))) A :=
        dist_triangle _ _ _
    _ = dist (improvedGridCompacts hD f n hn hfin hne k)
          (G (improvedGridCompacts hD f n hn hfin hne (k - 1))) +
          dist (G (improvedGridCompacts hD f n hn hfin hne (k - 1))) (G A) := by
        rw [hfp]
    _ ≤ gridStepError D M (n k) / 2 +
          (C : ℝ) * dist (improvedGridCompacts hD f n hn hfin hne (k - 1)) A :=
        add_le_add
          (dist_improvedGridCompacts_diagFractalOp_le hD hC.isHyperbolicGIFS n hn hfin hne hk)
          ((lipschitzWith_diagFractalOp hC).dist_le_mul _ _)

/-- Cumulative Hausdorff error bound
$h(\tilde{A}_N^{\mathrm{imp}}, A_{\mathcal{F}}) \le \sum_{k=1}^N C^{N-k} \frac{\varepsilon_k}{2} +
C^N D\sqrt{M}$ for the nearest-integer grid algorithm. -/
theorem dist_improvedGridCompacts_cubeAttractor_le {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    {C : ℝ≥0} {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hC : IsHyperbolicGIFSWith C f) (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite) (hne : K₀.Nonempty) (N : ℕ) :
    dist (improvedGridCompacts hD f n hn hfin hne N) (cubeAttractor hD.le hC.isHyperbolicGIFS) ≤
      gridConstraintLHS (C : ℝ) D M N (fun k ↦ gridStepError D M (n k) / 2) :=
  gridErrorRecurrence_le_gridConstraintLHS C.coe_nonneg M N
    (dist_nonemptyCompacts_euclideanCube_le hD.le _ _)
    fun k hk ↦ dist_improvedGridCompacts_cubeAttractor_step_le (k := k) hD hC n hn hfin hne
      (Finset.mem_Icc.mp hk).1

/-- Quadratic grid subdivision schedule $n_k = \max(k, 1)^2$, satisfying $n_k = k^2$ for all
$k \ge 1$ and $n_k > 0$ for all $k \in \mathbb{N}$. -/
@[expose]
def quadSubdiv (k : ℕ) : ℕ :=
  max k 1 ^ 2

/-- Unfolding identity for `Papers.arxiv_1905_09725.quadSubdiv`. -/
lemma quadSubdiv_def (k : ℕ) :
    quadSubdiv k = max k 1 ^ 2 :=
  rfl

/-- `Papers.arxiv_1905_09725.quadSubdiv k` is strictly positive for every $k \in \mathbb{N}$. -/
@[simp]
theorem quadSubdiv_pos (k : ℕ) : 0 < quadSubdiv k := by
  rw [quadSubdiv_def]
  exact Nat.pow_pos (lt_max_of_lt_right Nat.zero_lt_one)

/-- For $k \ge 1$, `Papers.arxiv_1905_09725.quadSubdiv k` equals $k^2$. -/
theorem quadSubdiv_eq_sq {k : ℕ} (hk : 1 ≤ k) : quadSubdiv k = k ^ 2 := by
  rw [quadSubdiv_def, max_eq_left hk]

/-- Reindexed closed-form expression for `Papers.arxiv_1905_09725.gridConstraintLHS` under the
quadratic
subdivision schedule `Papers.arxiv_1905_09725.quadSubdiv`. -/
theorem gridConstraintLHS_quadSubdiv_eq (C D : ℝ) (M N : ℕ) :
    gridConstraintLHS C D M N (fun k ↦ gridStepError D M (quadSubdiv k)) =
      D * Real.sqrt M *
        ((∑ j ∈ Finset.range N, C ^ j * (1 / ((N - j : ℕ) : ℝ) ^ 2)) + C ^ N) := by
  rw [gridConstraintLHS_def]
  have hsum :
      ∑ k ∈ Finset.Icc 1 N, C ^ (N - k) * gridStepError D M (quadSubdiv k) =
        D * Real.sqrt M * ∑ j ∈ Finset.range N, C ^ j * (1 / ((N - j : ℕ) : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ ≤ N := (Finset.mem_Icc.mp hk₁).2
      have h2 : k₂ ≤ N := (Finset.mem_Icc.mp hk₂).2
      omega
    · intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      exact ⟨N - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      have hsub : N - (N - k) = k := by omega
      rw [hsub, quadSubdiv_eq_sq hk1, gridStepError_def, Nat.cast_pow]
      ring
  rw [hsum]
  ring

/-- Strict Hausdorff error bound for the grid algorithm under the quadratic subdivision schedule
$n_k = k^2$ ($M > 0$, $N \ge 1$):
$h(\tilde{A}_N, A_{\mathcal{F}}) < D\sqrt{M}\bigl(\sum_{j=0}^{N-1} C^j \frac{1}{(N-j)^2} +
C^N\bigr)$. -/
theorem dist_gridCompacts_quadSubdiv_lt {D : ℝ} (hD : 0 < D) {M L p : ℕ} [NeZero L]
    (hM : 0 < M) {C : ℝ≥0} {f : Fin L → (Fin p → EuclideanCube D M) → EuclideanCube D M}
    (hC : IsHyperbolicGIFSWith C f) {K₀ : Set (EuclideanCube D M)} (hfin : K₀.Finite)
    (hne : K₀.Nonempty) {N : ℕ} (hN : 1 ≤ N) :
    dist (gridCompacts hD f quadSubdiv quadSubdiv_pos hfin hne N)
      (cubeAttractor hD.le hC.isHyperbolicGIFS) <
      D * Real.sqrt M *
        ((∑ j ∈ Finset.range N, (C : ℝ) ^ j * (1 / ((N - j : ℕ) : ℝ) ^ 2)) + (C : ℝ) ^ N) := by
  rw [← gridConstraintLHS_quadSubdiv_eq (C : ℝ) D M N]
  exact dist_gridCompacts_cubeAttractor_lt hD hM hC quadSubdiv quadSubdiv_pos hfin hne hN

end ImprovedGridAndQuadraticSchedule

end Papers.arxiv_1905_09725
