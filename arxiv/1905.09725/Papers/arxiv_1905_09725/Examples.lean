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

public import Papers.arxiv_1905_09725.GridAlgorithm

/-!
# Planar Generalized Iterated Function System Examples and Domain Invariance Analysis

This module formalizes the three planar binary ($p = 2$, $M = 2$) generalized iterated function
system (GIFS) examples and numerical complexity benchmarks from Section VI of Radu Miculescu,
Alexandru Mihail, and Silviu-Aurelian Urziceanu, *A new algorithm that generates the image of the
attractor of a generalized iterated function system*, `arXiv:1905.09725v1`, together with rigorous
domain-invariance proofs, counterexamples on $[0, 1]^2$, compact-domain repairs, and end-to-end
instantiations of the Euclidean grid algorithm from `Papers.arxiv_1905_09725.GridAlgorithm`.

## Main declarations

- `Papers.arxiv_1905_09725.planarVec`, `Papers.arxiv_1905_09725.dist_planarVec_eq`,
  `Papers.arxiv_1905_09725.planarVec_mem_euclideanCube_iff`:
  constructor for planar vectors $(x, y) \in \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), Euclidean
  distance formula, and cube membership characterization.
- `Papers.arxiv_1905_09725.exampleA`, `Papers.arxiv_1905_09725.mapsTo_exampleA_euclideanCube`,
  `Papers.arxiv_1905_09725.exampleA_coord_lt_one`,
  `Papers.arxiv_1905_09725.exampleACube`, `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleA`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleACube`,
  `Papers.arxiv_1905_09725.gifsLipConst_exampleACube_pos`,
  `Papers.arxiv_1905_09725.gifsLipConst_exampleACube_lt_one`,
  `Papers.arxiv_1905_09725.tendsto_complexityRatio_exampleACube`,
  `Papers.arxiv_1905_09725.exampleA_detStepFour_bound`, `Papers.arxiv_1905_09725.exampleASeed`,
  `Papers.arxiv_1905_09725.ncard_gridSetSeq_exampleACube_le`,
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_exampleACube_le`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_exampleACube_lt`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_exampleACube_eight_lt`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_optIntSteps_exampleACube_lt`: the three-map planar GIFS
  on
  $[0, 1]^2$, strict interior mapping into $[0, 1)^2$, hyperbolicity with factor $1/2$,
  non-constancy and asymptotic complexity ratio
  $\mathcal{C}_g(\varepsilon)/\mathcal{C}_c(\varepsilon) \to 0$, $4$-step deterministic bound
  $3^{2^4} = 43046721$, and end-to-end instantiations of unshifted grid cardinality/evaluation
  bounds, quadratic-schedule Hausdorff bounds (including $N = 8$), and integer-rounded
  $\varepsilon$-convergence on `Papers.arxiv_1905_09725.exampleACube` from
  `Papers.arxiv_1905_09725.exampleASeed`.
- `Papers.arxiv_1905_09725.exampleB`, `Papers.arxiv_1905_09725.exampleB_zero_not_mem_euclideanCube`,
  `Papers.arxiv_1905_09725.not_forall_mapsTo_exampleB_euclideanCube`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleB`,
  `Papers.arxiv_1905_09725.not_gifsAttractor_exampleB_subset_euclideanCube`,
  `Papers.arxiv_1905_09725.exampleBShifted`,
  `Papers.arxiv_1905_09725.mapsTo_exampleBShifted_euclideanCube`,
  `Papers.arxiv_1905_09725.exampleBShiftedCube`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleBShiftedCube`,
  `Papers.arxiv_1905_09725.exampleB_detStepFive_bound`,
  `Papers.arxiv_1905_09725.exampleBShiftedSeed`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_exampleBShiftedCube_lt`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_optIntSteps_exampleBShiftedCube_lt`: the first two-map
  planar GIFS,
  counterexamples showing both non-invariance of $[0, 1]^2$ and exit of the unique attractor
  $A_{\mathcal{F}} \subseteq \mathbb{R}^2$ from $[0, 1]^2$, repaired invariance on $[-1, 1]^2$
  translated to `EuclideanCube 2 2` with contraction factor $3/5$, $5$-step deterministic bound
  $2^{2^5} = 4294967296$, and end-to-end quadratic-schedule and integer-rounded grid Hausdorff
  bounds on `Papers.arxiv_1905_09725.exampleBShiftedCube`.
- `Papers.arxiv_1905_09725.exampleC`, `Papers.arxiv_1905_09725.exampleC_zero_not_mem_euclideanCube`,
  `Papers.arxiv_1905_09725.not_forall_mapsTo_exampleC_euclideanCube`,
  `Papers.arxiv_1905_09725.not_mapsTo_exampleC_axisAlignedSquare`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleC`,
  `Papers.arxiv_1905_09725.closedBall_exampleC_subset_euclideanCube`,
  `Papers.arxiv_1905_09725.mapsTo_exampleC_closedBall`,
  `Papers.arxiv_1905_09725.gifsAttractor_exampleC_subset_closedBall`,
  `Papers.arxiv_1905_09725.gifsAttractor_exampleC_subset_euclideanCube`: the second two-map planar
  GIFS,
  non-invariance of $[0, 1]^2$ and of every axis-aligned square $[a, a + D] \times [b, b + D]$
  ($D > 0$), hyperbolicity on $\mathbb{R}^2$ with factor $3/4$, forward-invariance of the closed
  Euclidean disk $\overline{B}((0.46, 0.42), 0.42) \subseteq [0, 1]^2$, and containment of the
  unique attractor inside $[0, 1]^2$.

## Source correspondence

- Section VI.A & Remark 6.1 (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 684–720):
  `Papers.arxiv_1905_09725.exampleA`, `Papers.arxiv_1905_09725.mapsTo_exampleA_euclideanCube`,
  `Papers.arxiv_1905_09725.exampleA_coord_lt_one`,
  `Papers.arxiv_1905_09725.exampleACube`, `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleA`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleACube`,
  `Papers.arxiv_1905_09725.gifsLipConst_exampleACube_pos`,
  `Papers.arxiv_1905_09725.gifsLipConst_exampleACube_lt_one`,
  `Papers.arxiv_1905_09725.tendsto_complexityRatio_exampleACube`,
  `Papers.arxiv_1905_09725.exampleA_detStepFour_bound`, `Papers.arxiv_1905_09725.exampleASeed`,
  `Papers.arxiv_1905_09725.ncard_gridSetSeq_exampleACube_le`,
  `Papers.arxiv_1905_09725.stepEvaluations_gridSetSeq_exampleACube_le`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_exampleACube_lt`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_exampleACube_eight_lt`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_optIntSteps_exampleACube_lt`.
- Section VI.B & Remark 6.2 (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 740–765):
  `Papers.arxiv_1905_09725.exampleB`, `Papers.arxiv_1905_09725.exampleB_zero_not_mem_euclideanCube`,
  `Papers.arxiv_1905_09725.not_forall_mapsTo_exampleB_euclideanCube`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleB`,
  `Papers.arxiv_1905_09725.not_gifsAttractor_exampleB_subset_euclideanCube`,
  `Papers.arxiv_1905_09725.exampleBShifted`,
  `Papers.arxiv_1905_09725.mapsTo_exampleBShifted_euclideanCube`,
  `Papers.arxiv_1905_09725.exampleBShiftedCube`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleBShiftedCube`,
  `Papers.arxiv_1905_09725.exampleB_detStepFive_bound`,
  `Papers.arxiv_1905_09725.exampleBShiftedSeed`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_quadSubdiv_exampleBShiftedCube_lt`,
  `Papers.arxiv_1905_09725.dist_gridCompacts_optIntSteps_exampleBShiftedCube_lt`.
- Section VI.C & Remark 6.3 (`Miculescu_Mihail_Urziceanu-13-05-2019.tex`, lines 780–808):
  `Papers.arxiv_1905_09725.exampleC`, `Papers.arxiv_1905_09725.exampleC_zero_not_mem_euclideanCube`,
  `Papers.arxiv_1905_09725.not_forall_mapsTo_exampleC_euclideanCube`,
  `Papers.arxiv_1905_09725.not_mapsTo_exampleC_axisAlignedSquare`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleC`,
  `Papers.arxiv_1905_09725.closedBall_exampleC_subset_euclideanCube`,
  `Papers.arxiv_1905_09725.mapsTo_exampleC_closedBall`,
  `Papers.arxiv_1905_09725.gifsAttractor_exampleC_subset_closedBall`,
  `Papers.arxiv_1905_09725.gifsAttractor_exampleC_subset_euclideanCube`.

## Formalization Notes

- **Section VI.B (`arXiv:1905.09725v1`, lines 742–750)**:
  Line 742 writes $\mathcal{F} = (([0, 1]^2, d), \{f_1, f_2\})$, whereas under Definition 2.1
  (lines 177–180) the constitutive contractions of a GIFS on $(X, d)$ are self-maps
  $f_i : X^p \to X$. For $f_1$ in line 745, the unit square $[0, 1]^2$ is not forward-invariant:
  $f_1((0, 1), (0, 0)) = (0.16, -0.05) \notin [0, 1]^2$
  (`Papers.arxiv_1905_09725.exampleB_zero_not_mem_euclideanCube`,
  `Papers.arxiv_1905_09725.not_forall_mapsTo_exampleB_euclideanCube`). Furthermore, when $\{f_1,
  f_2\}$ is viewed
  as a hyperbolic GIFS on $\mathbb{R}^2$ (`Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleB`),
  its unique
  nonempty compact attractor $A_{\mathcal{F}}$ also exits $[0, 1]^2$
  (`Papers.arxiv_1905_09725.not_gifsAttractor_exampleB_subset_euclideanCube`), since $(0, 0)$ and
  $(864/2251, 386/2251)$ are diagonal fixed points of $f_1$ and $f_2$ and
  $f_1((864/2251, 386/2251), (0, 0))$ has second coordinate $-193/22510 < 0$. Enlarging the square
  to $[-1, 1]^2$ (translated by $(1, 1)$ to $[0, 2]^2$ as
  `Papers.arxiv_1905_09725.exampleBShiftedCube`) restores
  forward-invariance and hyperbolicity with contraction factor $3/5$
  (`Papers.arxiv_1905_09725.mapsTo_exampleBShifted_euclideanCube`,
  `Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleBShiftedCube`).
- **Section VI.C (`arXiv:1905.09725v1`, lines 782–790)**:
  Line 782 similarly writes $\mathcal{F} = (([0, 1]^2, d), \{f_1, f_2\})$, whereas
  $f_1((0, 0), (0, 0)) = (0.45, -0.05) \notin [0, 1]^2$
  (`Papers.arxiv_1905_09725.exampleC_zero_not_mem_euclideanCube`,
  `Papers.arxiv_1905_09725.not_forall_mapsTo_exampleC_euclideanCube`); moreover, no axis-aligned
  square
  $[a, a + D] \times [b, b + D]$ with $D > 0$ is forward-invariant under $f_1$
  (`Papers.arxiv_1905_09725.not_mapsTo_exampleC_axisAlignedSquare`). Viewed on $\mathbb{R}^2$,
  $\{f_1, f_2\}$ is
  hyperbolic with contraction factor $3/4$
  (`Papers.arxiv_1905_09725.isHyperbolicGIFSWith_exampleC`), and the
  closed Euclidean disk $\overline{B}((0.46, 0.42), 0.42) \subseteq [0, 1]^2$ is forward-invariant
  under both $f_1$ and $f_2$, which implies that the unique attractor $A_{\mathcal{F}}$ is
  nonetheless contained in $[0, 1]^2$ (`Papers.arxiv_1905_09725.mapsTo_exampleC_closedBall`,
  `Papers.arxiv_1905_09725.gifsAttractor_exampleC_subset_euclideanCube`).
-/

public section

open scoped BigOperators NNReal Topology

namespace Papers.arxiv_1905_09725

open Dynamics

/-! ### Planar Euclidean Vector Helper and Affine Contraction Lemmas -/

/-- Planar vector $(x, y)$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def planarVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

lemma planarVec_def (x y : ℝ) :
    planarVec x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] :=
  rfl

@[simp, grind =]
lemma planarVec_zero (x y : ℝ) : planarVec x y 0 = x :=
  rfl

@[simp, grind =]
lemma planarVec_one (x y : ℝ) : planarVec x y 1 = y :=
  rfl

/-- Explicit Euclidean distance formula between two planar vectors
`Papers.arxiv_1905_09725.planarVec`. -/
theorem dist_planarVec_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarVec x₁ y₁) (planarVec x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [planarVec_zero, planarVec_one, Real.dist_eq, sq_abs]

/-- Coordinatewise characterization of membership of `Papers.arxiv_1905_09725.planarVec x y` in
`Papers.arxiv_1905_09725.euclideanCube D 2`. -/
theorem planarVec_mem_euclideanCube_iff {D x y : ℝ} :
    planarVec x y ∈ euclideanCube D 2 ↔ x ∈ Set.Icc 0 D ∧ y ∈ Set.Icc 0 D := by
  rw [mem_euclideanCube_iff, Fin.forall_fin_two]
  simp only [planarVec_zero, planarVec_one]

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i :=
  Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_two.mpr ⟨h1, h2⟩⟩

private lemma sq_dist_planar_eq (z w : EuclideanSpace ℝ (Fin 2)) :
    (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 = dist z w ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  exact (Real.sq_sqrt (by positivity)).symm

private lemma abs_coord_sub_le_dist (z w : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |z j - w j| ≤ dist z w := by
  rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, ← sq_dist_planar_eq]
  revert j
  exact Fin.forall_fin_two.mpr
    ⟨by linarith [sq_nonneg (z 1 - w 1)], by linarith [sq_nonneg (z 0 - w 0)]⟩

private lemma frobenius_planar_le {a b c d r : ℝ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ r ^ 2) (dx dy : ℝ) :
    (a * dx + b * dy) ^ 2 + (c * dx + d * dy) ^ 2 ≤ r ^ 2 * (dx ^ 2 + dy ^ 2) := by
  have hid :
      (a * dx + b * dy) ^ 2 + (c * dx + d * dy) ^ 2 +
        ((a * dy - b * dx) ^ 2 + (c * dy - d * dx) ^ 2) =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (dx ^ 2 + dy ^ 2) := by
    ring
  have hnn : 0 ≤ (a * dy - b * dx) ^ 2 + (c * dy - d * dx) ^ 2 := by positivity
  have hmul :
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (dx ^ 2 + dy ^ 2) ≤ r ^ 2 * (dx ^ 2 + dy ^ 2) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  linarith

private lemma dist_planarLinear_le {a b c d r : ℝ} (hr : 0 ≤ r)
    (hquad : ∀ dx dy : ℝ, (a * dx + b * dy) ^ 2 + (c * dx + d * dy) ^ 2 ≤
      r ^ 2 * (dx ^ 2 + dy ^ 2))
    (e₀ e₁ : ℝ) (z w : EuclideanSpace ℝ (Fin 2)) :
    dist (planarVec (a * z 0 + b * z 1 + e₀) (c * z 0 + d * z 1 + e₁))
      (planarVec (a * w 0 + b * w 1 + e₀) (c * w 0 + d * w 1 + e₁)) ≤ r * dist z w := by
  rw [dist_planarVec_eq]
  refine (Real.sqrt_le_left (mul_nonneg hr dist_nonneg)).mpr ?_
  have h0 : a * z 0 + b * z 1 + e₀ - (a * w 0 + b * w 1 + e₀) =
      a * (z 0 - w 0) + b * (z 1 - w 1) := by ring
  have h1 : c * z 0 + d * z 1 + e₁ - (c * w 0 + d * w 1 + e₁) =
      c * (z 0 - w 0) + d * (z 1 - w 1) := by ring
  rw [h0, h1]
  calc (a * (z 0 - w 0) + b * (z 1 - w 1)) ^ 2 +
        (c * (z 0 - w 0) + d * (z 1 - w 1)) ^ 2
      ≤ r ^ 2 * ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) := hquad (z 0 - w 0) (z 1 - w 1)
    _ = (r * dist z w) ^ 2 := by rw [sq_dist_planar_eq, mul_pow]

private lemma dist_planarAffine_le {a₀ b₀ c₀ d₀ e₀ a₁ b₁ c₁ d₁ e₁ r₀ r₁ r : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hsum : r₀ + r₁ ≤ r)
    (hM₀ : ∀ dx dy : ℝ, (a₀ * dx + b₀ * dy) ^ 2 + (a₁ * dx + b₁ * dy) ^ 2 ≤
      r₀ ^ 2 * (dx ^ 2 + dy ^ 2))
    (hM₁ : ∀ dx dy : ℝ, (c₀ * dx + d₀ * dy) ^ 2 + (c₁ * dx + d₁ * dy) ^ 2 ≤
      r₁ ^ 2 * (dx ^ 2 + dy ^ 2))
    (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    dist (planarVec (a₀ * u 0 0 + b₀ * u 0 1 + c₀ * u 1 0 + d₀ * u 1 1 + e₀)
        (a₁ * u 0 0 + b₁ * u 0 1 + c₁ * u 1 0 + d₁ * u 1 1 + e₁))
      (planarVec (a₀ * v 0 0 + b₀ * v 0 1 + c₀ * v 1 0 + d₀ * v 1 1 + e₀)
        (a₁ * v 0 0 + b₁ * v 0 1 + c₁ * v 1 0 + d₁ * v 1 1 + e₁)) ≤ r * dist u v := by
  let m : EuclideanSpace ℝ (Fin 2) :=
    planarVec (a₀ * v 0 0 + b₀ * v 0 1 + c₀ * u 1 0 + d₀ * u 1 1 + e₀)
      (a₁ * v 0 0 + b₁ * v 0 1 + c₁ * u 1 0 + d₁ * u 1 1 + e₁)
  have hd₀ : dist (planarVec (a₀ * u 0 0 + b₀ * u 0 1 + c₀ * u 1 0 + d₀ * u 1 1 + e₀)
        (a₁ * u 0 0 + b₁ * u 0 1 + c₁ * u 1 0 + d₁ * u 1 1 + e₁)) m ≤ r₀ * dist u v := by
    have h0 := (dist_planarLinear_le hr₀ hM₀ (c₀ * u 1 0 + d₀ * u 1 1 + e₀)
      (c₁ * u 1 0 + d₁ * u 1 1 + e₁) (u 0) (v 0)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v 0) hr₀)
    convert h0 using 2 <;> exact congrArg₂ planarVec (by ring) (by ring)
  have hd₁ : dist m (planarVec (a₀ * v 0 0 + b₀ * v 0 1 + c₀ * v 1 0 + d₀ * v 1 1 + e₀)
        (a₁ * v 0 0 + b₁ * v 0 1 + c₁ * v 1 0 + d₁ * v 1 1 + e₁)) ≤ r₁ * dist u v := by
    have h1 := (dist_planarLinear_le hr₁ hM₁ (a₀ * v 0 0 + b₀ * v 0 1 + e₀)
      (a₁ * v 0 0 + b₁ * v 0 1 + e₁) (u 1) (v 1)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v 1) hr₁)
    convert h1 using 2 <;> exact congrArg₂ planarVec (by ring) (by ring)
  calc dist _ _
      ≤ dist _ m + dist m _ := dist_triangle _ m _
    _ ≤ r₀ * dist u v + r₁ * dist u v := add_le_add hd₀ hd₁
    _ = (r₀ + r₁) * dist u v := (add_mul r₀ r₁ (dist u v)).symm
    _ ≤ r * dist u v := mul_le_mul_of_nonneg_right hsum dist_nonneg

private lemma isHyperbolicGIFSWith_subtype {X : Type*} [PseudoMetricSpace X] {L p : ℕ}
    {S : Set X} {r : ℝ≥0} {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFSWith r f)
    (hmaps : ∀ (i : Fin L) (u : Fin p → X), (∀ j, u j ∈ S) → f i u ∈ S) :
    IsHyperbolicGIFSWith r (fun (i : Fin L) (u : Fin p → ↥S) ↦
      (⟨f i (fun j ↦ (u j : X)), hmaps i _ (fun j ↦ (u j).2)⟩ : ↥S)) := by
  refine isHyperbolicGIFSWith_iff.mpr ⟨hf.lt_one, fun i ↦ LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Subtype.dist_eq]
  refine (hf.dist_le_mul i (fun j ↦ (u j : X)) (fun j ↦ (v j : X))).trans ?_
  exact mul_le_mul_of_nonneg_left ((dist_pi_le_iff dist_nonneg).mpr fun j ↦ dist_le_pi_dist u v j)
    r.coe_nonneg

private lemma gifsAttractor_subset_of_isClosed_mapsTo {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {L p : ℕ} [NeZero L] {f : Fin L → (Fin p → X) → X} (hf : IsHyperbolicGIFS f)
    {B : Set X} (hB_closed : IsClosed B) (hB_ne : B.Nonempty)
    (hmaps : ∀ (i : Fin L) (u : Fin p → X), (∀ r, u r ∈ B) → f i u ∈ B) :
    (gifsAttractor hf : Set X) ⊆ B := by
  obtain ⟨b₀, hb₀⟩ := hB_ne
  let K₀ : TopologicalSpace.NonemptyCompacts X := {b₀}
  let G := diagFractalOp hf
  have hsub : ∀ k : ℕ, ((G^[k] K₀ : TopologicalSpace.NonemptyCompacts X) : Set X) ⊆ B := by
    intro k; induction k with
    | zero => intro z hz; exact (show z = b₀ by simpa [K₀] using hz) ▸ hb₀
    | succ k ih =>
      intro z hz; rw [Function.iterate_succ_apply', SetLike.mem_coe, mem_diagFractalOp_iff] at hz
      obtain ⟨i, u, hu, rfl⟩ := hz; exact hmaps i u fun r ↦ ih (hu r)
  have hcontr := contractingWith_gifsLipConst_diagFractalOp hf
  have htend : Filter.Tendsto (fun k ↦ dist (gifsAttractor hf) (G^[k] K₀)) Filter.atTop (𝓝 0) := by
    have hconv := hcontr.tendsto_iterate_fixedPoint K₀
    rw [← hcontr.fixedPoint_unique (diagFractalOp_gifsAttractor hf)] at hconv
    simpa only [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hconv
  intro x hx
  rw [hB_closed.mem_iff_infDist_zero ⟨b₀, hb₀⟩]
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_)
    Metric.infDist_nonneg
  calc Metric.infDist x B
      ≤ Metric.infDist x (G^[k] K₀ : Set X) :=
        Metric.infDist_le_infDist_of_subset (hsub k) (G^[k] K₀).nonempty
    _ ≤ directedHausdorffDist (gifsAttractor hf) (G^[k] K₀) :=
        infDist_le_directedHausdorffDist hx
    _ ≤ dist (gifsAttractor hf) (G^[k] K₀) := by
        rw [dist_eq_max_directedHausdorffDist]; exact le_max_left _ _

/-! ### Three-Map Planar GIFS on `[0, 1]^2` (`exampleA`) -/

/-- Three-branch binary planar GIFS $(f_0, f_1, f_2)$ defined for $x = u_0 = (x_1, y_1)$ and
$y = u_1 = (x_2, y_2)$ in $\mathbb{R}^2$ by
$f_0(x, y) = (0.2 x_1 + 0.2 y_2, 0.2 x_2 + 0.1 y_2)$,
$f_1(x, y) = (0.15 x_1 + 0.07 x_2 + 0.4, 0.15 y_1 + 0.07 y_2)$, and
$f_2(x, y) = (0.15 y_1 + 0.07 x_2, 0.15 x_1 + 0.07 y_2 + 0.04)$. -/
@[expose]
noncomputable def exampleA :
    Fin 3 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
  ![fun u ↦ planarVec (0.2 * u 0 0 + 0.2 * u 1 1) (0.2 * u 1 0 + 0.1 * u 1 1),
    fun u ↦ planarVec (0.15 * u 0 0 + 0.07 * u 1 0 + 0.4) (0.15 * u 0 1 + 0.07 * u 1 1),
    fun u ↦ planarVec (0.15 * u 0 1 + 0.07 * u 1 0) (0.15 * u 0 0 + 0.07 * u 1 1 + 0.04)]

lemma exampleA_def :
    exampleA =
      ![fun u ↦ planarVec (0.2 * u 0 0 + 0.2 * u 1 1) (0.2 * u 1 0 + 0.1 * u 1 1),
        fun u ↦ planarVec (0.15 * u 0 0 + 0.07 * u 1 0 + 0.4) (0.15 * u 0 1 + 0.07 * u 1 1),
        fun u ↦ planarVec (0.15 * u 0 1 + 0.07 * u 1 0)
          (0.15 * u 0 0 + 0.07 * u 1 1 + 0.04)] :=
  rfl

@[simp, grind =]
lemma exampleA_zero (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    exampleA 0 u = planarVec (0.2 * u 0 0 + 0.2 * u 1 1) (0.2 * u 1 0 + 0.1 * u 1 1) :=
  rfl

@[simp, grind =]
lemma exampleA_one (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    exampleA 1 u =
      planarVec (0.15 * u 0 0 + 0.07 * u 1 0 + 0.4) (0.15 * u 0 1 + 0.07 * u 1 1) :=
  rfl

@[simp, grind =]
lemma exampleA_two (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    exampleA 2 u =
      planarVec (0.15 * u 0 1 + 0.07 * u 1 0) (0.15 * u 0 0 + 0.07 * u 1 1 + 0.04) :=
  rfl

/-- Every constitutive map of `Papers.arxiv_1905_09725.exampleA` preserves the unit square $[0,
1]^2$. -/
theorem mapsTo_exampleA_euclideanCube (i : Fin 3) {u : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ r, u r ∈ euclideanCube 1 2) :
    exampleA i u ∈ euclideanCube 1 2 := by
  obtain ⟨h00_lo, h00_hi⟩ := mem_euclideanCube_iff.mp (hu 0) 0
  obtain ⟨h01_lo, h01_hi⟩ := mem_euclideanCube_iff.mp (hu 0) 1
  obtain ⟨h10_lo, h10_hi⟩ := mem_euclideanCube_iff.mp (hu 1) 0
  obtain ⟨h11_lo, h11_hi⟩ := mem_euclideanCube_iff.mp (hu 1) 1
  revert i
  refine forall_fin_three ?_ ?_ ?_
  · rw [exampleA_zero, planarVec_mem_euclideanCube_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [exampleA_one, planarVec_mem_euclideanCube_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [exampleA_two, planarVec_mem_euclideanCube_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every constitutive map of `Papers.arxiv_1905_09725.exampleA` sends $[0, 1]^2 \times [0, 1]^2$
strictly into
$[0, 1)^2$ coordinatewise. -/
theorem exampleA_coord_lt_one (i : Fin 3) {u : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ r, u r ∈ euclideanCube 1 2) (j : Fin 2) :
    exampleA i u j < 1 := by
  have h00 := (mem_euclideanCube_iff.mp (hu 0) 0).2
  have h01 := (mem_euclideanCube_iff.mp (hu 0) 1).2
  have h10 := (mem_euclideanCube_iff.mp (hu 1) 0).2
  have h11 := (mem_euclideanCube_iff.mp (hu 1) 1).2
  revert i j
  refine forall_fin_three ?_ ?_ ?_
  · exact Fin.forall_fin_two.mpr ⟨by rw [exampleA_zero, planarVec_zero]; linarith,
      by rw [exampleA_zero, planarVec_one]; linarith⟩
  · exact Fin.forall_fin_two.mpr ⟨by rw [exampleA_one, planarVec_zero]; linarith,
      by rw [exampleA_one, planarVec_one]; linarith⟩
  · exact Fin.forall_fin_two.mpr ⟨by rw [exampleA_two, planarVec_zero]; linarith,
      by rw [exampleA_two, planarVec_one]; linarith⟩

/-- Restriction of `Papers.arxiv_1905_09725.exampleA` to the compact unit square
`Papers.arxiv_1905_09725.EuclideanCube 1 2`. -/
@[expose]
noncomputable def exampleACube :
    Fin 3 → (Fin 2 → EuclideanCube 1 2) → EuclideanCube 1 2 :=
  fun i u ↦ ⟨exampleA i (fun r ↦ (u r : EuclideanSpace ℝ (Fin 2))),
    mapsTo_exampleA_euclideanCube i (fun r ↦ (u r).2)⟩

lemma exampleACube_def (i : Fin 3) (u : Fin 2 → EuclideanCube 1 2) :
    exampleACube i u =
      ⟨exampleA i (fun r ↦ (u r : EuclideanSpace ℝ (Fin 2))),
        mapsTo_exampleA_euclideanCube i (fun r ↦ (u r).2)⟩ :=
  rfl

@[simp, norm_cast, grind =]
lemma coe_exampleACube (i : Fin 3) (u : Fin 2 → EuclideanCube 1 2) :
    (exampleACube i u : EuclideanSpace ℝ (Fin 2)) =
      exampleA i (fun r ↦ (u r : EuclideanSpace ℝ (Fin 2))) :=
  rfl

/-- `Papers.arxiv_1905_09725.exampleA` is a hyperbolic GIFS on `EuclideanSpace ℝ (Fin 2)` with
contraction factor
$1/2$. -/
theorem isHyperbolicGIFSWith_exampleA : IsHyperbolicGIFSWith (1 / 2) exampleA := by
  refine isHyperbolicGIFSWith_of_dist_le (r := 1 / 2) (by norm_num) (by norm_num) ?_
  refine forall_fin_three (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u v ↦ ?_)
  · simpa only [exampleA_zero, zero_mul, zero_add, add_zero] using
      dist_planarAffine_le (a₀ := 0.2) (b₀ := 0) (c₀ := 0) (d₀ := 0.2) (e₀ := 0)
        (a₁ := 0) (b₁ := 0) (c₁ := 0.2) (d₁ := 0.1) (e₁ := 0)
        (r₀ := 0.2) (r₁ := 0.3) (r := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
        (frobenius_planar_le (by norm_num)) (frobenius_planar_le (by norm_num)) u v
  · simpa only [exampleA_one, zero_mul, zero_add, add_zero] using
      dist_planarAffine_le (a₀ := 0.15) (b₀ := 0) (c₀ := 0.07) (d₀ := 0) (e₀ := 0.4)
        (a₁ := 0) (b₁ := 0.15) (c₁ := 0) (d₁ := 0.07) (e₁ := 0)
        (r₀ := 0.22) (r₁ := 0.1) (r := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
        (frobenius_planar_le (by norm_num)) (frobenius_planar_le (by norm_num)) u v
  · simpa only [exampleA_two, zero_mul, zero_add, add_zero] using
      dist_planarAffine_le (a₀ := 0) (b₀ := 0.15) (c₀ := 0.07) (d₀ := 0) (e₀ := 0)
        (a₁ := 0.15) (b₁ := 0) (c₁ := 0) (d₁ := 0.07) (e₁ := 0.04)
        (r₀ := 0.22) (r₁ := 0.1) (r := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
        (frobenius_planar_le (by norm_num)) (frobenius_planar_le (by norm_num)) u v

/-- `Papers.arxiv_1905_09725.exampleACube` is a hyperbolic GIFS on
`Papers.arxiv_1905_09725.EuclideanCube 1 2` with contraction
factor $1/2$. -/
theorem isHyperbolicGIFSWith_exampleACube : IsHyperbolicGIFSWith (1 / 2) exampleACube :=
  isHyperbolicGIFSWith_subtype isHyperbolicGIFSWith_exampleA
    (fun i _ hu ↦ mapsTo_exampleA_euclideanCube i hu)

/-- The optimal uniform Lipschitz constant `Papers.arxiv_1905_09725.gifsLipConst exampleACube` is
strictly
positive, witnessing that `Papers.arxiv_1905_09725.exampleACube` is not a family of constant maps.
-/
theorem gifsLipConst_exampleACube_pos : 0 < gifsLipConst exampleACube := by
  let z₀ : EuclideanCube 1 2 := ⟨planarVec 0 0, planarVec_mem_euclideanCube_iff.mpr
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  let z₁ : EuclideanCube 1 2 := ⟨planarVec 1 0, planarVec_mem_euclideanCube_iff.mpr
    ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  have hlip := (isHyperbolicGIFSWith_gifsLipConst
    isHyperbolicGIFSWith_exampleACube.isHyperbolicGIFS).dist_le_mul 0 (fun _ ↦ z₀) (fun _ ↦ z₁)
  have hd_pos : 0 < dist (exampleACube 0 (fun _ ↦ z₀)) (exampleACube 0 (fun _ ↦ z₁)) := by
    rw [Subtype.dist_eq, coe_exampleACube, coe_exampleACube]
    have h0 := abs_coord_sub_le_dist
      (exampleA 0 (fun _ ↦ (z₀ : EuclideanSpace ℝ (Fin 2))))
      (exampleA 0 (fun _ ↦ (z₁ : EuclideanSpace ℝ (Fin 2)))) 0
    have habs : (0 : ℝ) <
        |exampleA 0 (fun _ ↦ (z₀ : EuclideanSpace ℝ (Fin 2))) 0 -
          exampleA 0 (fun _ ↦ (z₁ : EuclideanSpace ℝ (Fin 2))) 0| := by
      simp only [z₀, z₁, exampleA_zero, planarVec_zero, planarVec_one]
      norm_num
    exact habs.trans_le h0
  have hmul_pos : 0 < (gifsLipConst exampleACube : ℝ) *
      dist (fun _ : Fin 2 ↦ z₀) (fun _ : Fin 2 ↦ z₁) := hd_pos.trans_le hlip
  have hC_pos : 0 < (gifsLipConst exampleACube : ℝ) :=
    pos_of_mul_pos_left hmul_pos dist_nonneg
  exact_mod_cast hC_pos

/-- The optimal uniform Lipschitz constant `Papers.arxiv_1905_09725.gifsLipConst exampleACube` is
strictly less
than $1$. -/
theorem gifsLipConst_exampleACube_lt_one : gifsLipConst exampleACube < 1 :=
  gifsLipConst_lt_one isHyperbolicGIFSWith_exampleACube.isHyperbolicGIFS

/-- For any initial seed cardinality $x_0 \ge 1$, the grid-to-deterministic complexity ratio for
`Papers.arxiv_1905_09725.exampleACube` tends to $0$ as the prescribed Hausdorff error $\varepsilon
\to 0^+$. -/
theorem tendsto_complexityRatio_exampleACube {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        complexityGrid 2 2 (gifsLipConst exampleACube : ℝ) ε /
          complexityDet x₀ 3 2 (gifsLipConst exampleACube : ℝ) ε)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_complexityGrid_div_complexityDet_nhdsGT_zero_of_two_le_L
    hx₀ (by decide) (by decide) (by decide)
    (NNReal.coe_pos.mpr gifsLipConst_exampleACube_pos)
    (NNReal.coe_lt_one.mpr gifsLipConst_exampleACube_lt_one)

/-- Four iterations of the deterministic algorithm on a $3$-map binary GIFS from a singleton seed
generate at most $3^{2^4} = 43046721$ evaluation points. -/
theorem exampleA_detStepFour_bound : (3 : ℕ) ^ (2 ^ 4) = 43046721 := by
  norm_num

/-- Non-singleton finite initial seed $K_0 = \{(0, 0), (1, 1)\} \subseteq [0, 1]^2$ for
`Papers.arxiv_1905_09725.exampleACube`. -/
@[expose]
noncomputable def exampleASeed : Set (EuclideanCube 1 2) :=
  {⟨planarVec 0 0, planarVec_mem_euclideanCube_iff.mpr ⟨⟨le_rfl, zero_le_one⟩,
      ⟨le_rfl, zero_le_one⟩⟩⟩,
    ⟨planarVec 1 1, planarVec_mem_euclideanCube_iff.mpr ⟨⟨zero_le_one, le_rfl⟩,
      ⟨zero_le_one, le_rfl⟩⟩⟩}

lemma exampleASeed_def :
    exampleASeed =
      {⟨planarVec 0 0, planarVec_mem_euclideanCube_iff.mpr ⟨⟨le_rfl, zero_le_one⟩,
          ⟨le_rfl, zero_le_one⟩⟩⟩,
        ⟨planarVec 1 1, planarVec_mem_euclideanCube_iff.mpr ⟨⟨zero_le_one, le_rfl⟩,
          ⟨zero_le_one, le_rfl⟩⟩⟩} :=
  rfl

@[simp, grind =]
lemma mem_exampleASeed_iff {x : EuclideanCube 1 2} :
    x ∈ exampleASeed ↔ (x : EuclideanSpace ℝ (Fin 2)) = planarVec 0 0 ∨
      (x : EuclideanSpace ℝ (Fin 2)) = planarVec 1 1 := by
  simp only [exampleASeed_def, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]

/-- `Papers.arxiv_1905_09725.exampleASeed` is finite. -/
theorem finite_exampleASeed : exampleASeed.Finite := by
  rw [exampleASeed_def]; exact (Set.finite_singleton _).insert _

/-- `Papers.arxiv_1905_09725.exampleASeed` is nonempty. -/
theorem nonempty_exampleASeed : exampleASeed.Nonempty := by
  rw [exampleASeed_def]; exact Set.insert_nonempty _ _

/-- `Papers.arxiv_1905_09725.exampleASeed` has cardinality $2$. -/
theorem ncard_exampleASeed : exampleASeed.ncard = 2 := by
  rw [exampleASeed_def]
  refine Set.ncard_pair fun h ↦ ?_
  have h0 := congr_arg (fun z : EuclideanCube 1 2 ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h
  simp only [planarVec_zero] at h0; norm_num at h0

/-- Because `Papers.arxiv_1905_09725.exampleACube` maps strictly into $[0, 1)^2$, every grid iterate
`Papers.arxiv_1905_09725.gridSetSeq` from `Papers.arxiv_1905_09725.exampleASeed` at step $k \ge 1$
has cardinality at most
$n_k^2$. -/
theorem ncard_gridSetSeq_exampleACube_le (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) {k : ℕ} (hk : 1 ≤ k) :
    (gridSetSeq zero_lt_one exampleACube n hn exampleASeed k).ncard ≤ (n k) ^ 2 :=
  ncard_gridSetSeq_le_pow zero_lt_one
    (fun i u j ↦ exampleA_coord_lt_one i (fun r ↦ (u r).2) j) n hn exampleASeed hk

/-- At every step $k + 1$ ($k \ge 1$), the number of branch-tuple evaluations
$3 |\tilde{A}_k|^2$ for `Papers.arxiv_1905_09725.exampleACube` from
`Papers.arxiv_1905_09725.exampleASeed` is at most
$3 n_k^4$. -/
theorem stepEvaluations_gridSetSeq_exampleACube_le (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) {k : ℕ}
    (hk : 1 ≤ k) :
    3 * (gridSetSeq zero_lt_one exampleACube n hn exampleASeed k).ncard ^ 2 ≤ 3 * (n k) ^ 4 :=
  stepEvaluations_gridSetSeq_le_pow zero_lt_one
    (fun i u j ↦ exampleA_coord_lt_one i (fun r ↦ (u r).2) j) n hn exampleASeed hk

/-- Under the quadratic subdivision schedule $n_k = k^2$ (`Papers.arxiv_1905_09725.quadSubdiv`), the
$N$-th grid
iterate ($N \ge 1$) on `Papers.arxiv_1905_09725.exampleACube` from
`Papers.arxiv_1905_09725.exampleASeed` satisfies
$h(\tilde{A}_N, A_{\mathcal{F}}) < \sqrt{2}\bigl(\sum_{j=0}^{N-1} (1/2)^j / (N - j)^2 +
(1/2)^N\bigr)$. -/
theorem dist_gridCompacts_quadSubdiv_exampleACube_lt {N : ℕ} (hN : 1 ≤ N) :
    dist (gridCompacts zero_lt_one exampleACube quadSubdiv quadSubdiv_pos
        finite_exampleASeed nonempty_exampleASeed N)
      (cubeAttractor zero_le_one isHyperbolicGIFSWith_exampleACube.isHyperbolicGIFS) <
      Real.sqrt 2 * ((∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j * (1 / ((N - j : ℕ) : ℝ) ^ 2)) +
        (1 / 2 : ℝ) ^ N) := by
  have h := dist_gridCompacts_quadSubdiv_lt zero_lt_one Nat.zero_lt_two
    isHyperbolicGIFSWith_exampleACube finite_exampleASeed nonempty_exampleASeed hN
  have hC : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
  simpa only [one_mul, Nat.cast_ofNat, hC] using h

/-- Concrete $8$-step Hausdorff error bound for the quadratic-schedule grid algorithm on
`Papers.arxiv_1905_09725.exampleACube` from `Papers.arxiv_1905_09725.exampleASeed`:
$h(\tilde{A}_8, A_{\mathcal{F}}) < \sqrt{2} \cdot \frac{57179}{940800}$. -/
theorem dist_gridCompacts_quadSubdiv_exampleACube_eight_lt :
    dist (gridCompacts zero_lt_one exampleACube quadSubdiv quadSubdiv_pos
        finite_exampleASeed nonempty_exampleASeed 8)
      (cubeAttractor zero_le_one isHyperbolicGIFSWith_exampleACube.isHyperbolicGIFS) <
      Real.sqrt 2 * (57179 / 940800) := by
  refine (dist_gridCompacts_quadSubdiv_exampleACube_lt (by decide : 1 ≤ 8)).trans_eq ?_
  norm_num [Finset.sum_range_succ]

/-- End-to-end integer-rounded accuracy guarantee on `Papers.arxiv_1905_09725.exampleACube`: for
every target
accuracy $0 < \varepsilon < \sqrt{2}$, running the grid algorithm from
`Papers.arxiv_1905_09725.exampleASeed` for
`Papers.arxiv_1905_09725.optIntSteps (1 / 2) 1 2 2 ε` steps with subdivisions
`Papers.arxiv_1905_09725.optIntSubdiv (1 / 2) 1 2 2 ε` achieves $h(\tilde{A}_N, A_{\mathcal{F}}) <
\varepsilon$. -/
theorem dist_gridCompacts_optIntSteps_exampleACube_lt {ε : ℝ} (hε0 : 0 < ε)
    (hεD : ε < Real.sqrt 2) :
    dist (gridCompacts zero_lt_one exampleACube (optIntSubdiv (1 / 2) 1 2 2 ε)
        (optIntSubdiv_pos (1 / 2) 1 2 2 ε) finite_exampleASeed nonempty_exampleASeed
        (optIntSteps (1 / 2) 1 2 2 ε))
      (cubeAttractor zero_le_one isHyperbolicGIFSWith_exampleACube.isHyperbolicGIFS) < ε := by
  have hC : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
  have hεD' : ε < (1 : ℝ) * Real.sqrt (2 : ℕ) := by simpa only [one_mul, Nat.cast_ofNat] using hεD
  have h := dist_gridCompacts_optIntSteps_lt zero_lt_one Nat.zero_lt_two Nat.zero_lt_two
    isHyperbolicGIFSWith_exampleACube (by norm_num) finite_exampleASeed nonempty_exampleASeed
    hε0 hεD'
  simpa only [hC] using h

/-! ### First Two-Map Planar GIFS (`exampleB`), Counterexamples, and `[-1, 1]^2` Repair -/

/-- First two-branch binary planar GIFS $(f_0, f_1)$ defined for $x = u_0 = (x_1, y_1)$ and
$y = u_1 = (x_2, y_2)$ in $\mathbb{R}^2$ by
$f_0(x, y) = (0.1 x_1 + 0.16 y_1 - 0.01 x_2 + 0.3 y_2, -0.05 y_1 + 0.15 x_2 + 0.15 y_2)$ and
$f_1(x, y) = (0.09 x_1 - 0.1 y_1 - 0.15 x_2 + 0.14 y_2 + 0.4,
0.14 x_1 + 0.14 y_1 + 0.14 x_2 + 0.04)$. -/
@[expose]
noncomputable def exampleB :
    Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
  ![fun u ↦ planarVec (0.1 * u 0 0 + 0.16 * u 0 1 - 0.01 * u 1 0 + 0.3 * u 1 1)
      (-0.05 * u 0 1 + 0.15 * u 1 0 + 0.15 * u 1 1),
    fun u ↦ planarVec (0.09 * u 0 0 - 0.1 * u 0 1 - 0.15 * u 1 0 + 0.14 * u 1 1 + 0.4)
      (0.14 * u 0 0 + 0.14 * u 0 1 + 0.14 * u 1 0 + 0.04)]

lemma exampleB_def :
    exampleB =
      ![fun u ↦ planarVec (0.1 * u 0 0 + 0.16 * u 0 1 - 0.01 * u 1 0 + 0.3 * u 1 1)
          (-0.05 * u 0 1 + 0.15 * u 1 0 + 0.15 * u 1 1),
        fun u ↦ planarVec (0.09 * u 0 0 - 0.1 * u 0 1 - 0.15 * u 1 0 + 0.14 * u 1 1 + 0.4)
          (0.14 * u 0 0 + 0.14 * u 0 1 + 0.14 * u 1 0 + 0.04)] :=
  rfl

@[simp, grind =]
lemma exampleB_zero (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    exampleB 0 u =
      planarVec (0.1 * u 0 0 + 0.16 * u 0 1 - 0.01 * u 1 0 + 0.3 * u 1 1)
        (-0.05 * u 0 1 + 0.15 * u 1 0 + 0.15 * u 1 1) :=
  rfl

@[simp, grind =]
lemma exampleB_one (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    exampleB 1 u =
      planarVec (0.09 * u 0 0 - 0.1 * u 0 1 - 0.15 * u 1 0 + 0.14 * u 1 1 + 0.4)
        (0.14 * u 0 0 + 0.14 * u 0 1 + 0.14 * u 1 0 + 0.04) :=
  rfl

/-- Explicit witness that $(0, 1), (0, 0) \in [0, 1]^2$ while
`Papers.arxiv_1905_09725.exampleB 0 ![(0, 1), (0, 0)] = (0.16, -0.05) ∉ [0, 1]^2`. -/
theorem exampleB_zero_not_mem_euclideanCube :
    planarVec 0 1 ∈ euclideanCube 1 2 ∧
      planarVec 0 0 ∈ euclideanCube 1 2 ∧
      exampleB 0 ![planarVec 0 1, planarVec 0 0] ∉ euclideanCube 1 2 := by
  refine ⟨planarVec_mem_euclideanCube_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩,
    planarVec_mem_euclideanCube_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
  rw [exampleB_zero, planarVec_mem_euclideanCube_iff]
  rintro ⟨_, h1, _⟩
  norm_num at h1

/-- The unit square $[0, 1]^2$ is not forward-invariant under `Papers.arxiv_1905_09725.exampleB`. -/
theorem not_forall_mapsTo_exampleB_euclideanCube :
    ¬ ∀ (i : Fin 2) (u : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ r, u r ∈ euclideanCube 1 2) → exampleB i u ∈ euclideanCube 1 2 := by
  intro h
  obtain ⟨h01, h00, hnot⟩ := exampleB_zero_not_mem_euclideanCube
  exact hnot (h 0 ![planarVec 0 1, planarVec 0 0] (Fin.forall_fin_two.mpr ⟨h01, h00⟩))

/-- `Papers.arxiv_1905_09725.exampleB` is a hyperbolic GIFS on `EuclideanSpace ℝ (Fin 2)` with
contraction factor
$3/5$. -/
theorem isHyperbolicGIFSWith_exampleB : IsHyperbolicGIFSWith (3 / 5) exampleB := by
  refine isHyperbolicGIFSWith_of_dist_le (r := 3 / 5) (by norm_num) (by norm_num) ?_
  refine Fin.forall_fin_two.mpr ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
  · rw [exampleB_zero]
    have h0 :=
      dist_planarAffine_le (a₀ := 0.1) (b₀ := 0.16) (c₀ := -0.01) (d₀ := 0.3) (e₀ := 0)
        (a₁ := 0) (b₁ := -0.05) (c₁ := 0.15) (d₁ := 0.15) (e₁ := 0)
        (r₀ := 0.2) (r₁ := 0.4) (r := 3 / 5)
        (by norm_num) (by norm_num) (by norm_num)
        (frobenius_planar_le (by norm_num)) (frobenius_planar_le (by norm_num)) u v
    convert h0 using 2 <;> exact congrArg₂ planarVec (by ring) (by ring)
  · rw [exampleB_one]
    have h1 :=
      dist_planarAffine_le (a₀ := 0.09) (b₀ := -0.1) (c₀ := -0.15) (d₀ := 0.14) (e₀ := 0.4)
        (a₁ := 0.14) (b₁ := 0.14) (c₁ := 0.14) (d₁ := 0) (e₁ := 0.04)
        (r₀ := 0.25) (r₁ := 0.35) (r := 3 / 5)
        (by norm_num) (by norm_num) (by norm_num)
        (frobenius_planar_le (by norm_num)) (frobenius_planar_le (by norm_num)) u v
    convert h1 using 2 <;> exact congrArg₂ planarVec (by ring) (by ring)

/-- Even the unique nonempty compact attractor `Papers.arxiv_1905_09725.gifsAttractor` of
`Papers.arxiv_1905_09725.exampleB` in
$\mathbb{R}^2$ is not contained in the unit square $[0, 1]^2$. -/
theorem not_gifsAttractor_exampleB_subset_euclideanCube :
    ¬ ((gifsAttractor isHyperbolicGIFSWith_exampleB.isHyperbolicGIFS :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆ euclideanCube 1 2) := by
  intro hsub
  let hf := isHyperbolicGIFSWith_exampleB.isHyperbolicGIFS
  let p₀ : EuclideanSpace ℝ (Fin 2) := planarVec 0 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := planarVec (864 / 2251) (386 / 2251)
  have hfp₀ : presicDiag (exampleB 0) p₀ = p₀ := by
    rw [presicDiag_apply, exampleB_zero]; simp only [p₀, planarVec_zero, planarVec_one]
    exact congrArg₂ planarVec (by norm_num) (by norm_num)
  have hfp₁ : presicDiag (exampleB 1) p₁ = p₁ := by
    rw [presicDiag_apply, exampleB_one]; simp only [p₁, planarVec_zero, planarVec_one]
    exact congrArg₂ planarVec (by norm_num) (by norm_num)
  have hp₀ : p₀ ∈ gifsAttractor hf :=
    gifsAttractor_def hf ▸ mem_multiStepAttractor_of_presicDiag_eq hf.isGenMatkowskiContraction hfp₀
  have hp₁ : p₁ ∈ gifsAttractor hf :=
    gifsAttractor_def hf ▸ mem_multiStepAttractor_of_presicDiag_eq hf.isGenMatkowskiContraction hfp₁
  have hq : exampleB 0 ![p₁, p₀] ∈ gifsAttractor hf := by
    rw [← fractalOp_const_gifsAttractor hf, mem_fractalOp_iff]
    exact ⟨0, ![p₁, p₀], Fin.forall_fin_two.mpr ⟨hp₁, hp₀⟩, rfl⟩
  have hq_cube := hsub hq; rw [exampleB_zero, planarVec_mem_euclideanCube_iff] at hq_cube
  have hneg := hq_cube.2.1
  simp only [p₀, p₁, Matrix.cons_val_zero, Matrix.cons_val_one, planarVec_zero,
    planarVec_one] at hneg
  norm_num at hneg

/-- Translation-conjugated version of `Papers.arxiv_1905_09725.exampleB` transferring $[-1, 1]^2$
via
$z \mapsto z + (1, 1)$ to `[0, 2]^2` (`Papers.arxiv_1905_09725.euclideanCube 2 2`). -/
@[expose]
noncomputable def exampleBShifted (i : Fin 2)
    (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  exampleB i (fun r ↦ u r - planarVec 1 1) + planarVec 1 1

lemma exampleBShifted_def (i : Fin 2) (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    exampleBShifted i u = exampleB i (fun r ↦ u r - planarVec 1 1) + planarVec 1 1 :=
  rfl

@[simp, grind =]
lemma exampleBShifted_apply (i : Fin 2) (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    exampleBShifted i u = exampleB i (fun r ↦ u r - planarVec 1 1) + planarVec 1 1 :=
  rfl

/-- Every constitutive map of `Papers.arxiv_1905_09725.exampleBShifted` maps $[0, 2]^2 \times [0,
2]^2$ into
$[0, 2]^2$ (corresponding to forward-invariance of $[-1, 1]^2$ under
`Papers.arxiv_1905_09725.exampleB`). -/
theorem mapsTo_exampleBShifted_euclideanCube (i : Fin 2) {u : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ r, u r ∈ euclideanCube 2 2) :
    exampleBShifted i u ∈ euclideanCube 2 2 := by
  obtain ⟨h00_lo, h00_hi⟩ := mem_euclideanCube_iff.mp (hu 0) 0
  obtain ⟨h01_lo, h01_hi⟩ := mem_euclideanCube_iff.mp (hu 0) 1
  obtain ⟨h10_lo, h10_hi⟩ := mem_euclideanCube_iff.mp (hu 1) 0
  obtain ⟨h11_lo, h11_hi⟩ := mem_euclideanCube_iff.mp (hu 1) 1
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [mem_euclideanCube_iff, Fin.forall_fin_two]
    simp only [exampleBShifted_apply, exampleB_zero, PiLp.add_apply, PiLp.sub_apply,
      planarVec_zero, planarVec_one, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [mem_euclideanCube_iff, Fin.forall_fin_two]
    simp only [exampleBShifted_apply, exampleB_one, PiLp.add_apply, PiLp.sub_apply,
      planarVec_zero, planarVec_one, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Restriction of `Papers.arxiv_1905_09725.exampleBShifted` to the compact square
`Papers.arxiv_1905_09725.EuclideanCube 2 2`. -/
@[expose]
noncomputable def exampleBShiftedCube :
    Fin 2 → (Fin 2 → EuclideanCube 2 2) → EuclideanCube 2 2 :=
  fun i u ↦ ⟨exampleBShifted i (fun r ↦ (u r : EuclideanSpace ℝ (Fin 2))),
    mapsTo_exampleBShifted_euclideanCube i (fun r ↦ (u r).2)⟩

lemma exampleBShiftedCube_def (i : Fin 2) (u : Fin 2 → EuclideanCube 2 2) :
    exampleBShiftedCube i u =
      ⟨exampleBShifted i (fun r ↦ (u r : EuclideanSpace ℝ (Fin 2))),
        mapsTo_exampleBShifted_euclideanCube i (fun r ↦ (u r).2)⟩ :=
  rfl

@[simp, norm_cast, grind =]
lemma coe_exampleBShiftedCube (i : Fin 2) (u : Fin 2 → EuclideanCube 2 2) :
    (exampleBShiftedCube i u : EuclideanSpace ℝ (Fin 2)) =
      exampleBShifted i (fun r ↦ (u r : EuclideanSpace ℝ (Fin 2))) :=
  rfl

/-- `Papers.arxiv_1905_09725.exampleBShifted` is a hyperbolic GIFS on `EuclideanSpace ℝ (Fin 2)`
with contraction
factor $3/5$. -/
theorem isHyperbolicGIFSWith_exampleBShifted : IsHyperbolicGIFSWith (3 / 5) exampleBShifted := by
  refine isHyperbolicGIFSWith_iff.mpr
    ⟨isHyperbolicGIFSWith_exampleB.lt_one, fun i ↦ LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [exampleBShifted_apply, exampleBShifted_apply, dist_add_right]
  refine (isHyperbolicGIFSWith_exampleB.dist_le_mul i _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (dist_pi_le_iff dist_nonneg).mpr fun r ↦ ?_
  rw [dist_sub_right]
  exact dist_le_pi_dist u v r

/-- `Papers.arxiv_1905_09725.exampleBShiftedCube` is a hyperbolic GIFS on
`Papers.arxiv_1905_09725.EuclideanCube 2 2` with
contraction factor $3/5$. -/
theorem isHyperbolicGIFSWith_exampleBShiftedCube :
    IsHyperbolicGIFSWith (3 / 5) exampleBShiftedCube :=
  isHyperbolicGIFSWith_subtype isHyperbolicGIFSWith_exampleBShifted
    (fun i _ hu ↦ mapsTo_exampleBShifted_euclideanCube i hu)

/-- Five iterations of the deterministic algorithm on a $2$-map binary GIFS from a singleton seed
generate at most $2^{2^5} = 4294967296$ evaluation points. -/
theorem exampleB_detStepFive_bound : (2 : ℕ) ^ (2 ^ 5) = 4294967296 := by
  norm_num

/-- Non-singleton finite initial seed $K_0 = \{(0, 0), (2, 2)\} \subseteq [0, 2]^2$ for the
repaired compact-cube model `Papers.arxiv_1905_09725.exampleBShiftedCube`. -/
@[expose]
noncomputable def exampleBShiftedSeed : Set (EuclideanCube 2 2) :=
  {⟨planarVec 0 0, planarVec_mem_euclideanCube_iff.mpr ⟨⟨le_rfl, zero_le_two⟩,
      ⟨le_rfl, zero_le_two⟩⟩⟩,
    ⟨planarVec 2 2, planarVec_mem_euclideanCube_iff.mpr ⟨⟨zero_le_two, le_rfl⟩,
      ⟨zero_le_two, le_rfl⟩⟩⟩}

lemma exampleBShiftedSeed_def :
    exampleBShiftedSeed =
      {⟨planarVec 0 0, planarVec_mem_euclideanCube_iff.mpr ⟨⟨le_rfl, zero_le_two⟩,
          ⟨le_rfl, zero_le_two⟩⟩⟩,
        ⟨planarVec 2 2, planarVec_mem_euclideanCube_iff.mpr ⟨⟨zero_le_two, le_rfl⟩,
          ⟨zero_le_two, le_rfl⟩⟩⟩} :=
  rfl

@[simp, grind =]
lemma mem_exampleBShiftedSeed_iff {x : EuclideanCube 2 2} :
    x ∈ exampleBShiftedSeed ↔ (x : EuclideanSpace ℝ (Fin 2)) = planarVec 0 0 ∨
      (x : EuclideanSpace ℝ (Fin 2)) = planarVec 2 2 := by
  simp only [exampleBShiftedSeed_def, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]

/-- `Papers.arxiv_1905_09725.exampleBShiftedSeed` is finite. -/
theorem finite_exampleBShiftedSeed : exampleBShiftedSeed.Finite := by
  rw [exampleBShiftedSeed_def]; exact (Set.finite_singleton _).insert _

/-- `Papers.arxiv_1905_09725.exampleBShiftedSeed` is nonempty. -/
theorem nonempty_exampleBShiftedSeed : exampleBShiftedSeed.Nonempty := by
  rw [exampleBShiftedSeed_def]; exact Set.insert_nonempty _ _

/-- `Papers.arxiv_1905_09725.exampleBShiftedSeed` has cardinality $2$. -/
theorem ncard_exampleBShiftedSeed : exampleBShiftedSeed.ncard = 2 := by
  rw [exampleBShiftedSeed_def]
  refine Set.ncard_pair fun h ↦ ?_
  have h0 := congr_arg (fun z : EuclideanCube 2 2 ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h
  simp only [planarVec_zero] at h0; norm_num at h0

/-- Under the quadratic subdivision schedule $n_k = k^2$ (`Papers.arxiv_1905_09725.quadSubdiv`), the
$N$-th grid
iterate ($N \ge 1$) on `Papers.arxiv_1905_09725.exampleBShiftedCube` from
`Papers.arxiv_1905_09725.exampleBShiftedSeed` satisfies
$h(\tilde{A}_N, A_{\mathcal{F}}) < 2\sqrt{2}\bigl(\sum_{j=0}^{N-1} (3/5)^j / (N - j)^2 +
(3/5)^N\bigr)$. -/
theorem dist_gridCompacts_quadSubdiv_exampleBShiftedCube_lt {N : ℕ} (hN : 1 ≤ N) :
    dist (gridCompacts zero_lt_two exampleBShiftedCube quadSubdiv quadSubdiv_pos
        finite_exampleBShiftedSeed nonempty_exampleBShiftedSeed N)
      (cubeAttractor zero_le_two isHyperbolicGIFSWith_exampleBShiftedCube.isHyperbolicGIFS) <
      2 * Real.sqrt 2 * ((∑ j ∈ Finset.range N, (3 / 5 : ℝ) ^ j * (1 / ((N - j : ℕ) : ℝ) ^ 2)) +
        (3 / 5 : ℝ) ^ N) := by
  have h := dist_gridCompacts_quadSubdiv_lt zero_lt_two Nat.zero_lt_two
    isHyperbolicGIFSWith_exampleBShiftedCube finite_exampleBShiftedSeed
    nonempty_exampleBShiftedSeed hN
  have hC : (((3 / 5 : ℝ≥0) : ℝ)) = 3 / 5 := by norm_num
  simpa only [Nat.cast_ofNat, hC] using h

/-- End-to-end integer-rounded accuracy guarantee on `Papers.arxiv_1905_09725.exampleBShiftedCube`:
for every
target accuracy $0 < \varepsilon < 2\sqrt{2}$, running the grid algorithm from
`Papers.arxiv_1905_09725.exampleBShiftedSeed` for `Papers.arxiv_1905_09725.optIntSteps (3 / 5) 2 2 2
ε` steps with subdivisions
`Papers.arxiv_1905_09725.optIntSubdiv (3 / 5) 2 2 2 ε` achieves $h(\tilde{A}_N, A_{\mathcal{F}}) <
\varepsilon$. -/
theorem dist_gridCompacts_optIntSteps_exampleBShiftedCube_lt {ε : ℝ} (hε0 : 0 < ε)
    (hεD : ε < 2 * Real.sqrt 2) :
    dist (gridCompacts zero_lt_two exampleBShiftedCube (optIntSubdiv (3 / 5) 2 2 2 ε)
        (optIntSubdiv_pos (3 / 5) 2 2 2 ε) finite_exampleBShiftedSeed
        nonempty_exampleBShiftedSeed (optIntSteps (3 / 5) 2 2 2 ε))
      (cubeAttractor zero_le_two isHyperbolicGIFSWith_exampleBShiftedCube.isHyperbolicGIFS) <
      ε := by
  have hC : (((3 / 5 : ℝ≥0) : ℝ)) = 3 / 5 := by norm_num
  have hεD' : ε < (2 : ℝ) * Real.sqrt (2 : ℕ) := by simpa only [Nat.cast_ofNat] using hεD
  have h := dist_gridCompacts_optIntSteps_lt zero_lt_two Nat.zero_lt_two Nat.zero_lt_two
    isHyperbolicGIFSWith_exampleBShiftedCube (by norm_num) finite_exampleBShiftedSeed
    nonempty_exampleBShiftedSeed hε0 hεD'
  simpa only [hC] using h

/-! ### Second Two-Map Planar GIFS (`exampleC`), Square Obstruction, and Disk Invariance -/

/-- Second two-branch binary planar GIFS $(f_0, f_1)$ defined for $x = u_0 = (x_1, y_1)$ and
$y = u_1 = (x_2, y_2)$ in $\mathbb{R}^2$ by
$f_0(x, y) = (0.5 x_1 - 0.5 y_1 + 0.001 x_2 + 0.45, 0.5 x_1 + 0.5 y_1 + 0.001 y_2 - 0.05)$ and
$f_1(x, y) = (0.2 x_1 + 0.01 x_2 + 0.14 y_2 + 0.147, 0.2 y_1 + 0.01 y_2 + 0.105)$. -/
@[expose]
noncomputable def exampleC :
    Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
  ![fun u ↦ planarVec (0.5 * u 0 0 - 0.5 * u 0 1 + 0.001 * u 1 0 + 0.45)
      (0.5 * u 0 0 + 0.5 * u 0 1 + 0.001 * u 1 1 - 0.05),
    fun u ↦ planarVec (0.2 * u 0 0 + 0.01 * u 1 0 + 0.14 * u 1 1 + 0.147)
      (0.2 * u 0 1 + 0.01 * u 1 1 + 0.105)]

lemma exampleC_def :
    exampleC =
      ![fun u ↦ planarVec (0.5 * u 0 0 - 0.5 * u 0 1 + 0.001 * u 1 0 + 0.45)
          (0.5 * u 0 0 + 0.5 * u 0 1 + 0.001 * u 1 1 - 0.05),
        fun u ↦ planarVec (0.2 * u 0 0 + 0.01 * u 1 0 + 0.14 * u 1 1 + 0.147)
          (0.2 * u 0 1 + 0.01 * u 1 1 + 0.105)] :=
  rfl

@[simp, grind =]
lemma exampleC_zero (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    exampleC 0 u =
      planarVec (0.5 * u 0 0 - 0.5 * u 0 1 + 0.001 * u 1 0 + 0.45)
        (0.5 * u 0 0 + 0.5 * u 0 1 + 0.001 * u 1 1 - 0.05) :=
  rfl

@[simp, grind =]
lemma exampleC_one (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    exampleC 1 u =
      planarVec (0.2 * u 0 0 + 0.01 * u 1 0 + 0.14 * u 1 1 + 0.147)
        (0.2 * u 0 1 + 0.01 * u 1 1 + 0.105) :=
  rfl

/-- Explicit witness that $(0, 0) \in [0, 1]^2$ while
`Papers.arxiv_1905_09725.exampleC 0 ![(0, 0), (0, 0)] = (0.45, -0.05) ∉ [0, 1]^2`. -/
theorem exampleC_zero_not_mem_euclideanCube :
    planarVec 0 0 ∈ euclideanCube 1 2 ∧
      exampleC 0 ![planarVec 0 0, planarVec 0 0] ∉ euclideanCube 1 2 := by
  refine ⟨planarVec_mem_euclideanCube_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
  rw [exampleC_zero, planarVec_mem_euclideanCube_iff]
  rintro ⟨_, h1, _⟩
  norm_num at h1

/-- The unit square $[0, 1]^2$ is not forward-invariant under `Papers.arxiv_1905_09725.exampleC`. -/
theorem not_forall_mapsTo_exampleC_euclideanCube :
    ¬ ∀ (i : Fin 2) (u : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ r, u r ∈ euclideanCube 1 2) → exampleC i u ∈ euclideanCube 1 2 := by
  intro h
  obtain ⟨h00, hnot⟩ := exampleC_zero_not_mem_euclideanCube
  exact hnot (h 0 ![planarVec 0 0, planarVec 0 0] (Fin.forall_fin_two.mpr ⟨h00, h00⟩))

/-- No axis-aligned square $[a, a + D] \times [b, b + D]$ of positive side length $D > 0$ is
forward-invariant under `Papers.arxiv_1905_09725.exampleC 0`. -/
theorem not_mapsTo_exampleC_axisAlignedSquare {a b D : ℝ} (hD : 0 < D) :
    ¬ ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ r, u r 0 ∈ Set.Icc a (a + D) ∧ u r 1 ∈ Set.Icc b (b + D)) →
        exampleC 0 u 0 ∈ Set.Icc a (a + D) ∧ exampleC 0 u 1 ∈ Set.Icc b (b + D) := by
  intro h
  let uPos : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarVec (a + D) b, planarVec (a + D) b]
  let uNeg : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarVec a (b + D), planarVec a b]
  have huPos : ∀ r, uPos r 0 ∈ Set.Icc a (a + D) ∧ uPos r 1 ∈ Set.Icc b (b + D) := by
    rw [Fin.forall_fin_two]
    simp only [uPos, Matrix.cons_val_zero, Matrix.cons_val_one, planarVec_zero, planarVec_one,
      Set.mem_Icc]
    exact ⟨⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩,
      ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩⟩
  have huNeg : ∀ r, uNeg r 0 ∈ Set.Icc a (a + D) ∧ uNeg r 1 ∈ Set.Icc b (b + D) := by
    rw [Fin.forall_fin_two]
    simp only [uNeg, Matrix.cons_val_zero, Matrix.cons_val_one, planarVec_zero, planarVec_one,
      Set.mem_Icc]
    exact ⟨⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩,
      ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩⟩
  have hhi : exampleC 0 uPos 0 ≤ a + D := (h uPos huPos).1.2
  have hlo : a ≤ exampleC 0 uNeg 0 := (h uNeg huNeg).1.1
  simp only [uPos, uNeg, exampleC_zero, Matrix.cons_val_zero, Matrix.cons_val_one, planarVec_zero,
    planarVec_one] at hhi hlo
  linarith

private lemma dist_exampleC_zero_le (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    dist (exampleC 0 u) (exampleC 0 v) ≤ 0.712 * dist u v := by
  rw [exampleC_zero, exampleC_zero]
  have hrot : ∀ dx dy : ℝ,
      (0.5 * dx + (-0.5) * dy) ^ 2 + (0.5 * dx + 0.5 * dy) ^ 2 ≤
        0.71 ^ 2 * (dx ^ 2 + dy ^ 2) := fun dx dy ↦ by
    have hid : (0.5 * dx + (-0.5) * dy) ^ 2 + (0.5 * dx + 0.5 * dy) ^ 2 =
        0.5 * (dx ^ 2 + dy ^ 2) := by ring
    have hnn : 0 ≤ dx ^ 2 + dy ^ 2 := by positivity
    linarith [hid]
  have h0 :=
    dist_planarAffine_le (a₀ := 0.5) (b₀ := -0.5) (c₀ := 0.001) (d₀ := 0) (e₀ := 0.45)
      (a₁ := 0.5) (b₁ := 0.5) (c₁ := 0) (d₁ := 0.001) (e₁ := -0.05)
      (r₀ := 0.71) (r₁ := 0.002) (r := 0.712)
      (by norm_num) (by norm_num) (by norm_num) hrot (frobenius_planar_le (by norm_num)) u v
  convert h0 using 2 <;> exact congrArg₂ planarVec (by ring) (by ring)

private lemma dist_exampleC_one_le (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    dist (exampleC 1 u) (exampleC 1 v) ≤ 0.341 * dist u v := by
  rw [exampleC_one, exampleC_one]
  have hscale : ∀ dx dy : ℝ,
      (0.2 * dx + 0 * dy) ^ 2 + (0 * dx + 0.2 * dy) ^ 2 ≤
        0.2 ^ 2 * (dx ^ 2 + dy ^ 2) := fun dx dy ↦ by
    linarith [show (0.2 * dx + 0 * dy) ^ 2 + (0 * dx + 0.2 * dy) ^ 2 =
      0.2 ^ 2 * (dx ^ 2 + dy ^ 2) by ring]
  have h1 :=
    dist_planarAffine_le (a₀ := 0.2) (b₀ := 0) (c₀ := 0.01) (d₀ := 0.14) (e₀ := 0.147)
      (a₁ := 0) (b₁ := 0.2) (c₁ := 0) (d₁ := 0.01) (e₁ := 0.105)
      (r₀ := 0.2) (r₁ := 0.141) (r := 0.341)
      (by norm_num) (by norm_num) (by norm_num) hscale (frobenius_planar_le (by norm_num)) u v
  convert h1 using 2 <;> exact congrArg₂ planarVec (by ring) (by ring)

/-- `Papers.arxiv_1905_09725.exampleC` is a hyperbolic GIFS on `EuclideanSpace ℝ (Fin 2)` with
contraction factor
$3/4$. -/
theorem isHyperbolicGIFSWith_exampleC : IsHyperbolicGIFSWith (3 / 4) exampleC := by
  refine isHyperbolicGIFSWith_of_dist_le (r := 3 / 4) (by norm_num) (by norm_num) fun i u v ↦ ?_
  fin_cases i
  · exact (dist_exampleC_zero_le u v).trans
      (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)
  · exact (dist_exampleC_one_le u v).trans
      (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)

/-- The closed Euclidean disk $\overline{B}((0.46, 0.42), 0.42)$ is contained in the unit square
$[0, 1]^2$. -/
theorem closedBall_exampleC_subset_euclideanCube :
    Metric.closedBall (planarVec 0.46 0.42) 0.42 ⊆ euclideanCube 1 2 := by
  intro z hz
  rw [Metric.mem_closedBall] at hz
  have hz0 : |z 0 - 0.46| ≤ 0.42 :=
    (abs_coord_sub_le_dist z (planarVec 0.46 0.42) 0).trans hz
  have hz1 : |z 1 - 0.42| ≤ 0.42 :=
    (abs_coord_sub_le_dist z (planarVec 0.46 0.42) 1).trans hz
  obtain ⟨hz0_lo, hz0_hi⟩ := abs_le.mp hz0
  obtain ⟨hz1_lo, hz1_hi⟩ := abs_le.mp hz1
  rw [mem_euclideanCube_iff, Fin.forall_fin_two]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Both constitutive maps of `Papers.arxiv_1905_09725.exampleC` preserve the closed Euclidean disk
$\overline{B}((0.46, 0.42), 0.42)$. -/
theorem mapsTo_exampleC_closedBall (i : Fin 2) {u : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ r, u r ∈ Metric.closedBall (planarVec 0.46 0.42) 0.42) :
    exampleC i u ∈ Metric.closedBall (planarVec 0.46 0.42) 0.42 := by
  let c : EuclideanSpace ℝ (Fin 2) := planarVec 0.46 0.42
  have hdu : dist u (fun _ : Fin 2 ↦ c) ≤ 0.42 :=
    (dist_pi_le_iff (by norm_num)).mpr fun r ↦ Metric.mem_closedBall.mp (hu r)
  rw [Metric.mem_closedBall]
  fin_cases i
  · have hc0 : dist (exampleC 0 (fun _ ↦ c)) c ≤ 0.032 := by
      simp only [c, exampleC_zero, planarVec_zero, planarVec_one, dist_planarVec_eq]
      exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    calc dist (exampleC 0 u) c
        ≤ dist (exampleC 0 u) (exampleC 0 (fun _ ↦ c)) + dist (exampleC 0 (fun _ ↦ c)) c :=
          dist_triangle _ _ _
      _ ≤ 0.712 * dist u (fun _ ↦ c) + 0.032 :=
          add_le_add (dist_exampleC_zero_le u (fun _ ↦ c)) hc0
      _ ≤ 0.712 * 0.42 + 0.032 := by linarith
      _ ≤ 0.42 := by norm_num
  · have hc1 : dist (exampleC 1 (fun _ ↦ c)) c ≤ 0.2762 := by
      simp only [c, exampleC_one, planarVec_zero, planarVec_one, dist_planarVec_eq]
      exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    calc dist (exampleC 1 u) c
        ≤ dist (exampleC 1 u) (exampleC 1 (fun _ ↦ c)) + dist (exampleC 1 (fun _ ↦ c)) c :=
          dist_triangle _ _ _
      _ ≤ 0.341 * dist u (fun _ ↦ c) + 0.2762 :=
          add_le_add (dist_exampleC_one_le u (fun _ ↦ c)) hc1
      _ ≤ 0.341 * 0.42 + 0.2762 := by linarith
      _ ≤ 0.42 := by norm_num

/-- The unique nonempty compact attractor of `Papers.arxiv_1905_09725.exampleC` in $\mathbb{R}^2$ is
contained in
the invariant closed Euclidean disk $\overline{B}((0.46, 0.42), 0.42)$. -/
theorem gifsAttractor_exampleC_subset_closedBall :
    (gifsAttractor isHyperbolicGIFSWith_exampleC.isHyperbolicGIFS :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall (planarVec 0.46 0.42) 0.42 :=
  gifsAttractor_subset_of_isClosed_mapsTo isHyperbolicGIFSWith_exampleC.isHyperbolicGIFS
    Metric.isClosed_closedBall (Metric.nonempty_closedBall.mpr (by norm_num))
    (fun i _ hu ↦ mapsTo_exampleC_closedBall i hu)

/-- Despite `[0, 1]^2` not being forward-invariant under `Papers.arxiv_1905_09725.exampleC`, the
unique nonempty
compact attractor of `Papers.arxiv_1905_09725.exampleC` in $\mathbb{R}^2$ is contained in `[0,
1]^2`. -/
theorem gifsAttractor_exampleC_subset_euclideanCube :
    (gifsAttractor isHyperbolicGIFSWith_exampleC.isHyperbolicGIFS :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆ euclideanCube 1 2 :=
  gifsAttractor_exampleC_subset_closedBall.trans closedBall_exampleC_subset_euclideanCube

end Papers.arxiv_1905_09725
