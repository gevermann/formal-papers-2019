module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidyn Kassymov, Michael Ruzhansky,
   Durvudkhan Suragan, "Reverse integral Hardy inequality on metric measure spaces",
   arXiv:1911.11187 (v1), https://arxiv.org/abs/1911.11187. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1911_11187.Defs
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Homogeneous Lie Groups and General Reverse Hardy Obstructions

Formalization of the Subsection 3.1 carrier and general reverse Hardy obstructions (homogeneous Lie
groups, homogeneous quasi-norms, the unit quasi-sphere polarisation identity Eq. `(3.2)`,
power-weighted reverse Hardy functionals, and general failure of both the ball and exterior reverse
Hardy inequalities on every homogeneous Lie group) of Aidyn Kassymov, Michael Ruzhansky, and
Durvudkhan Suragan, *Reverse integral Hardy inequality on metric measure spaces*,
`arXiv:1911.11187v1`.

Concrete non-abelian instantiation on the 3D real Heisenberg Lie group `TauCeti.Nil` and the formal
refutations of Corollaries 3.1 and 3.2 are provided in `Papers.arxiv_1911_11187.NilGroup`.

## Main declarations

* `Papers.arxiv_1911_11187.HomogeneousLieGroup`: bundled homogeneous Lie group $\mathbb{G}$ on
  $\mathbb{R}^n$ equipped with smooth group operations, global coordinate diffeomorphism, positive
  dilation weights $\nu_1, \ldots, \nu_n > 0$ (`homogDim` $Q = \sum_i \nu_i$), group-automorphism
  dilations $D_\lambda$, left Haar measure, symmetric homogeneous quasi-norm $|\cdot|$, finite
  positive unit-quasi-sphere measure $\sigma$, and the polarisation formulas (`lintegral_polar` and
  `integral_polar`).
* `Papers.arxiv_1911_11187.not_homogeneousReverseHardyWith`: on every homogeneous Lie group
  $\mathbb{G}$, the ball reverse Hardy inequality fails for all $p \in (0, 1)$, $q < 0$,
  $\alpha, \beta \in \mathbb{R}$, and $C > 0$.
* `Papers.arxiv_1911_11187.not_homogeneousConjugateReverseHardyWith`: on every homogeneous Lie
  group $\mathbb{G}$, the exterior conjugate reverse Hardy inequality fails for all $p \in (0, 1)$,
  $q < 0$, $\alpha, \beta \in \mathbb{R}$, and $C > 0$.
* `Papers.arxiv_1911_11187.homogeneousConstantD1`,
  `Papers.arxiv_1911_11187.homogeneousConstantD2`: sharp-constant expressions in Corollaries 3.1
  and 3.2.

## Source correspondence

* Subsection 3.1 setup & Eq. `(3.2)` (`main.tex:631-663`): `HomogeneousLieGroup`,
  `HomogeneousLieGroup.homogDim`, `HomogeneousLieGroup.quasiBall`,
  `HomogeneousLieGroup.sphereArea`.
* General obstruction underlying Corollaries 3.1–3.2 (`main.tex:665-737`):
  `not_homogeneousReverseHardyWith`, `not_homogeneousConjugateReverseHardyWith`.

## Mathematical notes

In `main.tex:662`, the quasi-ball is printed as $B(x, r) := \{x \in \mathbb{G} : |x^{-1} y| < r\}$
with a bound-variable typo ($x$ instead of $y$); `HomogeneousLieGroup.quasiBall` uses
$\{y \in \mathbb{G} : |x^{-1} y| < r\}$.
-/

public section

namespace Papers.arxiv_1911_11187

open MeasureTheory Metric Filter Set Manifold
open scoped ENNReal NNReal Topology ContDiff Manifold

/-- A homogeneous Lie group $\mathbb{G}$ on $\mathbb{R}^n$: a smooth Lie group diffeomorphic to
$\mathbb{R}^n$ equipped with positive dilation exponents $\nu_1, \ldots, \nu_n > 0$,
group-automorphism dilations $D_\lambda$, left Haar measure, a continuous symmetric homogeneous
quasi-norm $|\cdot|$, and a positive finite Borel surface measure $\sigma$ on the unit quasi-sphere
satisfying the polar coordinate formula. -/
structure HomogeneousLieGroup where
  /-- Underlying group and smooth manifold carrier $\mathbb{G}$. -/
  Carrier : Type
  /-- Coordinate dimension $n \ge 1$ of $\mathbb{G} \cong \mathbb{R}^n$. -/
  dim : ℕ
  dim_pos : 0 < dim
  [group : Group Carrier]
  [topSpace : TopologicalSpace Carrier]
  [t2Space : T2Space Carrier]
  [measSpace : MeasurableSpace Carrier]
  [borelSpace : BorelSpace Carrier]
  /-- Model normed space for the manifold structure on $\mathbb{G}$. -/
  Model : Type
  [normedModel : NormedAddCommGroup Model]
  [spaceModel : NormedSpace ℝ Model]
  [charted : ChartedSpace Model Carrier]
  [isManifold : IsManifold 𝓘(ℝ, Model) ∞ Carrier]
  [lieGroup : LieGroup 𝓘(ℝ, Model) ∞ Carrier]
  /-- Global smooth coordinate diffeomorphism $\mathbb{G} \simeq \mathbb{R}^n$ mapping
  $1 \mapsto 0$. -/
  coords : Carrier ≃ₘ⟮𝓘(ℝ, Model), 𝓘(ℝ, Fin dim → ℝ)⟯ (Fin dim → ℝ)
  coords_one : coords 1 = 0
  /-- Positive dilation exponents $\nu_1, \ldots, \nu_n > 0$. -/
  exponents : Fin dim → ℝ
  exponents_pos : ∀ i, 0 < exponents i
  /-- Family of dilations $D_r : \mathbb{G} \to \mathbb{G}$, acting as group automorphisms for
  $r > 0$. -/
  dilation : ℝ → Carrier → Carrier
  dilation_isMulAut : ∀ {r : ℝ}, 0 < r → ∃ φ : Carrier ≃* Carrier, ∀ x, dilation r x = φ x
  coords_dilation : ∀ {r : ℝ}, 0 < r → ∀ (x : Carrier) (i : Fin dim),
    coords (dilation r x) i = r ^ exponents i * coords x i
  /-- Left Haar measure on $\mathbb{G}$. -/
  haar : Measure Carrier
  [isHaar : haar.IsHaarMeasure]
  [sigmaFiniteHaar : SigmaFinite haar]
  /-- Continuous symmetric homogeneous quasi-norm $|\cdot| : \mathbb{G} \to [0, \infty)$. -/
  quasiNorm : Carrier → ℝ
  continuous_quasiNorm : Continuous quasiNorm
  quasiNorm_nonneg : ∀ x, 0 ≤ quasiNorm x
  quasiNorm_inv : ∀ x, quasiNorm x⁻¹ = quasiNorm x
  quasiNorm_dilation : ∀ {r : ℝ}, 0 < r → ∀ x, quasiNorm (dilation r x) = r * quasiNorm x
  quasiNorm_eq_zero : ∀ x, quasiNorm x = 0 ↔ x = 1
  /-- Positive finite Borel measure $\sigma$ on the unit quasi-sphere
  $\mathfrak{S} = \{x \in \mathbb{G} : |x| = 1\}$. -/
  sphereMeasure : Measure {x : Carrier // quasiNorm x = 1}
  sphereMeasure_univ_pos : 0 < sphereMeasure univ
  sphereMeasure_univ_lt_top : sphereMeasure univ < ⊤
  /-- Extended-real polarisation formula on $\mathbb{G}$. -/
  lintegral_polar : ∀ ⦃f : Carrier → ℝ≥0∞⦄, Measurable f →
    ∫⁻ x, f x ∂haar =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ y : {x : Carrier // quasiNorm x = 1},
          f (dilation r y.1) * ENNReal.ofReal (r ^ ((∑ i, exponents i) - 1)) ∂sphereMeasure
  /-- Bochner $L^1(\mathbb{G})$ polarisation formula on $\mathbb{G}$. -/
  integral_polar : ∀ ⦃f : Carrier → ℝ⦄, Integrable f haar →
    ∫ x, f x ∂haar =
      ∫ r in Ioi (0 : ℝ),
        ∫ y : {x : Carrier // quasiNorm x = 1},
          f (dilation r y.1) * r ^ ((∑ i, exponents i) - 1) ∂sphereMeasure

attribute [local instance] HomogeneousLieGroup.group HomogeneousLieGroup.topSpace
  HomogeneousLieGroup.t2Space HomogeneousLieGroup.measSpace HomogeneousLieGroup.borelSpace
  HomogeneousLieGroup.normedModel HomogeneousLieGroup.spaceModel HomogeneousLieGroup.charted
  HomogeneousLieGroup.isManifold HomogeneousLieGroup.lieGroup HomogeneousLieGroup.isHaar
  HomogeneousLieGroup.sigmaFiniteHaar

namespace HomogeneousLieGroup

/-- Homogeneous dimension $Q := \nu_1 + \cdots + \nu_n > 0$ of a homogeneous Lie group. -/
noncomputable def homogDim (G : HomogeneousLieGroup) : ℝ :=
  ∑ i, G.exponents i

theorem homogDim_def (G : HomogeneousLieGroup) : G.homogDim = ∑ i, G.exponents i := by
  rfl

/-- Strict positivity $Q > 0$ of the homogeneous dimension. -/
theorem homogDim_pos (G : HomogeneousLieGroup) : 0 < G.homogDim := by
  rw [homogDim_def]
  have hne : (Finset.univ : Finset (Fin G.dim)).Nonempty :=
    ⟨⟨0, G.dim_pos⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ ↦ G.exponents_pos i) hne

/-- Open quasi-ball $B(x, r) := \{y \in \mathbb{G} : |x^{-1} y| < r\}$ centered at $x$ of radius
$r$. -/
def quasiBall (G : HomogeneousLieGroup) (x : G.Carrier) (r : ℝ) : Set G.Carrier :=
  {y : G.Carrier | G.quasiNorm (x⁻¹ * y) < r}

@[simp]
theorem mem_quasiBall_iff (G : HomogeneousLieGroup) {x y : G.Carrier} {r : ℝ} :
    y ∈ G.quasiBall x r ↔ G.quasiNorm (x⁻¹ * y) < r :=
  Iff.rfl

theorem mem_quasiBall_one_iff (G : HomogeneousLieGroup) {y : G.Carrier} {r : ℝ} :
    y ∈ G.quasiBall 1 r ↔ G.quasiNorm y < r := by
  simp [quasiBall]

/-- Measurability of open quasi-balls at the identity. -/
theorem measurableSet_quasiBall_one (G : HomogeneousLieGroup) (r : ℝ) :
    MeasurableSet (G.quasiBall 1 r) := by
  have hopen : IsOpen {y : G.Carrier | G.quasiNorm y < r} :=
    isOpen_lt G.continuous_quasiNorm continuous_const
  simpa [quasiBall] using hopen.measurableSet

/-- Surface area $|\mathfrak{S}| = \sigma(\mathfrak{S}) \in (0, \infty)$ of the unit quasi-sphere
as a positive real number. -/
noncomputable def sphereArea (G : HomogeneousLieGroup) : ℝ :=
  (G.sphereMeasure univ).toReal

/-- Strict positivity $|\mathfrak{S}| > 0$ of the unit quasi-sphere area. -/
theorem sphereArea_pos (G : HomogeneousLieGroup) : 0 < G.sphereArea :=
  ENNReal.toReal_pos G.sphereMeasure_univ_pos.ne' G.sphereMeasure_univ_lt_top.ne

end HomogeneousLieGroup

/-- Left-hand side functional of the homogeneous-group reverse integral Hardy inequality:
$$\left[\int_{\mathbb{G}} \left(\int_{B(0, |x|)} f(y)\,dy\right)^q |x|^\alpha\,dx\right]^{1/q}.$$ -/
noncomputable def homogeneousReverseHardyLHS (G : HomogeneousLieGroup) (q α : ℝ)
    (f : G.Carrier → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, (∫⁻ y in G.quasiBall 1 (G.quasiNorm x), ENNReal.ofReal (f y) ∂G.haar) ^ q *
    ENNReal.ofReal (G.quasiNorm x ^ α) ∂G.haar) ^ (1 / q)

theorem homogeneousReverseHardyLHS_def (G : HomogeneousLieGroup) (q α : ℝ) (f : G.Carrier → ℝ) :
    homogeneousReverseHardyLHS G q α f =
      (∫⁻ x, (∫⁻ y in G.quasiBall 1 (G.quasiNorm x), ENNReal.ofReal (f y) ∂G.haar) ^ q *
        ENNReal.ofReal (G.quasiNorm x ^ α) ∂G.haar) ^ (1 / q) := by
  rfl

/-- Left-hand side functional of the homogeneous-group conjugate reverse integral Hardy inequality:
$$\left[\int_{\mathbb{G}} \left(\int_{\mathbb{G} \setminus B(0, |x|)} f(y)\,dy\right)^q
  |x|^\alpha\,dx\right]^{1/q}.$$ -/
noncomputable def homogeneousConjugateReverseHardyLHS (G : HomogeneousLieGroup) (q α : ℝ)
    (f : G.Carrier → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, (∫⁻ y in (G.quasiBall 1 (G.quasiNorm x))ᶜ, ENNReal.ofReal (f y) ∂G.haar) ^ q *
    ENNReal.ofReal (G.quasiNorm x ^ α) ∂G.haar) ^ (1 / q)

theorem homogeneousConjugateReverseHardyLHS_def (G : HomogeneousLieGroup) (q α : ℝ)
    (f : G.Carrier → ℝ) :
    homogeneousConjugateReverseHardyLHS G q α f =
      (∫⁻ x, (∫⁻ y in (G.quasiBall 1 (G.quasiNorm x))ᶜ, ENNReal.ofReal (f y) ∂G.haar) ^ q *
        ENNReal.ofReal (G.quasiNorm x ^ α) ∂G.haar) ^ (1 / q) := by
  rfl

/-- Right-hand side functional $\left(\int_{\mathbb{G}} f(x)^p |x|^\beta\,dx\right)^{1/p}$ on a
homogeneous Lie group. -/
noncomputable def homogeneousReverseHardyRHS (G : HomogeneousLieGroup) (p β : ℝ)
    (f : G.Carrier → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (G.quasiNorm x ^ β) ∂G.haar) ^ (1 / p)

theorem homogeneousReverseHardyRHS_def (G : HomogeneousLieGroup) (p β : ℝ) (f : G.Carrier → ℝ) :
    homogeneousReverseHardyRHS G p β f =
      (∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (G.quasiNorm x ^ β) ∂G.haar) ^ (1 / p) := by
  rfl

/-- Predicate asserting the homogeneous-group reverse integral Hardy inequality on $\mathbb{G}$ with
constant $C$. -/
def HomogeneousReverseHardyWith (G : HomogeneousLieGroup) (p q α β C : ℝ) : Prop :=
  ∀ f : G.Carrier → ℝ, (∀ x, 0 ≤ f x) → Measurable f →
    ENNReal.ofReal C * homogeneousReverseHardyRHS G p β f ≤
      homogeneousReverseHardyLHS G q α f

@[simp]
theorem homogeneousReverseHardyWith_iff (G : HomogeneousLieGroup) (p q α β C : ℝ) :
    HomogeneousReverseHardyWith G p q α β C ↔
      ∀ f : G.Carrier → ℝ, (∀ x, 0 ≤ f x) → Measurable f →
        ENNReal.ofReal C * homogeneousReverseHardyRHS G p β f ≤
          homogeneousReverseHardyLHS G q α f :=
  Iff.rfl

/-- Predicate asserting the homogeneous-group conjugate reverse integral Hardy inequality on
$\mathbb{G}$ with constant $C$. -/
def HomogeneousConjugateReverseHardyWith (G : HomogeneousLieGroup) (p q α β C : ℝ) : Prop :=
  ∀ f : G.Carrier → ℝ, (∀ x, 0 ≤ f x) → Measurable f →
    ENNReal.ofReal C * homogeneousReverseHardyRHS G p β f ≤
      homogeneousConjugateReverseHardyLHS G q α f

@[simp]
theorem homogeneousConjugateReverseHardyWith_iff (G : HomogeneousLieGroup) (p q α β C : ℝ) :
    HomogeneousConjugateReverseHardyWith G p q α β C ↔
      ∀ f : G.Carrier → ℝ, (∀ x, 0 ≤ f x) → Measurable f →
        ENNReal.ofReal C * homogeneousReverseHardyRHS G p β f ≤
          homogeneousConjugateReverseHardyLHS G q α f :=
  Iff.rfl

/-- Sharp-constant upper-bound expression
$\left(\frac{|\mathfrak{S}|}{|\alpha + Q|}\right)^{1/q}
 \left(\frac{|\mathfrak{S}|}{Q + \beta(1 - p')}\right)^{1/p'}$
for the homogeneous-group reverse Hardy inequality. -/
noncomputable def homogeneousConstantD1 (G : HomogeneousLieGroup) (p q α β : ℝ) : ℝ :=
  (G.sphereArea / |α + G.homogDim|) ^ (1 / q) *
    (G.sphereArea / (G.homogDim + β * (1 - conjugateExponent p))) ^ (1 / conjugateExponent p)

theorem homogeneousConstantD1_def (G : HomogeneousLieGroup) (p q α β : ℝ) :
    homogeneousConstantD1 G p q α β =
      (G.sphereArea / |α + G.homogDim|) ^ (1 / q) *
        (G.sphereArea / (G.homogDim + β * (1 - conjugateExponent p))) ^
          (1 / conjugateExponent p) := by
  rfl

/-- Sharp-constant upper-bound expression
$\left(\frac{|\mathfrak{S}|}{\alpha + Q}\right)^{1/q}
 \left(\frac{|\mathfrak{S}|}{|Q + \beta(1 - p')|}\right)^{1/p'}$
for the homogeneous-group conjugate reverse Hardy inequality. -/
noncomputable def homogeneousConstantD2 (G : HomogeneousLieGroup) (p q α β : ℝ) : ℝ :=
  (G.sphereArea / (α + G.homogDim)) ^ (1 / q) *
    (G.sphereArea / |G.homogDim + β * (1 - conjugateExponent p)|) ^ (1 / conjugateExponent p)

theorem homogeneousConstantD2_def (G : HomogeneousLieGroup) (p q α β : ℝ) :
    homogeneousConstantD2 G p q α β =
      (G.sphereArea / (α + G.homogDim)) ^ (1 / q) *
        (G.sphereArea / |G.homogDim + β * (1 - conjugateExponent p)|) ^
          (1 / conjugateExponent p) := by
  rfl

private lemma exists_quasiAnnulus_and_exterior_pos (G : HomogeneousLieGroup) :
    IsOpen {x : G.Carrier | 0 < G.quasiNorm x ∧ G.quasiNorm x < 1} ∧
      0 < G.haar {x : G.Carrier | 0 < G.quasiNorm x ∧ G.quasiNorm x < 1} ∧
      IsOpen {x : G.Carrier | 1 < G.quasiNorm x} ∧
      0 < G.haar {x : G.Carrier | 1 < G.quasiNorm x} := by
  have hS_ne : Nonempty {x : G.Carrier // G.quasiNorm x = 1} := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have : G.sphereMeasure univ = 0 := by simp [eq_empty_of_isEmpty (univ : Set _)]
    exact G.sphereMeasure_univ_pos.ne' this
  obtain ⟨y₀⟩ := hS_ne
  have hU_in_open : IsOpen {x : G.Carrier | 0 < G.quasiNorm x ∧ G.quasiNorm x < 1} :=
    (isOpen_lt continuous_const G.continuous_quasiNorm).inter
      (isOpen_lt G.continuous_quasiNorm continuous_const)
  have hU_out_open : IsOpen {x : G.Carrier | 1 < G.quasiNorm x} :=
    isOpen_lt continuous_const G.continuous_quasiNorm
  have hU_in_ne : {x : G.Carrier | 0 < G.quasiNorm x ∧ G.quasiNorm x < 1}.Nonempty := by
    refine ⟨G.dilation (1 / 2) y₀.1, ?_⟩
    have hqn : G.quasiNorm (G.dilation (1 / 2) y₀.1) = 1 / 2 := by
      rw [G.quasiNorm_dilation (by norm_num), y₀.2, mul_one]
    dsimp
    rw [hqn]
    norm_num
  have hU_out_ne : {x : G.Carrier | 1 < G.quasiNorm x}.Nonempty := by
    refine ⟨G.dilation 2 y₀.1, ?_⟩
    have hqn : G.quasiNorm (G.dilation 2 y₀.1) = 2 := by
      rw [G.quasiNorm_dilation (by norm_num), y₀.2, mul_one]
    dsimp
    rw [hqn]
    norm_num
  exact ⟨hU_in_open, hU_in_open.measure_pos G.haar hU_in_ne, hU_out_open,
    hU_out_open.measure_pos G.haar hU_out_ne⟩

/-- On every homogeneous Lie group $\mathbb{G}$, no constant $C > 0$ satisfies
`HomogeneousReverseHardyWith G p q α β C` for $p \in (0, 1)$, $q < 0$, and $\alpha, \beta \in
\mathbb{R}$. -/
theorem not_homogeneousReverseHardyWith (G : HomogeneousLieGroup)
    {p q α β C : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q < 0) (hC : 0 < C) :
    ¬ HomogeneousReverseHardyWith G p q α β C := by
  intro hHardy
  obtain ⟨hU_in_open, hU_in_pos, hU_out_open, hU_out_pos⟩ :=
    exists_quasiAnnulus_and_exterior_pos G
  let U_in : Set G.Carrier := {x | 0 < G.quasiNorm x ∧ G.quasiNorm x < 1}
  let U_out : Set G.Carrier := {x | 1 < G.quasiNorm x}
  let f : G.Carrier → ℝ := U_out.indicator fun _ ↦ (1 : ℝ)
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_meas : Measurable f := measurable_const.indicator hU_out_open.measurableSet
  have hineq := (homogeneousReverseHardyWith_iff G p q α β C).mp hHardy f hf0 hf_meas
  have hLHS_zero : homogeneousReverseHardyLHS G q α f = 0 := by
    rw [homogeneousReverseHardyLHS_def]
    have houter_top :
        (∫⁻ x, (∫⁻ y in G.quasiBall 1 (G.quasiNorm x), ENNReal.ofReal (f y) ∂G.haar) ^ q *
          ENNReal.ofReal (G.quasiNorm x ^ α) ∂G.haar) = ⊤ := by
      have hge :
          ∫⁻ _ in U_in, (⊤ : ℝ≥0∞) ∂G.haar ≤
            ∫⁻ x, (∫⁻ y in G.quasiBall 1 (G.quasiNorm x), ENNReal.ofReal (f y) ∂G.haar) ^ q *
              ENNReal.ofReal (G.quasiNorm x ^ α) ∂G.haar := by
        calc
          ∫⁻ _ in U_in, (⊤ : ℝ≥0∞) ∂G.haar =
              ∫⁻ x in U_in,
                (∫⁻ y in G.quasiBall 1 (G.quasiNorm x), ENNReal.ofReal (f y) ∂G.haar) ^ q *
                  ENNReal.ofReal (G.quasiNorm x ^ α) ∂G.haar := by
            refine setLIntegral_congr_fun hU_in_open.measurableSet fun x hx ↦ ?_
            have hinner0 :
                (∫⁻ y in G.quasiBall 1 (G.quasiNorm x), ENNReal.ofReal (f y) ∂G.haar) = 0 := by
              have hzero :
                  ∀ y ∈ G.quasiBall 1 (G.quasiNorm x), ENNReal.ofReal (f y) = 0 := by
                intro y hy
                have hy_lt1 : G.quasiNorm y < 1 :=
                  (G.mem_quasiBall_one_iff.mp hy).trans hx.2
                have hy_not : y ∉ U_out := fun hyo ↦ hy_lt1.not_gt hyo
                simp [f, hy_not]
              rw [setLIntegral_congr_fun (G.measurableSet_quasiBall_one _) hzero, lintegral_zero]
            have hpos_α : 0 < G.quasiNorm x ^ α := Real.rpow_pos_of_pos hx.1 α
            rw [hinner0, ENNReal.zero_rpow_of_neg hq,
              ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos_α).ne']
          _ ≤ _ := setLIntegral_le_lintegral _ _
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hU_in_pos.ne'] at hge
      exact top_le_iff.mp hge
    rw [houter_top, ENNReal.top_rpow_of_neg (one_div_neg.mpr hq)]
  have hRHS_pos : 0 < ENNReal.ofReal C * homogeneousReverseHardyRHS G p β f := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC).ne' ?_
    rw [homogeneousReverseHardyRHS_def]
    intro hrpow0
    rcases ENNReal.rpow_eq_zero_iff.mp hrpow0 with ⟨hint0, _⟩ | ⟨_, hneg⟩
    · have hU_int0 : ∫⁻ x in U_out, ENNReal.ofReal (G.quasiNorm x ^ β) ∂G.haar = 0 := by
        refine le_antisymm ?_ bot_le
        calc
          ∫⁻ x in U_out, ENNReal.ofReal (G.quasiNorm x ^ β) ∂G.haar =
              ∫⁻ x in U_out, ENNReal.ofReal (f x) ^ p *
                ENNReal.ofReal (G.quasiNorm x ^ β) ∂G.haar := by
            refine setLIntegral_congr_fun hU_out_open.measurableSet fun x hx ↦ ?_
            simp [f, hx]
          _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (G.quasiNorm x ^ β) ∂G.haar :=
            setLIntegral_le_lintegral _ _
          _ = 0 := hint0
      have hmeas_w : Measurable fun x ↦ ENNReal.ofReal (G.quasiNorm x ^ β) :=
        ENNReal.measurable_ofReal.comp (G.continuous_quasiNorm.measurable.pow_const β)
      rw [lintegral_eq_zero_iff hmeas_w] at hU_int0
      have hfalse : ∀ᵐ _ ∂(G.haar.restrict U_out), False := by
        filter_upwards [hU_int0, ae_restrict_mem hU_out_open.measurableSet] with x hx hxo
        have hxpos : 0 < G.quasiNorm x := zero_lt_one.trans hxo
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hxpos β)).ne' hx
      rw [ae_iff] at hfalse
      simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact hU_out_pos.ne' hfalse
    · linarith [one_div_pos.mpr hp.1]
  rw [hLHS_zero] at hineq
  exact hRHS_pos.not_ge hineq

/-- On every homogeneous Lie group $\mathbb{G}$, no constant $C > 0$ satisfies
`HomogeneousConjugateReverseHardyWith G p q α β C` for $p \in (0, 1)$, $q < 0$, and
$\alpha, \beta \in \mathbb{R}$. -/
theorem not_homogeneousConjugateReverseHardyWith (G : HomogeneousLieGroup)
    {p q α β C : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q < 0) (hC : 0 < C) :
    ¬ HomogeneousConjugateReverseHardyWith G p q α β C := by
  intro hHardy
  obtain ⟨hU_in_open, hU_in_pos, hU_out_open, hU_out_pos⟩ :=
    exists_quasiAnnulus_and_exterior_pos G
  let U_in : Set G.Carrier := {x | 0 < G.quasiNorm x ∧ G.quasiNorm x < 1}
  let U_out : Set G.Carrier := {x | 1 < G.quasiNorm x}
  let f : G.Carrier → ℝ := U_in.indicator fun _ ↦ (1 : ℝ)
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_meas : Measurable f := measurable_const.indicator hU_in_open.measurableSet
  have hineq := (homogeneousConjugateReverseHardyWith_iff G p q α β C).mp hHardy f hf0 hf_meas
  have hLHS_zero : homogeneousConjugateReverseHardyLHS G q α f = 0 := by
    rw [homogeneousConjugateReverseHardyLHS_def]
    have houter_top :
        (∫⁻ x, (∫⁻ y in (G.quasiBall 1 (G.quasiNorm x))ᶜ, ENNReal.ofReal (f y) ∂G.haar) ^ q *
          ENNReal.ofReal (G.quasiNorm x ^ α) ∂G.haar) = ⊤ := by
      have hge :
          ∫⁻ _ in U_out, (⊤ : ℝ≥0∞) ∂G.haar ≤
            ∫⁻ x, (∫⁻ y in (G.quasiBall 1 (G.quasiNorm x))ᶜ, ENNReal.ofReal (f y) ∂G.haar) ^ q *
              ENNReal.ofReal (G.quasiNorm x ^ α) ∂G.haar := by
        calc
          ∫⁻ _ in U_out, (⊤ : ℝ≥0∞) ∂G.haar =
              ∫⁻ x in U_out,
                (∫⁻ y in (G.quasiBall 1 (G.quasiNorm x))ᶜ, ENNReal.ofReal (f y) ∂G.haar) ^ q *
                  ENNReal.ofReal (G.quasiNorm x ^ α) ∂G.haar := by
            refine setLIntegral_congr_fun hU_out_open.measurableSet fun x hx ↦ ?_
            have hinner0 :
                (∫⁻ y in (G.quasiBall 1 (G.quasiNorm x))ᶜ, ENNReal.ofReal (f y) ∂G.haar) = 0 := by
              have hzero :
                  ∀ y ∈ (G.quasiBall 1 (G.quasiNorm x))ᶜ, ENNReal.ofReal (f y) = 0 := by
                intro y hy
                have hy_ge1 : 1 ≤ G.quasiNorm y := by
                  have hge_x : G.quasiNorm x ≤ G.quasiNorm y :=
                    le_of_not_gt (by simpa using hy)
                  exact hx.le.trans hge_x
                have hy_not : y ∉ U_in := fun hyi ↦ hyi.2.not_ge hy_ge1
                simp [f, hy_not]
              rw [setLIntegral_congr_fun (G.measurableSet_quasiBall_one _).compl hzero,
                lintegral_zero]
            have hxpos : 0 < G.quasiNorm x := zero_lt_one.trans hx
            have hpos_α : 0 < G.quasiNorm x ^ α := Real.rpow_pos_of_pos hxpos α
            rw [hinner0, ENNReal.zero_rpow_of_neg hq,
              ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos_α).ne']
          _ ≤ _ := setLIntegral_le_lintegral _ _
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hU_out_pos.ne'] at hge
      exact top_le_iff.mp hge
    rw [houter_top, ENNReal.top_rpow_of_neg (one_div_neg.mpr hq)]
  have hRHS_pos : 0 < ENNReal.ofReal C * homogeneousReverseHardyRHS G p β f := by
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC).ne' ?_
    rw [homogeneousReverseHardyRHS_def]
    intro hrpow0
    rcases ENNReal.rpow_eq_zero_iff.mp hrpow0 with ⟨hint0, _⟩ | ⟨_, hneg⟩
    · have hU_int0 : ∫⁻ x in U_in, ENNReal.ofReal (G.quasiNorm x ^ β) ∂G.haar = 0 := by
        refine le_antisymm ?_ bot_le
        calc
          ∫⁻ x in U_in, ENNReal.ofReal (G.quasiNorm x ^ β) ∂G.haar =
              ∫⁻ x in U_in, ENNReal.ofReal (f x) ^ p *
                ENNReal.ofReal (G.quasiNorm x ^ β) ∂G.haar := by
            refine setLIntegral_congr_fun hU_in_open.measurableSet fun x hx ↦ ?_
            simp [f, hx]
          _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (G.quasiNorm x ^ β) ∂G.haar :=
            setLIntegral_le_lintegral _ _
          _ = 0 := hint0
      have hmeas_w : Measurable fun x ↦ ENNReal.ofReal (G.quasiNorm x ^ β) :=
        ENNReal.measurable_ofReal.comp (G.continuous_quasiNorm.measurable.pow_const β)
      rw [lintegral_eq_zero_iff hmeas_w] at hU_int0
      have hfalse : ∀ᵐ _ ∂(G.haar.restrict U_in), False := by
        filter_upwards [hU_int0, ae_restrict_mem hU_in_open.measurableSet] with x hx hxi
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hxi.1 β)).ne' hx
      rw [ae_iff] at hfalse
      simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact hU_in_pos.ne' hfalse
    · linarith [one_div_pos.mpr hp.1]
  rw [hLHS_zero] at hineq
  exact hRHS_pos.not_ge hineq

end Papers.arxiv_1911_11187
