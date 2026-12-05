module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Kumar Acharyya, Rakesh Bharati, and
   A. Deb Ray, "Rings and subrings of continuous functions with countable range",
   arXiv:1912.01826 (v1), https://arxiv.org/abs/1912.01826v1. Original paper copyright (c) 2019
   Sudip Kumar Acharyya, Rakesh Bharati, and A. Deb Ray, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Ring.Basic
public import Papers.arxiv_1912_01826.Defs
public import Papers.arxiv_1912_01826.StructureSpace

/-!
# The $m_c$-Topology on $C_c(X)$, $P$-Spaces, and Von Neumann Regularity

Formalization of Section 3 of Acharyya, Bharati, and Deb Ray (*Rings and subrings of continuous
functions with countable range*, `arXiv:1912.01826v1`, lines 172–290) under standard Lean axioms:

1. **The $m_c$-topology on $C_c(X)$**: positive units `IsPositiveUnit` of `countableRangeSubring X`,
   basic open balls `mcBall g u = {f | ∀ x, |f x - g x| < u x}`, topological basis
   `isTopologicalBasis_mcBasis` generating `mcTopology X`, the topological ring structure
   `isTopologicalRing_mcTopology`, fixed-scalar and pseudocompact $\mathbb{R}$-topological vector
   space continuity (together with a counterexample `not_continuousSMul_mcTopology_nat` on
   $\mathbb{N}$), openness of the unit group `{u | IsUnit u}`, properness of ideal closures, and
   closedness of all maximal ideals in `mcTopology X`.
2. **Gelfand--Kolmogoroff indexing $M_c^p$ on $\beta_0 X = \mathrm{Max}(C_c(X))$ and $Q_c(I)$**:
   equivalence $p \in \mathrm{cl}_{\beta_0 X}(\beta_0(Z(f))) \iff f \in p$, identification of
   $M_c^p = \{f \in C_c(X) \mid p \in \mathrm{cl}_{\beta_0 X}(\beta_0(Z(f)))\}$
   (`banaschewskiMaximalIdeal p`) with `p.asIdeal`, the cluster locus
   $Q_c(I) = \{p \in \beta_0 X \mid I \subseteq M_c^p\} = \bigcap_{f \in I}
   \mathrm{cl}_{\beta_0 X}(\beta_0(Z(f)))$ (`maximalHullCluster`), neighborhood membership
   `mem_of_closure_zeroSet_mem_nhdsSet`, and $m_c$-approximation with zero-set neighborhood
   enlargement `exists_abs_sub_le_and_closure_zeroSet_mem_nhdsSet`.
3. **Maximal ideal hull $\overline{I}$ and $P$-space characterization**: closedness and cluster
   characterization of `maximalIdealHull I`, identification of the $m_c$-closure of any ideal $I$
   with `maximalIdealHull I`, closedness characterization of ideals, and equivalence between
   `TopologicalSpace.IsPSpace X`, von Neumann regularity of $C_c(X)$, and $m_c$-closedness of all
   ideals of $C_c(X)$ on zero-dimensional spaces $X$.
4. **$z^\circ$-ideals, Kist's theorem, and uniqueness of $C_c(X)$ among von Neumann regular
   intermediate rings**: annihilator formula for `Ideal.minimalPrimeInter`, Kist's minimal-prime
   criterion (for general and reduced commutative rings), zero-divisor containment for proper
   $z^\circ$-ideals, $z^\circ$-ideal status of ideals in von Neumann regular rings, and the theorem
   that $C_c(X)$ is the sole intermediate ring $A \in \Sigma_c(X)$ that can be von Neumann regular.

## Source correspondence

Source paper: `arXiv:1912.01826v1` (*Rings and subrings of continuous functions with countable
range*, by S. K. Acharyya, R. Bharati, and A. Deb Ray), Section 3 (lines 172–290):

- Notation (line 175): `IsPositiveUnit`, `mcBall`, `mcBasis`, `mcTopology`,
  `isTopologicalBasis_mcBasis`, `isTopologicalRing_mcTopology`,
  `continuous_const_smul_mcTopology`, `continuousSMul_mcTopology_of_isPseudocompact`,
  `isOpen_setOf_isUnit_mcTopology`, `closureIdeal_mcTopology`,
  `ne_top_closureIdeal_mcTopology_of_ne_top`.
- Theorem 3.2 (`\label{t-3.2}`, line 178): `isClosed_of_isMaximal_mcTopology`.
- Section 3, line 183 ($M_c^p$): `banaschewskiMaximalIdeal`, `banaschewskiMaximalIdeal_eq_asIdeal`,
  `existsUnique_banaschewskiMaximalIdeal_eq`.
- Notation (line 186) & Theorem 3.4 (`\label{t-3.4}`, line 193): `maximalHullCluster`,
  `maximalHullCluster_eq_iInter_closure`.
- Theorem 3.5 (`\label{t-3.5}`, line 199): `mem_of_closure_zeroSet_mem_nhdsSet`.
- Theorem 3.6 (`\label{t-3.6}`, line 208): `exists_abs_sub_le_and_closure_zeroSet_mem_nhdsSet`.
- Notation $\overline{I}$ (line 224) & Theorem 3.7 (`\label{t-3.7}`, line 229): `maximalIdealHull`,
  `isClosed_maximalIdealHull_mcTopology`, `mem_maximalIdealHull_iff_maximalHullCluster_subset`.
- Theorem 3.8 (`\label{t-3.8}`, line 236): `closure_ideal_mcTopology_eq_maximalIdealHull`.
- Corollary 3.9 (`\label{c-3.9}`, line 242): `isClosed_ideal_mcTopology_iff_eq_maximalIdealHull`.
- Theorem 3.10 (`\label{t-3.10}`, line 245): `isPSpace_iff_forall_ideal_isClosed_mcTopology`.
- Theorem 3.11 (`\label{t-3.11}`, line 253): `mem_minimalPrimeInter_iff_annihilator_le`.
- Theorem 3.12 (`\label{t-3.12}`, line 257):
  `mem_minimalPrimes_iff_forall_exists_notMem_isNilpotent`,
  `mem_minimalPrimes_iff_forall_exists_notMem_mul_eq_zero`.
- Remark 3.13 (`\label{r-3.13}`, line 260): `mem_zeroDivisors_of_mem_minimalPrimes`,
  `subset_zeroDivisors_of_isZZeroIdeal`.
- Theorem 3.14 (`\label{t-3.15}`, line 266): `isZZeroIdeal_of_isVonNeumannRegular`.
- Theorem 3.16 (`\label{t-3.17}`, line 278):
  `IsCountableIntermediateRing.eq_countableRangeSubring_of_isVonNeumannRegular`.
- Theorem 3.17 (unlabelled, line 287):
  `IsCountableIntermediateRing`
  `.isVonNeumannRegular_iff_eq_countableRangeSubring_of_isPSpace`.

## Formalization notes

In `arXiv:1912.01826v1`, Section 3 (line 176) states that $C_c(X)$ equipped with the $m_c$-topology
is a topological vector space over $\mathbb{R}$ without assuming pseudocompactness of $X$. When $X$
is not pseudocompact—for instance $X = \mathbb{N}$ with the discrete topology—scalar multiplication
$\mathbb{R} \times C_c(X) \to C_c(X)$ fails to be continuous at $(0, \mathrm{id}_{\mathbb{N}})$
because $|r \cdot n|$ cannot remain bounded by $1$ across all $n \in \mathbb{N}$ for $r \neq 0$
(proved in `not_continuousSMul_mcTopology_nat`). Separate continuity for each fixed scalar
(`continuous_const_smul_mcTopology`) and full
`@ContinuousSMul ℝ (countableRangeSubring X) _ _ (mcTopology X)` when $X$ is pseudocompact
(`continuousSMul_mcTopology_of_isPseudocompact`) both hold under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_1912_01826

open Filter Function Set Topology

universe u

/-! ### 1. Positive units and the $m_c$-topology on $C_c(X)$ -/

section McTopologyDef

variable {X : Type*} [TopologicalSpace X]

/-- Canonical $\mathbb{R}$-module structure on $C_c(X)$ given by pointwise real scalar
multiplication. -/
instance instModuleCountableRangeSubring : Module ℝ (countableRangeSubring X) where
  smul c f := ⟨c • f.1, (f.2.image (c * ·)).mono <| by
    rintro _ ⟨x, rfl⟩; exact ⟨f.1 x, ⟨x, rfl⟩, rfl⟩⟩
  one_smul f := Subtype.ext (one_smul ℝ f.1)
  mul_smul a b f := Subtype.ext (mul_smul a b f.1)
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a f g := Subtype.ext (smul_add a f.1 g.1)
  add_smul a b f := Subtype.ext (add_smul a b f.1)
  zero_smul f := Subtype.ext (zero_smul ℝ f.1)

@[simp]
theorem coe_smul_countableRangeSubring (c : ℝ) (f : countableRangeSubring X) :
    ((c • f : countableRangeSubring X) : C(X, ℝ)) = c • (f : C(X, ℝ)) :=
  rfl

/-- An element $u \in C_c(X)$ is a unit if and only if $u(x) \neq 0$ for all $x \in X$. -/
theorem isUnit_countableRangeSubring_iff_forall_ne_zero {u : countableRangeSubring X} :
    IsUnit u ↔ ∀ x : X, u.1 x ≠ 0 := by
  refine ⟨fun ⟨v, hv⟩ x hux ↦ ?_, fun hne ↦ ?_⟩
  · have h1 : v.inv.1 x * u.1 x = 1 := by
      rw [← hv]; exact congrArg (fun k : countableRangeSubring X ↦ k.1 x) v.inv_mul
    simp [hux] at h1
  · let v : countableRangeSubring X :=
      ⟨⟨fun x ↦ (u.1 x)⁻¹, u.1.continuous.inv₀ hne⟩,
        (u.2.image Inv.inv).mono <| by rintro _ ⟨x, rfl⟩; exact ⟨u.1 x, ⟨x, rfl⟩, rfl⟩⟩
    exact ⟨⟨u, v, Subtype.ext (ContinuousMap.ext fun x ↦ mul_inv_cancel₀ (hne x)),
      Subtype.ext (ContinuousMap.ext fun x ↦ inv_mul_cancel₀ (hne x))⟩, rfl⟩

/-- A *positive unit* of $C_c(X)$ is a unit $u \in C_c(X)$ satisfying $u(x) > 0$ for all
$x \in X$. -/
def IsPositiveUnit (u : countableRangeSubring X) : Prop :=
  (∀ x : X, 0 < u.1 x) ∧ IsUnit u

lemma isPositiveUnit_def (u : countableRangeSubring X) :
    IsPositiveUnit u = ((∀ x : X, 0 < u.1 x) ∧ IsUnit u) :=
  rfl

/-- An element $u \in C_c(X)$ is a positive unit if and only if $u(x) > 0$ for all $x \in X$. -/
@[simp, grind =]
theorem isPositiveUnit_iff_forall_pos {u : countableRangeSubring X} :
    IsPositiveUnit u ↔ ∀ x : X, 0 < u.1 x :=
  ⟨fun h ↦ h.1, fun hpos ↦
    ⟨hpos, isUnit_countableRangeSubring_iff_forall_ne_zero.mpr fun x ↦ (hpos x).ne'⟩⟩

/-- Equivalent characterization of positive units of $C_c(X)$ via pointwise positivity and
continuous countable-range reciprocal $x \mapsto u(x)^{-1}$. -/
theorem isPositiveUnit_iff_forall_pos_and_continuous_inv {u : countableRangeSubring X} :
    IsPositiveUnit u ↔
      (∀ x : X, 0 < u.1 x) ∧ Continuous (fun x ↦ (u.1 x)⁻¹) ∧
        (Set.range fun x ↦ (u.1 x)⁻¹).Countable := by
  rw [isPositiveUnit_iff_forall_pos]
  refine ⟨fun hpos ↦ ⟨hpos, u.1.continuous.inv₀ fun x ↦ (hpos x).ne', ?_⟩, fun h ↦ h.1⟩
  exact (u.2.image Inv.inv).mono <| by rintro _ ⟨x, rfl⟩; exact ⟨u.1 x, ⟨x, rfl⟩, rfl⟩

private lemma isPositiveUnit_one : IsPositiveUnit (1 : countableRangeSubring X) :=
  isPositiveUnit_iff_forall_pos.mpr fun _ ↦ zero_lt_one

private lemma isPositiveUnit_mk_div {u w : countableRangeSubring X}
    (hu : IsPositiveUnit u) (hw : ∀ x : X, 0 < w.1 x) :
    ∃ v : countableRangeSubring X, IsPositiveUnit v ∧ ∀ x : X, v.1 x = u.1 x / w.1 x :=
  ⟨⟨⟨fun x ↦ u.1 x / w.1 x, u.1.continuous.div w.1.continuous fun x ↦ (hw x).ne'⟩,
      div_mem_countableRangeSubring_of_forall_ne_zero u.2 w.2 fun x ↦ (hw x).ne'⟩,
    isPositiveUnit_iff_forall_pos.mpr fun x ↦ div_pos (hu.1 x) (hw x), fun _ ↦ rfl⟩

private lemma isPositiveUnit_smul {c : ℝ} (hc : 0 < c) {u : countableRangeSubring X}
    (hu : IsPositiveUnit u) : IsPositiveUnit (c • u) :=
  isPositiveUnit_iff_forall_pos.mpr fun x ↦ mul_pos hc (hu.1 x)

private lemma isPositiveUnit_inf {u₁ u₂ : countableRangeSubring X}
    (hu₁ : IsPositiveUnit u₁) (hu₂ : IsPositiveUnit u₂) : IsPositiveUnit (u₁ ⊓ u₂) :=
  isPositiveUnit_iff_forall_pos.mpr fun x ↦ lt_min (hu₁.1 x) (hu₂.1 x)

private lemma isPositiveUnit_abs_of_isUnit {u : countableRangeSubring X} (hu : IsUnit u) :
    IsPositiveUnit |u| :=
  isPositiveUnit_iff_forall_pos.mpr fun x ↦
    abs_pos.mpr (isUnit_countableRangeSubring_iff_forall_ne_zero.mp hu x)

/-- The basic $m_c$-neighborhood $M(g, u) := \{f \in C_c(X) \mid \forall x \in X,\,
|f(x) - g(x)| < u(x)\}$ centered at $g \in C_c(X)$ of radius $u \in C_c(X)$. -/
def mcBall (g u : countableRangeSubring X) : Set (countableRangeSubring X) :=
  {f : countableRangeSubring X | ∀ x : X, |f.1 x - g.1 x| < u.1 x}

lemma mcBall_def (g u : countableRangeSubring X) :
    mcBall g u = {f : countableRangeSubring X | ∀ x : X, |f.1 x - g.1 x| < u.1 x} :=
  rfl

@[simp, grind =]
theorem mem_mcBall_iff {f g u : countableRangeSubring X} :
    f ∈ mcBall g u ↔ ∀ x : X, |f.1 x - g.1 x| < u.1 x :=
  Iff.rfl

theorem self_mem_mcBall {g u : countableRangeSubring X} (hu : IsPositiveUnit u) :
    g ∈ mcBall g u := fun x ↦ by
  simpa using hu.1 x

variable (X) in
/-- The family $\mathcal{B} = \{M(g, u) \mid g \in C_c(X),\, u \text{ a positive unit of } C_c(X)\}$
forming a topological basis for the $m_c$-topology on $C_c(X)$. -/
def mcBasis : Set (Set (countableRangeSubring X)) :=
  {B : Set (countableRangeSubring X) |
    ∃ (g u : countableRangeSubring X), IsPositiveUnit u ∧ B = mcBall g u}

variable (X) in
/-- The $m_c$-topology on $C_c(X)$, generated by the basic neighborhoods $M(g, u)$ as $g$ ranges
over $C_c(X)$ and $u$ ranges over positive units of $C_c(X)$. -/
@[instance_reducible]
def mcTopology : TopologicalSpace (countableRangeSubring X) :=
  TopologicalSpace.generateFrom (mcBasis X)

end McTopologyDef

/-- Auxiliary wrapper around `countableRangeSubring X` carrying the $m_c$-topology without
colliding with the subspace topology inherited from `C(X, ℝ)`. -/
structure McCarrier (X : Type*) [TopologicalSpace X] where
  /-- The underlying element of $C_c(X)$. -/
  val : countableRangeSubring X

private def mcEquiv (X : Type*) [TopologicalSpace X] : McCarrier X ≃ countableRangeSubring X where
  toFun := McCarrier.val
  invFun := McCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

section McTopologyCarrier

variable {X : Type*} [TopologicalSpace X]

/-- Induced $m_c$-topology on `McCarrier X`. -/
local instance instTopMcCarrier : TopologicalSpace (McCarrier X) :=
  TopologicalSpace.induced McCarrier.val (mcTopology X)

/-- Ring structure on `McCarrier X` transported from `countableRangeSubring X`. -/
local instance instRingMcCarrier : Ring (McCarrier X) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := congrArg McCarrier.mk (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := congrArg McCarrier.mk (zero_add a.val)
  add_zero a := congrArg McCarrier.mk (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := congrArg McCarrier.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg McCarrier.mk (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := congrArg McCarrier.mk (sub_eq_add_neg a.val b.val)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := congrArg McCarrier.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg McCarrier.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg McCarrier.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg McCarrier.mk (neg_add_cancel a.val)
  add_comm a b := congrArg McCarrier.mk (add_comm a.val b.val)
  mul a b := ⟨a.val * b.val⟩
  left_distrib a b c := congrArg McCarrier.mk (left_distrib a.val b.val c.val)
  right_distrib a b c := congrArg McCarrier.mk (right_distrib a.val b.val c.val)
  zero_mul a := congrArg McCarrier.mk (zero_mul a.val)
  mul_zero a := congrArg McCarrier.mk (mul_zero a.val)
  mul_assoc a b c := congrArg McCarrier.mk (mul_assoc a.val b.val c.val)
  one := ⟨1⟩
  one_mul a := congrArg McCarrier.mk (one_mul a.val)
  mul_one a := congrArg McCarrier.mk (mul_one a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := congrArg McCarrier.mk (pow_zero a.val)
  npow_succ n a := congrArg McCarrier.mk (pow_succ a.val n)
  natCast n := ⟨n⟩
  natCast_zero := congrArg McCarrier.mk Nat.cast_zero
  natCast_succ n := congrArg McCarrier.mk (Nat.cast_succ n)
  intCast n := ⟨n⟩
  intCast_ofNat n := congrArg McCarrier.mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg McCarrier.mk (Int.cast_negSucc n)

/-- $\mathbb{R}$-module structure on `McCarrier X` transported from `countableRangeSubring X`. -/
local instance instModuleMcCarrier : Module ℝ (McCarrier X) where
  smul c a := ⟨c • a.val⟩
  one_smul a := congrArg McCarrier.mk (one_smul ℝ a.val)
  mul_smul c d a := congrArg McCarrier.mk (mul_smul c d a.val)
  smul_zero c := congrArg McCarrier.mk (smul_zero c)
  smul_add c a b := congrArg McCarrier.mk (smul_add c a.val b.val)
  add_smul c d a := congrArg McCarrier.mk (add_smul c d a.val)
  zero_smul a := congrArg McCarrier.mk (zero_smul ℝ a.val)

lemma isOpen_preimage_val_iff {s : Set (countableRangeSubring X)} :
    IsOpen (McCarrier.val ⁻¹' s) ↔ @IsOpen (countableRangeSubring X) (mcTopology X) s := by
  refine ⟨fun h ↦ ?_, fun h ↦ @isOpen_induced _ _ (mcTopology X) McCarrier.val s h⟩
  obtain ⟨t, ht, hteq⟩ := (isOpen_induced_iff (t := mcTopology X)).mp h
  have hst : s = t := Set.ext fun f ↦ iff_of_eq (congrArg (McCarrier.mk f ∈ ·) hteq.symm)
  exact hst ▸ ht

lemma isOpen_image_val_iff {U : Set (McCarrier X)} :
    @IsOpen (countableRangeSubring X) (mcTopology X) (McCarrier.val '' U) ↔ IsOpen U := by
  have hpre : McCarrier.val ⁻¹' (McCarrier.val '' U) = U :=
    Set.preimage_image_eq U fun ⟨_⟩ ⟨_⟩ h ↦ congrArg McCarrier.mk h
  rw [← isOpen_preimage_val_iff, hpre]

lemma isClosed_preimage_val_iff {s : Set (countableRangeSubring X)} :
    IsClosed (McCarrier.val ⁻¹' s) ↔ @IsClosed (countableRangeSubring X) (mcTopology X) s := by
  rw [← @isOpen_compl_iff (McCarrier X) _ instTopMcCarrier,
    ← @isOpen_compl_iff (countableRangeSubring X) _ (mcTopology X),
    ← Set.preimage_compl, isOpen_preimage_val_iff]

lemma closure_preimage_val {s : Set (countableRangeSubring X)} :
    closure (McCarrier.val ⁻¹' s) =
      McCarrier.val ⁻¹' @closure (countableRangeSubring X) (mcTopology X) s := by
  have hind : @Topology.IsInducing (McCarrier X) (countableRangeSubring X)
      instTopMcCarrier (mcTopology X) McCarrier.val :=
    @Topology.IsInducing.mk (McCarrier X) (countableRangeSubring X)
      instTopMcCarrier (mcTopology X) McCarrier.val rfl
  rw [@Topology.IsInducing.closure_eq_preimage_closure_image _ _ McCarrier.val
    (mcTopology X) instTopMcCarrier hind (McCarrier.val ⁻¹' s),
    Set.image_preimage_eq s (fun f ↦ ⟨McCarrier.mk f, rfl⟩)]

lemma mem_closure_preimage_val_iff {s : Set (countableRangeSubring X)}
    {f : countableRangeSubring X} :
    McCarrier.mk f ∈ closure (McCarrier.val ⁻¹' s) ↔
      f ∈ @closure (countableRangeSubring X) (mcTopology X) s := by
  rw [closure_preimage_val]; rfl

private lemma exists_mcBall_subset_inter {f g₁ u₁ g₂ u₂ : countableRangeSubring X}
    (hf₁ : f ∈ mcBall g₁ u₁) (hf₂ : f ∈ mcBall g₂ u₂) :
    ∃ u : countableRangeSubring X, IsPositiveUnit u ∧ mcBall f u ⊆ mcBall g₁ u₁ ∩ mcBall g₂ u₂ := by
  let r₁ : countableRangeSubring X := u₁ - |f - g₁|
  let r₂ : countableRangeSubring X := u₂ - |f - g₂|
  have hr₁ : IsPositiveUnit r₁ := isPositiveUnit_iff_forall_pos.mpr fun x ↦ sub_pos.mpr (hf₁ x)
  have hr₂ : IsPositiveUnit r₂ := isPositiveUnit_iff_forall_pos.mpr fun x ↦ sub_pos.mpr (hf₂ x)
  refine ⟨r₁ ⊓ r₂, isPositiveUnit_inf hr₁ hr₂, fun h hh ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · have hlt : |h.1 x - f.1 x| < u₁.1 x - |f.1 x - g₁.1 x| :=
      (hh x).trans_le (inf_le_left : (r₁ ⊓ r₂).1 x ≤ r₁.1 x)
    linarith [abs_sub_le (h.1 x) (f.1 x) (g₁.1 x)]
  · have hlt : |h.1 x - f.1 x| < u₂.1 x - |f.1 x - g₂.1 x| :=
      (hh x).trans_le (inf_le_right : (r₁ ⊓ r₂).1 x ≤ r₂.1 x)
    linarith [abs_sub_le (h.1 x) (f.1 x) (g₂.1 x)]

/-- Every $m_c$-ball `mcBall g u` with `IsPositiveUnit u` is open in `mcTopology X`. -/
theorem isOpen_mcBall {g u : countableRangeSubring X} (hu : IsPositiveUnit u) :
    @IsOpen (countableRangeSubring X) (mcTopology X) (mcBall g u) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨g, u, hu, rfl⟩

private lemma mcBall_preimage_mem_nhds {x : McCarrier X} {u : countableRangeSubring X}
    (hu : IsPositiveUnit u) : McCarrier.val ⁻¹' mcBall x.val u ∈ 𝓝 x :=
  (isOpen_preimage_val_iff.mpr (isOpen_mcBall hu)).mem_nhds (self_mem_mcBall hu)

/-- Neighborhood characterization in `mcTopology X`: $s \in \mathcal{N}_{m_c}(g)$ if and only if
$M(g, u) \subseteq s$ for some positive unit $u \in C_c(X)$. -/
theorem mem_nhds_mcTopology_iff {g : countableRangeSubring X}
    {s : Set (countableRangeSubring X)} :
    s ∈ @nhds (countableRangeSubring X) (mcTopology X) g ↔
      ∃ u : countableRangeSubring X, IsPositiveUnit u ∧ mcBall g u ⊆ s := by
  have hind : @Topology.IsInducing (McCarrier X) (countableRangeSubring X)
      instTopMcCarrier (mcTopology X) McCarrier.val :=
    @Topology.IsInducing.mk (McCarrier X) (countableRangeSubring X)
      instTopMcCarrier (mcTopology X) McCarrier.val rfl
  have hnhds : s ∈ @nhds (countableRangeSubring X) (mcTopology X) g ↔
      McCarrier.val ⁻¹' s ∈ 𝓝 (McCarrier.mk g) := by
    rw [@Topology.IsInducing.nhds_eq_comap _ _ McCarrier.val (mcTopology X) instTopMcCarrier
      hind (McCarrier.mk g), Filter.mem_comap]
    exact ⟨fun hs ↦ ⟨s, hs, subset_rfl⟩, fun ⟨t, ht, hts⟩ ↦
      Filter.mem_of_superset ht fun f hf ↦ hts (show McCarrier.mk f ∈ McCarrier.val ⁻¹' t from hf)⟩
  rw [hnhds, mem_nhds_iff]
  refine ⟨?_, fun ⟨u, hu, hsub⟩ ↦
    ⟨McCarrier.val ⁻¹' mcBall g u, fun _ hx ↦ hsub hx,
      isOpen_preimage_val_iff.mpr (isOpen_mcBall hu), self_mem_mcBall hu⟩⟩
  rintro ⟨U, hUs, hUo, hgU⟩
  have hUo₀ : TopologicalSpace.GenerateOpen (mcBasis X) (McCarrier.val '' U) :=
    isOpen_image_val_iff.mpr hUo
  suffices ∀ V, TopologicalSpace.GenerateOpen (mcBasis X) V →
      ∀ g' ∈ V, ∃ u, IsPositiveUnit u ∧ mcBall g' u ⊆ V by
    obtain ⟨u, hu, hsub⟩ := this (McCarrier.val '' U) hUo₀ g ⟨McCarrier.mk g, hgU, rfl⟩
    exact ⟨u, hu, fun f hf ↦ hUs (by
      have hmem : McCarrier.mk f ∈ McCarrier.val ⁻¹' (McCarrier.val '' U) := hsub hf
      rwa [Set.preimage_image_eq U fun ⟨_⟩ ⟨_⟩ h ↦ congrArg McCarrier.mk h] at hmem)⟩
  intro V hV
  induction hV with
  | basic _ hB =>
    rcases hB with ⟨g₀, u₀, hu₀, rfl⟩
    intro g' hg'
    obtain ⟨u, hu, hsub⟩ := exists_mcBall_subset_inter hg' (self_mem_mcBall isPositiveUnit_one)
    exact ⟨u, hu, fun f hf ↦ (hsub hf).1⟩
  | univ => exact fun _ _ ↦ ⟨1, isPositiveUnit_one, Set.subset_univ _⟩
  | inter _ _ _ _ ih₁ ih₂ =>
    intro g' ⟨hg₁, hg₂⟩
    obtain ⟨u₁, hu₁, hsub₁⟩ := ih₁ g' hg₁
    obtain ⟨u₂, hu₂, hsub₂⟩ := ih₂ g' hg₂
    obtain ⟨u, hu, hsub⟩ :=
      exists_mcBall_subset_inter (self_mem_mcBall hu₁) (self_mem_mcBall hu₂)
    exact ⟨u, hu, fun f hf ↦ ⟨hsub₁ (hsub hf).1, hsub₂ (hsub hf).2⟩⟩
  | sUnion _ _ ih =>
    rintro g' ⟨W, hWS, hgW⟩
    obtain ⟨u, hu, hsub⟩ := ih W hWS g' hgW
    exact ⟨u, hu, hsub.trans (Set.subset_sUnion_of_mem hWS)⟩

private lemma mem_nhds_mcCarrier_iff {x : McCarrier X} {s : Set (McCarrier X)} :
    s ∈ 𝓝 x ↔ ∃ u : countableRangeSubring X, IsPositiveUnit u ∧
      McCarrier.val ⁻¹' mcBall x.val u ⊆ s := by
  refine ⟨fun hs ↦ ?_, fun ⟨u, hu, hsub⟩ ↦
    Filter.mem_of_superset (mcBall_preimage_mem_nhds hu) hsub⟩
  obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
  obtain ⟨u, hu, huU⟩ := mem_nhds_mcTopology_iff.mp
    (@IsOpen.mem_nhds _ (mcTopology X) _ _ (isOpen_image_val_iff.mpr hUo) ⟨x, hxU, rfl⟩)
  exact ⟨u, hu, fun ⟨f⟩ hf ↦ hUs (by
    have hmem : McCarrier.mk f ∈ McCarrier.val ⁻¹' (McCarrier.val '' U) := huU hf
    rwa [Set.preimage_image_eq U fun ⟨_⟩ ⟨_⟩ h ↦ congrArg McCarrier.mk h] at hmem)⟩

/-- The family `mcBasis X` is a topological basis for `mcTopology X`. -/
theorem isTopologicalBasis_mcBasis :
    @TopologicalSpace.IsTopologicalBasis (countableRangeSubring X) (mcTopology X) (mcBasis X) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (t := mcTopology X)
    (fun _ hB ↦ TopologicalSpace.isOpen_generateFrom_of_mem hB) fun f U hfU hUo ↦ ?_
  obtain ⟨u, hu, hsub⟩ :=
    mem_nhds_mcTopology_iff.mp (@IsOpen.mem_nhds _ (mcTopology X) _ _ hUo hfU)
  exact ⟨mcBall f u, ⟨f, u, hu, rfl⟩, self_mem_mcBall hu, hsub⟩

private lemma abs_mul_sub_mul_le (a a₀ b b₀ : ℝ) :
    |a * b - a₀ * b₀| ≤ |a - a₀| * |b - b₀| + |a - a₀| * |b₀| + |a₀| * |b - b₀| := by
  have hid : a * b - a₀ * b₀ = (a - a₀) * (b - b₀) + (a - a₀) * b₀ + a₀ * (b - b₀) := by ring
  rw [hid, ← abs_mul, ← abs_mul, ← abs_mul]
  exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

private lemma isTopologicalRing_mcCarrier : IsTopologicalRing (McCarrier X) := by
  refine
    { continuous_add := continuous_iff_continuousAt.mpr fun ⟨⟨f₀⟩, ⟨g₀⟩⟩ ↦ ?_
      continuous_mul := continuous_iff_continuousAt.mpr fun ⟨⟨f₀⟩, ⟨g₀⟩⟩ ↦ ?_
      continuous_neg := continuous_iff_continuousAt.mpr fun ⟨f₀⟩ ↦ ?_ }
  · rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    obtain ⟨w, hw, hw_sub⟩ := mem_nhds_mcCarrier_iff.mp hs
    let u : countableRangeSubring X := (1 / 2 : ℝ) • w
    have hu : IsPositiveUnit u := isPositiveUnit_smul (by norm_num) hw
    rw [nhds_prod_eq]
    refine Filter.eventually_of_mem
      (Filter.prod_mem_prod (mcBall_preimage_mem_nhds hu) (mcBall_preimage_mem_nhds hu))
      fun ⟨⟨f⟩, ⟨g⟩⟩ ⟨hf, hg⟩ ↦ hw_sub fun x ↦ ?_
    change |(f + g).1 x - (f₀ + g₀).1 x| < w.1 x
    have h1 : |f.1 x - f₀.1 x| < (1 / 2 : ℝ) * w.1 x := hf x
    have h2 : |g.1 x - g₀.1 x| < (1 / 2 : ℝ) * w.1 x := hg x
    have htri : |(f + g).1 x - (f₀ + g₀).1 x| ≤ |f.1 x - f₀.1 x| + |g.1 x - g₀.1 x| := by
      simpa [sub_add_sub_comm] using abs_add_le (f.1 x - f₀.1 x) (g.1 x - g₀.1 x)
    linarith
  · rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    obtain ⟨w, hw, hw_sub⟩ := mem_nhds_mcCarrier_iff.mp hs
    let w4 : countableRangeSubring X := (1 / 4 : ℝ) • w
    have hw4 : IsPositiveUnit w4 := isPositiveUnit_smul (by norm_num) hw
    obtain ⟨v₁, hv₁, hv₁_eq⟩ := isPositiveUnit_mk_div hw4 (w := |g₀| + 1)
      fun x ↦ by change 0 < |g₀.1 x| + 1; linarith [abs_nonneg (g₀.1 x)]
    obtain ⟨v₂, hv₂, hv₂_eq⟩ := isPositiveUnit_mk_div hw4 (w := |f₀| + 1)
      fun x ↦ by change 0 < |f₀.1 x| + 1; linarith [abs_nonneg (f₀.1 x)]
    have hu₁ : IsPositiveUnit (1 ⊓ v₁) := isPositiveUnit_inf isPositiveUnit_one hv₁
    rw [nhds_prod_eq]
    refine Filter.eventually_of_mem
      (Filter.prod_mem_prod (mcBall_preimage_mem_nhds hu₁) (mcBall_preimage_mem_nhds hv₂))
      fun ⟨⟨f⟩, ⟨g⟩⟩ ⟨hf, hg⟩ ↦ hw_sub fun x ↦ ?_
    change |(f * g).1 x - (f₀ * g₀).1 x| < w.1 x
    have hf_le1 : |f.1 x - f₀.1 x| ≤ 1 :=
      le_of_lt ((hf x).trans_le (inf_le_left : (1 ⊓ v₁).1 x ≤ 1))
    have hf_v1 : |f.1 x - f₀.1 x| ≤ v₁.1 x :=
      le_of_lt ((hf x).trans_le (inf_le_right : (1 ⊓ v₁).1 x ≤ v₁.1 x))
    have hg_v2 : |g.1 x - g₀.1 x| ≤ v₂.1 x := le_of_lt (hg x)
    have hden_g : 0 < |g₀.1 x| + 1 := by linarith [abs_nonneg (g₀.1 x)]
    have hden_f : 0 < |f₀.1 x| + 1 := by linarith [abs_nonneg (f₀.1 x)]
    have hw4_eq : w4.1 x = w.1 x / 4 := by change (1 / 4 : ℝ) * w.1 x = w.1 x / 4; ring
    have hb1 : |f.1 x - f₀.1 x| * |g.1 x - g₀.1 x| ≤ w.1 x / 4 := calc
      |f.1 x - f₀.1 x| * |g.1 x - g₀.1 x| ≤ 1 * v₂.1 x :=
        mul_le_mul hf_le1 hg_v2 (abs_nonneg _) zero_le_one
      _ ≤ (|f₀.1 x| + 1) * v₂.1 x :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (f₀.1 x)]) (hv₂.1 x).le
      _ = w4.1 x := by rw [hv₂_eq]; exact mul_div_cancel₀ _ hden_f.ne'
      _ = w.1 x / 4 := hw4_eq
    have hb2 : |f.1 x - f₀.1 x| * |g₀.1 x| ≤ w.1 x / 4 := calc
      |f.1 x - f₀.1 x| * |g₀.1 x| ≤ v₁.1 x * (|g₀.1 x| + 1) :=
        mul_le_mul hf_v1 (show |g₀.1 x| ≤ |g₀.1 x| + 1 by linarith) (abs_nonneg _) (hv₁.1 x).le
      _ = w4.1 x := by rw [hv₁_eq]; exact div_mul_cancel₀ _ hden_g.ne'
      _ = w.1 x / 4 := hw4_eq
    have hb3 : |f₀.1 x| * |g.1 x - g₀.1 x| ≤ w.1 x / 4 := calc
      |f₀.1 x| * |g.1 x - g₀.1 x| ≤ (|f₀.1 x| + 1) * v₂.1 x :=
        mul_le_mul (show |f₀.1 x| ≤ |f₀.1 x| + 1 by linarith) hg_v2 (abs_nonneg _) hden_f.le
      _ = w4.1 x := by rw [hv₂_eq]; exact mul_div_cancel₀ _ hden_f.ne'
      _ = w.1 x / 4 := hw4_eq
    have htri : |(f * g).1 x - (f₀ * g₀).1 x| ≤
        |f.1 x - f₀.1 x| * |g.1 x - g₀.1 x| + |f.1 x - f₀.1 x| * |g₀.1 x| +
          |f₀.1 x| * |g.1 x - g₀.1 x| :=
      abs_mul_sub_mul_le (f.1 x) (f₀.1 x) (g.1 x) (g₀.1 x)
    have hwx : 0 < w.1 x := hw.1 x
    linarith
  · rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    obtain ⟨w, hw, hw_sub⟩ := mem_nhds_mcCarrier_iff.mp hs
    refine Filter.eventually_of_mem (mcBall_preimage_mem_nhds hw) fun ⟨f⟩ hf ↦ hw_sub fun x ↦ ?_
    change |-f.1 x - -f₀.1 x| < w.1 x
    rw [neg_sub_neg, abs_sub_comm]
    exact hf x

private lemma continuous_of_mcCarrier_unary
    {φ : countableRangeSubring X → countableRangeSubring X}
    (h : Continuous fun x : McCarrier X ↦ McCarrier.mk (φ x.val)) :
    @Continuous (countableRangeSubring X) (countableRangeSubring X)
      (mcTopology X) (mcTopology X) φ := by
  rw [continuous_def]
  intro U hUo
  exact isOpen_preimage_val_iff.mp ((isOpen_preimage_val_iff.mpr hUo).preimage h)

private lemma continuous_of_mcCarrier_binary
    {φ : countableRangeSubring X → countableRangeSubring X → countableRangeSubring X}
    (h : Continuous fun p : McCarrier X × McCarrier X ↦ McCarrier.mk (φ p.1.val p.2.val)) :
    @Continuous (countableRangeSubring X × countableRangeSubring X) (countableRangeSubring X)
      (@instTopologicalSpaceProd _ _ (mcTopology X) (mcTopology X)) (mcTopology X)
      (fun p ↦ φ p.1 p.2) := by
  rw [continuous_def]
  intro U hUo
  have hpre : IsOpen ((fun p : McCarrier X × McCarrier X ↦ McCarrier.mk (φ p.1.val p.2.val)) ⁻¹'
      (McCarrier.val ⁻¹' U)) :=
    (isOpen_preimage_val_iff.mpr hUo).preimage h
  rw [@isOpen_prod_iff _ _ instTopMcCarrier instTopMcCarrier] at hpre
  rw [@isOpen_prod_iff _ _ (mcTopology X) (mcTopology X)]
  intro f g hfg
  obtain ⟨u, v, huo, hvo, hfu, hgv, huv⟩ := hpre ⟨f⟩ ⟨g⟩ hfg
  refine ⟨McCarrier.val '' u, McCarrier.val '' v, isOpen_image_val_iff.mpr huo,
    isOpen_image_val_iff.mpr hvo, ⟨⟨f⟩, hfu, rfl⟩, ⟨⟨g⟩, hgv, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨⟨⟨a'⟩, ha', rfl⟩, ⟨⟨b'⟩, hb', rfl⟩⟩
  exact huv (Set.mk_mem_prod ha' hb')

/-- Under `mcTopology X`, $C_c(X)$ is a topological ring. -/
theorem isTopologicalRing_mcTopology :
    @IsTopologicalRing (countableRangeSubring X) (mcTopology X) _ := by
  have _ : IsTopologicalRing (McCarrier X) := isTopologicalRing_mcCarrier
  exact @IsTopologicalRing.mk (countableRangeSubring X) (mcTopology X) _
    (@IsTopologicalSemiring.mk (countableRangeSubring X) (mcTopology X) _
      (@ContinuousAdd.mk (countableRangeSubring X) (mcTopology X) _
        (@continuous_of_mcCarrier_binary X _ (· + ·)
          (@continuous_add (McCarrier X) instTopMcCarrier _ _)))
      (@ContinuousMul.mk (countableRangeSubring X) (mcTopology X) _
        (@continuous_of_mcCarrier_binary X _ (· * ·)
          (@continuous_mul (McCarrier X) instTopMcCarrier _ _))))
    (@ContinuousNeg.mk (countableRangeSubring X) (mcTopology X) _
      (@continuous_of_mcCarrier_unary X _ (- ·)
        (@continuous_neg (McCarrier X) instTopMcCarrier _ _)))

/-- For every fixed scalar $c \in \mathbb{R}$, multiplication $f \mapsto c \cdot f$ is continuous
in `mcTopology X`. -/
theorem continuous_const_smul_mcTopology (c : ℝ) :
    @Continuous (countableRangeSubring X) (countableRangeSubring X)
      (mcTopology X) (mcTopology X) (fun f ↦ c • f) := by
  have _ : IsTopologicalRing (McCarrier X) := isTopologicalRing_mcCarrier
  let cElem : McCarrier X := ⟨⟨ContinuousMap.const X c, const_mem_countableRangeSubring c⟩⟩
  have hfun : (fun x : McCarrier X ↦ McCarrier.mk (c • x.val)) = fun x ↦ cElem * x :=
    funext fun _ ↦ congrArg McCarrier.mk (Subtype.ext (ContinuousMap.ext fun _ ↦ rfl))
  have hcont : Continuous fun x : McCarrier X ↦ McCarrier.mk (c • x.val) :=
    hfun ▸ ((continuous_const (y := cElem)).mul continuous_id)
  exact @continuous_of_mcCarrier_unary X _ (fun f ↦ c • f) hcont

/-- When $X$ is pseudocompact, $(C_c(X), m_c)$ is an $\mathbb{R}$-topological vector space
(`ContinuousSMul ℝ`). -/
theorem continuousSMul_mcTopology_of_isPseudocompact [TopologicalSpace.IsPseudocompact X] :
    @ContinuousSMul ℝ (countableRangeSubring X) _ _ (mcTopology X) := by
  have hmc : ContinuousSMul ℝ (McCarrier X) := by
    refine ⟨continuous_iff_continuousAt.mpr fun ⟨c₀, ⟨f₀⟩⟩ ↦ ?_⟩
    rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    obtain ⟨w, hw, hw_sub⟩ := mem_nhds_mcCarrier_iff.mp hs
    obtain ⟨Cf, hCf⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      (TopologicalSpace.IsPseudocompact.isBounded_range f₀.1)
    let M : ℝ := max Cf 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right Cf 1)
    have hfM : ∀ x : X, |f₀.1 x| ≤ M := fun x ↦ by
      have hx := Metric.mem_closedBall.mp (hCf ⟨x, rfl⟩)
      rw [dist_zero_right, Real.norm_eq_abs] at hx
      exact hx.trans (le_max_left Cf 1)
    obtain ⟨v, hv⟩ := hw.2
    obtain ⟨Bv, hBv⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      (TopologicalSpace.IsPseudocompact.isBounded_range (v.inv : countableRangeSubring X).1)
    let B : ℝ := max Bv 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right Bv 1)
    have hvB : ∀ x : X, 1 / B ≤ w.1 x := fun x ↦ by
      have hvx : |(v.inv : countableRangeSubring X).1 x| ≤ B := by
        have hx := Metric.mem_closedBall.mp (hBv ⟨x, rfl⟩)
        rw [dist_zero_right, Real.norm_eq_abs] at hx
        exact hx.trans (le_max_left Bv 1)
      have hmul : (v.inv : countableRangeSubring X).1 x * w.1 x = 1 := by
        have h1 : (v.inv * v.val).1 x = 1 :=
          congrArg (fun k : countableRangeSubring X ↦ k.1 x) v.inv_mul
        rwa [hv] at h1
      rw [div_le_iff₀ hB]
      have hle : |(v.inv : countableRangeSubring X).1 x| * w.1 x ≤ B * w.1 x :=
        mul_le_mul_of_nonneg_right hvx (hw.1 x).le
      have habs : (v.inv : countableRangeSubring X).1 x * w.1 x ≤
          |(v.inv : countableRangeSubring X).1 x| * w.1 x :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hw.1 x).le
      linarith
    let δ : ℝ := min 1 (1 / (4 * B * M))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    let u : countableRangeSubring X := ((1 / (4 * (|c₀| + 1))) : ℝ) • w
    have hu : IsPositiveUnit u := isPositiveUnit_smul (by positivity) hw
    rw [nhds_prod_eq]
    refine Filter.eventually_of_mem
      (Filter.prod_mem_prod (Metric.ball_mem_nhds c₀ hδ) (mcBall_preimage_mem_nhds hu))
      fun ⟨c, ⟨f⟩⟩ ⟨hc, hf⟩ ↦ hw_sub fun x ↦ ?_
    change |c * f.1 x - c₀ * f₀.1 x| < w.1 x
    have hc2 : |c - c₀| ≤ 1 / (4 * B * M) :=
      le_of_lt ((by simpa [Real.dist_eq] using hc : |c - c₀| < δ).trans_le (min_le_right _ _))
    have hf_lt : |f.1 x - f₀.1 x| < (1 / (4 * (|c₀| + 1))) * w.1 x := hf x
    have h1 : |c - c₀| * |f.1 x - f₀.1 x| ≤ w.1 x / 4 := by
      have hden : 1 ≤ B * M * (4 * (|c₀| + 1)) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (le_max_right Bv 1) (le_max_right Cf 1))
          (by linarith [abs_nonneg c₀])
      have hfac : (1 / (4 * B * M)) * (1 / (4 * (|c₀| + 1))) ≤ 1 / 4 := by
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      calc |c - c₀| * |f.1 x - f₀.1 x| ≤
          (1 / (4 * B * M)) * ((1 / (4 * (|c₀| + 1))) * w.1 x) :=
            mul_le_mul hc2 (le_of_lt hf_lt) (abs_nonneg _) (by positivity)
        _ = ((1 / (4 * B * M)) * (1 / (4 * (|c₀| + 1)))) * w.1 x := by ring
        _ ≤ (1 / 4) * w.1 x := mul_le_mul_of_nonneg_right hfac (hw.1 x).le
        _ = w.1 x / 4 := by ring
    have hM0 : M ≠ 0 := hM.ne'
    have h2 : |c - c₀| * |f₀.1 x| ≤ w.1 x / 4 := calc
      |c - c₀| * |f₀.1 x| ≤ (1 / (4 * B * M)) * M :=
        mul_le_mul hc2 (hfM x) (abs_nonneg _) (by positivity)
      _ = (1 / B) / 4 := by field_simp
      _ ≤ w.1 x / 4 := div_le_div_of_nonneg_right (hvB x) (by norm_num)
    have h3 : |c₀| * |f.1 x - f₀.1 x| ≤ w.1 x / 4 := by
      have hfac : |c₀| * (1 / (4 * (|c₀| + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [abs_nonneg c₀]
      calc |c₀| * |f.1 x - f₀.1 x| ≤ |c₀| * ((1 / (4 * (|c₀| + 1))) * w.1 x) :=
          mul_le_mul_of_nonneg_left (le_of_lt hf_lt) (abs_nonneg c₀)
        _ = (|c₀| * (1 / (4 * (|c₀| + 1)))) * w.1 x := by ring
        _ ≤ (1 / 4) * w.1 x := mul_le_mul_of_nonneg_right hfac (hw.1 x).le
        _ = w.1 x / 4 := by ring
    have hwx : 0 < w.1 x := hw.1 x
    calc |c * f.1 x - c₀ * f₀.1 x|
        ≤ |c - c₀| * |f.1 x - f₀.1 x| + |c - c₀| * |f₀.1 x| + |c₀| * |f.1 x - f₀.1 x| :=
          abs_mul_sub_mul_le c c₀ (f.1 x) (f₀.1 x)
      _ ≤ w.1 x / 4 + w.1 x / 4 + w.1 x / 4 := add_le_add (add_le_add h1 h2) h3
      _ < w.1 x := by linarith
  refine @ContinuousSMul.mk ℝ (countableRangeSubring X) _ _ (mcTopology X) ?_
  rw [continuous_def]
  intro U hUo
  have hpre : IsOpen ((fun p : ℝ × McCarrier X ↦ p.1 • p.2) ⁻¹' (McCarrier.val ⁻¹' U)) :=
    (isOpen_preimage_val_iff.mpr hUo).preimage hmc.continuous_smul
  rw [@isOpen_prod_iff ℝ (McCarrier X) _ instTopMcCarrier _] at hpre
  rw [@isOpen_prod_iff ℝ (countableRangeSubring X) _ (mcTopology X) _]
  intro c f hcf
  obtain ⟨u, v, huo, hvo, hcu, hfv, huv⟩ := hpre c ⟨f⟩ hcf
  refine ⟨u, McCarrier.val '' v, huo, isOpen_image_val_iff.mpr hvo, hcu, ⟨⟨f⟩, hfv, rfl⟩, ?_⟩
  rintro ⟨r, g⟩ ⟨hr, ⟨⟨g'⟩, hg', rfl⟩⟩
  exact huv (Set.mk_mem_prod hr hg')

/-- Counterexample on $\mathbb{N}$: scalar multiplication $\mathbb{R} \times C_c(\mathbb{N}) \to
C_c(\mathbb{N})$ is not continuous in `mcTopology ℕ` at $(0, \mathrm{id}_{\mathbb{N}})$. -/
theorem not_continuousSMul_mcTopology_nat :
    ¬ @ContinuousSMul ℝ (countableRangeSubring ℕ) _ _ (mcTopology ℕ) := by
  intro hsmul
  let g : McCarrier ℕ :=
    ⟨⟨⟨fun n : ℕ ↦ (n : ℝ), continuous_of_discreteTopology⟩, Set.countable_range _⟩⟩
  have hsmul_cont :=
    @ContinuousSMul.continuous_smul ℝ (countableRangeSubring ℕ) _ _ (mcTopology ℕ) hsmul
  have hpair : @Continuous ℝ (ℝ × countableRangeSubring ℕ) _
      (@instTopologicalSpaceProd _ _ _ (mcTopology ℕ)) (fun r : ℝ ↦ (r, g.val)) := by
    rw [@continuous_prodMk ℝ ℝ (countableRangeSubring ℕ) _ _ (mcTopology ℕ)]
    exact ⟨continuous_id, @continuous_const ℝ (countableRangeSubring ℕ) _ (mcTopology ℕ) g.val⟩
  have hcont : Continuous (fun r : ℝ ↦ r • g) := by
    rw [continuous_def]
    intro U hUo
    have hopen := @Continuous.isOpen_preimage _ _ (@instTopologicalSpaceProd _ _ _ (mcTopology ℕ))
      (mcTopology ℕ) _ hsmul_cont (McCarrier.val '' U) (isOpen_image_val_iff.mpr hUo)
    have hpre : ((fun r : ℝ ↦ r • g) ⁻¹' U) =
        (fun r : ℝ ↦ (r, g.val)) ⁻¹'
          ((fun p : ℝ × countableRangeSubring ℕ ↦ p.1 • p.2) ⁻¹' (McCarrier.val '' U)) := by
      ext r
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hr ↦ ⟨r • g, hr, rfl⟩, fun ⟨y, hy, hyr⟩ ↦ by cases y; cases hyr; exact hy⟩
    rw [hpre]
    exact @Continuous.isOpen_preimage ℝ (ℝ × countableRangeSubring ℕ) _
      (@instTopologicalSpaceProd _ _ _ (mcTopology ℕ)) _ hpair _ hopen
  have hnhds : McCarrier.val ⁻¹' mcBall (0 : countableRangeSubring ℕ) 1 ∈
      Filter.map (fun r : ℝ ↦ r • g) (𝓝 (0 : ℝ)) := by
    have h0 : (0 : ℝ) • g = 0 := zero_smul ℝ g
    exact hcont.continuousAt.tendsto (h0 ▸ mcBall_preimage_mem_nhds isPositiveUnit_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hr_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith
  have hlt : |((δ / 2) • g).val.1 n - (0 : countableRangeSubring ℕ).1 n| <
      (1 : countableRangeSubring ℕ).1 n := hball hr_mem n
  change |(δ / 2) * (n : ℝ) - 0| < 1 at hlt
  rw [sub_zero, abs_of_nonneg (mul_nonneg (half_pos hδ).le (Nat.cast_nonneg n))] at hlt
  have h2 : 2 < δ * (n : ℝ) := mul_comm (n : ℝ) δ ▸ (div_lt_iff₀ hδ).mp hn
  linarith

/-- The set of multiplicative units $\{u \in C_c(X) \mid \mathrm{IsUnit}\, u\}$ is open in
`mcTopology X`. -/
theorem isOpen_setOf_isUnit_mcTopology :
    @IsOpen (countableRangeSubring X) (mcTopology X) {u : countableRangeSubring X | IsUnit u} := by
  rw [← isOpen_preimage_val_iff, isOpen_iff_mem_nhds]
  intro ⟨u⟩ hu
  have hr : IsPositiveUnit ((1 / 2 : ℝ) • |u|) :=
    isPositiveUnit_smul (by norm_num) (isPositiveUnit_abs_of_isUnit hu)
  refine Filter.mem_of_superset (mcBall_preimage_mem_nhds hr) fun ⟨f⟩ hf ↦
    isUnit_countableRangeSubring_iff_forall_ne_zero.mpr fun x hfx0 ↦ ?_
  have hlt : |f.1 x - u.1 x| < (1 / 2 : ℝ) * |u.1 x| := hf x
  have hux_pos : 0 < |u.1 x| :=
    abs_pos.mpr (isUnit_countableRangeSubring_iff_forall_ne_zero.mp hu x)
  rw [hfx0, zero_sub, abs_neg] at hlt
  linarith

/-- The closure of an ideal $I$ of $C_c(X)$ in `mcTopology X`, packaged as an ideal of $C_c(X)$. -/
def closureIdeal_mcTopology (I : Ideal (countableRangeSubring X)) :
    Ideal (countableRangeSubring X) where
  carrier := @closure (countableRangeSubring X) (mcTopology X) (I : Set (countableRangeSubring X))
  add_mem' {a b} ha hb := by
    have _ : IsTopologicalRing (McCarrier X) := isTopologicalRing_mcCarrier
    exact mem_closure_preimage_val_iff.mp
      (map_mem_closure₂ continuous_add
        (mem_closure_preimage_val_iff.mpr ha) (mem_closure_preimage_val_iff.mpr hb)
        fun _ hx _ hy ↦ I.add_mem hx hy)
  zero_mem' := mem_closure_preimage_val_iff.mp
    (subset_closure I.zero_mem : (0 : McCarrier X) ∈ closure (McCarrier.val ⁻¹' (I : Set _)))
  smul_mem' c {a} ha := by
    have _ : IsTopologicalRing (McCarrier X) := isTopologicalRing_mcCarrier
    let cElem : McCarrier X := McCarrier.mk c
    have hmul : Continuous fun x : McCarrier X ↦ cElem * x :=
      (continuous_const (y := cElem)).mul continuous_id
    have hmem : cElem * McCarrier.mk a ∈ closure (McCarrier.val ⁻¹' (I : Set _)) :=
      map_mem_closure hmul (mem_closure_preimage_val_iff.mpr ha) fun _ hx ↦ I.mul_mem_left c hx
    exact mem_closure_preimage_val_iff.mp hmem

/-- The $m_c$-closure of any proper ideal $I \neq \top$ of $C_c(X)$ is again a proper ideal. -/
theorem ne_top_closureIdeal_mcTopology_of_ne_top {I : Ideal (countableRangeSubring X)}
    (hI : I ≠ ⊤) : closureIdeal_mcTopology I ≠ ⊤ := by
  intro htop
  have h1_id : (1 : countableRangeSubring X) ∈ closureIdeal_mcTopology I :=
    htop.symm ▸ Submodule.mem_top
  have h1_mem : (1 : countableRangeSubring X) ∈
      @closure (countableRangeSubring X) (mcTopology X) (I : Set (countableRangeSubring X)) :=
    h1_id
  obtain ⟨⟨u⟩, hu_unit, hu_I⟩ := mem_closure_iff.mp (mem_closure_preimage_val_iff.mpr h1_mem)
    (McCarrier.val ⁻¹' {u : countableRangeSubring X | IsUnit u})
    (isOpen_preimage_val_iff.mpr isOpen_setOf_isUnit_mcTopology) isUnit_one
  exact hI (Ideal.eq_top_of_isUnit_mem I hu_I hu_unit)

/-- Every maximal ideal of $C_c(X)$ is closed in `mcTopology X`. -/
theorem isClosed_of_isMaximal_mcTopology {M : Ideal (countableRangeSubring X)}
    (hM : M.IsMaximal) :
    @IsClosed (countableRangeSubring X) (mcTopology X) (M : Set (countableRangeSubring X)) := by
  have hle : (M : Set (countableRangeSubring X)) ⊆
      (closureIdeal_mcTopology M : Set (countableRangeSubring X)) := fun x hx ↦
    mem_closure_preimage_val_iff.mp (subset_closure hx)
  have heq : M = closureIdeal_mcTopology M :=
    hM.eq_of_le (ne_top_closureIdeal_mcTopology_of_ne_top hM.ne_top) hle
  rw [← isClosed_preimage_val_iff, ← closure_eq_iff_isClosed, closure_preimage_val]
  ext ⟨f⟩
  change f ∈ @closure (countableRangeSubring X) (mcTopology X) (M : Set _) ↔ f ∈ M
  exact SetLike.ext_iff.mp heq.symm f

end McTopologyCarrier

/-! ### 2. Gelfand--Kolmogoroff indexing $M_c^p$ on $\beta_0 X$ and $Q_c(I)$ -/

section BanaschewskiIndexing

variable {X : Type*} [TopologicalSpace X]

/-- A point $p \in \mathrm{Max}(C_c(X))$ lies in $\mathrm{cl}(\beta_0(Z(f)))$ if and only if
$f \in p$. -/
theorem mem_closure_image_fixedMaximalMap_zeroSet_iff
    (p : MaximalSpectrum (countableRangeSubring X)) (f : countableRangeSubring X) :
    p ∈ closure (IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X) ''
      f.1.zeroSet) ↔ f ∈ p.asIdeal := by
  let β₀ := IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X)
  refine ⟨fun hp ↦ ?_, fun hfp ↦ ?_⟩
  · have hsub : closure (β₀ '' f.1.zeroSet) ⊆ MaximalSpectrum.zeroLocus ({f} : Set _) :=
      (MaximalSpectrum.isClosed_zeroLocus {f}).closure_subset_iff.mpr <| by
        rintro _ ⟨x, hx, rfl⟩
        simp only [MaximalSpectrum.mem_zeroLocus, singleton_subset_iff, SetLike.mem_coe]
        exact hx
    exact hsub hp (Set.mem_singleton f)
  · rw [MaximalSpectrum.isTopologicalBasis_basic_opens.mem_closure_iff]
    rintro _ ⟨g, rfl⟩ hpg
    have hg_not : g ∉ p.asIdeal := hpg
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsup : p.asIdeal ⊔ Ideal.span ({g} : Set (countableRangeSubring X)) = ⊤ :=
      p.isMaximal.1.2 (p.asIdeal ⊔ Ideal.span ({g} : Set _))
        (lt_of_le_of_ne le_sup_left fun h ↦
          hg_not (h ▸ Submodule.mem_sup_right (Ideal.subset_span rfl)))
    obtain ⟨m, hm, k, hk_span, hmk⟩ := Submodule.mem_sup.mp
      (hsup.symm ▸ (Submodule.mem_top : (1 : countableRangeSubring X) ∈ _))
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.mp hk_span
    have hu_mem : m ^ 2 + f ^ 2 ∈ p.asIdeal := p.asIdeal.add_mem
      (pow_two m ▸ p.asIdeal.mul_mem_left m hm) (pow_two f ▸ p.asIdeal.mul_mem_left f hfp)
    have hu_unit : IsUnit (m ^ 2 + f ^ 2) :=
      isUnit_countableRangeSubring_iff_forall_ne_zero.mpr fun x ↦ by
        change (m.1 x) ^ 2 + (f.1 x) ^ 2 ≠ 0
        by_cases hfx : f.1 x = 0
        · have hgx : g.1 x = 0 := by
            by_contra hgx_ne
            have hmem : β₀ x ∈ (MaximalSpectrum.basicOpen g : Set _) ∩ (β₀ '' f.1.zeroSet) :=
              ⟨hgx_ne, ⟨x, hfx, rfl⟩⟩
            rw [hdisj] at hmem
            exact hmem
          have h1x : (m + h * g).1 x = 1 :=
            congrArg (fun q : countableRangeSubring X ↦ q.1 x) hmk
          change m.1 x + h.1 x * g.1 x = 1 at h1x
          rw [hgx, mul_zero, add_zero] at h1x
          rw [h1x, hfx]; norm_num
        · exact (add_pos_of_nonneg_of_pos (sq_nonneg (m.1 x)) (sq_pos_of_ne_zero hfx)).ne'
    exact p.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu_mem hu_unit)

/-- The Gelfand--Kolmogoroff maximal ideal
$M_c^p := \{f \in C_c(X) \mid p \in \mathrm{cl}_{\beta_0 X}(\beta_0(Z(f)))\}$ associated to
$p \in \mathrm{Max}(C_c(X))$. -/
def banaschewskiMaximalIdeal (p : MaximalSpectrum (countableRangeSubring X)) :
    Ideal (countableRangeSubring X) where
  carrier := {f : countableRangeSubring X |
    p ∈ closure (IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X) ''
      f.1.zeroSet)}
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, mem_closure_image_fixedMaximalMap_zeroSet_iff] at hf hg ⊢
    exact p.asIdeal.add_mem hf hg
  zero_mem' := by
    rw [Set.mem_ofPred_eq, mem_closure_image_fixedMaximalMap_zeroSet_iff]
    exact p.asIdeal.zero_mem
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq, mem_closure_image_fixedMaximalMap_zeroSet_iff, smul_eq_mul]
    exact p.asIdeal.mul_mem_left c ((mem_closure_image_fixedMaximalMap_zeroSet_iff p f).mp hf)

lemma banaschewskiMaximalIdeal_def (p : MaximalSpectrum (countableRangeSubring X)) :
    (banaschewskiMaximalIdeal p : Set (countableRangeSubring X)) =
      {f : countableRangeSubring X |
        p ∈ closure (IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X) ''
          f.1.zeroSet)} :=
  rfl

/-- Membership characterization of the Gelfand--Kolmogoroff ideal $M_c^p$. -/
theorem mem_banaschewskiMaximalIdeal_iff {p : MaximalSpectrum (countableRangeSubring X)}
    {f : countableRangeSubring X} :
    f ∈ banaschewskiMaximalIdeal p ↔
      p ∈ closure (IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X) ''
        f.1.zeroSet) :=
  Iff.rfl

/-- For every $p \in \mathrm{Max}(C_c(X))$, the Gelfand--Kolmogoroff ideal $M_c^p$ coincides with
$p.\mathrm{asIdeal}$. -/
@[simp]
theorem banaschewskiMaximalIdeal_eq_asIdeal (p : MaximalSpectrum (countableRangeSubring X)) :
    banaschewskiMaximalIdeal p = p.asIdeal :=
  Ideal.ext fun f ↦ mem_closure_image_fixedMaximalMap_zeroSet_iff p f

/-- Every maximal ideal of $C_c(X)$ equals $M_c^p$ for a unique
$p \in \mathrm{Max}(C_c(X))$. -/
theorem existsUnique_banaschewskiMaximalIdeal_eq {M : Ideal (countableRangeSubring X)}
    (hM : M.IsMaximal) :
    ∃! p : MaximalSpectrum (countableRangeSubring X), banaschewskiMaximalIdeal p = M := by
  refine ⟨⟨M, hM⟩, banaschewskiMaximalIdeal_eq_asIdeal ⟨M, hM⟩, fun p hp ↦ MaximalSpectrum.ext ?_⟩
  rw [← banaschewskiMaximalIdeal_eq_asIdeal p, hp]

/-- The cluster locus $Q_c(I) := \{p \in \mathrm{Max}(C_c(X)) \mid I \subseteq M_c^p\}$ of an
ideal $I$ in $C_c(X)$. -/
def maximalHullCluster (I : Ideal (countableRangeSubring X)) :
    Set (MaximalSpectrum (countableRangeSubring X)) :=
  {p : MaximalSpectrum (countableRangeSubring X) | I ≤ banaschewskiMaximalIdeal p}

lemma maximalHullCluster_def (I : Ideal (countableRangeSubring X)) :
    maximalHullCluster I =
      {p : MaximalSpectrum (countableRangeSubring X) | I ≤ banaschewskiMaximalIdeal p} :=
  rfl

@[simp, grind =]
theorem mem_maximalHullCluster_iff {I : Ideal (countableRangeSubring X)}
    {p : MaximalSpectrum (countableRangeSubring X)} :
    p ∈ maximalHullCluster I ↔ I ≤ banaschewskiMaximalIdeal p :=
  Iff.rfl

/-- For every ideal $I$ in $C_c(X)$, $Q_c(I) = \bigcap_{f \in I} \mathrm{cl}(\beta_0(Z(f)))$. -/
theorem maximalHullCluster_eq_iInter_closure (I : Ideal (countableRangeSubring X)) :
    maximalHullCluster I =
      ⋂ f ∈ I, closure (IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X) ''
        f.1.zeroSet) := by
  ext p
  simp only [mem_maximalHullCluster_iff, IsConcreteLE.le_iff, Set.mem_iInter,
    mem_banaschewskiMaximalIdeal_iff]

/-- If $f \in C_c(X)$, $I$ is an ideal in $C_c(X)$, and $\mathrm{cl}(\beta_0(Z(f)))$ is a
neighborhood of $Q_c(I)$ in $\mathrm{Max}(C_c(X))$, then $f \in I$. -/
theorem mem_of_closure_zeroSet_mem_nhdsSet {f : countableRangeSubring X}
    {I : Ideal (countableRangeSubring X)}
    (hnhds : closure (IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X) ''
      f.1.zeroSet) ∈ nhdsSet (maximalHullCluster I)) : f ∈ I := by
  let β₀ := IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X)
  obtain ⟨W, hWo, hQW, hWf⟩ := mem_nhdsSet_iff_exists.mp hnhds
  rw [maximalHullCluster_eq_iInter_closure] at hQW
  have hcov : Wᶜ ⊆ ⋃ g ∈ (I : Set (countableRangeSubring X)), (closure (β₀ '' g.1.zeroSet))ᶜ := by
    rw [← Set.compl_iInter₂]
    exact Set.compl_subset_compl.mpr hQW
  obtain ⟨s, hsI, hs_fin, hscov⟩ := hWo.isClosed_compl.isCompact.elim_finite_subcover_image
    (fun _ _ ↦ isClosed_closure.isOpen_compl) hcov
  have hinter_sub : ⋂ g ∈ s, closure (β₀ '' g.1.zeroSet) ⊆ W := fun p hp ↦ by
    by_contra hpW
    obtain ⟨g, hgs, hpg⟩ := Set.mem_iUnion₂.mp (hscov hpW)
    exact hpg (Set.mem_iInter₂.mp hp g hgs)
  let h : countableRangeSubring X := ∑ g ∈ hs_fin.toFinset, g ^ 2
  have hhI : h ∈ I := I.sum_mem fun g hg ↦
    pow_two g ▸ I.mul_mem_left g (hsI (hs_fin.mem_toFinset.mp hg))
  have hzero_sub : h.1.zeroSet ⊆ β₀ ⁻¹' W := fun x hx ↦ by
    have hsum : ∑ g ∈ hs_fin.toFinset, (g.1 x) ^ 2 = 0 := by
      have hcoe : (h.1 : C(X, ℝ)) x = 0 := hx; simpa [h] using hcoe
    have hgx_zero : ∀ g ∈ s, g.1 x = 0 := fun g hgs ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (k.1 x)).mp hsum g
        (hs_fin.mem_toFinset.mpr hgs))
    exact hinter_sub (Set.mem_iInter₂.mpr fun g hgs ↦ subset_closure ⟨x, hgx_zero g hgs, rfl⟩)
  have hpre_sub : β₀ ⁻¹' W ⊆ f.1.zeroSet := fun y hy ↦
    (mem_closure_image_fixedMaximalMap_zeroSet_iff (β₀ y) f).mp (hWf hy)
  obtain ⟨k, hfk⟩ := dvd_of_zeroSet_subset_interior_zeroSet
    (hzero_sub.trans (interior_maximal hpre_sub
      (hWo.preimage (IsCountableIntermediateRing.continuous_fixedMaximalMap _))))
  exact hfk ▸ I.mul_mem_right k hhI

end BanaschewskiIndexing

/-! ### 3. Zero-set neighborhood enlargement and maximal ideal hulls -/

section MaximalIdealHull

/-- Given $g \in C_c(X)$ and a positive unit $u$ of $C_c(X)$, there exists $f \in C_c(X)$ with
$|g(x) - f(x)| \le u(x)$ for all $x \in X$ such that $\mathrm{cl}(\beta_0(Z(f)))$ is a
neighborhood of $\mathrm{cl}(\beta_0(Z(g)))$ in $\mathrm{Max}(C_c(X))$. -/
theorem exists_abs_sub_le_and_closure_zeroSet_mem_nhdsSet {X : Type u} [TopologicalSpace X]
    (g u : countableRangeSubring X) (hu : IsPositiveUnit u) :
    ∃ f : countableRangeSubring X, (∀ x : X, |g.1 x - f.1 x| ≤ u.1 x) ∧
      closure (IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X) ''
        f.1.zeroSet) ∈
        nhdsSet (closure (IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X) ''
          g.1.zeroSet)) := by
  classical
  let β₀ := IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X)
  let f : countableRangeSubring X := (g - u) ⊔ (0 ⊓ (g + u))
  have hfg : ∀ x : X, |g.1 x - f.1 x| ≤ u.1 x := fun x ↦ by
    have hux : 0 < u.1 x := hu.1 x
    have hfx : f.1 x = max (g.1 x - u.1 x) (min 0 (g.1 x + u.1 x)) := rfl
    rw [abs_le, hfx]
    have hupper : max (g.1 x - u.1 x) (min 0 (g.1 x + u.1 x)) ≤ g.1 x + u.1 x :=
      max_le (by linarith) (min_le_right 0 (g.1 x + u.1 x))
    have hlower : g.1 x - u.1 x ≤ max (g.1 x - u.1 x) (min 0 (g.1 x + u.1 x)) := le_max_left _ _
    exact ⟨by linarith, by linarith⟩
  let h : countableRangeSubring X := (u - |g|) ⊔ 0
  have hh_zero : h.1.zeroSet = {x : X | u.1 x ≤ |g.1 x|} := by
    ext x; change max (u.1 x - |g.1 x|) 0 = 0 ↔ u.1 x ≤ |g.1 x|; simp
  have hdisj : Disjoint g.1.zeroSet h.1.zeroSet := Set.disjoint_left.mpr fun x hxg hxh ↦ by
    rw [hh_zero, Set.mem_ofPred_eq, hxg, abs_zero] at hxh
    linarith [hu.1 x]
  have huniv : f.1.zeroSet ∪ h.1.zeroSet = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases le_total (u.1 x) |g.1 x| with hge | hle
    · exact Or.inr (hh_zero ▸ hge)
    · refine Or.inl ?_
      change max (g.1 x - u.1 x) (min 0 (g.1 x + u.1 x)) = 0
      obtain ⟨h1, h2⟩ := abs_le.mp hle
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  obtain ⟨W, hWc, hgW, hhW⟩ := exists_isClopen_subset_disjoint_of_mem_countableZeroSets
    ⟨g.1, g.2, rfl⟩ ⟨h.1, h.2, rfl⟩ hdisj
  let χ : X → ULift.{u} Bool := fun x ↦ if x ∈ W then ULift.up true else ULift.up false
  have hχ_cont : Continuous χ := by
    refine continuous_of_cover_nhds (s := fun b : Bool ↦ if b then W else Wᶜ)
      (fun x ↦ if hx : x ∈ W then ⟨true, hWc.2.mem_nhds hx⟩
        else ⟨false, hWc.1.isOpen_compl.mem_nhds hx⟩) ?_
    rintro (_ | _)
    · exact continuousOn_const.congr fun x hx ↦
        ite_eq_right_iff.mpr fun hmem ↦ False.elim (hx hmem)
    · exact continuousOn_const.congr fun x hx ↦
        ite_eq_left_iff.mpr fun hmem ↦ False.elim (hmem hx)
  obtain ⟨χExt, ⟨hχExt_cont, hχExt_comp⟩, _⟩ :=
    hasCExtensionProperty_fixedMaximalMap (countableRangeSubring X) (ULift.{u} Bool) χ hχ_cont
  let U : Set (MaximalSpectrum (countableRangeSubring X)) := χExt ⁻¹' {ULift.up true}
  have hUc : IsClopen U :=
    ⟨(isClosed_discrete _).preimage hχExt_cont, (isOpen_discrete _).preimage hχExt_cont⟩
  have hsub_gU : closure (β₀ '' g.1.zeroSet) ⊆ U := hUc.isClosed.closure_subset_iff.mpr <| by
    rintro _ ⟨x, hxg, rfl⟩
    have hβ : χExt (β₀ x) = χ x := congrFun hχExt_comp x
    change χExt (β₀ x) = ULift.up true
    rw [hβ]; simp [χ, hgW hxg]
  have hsub_hUc : closure (β₀ '' h.1.zeroSet) ⊆ Uᶜ :=
    hUc.isOpen.isClosed_compl.closure_subset_iff.mpr <| by
      rintro _ ⟨x, hxh, rfl⟩
      have hβ : χExt (β₀ x) = χ x := congrFun hχExt_comp x
      change χExt (β₀ x) ≠ ULift.up true
      rw [hβ]; simp [χ, Set.disjoint_left.mp hhW hxh]
  have hcl_union : closure (β₀ '' f.1.zeroSet) ∪ closure (β₀ '' h.1.zeroSet) = Set.univ := by
    have hrange : Set.range β₀ ⊆ closure (β₀ '' f.1.zeroSet) ∪ closure (β₀ '' h.1.zeroSet) := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ f.1.zeroSet ∪ h.1.zeroSet := huniv ▸ Set.mem_univ x
      rcases hx with hxf | hxh
      · exact Or.inl (subset_closure ⟨x, hxf, rfl⟩)
      · exact Or.inr (subset_closure ⟨x, hxh, rfl⟩)
    have hcl_sub := (isClosed_closure.union isClosed_closure).closure_subset_iff.mpr hrange
    rw [(IsCountableIntermediateRing.denseRange_fixedMaximalMap
      (countableRangeSubring X)).closure_eq] at hcl_sub
    exact Set.Subset.antisymm (Set.subset_univ _) hcl_sub
  have hsub_Uf : U ⊆ closure (β₀ '' f.1.zeroSet) := fun p hpU ↦ by
    have hp_mem : p ∈ closure (β₀ '' f.1.zeroSet) ∪ closure (β₀ '' h.1.zeroSet) :=
      hcl_union ▸ Set.mem_univ p
    exact hp_mem.resolve_right fun hph ↦ hsub_hUc hph hpU
  exact ⟨f, hfg, mem_nhdsSet_iff_exists.mpr ⟨U, hUc.isOpen, hsub_gU, hsub_Uf⟩⟩

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] instTopMcCarrier instRingMcCarrier instModuleMcCarrier

/-- The maximal ideal hull
$\overline{I} := \bigcap \{M \in \mathrm{Max}(C_c(X)) \mid I \subseteq M\}$
of an ideal $I$ in $C_c(X)$. -/
def maximalIdealHull (I : Ideal (countableRangeSubring X)) : Ideal (countableRangeSubring X) :=
  sInf {M : Ideal (countableRangeSubring X) | M.IsMaximal ∧ I ≤ M}

lemma maximalIdealHull_def (I : Ideal (countableRangeSubring X)) :
    maximalIdealHull I = sInf {M : Ideal (countableRangeSubring X) | M.IsMaximal ∧ I ≤ M} :=
  rfl

@[simp, grind =]
theorem mem_maximalIdealHull_iff {I : Ideal (countableRangeSubring X)}
    {f : countableRangeSubring X} :
    f ∈ maximalIdealHull I ↔
      ∀ ⦃M : Ideal (countableRangeSubring X)⦄, M.IsMaximal → I ≤ M → f ∈ M := by
  simp only [maximalIdealHull_def, Submodule.mem_sInf, Set.mem_ofPred_eq, and_imp]

theorem le_maximalIdealHull (I : Ideal (countableRangeSubring X)) : I ≤ maximalIdealHull I :=
  fun _ hf ↦ mem_maximalIdealHull_iff.mpr fun _ _ hIM ↦ hIM hf

/-- Representation of $\overline{I}$ via the Banaschewski indexing $M_c^p$:
$\overline{I} = \bigcap \{M_c^p \mid p \in \mathrm{Max}(C_c(X)),\, I \subseteq M_c^p\}$. -/
theorem maximalIdealHull_eq_sInf_banaschewskiMaximalIdeal (I : Ideal (countableRangeSubring X)) :
    maximalIdealHull I =
      sInf {M : Ideal (countableRangeSubring X) |
        ∃ p : MaximalSpectrum (countableRangeSubring X),
          I ≤ banaschewskiMaximalIdeal p ∧ M = banaschewskiMaximalIdeal p} := by
  ext f
  rw [mem_maximalIdealHull_iff, Submodule.mem_sInf]
  refine ⟨fun h M ⟨p, hpI, hMp⟩ ↦ hMp ▸ h (banaschewskiMaximalIdeal_eq_asIdeal p ▸ p.isMaximal)
    hpI, fun h M hM hIM ↦ ?_⟩
  let p : MaximalSpectrum (countableRangeSubring X) := ⟨M, hM⟩
  exact h M ⟨p, by simpa [p] using hIM, (banaschewskiMaximalIdeal_eq_asIdeal p).symm⟩

/-- For every ideal $I$ of $C_c(X)$, $\overline{I}$ is closed in `mcTopology X`. -/
theorem isClosed_maximalIdealHull_mcTopology (I : Ideal (countableRangeSubring X)) :
    @IsClosed (countableRangeSubring X) (mcTopology X)
      (maximalIdealHull I : Set (countableRangeSubring X)) := by
  have hset : (maximalIdealHull I : Set (countableRangeSubring X)) =
      ⋂ M ∈ {M : Ideal (countableRangeSubring X) | M.IsMaximal ∧ I ≤ M},
        (M : Set (countableRangeSubring X)) := by
    ext f; simp [mem_maximalIdealHull_iff]
  rw [← isClosed_preimage_val_iff, hset, Set.preimage_iInter₂]
  exact isClosed_biInter fun _ hM ↦ isClosed_preimage_val_iff.mpr
    (isClosed_of_isMaximal_mcTopology hM.1)

/-- Cluster characterization of $\overline{I}$: $g \in \overline{I}$ if and only if
$Q_c(I) \subseteq \mathrm{cl}(\beta_0(Z(g)))$. -/
theorem mem_maximalIdealHull_iff_maximalHullCluster_subset
    (I : Ideal (countableRangeSubring X)) (g : countableRangeSubring X) :
    g ∈ maximalIdealHull I ↔
      maximalHullCluster I ⊆
        closure (IsCountableIntermediateRing.fixedMaximalMap (countableRangeSubring X) ''
          g.1.zeroSet) := by
  rw [mem_maximalIdealHull_iff]
  refine ⟨fun h p hpQ ↦ ?_, fun h M hM hIM ↦ ?_⟩
  · have hle : I ≤ p.asIdeal := by simpa [mem_maximalHullCluster_iff] using hpQ
    exact (mem_closure_image_fixedMaximalMap_zeroSet_iff p g).mpr (h p.isMaximal hle)
  · have hpQ : (⟨M, hM⟩ : MaximalSpectrum (countableRangeSubring X)) ∈ maximalHullCluster I := by
      simpa [mem_maximalHullCluster_iff] using hIM
    exact (mem_closure_image_fixedMaximalMap_zeroSet_iff ⟨M, hM⟩ g).mp (h hpQ)

/-- The $m_c$-closure of every ideal $I$ in $C_c(X)$ equals $\overline{I}$. -/
theorem closure_ideal_mcTopology_eq_maximalIdealHull (I : Ideal (countableRangeSubring X)) :
    @closure (countableRangeSubring X) (mcTopology X) (I : Set (countableRangeSubring X)) =
      (maximalIdealHull I : Set (countableRangeSubring X)) := by
  refine Set.Subset.antisymm ?_ fun g hg ↦ ?_
  · have hsub : closure (McCarrier.val ⁻¹' (I : Set (countableRangeSubring X))) ⊆
        McCarrier.val ⁻¹' (maximalIdealHull I : Set (countableRangeSubring X)) :=
      (isClosed_preimage_val_iff.mpr
        (isClosed_maximalIdealHull_mcTopology I)).closure_subset_iff.mpr
        fun _ hx ↦ le_maximalIdealHull I hx
    exact fun f hf ↦ hsub (mem_closure_preimage_val_iff.mpr hf)
  · refine mem_closure_preimage_val_iff.mp ?_
    rw [mem_closure_iff_nhds]
    intro s hs
    obtain ⟨u, hu, hu_sub⟩ := mem_nhds_mcCarrier_iff.mp hs
    obtain ⟨h, hgh, hnhds⟩ := exists_abs_sub_le_and_closure_zeroSet_mem_nhdsSet
      g ((1 / 2 : ℝ) • u) (isPositiveUnit_smul (by norm_num) hu)
    have hQ_sub := (mem_maximalIdealHull_iff_maximalHullCluster_subset I g).mp hg
    refine ⟨⟨h⟩, hu_sub fun x ↦ ?_,
      show h ∈ I from mem_of_closure_zeroSet_mem_nhdsSet (nhdsSet_mono hQ_sub hnhds)⟩
    dsimp only [Set.mem_preimage, mem_mcBall_iff]
    have hle : |h.1 x - g.1 x| ≤ (1 / 2 : ℝ) * u.1 x := abs_sub_comm (h.1 x) (g.1 x) ▸ hgh x
    linarith [hu.1 x]

/-- An ideal $I$ in $C_c(X)$ is closed in `mcTopology X` if and only if $I = \overline{I}$. -/
theorem isClosed_ideal_mcTopology_iff_eq_maximalIdealHull (I : Ideal (countableRangeSubring X)) :
    @IsClosed (countableRangeSubring X) (mcTopology X) (I : Set (countableRangeSubring X)) ↔
      I = maximalIdealHull I := by
  rw [← isClosed_preimage_val_iff, ← closure_eq_iff_isClosed, closure_preimage_val,
    closure_ideal_mcTopology_eq_maximalIdealHull]
  exact ⟨fun h ↦ Ideal.ext fun f ↦ iff_of_eq (congrArg (McCarrier.mk f ∈ ·) h).symm,
    fun h ↦ by rw [← h]⟩

end MaximalIdealHull

/-! ### 4. $P$-space characterizations via $m_c$-closedness and von Neumann regularity -/

section PSpaceCharacterization

variable {X : Type*} [TopologicalSpace X]

/-- In a $P$-space $X$, $C_c(X)$ is von Neumann regular. -/
theorem isVonNeumannRegular_countableRangeSubring_of_isPSpace [TopologicalSpace.IsPSpace X] :
    Ring.IsVonNeumannRegular (countableRangeSubring X) := by
  classical
  refine ⟨fun f ↦ ?_⟩
  have hclopen : IsClopen f.1.zeroSet :=
    TopologicalSpace.IsPSpace.isClopen_of_mem_zeroSets ⟨f.1, rfl⟩
  let gFun : X → ℝ := fun x ↦ if x ∈ f.1.zeroSet then 0 else (f.1 x)⁻¹
  have hg_cont : Continuous gFun := by
    refine continuous_of_cover_nhds (s := fun b : Bool ↦ if b then f.1.zeroSet else f.1.zeroSetᶜ)
      (fun x ↦ if hx : x ∈ f.1.zeroSet then ⟨true, hclopen.2.mem_nhds hx⟩
        else ⟨false, hclopen.1.isOpen_compl.mem_nhds hx⟩) ?_
    rintro (_ | _)
    · exact (f.1.continuous.continuousOn.inv₀ fun _ hx ↦ hx).congr fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)
  have hg_cnt : (⟨gFun, hg_cont⟩ : C(X, ℝ)) ∈ countableRangeSubring X :=
    ((f.2.image Inv.inv).insert 0).mono <| by
      rintro _ ⟨x, rfl⟩
      change gFun x ∈ _
      dsimp only [gFun]
      split_ifs
      · exact Set.mem_insert 0 _
      · exact Set.mem_insert_of_mem 0 ⟨f.1 x, ⟨x, rfl⟩, rfl⟩
  refine ⟨⟨⟨gFun, hg_cont⟩, hg_cnt⟩, Subtype.ext (ContinuousMap.ext fun x ↦ ?_)⟩
  change f.1 x * gFun x * f.1 x = f.1 x
  dsimp only [gFun]
  split_ifs with hfx
  · have hx0 : f.1 x = 0 := hfx; simp [hx0]
  · rw [mul_inv_cancel₀ hfx, one_mul]

/-- On a zero-dimensional space $X$, if $C_c(X)$ is von Neumann regular, then $X$ is a
$P$-space. -/
theorem isPSpace_of_isVonNeumannRegular_countableRangeSubring [ZeroDimensionalSpace X]
    (hvnr : Ring.IsVonNeumannRegular (countableRangeSubring X)) :
    TopologicalSpace.IsPSpace X := by
  rw [TopologicalSpace.isPSpace_iff_forall_isPPoint]
  intro x
  rw [TopologicalSpace.isPPoint_iff_forall_isOpen_iInter_mem_nhds]
  intro U hU
  choose W hWc hxW hWU using fun n ↦ exists_isClopen_mem_of_isOpen (hU n).1 (hU n).2
  obtain ⟨f, hf_cnt, hfZ⟩ :=
    iInter_mem_countableZeroSets fun n ↦ mem_countableZeroSets_of_isClopen (hWc n)
  obtain ⟨g, hfgf⟩ := hvnr.exists_mul_self ⟨f, hf_cnt⟩
  let e : countableRangeSubring X := ⟨f, hf_cnt⟩ * g
  have he_idemp : ∀ y : X, e.1 y * e.1 y = e.1 y := fun y ↦ by
    have hy : f.1 y * g.1 y * f.1 y = f.1 y :=
      congrArg (fun k : countableRangeSubring X ↦ k.1 y) hfgf
    change (f.1 y * g.1 y) * (f.1 y * g.1 y) = f.1 y * g.1 y
    calc (f.1 y * g.1 y) * (f.1 y * g.1 y) = (f.1 y * g.1 y * f.1 y) * g.1 y := by ring
      _ = f.1 y * g.1 y := by rw [hy]
  have hZe : f.zeroSet = {y : X | e.1 y < (1 / 2 : ℝ)} := by
    ext y
    rw [ContinuousMap.mem_zeroSet_iff]
    refine ⟨fun hfy ↦ by change f.1 y * g.1 y < 1 / 2; simp [hfy], fun hlt ↦ ?_⟩
    change e.1 y < 1 / 2 at hlt
    have hmul : e.1 y * (e.1 y - 1) = 0 := by linear_combination he_idemp y
    rcases mul_eq_zero.mp hmul with he0 | he1
    · have hy : f.1 y * g.1 y * f.1 y = f.1 y :=
        congrArg (fun k : countableRangeSubring X ↦ k.1 y) hfgf
      have he0' : f.1 y * g.1 y = 0 := he0
      rw [he0', zero_mul] at hy
      exact hy.symm
    · linarith [sub_eq_zero.mp he1]
  refine Filter.mem_of_superset
    ((hZe ▸ isOpen_lt e.1.continuous continuous_const : IsOpen f.zeroSet).mem_nhds
      (hfZ ▸ Set.mem_iInter.mpr hxW)) ?_
  rw [hfZ]; exact Set.iInter_mono hWU

/-- On a zero-dimensional space $X$, `IsPSpace X` is equivalent to von Neumann regularity of
$C_c(X)$ and to $m_c$-closedness of every ideal of $C_c(X)$. -/
theorem isPSpace_tfae_mcTopology [ZeroDimensionalSpace X] :
    List.TFAE [TopologicalSpace.IsPSpace X, Ring.IsVonNeumannRegular (countableRangeSubring X),
      ∀ I : Ideal (countableRangeSubring X), I = maximalIdealHull I,
      ∀ I : Ideal (countableRangeSubring X),
        @IsClosed (countableRangeSubring X) (mcTopology X)
          (I : Set (countableRangeSubring X))] := by
  let R := countableRangeSubring X
  tfae_have 1 → 2 := fun _ ↦ isVonNeumannRegular_countableRangeSubring_of_isPSpace
  tfae_have 2 → 1 := isPSpace_of_isVonNeumannRegular_countableRangeSubring
  tfae_have 2 → 3 := fun hvnr I ↦ by
    have : Ring.KrullDimLE 0 R :=
      (((Ring.isVonNeumannRegular_comm_tfae R).out 1 3 rfl rfl).mp hvnr).2
    have hrad : I.IsRadical := ((Ring.isVonNeumannRegular_comm_tfae R).out 1 2 rfl rfl).mp hvnr I
    refine le_antisymm (le_maximalIdealHull I) fun a ha ↦ ?_
    rw [← hrad.radical, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hIP, hP⟩
    exact mem_maximalIdealHull_iff.mp ha hP.isMaximal' hIP
  tfae_have 3 → 2 := fun hhull ↦ by
    refine ((Ring.isVonNeumannRegular_comm_tfae R).out 2 1 rfl rfl).mp fun I a ⟨n, han⟩ ↦ ?_
    rw [hhull I] at han ⊢
    exact mem_maximalIdealHull_iff.mpr fun M hM hIM ↦
      hM.isPrime.mem_of_pow_mem n (mem_maximalIdealHull_iff.mp han hM hIM)
  tfae_have 3 ↔ 4 :=
    forall_congr' fun I ↦ (isClosed_ideal_mcTopology_iff_eq_maximalIdealHull I).symm
  tfae_finish

/-- A zero-dimensional space $X$ is a $P$-space if and only if every ideal of $C_c(X)$ is closed
in `mcTopology X`. -/
theorem isPSpace_iff_forall_ideal_isClosed_mcTopology [ZeroDimensionalSpace X] :
    TopologicalSpace.IsPSpace X ↔
      ∀ I : Ideal (countableRangeSubring X),
        @IsClosed (countableRangeSubring X) (mcTopology X) (I : Set (countableRangeSubring X)) :=
  (isPSpace_tfae_mcTopology).out 1 4 rfl rfl

end PSpaceCharacterization

/-! ### 5. $z^\circ$-ideals, Kist's theorem, and von Neumann regular intermediate rings -/

section ZZeroAndIntermediateVNR

/-- Annihilator characterization of minimal-prime intersections in a reduced commutative ring:
$b \in \mathcal{P}_a$ if and only if $\mathrm{Ann}(a) \subseteq \mathrm{Ann}(b)$. -/
theorem mem_minimalPrimeInter_iff_annihilator_le {R : Type*} [CommRing R] [IsReduced R]
    {a b : R} :
    b ∈ Ideal.minimalPrimeInter a ↔ ∀ c : R, a * c = 0 → b * c = 0 := by
  rw [Ideal.mem_minimalPrimeInter_iff_annihilator_le]
  exact ⟨fun h c hac ↦ mul_comm c b ▸ h c (mul_comm a c ▸ hac),
    fun h c hca ↦ mul_comm b c ▸ h c (mul_comm c a ▸ hca)⟩

/-- Kist's theorem for general commutative rings: a prime ideal $P$ of $R$ is a minimal prime
ideal if and only if for every $a \in P$ there exists $b \in R \setminus P$ such that $a b$ is
nilpotent. -/
theorem mem_minimalPrimes_iff_forall_exists_notMem_isNilpotent {R : Type*} [CommRing R]
    {P : Ideal R} (hP : P.IsPrime) :
    P ∈ minimalPrimes R ↔ ∀ a ∈ P, ∃ b ∉ P, IsNilpotent (a * b) := by
  refine ⟨fun hmin a haP ↦ ?_, fun hcrit ↦ ⟨⟨hP, bot_le⟩, fun Q ⟨hQ, _⟩ hQP a haP ↦ ?_⟩⟩
  · have h1 : (1 : R) ∉ P := P.ne_top_iff_one.mp hP.ne_top
    let S : Submonoid R :=
      { carrier := {x : R | ∃ b ∉ P, ∃ n : ℕ, x = b * a ^ n}
        one_mem' := ⟨1, h1, 0, by simp⟩
        mul_mem' := fun ⟨b₁, hb₁, n₁, hx₁⟩ ⟨b₂, hb₂, n₂, hx₂⟩ ↦
          ⟨b₁ * b₂, fun hmul ↦ (hP.mem_or_mem hmul).elim hb₁ hb₂, n₁ + n₂, by
            rw [hx₁, hx₂]; ring⟩ }
    have hzero : (0 : R) ∈ S := by
      by_contra h0
      obtain ⟨Q, hQ_prime, _, hQS⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S
        (Set.disjoint_left.mpr fun x hx hxS ↦ h0 (Ideal.mem_bot.mp hx ▸ hxS))
      have hQP : Q ≤ P := fun x hxQ ↦ by
        by_contra hxP
        exact Set.disjoint_left.mp hQS hxQ ⟨x, hxP, 0, by simp⟩
      exact Set.disjoint_left.mp hQS (hmin.2 ⟨hQ_prime, bot_le⟩ hQP haP) ⟨1, h1, 1, by simp⟩
    obtain ⟨b, hbP, n, hbn⟩ := hzero
    cases n with
    | zero => simp only [pow_zero, mul_one] at hbn; exact False.elim (hbP (hbn ▸ P.zero_mem))
    | succ k =>
      refine ⟨b, hbP, k + 1, ?_⟩
      calc (a * b) ^ (k + 1) = b ^ k * (b * a ^ (k + 1)) := by ring
        _ = 0 := by rw [← hbn, mul_zero]
  · obtain ⟨b, hbP, n, hnil⟩ := hcrit a haP
    exact (hQ.mem_or_mem (hQ.mem_of_pow_mem n (hnil ▸ Q.zero_mem))).resolve_right
      fun hbQ ↦ hbP (hQP hbQ)

/-- Kist's theorem for reduced commutative rings: a prime ideal $P$ of $R$ is a minimal prime
ideal if and only if for every $a \in P$ there exists $b \in R \setminus P$ with $a b = 0$. -/
theorem mem_minimalPrimes_iff_forall_exists_notMem_mul_eq_zero {R : Type*} [CommRing R]
    [IsReduced R] {P : Ideal R} (hP : P.IsPrime) :
    P ∈ minimalPrimes R ↔ ∀ a ∈ P, ∃ b ∉ P, a * b = 0 := by
  refine ⟨fun hmin a haP ↦ ?_, fun hcrit ↦
    (mem_minimalPrimes_iff_forall_exists_notMem_isNilpotent hP).mpr fun a haP ↦
      let ⟨b, hbP, hab⟩ := hcrit a haP
      ⟨b, hbP, hab ▸ IsNilpotent.zero⟩⟩
  obtain ⟨b, hbP, hba⟩ := (Ideal.mem_minimalPrime_iff_exists_notMem_mul_eq_zero hmin).mp haP
  exact ⟨b, hbP, mul_comm a b ▸ hba⟩

/-- In a reduced commutative ring, every element of a minimal prime ideal is a zero divisor. -/
theorem mem_zeroDivisors_of_mem_minimalPrimes {R : Type*} [CommRing R] [IsReduced R]
    {P : Ideal R} (hP : P ∈ minimalPrimes R) {a : R} (ha : a ∈ P) :
    a ∈ Ring.zeroDivisors R := by
  obtain ⟨r, hr0, hra⟩ :=
    (Ideal.IsZZeroIdeal.of_mem_minimalPrimes hP).subset_zeroDivisors_of_ne_top hP.isPrime.ne_top ha
  exact ⟨r, hr0, mul_comm a r ▸ hra⟩

/-- In a reduced commutative ring, every proper $z^\circ$-ideal is contained in the set of zero
divisors. -/
theorem subset_zeroDivisors_of_isZZeroIdeal {R : Type*} [CommRing R] [IsReduced R]
    {I : Ideal R} (hI : I.IsZZeroIdeal) (hne : I ≠ ⊤) :
    (I : Set R) ⊆ Ring.zeroDivisors R := fun a ha ↦ by
  obtain ⟨r, hr0, hra⟩ := hI.subset_zeroDivisors_of_ne_top hne ha
  exact ⟨r, hr0, mul_comm a r ▸ hra⟩

/-- Every ideal in a commutative von Neumann regular ring is a $z^\circ$-ideal. -/
theorem isZZeroIdeal_of_isVonNeumannRegular {R : Type*} [CommRing R]
    (hvnr : Ring.IsVonNeumannRegular R) (I : Ideal R) : I.IsZZeroIdeal := by
  have : Ring.KrullDimLE 0 R :=
    (((Ring.isVonNeumannRegular_comm_tfae R).out 1 3 rfl rfl).mp hvnr).2
  have hZ : I.IsZIdeal := ((Ring.isVonNeumannRegular_comm_tfae R).out 1 4 rfl rfl).mp hvnr I
  refine fun a b haI hmin ↦ hZ haI fun 𝔪 h𝔪 ha𝔪 ↦ ?_
  have h𝔪_min : 𝔪 ∈ minimalPrimes R :=
    ⟨⟨h𝔪.isPrime, bot_le⟩, fun Q ⟨hQ, _⟩ hQ𝔪 ↦ le_of_eq (hQ.isMaximal'.eq_of_le h𝔪.ne_top hQ𝔪).symm⟩
  exact hmin h𝔪_min ha𝔪

namespace IsCountableIntermediateRing

variable {X : Type*} [TopologicalSpace X]

/-- If an intermediate ring $A \in \Sigma_c(X)$ is von Neumann regular, then $A = C_c(X)$. -/
theorem eq_countableRangeSubring_of_isVonNeumannRegular (A : Subring C(X, ℝ))
    [IsCountableIntermediateRing A] (hvnr : Ring.IsVonNeumannRegular A) :
    A = countableRangeSubring X := by
  refine le_antisymm le_countableRangeSubring fun f hf ↦ ?_
  have habs_mem : |f| ∈ A := by
    let u : A :=
      ⟨⟨fun x ↦ (1 + |f x|)⁻¹,
          (continuous_const.add f.continuous.abs).inv₀
            fun x ↦ (by positivity : (0 : ℝ) < 1 + |f x|).ne'⟩,
        mem_of_mem_countableBoundedSubring (inv_one_add_abs_mem_countableBoundedSubring hf)⟩
    have hu_unit : IsUnit u := by
      by_contra hnot
      have hne_top : Ideal.span ({u} : Set A) ≠ ⊤ := by
        rw [Ne, Ideal.span_singleton_eq_top]; exact hnot
      have : IsReduced A := isReduced_subring A
      obtain ⟨v, hv0, hvu⟩ := subset_zeroDivisors_of_isZZeroIdeal
        (isZZeroIdeal_of_isVonNeumannRegular hvnr _) hne_top
        (Ideal.subset_span (Set.mem_singleton u))
      apply hv0
      ext x
      have hx : u.1 x * v.1 x = 0 := congrArg (fun k : A ↦ k.1 x) hvu
      exact (mul_eq_zero.mp hx).resolve_left
        (inv_ne_zero (by positivity : (0 : ℝ) < 1 + |f x|).ne')
    obtain ⟨w, hw⟩ := hu_unit
    refine mem_of_forall_abs_le (abs_mem_countableRangeSubring hf) w.inv.2 fun x ↦ ?_
    have hmul : (1 + |f x|)⁻¹ * w.inv.1 x = 1 := by
      have h1 : (w.val * w.inv).1 x = 1 := congrArg (fun k : A ↦ k.1 x) w.mul_inv
      rw [hw] at h1; exact h1
    have hpos : (0 : ℝ) < 1 + |f x| := by positivity
    have hwx : w.inv.1 x = 1 + |f x| := by
      calc w.inv.1 x = (1 + |f x|) * ((1 + |f x|)⁻¹ * w.inv.1 x) :=
            (mul_inv_cancel_left₀ hpos.ne' _).symm
        _ = 1 + |f x| := by rw [hmul, mul_one]
    change |(|f x|)| ≤ |w.inv.1 x|
    rw [abs_abs, hwx, abs_of_pos hpos]; linarith
  exact mem_of_forall_abs_le hf habs_mem fun x ↦ by simp

/-- If $X$ is a $P$-space, an intermediate ring $A \in \Sigma_c(X)$ is von Neumann regular if and
only if $A = C_c(X)$. -/
theorem isVonNeumannRegular_iff_eq_countableRangeSubring_of_isPSpace
    [TopologicalSpace.IsPSpace X]
    (A : Subring C(X, ℝ)) [IsCountableIntermediateRing A] :
    Ring.IsVonNeumannRegular A ↔ A = countableRangeSubring X :=
  ⟨eq_countableRangeSubring_of_isVonNeumannRegular A, fun hA ↦
    hA ▸ isVonNeumannRegular_countableRangeSubring_of_isPSpace⟩

end IsCountableIntermediateRing

end ZZeroAndIntermediateVNR

/-! ### 6. Non-vacuity witness on $\mathbb{N}$ -/

section NatWitness

/-- Witness on $\mathbb{N}$: $C_c(\mathbb{N})$ is von Neumann regular, every ideal of
$C_c(\mathbb{N})$ is closed in `mcTopology ℕ`, and $C_c^*(\mathbb{N})$ is not von Neumann
regular. -/
theorem nat_mcTopology_and_intermediate_vnr_witness :
    Ring.IsVonNeumannRegular (countableRangeSubring ℕ) ∧
      (∀ I : Ideal (countableRangeSubring ℕ),
        @IsClosed (countableRangeSubring ℕ) (mcTopology ℕ) (I : Set (countableRangeSubring ℕ))) ∧
      ¬ Ring.IsVonNeumannRegular (countableBoundedSubring ℕ) :=
  ⟨isVonNeumannRegular_countableRangeSubring_of_isPSpace,
    isPSpace_iff_forall_ideal_isClosed_mcTopology.mp inferInstance,
    fun hvnr ↦ (ne_of_lt countableBoundedSubring_nat_lt_countableRangeSubring_nat)
      (IsCountableIntermediateRing.eq_countableRangeSubring_of_isVonNeumannRegular
        (countableBoundedSubring ℕ) hvnr)⟩

end NatWitness

end Papers.arxiv_1912_01826
