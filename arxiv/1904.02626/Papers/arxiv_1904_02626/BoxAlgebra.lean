module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Burghelea, "Comparison between
   \"Parametrized homology via zigzag persistence\" and \"Refined homology in the presence of a
   real-valued continuous function\"", arXiv:1904.02626 (v2), https://arxiv.org/abs/1904.02626.
   Original paper copyright (c) 2019 Dan Burghelea, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Planar Reflection, Box Subquotients, and Positive-Radius Stabilization

This module develops the planar coordinate reflection, the linear-algebraic box subquotients, their
four-term alternating dimension identities, and the positive-radius stabilization of antitone
submodule families used in the comparison between parametrized zigzag persistence and refined
homology of real-valued continuous functions (`arXiv:1904.02626v2`).

Specifically:
1. We define the diagonal reflection `diagSwap` ($T(x, y) = (y, x)$) on
   $\mathbb{R} \times \mathbb{R}$ and the strict above-diagonal half-plane
   `upperHalfPlane` ($\{(a, b) \in \mathbb{R}^2 \mid a < b\}$).
2. Given nested submodules $I_1 \le I_2$ and $J_2 \le J_1$ of a vector space $V$ over a division
   ring $k$ with $I_2 \cap J_1$ finite-dimensional, we define the intersection box subquotient
   `intersectionBoxQuot`
   $$(I_2 \cap J_1) \big/ \bigl((I_1 \cap J_1) + (I_2 \cap J_2)\bigr)$$
   and prove its additive and integer-cast alternating dimension identities.
3. Given three composable $k$-linear maps $V_0 \xrightarrow{f_1} V_1 \xrightarrow{f_2} V_2
   \xrightarrow{f_3} V_3$, we define the induced transition map
   `kernelTransitionMap` on kernels and the kernel box subquotient
   `kernelBoxQuot`
   $$\ker(f_3 \circ f_2) \big/ \bigl(f_1(\ker(f_3 \circ f_2 \circ f_1)) + \ker(f_2)\bigr),$$
   proving its additive and integer-cast alternating dimension formulas when $V_0$ and
   $\ker(f_3 \circ f_2)$ are finite-dimensional.
4. For any antitone family of submodules indexed by positive radii $\varepsilon > 0$ in a
   finite-dimensional $k$-vector space (or pulled back to a finite-dimensional submodule $M \le V$),
   we prove that the family stabilizes on a right neighborhood of $0$ to the directed supremum over
   all $\delta > 0$, so the corresponding quotient dimensions stabilize as $\varepsilon \to 0^+$.

## Main declarations

* `diagSwap`: coordinate swap equivalence $(x, y) \mapsto (y, x)$ on
  $\mathbb{R} \times \mathbb{R}$, with `diagSwap_def`,
  `diagSwap_apply`, `diagSwap_symm_apply`, and
  `diagSwap_diagSwap`.
* `upperHalfPlane`: open above-diagonal half-plane
  $\{p \in \mathbb{R} \times \mathbb{R} \mid p.1 < p.2\}$, with
  `upperHalfPlane_def`, `mem_upperHalfPlane_iff`, and
  `diagSwap_mem_upperHalfPlane_iff`.
* `intersectionBoxQuot`: subquotient
  $(I_2 \cap J_1) / ((I_1 \cap J_1) + (I_2 \cap J_2))$.
* `finrank_intersectionBoxQuot_add` and
  `cast_finrank_intersectionBoxQuot`: four-term dimension identities for
  `intersectionBoxQuot`.
* `kernelTransitionMap`: linear map $\ker(g \circ f_1) \to \ker g$ induced by
  $f_1$, with `kernelTransitionMap_def`,
  `coe_kernelTransitionMap_apply`, and
  `map_subtype_range_kernelTransitionMap`.
* `kernelBoxQuot`: subquotient
  $\ker(f_3 \circ f_2) / (f_1(\ker(f_3 \circ f_2 \circ f_1)) + \ker f_2)$.
* `finrank_kernelBoxQuot_add` and
  `cast_finrank_kernelBoxQuot`: four-term dimension identities for
  `kernelBoxQuot`.
* `eventually_nhdsWithin_pos_eq_biSup`,
  `eventually_nhdsWithin_pos_comap_eq_biSup`, and
  `eventually_nhdsWithin_pos_finrank_quotient_eq`: eventual constancy and
  quotient-dimension stabilization on `nhdsWithin 0 (Set.Ioi 0)` for antitone positive-radius
  submodule families.

## Source correspondence

* Planar coordinate reflection $T(x, y) = (y, x)$ and open half-plane
  $\mathbb{R}^2_+ = \{(a, b) \in \mathbb{R}^2 \mid a < b\}$ in
  `main.tex` (Section 1, lines 140 and 152):
  `diagSwap` and `upperHalfPlane`.
* Vector-space germ stabilization as box radii shrink to zero in
  `main.tex` (Section 1, lines 132–137):
  `eventually_nhdsWithin_pos_eq_biSup`,
  `eventually_nhdsWithin_pos_comap_eq_biSup`, and
  `eventually_nhdsWithin_pos_finrank_quotient_eq`.
* Intersection box vector space $\mathbb{F}_r(B)$ and Equation `(3)` in
  `main.tex` (Subsection 2.2, lines 245–250):
  `intersectionBoxQuot`, `finrank_intersectionBoxQuot_add`, and
  `cast_finrank_intersectionBoxQuot`.
* Above-diagonal and below-diagonal kernel box vector spaces $\mathbb{T}_r(B')$, $\mathbb{T}_r(B'')$
  and Equations `(4)` and `(5)` in `main.tex` (Subsection 2.2,
  lines 252–268): `kernelTransitionMap`, `kernelBoxQuot`,
  `finrank_kernelBoxQuot_add`, and
  `cast_finrank_kernelBoxQuot`.
-/

public section

namespace Papers.arxiv_1904_02626

/-! ### Planar reflection and open above-diagonal half-plane -/

/-- The planar reflection equivalence $T(x, y) = (y, x)$ on $\mathbb{R} \times \mathbb{R}$ swapping
the two coordinates across the diagonal. -/
def diagSwap : ℝ × ℝ ≃ ℝ × ℝ :=
  Equiv.prodComm ℝ ℝ

/-- Unfolding identity for `diagSwap`. -/
theorem diagSwap_def : diagSwap = Equiv.prodComm ℝ ℝ := by
  rfl

@[simp, grind =]
theorem diagSwap_apply (p : ℝ × ℝ) : diagSwap p = (p.2, p.1) := by
  rfl

@[simp, grind =]
theorem diagSwap_symm_apply (p : ℝ × ℝ) : diagSwap.symm p = (p.2, p.1) := by
  rfl

/-- Applying `diagSwap` twice returns the original planar point. -/
theorem diagSwap_diagSwap (p : ℝ × ℝ) : diagSwap (diagSwap p) = p := by
  rfl

/-- The strict open half-plane $\mathbb{R}^2_+ = \{p \in \mathbb{R} \times \mathbb{R} \mid
p.1 < p.2\}$ of points strictly above the diagonal. -/
def upperHalfPlane : Set (ℝ × ℝ) :=
  {p | p.1 < p.2}

/-- Unfolding identity for `upperHalfPlane`. -/
theorem upperHalfPlane_def : upperHalfPlane = {p : ℝ × ℝ | p.1 < p.2} := by
  rfl

@[simp, grind =]
theorem mem_upperHalfPlane_iff {p : ℝ × ℝ} : p ∈ upperHalfPlane ↔ p.1 < p.2 := by
  rfl

/-- A reflected point `diagSwap p` lies in `upperHalfPlane` if and only if `p`
lies strictly below the diagonal (`p.2 < p.1`). -/
theorem diagSwap_mem_upperHalfPlane_iff {p : ℝ × ℝ} :
    diagSwap p ∈ upperHalfPlane ↔ p.2 < p.1 := by
  rfl

/-! ### Intersection box subquotients -/

section IntersectionBox

variable {k : Type*} [DivisionRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- For four submodules `I₁, I₂, J₁, J₂` of a `k`-module `V`, the intersection box subquotient
`(I₂ ⊓ J₁) ⧸ ((I₁ ⊓ J₁ ⊔ I₂ ⊓ J₂).comap (I₂ ⊓ J₁).subtype)`. -/
abbrev intersectionBoxQuot (I₁ I₂ J₁ J₂ : Submodule k V) : Type _ :=
  ↥(I₂ ⊓ J₁) ⧸ (I₁ ⊓ J₁ ⊔ I₂ ⊓ J₂).comap (I₂ ⊓ J₁).subtype

/-- When `I₁ ≤ I₂`, `J₂ ≤ J₁`, and `I₂ ⊓ J₁` is finite-dimensional over a division ring `k`, the
dimension of `intersectionBoxQuot I₁ I₂ J₁ J₂` satisfies the additive four-term
relation $\dim Q + \dim(I_1 \cap J_1) + \dim(I_2 \cap J_2) = \dim(I_2 \cap J_1) +
\dim(I_1 \cap J_2)$. -/
theorem finrank_intersectionBoxQuot_add {I₁ I₂ J₁ J₂ : Submodule k V}
    [Module.Finite k ↥(I₂ ⊓ J₁)] (hI : I₁ ≤ I₂) (hJ : J₂ ≤ J₁) :
    Module.finrank k (intersectionBoxQuot I₁ I₂ J₁ J₂) + Module.finrank k ↥(I₁ ⊓ J₁) +
        Module.finrank k ↥(I₂ ⊓ J₂) =
      Module.finrank k ↥(I₂ ⊓ J₁) + Module.finrank k ↥(I₁ ⊓ J₂) := by
  have h₁ : I₁ ⊓ J₁ ≤ I₂ ⊓ J₁ := inf_le_inf_right J₁ hI
  have h₂ : I₂ ⊓ J₂ ≤ I₂ ⊓ J₁ := inf_le_inf_left I₂ hJ
  have hsup : I₁ ⊓ J₁ ⊔ I₂ ⊓ J₂ ≤ I₂ ⊓ J₁ := sup_le h₁ h₂
  have hfin₁ : Module.Finite k ↥(I₁ ⊓ J₁) :=
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe h₁)
  have hfin₂ : Module.Finite k ↥(I₂ ⊓ J₂) :=
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe h₂)
  have hquot :
      Module.finrank k (intersectionBoxQuot I₁ I₂ J₁ J₂) +
          Module.finrank k ↥(I₁ ⊓ J₁ ⊔ I₂ ⊓ J₂) =
        Module.finrank k ↥(I₂ ⊓ J₁) := by
    rw [← (Submodule.comapSubtypeEquivOfLe hsup).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  have hinf : (I₁ ⊓ J₁) ⊓ (I₂ ⊓ J₂) = I₁ ⊓ J₂ := by
    calc
      (I₁ ⊓ J₁) ⊓ (I₂ ⊓ J₂) = (I₁ ⊓ I₂) ⊓ (J₁ ⊓ J₂) := inf_inf_inf_comm I₁ J₁ I₂ J₂
      _ = I₁ ⊓ J₂ := by rw [inf_of_le_left hI, inf_of_le_right hJ]
  have hmod :
      Module.finrank k ↥(I₁ ⊓ J₁ ⊔ I₂ ⊓ J₂) + Module.finrank k ↥(I₁ ⊓ J₂) =
        Module.finrank k ↥(I₁ ⊓ J₁) + Module.finrank k ↥(I₂ ⊓ J₂) := by
    rw [← hinf]
    exact Submodule.finrank_sup_add_finrank_inf_eq (I₁ ⊓ J₁) (I₂ ⊓ J₂)
  omega

/-- Integer-cast alternating dimension formula for
`intersectionBoxQuot I₁ I₂ J₁ J₂` when `I₁ ≤ I₂`, `J₂ ≤ J₁`, and `I₂ ⊓ J₁` is
finite-dimensional over `k`. -/
theorem cast_finrank_intersectionBoxQuot {I₁ I₂ J₁ J₂ : Submodule k V}
    [Module.Finite k ↥(I₂ ⊓ J₁)] (hI : I₁ ≤ I₂) (hJ : J₂ ≤ J₁) :
    (Module.finrank k (intersectionBoxQuot I₁ I₂ J₁ J₂) : ℤ) =
      (Module.finrank k ↥(I₂ ⊓ J₁) : ℤ) + Module.finrank k ↥(I₁ ⊓ J₂) -
        Module.finrank k ↥(I₁ ⊓ J₁) - Module.finrank k ↥(I₂ ⊓ J₂) := by
  have h := finrank_intersectionBoxQuot_add hI hJ
  omega

end IntersectionBox

/-! ### Three-morphism kernel box subquotients -/

section KernelTransition

variable {k : Type*} [DivisionRing k]
variable {V₀ V₁ V₃ : Type*} [AddCommGroup V₀] [Module k V₀]
variable [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₃] [Module k V₃]

/-- Given composable linear maps `f₁ : V₀ →ₗ[k] V₁` and `g : V₁ →ₗ[k] V₃`, the induced linear map
`ker (g ∘ₗ f₁) →ₗ[k] ker g` sending `⟨x, hx⟩` to `⟨f₁ x, hx⟩`. -/
def kernelTransitionMap (f₁ : V₀ →ₗ[k] V₁) (g : V₁ →ₗ[k] V₃) :
    ↥(LinearMap.ker (g.comp f₁)) →ₗ[k] ↥(LinearMap.ker g) :=
  (f₁.domRestrict (LinearMap.ker (g.comp f₁))).codRestrict (LinearMap.ker g) fun x ↦ x.2

/-- Unfolding identity for `kernelTransitionMap`. -/
theorem kernelTransitionMap_def (f₁ : V₀ →ₗ[k] V₁) (g : V₁ →ₗ[k] V₃) :
    kernelTransitionMap f₁ g =
      (f₁.domRestrict (LinearMap.ker (g.comp f₁))).codRestrict (LinearMap.ker g) fun x ↦ x.2 := by
  rfl

@[simp, grind =]
theorem coe_kernelTransitionMap_apply (f₁ : V₀ →ₗ[k] V₁) (g : V₁ →ₗ[k] V₃)
    (x : ↥(LinearMap.ker (g.comp f₁))) :
    (kernelTransitionMap f₁ g x : V₁) = f₁ x := by
  rfl

/-- Mapping the range of `kernelTransitionMap f₁ g` into `V₁` via the subtype
inclusion of `ker g` recovers `(ker (g ∘ₗ f₁)).map f₁`. -/
theorem map_subtype_range_kernelTransitionMap (f₁ : V₀ →ₗ[k] V₁) (g : V₁ →ₗ[k] V₃) :
    (LinearMap.range (kernelTransitionMap f₁ g)).map (LinearMap.ker g).subtype =
      (LinearMap.ker (g.comp f₁)).map f₁ := by
  rw [← LinearMap.range_comp]
  change LinearMap.range (f₁.domRestrict (LinearMap.ker (g.comp f₁))) = _
  exact LinearMap.range_domRestrict (LinearMap.ker (g.comp f₁)) f₁

end KernelTransition

section KernelBox

variable {k : Type*} [DivisionRing k]
variable {V₀ V₁ V₂ V₃ : Type*} [AddCommGroup V₀] [Module k V₀]
variable [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
variable [AddCommGroup V₃] [Module k V₃]

/-- Given three composable linear maps `f₁ : V₀ →ₗ[k] V₁`, `f₂ : V₁ →ₗ[k] V₂`, and
`f₃ : V₂ →ₗ[k] V₃`, the kernel box subquotient
`ker (f₃ ∘ₗ f₂) ⧸ (((ker (f₃ ∘ₗ (f₂ ∘ₗ f₁))).map f₁ ⊔ ker f₂).comap (ker (f₃ ∘ₗ f₂)).subtype)`. -/
abbrev kernelBoxQuot (f₁ : V₀ →ₗ[k] V₁) (f₂ : V₁ →ₗ[k] V₂) (f₃ : V₂ →ₗ[k] V₃) : Type _ :=
  ↥(LinearMap.ker (f₃.comp f₂)) ⧸
    (((LinearMap.ker (f₃.comp (f₂.comp f₁))).map f₁ ⊔ LinearMap.ker f₂).comap
      (LinearMap.ker (f₃.comp f₂)).subtype)

private lemma finrank_map_add_finrank_ker_of_ker_le [Module.Finite k V₀] (f₁ : V₀ →ₗ[k] V₁)
    {K : Submodule k V₀} (hK : LinearMap.ker f₁ ≤ K) :
    Module.finrank k ↥(K.map f₁) + Module.finrank k ↥(LinearMap.ker f₁) =
      Module.finrank k ↥K := by
  let φ : ↥K →ₗ[k] V₁ := f₁.domRestrict K
  have hker : LinearMap.ker φ = (LinearMap.ker f₁).comap K.subtype := by
    ext x
    rfl
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
  rw [φ.quotKerEquivRange.finrank_eq, LinearMap.range_domRestrict, hker,
    (Submodule.comapSubtypeEquivOfLe hK).finrank_eq] at hquot
  exact hquot

/-- When `V₀` and `ker (f₃ ∘ₗ f₂)` are finite-dimensional over `k`, the dimension of
`kernelBoxQuot f₁ f₂ f₃` satisfies the additive four-term kernel identity
$\dim Q + \dim \ker(f_3 \circ f_2 \circ f_1) + \dim \ker f_2 =
\dim \ker(f_3 \circ f_2) + \dim \ker(f_2 \circ f_1)$. -/
theorem finrank_kernelBoxQuot_add [Module.Finite k V₀] (f₁ : V₀ →ₗ[k] V₁) (f₂ : V₁ →ₗ[k] V₂)
    (f₃ : V₂ →ₗ[k] V₃) [Module.Finite k ↥(LinearMap.ker (f₃.comp f₂))] :
    Module.finrank k (kernelBoxQuot f₁ f₂ f₃) +
        Module.finrank k ↥(LinearMap.ker (f₃.comp (f₂.comp f₁))) +
        Module.finrank k ↥(LinearMap.ker f₂) =
      Module.finrank k ↥(LinearMap.ker (f₃.comp f₂)) +
        Module.finrank k ↥(LinearMap.ker (f₂.comp f₁)) := by
  have hA_le : (LinearMap.ker (f₃.comp (f₂.comp f₁))).map f₁ ≤ LinearMap.ker (f₃.comp f₂) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hB_le : LinearMap.ker f₂ ≤ LinearMap.ker (f₃.comp f₂) := fun x hx ↦ by
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    rw [LinearMap.mem_ker.mp hx, map_zero]
  have hsup_le :
      (LinearMap.ker (f₃.comp (f₂.comp f₁))).map f₁ ⊔ LinearMap.ker f₂ ≤
        LinearMap.ker (f₃.comp f₂) :=
    sup_le hA_le hB_le
  have hfinA : Module.Finite k ↥((LinearMap.ker (f₃.comp (f₂.comp f₁))).map f₁) :=
    Module.Finite.map _ f₁
  have hfinB : Module.Finite k ↥(LinearMap.ker f₂) :=
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hB_le)
  have hquot :
      Module.finrank k (kernelBoxQuot f₁ f₂ f₃) +
          Module.finrank k ↥((LinearMap.ker (f₃.comp (f₂.comp f₁))).map f₁ ⊔ LinearMap.ker f₂) =
        Module.finrank k ↥(LinearMap.ker (f₃.comp f₂)) := by
    rw [← (Submodule.comapSubtypeEquivOfLe hsup_le).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  have hinf_eq :
      (LinearMap.ker (f₃.comp (f₂.comp f₁))).map f₁ ⊓ LinearMap.ker f₂ =
        (LinearMap.ker (f₂.comp f₁)).map f₁ := by
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · rintro ⟨⟨x, _, rfl⟩, hy⟩
      exact ⟨x, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, by rw [hx, map_zero], rfl⟩, hx⟩
  have hmod :
      Module.finrank k ↥((LinearMap.ker (f₃.comp (f₂.comp f₁))).map f₁ ⊔ LinearMap.ker f₂) +
          Module.finrank k ↥((LinearMap.ker (f₂.comp f₁)).map f₁) =
        Module.finrank k ↥((LinearMap.ker (f₃.comp (f₂.comp f₁))).map f₁) +
          Module.finrank k ↥(LinearMap.ker f₂) := by
    rw [← hinf_eq]
    exact Submodule.finrank_sup_add_finrank_inf_eq _ _
  have hker₁₃ : LinearMap.ker f₁ ≤ LinearMap.ker (f₃.comp (f₂.comp f₁)) := fun x hx ↦ by
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    rw [LinearMap.mem_ker.mp hx, map_zero, map_zero]
  have hker₁₂ : LinearMap.ker f₁ ≤ LinearMap.ker (f₂.comp f₁) := fun x hx ↦ by
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    rw [LinearMap.mem_ker.mp hx, map_zero]
  have hmap₁₃ := finrank_map_add_finrank_ker_of_ker_le f₁ hker₁₃
  have hmap₁₂ := finrank_map_add_finrank_ker_of_ker_le f₁ hker₁₂
  omega

/-- Integer-cast alternating dimension formula for `kernelBoxQuot f₁ f₂ f₃` when
`V₀` and `ker (f₃ ∘ₗ f₂)` are finite-dimensional over `k`. -/
theorem cast_finrank_kernelBoxQuot [Module.Finite k V₀] (f₁ : V₀ →ₗ[k] V₁) (f₂ : V₁ →ₗ[k] V₂)
    (f₃ : V₂ →ₗ[k] V₃) [Module.Finite k ↥(LinearMap.ker (f₃.comp f₂))] :
    (Module.finrank k (kernelBoxQuot f₁ f₂ f₃) : ℤ) =
      (Module.finrank k ↥(LinearMap.ker (f₃.comp f₂)) : ℤ) +
        Module.finrank k ↥(LinearMap.ker (f₂.comp f₁)) -
        Module.finrank k ↥(LinearMap.ker (f₃.comp (f₂.comp f₁))) -
        Module.finrank k ↥(LinearMap.ker f₂) := by
  have h := finrank_kernelBoxQuot_add f₁ f₂ f₃
  omega

end KernelBox

/-! ### Antitone positive-radius stabilization for germ quotients -/

section Stabilization

variable {k : Type*} [DivisionRing k]

/-- In a finite-dimensional vector space `W` over a division ring `k`, any family
`S : ℝ → Submodule k W` that is antitone on `(0, ∞)` eventually equals `⨆ δ > 0, S δ` along the
right-hand neighborhood filter `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem eventually_nhdsWithin_pos_eq_biSup {W : Type*} [AddCommGroup W] [Module k W]
    [Module.Finite k W] {S : ℝ → Submodule k W}
    (hS : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → S ε₂ ≤ S ε₁) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), S ε = ⨆ δ > (0 : ℝ), S δ := by
  classical
  have hex : ∃ m : ℕ, ∃ δ > (0 : ℝ), Module.finrank k W - Module.finrank k ↥(S δ) = m :=
    ⟨_, 1, one_pos, rfl⟩
  obtain ⟨ε₀, hε₀, hm₀⟩ := Nat.find_spec hex
  have hmax : ∀ η > (0 : ℝ), Module.finrank k ↥(S η) ≤ Module.finrank k ↥(S ε₀) := fun η hη ↦ by
    have hmin := Nat.find_min' hex ⟨η, hη, rfl⟩
    have hle₀ := Submodule.finrank_le (S ε₀)
    have hleη := Submodule.finrank_le (S η)
    omega
  have htop : ⨆ δ > (0 : ℝ), S δ = S ε₀ := by
    refine le_antisymm (iSup₂_le fun δ hδ ↦ ?_) (le_iSup₂_of_le ε₀ hε₀ le_rfl)
    have hmin_pos : 0 < min ε₀ δ := lt_min hε₀ hδ
    have heq : S ε₀ = S (min ε₀ δ) :=
      Submodule.eq_of_le_of_finrank_le (hS hmin_pos (min_le_left ε₀ δ)) (hmax _ hmin_pos)
    rw [heq]
    exact hS hmin_pos (min_le_right ε₀ δ)
  rw [htop]
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  exact le_antisymm (by rw [← htop]; exact le_iSup₂_of_le ε hε.1 le_rfl) (hS hε.1 hε.2.le)

/-- Given a finite-dimensional submodule `M` of a `k`-vector space `V` and a family
`D : ℝ → Submodule k V` that is antitone on `(0, ∞)`, the pulled-back family
`ε ↦ (D ε).comap M.subtype` eventually equals `(⨆ δ > 0, D δ).comap M.subtype` along
`nhdsWithin 0 (Set.Ioi 0)`. -/
theorem eventually_nhdsWithin_pos_comap_eq_biSup {V : Type*} [AddCommGroup V] [Module k V]
    (M : Submodule k V) [Module.Finite k ↥M] {D : ℝ → Submodule k V}
    (hD : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → D ε₂ ≤ D ε₁) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (D ε).comap M.subtype = (⨆ δ > (0 : ℝ), D δ).comap M.subtype := by
  have hcomap :
      (⨆ δ > (0 : ℝ), (D δ).comap M.subtype) = (⨆ δ > (0 : ℝ), D δ).comap M.subtype := by
    let ι := {δ : ℝ // δ > 0}
    have hne : Nonempty ι := ⟨⟨1, one_pos⟩⟩
    have hdirD : Directed (· ≤ ·) (fun d : ι ↦ D d.1) := fun d₁ d₂ ↦
      ⟨⟨min d₁.1 d₂.1, lt_min d₁.2 d₂.2⟩,
        hD (lt_min d₁.2 d₂.2) (min_le_left _ _),
        hD (lt_min d₁.2 d₂.2) (min_le_right _ _)⟩
    have hdirC : Directed (· ≤ ·) (fun d : ι ↦ (D d.1).comap M.subtype) := fun d₁ d₂ ↦
      ⟨⟨min d₁.1 d₂.1, lt_min d₁.2 d₂.2⟩,
        Submodule.comap_mono (hD (lt_min d₁.2 d₂.2) (min_le_left _ _)),
        Submodule.comap_mono (hD (lt_min d₁.2 d₂.2) (min_le_right _ _))⟩
    ext x
    rw [Submodule.mem_comap, Submodule.coe_subtype, iSup_subtype', iSup_subtype',
      Submodule.mem_iSup_of_directed _ hdirC, Submodule.mem_iSup_of_directed _ hdirD]
    rfl
  rw [← hcomap]
  exact eventually_nhdsWithin_pos_eq_biSup fun _ _ h₁ h₂ ↦ Submodule.comap_mono (hD h₁ h₂)

/-- Given a finite-dimensional submodule `M` of a `k`-vector space `V` and a family
`D : ℝ → Submodule k V` that is antitone on `(0, ∞)`, the quotient dimension
`Module.finrank k (↥M ⧸ (D ε).comap M.subtype)` eventually stabilizes to
`Module.finrank k (↥M ⧸ (⨆ δ > 0, D δ).comap M.subtype)` along `nhdsWithin 0 (Set.Ioi 0)`. -/
theorem eventually_nhdsWithin_pos_finrank_quotient_eq {V : Type*} [AddCommGroup V] [Module k V]
    (M : Submodule k V) [Module.Finite k ↥M] {D : ℝ → Submodule k V}
    (hD : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → D ε₂ ≤ D ε₁) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Module.finrank k (↥M ⧸ (D ε).comap M.subtype) =
        Module.finrank k (↥M ⧸ (⨆ δ > (0 : ℝ), D δ).comap M.subtype) :=
  (eventually_nhdsWithin_pos_comap_eq_biSup M hD).mono fun _ hε ↦ by rw [hε]

end Stabilization

end Papers.arxiv_1904_02626
