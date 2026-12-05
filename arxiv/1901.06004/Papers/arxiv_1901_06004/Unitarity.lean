module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifu Zheng, "Generalized Watson Transforms
   II: The Complementary Series of GL(2, R)", arXiv:1901.06004 (v1),
   https://arxiv.org/abs/1901.06004. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_06004.BesselCyclic
public import Papers.arxiv_1901_06004.RhoDenseAndBorel
public import Papers.arxiv_1901_06004.WatsonTransform

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Unitarity of the Complementary Series of $\mathrm{GL}(2, \mathbb{R})$

This module formalizes Section 5, Theorem 5.1 of Qifu Zheng, *"Generalized Watson
Transforms II: The Complementary Series of $\mathrm{GL}(2, \mathbb{R})$"* (`arXiv:1901.06004v1`),
under standard Lean axioms:

1. For $0 < s < 1$, applying the generalized Watson transform existence and uniqueness criterion
   to the cyclic $D$-representations on the orthogonal even and odd subspaces
   $H_s = H_s^+ \oplus H_s^-$ with cyclic vectors $\phi_s \in H_s^+$ and
   $\tilde{\psi}_s \in H_s^-$ yields unitary involutions $W_+$ and $W_-$ intertwining
   $R^\pm(\gamma)$ with $R^\pm(\gamma^{-1})$ and satisfying $W_+ \phi_s = \phi_s$ and
   $W_- \tilde{\psi}_s = -\tilde{\psi}_s$.
2. Their orthogonal direct sum $W = W_+ \oplus W_-$ on $H_s$ is a unitary involution intertwining
   $R(\gamma)$ with $R(\gamma^{-1})$ and intertwining $\pi_s(p)$ via $\mathcal{F}_{V \to H}$ on
   all of $V_s$.
3. Combining `borelActionH` on the upper-triangular Borel subgroup $Q$ with $W$ on the Weyl
   reflection $p$ along the Bruhat decomposition $G = Q \cup N p D N$ produces the complementary
   series representation $\rho_s$ of $\mathrm{GL}(2, \mathbb{R})$ on $H_s$, which satisfies
   $\rho_s(g) \circ \mathcal{F}_{V \to H} = \mathcal{F}_{V \to H} \circ \pi_s(g)$ for all
   $g \in \mathrm{GL}(2, \mathbb{R})$ and is unitary on $H_s$.

## Main declarations

* `Papers.arxiv_1901_06004.weylEvenOp`, `Papers.arxiv_1901_06004.weylOddOp`: the generalized
  Watson transforms $W_+$ on $H_s^+$ and $W_-$ on $H_s^-$.
* `Papers.arxiv_1901_06004.weylActionH`: the orthogonal direct-sum Weyl involution
  $W = W_+ \oplus W_- \in \mathcal{U}(H_s)$, satisfying $W^2 = I$,
  $W R(\gamma) = R(\gamma^{-1}) W$, $W \phi_s = \phi_s$, $W \tilde{\psi}_s = -\tilde{\psi}_s$,
  and $W \circ \mathcal{F}_{V \to H} = \mathcal{F}_{V \to H} \circ \pi_s(p)$.
* `Papers.arxiv_1901_06004.rhoRep`: the complementary series representation $\rho_s$ of
  $\mathrm{GL}(2, \mathbb{R})$ on $H_s = L^2(\mathbb{R}, |x|^{-s}\,dx)$ for $0 < s < 1$.
* `Papers.arxiv_1901_06004.rhoRep_comp_fourierVToH`: global intertwining identity
  $\rho_s(g) \circ \mathcal{F}_{V \to H} = \mathcal{F}_{V \to H} \circ \pi_s(g)$ for all
  $g \in \mathrm{GL}(2, \mathbb{R})$.
* `Papers.arxiv_1901_06004.isUnitary_rhoRep`: **Theorem 5.1**, proving that $\rho_s$ is a
  unitary representation of $\mathrm{GL}(2, \mathbb{R})$ on $H_s$ for $s \in (0, 1)$.

## Source correspondence

* `main.tex`, Section 5, Theorem 5.1 (lines 229--232) and Proof of Theorem 5.1 (lines 363--386):
  `weylEvenOp`, `weylOddOp`, `weylActionH`, `weylActionH_sq`, `weylActionH_comp_diagRep`,
  `weylActionH_phiVec`, `weylActionH_mem_unitary`, `rhoRep`, `rhoRep_comp_fourierVToH`, and
  `isUnitary_rhoRep`.

## Formalization notes

* Uses the repaired odd Bessel-potential cyclic generator $\tilde{\psi}_s$ (`psiRepairedOddVec`
  from `BesselCyclic.lean`, replacing the non-integrable exponent $-(s + 1)/2$ in Lemma 5.4 by
  $-(s + 3)/2$) and constructs $\rho_s$ by continuous extension from the dense range
  $\mathcal{F}_{V \to H}(V_s) \subseteq H_s$ along the Bruhat generators $Q \cup \{p\}$ rather
  than assuming $\mathcal{F}_{V \to H}(V_s) = H_s$. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Real Topology ComplexConjugate

namespace Papers.arxiv_1901_06004

/-! ### 1. Generalized Watson Transforms $W_+$ on $H_s^+$ and $W_-$ on $H_s^-$ -/

/-- Existence and uniqueness package for the even generalized Watson transform $W_+$ on
$H_s^+$. -/
theorem existsUnique_weylEvenOp {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ W : evenSubspace ((s : ℂ)).re →L[ℂ] evenSubspace ((s : ℂ)).re,
      IsGeneralizedWatsonTransform (diagRepEven (s : ℂ))
        (invContRepresentation (diagRepEven (s : ℂ))) W ∧
      W (phiEvenVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)) =
        phiEvenVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) ∧
      ∀ T : evenSubspace ((s : ℂ)).re →L[ℂ] evenSubspace ((s : ℂ)).re,
        (∀ γ : diagonalSubgroup,
          T.comp (diagRepEven (s : ℂ) γ) = (invContRepresentation (diagRepEven (s : ℂ)) γ).comp T) →
        T (phiEvenVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)) =
          phiEvenVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) →
        T = W := by
  have hs0' : 0 < ((s : ℂ)).re := by simpa using hs0
  have hs1' : ((s : ℂ)).re < 1 := by simpa using hs1
  obtain ⟨W, hW, hWφ, huniq⟩ := existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero
    (isUnitary_diagRepEven (s : ℂ))
    (dense_span_diagRepEven_phi hs0' hs1')
    (im_inner_phiEvenVec_diagRepEven_eq_zero hs0 hs1)
    (Or.inl rfl : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1)
  refine ⟨W, hW, by simpa using hWφ, fun T hTinter hTφ ↦ huniq T hTinter (by simpa using hTφ)⟩

/-- The unique generalized Watson transform $W_+$ on $H_s^+$ intertwining $R^+(\gamma)$ with
$R^+(\gamma^{-1})$ and fixing $\phi_s$. -/
def weylEvenOp {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    evenSubspace ((s : ℂ)).re →L[ℂ] evenSubspace ((s : ℂ)).re :=
  (existsUnique_weylEvenOp hs0 hs1).choose

theorem isGeneralizedWatsonTransform_weylEvenOp {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsGeneralizedWatsonTransform (diagRepEven (s : ℂ))
      (invContRepresentation (diagRepEven (s : ℂ))) (weylEvenOp hs0 hs1) :=
  (existsUnique_weylEvenOp hs0 hs1).choose_spec.1

theorem weylEvenOp_phiEvenVec {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    weylEvenOp hs0 hs1 (phiEvenVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)) =
      phiEvenVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) :=
  (existsUnique_weylEvenOp hs0 hs1).choose_spec.2.1

/-- Existence and uniqueness package for the odd generalized Watson transform $W_-$ on
$H_s^-$. -/
theorem existsUnique_weylOddOp {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ W : oddSubspace ((s : ℂ)).re →L[ℂ] oddSubspace ((s : ℂ)).re,
      IsGeneralizedWatsonTransform (diagRepOdd (s : ℂ))
        (invContRepresentation (diagRepOdd (s : ℂ))) W ∧
      W (psiRepairedOddVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)) =
        -psiRepairedOddVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) ∧
      ∀ T : oddSubspace ((s : ℂ)).re →L[ℂ] oddSubspace ((s : ℂ)).re,
        (∀ γ : diagonalSubgroup,
          T.comp (diagRepOdd (s : ℂ) γ) = (invContRepresentation (diagRepOdd (s : ℂ)) γ).comp T) →
        T (psiRepairedOddVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)) =
          -psiRepairedOddVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) →
        T = W := by
  have hs0' : 0 < ((s : ℂ)).re := by simpa using hs0
  have hs1' : ((s : ℂ)).re < 1 := by simpa using hs1
  obtain ⟨W, hW, hWψ, huniq⟩ := existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero
    (isUnitary_diagRepOdd (s : ℂ))
    (dense_span_diagRepOdd_psiRepaired hs0' hs1')
    (im_inner_psiRepairedOddVec_diagRepOdd_eq_zero hs0 hs1)
    (Or.inr rfl : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1)
  refine ⟨W, hW, by simpa using hWψ, fun T hTinter hTψ ↦ huniq T hTinter (by simpa using hTψ)⟩

/-- The unique generalized Watson transform $W_-$ on $H_s^-$ intertwining $R^-(\gamma)$ with
$R^-(\gamma^{-1})$ and sending $\tilde{\psi}_s \mapsto -\tilde{\psi}_s$. -/
def weylOddOp {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    oddSubspace ((s : ℂ)).re →L[ℂ] oddSubspace ((s : ℂ)).re :=
  (existsUnique_weylOddOp hs0 hs1).choose

theorem isGeneralizedWatsonTransform_weylOddOp {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsGeneralizedWatsonTransform (diagRepOdd (s : ℂ))
      (invContRepresentation (diagRepOdd (s : ℂ))) (weylOddOp hs0 hs1) :=
  (existsUnique_weylOddOp hs0 hs1).choose_spec.1

theorem weylOddOp_psiRepairedOddVec {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    weylOddOp hs0 hs1
        (psiRepairedOddVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)) =
      -psiRepairedOddVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) :=
  (existsUnique_weylOddOp hs0 hs1).choose_spec.2.1

/-! ### 2. Direct-Sum Weyl Involution $W = W_+ \oplus W_-$ on $H_s$ -/

/-- Orthogonal projection $v \mapsto \tfrac{1}{2}(v + P v)$ from $H_s$ onto $H_s^+$. -/
def evenProjSub (s : ℝ) : weightedL2H s →L[ℂ] evenSubspace s :=
  ((2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ (weightedL2H s) +
    (parityFlip s).toContinuousLinearEquiv.toContinuousLinearMap)).codRestrict
      (evenSubspace s) fun v ↦ by
    have h1 : ((2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ (weightedL2H s) +
        (parityFlip s).toContinuousLinearEquiv.toContinuousLinearMap)) v =
        (2 : ℂ)⁻¹ • (v + parityFlip s v) := rfl
    rw [mem_evenSubspace_iff, h1, map_smul, map_add, parityFlip_apply_apply, add_comm]

/-- Orthogonal projection $v \mapsto \tfrac{1}{2}(v - P v)$ from $H_s$ onto $H_s^-$. -/
def oddProjSub (s : ℝ) : weightedL2H s →L[ℂ] oddSubspace s :=
  ((2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ (weightedL2H s) -
    (parityFlip s).toContinuousLinearEquiv.toContinuousLinearMap)).codRestrict
      (oddSubspace s) fun v ↦ by
    have h1 : ((2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ (weightedL2H s) -
        (parityFlip s).toContinuousLinearEquiv.toContinuousLinearMap)) v =
        (2 : ℂ)⁻¹ • (v - parityFlip s v) := rfl
    rw [mem_oddSubspace_iff, h1, map_smul, map_sub, parityFlip_apply_apply, ← smul_neg, neg_sub]

private lemma coe_evenProjSub_apply (s : ℝ) (v : weightedL2H s) :
    (evenProjSub s v : weightedL2H s) = (2 : ℂ)⁻¹ • (v + parityFlip s v) :=
  rfl

private lemma coe_oddProjSub_apply (s : ℝ) (v : weightedL2H s) :
    (oddProjSub s v : weightedL2H s) = (2 : ℂ)⁻¹ • (v - parityFlip s v) :=
  rfl

private lemma evenProjSub_add_oddProjSub (s : ℝ) (v : weightedL2H s) :
    (evenProjSub s v : weightedL2H s) + (oddProjSub s v : weightedL2H s) = v := by
  rw [coe_evenProjSub_apply, coe_oddProjSub_apply, ← smul_add, add_add_sub_cancel,
    ← two_smul ℂ v, smul_smul]
  norm_num

private lemma evenProjSub_of_mem {s : ℝ} {v : weightedL2H s} (hv : v ∈ evenSubspace s) :
    evenProjSub s v = ⟨v, hv⟩ := by
  ext1
  rw [coe_evenProjSub_apply, (mem_evenSubspace_iff s v).mp hv, ← two_smul ℂ v, smul_smul]
  norm_num

private lemma oddProjSub_of_mem_even {s : ℝ} {v : weightedL2H s} (hv : v ∈ evenSubspace s) :
    oddProjSub s v = 0 := by
  ext1
  rw [coe_oddProjSub_apply, (mem_evenSubspace_iff s v).mp hv, sub_self, smul_zero,
    ZeroMemClass.coe_zero]

private lemma oddProjSub_of_mem {s : ℝ} {v : weightedL2H s} (hv : v ∈ oddSubspace s) :
    oddProjSub s v = ⟨v, hv⟩ := by
  ext1
  rw [coe_oddProjSub_apply, (mem_oddSubspace_iff s v).mp hv, sub_neg_eq_add, ← two_smul ℂ v,
    smul_smul]
  norm_num

private lemma evenProjSub_of_mem_odd {s : ℝ} {v : weightedL2H s} (hv : v ∈ oddSubspace s) :
    evenProjSub s v = 0 := by
  ext1
  rw [coe_evenProjSub_apply, (mem_oddSubspace_iff s v).mp hv, add_neg_cancel, smul_zero,
    ZeroMemClass.coe_zero]

private lemma evenProjSub_diagRep (s : ℝ) (γ : diagonalSubgroup) (v : weightedL2H s) :
    evenProjSub ((s : ℂ)).re (diagRep (s : ℂ) γ v) =
      diagRepEven (s : ℂ) γ (evenProjSub ((s : ℂ)).re v) := by
  ext1
  rw [coe_diagRepEven_apply]
  change (evenProjSub s (diagRep (s : ℂ) γ v) : weightedL2H s) =
    diagRep (s : ℂ) γ (evenProjSub s v : weightedL2H s)
  have hp := diagRep_parityFlip (s := (s : ℂ)) γ v
  dsimp only [Complex.ofReal_re] at hp
  rw [coe_evenProjSub_apply, coe_evenProjSub_apply, map_smul, map_add, ← hp]

private lemma oddProjSub_diagRep (s : ℝ) (γ : diagonalSubgroup) (v : weightedL2H s) :
    oddProjSub ((s : ℂ)).re (diagRep (s : ℂ) γ v) =
      diagRepOdd (s : ℂ) γ (oddProjSub ((s : ℂ)).re v) := by
  ext1
  rw [coe_diagRepOdd_apply]
  change (oddProjSub s (diagRep (s : ℂ) γ v) : weightedL2H s) =
    diagRep (s : ℂ) γ (oddProjSub s v : weightedL2H s)
  have hp := diagRep_parityFlip (s := (s : ℂ)) γ v
  dsimp only [Complex.ofReal_re] at hp
  rw [coe_oddProjSub_apply, coe_oddProjSub_apply, map_smul, map_sub, ← hp]

/-- The Weyl operator $W = \rho_s(p) = W_+ \oplus W_-$ on $H_s = H_s^+ \oplus H_s^-$ for
$0 < s < 1$. -/
def weylActionH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : weightedL2H s →L[ℂ] weightedL2H s :=
  (evenSubspace ((s : ℂ)).re).subtypeL.comp ((weylEvenOp hs0 hs1).comp (evenProjSub s)) +
    (oddSubspace ((s : ℂ)).re).subtypeL.comp ((weylOddOp hs0 hs1).comp (oddProjSub s))

theorem weylActionH_apply {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (v : weightedL2H s) :
    weylActionH hs0 hs1 v =
      (weylEvenOp hs0 hs1 (evenProjSub s v) : weightedL2H s) +
        (weylOddOp hs0 hs1 (oddProjSub s v) : weightedL2H s) :=
  rfl

/-- Action of `weylActionH` on an even vector $v \in H_s^+$ reduces to $W_+ v$. -/
theorem weylActionH_apply_of_mem_evenSubspace {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {v : weightedL2H s} (hv : v ∈ evenSubspace ((s : ℂ)).re) :
    weylActionH hs0 hs1 v = (weylEvenOp hs0 hs1 ⟨v, hv⟩ : weightedL2H s) := by
  have hv' : v ∈ evenSubspace s := hv
  rw [weylActionH_apply, evenProjSub_of_mem hv', oddProjSub_of_mem_even hv', map_zero,
    ZeroMemClass.coe_zero, add_zero]

/-- Action of `weylActionH` on an odd vector $v \in H_s^-$ reduces to $W_- v$. -/
theorem weylActionH_apply_of_mem_oddSubspace {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {v : weightedL2H s} (hv : v ∈ oddSubspace ((s : ℂ)).re) :
    weylActionH hs0 hs1 v = (weylOddOp hs0 hs1 ⟨v, hv⟩ : weightedL2H s) := by
  have hv' : v ∈ oddSubspace s := hv
  rw [weylActionH_apply, evenProjSub_of_mem_odd hv', oddProjSub_of_mem hv', map_zero,
    ZeroMemClass.coe_zero, zero_add]

/-- The Weyl operator $W$ fixes the even Bessel-potential cyclic vector $\phi_s$. -/
theorem weylActionH_phiVec {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    weylActionH hs0 hs1 (phiVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)) =
      phiVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) := by
  have hs0' : 0 < ((s : ℂ)).re := by simpa using hs0
  have hs1' : ((s : ℂ)).re < 1 := by simpa using hs1
  rw [weylActionH_apply_of_mem_evenSubspace hs0 hs1 (phiVec_mem_evenSubspace hs0' hs1')]
  exact congrArg Subtype.val (weylEvenOp_phiEvenVec hs0 hs1)

/-- The Weyl operator $W$ negates the repaired odd Bessel-potential cyclic vector
$\tilde{\psi}_s$. -/
theorem weylActionH_psiRepairedVec {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    weylActionH hs0 hs1
        (psiRepairedVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)) =
      -psiRepairedVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) := by
  have hs0' : 0 < ((s : ℂ)).re := by simpa using hs0
  have hs1' : ((s : ℂ)).re < 1 := by simpa using hs1
  rw [weylActionH_apply_of_mem_oddSubspace hs0 hs1 (psiRepairedVec_mem_oddSubspace hs0' hs1')]
  exact congrArg Subtype.val (weylOddOp_psiRepairedOddVec hs0 hs1)

/-- Property (i) in Proof of Theorem 5.1: $W^2 = I$ on $H_s$. -/
theorem weylActionH_sq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    weylActionH hs0 hs1 ^ 2 = 1 := by
  ext v : 1
  calc
    (weylActionH hs0 hs1 ^ 2) v
      = weylActionH hs0 hs1
          ((weylEvenOp hs0 hs1 (evenProjSub s v) : weightedL2H s) +
            (weylOddOp hs0 hs1 (oddProjSub s v) : weightedL2H s)) := rfl
    _ = weylActionH hs0 hs1 (weylEvenOp hs0 hs1 (evenProjSub s v) : weightedL2H s) +
          weylActionH hs0 hs1 (weylOddOp hs0 hs1 (oddProjSub s v) : weightedL2H s) :=
        map_add _ _ _
    _ = (weylEvenOp hs0 hs1 (weylEvenOp hs0 hs1 (evenProjSub s v)) : weightedL2H s) +
          (weylOddOp hs0 hs1 (weylOddOp hs0 hs1 (oddProjSub s v)) : weightedL2H s) := by
        rw [weylActionH_apply_of_mem_evenSubspace hs0 hs1 (weylEvenOp hs0 hs1 (evenProjSub s v)).2,
          weylActionH_apply_of_mem_oddSubspace hs0 hs1 (weylOddOp hs0 hs1 (oddProjSub s v)).2]
    _ = (evenProjSub s v : weightedL2H s) + (oddProjSub s v : weightedL2H s) := by
        rw [(isGeneralizedWatsonTransform_weylEvenOp hs0 hs1).apply_apply,
          (isGeneralizedWatsonTransform_weylOddOp hs0 hs1).apply_apply]
    _ = v := evenProjSub_add_oddProjSub s v

/-- Property (ii) in Proof of Theorem 5.1: $W R(\gamma) = R(\gamma^{-1}) W$ on $H_s$ for every
$\gamma \in D$. -/
theorem weylActionH_comp_diagRep {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (γ : diagonalSubgroup) :
    (weylActionH hs0 hs1).comp (diagRep (s : ℂ) γ) =
      (diagRep (s : ℂ) γ⁻¹).comp (weylActionH hs0 hs1) := by
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply]
  have hev := evenProjSub_diagRep s γ v
  have hodd := oddProjSub_diagRep s γ v
  dsimp only [Complex.ofReal_re] at hev hodd
  change weylActionH hs0 hs1 (diagRep (s : ℂ) γ v) = diagRep (s : ℂ) γ⁻¹ (weylActionH hs0 hs1 v)
  rw [weylActionH_apply, hev, hodd,
    (isGeneralizedWatsonTransform_weylEvenOp hs0 hs1).apply_map,
    (isGeneralizedWatsonTransform_weylOddOp hs0 hs1).apply_map,
    invContRepresentation_apply, invContRepresentation_apply,
    coe_diagRepEven_apply, coe_diagRepOdd_apply, ← map_add, ← weylActionH_apply]

private lemma norm_add_sq_eq_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (h : inner ℂ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [@norm_add_sq ℂ, h, map_zero]
  ring

/-- Norm preservation of $W = W_+ \oplus W_-$ via orthogonal Pythagoras on $H_s^+ \oplus H_s^-$. -/
theorem norm_weylActionH_apply {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (v : weightedL2H s) :
    ‖weylActionH hs0 hs1 v‖ = ‖v‖ := by
  have horth_W : inner ℂ (weylEvenOp hs0 hs1 (evenProjSub s v) : weightedL2H s)
      (weylOddOp hs0 hs1 (oddProjSub s v) : weightedL2H s) = 0 :=
    inner_eq_zero_of_mem_even_of_mem_odd
      (weylEvenOp hs0 hs1 (evenProjSub s v)).2 (weylOddOp hs0 hs1 (oddProjSub s v)).2
  have horth_P : inner ℂ (evenProjSub s v : weightedL2H s) (oddProjSub s v : weightedL2H s) = 0 :=
    inner_eq_zero_of_mem_even_of_mem_odd (evenProjSub s v).2 (oddProjSub s v).2
  have hsq_eq : ‖weylActionH hs0 hs1 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [weylActionH_apply, norm_add_sq_eq_of_inner_eq_zero horth_W,
      Submodule.norm_coe, Submodule.norm_coe,
      (isGeneralizedWatsonTransform_weylEvenOp hs0 hs1).norm_map,
      (isGeneralizedWatsonTransform_weylOddOp hs0 hs1).norm_map,
      ← Submodule.norm_coe (evenProjSub s v), ← Submodule.norm_coe (oddProjSub s v),
      ← norm_add_sq_eq_of_inner_eq_zero horth_P, evenProjSub_add_oddProjSub]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq_eq

/-- Unitarity of $W = \rho_s(p)$ on $H_s$. -/
theorem weylActionH_mem_unitary {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    weylActionH hs0 hs1 ∈ unitary (weightedL2H s →L[ℂ] weightedL2H s) := by
  have hsq : weylActionH hs0 hs1 * weylActionH hs0 hs1 = 1 := by
    simpa [sq] using weylActionH_sq hs0 hs1
  have hunit : IsUnit (weylActionH hs0 hs1) :=
    isUnit_iff_exists.mpr ⟨weylActionH hs0 hs1, hsq, hsq⟩
  exact hunit.mem_unitary_of_star_mul_self
    ((weylActionH hs0 hs1).norm_map_iff_adjoint_comp_self.mp (norm_weylActionH_apply hs0 hs1))

/-- Linear isometry equivalence bundling the Weyl involution `weylActionH` on $H_s$. -/
def weylLinearIsometryEquiv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    weightedL2H s ≃ₗᵢ[ℂ] weightedL2H s where
  toLinearEquiv :=
    { toFun := weylActionH hs0 hs1
      map_add' := (weylActionH hs0 hs1).map_add
      map_smul' := (weylActionH hs0 hs1).map_smul
      invFun := weylActionH hs0 hs1
      left_inv := fun v ↦ DFunLike.congr_fun (weylActionH_sq hs0 hs1) v
      right_inv := fun v ↦ DFunLike.congr_fun (weylActionH_sq hs0 hs1) v }
  norm_map' := norm_weylActionH_apply hs0 hs1

/-! ### 3. Intertwining of $W$ with $\pi_s(p)$ on $V_s$ -/

private lemma fourierVToH_phiPreimageVec {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fourierVToH hs0 hs1 (phiPreimageVec s) =
      phiVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) := by
  have hs0' : 0 < ((s : ℂ)).re := by simpa using hs0
  have hs1' : ((s : ℂ)).re < 1 := by simpa using hs1
  have htoL2 : toL2OfWeightedL2V hs0 (phiPreimageVec s) =
      (memLp_phiPreimageFun_volume hs0').toLp (phiPreimageFun (s : ℂ)) :=
    Lp.ext ((coeFn_toL2OfWeightedL2V hs0 (phiPreimageVec s)).trans
      ((coeFn_phiPreimageVec s).trans (memLp_phiPreimageFun_volume hs0').coeFn_toLp.symm))
  apply Lp.ext
  rw [ae_eq_measureH_iff]
  refine (coeFn_fourierVToH hs0 hs1 (phiPreimageVec s)).trans ?_
  rw [htoL2]
  exact (coeFn_angularFourierEquiv_of_integrable
    (integrable_phiPreimageFun hs0') (memLp_phiPreimageFun_volume hs0')).trans
    (coeFn_phiVec hs0' hs1').symm

private lemma fourierVToH_psiRepairedPreimageVec {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fourierVToH hs0 hs1 (psiRepairedPreimageVec (by linarith : s < 2)) =
      psiRepairedVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) := by
  have hs0' : 0 < ((s : ℂ)).re := by simpa using hs0
  have hs1' : ((s : ℂ)).re < 1 := by simpa using hs1
  have htoL2 : toL2OfWeightedL2V hs0 (psiRepairedPreimageVec (by linarith : s < 2)) =
      (memLp_psiRepairedPreimageFun_volume (by linarith : -1 < ((s : ℂ)).re)).toLp
        (psiRepairedPreimageFun (s : ℂ)) :=
    Lp.ext ((coeFn_toL2OfWeightedL2V hs0 _).trans
      ((coeFn_psiRepairedPreimageVec (by linarith : s < 2)).trans
        (memLp_psiRepairedPreimageFun_volume (by linarith : -1 < ((s : ℂ)).re)).coeFn_toLp.symm))
  apply Lp.ext
  rw [ae_eq_measureH_iff]
  refine (coeFn_fourierVToH hs0 hs1 _).trans ?_
  rw [htoL2]
  exact (coeFn_angularFourierEquiv_of_integrable
    (integrable_psiRepairedPreimageFun hs0')
    (memLp_psiRepairedPreimageFun_volume (by linarith : -1 < ((s : ℂ)).re))).trans
    (coeFn_psiRepairedVec hs0' hs1').symm

private lemma diagRep_comp_fourierVToH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (γ : diagonalSubgroup) (f : weightedL2V s) :
    diagRep (s : ℂ) γ (fourierVToH hs0 hs1 f) =
      fourierVToH hs0 hs1 (piCompRep s γ f) := by
  have h := DFunLike.congr_fun (borelActionH_diagonalSubgroup_eq_diagRep (s := s) γ)
    (fourierVToH hs0 hs1 f)
  change (diagRep (s : ℂ)).toMonoidHom γ (fourierVToH hs0 hs1 f) = _
  exact h.symm.trans
    (borelActionH_comp_fourierVToH hs0 hs1 ⟨γ.1, diagonalSubgroup_le_upperTriangularSubgroup γ.2⟩ f)

private lemma piCompRep_scalar_diag (s : ℝ) (c : ℝˣ) :
    piCompRep s (gammaMatrix c c) = 1 := by
  ext f : 1
  apply Lp.ext
  rw [ae_eq_measureV_iff]
  have hq : gammaMatrix c c = qMatrix c c 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  filter_upwards [(ae_eq_measureV_iff s).mp (coeFn_piCompRep_qMatrix s c c 0 f)] with x hx
  rw [hq, hx, zero_add, mul_comm x (c : ℝ), inv_mul_cancel_left₀ c.ne_zero]
  have hc_pos : 0 < |(c : ℝ)| := abs_pos.mpr c.ne_zero
  rw [← Complex.ofReal_mul, ← Real.rpow_add hc_pos]
  have hexp : -(s + 1) / 2 + (s + 1) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, Complex.ofReal_one, one_mul]
  rfl

private lemma weylElement_mul_gammaMatrix (a d : ℝˣ) :
    weylElement * gammaMatrix a d = gammaMatrix d a * weylElement := by
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private lemma gammaMatrix_swap_eq_scalar_mul_inv (a d : ℝˣ) :
    gammaMatrix d a = gammaMatrix (a * d) (a * d) * (gammaMatrix a d)⁻¹ := by
  rw [gammaMatrix_inv, ← gammaMatrix_mul]
  congr 1
  · exact (mul_inv_cancel_comm a d).symm
  · exact (mul_inv_cancel_right a d).symm

private lemma piCompRep_weylElement_mul_diag (s : ℝ) (γ : diagonalSubgroup) :
    piCompRep s (weylElement * (γ : GL (Fin 2) ℝ)) =
      piCompRep s ((γ⁻¹ : diagonalSubgroup) : GL (Fin 2) ℝ) * piCompRep s weylElement := by
  obtain ⟨a, d, hγ⟩ := forall_mem_diagonalSubgroup γ.2
  have hinv : ((γ⁻¹ : diagonalSubgroup) : GL (Fin 2) ℝ) = (gammaMatrix a d)⁻¹ := by
    change (γ : GL (Fin 2) ℝ)⁻¹ = _; rw [hγ]
  have hscal : (piCompRep s).toMonoidHom (gammaMatrix (a * d) (a * d)) = 1 :=
    piCompRep_scalar_diag s (a * d)
  have hmul2 :
      (piCompRep s).toMonoidHom (gammaMatrix (a * d) (a * d) * (gammaMatrix a d)⁻¹) =
        (piCompRep s).toMonoidHom (gammaMatrix (a * d) (a * d)) *
          (piCompRep s).toMonoidHom (gammaMatrix a d)⁻¹ :=
    MonoidHom.map_mul _ _ _
  change (piCompRep s).toMonoidHom (weylElement * (γ : GL (Fin 2) ℝ)) =
    (piCompRep s).toMonoidHom ((γ⁻¹ : diagonalSubgroup) : GL (Fin 2) ℝ) *
      (piCompRep s).toMonoidHom weylElement
  rw [hγ, hinv, weylElement_mul_gammaMatrix, gammaMatrix_swap_eq_scalar_mul_inv a d,
    MonoidHom.map_mul, hmul2, hscal, one_mul]

private lemma weylActionH_fourier_diag_phi {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (γ : diagonalSubgroup) :
    weylActionH hs0 hs1 (fourierVToH hs0 hs1 (piCompRep s γ (phiPreimageVec s))) =
      fourierVToH hs0 hs1 (piCompRep s weylElement (piCompRep s γ (phiPreimageVec s))) := by
  have h1 := DFunLike.congr_fun (weylActionH_comp_diagRep hs0 hs1 γ)
    (fourierVToH hs0 hs1 (phiPreimageVec s))
  change weylActionH hs0 hs1 (diagRep (s : ℂ) γ (fourierVToH hs0 hs1 (phiPreimageVec s))) =
    diagRep (s : ℂ) γ⁻¹ (weylActionH hs0 hs1 (fourierVToH hs0 hs1 (phiPreimageVec s))) at h1
  rw [← diagRep_comp_fourierVToH hs0 hs1 γ (phiPreimageVec s), h1,
    fourierVToH_phiPreimageVec hs0 hs1, weylActionH_phiVec hs0 hs1,
    ← fourierVToH_phiPreimageVec hs0 hs1, diagRep_comp_fourierVToH hs0 hs1 γ⁻¹ (phiPreimageVec s)]
  congr 1
  have hmul := DFunLike.congr_fun (piCompRep_weylElement_mul_diag s γ) (phiPreimageVec s)
  calc
    piCompRep s (↑γ⁻¹) (phiPreimageVec s)
      = piCompRep s (↑γ⁻¹) (piCompRep s weylElement (phiPreimageVec s)) := by
          rw [piCompRep_weylElement_phiPreimageVec s]
    _ = piCompRep s (weylElement * ↑γ) (phiPreimageVec s) := hmul.symm
    _ = piCompRep s weylElement (piCompRep s ↑γ (phiPreimageVec s)) := by
          rw [map_mul]; rfl

private lemma weylActionH_fourier_diag_psi {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (γ : diagonalSubgroup) :
    weylActionH hs0 hs1
        (fourierVToH hs0 hs1 (piCompRep s γ (psiRepairedPreimageVec (by linarith : s < 2)))) =
      fourierVToH hs0 hs1
        (piCompRep s weylElement
          (piCompRep s γ (psiRepairedPreimageVec (by linarith : s < 2)))) := by
  let ψ₀ := psiRepairedPreimageVec (by linarith : s < 2)
  have h1 := DFunLike.congr_fun
    (weylActionH_comp_diagRep hs0 hs1 γ) (fourierVToH hs0 hs1 ψ₀)
  change weylActionH hs0 hs1 (diagRep (s : ℂ) γ (fourierVToH hs0 hs1 ψ₀)) =
    diagRep (s : ℂ) γ⁻¹ (weylActionH hs0 hs1 (fourierVToH hs0 hs1 ψ₀)) at h1
  rw [← diagRep_comp_fourierVToH hs0 hs1 γ ψ₀, h1,
    fourierVToH_psiRepairedPreimageVec hs0 hs1, weylActionH_psiRepairedVec hs0 hs1,
    map_neg, ← fourierVToH_psiRepairedPreimageVec hs0 hs1,
    diagRep_comp_fourierVToH hs0 hs1 γ⁻¹ ψ₀, ← map_neg, ← map_neg]
  congr 1
  have hmul := DFunLike.congr_fun (piCompRep_weylElement_mul_diag s γ) ψ₀
  calc
    piCompRep s (↑γ⁻¹) (-ψ₀)
      = piCompRep s (↑γ⁻¹) (piCompRep s weylElement ψ₀) := by
          rw [piCompRep_weylElement_psiRepairedPreimageVec (by linarith : s < 2)]
    _ = piCompRep s (weylElement * ↑γ) ψ₀ := hmul.symm
    _ = piCompRep s weylElement (piCompRep s ↑γ ψ₀) := by
          rw [map_mul]; rfl

private lemma integrable_weighted_exp_neg_mul_sq {s c : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hc : 0 < c) (g : weightedL2V s) :
    Integrable (fun x : ℝ ↦ conj (g x) * ((1 + x ^ 2) ^ s : ℝ) * Real.exp (-c * x ^ 2)) volume := by
  have hmeas_g : AEStronglyMeasurable (g : ℝ → ℂ) volume :=
    (Lp.aestronglyMeasurable g).mono_ac (volume_absolutelyContinuous_measureV s)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ conj (g x) * ((1 + x ^ 2) ^ s : ℝ) * Real.exp (-c * x ^ 2)) volume :=
    ((continuous_star.comp_aestronglyMeasurable hmeas_g).mul
      (Measurable.aestronglyMeasurable (by fun_prop))).mul
      (Measurable.aestronglyMeasurable (by fun_prop))
  have hg_sq : Integrable (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖ ^ 2 * (1 + x ^ 2) ^ s) volume := by
    have hsq_V0 : Integrable (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖ ^ 2) (measureV s) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    have hsq_V : Integrable (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖ ^ 2)
        (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ s)) := by
      convert hsq_V0 using 1
      exact (measureV_def s).symm
    rw [integrable_withDensity_iff_integrable_smul₀'
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq_V
    exact hsq_V.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm])
  have hexp_dom : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ s * Real.exp (-2 * c * x ^ 2)) volume := by
    have h1 : Integrable (fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-(2 * c) * x ^ 2)) volume := by
      have ha : Integrable (fun x : ℝ ↦ Real.exp (-(2 * c) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      have hb : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(2 * c) * x ^ 2)) volume := by
        have hdom := (integrable_exp_neg_mul_sq (by positivity : 0 < c)).const_mul (1 / c)
        refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
        have hlin : c * x ^ 2 + 1 ≤ Real.exp (c * x ^ 2) := Real.add_one_le_exp (c * x ^ 2)
        have hx2 : x ^ 2 ≤ (1 / c) * Real.exp (c * x ^ 2) := by
          have := mul_le_mul_of_nonneg_left (by linarith : c * x ^ 2 ≤ Real.exp (c * x ^ 2))
            (by positivity : 0 ≤ 1 / c)
          simpa [one_div, inv_mul_cancel_left₀ hc.ne'] using this
        calc
          x ^ 2 * Real.exp (-(2 * c) * x ^ 2)
            ≤ ((1 / c) * Real.exp (c * x ^ 2)) * Real.exp (-(2 * c) * x ^ 2) :=
              mul_le_mul_of_nonneg_right hx2 (Real.exp_nonneg _)
          _ = (1 / c) * (Real.exp (c * x ^ 2) * Real.exp (-(2 * c) * x ^ 2)) := by ring
          _ = (1 / c) * Real.exp (-c * x ^ 2) := by rw [← Real.exp_add]; congr 2; ring
      exact (ha.add hb).congr (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)
    refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)),
      show -2 * c * x ^ 2 = -(2 * c) * x ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact Real.rpow_le_self_of_one_le (by linarith [sq_nonneg x]) hs1.le
  refine ((hg_sq.add hexp_dom).const_mul (2⁻¹ : ℝ)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply]
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hw_split : (1 + x ^ 2) ^ s = (1 + x ^ 2) ^ (s / 2) * (1 + x ^ 2) ^ (s / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hexp_split : Real.exp (-2 * c * x ^ 2) = Real.exp (-c * x ^ 2) * Real.exp (-c * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq_nn : 0 ≤ (‖(g : ℝ → ℂ) x‖ * (1 + x ^ 2) ^ (s / 2) -
      (1 + x ^ 2) ^ (s / 2) * Real.exp (-c * x ^ 2)) ^ 2 := sq_nonneg _
  have hrhs : 2⁻¹ * (‖(g : ℝ → ℂ) x‖ ^ 2 * (1 + x ^ 2) ^ s +
      (1 + x ^ 2) ^ s * Real.exp (-2 * c * x ^ 2)) =
      2⁻¹ * ((‖(g : ℝ → ℂ) x‖ * (1 + x ^ 2) ^ (s / 2)) ^ 2 +
        ((1 + x ^ 2) ^ (s / 2) * Real.exp (-c * x ^ 2)) ^ 2) := by
    rw [hw_split, hexp_split]; ring
  rw [hrhs]
  have ham : ‖(g : ℝ → ℂ) x‖ * (1 + x ^ 2) ^ s * Real.exp (-c * x ^ 2) =
      (‖(g : ℝ → ℂ) x‖ * (1 + x ^ 2) ^ (s / 2)) *
        ((1 + x ^ 2) ^ (s / 2) * Real.exp (-c * x ^ 2)) := by
    rw [hw_split]; ring
  rw [ham]
  nlinarith

private lemma integrable_weighted_rpow_mul_norm {s α : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hα : (s + 1) / 2 ≤ α) {a : ℝ} (ha : 0 < a) (g : weightedL2V s) :
    Integrable (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-α) : ℝ) *
      ‖conj (g x) * ((1 + x ^ 2) ^ s : ℝ)‖) volume := by
  have hcs1 : MemLp (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖ * (1 + x ^ 2) ^ (s / 2)) 2 volume := by
    have hmeas_c : AEStronglyMeasurable
        (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖ * (1 + x ^ 2) ^ (s / 2)) volume :=
      ((Lp.aestronglyMeasurable g).mono_ac
        (volume_absolutelyContinuous_measureV s)).norm.mul
        (Measurable.aestronglyMeasurable (by fun_prop))
    rw [memLp_two_iff_integrable_sq_norm hmeas_c]
    have hsq_V0 : Integrable (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖ ^ 2) (measureV s) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    have hsq_V : Integrable (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖ ^ 2)
        (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2) ^ s)) := by
      convert hsq_V0 using 1
      exact (measureV_def s).symm
    rw [integrable_withDensity_iff_integrable_smul₀'
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq_V
    exact hsq_V.congr (ae_of_all _ fun x ↦ by
      dsimp only
      have hsq_r : ((1 + x ^ 2) ^ (s / 2)) ^ 2 = (1 + x ^ 2) ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm, Real.norm_of_nonneg
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)), mul_pow, hsq_r])
  have hcs2 : MemLp (fun x : ℝ ↦
      (1 + (x / a) ^ 2) ^ (-α) * (1 + x ^ 2) ^ (s / 2)) 2 volume := by
    have hm_a : Measurable (fun x : ℝ ↦ 1 + (x / a) ^ 2) :=
      measurable_const.add ((measurable_id.div_const a).pow_const 2)
    have hm_b : Measurable (fun x : ℝ ↦ 1 + x ^ 2) :=
      measurable_const.add (measurable_id.pow_const 2)
    have hmeas_c : Measurable (fun x : ℝ ↦
        (1 + (x / a) ^ 2) ^ (-α) * (1 + x ^ 2) ^ (s / 2)) :=
      (hm_a.pow_const _).mul (hm_b.pow_const _)
    rw [memLp_two_iff_integrable_sq_norm hmeas_c.aestronglyMeasurable]
    have hdom_a : Integrable (fun x : ℝ ↦
        (max 1 (a ^ 2)) * (1 + (a⁻¹ * x) ^ 2) ^ (-1 : ℝ)) volume :=
      ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul
        (max 1 (a ^ 2))).congr (ae_of_all _ fun x ↦ by dsimp only; rw [Real.rpow_neg_one])
    refine hdom_a.mono' (hmeas_c.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _)),
      mul_pow,
      ← Real.rpow_natCast ((1 + (x / a) ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((1 + x ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity),
      show x / a = a⁻¹ * x by ring]
    have hexp2 : s / 2 * (2 : ℕ) = s := by push_cast; ring
    have hexp1 : -α * (2 : ℕ) ≤ -(s + 1) := by push_cast; linarith
    rw [hexp2]
    have hrpow_α : (1 + (a⁻¹ * x) ^ 2) ^ (-α * (2 : ℕ)) ≤ (1 + (a⁻¹ * x) ^ 2) ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (a⁻¹ * x)]) hexp1
    have hle_quad : 1 + x ^ 2 ≤ max 1 (a ^ 2) * (1 + (a⁻¹ * x) ^ 2) := by
      have h1 : 1 ≤ max 1 (a ^ 2) := le_max_left 1 (a ^ 2)
      have ha2 : a ^ 2 ≤ max 1 (a ^ 2) := le_max_right 1 (a ^ 2)
      have hxa : a ^ 2 * (a⁻¹ * x) ^ 2 = x ^ 2 := by field_simp [ha.ne']
      nlinarith [sq_nonneg (a⁻¹ * x)]
    have hrpow_le : (1 + x ^ 2) ^ s ≤ (max 1 (a ^ 2) * (1 + (a⁻¹ * x) ^ 2)) ^ s :=
      Real.rpow_le_rpow (by positivity) hle_quad hs0.le
    have hmax_le : (max 1 (a ^ 2)) ^ s ≤ max 1 (a ^ 2) :=
      Real.rpow_le_self_of_one_le (le_max_left 1 (a ^ 2)) hs1.le
    calc
      (1 + (a⁻¹ * x) ^ 2) ^ (-α * (2 : ℕ)) * (1 + x ^ 2) ^ s
        ≤ (1 + (a⁻¹ * x) ^ 2) ^ (-(s + 1)) * (1 + x ^ 2) ^ s :=
          mul_le_mul_of_nonneg_right hrpow_α (Real.rpow_nonneg (by positivity) _)
      _ ≤ (1 + (a⁻¹ * x) ^ 2) ^ (-(s + 1)) *
            ((max 1 (a ^ 2)) ^ s * (1 + (a⁻¹ * x) ^ 2) ^ s) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          exact mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (by positivity) _)
      _ ≤ (1 + (a⁻¹ * x) ^ 2) ^ (-(s + 1)) *
            (max 1 (a ^ 2) * (1 + (a⁻¹ * x) ^ 2) ^ s) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmax_le (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg (by positivity) _)
      _ = max 1 (a ^ 2) * ((1 + (a⁻¹ * x) ^ 2) ^ (-(s + 1)) * (1 + (a⁻¹ * x) ^ 2) ^ s) := by ring
      _ = max 1 (a ^ 2) * (1 + (a⁻¹ * x) ^ 2) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring
  exact (hcs1.integrable_mul hcs2).congr (ae_of_all _ fun x ↦ by
    simp only [Pi.mul_apply, norm_mul, Complex.norm_conj, Complex.norm_real]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hw_s : (1 + x ^ 2) ^ s = (1 + x ^ 2) ^ (s / 2) * (1 + x ^ 2) ^ (s / 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [hw_s]; ring)

private lemma eq_zero_of_forall_pos_integral_one_add_div_sq_rpow_mul_eq_zero
    {α : ℝ} (hα : 0 < α) (w : ℝ → ℂ) (hw_even : ∀ᵐ x : ℝ, w (-x) = w x)
    (hw_gauss_int : ∀ t > 0, Integrable (fun x : ℝ ↦ w x * Real.exp (-x ^ 2 / (4 * t))) volume)
    (hw_bound : ∀ a > 0, Integrable (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-α) : ℝ) * ‖w x‖) volume)
    (horth : ∀ a > 0, ∫ x : ℝ, ((1 + (x / a) ^ 2) ^ (-α) : ℝ) * w x = 0) :
    w =ᵐ[volume] 0 := by
  let ν₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hΓ_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hFubini : ∀ l > 0,
      IntegrableOn (fun u : ℝ ↦
        ((u ^ (α - 1) : ℝ) : ℂ) * (∫ x : ℝ, w x * Real.exp (-u * x ^ 2)) *
          (Real.exp (-l * u) : ℂ)) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ),
        (((u ^ (α - 1) : ℝ) : ℂ) * (∫ x : ℝ, w x * Real.exp (-u * x ^ 2))) *
          (Real.exp (-l * u) : ℂ) = 0 := by
    intro l hl
    let a : ℝ := Real.sqrt l
    have ha : 0 < a := Real.sqrt_pos.mpr hl
    have ha_sq : a ^ 2 = l := Real.sq_sqrt hl.le
    let Φ : ℝ → ℝ → ℂ := fun u x ↦
      ((u ^ (α - 1) * Real.exp (-l * u) * Real.exp (-u * x ^ 2) : ℝ) : ℂ) * w x
    have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (ν₀.prod volume) := by
      have hprod_eq : ν₀.prod volume =
          ((volume : Measure ℝ).prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
        rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
        simp only [Measure.restrict_univ]
      rw [hprod_eq]
      have hm1 : Measurable (fun p : ℝ × ℝ ↦
          ((p.1 ^ (α - 1) * Real.exp (-l * p.1) * Real.exp (-p.1 * p.2 ^ 2) : ℝ) : ℂ)) := by
        fun_prop
      have hw_meas : AEStronglyMeasurable w volume := by
        have h1 := (hw_gauss_int (1 / 4) (by norm_num)).aestronglyMeasurable
        have h2 : Measurable (fun x : ℝ ↦ (Real.exp (x ^ 2) : ℂ)) := by fun_prop
        refine (h1.mul h2.aestronglyMeasurable).congr (ae_of_all _ fun x ↦ ?_)
        simp only [Pi.mul_apply]
        have hexp : -x ^ 2 / (4 * (1 / 4 : ℝ)) = -x ^ 2 := by ring
        rw [hexp, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, Complex.ofReal_one, mul_one]
      exact (hm1.aestronglyMeasurable.mul
        (hw_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).restrict
    have hΦ_int : Integrable (Function.uncurry Φ) (ν₀.prod volume) := by
      rw [integrable_prod_iff' hΦ_meas]
      constructor
      · refine ae_of_all _ fun x ↦ ?_
        have hdom := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := α) hα
          (by positivity : 0 < l + x ^ 2)).const_mul ‖w x‖
        have hm_x : AEStronglyMeasurable (fun u : ℝ ↦ Φ u x) ν₀ := by
          have hm1 : Measurable (fun u : ℝ ↦
              ((u ^ (α - 1) * Real.exp (-l * u) * Real.exp (-u * x ^ 2) : ℝ) : ℂ)) := by fun_prop
          exact hm1.aestronglyMeasurable.mul_const _
        refine hdom.mono' hm_x ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        dsimp only [Φ, Function.uncurry_apply_pair]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)) (Real.exp_nonneg _)),
          mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hexp : -l * u + -u * x ^ 2 = -((l + x ^ 2) * u) := by ring
        rw [mul_assoc, ← Real.exp_add, hexp]
      · have hdom_x : Integrable (fun x : ℝ ↦
            (Real.Gamma α * l ^ (-α)) * (((1 + (x / a) ^ 2) ^ (-α) : ℝ) * ‖w x‖)) volume :=
          (hw_bound a ha).const_mul _
        refine hdom_x.congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [Function.uncurry_apply_pair]
        have hr_pos : 0 < l + x ^ 2 := by positivity
        have heq_u : (fun u : ℝ ↦ ‖Φ u x‖) =ᵐ[ν₀]
            fun u : ℝ ↦ (u ^ (α - 1) * Real.exp (-((l + x ^ 2) * u))) * ‖w x‖ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
          dsimp only [Φ]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)) (Real.exp_nonneg _))]
          have hexp : -l * u + -u * x ^ 2 = -((l + x ^ 2) * u) := by ring
          rw [mul_assoc (u ^ (α - 1)), ← Real.exp_add, hexp]
        rw [integral_congr_ae heq_u, integral_mul_const,
          show (∫ u, u ^ (α - 1) * Real.exp (-((l + x ^ 2) * u)) ∂ν₀) =
            ∫ u in Ioi 0, u ^ (α - 1) * Real.exp (-((l + x ^ 2) * u)) from rfl,
          Real.integral_rpow_mul_exp_neg_mul_Ioi hα hr_pos, one_div,
          Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
        have hquad : l + x ^ 2 = l * (1 + (x / a) ^ 2) := by
          rw [div_pow, ha_sq]; field_simp [hl.ne']
        rw [hquad, Real.mul_rpow hl.le (by positivity)]
        ring
    have hinner_u : ∀ u > 0,
        ∫ x : ℝ, Φ u x =
          ((u ^ (α - 1) : ℝ) : ℂ) * (∫ x : ℝ, w x * Real.exp (-u * x ^ 2)) *
            (Real.exp (-l * u) : ℂ) := by
      intro u _
      have hpull : (fun x : ℝ ↦ Φ u x) = fun x : ℝ ↦
          (((u ^ (α - 1) : ℝ) : ℂ) * (Real.exp (-l * u) : ℂ)) * (w x * Real.exp (-u * x ^ 2)) := by
        ext x; dsimp only [Φ]; rw [Complex.ofReal_mul, Complex.ofReal_mul]; ring
      rw [hpull, integral_const_mul]; ring
    have hcongr_u : (fun u : ℝ ↦ ∫ x : ℝ, Φ u x) =ᵐ[ν₀] fun u : ℝ ↦
        ((u ^ (α - 1) : ℝ) : ℂ) * (∫ x : ℝ, w x * Real.exp (-u * x ^ 2)) *
          (Real.exp (-l * u) : ℂ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hinner_u u hu
    have hinner_x : ∀ x : ℝ,
        ∫ u, Φ u x ∂ν₀ =
          ((Real.Gamma α * l ^ (-α) : ℝ) : ℂ) * (((1 + (x / a) ^ 2) ^ (-α) : ℝ) * w x) := by
      intro x
      have hr_pos : 0 < l + x ^ 2 := by positivity
      have hpull : (fun u : ℝ ↦ Φ u x) = fun u : ℝ ↦
          ((u ^ (α - 1) * Real.exp (-((l + x ^ 2) * u)) : ℝ) : ℂ) * w x := by
        ext u; dsimp only [Φ]
        have hexp : -l * u + -u * x ^ 2 = -((l + x ^ 2) * u) := by ring
        rw [mul_assoc, ← Real.exp_add, hexp]
      rw [hpull, integral_mul_const, integral_complex_ofReal,
        show (∫ u, u ^ (α - 1) * Real.exp (-((l + x ^ 2) * u)) ∂ν₀) =
          ∫ u in Ioi 0, u ^ (α - 1) * Real.exp (-((l + x ^ 2) * u)) from rfl,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hα hr_pos, one_div,
        Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
      have hquad : l + x ^ 2 = l * (1 + (x / a) ^ 2) := by
        rw [div_pow, ha_sq]; field_simp [hl.ne']
      rw [hquad, Real.mul_rpow hl.le (by positivity), Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_mul]
      ring
    refine ⟨hΦ_int.integral_prod_left.congr hcongr_u, ?_⟩
    change ∫ u, ((u ^ (α - 1) : ℝ) : ℂ) * (∫ x : ℝ, w x * Real.exp (-u * x ^ 2)) *
      (Real.exp (-l * u) : ℂ) ∂ν₀ = 0
    rw [← integral_congr_ae hcongr_u, integral_integral_swap hΦ_int]
    simp_rw [hinner_x]
    rw [integral_const_mul, horth a ha, mul_zero]
  have hlap_zero : (fun u : ℝ ↦
      ((u ^ (α - 1) : ℝ) : ℂ) * ∫ x : ℝ, w x * Real.exp (-u * x ^ 2)) =ᵐ[ν₀] 0 :=
    ae_eq_zero_of_laplace_eq_zero_Ioi (fun l hl ↦ (hFubini l hl).1) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
      exact (hFubini l hl).2
  have hu_zero : ∀ᵐ u ∂ν₀, ∫ x : ℝ, w x * Real.exp (-u * x ^ 2) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hlap_zero] with u (hu : 0 < u) hu0
    have hupow_ne : ((u ^ (α - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu _).ne'
    exact (mul_eq_zero.mp hu0).resolve_left hupow_ne
  let S : Set ℝ := toMeasurable volume {u : ℝ | 0 < u ∧ ∫ x : ℝ, w x * Real.exp (-u * x ^ 2) ≠ 0}
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS_zero : volume S = 0 := by
    rw [measure_toMeasurable]
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hu_zero
    simpa [not_imp] using hu_zero
  have ht_zero : ∀ᵐ t ∂ν₀, ∫ x : ℝ, w x * Real.exp (-x ^ 2 / (4 * t)) = 0 := by
    let indS : ℝ → ℝ := S.indicator fun _ ↦ 1
    have hind_ae : indS =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun u hu ↦ ?_) hS_zero
      by_contra hnot; simp [indS, hnot] at hu
    have hind_int : IntegrableOn indS (Ioi 0) volume :=
      (integrableOn_zero (μ := volume) (s := Ioi 0)).congr_fun_ae (ae_restrict_of_ae hind_ae.symm)
    have hind_sub := (integrableOn_Ioi_comp_rpow_iff indS (p := -1) (by norm_num)).mpr hind_int
    have hind_val : ∫ u in Ioi (0 : ℝ), (|-1| * u ^ (-1 - 1 : ℝ)) • indS (u ^ (-1 : ℝ)) = 0 := by
      rw [integral_comp_rpow_Ioi indS (p := -1) (by norm_num)]
      exact integral_eq_zero_of_ae (ae_restrict_of_ae hind_ae)
    have hnn : 0 ≤ᵐ[ν₀] fun u : ℝ ↦ (|-1| * u ^ (-1 - 1 : ℝ)) • indS (u ^ (-1 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      simp only [abs_neg, abs_one, one_mul, smul_eq_mul]
      exact mul_nonneg (Real.rpow_nonneg hu.le _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hae_inv := (integral_eq_zero_iff_of_nonneg_ae hnn hind_sub).mp hind_val
    have hqm := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (by norm_num : (4 : ℝ) ≠ 0)
    have hae_4 : ∀ᵐ t ∂ν₀, (4 * t)⁻¹ ∉ S := by
      have hae_u : ∀ᵐ u : ℝ, 0 < u → u⁻¹ ∉ S := by
        filter_upwards [ae_imp_of_ae_restrict hae_inv] with u hu hup huS
        simp only [abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one, indS,
          Set.indicator_of_mem huS, mul_one] at hu
        exact (Real.rpow_pos_of_pos hup (-1 - 1)).ne' (hu hup)
      have hae_u' : (fun u : ℝ ↦ (0 < u → u⁻¹ ∉ S)) =ᵐ[volume] fun _ ↦ True :=
        hae_u.mono fun _ hu ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ hu⟩
      have hae_4u := hqm.ae_eq_comp hae_u'
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae_4u] with t h4t (ht : 0 < t)
      simp only [Function.comp_apply, smul_eq_mul, eq_iff_iff, iff_true] at h4t
      exact h4t (by positivity)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_4] with t (ht : 0 < t) htS
    have hnot : ¬(0 < (4 * t)⁻¹ ∧ ∫ x : ℝ, w x * Real.exp (-(4 * t)⁻¹ * x ^ 2) ≠ 0) :=
      fun h ↦ htS (subset_toMeasurable _ _ h)
    push Not at hnot
    have heq_exp : (fun x : ℝ ↦ w x * Real.exp (-x ^ 2 / (4 * t))) =
        fun x : ℝ ↦ w x * Real.exp (-(4 * t)⁻¹ * x ^ 2) := by
      ext x; congr 3; ring
    rw [heq_exp]
    exact hnot (inv_pos.mpr (by positivity))
  exact ae_eq_zero_of_even_gaussian_integral_eq_zero hw_even hw_gauss_int ht_zero

private lemma dense_span_piCompRep_diag_phi_psi {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Dense (Submodule.span ℂ
      ((Set.range fun γ : diagonalSubgroup ↦ piCompRep s γ (phiPreimageVec s)) ∪
        (Set.range fun γ : diagonalSubgroup ↦
          piCompRep s γ (psiRepairedPreimageVec (by linarith : s < 2)))) :
      Set (weightedL2V s)) := by
  let S : Set (weightedL2V s) :=
    (Set.range fun γ : diagonalSubgroup ↦ piCompRep s γ (phiPreimageVec s)) ∪
      (Set.range fun γ : diagonalSubgroup ↦
        piCompRep s γ (psiRepairedPreimageVec (by linarith : s < 2)))
  let K : Submodule ℂ (weightedL2V s) := Submodule.span ℂ S
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  change (K.topologicalClosure : Set (weightedL2V s)) =
    ((⊤ : Submodule ℂ (weightedL2V s)) : Set (weightedL2V s))
  rw [SetLike.coe_set_eq, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro g hg
  rw [Submodule.mem_bot]
  let w : ℝ → ℂ := fun x ↦ conj (g x) * ((1 + x ^ 2) ^ s : ℝ)
  have hm_w : AEStronglyMeasurable w volume :=
    (continuous_star.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable g).mono_ac (volume_absolutelyContinuous_measureV s))).mul
      (Measurable.aestronglyMeasurable (by fun_prop))
  have hw_gauss_int :
      ∀ t > 0, Integrable (fun x : ℝ ↦ w x * Real.exp (-x ^ 2 / (4 * t))) volume := by
    intro t ht
    have h := integrable_weighted_exp_neg_mul_sq hs0 hs1 (by positivity : 0 < (4 * t)⁻¹) g
    exact h.congr (ae_of_all _ fun x ↦ by dsimp only [w]; congr 3; ring)
  have hqn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have hw_neg_gauss_int : ∀ t > 0,
      Integrable (fun x : ℝ ↦ w (-x) * Real.exp (-x ^ 2 / (4 * t))) volume := by
    intro t ht
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr (hw_gauss_int t ht)
    exact hcomp.congr (ae_of_all _ fun x ↦ by
      simp only [Function.comp_apply, neg_sq])
  have horth_phi : ∀ a > 0, ∫ x : ℝ, ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) : ℝ) * w x = 0 := by
    intro a ha
    let ua : ℝˣ := Units.mk0 a ha.ne'
    let γ : diagonalSubgroup := ⟨gammaMatrix ua 1, gammaMatrix_mem_diagonalSubgroup ua 1⟩
    have hmem : piCompRep s γ (phiPreimageVec s) ∈ K :=
      Submodule.subset_span (Or.inl ⟨γ, rfl⟩)
    have h0 := congrArg conj (K.inner_right_of_mem_orthogonal (𝕜 := ℂ) hmem hg)
    rw [map_zero, inner_weightedL2V_eq_integral, ← integral_conj] at h0
    have hqr := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha.ne')
    have ha_ne : ((a ^ (-(s + 1) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha _).ne'
    have hq : qMatrix ua 1 0 = gammaMatrix ua 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hcongr : (fun x : ℝ ↦
        conj (inner ℂ ((piCompRep s γ (phiPreimageVec s)) x) (g x) *
          ((1 + x ^ 2) ^ s : ℝ))) =ᵐ[volume]
        fun x : ℝ ↦ ((a ^ (-(s + 1) / 2) : ℝ) : ℂ) *
          (((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) : ℝ) * w x) := by
      filter_upwards [(ae_eq_measureV_iff s).mp
          (coeFn_piCompRep_qMatrix s ua 1 0 (phiPreimageVec s)),
        hqr.ae_eq_comp (coeFn_phiPreimageVec s)] with x hx1 hx2
      simp only [Function.comp_apply, smul_eq_mul] at hx2
      have harg : a⁻¹ * x = (ua : ℝ)⁻¹ * (0 + x * (1 : ℝˣ)) := by simp [ua]
      rw [harg] at hx2
      have hγ_eq : (γ : GL (Fin 2) ℝ) = qMatrix ua 1 0 := hq.symm
      rw [hγ_eq, hx1, hx2, phiPreimageFun_def, RCLike.inner_apply, map_mul, map_mul,
        starRingEnd_self_apply]
      have hexp_cast : (-((s : ℂ) + 1) / 2 : ℂ) = ((-(s + 1) / 2 : ℝ) : ℂ) := by push_cast; rfl
      have hexp1 : -(s + 1) / 2 = -((s + 1) / 2) := by ring
      rw [hexp_cast, ← Complex.ofReal_cpow (by positivity)]
      simp only [w, Complex.conj_ofReal, zero_add, ← div_eq_inv_mul, ua, Units.val_mk0,
        Units.val_one, abs_of_pos ha, abs_one, Real.one_rpow, Complex.ofReal_one, mul_one, hexp1]
      ring
    rw [integral_congr_ae hcongr, integral_const_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha_ne
  have horth_psi : ∀ a > 0,
      ∫ x : ℝ, ((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) * ((x : ℂ) * w x) = 0 := by
    intro a ha
    let ua : ℝˣ := Units.mk0 a ha.ne'
    let γ : diagonalSubgroup := ⟨gammaMatrix ua 1, gammaMatrix_mem_diagonalSubgroup ua 1⟩
    let ψ₀ := psiRepairedPreimageVec (by linarith : s < 2)
    have hmem : piCompRep s γ ψ₀ ∈ K := Submodule.subset_span (Or.inr ⟨γ, rfl⟩)
    have h0 := congrArg conj (K.inner_right_of_mem_orthogonal (𝕜 := ℂ) hmem hg)
    rw [map_zero, inner_weightedL2V_eq_integral, ← integral_conj] at h0
    have hqr := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha.ne')
    have ha_ne : ((a ^ (-(s + 1) / 2) * a⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.rpow_pos_of_pos ha _).ne' (inv_ne_zero ha.ne'))
    have hq : qMatrix ua 1 0 = gammaMatrix ua 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hcongr : (fun x : ℝ ↦
        conj (inner ℂ ((piCompRep s γ ψ₀) x) (g x) * ((1 + x ^ 2) ^ s : ℝ))) =ᵐ[volume]
        fun x : ℝ ↦ ((a ^ (-(s + 1) / 2) * a⁻¹ : ℝ) : ℂ) *
          (((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) * ((x : ℂ) * w x)) := by
      filter_upwards [(ae_eq_measureV_iff s).mp (coeFn_piCompRep_qMatrix s ua 1 0 ψ₀),
        hqr.ae_eq_comp (coeFn_psiRepairedPreimageVec (by linarith : s < 2))] with x hx1 hx2
      simp only [Function.comp_apply, smul_eq_mul] at hx2
      have harg : a⁻¹ * x = (ua : ℝ)⁻¹ * (0 + x * (1 : ℝˣ)) := by simp [ua]
      rw [harg] at hx2
      have hγ_eq : (γ : GL (Fin 2) ℝ) = qMatrix ua 1 0 := hq.symm
      rw [hγ_eq, hx1, hx2, psiRepairedPreimageFun_def, RCLike.inner_apply, map_mul, map_mul,
        starRingEnd_self_apply]
      have hexp_cast : (-((s : ℂ) + 3) / 2 : ℂ) = ((-(s + 3) / 2 : ℝ) : ℂ) := by push_cast; rfl
      have hexp3 : -(s + 3) / 2 = -((s + 3) / 2) := by ring
      rw [hexp_cast, ← Complex.ofReal_cpow (by positivity)]
      simp only [w, Complex.conj_ofReal, zero_add, ← div_eq_inv_mul, ua, Units.val_mk0,
        Units.val_one, abs_of_pos ha, abs_one, Real.one_rpow, Complex.ofReal_one, mul_one, hexp3]
      push_cast; ring
    rw [integral_congr_ae hcongr, integral_const_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha_ne
  let w_even : ℝ → ℂ := fun x ↦ w x + w (-x)
  have hw_even_zero : w_even =ᵐ[volume] 0 := by
    refine eq_zero_of_forall_pos_integral_one_add_div_sq_rpow_mul_eq_zero
      (by linarith : 0 < (s + 1) / 2) w_even
      (ae_of_all _ fun x ↦ by dsimp only [w_even]; rw [neg_neg, add_comm])
      (fun t ht ↦ ((hw_gauss_int t ht).add (hw_neg_gauss_int t ht)).congr
        (ae_of_all _ fun x ↦ by dsimp only [w_even, Pi.add_apply]; ring))
      (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    · have h1 := integrable_weighted_rpow_mul_norm hs0 hs1 le_rfl ha g
      have h2 : Integrable (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) : ℝ) *
          ‖w (-x)‖) volume := by
        have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
        exact hcomp.congr (ae_of_all _ fun x ↦ by
          dsimp only [w, Function.comp_apply]; simp only [neg_div, neg_sq])
      refine (h1.add h2).mono'
        ((Measurable.aestronglyMeasurable (by fun_prop)).mul
          (hm_w.add (hm_w.comp_quasiMeasurePreserving hqn)).norm)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [w_even, Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)),
        ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (by positivity) _)
    · have h1 : Integrable (fun x : ℝ ↦
          ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) : ℝ) * w x) volume := by
        refine (integrable_weighted_rpow_mul_norm hs0 hs1 le_rfl ha g).mono'
          ((Measurable.aestronglyMeasurable (by fun_prop)).mul hm_w) (ae_of_all _ fun x ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have h2 : Integrable (fun x : ℝ ↦
          ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) : ℝ) * w (-x)) volume := by
        have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
        exact hcomp.congr (ae_of_all _ fun x ↦ by
          simp only [Function.comp_apply, neg_div, neg_sq])
      have h2_val : ∫ x : ℝ, ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) : ℝ) * w (-x) = 0 := by
        have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) : ℝ) * w x)
        simpa [neg_div, neg_sq] using hcomp.trans (horth_phi a ha)
      have hsum : (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) : ℝ) * w_even x) =
          fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) : ℝ) * w x +
            ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) : ℝ) * w (-x) := by
        ext x; dsimp only [w_even]; ring
      rw [hsum, integral_add h1 h2, horth_phi a ha, h2_val, add_zero]
  let w_odd : ℝ → ℂ := fun x ↦ (x : ℂ) * (w x - w (-x))
  have hw_odd_zero : w_odd =ᵐ[volume] 0 := by
    refine eq_zero_of_forall_pos_integral_one_add_div_sq_rpow_mul_eq_zero
      (by linarith : 0 < (s + 3) / 2) w_odd
      (ae_of_all _ fun x ↦ by
        dsimp only [w_odd]; rw [neg_neg, Complex.ofReal_neg]; ring)
      (fun t ht ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    · have h1 := (hw_gauss_int (2 * t) (by positivity)).sub
        (hw_neg_gauss_int (2 * t) (by positivity))
      have hm_odd : AEStronglyMeasurable
          (fun x : ℝ ↦ w_odd x * Real.exp (-x ^ 2 / (4 * t))) volume :=
        ((Measurable.aestronglyMeasurable (by fun_prop)).mul
          (hm_w.sub (hm_w.comp_quasiMeasurePreserving hqn))).mul
          (Measurable.aestronglyMeasurable (by fun_prop))
      refine (h1.norm.const_mul (2 * Real.sqrt t)).mono' hm_odd (ae_of_all _ fun x ↦ ?_)
      dsimp only [w_odd, Pi.sub_apply]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
      have hexp_split : Real.exp (-x ^ 2 / (4 * t)) =
          Real.exp (-x ^ 2 / (8 * t)) * Real.exp (-x ^ 2 / (8 * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have habs_le : |x| ≤ (2 * Real.sqrt t) * Real.exp (x ^ 2 / (8 * t)) := by
        have hnn : 0 ≤ (|x| / (2 * Real.sqrt t) - 1) ^ 2 := sq_nonneg _
        have hexp2 : (|x| / (2 * Real.sqrt t) - 1) ^ 2 =
            x ^ 2 / (4 * t) - 2 * (|x| / (2 * Real.sqrt t)) + 1 := by
          rw [sub_sq, div_pow, sq_abs, mul_pow, Real.sq_sqrt ht.le]; ring
        rw [hexp2] at hnn
        have h8 : x ^ 2 / (4 * t) = 2 * (x ^ 2 / (8 * t)) := by ring
        have hsq_ge : |x| / (2 * Real.sqrt t) ≤ x ^ 2 / (8 * t) + 1 / 2 := by linarith
        have hlin2 : |x| / (2 * Real.sqrt t) ≤ Real.exp (x ^ 2 / (8 * t)) := by
          calc
            |x| / (2 * Real.sqrt t) ≤ x ^ 2 / (8 * t) + 1 := by linarith
            _ ≤ Real.exp (x ^ 2 / (8 * t)) := Real.add_one_le_exp _
        have h2t : 0 < 2 * Real.sqrt t := by positivity
        exact ((div_le_iff₀ h2t).mp hlin2).trans_eq (mul_comm _ _)
      rw [hexp_split]
      calc
        |x| * ‖w x - w (-x)‖ * (Real.exp (-x ^ 2 / (8 * t)) * Real.exp (-x ^ 2 / (8 * t)))
          ≤ ((2 * Real.sqrt t) * Real.exp (x ^ 2 / (8 * t))) * ‖w x - w (-x)‖ *
              (Real.exp (-x ^ 2 / (8 * t)) * Real.exp (-x ^ 2 / (8 * t))) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right habs_le (norm_nonneg _)) (by positivity)
        _ = (2 * Real.sqrt t) * (‖w x - w (-x)‖ *
              (Real.exp (x ^ 2 / (8 * t)) * Real.exp (-x ^ 2 / (8 * t))) *
              Real.exp (-x ^ 2 / (8 * t))) := by ring
        _ = (2 * Real.sqrt t) * ‖(w x - w (-x)) * Real.exp (-x ^ 2 / (4 * (2 * t)))‖ := by
            rw [← Real.exp_add, show x ^ 2 / (8 * t) + (-x ^ 2) / (8 * t) = 0 by ring,
              Real.exp_zero, mul_one, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
            congr 3; ring
        _ = (2 * Real.sqrt t) * ‖w x * Real.exp (-x ^ 2 / (4 * (2 * t))) -
              w (-x) * Real.exp (-x ^ 2 / (4 * (2 * t)))‖ := by
            rw [sub_mul]
    · have hbase := integrable_weighted_rpow_mul_norm hs0 hs1 le_rfl ha g
      have h1 : Integrable (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) *
          (|x| * ‖w x‖)) volume := by
        refine (hbase.const_mul a).mono'
          ((Measurable.aestronglyMeasurable (by fun_prop)).mul
            (continuous_abs.aestronglyMeasurable.mul hm_w.norm))
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
        have hpow : (1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) =
            (1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) * (1 + (x / a) ^ 2) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have hxa_le : |x| / a ≤ 1 + (x / a) ^ 2 := by
          have h0 : 0 ≤ (|x| / a - 1) ^ 2 := sq_nonneg _
          have hsq : (|x| / a) ^ 2 = (x / a) ^ 2 := by rw [div_pow, div_pow, sq_abs]
          nlinarith
        have hmul_a : (1 + (x / a) ^ 2) ^ (-1 : ℝ) * |x| ≤ a := by
          rw [Real.rpow_neg_one, inv_mul_le_iff₀ (by positivity)]
          exact (div_le_iff₀ ha).mp hxa_le
        rw [hpow]
        calc
          (1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) * (1 + (x / a) ^ 2) ^ (-1 : ℝ) * (|x| * ‖w x‖)
            = (1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) * ((1 + (x / a) ^ 2) ^ (-1 : ℝ) * |x|) *
                ‖w x‖ := by ring
          _ ≤ ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) * a) * ‖w x‖ := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmul_a (Real.rpow_nonneg (by positivity) _))
                (norm_nonneg _)
          _ = a * ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) * ‖w x‖) := by ring
      have h2 : Integrable (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) *
          (|x| * ‖w (-x)‖)) volume := by
        have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
        exact hcomp.congr (ae_of_all _ fun x ↦ by
          simp only [Function.comp_apply, neg_div, neg_sq, abs_neg])
      have hm_sub : AEStronglyMeasurable (fun x : ℝ ↦ w x - w (-x)) volume :=
        hm_w.sub (hm_w.comp_quasiMeasurePreserving hqn)
      refine (h1.add h2).mono'
        ((Measurable.aestronglyMeasurable (by fun_prop)).mul
          ((Measurable.aestronglyMeasurable (by fun_prop)).mul hm_sub).norm)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [w_odd, Pi.add_apply]
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.norm_eq_abs, ← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _))
        (Real.rpow_nonneg (by positivity) _)
    · have hbase := integrable_weighted_rpow_mul_norm hs0 hs1 le_rfl ha g
      have h1 : Integrable (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) *
          ((x : ℂ) * w x)) volume := by
        refine (hbase.const_mul a).mono'
          ((Measurable.aestronglyMeasurable (by fun_prop)).mul
            ((Measurable.aestronglyMeasurable (by fun_prop)).mul hm_w))
          (ae_of_all _ fun x ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          Complex.norm_real, Real.norm_eq_abs]
        have hpow : (1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) =
            (1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) * (1 + (x / a) ^ 2) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have hxa_le : |x| / a ≤ 1 + (x / a) ^ 2 := by
          have h0 : 0 ≤ (|x| / a - 1) ^ 2 := sq_nonneg _
          have hsq : (|x| / a) ^ 2 = (x / a) ^ 2 := by rw [div_pow, div_pow, sq_abs]
          nlinarith
        have hmul_a : (1 + (x / a) ^ 2) ^ (-1 : ℝ) * |x| ≤ a := by
          rw [Real.rpow_neg_one, inv_mul_le_iff₀ (by positivity)]
          exact (div_le_iff₀ ha).mp hxa_le
        rw [hpow]
        calc
          (1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) * (1 + (x / a) ^ 2) ^ (-1 : ℝ) * (|x| * ‖w x‖)
            = (1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) * ((1 + (x / a) ^ 2) ^ (-1 : ℝ) * |x|) *
                ‖w x‖ := by ring
          _ ≤ ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) * a) * ‖w x‖ := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmul_a (Real.rpow_nonneg (by positivity) _))
                (norm_nonneg _)
          _ = a * ((1 + (x / a) ^ 2) ^ (-((s + 1) / 2)) * ‖w x‖) := by ring
      have h2 : Integrable (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) *
          ((x : ℂ) * w (-x))) volume := by
        have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
        refine hcomp.neg.congr (ae_of_all _ fun x ↦ ?_)
        simp only [Function.comp_apply, Pi.neg_apply, neg_div, neg_sq, Complex.ofReal_neg]; ring
      have h2_val : ∫ x : ℝ, ((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) *
          ((x : ℂ) * w (-x)) = 0 := by
        have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) * ((x : ℂ) * w x))
        have hneg_eq : (fun x : ℝ ↦ ((1 + (-x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) *
            (((-x : ℝ) : ℂ) * w (-x))) =
            fun x : ℝ ↦ -(((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) *
              ((x : ℂ) * w (-x))) := by
          ext x; simp only [neg_div, neg_sq, Complex.ofReal_neg]; ring
        rw [hneg_eq, integral_neg] at hcomp
        exact neg_eq_zero.mp (hcomp.trans (horth_psi a ha))
      have hdiff : (fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) * w_odd x) =
          fun x : ℝ ↦ ((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) * ((x : ℂ) * w x) -
            ((1 + (x / a) ^ 2) ^ (-((s + 3) / 2)) : ℝ) * ((x : ℂ) * w (-x)) := by
        ext x; dsimp only [w_odd]; ring
      rw [hdiff, integral_sub h1 h2, horth_psi a ha, h2_val, sub_zero]
  apply Lp.ext
  rw [ae_eq_measureV_iff]
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hw_even_zero, hw_odd_zero, hne0,
    (ae_eq_measureV_iff s).mp (Lp.coeFn_zero ℂ 2 (measureV s))] with x hev hodd hx0 hxzero
  dsimp only [w_even, w_odd, Pi.zero_apply] at hev hodd
  have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hsub : w x - w (-x) = 0 := (mul_eq_zero.mp hodd).resolve_left hx_c
  have h2w : (2 : ℂ) * w x = 0 := by linear_combination hev + hsub
  have hw0 : conj (g x) * ((1 + x ^ 2) ^ s : ℝ) = 0 :=
    (mul_eq_zero.mp h2w).resolve_left two_ne_zero
  have hwt_ne : (((1 + x ^ 2) ^ s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) s).ne'
  have hconj0 : conj (g x) = 0 := (mul_eq_zero.mp hw0).resolve_right hwt_ne
  rw [hxzero]
  simpa using congrArg conj hconj0

/-- The Weyl operator $W = \rho_s(p)$ intertwines $\pi_s(p)$ via $\mathcal{F}_{V \to H}$ on
all of $V_s$:
$$W \circ \mathcal{F}_{V \to H} = \mathcal{F}_{V \to H} \circ \pi_s(p).$$ -/
theorem weylActionH_comp_fourierVToH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (f : weightedL2V s) :
    weylActionH hs0 hs1 (fourierVToH hs0 hs1 f) =
      fourierVToH hs0 hs1 (piCompRep s weylElement f) := by
  have hcl : IsClosed {g : weightedL2V s |
      weylActionH hs0 hs1 (fourierVToH hs0 hs1 g) =
        fourierVToH hs0 hs1 (piCompRep s weylElement g)} :=
    isClosed_eq
      ((weylActionH hs0 hs1).continuous.comp (fourierVToH hs0 hs1).continuous)
      ((fourierVToH hs0 hs1).continuous.comp (piCompRep s weylElement).continuous)
  refine (hcl.closure_subset_iff.mpr fun g hg ↦ ?_)
    (dense_span_piCompRep_diag_phi_psi hs0 hs1 f)
  change weylActionH hs0 hs1 (fourierVToH hs0 hs1 g) =
    fourierVToH hs0 hs1 (piCompRep s weylElement g)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro u (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact weylActionH_fourier_diag_phi hs0 hs1 γ
    · exact weylActionH_fourier_diag_psi hs0 hs1 γ
  · simp
  · intro u v _ _ hu hv
    rw [map_add, map_add, hu, hv, map_add, map_add]
  · intro c u _ hu
    rw [map_smul, map_smul, hu, map_smul, map_smul]

/-! ### 4. The Complementary Series Representation $\rho_s$ and Theorem 5.1 -/

/-- Left unipotent Bruhat factor $n(a / b) \in Q$ for $g = \begin{bmatrix} a & c \\ b & d
\end{bmatrix}$ with $b \ne 0$. -/
def bruhatLeftUnipotent (g : GL (Fin 2) ℝ) : upperTriangularSubgroup :=
  ⟨nMatrix (g 0 0 / g 1 0), by simp [mem_upperTriangularSubgroup]⟩

/-- Middle diagonal Bruhat factor $\gamma(-b, -(\det g) / b) \in Q$ for $b = g_{1,0} \ne 0$. -/
def bruhatMiddleDiag (g : GL (Fin 2) ℝ)
    (hb : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0) : upperTriangularSubgroup :=
  ⟨gammaMatrix (Units.mk0 (-g 1 0) (neg_ne_zero.mpr hb))
    (Units.mk0 (-Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / g 1 0)
      (div_ne_zero (neg_ne_zero.mpr g.det_ne_zero) hb)),
    diagonalSubgroup_le_upperTriangularSubgroup (gammaMatrix_mem_diagonalSubgroup _ _)⟩

/-- Right unipotent Bruhat factor $n(d / b) \in Q$ for $g = \begin{bmatrix} a & c \\ b & d
\end{bmatrix}$ with $b \ne 0$. -/
def bruhatRightUnipotent (g : GL (Fin 2) ℝ) : upperTriangularSubgroup :=
  ⟨nMatrix (g 1 1 / g 1 0), by simp [mem_upperTriangularSubgroup]⟩

/-- Linear isometry equivalence on $H_s$ representing $g \in \mathrm{GL}(2, \mathbb{R})$ via
its Bruhat factorization $g \in Q$ or $g = n(a/b)\,p\,\gamma(-b, -(\det g)/b)\,n(d/b)$. -/
def rhoRepIsometry {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (g : GL (Fin 2) ℝ) :
    weightedL2H s ≃ₗᵢ[ℂ] weightedL2H s :=
  if hb : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 then
    borelActionH ⟨g, (mem_upperTriangularSubgroup).mpr hb⟩
  else
    (borelActionH (bruhatRightUnipotent g)).trans
      ((borelActionH (bruhatMiddleDiag g hb)).trans
        ((weylLinearIsometryEquiv hs0 hs1).trans
          (borelActionH (bruhatLeftUnipotent g))))

private lemma rhoRepIsometry_comp_fourierVToH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (g : GL (Fin 2) ℝ) (f : weightedL2V s) :
    rhoRepIsometry hs0 hs1 g (fourierVToH hs0 hs1 f) =
      fourierVToH hs0 hs1 (piCompRep s g f) := by
  unfold rhoRepIsometry
  split_ifs with hb
  · exact borelActionH_comp_fourierVToH hs0 hs1 ⟨g, (mem_upperTriangularSubgroup).mpr hb⟩ f
  · rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply]
    have hweyl : ∀ v : weightedL2H s,
        (weylLinearIsometryEquiv hs0 hs1) v = weylActionH hs0 hs1 v := fun _ ↦ rfl
    rw [hweyl, borelActionH_comp_fourierVToH hs0 hs1 (bruhatRightUnipotent g),
      borelActionH_comp_fourierVToH hs0 hs1 (bruhatMiddleDiag g hb),
      weylActionH_comp_fourierVToH hs0 hs1,
      borelActionH_comp_fourierVToH hs0 hs1 (bruhatLeftUnipotent g)]
    congr 1
    have hbruhat := gl2_bruhat_eq g hb
    have hq1 : ((bruhatLeftUnipotent g : upperTriangularSubgroup) : GL (Fin 2) ℝ) =
        nMatrix (g 0 0 / g 1 0) := rfl
    have hq2 : ((bruhatMiddleDiag g hb : upperTriangularSubgroup) : GL (Fin 2) ℝ) =
        gammaMatrix (Units.mk0 (-g 1 0) (neg_ne_zero.mpr hb))
          (Units.mk0 (-Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) / g 1 0)
            (div_ne_zero (neg_ne_zero.mpr g.det_ne_zero) hb)) := rfl
    have hq3 : ((bruhatRightUnipotent g : upperTriangularSubgroup) : GL (Fin 2) ℝ) =
        nMatrix (g 1 1 / g 1 0) := rfl
    calc
      piCompRep s (bruhatLeftUnipotent g)
          (piCompRep s weylElement
            (piCompRep s (bruhatMiddleDiag g hb)
              (piCompRep s (bruhatRightUnipotent g) f)))
        = (piCompRep s (bruhatLeftUnipotent g) *
            (piCompRep s weylElement *
              (piCompRep s (bruhatMiddleDiag g hb) *
                piCompRep s (bruhatRightUnipotent g)))) f := rfl
      _ = piCompRep s
            (((bruhatLeftUnipotent g : upperTriangularSubgroup) : GL (Fin 2) ℝ) *
              weylElement *
              ((bruhatMiddleDiag g hb : upperTriangularSubgroup) : GL (Fin 2) ℝ) *
              ((bruhatRightUnipotent g : upperTriangularSubgroup) : GL (Fin 2) ℝ)) f := by
          simp only [map_mul, mul_assoc]
      _ = piCompRep s g f := by rw [hq1, hq2, hq3, ← hbruhat]

/-- Continuous linear operators on $H_s$ agreeing on the dense range $\mathcal{F}_{V \to H}(V_s)$
are equal on all of $H_s$. -/
theorem ext_of_denseRange_fourierVToH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {A B : weightedL2H s →L[ℂ] weightedL2H s}
    (h : ∀ f : weightedL2V s, A (fourierVToH hs0 hs1 f) = B (fourierVToH hs0 hs1 f)) :
    A = B := by
  have hsub : Set.range (fourierVToH hs0 hs1) ⊆ {v : weightedL2H s | A v = B v} := by
    rintro _ ⟨f, rfl⟩; exact h f
  have hcl : closure (Set.range (fourierVToH hs0 hs1)) ⊆ {v : weightedL2H s | A v = B v} :=
    (isClosed_eq A.continuous B.continuous).closure_subset_iff.mpr hsub
  rw [(denseRange_fourierVToH hs0 hs1).closure_eq] at hcl
  exact ContinuousLinearMap.ext fun v ↦ hcl (Set.mem_univ v)

/-- The complementary series representation $\rho_s$ of $\mathrm{GL}(2, \mathbb{R})$ on
$H_s = L^2(\mathbb{R}, |x|^{-s}\,dx)$ for $0 < s < 1$, constructed by extending
$\mathcal{F}_{V \to H} \circ \pi_s(g) \circ \mathcal{F}_{V \to H}^{-1}$ from the dense range
$\mathcal{F}_{V \to H}(V_s)$ to $H_s$ along the Bruhat generators $Q \cup \{p\}$. -/
def rhoRep {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ContRepresentation ℂ (GL (Fin 2) ℝ) (weightedL2H s) where
  toMonoidHom :=
    { toFun := fun g ↦ (rhoRepIsometry hs0 hs1 g).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := ext_of_denseRange_fourierVToH hs0 hs1 fun f ↦ by
        change (rhoRepIsometry hs0 hs1 1) (fourierVToH hs0 hs1 f) = fourierVToH hs0 hs1 f
        rw [rhoRepIsometry_comp_fourierVToH hs0 hs1 1 f, map_one]
        rfl
      map_mul' := fun g₁ g₂ ↦ ext_of_denseRange_fourierVToH hs0 hs1 fun f ↦ by
        change (rhoRepIsometry hs0 hs1 (g₁ * g₂)) (fourierVToH hs0 hs1 f) =
          (rhoRepIsometry hs0 hs1 g₁) ((rhoRepIsometry hs0 hs1 g₂) (fourierVToH hs0 hs1 f))
        rw [rhoRepIsometry_comp_fourierVToH hs0 hs1 (g₁ * g₂) f,
          rhoRepIsometry_comp_fourierVToH hs0 hs1 g₂ f,
          rhoRepIsometry_comp_fourierVToH hs0 hs1 g₁ (piCompRep s g₂ f),
          map_mul]
        rfl }

theorem rhoRep_apply {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (g : GL (Fin 2) ℝ) (v : weightedL2H s) :
    rhoRep hs0 hs1 g v = rhoRepIsometry hs0 hs1 g v :=
  rfl

/-- **Global intertwining identity (Lemma 4.2, Eq. (4.2))**: for $0 < s < 1$ and every
$g \in \mathrm{GL}(2, \mathbb{R})$,
$$\rho_s(g) \circ \mathcal{F}_{V \to H} = \mathcal{F}_{V \to H} \circ \pi_s(g).$$ -/
theorem rhoRep_comp_fourierVToH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (g : GL (Fin 2) ℝ) (f : weightedL2V s) :
    rhoRep hs0 hs1 g (fourierVToH hs0 hs1 f) =
      fourierVToH hs0 hs1 (piCompRep s g f) :=
  (rhoRep_apply hs0 hs1 g (fourierVToH hs0 hs1 f)).trans
    (rhoRepIsometry_comp_fourierVToH hs0 hs1 g f)

/-- Restriction of $\rho_s$ to the upper-triangular Borel subgroup $Q$ coincides with
`borelActionH`. -/
theorem rhoRep_restrict_upperTriangularSubgroup {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (q : upperTriangularSubgroup) :
    rhoRep hs0 hs1 q = (borelActionH q).toContinuousLinearEquiv.toContinuousLinearMap :=
  ext_of_denseRange_fourierVToH hs0 hs1 fun f ↦ by
    change rhoRep hs0 hs1 q (fourierVToH hs0 hs1 f) = borelActionH q (fourierVToH hs0 hs1 f)
    rw [rhoRep_comp_fourierVToH hs0 hs1 q f, borelActionH_comp_fourierVToH hs0 hs1 q f]

/-- Pointwise almost-everywhere action of an upper-triangular matrix $q(a, c, d) \in Q$ under
$\rho_s$:
$$(\rho_s(q(a, c, d)) f)(x) = e^{i c d^{-1} x} |a|^{(1 - s)/2} |d|^{(s - 1)/2} f(d^{-1} x a).$$ -/
theorem coeFn_rhoRep_qMatrix {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a d : ℝˣ) (c : ℝ) (f : weightedL2H s) :
    ⇑(rhoRep hs0 hs1 (qMatrix a d c)) f =ᵐ[volume] fun x : ℝ ↦
      Complex.exp (Complex.I * (c : ℂ) * ((d : ℝ) : ℂ)⁻¹ * (x : ℂ)) *
        ((|(a : ℝ)| ^ ((1 - s) / 2) : ℝ) : ℂ) *
        ((|(d : ℝ)| ^ ((s - 1) / 2) : ℝ) : ℂ) *
        f ((d : ℝ)⁻¹ * x * (a : ℝ)) := by
  let q : upperTriangularSubgroup := ⟨qMatrix a d c, qMatrix_mem_upperTriangularSubgroup a d c⟩
  have hq : rhoRep hs0 hs1 (qMatrix a d c) f = borelActionH q f :=
    DFunLike.congr_fun (rhoRep_restrict_upperTriangularSubgroup hs0 hs1 q) f
  rw [hq]
  exact coeFn_borelActionH_qMatrix a d c f

/-- Restriction of $\rho_s$ to the diagonal subgroup $D \le \mathrm{GL}(2, \mathbb{R})$ coincides
with the diagonal representation $R$ (`diagRep (s : ℂ)`). -/
theorem rhoRep_restrict_diagonalSubgroup {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (γ : diagonalSubgroup) :
    rhoRep hs0 hs1 γ = (diagRep (s : ℂ)).toMonoidHom γ := by
  let q : upperTriangularSubgroup := ⟨γ.1, diagonalSubgroup_le_upperTriangularSubgroup γ.2⟩
  change (rhoRep hs0 hs1).toMonoidHom γ = (diagRep (s : ℂ)).toMonoidHom γ
  exact (rhoRep_restrict_upperTriangularSubgroup hs0 hs1 q).trans
    (borelActionH_diagonalSubgroup_eq_diagRep (s := s) γ)

/-- Evaluation of $\rho_s$ on the Weyl reflection
$p = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ coincides with $W = W_+ \oplus W_-$
(`weylActionH`). -/
theorem rhoRep_weylElement {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    rhoRep hs0 hs1 weylElement = weylActionH hs0 hs1 :=
  ext_of_denseRange_fourierVToH hs0 hs1 fun f ↦ by
    rw [rhoRep_comp_fourierVToH hs0 hs1 weylElement f, weylActionH_comp_fourierVToH hs0 hs1 f]

/-- The Weyl operator $\rho_s(p)$ is an involution on $H_s$: $\rho_s(p)^2 = I$. -/
theorem rhoRep_weylElement_sq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    rhoRep hs0 hs1 weylElement ^ 2 = 1 := by
  rw [rhoRep_weylElement, weylActionH_sq]

/-- **Theorem 5.1 (Unitarity of the Complementary Series)**: for every
$s \in (0, 1)$, the complementary series representation $\rho_s$ of $\mathrm{GL}(2, \mathbb{R})$
on $H_s = L^2(\mathbb{R}, |x|^{-s}\,dx)$ is a unitary representation. -/
theorem isUnitary_rhoRep {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (rhoRep hs0 hs1).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g f ↦ by
    rw [rhoRep_apply]; exact (rhoRepIsometry hs0 hs1 g).norm_map f

end Papers.arxiv_1901_06004
