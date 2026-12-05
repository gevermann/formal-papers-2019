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

public import PaperLib.Topology.Separation.AlmostPSpace
public import Papers.arxiv_1912_01826.Defs

/-!
# Almost $P$-Spaces and $z^\circ$-Ideals in Countable-Range Intermediate Rings

Formalization of Section 4 of Acharyya, Bharati, and Deb Ray (*Rings and subrings of continuous
functions with countable range*, `arXiv:1912.01826v1`) under standard Lean axioms:

1. **Zero divisors, annihilator inclusions, and minimal-prime intersections in $\Sigma_c(X)$**:
   characterization of zero divisors in $A \in \Sigma_c(X)$ via nonempty interior of zero sets,
   equivalence of $\mathrm{int}(Z(f)) \subseteq \mathrm{int}(Z(g))$ with
   $\mathrm{Ann}(f) \subseteq \mathrm{Ann}(g)$, and the topological formula
   $P_f = \{g \in A \mid \mathrm{int}(Z(f)) \subseteq \mathrm{int}(Z(g))\}$ for the intersection of
   all minimal prime ideals containing $f$.
2. **$z_c$-ideals in $C_c(X)$**: definition of $z_c$-ideals (`IsZCIdéal`), subset-closure
   equivalence, and identification with ring $z$-ideals (`isZIdeal_iff_isZCIdéal`).
3. **Compact-$G_\delta$ separation by $\mathcal{Z}_c(X)$ and almost $P$-points**: separation of a
   compact set $K \subseteq G$ inside a $G_\delta$ set $G$ by a set $Z \in \mathcal{Z}_c(X)$,
   definition of almost $P$-points (`IsAlmostPPoint`), equivalence with the $G_\delta$ and
   $\mathcal{Z}_c(X)$ interior conditions, and the $\mathcal{Z}_c(X)$ criterion for almost
   $P$-spaces.
4. **Ring-theoretic characterizations of almost $P$-spaces and $C_c(X)$**: four-way equivalence
   between $X$ being an almost $P$-space and maximal ideals, fixed maximal ideals, or ring
   $z$-ideals of $C_c(X)$ being $z^\circ$-ideals; existence of a maximal (and ring $z$-) ideal
   failing to be a $z^\circ$-ideal in every proper intermediate ring $A < C_c(X)$; and the
   characterization of $C_c(X)$ among $\Sigma_c(X)$ on zero-dimensional almost $P$-spaces.

## Main declarations

- `Papers.arxiv_1912_01826.IsCountableIntermediateRing.mem_zeroDivisors_iff`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.mem_nonZeroZeroDivisors_iff`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.`
    `interior_zeroSet_subset_iff_annihilator_le`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.`
    `interior_zeroSet_subset_iff_forall_mul_eq_zero`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.`
    `mem_minimalPrimeInter_iff_interior_zeroSet_subset`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.`
    `minimalPrimeInter_eq_setOf_interior_zeroSet_subset`.
- `Papers.arxiv_1912_01826.IsZCIdéal`,
  `Papers.arxiv_1912_01826.isZCIdéal_iff_subset`,
  `Papers.arxiv_1912_01826.isZIdeal_iff_isZCIdéal`.
- `Papers.arxiv_1912_01826.exists_mem_countableZeroSets_of_isCompact_subset_isGδ`,
  `Papers.arxiv_1912_01826.IsAlmostPPoint`,
  `Papers.arxiv_1912_01826.isAlmostPSpace_iff_forall_isAlmostPPoint`,
  `Papers.arxiv_1912_01826.isAlmostPPoint_tfae`,
  `Papers.arxiv_1912_01826.isAlmostPSpace_iff_forall_mem_countableZeroSets_interior_nonempty`.
- `Papers.arxiv_1912_01826.isAlmostPSpace_countableRangeSubring_tfae`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.exists_isMaximal_not_isZZeroIdeal_of_lt`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.exists_isZIdeal_not_isZZeroIdeal_of_lt`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.almostPSpace_char_tfae`.

## Source correspondence

Source paper: `arXiv:1912.01826v1` (*Rings and subrings of continuous functions with countable
range*, by S. K. Acharyya, R. Bharati, and A. Deb Ray), Section 4 (lines 291–404).

- Theorem 4.1 (`\label{t-4.1}`, line 293):
  `IsCountableIntermediateRing.mem_zeroDivisors_iff`,
  `IsCountableIntermediateRing.mem_nonZeroZeroDivisors_iff`.
- Theorem 4.2 (`\label{t-4.2}`, line 303):
  `IsCountableIntermediateRing.interior_zeroSet_subset_iff_annihilator_le`,
  `IsCountableIntermediateRing.interior_zeroSet_subset_iff_forall_mul_eq_zero`.
- Theorem 4.3 (`\label{t-4.3}`, line 312):
  `IsCountableIntermediateRing.mem_minimalPrimeInter_iff_interior_zeroSet_subset`,
  `IsCountableIntermediateRing.minimalPrimeInter_eq_setOf_interior_zeroSet_subset`.
- Definition of $z_c$-ideal (line 323) and Theorem 4.5 (`\label{t-4.5}`, line 325):
  `IsZCIdéal`, `isZCIdéal_iff_subset`, `isZIdeal_iff_isZCIdéal`.
- Theorem 4.6 (`\label{t-4.6}`, line 335):
  `exists_mem_countableZeroSets_of_isCompact_subset_isGδ`.
- Definition of almost $P$-point (line 345), Theorem 4.8 (`\label{t-4.8}`, line 348), and
  Corollary 4.9 (`\label{c-4.9}`, line 362):
  `IsAlmostPPoint`, `isAlmostPSpace_iff_forall_isAlmostPPoint`, `isAlmostPPoint_tfae`,
  `isAlmostPSpace_iff_forall_mem_countableZeroSets_interior_nonempty`.
- Theorem 4.10 (`\label{t-4.10}`, line 366):
  `isAlmostPSpace_countableRangeSubring_tfae`.
- Theorem 4.11 (`\label{t-4.11}`, line 386):
  `IsCountableIntermediateRing.exists_isMaximal_not_isZZeroIdeal_of_lt`,
  `IsCountableIntermediateRing.exists_isZIdeal_not_isZZeroIdeal_of_lt`.
- Theorem 4.12 (`\label{t-4.12}`, line 395):
  `IsCountableIntermediateRing.almostPSpace_char_tfae`.
-/

@[expose] public section

namespace Papers.arxiv_1912_01826

open Filter Set Topology

/-! ### 1. Zero divisors, annihilators, and minimal-prime intersections in $\Sigma_c(X)$ -/

namespace IsCountableIntermediateRing

section ZeroDivisorsAndAnnihilators

variable {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X]
  {A : Subring C(X, ℝ)} [hA : IsCountableIntermediateRing A]

/-- On a zero-dimensional space $X$, an element $f$ of an intermediate ring $A \in \Sigma_c(X)$ is
a zero divisor in $A$ if and only if $\mathrm{int}(Z(f)) \neq \emptyset$. -/
theorem mem_zeroDivisors_iff {f : A} :
    f ∈ Ring.zeroDivisors A ↔ (interior f.1.zeroSet).Nonempty := by
  rw [Ring.mem_zeroDivisors_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg0, hfg⟩
    have hne : ∃ x : X, g.1 x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg0 (Subtype.ext (ContinuousMap.ext hall))
    obtain ⟨x, hx⟩ := hne
    have hsub : {y : X | g.1 y ≠ 0} ⊆ f.1.zeroSet := fun y hy ↦ by
      have hmul : f.1 y * g.1 y = 0 := congrArg (fun k : A ↦ k.1 y) hfg
      exact (mul_eq_zero.mp hmul).resolve_right hy
    exact ⟨x, interior_maximal hsub (isOpen_ne.preimage g.1.continuous) hx⟩
  · rintro ⟨p, hp⟩
    obtain ⟨gC, hgC_bdd, hgCp, hgC_zero, _⟩ :=
      exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isOpen isOpen_interior hp
    let g : A := ⟨gC, hA.mem_of_mem_countableBoundedSubring hgC_bdd⟩
    refine ⟨g, fun hg0 ↦ ?_, Subtype.ext (ContinuousMap.ext fun y ↦ ?_)⟩
    · have : gC p = 0 := congrArg (fun k : A ↦ k.1 p) hg0
      linarith
    · change f.1 y * gC y = 0
      by_cases hy : y ∈ interior f.1.zeroSet
      · have hfy : f.1 y = 0 := interior_subset hy
        simp [hfy]
      · simp [hgC_zero y hy]

/-- On a zero-dimensional space $X$, an element $f \in A$ ($A \in \Sigma_c(X)$) is a nonzero zero
divisor in $A$ if and only if $f \neq 0$ and $\mathrm{int}(Z(f)) \neq \emptyset$. -/
theorem mem_nonZeroZeroDivisors_iff {f : A} :
    f ∈ Ring.nonZeroZeroDivisors A ↔ f ≠ 0 ∧ (interior f.1.zeroSet).Nonempty := by
  rw [Ring.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors, mem_zeroDivisors_iff]

/-- On a zero-dimensional space $X$, for $f, g \in A$ ($A \in \Sigma_c(X)$),
$\mathrm{int}(Z(f)) \subseteq \mathrm{int}(Z(g))$ if and only if every annihilator of $f$ in $A$
also annihilates $g$. -/
theorem interior_zeroSet_subset_iff_forall_mul_eq_zero {f g : A} :
    interior f.1.zeroSet ⊆ interior g.1.zeroSet ↔ ∀ h : A, h * f = 0 → h * g = 0 := by
  refine ⟨fun hsub h hhf ↦ Subtype.ext (ContinuousMap.ext fun y ↦ ?_), fun hann ↦ ?_⟩
  · change h.1 y * g.1 y = 0
    by_cases hhy : h.1 y = 0
    · simp [hhy]
    · have hcoz_sub : {x : X | h.1 x ≠ 0} ⊆ f.1.zeroSet := fun x hx ↦ by
        have hmul : h.1 x * f.1 x = 0 := congrArg (fun k : A ↦ k.1 x) hhf
        exact (mul_eq_zero.mp hmul).resolve_left hx
      have hy_int : y ∈ interior g.1.zeroSet :=
        hsub (interior_maximal hcoz_sub (isOpen_ne.preimage h.1.continuous) hhy)
      have hgy : g.1 y = 0 := interior_subset hy_int
      simp [hgy]
  · refine interior_maximal (fun p hp ↦ ?_) isOpen_interior
    by_contra hgp
    obtain ⟨hC, hhC_bdd, hhCp, hhC_zero, _⟩ :=
      exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isOpen isOpen_interior hp
    let h : A := ⟨hC, hA.mem_of_mem_countableBoundedSubring hhC_bdd⟩
    have hhf : h * f = 0 := Subtype.ext (ContinuousMap.ext fun y ↦ by
      change hC y * f.1 y = 0
      by_cases hy : y ∈ interior f.1.zeroSet
      · have hfy : f.1 y = 0 := interior_subset hy
        simp [hfy]
      · simp [hhC_zero y hy])
    have hhg : h * g = 0 := hann h hhf
    have hgp0 : hC p * g.1 p = 0 := congrArg (fun k : A ↦ k.1 p) hhg
    rw [hhCp, one_mul] at hgp0
    exact hgp hgp0

/-- On a zero-dimensional space $X$, for $f, g \in A$ ($A \in \Sigma_c(X)$),
$\mathrm{int}(Z(f)) \subseteq \mathrm{int}(Z(g))$ if and only if
$\mathrm{Ann}_A(\langle f \rangle) \le \mathrm{Ann}_A(\langle g \rangle)$. -/
theorem interior_zeroSet_subset_iff_annihilator_le {f g : A} :
    interior f.1.zeroSet ⊆ interior g.1.zeroSet ↔
      Submodule.annihilator (Ideal.span ({f} : Set A)) ≤
        Submodule.annihilator (Ideal.span ({g} : Set A)) := by
  rw [interior_zeroSet_subset_iff_forall_mul_eq_zero]
  simp only [IsConcreteLE.le_iff, Submodule.mem_annihilator_span_singleton, smul_eq_mul]

/-- On a zero-dimensional space $X$, an element $g \in A$ ($A \in \Sigma_c(X)$) lies in the
intersection $P_f$ of all minimal prime ideals of $A$ containing $f$ if and only if
$\mathrm{int}(Z(f)) \subseteq \mathrm{int}(Z(g))$. -/
theorem mem_minimalPrimeInter_iff_interior_zeroSet_subset {f g : A} :
    g ∈ Ideal.minimalPrimeInter f ↔ interior f.1.zeroSet ⊆ interior g.1.zeroSet := by
  have : IsReduced A := isReduced_subring A
  rw [Ideal.mem_minimalPrimeInter_iff_annihilator_le,
    interior_zeroSet_subset_iff_forall_mul_eq_zero]

/-- On a zero-dimensional space $X$, for every $f \in A$ ($A \in \Sigma_c(X)$), the intersection
$P_f$ of all minimal prime ideals of $A$ containing $f$ has underlying set
$\{g \in A \mid \mathrm{int}(Z(f)) \subseteq \mathrm{int}(Z(g))\}$. -/
theorem minimalPrimeInter_eq_setOf_interior_zeroSet_subset (f : A) :
    (Ideal.minimalPrimeInter f : Set A) =
      {g : A | interior f.1.zeroSet ⊆ interior g.1.zeroSet} := by
  ext g
  exact mem_minimalPrimeInter_iff_interior_zeroSet_subset

end ZeroDivisorsAndAnnihilators

end IsCountableIntermediateRing

/-! ### 2. $z_c$-ideals in $C_c(X)$ and identification with ring $z$-ideals -/

section ZCIdeals

variable {X : Type*} [TopologicalSpace X]

/-- An ideal $I$ of $C_c(X)$ is a *$z_c$-ideal* if whenever $f \in I$ and $g \in C_c(X)$ satisfy
$Z(f) = Z(g)$, one has $g \in I$. -/
def IsZCIdéal (I : Ideal (countableRangeSubring X)) : Prop :=
  ∀ ⦃f g : countableRangeSubring X⦄, f ∈ I → f.1.zeroSet = g.1.zeroSet → g ∈ I

/-- Definitional unfolding of `IsZCIdéal`. -/
lemma isZCIdéal_def (I : Ideal (countableRangeSubring X)) :
    IsZCIdéal I =
      (∀ ⦃f g : countableRangeSubring X⦄, f ∈ I → f.1.zeroSet = g.1.zeroSet → g ∈ I) :=
  rfl

/-- Equivalence characterization of `IsZCIdéal`. -/
@[grind =]
theorem isZCIdéal_iff {I : Ideal (countableRangeSubring X)} :
    IsZCIdéal I ↔
      ∀ ⦃f g : countableRangeSubring X⦄, f ∈ I → f.1.zeroSet = g.1.zeroSet → g ∈ I :=
  Iff.rfl

/-- An ideal $I$ of $C_c(X)$ is a $z_c$-ideal if and only if $f \in I$ and
$Z(f) \subseteq Z(g)$ imply $g \in I$. -/
theorem isZCIdéal_iff_subset {I : Ideal (countableRangeSubring X)} :
    IsZCIdéal I ↔
      ∀ ⦃f g : countableRangeSubring X⦄, f ∈ I → f.1.zeroSet ⊆ g.1.zeroSet → g ∈ I := by
  refine ⟨fun hI f g hf hsub ↦ ?_, fun h f g hf heq ↦ h hf heq.subset⟩
  have hzero : (f * g).1.zeroSet = g.1.zeroSet := by
    change (f.1 * g.1).zeroSet = g.1.zeroSet
    rw [ContinuousMap.zeroSet_mul, Set.union_eq_self_of_subset_left hsub]
  exact hI (I.mul_mem_right g hf) hzero

/-- An ideal $I$ of $C_c(X)$ is a ring $z$-ideal if and only if $I$ is a $z_c$-ideal. -/
theorem isZIdeal_iff_isZCIdéal {I : Ideal (countableRangeSubring X)} :
    I.IsZIdeal ↔ IsZCIdéal I := by
  rw [Ideal.isZIdeal_iff, isZCIdéal_iff_subset]
  refine ⟨fun hI f g hf hsub ↦ hI hf fun 𝔪 h𝔪 hf𝔪 ↦ ?_, fun hI f g hf hmax ↦ ?_⟩
  · by_contra hg𝔪
    obtain ⟨h, m, hm𝔪, h_eq⟩ := h𝔪.exists_inv hg𝔪
    let u : countableRangeSubring X := m ^ 2 + f ^ 2
    have hu𝔪 : u ∈ 𝔪 := 𝔪.add_mem (by simpa [sq] using 𝔪.mul_mem_left m hm𝔪)
      (by simpa [sq] using 𝔪.mul_mem_left f hf𝔪)
    have hu_ne : ∀ x : X, u.1 x ≠ 0 := fun x ↦ by
      change (m.1 x) ^ 2 + (f.1 x) ^ 2 ≠ 0
      by_cases hfx : f.1 x = 0
      · have hgx : g.1 x = 0 := hsub hfx
        have hx := congrArg (fun k : countableRangeSubring X ↦ k.1 x) h_eq
        simp only [Subring.coe_add, Subring.coe_mul, OneMemClass.coe_one,
          ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.one_apply,
          hgx, mul_zero, zero_add] at hx
        rw [hx, hfx]
        norm_num
      · exact (add_pos_of_nonneg_of_pos (sq_nonneg (m.1 x)) (sq_pos_of_ne_zero hfx)).ne'
    let v : countableRangeSubring X :=
      ⟨⟨fun x ↦ (u.1 x)⁻¹, u.1.continuous.inv₀ hu_ne⟩, by
        simpa [one_div] using div_mem_countableRangeSubring_of_forall_ne_zero
          (countableRangeSubring X).one_mem u.2 hu_ne⟩
    have huv : u * v = 1 := Subtype.ext (ContinuousMap.ext fun x ↦ mul_inv_cancel₀ (hu_ne x))
    exact h𝔪.ne_top (𝔪.eq_top_of_isUnit_mem hu𝔪 ⟨⟨u, v, huv, mul_comm u v ▸ huv⟩, rfl⟩)
  · refine hI hf fun x hfx ↦ ?_
    let ev : countableRangeSubring X →+* ℝ :=
      ((ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom).comp (countableRangeSubring X).subtype
    have hmax_ev : (RingHom.ker ev).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective ev fun r ↦
        ⟨⟨ContinuousMap.const X r, const_mem_countableRangeSubring r⟩, rfl⟩
    exact hmax hmax_ev hfx

end ZCIdeals

/-! ### 3. Compact-$G_\delta$ separation by $\mathcal{Z}_c(X)$ and almost $P$-points -/

section AlmostPPoints

variable {X : Type*} [TopologicalSpace X]

/-- In a zero-dimensional space $X$, every compact set $K$ contained in a $G_\delta$ set $G$
admits a countable-range zero set $Z \in \mathcal{Z}_c(X)$ with $K \subseteq Z \subseteq G$. -/
theorem exists_mem_countableZeroSets_of_isCompact_subset_isGδ [ZeroDimensionalSpace X]
    {K G : Set X} (hK : IsCompact K) (hG : IsGδ G) (hKG : K ⊆ G) :
    ∃ Z ∈ countableZeroSets X, K ⊆ Z ∧ Z ⊆ G := by
  obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  choose f hf_bdd hfK hfU _ using fun n : ℕ ↦
    exists_mem_countableBoundedSubring_eq_zero_eq_one_of_isCompact hK (hUo n)
      (hKG.trans (Set.iInter_subset U n))
  refine ⟨⋂ n : ℕ, (f n).zeroSet,
    iInter_mem_countableZeroSets fun n ↦
      ⟨f n, countableBoundedSubring_le_countableRangeSubring X (hf_bdd n), rfl⟩,
    Set.subset_iInter fun n x hxK ↦ hfK n x hxK,
    Set.iInter_mono fun n x hfx ↦ ?_⟩
  by_contra hxU
  have h1 : f n x = 1 := hfU n x hxU
  have h0 : f n x = 0 := hfx
  linarith

/-- A point $p \in X$ is an *almost $P$-point* of $X$ if every zero set $Z(f)$
($f \in C(X, \mathbb{R})$) containing $p$ has nonempty interior in $X$. -/
def IsAlmostPPoint (p : X) : Prop :=
  ∀ f : C(X, ℝ), p ∈ f.zeroSet → (interior f.zeroSet).Nonempty

/-- Definitional unfolding of `IsAlmostPPoint`. -/
lemma isAlmostPPoint_def (p : X) :
    IsAlmostPPoint p = (∀ f : C(X, ℝ), p ∈ f.zeroSet → (interior f.zeroSet).Nonempty) :=
  rfl

/-- Equivalence characterization of `IsAlmostPPoint`. -/
@[grind =]
theorem isAlmostPPoint_iff {p : X} :
    IsAlmostPPoint p ↔ ∀ f : C(X, ℝ), p ∈ f.zeroSet → (interior f.zeroSet).Nonempty :=
  Iff.rfl

/-- On a zero-dimensional space $X$, a point $p \in X$ is an almost $P$-point if and only if every
$G_\delta$ set containing $p$ has nonempty interior, and if and only if every member of
$\mathcal{Z}_c(X)$ containing $p$ has nonempty interior. -/
theorem isAlmostPPoint_tfae [ZeroDimensionalSpace X] (p : X) :
    List.TFAE
      [IsAlmostPPoint p,
       ∀ G : Set X, IsGδ G → p ∈ G → (interior G).Nonempty,
       ∀ Z ∈ countableZeroSets X, p ∈ Z → (interior Z).Nonempty] := by
  tfae_have 1 → 3 := fun hp Z hZ hpZ ↦ by
    rcases hZ with ⟨f, _, rfl⟩
    exact hp f hpZ
  tfae_have 3 → 2 := fun h G hG hpG ↦ by
    obtain ⟨Z, hZ, hpZ, hZG⟩ :=
      exists_mem_countableZeroSets_of_isCompact_subset_isGδ isCompact_singleton hG
        (Set.singleton_subset_iff.mpr hpG)
    exact (h Z hZ (hpZ rfl)).mono (interior_mono hZG)
  tfae_have 2 → 1 := fun h f hpf ↦ h f.zeroSet f.isGδ_zeroSet hpf
  tfae_finish

/-- A zero-dimensional space $X$ is an almost $P$-space if and only if every point of $X$ is an
almost $P$-point. -/
theorem isAlmostPSpace_iff_forall_isAlmostPPoint [ZeroDimensionalSpace X] :
    TopologicalSpace.IsAlmostPSpace X ↔ ∀ p : X, IsAlmostPPoint p := by
  refine ⟨fun _ p f hpf ↦ TopologicalSpace.IsAlmostPSpace.nonempty_interior_zeroSet f ⟨p, hpf⟩,
    fun h ↦ ⟨fun S hS ⟨p, hpS⟩ ↦ ((isAlmostPPoint_tfae p).out 1 2 rfl rfl).mp (h p) S hS hpS⟩⟩

/-- A zero-dimensional space $X$ is an almost $P$-space if and only if every nonempty set in
$\mathcal{Z}_c(X)$ has nonempty interior. -/
theorem isAlmostPSpace_iff_forall_mem_countableZeroSets_interior_nonempty [ZeroDimensionalSpace X] :
    TopologicalSpace.IsAlmostPSpace X ↔
      ∀ Z ∈ countableZeroSets X, Z.Nonempty → (interior Z).Nonempty := by
  rw [isAlmostPSpace_iff_forall_isAlmostPPoint]
  refine ⟨fun h Z hZ ⟨p, hpZ⟩ ↦ ((isAlmostPPoint_tfae p).out 1 3 rfl rfl).mp (h p) Z hZ hpZ,
    fun h p ↦ ((isAlmostPPoint_tfae p).out 3 1 rfl rfl).mp fun Z hZ hpZ ↦ h Z hZ ⟨p, hpZ⟩⟩

end AlmostPPoints

/-! ### 4. Ring-theoretic characterizations of almost $P$-spaces and $C_c(X)$ -/

section AlmostPSpaceCharacterization

private lemma zeroSet_subset_of_interior_zeroSet_subset {X : Type*} [TopologicalSpace X]
    [ZeroDimensionalSpace X] [TopologicalSpace.IsAlmostPSpace X]
    {f g : countableRangeSubring X} (hsub : interior f.1.zeroSet ⊆ interior g.1.zeroSet) :
    f.1.zeroSet ⊆ g.1.zeroSet := by
  intro x hxf
  by_contra hxg
  obtain ⟨W, hWc, hxW, hWg⟩ := exists_isClopen_mem_of_isOpen g.1.isClosed_zeroSet.isOpen_compl hxg
  have hZW : f.1.zeroSet ∩ W ∈ countableZeroSets X :=
    inter_mem_countableZeroSets
      (IsCountableIntermediateRing.zeroSet_mem_countableZeroSets f)
      (mem_countableZeroSets_of_isClopen hWc)
  obtain ⟨y, hy⟩ :=
    (isAlmostPSpace_iff_forall_mem_countableZeroSets_interior_nonempty.mp ‹_›)
      (f.1.zeroSet ∩ W) hZW ⟨x, hxf, hxW⟩
  have hy_int_f : y ∈ interior f.1.zeroSet := interior_mono inter_subset_left hy
  have hy_W : y ∈ W := interior_subset (interior_mono inter_subset_right hy)
  exact hWg hy_W (interior_subset (hsub hy_int_f))

variable (X : Type*) [TopologicalSpace X] [ZeroDimensionalSpace X]

/-- Four-way characterization of zero-dimensional almost $P$-spaces via $z^\circ$-ideals of
$C_c(X)$:
1. $X$ is an almost $P$-space;
2. every maximal ideal of $C_c(X)$ is a $z^\circ$-ideal;
3. every fixed maximal ideal $M_{C_c(X), x}$ ($x \in X$) is a $z^\circ$-ideal;
4. every ring $z$-ideal of $C_c(X)$ is a $z^\circ$-ideal. -/
theorem isAlmostPSpace_countableRangeSubring_tfae :
    List.TFAE
      [TopologicalSpace.IsAlmostPSpace X,
       ∀ M : Ideal (countableRangeSubring X), M.IsMaximal → M.IsZZeroIdeal,
       ∀ x : X, (ContinuousMap.fixedMaximalIdeal (countableRangeSubring X) x).IsZZeroIdeal,
       ∀ I : Ideal (countableRangeSubring X), I.IsZIdeal → I.IsZZeroIdeal] := by
  tfae_have 1 → 4 := fun hAP I hI ↦ by
    have : TopologicalSpace.IsAlmostPSpace X := hAP
    have : IsReduced (countableRangeSubring X) := isReduced_subring _
    rw [Ideal.isZZeroIdeal_iff_annihilator_le]
    intro f g hfI hann
    have hint : interior f.1.zeroSet ⊆ interior g.1.zeroSet :=
      IsCountableIntermediateRing.interior_zeroSet_subset_iff_forall_mul_eq_zero.mpr hann
    exact (isZCIdéal_iff_subset.mp (isZIdeal_iff_isZCIdéal.mp hI)) hfI
      (zeroSet_subset_of_interior_zeroSet_subset hint)
  tfae_have 4 → 2 := fun h M hM ↦ h M hM.isZIdeal
  tfae_have 2 → 3 := fun h x ↦
    h (ContinuousMap.fixedMaximalIdeal (countableRangeSubring X) x)
      (RingHom.ker_isMaximal_of_surjective _ fun r ↦
        ⟨⟨ContinuousMap.const X r, const_mem_countableRangeSubring r⟩, rfl⟩)
  tfae_have 3 → 1 := fun h ↦
    isAlmostPSpace_iff_forall_mem_countableZeroSets_interior_nonempty.mpr fun Z hZ ⟨p, hpZ⟩ ↦ by
      rcases hZ with ⟨f, hfCnt, rfl⟩
      let fC : countableRangeSubring X := ⟨f, hfCnt⟩
      let M : Ideal (countableRangeSubring X) :=
        ContinuousMap.fixedMaximalIdeal (countableRangeSubring X) p
      have hM_max : M.IsMaximal :=
        RingHom.ker_isMaximal_of_surjective _ fun r ↦
          ⟨⟨ContinuousMap.const X r, const_mem_countableRangeSubring r⟩, rfl⟩
      have : IsReduced (countableRangeSubring X) := isReduced_subring _
      obtain ⟨r, hr0, hrf⟩ :=
        (h p).subset_zeroDivisors_of_ne_top hM_max.ne_top (show fC ∈ M from hpZ)
      have hzd : fC ∈ Ring.zeroDivisors (countableRangeSubring X) :=
        Ring.mem_zeroDivisors_iff.mpr ⟨r, hr0, mul_comm r fC ▸ hrf⟩
      exact IsCountableIntermediateRing.mem_zeroDivisors_iff.mp hzd
  tfae_finish

end AlmostPSpaceCharacterization

namespace IsCountableIntermediateRing

section ProperIntermediateRings

variable {X : Type*} [TopologicalSpace X] {A : Subring C(X, ℝ)} [hA : IsCountableIntermediateRing A]

/-- If $A \in \Sigma_c(X)$ is properly contained in $C_c(X)$, there exists a maximal ideal $M$ of
$A$ that is not a $z^\circ$-ideal. -/
theorem exists_isMaximal_not_isZZeroIdeal_of_lt (hAlt : A < countableRangeSubring X) :
    ∃ M : Ideal A, M.IsMaximal ∧ ¬ M.IsZZeroIdeal := by
  have hex : ∃ f : C(X, ℝ), f ∈ countableRangeSubring X ∧ f ∉ A := by
    by_contra hall
    push Not at hall
    exact not_le_of_gt hAlt fun f hf ↦ hall f hf
  obtain ⟨f, hfCnt, hfA⟩ := hex
  let gC : C(X, ℝ) :=
    ⟨fun x ↦ (1 + |f x|)⁻¹,
      (continuous_const.add f.continuous.abs).inv₀
        fun x ↦ (by positivity : (0 : ℝ) < 1 + |f x|).ne'⟩
  let g : A := ⟨gC, hA.mem_of_mem_countableBoundedSubring
    (inv_one_add_abs_mem_countableBoundedSubring hfCnt)⟩
  have hg_not_unit : ¬ IsUnit g := by
    rintro ⟨u, hu⟩
    let h : A := ↑u⁻¹
    have hgh : g * h = 1 := by
      change g * ↑u⁻¹ = 1
      rw [← hu]
      exact Units.mul_inv u
    have hh_eq : ∀ x : X, h.1 x = 1 + |f x| := fun x ↦ by
      have hpos : (0 : ℝ) < 1 + |f x| := by positivity
      have hx : (1 + |f x|)⁻¹ * h.1 x = 1 := congrArg (fun k : A ↦ k.1 x) hgh
      calc h.1 x = (1 + |f x|) * ((1 + |f x|)⁻¹ * h.1 x) := by
            rw [mul_inv_cancel_left₀ hpos.ne']
        _ = 1 + |f x| := by rw [hx, mul_one]
    have hf_mem : f ∈ A := by
      refine mem_of_forall_abs_le hfCnt h.2 fun x ↦ ?_
      rw [hh_eq x, abs_of_pos (by positivity : (0 : ℝ) < 1 + |f x|)]
      linarith
    exact hfA hf_mem
  have hspan_ne : Ideal.span ({g} : Set A) ≠ ⊤ := fun htop ↦
    hg_not_unit (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨M, hM_max, hle⟩ := (Ideal.span ({g} : Set A)).exists_le_maximal hspan_ne
  refine ⟨M, hM_max, fun hM_z0 ↦ ?_⟩
  have : IsReduced A := isReduced_subring A
  have hgM : g ∈ M := hle (Ideal.subset_span (Set.mem_singleton g))
  obtain ⟨r, hr0, hrg⟩ := hM_z0.subset_zeroDivisors_of_ne_top hM_max.ne_top hgM
  apply hr0
  ext x
  have hx : r.1 x * gC x = 0 := congrArg (fun k : A ↦ k.1 x) hrg
  have hgx_ne : gC x ≠ 0 := inv_ne_zero (by positivity : (0 : ℝ) < 1 + |f x|).ne'
  exact (mul_eq_zero.mp hx).resolve_right hgx_ne

/-- If $A \in \Sigma_c(X)$ is properly contained in $C_c(X)$, there exists a ring $z$-ideal $I$ of
$A$ that is not a $z^\circ$-ideal. -/
theorem exists_isZIdeal_not_isZZeroIdeal_of_lt (hAlt : A < countableRangeSubring X) :
    ∃ I : Ideal A, I.IsZIdeal ∧ ¬ I.IsZZeroIdeal := by
  obtain ⟨M, hM, hMz0⟩ := exists_isMaximal_not_isZZeroIdeal_of_lt hAlt
  exact ⟨M, hM.isZIdeal, hMz0⟩

end ProperIntermediateRings

section AlmostPSpaceChar

variable {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X]
  [TopologicalSpace.IsAlmostPSpace X]

/-- Characterization of $C_c(X)$ among intermediate rings $A \in \Sigma_c(X)$ on a zero-dimensional
almost $P$-space $X$:
1. every maximal ideal of $A$ is a $z^\circ$-ideal;
2. every ring $z$-ideal of $A$ is a $z^\circ$-ideal;
3. $A = C_c(X)$. -/
theorem almostPSpace_char_tfae (A : Subring C(X, ℝ)) [hA : IsCountableIntermediateRing A] :
    List.TFAE
      [∀ M : Ideal A, M.IsMaximal → M.IsZZeroIdeal,
       ∀ I : Ideal A, I.IsZIdeal → I.IsZZeroIdeal,
       A = countableRangeSubring X] := by
  tfae_have 2 → 1 := fun h M hM ↦ h M hM.isZIdeal
  tfae_have 1 → 3 := fun h ↦ by
    by_contra hne
    obtain ⟨M, hM, hMz0⟩ :=
      exists_isMaximal_not_isZZeroIdeal_of_lt (lt_of_le_of_ne hA.le_countableRangeSubring hne)
    exact hMz0 (h M hM)
  tfae_have 3 → 2 := by
    rintro rfl
    exact ((isAlmostPSpace_countableRangeSubring_tfae X).out 1 4 rfl rfl).mp ‹_›
  tfae_finish

end AlmostPSpaceChar

end IsCountableIntermediateRing

/-! ### 5. Non-vacuity witness on $\mathbb{N}$ -/

section NatWitness

/-- On the discrete zero-dimensional almost $P$-space $\mathbb{N}$, every maximal ideal of
$C_c(\mathbb{N})$ is a $z^\circ$-ideal. -/
theorem forall_isMaximal_isZZeroIdeal_countableRangeSubring_nat
    (M : Ideal (countableRangeSubring ℕ)) (hM : M.IsMaximal) : M.IsZZeroIdeal :=
  ((isAlmostPSpace_countableRangeSubring_tfae ℕ).out 1 2 rfl rfl).mp inferInstance M hM

/-- On $\mathbb{N}$, the bounded countable-range subring $C_c^*(\mathbb{N})$ admits a maximal
ideal that is not a $z^\circ$-ideal. -/
theorem exists_isMaximal_not_isZZeroIdeal_countableBoundedSubring_nat :
    ∃ M : Ideal (countableBoundedSubring ℕ), M.IsMaximal ∧ ¬ M.IsZZeroIdeal :=
  IsCountableIntermediateRing.exists_isMaximal_not_isZZeroIdeal_of_lt
    countableBoundedSubring_nat_lt_countableRangeSubring_nat

end NatWitness

end Papers.arxiv_1912_01826
