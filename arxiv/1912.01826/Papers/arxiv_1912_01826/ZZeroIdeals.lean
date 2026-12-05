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

public import PaperLib.Topology.ContinuousMap.SupportIdeal
public import Papers.arxiv_1912_01826.AlmostPSpace

/-!
# Formula for $z^\circ$-Ideals in Countable-Range Intermediate Rings

Formalization of Section 7 of Acharyya, Bharati, and Deb Ray (*Rings and subrings of continuous
functions with countable range*, `arXiv:1912.01826v1`) under standard Lean axioms:

1. **Ideal of closed sets $\mathcal{P}_I^{A_c}$ associated with an ideal $I \trianglelefteq A$**:
   for any subring $A \le C(X, \mathbb{R})$ and ideal $I$ of $A$, the family
   $\mathcal{P}_I^{A_c} := \{E \subseteq X \text{ closed} \mid \exists f \in I,\ E \subseteq
   \overline{X \setminus Z(f)}\}$ is an ideal of closed sets (`closedSetIdealOfIdeal I`) with
   $I \subseteq C_{\mathcal{P}_I^{A_c}}(X) \cap A$
   (`subset_comap_supportIdeal_closedSetIdealOfIdeal`).
2. **Explicit contraction formula for $z^\circ$-ideals in $\Sigma_c(X)$**: on a zero-dimensional
   space $X$, an ideal $I$ of $A \in \Sigma_c(X)$ is a $z^\circ$-ideal if and only if
   $I = C_{\mathcal{P}}(X) \cap A$ for some ideal of closed sets $\mathcal{P} \in \Omega(X)$, and
   in that case $I = C_{\mathcal{P}_I^{A_c}}(X) \cap A$
   (`IsCountableIntermediateRing.isZZeroIdeal_iff_exists_eq_comap_supportIdeal`,
   `IsCountableIntermediateRing.eq_comap_supportIdeal_closedSetIdealOfIdeal_of_isZZeroIdeal`).
3. **$z^\circ$-ideals in $\Sigma_c(X)$ as contractions of $z^\circ$-ideals in $C(X, \mathbb{R})$**:
   on a completely regular (in particular zero-dimensional $T_0$) space $X$, every support
   ideal $C_{\mathcal{P}}(X)$ is a $z^\circ$-ideal in $C(X, \mathbb{R})$
   (`isZZeroIdeal_supportIdeal_real`), contractions of $z^\circ$-ideals in $C(X, \mathbb{R})$ to
   $A \in \Sigma_c(X)$ are $z^\circ$-ideals
   (`IsCountableIntermediateRing.isZZeroIdeal_comap_subtype`), and on a zero-dimensional $T_0$
   space $X$, the $z^\circ$-ideals of $A \in \Sigma_c(X)$ are precisely the contractions of
   $z^\circ$-ideals of $C(X, \mathbb{R})$
   (`IsCountableIntermediateRing.isZZeroIdeal_iff_exists_isZZeroIdeal_comap`).
4. **Non-vacuity witnesses on $\mathbb{N}$**: explicit realization of $\bot$, $\top$, and every
   fixed maximal ideal $M_n^{C_c(\mathbb{N})}$ as contractions of support ideals and
   $z^\circ$-ideals of $C(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `Papers.arxiv_1912_01826.closedSetIdealOfIdeal`,
  `Papers.arxiv_1912_01826.mem_closedSetIdealOfIdeal_iff`,
  `Papers.arxiv_1912_01826.closure_compl_zeroSet_mem_closedSetIdealOfIdeal`,
  `Papers.arxiv_1912_01826.subset_comap_supportIdeal_closedSetIdealOfIdeal`.
- `Papers.arxiv_1912_01826.closure_compl_zeroSet_subset_iff_interior_zeroSet_subset`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.isZZeroIdeal_comap_supportIdeal`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.`
    `eq_comap_supportIdeal_closedSetIdealOfIdeal_of_isZZeroIdeal`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.`
    `isZZeroIdeal_iff_exists_eq_comap_supportIdeal`.
- `Papers.arxiv_1912_01826.isZZeroIdeal_supportIdeal_real`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.isZZeroIdeal_comap_subtype`,
  `Papers.arxiv_1912_01826.IsCountableIntermediateRing.`
    `isZZeroIdeal_iff_exists_isZZeroIdeal_comap`.
- `Papers.arxiv_1912_01826.closedSetIdealAvoidPoint`,
  `Papers.arxiv_1912_01826.fixedMaximalIdeal_eq_comap_supportIdeal_nat`,
  `Papers.arxiv_1912_01826.fixedMaximalIdeal_countableRangeSubring_nat_witness`.

## Source correspondence

Source paper: `arXiv:1912.01826v1` (*Rings and subrings of continuous functions with countable
range*, by S. K. Acharyya, R. Bharati, and A. Deb Ray).

- Section 7, lines 525–526 ($\mathcal{P}_I^{A_c}$ and
  $I \subseteq C_{\mathcal{P}_I^{A_c}}(X) \cap A$):
  `closedSetIdealOfIdeal`, `subset_comap_supportIdeal_closedSetIdealOfIdeal`.
- Theorem 7.1 (`\label{t-7.1}`):
  `IsCountableIntermediateRing.isZZeroIdeal_comap_supportIdeal`,
  `IsCountableIntermediateRing.eq_comap_supportIdeal_closedSetIdealOfIdeal_of_isZZeroIdeal`,
  `IsCountableIntermediateRing.isZZeroIdeal_iff_exists_eq_comap_supportIdeal`.
- Remark 7.2 (`\label{r-7.2}`): `isZZeroIdeal_supportIdeal_real`,
  `IsCountableIntermediateRing.isZZeroIdeal_comap_subtype`,
  `IsCountableIntermediateRing.isZZeroIdeal_iff_exists_isZZeroIdeal_comap`.
-/

@[expose] public section

namespace Papers.arxiv_1912_01826

open Filter Set Topology

/-! ### 1. The ideal of closed sets $\mathcal{P}_I^{A_c}$ for $I \trianglelefteq A$ -/

section ClosedSetIdealOfIdeal

variable {X : Type*} [TopologicalSpace X] {A : Subring C(X, ℝ)}

/-- The ideal of closed sets $\mathcal{P}_I^{A_c} := \{E \subseteq X \text{ closed} \mid
\exists f \in I,\ E \subseteq \overline{X \setminus Z(f)}\}$ associated with an ideal $I$ of a
subring $A \le C(X, \mathbb{R})$. -/
def closedSetIdealOfIdeal (I : Ideal A) : TopologicalSpace.ClosedSetIdeal X where
  carrier := {E : Set X | IsClosed E ∧ ∃ f ∈ I, E ⊆ closure f.1.zeroSetᶜ}
  isClosed_of_mem' _ h := h.1
  empty_mem' := ⟨isClosed_empty, 0, I.zero_mem, Set.empty_subset _⟩
  union_mem' _ _ h₁ h₂ := by
    obtain ⟨hE₁, f₁, hf₁, hsub₁⟩ := h₁
    obtain ⟨hE₂, f₂, hf₂, hsub₂⟩ := h₂
    refine ⟨hE₁.union hE₂, f₁ * f₁ + f₂ * f₂,
      I.add_mem (I.mul_mem_left f₁ hf₁) (I.mul_mem_left f₂ hf₂), ?_⟩
    have hcoz : (f₁ * f₁ + f₂ * f₂).1.zeroSetᶜ = f₁.1.zeroSetᶜ ∪ f₂.1.zeroSetᶜ := by
      ext x
      simp only [Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff, Set.mem_union]
      change ¬(f₁.1 x * f₁.1 x + f₂.1 x * f₂.1 x = 0) ↔ ¬(f₁.1 x = 0) ∨ ¬(f₂.1 x = 0)
      rw [← sq, ← sq, ← not_and_or, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
        sq_eq_zero_iff, sq_eq_zero_iff]
    rw [hcoz, closure_union]
    exact Set.union_subset_union hsub₁ hsub₂
  subset_mem' _ _ h₁ hE₂ hsub := by
    obtain ⟨_, f, hf, hsub₁⟩ := h₁
    exact ⟨hE₂, f, hf, hsub.trans hsub₁⟩

lemma closedSetIdealOfIdeal_def (I : Ideal A) :
    (closedSetIdealOfIdeal I : Set (Set X)) =
      {E : Set X | IsClosed E ∧ ∃ f ∈ I, E ⊆ closure f.1.zeroSetᶜ} :=
  rfl

/-- Membership characterization for `closedSetIdealOfIdeal`. -/
@[simp, grind =]
theorem mem_closedSetIdealOfIdeal_iff {I : Ideal A} {E : Set X} :
    E ∈ closedSetIdealOfIdeal I ↔ IsClosed E ∧ ∃ f ∈ I, E ⊆ closure f.1.zeroSetᶜ :=
  Iff.rfl

/-- For every $f \in I$, the closure $\overline{X \setminus Z(f)}$ belongs to
$\mathcal{P}_I^{A_c}$. -/
theorem closure_compl_zeroSet_mem_closedSetIdealOfIdeal {I : Ideal A} {f : A} (hf : f ∈ I) :
    closure f.1.zeroSetᶜ ∈ closedSetIdealOfIdeal I :=
  ⟨isClosed_closure, f, hf, Set.Subset.rfl⟩

/-- Every ideal $I$ of a subring $A \le C(X, \mathbb{R})$ is contained in the contraction
$C_{\mathcal{P}_I^{A_c}}(X) \cap A$. -/
theorem subset_comap_supportIdeal_closedSetIdealOfIdeal (I : Ideal A) :
    I ≤ (ContinuousMap.supportIdeal (closedSetIdealOfIdeal I)).comap A.subtype := by
  intro f hf
  rw [Ideal.mem_comap, ContinuousMap.mem_supportIdeal_iff]
  exact closure_compl_zeroSet_mem_closedSetIdealOfIdeal hf

/-- `closedSetIdealOfIdeal` is monotone in the ideal $I$. -/
@[mono, gcongr]
theorem closedSetIdealOfIdeal_mono {I J : Ideal A} (h : I ≤ J) :
    closedSetIdealOfIdeal I ≤ closedSetIdealOfIdeal J := by
  rintro E ⟨hE, f, hf, hsub⟩
  exact ⟨hE, f, h hf, hsub⟩

@[simp]
theorem closedSetIdealOfIdeal_bot (A : Subring C(X, ℝ)) :
    closedSetIdealOfIdeal (⊥ : Ideal A) = ⊥ := by
  ext E
  change E ∈ closedSetIdealOfIdeal (⊥ : Ideal A) ↔ E ∈ (⊥ : TopologicalSpace.ClosedSetIdeal X)
  rw [mem_closedSetIdealOfIdeal_iff, TopologicalSpace.ClosedSetIdeal.mem_bot_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨_, f, hf, hsub⟩
    rw [Ideal.mem_bot] at hf
    subst hf
    have h0 : (0 : A).1.zeroSetᶜ = ∅ := by
      ext x
      exact ⟨fun h ↦ h rfl, False.elim⟩
    rw [h0, closure_empty] at hsub
    exact Set.subset_empty_iff.mp hsub
  · subst h
    exact ⟨isClosed_empty, 0, Submodule.zero_mem _, Set.empty_subset _⟩

@[simp]
theorem closedSetIdealOfIdeal_top (A : Subring C(X, ℝ)) :
    closedSetIdealOfIdeal (⊤ : Ideal A) = ⊤ := by
  ext E
  change E ∈ closedSetIdealOfIdeal (⊤ : Ideal A) ↔ E ∈ (⊤ : TopologicalSpace.ClosedSetIdeal X)
  rw [mem_closedSetIdealOfIdeal_iff, TopologicalSpace.ClosedSetIdeal.mem_top_iff]
  refine ⟨fun h ↦ h.1, fun hE ↦ ⟨hE, 1, Submodule.mem_top, ?_⟩⟩
  have h1 : (1 : A).1.zeroSetᶜ = Set.univ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ one_ne_zero⟩
  rw [h1, closure_univ]
  exact Set.subset_univ E

/-- For any ideal of closed sets $\mathcal{P}$, the ideal of closed sets associated with
$C_{\mathcal{P}}(X) \cap A$ is contained in $\mathcal{P}$. -/
theorem closedSetIdealOfIdeal_comap_supportIdeal_le (A : Subring C(X, ℝ))
    (P : TopologicalSpace.ClosedSetIdeal X) :
    closedSetIdealOfIdeal ((ContinuousMap.supportIdeal P).comap A.subtype) ≤ P := by
  rintro E ⟨hE, f, hf, hsub⟩
  rw [Ideal.mem_comap, ContinuousMap.mem_supportIdeal_iff] at hf
  exact P.subset_mem hf hE hsub

end ClosedSetIdealOfIdeal

/-! ### 2. Topological duality and contraction formula for $z^\circ$-ideals (Theorem 7.1) -/

section Theorem71

variable {X : Type*} [TopologicalSpace X]

/-- Topological duality between cozero-set closures and zero-set interiors:
$\overline{X \setminus Z(g)} \subseteq \overline{X \setminus Z(f)}$ if and only if
$\mathrm{int}(Z(f)) \subseteq \mathrm{int}(Z(g))$. -/
theorem closure_compl_zeroSet_subset_iff_interior_zeroSet_subset {f g : C(X, ℝ)} :
    closure g.zeroSetᶜ ⊆ closure f.zeroSetᶜ ↔ interior f.zeroSet ⊆ interior g.zeroSet := by
  rw [← Set.compl_subset_compl, ← interior_compl, ← interior_compl, compl_compl, compl_compl]

namespace IsCountableIntermediateRing

variable [ZeroDimensionalSpace X] {A : Subring C(X, ℝ)} [hA : IsCountableIntermediateRing A]

/-- On a zero-dimensional space $X$, for every ideal of closed sets $\mathcal{P} \in \Omega(X)$,
the contracted support ideal $C_{\mathcal{P}}(X) \cap A$ is a $z^\circ$-ideal in
$A \in \Sigma_c(X)$. -/
theorem isZZeroIdeal_comap_supportIdeal (P : TopologicalSpace.ClosedSetIdeal X) :
    ((ContinuousMap.supportIdeal P).comap A.subtype).IsZZeroIdeal := by
  rw [Ideal.isZZeroIdeal_iff_minimalPrimeInter_le]
  intro f hf g hg_min
  rw [Ideal.mem_comap, ContinuousMap.mem_supportIdeal_iff] at hf ⊢
  have hint : interior f.1.zeroSet ⊆ interior g.1.zeroSet :=
    mem_minimalPrimeInter_iff_interior_zeroSet_subset.mp hg_min
  have hcl : closure g.1.zeroSetᶜ ⊆ closure f.1.zeroSetᶜ :=
    closure_compl_zeroSet_subset_iff_interior_zeroSet_subset.mpr hint
  exact P.subset_mem hf isClosed_closure hcl

/-- On a zero-dimensional space $X$, every $z^\circ$-ideal $I$ of an intermediate ring
$A \in \Sigma_c(X)$ satisfies the explicit contraction formula
$I = C_{\mathcal{P}_I^{A_c}}(X) \cap A$. -/
theorem eq_comap_supportIdeal_closedSetIdealOfIdeal_of_isZZeroIdeal {I : Ideal A}
    (hI : I.IsZZeroIdeal) :
    I = (ContinuousMap.supportIdeal (closedSetIdealOfIdeal I)).comap A.subtype := by
  refine le_antisymm (subset_comap_supportIdeal_closedSetIdealOfIdeal I) fun g hg ↦ ?_
  rw [Ideal.mem_comap, ContinuousMap.mem_supportIdeal_iff, mem_closedSetIdealOfIdeal_iff] at hg
  obtain ⟨_, f, hfI, hcl⟩ := hg
  have hint : interior f.1.zeroSet ⊆ interior g.1.zeroSet :=
    closure_compl_zeroSet_subset_iff_interior_zeroSet_subset.mp hcl
  have hg_min : g ∈ Ideal.minimalPrimeInter f :=
    mem_minimalPrimeInter_iff_interior_zeroSet_subset.mpr hint
  exact Ideal.isZZeroIdeal_iff_minimalPrimeInter_le.mp hI f hfI hg_min

/-- **Characterization of $z^\circ$-ideals in $\Sigma_c(X)$**: on a zero-dimensional space $X$,
an ideal $I$ of $A \in \Sigma_c(X)$ is a $z^\circ$-ideal if and only if there exists an ideal of
closed sets $\mathcal{P} \in \Omega(X)$ such that $I = C_{\mathcal{P}}(X) \cap A$. -/
theorem isZZeroIdeal_iff_exists_eq_comap_supportIdeal {I : Ideal A} :
    I.IsZZeroIdeal ↔
      ∃ P : TopologicalSpace.ClosedSetIdeal X, I = (ContinuousMap.supportIdeal P).comap A.subtype :=
  ⟨fun hI ↦ ⟨closedSetIdealOfIdeal I,
      eq_comap_supportIdeal_closedSetIdealOfIdeal_of_isZZeroIdeal hI⟩,
    fun ⟨P, hP⟩ ↦ hP ▸ isZZeroIdeal_comap_supportIdeal P⟩

/-- Equivalence with the explicit formula $I = C_{\mathcal{P}_I^{A_c}}(X) \cap A$ for
$z^\circ$-ideals in $A \in \Sigma_c(X)$ on a zero-dimensional space $X$. -/
theorem isZZeroIdeal_iff_eq_comap_supportIdeal_closedSetIdealOfIdeal {I : Ideal A} :
    I.IsZZeroIdeal ↔
      I = (ContinuousMap.supportIdeal (closedSetIdealOfIdeal I)).comap A.subtype :=
  ⟨eq_comap_supportIdeal_closedSetIdealOfIdeal_of_isZZeroIdeal,
    fun hI ↦ hI ▸ isZZeroIdeal_comap_supportIdeal (closedSetIdealOfIdeal I)⟩

end IsCountableIntermediateRing

end Theorem71

/-! ### 3. Contractions of $z^\circ$-ideals from $C(X, \mathbb{R})$ (Remark 7.2) -/

section Remark72

variable {X : Type*} [TopologicalSpace X]

private lemma isReduced_continuousMap_real : IsReduced C(X, ℝ) :=
  ⟨fun _ ⟨n, hn⟩ ↦ ContinuousMap.ext fun x ↦
    eq_zero_of_pow_eq_zero (n := n) (DFunLike.congr_fun hn x)⟩

/-- On a completely regular space $X$, for $f, g \in C(X, \mathbb{R})$, every annihilator of $f$
in $C(X, \mathbb{R})$ annihilates $g$ if and only if
$\mathrm{int}(Z(f)) \subseteq \mathrm{int}(Z(g))$. -/
theorem forall_mul_eq_zero_iff_interior_zeroSet_subset_real [CompletelyRegularSpace X]
    {f g : C(X, ℝ)} :
    (∀ r : C(X, ℝ), r * f = 0 → r * g = 0) ↔ interior f.zeroSet ⊆ interior g.zeroSet := by
  refine ⟨fun hann ↦ ?_, fun hsub r hrf ↦ ?_⟩
  · refine interior_maximal (fun x hx ↦ ?_) isOpen_interior
    obtain ⟨r, _, hrx, _, hr_zero⟩ :=
      ContinuousMap.exists_mem_eq_one_cozeroSet_subset isOpen_interior hx
    have hrf : r * f = 0 := ContinuousMap.ext fun y ↦ by
      change r y * f y = 0
      by_cases hy : y ∈ interior f.zeroSet
      · simp [show f y = 0 from interior_subset hy]
      · simp [hr_zero y hy]
    have hrg0 : r x * g x = 0 := DFunLike.congr_fun (hann r hrf) x
    rw [hrx, one_mul] at hrg0
    exact hrg0
  · ext x
    change r x * g x = 0
    by_cases hrx : r x = 0
    · rw [hrx, zero_mul]
    · have hsub_f : {y : X | r y ≠ 0} ⊆ f.zeroSet := fun y hy ↦ by
        have hmul : r y * f y = 0 := DFunLike.congr_fun hrf y
        exact (mul_eq_zero.mp hmul).resolve_left hy
      have hx_int : x ∈ interior f.zeroSet :=
        interior_maximal hsub_f (isOpen_ne.preimage r.continuous) hrx
      have hgx : g x = 0 := interior_subset (hsub hx_int)
      rw [hgx, mul_zero]

/-- On a completely regular space $X$, $g \in C(X, \mathbb{R})$ lies in the intersection $P_f$ of
all minimal prime ideals of $C(X, \mathbb{R})$ containing $f$ if and only if
$\overline{X \setminus Z(g)} \subseteq \overline{X \setminus Z(f)}$. -/
theorem mem_minimalPrimeInter_real_iff_closure_compl_zeroSet_subset [CompletelyRegularSpace X]
    {f g : C(X, ℝ)} :
    g ∈ Ideal.minimalPrimeInter f ↔ closure g.zeroSetᶜ ⊆ closure f.zeroSetᶜ := by
  have : IsReduced C(X, ℝ) := isReduced_continuousMap_real
  rw [Ideal.mem_minimalPrimeInter_iff_annihilator_le,
    forall_mul_eq_zero_iff_interior_zeroSet_subset_real,
    closure_compl_zeroSet_subset_iff_interior_zeroSet_subset]

/-- On a completely regular (in particular zero-dimensional $T_0$) space $X$, for every ideal of
closed sets $\mathcal{P} \in \Omega(X)$, the support ideal $C_{\mathcal{P}}(X)$ is a
$z^\circ$-ideal of $C(X, \mathbb{R})$. -/
theorem isZZeroIdeal_supportIdeal_real [CompletelyRegularSpace X]
    (P : TopologicalSpace.ClosedSetIdeal X) :
    (ContinuousMap.supportIdeal P).IsZZeroIdeal := by
  rw [Ideal.isZZeroIdeal_iff_minimalPrimeInter_le]
  intro f hf g hg_min
  rw [ContinuousMap.mem_supportIdeal_iff] at hf ⊢
  have hcl : closure g.zeroSetᶜ ⊆ closure f.zeroSetᶜ :=
    mem_minimalPrimeInter_real_iff_closure_compl_zeroSet_subset.mp hg_min
  exact P.subset_mem hf isClosed_closure hcl

namespace IsCountableIntermediateRing

variable {A : Subring C(X, ℝ)} [hA : IsCountableIntermediateRing A]

/-- On a zero-dimensional space $X$, the contraction $J \cap A$ of any $z^\circ$-ideal $J$ of
$C(X, \mathbb{R})$ to an intermediate ring $A \in \Sigma_c(X)$ is a $z^\circ$-ideal of $A$. -/
theorem isZZeroIdeal_comap_subtype [ZeroDimensionalSpace X] {J : Ideal C(X, ℝ)}
    (hJ : J.IsZZeroIdeal) : (J.comap A.subtype).IsZZeroIdeal := by
  have : IsReduced C(X, ℝ) := isReduced_continuousMap_real
  rw [Ideal.isZZeroIdeal_iff_minimalPrimeInter_le]
  intro f hf g hg_min
  have hint : interior f.1.zeroSet ⊆ interior g.1.zeroSet :=
    mem_minimalPrimeInter_iff_interior_zeroSet_subset.mp hg_min
  refine Ideal.isZZeroIdeal_iff_annihilator_le.mp hJ hf fun r hrf ↦ ?_
  ext x
  change r x * g.1 x = 0
  by_cases hrx : r x = 0
  · rw [hrx, zero_mul]
  · have hsub_f : {y : X | r y ≠ 0} ⊆ f.1.zeroSet := fun y hy ↦ by
      have hmul : r y * f.1 y = 0 := DFunLike.congr_fun hrf y
      exact (mul_eq_zero.mp hmul).resolve_left hy
    have hx_int : x ∈ interior f.1.zeroSet :=
      interior_maximal hsub_f (isOpen_ne.preimage r.continuous) hrx
    have hgx : g.1 x = 0 := interior_subset (hint hx_int)
    rw [hgx, mul_zero]

/-- **Contraction characterization of $z^\circ$-ideals**: on a zero-dimensional $T_0$ space $X$,
an ideal $I$ of an intermediate ring $A \in \Sigma_c(X)$ is a $z^\circ$-ideal in $A$ if and only
if $I = J \cap A$ for some $z^\circ$-ideal $J$ of $C(X, \mathbb{R})$. -/
theorem isZZeroIdeal_iff_exists_isZZeroIdeal_comap [ZeroDimensionalSpace X] [T0Space X]
    {I : Ideal A} :
    I.IsZZeroIdeal ↔ ∃ J : Ideal C(X, ℝ), J.IsZZeroIdeal ∧ I = J.comap A.subtype := by
  refine ⟨fun hI ↦ ?_, fun ⟨J, hJ, hI⟩ ↦ hI ▸ isZZeroIdeal_comap_subtype hJ⟩
  exact ⟨ContinuousMap.supportIdeal (closedSetIdealOfIdeal I),
    isZZeroIdeal_supportIdeal_real (closedSetIdealOfIdeal I),
    eq_comap_supportIdeal_closedSetIdealOfIdeal_of_isZZeroIdeal hI⟩

end IsCountableIntermediateRing

end Remark72

/-! ### 4. Concrete non-vacuity witnesses on $\mathbb{N}$ -/

section NatWitness

/-- The ideal of closed subsets of $X$ not containing a given point $x \in X$. -/
def closedSetIdealAvoidPoint {X : Type*} [TopologicalSpace X] (x : X) :
    TopologicalSpace.ClosedSetIdeal X where
  carrier := {E : Set X | IsClosed E ∧ x ∉ E}
  isClosed_of_mem' _ h := h.1
  empty_mem' := ⟨isClosed_empty, Set.notMem_empty x⟩
  union_mem' _ _ h₁ h₂ := ⟨h₁.1.union h₂.1, fun hx ↦ hx.elim h₁.2 h₂.2⟩
  subset_mem' _ _ h₁ hE₂ hsub := ⟨hE₂, fun hx ↦ h₁.2 (hsub hx)⟩

@[simp, grind =]
theorem mem_closedSetIdealAvoidPoint_iff {X : Type*} [TopologicalSpace X] {x : X} {E : Set X} :
    E ∈ closedSetIdealAvoidPoint x ↔ IsClosed E ∧ x ∉ E :=
  Iff.rfl

/-- On $\mathbb{N}$, for every subring $A \le C(\mathbb{N}, \mathbb{R})$ and $n \in \mathbb{N}$,
the fixed maximal ideal $M_n^A$ equals the contraction $C_{\mathcal{P}_n}(\mathbb{N}) \cap A$,
where $\mathcal{P}_n$ is the ideal of subsets of $\mathbb{N}$ avoiding $n$. -/
theorem fixedMaximalIdeal_eq_comap_supportIdeal_nat (A : Subring C(ℕ, ℝ)) (n : ℕ) :
    ContinuousMap.fixedMaximalIdeal A n =
      (ContinuousMap.supportIdeal (closedSetIdealAvoidPoint n)).comap A.subtype := by
  ext f
  simp only [ContinuousMap.mem_fixedMaximalIdeal_iff, Ideal.mem_comap,
    ContinuousMap.mem_supportIdeal_iff, mem_closedSetIdealAvoidPoint_iff, isClosed_discrete,
    true_and, closure_discrete, Set.mem_compl_iff, ContinuousMap.mem_zeroSet_iff, not_not]
  rfl

/-- Non-vacuity witness on $\mathbb{N}$: for every $n \in \mathbb{N}$, the fixed maximal ideal
$M_n^{C_c(\mathbb{N})}$ is a proper maximal $z^\circ$-ideal of $C_c(\mathbb{N})$ realized
explicitly as $C_{\mathcal{P}_n}(\mathbb{N}) \cap C_c(\mathbb{N})$ and as the contraction of the
$z^\circ$-ideal $C_{\mathcal{P}_n}(\mathbb{N})$ of $C(\mathbb{N}, \mathbb{R})$. -/
theorem fixedMaximalIdeal_countableRangeSubring_nat_witness (n : ℕ) :
    (ContinuousMap.fixedMaximalIdeal (countableRangeSubring ℕ) n).IsMaximal ∧
      (ContinuousMap.fixedMaximalIdeal (countableRangeSubring ℕ) n).IsZZeroIdeal ∧
      ContinuousMap.fixedMaximalIdeal (countableRangeSubring ℕ) n =
        (ContinuousMap.supportIdeal (closedSetIdealAvoidPoint n)).comap
          (countableRangeSubring ℕ).subtype ∧
      ∃ J : Ideal C(ℕ, ℝ), J.IsZZeroIdeal ∧
        ContinuousMap.fixedMaximalIdeal (countableRangeSubring ℕ) n =
          J.comap (countableRangeSubring ℕ).subtype := by
  have hmax : (ContinuousMap.fixedMaximalIdeal (countableRangeSubring ℕ) n).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun r ↦
      ⟨⟨ContinuousMap.const ℕ r, const_mem_countableRangeSubring r⟩, rfl⟩
  exact ⟨hmax, forall_isMaximal_isZZeroIdeal_countableRangeSubring_nat _ hmax,
    fixedMaximalIdeal_eq_comap_supportIdeal_nat (countableRangeSubring ℕ) n,
    ContinuousMap.supportIdeal (closedSetIdealAvoidPoint n),
    isZZeroIdeal_supportIdeal_real (closedSetIdealAvoidPoint n),
    fixedMaximalIdeal_eq_comap_supportIdeal_nat (countableRangeSubring ℕ) n⟩

/-- On $\mathbb{N}$, the zero ideal $\bot$ of any subring $A \le C(\mathbb{N}, \mathbb{R})$ equals
the contraction $C_\bot(\mathbb{N}) \cap A$. -/
theorem bot_eq_comap_supportIdeal_nat (A : Subring C(ℕ, ℝ)) :
    (⊥ : Ideal A) =
      (ContinuousMap.supportIdeal (⊥ : TopologicalSpace.ClosedSetIdeal ℕ)).comap A.subtype := by
  rw [ContinuousMap.supportIdeal_bot]
  ext f
  rw [Ideal.mem_bot, Ideal.mem_comap, Ideal.mem_bot, Subtype.ext_iff]
  rfl

end NatWitness

end Papers.arxiv_1912_01826
