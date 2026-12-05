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
public import Papers.arxiv_1912_01826.Defs

/-!
# Noetherian and Artinian Subrings of $C_c(X)$

Formalization of chain conditions (ascending and descending chains of two-sided ideals) on
countable-range support and vanishing subrings of $C(X, \mathbb{R})$ for zero-dimensional
Hausdorff spaces $X$:

1. **Countable-range support and vanishing subrings**:
   - `countableSupportSubring P`: $C_{\mathcal{P}}(X) \cap C_c(X)$,
   - `countableVanishingSubring P`: $C_\infty^{\mathcal{P}}(X) \cap C_c(X)$,
   - `countableBoundedSupportSubring P`: $C_{\mathcal{P}}(X) \cap C_c^*(X)$,
   - `countableBoundedVanishingSubring P`: $C_\infty^{\mathcal{P}}(X) \cap C_c^*(X)$,
   together with their inclusion lattice and the equality
   $C_\infty(X) \cap C_c^*(X) = C_\infty(X) \cap C_c(X)$ for the compact closed-set ideal.
2. **Ideals in finite direct products**: characterization `ideal_pi_eq_pi` of every ideal of a
   finite direct product $\prod_{i \in \iota} R_i$ of commutative rings as a product ideal
   `Ideal.pi J`.
3. **Cozero basis characterization of local $\mathcal{P}$ spaces**: five-way `List.TFAE`
   equivalence `isLocallyIn_tfae_zeroSet_basis` relating `TopologicalSpace.IsLocallyIn P` on a
   zero-dimensional Hausdorff space $X$ to the cozero sets of each of the four subrings forming a
   topological basis of $X$.
4. **Noetherian and Artinian dichotomy**: five-way `List.TFAE` equivalence
   `countableSupportSubring_noetherian_tfae` showing that for a zero-dimensional Hausdorff locally
   $\mathcal{P}$ space $X$, two-sided Noetherianness and two-sided Artinianness of
   $C_{\mathcal{P}}(X) \cap C_c(X)$ and $C_\infty^{\mathcal{P}}(X) \cap C_c(X)$ are each
   equivalent to `Finite X`.
5. **Intermediate subring consequences**: basis equivalences for rings between
   $C_{\mathcal{P}}(X) \cap C_c(X)$ and $C_\infty^{\mathcal{P}}(X) \cap C_c(X)$ or between
   $C_{\mathcal{P}}(X) \cap C_c^*(X)$ and $C_{\mathcal{P}}(X) \cap C_c(X)$, failure of both
   Noetherianness and Artinianness for all such intermediate subrings when $X$ is infinite, and
   specialization to $C_K(X) \cap C_c(X) \le R \le C_\infty(X) \cap C_c^*(X)$ and all
   $A \in \Sigma_c(X)$.

## Main declarations

- `countableSupportSubring`, `countableVanishingSubring`,
  `countableBoundedSupportSubring`, `countableBoundedVanishingSubring`,
  `countableSupportSubring_le_countableVanishingSubring`,
  `countableBoundedSupportSubring_le_countableSupportSubring`,
  `countableBoundedVanishingSubring_le_countableVanishingSubring`,
  `countableBoundedSupportSubring_le_countableBoundedVanishingSubring`,
  `countableBoundedVanishingSubring_compact_eq_countableVanishingSubring_compact`.
- `ideal_pi_eq_pi`.
- `isLocallyIn_tfae_zeroSet_basis`.
- `countableSupportSubring_noetherian_tfae`.
- `isLocallyIn_iff_isTopologicalBasis_of_between_vanishing`,
  `isLocallyIn_iff_isTopologicalBasis_of_between_bounded`.
- `not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between_vanishing`,
  `not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between_bounded`.
- `not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_compact_between`,
  `IsCountableIntermediateRing.not_isNoetherianRing_and_not_isArtinianRing`.

## Source correspondence

Source paper: `arXiv:1912.01826v1` (*Rings and subrings of continuous functions with countable
range*, by S. K. Acharyya, R. Bharati, and A. Deb Ray), Section 6 (lines 452–522):

- Lemma 6.2 (`\label{l-6.2}`): `ideal_pi_eq_pi`.
- Theorem 6.3 (`\label{t-6.3}`): `isLocallyIn_tfae_zeroSet_basis`.
- Theorem 6.4 (`\label{t-6.4}`): `countableSupportSubring_noetherian_tfae`.
- Remark 6.5 (`\label{r-6.5}`):
  `isLocallyIn_iff_isTopologicalBasis_of_between_vanishing`,
  `isLocallyIn_iff_isTopologicalBasis_of_between_bounded`.
- Theorem 6.6 (`\label{t-6.6}`):
  `not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between_vanishing`,
  `not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between_bounded`.
- Theorem 6.7 (`\label{t-6.7}`):
  `not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_compact_between`,
  `IsCountableIntermediateRing.not_isNoetherianRing_and_not_isArtinianRing`.
-/

@[expose] public section

namespace Papers.arxiv_1912_01826

open Filter Set Topology

/-! ### 1. Countable-range support and vanishing subrings -/

section CountableSupportAndVanishingSubrings

variable {X : Type*} [TopologicalSpace X]

variable (P : TopologicalSpace.ClosedSetIdeal X) in
/-- The non-unital subring $C_{\mathcal{P}}(X) \cap C_c(X) \le C(X, \mathbb{R})$ of
countable-range continuous functions whose topological support lies in $\mathcal{P}$. -/
def countableSupportSubring : NonUnitalSubring C(X, ℝ) where
  carrier :=
    (ContinuousMap.supportIdeal P : Set C(X, ℝ)) ∩ (countableRangeSubring X : Set C(X, ℝ))
  mul_mem' {_ _} ha hb :=
    ⟨(ContinuousMap.supportIdeal P).mul_mem_left _ hb.1,
      (countableRangeSubring X).mul_mem ha.2 hb.2⟩
  zero_mem' := ⟨(ContinuousMap.supportIdeal P).zero_mem, (countableRangeSubring X).zero_mem⟩
  add_mem' ha hb :=
    ⟨(ContinuousMap.supportIdeal P).add_mem ha.1 hb.1,
      (countableRangeSubring X).add_mem ha.2 hb.2⟩
  neg_mem' ha :=
    ⟨(ContinuousMap.supportIdeal P).neg_mem ha.1, (countableRangeSubring X).neg_mem ha.2⟩

variable (P : TopologicalSpace.ClosedSetIdeal X) in
lemma countableSupportSubring_def :
    (countableSupportSubring P : Set C(X, ℝ)) =
      (ContinuousMap.supportIdeal P : Set C(X, ℝ)) ∩ (countableRangeSubring X : Set C(X, ℝ)) := rfl

@[simp, grind =] theorem mem_countableSupportSubring_iff
    {P : TopologicalSpace.ClosedSetIdeal X} {f : C(X, ℝ)} :
    f ∈ countableSupportSubring P ↔
      f ∈ ContinuousMap.supportIdeal P ∧ f ∈ countableRangeSubring X := Iff.rfl

variable (P : TopologicalSpace.ClosedSetIdeal X) in
/-- The non-unital subring $C_\infty^{\mathcal{P}}(X) \cap C_c(X) \le C(X, \mathbb{R})$ of
countable-range continuous functions vanishing at infinity with respect to $\mathcal{P}$. -/
def countableVanishingSubring : NonUnitalSubring C(X, ℝ) :=
  ContinuousMap.vanishingSubring P ⊓ (countableRangeSubring X).toNonUnitalSubring

variable (P : TopologicalSpace.ClosedSetIdeal X) in
lemma countableVanishingSubring_def :
    countableVanishingSubring P =
      ContinuousMap.vanishingSubring P ⊓ (countableRangeSubring X).toNonUnitalSubring := rfl

@[simp, grind =] theorem mem_countableVanishingSubring_iff
    {P : TopologicalSpace.ClosedSetIdeal X} {f : C(X, ℝ)} :
    f ∈ countableVanishingSubring P ↔
      f ∈ ContinuousMap.vanishingSubring P ∧ f ∈ countableRangeSubring X := Iff.rfl

variable (P : TopologicalSpace.ClosedSetIdeal X) in
/-- The non-unital subring $C_{\mathcal{P}}(X) \cap C_c^*(X) \le C(X, \mathbb{R})$ of bounded
countable-range continuous functions whose topological support lies in $\mathcal{P}$. -/
def countableBoundedSupportSubring : NonUnitalSubring C(X, ℝ) where
  carrier :=
    (ContinuousMap.supportIdeal P : Set C(X, ℝ)) ∩ (countableBoundedSubring X : Set C(X, ℝ))
  mul_mem' {_ _} ha hb :=
    ⟨(ContinuousMap.supportIdeal P).mul_mem_left _ hb.1,
      (countableBoundedSubring X).mul_mem ha.2 hb.2⟩
  zero_mem' := ⟨(ContinuousMap.supportIdeal P).zero_mem, (countableBoundedSubring X).zero_mem⟩
  add_mem' ha hb :=
    ⟨(ContinuousMap.supportIdeal P).add_mem ha.1 hb.1,
      (countableBoundedSubring X).add_mem ha.2 hb.2⟩
  neg_mem' ha :=
    ⟨(ContinuousMap.supportIdeal P).neg_mem ha.1, (countableBoundedSubring X).neg_mem ha.2⟩

variable (P : TopologicalSpace.ClosedSetIdeal X) in
lemma countableBoundedSupportSubring_def :
    (countableBoundedSupportSubring P : Set C(X, ℝ)) =
      (ContinuousMap.supportIdeal P : Set C(X, ℝ)) ∩
        (countableBoundedSubring X : Set C(X, ℝ)) := rfl

@[simp, grind =] theorem mem_countableBoundedSupportSubring_iff
    {P : TopologicalSpace.ClosedSetIdeal X} {f : C(X, ℝ)} :
    f ∈ countableBoundedSupportSubring P ↔
      f ∈ ContinuousMap.supportIdeal P ∧ f ∈ countableBoundedSubring X := Iff.rfl

variable (P : TopologicalSpace.ClosedSetIdeal X) in
/-- The non-unital subring $C_\infty^{\mathcal{P}}(X) \cap C_c^*(X) \le C(X, \mathbb{R})$ of bounded
countable-range continuous functions vanishing at infinity with respect to $\mathcal{P}$. -/
def countableBoundedVanishingSubring : NonUnitalSubring C(X, ℝ) :=
  ContinuousMap.vanishingSubring P ⊓ (countableBoundedSubring X).toNonUnitalSubring

variable (P : TopologicalSpace.ClosedSetIdeal X) in
lemma countableBoundedVanishingSubring_def :
    countableBoundedVanishingSubring P =
      ContinuousMap.vanishingSubring P ⊓ (countableBoundedSubring X).toNonUnitalSubring := rfl

@[simp, grind =] theorem mem_countableBoundedVanishingSubring_iff
    {P : TopologicalSpace.ClosedSetIdeal X} {f : C(X, ℝ)} :
    f ∈ countableBoundedVanishingSubring P ↔
      f ∈ ContinuousMap.vanishingSubring P ∧ f ∈ countableBoundedSubring X := Iff.rfl

/-- Inclusion $C_{\mathcal{P}}(X) \cap C_c(X) \le C_\infty^{\mathcal{P}}(X) \cap C_c(X)$. -/
theorem countableSupportSubring_le_countableVanishingSubring
    (P : TopologicalSpace.ClosedSetIdeal X) :
    countableSupportSubring P ≤ countableVanishingSubring P := fun _ hf ↦
  ⟨ContinuousMap.mem_vanishingSubring_of_mem_supportIdeal hf.1, hf.2⟩

/-- Inclusion $C_{\mathcal{P}}(X) \cap C_c^*(X) \le C_{\mathcal{P}}(X) \cap C_c(X)$. -/
theorem countableBoundedSupportSubring_le_countableSupportSubring
    (P : TopologicalSpace.ClosedSetIdeal X) :
    countableBoundedSupportSubring P ≤ countableSupportSubring P := fun _ hf ↦
  ⟨hf.1, countableBoundedSubring_le_countableRangeSubring X hf.2⟩

/-- Inclusion $C_\infty^{\mathcal{P}}(X) \cap C_c^*(X) \le
C_\infty^{\mathcal{P}}(X) \cap C_c(X)$. -/
theorem countableBoundedVanishingSubring_le_countableVanishingSubring
    (P : TopologicalSpace.ClosedSetIdeal X) :
    countableBoundedVanishingSubring P ≤ countableVanishingSubring P := fun _ hf ↦
  ⟨hf.1, countableBoundedSubring_le_countableRangeSubring X hf.2⟩

/-- Inclusion $C_{\mathcal{P}}(X) \cap C_c^*(X) \le
C_\infty^{\mathcal{P}}(X) \cap C_c^*(X)$. -/
theorem countableBoundedSupportSubring_le_countableBoundedVanishingSubring
    (P : TopologicalSpace.ClosedSetIdeal X) :
    countableBoundedSupportSubring P ≤ countableBoundedVanishingSubring P := fun _ hf ↦
  ⟨ContinuousMap.mem_vanishingSubring_of_mem_supportIdeal hf.1, hf.2⟩

variable (X) in
/-- Every function in $C_\infty(X) \cap C_c(X)$ is automatically bounded, so
$C_\infty(X) \cap C_c^*(X) = C_\infty(X) \cap C_c(X)$. -/
theorem countableBoundedVanishingSubring_compact_eq_countableVanishingSubring_compact :
    countableBoundedVanishingSubring (TopologicalSpace.ClosedSetIdeal.compact X) =
      countableVanishingSubring (TopologicalSpace.ClosedSetIdeal.compact X) := by
  refine le_antisymm (countableBoundedVanishingSubring_le_countableVanishingSubring _) fun f hf ↦ ?_
  refine ⟨hf.1, hf.2, ContinuousMap.mem_boundedSubring_iff_isBounded_range.mpr ?_⟩
  have hK : IsCompact {x : X | (1 : ℝ) ≤ |f x|} :=
    (ContinuousMap.mem_vanishingSubring_iff.mp hf.1 1 zero_lt_one).2
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (hK.image f.continuous).isBounded
  refine Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mpr ⟨max M 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_cases hx : (1 : ℝ) ≤ |f x|
  · have hd : dist (f x) 0 ≤ M := Metric.mem_closedBall.mp (hM ⟨x, hx, rfl⟩)
    rw [Real.dist_eq, sub_zero] at hd
    exact hd.trans (le_max_left M 1)
  · exact (not_le.mp hx).le.trans (le_max_right M 1)

end CountableSupportAndVanishingSubrings

/-! ### 2. Ideals in finite direct products -/

section FiniteProductIdeals

/-- Every ideal $I$ of a finite direct product $\prod_{i \in \iota} R_i$ of commutative rings has
the product form $\prod_{i \in \iota} J_i$ (`Ideal.pi J`) for a family of ideals
$J_i \trianglelefteq R_i$. -/
theorem ideal_pi_eq_pi {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    (I : Ideal (∀ i, R i)) : ∃ J : ∀ i, Ideal (R i), I = Ideal.pi J :=
  ⟨Ideal.piOrderIso I, (Ideal.piOrderIso.symm_apply_apply I).symm⟩

end FiniteProductIdeals

/-! ### 3. Cozero bases and Noetherian/Artinian chain conditions -/

private lemma isTopologicalBasis_of_subset {X : Type*} [TopologicalSpace X]
    {B₁ B₂ : Set (Set X)} (hB₁ : TopologicalSpace.IsTopologicalBasis B₁) (hsub : B₁ ⊆ B₂)
    (hopen : ∀ U ∈ B₂, IsOpen U) : TopologicalSpace.IsTopologicalBasis B₂ :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hopen fun x O hxO hOo ↦ by
    obtain ⟨V, hVB₁, hxV, hVO⟩ := hB₁.exists_subset_of_mem_open hxO hOo
    exact ⟨V, hsub hVB₁, hxV, hVO⟩

private lemma exists_pairwise_disjoint_isOpen_of_infinite {X : Type*} [TopologicalSpace X]
    [T2Space X] [Infinite X] :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, (U n).Nonempty) ∧
      Pairwise (fun m n ↦ Disjoint (U m) (U n)) := by
  classical
  have hsplit : ∀ {V : Set X}, IsOpen V → V.Infinite →
      ∃ U V' : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧ IsOpen V' ∧ V'.Infinite ∧ V' ⊆ V ∧
        Disjoint U V' := by
    intro V hVo hVinf
    obtain ⟨a, haV⟩ := hVinf.nonempty
    obtain ⟨b, hbV, hba⟩ := (hVinf.sdiff (Set.finite_singleton a)).nonempty
    obtain ⟨W₁, W₂, hW₁o, hW₂o, haW₁, hbW₂, hWdisj⟩ := t2_separation (Ne.symm hba)
    let A : Set X := V ∩ W₁
    have hAB : Disjoint A (V ∩ W₂) := hWdisj.mono Set.inter_subset_right Set.inter_subset_right
    by_cases hAinf : A.Infinite
    · exact ⟨V ∩ W₂, A, hVo.inter hW₂o, ⟨b, hbV, hbW₂⟩, Set.inter_subset_left, hVo.inter hW₁o,
        hAinf, Set.inter_subset_left, hAB.symm⟩
    · have hAfin : A.Finite := Set.not_infinite.mp hAinf
      exact ⟨A, V \ A, hVo.inter hW₁o, ⟨a, haV, haW₁⟩, Set.inter_subset_left,
        hVo.sdiff hAfin.isClosed, hVinf.sdiff hAfin, Set.sdiff_subset, disjoint_sdiff_self_right⟩
  let State : Type _ := {V : Set X // IsOpen V ∧ V.Infinite}
  let step (st : State) :
      {p : Set X × Set X // IsOpen p.1 ∧ p.1.Nonempty ∧ p.1 ⊆ st.1 ∧ IsOpen p.2 ∧
        p.2.Infinite ∧ p.2 ⊆ st.1 ∧ Disjoint p.1 p.2} :=
    let h := hsplit st.2.1 st.2.2
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      Classical.choose_spec (Classical.choose_spec h)⟩
  let recState : ℕ → State :=
    Nat.rec ⟨Set.univ, isOpen_univ, Set.infinite_univ⟩ fun _ st ↦
      ⟨(step st).1.2, (step st).2.2.2.2.1, (step st).2.2.2.2.2.1⟩
  let U : ℕ → Set X := fun n ↦ (step (recState n)).1.1
  have hrec_anti : Antitone (fun n ↦ (recState n).1) :=
    antitone_nat_of_succ_le fun n ↦ (step (recState n)).2.2.2.2.2.2.1
  refine ⟨U, fun n ↦ (step (recState n)).2.1, fun n ↦ (step (recState n)).2.2.1, ?_⟩
  have hlt : ∀ {m n : ℕ}, m < n → Disjoint (U m) (U n) := fun {m n} hmn ↦
    (step (recState m)).2.2.2.2.2.2.2.mono_right
      ((step (recState n)).2.2.2.1.trans (hrec_anti (Nat.succ_le_of_lt hmn)))
  exact fun m n hmn ↦ (lt_or_gt_of_ne hmn).elim hlt fun h ↦ (hlt h).symm

private def vanishingOnIdeal {X : Type*} [TopologicalSpace X] (S : NonUnitalSubring C(X, ℝ))
    (x : ℕ → X) (P : ℕ → Prop) : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {g : S | ∀ m, P m → (g : C(X, ℝ)) (x m) = 0} (fun _ _ ↦ rfl)
    (fun {g₁ g₂} h₁ h₂ m hm ↦ by
      change (g₁ : C(X, ℝ)) (x m) + (g₂ : C(X, ℝ)) (x m) = 0; rw [h₁ m hm, h₂ m hm, add_zero])
    (fun {g} hg m hm ↦ by change -((g : C(X, ℝ)) (x m)) = 0; rw [hg m hm, neg_zero])
    (fun {g₁ g₂} h₂ m hm ↦ by
      change (g₁ : C(X, ℝ)) (x m) * (g₂ : C(X, ℝ)) (x m) = 0; rw [h₂ m hm, mul_zero])
    (fun {g₁ g₂} h₁ m hm ↦ by
      change (g₁ : C(X, ℝ)) (x m) * (g₂ : C(X, ℝ)) (x m) = 0; rw [h₁ m hm, zero_mul])

private lemma not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between
    {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X] [T2Space X] [Infinite X]
    {P : TopologicalSpace.ClosedSetIdeal X} (hloc : TopologicalSpace.IsLocallyIn P)
    {R S : NonUnitalSubring C(X, ℝ)}
    (hlo : countableBoundedSupportSubring P ≤ R) (hhi : R ≤ S) :
    ¬ Ring.IsTwoSidedNoetherian R ∧ ¬ Ring.IsTwoSidedArtinian R := by
  obtain ⟨U, hUo, hUne, hUdisj⟩ := exists_pairwise_disjoint_isOpen_of_infinite (X := X)
  choose x hxU using hUne
  choose W hWo hxW hWcl using fun n ↦ hloc (x n)
  choose f hf_bdd hfx hf_out _ using fun n ↦
    exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isOpen
      ((hUo n).inter (hWo n)) ⟨hxU n, hxW n⟩
  have hf_supp : ∀ n, (f n).zeroSetᶜ ⊆ U n ∩ W n := fun n y hy ↦ by
    by_contra hyV; exact hy (hf_out n y hyV)
  have hfR : ∀ n, f n ∈ R := fun n ↦ hlo
    ⟨P.subset_mem (hWcl n) isClosed_closure
      (closure_mono ((hf_supp n).trans Set.inter_subset_right)), hf_bdd n⟩
  have hf0 : ∀ m n, m ≠ n → f n (x m) = 0 := fun m n hmn ↦
    hf_out n (x m) fun h ↦ Set.disjoint_left.mp (hUdisj hmn) (hxU m) h.1
  let ι : R →ₙ+* S := NonUnitalSubring.inclusion hhi
  let fR : ℕ → R := fun n ↦ ⟨f n, hfR n⟩
  refine ⟨fun hnoeth ↦ ?_, fun hart ↦ ?_⟩
  · let ascS : ℕ → TwoSidedIdeal S := fun n ↦ vanishingOnIdeal S x (fun m ↦ n ≤ m)
    let asc : ℕ → TwoSidedIdeal R := fun n ↦ (ascS n).comap ι
    have hasc : Monotone asc := fun m n hmn ↦
      TwoSidedIdeal.comap_le_comap ι fun g hg k hk ↦ by
        rw [sub_zero]
        exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ g).mp hg k (hmn.trans hk)
    obtain ⟨n, hn⟩ := (Ring.isTwoSidedNoetherian_iff_monotone_stabilizes.mp hnoeth) asc hasc
    have hfn_mem : fR n ∈ asc (n + 1) := by
      rw [TwoSidedIdeal.mem_comap]
      exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun m hm ↦ hf0 m n (Nat.ne_of_gt hm)
    rw [← hn (n + 1) (Nat.le_succ n), TwoSidedIdeal.mem_comap] at hfn_mem
    exact one_ne_zero ((hfx n).symm.trans
      ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hfn_mem n le_rfl))
  · let descS : ℕ → TwoSidedIdeal S := fun n ↦ vanishingOnIdeal S x (fun m ↦ m < n)
    let desc : ℕ → TwoSidedIdeal R := fun n ↦ (descS n).comap ι
    have hdesc : Antitone desc := fun m n hmn ↦
      TwoSidedIdeal.comap_le_comap ι fun g hg k hk ↦ by
        rw [sub_zero]
        exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ g).mp hg k (hk.trans_le hmn)
    obtain ⟨n, hn⟩ := (Ring.isTwoSidedArtinian_iff_antitone_stabilizes.mp hart) desc hdesc
    have hfn_mem : fR n ∈ desc n := by
      rw [TwoSidedIdeal.mem_comap]
      exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun m hm ↦ hf0 m n (Nat.ne_of_lt hm)
    rw [hn (n + 1) (Nat.le_succ n), TwoSidedIdeal.mem_comap] at hfn_mem
    exact one_ne_zero ((hfx n).symm.trans
      ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hfn_mem n (Nat.lt_succ_self n)))

private def nonUnitalRingEquivPiRealOfTop {X : Type*} [TopologicalSpace X] [T1Space X] [Finite X]
    {R : NonUnitalSubring C(X, ℝ)} (hR : ∀ f : C(X, ℝ), f ∈ R) : R ≃+* (X → ℝ) :=
  have : DiscreteTopology X := Finite.instDiscreteTopology
  { toFun := fun g x ↦ (g : C(X, ℝ)) x
    invFun := fun f ↦ ⟨⟨f, continuous_of_discreteTopology⟩, hR _⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

section ZeroDimensionalBasis

variable {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X]

/-- For a zero-dimensional space $X$ and an ideal of closed sets $\mathcal{P}$, local
$\mathcal{P}$-ness of $X$ is equivalent to the cozero sets of each of the four subrings
$C_{\mathcal{P}}(X) \cap C_c(X)$, $C_\infty^{\mathcal{P}}(X) \cap C_c(X)$,
$C_{\mathcal{P}}(X) \cap C_c^*(X)$, and $C_\infty^{\mathcal{P}}(X) \cap C_c^*(X)$ forming a
topological basis of $X$. -/
theorem isLocallyIn_tfae_zeroSet_basis (P : TopologicalSpace.ClosedSetIdeal X) :
    List.TFAE [
      TopologicalSpace.IsLocallyIn P,
      TopologicalSpace.IsTopologicalBasis
        {U : Set X | ∃ f ∈ countableSupportSubring P, f.zeroSetᶜ = U},
      TopologicalSpace.IsTopologicalBasis
        {U : Set X | ∃ f ∈ countableVanishingSubring P, f.zeroSetᶜ = U},
      TopologicalSpace.IsTopologicalBasis
        {U : Set X | ∃ f ∈ countableBoundedSupportSubring P, f.zeroSetᶜ = U},
      TopologicalSpace.IsTopologicalBasis
        {U : Set X | ∃ f ∈ countableBoundedVanishingSubring P, f.zeroSetᶜ = U}
    ] := by
  tfae_have 1 → 4 := fun hloc ↦ by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨f, _, rfl⟩; exact f.isClosed_zeroSet.isOpen_compl) fun x U hxU hUo ↦ ?_
    obtain ⟨W, hWo, hxW, hWcl⟩ := hloc x
    obtain ⟨V, hVc, hxV, hVsub⟩ := exists_isClopen_mem_of_isOpen (hUo.inter hWo) ⟨hxU, hxW⟩
    obtain ⟨f, hf_bdd, _, _, _, hfZ⟩ :=
      exists_mem_countableBoundedSubring_eq_one_eq_zero_of_isClopen hVc
    have hfV : f.zeroSetᶜ = V := by rw [hfZ, compl_compl]
    have hfP : f ∈ ContinuousMap.supportIdeal P := by
      rw [ContinuousMap.mem_supportIdeal_iff, hfV, hVc.isClosed.closure_eq]
      exact P.subset_mem hWcl hVc.isClosed
        ((hVsub.trans Set.inter_subset_right).trans subset_closure)
    exact ⟨V, ⟨f, ⟨hfP, hf_bdd⟩, hfV⟩, hxV, hVsub.trans Set.inter_subset_left⟩
  tfae_have 4 → 2 := fun h4 ↦
    isTopologicalBasis_of_subset h4
      (by
        rintro _ ⟨f, hf, rfl⟩
        exact ⟨f, countableBoundedSupportSubring_le_countableSupportSubring P hf, rfl⟩)
      (by rintro _ ⟨f, _, rfl⟩; exact f.isClosed_zeroSet.isOpen_compl)
  tfae_have 4 → 5 := fun h4 ↦
    isTopologicalBasis_of_subset h4
      (by
        rintro _ ⟨f, hf, rfl⟩
        exact ⟨f, countableBoundedSupportSubring_le_countableBoundedVanishingSubring P hf, rfl⟩)
      (by rintro _ ⟨f, _, rfl⟩; exact f.isClosed_zeroSet.isOpen_compl)
  tfae_have 2 → 3 := fun h2 ↦
    isTopologicalBasis_of_subset h2
      (by
        rintro _ ⟨f, hf, rfl⟩
        exact ⟨f, countableSupportSubring_le_countableVanishingSubring P hf, rfl⟩)
      (by rintro _ ⟨f, _, rfl⟩; exact f.isClosed_zeroSet.isOpen_compl)
  tfae_have 5 → 3 := fun h5 ↦
    isTopologicalBasis_of_subset h5
      (by
        rintro _ ⟨f, hf, rfl⟩
        exact ⟨f, countableBoundedVanishingSubring_le_countableVanishingSubring P hf, rfl⟩)
      (by rintro _ ⟨f, _, rfl⟩; exact f.isClosed_zeroSet.isOpen_compl)
  tfae_have 3 → 1 := fun h3 x ↦ by
    obtain ⟨U, ⟨f, hf, rfl⟩, hxU, _⟩ := h3.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hfx_pos : 0 < |f x| := abs_pos.mpr hxU
    let ε : ℝ := |f x| / 2
    have hε : 0 < ε := half_pos hfx_pos
    let W : Set X := {y : X | ε < |f y|}
    refine ⟨W, isOpen_lt continuous_const f.continuous.abs, half_lt_self hfx_pos, ?_⟩
    exact P.subset_mem (hf.1 ε hε) isClosed_closure
      (closure_minimal (fun _ hy ↦ show ε ≤ |f _| from le_of_lt hy)
        (isClosed_le continuous_const f.continuous.abs))
  tfae_finish

/-- For any non-unital subring $R$ lying between $C_{\mathcal{P}}(X) \cap C_c(X)$ and
$C_\infty^{\mathcal{P}}(X) \cap C_c(X)$ on a zero-dimensional space $X$, $X$ is locally
$\mathcal{P}$ if and only if $\{X \setminus Z(f) \mid f \in R\}$ is a topological basis of $X$. -/
theorem isLocallyIn_iff_isTopologicalBasis_of_between_vanishing
    {P : TopologicalSpace.ClosedSetIdeal X} {R : NonUnitalSubring C(X, ℝ)}
    (hlo : countableSupportSubring P ≤ R) (hhi : R ≤ countableVanishingSubring P) :
    TopologicalSpace.IsLocallyIn P ↔
      TopologicalSpace.IsTopologicalBasis {U : Set X | ∃ f ∈ R, f.zeroSetᶜ = U} := by
  refine ⟨fun hloc ↦ ?_, fun hR ↦ ?_⟩
  · exact isTopologicalBasis_of_subset
      (((isLocallyIn_tfae_zeroSet_basis P).out 1 2 rfl rfl).mp hloc)
      (by rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hlo hf, rfl⟩)
      (by rintro _ ⟨f, _, rfl⟩; exact f.isClosed_zeroSet.isOpen_compl)
  · exact ((isLocallyIn_tfae_zeroSet_basis P).out 1 3 rfl rfl).mpr <|
      isTopologicalBasis_of_subset hR
        (by rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hhi hf, rfl⟩)
        (by rintro _ ⟨f, _, rfl⟩; exact f.isClosed_zeroSet.isOpen_compl)

/-- For any non-unital subring $R$ lying between $C_{\mathcal{P}}(X) \cap C_c^*(X)$ and
$C_{\mathcal{P}}(X) \cap C_c(X)$ on a zero-dimensional space $X$, $X$ is locally
$\mathcal{P}$ if and only if $\{X \setminus Z(f) \mid f \in R\}$ is a topological basis of $X$. -/
theorem isLocallyIn_iff_isTopologicalBasis_of_between_bounded
    {P : TopologicalSpace.ClosedSetIdeal X} {R : NonUnitalSubring C(X, ℝ)}
    (hlo : countableBoundedSupportSubring P ≤ R) (hhi : R ≤ countableSupportSubring P) :
    TopologicalSpace.IsLocallyIn P ↔
      TopologicalSpace.IsTopologicalBasis {U : Set X | ∃ f ∈ R, f.zeroSetᶜ = U} := by
  refine ⟨fun hloc ↦ ?_, fun hR ↦ ?_⟩
  · exact isTopologicalBasis_of_subset
      (((isLocallyIn_tfae_zeroSet_basis P).out 1 4 rfl rfl).mp hloc)
      (by rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hlo hf, rfl⟩)
      (by rintro _ ⟨f, _, rfl⟩; exact f.isClosed_zeroSet.isOpen_compl)
  · exact ((isLocallyIn_tfae_zeroSet_basis P).out 1 2 rfl rfl).mpr <|
      isTopologicalBasis_of_subset hR
        (by rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hhi hf, rfl⟩)
        (by rintro _ ⟨f, _, rfl⟩; exact f.isClosed_zeroSet.isOpen_compl)

end ZeroDimensionalBasis

section ZeroDimensionalNoetherian

variable {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X] [T2Space X]

/-- For a zero-dimensional Hausdorff space $X$ that is locally $\mathcal{P}$, two-sided
Noetherianness and two-sided Artinianness of $C_{\mathcal{P}}(X) \cap C_c(X)$ and
$C_\infty^{\mathcal{P}}(X) \cap C_c(X)$ are each equivalent to $X$ being finite. -/
theorem countableSupportSubring_noetherian_tfae
    {P : TopologicalSpace.ClosedSetIdeal X} (hloc : TopologicalSpace.IsLocallyIn P) :
    List.TFAE [
      Ring.IsTwoSidedNoetherian (countableSupportSubring P),
      Ring.IsTwoSidedArtinian (countableSupportSubring P),
      Ring.IsTwoSidedNoetherian (countableVanishingSubring P),
      Ring.IsTwoSidedArtinian (countableVanishingSubring P),
      Finite X
    ] := by
  have huniv_of_finite : Finite X → (Set.univ : Set X) ∈ P := fun _ ↦ by
    classical
    cases nonempty_fintype X
    rw [show (Set.univ : Set X) = ⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X) by ext; simp]
    refine P.biUnion_finset_mem Finset.univ fun x _ ↦ ?_
    obtain ⟨W, _, hxW, hWcl⟩ := hloc x
    exact P.subset_mem hWcl isClosed_singleton (Set.singleton_subset_iff.mpr (subset_closure hxW))
  have hfin_supp : Finite X → ∀ f : C(X, ℝ), f ∈ countableSupportSubring P := fun hfin f ↦
    ⟨(ContinuousMap.supportIdeal_eq_top_iff.mpr (huniv_of_finite hfin)) ▸ Submodule.mem_top,
      (Set.finite_range f).countable⟩
  have hfin_van : Finite X → ∀ f : C(X, ℝ), f ∈ countableVanishingSubring P := fun hfin f ↦
    ⟨(ContinuousMap.vanishingSubring_eq_top_iff.mpr (huniv_of_finite hfin)) ▸
      NonUnitalSubring.mem_top _, (Set.finite_range f).countable⟩
  tfae_have 1 → 5 := fun h ↦ by
    by_contra hinf
    have : Infinite X := not_finite_iff_infinite.mp hinf
    exact (not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between
      hloc (countableBoundedSupportSubring_le_countableSupportSubring P) le_rfl).1 h
  tfae_have 2 → 5 := fun h ↦ by
    by_contra hinf
    have : Infinite X := not_finite_iff_infinite.mp hinf
    exact (not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between
      hloc (countableBoundedSupportSubring_le_countableSupportSubring P) le_rfl).2 h
  tfae_have 3 → 5 := fun h ↦ by
    by_contra hinf
    have : Infinite X := not_finite_iff_infinite.mp hinf
    exact (not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between hloc
      ((countableBoundedSupportSubring_le_countableSupportSubring P).trans
        (countableSupportSubring_le_countableVanishingSubring P)) le_rfl).1 h
  tfae_have 4 → 5 := fun h ↦ by
    by_contra hinf
    have : Infinite X := not_finite_iff_infinite.mp hinf
    exact (not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between hloc
      ((countableBoundedSupportSubring_le_countableSupportSubring P).trans
        (countableSupportSubring_le_countableVanishingSubring P)) le_rfl).2 h
  tfae_have 5 → 1 := fun hfin ↦
    (nonUnitalRingEquivPiRealOfTop (hfin_supp hfin)).isTwoSidedNoetherian_iff.mpr
      Ring.isTwoSidedNoetherian_pi_field
  tfae_have 5 → 2 := fun hfin ↦
    (nonUnitalRingEquivPiRealOfTop (hfin_supp hfin)).isTwoSidedArtinian_iff.mpr
      Ring.isTwoSidedArtinian_pi_field
  tfae_have 5 → 3 := fun hfin ↦
    (nonUnitalRingEquivPiRealOfTop (hfin_van hfin)).isTwoSidedNoetherian_iff.mpr
      Ring.isTwoSidedNoetherian_pi_field
  tfae_have 5 → 4 := fun hfin ↦
    (nonUnitalRingEquivPiRealOfTop (hfin_van hfin)).isTwoSidedArtinian_iff.mpr
      Ring.isTwoSidedArtinian_pi_field
  tfae_finish

/-- If $X$ is an infinite zero-dimensional Hausdorff locally $\mathcal{P}$ space, no non-unital
subring $R$ between $C_{\mathcal{P}}(X) \cap C_c(X)$ and $C_\infty^{\mathcal{P}}(X) \cap C_c(X)$
is two-sided Noetherian or two-sided Artinian. -/
theorem not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between_vanishing
    [Infinite X] {P : TopologicalSpace.ClosedSetIdeal X} (hloc : TopologicalSpace.IsLocallyIn P)
    {R : NonUnitalSubring C(X, ℝ)}
    (hlo : countableSupportSubring P ≤ R) (hhi : R ≤ countableVanishingSubring P) :
    ¬ Ring.IsTwoSidedNoetherian R ∧ ¬ Ring.IsTwoSidedArtinian R :=
  not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between hloc
    ((countableBoundedSupportSubring_le_countableSupportSubring P).trans hlo) hhi

/-- If $X$ is an infinite zero-dimensional Hausdorff locally $\mathcal{P}$ space, no non-unital
subring $R$ between $C_{\mathcal{P}}(X) \cap C_c^*(X)$ and $C_{\mathcal{P}}(X) \cap C_c(X)$
is two-sided Noetherian or two-sided Artinian. -/
theorem not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between_bounded
    [Infinite X] {P : TopologicalSpace.ClosedSetIdeal X} (hloc : TopologicalSpace.IsLocallyIn P)
    {R : NonUnitalSubring C(X, ℝ)}
    (hlo : countableBoundedSupportSubring P ≤ R) (hhi : R ≤ countableSupportSubring P) :
    ¬ Ring.IsTwoSidedNoetherian R ∧ ¬ Ring.IsTwoSidedArtinian R :=
  not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between hloc hlo hhi

/-- If $X$ is an infinite locally compact zero-dimensional Hausdorff space, no non-unital subring
$R$ between $C_K(X) \cap C_c(X)$ and $C_\infty(X) \cap C_c^*(X)$ is two-sided Noetherian or
two-sided Artinian. -/
theorem not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_compact_between
    [LocallyCompactSpace X] [Infinite X] {R : NonUnitalSubring C(X, ℝ)}
    (hlo : countableSupportSubring (TopologicalSpace.ClosedSetIdeal.compact X) ≤ R)
    (hhi : R ≤ countableBoundedVanishingSubring (TopologicalSpace.ClosedSetIdeal.compact X)) :
    ¬ Ring.IsTwoSidedNoetherian R ∧ ¬ Ring.IsTwoSidedArtinian R :=
  not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between_vanishing
    (TopologicalSpace.isLocallyIn_compact_iff_locallyCompactSpace.mpr inferInstance) hlo
    (countableBoundedVanishingSubring_compact_eq_countableVanishingSubring_compact X ▸ hhi)

/-- For any infinite zero-dimensional Hausdorff space $X$, no countable-range intermediate ring
$A \in \Sigma_c(X)$ is a Noetherian ring or an Artinian ring. -/
theorem IsCountableIntermediateRing.not_isNoetherianRing_and_not_isArtinianRing
    [Infinite X] (A : Subring C(X, ℝ)) [hA : IsCountableIntermediateRing A] :
    ¬ IsNoetherianRing A ∧ ¬ IsArtinianRing A := by
  have hlo : countableBoundedSupportSubring (⊤ : TopologicalSpace.ClosedSetIdeal X) ≤
      A.toNonUnitalSubring := fun f hf ↦ hA.countableBoundedSubring_le hf.2
  have hhi : A.toNonUnitalSubring ≤
      countableSupportSubring (⊤ : TopologicalSpace.ClosedSetIdeal X) := fun f hf ↦
    ⟨ContinuousMap.supportIdeal_top (X := X) ▸ Submodule.mem_top, hA.le_countableRangeSubring hf⟩
  have hnot := not_isTwoSidedNoetherian_and_not_isTwoSidedArtinian_of_between_bounded
    (TopologicalSpace.isLocallyIn_top (X := X)) hlo hhi
  let e : A ≃+* A.toNonUnitalSubring :=
    ⟨⟨fun g ↦ ⟨g.1, g.2⟩, fun g ↦ ⟨g.1, g.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact ⟨fun hnoeth ↦ hnot.1 (e.isTwoSidedNoetherian_iff.mp
      (Ring.isTwoSidedNoetherian_iff_isNoetherianRing.mpr hnoeth)),
    fun hart ↦ hnot.2 (e.isTwoSidedArtinian_iff.mp
      (Ring.isTwoSidedArtinian_iff_isArtinianRing.mpr hart))⟩

end ZeroDimensionalNoetherian

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: $C_K(\mathrm{Fin}\ 2) \cap C_c(\mathrm{Fin}\ 2)$ is two-sided
Noetherian and two-sided Artinian. -/
theorem isTwoSidedNoetherian_and_isTwoSidedArtinian_countableSupport_compact_fin_two :
    Ring.IsTwoSidedNoetherian
      (countableSupportSubring (TopologicalSpace.ClosedSetIdeal.compact (Fin 2))) ∧
    Ring.IsTwoSidedArtinian
      (countableSupportSubring (TopologicalSpace.ClosedSetIdeal.compact (Fin 2))) := by
  have htfae := countableSupportSubring_noetherian_tfae
    (TopologicalSpace.isLocallyIn_compact_iff_locallyCompactSpace.mpr
      (inferInstance : LocallyCompactSpace (Fin 2)))
  exact ⟨(htfae.out 1 5 rfl rfl).mpr inferInstance, (htfae.out 2 5 rfl rfl).mpr inferInstance⟩

/-- Negative witness on $\mathbb{N}$: $C_c(\mathbb{N})$ is neither Noetherian nor Artinian. -/
theorem not_isNoetherianRing_and_not_isArtinianRing_countableRangeSubring_nat :
    ¬ IsNoetherianRing (countableRangeSubring ℕ) ∧
      ¬ IsArtinianRing (countableRangeSubring ℕ) :=
  IsCountableIntermediateRing.not_isNoetherianRing_and_not_isArtinianRing (countableRangeSubring ℕ)

/-- Negative witness on $\mathbb{N}$: $C_c^*(\mathbb{N})$ is neither Noetherian nor Artinian. -/
theorem not_isNoetherianRing_and_not_isArtinianRing_countableBoundedSubring_nat :
    ¬ IsNoetherianRing (countableBoundedSubring ℕ) ∧
      ¬ IsArtinianRing (countableBoundedSubring ℕ) :=
  IsCountableIntermediateRing.not_isNoetherianRing_and_not_isArtinianRing
    (countableBoundedSubring ℕ)

end Witnesses

end Papers.arxiv_1912_01826
