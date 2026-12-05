module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.Order.LowerUpperTopology
public import Papers.arxiv_1907_08762.PsNormal
public import Papers.arxiv_1907_08762.PsTychonoff

import Mathlib.Analysis.Real.Cardinality

/-!
# Separation and Independence Examples for $Ps$-Normal and $Ps$-Tychonoff Spaces (Section 3)

This module formalizes Examples 3.9, 3.11, and 3.12 from Section 3 of Sagarmoy Bag,
Ram Chandra Manna, and Sourav Kanti Patra, "$Ps$-normal and $Ps$-Tychonoff spaces",
`arXiv:1907.08762v1` (2019), establishing:
- a non-Hausdorff (hence non-Tychonoff) $Ps$-Tychonoff space on $\mathbb{R} \cup \{i, j\}$
  (Example 3.9);
- $(\mathbb{R}, \tau_{\mathrm{upper}})$ as a normal (hence $Ps$-normal) space that is neither
  $C$-Tychonoff nor $Ps$-Tychonoff (Example 3.11);
- the product $M = G \times H$ of $G = \{0, 1\}^{\omega_1}$ with its $\Sigma$-product subspace $H$
  of countably supported points as a Tychonoff (hence $Ps$-Tychonoff) space that is countably
  compact and non-normal, hence not $Ps$-normal (Example 3.12).

## Main declarations

- `Papers.arxiv_1907_08762.Example3_9Space`, `Papers.arxiv_1907_08762.example3_9Topology`,
  `Papers.arxiv_1907_08762.t1Space_example3_9`,
  `Papers.arxiv_1907_08762.not_t2Space_example3_9`,
  `Papers.arxiv_1907_08762.not_t35Space_example3_9`,
  `Papers.arxiv_1907_08762.finite_of_isPseudocompactSet_example3_9`,
  `Papers.arxiv_1907_08762.isPsTychonoff_example3_9`: Example 3.9.
- `Papers.arxiv_1907_08762.normalSpace_withUpperReal`,
  `Papers.arxiv_1907_08762.isPsNormal_withUpperReal`,
  `Papers.arxiv_1907_08762.not_isCTychonoff_withUpperReal`,
  `Papers.arxiv_1907_08762.not_isPsTychonoff_withUpperReal`: Example 3.11.
- `Papers.arxiv_1907_08762.Omega1`, `Papers.arxiv_1907_08762.Example3_12G`,
  `Papers.arxiv_1907_08762.Example3_12H`, `Papers.arxiv_1907_08762.Example3_12M`,
  `Papers.arxiv_1907_08762.t35Space_example3_12`,
  `Papers.arxiv_1907_08762.isPsTychonoff_example3_12`,
  `Papers.arxiv_1907_08762.countablyCompactSpace_example3_12`,
  `Papers.arxiv_1907_08762.not_normalSpace_example3_12`,
  `Papers.arxiv_1907_08762.not_isPsNormal_example3_12`: Example 3.12.

## Source correspondence

- `main.tex` (Section 3, lines 229–257):
  - Example 3.9 (`main.tex:229-239`): `Example3_9Space`, `example3_9Topology`,
    `t1Space_example3_9`, `not_t2Space_example3_9`, `not_t35Space_example3_9`,
    `finite_of_isPseudocompactSet_example3_9`, `isPsTychonoff_example3_9`.
  - Example 3.11 (`main.tex:251-253`): `normalSpace_withUpperReal`, `isPsNormal_withUpperReal`,
    `not_isCTychonoff_withUpperReal`, `not_isPsTychonoff_withUpperReal`.
  - Example 3.12 (`main.tex:255-257`): `Omega1`, `Example3_12G`, `Example3_12H`,
    `Example3_12M`, `t35Space_example3_12`, `isPsTychonoff_example3_12`,
    `countablyCompactSpace_example3_12`, `isPseudocompact_example3_12`,
    `not_normalSpace_example3_12`, `not_isPsNormal_example3_12`.

## Formalization Notes

- In Example 3.11 (`main.tex:252`), the source writes `\{(x,\infty): a \in \mathbb{R}\}` with a
  variable typo `x` for `a`; the intended upper topology on $\mathbb{R}$ is
  `Topology.WithUpper ℝ`.
- In Example 3.12 (`main.tex:255-257`), the source deduces `¬ IsPsNormal M` from `¬ IsCNormal M`
  (citing Example 4 of AlZahrani 2018); here `¬ IsPsNormal M` is proved directly from countable
  compactness (`countablyCompactSpace_example3_12`), non-normality (`not_normalSpace_example3_12`),
  and Theorem 2.5 (`not_isPsNormal_of_isPseudocompact_of_not_normalSpace`).
-/

@[expose] public section

namespace Papers.arxiv_1907_08762

open Filter Function Set Topology
open scoped Cardinal

/-! ### Example 3.9: Non-Hausdorff $Ps$-Tychonoff space $\mathbb{R} \cup \{i, j\}$ -/

section Example3_9

/-- Underlying set $\mathbb{R} \cup \{i, j\}$ for Example 3.9 (`main.tex:230`). -/
abbrev Example3_9Space : Type :=
  ℝ ⊕ Fin 2

/-- The distinguished point $i \notin \mathbb{R}$ in `Example3_9Space`. -/
def example3_9PtI : Example3_9Space :=
  Sum.inr 0

/-- The distinguished point $j \notin \mathbb{R}$ in `Example3_9Space`. -/
def example3_9PtJ : Example3_9Space :=
  Sum.inr 1

/-- Topology on $\mathbb{R} \cup \{i, j\}$ in which every point of $\mathbb{R}$ is isolated and
basic open neighborhoods of $i$ and $j$ have countable complement (`main.tex:230`). -/
@[instance_reducible]
def example3_9Topology : TopologicalSpace Example3_9Space where
  IsOpen U :=
    (example3_9PtI ∈ U → Uᶜ.Countable) ∧ (example3_9PtJ ∈ U → Uᶜ.Countable)
  isOpen_univ :=
    ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun hI ↦ ?_, fun hJ ↦ ?_⟩
    · rw [Set.compl_inter]
      exact (hU.1 hI.1).union (hV.1 hI.2)
    · rw [Set.compl_inter]
      exact (hU.2 hJ.1).union (hV.2 hJ.2)
  isOpen_sUnion S hS := by
    refine ⟨fun hI ↦ ?_, fun hJ ↦ ?_⟩
    · obtain ⟨U, hUS, hIU⟩ := mem_sUnion.mp hI
      exact (hS U hUS).1 hIU |>.mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS))
    · obtain ⟨U, hUS, hJU⟩ := mem_sUnion.mp hJ
      exact (hS U hUS).2 hJU |>.mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS))

/-- **Example 3.9** (`main.tex:230`): `(Example3_9Space, example3_9Topology)` is $T_1$. -/
theorem t1Space_example3_9 : @T1Space Example3_9Space example3_9Topology := by
  refine @T1Space.mk Example3_9Space example3_9Topology fun p ↦ ?_
  rw [← @isOpen_compl_iff Example3_9Space _ example3_9Topology]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    · rw [compl_compl]
      exact Set.countable_singleton p

/-- **Example 3.9** (`main.tex:230`): `(Example3_9Space, example3_9Topology)` is not Hausdorff
($T_2$), since $i$ and $j$ cannot be separated by disjoint open neighborhoods. -/
theorem not_t2Space_example3_9 : ¬ @T2Space Example3_9Space example3_9Topology := by
  intro hT2
  obtain ⟨U, V, hUo, hVo, hiU, hjV, hdisj⟩ :=
    @t2_separation Example3_9Space example3_9Topology hT2 example3_9PtI example3_9PtJ
      (by decide)
  have hUc : Uᶜ.Countable := hUo.1 hiU
  have hVc : Vᶜ.Countable := hVo.2 hjV
  have huniv_cnt : (Set.univ : Set Example3_9Space).Countable := by
    refine (hUc.union hVc).mono fun x _ ↦ ?_
    by_cases hxU : x ∈ U
    · exact Or.inr fun hxV ↦ Set.disjoint_left.mp hdisj hxU hxV
    · exact Or.inl hxU
  have hsub : (Sum.inl '' (Set.univ : Set ℝ) : Set Example3_9Space).Countable :=
    huniv_cnt.mono (Set.subset_univ _)
  have _ := hsub.to_subtype
  have _ : Countable ℝ :=
    Countable.of_equiv (↑(Sum.inl '' (Set.univ : Set ℝ) : Set Example3_9Space))
      ((Equiv.Set.image Sum.inl (Set.univ : Set ℝ) Sum.inl_injective).symm.trans
        (Equiv.Set.univ ℝ))
  exact Cardinal.not_countable_real Set.countable_univ

/-- **Example 3.9** (`main.tex:230`): `(Example3_9Space, example3_9Topology)` is not Tychonoff. -/
theorem not_t35Space_example3_9 : ¬ @T35Space Example3_9Space example3_9Topology := by
  intro hT35
  let _ : TopologicalSpace Example3_9Space := example3_9Topology
  have hT2 : @T2Space Example3_9Space example3_9Topology := by
    let _ := hT35
    exact inferInstance
  exact not_t2Space_example3_9 hT2

/-- **Example 3.9** (`main.tex:232-238`): Every pseudocompact subset of
`(Example3_9Space, example3_9Topology)` is finite. -/
theorem finite_of_isPseudocompactSet_example3_9 {A : Set Example3_9Space}
    (hA : @IsPseudocompactSet Example3_9Space example3_9Topology A) : A.Finite := by
  by_contra hA_inf
  rw [Set.not_finite] at hA_inf
  let A₀ : Set Example3_9Space := A \ {example3_9PtI, example3_9PtJ}
  have hA₀_inf : A₀.Infinite := hA_inf.sdiff (Set.toFinite _)
  have _ : Infinite A₀ := hA₀_inf.to_subtype
  let e := Infinite.natEmbedding A₀
  let a : ℕ → Example3_9Space := fun n ↦ (e n).1
  have haA : ∀ n : ℕ, a n ∈ A := fun n ↦ (e n).2.1
  have ha_neI : ∀ n : ℕ, a n ≠ example3_9PtI := fun n h ↦ (e n).2.2 (Or.inl h)
  have ha_neJ : ∀ n : ℕ, a n ≠ example3_9PtJ := fun n h ↦ (e n).2.2 (Or.inr h)
  have ha_inj : Function.Injective a := fun m n hmn ↦ e.injective (Subtype.ext hmn)
  classical
  let g : A → ℝ := fun p ↦
    if h : ∃ n : ℕ, a n = p.1 then Nat.cast (Classical.choose h) else 0
  let tA : TopologicalSpace A := TopologicalSpace.induced Subtype.val example3_9Topology
  have hg_cont : @Continuous A ℝ tA inferInstance g := by
    rw [@continuous_iff_continuousAt A ℝ tA inferInstance]
    intro p
    rcases hp : p.1 with r | k
    · let O : Set A := Subtype.val ⁻¹' {Sum.inl r}
      have hOo : @IsOpen A tA O := by
        refine ⟨{Sum.inl r}, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, rfl⟩
        · simp [example3_9PtI] at h
        · simp [example3_9PtJ] at h
      have hpO : p ∈ O := hp
      refine (@continuous_const A ℝ tA inferInstance (g p)).continuousAt.congr ?_
      filter_upwards [@IsOpen.mem_nhds A tA p O hOo hpO] with q hq
      have hqp : q = p := Subtype.ext (show q.1 = p.1 from hq.trans hp.symm)
      rw [hqp]
    · let B : Set Example3_9Space := Set.range a
      have hB_cnt : B.Countable := Set.countable_range a
      let O : Set A := Subtype.val ⁻¹' Bᶜ
      have hOo : @IsOpen A tA O := by
        refine ⟨Bᶜ, ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, rfl⟩ <;>
          · rw [compl_compl]
            exact hB_cnt
      have hpO : p ∈ O := by
        rintro ⟨n, hnp⟩
        fin_cases k
        · exact ha_neI n (hnp.trans hp)
        · exact ha_neJ n (hnp.trans hp)
      refine (@continuous_const A ℝ tA inferInstance (0 : ℝ)).continuousAt.congr ?_
      filter_upwards [@IsOpen.mem_nhds A tA p O hOo hpO] with q hq
      dsimp [g]
      split_ifs with hex
      · obtain ⟨n, hnq⟩ := hex
        exact absurd ⟨n, hnq⟩ hq
      · rfl
  have hpsA : @TopologicalSpace.IsPseudocompact A tA := hA
  obtain ⟨C, hC⟩ :=
    (@TopologicalSpace.IsPseudocompact.isBounded_range A tA hpsA ⟨g, hg_cont⟩).subset_closedBall
      (0 : ℝ)
  let N : ℕ := ⌈max C 0⌉₊ + 1
  have hmem : (N : ℝ) ∈ Set.range g := by
    refine ⟨⟨a N, haA N⟩, ?_⟩
    have hexN : ∃ n : ℕ, a n = a N := ⟨N, rfl⟩
    have hch : Classical.choose hexN = N := ha_inj (Classical.choose_spec hexN)
    simp [g, hexN, hch]
  have hle : (N : ℝ) ≤ C := by
    have hdist := Metric.mem_closedBall.mp (hC hmem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg N)] at hdist
    exact hdist
  have hlt : C < (N : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left C 0
    have h2 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil (max C 0)
    have h3 : (⌈max C 0⌉₊ : ℝ) < (N : ℝ) := by
      simp [N]
    linarith
  linarith

/-- **Example 3.9** (`main.tex:229-239`): `(Example3_9Space, example3_9Topology)` is $Ps$-Tychonoff
without being Tychonoff (or even Hausdorff). -/
theorem isPsTychonoff_example3_9 : @IsPsTychonoff Example3_9Space example3_9Topology :=
  @isPsTychonoff_of_t1Space_of_forall_isPseudocompactSet_finite
    Example3_9Space example3_9Topology t1Space_example3_9
    (fun K ↦ finite_of_isPseudocompactSet_example3_9 (A := K))

end Example3_9

/-! ### Example 3.11: $(\mathbb{R}, \tau_{\mathrm{upper}})$ is $Ps$-normal but not $Ps$-Tychonoff -/

section Example3_11

private lemma mem_of_isOpen_upper_of_le {S₀ : Set ℝ}
    (hUo : (Topology.upper ℝ).IsOpen S₀) {x y : ℝ} (hx : x ∈ S₀) (hxy : x ≤ y) : y ∈ S₀ := by
  induction hUo generalizing x y with
  | basic s hs =>
    rcases hs with ⟨a, rfl⟩
    exact fun hya ↦ hx (le_trans hxy hya)
  | univ => trivial
  | inter s t _ _ ihs iht => exact ⟨ihs hx.1 hxy, iht hx.2 hxy⟩
  | sUnion S _ ihS =>
    obtain ⟨s, hsS, hxs⟩ := hx
    exact ⟨s, hsS, ihS s hsS hxs hxy⟩

private lemma mem_of_isOpen_withUpper_of_le {U : Set (Topology.WithUpper ℝ)}
    (hUo : IsOpen U) {x y : Topology.WithUpper ℝ} (hxU : x ∈ U) (hxy : x ≤ y) : y ∈ U :=
  mem_of_isOpen_upper_of_le hUo hxU hxy

/-- **Example 3.11** (`main.tex:251-252`): $(\mathbb{R}, \tau_{\mathrm{upper}})$
(`Topology.WithUpper ℝ`) is a normal space. -/
theorem normalSpace_withUpperReal : NormalSpace (Topology.WithUpper ℝ) := by
  refine ⟨fun A B hAc hBc hAB ↦ ?_⟩
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · obtain ⟨a, haA⟩ := hA
      obtain ⟨b, hbB⟩ := hB
      let m : Topology.WithUpper ℝ := min a b
      have hmA : m ∈ A := by
        by_contra hm
        exact mem_of_isOpen_withUpper_of_le hAc.isOpen_compl hm (min_le_left a b) haA
      have hmB : m ∈ B := by
        by_contra hm
        exact mem_of_isOpen_withUpper_of_le hBc.isOpen_compl hm (min_le_right a b) hbB
      exact absurd (Set.disjoint_left.mp hAB hmA hmB) id
    · rw [Set.not_nonempty_iff_eq_empty] at hB
      rw [hB]
      exact SeparatedNhds.empty_right A
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    rw [hA]
    exact SeparatedNhds.empty_left B

/-- **Example 3.11** (`main.tex:252`): $(\mathbb{R}, \tau_{\mathrm{upper}})$ is $Ps$-normal. -/
theorem isPsNormal_withUpperReal : IsPsNormal (Topology.WithUpper ℝ) :=
  @isPsNormal_of_normalSpace (Topology.WithUpper ℝ) _ normalSpace_withUpperReal

/-- **Example 3.11** (`main.tex:252`, Example 4 of AlZahrani 2018):
$(\mathbb{R}, \tau_{\mathrm{upper}})$ is not $C$-Tychonoff (its compact two-point subspace
$\{0, 1\}$ is not $T_1$). -/
theorem not_isCTychonoff_withUpperReal : ¬ IsCTychonoff (Topology.WithUpper ℝ) := by
  rintro ⟨Y, tY, f, hT35, _, hcomp⟩
  let _ : TopologicalSpace Y := tY
  have _ : T35Space Y := hT35
  let p₀ : Topology.WithUpper ℝ := Topology.WithUpper.toUpper 0
  let p₁ : Topology.WithUpper ℝ := Topology.WithUpper.toUpper 1
  let K : Set (Topology.WithUpper ℝ) := {p₀, p₁}
  have hK_comp : IsCompact K := (Set.toFinite K).isCompact
  obtain ⟨hK, _⟩ := hcomp K hK_comp
  have hT1_K : T1Space K := {
    t1 := fun x ↦ hK.isInducing.isClosed_iff.mpr ⟨{hK x}, isClosed_singleton, by
      ext y
      simp [hK.injective.eq_iff]⟩
  }
  let x₀ : K := ⟨p₀, Or.inl rfl⟩
  let x₁ : K := ⟨p₁, Or.inr rfl⟩
  have hcl : IsClosed ({x₁} : Set K) := isClosed_singleton
  have hop : IsOpen ({x₁}ᶜ : Set K) := hcl.isOpen_compl
  obtain ⟨U, hUo, hU_eq⟩ := isOpen_induced_iff.mp hop
  have hx₀_mem : x₀ ∈ ({x₁}ᶜ : Set K) := by
    intro h_eq
    have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h_eq
    norm_num at h01
  have hp₀U : p₀ ∈ U := by
    rw [← hU_eq] at hx₀_mem
    exact hx₀_mem
  have hp₁U : p₁ ∈ U :=
    mem_of_isOpen_withUpper_of_le hUo hp₀U (Topology.WithUpper.toUpper_le_toUpper.mpr zero_le_one)
  have hx₁_mem : x₁ ∈ ({x₁}ᶜ : Set K) := by
    rw [← hU_eq]
    exact hp₁U
  exact hx₁_mem rfl

/-- **Example 3.11** (`main.tex:251-253`): $(\mathbb{R}, \tau_{\mathrm{upper}})$ is not
$Ps$-Tychonoff. -/
theorem not_isPsTychonoff_withUpperReal : ¬ IsPsTychonoff (Topology.WithUpper ℝ) :=
  fun h ↦ not_isCTychonoff_withUpperReal h.isCTychonoff

end Example3_11

/-! ### Example 3.12: $M = G \times H$ is $Ps$-Tychonoff but not $Ps$-normal -/

section Example3_12

/-- The ordinal index type $\omega_1$ (`(Cardinal.aleph.{0} 1).ord.ToType`) for Example 3.12
(`main.tex:256`). -/
abbrev Omega1 : Type :=
  (Cardinal.aleph.{0} 1).ord.ToType

private theorem not_countable_omega1 : ¬ (Set.univ : Set Omega1).Countable := by
  rw [Set.countable_univ_iff, ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, Cardinal.card_ord]
  exact not_le_of_gt (Cardinal.aleph0_lt_aleph_one)

/-- The Cantor cube $G = \prod_{\alpha \in \omega_1} \{0, 1\}$ (`main.tex:256`). -/
abbrev Example3_12G : Type :=
  Omega1 → Bool

/-- The $\Sigma$-product subspace $H \subseteq G$ consisting of points with at most countably
many non-zero coordinates (`main.tex:256`). -/
abbrev Example3_12H : Type :=
  {g : Example3_12G // {α : Omega1 | g α = true}.Countable}

/-- The product space $M = G \times H$ of Example 3.12 (`main.tex:256`). -/
abbrev Example3_12M : Type :=
  Example3_12G × Example3_12H

/-- **Example 3.12** (`main.tex:256`): $M = G \times H$ is a Tychonoff (`T35Space`) space. -/
theorem t35Space_example3_12 : T35Space Example3_12M := by
  have _ : T35Space Bool := inferInstance
  have _ : T35Space Example3_12G := inferInstance
  have _ : T35Space Example3_12H := inferInstance
  exact inferInstance

/-- **Example 3.12** (`main.tex:256`): $M = G \times H$ is $Ps$-Tychonoff. -/
theorem isPsTychonoff_example3_12 : IsPsTychonoff Example3_12M := by
  have _ : T35Space Example3_12M := t35Space_example3_12
  exact isPsTychonoff_of_t35Space

/-- The $\Sigma$-product $H$ is sequentially compact (and hence countably compact), since every
sequence in $H$ has countable combined support $S \subseteq \omega_1$ and therefore lies inside
a compact metrizable subcube $\{0, 1\}^S \subseteq H$. -/
theorem isSeqCompact_univ_example3_12H : IsSeqCompact (Set.univ : Set Example3_12H) := by
  intro u _
  let S : Set Omega1 := ⋃ n : ℕ, {α : Omega1 | (u n).1 α = true}
  have hS_cnt : S.Countable := Set.countable_iUnion fun n ↦ (u n).2
  have _ : Countable S := hS_cnt.to_subtype
  classical
  let extS : (S → Bool) → Example3_12H := fun φ ↦
    ⟨fun α ↦ if h : α ∈ S then φ ⟨α, h⟩ else false,
      hS_cnt.mono fun α hα ↦ by
        dsimp at hα
        split_ifs at hα with h
        exact h⟩
  have hextS_cont : Continuous extS := by
    refine Continuous.subtype_mk (continuous_pi fun α ↦ ?_) _
    by_cases h : α ∈ S
    · have h_eq : (fun φ : S → Bool ↦ (extS φ).1 α) = fun φ ↦ φ ⟨α, h⟩ := by
        ext φ
        dsimp [extS]
        split_ifs
        rfl
      rw [h_eq]
      exact continuous_apply (⟨α, h⟩ : S)
    · have h_eq : (fun φ : S → Bool ↦ (extS φ).1 α) = fun _ ↦ false := by
        ext φ
        dsimp [extS]
        split_ifs
        rfl
      rw [h_eq]
      exact continuous_const
  let ψ : ℕ → (S → Bool) := fun n s ↦ (u n).1 s.1
  have hu_eq : ∀ n : ℕ, extS (ψ n) = u n := by
    intro n
    apply Subtype.ext
    ext α
    dsimp [extS, ψ]
    split_ifs with h
    · rfl
    · symm
      by_contra htrue
      have htrue' : (u n).1 α = true := by
        cases hval : (u n).1 α <;> simp_all
      exact h (mem_iUnion.mpr ⟨n, htrue'⟩)
  obtain ⟨φ₀, _, φ, hφ_mono, hψ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (fun n : ℕ ↦ mem_univ (ψ n))
  refine ⟨extS φ₀, mem_univ _, φ, hφ_mono, ?_⟩
  have hcomp : u ∘ φ = extS ∘ (ψ ∘ φ) :=
    funext fun n ↦ (hu_eq (φ n)).symm
  rw [hcomp]
  exact hextS_cont.continuousAt.tendsto.comp hψ_tendsto

/-- **Example 3.12** (`main.tex:256`): $M = G \times H$ is countably compact, being the product of
the compact space $G = \{0, 1\}^{\omega_1}$ and the sequentially compact space $H$. -/
theorem countablyCompactSpace_example3_12 : CountablyCompactSpace Example3_12M := by
  refine ⟨isCountablyCompact_iff_seq_clusterPt.mpr fun w _ ↦ ?_⟩
  obtain ⟨h₀, _, φ, hφ_mono, hh_tendsto⟩ :=
    isSeqCompact_univ_example3_12H (fun n : ℕ ↦ mem_univ (w n).2)
  obtain ⟨g₀, _, hg_cl⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt (fun n ↦ (w (φ n)).1)
      (Eventually.of_forall fun _ ↦ mem_univ _)
  refine ⟨(g₀, h₀), mem_univ _, ?_⟩
  rw [mapClusterPt_iff_frequently]
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  have hfr : ∃ᶠ n in atTop, (w (φ n)).1 ∈ U := mapClusterPt_iff_frequently.mp hg_cl U hU
  have hev : ∀ᶠ n in atTop, (w (φ n)).2 ∈ V := hh_tendsto hV
  have hfr_sub : ∃ᶠ n in atTop, w (φ n) ∈ W :=
    (hfr.and_eventually hev).mono fun n ⟨hU', hV'⟩ ↦ hUV (Set.mk_mem_prod hU' hV')
  rw [Filter.frequently_atTop] at hfr_sub ⊢
  intro N
  obtain ⟨n, hnN, hnW⟩ := hfr_sub N
  exact ⟨φ n, le_trans hnN (hφ_mono.id_le n), hnW⟩

/-- **Example 3.12** (`main.tex:256`): $M = G \times H$ is pseudocompact. -/
theorem isPseudocompact_example3_12 : TopologicalSpace.IsPseudocompact Example3_12M := by
  have _ : CountablyCompactSpace Example3_12M := countablyCompactSpace_example3_12
  exact inferInstance

private lemma exists_finset_open_pi_bool {g : Example3_12G} {W : Set Example3_12G}
    (hWo : IsOpen W) (hgW : g ∈ W) :
    ∃ F : Finset Omega1, ∀ g' : Example3_12G, (∀ α ∈ F, g' α = g α) → g' ∈ W := by
  obtain ⟨I, u, hu, hIW⟩ := isOpen_pi_iff.mp hWo g hgW
  refine ⟨I, fun g' hg' ↦ hIW fun α hαI ↦ ?_⟩
  rw [hg' α hαI]
  exact (hu α hαI).2

private lemma exists_finset_open_prod_example3_12 {W : Set Example3_12M}
    (hWo : IsOpen W) {g : Example3_12G} {h : Example3_12H} (hgh : (g, h) ∈ W) :
    ∃ F : Finset Omega1, ∀ (g' : Example3_12G) (h' : Example3_12H),
      (∀ α ∈ F, g' α = g α) → (∀ α ∈ F, h'.1 α = h.1 α) → (g', h') ∈ W := by
  obtain ⟨U, V, hUo, hVo, hgU, hhV, hUV⟩ := isOpen_prod_iff.mp hWo g h hgh
  obtain ⟨F₁, hF₁⟩ := exists_finset_open_pi_bool hUo hgU
  obtain ⟨V', hV'o, rfl⟩ := isOpen_induced_iff.mp hVo
  obtain ⟨F₂, hF₂⟩ := exists_finset_open_pi_bool hV'o hhV
  classical
  refine ⟨F₁ ∪ F₂, fun g' h' hg' hh' ↦ hUV (Set.mk_mem_prod ?_ ?_)⟩
  · exact hF₁ g' fun α hα ↦ hg' α (Finset.mem_union_left _ hα)
  · exact hF₂ h'.1 fun α hα ↦ hh' α (Finset.mem_union_right _ hα)

/-- **Example 3.12** (`main.tex:256`, Stone's non-normality theorem): $M = G \times H$ is not
a normal space. -/
theorem not_normalSpace_example3_12 : ¬ NormalSpace Example3_12M := by
  intro hNorm
  classical
  let A : Set Example3_12M := {p | p.1 = p.2.1}
  let B : Set Example3_12M := {p | p.1 = fun _ ↦ true}
  have hAc : IsClosed A := isClosed_eq continuous_fst (continuous_subtype_val.comp continuous_snd)
  have hBc : IsClosed B := isClosed_singleton.preimage continuous_fst
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ⟨g, h⟩ hpA hpB
    have h1 : g = h.1 := hpA
    have h2 : g = fun _ ↦ true := hpB
    have huniv : {α : Omega1 | h.1 α = true} = Set.univ := by
      ext α
      simp [← h1, h2]
    exact not_countable_omega1 (huniv ▸ h.2)
  obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := normal_separation hAc hBc hAB
  have hexU : ∀ h : Example3_12H, ∃ F : Finset Omega1,
      ∀ (g' : Example3_12G) (h' : Example3_12H),
        (∀ α ∈ F, g' α = h.1 α) → (∀ α ∈ F, h'.1 α = h.1 α) → (g', h') ∈ U :=
    fun h ↦ exists_finset_open_prod_example3_12 hUo (hAU rfl)
  choose stepF hstepF using hexU
  let h₀ : Example3_12H := ⟨fun _ ↦ false, by simp⟩
  let seq : ℕ → Example3_12H × Finset Omega1 :=
    Nat.rec (h₀, stepF h₀) fun _ prev ↦
      let hnext : Example3_12H :=
        ⟨fun α ↦ decide (α ∈ prev.2),
          prev.2.countable_toSet.mono fun α hα ↦ by simpa using hα⟩
      (hnext, prev.2 ∪ stepF hnext)
  have hcum_mono : Monotone fun n ↦ (seq n).2 := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    dsimp [seq]
    exact Finset.subset_union_left
  have hstep_sub : ∀ n : ℕ, stepF (seq n).1 ⊆ (seq n).2 := by
    intro n
    cases n with
    | zero => exact Subset.rfl
    | succ k =>
      dsimp [seq]
      exact Finset.subset_union_right
  have hval_succ : ∀ (n : ℕ) (α : Omega1),
      (seq (n + 1)).1.1 α = true ↔ α ∈ (seq n).2 := by
    intro n α
    dsimp [seq]
    simp
  let S : Set Omega1 := ⋃ n : ℕ, ((seq n).2 : Set Omega1)
  have hS_cnt : S.Countable := Set.countable_iUnion fun n ↦ (seq n).2.countable_toSet
  let hInf : Example3_12H :=
    ⟨fun α ↦ decide (α ∈ S), hS_cnt.mono fun α hα ↦ by simpa using hα⟩
  obtain ⟨E, hE⟩ :=
    exists_finset_open_prod_example3_12 hVo (hBV (rfl : ((fun _ ↦ true), hInf) ∈ B))
  let idxOf : Omega1 → ℕ := fun α ↦
    if h : α ∈ S then Classical.choose (mem_iUnion.mp h) else 0
  let N : ℕ := E.sup idxOf
  have hN_agree : ∀ α ∈ E, (seq (N + 1)).1.1 α = hInf.1 α := by
    intro α hαE
    by_cases hαS : α ∈ S
    · have hk_le : idxOf α ≤ N := Finset.le_sup hαE
      have hα_k : α ∈ (seq (idxOf α)).2 := by
        simpa [idxOf, hαS] using Classical.choose_spec (mem_iUnion.mp hαS)
      have hα_N : α ∈ (seq N).2 := hcum_mono hk_le hα_k
      have h1 : (seq (N + 1)).1.1 α = true := (hval_succ N α).mpr hα_N
      have h2 : hInf.1 α = true := by simp [hInf, hαS]
      exact h1.trans h2.symm
    · have hα_notN : α ∉ (seq N).2 := fun hmem ↦ hαS (mem_iUnion.mpr ⟨N, hmem⟩)
      have h1 : (seq (N + 1)).1.1 α = false := by
        cases hval : (seq (N + 1)).1.1 α
        · rfl
        · exact absurd ((hval_succ N α).mp hval) hα_notN
      have h2 : hInf.1 α = false := by simp [hInf, hαS]
      exact h1.trans h2.symm
  let g : Example3_12G := fun α ↦
    if α ∈ stepF (seq (N + 1)).1 then (seq (N + 1)).1.1 α else true
  have hg_in_U : (g, (seq (N + 1)).1) ∈ U :=
    hstepF (seq (N + 1)).1 g (seq (N + 1)).1
      (fun α hα ↦ by
        dsimp [g]
        split_ifs
        rfl) (fun _ _ ↦ rfl)
  have hg_true_E : ∀ α ∈ E, g α = true := by
    intro α hαE
    dsimp [g]
    split_ifs with hαF
    · have hα_N1 : α ∈ (seq (N + 1)).2 := hstep_sub (N + 1) hαF
      have hαS : α ∈ S := mem_iUnion.mpr ⟨N + 1, hα_N1⟩
      have hhInf : hInf.1 α = true := by simp [hInf, hαS]
      exact (hN_agree α hαE).trans hhInf
    · rfl
  have hg_in_V : (g, (seq (N + 1)).1) ∈ V :=
    hE g (seq (N + 1)).1 hg_true_E hN_agree
  exact Set.disjoint_left.mp hUV hg_in_U hg_in_V

/-- **Example 3.12** (`main.tex:255-257`): $M = G \times H$ is not $Ps$-normal, demonstrating
together with `isPsTychonoff_example3_12` and Example 3.11 (`isPsNormal_withUpperReal`,
`not_isPsTychonoff_withUpperReal`) that $Ps$-normality and $Ps$-Tychonoffness are independent. -/
theorem not_isPsNormal_example3_12 : ¬ IsPsNormal Example3_12M :=
  not_isPsNormal_of_isPseudocompact_of_not_normalSpace
    isPseudocompact_example3_12 not_normalSpace_example3_12

end Example3_12

end Papers.arxiv_1907_08762
