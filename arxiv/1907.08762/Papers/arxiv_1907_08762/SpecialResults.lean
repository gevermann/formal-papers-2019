module

public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_1907_08762.Defs

import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

/-!
# Separation Results on $C$-Tychonoff and $C$-Normal Fréchet–Urysohn Spaces (Section 4)

This module formalizes all theorems and corollaries from Section 4 of Sagarmoy Bag,
Ram Chandra Manna, and Sourav Kanti Patra, "$Ps$-normal and $Ps$-Tychonoff spaces",
`arXiv:1907.08762v1` (2019).

## Main declarations

- `Papers.arxiv_1907_08762.IsCTychonoffWitness.continuous_of_frechetUrysohnSpace`,
  `Papers.arxiv_1907_08762.IsCNormalWitness.continuous_of_frechetUrysohnSpace`: continuity of
  $C$-Tychonoff and $C$-normal witnesses on Fréchet–Urysohn spaces (Theorem 5 of AlZahrani 2018,
  used in Theorems 4.1 and 4.3).
- `Papers.arxiv_1907_08762.exists_continuous_unitInterval_of_isCTychonoff_of_frechetUrysohnSpace`:
  separation of a point from a disjoint compact set by a continuous $[0, 1]$-valued function in
  any $C$-Tychonoff Fréchet–Urysohn space (Theorem 4.1).
- `Papers.arxiv_1907_08762.t25Space_of_isCTychonoff_of_frechetUrysohnSpace`: every $C$-Tychonoff
  Fréchet–Urysohn space is Urysohn ($T_{2\frac{1}{2}}$, Corollary 4.2 / Corollary 2 of AlZahrani
  2018).
- `Papers.arxiv_1907_08762.exists_continuous_unitInterval_of_isCNormal_of_frechetUrysohnSpace`:
  separation of two disjoint compact sets by a continuous $[0, 1]$-valued function in a $C$-normal
  Fréchet–Urysohn space admitting a Hausdorff $C$-normality witness (Theorem 4.3).

## Source correspondence

- `main.tex` (Section 4, lines 281–309):
  - Theorem 4.1 (`main.tex:283-289`):
    `exists_continuous_unitInterval_of_isCTychonoff_of_frechetUrysohnSpace`.
  - Corollary 4.2 (`main.tex:293-299`, Corollary 2 of AlZahrani 2018):
    `t25Space_of_isCTychonoff_of_frechetUrysohnSpace`.
  - Theorem 4.3 (`main.tex:302-308`):
    `exists_continuous_unitInterval_of_isCNormal_of_frechetUrysohnSpace`.

## Formalization Notes

- In the proof of Theorem 4.1 (`main.tex:288`), the source contains two typographical slips:
  "$C$-compact" for "$C$-Tychonoff", and "$f(x) \in f(A)$" for "$f(x) \notin f(A)$".
- In the proof of Corollary 4.2 (`main.tex:298`), the continuous separating function is introduced
  as $h : X \mapsto [0, 1]$ and then written $f(a) = 0, f(b) = 1$, and closed neighborhoods
  $\{f \le \frac{1}{3}\}$ and $\{f \ge \frac{1}{2}\}$ are used; formalized directly via the
  disjoint open neighborhoods $\{h < \frac{1}{3}\}$ and $\{h > \frac{1}{2}\}$ whose closures are
  disjoint (`T25Space`).
- In the first sentence of the proof of Theorem 4.3 (`main.tex:307`), the source writes "$A$ is
  $C$-normal and Frechet" as a typographical slip for "$X$ is $C$-normal and Frechet".
-/

public section

namespace Papers.arxiv_1907_08762

open Filter Function Set Topology
open scoped unitInterval

universe u v

section SpecialResults

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuity of a $C$-Tychonoff witness on a Fréchet–Urysohn space (Theorem 5 of AlZahrani 2018,
cited in `main.tex:288`). -/
theorem IsCTychonoffWitness.continuous_of_frechetUrysohnSpace [FrechetUrysohnSpace X]
    {f : X → Y} (hf : IsCTychonoffWitness f) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro F hF
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun x hx ↦ ?_) subset_closure
  obtain ⟨a, haF, ha_lim⟩ := mem_closure_iff_seq_limit.mp hx
  let K : Set X := insert x (Set.range a)
  have hK_comp : IsCompact K := ha_lim.isCompact_insert_range
  have hK_hom : IsHomeomorphOn f K := hf.2.2 K hK_comp
  have hf_lim : Tendsto (fun n ↦ f (a n)) atTop (𝓝 (f x)) :=
    (hK_hom.tendsto_iff (fun n ↦ Or.inr ⟨n, rfl⟩) (Or.inl rfl)).mpr ha_lim
  exact hF.mem_of_tendsto hf_lim (Eventually.of_forall haF)

/-- Continuity of a $C$-normal witness on a Fréchet–Urysohn space (`main.tex:307`). -/
theorem IsCNormalWitness.continuous_of_frechetUrysohnSpace [FrechetUrysohnSpace X]
    {f : X → Y} (hf : IsCNormalWitness f) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro F hF
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun x hx ↦ ?_) subset_closure
  obtain ⟨a, haF, ha_lim⟩ := mem_closure_iff_seq_limit.mp hx
  let K : Set X := insert x (Set.range a)
  have hK_comp : IsCompact K := ha_lim.isCompact_insert_range
  have hK_hom : IsHomeomorphOn f K := hf.2.2 K hK_comp
  have hf_lim : Tendsto (fun n ↦ f (a n)) atTop (𝓝 (f x)) :=
    (hK_hom.tendsto_iff (fun n ↦ Or.inr ⟨n, rfl⟩) (Or.inl rfl)).mpr ha_lim
  exact hF.mem_of_tendsto hf_lim (Eventually.of_forall haF)

/-- **Theorem 4.1** (`main.tex:283-289`): If $X$ is $C$-Tychonoff and Fréchet–Urysohn, then for
any compact set $A \subseteq X$ and $x \notin A$, there exists a continuous function
$h : X \to [0, 1]$ such that $h(x) = 0$ and $h(a) = 1$ for all $a \in A$. -/
theorem exists_continuous_unitInterval_of_isCTychonoff_of_frechetUrysohnSpace
    [FrechetUrysohnSpace X] (hX : IsCTychonoff X) {A : Set X} (hA : IsCompact A)
    {x : X} (hxA : x ∉ A) :
    ∃ h : C(X, I), h x = 0 ∧ ∀ a ∈ A, h a = 1 := by
  obtain ⟨Y, tY, f, htyc, hbij, hc⟩ := hX
  let _ : TopologicalSpace Y := tY
  have _ : T35Space Y := htyc
  have hf_cont : Continuous f :=
    IsCTychonoffWitness.continuous_of_frechetUrysohnSpace ⟨htyc, hbij, hc⟩
  have hfA_closed : IsClosed (f '' A) := (hA.image hf_cont).isClosed
  have hfx_not : f x ∉ f '' A := by
    rintro ⟨a, haA, hfa⟩
    exact hxA (hbij.1 hfa ▸ haA)
  obtain ⟨g, hg_cont, hgfx, hg_eq⟩ :=
    CompletelyRegularSpace.completely_regular (f x) (f '' A) hfA_closed hfx_not
  refine ⟨⟨g ∘ f, hg_cont.comp hf_cont⟩, hgfx, fun a haA ↦ hg_eq (mem_image_of_mem f haA)⟩

/-- **Corollary 4.2** (`main.tex:293-299`, Corollary 2 of AlZahrani 2018): Every $C$-Tychonoff
Fréchet–Urysohn space is Urysohn ($T_{2\frac{1}{2}}$, `T25Space`). -/
theorem t25Space_of_isCTychonoff_of_frechetUrysohnSpace
    [FrechetUrysohnSpace X] (hX : IsCTychonoff X) : T25Space X := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨h, hha, hhb⟩ :=
    exists_continuous_unitInterval_of_isCTychonoff_of_frechetUrysohnSpace
      hX isCompact_singleton (Set.mem_singleton_iff.not.mpr hab)
  have hhb1 : h b = 1 := hhb b rfl
  let val : X → ℝ := fun x ↦ (h x : ℝ)
  have hval_cont : Continuous val := continuous_subtype_val.comp h.continuous
  let U : Set X := {x | val x < 1 / 3}
  let V : Set X := {x | 1 / 2 < val x}
  have hUo : IsOpen U := isOpen_lt hval_cont continuous_const
  have hVo : IsOpen V := isOpen_lt continuous_const hval_cont
  have haU : a ∈ U := by
    change (h a : ℝ) < 1 / 3
    rw [hha]
    norm_num
  have hbV : b ∈ V := by
    change 1 / 2 < (h b : ℝ)
    rw [hhb1]
    norm_num
  have hdisj : Disjoint (closure U) (closure V) := by
    have hU_cl : closure U ⊆ {x | val x ≤ 1 / 3} :=
      closure_minimal (fun _ hx ↦ le_of_lt (show val _ < 1 / 3 from hx))
        (isClosed_le hval_cont continuous_const)
    have hV_cl : closure V ⊆ {x | 1 / 2 ≤ val x} :=
      closure_minimal (fun _ hx ↦ le_of_lt (show 1 / 2 < val _ from hx))
        (isClosed_le continuous_const hval_cont)
    rw [Set.disjoint_left]
    intro x hxU hxV
    have h1 : val x ≤ 1 / 3 := hU_cl hxU
    have h2 : 1 / 2 ≤ val x := hV_cl hxV
    linarith
  rw [Filter.disjoint_iff]
  refine ⟨closure U, Filter.mem_lift' (hUo.mem_nhds haU),
    closure V, Filter.mem_lift' (hVo.mem_nhds hbV), hdisj⟩

/-- **Theorem 4.3** (`main.tex:302-308`): Let $X$ be a $C$-normal Fréchet–Urysohn space and
$f : X \to Y$ a witness of $C$-normality of $X$. If $Y$ is Hausdorff ($T_2$), then for any two
disjoint compact sets $H, K \subseteq X$, there exists a continuous function $h : X \to [0, 1]$
such that $h(H) = \{0\}$ and $h(K) = \{1\}$. -/
theorem exists_continuous_unitInterval_of_isCNormal_of_frechetUrysohnSpace
    [FrechetUrysohnSpace X] [T2Space Y] {f : X → Y} (hf : IsCNormalWitness f)
    {H K : Set X} (hH : IsCompact H) (hK : IsCompact K) (hHK : Disjoint H K) :
    ∃ h : C(X, I), (∀ x ∈ H, h x = 0) ∧ (∀ x ∈ K, h x = 1) := by
  have _ : NormalSpace Y := hf.1
  have hf_cont : Continuous f := hf.continuous_of_frechetUrysohnSpace
  have hfH_closed : IsClosed (f '' H) := (hH.image hf_cont).isClosed
  have hfK_closed : IsClosed (f '' K) := (hK.image hf_cont).isClosed
  have hf_disj : Disjoint (f '' H) (f '' K) :=
    Set.disjoint_left.mpr fun _ ⟨x, hxH, hfx⟩ ⟨y, hyK, hfy⟩ ↦
      Set.disjoint_left.mp hHK hxH (hf.2.1.1 (hfx.trans hfy.symm) ▸ hyK)
  obtain ⟨⟨g, hg_cont⟩, hg0, hg1, hg_mem⟩ :=
    exists_continuous_zero_one_of_isClosed hfH_closed hfK_closed hf_disj
  let gI : Y → I := fun y ↦ ⟨g y, hg_mem y⟩
  have hgI_cont : Continuous gI := hg_cont.subtype_mk hg_mem
  refine ⟨⟨gI ∘ f, hgI_cont.comp hf_cont⟩,
    fun x hxH ↦ Subtype.ext (hg0 (mem_image_of_mem f hxH)),
    fun x hxK ↦ Subtype.ext (hg1 (mem_image_of_mem f hxK))⟩

end SpecialResults

end Papers.arxiv_1907_08762
