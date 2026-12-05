module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amouch, Otmane Benchiheb, "On
   recurrent sets of operators", arXiv:1907.05930 (v3), https://arxiv.org/abs/1907.05930.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_1907_05930.RecurrentVectors

import Mathlib.Topology.MetricSpace.Basic

/-!
# Recurrent Sets of Operators

This module formalizes Section 3 of Mohamed Amouch and Otmane Benchiheb,
*On recurrent sets of operators* (`arXiv:1907.05930v3`):

- Definition of a recurrent set of operators `IsRecurrentSet Γ` for
  $\Gamma \subseteq \mathcal{B}(X)$ and comparison with single-operator recurrence
  `IsSingleRecurrentOp T`.
- Preservation of set recurrence under quasi-similarity (`IsQuasiSimilarTo.isRecurrentSet`) and
  invariance under similarity (`IsSimilarTo.isRecurrentSet_iff`).
- Sequential and neighborhood characterizations (`isRecurrentSet_tfae`) and coordinate projection
  for finite direct sums (`isRecurrentSet_coord_of_directSumOps`).
- Equivalence between recurrence of $\Gamma$ and density of $\mathrm{Rec}(\Gamma)$ on any
  nontrivial complex Banach space (`isRecurrentSet_iff_dense_recurrentVectors`), together with the
  general complete-metric-space version (`isRecurrentContinuousSet_iff_dense`).
- Concrete $\ell^2(\mathbb{N})$ rank-1 projection counterexample (`rankOneProjZeroCLM`) admitting
  recurrent vectors without being recurrent, and invariance of set recurrence under unimodular
  multiplicative semigroup weights (`isRecurrentSet_unitCircleMulOps_iff`).

## Main declarations

- `Papers.arxiv_1907_05930.IsRecurrentSet`: recurrence of a subset
  $\Gamma \subseteq \mathcal{B}(X)$, requiring $T(U) \cap U \ne \emptyset$ for some $T \in \Gamma$
  for every nonempty open $U \subseteq X$.
- `Papers.arxiv_1907_05930.IsSingleRecurrentOp`,
  `Papers.arxiv_1907_05930.isSingleRecurrentOp_iff_isRecurrentSet_pow_pos`,
  `Papers.arxiv_1907_05930.isSingleRecurrentOp_iff_forall_nhds`,
  `Papers.arxiv_1907_05930.IsSingleRecurrentOp.denseRange`: single-operator recurrence, its
  characterization via $\{T^n : n \ge 1\}$ and the nonwandering neighborhood condition, and dense
  range.
- `Papers.arxiv_1907_05930.IsQuasiSimilarTo.isRecurrentSet`,
  `Papers.arxiv_1907_05930.IsSimilarTo.isRecurrentSet_iff`: preservation under quasi-similarity
  and equivalence under similarity.
- `Papers.arxiv_1907_05930.isRecurrentSet_tfae`: three-way equivalence between `IsRecurrentSet Γ`,
  approximating sequences $x_k \to x$ with $T_k x_k \to x$, and zero-neighborhood return
  conditions.
- `Papers.arxiv_1907_05930.isRecurrentSet_coord_of_directSumOps`: recurrence of each component
  $\Gamma_i$ when $\bigoplus_i \Gamma_i$ is recurrent.
- `Papers.arxiv_1907_05930.isRecurrentContinuousSet_iff_dense`,
  `Papers.arxiv_1907_05930.isRecurrentSet_iff_dense_recurrentVectors`: density characterization
  of recurrence on complete metric spaces and nontrivial complex Banach spaces.
- `Papers.arxiv_1907_05930.rankOneProjZeroCLM`,
  `Papers.arxiv_1907_05930.exists_nonempty_recurrentVectors_not_isRecurrentSet`: concrete
  $\ell^2(\mathbb{N})$ witness having recurrent vectors without being recurrent.
- `Papers.arxiv_1907_05930.isRecurrentSet_unitCircleMulOps_iff`: invariance of `IsRecurrentSet`
  under unimodular multiplicative semigroup weights.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1907.05930v3`), Section 3:

- Definition 3.1: `IsRecurrentSet`, `isRecurrentSet_iff`, `isRecurrentSet_iff_preimage`.
- Remark 3.2: `IsSingleRecurrentOp`, `isSingleRecurrentOp_iff_isRecurrentSet_pow_pos`,
  `isSingleRecurrentOp_iff_forall_nhds`, `isRecurrentSet_range_pow_nonneg`.
- Proposition 3.3 and Corollary 3.4: `IsQuasiSimilarTo.isRecurrentSet`,
  `IsSimilarTo.isRecurrentSet_iff`.
- Theorem 3.5: `isRecurrentSet_tfae`, `isRecurrentSet_iff_exists_tendsto`,
  `isRecurrentSet_iff_forall_nhds_zero`.
- Proposition 3.6: `isRecurrentSet_coord_of_directSumOps`.
- Theorem 3.7 and Remark 3.8: `isRecurrentContinuousSet_iff_dense`,
  `isRecurrentSet_of_dense_recurrentVectors`, `isRecurrentSet_iff_dense_recurrentVectors`.
- Example 3.9: `rankOneProjZeroCLM`, `IsSingleRecurrentOp.denseRange`,
  `single_zero_mem_recurrentSet_rankOneProjZeroCLM`, `not_denseRange_rankOneProjZeroCLM`,
  `not_isSingleRecurrentOp_rankOneProjZeroCLM`,
  `exists_nonempty_recurrentVectors_not_isRecurrentSet`.
- Proposition 3.10: `isRecurrentSet_unitCircleMulOps_iff`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for formalization notes on positive powers
$\{T^n : n \ge 1\}$ in Remark 3.2 and Example 3.9 and symmetric similarity in Corollary 3.4.
-/

public section

namespace Papers.arxiv_1907_05930

open Filter Topology

section RecurrentSetsDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A set $\Gamma \subseteq \mathcal{B}(X)$ is recurrent if for every nonempty open subset
$U \subseteq X$ there exists $T \in \Gamma$ such that $T(U) \cap U \ne \emptyset$. -/
@[expose] def IsRecurrentSet (Γ : Set (X →L[ℂ] X)) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ T ∈ Γ, (T '' U ∩ U).Nonempty

/-- Definitional equality for `IsRecurrentSet`. -/
lemma isRecurrentSet_def (Γ : Set (X →L[ℂ] X)) :
    IsRecurrentSet Γ =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ T ∈ Γ, (T '' U ∩ U).Nonempty) :=
  rfl

/-- Equivalence characterizing `IsRecurrentSet`. -/
@[simp, grind =]
lemma isRecurrentSet_iff {Γ : Set (X →L[ℂ] X)} :
    IsRecurrentSet Γ ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ T ∈ Γ, (T '' U ∩ U).Nonempty :=
  Iff.rfl

/-- Preimage characterization of `IsRecurrentSet`. -/
lemma isRecurrentSet_iff_preimage {Γ : Set (X →L[ℂ] X)} :
    IsRecurrentSet Γ ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ T ∈ Γ, (U ∩ T ⁻¹' U).Nonempty := by
  simp only [isRecurrentSet_iff, Set.image_inter_nonempty_iff]

/-- Monotonicity of `IsRecurrentSet` with respect to set inclusion. -/
lemma IsRecurrentSet.mono {Γ₁ Γ₂ : Set (X →L[ℂ] X)} (h : Γ₁ ⊆ Γ₂) (hrec : IsRecurrentSet Γ₁) :
    IsRecurrentSet Γ₂ := by
  intro U hU hUne
  obtain ⟨T, hT, hinter⟩ := hrec U hU hUne
  exact ⟨T, h hT, hinter⟩

/-- The empty set of operators is not recurrent when $X$ is nonempty. -/
lemma not_isRecurrentSet_empty : ¬ IsRecurrentSet (∅ : Set (X →L[ℂ] X)) := by
  intro hrec
  obtain ⟨_, hmem, _⟩ := hrec Set.univ isOpen_univ ⟨0, Set.mem_univ 0⟩
  exact Set.notMem_empty _ hmem

/-- A single bounded linear operator $T \in \mathcal{B}(X)$ is recurrent if for every nonempty
open subset $U \subseteq X$ there exists $n \ge 1$ such that $T^n(U) \cap U \ne \emptyset$. -/
@[expose] def IsSingleRecurrentOp (T : X →L[ℂ] X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ ((T ^ n) '' U ∩ U).Nonempty

/-- Definitional equality for `IsSingleRecurrentOp`. -/
lemma isSingleRecurrentOp_def (T : X →L[ℂ] X) :
    IsSingleRecurrentOp T =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ ((T ^ n) '' U ∩ U).Nonempty) :=
  rfl

/-- Equivalence characterizing `IsSingleRecurrentOp`. -/
@[simp, grind =]
lemma isSingleRecurrentOp_iff {T : X →L[ℂ] X} :
    IsSingleRecurrentOp T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 1 ≤ n ∧ ((T ^ n) '' U ∩ U).Nonempty :=
  Iff.rfl

/-- Single-operator recurrence of $T$ is equivalent to set recurrence of $\{T^n : n \ge 1\}$. -/
theorem isSingleRecurrentOp_iff_isRecurrentSet_pow_pos (T : X →L[ℂ] X) :
    IsSingleRecurrentOp T ↔ IsRecurrentSet {S : X →L[ℂ] X | ∃ n : ℕ, 1 ≤ n ∧ T ^ n = S} := by
  constructor
  · intro hrec U hU hUne
    obtain ⟨n, hn1, hinter⟩ := hrec U hU hUne
    exact ⟨T ^ n, ⟨n, hn1, rfl⟩, hinter⟩
  · intro hrec U hU hUne
    obtain ⟨S, ⟨n, hn1, rfl⟩, hinter⟩ := hrec U hU hUne
    exact ⟨n, hn1, hinter⟩

/-- A single continuous linear operator $T$ is recurrent if and only if every point $x \in X$ is
nonwandering for $T$ (for every neighborhood $U$ of $x$, there exists $n \ge 1$ with
$U \cap (T^n)^{-1}(U) \ne \emptyset$). -/
theorem isSingleRecurrentOp_iff_forall_nhds (T : X →L[ℂ] X) :
    IsSingleRecurrentOp T ↔
      ∀ x : X, ∀ U ∈ nhds x, ∃ n : ℕ, 1 ≤ n ∧ (U ∩ (T ^ n) ⁻¹' U).Nonempty := by
  constructor
  · intro hrec x U hU
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
    obtain ⟨n, hn1, _, ⟨y, hyV, rfl⟩, hTyV⟩ := hrec V hVo ⟨x, hxV⟩
    exact ⟨n, hn1, y, hVU hyV, hVU hTyV⟩
  · intro hnw U hU ⟨x, hxU⟩
    obtain ⟨n, hn1, y, hyU, hTyU⟩ := hnw x U (hU.mem_nhds hxU)
    exact ⟨n, hn1, (T ^ n) y, ⟨y, hyU, rfl⟩, hTyU⟩

/-- Every recurrent continuous linear operator $T \in \mathcal{B}(X)$ has dense range. -/
theorem IsSingleRecurrentOp.denseRange {T : X →L[ℂ] X} (hT : IsSingleRecurrentOp T) :
    DenseRange T := by
  refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
  obtain ⟨n, hn1, _, ⟨x, _, rfl⟩, hTnxU⟩ := hT U hU hUne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
  have heq : (T ^ (1 + m)) x = T ((T ^ m) x) := by
    rw [pow_add, pow_one, mul_apply_eq_comp]
  exact ⟨(T ^ (1 + m)) x, hTnxU, (T ^ m) x, heq.symm⟩

/-- Including $n = 0$ ($T^0 = I$) always yields a recurrent set of operators. -/
lemma isRecurrentSet_range_pow_nonneg (T : X →L[ℂ] X) :
    IsRecurrentSet (Set.range fun n : ℕ ↦ T ^ n) := by
  intro U _ hUne
  refine ⟨T ^ 0, ⟨0, rfl⟩, ?_⟩
  simpa using hUne

/-- Quasi-similarity preserves recurrence of sets of operators. -/
theorem IsQuasiSimilarTo.isRecurrentSet {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (hq : IsQuasiSimilarTo Γ Γ₁) (hrec : IsRecurrentSet Γ) :
    IsRecurrentSet Γ₁ := by
  obtain ⟨φ, hφ_cont, hφ_dense, hint⟩ := hq
  intro U hU hUne
  have hpre_open : IsOpen (φ ⁻¹' U) := hU.preimage hφ_cont
  have hpre_ne : (φ ⁻¹' U).Nonempty := by
    obtain ⟨_, hxU, x, rfl⟩ := hφ_dense.inter_open_nonempty U hU hUne
    exact ⟨x, hxU⟩
  obtain ⟨T, hT, y, ⟨x, hx_pre, rfl⟩, hTx_pre⟩ := hrec (φ ⁻¹' U) hpre_open hpre_ne
  obtain ⟨S, hS, hcomm⟩ := hint T hT
  refine ⟨S, hS, S (φ x), ⟨φ x, hx_pre, rfl⟩, ?_⟩
  have hSφ : S (φ x) = φ (T x) := congrFun hcomm x
  rw [hSφ]
  exact hTx_pre

/-- Similarity preserves recurrence of sets of operators in both directions. -/
theorem IsSimilarTo.isRecurrentSet_iff {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (hs : IsSimilarTo Γ Γ₁) :
    IsRecurrentSet Γ ↔ IsRecurrentSet Γ₁ :=
  ⟨hs.isQuasiSimilarTo.isRecurrentSet, hs.symm.isQuasiSimilarTo.isRecurrentSet⟩

end RecurrentSetsDefs

section RecurrentSetCharacterizations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Three-way characterization of recurrent sets of operators:
(i) $\Gamma$ is recurrent;
(ii) for every $x \in X$ there exist sequences $(x_k)$ in $X$ and $(T_k)$ in $\Gamma$ such that
$x_k \to x$ and $T_k x_k \to x$;
(iii) for every $x \in X$ and every neighborhood $W$ of $0$, there exist $z \in X$ and
$T \in \Gamma$ with $Tz - x \in W$ and $x - z \in W$. -/
theorem isRecurrentSet_tfae (Γ : Set (X →L[ℂ] X)) :
    [IsRecurrentSet Γ,
      ∀ x : X, ∃ (seq : ℕ → X) (T : ℕ → X →L[ℂ] X),
        (∀ k : ℕ, T k ∈ Γ) ∧ Tendsto seq atTop (nhds x) ∧
          Tendsto (fun k ↦ T k (seq k)) atTop (nhds x),
      ∀ x : X, ∀ W ∈ nhds (0 : X), ∃ z : X, ∃ T ∈ Γ, T z - x ∈ W ∧ x - z ∈ W].TFAE := by
  tfae_have 1 → 2 := by
    intro hrec x
    have hex : ∀ k : ℕ, ∃ (z : X) (T : X →L[ℂ] X),
        T ∈ Γ ∧ dist z x < 1 / ((k : ℝ) + 1) ∧ dist (T z) x < 1 / ((k : ℝ) + 1) := by
      intro k
      set r : ℝ := 1 / ((k : ℝ) + 1)
      have hr : 0 < r := by positivity
      obtain ⟨T, hT, y, ⟨z, hz, rfl⟩, hTz⟩ :=
        hrec (Metric.ball x r) Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
      rw [Metric.mem_ball] at hz hTz
      exact ⟨z, T, hT, hz, hTz⟩
    choose seq T hT hseq hTseq using hex
    refine ⟨seq, T, hT, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_gt : 1 / ε < (k : ℝ) + 1 := by
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have hinv : 1 / ((k : ℝ) + 1) < ε := (one_div_lt hpos hε).mpr hk_gt
      exact (hseq k).trans hinv
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_gt : 1 / ε < (k : ℝ) + 1 := by
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have hinv : 1 / ((k : ℝ) + 1) < ε := (one_div_lt hpos hε).mpr hk_gt
      exact (hTseq k).trans hinv
  tfae_have 2 → 3 := by
    intro hseq x W hW
    obtain ⟨seq, T, hT, hlim1, hlim2⟩ := hseq x
    have hsub1 : Tendsto (fun k ↦ x - seq k) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := x)).sub hlim1
    have hsub2 : Tendsto (fun k ↦ T k (seq k) - x) atTop (nhds 0) := by
      simpa using hlim2.sub (tendsto_const_nhds (x := x))
    obtain ⟨k, hk1, hk2⟩ := ((hsub1.eventually hW).and (hsub2.eventually hW)).exists
    exact ⟨seq k, T k, hT k, hk2, hk1⟩
  tfae_have 3 → 1 := by
    intro hnhds U hU ⟨x, hxU⟩
    have hex : ∀ k : ℕ, ∃ (z : X) (T : X →L[ℂ] X),
        T ∈ Γ ∧ dist (T z) x < 1 / ((k : ℝ) + 1) ∧ dist z x < 1 / ((k : ℝ) + 1) := by
      intro k
      set r : ℝ := 1 / ((k : ℝ) + 1)
      have hr : 0 < r := by positivity
      obtain ⟨z, T, hT, hTz, hxz⟩ := hnhds x (Metric.ball (0 : X) r) (Metric.ball_mem_nhds 0 hr)
      rw [Metric.mem_ball, dist_zero_right] at hTz hxz
      rw [norm_sub_rev] at hxz
      simp only [dist_eq_norm]
      exact ⟨z, T, hT, hTz, hxz⟩
    choose z T hT hTz hz using hex
    have hlim_z : Tendsto z atTop (nhds x) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      exact (hz k).trans ((one_div_lt hpos hε).mpr (by linarith))
    have hlim_Tz : Tendsto (fun k ↦ T k (z k)) atTop (nhds x) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      exact (hTz k).trans ((one_div_lt hpos hε).mpr (by linarith))
    have hU_nhds : U ∈ nhds x := hU.mem_nhds hxU
    obtain ⟨k, hzk, hTzk⟩ := ((hlim_z.eventually hU_nhds).and (hlim_Tz.eventually hU_nhds)).exists
    exact ⟨T k, hT k, T k (z k), ⟨z k, hzk, rfl⟩, hTzk⟩
  tfae_finish

/-- Sequential approximation characterization of `IsRecurrentSet`. -/
theorem isRecurrentSet_iff_exists_tendsto (Γ : Set (X →L[ℂ] X)) :
    IsRecurrentSet Γ ↔
      ∀ x : X, ∃ (seq : ℕ → X) (T : ℕ → X →L[ℂ] X),
        (∀ k : ℕ, T k ∈ Γ) ∧ Tendsto seq atTop (nhds x) ∧
          Tendsto (fun k ↦ T k (seq k)) atTop (nhds x) :=
  (isRecurrentSet_tfae Γ).out 1 2

/-- Zero-neighborhood return characterization of `IsRecurrentSet`. -/
theorem isRecurrentSet_iff_forall_nhds_zero (Γ : Set (X →L[ℂ] X)) :
    IsRecurrentSet Γ ↔
      ∀ x : X, ∀ W ∈ nhds (0 : X), ∃ z : X, ∃ T ∈ Γ, T z - x ∈ W ∧ x - z ∈ W :=
  (isRecurrentSet_tfae Γ).out 1 3

/-- If a finite direct sum $\bigoplus_i \Gamma_i$ is recurrent, then every component $\Gamma_i$
is recurrent. -/
theorem isRecurrentSet_coord_of_directSumOps {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {Γ : ∀ i, Set (X i →L[ℂ] X i)} (hrec : IsRecurrentSet (directSumOps Γ)) (i : ι) :
    IsRecurrentSet (Γ i) := by
  classical
  intro U hU ⟨x₀, hx₀⟩
  let box : Set (∀ j, X j) :=
    Set.pi Set.univ fun j ↦ if h : j = i then h ▸ U else Set.univ
  have hbox_open : IsOpen box := by
    refine isOpen_set_pi Set.finite_univ fun j _ ↦ ?_
    split_ifs with h
    · subst h
      exact hU
    · exact isOpen_univ
  have hbox_ne : box.Nonempty := by
    refine ⟨Function.update (fun _ ↦ 0) i x₀, fun j _ ↦ ?_⟩
    by_cases h : j = i
    · subst h
      simpa using hx₀
    · simp [h]
  obtain ⟨S, ⟨T, hT, rfl⟩, _, ⟨y, hy_box, rfl⟩, hTy_box⟩ := hrec box hbox_open hbox_ne
  have hy_i : y i ∈ U := by
    have hmem := hy_box i (Set.mem_univ i)
    simpa using hmem
  have hTy_i : T i (y i) ∈ U := by
    have hmem := hTy_box i (Set.mem_univ i)
    simpa [directSumOp_apply] using hmem
  exact ⟨T i, hT i, T i (y i), ⟨y i, hy_i, rfl⟩, hTy_i⟩

end RecurrentSetCharacterizations

section DensityAndBanachTheorem

/-- Complete-metric-space characterization: a family $\mathcal{F}$ of continuous self-maps on a
complete metric space $M$ satisfies $f(U) \cap U \ne \emptyset$ for all nonempty open
$U \subseteq M$ if and only if the set of points $y \in M$ admitting
$(f_k) \subseteq \mathcal{F}$ with $f_k(y) \to y$ is dense in $M$. -/
theorem isRecurrentContinuousSet_iff_dense {M : Type*} [MetricSpace M] [CompleteSpace M]
    (ℱ : Set (M → M)) (hcont : ∀ f ∈ ℱ, Continuous f) :
    (∀ U : Set M, IsOpen U → U.Nonempty → ∃ f ∈ ℱ, (f '' U ∩ U).Nonempty) ↔
      Dense {y : M | ∃ f : ℕ → M → M,
        (∀ k : ℕ, f k ∈ ℱ) ∧ Tendsto (fun k ↦ f k y) atTop (nhds y)} := by
  constructor
  · intro hrec
    refine Metric.dense_iff.mpr fun x₀ ε₀ hε₀ ↦ ?_
    let r₀ : ℝ := min (ε₀ / 2) (1 / 2)
    have hr₀ : 0 < r₀ := by positivity
    have hball₀_sub : Metric.closedBall x₀ r₀ ⊆ Metric.ball x₀ ε₀ := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball]
      have : r₀ ≤ ε₀ / 2 := min_le_left _ _
      linarith
    have hstep : ∀ (x : M) (r : ℝ) (k : ℕ), 0 < r →
        ∃ (x' : M) (r' : ℝ) (f : M → M),
          0 < r' ∧ r' < 1 / ((2 : ℝ) ^ (k + 1)) ∧ f ∈ ℱ ∧
            Metric.closedBall x' r' ⊆ Metric.ball x r ∩ f ⁻¹' Metric.ball x r := by
      intro x r k hr
      obtain ⟨f, hf, _, ⟨z, hz, rfl⟩, hfz⟩ :=
        hrec (Metric.ball x r) Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
      have hopen_inter : IsOpen (Metric.ball x r ∩ f ⁻¹' Metric.ball x r) :=
        Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (hcont f hf))
      have hz_mem : z ∈ Metric.ball x r ∩ f ⁻¹' Metric.ball x r := ⟨hz, hfz⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_inter z hz_mem
      let r' : ℝ := min (δ / 2) (1 / ((2 : ℝ) ^ (k + 2)))
      have hr'_pos : 0 < r' := by positivity
      have hr'_lt : r' < 1 / ((2 : ℝ) ^ (k + 1)) := by
        have hle : r' ≤ 1 / ((2 : ℝ) ^ (k + 2)) := min_le_right _ _
        have hstrict : (1 : ℝ) / ((2 : ℝ) ^ (k + 2)) < 1 / ((2 : ℝ) ^ (k + 1)) := by
          gcongr
          · norm_num
          · exact Nat.lt_succ_self k
        linarith
      refine ⟨z, r', f, hr'_pos, hr'_lt, hf, fun w hw ↦ hδ_sub ?_⟩
      rw [Metric.mem_closedBall] at hw
      rw [Metric.mem_ball]
      have : r' ≤ δ / 2 := min_le_left _ _
      linarith
    let Triple := Σ' (_ : M × ℝ), M → M
    let stepFn : ℕ → Triple → Triple := fun k prev ↦
      let h := hstep prev.1.1 prev.1.2 k
      if hpos : 0 < prev.1.2 then
        let spec := h hpos
        ⟨(Classical.choose spec, Classical.choose (Classical.choose_spec spec)),
          Classical.choose (Classical.choose_spec (Classical.choose_spec spec))⟩
      else prev
    let seq : ℕ → Triple := Nat.rec ⟨(x₀, r₀), id⟩ stepFn
    have hseq_pos : ∀ k : ℕ, 0 < (seq k).1.2 := by
      intro k
      induction k with
      | zero => exact hr₀
      | succ k ih =>
        dsimp [seq, stepFn]
        rw [dite_eq_left]
        · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (hstep (seq k).1.1 (seq k).1.2 k ih)))).1
        · exact ih
    have hseq_prop : ∀ k : ℕ,
        (seq (k + 1)).1.2 < 1 / ((2 : ℝ) ^ (k + 1)) ∧
          (seq (k + 1)).2 ∈ ℱ ∧
          Metric.closedBall (seq (k + 1)).1.1 (seq (k + 1)).1.2 ⊆
            Metric.ball (seq k).1.1 (seq k).1.2 ∩
              (seq (k + 1)).2 ⁻¹' Metric.ball (seq k).1.1 (seq k).1.2 := by
      intro k
      dsimp [seq, stepFn]
      rw [dite_eq_left]
      · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (hstep (seq k).1.1 (seq k).1.2 k (hseq_pos k))))).2
      · exact hseq_pos k
    let B : ℕ → Set M := fun k ↦ Metric.closedBall (seq k).1.1 (seq k).1.2
    have hB_closed : ∀ k : ℕ, IsClosed (B k) := fun k ↦ Metric.isClosed_closedBall
    have hB_anti : Antitone B := by
      refine antitone_nat_of_succ_le fun k y hy ↦ ?_
      exact Metric.ball_subset_closedBall ((hseq_prop k).2.2 hy).1
    have hB_biInter_ne : ∀ N : ℕ, (⋂ n, ⋂ (_ : n ≤ N), B n).Nonempty := fun N ↦
      ⟨(seq N).1.1, Set.mem_iInter₂.mpr fun n hn ↦
        hB_anti hn (Metric.mem_closedBall_self (hseq_pos N).le)⟩
    have hdiam : Tendsto (fun k : ℕ ↦ Metric.diam (B k)) atTop (nhds 0) := by
      refine squeeze_zero (g := fun k : ℕ ↦ 2 * (1 / ((2 : ℝ) ^ k)))
        (fun _ ↦ Metric.diam_nonneg) (fun k ↦ ?_) ?_
      · calc Metric.diam (B k) ≤ 2 * (seq k).1.2 :=
              Metric.diam_closedBall (hseq_pos k).le
          _ ≤ 2 * (1 / ((2 : ℝ) ^ k)) := by
              cases k with
              | zero =>
                have : r₀ ≤ 1 / 2 := min_le_right _ _
                dsimp [seq]
                linarith
              | succ k =>
                have hlt := (hseq_prop k).1
                linarith
      · have hgeo : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [one_div, inv_pow] using hgeo.const_mul 2
    obtain ⟨y, hy_inter⟩ :=
      Metric.nonempty_iInter_of_nonempty_biInter hB_closed (fun _ ↦ Metric.isBounded_closedBall)
        hB_biInter_ne hdiam
    rw [Set.mem_iInter] at hy_inter
    have hpow_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        push_cast
        linarith [pow_succ (2 : ℝ) k]
    refine ⟨y, hball₀_sub (hy_inter 0), fun k ↦ (seq (k + 1)).2,
      fun k ↦ (hseq_prop k).2.1, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hy_step := (hseq_prop k).2.2 (hy_inter (k + 1))
    have hd1 : dist y (seq k).1.1 < (seq k).1.2 := hy_step.1
    have hd2 : dist ((seq (k + 1)).2 y) (seq k).1.1 < (seq k).1.2 := hy_step.2
    have hrk : (seq k).1.2 ≤ 1 / ((2 : ℝ) ^ k) := by
      cases k with
      | zero =>
        have : r₀ ≤ 1 / 2 := min_le_right _ _
        dsimp [seq]
        linarith
      | succ k => exact (hseq_prop k).1.le
    have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2_div : 2 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hpos_k]
      have hmul : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have hle_mul : (N : ℝ) * ε ≤ ((k : ℝ) + 1) * ε :=
        mul_le_mul_of_nonneg_right (by linarith) hε.le
      linarith
    calc dist ((seq (k + 1)).2 y) y
        ≤ dist ((seq (k + 1)).2 y) (seq k).1.1 + dist (seq k).1.1 y := dist_triangle _ _ _
      _ = dist ((seq (k + 1)).2 y) (seq k).1.1 + dist y (seq k).1.1 := by rw [dist_comm y]
      _ < (seq k).1.2 + (seq k).1.2 := add_lt_add hd2 hd1
      _ ≤ 2 * (1 / ((2 : ℝ) ^ k)) := by linarith
      _ ≤ 2 / ((k : ℝ) + 1) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by norm_num) hpos_k (hpow_ge k)
      _ < ε := h2_div
  · intro hdense U hU hUne
    obtain ⟨y, hyU, f, hf, hlim⟩ := hdense.inter_open_nonempty U hU hUne
    obtain ⟨k, hfkU⟩ := (hlim.eventually (hU.mem_nhds hyU)).exists
    exact ⟨f k, hf k, f k y, ⟨y, hyU, rfl⟩, hfkU⟩

/-- If $\mathrm{Rec}(\Gamma)$ is dense in $X$, then $\Gamma$ is recurrent (on any complex normed
space). -/
theorem isRecurrentSet_of_dense_recurrentVectors {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {Γ : Set (X →L[ℂ] X)} (hdense : Dense (recurrentVectors Γ)) :
    IsRecurrentSet Γ := by
  intro U hU hUne
  obtain ⟨x, hxU, _, T, hT, hlim⟩ := hdense.inter_open_nonempty U hU hUne
  obtain ⟨k, hkU⟩ := (hlim.eventually (hU.mem_nhds hxU)).exists
  exact ⟨T k, hT k, T k x, ⟨x, hxU, rfl⟩, hkU⟩

/-- On any nontrivial complex Banach space $X$, a set $\Gamma \subseteq \mathcal{B}(X)$ is
recurrent if and only if $\mathrm{Rec}(\Gamma)$ is dense in $X$. -/
theorem isRecurrentSet_iff_dense_recurrentVectors {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] (Γ : Set (X →L[ℂ] X)) :
    IsRecurrentSet Γ ↔ Dense (recurrentVectors Γ) := by
  let ℱ : Set (X → X) := Set.range fun T : Γ ↦ (T.1 : X → X)
  have hℱ_cont : ∀ f ∈ ℱ, Continuous f := by
    rintro _ ⟨T, rfl⟩
    exact T.1.continuous
  have hrec_iff : IsRecurrentSet Γ ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ f ∈ ℱ, (f '' U ∩ U).Nonempty := by
    constructor
    · intro hrec U hU hUne
      obtain ⟨T, hT, hinter⟩ := hrec U hU hUne
      exact ⟨(T : X → X), ⟨⟨T, hT⟩, rfl⟩, hinter⟩
    · intro hrec U hU hUne
      obtain ⟨_, ⟨T, rfl⟩, hinter⟩ := hrec U hU hUne
      exact ⟨T.1, T.2, hinter⟩
  rw [hrec_iff, isRecurrentContinuousSet_iff_dense ℱ hℱ_cont]
  constructor
  · intro hdense
    refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
    have hU0_open : IsOpen (U \ {(0 : X)}) := hU.sdiff isClosed_singleton
    have hU0_ne : (U \ {(0 : X)}).Nonempty := by
      obtain ⟨x, hx⟩ := hUne
      by_cases hx0 : x = 0
      · subst hx0
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU 0 hx
        obtain ⟨u, hu0⟩ := @exists_ne X _ 0
        have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let v : X := ((r / (2 * ‖u‖) : ℝ) : ℂ) • u
        have hv0 : v ≠ 0 := by
          simp only [v, ne_eq, smul_eq_zero, Complex.ofReal_eq_zero, hu0, or_false]
          positivity
        have hv_ball : v ∈ Metric.ball (0 : X) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hcancel : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by
            field_simp [hu_norm.ne']
          linarith
        exact ⟨v, hr_sub hv_ball, hv0⟩
      · exact ⟨x, hx, hx0⟩
    obtain ⟨y, ⟨hyU, hy0⟩, f, hf, hlim⟩ :=
      hdense.inter_open_nonempty (U \ {(0 : X)}) hU0_open hU0_ne
    choose T hT using hf
    refine ⟨y, hyU, hy0, fun k ↦ (T k).1, fun k ↦ (T k).2, ?_⟩
    refine hlim.congr fun k ↦ ?_
    exact congrFun (hT k).symm y
  · intro hdense
    refine hdense.mono ?_
    rintro y ⟨hy0, T, hT, hlim⟩
    exact ⟨fun k ↦ (T k : X → X), fun k ↦ ⟨⟨T k, hT k⟩, rfl⟩, hlim⟩

/-- Every recurrent set of operators on a nontrivial complex Banach space admits recurrent
vectors. -/
lemma IsRecurrentSet.nonempty_recurrentVectors {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] {Γ : Set (X →L[ℂ] X)}
    (hrec : IsRecurrentSet Γ) :
    (recurrentVectors Γ).Nonempty :=
  ((isRecurrentSet_iff_dense_recurrentVectors Γ).mp hrec).nonempty

end DensityAndBanachTheorem

section CounterexampleL2

/-- The rank-1 orthogonal projection onto the first basis vector $e_0$ of $\ell^2(\mathbb{N})$,
sending $e_0 \mapsto e_0$ and $e_k \mapsto 0$ for all $k \ge 1$. -/
noncomputable def rankOneProjZeroCLM :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
      map_add' := fun x y ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
      map_smul' := fun c x ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul] }
    1
    fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_smul, lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num) 0 (1 : ℂ),
        norm_one, mul_one]
      exact lp.norm_apply_le_norm (by norm_num) x 0

@[simp]
lemma rankOneProjZeroCLM_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    rankOneProjZeroCLM x = x 0 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) := by
  rfl

/-- `rankOneProjZeroCLM` fixes the first canonical basis vector $e_0$. -/
lemma rankOneProjZeroCLM_apply_single_zero :
    rankOneProjZeroCLM (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) := by
  simp [rankOneProjZeroCLM_apply]

/-- `rankOneProjZeroCLM` annihilates $e_k$ for every $k \ne 0$. -/
lemma rankOneProjZeroCLM_apply_single_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    rankOneProjZeroCLM (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) = 0 := by
  simp [rankOneProjZeroCLM_apply, hk.symm]

/-- `rankOneProjZeroCLM` is idempotent: $T^n = T$ for all $n \ge 1$. -/
lemma rankOneProjZeroCLM_pow_of_pos {n : ℕ} (hn : 1 ≤ n) :
    rankOneProjZeroCLM ^ n = rankOneProjZeroCLM := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : 1 + (m + 1) = (1 + m) + 1 := by ring
    rw [hadd, pow_succ, ih (Nat.le_add_right 1 m)]
    ext x
    simp [rankOneProjZeroCLM_apply]

/-- The first basis vector $e_0$ is recurrent for `rankOneProjZeroCLM`. -/
theorem single_zero_mem_recurrentSet_rankOneProjZeroCLM :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ∈
      singleRecurrentVectors rankOneProjZeroCLM := by
  rw [mem_singleRecurrentVectors_iff_exists_strictMono]
  refine ⟨fun n ↦ n + 1, fun a b hab ↦ Nat.add_lt_add_right hab 1, fun n ↦ Nat.succ_pos n, ?_⟩
  have hfix : ∀ n : ℕ,
      (rankOneProjZeroCLM ^ (n + 1)) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) =
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) := fun n ↦ by
    rw [rankOneProjZeroCLM_pow_of_pos (Nat.succ_le_succ (Nat.zero_le n))]
    exact rankOneProjZeroCLM_apply_single_zero
  simp only [hfix]
  exact tendsto_const_nhds

/-- The range of `rankOneProjZeroCLM` is not dense in $\ell^2(\mathbb{N})$. -/
theorem not_denseRange_rankOneProjZeroCLM :
    ¬ DenseRange rankOneProjZeroCLM := by
  intro hdense
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)
  obtain ⟨x, hx_ball⟩ := Metric.denseRange_iff.mp hdense e₁ 1 zero_lt_one
  rw [dist_comm, dist_eq_norm, rankOneProjZeroCLM_apply] at hx_ball
  have hcoord : ‖(x 0 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) - e₁) 1‖ ≤
      ‖x 0 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) - e₁‖ :=
    lp.norm_apply_le_norm (by norm_num) _ 1
  have hval : (x 0 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) - e₁) 1 = -1 := by
    simp only [e₁, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
    norm_num
  rw [hval, norm_neg, norm_one] at hcoord
  linarith

/-- `rankOneProjZeroCLM` is not recurrent as a single operator on $\ell^2(\mathbb{N})$. -/
theorem not_isSingleRecurrentOp_rankOneProjZeroCLM :
    ¬ IsSingleRecurrentOp rankOneProjZeroCLM :=
  fun hrec ↦ not_denseRange_rankOneProjZeroCLM hrec.denseRange

/-- Concrete counterexample on $\ell^2(\mathbb{N})$: there exists a set of operators admitting
recurrent vectors without being a recurrent set of operators. -/
theorem exists_nonempty_recurrentVectors_not_isRecurrentSet :
    ∃ Γ : Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      (recurrentVectors Γ).Nonempty ∧ ¬ IsRecurrentSet Γ := by
  let Γ : Set (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    {S | ∃ n : ℕ, 1 ≤ n ∧ rankOneProjZeroCLM ^ n = S}
  refine ⟨Γ, ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), ?_⟩, ?_⟩
  · refine (mem_recurrentVectors_range_pow_pos_iff rankOneProjZeroCLM ?_).mpr
      single_zero_mem_recurrentSet_rankOneProjZeroCLM
    intro h0
    have h1 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h0
    simp at h1
  · rw [← isSingleRecurrentOp_iff_isRecurrentSet_pow_pos]
    exact not_isSingleRecurrentOp_rankOneProjZeroCLM

end CounterexampleL2

section CircleMultipliersRecurrentSet

/-- On a complex Banach space $X$, if $\Gamma \subseteq \mathcal{B}(X)$ is closed under operator
composition and $\lambda : \Gamma \to \mathbb{T}$ is a unimodular multiplicative semigroup
weight ($\lambda_{TS} = \lambda_T \lambda_S$ and $|\lambda_T| = 1$), then $\Gamma$ is recurrent
if and only if $\{\lambda_T T : T \in \Gamma\}$ is recurrent. -/
theorem isRecurrentSet_unitCircleMulOps_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {Γ : Set (X →L[ℂ] X)}
    (hmul : ∀ T ∈ Γ, ∀ S ∈ Γ, T * S ∈ Γ) {lam : Γ → ℂ} (hnorm : ∀ T : Γ, ‖lam T‖ = 1)
    (hsem : ∀ T S : Γ, lam ⟨T.1 * S.1, hmul T.1 T.2 S.1 S.2⟩ = lam T * lam S) :
    IsRecurrentSet Γ ↔ IsRecurrentSet (unitCircleMulOps Γ lam) := by
  by_cases hnt : Nontrivial X
  · have : Nontrivial X := hnt
    rw [isRecurrentSet_iff_dense_recurrentVectors, isRecurrentSet_iff_dense_recurrentVectors]
    have heq : recurrentVectors Γ = recurrentVectors (unitCircleMulOps Γ lam) := by
      ext x
      exact mem_recurrentVectors_unitCircleMulOps_iff hmul hnorm hsem x
    rw [heq]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton X := hnt
    constructor
    · intro hrec
      obtain ⟨T, hT, _⟩ := hrec Set.univ isOpen_univ ⟨0, Set.mem_univ 0⟩
      intro U _ ⟨u, huU⟩
      have heq : (lam ⟨T, hT⟩ • T) u = u := Subsingleton.elim _ _
      exact ⟨lam ⟨T, hT⟩ • T, ⟨⟨T, hT⟩, rfl⟩,
        (lam ⟨T, hT⟩ • T) u, ⟨u, huU, rfl⟩, heq.symm ▸ huU⟩
    · intro hrec
      obtain ⟨_, ⟨T, rfl⟩, _⟩ := hrec Set.univ isOpen_univ ⟨0, Set.mem_univ 0⟩
      intro U _ ⟨u, huU⟩
      have heq : T.1 u = u := Subsingleton.elim _ _
      exact ⟨T.1, T.2, T.1 u, ⟨u, huU, rfl⟩, heq.symm ▸ huU⟩

end CircleMultipliersRecurrentSet

end Papers.arxiv_1907_05930
