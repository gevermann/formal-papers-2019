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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Recurrent Vectors of Sets of Operators

This module formalizes Section 2 of Mohamed Amouch and Otmane Benchiheb,
*On recurrent sets of operators* (`arXiv:1907.05930v3`):

- Definition of $\Gamma$-recurrent vectors `recurrentVectors Γ` for a subset
  $\Gamma \subseteq \mathcal{B}(X)$ of bounded linear operators on a complex normed or Banach
  space $X$, together with the single-operator recurrent locus `singleRecurrentVectors T` defined
  via Mathlib's `omegaLimit` and its equivalence with positive operator powers.
- Hypercyclic sets of operators (`isHypercyclicSetVector`, `isHypercyclicSet`, compared with
  single-operator dense orbits) and the scalar-multiple family `scalarMulFamily a` with
  $a_n \to 1$, showing every nonzero vector is $\Gamma$-recurrent while no vector is hypercyclic
  for $\Gamma$ when $X$ is nontrivial.
- Commutant invariance (`commutantSet`), nonzero scalar-multiple invariance, and intertwining
  transfer under continuous maps, quasi-similarity (`IsQuasiSimilarTo`), and similarity
  (`IsSimilarTo`).
- Coordinate projection of recurrent vectors for finite direct sums (`directSumOps`), the $G_\delta$
  intersection characterization (`isGδ_recurrentVectors`), and invariance under unimodular
  multiplicative semigroup multipliers (`mem_recurrentVectors_unitCircleMulOps_iff`).

## Main declarations

- `Papers.arxiv_1907_05930.recurrentVectors`: the set $\mathrm{Rec}(\Gamma)$ of nonzero vectors
  $x \in X \setminus \{0\}$ approximated by a sequence $(T_k x)_{k \in \mathbb{N}}$ with
  $T_k \in \Gamma$.
- `Papers.arxiv_1907_05930.singleRecurrentVectors`,
  `Papers.arxiv_1907_05930.isRecurrentPt_clm_iff_exists_strictMono`,
  `Papers.arxiv_1907_05930.mem_recurrentVectors_range_pow_pos_iff`: single-operator recurrence via
  Mathlib's `omegaLimit`, its sequential characterization, and equivalence with
  $\mathrm{Rec}(\{T^n : n \ge 1\})$ for nonzero vectors.
- `Papers.arxiv_1907_05930.recurrentVectors_scalarMulFamily_of_tendsto_one`,
  `Papers.arxiv_1907_05930.not_isHypercyclicSet_scalarMulFamily_of_tendsto_one`: every nonzero
  vector is recurrent for $\{a_n I : n \in \mathbb{N}\}$ when $a_n \to 1$, with no hypercyclic
  vectors when $X$ is nontrivial.
- `Papers.arxiv_1907_05930.map_mem_recurrentVectors_of_mem_commutantSet`,
  `Papers.arxiv_1907_05930.smul_mem_recurrentVectors_of_ne_zero`: invariance under operators in
  $\{\Gamma\}'$ (with $Sx \neq 0$) and nonzero complex scalars.
- `Papers.arxiv_1907_05930.IsQuasiSimilarTo.exists_map_mem_recurrentVectors`,
  `Papers.arxiv_1907_05930.IsSimilarTo.exists_image_recurrentVectors_eq`: transfer under
  quasi-similarity and similarity.
- `Papers.arxiv_1907_05930.coord_mem_recurrentVectors_of_mem_directSumOps`: coordinate recurrence
  in finite direct sums.
- `Papers.arxiv_1907_05930.recurrentVectors_eq_diff_singleton_iInter_iUnion`,
  `Papers.arxiv_1907_05930.isGδ_recurrentVectors`: $G_\delta$ representation of
  $\mathrm{Rec}(\Gamma)$.
- `Papers.arxiv_1907_05930.mem_recurrentVectors_unitCircleMulOps_iff`: invariance of
  $\mathrm{Rec}(\Gamma)$ under unimodular multiplicative semigroup weights.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1907.05930v3`), Section 2:

- Definition 2.1: `recurrentVectors`, `mem_recurrentVectors_iff`.
- Remark 2.2: `singleRecurrentVectors`, `isRecurrentPt_clm_iff_exists_strictMono`,
  `mem_singleRecurrentVectors_iff_exists_strictMono`, `mem_recurrentVectors_range_pow_pos_iff`,
  `mem_recurrentVectors_range_pow_of_mem_singleRecurrentVectors`.
- Example 2.3 and Remark 2.4: `scalarMulFamily`,
  `recurrentVectors_scalarMulFamily_of_tendsto_one`,
  `not_isHypercyclicSet_scalarMulFamily_of_tendsto_one`,
  `exists_nonempty_recurrentVectors_of_nontrivial`.
- Proposition 2.5 and Corollary 2.6: `commutantSet`,
  `map_mem_recurrentVectors_of_mem_commutantSet`, `smul_mem_recurrentVectors_of_ne_zero`.
- Proposition 2.7, Remark 2.8, and Corollary 2.9: `IsQuasiSimilarTo`, `IsSimilarTo`,
  `continuous_intertwine_mem_recurrentVectors`,
  `IsQuasiSimilarTo.exists_map_mem_recurrentVectors`,
  `homeomorph_intertwine_image_recurrentVectors_eq`,
  `IsSimilarTo.exists_image_recurrentVectors_eq`.
- Proposition 2.10: `directSumOp`, `directSumOps`,
  `coord_mem_recurrentVectors_of_mem_directSumOps`.
- Proposition 2.11: `recurrentVectors_eq_diff_singleton_iInter_iUnion`,
  `isGδ_recurrentVectors`.
- Theorem 2.12: `unitCircleMulOps`, `mem_recurrentVectors_unitCircleMulOps_iff`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for formalization notes covering Remark 2.2
($\{T^n : n \ge 0\}$ vs. $\{T^n : n \ge 1\}$), nonzero-vector conditions ($Sx \neq 0$ in
Proposition 2.5, $\phi(x) \neq 0$ in Proposition 2.7, $x_i \neq 0$ in Proposition 2.10, and
intersection with $X \setminus \{0\}$ in Proposition 2.11), and two-way similarity in
Corollary 2.9.
-/

public section

namespace Papers.arxiv_1907_05930

open Filter Topology

section RecurrentVectorsDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The set $\mathrm{Rec}(\Gamma)$ of $\Gamma$-recurrent vectors for a subset
$\Gamma \subseteq \mathcal{B}(X)$: nonzero vectors $x \in X \setminus \{0\}$ for which there
exists a sequence $(T_k)_{k \in \mathbb{N}}$ in $\Gamma$ such that $T_k x \to x$ as
$k \to \infty$. -/
@[expose] def recurrentVectors (Γ : Set (X →L[ℂ] X)) : Set X :=
  {x : X | x ≠ 0 ∧ ∃ T : ℕ → X →L[ℂ] X,
    (∀ k : ℕ, T k ∈ Γ) ∧ Tendsto (fun k ↦ T k x) atTop (nhds x)}

/-- Definitional equality for `recurrentVectors`. -/
lemma recurrentVectors_def (Γ : Set (X →L[ℂ] X)) :
    recurrentVectors Γ =
      {x : X | x ≠ 0 ∧ ∃ T : ℕ → X →L[ℂ] X,
        (∀ k : ℕ, T k ∈ Γ) ∧ Tendsto (fun k ↦ T k x) atTop (nhds x)} :=
  rfl

/-- Membership characterization for `recurrentVectors`. -/
@[simp, grind =]
lemma mem_recurrentVectors_iff {Γ : Set (X →L[ℂ] X)} {x : X} :
    x ∈ recurrentVectors Γ ↔
      x ≠ 0 ∧ ∃ T : ℕ → X →L[ℂ] X,
        (∀ k : ℕ, T k ∈ Γ) ∧ Tendsto (fun k ↦ T k x) atTop (nhds x) :=
  Iff.rfl

/-- By definition, the zero vector never belongs to `recurrentVectors Γ`. -/
lemma zero_notMem_recurrentVectors (Γ : Set (X →L[ℂ] X)) : (0 : X) ∉ recurrentVectors Γ := by
  simp

/-- Every $\Gamma$-recurrent vector is nonzero. -/
lemma ne_zero_of_mem_recurrentVectors {Γ : Set (X →L[ℂ] X)} {x : X}
    (hx : x ∈ recurrentVectors Γ) : x ≠ 0 :=
  hx.1

/-- Monotonicity of `recurrentVectors` with respect to set inclusion. -/
lemma recurrentVectors_mono {Γ₁ Γ₂ : Set (X →L[ℂ] X)} (h : Γ₁ ⊆ Γ₂) :
    recurrentVectors Γ₁ ⊆ recurrentVectors Γ₂ := by
  rintro x ⟨hx0, T, hT, hlim⟩
  exact ⟨hx0, T, fun k ↦ h (hT k), hlim⟩

/-- The empty set of operators has no recurrent vectors. -/
@[simp]
lemma recurrentVectors_empty : recurrentVectors (∅ : Set (X →L[ℂ] X)) = ∅ := by
  ext x
  simp

/-- Any nonzero fixed vector of an operator $T \in \Gamma$ is $\Gamma$-recurrent. -/
lemma mem_recurrentVectors_of_mem_fix {Γ : Set (X →L[ℂ] X)} {T : X →L[ℂ] X} {x : X}
    (hT : T ∈ Γ) (hx : x ≠ 0) (hfix : T x = x) :
    x ∈ recurrentVectors Γ :=
  ⟨hx, fun _ ↦ T, fun _ ↦ hT, by simp [hfix]⟩

/-- Power iteration identity `(T ^ n) x = (⇑T)^[n] x` for a continuous linear operator. -/
lemma clm_pow_apply_eq_iterate (T : X →L[ℂ] X) (n : ℕ) (x : X) :
    (T ^ n) x = (⇑T)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih]

/-- The set $\mathrm{Rec}(T)$ of recurrent vectors for a single continuous linear operator
$T \in \mathcal{B}(X)$, defined via Mathlib's $\omega$-limit set `omegaLimit` along
`Filter.atTop`. -/
@[expose] def singleRecurrentVectors (T : X →L[ℂ] X) : Set X :=
  {x : X | x ∈ omegaLimit Filter.atTop (fun n y ↦ (⇑T)^[n] y) {x}}

/-- Definitional equality for `singleRecurrentVectors`. -/
lemma singleRecurrentVectors_def (T : X →L[ℂ] X) :
    singleRecurrentVectors T =
      {x : X | x ∈ omegaLimit Filter.atTop (fun n y ↦ (⇑T)^[n] y) {x}} :=
  rfl

/-- Membership characterization for `singleRecurrentVectors`. -/
@[simp, grind =]
lemma mem_singleRecurrentVectors_iff {T : X →L[ℂ] X} {x : X} :
    x ∈ singleRecurrentVectors T ↔
      x ∈ omegaLimit Filter.atTop (fun n y ↦ (⇑T)^[n] y) {x} :=
  Iff.rfl

/-- Sequential characterization of single-operator recurrence via `omegaLimit` for a continuous
linear operator $T \in \mathcal{B}(X)$ on a complex normed space: $x$ lies in its own
$\omega$-limit set under $(T^n)_{n \in \mathbb{N}}$ if and only if there exists a strictly
increasing sequence $\varphi : \mathbb{N} \to \mathbb{N}$ of positive integers such that
$T^{\varphi(n)} x \to x$ as $n \to \infty$. -/
theorem isRecurrentPt_clm_iff_exists_strictMono (T : X →L[ℂ] X) (x : X) :
    x ∈ omegaLimit Filter.atTop (fun n y ↦ (⇑T)^[n] y) {x} ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n : ℕ, 1 ≤ φ n) ∧
        Tendsto (fun n ↦ (T ^ φ n) x) atTop (nhds x) := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
  simp_rw [Filter.frequently_atTop]
  constructor
  · intro hx
    have hstep : ∀ k M : ℕ, ∃ n ≥ M, dist ((T ^ n) x) x < 1 / ((k : ℝ) + 1) := by
      intro k M
      have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨n, hnM, hnU⟩ := hx (Metric.ball x (1 / ((k : ℝ) + 1))) (Metric.ball_mem_nhds x hr) M
      rw [Metric.mem_ball, ← clm_pow_apply_eq_iterate] at hnU
      exact ⟨n, hnM, hnU⟩
    let φ : ℕ → ℕ :=
      Nat.rec (Classical.choose (hstep 0 1)) fun k prev ↦
        Classical.choose (hstep (k + 1) (prev + 1))
    have hφ_succ : ∀ k : ℕ, φ k < φ (k + 1) := fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hstep (k + 1) (φ k + 1))).1
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_succ
    have hφ_pos : ∀ n : ℕ, 1 ≤ φ n := fun n ↦
      le_trans (Classical.choose_spec (hstep 0 1)).1 (hφ_mono.monotone (Nat.zero_le n))
    have hφ_dist : ∀ n : ℕ, dist ((T ^ φ n) x) x < 1 / ((n : ℝ) + 1) := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (hstep 0 1)).2
      | succ k => exact (Classical.choose_spec (hstep (k + 1) (φ k + 1))).2
    refine ⟨φ, hφ_mono, hφ_pos, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hinv : 1 / ((n : ℝ) + 1) < ε := (one_div_lt hpos hε).mpr (by linarith)
    exact (hφ_dist n).trans hinv
  · rintro ⟨φ, hφ, _, hlim⟩
    intro U hU M
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually hU)
    refine ⟨φ (max N M), le_trans (le_max_right N M) (hφ.id_le (max N M)), ?_⟩
    rw [← clm_pow_apply_eq_iterate]
    exact hN (max N M) (le_max_left N M)

/-- Sequential characterization of membership in `singleRecurrentVectors T` for a continuous
linear operator $T \in \mathcal{B}(X)$. -/
lemma mem_singleRecurrentVectors_iff_exists_strictMono (T : X →L[ℂ] X) {x : X} :
    x ∈ singleRecurrentVectors T ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n : ℕ, 1 ≤ φ n) ∧
        Tendsto (fun n ↦ (T ^ φ n) x) atTop (nhds x) :=
  mem_singleRecurrentVectors_iff.trans (isRecurrentPt_clm_iff_exists_strictMono T x)

/-- A nonzero vector $x \in X \setminus \{0\}$ is recurrent for a single operator $T$ if and only
if it belongs to $\mathrm{Rec}(\{T^n : n \ge 1\})$. -/
theorem mem_recurrentVectors_range_pow_pos_iff (T : X →L[ℂ] X) {x : X} (hx : x ≠ 0) :
    x ∈ recurrentVectors {S : X →L[ℂ] X | ∃ n : ℕ, 1 ≤ n ∧ T ^ n = S} ↔
      x ∈ singleRecurrentVectors T := by
  rw [mem_singleRecurrentVectors_iff_exists_strictMono]
  constructor
  · rintro ⟨_, S, hS, hlim⟩
    choose k hk1 hkS using hS
    have hlim' : Tendsto (fun n ↦ (T ^ k n) x) atTop (nhds x) := by
      simpa only [hkS] using hlim
    by_cases hfin : (Set.range k).Finite
    · have : Finite (Set.range k) := hfin.to_subtype
      obtain ⟨⟨m, hm_rng⟩, hm_inf⟩ :=
        Finite.exists_infinite_fiber fun n : ℕ ↦ (⟨k n, ⟨n, rfl⟩⟩ : Set.range k)
      have hm_eq : {n : ℕ | k n = m} =
          (fun n : ℕ ↦ (⟨k n, ⟨n, rfl⟩⟩ : Set.range k)) ⁻¹' {⟨m, hm_rng⟩} := by
        ext n
        simp [Subtype.ext_iff]
      have hm_set_inf : {n : ℕ | k n = m}.Infinite := by
        rw [hm_eq]
        exact Set.infinite_coe_iff.mp hm_inf
      have hm_freq : ∃ᶠ n : ℕ in atTop, k n = m :=
        Filter.frequently_atTop.mpr fun N ↦ by
          obtain ⟨n, hn_mem, hn_gt⟩ := hm_set_inf.exists_gt N
          exact ⟨n, hn_gt.le, hn_mem⟩
      obtain ⟨n₀, hn₀⟩ := hm_set_inf.nonempty
      have hm1 : 1 ≤ m := hn₀ ▸ hk1 n₀
      have hfix : (T ^ m) x = x := by
        let flt : Filter ℕ := atTop ⊓ Filter.principal {n : ℕ | k n = m}
        have hflt_ne : flt.NeBot := Filter.frequently_iff_neBot.mp hm_freq
        have hsub : Tendsto (fun n ↦ (T ^ k n) x) flt (nhds x) :=
          hlim'.mono_left inf_le_left
        have hconst : Tendsto (fun _ : ℕ ↦ (T ^ m) x) flt (nhds x) := by
          refine hsub.congr' ?_
          filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with n hn
          rw [hn]
        exact tendsto_nhds_unique tendsto_const_nhds hconst
      refine ⟨fun n ↦ (n + 1) * m, ?_, ?_, ?_⟩
      · intro a b hab
        exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1)
          (Nat.pos_of_ne_zero (by omega))
      · intro n
        exact Nat.mul_pos (Nat.succ_pos n) (Nat.pos_of_ne_zero (by omega))
      · have hpow_fix : ∀ n : ℕ, (T ^ ((n + 1) * m)) x = x := by
          intro n
          induction n with
          | zero => simpa using hfix
          | succ n ih =>
            have hadd : (n + 1 + 1) * m = m + (n + 1) * m := by ring
            rw [hadd, pow_add, mul_apply_eq_comp, ih, hfix]
        simp only [hpow_fix]
        exact tendsto_const_nhds
    · have hunbdd : ∀ B N : ℕ, ∃ n : ℕ, N ≤ n ∧ B ≤ k n := by
        intro B N
        by_contra hnot
        push Not at hnot
        have hsub : Set.range k ⊆ (Finset.image k (Finset.range N) : Set ℕ) ∪ Set.Iio B := by
          rintro _ ⟨n, rfl⟩
          by_cases hn : n < N
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem k (Finset.mem_range.mpr hn)))
          · exact Or.inr (hnot n (Nat.le_of_not_gt hn))
        exact hfin (((Finset.image k (Finset.range N)).finite_toSet.union (Set.finite_Iio B)).subset
          hsub)
      let idx : ℕ → ℕ := Nat.rec (Classical.choose (hunbdd 1 0)) fun _ prev ↦
        Classical.choose (hunbdd (k prev + 1) (prev + 1))
      have hidx_k_mono : StrictMono (fun n ↦ k (idx n)) := by
        refine strictMono_nat_of_lt_succ fun n ↦ ?_
        have hspec := (Classical.choose_spec (hunbdd (k (idx n) + 1) (idx n + 1))).2
        exact Nat.lt_of_succ_le hspec
      have hidx_mono : StrictMono idx := by
        refine strictMono_nat_of_lt_succ fun n ↦ ?_
        have hspec := (Classical.choose_spec (hunbdd (k (idx n) + 1) (idx n + 1))).1
        exact Nat.lt_of_succ_le hspec
      exact ⟨fun n ↦ k (idx n), hidx_k_mono,
        fun n ↦ le_trans (hk1 (idx 0)) (hidx_k_mono.monotone (Nat.zero_le n)),
        hlim'.comp hidx_mono.tendsto_atTop⟩
  · rintro ⟨φ, hφ, hφ1, hlim⟩
    exact ⟨hx, fun n ↦ T ^ φ n, fun n ↦ ⟨φ n, hφ1 n, rfl⟩, hlim⟩

/-- Every nonzero recurrent vector of a single operator $T$ belongs to
$\mathrm{Rec}(\{T^n : n \ge 0\})$. -/
lemma mem_recurrentVectors_range_pow_of_mem_singleRecurrentVectors {T : X →L[ℂ] X} {x : X}
    (hx : x ≠ 0) (hrec : x ∈ singleRecurrentVectors T) :
    x ∈ recurrentVectors (Set.range fun n : ℕ ↦ T ^ n) := by
  refine recurrentVectors_mono ?_ ((mem_recurrentVectors_range_pow_pos_iff T hx).mpr hrec)
  rintro _ ⟨n, _, rfl⟩
  exact ⟨n, rfl⟩

end RecurrentVectorsDefs

section HypercyclicityAndExample

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A vector $x \in X$ is hypercyclic for a set $\Gamma \subseteq \mathcal{B}(X)$ if its orbit
$\{Tx : T \in \Gamma\}$ is dense in $X$. -/
@[expose] def isHypercyclicSetVector (Γ : Set (X →L[ℂ] X)) (x : X) : Prop :=
  Dense {y : X | ∃ T ∈ Γ, T x = y}

/-- Definitional equality for `isHypercyclicSetVector`. -/
lemma isHypercyclicSetVector_def (Γ : Set (X →L[ℂ] X)) (x : X) :
    isHypercyclicSetVector Γ x = Dense {y : X | ∃ T ∈ Γ, T x = y} :=
  rfl

/-- Equivalence characterizing `isHypercyclicSetVector`. -/
@[simp, grind =]
lemma isHypercyclicSetVector_iff {Γ : Set (X →L[ℂ] X)} {x : X} :
    isHypercyclicSetVector Γ x ↔ Dense {y : X | ∃ T ∈ Γ, T x = y} :=
  Iff.rfl

/-- For a single operator $T \in \mathcal{B}(X)$, `isHypercyclicSetVector` on the power family
$\{T^n : n \in \mathbb{N}\}$ coincides with density of the forward orbit
$\{T^n x : n \in \mathbb{N}\}$. -/
lemma isHypercyclicSetVector_range_pow_iff (T : X →L[ℂ] X) (x : X) :
    isHypercyclicSetVector (Set.range fun n : ℕ ↦ T ^ n) x ↔
      Dense (Set.range fun n : ℕ ↦ (T ^ n) x) := by
  have heq : {y : X | ∃ S ∈ Set.range (fun n : ℕ ↦ T ^ n), S x = y} =
      Set.range (fun n : ℕ ↦ (T ^ n) x) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨T ^ n, ⟨n, rfl⟩, rfl⟩
  rw [isHypercyclicSetVector_iff, heq]

/-- A set $\Gamma \subseteq \mathcal{B}(X)$ is hypercyclic if it admits a hypercyclic vector. -/
@[expose] def isHypercyclicSet (Γ : Set (X →L[ℂ] X)) : Prop :=
  ∃ x : X, isHypercyclicSetVector Γ x

/-- Definitional equality for `isHypercyclicSet`. -/
lemma isHypercyclicSet_def (Γ : Set (X →L[ℂ] X)) :
    isHypercyclicSet Γ = (∃ x : X, isHypercyclicSetVector Γ x) :=
  rfl

/-- Equivalence characterizing `isHypercyclicSet`. -/
@[simp, grind =]
lemma isHypercyclicSet_iff {Γ : Set (X →L[ℂ] X)} :
    isHypercyclicSet Γ ↔ ∃ x : X, isHypercyclicSetVector Γ x :=
  Iff.rfl

/-- For a single operator $T \in \mathcal{B}(X)$, `isHypercyclicSet` on $\{T^n : n \in \mathbb{N}\}$
coincides with existence of a vector with dense forward orbit under $T$. -/
lemma isHypercyclicSet_range_pow_iff (T : X →L[ℂ] X) :
    isHypercyclicSet (Set.range fun n : ℕ ↦ T ^ n) ↔
      ∃ x : X, Dense (Set.range fun n : ℕ ↦ (T ^ n) x) := by
  simp only [isHypercyclicSet_iff, isHypercyclicSetVector_range_pow_iff]

/-- Every nonzero hypercyclic vector for $\Gamma$ is $\Gamma$-recurrent. -/
theorem mem_recurrentVectors_of_isHypercyclicSetVector {Γ : Set (X →L[ℂ] X)} {x : X}
    (hx : x ≠ 0) (hhc : isHypercyclicSetVector Γ x) :
    x ∈ recurrentVectors Γ := by
  have hex : ∀ n : ℕ, ∃ T ∈ Γ, ‖T x - x‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, hy_ball, T, hT, rfl⟩ :=
      Metric.dense_iff.mp hhc x (1 / ((n : ℝ) + 1)) hpos
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    exact ⟨T, hT, hy_ball⟩
  choose T hT hnorm using hex
  refine ⟨hx, T, hT, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hnorm n).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- On any nontrivial complex normed space, every hypercyclic vector for $\Gamma$ is automatically
nonzero and hence $\Gamma$-recurrent. -/
theorem mem_recurrentVectors_of_isHypercyclicSetVector_nontrivial [Nontrivial X]
    {Γ : Set (X →L[ℂ] X)} {x : X} (hhc : isHypercyclicSetVector Γ x) :
    x ∈ recurrentVectors Γ := by
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu⟩ := exists_ne (0 : X)
    obtain ⟨y, hy_ball, T, _, hTx⟩ :=
      Metric.dense_iff.mp hhc u ‖u‖ (norm_pos_iff.mpr hu)
    rw [map_zero] at hTx
    subst hTx
    rw [Metric.mem_ball, dist_zero_left] at hy_ball
    exact lt_irrefl ‖u‖ hy_ball
  exact mem_recurrentVectors_of_isHypercyclicSetVector hx hhc

/-- The set $\{a_n I : n \in \mathbb{N}\} \subseteq \mathcal{B}(X)$ of scalar multiples of the
identity operator associated to a sequence $a : \mathbb{N} \to \mathbb{C}$. -/
@[expose] def scalarMulFamily (a : ℕ → ℂ) : Set (X →L[ℂ] X) :=
  Set.range fun n : ℕ ↦ a n • ContinuousLinearMap.id ℂ X

/-- Definitional equality for `scalarMulFamily`. -/
lemma scalarMulFamily_def (a : ℕ → ℂ) :
    scalarMulFamily (X := X) a = Set.range fun n : ℕ ↦ a n • ContinuousLinearMap.id ℂ X :=
  rfl

/-- Membership characterization for `scalarMulFamily`. -/
@[simp]
lemma mem_scalarMulFamily_iff {a : ℕ → ℂ} {T : X →L[ℂ] X} :
    T ∈ scalarMulFamily a ↔ ∃ n : ℕ, a n • ContinuousLinearMap.id ℂ X = T :=
  Iff.rfl

/-- If $a_n \to 1$ in $\mathbb{C}$, then every nonzero vector $x \in X \setminus \{0\}$ is
recurrent for $\{a_n I : n \in \mathbb{N}\}$. -/
theorem recurrentVectors_scalarMulFamily_of_tendsto_one {a : ℕ → ℂ}
    (ha : Tendsto a atTop (nhds 1)) :
    recurrentVectors (scalarMulFamily a) = {x : X | x ≠ 0} := by
  ext x
  simp only [mem_recurrentVectors_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _
  refine ⟨fun n ↦ a n • ContinuousLinearMap.id ℂ X, fun n ↦ ⟨n, rfl⟩, ?_⟩
  have hsmul : Tendsto (fun n ↦ a n • x) atTop (nhds ((1 : ℂ) • x)) :=
    ha.smul_const x
  simpa only [smul_apply, ContinuousLinearMap.id_apply, one_smul] using hsmul

/-- On any nontrivial complex normed space $X$, if $a_n \to 1$, the family
$\{a_n I : n \in \mathbb{N}\}$ admits no hypercyclic vectors. -/
theorem not_isHypercyclicSet_scalarMulFamily_of_tendsto_one [Nontrivial X] {a : ℕ → ℂ}
    (ha : Tendsto a atTop (nhds (1 : ℂ))) :
    ¬ isHypercyclicSet (scalarMulFamily (X := X) a) := by
  rintro ⟨x, hhc⟩
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ha (1 : ℝ) zero_lt_one)
  let M : ℝ :=
    max ((Finset.range (R + 1)).sup' Finset.nonempty_range_add_one fun n ↦ ‖a n‖) 2
  have hM_bound : ∀ n : ℕ, ‖a n‖ ≤ M := by
    intro n
    by_cases hn : n ≤ R
    · exact le_trans
        (Finset.le_sup' (fun m ↦ ‖a m‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
        (le_max_left _ _)
    · have hdist := hR n (Nat.le_of_not_ge hn)
      rw [Complex.dist_eq] at hdist
      have hle : ‖a n‖ ≤ ‖(1 : ℂ)‖ + ‖a n - 1‖ := norm_le_insert' (a n) 1
      norm_num at hle
      exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨u, hu⟩ := @exists_ne X _ 0
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let c : ℝ := (M * ‖x‖ + 2) / ‖u‖
  let target : X := (c : ℂ) • u
  obtain ⟨y, hy_ball, _, ⟨n, rfl⟩, rfl⟩ :=
    Metric.dense_iff.mp hhc target 1 zero_lt_one
  rw [Metric.mem_ball, dist_eq_norm, smul_apply, ContinuousLinearMap.id_apply] at hy_ball
  have htarget_norm : ‖target‖ = M * ‖x‖ + 2 := by
    have hc_nonneg : 0 ≤ c := by
      have : 0 ≤ M := le_trans (by norm_num) (le_max_right _ _)
      positivity
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
    dsimp [c]
    rw [div_mul_cancel₀ _ hu_pos.ne']
  have horb_norm : ‖a n • x‖ ≤ M * ‖x‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM_bound n) (norm_nonneg x)
  have htri : ‖target‖ ≤ ‖a n • x - target‖ + ‖a n • x‖ := by
    have h1 := norm_le_insert' target (a n • x)
    rw [norm_sub_rev] at h1
    linarith
  linarith

/-- Every nontrivial complex normed space admits a subset $\Gamma \subseteq \mathcal{B}(X)$ having
recurrent vectors without being hypercyclic. -/
theorem exists_nonempty_recurrentVectors_of_nontrivial [Nontrivial X] :
    ∃ Γ : Set (X →L[ℂ] X), (recurrentVectors Γ).Nonempty ∧ ¬ isHypercyclicSet Γ := by
  refine ⟨scalarMulFamily (fun _ ↦ 1), ?_,
    not_isHypercyclicSet_scalarMulFamily_of_tendsto_one tendsto_const_nhds⟩
  rw [recurrentVectors_scalarMulFamily_of_tendsto_one tendsto_const_nhds]
  exact exists_ne (0 : X)

end HypercyclicityAndExample

section CommutantAndSimilarity

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The commutant $\{\Gamma\}' = \{S \in \mathcal{B}(X) : TS = ST \text{ for all } T \in \Gamma\}$
of a set $\Gamma \subseteq \mathcal{B}(X)$. -/
@[expose] def commutantSet (Γ : Set (X →L[ℂ] X)) : Set (X →L[ℂ] X) :=
  {S : X →L[ℂ] X | ∀ T ∈ Γ, T * S = S * T}

/-- Definitional equality for `commutantSet`. -/
lemma commutantSet_def (Γ : Set (X →L[ℂ] X)) :
    commutantSet Γ = {S : X →L[ℂ] X | ∀ T ∈ Γ, T * S = S * T} :=
  rfl

/-- Membership characterization for `commutantSet`. -/
@[simp, grind =]
lemma mem_commutantSet_iff {Γ : Set (X →L[ℂ] X)} {S : X →L[ℂ] X} :
    S ∈ commutantSet Γ ↔ ∀ T ∈ Γ, T * S = S * T :=
  Iff.rfl

/-- If $x \in \mathrm{Rec}(\Gamma)$ and $S \in \{\Gamma\}'$ satisfies $Sx \neq 0$, then
$Sx \in \mathrm{Rec}(\Gamma)$. -/
theorem map_mem_recurrentVectors_of_mem_commutantSet {Γ : Set (X →L[ℂ] X)} {x : X}
    {S : X →L[ℂ] X} (hx : x ∈ recurrentVectors Γ) (hS : S ∈ commutantSet Γ) (hSx : S x ≠ 0) :
    S x ∈ recurrentVectors Γ := by
  obtain ⟨_, T, hT, hlim⟩ := hx
  refine ⟨hSx, T, hT, ?_⟩
  have hcont : Tendsto (fun k ↦ S (T k x)) atTop (nhds (S x)) :=
    (S.continuous.tendsto x).comp hlim
  refine hcont.congr fun k ↦ ?_
  have hcomm := congrArg (fun L : X →L[ℂ] X ↦ L x) (hS (T k) (hT k))
  simpa only [mul_apply_eq_comp] using hcomm.symm

/-- If $x \in \mathrm{Rec}(\Gamma)$ and $\alpha \in \mathbb{C} \setminus \{0\}$, then
$\alpha x \in \mathrm{Rec}(\Gamma)$. -/
theorem smul_mem_recurrentVectors_of_ne_zero {Γ : Set (X →L[ℂ] X)} {x : X} {α : ℂ}
    (hx : x ∈ recurrentVectors Γ) (hα : α ≠ 0) :
    α • x ∈ recurrentVectors Γ := by
  have hcomm : α • ContinuousLinearMap.id ℂ X ∈ commutantSet Γ := by
    intro T _
    ext y
    simp
  have hne : (α • ContinuousLinearMap.id ℂ X) x ≠ 0 := by
    simpa [smul_eq_zero, hα] using hx.1
  simpa using map_mem_recurrentVectors_of_mem_commutantSet hx hcomm hne

/-- A set $\Gamma \subseteq \mathcal{B}(X)$ is quasi-similar to $\Gamma_1 \subseteq \mathcal{B}(Y)$
if there exists a continuous map $\phi : X \to Y$ with dense range such that for every
$T \in \Gamma$ there exists $S \in \Gamma_1$ satisfying $S \circ \phi = \phi \circ T$. -/
@[expose] def IsQuasiSimilarTo (Γ : Set (X →L[ℂ] X)) (Γ₁ : Set (Y →L[ℂ] Y)) : Prop :=
  ∃ φ : X → Y, Continuous φ ∧ DenseRange φ ∧ ∀ T ∈ Γ, ∃ S ∈ Γ₁, S ∘ φ = φ ∘ T

/-- Definitional equality for `IsQuasiSimilarTo`. -/
lemma isQuasiSimilarTo_def (Γ : Set (X →L[ℂ] X)) (Γ₁ : Set (Y →L[ℂ] Y)) :
    IsQuasiSimilarTo Γ Γ₁ =
      (∃ φ : X → Y, Continuous φ ∧ DenseRange φ ∧ ∀ T ∈ Γ, ∃ S ∈ Γ₁, S ∘ φ = φ ∘ T) :=
  rfl

/-- Equivalence characterizing `IsQuasiSimilarTo`. -/
lemma isQuasiSimilarTo_iff {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)} :
    IsQuasiSimilarTo Γ Γ₁ ↔
      ∃ φ : X → Y, Continuous φ ∧ DenseRange φ ∧ ∀ T ∈ Γ, ∃ S ∈ Γ₁, S ∘ φ = φ ∘ T :=
  Iff.rfl

/-- Quasi-similarity is reflexive. -/
lemma IsQuasiSimilarTo.refl (Γ : Set (X →L[ℂ] X)) : IsQuasiSimilarTo Γ Γ :=
  ⟨id, continuous_id, denseRange_id, fun T hT ↦ ⟨T, hT, rfl⟩⟩

/-- Two sets $\Gamma \subseteq \mathcal{B}(X)$ and $\Gamma_1 \subseteq \mathcal{B}(Y)$ are
similar via a zero-preserving homeomorphism $\phi : X \simeq_t Y$ intertwining $\Gamma$ and
$\Gamma_1$ in both directions. -/
@[expose] def IsSimilarTo (Γ : Set (X →L[ℂ] X)) (Γ₁ : Set (Y →L[ℂ] Y)) : Prop :=
  ∃ φ : X ≃ₜ Y, φ 0 = 0 ∧ (∀ T ∈ Γ, ∃ S ∈ Γ₁, S ∘ φ = φ ∘ T) ∧
    ∀ S ∈ Γ₁, ∃ T ∈ Γ, T ∘ φ.symm = φ.symm ∘ S

/-- Definitional equality for `IsSimilarTo`. -/
lemma isSimilarTo_def (Γ : Set (X →L[ℂ] X)) (Γ₁ : Set (Y →L[ℂ] Y)) :
    IsSimilarTo Γ Γ₁ =
      (∃ φ : X ≃ₜ Y, φ 0 = 0 ∧ (∀ T ∈ Γ, ∃ S ∈ Γ₁, S ∘ φ = φ ∘ T) ∧
        ∀ S ∈ Γ₁, ∃ T ∈ Γ, T ∘ φ.symm = φ.symm ∘ S) :=
  rfl

/-- Equivalence characterizing `IsSimilarTo`. -/
lemma isSimilarTo_iff {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)} :
    IsSimilarTo Γ Γ₁ ↔
      ∃ φ : X ≃ₜ Y, φ 0 = 0 ∧ (∀ T ∈ Γ, ∃ S ∈ Γ₁, S ∘ φ = φ ∘ T) ∧
        ∀ S ∈ Γ₁, ∃ T ∈ Γ, T ∘ φ.symm = φ.symm ∘ S :=
  Iff.rfl

/-- Similarity implies quasi-similarity. -/
lemma IsSimilarTo.isQuasiSimilarTo {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : IsSimilarTo Γ Γ₁) : IsQuasiSimilarTo Γ Γ₁ := by
  obtain ⟨φ, _, hfwd, _⟩ := h
  exact ⟨φ, φ.continuous, φ.surjective.denseRange, hfwd⟩

/-- Similarity is reflexive. -/
lemma IsSimilarTo.refl (Γ : Set (X →L[ℂ] X)) : IsSimilarTo Γ Γ :=
  ⟨Homeomorph.refl X, rfl, fun T hT ↦ ⟨T, hT, rfl⟩, fun S hS ↦ ⟨S, hS, rfl⟩⟩

/-- Similarity is symmetric. -/
lemma IsSimilarTo.symm {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : IsSimilarTo Γ Γ₁) : IsSimilarTo Γ₁ Γ := by
  obtain ⟨φ, h0, hfwd, hbwd⟩ := h
  refine ⟨φ.symm, ?_, hbwd, ?_⟩
  · rw [← h0, φ.symm_apply_apply]
  · simpa using hfwd

/-- Any continuous map $\phi : X \to Y$ intertwining $\Gamma$ into $\Gamma_1$ sends every
$x \in \mathrm{Rec}(\Gamma)$ with $\phi(x) \neq 0$ into $\mathrm{Rec}(\Gamma_1)$. -/
theorem continuous_intertwine_mem_recurrentVectors {Γ : Set (X →L[ℂ] X)}
    {Γ₁ : Set (Y →L[ℂ] Y)} {φ : X → Y} (hφ : Continuous φ)
    (hint : ∀ T ∈ Γ, ∃ S ∈ Γ₁, S ∘ φ = φ ∘ T) {x : X} (hx : x ∈ recurrentVectors Γ)
    (hφx : φ x ≠ 0) :
    φ x ∈ recurrentVectors Γ₁ := by
  obtain ⟨_, T, hT, hlim⟩ := hx
  choose S hS hcomm using fun k ↦ hint (T k) (hT k)
  refine ⟨hφx, S, hS, ?_⟩
  have hcont : Tendsto (fun k ↦ φ (T k x)) atTop (nhds (φ x)) :=
    (hφ.tendsto x).comp hlim
  refine hcont.congr fun k ↦ ?_
  exact (congrFun (hcomm k) x).symm

/-- If $\Gamma$ is quasi-similar to $\Gamma_1$ via $\phi$, then $\phi(x) \in \mathrm{Rec}(\Gamma_1)$
for every $x \in \mathrm{Rec}(\Gamma)$ with $\phi(x) \neq 0$. -/
theorem IsQuasiSimilarTo.exists_map_mem_recurrentVectors {Γ : Set (X →L[ℂ] X)}
    {Γ₁ : Set (Y →L[ℂ] Y)} (h : IsQuasiSimilarTo Γ Γ₁) :
    ∃ φ : X → Y, Continuous φ ∧ DenseRange φ ∧
      ∀ x ∈ recurrentVectors Γ, φ x ≠ 0 → φ x ∈ recurrentVectors Γ₁ := by
  obtain ⟨φ, hcont, hdense, hint⟩ := h
  exact ⟨φ, hcont, hdense, fun x hx hφx ↦
    continuous_intertwine_mem_recurrentVectors hcont hint hx hφx⟩

/-- If a zero-preserving homeomorphism $\phi : X \simeq_t Y$ intertwines $\Gamma$ and $\Gamma_1$
in both directions, then $\phi(\mathrm{Rec}(\Gamma)) = \mathrm{Rec}(\Gamma_1)$. -/
theorem homeomorph_intertwine_image_recurrentVectors_eq {Γ : Set (X →L[ℂ] X)}
    {Γ₁ : Set (Y →L[ℂ] Y)} (φ : X ≃ₜ Y) (h0 : φ 0 = 0)
    (hfwd : ∀ T ∈ Γ, ∃ S ∈ Γ₁, S ∘ φ = φ ∘ T)
    (hbwd : ∀ S ∈ Γ₁, ∃ T ∈ Γ, T ∘ φ.symm = φ.symm ∘ S) :
    φ '' recurrentVectors Γ = recurrentVectors Γ₁ := by
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hφx : φ x ≠ 0 := by
      intro hzero
      exact hx.1 (φ.injective (hzero.trans h0.symm))
    exact continuous_intertwine_mem_recurrentVectors φ.continuous hfwd hx hφx
  · intro hy
    have hsymm0 : φ.symm 0 = 0 := by
      rw [← h0, φ.symm_apply_apply]
    have hφy : φ.symm y ≠ 0 := by
      intro hzero
      exact hy.1 (φ.symm.injective (hzero.trans hsymm0.symm))
    exact ⟨φ.symm y,
      continuous_intertwine_mem_recurrentVectors φ.symm.continuous hbwd hy hφy,
      φ.apply_symm_apply y⟩

/-- If $\Gamma$ and $\Gamma_1$ are similar via a zero-preserving homeomorphism $\phi$, then
$\phi(\mathrm{Rec}(\Gamma)) = \mathrm{Rec}(\Gamma_1)$. -/
theorem IsSimilarTo.exists_image_recurrentVectors_eq {Γ : Set (X →L[ℂ] X)}
    {Γ₁ : Set (Y →L[ℂ] Y)} (h : IsSimilarTo Γ Γ₁) :
    ∃ φ : X ≃ₜ Y, φ '' recurrentVectors Γ = recurrentVectors Γ₁ := by
  obtain ⟨φ, h0, hfwd, hbwd⟩ := h
  exact ⟨φ, homeomorph_intertwine_image_recurrentVectors_eq φ h0 hfwd hbwd⟩

end CommutantAndSimilarity

section DirectSumRecurrentVectors

/-- The coordinatewise direct sum $\bigoplus_{i} T_i$ of a family of bounded linear
operators. -/
@[expose] def directSumOp {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (T : ∀ i, X i →L[ℂ] X i) : (∀ i, X i) →L[ℂ] (∀ i, X i) :=
  ContinuousLinearMap.pi fun i ↦ (T i).comp (ContinuousLinearMap.proj i)

@[simp]
lemma directSumOp_apply {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (T : ∀ i, X i →L[ℂ] X i) (x : ∀ i, X i) (i : ι) :
    directSumOp T x i = T i (x i) :=
  rfl

/-- The direct sum $\bigoplus_{i} \Gamma_i$ of a family of operator sets. -/
@[expose] def directSumOps {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (Γ : ∀ i, Set (X i →L[ℂ] X i)) : Set ((∀ i, X i) →L[ℂ] (∀ i, X i)) :=
  {S | ∃ T : ∀ i, X i →L[ℂ] X i, (∀ i, T i ∈ Γ i) ∧ S = directSumOp T}

/-- Definitional equality for `directSumOps`. -/
lemma directSumOps_def {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (Γ : ∀ i, Set (X i →L[ℂ] X i)) :
    directSumOps Γ = {S | ∃ T : ∀ i, X i →L[ℂ] X i, (∀ i, T i ∈ Γ i) ∧ S = directSumOp T} :=
  rfl

/-- Membership characterization for `directSumOps`. -/
@[simp]
lemma mem_directSumOps_iff {ι : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {Γ : ∀ i, Set (X i →L[ℂ] X i)} {S : (∀ i, X i) →L[ℂ] (∀ i, X i)} :
    S ∈ directSumOps Γ ↔ ∃ T : ∀ i, X i →L[ℂ] X i, (∀ i, T i ∈ Γ i) ∧ S = directSumOp T :=
  Iff.rfl

/-- If $x \in \mathrm{Rec}(\bigoplus_{i} \Gamma_i)$, then $x_i \in \mathrm{Rec}(\Gamma_i)$ for
every index $i$ with $x_i \neq 0$. -/
theorem coord_mem_recurrentVectors_of_mem_directSumOps {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {Γ : ∀ i, Set (X i →L[ℂ] X i)} {x : ∀ i, X i}
    (hx : x ∈ recurrentVectors (directSumOps Γ)) (i : ι) (hxi : x i ≠ 0) :
    x i ∈ recurrentVectors (Γ i) := by
  obtain ⟨_, S, hS, hlim⟩ := hx
  choose T hT hSeq using hS
  refine ⟨hxi, fun k ↦ T k i, fun k ↦ hT k i, ?_⟩
  have hcoord : Tendsto (fun k ↦ S k x i) atTop (nhds (x i)) :=
    (tendsto_pi_nhds.mp hlim) i
  refine hcoord.congr fun k ↦ ?_
  rw [hSeq k, directSumOp_apply]

end DirectSumRecurrentVectors

section GDeltaAndCircleMultipliers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Intersection formula for $\mathrm{Rec}(\Gamma)$ on any complex normed space:
$$\mathrm{Rec}(\Gamma) = (X \setminus \{0\}) \cap \bigcap_{n \ge 1} \bigcup_{T \in \Gamma}
  \left\{x \in X : \|Tx - x\| < \frac{1}{n}\right\}.$$ -/
theorem recurrentVectors_eq_diff_singleton_iInter_iUnion (Γ : Set (X →L[ℂ] X)) :
    recurrentVectors Γ =
      ({(0 : X)}ᶜ) ∩ ⋂ n : ℕ, ⋃ T ∈ Γ, {x : X | ‖T x - x‖ < 1 / ((n : ℝ) + 1)} := by
  ext x
  simp only [mem_recurrentVectors_iff, Set.mem_inter_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨T, hT, hlim⟩ n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim (1 / ((n : ℝ) + 1)) hpos).exists
    rw [dist_eq_norm] at hk
    exact ⟨T k, hT k, hk⟩
  · intro hall
    choose T hT hnorm using hall
    refine ⟨T, hT, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hnorm n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The set $\mathrm{Rec}(\Gamma)$ of $\Gamma$-recurrent vectors is always a $G_\delta$ subset
of $X$. -/
theorem isGδ_recurrentVectors (Γ : Set (X →L[ℂ] X)) : IsGδ (recurrentVectors Γ) := by
  rw [recurrentVectors_eq_diff_singleton_iInter_iUnion]
  refine isClosed_singleton.isOpen_compl.isGδ.inter ?_
  refine IsGδ.iInter fun n ↦ IsOpen.isGδ ?_
  refine isOpen_iUnion fun T ↦ isOpen_iUnion fun _ ↦ ?_
  exact isOpen_lt (T.continuous.sub continuous_id).norm continuous_const

/-- The weighted operator family $\{\lambda_T T : T \in \Gamma\}$ associated to unimodular scalars
$\lambda : \Gamma \to \mathbb{C}$. -/
@[expose] def unitCircleMulOps (Γ : Set (X →L[ℂ] X)) (lam : Γ → ℂ) : Set (X →L[ℂ] X) :=
  Set.range fun T : Γ ↦ lam T • T.1

/-- Definitional equality for `unitCircleMulOps`. -/
lemma unitCircleMulOps_def (Γ : Set (X →L[ℂ] X)) (lam : Γ → ℂ) :
    unitCircleMulOps Γ lam = Set.range fun T : Γ ↦ lam T • T.1 :=
  rfl

/-- Membership characterization for `unitCircleMulOps`. -/
@[simp]
lemma mem_unitCircleMulOps_iff {Γ : Set (X →L[ℂ] X)} {lam : Γ → ℂ} {S : X →L[ℂ] X} :
    S ∈ unitCircleMulOps Γ lam ↔ ∃ T : Γ, lam T • T.1 = S :=
  Iff.rfl

private lemma tendsto_pow_one_of_norm_eq_one {ρ : ℂ} (hρ : ‖ρ‖ = 1) :
    ∀ ε > 0, ∃ m : ℕ, 1 ≤ m ∧ ‖ρ ^ m - 1‖ < ε := by
  intro ε hε
  let A : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hA : IsCompact A := isCompact_closedBall (0 : ℂ) 1
  have hmem : ∀ n : ℕ, ρ ^ n ∈ A := fun n ↦ by
    simp [A, Metric.mem_closedBall, norm_pow, hρ]
  obtain ⟨x, _, φ, hφ, hx⟩ := hA.tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hx (ε / 2) (half_pos hε))
  let p : ℕ := φ N
  let q : ℕ := φ (N + 1)
  have hpq : p < q := hφ (Nat.lt_succ_self N)
  refine ⟨q - p, Nat.sub_pos_of_lt hpq, ?_⟩
  have hdiff : ‖ρ ^ q - ρ ^ p‖ < ε := by
    have hp_dist : dist (ρ ^ p) x < ε / 2 := hN N le_rfl
    have hq_dist : dist (ρ ^ q) x < ε / 2 := hN (N + 1) (Nat.le_succ N)
    calc ‖ρ ^ q - ρ ^ p‖ = dist (ρ ^ q) (ρ ^ p) := (dist_eq_norm _ _).symm
      _ ≤ dist (ρ ^ q) x + dist x (ρ ^ p) := dist_triangle _ _ _
      _ = dist (ρ ^ q) x + dist (ρ ^ p) x := by rw [dist_comm x (ρ ^ p)]
      _ < ε / 2 + ε / 2 := add_lt_add hq_dist hp_dist
      _ = ε := add_halves ε
  have hfac : ρ ^ q - ρ ^ p = ρ ^ p * (ρ ^ (q - p) - 1) := by
    have hq_eq : q = p + (q - p) := (Nat.add_sub_cancel' hpq.le).symm
    conv_lhs => rw [hq_eq, pow_add]
    ring
  rw [hfac, norm_mul, norm_pow, hρ, one_pow, one_mul] at hdiff
  exact hdiff

private lemma mem_recurrentVectors_of_unitCircle_semigroup {Γ : Set (X →L[ℂ] X)}
    (hmul : ∀ T ∈ Γ, ∀ S ∈ Γ, T * S ∈ Γ) {x : X} (hx0 : x ≠ 0) {ρ : ℂ} (hρ : ‖ρ‖ = 1)
    {T₀ : ℕ → X →L[ℂ] X} (hT₀ : ∀ k : ℕ, T₀ k ∈ Γ)
    (hlim₀ : Tendsto (fun k ↦ T₀ k x) atTop (nhds (ρ • x))) :
    x ∈ recurrentVectors Γ := by
  let F : Set ℂ := {μ : ℂ | ‖μ‖ = 1 ∧ ∃ S : ℕ → X →L[ℂ] X,
    (∀ k : ℕ, S k ∈ Γ) ∧ Tendsto (fun k ↦ S k x) atTop (nhds (μ • x))}
  have hF_mul : ∀ μ₁ ∈ F, ∀ μ₂ ∈ F, μ₁ * μ₂ ∈ F := by
    rintro μ₁ ⟨hμ₁, S₁, hS₁, hlim₁⟩ μ₂ ⟨hμ₂, S₂, hS₂, hlim₂⟩
    refine ⟨by rw [norm_mul, hμ₁, hμ₂, one_mul], ?_⟩
    have hex : ∀ n : ℕ, ∃ S ∈ Γ, ‖S x - (μ₁ * μ₂) • x‖ < 1 / ((n : ℝ) + 1) := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_nhds.mp hlim₁ (ε / 2) (half_pos hε)).exists
      rw [dist_eq_norm] at hk₁
      let M : ℝ := ‖S₁ k₁‖ + 1
      have hM : 0 < M := by positivity
      obtain ⟨k₂, hk₂⟩ :=
        (Metric.tendsto_nhds.mp hlim₂ (ε / (2 * M)) (div_pos hε (by positivity))).exists
      rw [dist_eq_norm] at hk₂
      refine ⟨S₁ k₁ * S₂ k₂, hmul (S₁ k₁) (hS₁ k₁) (S₂ k₂) (hS₂ k₂), ?_⟩
      have hrewrite : (S₁ k₁ * S₂ k₂) x - (μ₁ * μ₂) • x =
          S₁ k₁ (S₂ k₂ x - μ₂ • x) + μ₂ • (S₁ k₁ x - μ₁ • x) := by
        simp only [mul_apply_eq_comp, map_sub, map_smul, smul_sub, smul_smul, mul_comm μ₂ μ₁]
        abel
      rw [hrewrite]
      calc ‖S₁ k₁ (S₂ k₂ x - μ₂ • x) + μ₂ • (S₁ k₁ x - μ₁ • x)‖
          ≤ ‖S₁ k₁ (S₂ k₂ x - μ₂ • x)‖ + ‖μ₂ • (S₁ k₁ x - μ₁ • x)‖ := norm_add_le _ _
        _ ≤ ‖S₁ k₁‖ * ‖S₂ k₂ x - μ₂ • x‖ + ‖μ₂‖ * ‖S₁ k₁ x - μ₁ • x‖ := by
          rw [norm_smul]
          exact add_le_add ((S₁ k₁).le_opNorm _) le_rfl
        _ < M * (ε / (2 * M)) + 1 * (ε / 2) := by
          have h1 : ‖S₁ k₁‖ * ‖S₂ k₂ x - μ₂ • x‖ ≤ M * (ε / (2 * M)) :=
            mul_le_mul (by linarith) hk₂.le (norm_nonneg _) hM.le
          have h2 : ‖μ₂‖ * ‖S₁ k₁ x - μ₁ • x‖ < 1 * (ε / 2) := by
            rw [hμ₂]
            exact mul_lt_mul_of_pos_left hk₁ zero_lt_one
          exact add_lt_add_of_le_of_lt h1 h2
        _ = ε := by
          have hcancel : M * (ε / (2 * M)) = ε / 2 := by
            field_simp [hM.ne']
          rw [hcancel, one_mul, add_halves]
    choose S hS hbound using hex
    refine ⟨S, hS, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hbound n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hF_closed : ∀ μ : ℂ, (∀ ε > 0, ∃ ν ∈ F, ‖ν - μ‖ < ε) → μ ∈ F := by
    intro μ happrox
    have hμ_norm : ‖μ‖ = 1 := by
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨ν, hν, hdist⟩ := happrox ε hε
        calc ‖μ‖ ≤ ‖ν‖ + ‖μ - ν‖ := norm_le_insert' μ ν
          _ = 1 + ‖ν - μ‖ := by rw [hν.1, norm_sub_rev]
          _ ≤ 1 + ε := by linarith
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨ν, hν, hdist⟩ := happrox ε hε
        have hle : ‖ν‖ ≤ ‖μ‖ + ‖ν - μ‖ := norm_le_insert' ν μ
        rw [hν.1] at hle
        linarith
    have hex : ∀ n : ℕ, ∃ S ∈ Γ, ‖S x - μ • x‖ < 1 / ((n : ℝ) + 1) := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let δ : ℝ := ε / (2 * (‖x‖ + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨ν, ⟨_, S, hS, hlimS⟩, hνμ⟩ := happrox δ hδ
      obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlimS (ε / 2) (half_pos hε)).exists
      rw [dist_eq_norm] at hk
      refine ⟨S k, hS k, ?_⟩
      calc ‖S k x - μ • x‖ = ‖(S k x - ν • x) + (ν - μ) • x‖ := by
            rw [sub_smul]
            abel_nf
        _ ≤ ‖S k x - ν • x‖ + ‖(ν - μ) • x‖ := norm_add_le _ _
        _ = ‖S k x - ν • x‖ + ‖ν - μ‖ * ‖x‖ := by rw [norm_smul]
        _ < ε / 2 + δ * (‖x‖ + 1) := by
            have hx_lt : ‖ν - μ‖ * ‖x‖ < δ * (‖x‖ + 1) :=
              mul_lt_mul'' hνμ (lt_add_one _) (norm_nonneg _) (norm_nonneg _)
            linarith
        _ = ε := by
            dsimp [δ]
            have hne : ‖x‖ + 1 ≠ 0 := by positivity
            field_simp [hne]
            ring
    choose S hS hbound using hex
    refine ⟨hμ_norm, S, hS, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hbound n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hρ_mem : ρ ∈ F := ⟨hρ, T₀, hT₀, hlim₀⟩
  have hF_pow : ∀ m : ℕ, 1 ≤ m → ρ ^ m ∈ F := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simpa using hρ_mem
    | succ d ih =>
      have hpow : ρ ^ (1 + (d + 1)) = ρ ^ (1 + d) * ρ := by
        rw [← Nat.add_assoc, pow_succ]
      rw [hpow]
      exact hF_mul _ (ih (Nat.le_add_right 1 d)) ρ hρ_mem
  have hone_mem : (1 : ℂ) ∈ F := by
    refine hF_closed 1 fun ε hε ↦ ?_
    obtain ⟨m, hm, hdist⟩ := tendsto_pow_one_of_norm_eq_one hρ ε hε
    exact ⟨ρ ^ m, hF_pow m hm, hdist⟩
  obtain ⟨_, S, hS, hlimS⟩ := hone_mem
  refine ⟨hx0, S, hS, ?_⟩
  simpa only [one_smul] using hlimS

private lemma unitCircleMulOps_mul_closed {Γ : Set (X →L[ℂ] X)}
    (hmul : ∀ T ∈ Γ, ∀ S ∈ Γ, T * S ∈ Γ) {lam : Γ → ℂ}
    (hsem : ∀ T S : Γ, lam ⟨T.1 * S.1, hmul T.1 T.2 S.1 S.2⟩ = lam T * lam S) :
    ∀ T ∈ unitCircleMulOps Γ lam, ∀ S ∈ unitCircleMulOps Γ lam, T * S ∈ unitCircleMulOps Γ lam := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  let prodOp : Γ := ⟨A.1 * B.1, hmul A.1 A.2 B.1 B.2⟩
  refine ⟨prodOp, ?_⟩
  dsimp [prodOp]
  rw [hsem A B]
  ext x
  simp [smul_smul, mul_comm (lam A) (lam B)]

/-- If $\Gamma \subseteq \mathcal{B}(X)$ is closed under operator composition and
$\lambda : \Gamma \to \mathbb{T}$ is a unimodular multiplicative semigroup weight
($\lambda_{TS} = \lambda_T \lambda_S$ and $|\lambda_T| = 1$), then
$\mathrm{Rec}(\Gamma) = \mathrm{Rec}(\{\lambda_T T : T \in \Gamma\})$. -/
theorem mem_recurrentVectors_unitCircleMulOps_iff {Γ : Set (X →L[ℂ] X)}
    (hmul : ∀ T ∈ Γ, ∀ S ∈ Γ, T * S ∈ Γ) {lam : Γ → ℂ} (hnorm : ∀ T : Γ, ‖lam T‖ = 1)
    (hsem : ∀ T S : Γ, lam ⟨T.1 * S.1, hmul T.1 T.2 S.1 S.2⟩ = lam T * lam S) (x : X) :
    x ∈ recurrentVectors Γ ↔ x ∈ recurrentVectors (unitCircleMulOps Γ lam) := by
  constructor
  · rintro ⟨hx0, T, hT, hlim⟩
    let lseq : ℕ → ℂ := fun k ↦ lam ⟨T k, hT k⟩
    have hl_mem : ∀ k : ℕ, lseq k ∈ Metric.closedBall (0 : ℂ) 1 := fun k ↦ by
      simp [Metric.mem_closedBall, lseq, hnorm]
    obtain ⟨ρ, _, φ, hφ, hρ⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hl_mem
    have hρ_norm : ‖ρ‖ = 1 :=
      tendsto_nhds_unique hρ.norm
        (tendsto_const_nhds.congr fun k ↦ (hnorm ⟨T (φ k), hT (φ k)⟩).symm)
    have hsmul : Tendsto (fun k ↦ (lseq (φ k) • T (φ k)) x) atTop (nhds (ρ • x)) := by
      have hsmul' : Tendsto (fun k ↦ lseq (φ k) • T (φ k) x) atTop (nhds (ρ • x)) :=
        Tendsto.smul hρ (hlim.comp hφ.tendsto_atTop)
      simpa only [smul_apply] using hsmul'
    exact mem_recurrentVectors_of_unitCircle_semigroup
      (unitCircleMulOps_mul_closed hmul hsem) hx0 hρ_norm
      (fun k ↦ ⟨⟨T (φ k), hT (φ k)⟩, rfl⟩) hsmul
  · rintro ⟨hx0, S, hS, hlim⟩
    choose A hA using hS
    let lseq : ℕ → ℂ := fun k ↦ lam (A k)
    have hl_mem : ∀ k : ℕ, lseq k ∈ Metric.closedBall (0 : ℂ) 1 := fun k ↦ by
      simp [Metric.mem_closedBall, lseq, hnorm]
    obtain ⟨ρ, _, φ, hφ, hρ⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hl_mem
    have hρ_norm : ‖ρ‖ = 1 :=
      tendsto_nhds_unique hρ.norm (tendsto_const_nhds.congr fun k ↦ (hnorm (A (φ k))).symm)
    have hρ_ne : ρ ≠ 0 := norm_ne_zero_iff.mp (by rw [hρ_norm]; exact one_ne_zero)
    have hinv_tendsto : Tendsto (fun k ↦ (lseq (φ k))⁻¹) atTop (nhds ρ⁻¹) :=
      hρ.inv₀ hρ_ne
    have hsub : Tendsto (fun k ↦ (lseq (φ k))⁻¹ • S (φ k) x) atTop (nhds (ρ⁻¹ • x)) :=
      Tendsto.smul hinv_tendsto (hlim.comp hφ.tendsto_atTop)
    have hA_tendsto : Tendsto (fun k ↦ (A (φ k)).1 x) atTop (nhds (ρ⁻¹ • x)) := by
      refine hsub.congr fun k ↦ ?_
      have hne : lseq (φ k) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm (A (φ k))]; exact one_ne_zero)
      rw [← hA (φ k), smul_apply]
      dsimp [lseq]
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    exact mem_recurrentVectors_of_unitCircle_semigroup hmul hx0 (by simp [hρ_norm])
      (fun k ↦ (A (φ k)).2) hA_tendsto

end GDeltaAndCircleMultipliers

end Papers.arxiv_1907_05930
