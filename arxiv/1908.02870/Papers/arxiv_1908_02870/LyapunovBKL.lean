module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naghmeh Akhavan and James A. Yorke,
   "Population collapse in Elite-dominated societies: A differential equations model without
   differential equations", arXiv:1908.02870v1 (submitted 2019-08-07),
   https://arxiv.org/abs/1908.02870v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import PaperLib.Analysis.ODE.QuasiFejer
public import PaperLib.Dynamics.Flow.PoincareSection
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Generalized Barbashin–Krasovskii–LaSalle Theorem

This module formalizes Section 6 of Naghmeh Akhavan and James A. Yorke,
*Population collapse in Elite-dominated societies: A differential equations model without
differential equations* (`arXiv:1908.02870v1`, `main.tex`),
establishing the generalized Barbashin–Krasovskii–LaSalle (BKL) invariance theorem on closed
domains $\Omega_F$ with an invariant subset $\Omega_{\mathbf{V}} \subseteq \Omega_F$ on which a
Lyapunov function $\mathbf{V}$ is defined and nonincreasing along trajectories:

1. **`IsDoublyBounded` and `IsFlowInvariant`**: two-sided bounded trajectories on $\mathbb{R}$ and
   invariant subsets $\Omega_{\mathbf{V}} \subseteq \Omega_F$ for $X' = F(X)$.
2. **Constancy on $\omega^+ \cap \Omega_{\mathbf{V}}$**: along any bounded forward trajectory
   $X(t) \in \Omega_{\mathbf{V}}$ with $\dot{\mathbf{V}} \le 0$, $\mathbf{V}$ is constant on
   $\omega^+(X) \cap \Omega_{\mathbf{V}}$.
3. **Generalized BKL Theorem (Proposition 8, `(BKL1)` and `(BKL2)`)**:
   - `(BKL2)`: every two-sided solution $Y(t) \in \omega^+(X)$ is doubly bounded, and if
     $Y(0) \in \omega^+(X) \cap \Omega_{\mathbf{V}}$ then $Y(t) \in D = \{\dot{\mathbf{V}} = 0\}$
     for all $t \in \mathbb{R}$.
   - `(BKL1)`: if no doubly bounded solution remains in $D$ for all $t \in \mathbb{R}$, then
     $\omega^+(X) \subseteq \mathbb{E}_0 := \Omega_F \setminus \Omega_{\mathbf{V}}$ and
     $\mathrm{dist}(X(t), \mathbb{E}_0) \to 0$ as $t \to \infty$.

## Main declarations

* `Papers.arxiv_1908_02870.IsDoublyBounded`, `Papers.arxiv_1908_02870.IsFlowInvariant`,
  `Papers.arxiv_1908_02870.lyapunovZeroSet`.
* `Papers.arxiv_1908_02870.bkl_omegaLimit_doublyBounded_and_mem_zeroSet` (`(BKL2)`).
* `Papers.arxiv_1908_02870.bkl_tendsto_infDist_compl` (`(BKL1)`).
* `Papers.arxiv_1908_02870.bkl_expDecay_witness`: active witness on
  `EuclideanSpace ℝ (Fin 2)` with singular boundary $\mathbb{E}_0 = \{x \mid x_1 = 0\}$.

## Source correspondence

* Section 6 (`lines 656–710`), Proposition 8:
  `IsDoublyBounded`, `IsFlowInvariant`, `lyapunovZeroSet`,
  `bkl_omegaLimit_doublyBounded_and_mem_zeroSet`, `bkl_tendsto_infDist_compl`.

## Formalization Notes

None in Section 6 (Proposition 8).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_1908_02870

section GeneralizedBKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A two-sided curve $Y : \mathbb{R} \to E$ is doubly bounded if there exists $\beta > 0$ such
that $\|Y(t)\| \le \beta$ for all $t \in \mathbb{R}$. -/
def IsDoublyBounded (Y : ℝ → E) : Prop :=
  ∃ β > 0, ∀ t : ℝ, ‖Y t‖ ≤ β

omit [InnerProductSpace ℝ E] in
/-- Definitional equality for `Papers.arxiv_1908_02870.IsDoublyBounded`. -/
lemma isDoublyBounded_def (Y : ℝ → E) :
    IsDoublyBounded Y = (∃ β > 0, ∀ t : ℝ, ‖Y t‖ ≤ β) := rfl

/-- A subset $S \subseteq \Omega_F$ is invariant for $X' = F(X)$ if any two-sided
solution $Y : \mathbb{R} \to \Omega_F$ with $Y(0) \in S$ satisfies $Y(t) \in S$ for all
$t \in \mathbb{R}$. -/
def IsFlowInvariant (F : E → E) (Ω_F S : Set E) : Prop :=
  S ⊆ Ω_F ∧ ∀ Y : ℝ → E, (∀ t : ℝ, Y t ∈ Ω_F ∧ HasDerivAt Y (F (Y t)) t) →
    Y 0 ∈ S → ∀ t : ℝ, Y t ∈ S

/-- Definitional equality for `Papers.arxiv_1908_02870.IsFlowInvariant`. -/
lemma isFlowInvariant_def (F : E → E) (Ω_F S : Set E) :
    IsFlowInvariant F Ω_F S =
      (S ⊆ Ω_F ∧ ∀ Y : ℝ → E, (∀ t : ℝ, Y t ∈ Ω_F ∧ HasDerivAt Y (F (Y t)) t) →
        Y 0 ∈ S → ∀ t : ℝ, Y t ∈ S) := rfl

/-- The zero-dissipation locus $D = \{p \in \Omega_{\mathbf{V}} \mid \langle \nabla \mathbf{V}(p),
F(p) \rangle = 0\}$. -/
def lyapunovZeroSet (Ω_V : Set E) (gradV F : E → E) : Set E :=
  {p ∈ Ω_V | inner ℝ (gradV p) (F p) = 0}

/-- Definitional equality for `Papers.arxiv_1908_02870.lyapunovZeroSet`. -/
lemma lyapunovZeroSet_def (Ω_V : Set E) (gradV F : E → E) :
    lyapunovZeroSet Ω_V gradV F = {p ∈ Ω_V | inner ℝ (gradV p) (F p) = 0} := rfl

/-- Membership characterization for `Papers.arxiv_1908_02870.lyapunovZeroSet`. -/
@[simp, grind =]
theorem mem_lyapunovZeroSet_iff {Ω_V : Set E} {gradV F : E → E} {p : E} :
    p ∈ lyapunovZeroSet Ω_V gradV F ↔ p ∈ Ω_V ∧ inner ℝ (gradV p) (F p) = 0 :=
  Iff.rfl

private lemma antitoneOn_lyapunov_of_solution {Ω_V : Set E} {F : E → E} {V : E → ℝ} {gradV : E → E}
    (hV_cont : ContinuousOn V Ω_V)
    (hV_grad : ∀ x ∈ Ω_V, HasFDerivWithinAt V (innerSL ℝ (gradV x)) Ω_V x)
    (hV_dot : ∀ x ∈ Ω_V, inner ℝ (gradV x) (F x) ≤ 0)
    {X : ℝ → E} (hX_mem : ∀ t ≥ 0, X t ∈ Ω_V)
    (hX_deriv : ∀ t ≥ 0, HasDerivWithinAt X (F (X t)) (Ici 0) t) :
    AntitoneOn (fun t ↦ V (X t)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) ?_
    (f' := fun t ↦ inner ℝ (gradV (X t)) (F (X t))) ?_ ?_
  · have hX_cont : ContinuousOn X (Ici 0) := fun t ht ↦ (hX_deriv t ht).continuousWithinAt
    exact hV_cont.comp hX_cont fun t ht ↦ hX_mem t ht
  · intro t ht
    rw [interior_Ici] at ht
    have hXd : HasDerivAt X (F (X t)) t := (hX_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hcomp : HasDerivWithinAt (V ∘ X) (innerSL ℝ (gradV (X t)) (F (X t))) (Ioi 0) t := by
      have h1 := (hV_grad (X t) (hX_mem t ht.le)).comp_hasDerivWithinAt t
        (hXd.hasDerivWithinAt (s := Ioi 0)) (fun s (hs : 0 < s) ↦ hX_mem s hs.le)
      simpa using h1
    simpa [Function.comp_def] using hcomp
  · intro t ht
    rw [interior_Ici] at ht
    simpa only [innerSL_apply_apply] using hV_dot (X t) (hX_mem t ht.le)

private lemma lyapunov_eq_on_omegaLimitSet
    {Ω_V : Set E} {F : E → E} {V : E → ℝ} {gradV : E → E}
    (hV_cont : ContinuousOn V Ω_V)
    (hV_grad : ∀ x ∈ Ω_V, HasFDerivWithinAt V (innerSL ℝ (gradV x)) Ω_V x)
    (hV_dot : ∀ x ∈ Ω_V, inner ℝ (gradV x) (F x) ≤ 0)
    {X : ℝ → E} (hX_mem : ∀ t ≥ 0, X t ∈ Ω_V)
    (hX_deriv : ∀ t ≥ 0, HasDerivWithinAt X (F (X t)) (Ici 0) t)
    {p q : E} (hp : p ∈ ODE.omegaLimitSet X ∩ Ω_V) (hq : q ∈ ODE.omegaLimitSet X ∩ Ω_V) :
    V p = V q := by
  have hanti := antitoneOn_lyapunov_of_solution hV_cont hV_grad hV_dot hX_mem hX_deriv
  have hle : ∀ a b, a ∈ ODE.omegaLimitSet X ∩ Ω_V → b ∈ ODE.omegaLimitSet X ∩ Ω_V → V a ≤ V b := by
    intro a b ha hb
    obtain ⟨t, ht0, ht_top, hta⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp ha.1
    obtain ⟨u, hu0, hu_top, hub⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hb.1
    have hVta : Tendsto (fun k ↦ V (X (t k))) atTop (𝓝 (V a)) :=
      (hV_cont.continuousWithinAt ha.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hta
          (Eventually.of_forall fun k ↦ hX_mem (t k) (ht0 k)))
    have hVub : Tendsto (fun k ↦ V (X (u k))) atTop (𝓝 (V b)) :=
      (hV_cont.continuousWithinAt hb.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hub
          (Eventually.of_forall fun k ↦ hX_mem (u k) (hu0 k)))
    have hpt : ∀ m : ℕ, V a ≤ V (X (u m)) := fun m ↦ by
      have hev : ∀ᶠ k in atTop, u m ≤ t k := ht_top.eventually_ge_atTop (u m)
      exact le_of_tendsto hVta (hev.mono fun k hk ↦ hanti (hu0 m) (ht0 k) hk)
    exact ge_of_tendsto hVub (Eventually.of_forall hpt)
  exact le_antisymm (hle p q hp hq) (hle q p hq hp)

/-- **Generalized Barbashin–Krasovskii–LaSalle Theorem, Part 2**
(Proposition 8, `(BKL2)`): any two-sided solution $Y(t) \in \omega^+(X)$
of $Y' = F(Y)$ is doubly bounded; moreover, if $Y(0) \in \omega^+(X) \cap \Omega_{\mathbf{V}}$,
then $Y(t) \in D$ for all $t \in \mathbb{R}$. -/
theorem bkl_omegaLimit_doublyBounded_and_mem_zeroSet [ProperSpace E]
    {Ω_F Ω_V : Set E} {F : E → E} {V : E → ℝ} {gradV : E → E}
    (hΩF_closed : IsClosed Ω_F)
    (hΩV_inv : IsFlowInvariant F Ω_F Ω_V)
    (hV_cont : ContinuousOn V Ω_V)
    (hV_grad : ∀ x ∈ Ω_V, HasFDerivWithinAt V (innerSL ℝ (gradV x)) Ω_V x)
    (hV_dot : ∀ x ∈ Ω_V, inner ℝ (gradV x) (F x) ≤ 0)
    {X : ℝ → E} (hX_mem : ∀ t ≥ 0, X t ∈ Ω_V)
    (hX_deriv : ∀ t ≥ 0, HasDerivWithinAt X (F (X t)) (Ici 0) t)
    (hX_bdd : Bornology.IsBounded (X '' Ici 0))
    {Y : ℝ → E} (hY_lim : ∀ t : ℝ, Y t ∈ ODE.omegaLimitSet X)
    (hY_sol : ∀ t : ℝ, HasDerivAt Y (F (Y t)) t) :
    IsDoublyBounded Y ∧
      (Y 0 ∈ ODE.omegaLimitSet X ∩ Ω_V → ∀ t : ℝ, Y t ∈ lyapunovZeroSet Ω_V gradV F) := by
  have hL_comp : IsCompact (ODE.omegaLimitSet X) :=
    ODE.isCompact_omegaLimitSet_of_isBounded hX_bdd
  obtain ⟨β₀, hβ₀⟩ := hL_comp.isBounded.exists_norm_le
  have hY_bdd : IsDoublyBounded Y := ⟨max β₀ 1, by positivity, fun t ↦
    (hβ₀ (Y t) (hY_lim t)).trans (le_max_left _ _)⟩
  refine ⟨hY_bdd, fun hY0 t ↦ ?_⟩
  have hL_sub : ODE.omegaLimitSet X ⊆ Ω_F := by
    intro p hp
    rw [ODE.omegaLimitSet_eq_iInter_closure] at hp
    have hcl := mem_iInter.mp hp 0
    have himg : X '' Ici (0 : ℝ) ⊆ Ω_F := by
      rintro _ ⟨s, hs, rfl⟩
      exact hΩV_inv.1 (hX_mem s hs)
    exact hΩF_closed.closure_eq ▸ closure_mono himg hcl
  have hY_ΩF : ∀ s : ℝ, Y s ∈ Ω_F ∧ HasDerivAt Y (F (Y s)) s := fun s ↦
    ⟨hL_sub (hY_lim s), hY_sol s⟩
  have hY_ΩV : ∀ s : ℝ, Y s ∈ Ω_V := hΩV_inv.2 Y hY_ΩF hY0.2
  have hconst : ∀ s : ℝ, V (Y s) = V (Y 0) := fun s ↦
    lyapunov_eq_on_omegaLimitSet hV_cont hV_grad hV_dot hX_mem hX_deriv
      ⟨hY_lim s, hY_ΩV s⟩ hY0
  have hVd : HasDerivAt (fun s ↦ V (Y s)) (inner ℝ (gradV (Y t)) (F (Y t))) t := by
    have h1 := (hV_grad (Y t) (hY_ΩV t)).comp_hasDerivWithinAt t
      ((hY_sol t).hasDerivWithinAt (s := univ)) (fun s _ ↦ hY_ΩV s)
    rw [hasDerivWithinAt_univ] at h1
    simpa only [Function.comp_def, innerSL_apply_apply] using h1
  have h0 : HasDerivAt (fun s : ℝ ↦ V (Y s)) 0 t := by
    simpa only [hconst] using hasDerivAt_const t (V (Y 0))
  exact ⟨hY_ΩV t, hVd.unique h0⟩

private lemma exists_twoSided_omegaLimit_solution [ProperSpace E]
    {Ω_F : Set E} {F : E → E} (hΩF_closed : IsClosed Ω_F) (hF : ContDiffOn ℝ 1 F Ω_F)
    {X : ℝ → E} (hX_mem : ∀ t ≥ 0, X t ∈ Ω_F)
    (hX_deriv : ∀ t ≥ 0, HasDerivWithinAt X (F (X t)) (Ici 0) t)
    (hX_bdd : Bornology.IsBounded (X '' Ici 0))
    {r₀ : E} (hr₀ : r₀ ∈ ODE.omegaLimitSet X) :
    ∃ Y : ℝ → E, Y 0 = r₀ ∧ (∀ t : ℝ, Y t ∈ ODE.omegaLimitSet X) ∧
      ∀ t : ℝ, HasDerivAt Y (F (Y t)) t := by
  classical
  let K : Set E := closure (X '' Ici 0)
  have hK_comp : IsCompact K := hX_bdd.isCompact_closure
  have hXK : ∀ t ≥ 0, X t ∈ K := fun t ht ↦ subset_closure ⟨t, ht, rfl⟩
  have hK_sub : K ⊆ Ω_F := closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hX_mem t ht)
    hΩF_closed
  have hFK : ContinuousOn F K := hF.continuousOn.mono hK_sub
  obtain ⟨M, hMK⟩ := (hK_comp.image_of_continuousOn hFK).isBounded.exists_norm_le
  have hXLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖X t - X s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hX_deriv
        (fun r hr ↦ hMK (F (X r)) ⟨X r, hXK r hr, rfl⟩) hs ht
  obtain ⟨s, hs0, hs_top, hs_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 0).mp hr₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hr₀K : r₀ ∈ K := by
    rw [ODE.omegaLimitSet_eq_iInter_closure] at hr₀
    exact mem_iInter.mp hr₀ 0
  let sample : ℕ → ℚ → K := fun n q ↦
    if h : 0 ≤ s n + (q : ℝ) then ⟨X (s n + (q : ℝ)), hXK _ h⟩ else ⟨r₀, hr₀K⟩
  obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq sample
  let τ : ℕ → ℝ := s ∘ φ
  have hτ0 : ∀ k, 0 ≤ τ k := fun k ↦ hs0 (φ k)
  have hτ_top : Tendsto τ atTop atTop := hs_top.comp hφ.tendsto_atTop
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hconv : ∀ t : ℝ, ∃ y ∈ K, Tendsto (fun k ↦ X (τ k + t)) atTop (𝓝 y) := fun t ↦ by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hτ_top.eventually_ge_atTop (-t))
    have hCauchy : CauchySeq (fun k ↦ X (τ (k + N₀) + t)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hgap : 0 < ε / (3 * max M 1) := div_pos hε (mul_pos (by norm_num) hM'pos)
      obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t hgap)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hτ_top.eventually_ge_atTop (-min t (q : ℝ)))
      have hrat : Tendsto (fun k ↦ X (τ k + (q : ℝ))) atTop (𝓝 (L q : E)) := by
        have hlim_q := continuous_subtype_val.continuousAt.tendsto.comp
          ((tendsto_pi_nhds.mp hφ_lim) q)
        refine hlim_q.congr' ?_
        filter_upwards [hτ_top.eventually_ge_atTop (-(q : ℝ))] with k hk
        have hnn : 0 ≤ s (φ k) + (q : ℝ) := by
          change 0 ≤ τ k + (q : ℝ)
          linarith
        dsimp only [Function.comp_def, sample, τ]
        split_ifs
        rfl
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hrat.cauchySeq (ε / 3) (by positivity)
      have h_ge_t : ∀ k ≥ max N₀ N₁, 0 ≤ τ k + t := fun k hk ↦ by
        have h1 : -min t (q : ℝ) ≤ τ k := hN₁ k ((le_max_right N₀ N₁).trans hk)
        linarith [min_le_left t (q : ℝ)]
      have h_ge_q : ∀ k ≥ max N₀ N₁, 0 ≤ τ k + (q : ℝ) := fun k hk ↦ by
        have h1 : -min t (q : ℝ) ≤ τ k := hN₁ k ((le_max_right N₀ N₁).trans hk)
        linarith [min_le_right t (q : ℝ)]
      have hstep : ∀ k ≥ max N₀ N₁, dist (X (τ k + t)) (X (τ k + (q : ℝ))) < ε / 3 := by
        intro k hk
        rw [dist_eq_norm]
        have hsub : |(τ k + t) - (τ k + (q : ℝ))| = (q : ℝ) - t := by
          rw [show (τ k + t) - (τ k + (q : ℝ)) = t - (q : ℝ) by ring, abs_sub_comm,
            abs_of_pos (sub_pos.mpr hqt)]
        calc ‖X (τ k + t) - X (τ k + (q : ℝ))‖
            ≤ M * |(τ k + t) - (τ k + (q : ℝ))| := hXLip _ (h_ge_q k hk) _ (h_ge_t k hk)
          _ ≤ max M 1 * ((q : ℝ) - t) := by
              rw [hsub]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_pos.mpr hqt).le
          _ < max M 1 * (ε / (3 * max M 1)) := mul_lt_mul_of_pos_left (by linarith) hM'pos
          _ = ε / 3 := by field_simp [hM'pos.ne']
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hm' : max N₀ N₁ ≤ m + N₀ := max_le (Nat.le_add_left N₀ m)
        ((le_max_left N₁ N₂).trans (hm.trans (Nat.le_add_right m N₀)))
      have hn' : max N₀ N₁ ≤ n + N₀ := max_le (Nat.le_add_left N₀ n)
        ((le_max_left N₁ N₂).trans (hn.trans (Nat.le_add_right n N₀)))
      have hq_dist := hN₂ (m + N₀) ((le_max_right N₁ N₂).trans (hm.trans (Nat.le_add_right m N₀)))
        (n + N₀) ((le_max_right N₁ N₂).trans (hn.trans (Nat.le_add_right n N₀)))
      have hs_n : dist (X (τ (n + N₀) + (q : ℝ))) (X (τ (n + N₀) + t)) < ε / 3 := by
        rw [dist_comm]; exact hstep (n + N₀) hn'
      linarith [dist_triangle4 (X (τ (m + N₀) + t)) (X (τ (m + N₀) + (q : ℝ)))
        (X (τ (n + N₀) + (q : ℝ))) (X (τ (n + N₀) + t)), hstep (m + N₀) hm', hq_dist, hs_n]
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hy_orig : Tendsto (fun k ↦ X (τ k + t)) atTop (𝓝 y) :=
      (tendsto_add_atTop_iff_nat N₀).mp hy
    have hyK : y ∈ K := hK_comp.isClosed.mem_of_tendsto hy_orig
      (eventually_atTop.mpr ⟨N₀, fun k hk ↦ by
        have hnn : 0 ≤ τ k + t := by linarith [hN₀ k hk]
        exact hXK _ hnn⟩)
    exact ⟨y, hyK, hy_orig⟩
  choose Y hYK hY_lim using hconv
  refine ⟨Y, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hlim0 : Tendsto (fun k ↦ X (τ k)) atTop (𝓝 r₀) := hs_lim.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique (by simpa only [add_zero] using hY_lim 0) hlim0
  · exact (hY_lim t).mapClusterPt.of_comp (tendsto_atTop_add_const_right atTop t hτ_top)
  · obtain ⟨N, hN⟩ := exists_nat_gt (|t| + 1)
    have ht_N_pos : 0 < t + (N : ℝ) := by
      have hle := neg_abs_le t
      linarith
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hτ_top.eventually_ge_atTop (N : ℝ))
    let τN : ℕ → ℝ := fun k ↦ τ (k + k₀) - (N : ℝ)
    have hτN0 : ∀ k, 0 ≤ τN k := fun k ↦ by
      have hkk : k₀ ≤ k + k₀ := Nat.le_add_left k₀ k
      linarith [hk₀ (k + k₀) hkk]
    have hlim_shift : ∀ u ≥ 0, Tendsto (fun k ↦ X (τN k + u)) atTop
        (𝓝 (Dynamics.shiftedLimitCurve X τN (F (Y (-(N : ℝ)))) u)) := by
      intro u hu
      have hadd_eq : ∀ k, τN k + u = τ (k + k₀) + (u - (N : ℝ)) := fun k ↦ by dsimp [τN]; ring
      have hlim_u : Tendsto (fun k ↦ X (τN k + u)) atTop (𝓝 (Y (u - (N : ℝ)))) :=
        ((hY_lim (u - (N : ℝ))).comp (tendsto_add_atTop_nat k₀)).congr
          (fun k ↦ by simp only [Function.comp_def, hadd_eq k])
      rw [Dynamics.shiftedLimitCurve_eq_of_tendsto_of_nonneg (F (Y (-(N : ℝ)))) hu hlim_u]
      exact hlim_u
    have hztK : ∀ u ≥ 0, Dynamics.shiftedLimitCurve X τN (F (Y (-(N : ℝ)))) u ∈ K := fun u hu ↦ by
      have hadd_eq : ∀ k, τN k + u = τ (k + k₀) + (u - (N : ℝ)) := fun k ↦ by dsimp [τN]; ring
      have hlim_u : Tendsto (fun k ↦ X (τN k + u)) atTop (𝓝 (Y (u - (N : ℝ)))) :=
        ((hY_lim (u - (N : ℝ))).comp (tendsto_add_atTop_nat k₀)).congr
          (fun k ↦ by simp only [Function.comp_def, hadd_eq k])
      rw [Dynamics.shiftedLimitCurve_eq_of_tendsto_of_nonneg (F (Y (-(N : ℝ)))) hu hlim_u]
      exact hYK (u - (N : ℝ))
    have hZ_deriv := Dynamics.hasDerivWithinAt_comp_shiftedLimitCurve
      (Φ := id) (G := F) hXK hXLip hτN0 hztK hlim_shift continuousOn_id hFK
      hX_deriv (t := t + (N : ℝ)) ht_N_pos.le
    have hZ_eq : ∀ u ≥ 0, Dynamics.shiftedLimitCurve X τN (F (Y (-(N : ℝ)))) u = Y (u - (N : ℝ)) :=
      fun u hu ↦ by
        have hadd_eq : ∀ k, τN k + u = τ (k + k₀) + (u - (N : ℝ)) := fun k ↦ by dsimp [τN]; ring
        have hlim_u : Tendsto (fun k ↦ X (τN k + u)) atTop (𝓝 (Y (u - (N : ℝ)))) :=
          ((hY_lim (u - (N : ℝ))).comp (tendsto_add_atTop_nat k₀)).congr
            (fun k ↦ by simp only [Function.comp_def, hadd_eq k])
        exact Dynamics.shiftedLimitCurve_eq_of_tendsto_of_nonneg (F (Y (-(N : ℝ)))) hu hlim_u
    have hY_eq_on : ∀ᶠ u in 𝓝 (t + (N : ℝ)),
        Dynamics.shiftedLimitCurve X τN (F (Y (-(N : ℝ)))) u = Y (u - (N : ℝ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht_N_pos) fun u (hu : 0 < u) ↦ hZ_eq u hu.le
    have hderiv_at : HasDerivAt (fun u ↦ Y (u - (N : ℝ))) (F (Y t)) (t + (N : ℝ)) := by
      have hd := (hZ_deriv.hasDerivAt (Ici_mem_nhds ht_N_pos)).congr_of_eventuallyEq
        (Filter.EventuallyEq.symm hY_eq_on)
      simpa only [Function.comp_def, id_eq, hZ_eq (t + (N : ℝ)) ht_N_pos.le,
        add_sub_cancel_right] using hd
    have hcomp_shift : HasDerivAt (fun r ↦ r + (N : ℝ)) 1 t := by
      simpa using (hasDerivAt_id t).add_const (N : ℝ)
    simpa only [Function.comp_def, add_sub_cancel_right, one_smul] using
      hderiv_at.scomp t hcomp_shift

/-- **Generalized Barbashin–Krasovskii–LaSalle Theorem, Part 1**
(Proposition 8, `(BKL1)`): if there are no doubly bounded two-sided
solutions remaining in $D$ for all $t \in \mathbb{R}$, then
$\omega^+(X) \subseteq \mathbb{E}_0 := \Omega_F \setminus \Omega_{\mathbf{V}}$, $\mathbb{E}_0$ is
nonempty, and $\mathrm{dist}(X(t), \mathbb{E}_0) \to 0$ as $t \to \infty$. -/
theorem bkl_tendsto_infDist_compl [ProperSpace E]
    {Ω_F Ω_V : Set E} {F : E → E} {V : E → ℝ} {gradV : E → E}
    (hΩF_closed : IsClosed Ω_F) (hF : ContDiffOn ℝ 1 F Ω_F)
    (hΩV_inv : IsFlowInvariant F Ω_F Ω_V)
    (hV_cont : ContinuousOn V Ω_V)
    (hV_grad : ∀ x ∈ Ω_V, HasFDerivWithinAt V (innerSL ℝ (gradV x)) Ω_V x)
    (hV_dot : ∀ x ∈ Ω_V, inner ℝ (gradV x) (F x) ≤ 0)
    {X : ℝ → E} (hX_mem : ∀ t ≥ 0, X t ∈ Ω_V)
    (hX_deriv : ∀ t ≥ 0, HasDerivWithinAt X (F (X t)) (Ici 0) t)
    (hX_bdd : Bornology.IsBounded (X '' Ici 0))
    (hno_D : ¬ ∃ Y : ℝ → E, IsDoublyBounded Y ∧
      (∀ t : ℝ, Y t ∈ Ω_F ∧ HasDerivAt Y (F (Y t)) t) ∧
      ∀ t : ℝ, Y t ∈ lyapunovZeroSet Ω_V gradV F) :
    ODE.omegaLimitSet X ⊆ Ω_F \ Ω_V ∧ (Ω_F \ Ω_V).Nonempty ∧
      Tendsto (fun t ↦ Metric.infDist (X t) (Ω_F \ Ω_V)) atTop (𝓝 0) := by
  have hL_sub : ODE.omegaLimitSet X ⊆ Ω_F := by
    intro p hp
    rw [ODE.omegaLimitSet_eq_iInter_closure] at hp
    have hcl := mem_iInter.mp hp 0
    have himg : X '' Ici (0 : ℝ) ⊆ Ω_F := by
      rintro _ ⟨s, hs, rfl⟩
      exact hΩV_inv.1 (hX_mem s hs)
    exact hΩF_closed.closure_eq ▸ closure_mono himg hcl
  have hL_E0 : ODE.omegaLimitSet X ⊆ Ω_F \ Ω_V := fun r₀ hr₀ ↦ by
    refine ⟨hL_sub hr₀, fun hr₀V ↦ hno_D ?_⟩
    obtain ⟨Y, hY0, hY_lim, hY_sol⟩ := exists_twoSided_omegaLimit_solution hΩF_closed hF
      (fun t ht ↦ hΩV_inv.1 (hX_mem t ht)) hX_deriv hX_bdd hr₀
    obtain ⟨hY_bdd, hY_inD⟩ := bkl_omegaLimit_doublyBounded_and_mem_zeroSet hΩF_closed hΩV_inv
      hV_cont hV_grad hV_dot hX_mem hX_deriv hX_bdd hY_lim hY_sol
    exact ⟨Y, hY_bdd, fun t ↦ ⟨hL_sub (hY_lim t), hY_sol t⟩,
      hY_inD ⟨hY0.symm ▸ hr₀, hY0.symm ▸ hr₀V⟩⟩
  have hL_ne : (ODE.omegaLimitSet X).Nonempty :=
    ODE.nonempty_omegaLimitSet_of_isBounded hX_bdd
  have hE0_ne : (Ω_F \ Ω_V).Nonempty := hL_ne.mono hL_E0
  have hdist_L := ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hX_bdd
  refine ⟨hL_E0, hE0_ne, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdist_L
    (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
    (Eventually.of_forall fun t ↦ Metric.infDist_le_infDist_of_subset hL_E0 hL_ne)

/-! ### 2. Non-Vacuity Witness for Generalized BKL with Boundary Singularity -/

/-- Active witness on `EuclideanSpace ℝ (Fin 2)` with $\Omega_F = [0, \infty)^2$,
$\Omega_{\mathbf{V}} = \{x \mid x_0 \ge 0, x_1 > 0\}$, singular Lyapunov function
$\mathbf{V}(x) = x_0 / x_1$ (`V` undefined on $\mathbb{E}_0 = \{x_1 = 0\}$), and vector field
$F(x_0, x_1) = (-2 x_0, -x_1)$: along $X(t) = (e^{-2t}, e^{-t})$, $\mathbf{V}(X(t)) = e^{-t}$ is
decreasing, no doubly bounded solution lies in $D \subseteq \{x_0 = 0\}$, and `(BKL1)` yields
$\mathrm{dist}(X(t), \mathbb{E}_0) \to 0$. -/
theorem bkl_expDecay_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let Ω_F : Set E2 := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    let Ω_V : Set E2 := {x | 0 ≤ x 0 ∧ 0 < x 1}
    let F : E2 → E2 := fun x ↦ !₂[-2 * x 0, -x 1]
    let X : ℝ → E2 := fun t ↦ !₂[Real.exp (-2 * t), Real.exp (-t)]
    (∀ t ≥ 0, HasDerivWithinAt X (F (X t)) (Ici 0) t) ∧
      ODE.omegaLimitSet X ⊆ Ω_F \ Ω_V ∧
      Tendsto (fun t ↦ Metric.infDist (X t) (Ω_F \ Ω_V)) atTop (𝓝 0) := by
  intro E2 Ω_F Ω_V F X
  let V : E2 → ℝ := fun x ↦ x 0 / x 1
  let gradV : E2 → E2 := fun x ↦ !₂[(x 1)⁻¹, -x 0 / (x 1) ^ 2]
  have hΩF_closed : IsClosed Ω_F :=
    (isClosed_le continuous_const ((EuclideanSpace.proj 0).continuous)).inter
      (isClosed_le continuous_const ((EuclideanSpace.proj 1).continuous))
  have hF : ContDiffOn ℝ 1 F Ω_F := by
    let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hFeq : F = fun x : E2 ↦
        (-2 * p0 x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-p1 x) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext x i
      have hp0 : p0 x = x.ofLp 0 := rfl
      have hp1 : p1 x = x.ofLp 1 := rfl
      rw [hp0, hp1]
      change (F x).ofLp i = ((-2 * x.ofLp 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp i +
        ((-x.ofLp 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp i
      rw [WithLp.ofLp_smul, WithLp.ofLp_smul, PiLp.ofLp_single, PiLp.ofLp_single]
      fin_cases i
      · simp [F]
      · simp [F]
    rw [hFeq]
    have h0 : ContDiff ℝ 1 (fun x : E2 ↦ -2 * p0 x) := contDiff_const.mul p0.contDiff
    have h1 : ContDiff ℝ 1 (fun x : E2 ↦ -p1 x) := p1.contDiff.neg
    exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).contDiffOn
  have hΩV_inv : IsFlowInvariant F Ω_F Ω_V := by
    refine ⟨fun _ hx ↦ ⟨hx.1, hx.2.le⟩, fun Y hY hY0 t ↦ ?_⟩
    have hY1_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ Y r 1) (-Y s 1) s := fun s ↦ by
      have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
        (hY s).2
      have hval : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (F (Y s)) = -Y s 1 := by
        simp [F, PiLp.proj_apply]
      exact hcomp.congr_deriv hval
    have hY1_exp : ∀ s : ℝ, Y s 1 = Y 0 1 * Real.exp (-s) := fun s ↦ by
      have hprod : ∀ r : ℝ, HasDerivAt (fun u ↦ Y u 1 * Real.exp u) 0 r := fun r ↦ by
        have h1 := (hY1_deriv r).mul (Real.hasDerivAt_exp r)
        convert h1 using 1; ring
      have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hY1_deriv r).differentiableAt.mul
        (Real.differentiableAt_exp)) (fun r ↦ (hprod r).deriv) s 0
      dsimp only [Pi.mul_apply] at hconst
      calc Y s 1 = (Y s 1 * Real.exp s) * Real.exp (-s) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = Y 0 1 * Real.exp (-s) := by rw [hconst, Real.exp_zero, mul_one]
    refine ⟨(hY t).1.1, ?_⟩
    rw [hY1_exp t]
    exact mul_pos hY0.2 (Real.exp_pos (-t))
  have hV_cont : ContinuousOn V Ω_V :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousOn.div
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousOn (fun _ hx ↦ hx.2.ne')
  have hV_grad : ∀ x ∈ Ω_V, HasFDerivWithinAt V (innerSL ℝ (gradV x)) Ω_V x := by
    intro x hx
    let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hp0_ev : p0 = fun z : E2 ↦ z 0 := rfl
    have hp1_ev : p1 = fun z : E2 ↦ z 1 := rfl
    have hinv : HasFDerivAt (fun z : E2 ↦ (p1 z)⁻¹) (-(x 1 ^ 2)⁻¹ • p1) x :=
      (hasDerivAt_inv hx.2.ne').comp_hasFDerivAt x p1.hasFDerivAt
    have hdiv : HasFDerivAt V ((x 1)⁻¹ • p0 + (x 0 * -(x 1 ^ 2)⁻¹) • p1) x := by
      have hmul := p0.hasFDerivAt.mul hinv
      have hV_eq : V = ⇑p0 * fun z : E2 ↦ (p1 z)⁻¹ := funext fun z ↦ div_eq_mul_inv (z 0) (z 1)
      rw [← hV_eq] at hmul
      refine hmul.congr_fderiv ?_
      ext y
      simp only [add_apply, smul_apply, smul_eq_mul, hp0_ev, hp1_ev]
      ring
    have heq : (x 1)⁻¹ • p0 + (x 0 * -(x 1 ^ 2)⁻¹) • p1 = innerSL ℝ (gradV x) := by
      ext y
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, innerSL_apply_apply,
        PiLp.inner_apply (𝕜 := ℝ), Fin.sum_univ_two]
      simp only [gradV, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        conj_trivial, hp0_ev, hp1_ev]
      field_simp [hx.2.ne']
    rw [← heq]
    exact hdiv.hasFDerivWithinAt
  have hV_dot : ∀ x ∈ Ω_V, inner ℝ (gradV x) (F x) ≤ 0 := fun x hx ↦ by
    have heq : inner ℝ (gradV x) (F x) = -x 0 / x 1 := by
      rw [PiLp.inner_apply (𝕜 := ℝ), Fin.sum_univ_two]
      simp only [gradV, F, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        conj_trivial]
      field_simp [hx.2.ne']
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1) hx.2.le
  have hX_mem : ∀ t ≥ 0, X t ∈ Ω_V := fun t _ ↦ ⟨(Real.exp_pos _).le, Real.exp_pos _⟩
  have hX_deriv : ∀ t ≥ 0, HasDerivWithinAt X (F (X t)) (Ici 0) t := by
    intro t _
    have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have heq : X = fun s : ℝ ↦
        Real.exp (-2 * s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.exp (-s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext s i; fin_cases i <;> simp [X]
    have hFeq : F (X t) =
        (-2 * Real.exp (-2 * t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-Real.exp (-t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [F, X]
    have hd := (((h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).hasDerivWithinAt (s := Ici 0))
    rw [← heq, ← hFeq] at hd
    exact hd
  have hX_bdd : Bornology.IsBounded (X '' Ici 0) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht0 : 0 ≤ t := ht
    have h0 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnorm : ‖X t‖ ^ 2 ≤ 4 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [Real.exp_pos (-2 * t), Real.exp_pos (-t)]
    nlinarith [norm_nonneg (X t)]
  have hno_D : ¬ ∃ Y : ℝ → E2, IsDoublyBounded Y ∧
      (∀ t : ℝ, Y t ∈ Ω_F ∧ HasDerivAt Y (F (Y t)) t) ∧
      ∀ t : ℝ, Y t ∈ lyapunovZeroSet Ω_V gradV F := by
    rintro ⟨Y, ⟨β, hβ, hYbdd⟩, hY_sol, hY_D⟩
    have hY1_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Y s 1) (-Y t 1) t := fun t ↦ by
      have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        (hY_sol t).2
      have hval : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (F (Y t)) = -Y t 1 := by
        simp [F, PiLp.proj_apply]
      exact hcomp.congr_deriv hval
    have hY1_exp : ∀ t : ℝ, Y t 1 = Y 0 1 * Real.exp (-t) := fun t ↦ by
      have hprod : ∀ r : ℝ, HasDerivAt (fun u ↦ Y u 1 * Real.exp u) 0 r := fun r ↦ by
        have h1 := (hY1_deriv r).mul (Real.hasDerivAt_exp r)
        convert h1 using 1; ring
      have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hY1_deriv r).differentiableAt.mul
        (Real.differentiableAt_exp)) (fun r ↦ (hprod r).deriv) t 0
      dsimp only [Pi.mul_apply] at hconst
      calc Y t 1 = (Y t 1 * Real.exp t) * Real.exp (-t) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = Y 0 1 * Real.exp (-t) := by rw [hconst, Real.exp_zero, mul_one]
    have hY01_pos : 0 < Y 0 1 := (hY_D 0).1.2
    have hblow : ∀ t : ℝ, Y 0 1 * Real.exp (-t) ≤ β := fun t ↦ by
      rw [← hY1_exp t]
      exact (le_abs_self _).trans ((PiLp.norm_apply_le (Y t) 1).trans (hYbdd t))
    obtain ⟨t, ht⟩ := (Real.tendsto_exp_atTop.eventually_gt_atTop (β / Y 0 1)).exists
    have hle := hblow (-t)
    simp only [neg_neg] at hle
    have hlt : β < Y 0 1 * Real.exp t := by
      calc β = Y 0 1 * (β / Y 0 1) := by field_simp [hY01_pos.ne']
        _ < Y 0 1 * Real.exp t := mul_lt_mul_of_pos_left ht hY01_pos
    linarith
  have hbkl := bkl_tendsto_infDist_compl hΩF_closed hF hΩV_inv hV_cont hV_grad hV_dot
    hX_mem hX_deriv hX_bdd hno_D
  exact ⟨hX_deriv, hbkl.1, hbkl.2.2⟩

end GeneralizedBKL

end Papers.arxiv_1908_02870
