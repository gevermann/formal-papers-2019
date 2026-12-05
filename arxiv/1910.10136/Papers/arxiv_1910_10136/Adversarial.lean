module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson, "Differentially Private
Distributed Optimal Power Flow", arXiv:1910.10136 (v1), https://arxiv.org/abs/1910.10136.
Original paper copyright (c) 2019 Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour,
Pierre Pinson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_1910_10136.DistributedOPF

/-!
# Adversarial Load Inference Problem and Privacy Defense

Formalization of Section V ("Adversarial Problem") of Vladimir Dvorkin, Pascal Van Hentenryck,
Jalal Kazempour, and Pierre Pinson, *Differentially Private Distributed Optimal Power Flow*
(`arXiv:1910.10136v1`).

## Main declarations

- **Adversarial ERM model**: `adversarialFeasibleSet`, `mem_adversarialFeasibleSet_iff`,
  `mem_adversarialFeasibleSet_iff_zonalGrounded`, `adversarialObj`, `adversarialObj_def`,
  `continuous_adversarialObj`.
- **Convexity**: `convex_adversarialFeasibleSet`, `convexOn_adversarialObj`.
- **Noiseless feasibility & exact load recovery**: `mem_adversarialFeasibleSet_of_zonalGrounded`,
  `adversarial_noiseless_feasible`, `adversarial_zero_tracking_recovers_pureLoadBus`,
  `exists_zonalGrounded_twoBus_pureLoad`, `adversarial_exact_penalty_true_isMinOn_twoBus`,
  `adversarial_exact_penalty_recovery_twoBus`.
- **Post-processing privacy defense**: `adversarial_inference_privacy_defense`,
  `adversarial_inference_privacy_defense_subtype`, `adversarial_all_but_one_indistinguishable`,
  `adversarial_all_but_one_indistinguishable_subtype`.

## Source correspondence

- Adversarial ERM formulation (Eq. (5a)–(5d), `root.tex` lines 636–656):
  `adversarialFeasibleSet`, `adversarialObj`, `convex_adversarialFeasibleSet`,
  `convexOn_adversarialObj`.
- Exact load identification under noiseless ADMM (`root.tex` lines 657–665, 1022–1024):
  `adversarial_noiseless_feasible`, `adversarial_zero_tracking_recovers_pureLoadBus`,
  `adversarial_exact_penalty_recovery_twoBus`.
- Worst-case all-but-one side-information privacy defense (`root.tex` lines 629–634):
  `adversarial_inference_privacy_defense`, `adversarial_inference_privacy_defense_subtype`,
  `adversarial_all_but_one_indistinguishable`,
  `adversarial_all_but_one_indistinguishable_subtype`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for statement discrepancies in earlier sections. All
results in this module are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_1910_10136

open InformationTheory MeasureTheory Topology

/-! ### 1. Adversarial Empirical Risk Minimization Feasible Set and Objective -/

section AdversarialDefs
variable {V E Z : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq Z]

/-- Feasible set of the multi-iteration adversarial load-inference problem for zone `z` and
target domestic bus `iTarget`, with known domestic loads `dKnown` at all other buses. -/
def adversarialFeasibleSet [DecidableEq E] (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (ref : V) (z : Z) (iTarget : ↥(part.domesticNodes z)) (T : ℕ)
    (dKnown : ↥(part.domesticNodes z) → ℝ) :
    Set ((Fin T → (↥(part.domesticNodes z) → ℝ)) ×
      (Fin T → (↥(extendedNodes net part z) → ℝ)) × ℝ) :=
  {x | ∀ t : Fin T,
    (∀ n : ↥(part.domesticNodes z), net.pMin n.1 ≤ x.1 t n ∧ x.1 t n ≤ net.pMax n.1) ∧
    (∀ ℓ, ∀ hℓ : ℓ ∈ zoneLines net part z,
      -net.fMax ℓ ≤ net.β ℓ *
        (x.2.1 t ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩ -
          x.2.1 t ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩) ∧
      net.β ℓ *
        (x.2.1 t ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩ -
          x.2.1 t ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩) ≤ net.fMax ℓ) ∧
    (∀ n : ↥(part.domesticNodes z), n ≠ iTarget →
      ∑ m : ↥(extendedNodes net part z), net.busMatrix n.1 m.1 * x.2.1 t m =
        x.1 t n - dKnown n) ∧
    (∑ m : ↥(extendedNodes net part z), net.busMatrix iTarget.1 m.1 * x.2.1 t m =
      x.1 t iTarget - x.2.2) ∧
    (∀ h : ref ∈ extendedNodes net part z, x.2.1 t ⟨ref, h⟩ = 0)}

/-- Membership characterization for `adversarialFeasibleSet`. -/
@[simp, grind =] theorem mem_adversarialFeasibleSet_iff [DecidableEq E] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (ref : V) (z : Z) (iTarget : ↥(part.domesticNodes z)) (T : ℕ)
    (dKnown : ↥(part.domesticNodes z) → ℝ)
    (x : (Fin T → (↥(part.domesticNodes z) → ℝ)) ×
      (Fin T → (↥(extendedNodes net part z) → ℝ)) × ℝ) :
    x ∈ adversarialFeasibleSet net part ref z iTarget T dKnown ↔
      ∀ t : Fin T,
        (∀ n : ↥(part.domesticNodes z), net.pMin n.1 ≤ x.1 t n ∧ x.1 t n ≤ net.pMax n.1) ∧
        (∀ ℓ, ∀ hℓ : ℓ ∈ zoneLines net part z,
          -net.fMax ℓ ≤ net.β ℓ *
            (x.2.1 t ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩ -
              x.2.1 t ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩) ∧
          net.β ℓ *
            (x.2.1 t ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩ -
              x.2.1 t ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩) ≤
            net.fMax ℓ) ∧
        (∀ n : ↥(part.domesticNodes z), n ≠ iTarget →
          ∑ m : ↥(extendedNodes net part z), net.busMatrix n.1 m.1 * x.2.1 t m =
            x.1 t n - dKnown n) ∧
        (∑ m : ↥(extendedNodes net part z), net.busMatrix iTarget.1 m.1 * x.2.1 t m =
          x.1 t iTarget - x.2.2) ∧
        (∀ h : ref ∈ extendedNodes net part z, x.2.1 t ⟨ref, h⟩ = 0) := Iff.rfl

/-- Equivalence between `adversarialFeasibleSet` and per-iteration membership in
`zonalGroundedFeasibleSet` under `Function.update dKnown iTarget dHat`. -/
theorem mem_adversarialFeasibleSet_iff_zonalGrounded [DecidableEq E] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (ref : V) (z : Z) (iTarget : ↥(part.domesticNodes z)) (T : ℕ)
    (dKnown : ↥(part.domesticNodes z) → ℝ)
    (x : (Fin T → (↥(part.domesticNodes z) → ℝ)) ×
      (Fin T → (↥(extendedNodes net part z) → ℝ)) × ℝ) :
    x ∈ adversarialFeasibleSet net part ref z iTarget T dKnown ↔
      ∀ t : Fin T, (x.1 t, x.2.1 t) ∈
        zonalGroundedFeasibleSet net part ref z (Function.update dKnown iTarget x.2.2) := by
  refine ⟨fun hx t ↦ ?_, fun hx t ↦ ?_⟩
  · rcases hx t with ⟨hp, hf, hbal_ne, hbal_eq, href⟩
    refine ⟨⟨hp, hf, fun n ↦ ?_⟩, href⟩
    by_cases hn : n = iTarget
    · subst hn; simpa only [Function.update_self] using hbal_eq
    · simpa only [Function.update_of_ne hn] using hbal_ne n hn
  · rcases hx t with ⟨⟨hp, hf, hbal⟩, href⟩
    exact ⟨hp, hf, fun n hn ↦ by simpa only [Function.update_of_ne hn] using hbal n,
      by simpa only [Function.update_self] using hbal iTarget, href⟩

/-- Objective of the multi-iteration adversarial empirical risk minimization problem, combining
the augmented zonal sub-problem objective with the `Υ`-weighted Euclidean boundary-angle tracking
penalty across `T` observed ADMM iterations. -/
noncomputable def adversarialObj [Fintype Z] (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (z : Z) (T : ℕ) (ρ Υ : ℝ) (θBar : Fin T → V → ℝ)
    (μ : Fin T → ↥(boundaryNodes net part z) → ℝ)
    (θObs : Fin T → ↥(boundaryNodes net part z) → ℝ)
    (x : (Fin T → (↥(part.domesticNodes z) → ℝ)) ×
      (Fin T → (↥(extendedNodes net part z) → ℝ)) × ℝ) : ℝ :=
  ∑ t : Fin T,
    (zonalCost net part z (x.1 t) -
      (∑ m : ↥(boundaryNodes net part z), μ t m * restrictToBoundary net part z (x.2.1 t) m) +
      (ρ / 2) * (∑ m : ↥(boundaryNodes net part z),
        (θBar t m.1 - restrictToBoundary net part z (x.2.1 t) m) ^ 2) +
      Υ * ‖WithLp.toLp 2 (fun m : ↥(boundaryNodes net part z) ↦
        restrictToBoundary net part z (x.2.1 t) m - θObs t m)‖)

/-- Definitional expansion of `adversarialObj`. -/
theorem adversarialObj_def [Fintype Z] (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (z : Z) (T : ℕ) (ρ Υ : ℝ) (θBar : Fin T → V → ℝ)
    (μ : Fin T → ↥(boundaryNodes net part z) → ℝ)
    (θObs : Fin T → ↥(boundaryNodes net part z) → ℝ)
    (x : (Fin T → (↥(part.domesticNodes z) → ℝ)) ×
      (Fin T → (↥(extendedNodes net part z) → ℝ)) × ℝ) :
    adversarialObj net part z T ρ Υ θBar μ θObs x =
      ∑ t : Fin T,
        (zonalCost net part z (x.1 t) -
          (∑ m : ↥(boundaryNodes net part z), μ t m * restrictToBoundary net part z (x.2.1 t) m) +
          (ρ / 2) * (∑ m : ↥(boundaryNodes net part z),
            (θBar t m.1 - restrictToBoundary net part z (x.2.1 t) m) ^ 2) +
          Υ * ‖WithLp.toLp 2 (fun m : ↥(boundaryNodes net part z) ↦
            restrictToBoundary net part z (x.2.1 t) m - θObs t m)‖) := rfl

/-- Continuity of `adversarialObj` in the adversarial decision vector `(pHat, θHat, dHat)`. -/
theorem continuous_adversarialObj [Fintype Z] (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (z : Z) (T : ℕ) (ρ Υ : ℝ) (θBar : Fin T → V → ℝ)
    (μ : Fin T → ↥(boundaryNodes net part z) → ℝ)
    (θObs : Fin T → ↥(boundaryNodes net part z) → ℝ) :
    Continuous (adversarialObj net part z T ρ Υ θBar μ θObs) := by
  rw [funext (adversarialObj_def net part z T ρ Υ θBar μ θObs)]
  refine continuous_finsetSum _ fun t _ ↦ ?_
  have hθ : Continuous (fun x : (Fin T → (↥(part.domesticNodes z) → ℝ)) ×
      (Fin T → (↥(extendedNodes net part z) → ℝ)) × ℝ ↦
      restrictToBoundary net part z (x.2.1 t)) :=
    (continuous_restrictToBoundary net part z).comp (by fun_prop)
  have hcost : Continuous (fun x : (Fin T → (↥(part.domesticNodes z) → ℝ)) ×
      (Fin T → (↥(extendedNodes net part z) → ℝ)) × ℝ ↦ zonalCost net part z (x.1 t)) := by
    simp_rw [zonalCost_def]; fun_prop
  have hdiff : Continuous (fun x : (Fin T → (↥(part.domesticNodes z) → ℝ)) ×
      (Fin T → (↥(extendedNodes net part z) → ℝ)) × ℝ ↦
      fun m : ↥(boundaryNodes net part z) ↦
        restrictToBoundary net part z (x.2.1 t) m - θObs t m) :=
    continuous_pi fun m ↦ ((continuous_apply m).comp hθ).sub continuous_const
  exact ((hcost.sub (continuous_finsetSum _ fun m _ ↦
      continuous_const.mul ((continuous_apply m).comp hθ))).add
    (continuous_const.mul (continuous_finsetSum _ fun m _ ↦
      (continuous_const.sub ((continuous_apply m).comp hθ)).pow 2))).add
    (continuous_const.mul (continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp hdiff)))

end AdversarialDefs

/-! ### 2. Convexity of the Adversarial Problem -/

section AdversarialConvexity
variable {V E Z : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq Z]

private lemma adv_convex_bounds {a b x y lo hi : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) : lo ≤ a * x + b * y ∧ a * x + b * y ≤ hi := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  exact ⟨by nlinarith, by nlinarith⟩

/-- Convexity of `adversarialFeasibleSet`. -/
theorem convex_adversarialFeasibleSet [DecidableEq E] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (ref : V) (z : Z) (iTarget : ↥(part.domesticNodes z)) (T : ℕ)
    (dKnown : ↥(part.domesticNodes z) → ℝ) :
    Convex ℝ (adversarialFeasibleSet net part ref z iTarget T dKnown) := by
  rintro ⟨p₁, θ₁, d₁⟩ hx ⟨p₂, θ₂, d₂⟩ hy a b ha hb hab t
  rcases hx t with ⟨hp₁, hf₁, hne₁, heq₁, href₁⟩
  rcases hy t with ⟨hp₂, hf₂, hne₂, heq₂, href₂⟩
  have hb' : b = 1 - a := by linarith
  refine ⟨fun n ↦ adv_convex_bounds ha hb hab (hp₁ n) (hp₂ n), fun ℓ hℓ ↦ ?_, fun n hn ↦ ?_,
    ?_, fun h ↦ ?_⟩
  · dsimp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    set hs := (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1
    set hr := (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2
    rw [show net.β ℓ * ((a * θ₁ t ⟨net.s ℓ, hs⟩ + b * θ₂ t ⟨net.s ℓ, hs⟩) -
        (a * θ₁ t ⟨net.r ℓ, hr⟩ + b * θ₂ t ⟨net.r ℓ, hr⟩)) =
        a * (net.β ℓ * (θ₁ t ⟨net.s ℓ, hs⟩ - θ₁ t ⟨net.r ℓ, hr⟩)) +
        b * (net.β ℓ * (θ₂ t ⟨net.s ℓ, hs⟩ - θ₂ t ⟨net.r ℓ, hr⟩)) by ring]
    exact adv_convex_bounds ha hb hab (hf₁ ℓ hℓ) (hf₂ ℓ hℓ)
  · dsimp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ m : ↥(extendedNodes net part z),
        net.busMatrix n.1 m.1 * (a * θ₁ t m + b * θ₂ t m) =
        a * (∑ m : ↥(extendedNodes net part z), net.busMatrix n.1 m.1 * θ₁ t m) +
        b * (∑ m : ↥(extendedNodes net part z), net.busMatrix n.1 m.1 * θ₂ t m) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hne₁ n hn, hne₂ n hn, hb']; ring
  · dsimp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ m : ↥(extendedNodes net part z),
        net.busMatrix iTarget.1 m.1 * (a * θ₁ t m + b * θ₂ t m) =
        a * (∑ m : ↥(extendedNodes net part z), net.busMatrix iTarget.1 m.1 * θ₁ t m) +
        b * (∑ m : ↥(extendedNodes net part z), net.busMatrix iTarget.1 m.1 * θ₂ t m) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, heq₁, heq₂]; ring
  · have h1 : θ₁ t ⟨ref, h⟩ = 0 := href₁ h
    have h2 : θ₂ t ⟨ref, h⟩ = 0 := href₂ h
    simp [h1, h2]

/-- Convexity of `adversarialObj` on the whole decision space whenever `0 ≤ c₂` on domestic
buses of zone `z`, `0 ≤ ρ`, and `0 ≤ Υ`. -/
theorem convexOn_adversarialObj [Fintype Z] {net : DCOPFNetwork V E} (part : ZonalPartition V Z)
    (z : Z) (T : ℕ) {ρ Υ : ℝ} (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 ≤ net.c₂ i.1)
    (hρ : 0 ≤ ρ) (hΥ : 0 ≤ Υ) (θBar : Fin T → V → ℝ)
    (μ : Fin T → ↥(boundaryNodes net part z) → ℝ)
    (θObs : Fin T → ↥(boundaryNodes net part z) → ℝ) :
    ConvexOn ℝ Set.univ (adversarialObj net part z T ρ Υ θBar μ θObs) := by
  refine ⟨convex_univ, fun ⟨p₁, θ₁, d₁⟩ _ ⟨p₂, θ₂, d₂⟩ _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  rw [adversarialObj_def, adversarialObj_def, adversarialObj_def]
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hcost : zonalCost net part z (a • p₁ t + b • p₂ t) ≤
      a * zonalCost net part z (p₁ t) + b * zonalCost net part z (p₂ t) := by
    have hgap : a * zonalCost net part z (p₁ t) + b * zonalCost net part z (p₂ t) -
        zonalCost net part z (a • p₁ t + b • p₂ t) =
        ∑ i : ↥(part.domesticNodes z), a * b * net.c₂ i.1 * (p₁ t i - p₂ t i) ^ 2 := by
      simp only [zonalCost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, hb']
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnn : 0 ≤ ∑ i : ↥(part.domesticNodes z), a * b * net.c₂ i.1 * (p₁ t i - p₂ t i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg ha hb) (hc₂ i)) (sq_nonneg _)
    linarith
  have hlin : (∑ m : ↥(boundaryNodes net part z),
        μ t m * restrictToBoundary net part z (a • θ₁ t + b • θ₂ t) m) =
      a * (∑ m : ↥(boundaryNodes net part z), μ t m * restrictToBoundary net part z (θ₁ t) m) +
      b * (∑ m : ↥(boundaryNodes net part z),
        μ t m * restrictToBoundary net part z (θ₂ t) m) := by
    simp only [restrictToBoundary_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad : (∑ m : ↥(boundaryNodes net part z),
        (θBar t m.1 - restrictToBoundary net part z (a • θ₁ t + b • θ₂ t) m) ^ 2) ≤
      a * (∑ m : ↥(boundaryNodes net part z),
        (θBar t m.1 - restrictToBoundary net part z (θ₁ t) m) ^ 2) +
      b * (∑ m : ↥(boundaryNodes net part z),
        (θBar t m.1 - restrictToBoundary net part z (θ₂ t) m) ^ 2) := by
    have hgap : a * (∑ m : ↥(boundaryNodes net part z),
          (θBar t m.1 - restrictToBoundary net part z (θ₁ t) m) ^ 2) +
        b * (∑ m : ↥(boundaryNodes net part z),
          (θBar t m.1 - restrictToBoundary net part z (θ₂ t) m) ^ 2) -
        (∑ m : ↥(boundaryNodes net part z),
          (θBar t m.1 - restrictToBoundary net part z (a • θ₁ t + b • θ₂ t) m) ^ 2) =
        ∑ m : ↥(boundaryNodes net part z), a * b *
          (restrictToBoundary net part z (θ₁ t) m -
            restrictToBoundary net part z (θ₂ t) m) ^ 2 := by
      simp only [restrictToBoundary_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, hb']
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnn : 0 ≤ ∑ m : ↥(boundaryNodes net part z), a * b *
        (restrictToBoundary net part z (θ₁ t) m - restrictToBoundary net part z (θ₂ t) m) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hnorm : ‖WithLp.toLp 2 (fun m : ↥(boundaryNodes net part z) ↦
        restrictToBoundary net part z (a • θ₁ t + b • θ₂ t) m - θObs t m)‖ ≤
      a * ‖WithLp.toLp 2 (fun m : ↥(boundaryNodes net part z) ↦
        restrictToBoundary net part z (θ₁ t) m - θObs t m)‖ +
      b * ‖WithLp.toLp 2 (fun m : ↥(boundaryNodes net part z) ↦
        restrictToBoundary net part z (θ₂ t) m - θObs t m)‖ := by
    set v₁ : WithLp 2 (↥(boundaryNodes net part z) → ℝ) :=
      WithLp.toLp 2 (fun m ↦ restrictToBoundary net part z (θ₁ t) m - θObs t m)
    set v₂ : WithLp 2 (↥(boundaryNodes net part z) → ℝ) :=
      WithLp.toLp 2 (fun m ↦ restrictToBoundary net part z (θ₂ t) m - θObs t m)
    have hvec : WithLp.toLp 2 (fun m : ↥(boundaryNodes net part z) ↦
        restrictToBoundary net part z (a • θ₁ t + b • θ₂ t) m - θObs t m) =
        a • v₁ + b • v₂ := by
      apply WithLp.ofLp_injective 2
      ext m
      simp only [v₁, v₂, WithLp.ofLp_add, WithLp.ofLp_smul, restrictToBoundary_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb']
      ring
    rw [hvec]
    calc ‖a • v₁ + b • v₂‖ ≤ ‖a • v₁‖ + ‖b • v₂‖ := norm_add_le _ _
      _ = a * ‖v₁‖ + b * ‖v₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hρ_mul := mul_le_mul_of_nonneg_left hquad (show 0 ≤ ρ / 2 by linarith)
  have hΥ_mul := mul_le_mul_of_nonneg_left hnorm hΥ
  dsimp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply]
  linarith

end AdversarialConvexity

/-! ### 3. Noiseless Feasibility and Exact Load Recovery -/

section NoiselessRecovery
variable {V E Z : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq Z]

/-- Any per-iteration feasible zonal trajectory `(p, θ)` for true load `d_z` yields a feasible
adversarial point `(p, θ, d_z iTarget)`. -/
theorem mem_adversarialFeasibleSet_of_zonalGrounded {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {z : Z} (iTarget : ↥(part.domesticNodes z)) {T : ℕ}
    {d_z : ↥(part.domesticNodes z) → ℝ}
    {p : Fin T → (↥(part.domesticNodes z) → ℝ)}
    {θ : Fin T → (↥(extendedNodes net part z) → ℝ)}
    (hfeas : ∀ t : Fin T, (p t, θ t) ∈ zonalGroundedFeasibleSet net part ref z d_z) :
    (p, θ, d_z iTarget) ∈ adversarialFeasibleSet net part ref z iTarget T d_z := by
  rw [mem_adversarialFeasibleSet_iff_zonalGrounded]
  simpa only [Function.update_eq_self] using hfeas

/-- Noiseless feasibility and vanishing tracking norm: if `(p t, θ t)` is feasible for true load
`d_z` at every round and `θObs t` is the noiseless boundary angle response, then
`(p, θ, d_z iTarget)` is feasible for the adversarial ERM with zero tracking norm. -/
theorem adversarial_noiseless_feasible [Fintype Z] {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {z : Z} (iTarget : ↥(part.domesticNodes z)) {T : ℕ}
    {d_z : ↥(part.domesticNodes z) → ℝ}
    {p : Fin T → (↥(part.domesticNodes z) → ℝ)}
    {θ : Fin T → (↥(extendedNodes net part z) → ℝ)}
    {θObs : Fin T → (↥(boundaryNodes net part z) → ℝ)}
    (hfeas : ∀ t : Fin T, (p t, θ t) ∈ zonalGroundedFeasibleSet net part ref z d_z)
    (hObs : ∀ t : Fin T, θObs t = restrictToBoundary net part z (θ t)) :
    (p, θ, d_z iTarget) ∈ adversarialFeasibleSet net part ref z iTarget T d_z ∧
      ∀ t : Fin T, ‖WithLp.toLp 2 (fun m : ↥(boundaryNodes net part z) ↦
        restrictToBoundary net part z (θ t) m - θObs t m)‖ = 0 := by
  refine ⟨mem_adversarialFeasibleSet_of_zonalGrounded iTarget hfeas, fun t ↦ ?_⟩
  have hzero : (fun m : ↥(boundaryNodes net part z) ↦
      restrictToBoundary net part z (θ t) m - θObs t m) = 0 := by
    ext m; rw [hObs t, sub_self]; rfl
  rw [hzero, WithLp.toLp_zero, norm_zero]

/-- Exact load recovery at a pure load bus from zero boundary-angle tracking error: if `iTarget`
is a pure load bus (`pMin = pMax = 0`), every extended bus of zone `z` lies on the boundary
(`V_z ⊆ M_z`), and a feasible adversarial point `(pHat, θHat, dHat)` matches the noiseless
boundary angle response at some round `t : Fin T`, then `dHat = d_z iTarget`. -/
theorem adversarial_zero_tracking_recovers_pureLoadBus [Fintype Z] {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {z : Z} {iTarget : ↥(part.domesticNodes z)} {T : ℕ}
    {d_z : ↥(part.domesticNodes z) → ℝ}
    {p pHat : Fin T → (↥(part.domesticNodes z) → ℝ)}
    {θ θHat : Fin T → (↥(extendedNodes net part z) → ℝ)}
    {θObs : Fin T → (↥(boundaryNodes net part z) → ℝ)} {dHat : ℝ}
    (hpMin : net.pMin iTarget.1 = 0) (hpMax : net.pMax iTarget.1 = 0)
    (hext_sub : extendedNodes net part z ⊆ boundaryNodes net part z)
    (hfeas : ∀ t : Fin T, (p t, θ t) ∈ zonalGroundedFeasibleSet net part ref z d_z)
    (hObs : ∀ t : Fin T, θObs t = restrictToBoundary net part z (θ t))
    (hadv : (pHat, θHat, dHat) ∈ adversarialFeasibleSet net part ref z iTarget T d_z)
    (htrack : ∃ t : Fin T, restrictToBoundary net part z (θHat t) = θObs t) :
    dHat = d_z iTarget := by
  obtain ⟨t, ht⟩ := htrack
  have hpt : p t iTarget = 0 := by have := (hfeas t).1.1 iTarget; linarith
  have hpHatt : pHat t iTarget = 0 := by have := (hadv t).1 iTarget; linarith
  have hθ_eq : ∀ m : ↥(extendedNodes net part z), θHat t m = θ t m := fun m ↦ by
    have hm : m.1 ∈ boundaryNodes net part z := hext_sub m.2
    have h1 := congrFun ht ⟨m.1, hm⟩
    have h2 := congrFun (hObs t) ⟨m.1, hm⟩
    rw [restrictToBoundary_apply] at h1 h2
    exact h1.trans h2
  have hbal_true := (hfeas t).1.2.2 iTarget
  have hbal_adv := (hadv t).2.2.2.1
  have hsum_eq : ∑ m : ↥(extendedNodes net part z), net.busMatrix iTarget.1 m.1 * θHat t m =
      ∑ m : ↥(extendedNodes net part z), net.busMatrix iTarget.1 m.1 * θ t m :=
    Finset.sum_congr rfl fun m _ ↦ by rw [hθ_eq m]
  linarith

private lemma twoBus_busMatrix_sum {β₀ f₀ : ℝ}
    (φ : ↥(extendedNodes (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 1) → ℝ) :
    ∑ m : ↥(extendedNodes (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 1),
      (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1]).busMatrix 1 m.1 * φ m =
      -β₀ * φ ⟨0, by simp only [extendedNodes_twoBusNetwork, Finset.mem_univ]⟩ +
        β₀ * φ ⟨1, by simp only [extendedNodes_twoBusNetwork, Finset.mem_univ]⟩ := by
  set net := twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1]
  have hext0 : (0 : Fin 2) ∈ extendedNodes net twoBusPartition 1 := by
    simp only [net, extendedNodes_twoBusNetwork, Finset.mem_univ]
  have hext1 : (1 : Fin 2) ∈ extendedNodes net twoBusPartition 1 := by
    simp only [net, extendedNodes_twoBusNetwork, Finset.mem_univ]
  have hu : (Finset.univ : Finset ↥(extendedNodes net twoBusPartition 1)) =
      {⟨0, hext0⟩, ⟨1, hext1⟩} := by ext ⟨v, hv⟩; fin_cases v <;> simp
  have hB10 : net.busMatrix 1 0 = -β₀ := by
    rw [net.busMatrix_apply, Fintype.sum_unique]
    change β₀ * ((if (1 : Fin 2) = 0 then (1 : ℝ) else 0) - (if (1 : Fin 2) = 1 then 1 else 0)) *
      ((if (0 : Fin 2) = 0 then (1 : ℝ) else 0) - (if (0 : Fin 2) = 1 then 1 else 0)) = -β₀
    norm_num
  have hB11 : net.busMatrix 1 1 = β₀ := by
    rw [net.busMatrix_apply, Fintype.sum_unique]
    change β₀ * ((if (1 : Fin 2) = 0 then (1 : ℝ) else 0) - (if (1 : Fin 2) = 1 then 1 else 0)) *
      ((if (1 : Fin 2) = 0 then (1 : ℝ) else 0) - (if (1 : Fin 2) = 1 then 1 else 0)) = β₀
    norm_num
  rw [hu, Finset.sum_pair (by simp), hB10, hB11]

/-- Existence of a grounded feasible zonal state on the 2-bus pure-load-bus network whenever
`0 < β₀` and `|d₁ ⟨1, _⟩| ≤ f₀`. -/
theorem exists_zonalGrounded_twoBus_pureLoad {β₀ f₀ : ℝ} (hβ₀ : 0 < β₀)
    (d₁ : ↥(twoBusPartition.domesticNodes 1) → ℝ)
    (hd₁ : |d₁ ⟨1, (twoBusPartition.mem_domesticNodes_iff 1 1).mpr rfl⟩| ≤ f₀) :
    (zonalGroundedFeasibleSet (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 0 1 d₁).Nonempty := by
  let dVal := d₁ ⟨1, (twoBusPartition.mem_domesticNodes_iff 1 1).mpr rfl⟩
  refine ⟨(fun _ ↦ 0, fun m ↦ if m.1 = 0 then 0 else -dVal / β₀), ⟨?_, ?_, ?_⟩, fun _ ↦ by simp⟩
  · intro ⟨v, hv⟩
    have hv1 : v = 1 := (twoBusPartition.mem_domesticNodes_iff 1 v).mp hv
    subst hv1; exact ⟨le_rfl, le_rfl⟩
  · intro ℓ _; fin_cases ℓ
    have hmul : β₀ * ((0 : ℝ) - -dVal / β₀) = dVal := by field_simp [hβ₀.ne']; ring
    change -f₀ ≤ β₀ * ((0 : ℝ) - -dVal / β₀) ∧ β₀ * ((0 : ℝ) - -dVal / β₀) ≤ f₀
    rw [hmul]; exact abs_le.mp hd₁
  · intro ⟨v, hv⟩
    have hv1 : v = 1 := (twoBusPartition.mem_domesticNodes_iff 1 v).mp hv
    subst hv1; rw [twoBus_busMatrix_sum]
    change -β₀ * 0 + β₀ * (-dVal / β₀) = 0 - dVal
    field_simp [hβ₀.ne']; ring

private lemma twoBus_adversarialObj_gap {β₀ f₀ ρ : ℝ} (Υ : ℝ) (hβ₀ : 0 < β₀) (hρ : 0 ≤ ρ)
    (θBar : Fin 1 → Fin 2 → ℝ)
    (μ θObs : Fin 1 → ↥(boundaryNodes (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 1) → ℝ)
    (d₁ p₀ : ↥(twoBusPartition.domesticNodes 1) → ℝ)
    (θ₀ : ↥(extendedNodes (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 1) → ℝ)
    (hfeas₀ : (p₀, θ₀) ∈ zonalGroundedFeasibleSet
      (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1]) twoBusPartition 0 1 d₁)
    (hObs : θObs 0 = restrictToBoundary
      (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1]) twoBusPartition 1 θ₀)
    {x : (Fin 1 → (↥(twoBusPartition.domesticNodes 1) → ℝ)) × (Fin 1 →
      (↥(extendedNodes (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
        twoBusPartition 1) → ℝ)) × ℝ}
    (hx : x ∈ adversarialFeasibleSet (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 0 1 ⟨1, (twoBusPartition.mem_domesticNodes_iff 1 1).mpr rfl⟩ 1 d₁) :
    let net := twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1]
    let hext1 : (1 : Fin 2) ∈ extendedNodes net twoBusPartition 1 := by
      simp only [net, extendedNodes_twoBusNetwork, Finset.mem_univ]
    let hbnd1 : (1 : Fin 2) ∈ boundaryNodes net twoBusPartition 1 := by
      simp only [net, boundaryNodes_twoBusNetwork, Finset.mem_univ]
    let x₀ := (fun _ : Fin 1 ↦ p₀, fun _ : Fin 1 ↦ θ₀,
      d₁ ⟨1, (twoBusPartition.mem_domesticNodes_iff 1 1).mpr rfl⟩)
    (Υ - (|μ 0 ⟨1, hbnd1⟩| + ρ * (|θBar 0 1| + f₀ / β₀))) * |x.2.1 0 ⟨1, hext1⟩ - θ₀ ⟨1, hext1⟩| ≤
      adversarialObj net twoBusPartition 1 1 ρ Υ θBar μ θObs x -
        adversarialObj net twoBusPartition 1 1 ρ Υ θBar μ θObs x₀ := by
  intro net hext1 hbnd1 x₀
  have hext0 : (0 : Fin 2) ∈ extendedNodes net twoBusPartition 1 := by
    simp only [net, extendedNodes_twoBusNetwork, Finset.mem_univ]
  have hbnd0 : (0 : Fin 2) ∈ boundaryNodes net twoBusPartition 1 := by
    simp only [net, boundaryNodes_twoBusNetwork, Finset.mem_univ]
  have hbnd_u : (Finset.univ : Finset ↥(boundaryNodes net twoBusPartition 1)) =
      {⟨0, hbnd0⟩, ⟨1, hbnd1⟩} := by ext ⟨v, hv⟩; fin_cases v <;> simp
  have hp_eq : x.1 0 = p₀ := by
    ext ⟨v, hv⟩
    have hv1 : v = 1 := (twoBusPartition.mem_domesticNodes_iff 1 v).mp hv
    subst hv1
    have h1 : (0 : ℝ) ≤ x.1 0 ⟨1, hv⟩ ∧ x.1 0 ⟨1, hv⟩ ≤ 0 := (hx 0).1 ⟨1, hv⟩
    have h2 : (0 : ℝ) ≤ p₀ ⟨1, hv⟩ ∧ p₀ ⟨1, hv⟩ ≤ 0 := hfeas₀.1.1 ⟨1, hv⟩
    linarith
  have hθ0_x : x.2.1 0 ⟨0, hext0⟩ = 0 := (hx 0).2.2.2.2 hext0
  have hθ0_0 : θ₀ ⟨0, hext0⟩ = 0 := hfeas₀.2 hext0
  set t := x.2.1 0 ⟨1, hext1⟩
  set t₀ := θ₀ ⟨1, hext1⟩
  have hline : (0 : Fin 1) ∈ zoneLines net twoBusPartition 1 :=
    (mem_zoneLines_iff net twoBusPartition 1 0).mpr (Or.inr rfl)
  have ht_bdd : |t| ≤ f₀ / β₀ := by
    have hf := (hx 0).2.1 0 hline
    change -f₀ ≤ β₀ * (x.2.1 0 ⟨0, hext0⟩ - t) ∧ β₀ * (x.2.1 0 ⟨0, hext0⟩ - t) ≤ f₀ at hf
    rw [hθ0_x] at hf
    rw [abs_le, ← neg_div, div_le_iff₀ hβ₀, le_div_iff₀ hβ₀]
    exact ⟨by linarith [hf.2], by linarith [hf.1]⟩
  have ht₀_bdd : |t₀| ≤ f₀ / β₀ := by
    have hf := hfeas₀.1.2.1 0 hline
    change -f₀ ≤ β₀ * (θ₀ ⟨0, hext0⟩ - t₀) ∧ β₀ * (θ₀ ⟨0, hext0⟩ - t₀) ≤ f₀ at hf
    rw [hθ0_0] at hf
    rw [abs_le, ← neg_div, div_le_iff₀ hβ₀, le_div_iff₀ hβ₀]
    exact ⟨by linarith [hf.2], by linarith [hf.1]⟩
  have hnorm_x : ‖WithLp.toLp 2 (fun m : ↥(boundaryNodes net twoBusPartition 1) ↦
      restrictToBoundary net twoBusPartition 1 (x.2.1 0) m - θObs 0 m)‖ = |t - t₀| := by
    rw [PiLp.norm_eq_of_L2, hbnd_u, Finset.sum_pair (by simp)]
    simp only [hObs, restrictToBoundary_apply, hθ0_x, hθ0_0, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    rfl
  have hnorm_x₀ : ‖WithLp.toLp 2 (fun m : ↥(boundaryNodes net twoBusPartition 1) ↦
      restrictToBoundary net twoBusPartition 1 θ₀ m - θObs 0 m)‖ = 0 := by
    have hzero : (fun m : ↥(boundaryNodes net twoBusPartition 1) ↦
        restrictToBoundary net twoBusPartition 1 θ₀ m - θObs 0 m) = 0 := by
      ext m; rw [hObs, sub_self]; rfl
    rw [hzero, WithLp.toLp_zero, norm_zero]
  have hdiff : adversarialObj net twoBusPartition 1 1 ρ Υ θBar μ θObs x -
      adversarialObj net twoBusPartition 1 1 ρ Υ θBar μ θObs x₀ =
      (-μ 0 ⟨1, hbnd1⟩ + ρ * ((t + t₀) / 2 - θBar 0 1)) * (t - t₀) + Υ * |t - t₀| := by
    rw [adversarialObj_def, adversarialObj_def, Fin.sum_univ_one, Fin.sum_univ_one]
    dsimp only [x₀]
    rw [hp_eq, hnorm_x, hnorm_x₀, mul_zero, add_zero, hbnd_u]
    have hne01 : (⟨0, hbnd0⟩ : ↥(boundaryNodes net twoBusPartition 1)) ≠ ⟨1, hbnd1⟩ := by simp
    simp only [Finset.sum_pair hne01, restrictToBoundary_apply, hθ0_x, hθ0_0]
    change (zonalCost net twoBusPartition 1 p₀ - (μ 0 ⟨0, hbnd0⟩ * 0 + μ 0 ⟨1, hbnd1⟩ * t) +
        ρ / 2 * ((θBar 0 0 - 0) ^ 2 + (θBar 0 1 - t) ^ 2) + Υ * |t - t₀|) -
      (zonalCost net twoBusPartition 1 p₀ - (μ 0 ⟨0, hbnd0⟩ * 0 + μ 0 ⟨1, hbnd1⟩ * t₀) +
        ρ / 2 * ((θBar 0 0 - 0) ^ 2 + (θBar 0 1 - t₀) ^ 2)) = _
    ring
  rw [hdiff]
  have havg : |(t + t₀) / 2 - θBar 0 1| ≤ |θBar 0 1| + f₀ / β₀ := by
    have h1 := abs_sub ((t + t₀) / 2) (θBar 0 1)
    have h2 : |(t + t₀) / 2| = |t + t₀| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 := abs_add_le t t₀
    linarith
  have hcoef : |-μ 0 ⟨1, hbnd1⟩ + ρ * ((t + t₀) / 2 - θBar 0 1)| ≤
      |μ 0 ⟨1, hbnd1⟩| + ρ * (|θBar 0 1| + f₀ / β₀) := by
    calc |-μ 0 ⟨1, hbnd1⟩ + ρ * ((t + t₀) / 2 - θBar 0 1)|
        ≤ |-μ 0 ⟨1, hbnd1⟩| + |ρ * ((t + t₀) / 2 - θBar 0 1)| := abs_add_le _ _
      _ = |μ 0 ⟨1, hbnd1⟩| + ρ * |(t + t₀) / 2 - θBar 0 1| := by
        rw [abs_neg, abs_mul, abs_of_nonneg hρ]
      _ ≤ |μ 0 ⟨1, hbnd1⟩| + ρ * (|θBar 0 1| + f₀ / β₀) := by gcongr
  have hprod : -((|μ 0 ⟨1, hbnd1⟩| + ρ * (|θBar 0 1| + f₀ / β₀)) * |t - t₀|) ≤
      (-μ 0 ⟨1, hbnd1⟩ + ρ * ((t + t₀) / 2 - θBar 0 1)) * (t - t₀) := by
    have hneg := neg_abs_le ((-μ 0 ⟨1, hbnd1⟩ + ρ * ((t + t₀) / 2 - θBar 0 1)) * (t - t₀))
    rw [abs_mul] at hneg
    have hmul := mul_le_mul_of_nonneg_right hcoef (abs_nonneg (t - t₀))
    linarith
  linarith

/-- On the 2-bus pure-load-bus network with a single noiseless observation (`T = 1`), any
penalty weight `Υ ≥ |μ 0 ⟨1, _⟩| + ρ * (|θBar 0 1| + f₀ / β₀)` makes the true state
`(fun _ ↦ p₀, fun _ ↦ θ₀, d₁ ⟨1, _⟩)` a global minimizer of `adversarialObj` over
`adversarialFeasibleSet`. -/
theorem adversarial_exact_penalty_true_isMinOn_twoBus {β₀ f₀ ρ Υ : ℝ} (hβ₀ : 0 < β₀) (hρ : 0 ≤ ρ)
    (θBar : Fin 1 → Fin 2 → ℝ)
    (μ θObs : Fin 1 → ↥(boundaryNodes (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 1) → ℝ)
    (d₁ p₀ : ↥(twoBusPartition.domesticNodes 1) → ℝ)
    (θ₀ : ↥(extendedNodes (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 1) → ℝ)
    (hfeas₀ : (p₀, θ₀) ∈ zonalGroundedFeasibleSet
      (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1]) twoBusPartition 0 1 d₁)
    (hObs : θObs 0 = restrictToBoundary
      (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1]) twoBusPartition 1 θ₀)
    (hΥ : |μ 0 ⟨1, by simp only [boundaryNodes_twoBusNetwork, Finset.mem_univ]⟩| +
      ρ * (|θBar 0 1| + f₀ / β₀) ≤ Υ) :
    IsMinOn (adversarialObj (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
        twoBusPartition 1 1 ρ Υ θBar μ θObs)
      (adversarialFeasibleSet (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
        twoBusPartition 0 1 ⟨1, (twoBusPartition.mem_domesticNodes_iff 1 1).mpr rfl⟩ 1 d₁)
      (fun _ : Fin 1 ↦ p₀, fun _ : Fin 1 ↦ θ₀,
        d₁ ⟨1, (twoBusPartition.mem_domesticNodes_iff 1 1).mpr rfl⟩) := by
  intro x hx
  have hgap := twoBus_adversarialObj_gap Υ hβ₀ hρ θBar μ θObs d₁ p₀ θ₀ hfeas₀ hObs hx
  have hnn : 0 ≤ (Υ - (|μ 0 ⟨1, by simp only [boundaryNodes_twoBusNetwork, Finset.mem_univ]⟩| +
      ρ * (|θBar 0 1| + f₀ / β₀))) *
      |x.2.1 0 ⟨1, by simp only [extendedNodes_twoBusNetwork, Finset.mem_univ]⟩ -
        θ₀ ⟨1, by simp only [extendedNodes_twoBusNetwork, Finset.mem_univ]⟩| :=
    mul_nonneg (by linarith) (abs_nonneg _)
  change adversarialObj _ _ _ _ _ _ _ _ _ _ ≤ adversarialObj _ _ _ _ _ _ _ _ _ _
  linarith

/-- Exact penalty load recovery on the 2-bus pure-load-bus network: for a single noiseless round
(`T = 1`) with true feasible state `(p₀, θ₀)` at load `d₁`, any penalty weight `Υ` strictly above
`|μ 0 ⟨1, _⟩| + ρ * (|θBar 0 1| + f₀ / β₀)` forces every global minimizer `(pHat, θHat, dHat)` of
`adversarialObj` over `adversarialFeasibleSet` to match `θObs 0` and recover `d₁` exactly. -/
theorem adversarial_exact_penalty_recovery_twoBus {β₀ f₀ ρ Υ : ℝ} (hβ₀ : 0 < β₀) (hρ : 0 ≤ ρ)
    (θBar : Fin 1 → Fin 2 → ℝ)
    (μ θObs : Fin 1 → ↥(boundaryNodes (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 1) → ℝ)
    (d₁ p₀ : ↥(twoBusPartition.domesticNodes 1) → ℝ)
    (θ₀ : ↥(extendedNodes (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 1) → ℝ)
    (hfeas₀ : (p₀, θ₀) ∈ zonalGroundedFeasibleSet
      (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1]) twoBusPartition 0 1 d₁)
    (hObs : θObs 0 = restrictToBoundary
      (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1]) twoBusPartition 1 θ₀)
    (hΥ : |μ 0 ⟨1, by simp only [boundaryNodes_twoBusNetwork, Finset.mem_univ]⟩| +
      ρ * (|θBar 0 1| + f₀ / β₀) < Υ)
    {x : (Fin 1 → (↥(twoBusPartition.domesticNodes 1) → ℝ)) × (Fin 1 →
      (↥(extendedNodes (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
        twoBusPartition 1) → ℝ)) × ℝ}
    (hx : x ∈ adversarialFeasibleSet (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 0 1 ⟨1, (twoBusPartition.mem_domesticNodes_iff 1 1).mpr rfl⟩ 1 d₁)
    (hmin : IsMinOn (adversarialObj (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
        twoBusPartition 1 1 ρ Υ θBar μ θObs)
      (adversarialFeasibleSet (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
        twoBusPartition 0 1 ⟨1, (twoBusPartition.mem_domesticNodes_iff 1 1).mpr rfl⟩ 1 d₁) x) :
    restrictToBoundary (twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1])
      twoBusPartition 1 (x.2.1 0) = θObs 0 ∧
    x.2.2 = d₁ ⟨1, (twoBusPartition.mem_domesticNodes_iff 1 1).mpr rfl⟩ := by
  let net := twoBusNetwork β₀ f₀ ![0, 0] ![10, 0] ![1, 1] ![1, 1]
  have hdom1 : (1 : Fin 2) ∈ twoBusPartition.domesticNodes 1 :=
    (twoBusPartition.mem_domesticNodes_iff 1 1).mpr rfl
  have hext0 : (0 : Fin 2) ∈ extendedNodes net twoBusPartition 1 := by
    simp only [net, extendedNodes_twoBusNetwork, Finset.mem_univ]
  have hext1 : (1 : Fin 2) ∈ extendedNodes net twoBusPartition 1 := by
    simp only [net, extendedNodes_twoBusNetwork, Finset.mem_univ]
  let x₀ := (fun _ : Fin 1 ↦ p₀, fun _ : Fin 1 ↦ θ₀, d₁ ⟨1, hdom1⟩)
  have hx₀ : x₀ ∈ adversarialFeasibleSet net twoBusPartition 0 1 ⟨1, hdom1⟩ 1 d₁ :=
    mem_adversarialFeasibleSet_of_zonalGrounded ⟨1, hdom1⟩ (fun _ ↦ hfeas₀)
  have hgap := twoBus_adversarialObj_gap Υ hβ₀ hρ θBar μ θObs d₁ p₀ θ₀ hfeas₀ hObs hx
  have hle : adversarialObj net twoBusPartition 1 1 ρ Υ θBar μ θObs x ≤
      adversarialObj net twoBusPartition 1 1 ρ Υ θBar μ θObs x₀ := hmin hx₀
  have hpos : 0 < Υ - (|μ 0 ⟨1, by simp only [boundaryNodes_twoBusNetwork, Finset.mem_univ]⟩| +
      ρ * (|θBar 0 1| + f₀ / β₀)) := by linarith
  have habs : |x.2.1 0 ⟨1, hext1⟩ - θ₀ ⟨1, hext1⟩| = 0 := by
    have hmul_le : (Υ - (|μ 0 ⟨1, by simp only [boundaryNodes_twoBusNetwork, Finset.mem_univ]⟩| +
        ρ * (|θBar 0 1| + f₀ / β₀))) * |x.2.1 0 ⟨1, hext1⟩ - θ₀ ⟨1, hext1⟩| ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hmul_le hpos) (abs_nonneg _)
  have ht_eq : x.2.1 0 ⟨1, hext1⟩ = θ₀ ⟨1, hext1⟩ := sub_eq_zero.mp (abs_eq_zero.mp habs)
  have htrack : restrictToBoundary net twoBusPartition 1 (x.2.1 0) = θObs 0 := by
    ext ⟨v, hv⟩
    rw [hObs, restrictToBoundary_apply, restrictToBoundary_apply]
    fin_cases v
    · exact ((hx 0).2.2.2.2 hext0).trans (hfeas₀.2 hext0).symm
    · exact ht_eq
  refine ⟨htrack, ?_⟩
  exact adversarial_zero_tracking_recovers_pureLoadBus (p := fun _ ↦ p₀) (θ := fun _ ↦ θ₀)
    rfl rfl (by simp only [extendedNodes_twoBusNetwork, boundaryNodes_twoBusNetwork,
      Finset.Subset.refl]) (fun _ ↦ hfeas₀) (fun t ↦ by fin_cases t; exact hObs) hx ⟨0, htrack⟩

end NoiselessRecovery

/-! ### 4. Post-Processing Privacy Defense Against Adversarial Inference -/

section AdversarialPrivacyDefense
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq Z]

/-- Post-processing privacy defense against adversarial load inference: any measurable estimator
applied to an `(ε, 0)`-differentially private `T`-iteration boundary-angle transcript preserves
`(ε, 0)`-differential privacy under single-bus `α`-adjacency on `U`. -/
theorem adversarial_inference_privacy_defense {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {z : Z} {T : ℕ} {U : Set (↥(part.domesticNodes z) → ℝ)} {α ε : ℝ}
    {M : (↥(part.domesticNodes z) → ℝ) → Measure (Fin T → (↥(boundaryNodes net part z) → ℝ))}
    (hM : IsRelationDP (fun d d' ↦ d ∈ U ∧ d' ∈ U ∧ opfLoadAdj part z α d d') M ε 0)
    {est : (Fin T → (↥(boundaryNodes net part z) → ℝ)) → ℝ} (hest : Measurable est) :
    IsRelationDP (fun d d' ↦ d ∈ U ∧ d' ∈ U ∧ opfLoadAdj part z α d d')
      (fun d ↦ (M d).map est) ε 0 :=
  hM.map hest

/-- Subtype-universe post-processing privacy defense: any measurable adversarial load estimator
applied to a transcript mechanism on `↥U` that is `(ε, 0)`-differentially private under
single-bus `α`-adjacency preserves `(ε, 0)`-differential privacy on `↥U`. -/
theorem adversarial_inference_privacy_defense_subtype {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {z : Z} {T : ℕ} {U : Set (↥(part.domesticNodes z) → ℝ)} {α ε : ℝ}
    {M : ↥U → Measure (Fin T → (↥(boundaryNodes net part z) → ℝ))}
    (hM : IsRelationDP (fun d d' : ↥U ↦ opfLoadAdj part z α d.1 d'.1) M ε 0)
    {est : (Fin T → (↥(boundaryNodes net part z) → ℝ)) → ℝ} (hest : Measurable est) :
    IsRelationDP (fun d d' : ↥U ↦ opfLoadAdj part z α d.1 d'.1)
      (fun d ↦ (M d).map est) ε 0 :=
  hM.map hest

/-- Worst-case all-but-one side-information privacy guarantee: if two load profiles in `U` agree
on every domestic bus other than `iTarget` and differ by at most `α` at `iTarget`, then any
measurable adversarial load estimator applied to an `(ε, 0)`-DP transcript produces
`(ε, 0)`-indistinguishable inferred-load distributions. -/
theorem adversarial_all_but_one_indistinguishable {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {z : Z} {T : ℕ} {U : Set (↥(part.domesticNodes z) → ℝ)} {α ε : ℝ}
    {M : (↥(part.domesticNodes z) → ℝ) → Measure (Fin T → (↥(boundaryNodes net part z) → ℝ))}
    (hM : IsRelationDP (fun d d' ↦ d ∈ U ∧ d' ∈ U ∧ opfLoadAdj part z α d d') M ε 0)
    {est : (Fin T → (↥(boundaryNodes net part z) → ℝ)) → ℝ} (hest : Measurable est)
    {iTarget : ↥(part.domesticNodes z)} {d d' : ↥(part.domesticNodes z) → ℝ}
    (hd : d ∈ U) (hd' : d' ∈ U)
    (hside : ∀ n : ↥(part.domesticNodes z), n ≠ iTarget → d n = d' n)
    (hα : |d iTarget - d' iTarget| ≤ α) :
    IsApproxIndistinguishable ε 0 ((M d).map est) ((M d').map est) :=
  (adversarial_inference_privacy_defense hM hest).apply
    ⟨hd, hd', (opfLoadAdj_iff part z α d d').mpr (coordAlphaAdj_of_eq_off_single hside hα)⟩

/-- Subtype-universe worst-case all-but-one side-information privacy guarantee for transcript
mechanisms indexed by `↥U`. -/
theorem adversarial_all_but_one_indistinguishable_subtype {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {z : Z} {T : ℕ} {U : Set (↥(part.domesticNodes z) → ℝ)} {α ε : ℝ}
    {M : ↥U → Measure (Fin T → (↥(boundaryNodes net part z) → ℝ))}
    (hM : IsRelationDP (fun d d' : ↥U ↦ opfLoadAdj part z α d.1 d'.1) M ε 0)
    {est : (Fin T → (↥(boundaryNodes net part z) → ℝ)) → ℝ} (hest : Measurable est)
    {iTarget : ↥(part.domesticNodes z)} {d d' : ↥U}
    (hside : ∀ n : ↥(part.domesticNodes z), n ≠ iTarget → d.1 n = d'.1 n)
    (hα : |d.1 iTarget - d'.1 iTarget| ≤ α) :
    IsApproxIndistinguishable ε 0 ((M d).map est) ((M d').map est) :=
  (adversarial_inference_privacy_defense_subtype hM hest).apply
    ((opfLoadAdj_iff part z α d.1 d'.1).mpr (coordAlphaAdj_of_eq_off_single hside hα))

end AdversarialPrivacyDefense

end Papers.arxiv_1910_10136
