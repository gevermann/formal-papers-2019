module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson, "Differentially Private
Distributed Optimal Power Flow", arXiv:1910.10136 (v1), https://arxiv.org/abs/1910.10136.
Original paper copyright (c) 2019 Vladimir Dvorkin, Pascal Van Hentenryck, Jalal Kazempour,
Pierre Pinson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_1910_10136.Defs

/-!
# Distributed Optimal Power Flow via Consensus ADMM

Formalization of Section II ("Towards Distributed OPF Computations") and the sub-problem
well-posedness and regularity properties opening Section III of Vladimir Dvorkin,
Pascal Van Hentenryck, Jalal Kazempour, and Pierre Pinson, *Differentially Private Distributed
Optimal Power Flow* (`arXiv:1910.10136v1`).

## Main declarations

- **Centralized DC-OPF**: `DCOPFNetwork.convexOn_genCost`, `DCOPFNetwork.strictConvexOn_genCost`,
  `DCOPFNetwork.genCost_strictMono_nonneg`, `DCOPFNetwork.sub_ref_mem_centralGroundedFeasibleSet`,
  `DCOPFNetwork.convex_centralFeasibleSet`, `DCOPFNetwork.convex_centralGroundedFeasibleSet`,
  `DCOPFNetwork.convex_reducedCentralFeasibleSet`,
  `DCOPFNetwork.interior_reducedCentralFeasibleSet_nonempty_iff_slater`.
- **Zonal decomposition & consensus**: `sum_zonalCost_eq_genCost`,
  `tieLine_endpoints_mem_boundaryNodes`, `busMatrix_eq_zero_of_not_mem_extendedNodes`,
  `sum_extendedNodes_busMatrix_eq`, `convex_zonalFeasibleSet`, `convex_zonalGroundedFeasibleSet`,
  `centralFeasibleSet_iff_zonal_consensus`.
- **ADMM updates, regularity & sub-problem query**: `isMinOn_consensusUpdate`,
  `existsUnique_zonalSubproblemBoundaryResponse`,
  `BaseAssumption.centralGroundedFeasibleSet_nonempty`,
  `BaseAssumption.zonalGroundedFeasibleSet_nonempty`, `BaseAssumption.exists_centralOptimal`,
  `BaseAssumption.centralOptimal_dispatch_unique`, `zonalSubproblemQuery`,
  `zonalSubproblemQuery_eq_iff`, `continuous_zonalSubproblemQuery`,
  `measurable_zonalSubproblemQuery`.
- **Concrete multi-zone instances & 2-bus closed form**: `twoBusNetwork`, `twoBusPartition`,
  `isCompact_zonalGroundedFeasibleSet_twoBusNetwork`, `baseAssumption_twoBusNetwork`,
  `twoBus_zonalSubproblemQuery_eq`, `twoBusConcreteNetwork`,
  `baseAssumption_twoBusConcreteNetwork`, `threeBusNetwork`, `threeBusPartition`,
  `threeBusNetwork_interior_boundary_witness`, `baseAssumption_threeBusNetwork`.

## Source correspondence

- Centralized DC-OPF (Eq. (1a)–(1d), `root.tex` lines 273–307): convexity, strict monotonicity,
  gauge invariance, and Slater interior characterization.
- Zonal decomposition & consensus (Eq. (2), `root.tex` lines 308–349):
  `sum_zonalCost_eq_genCost`, `centralFeasibleSet_iff_zonal_consensus`, `isMinOn_consensusUpdate`.
- Regularity & sub-problem response (Assumption 1, `root.tex` lines 353–363):
  `BaseAssumption.exists_centralOptimal`, `BaseAssumption.centralOptimal_dispatch_unique`,
  `existsUnique_zonalSubproblemBoundaryResponse`, `zonalSubproblemQuery`,
  `continuous_zonalSubproblemQuery`, `measurable_zonalSubproblemQuery`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for statement discrepancies in Sections I and IV.
-/

@[expose] public section

namespace Papers.arxiv_1910_10136

open Matrix Filter Topology

/-! ### 1. Generation Cost Convexity, Monotonicity, and Centralized Feasibility -/

section GenCostTheory
variable {V E : Type*} [Fintype V]

private lemma quad_sum_combo_gap {ι : Type*} [Fintype ι] (c₂ c₁ x y : ι → ℝ) {a b : ℝ}
    (hab : a + b = 1) : a * (∑ i, (c₂ i * x i ^ 2 + c₁ i * x i)) +
      b * (∑ i, (c₂ i * y i ^ 2 + c₁ i * y i)) -
      ∑ i, (c₂ i * (a * x i + b * y i) ^ 2 + c₁ i * (a * x i + b * y i)) =
      ∑ i, a * b * c₂ i * (x i - y i) ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Convexity of `net.genCost` on `V → ℝ` when `∀ i, 0 ≤ net.c₂ i`. -/
theorem DCOPFNetwork.convexOn_genCost {net : DCOPFNetwork V E} (hc₂ : ∀ i : V, 0 ≤ net.c₂ i) :
    ConvexOn ℝ Set.univ net.genCost := ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ by
  simp only [genCost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hnn : 0 ≤ ∑ i : V, a * b * net.c₂ i * (p i - q i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg ha hb) (hc₂ i)) (sq_nonneg _)
  linarith [quad_sum_combo_gap net.c₂ net.c₁ p q hab]⟩

/-- Strict convexity of `net.genCost` on `V → ℝ` when `∀ i, 0 < net.c₂ i`. -/
theorem DCOPFNetwork.strictConvexOn_genCost {net : DCOPFNetwork V E}
    (hc₂ : ∀ i : V, 0 < net.c₂ i) : StrictConvexOn ℝ Set.univ net.genCost :=
  ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ by
    simp only [genCost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hpq
    have hpos : 0 < ∑ i : V, a * b * net.c₂ i * (p i - q i) ^ 2 := Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) (hc₂ i).le) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀,
        mul_pos (mul_pos (mul_pos ha hb) (hc₂ i₀)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))⟩
    linarith [quad_sum_combo_gap net.c₂ net.c₁ p q hab]⟩

/-- Strict monotonicity of `net.genCost` on nonnegative dispatches when `0 < c₂` and `0 ≤ c₁`. -/
theorem DCOPFNetwork.genCost_strictMono_nonneg {net : DCOPFNetwork V E}
    (hc₂ : ∀ i : V, 0 < net.c₂ i) (hc₁ : ∀ i : V, 0 ≤ net.c₁ i) ⦃p q : V → ℝ⦄
    (hp : ∀ i : V, 0 ≤ p i) (hpq : p < q) : net.genCost p < net.genCost q := by
  rcases Pi.lt_def.mp hpq with ⟨hle, i₀, hlt⟩
  rw [genCost_def, genCost_def]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [← sub_nonneg, show (net.c₂ i * q i ^ 2 + net.c₁ i * q i) -
      (net.c₂ i * p i ^ 2 + net.c₁ i * p i) = (q i - p i) * (net.c₂ i * (p i + q i) + net.c₁ i)
      by ring]
    exact mul_nonneg (sub_nonneg.mpr (hle i))
      (add_nonneg (mul_nonneg (hc₂ i).le (by linarith [hp i, hle i])) (hc₁ i))
  · rw [← sub_pos, show (net.c₂ i₀ * q i₀ ^ 2 + net.c₁ i₀ * q i₀) -
      (net.c₂ i₀ * p i₀ ^ 2 + net.c₁ i₀ * p i₀) =
      (q i₀ - p i₀) * (net.c₂ i₀ * (p i₀ + q i₀) + net.c₁ i₀) by ring]
    exact mul_pos (sub_pos.mpr hlt)
      (by linarith [mul_pos (hc₂ i₀) (show 0 < p i₀ + q i₀ by linarith [hp i₀]), hc₁ i₀])

end GenCostTheory

section CentralFeasibleTheory
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma convex_bounds {a b x y lo hi : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) : lo ≤ a * x + b * y ∧ a * x + b * y ≤ hi := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  exact ⟨by nlinarith, by nlinarith⟩

/-- Gauge invariance: shifting angles by `-θ ref` grounds any feasible pair with identical cost. -/
theorem DCOPFNetwork.sub_ref_mem_centralGroundedFeasibleSet {net : DCOPFNetwork V E} (ref : V)
    {d p θ : V → ℝ} (hx : (p, θ) ∈ net.centralFeasibleSet d) :
    (p, fun i ↦ θ i - θ ref) ∈ net.centralGroundedFeasibleSet ref d ∧
      net.genCost (p, fun i ↦ θ i - θ ref).1 = net.genCost p := by
  refine ⟨⟨⟨hx.1, fun ℓ ↦ ?_, fun i ↦ ?_⟩, sub_self _⟩, rfl⟩
  · simpa [sub_sub_sub_cancel_right] using hx.2.1 ℓ
  · rw [net.busMatrix_mulVec_sub_const]; exact hx.2.2 i

/-- Convexity of `net.centralFeasibleSet d`. -/
theorem DCOPFNetwork.convex_centralFeasibleSet (net : DCOPFNetwork V E) (d : V → ℝ) :
    Convex ℝ (net.centralFeasibleSet d) := by
  rintro ⟨p₁, θ₁⟩ ⟨hp₁, hf₁, hb₁⟩ ⟨p₂, θ₂⟩ ⟨hp₂, hf₂, hb₂⟩ a b ha hb hab
  refine ⟨fun i ↦ convex_bounds ha hb hab (hp₁ i) (hp₂ i), fun ℓ ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show net.β ℓ * ((a * θ₁ (net.s ℓ) + b * θ₂ (net.s ℓ)) -
        (a * θ₁ (net.r ℓ) + b * θ₂ (net.r ℓ))) = a * (net.β ℓ * (θ₁ (net.s ℓ) - θ₁ (net.r ℓ))) +
        b * (net.β ℓ * (θ₂ (net.s ℓ) - θ₂ (net.r ℓ))) by ring]
    exact convex_bounds ha hb hab (hf₁ ℓ) (hf₂ ℓ)
  · change (net.busMatrix *ᵥ (a • θ₁ + b • θ₂)) i = a * p₁ i + b * p₂ i - d i
    have hb' : b = 1 - a := by linarith
    rw [mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hb₁ i, hb₂ i, hb']
    ring

/-- Convexity of `net.centralGroundedFeasibleSet ref d`. -/
theorem DCOPFNetwork.convex_centralGroundedFeasibleSet (net : DCOPFNetwork V E) (ref : V)
    (d : V → ℝ) : Convex ℝ (net.centralGroundedFeasibleSet ref d) :=
  fun _ hx _ hy _ _ ha hb hab ↦
    ⟨net.convex_centralFeasibleSet d hx.1 hy.1 ha hb hab, by simp [hx.2, hy.2]⟩

/-- Convexity of `net.reducedCentralFeasibleSet ref d`. -/
theorem DCOPFNetwork.convex_reducedCentralFeasibleSet (net : DCOPFNetwork V E) (ref : V)
    (d : V → ℝ) : Convex ℝ (net.reducedCentralFeasibleSet ref d) := by
  rintro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rw [← net.centralLift_mem_centralGroundedFeasibleSet_iff] at hθ₁ hθ₂ ⊢
  have hb' : b = 1 - a := by linarith
  rw [show net.centralLift ref d (a • θ₁ + b • θ₂) =
      a • net.centralLift ref d θ₁ + b • net.centralLift ref d θ₂ by
    ext i
    · simp only [DCOPFNetwork.centralLift_apply, map_add, map_smul, mulVec_add, mulVec_smul,
        Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb']
      ring
    · simp only [DCOPFNetwork.centralLift_apply, map_add, map_smul, Prod.smul_snd, Prod.snd_add,
        Pi.add_apply, Pi.smul_apply]]
  exact net.convex_centralGroundedFeasibleSet ref d hθ₁ hθ₂ ha hb hab

private lemma isClosed_centralGroundedFeasibleSet (net : DCOPFNetwork V E) (ref : V) (d : V → ℝ) :
    IsClosed (net.centralGroundedFeasibleSet ref d) := by
  have hmul : Continuous (fun x : (V → ℝ) × (V → ℝ) ↦ net.busMatrix *ᵥ x.2) :=
    continuous_pi fun _ ↦ by simp only [mulVec, dotProduct]; fun_prop
  rw [show net.centralGroundedFeasibleSet ref d =
      (((⋂ i : V, {x | net.pMin i ≤ x.1 i} ∩ {x | x.1 i ≤ net.pMax i}) ∩
        (⋂ ℓ : E, {x | -net.fMax ℓ ≤ net.β ℓ * (x.2 (net.s ℓ) - x.2 (net.r ℓ))} ∩
          {x | net.β ℓ * (x.2 (net.s ℓ) - x.2 (net.r ℓ)) ≤ net.fMax ℓ})) ∩
        (⋂ i : V, {x | (net.busMatrix *ᵥ x.2) i = x.1 i - d i})) ∩ {x | x.2 ref = 0} by
    ext x; simp [and_assoc]]
  refine (((isClosed_iInter fun _ ↦ ?_).inter (isClosed_iInter fun _ ↦ ?_)).inter
    (isClosed_iInter fun i ↦ isClosed_eq ((continuous_apply i).comp hmul) (by fun_prop))).inter
    (isClosed_eq (by fun_prop) continuous_const) <;>
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

private lemma slater_imp_interior_nonempty {net : DCOPFNetwork V E} (ref : V) {d p θ : V → ℝ}
    (hfeas : (p, θ) ∈ net.centralFeasibleSet d) (hp : ∀ i, net.pMin i < p i ∧ p i < net.pMax i)
    (hf : ∀ ℓ, -net.fMax ℓ < net.β ℓ * (θ (net.s ℓ) - θ (net.r ℓ)) ∧
      net.β ℓ * (θ (net.s ℓ) - θ (net.r ℓ)) < net.fMax ℓ) :
    (interior (net.reducedCentralFeasibleSet ref d)).Nonempty := by
  have hc_ext := continuous_extendZero ref
  have hmul : Continuous (fun x : {i : V // i ≠ ref} → ℝ ↦ net.busMatrix *ᵥ extendZero ref x) :=
    continuous_pi fun _ ↦ by simp only [mulVec, dotProduct]; fun_prop
  let U : Set ({i : V // i ≠ ref} → ℝ) :=
    (⋂ i : V, {x | net.pMin i < d i + (net.busMatrix *ᵥ extendZero ref x) i} ∩
        {x | d i + (net.busMatrix *ᵥ extendZero ref x) i < net.pMax i}) ∩
    (⋂ ℓ : E,
      {x | -net.fMax ℓ < net.β ℓ * (extendZero ref x (net.s ℓ) - extendZero ref x (net.r ℓ))} ∩
        {x | net.β ℓ * (extendZero ref x (net.s ℓ) - extendZero ref x (net.r ℓ)) < net.fMax ℓ})
  have hU : IsOpen U :=
    (isOpen_iInter_of_finite fun _ ↦ (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop))).inter
    (isOpen_iInter_of_finite fun _ ↦ (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop)))
  have hsub : U ⊆ net.reducedCentralFeasibleSet ref d := fun _ ⟨h₁, h₂⟩ ↦
    ⟨fun i ↦ ⟨(Set.mem_iInter.mp h₁ i).1.le, (Set.mem_iInter.mp h₁ i).2.le⟩,
      fun ℓ ↦ ⟨(Set.mem_iInter.mp h₂ ℓ).1.le, (Set.mem_iInter.mp h₂ ℓ).2.le⟩⟩
  let θ₀ : {i : V // i ≠ ref} → ℝ := fun i ↦ θ i.1 - θ ref
  have hθ₀ := extendZero_restrict (ref := ref) (θ := fun i ↦ θ i - θ ref) (sub_self (θ ref))
  refine ⟨θ₀, hU.subset_interior_iff.mpr hsub ⟨Set.mem_iInter.mpr fun i ↦ ?_,
      Set.mem_iInter.mpr fun ℓ ↦ ?_⟩⟩
  · change net.pMin i < d i + (net.busMatrix *ᵥ extendZero ref θ₀) i ∧
      d i + (net.busMatrix *ᵥ extendZero ref θ₀) i < net.pMax i
    rw [hθ₀, net.busMatrix_mulVec_sub_const, hfeas.2.2 i, add_sub_cancel]; exact hp i
  · change -net.fMax ℓ < net.β ℓ * (extendZero ref θ₀ (net.s ℓ) - extendZero ref θ₀ (net.r ℓ)) ∧
      net.β ℓ * (extendZero ref θ₀ (net.s ℓ) - extendZero ref θ₀ (net.r ℓ)) < net.fMax ℓ
    rw [hθ₀]; simpa [sub_sub_sub_cancel_right] using hf ℓ

private lemma strict_bounds_of_mem_interior {ι : Type*} {S : Set (ι → ℝ)} {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ interior S) {f g : (ι → ℝ) → ℝ} {a b : ℝ}
    (hf_step : ∀ t : ℝ, ∀ v : ι → ℝ, f (x₀ + t • v) = f x₀ + t * g v)
    (hS : ∀ x ∈ S, a ≤ f x ∧ f x ≤ b) {v : ι → ℝ} (hgv : g v ≠ 0) : a < f x₀ ∧ f x₀ < b := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_interior.preimage (show Continuous (fun t : ℝ ↦ x₀ + t • v) by fun_prop))
    0 (by simpa using hx₀)
  have hb₁ := hS _ (interior_subset (hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; linarith)))
  have hb₂ := hS _ (interior_subset (hball (show -(ε / 2) ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_neg, abs_of_pos (half_pos hε)]; linarith)))
  rw [hf_step] at hb₁ hb₂
  rcases lt_or_gt_of_ne hgv with hlt | hgt
  · have hm := mul_neg_of_pos_of_neg (half_pos hε) hlt; exact ⟨by linarith, by linarith⟩
  · have hm := mul_pos (half_pos hε) hgt; exact ⟨by linarith, by linarith⟩

/-- When every line has nonzero susceptance and distinct endpoints and every bus row of
`net.busMatrix` is nonzero, `(interior (net.reducedCentralFeasibleSet ref d)).Nonempty` holds if
and only if a strict Slater feasible point `(p, θ) ∈ net.centralFeasibleSet d` exists. -/
theorem DCOPFNetwork.interior_reducedCentralFeasibleSet_nonempty_iff_slater
    {net : DCOPFNetwork V E} (ref : V) (d : V → ℝ) (hβ : ∀ ℓ : E, net.β ℓ ≠ 0)
    (hlen : ∀ ℓ : E, net.s ℓ ≠ net.r ℓ) (hbus : ∀ i : V, ∃ j : V, net.busMatrix i j ≠ 0) :
    (interior (net.reducedCentralFeasibleSet ref d)).Nonempty ↔
      ∃ p θ : V → ℝ, (p, θ) ∈ net.centralFeasibleSet d ∧
        (∀ i, net.pMin i < p i ∧ p i < net.pMax i) ∧
        (∀ ℓ, -net.fMax ℓ < net.β ℓ * (θ (net.s ℓ) - θ (net.r ℓ)) ∧
          net.β ℓ * (θ (net.s ℓ) - θ (net.r ℓ)) < net.fMax ℓ) := by
  refine ⟨fun ⟨θFree, hθFree⟩ ↦ ?_, fun ⟨p, θ, hfeas, hp, hf⟩ ↦
    slater_imp_interior_nonempty ref hfeas hp hf⟩
  have hmem := interior_subset hθFree
  let θ := extendZero ref θFree
  refine ⟨fun i ↦ d i + (net.busMatrix *ᵥ θ) i, θ, ⟨hmem.1, hmem.2, fun _ ↦ by simp⟩,
    fun i ↦ ?_, fun ℓ ↦ ?_⟩
  · have hex : ∃ k : {v : V // v ≠ ref}, net.busMatrix i k.1 ≠ 0 := by
      by_contra! hall
      obtain ⟨j, hj⟩ := hbus i
      by_cases hjr : j = ref
      · subst hjr
        have hrow := net.sum_busMatrix_row i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hrow
        have herase : ∑ k ∈ Finset.univ.erase j, net.busMatrix i k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ hall ⟨k, (Finset.mem_erase.mp hk).1⟩
        exact hj (by linarith)
      · exact hj (hall ⟨j, hjr⟩)
    obtain ⟨k, hk⟩ := hex
    have hv : extendZero ref (Pi.single k 1) = Pi.single k.1 1 := by
      ext m
      by_cases hm : m = ref
      · subst hm; simp [k.2.symm]
      · simp [hm, Pi.single_apply, Subtype.ext_iff]
    exact strict_bounds_of_mem_interior hθFree (g := fun u ↦ (net.busMatrix *ᵥ extendZero ref u) i)
      (fun t u ↦ by rw [map_add, map_smul, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_assoc])
      (fun x hx ↦ hx.1 i) (v := Pi.single k 1) (by rw [hv, mulVec_single_one]; exact hk)
  · have hex : ∃ v : {v : V // v ≠ ref} → ℝ,
        net.β ℓ * (extendZero ref v (net.s ℓ) - extendZero ref v (net.r ℓ)) ≠ 0 := by
      by_cases hs : net.s ℓ = ref
      · have hr : net.r ℓ ≠ ref := fun h ↦ hlen ℓ (hs.trans h.symm)
        exact ⟨Pi.single ⟨net.r ℓ, hr⟩ 1, by simp [hs, hr, hβ ℓ]⟩
      · refine ⟨Pi.single ⟨net.s ℓ, hs⟩ 1, ?_⟩
        by_cases hr : net.r ℓ = ref
        · simp [hs, hr, hβ ℓ]
        · simp [hs, hr, Subtype.ext_iff, (hlen ℓ).symm, hβ ℓ]
    obtain ⟨v, hv⟩ := hex
    exact strict_bounds_of_mem_interior hθFree
      (g := fun u ↦ net.β ℓ * (extendZero ref u (net.s ℓ) - extendZero ref u (net.r ℓ)))
      (fun t u ↦ by rw [map_add, map_smul]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                    ring) (fun x hx ↦ hx.2 ℓ) hv

end CentralFeasibleTheory

/-! ### 2. Zonal Decomposition and Exact Consensus Equivalence -/

section ZonalCostSum
variable {V E Z : Type*} [Fintype V] [Fintype Z] [DecidableEq Z]

/-- Summing `zonalCost` across all zones recovers `net.genCost`. -/
theorem sum_zonalCost_eq_genCost (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (p : V → ℝ) : ∑ z : Z, zonalCost net part z (fun i ↦ p i.1) = net.genCost p := by
  classical
  have hdisj : (↑(Finset.univ : Finset Z) : Set Z).PairwiseDisjoint part.domesticNodes :=
    fun _ _ _ _ hne ↦ part.pairwiseDisjoint_domesticNodes hne
  have hstep : ∀ z : Z, zonalCost net part z (fun i ↦ p i.1) =
      ∑ i ∈ part.domesticNodes z, (net.c₂ i * (p i) ^ 2 + net.c₁ i * p i) := fun z ↦ by
    rw [zonalCost_def]
    exact Finset.sum_coe_sort (part.domesticNodes z) (fun i ↦ net.c₂ i * (p i) ^ 2 + net.c₁ i * p i)
  simp_rw [hstep, ← Finset.sum_biUnion hdisj, part.biUnion_domesticNodes, DCOPFNetwork.genCost_def]

end ZonalCostSum

section ZonalDecompositionTheory
variable {V E Z : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq Z]

/-- Both endpoints of any inter-zone tie-line in `zoneLines net part z` lie in `boundaryNodes`. -/
theorem tieLine_endpoints_mem_boundaryNodes [Fintype Z] {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {z : Z} {ℓ : E}
    (htie : part.zoneOf (net.s ℓ) ≠ part.zoneOf (net.r ℓ)) (hℓ : ℓ ∈ zoneLines net part z) :
    net.s ℓ ∈ boundaryNodes net part z ∧ net.r ℓ ∈ boundaryNodes net part z := by
  have hz := endpoints_mem_extendedNodes_of_mem_zoneLines hℓ
  have hzs := endpoints_mem_extendedNodes_of_mem_zoneLines (net := net) (part := part)
    ((mem_zoneLines_iff net part (part.zoneOf (net.s ℓ)) ℓ).mpr (Or.inl rfl))
  have hzr := endpoints_mem_extendedNodes_of_mem_zoneLines (net := net) (part := part)
    ((mem_zoneLines_iff net part (part.zoneOf (net.r ℓ)) ℓ).mpr (Or.inr rfl))
  by_cases hsz : part.zoneOf (net.s ℓ) = z
  · have hrz : part.zoneOf (net.r ℓ) ≠ z := fun h ↦ htie (hsz.trans h.symm)
    exact ⟨(mem_boundaryNodes_iff net part z _).mpr ⟨hz.1, _, hrz, hzr.1⟩,
      (mem_boundaryNodes_iff net part z _).mpr ⟨hz.2, _, hrz, hzr.2⟩⟩
  · exact ⟨(mem_boundaryNodes_iff net part z _).mpr ⟨hz.1, _, hsz, hzs.1⟩,
      (mem_boundaryNodes_iff net part z _).mpr ⟨hz.2, _, hsz, hzs.2⟩⟩

private lemma assembleAngle_eq_of_consensus [Fintype Z] {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {θ_z : ∀ z : Z, ↥(extendedNodes net part z) → ℝ} {θBar : V → ℝ}
    (hcons : consensusConstraint net part θ_z θBar) (z : Z) (m : ↥(extendedNodes net part z)) :
    assembleAngle net part θ_z m.1 = θ_z z m := by
  rcases m with ⟨v, hv⟩
  by_cases hz : part.zoneOf v = z
  · subst hz; rfl
  · have hm : v ∈ extendedNodes net part (part.zoneOf v) :=
      domesticNodes_subset_extendedNodes net part _ ((part.mem_domesticNodes_iff _ _).mpr rfl)
    exact (hcons (part.zoneOf v)
      ⟨v, (mem_boundaryNodes_iff net part _ v).mpr ⟨hm, z, Ne.symm hz, hv⟩⟩).trans
      (hcons z ⟨v, (mem_boundaryNodes_iff net part z v).mpr ⟨hv, _, hz, hm⟩⟩).symm

variable [DecidableEq E]

/-- For `i ∈ R_z` and `j ∉ V_z`, the bus susceptance entry `net.busMatrix i j` vanishes. -/
theorem busMatrix_eq_zero_of_not_mem_extendedNodes {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {z : Z} {i j : V}
    (hi : i ∈ part.domesticNodes z) (hj : j ∉ extendedNodes net part z) :
    net.busMatrix i j = 0 := by
  rw [part.mem_domesticNodes_iff] at hi
  rw [mem_extendedNodes_iff] at hj
  push Not at hj
  rw [net.busMatrix_apply]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  by_cases his : i = net.s ℓ
  · simp [show j ≠ net.s ℓ from fun h ↦ hj.1 (h ▸ his ▸ hi),
      show j ≠ net.r ℓ from fun h ↦ (hj.2 ℓ).1 (his ▸ hi) h.symm]
  · by_cases hir : i = net.r ℓ
    · simp [show j ≠ net.s ℓ from fun h ↦ (hj.2 ℓ).2 (hir ▸ hi) h.symm,
        show j ≠ net.r ℓ from fun h ↦ hj.1 (h ▸ hir ▸ hi)]
    · simp [his, hir]

/-- For any domestic bus `i ∈ R_z`, `(net.busMatrix *ᵥ θ) i` sums strictly over `V_z`. -/
theorem sum_extendedNodes_busMatrix_eq {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {z : Z} {i : V} (hi : i ∈ part.domesticNodes z) (θ : V → ℝ) :
    ∑ m ∈ extendedNodes net part z, net.busMatrix i m * θ m = (net.busMatrix *ᵥ θ) i :=
  Finset.sum_subset (Finset.subset_univ _) fun _ _ hm ↦ by
    rw [busMatrix_eq_zero_of_not_mem_extendedNodes hi hm, zero_mul]

/-- Convexity of `zonalFeasibleSet net part z d_z`. -/
theorem convex_zonalFeasibleSet (net : DCOPFNetwork V E) (part : ZonalPartition V Z) (z : Z)
    (d_z : ↥(part.domesticNodes z) → ℝ) : Convex ℝ (zonalFeasibleSet net part z d_z) := by
  rintro ⟨p₁, θ₁⟩ ⟨hp₁, hf₁, hb₁⟩ ⟨p₂, θ₂⟩ ⟨hp₂, hf₂, hb₂⟩ a b ha hb hab
  refine ⟨fun i ↦ convex_bounds ha hb hab (hp₁ i) (hp₂ i), fun ℓ hℓ ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set hs := (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1
    set hr := (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2
    rw [show net.β ℓ * ((a * θ₁ ⟨net.s ℓ, hs⟩ + b * θ₂ ⟨net.s ℓ, hs⟩) -
        (a * θ₁ ⟨net.r ℓ, hr⟩ + b * θ₂ ⟨net.r ℓ, hr⟩)) =
        a * (net.β ℓ * (θ₁ ⟨net.s ℓ, hs⟩ - θ₁ ⟨net.r ℓ, hr⟩)) +
        b * (net.β ℓ * (θ₂ ⟨net.s ℓ, hs⟩ - θ₂ ⟨net.r ℓ, hr⟩)) by ring]
    exact convex_bounds ha hb hab (hf₁ ℓ hℓ) (hf₂ ℓ hℓ)
  · dsimp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    have hsum : ∑ m : ↥(extendedNodes net part z), net.busMatrix i.1 m.1 * (a * θ₁ m + b * θ₂ m) =
        a * (∑ m : ↥(extendedNodes net part z), net.busMatrix i.1 m.1 * θ₁ m) +
        b * (∑ m : ↥(extendedNodes net part z), net.busMatrix i.1 m.1 * θ₂ m) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hb₁ i, hb₂ i, hb']; ring

/-- Convexity of `zonalGroundedFeasibleSet net part ref z d_z`. -/
theorem convex_zonalGroundedFeasibleSet (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (ref : V) (z : Z) (d_z : ↥(part.domesticNodes z) → ℝ) :
    Convex ℝ (zonalGroundedFeasibleSet net part ref z d_z) :=
  fun _ hx _ hy _ _ ha hb hab ↦
    ⟨convex_zonalFeasibleSet net part z d_z hx.1 hy.1 ha hb hab, fun h ↦ by simp [hx.2 h, hy.2 h]⟩

/-- Closedness of `zonalGroundedFeasibleSet net part ref z d_z`. -/
theorem isClosed_zonalGroundedFeasibleSet (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (ref : V) (z : Z) (d_z : ↥(part.domesticNodes z) → ℝ) :
    IsClosed (zonalGroundedFeasibleSet net part ref z d_z) := by
  rw [show zonalGroundedFeasibleSet net part ref z d_z =
      (((⋂ i : ↥(part.domesticNodes z), {x | net.pMin i.1 ≤ x.1 i} ∩ {x | x.1 i ≤ net.pMax i.1}) ∩
        (⋂ (ℓ : E) (hℓ : ℓ ∈ zoneLines net part z),
          {x | -net.fMax ℓ ≤ net.β ℓ *
            (x.2 ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩ -
              x.2 ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩)} ∩
          {x | net.β ℓ *
            (x.2 ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩ -
              x.2 ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩) ≤ net.fMax ℓ})) ∩
        (⋂ i : ↥(part.domesticNodes z),
          {x | ∑ m : ↥(extendedNodes net part z), net.busMatrix i.1 m.1 * x.2 m = x.1 i - d_z i}))
      ∩ (⋂ h : ref ∈ extendedNodes net part z, {x | x.2 ⟨ref, h⟩ = 0}) by ext x; simp [and_assoc]]
  refine (((isClosed_iInter fun _ ↦ ?_).inter
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_)).inter
    (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop))).inter
    (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const) <;>
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

private lemma zonalGrounded_of_mem_central (part : ZonalPartition V Z) {net : DCOPFNetwork V E}
    {ref : V} {d p θ : V → ℝ} (hx : (p, θ) ∈ net.centralGroundedFeasibleSet ref d) (z : Z) :
    ((fun i : ↥(part.domesticNodes z) ↦ p i.1), (fun m : ↥(extendedNodes net part z) ↦ θ m.1)) ∈
      zonalGroundedFeasibleSet net part ref z (fun i ↦ d i.1) := by
  refine ⟨⟨fun i ↦ hx.1.1 i.1, fun ℓ _ ↦ hx.1.2.1 ℓ, fun i ↦ ?_⟩, fun _ ↦ hx.2⟩
  rw [Finset.sum_coe_sort (extendedNodes net part z) (fun m ↦ net.busMatrix i.1 m * θ m),
    sum_extendedNodes_busMatrix_eq i.2 θ, hx.1.2.2 i.1]

/-- Exact central--zonal feasibility and generation-cost equivalence under `consensusConstraint`. -/
theorem centralFeasibleSet_iff_zonal_consensus [Fintype Z] (net : DCOPFNetwork V E)
    (part : ZonalPartition V Z) (d : V → ℝ) (C : ℝ) :
    (∃ x ∈ net.centralFeasibleSet d, net.genCost x.1 = C) ↔
      ∃ (p_z : ∀ z : Z, ↥(part.domesticNodes z) → ℝ)
        (θ_z : ∀ z : Z, ↥(extendedNodes net part z) → ℝ) (θBar : V → ℝ),
        (∀ z : Z, (p_z z, θ_z z) ∈ zonalFeasibleSet net part z (fun i ↦ d i.1)) ∧
        consensusConstraint net part θ_z θBar ∧ ∑ z : Z, zonalCost net part z (p_z z) = C := by
  refine ⟨fun ⟨⟨p, θ⟩, hx, hC⟩ ↦ ⟨fun _ i ↦ p i.1, fun _ m ↦ θ m.1, θ,
      fun z ↦ ⟨fun i ↦ hx.1 i.1, fun ℓ _ ↦ hx.2.1 ℓ, fun i ↦ ?_⟩, fun _ _ ↦ rfl,
      (sum_zonalCost_eq_genCost net part p).trans hC⟩,
    fun ⟨p_z, θ_z, _, hz, hcons, hC⟩ ↦ ⟨(assembleDispatch part p_z, assembleAngle net part θ_z),
      ⟨fun i ↦ (hz (part.zoneOf i)).1 ⟨i, (part.mem_domesticNodes_iff _ _).mpr rfl⟩,
        fun ℓ ↦ ?_, fun i ↦ ?_⟩, ?_⟩⟩
  · rw [Finset.sum_coe_sort (extendedNodes net part _) (fun m ↦ net.busMatrix i.1 m * θ m),
      sum_extendedNodes_busMatrix_eq i.2 θ, hx.2.2 i.1]
  · let z := part.zoneOf (net.s ℓ)
    have hℓ : ℓ ∈ zoneLines net part z := (mem_zoneLines_iff net part z ℓ).mpr (Or.inl rfl)
    simpa only [assembleAngle_eq_of_consensus hcons z
      ⟨net.s ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).1⟩,
      assembleAngle_eq_of_consensus hcons z
      ⟨net.r ℓ, (endpoints_mem_extendedNodes_of_mem_zoneLines hℓ).2⟩] using (hz z).2.1 ℓ hℓ
  · let z := part.zoneOf i
    have hi : i ∈ part.domesticNodes z := (part.mem_domesticNodes_iff z i).mpr rfl
    rw [← sum_extendedNodes_busMatrix_eq hi (assembleAngle net part θ_z),
      ← Finset.sum_coe_sort (extendedNodes net part z),
      show ∑ m : ↥(extendedNodes net part z), net.busMatrix i m.1 * assembleAngle net part θ_z m.1 =
        ∑ m : ↥(extendedNodes net part z), net.busMatrix i m.1 * θ_z z m from
        Finset.sum_congr rfl fun m _ ↦ by rw [assembleAngle_eq_of_consensus hcons z m],
      (hz z).2.2 ⟨i, hi⟩]
    rfl
  · rw [← hC, ← sum_zonalCost_eq_genCost net part (assembleDispatch part p_z)]
    exact Finset.sum_congr rfl fun z _ ↦ by congr 1; ext i; exact assembleDispatch_coe part p_z z i

/-- Compactness criterion for `zonalGroundedFeasibleSet` from a uniform angle bound `B`. -/
theorem isCompact_zonalGrounded_of_angle_bdd {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {z : Z} {d_z : ↥(part.domesticNodes z) → ℝ} (B : ℝ)
    (hbdd : ∀ x ∈ zonalGroundedFeasibleSet net part ref z d_z,
      ∀ m : ↥(extendedNodes net part z), -B ≤ x.2 m ∧ x.2 m ≤ B) :
    IsCompact (zonalGroundedFeasibleSet net part ref z d_z) :=
  ((isCompact_univ_pi fun _ : ↥(part.domesticNodes z) ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ : ↥(extendedNodes net part z) ↦ isCompact_Icc (a := -B) (b := B))
    ).of_isClosed_subset (isClosed_zonalGroundedFeasibleSet net part ref z d_z)
    fun x hx ↦ ⟨fun i _ ↦ hx.1.1 i, fun m _ ↦ hbdd x hx m⟩

end ZonalDecompositionTheory

/-! ### 3. Consensus ADMM Optimality, BaseAssumption, and Sub-Problem Query -/

section ADMMTheory
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq Z]

private lemma sum_coe_eq_sum_dite {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (g : ↥s → ℝ) : (∑ i : ↥s, g i) = ∑ v : α, if hv : v ∈ s then g ⟨v, hv⟩ else 0 := by
  let g' : α → ℝ := fun v ↦ if hv : v ∈ s then g ⟨v, hv⟩ else 0
  calc (∑ i : ↥s, g i) = ∑ i : ↥s, g' i.1 := Finset.sum_congr rfl fun i _ ↦ by simp [g', i.2]
    _ = ∑ v ∈ s, g' v := Finset.sum_coe_sort s g'
    _ = ∑ v : α, g' v := Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ by simp [g', hv]

/-- For `0 < ρ`, `consensusUpdate` globally minimizes `consensusStepObj` over `V → ℝ`. -/
theorem isMinOn_consensusUpdate (net : DCOPFNetwork V E) (part : ZonalPartition V Z) {ρ : ℝ}
    (hρ : 0 < ρ) (μ θ_M : ∀ z : Z, ↥(boundaryNodes net part z) → ℝ) :
    IsMinOn (consensusStepObj net part ρ μ θ_M) Set.univ (consensusUpdate net part ρ μ θ_M) := by
  intro θBar _
  set θStar := consensusUpdate net part ρ μ θ_M
  have hrew : ∀ φ : V → ℝ, consensusStepObj net part ρ μ θ_M φ =
      ∑ v : V, ∑ z : Z, if hv : v ∈ boundaryNodes net part z
        then μ z ⟨v, hv⟩ * (φ v - θ_M z ⟨v, hv⟩) + (ρ / 2) * (φ v - θ_M z ⟨v, hv⟩) ^ 2
        else 0 := fun _ ↦ by
    rw [consensusStepObj_def, ← Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ sum_coe_eq_sum_dite _ _
  change consensusStepObj net part ρ μ θ_M θStar ≤ consensusStepObj net part ρ μ θ_M θBar
  rw [hrew θStar, hrew θBar]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  let zones_v := Finset.univ.filter (fun z : Z ↦ v ∈ boundaryNodes net part z)
  by_cases hne : zones_v.Nonempty
  · let a : Z → ℝ := fun z ↦ if v ∈ boundaryNodes net part z then 1 else 0
    let θv : Z → ℝ := fun z ↦ if hv : v ∈ boundaryNodes net part z then θ_M z ⟨v, hv⟩ else 0
    let μv : Z → ℝ := fun z ↦ if hv : v ∈ boundaryNodes net part z then μ z ⟨v, hv⟩ else 0
    have hterm : ∀ (t : ℝ) (z : Z), (if hv : v ∈ boundaryNodes net part z
        then μ z ⟨v, hv⟩ * (t - θ_M z ⟨v, hv⟩) + (ρ / 2) * (t - θ_M z ⟨v, hv⟩) ^ 2 else 0) =
        a z * (μv z * (t - θv z) + (ρ / 2) * (t - θv z) ^ 2) := fun _ z ↦ by
      by_cases hv : v ∈ boundaryNodes net part z <;>
        simp only [a, θv, μv, hv, ↓reduceDIte, ↓reduceIte, one_mul, zero_mul]
    simp_rw [hterm]
    have hcard : (0 : ℝ) < zones_v.card := Nat.cast_pos.mpr hne.card_pos
    have hstar : (∑ z : Z, a z) * θStar v = ∑ z : Z, a z * (θv z - μv z / ρ) := by
      have hc : (∑ z : Z, a z) = zones_v.card := by simp [a, zones_v]
      have hnum : (∑ z : Z, if hv : v ∈ boundaryNodes net part z
          then θ_M z ⟨v, hv⟩ - μ z ⟨v, hv⟩ / ρ else 0) = ∑ z : Z, a z * (θv z - μv z / ρ) :=
        Finset.sum_congr rfl fun z _ ↦ by
          by_cases hv : v ∈ boundaryNodes net part z <;>
            simp only [a, θv, μv, hv, ↓reduceDIte, ↓reduceIte, one_mul, zero_mul]
      simp only [hc, θStar, consensusUpdate_def, zones_v, hne, ↓reduceIte, hnum]
      exact mul_div_cancel₀ _ hcard.ne'
    have hgrad : ∑ z : Z, a z * (μv z + ρ * (θStar v - θv z)) = 0 := by
      have hmul := congrArg (ρ * ·) hstar
      rw [← mul_assoc, mul_comm ρ, mul_assoc, Finset.sum_mul, Finset.mul_sum] at hmul
      have h0 : ∑ z : Z, (a z * (ρ * θStar v) - ρ * (a z * (θv z - μv z / ρ))) = 0 := by
        rw [Finset.sum_sub_distrib, hmul, sub_self]
      exact (Finset.sum_congr rfl fun _ _ ↦ by field_simp [hρ.ne']; ring).trans h0
    have hgap : ∑ z : Z, (a z * (μv z * (θBar v - θv z) + (ρ / 2) * (θBar v - θv z) ^ 2) -
        a z * (μv z * (θStar v - θv z) + (ρ / 2) * (θStar v - θv z) ^ 2)) =
        (θBar v - θStar v) * (∑ z : Z, a z * (μv z + ρ * (θStar v - θv z))) +
        ∑ z : Z, a z * ((ρ / 2) * (θBar v - θStar v) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_sub_distrib, hgrad, mul_zero, zero_add] at hgap
    have hnn : 0 ≤ ∑ z : Z, a z * ((ρ / 2) * (θBar v - θStar v) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by simp only [a]; split_ifs <;> norm_num)
        (mul_nonneg (by linarith) (sq_nonneg _))
    linarith
  · simp [show ∀ z : Z, v ∉ boundaryNodes net part z from
      fun z hv ↦ hne ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hv⟩⟩]

private lemma zonalSubproblemObj_minimizer_eq {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {z : Z} {ρ : ℝ} {θBar : V → ℝ} {μ_z : ↥(boundaryNodes net part z) → ℝ}
    {S : Set ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ))}
    (hconv : Convex ℝ S) (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ)
    {xStar yStar : (↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)}
    (hx : xStar ∈ S) (hy : yStar ∈ S)
    (hminx : IsMinOn (zonalSubproblemObj net part z ρ θBar μ_z) S xStar)
    (hminy : IsMinOn (zonalSubproblemObj net part z ρ θBar μ_z) S yStar) :
    restrictToBoundary net part z xStar.2 = restrictToBoundary net part z yStar.2 := by
  have hmid : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • yStar ∈ S :=
    hconv hx hy (by norm_num) (by norm_num) (by norm_num)
  have hle₁ : _ ≤ _ := hminx hmid
  have hle₂ : _ ≤ _ := hminy hmid
  let u₁ := restrictToBoundary net part z xStar.2
  let u₂ := restrictToBoundary net part z yStar.2
  have hdom : (1 / 2 : ℝ) * zonalCost net part z xStar.1 +
      (1 / 2 : ℝ) * zonalCost net part z yStar.1 -
      zonalCost net part z ((1 / 2 : ℝ) • xStar.1 + (1 / 2 : ℝ) • yStar.1) =
      ∑ i : ↥(part.domesticNodes z), (net.c₂ i.1 / 4) * (xStar.1 i - yStar.1 i) ^ 2 := by
    simp only [zonalCost_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let pen : (↥(extendedNodes net part z) → ℝ) → ℝ := fun φ ↦
    (∑ m : ↥(boundaryNodes net part z), μ_z m * (θBar m.1 - restrictToBoundary net part z φ m)) +
    (ρ / 2) * ∑ m : ↥(boundaryNodes net part z), (θBar m.1 - restrictToBoundary net part z φ m) ^ 2
  have hbnd : (1 / 2 : ℝ) * pen xStar.2 + (1 / 2 : ℝ) * pen yStar.2 -
      pen ((1 / 2 : ℝ) • xStar.2 + (1 / 2 : ℝ) • yStar.2) =
      (ρ / 8) * ∑ m : ↥(boundaryNodes net part z), (u₁ m - u₂ m) ^ 2 := by
    simp only [pen, u₁, u₂, restrictToBoundary_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hobj : ∀ w,
      zonalSubproblemObj net part z ρ θBar μ_z w = zonalCost net part z w.1 + pen w.2 :=
    fun _ ↦ by simp only [zonalSubproblemObj_def, zonalLagrangian_def, pen]; ring
  rw [hobj, hobj] at hle₁ hle₂
  change zonalCost net part z xStar.1 + pen xStar.2 ≤
    zonalCost net part z ((1 / 2 : ℝ) • xStar.1 + (1 / 2 : ℝ) • yStar.1) +
      pen ((1 / 2 : ℝ) • xStar.2 + (1 / 2 : ℝ) • yStar.2) at hle₁
  change zonalCost net part z yStar.1 + pen yStar.2 ≤
    zonalCost net part z ((1 / 2 : ℝ) • xStar.1 + (1 / 2 : ℝ) • yStar.1) +
      pen ((1 / 2 : ℝ) • xStar.2 + (1 / 2 : ℝ) • yStar.2) at hle₂
  have hs₁ : 0 ≤ ∑ i : ↥(part.domesticNodes z), (net.c₂ i.1 / 4) * (xStar.1 i - yStar.1 i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hc₂ i]) (sq_nonneg _)
  have hs₂ : 0 ≤ ∑ m : ↥(boundaryNodes net part z), (u₁ m - u₂ m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz₂ : ∑ m : ↥(boundaryNodes net part z), (u₁ m - u₂ m) ^ 2 = 0 :=
    le_antisymm (by nlinarith) hs₂
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hz₂
  exact funext fun m ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hz₂ m (Finset.mem_univ m)))

/-- Existence and uniqueness of the optimal boundary voltage angle response `θ_M` of the zonal ADMM
sub-problem over any nonempty, compact, convex set `S` when `0 < c₂` on `R_z` and `0 < ρ`. -/
theorem existsUnique_zonalSubproblemBoundaryResponse {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {z : Z} {ρ : ℝ} (θBar : V → ℝ)
    (μ_z : ↥(boundaryNodes net part z) → ℝ)
    {S : Set ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ))}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ) :
    ∃! θ_M : ↥(boundaryNodes net part z) → ℝ,
      ∃ xStar ∈ S, IsMinOn (zonalSubproblemObj net part z ρ θBar μ_z) S xStar ∧
        restrictToBoundary net part z xStar.2 = θ_M := by
  obtain ⟨xStar, hxStar, hmin⟩ := hcomp.exists_isMinOn hne
    (continuous_zonalSubproblemObj net part z ρ θBar μ_z).continuousOn
  refine ⟨restrictToBoundary net part z xStar.2, ⟨xStar, hxStar, hmin, rfl⟩, ?_⟩
  rintro _ ⟨yStar, hyStar, hminy, rfl⟩
  exact zonalSubproblemObj_minimizer_eq hconv hc₂ hρ hyStar hxStar hminy hmin

end ADMMTheory

section BaseAssumptionTheory
variable {V E Z : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq Z]

/-- Under `BaseAssumption`, the grounded centralized feasible set is nonempty. -/
theorem BaseAssumption.centralGroundedFeasibleSet_nonempty {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {d : V → ℝ} (hbase : BaseAssumption net part ref d) :
    (net.centralGroundedFeasibleSet ref d).Nonempty :=
  let ⟨θFree, hθFree⟩ := hbase.reduced_interior_nonempty
  ⟨net.centralLift ref d θFree,
    (net.centralLift_mem_centralGroundedFeasibleSet_iff ref d θFree).mpr (interior_subset hθFree)⟩

/-- Under `BaseAssumption`, every zone's grounded feasible set is nonempty. -/
theorem BaseAssumption.zonalGroundedFeasibleSet_nonempty {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {d : V → ℝ} (hbase : BaseAssumption net part ref d)
    (z : Z) : (zonalGroundedFeasibleSet net part ref z (fun i ↦ d i.1)).Nonempty :=
  let ⟨⟨_, _⟩, hx⟩ := hbase.centralGroundedFeasibleSet_nonempty
  ⟨_, zonalGrounded_of_mem_central part hx z⟩

/-- Under `BaseAssumption`, centralized DC-OPF attains a global minimum on
`net.centralGroundedFeasibleSet ref d` and on `net.centralFeasibleSet d`. -/
theorem BaseAssumption.exists_centralOptimal {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {d : V → ℝ} (hbase : BaseAssumption net part ref d) :
    ∃ xStar ∈ net.centralGroundedFeasibleSet ref d,
      IsMinOn (fun x : (V → ℝ) × (V → ℝ) ↦ net.genCost x.1)
        (net.centralGroundedFeasibleSet ref d) xStar ∧
      IsMinOn (fun x : (V → ℝ) × (V → ℝ) ↦ net.genCost x.1) (net.centralFeasibleSet d) xStar := by
  let ψ : (∀ z : Z, (↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) →
      (V → ℝ) × (V → ℝ) :=
    fun y ↦ (assembleDispatch part (fun z ↦ (y z).1), assembleAngle net part (fun z ↦ (y z).2))
  have hψ : Continuous ψ :=
    (continuous_pi fun i ↦ (continuous_apply _).comp
      (continuous_fst.comp (continuous_apply (part.zoneOf i)))).prodMk
    (continuous_pi fun i ↦ (continuous_apply _).comp
      (continuous_snd.comp (continuous_apply (part.zoneOf i))))
  have hcomp : IsCompact (net.centralGroundedFeasibleSet ref d) :=
    ((isCompact_univ_pi hbase.zonal_compact).image hψ).of_isClosed_subset
      (isClosed_centralGroundedFeasibleSet net ref d) fun ⟨p, θ⟩ hx ↦
      ⟨fun z ↦ ((fun i ↦ p i.1), (fun m ↦ θ m.1)),
        fun z _ ↦ zonalGrounded_of_mem_central part hx z, by ext i <;> rfl⟩
  have hc : Continuous (fun x : (V → ℝ) × (V → ℝ) ↦ net.genCost x.1) :=
    net.continuous_genCost.comp continuous_fst
  obtain ⟨xStar, hxStar, hmin⟩ := hcomp.exists_isMinOn
    hbase.centralGroundedFeasibleSet_nonempty hc.continuousOn
  exact ⟨xStar, hxStar, hmin, fun _ hy ↦
    let ⟨hy_g, hcost⟩ := net.sub_ref_mem_centralGroundedFeasibleSet ref hy
    (hmin hy_g).trans_eq hcost⟩

/-- Under `BaseAssumption`, the optimal centralized dispatch `p*` is unique across minimizers. -/
theorem BaseAssumption.centralOptimal_dispatch_unique {net : DCOPFNetwork V E}
    {part : ZonalPartition V Z} {ref : V} {d : V → ℝ} (hbase : BaseAssumption net part ref d)
    {x y : (V → ℝ) × (V → ℝ)} (hx : x ∈ net.centralFeasibleSet d)
    (hy : y ∈ net.centralFeasibleSet d)
    (hminx : IsMinOn (fun z : (V → ℝ) × (V → ℝ) ↦ net.genCost z.1) (net.centralFeasibleSet d) x)
    (hminy : IsMinOn (fun z : (V → ℝ) × (V → ℝ) ↦ net.genCost z.1) (net.centralFeasibleSet d) y) :
    x.1 = y.1 := by
  by_contra hne
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ net.centralFeasibleSet d :=
    net.convex_centralFeasibleSet d hx hy (by norm_num) (by norm_num) (by norm_num)
  have hstrict : net.genCost ((1 / 2 : ℝ) • x.1 + (1 / 2 : ℝ) • y.1) <
      (1 / 2 : ℝ) * net.genCost x.1 + (1 / 2 : ℝ) * net.genCost y.1 := by
    simpa only [smul_eq_mul] using (net.strictConvexOn_genCost hbase.c₂_pos).2
      (Set.mem_univ x.1) (Set.mem_univ y.1) hne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hle : net.genCost x.1 ≤ net.genCost ((1 / 2 : ℝ) • x.1 + (1 / 2 : ℝ) • y.1) := hminx hmid
  have heq : net.genCost x.1 = net.genCost y.1 := le_antisymm (hminx hy) (hminy hx)
  linarith

end BaseAssumptionTheory

section SubproblemQueryTheory
variable {V E Z : Type*} [Fintype V] [Fintype E] [Fintype Z] [DecidableEq V] [DecidableEq E]
  [DecidableEq Z]

/-- Zonal ADMM sub-problem query `Q_z^k` mapping a domestic load dataset `d_z` to the optimal
boundary voltage angle vector on `boundaryNodes net part z` (defaulting to `0` if unattained). -/
noncomputable def zonalSubproblemQuery (net : DCOPFNetwork V E) (part : ZonalPartition V Z)
    (ref : V) (z : Z) (ρ : ℝ) (θBar : V → ℝ) (μ_z : ↥(boundaryNodes net part z) → ℝ)
    (d_z : ↥(part.domesticNodes z) → ℝ) : ↥(boundaryNodes net part z) → ℝ := by
  classical
  exact if h : ∃ xStar ∈ zonalGroundedFeasibleSet net part ref z d_z,
      IsMinOn (zonalSubproblemObj net part z ρ θBar μ_z)
        (zonalGroundedFeasibleSet net part ref z d_z) xStar
    then restrictToBoundary net part z h.choose.2 else 0

/-- Complete characterization of `zonalSubproblemQuery` under compactness, nonemptiness, `0 < c₂`,
and `0 < ρ`. -/
theorem zonalSubproblemQuery_eq_iff {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {ref : V} {z : Z} {ρ : ℝ} {θBar : V → ℝ} {μ_z : ↥(boundaryNodes net part z) → ℝ}
    {d_z : ↥(part.domesticNodes z) → ℝ}
    (hcomp : IsCompact (zonalGroundedFeasibleSet net part ref z d_z))
    (hne : (zonalGroundedFeasibleSet net part ref z d_z).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ)
    (θ_M : ↥(boundaryNodes net part z) → ℝ) :
    θ_M = zonalSubproblemQuery net part ref z ρ θBar μ_z d_z ↔
      ∃ xStar ∈ zonalGroundedFeasibleSet net part ref z d_z,
        IsMinOn (zonalSubproblemObj net part z ρ θBar μ_z)
          (zonalGroundedFeasibleSet net part ref z d_z) xStar ∧
        restrictToBoundary net part z xStar.2 = θ_M := by
  classical
  have hspec : ∃ x₀ ∈ zonalGroundedFeasibleSet net part ref z d_z,
      IsMinOn (zonalSubproblemObj net part z ρ θBar μ_z)
        (zonalGroundedFeasibleSet net part ref z d_z) x₀ ∧
      restrictToBoundary net part z x₀.2 =
        zonalSubproblemQuery net part ref z ρ θBar μ_z d_z := by
    dsimp only [zonalSubproblemQuery]
    split_ifs with hex
    · exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, rfl⟩
    · exact absurd (hcomp.exists_isMinOn hne
        (continuous_zonalSubproblemObj net part z ρ θBar μ_z).continuousOn) hex
  obtain ⟨x₀, hx₀, hmin₀, hq⟩ := hspec
  rw [← hq]
  exact ⟨fun h ↦ ⟨x₀, hx₀, hmin₀, h.symm⟩, fun ⟨xStar, hxStar, hmin, hθ⟩ ↦
    hθ ▸ zonalSubproblemObj_minimizer_eq
      (convex_zonalGroundedFeasibleSet net part ref z d_z) hc₂ hρ hxStar hx₀ hmin hmin₀⟩

/-- Existence of a feasible primal minimizer realizing `zonalSubproblemQuery`. -/
theorem exists_minimizer_zonalSubproblemQuery {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {ref : V} {z : Z} {ρ : ℝ} (θBar : V → ℝ) (μ_z : ↥(boundaryNodes net part z) → ℝ)
    {d_z : ↥(part.domesticNodes z) → ℝ}
    (hcomp : IsCompact (zonalGroundedFeasibleSet net part ref z d_z))
    (hne : (zonalGroundedFeasibleSet net part ref z d_z).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ) :
    ∃ xStar ∈ zonalGroundedFeasibleSet net part ref z d_z,
      IsMinOn (zonalSubproblemObj net part z ρ θBar μ_z)
        (zonalGroundedFeasibleSet net part ref z d_z) xStar ∧
      restrictToBoundary net part z xStar.2 =
        zonalSubproblemQuery net part ref z ρ θBar μ_z d_z :=
  (zonalSubproblemQuery_eq_iff hcomp hne hc₂ hρ _).mp rfl

private lemma continuous_of_unique_minimizer {Y X B : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace B]
    {S : Set X} {F : Y → X → ℝ} {π : X → B} {q : Y → B} (hcomp : IsCompact S)
    (hF : Continuous (Function.uncurry F)) (hπ : Continuous π)
    (hex : ∀ y, ∃ x ∈ S, IsMinOn (F y) S x ∧ π x = q y)
    (huniq : ∀ y x, x ∈ S → IsMinOn (F y) S x → π x = q y) : Continuous q := by
  refine SeqContinuous.continuous fun y y₀ hy_lim ↦ ?_
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hU_open, hq₀_mem, hnot_ev⟩ := hnot
  have hfreq : ∃ᶠ n in atTop, q (y n) ∉ U := Filter.not_eventually.mp hnot_ev
  obtain ⟨ψ, hψ_mono, hψ_out⟩ := extraction_of_frequently_atTop hfreq
  choose x hx_mem hx_min hx_eq using fun k ↦ hex (y (ψ k))
  obtain ⟨x₀, hx₀_mem, φ, hφ_mono, hx_lim⟩ := hcomp.tendsto_subseq hx_mem
  have hy_sub : Tendsto (fun k ↦ y (ψ (φ k))) atTop (𝓝 y₀) :=
    (hy_lim.comp hψ_mono.tendsto_atTop).comp hφ_mono.tendsto_atTop
  have hmin₀ : IsMinOn (F y₀) S x₀ := by
    intro w hw
    have h1 : Tendsto (fun k ↦ Function.uncurry F (y (ψ (φ k)), x (φ k)))
        atTop (𝓝 (Function.uncurry F (y₀, x₀))) :=
      (hF.tendsto (y₀, x₀)).comp (hy_sub.prodMk_nhds hx_lim)
    have h2 : Tendsto (fun k ↦ Function.uncurry F (y (ψ (φ k)), w))
        atTop (𝓝 (Function.uncurry F (y₀, w))) :=
      (hF.tendsto (y₀, w)).comp (hy_sub.prodMk_nhds tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k ↦ hx_min (φ k) hw)
  have hq₀ : π x₀ = q y₀ := huniq y₀ x₀ hx₀_mem hmin₀
  have hq_lim : Tendsto (fun k ↦ q (y (ψ (φ k)))) atTop (𝓝 (q y₀)) := by
    have h1 : Tendsto (fun k ↦ π (x (φ k))) atTop (𝓝 (π x₀)) := (hπ.tendsto x₀).comp hx_lim
    simpa only [hx_eq, hq₀] using h1
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_nhds.mp hq_lim) U hU_open hq₀_mem)
  exact hψ_out (φ K) (hK K le_rfl)

/-- Continuity of `zonalSubproblemQuery` in the coordination signals `(θBar, μ_z)` under
compactness and nonemptiness of `zonalGroundedFeasibleSet`, `0 < c₂`, and `0 < ρ`. -/
theorem continuous_zonalSubproblemQuery {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {ref : V} {z : Z} {ρ : ℝ} {d_z : ↥(part.domesticNodes z) → ℝ}
    (hcomp : IsCompact (zonalGroundedFeasibleSet net part ref z d_z))
    (hne : (zonalGroundedFeasibleSet net part ref z d_z).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ) :
    Continuous (fun y : (V → ℝ) × (↥(boundaryNodes net part z) → ℝ) ↦
      zonalSubproblemQuery net part ref z ρ y.1 y.2 d_z) := by
  let F : ((V → ℝ) × (↥(boundaryNodes net part z) → ℝ)) →
      ((↥(part.domesticNodes z) → ℝ) × (↥(extendedNodes net part z) → ℝ)) → ℝ :=
    fun y ↦ zonalSubproblemObj net part z ρ y.1 y.2
  have hF : Continuous (Function.uncurry F) := continuous_zonalSubproblemObj_joint net part z ρ
  exact continuous_of_unique_minimizer
    (S := zonalGroundedFeasibleSet net part ref z d_z) (F := F)
    (π := fun x ↦ restrictToBoundary net part z x.2)
    hcomp hF ((continuous_restrictToBoundary net part z).comp continuous_snd)
    (fun y ↦ exists_minimizer_zonalSubproblemQuery y.1 y.2 hcomp hne hc₂ hρ)
    (fun y x hx hmin ↦ (zonalSubproblemQuery_eq_iff hcomp hne hc₂ hρ _).mpr ⟨x, hx, hmin, rfl⟩)

/-- Borel measurability of `zonalSubproblemQuery` in `(θBar, μ_z)` under compactness,
nonemptiness, `0 < c₂`, and `0 < ρ`. -/
theorem measurable_zonalSubproblemQuery {net : DCOPFNetwork V E} {part : ZonalPartition V Z}
    {ref : V} {z : Z} {ρ : ℝ} {d_z : ↥(part.domesticNodes z) → ℝ}
    (hcomp : IsCompact (zonalGroundedFeasibleSet net part ref z d_z))
    (hne : (zonalGroundedFeasibleSet net part ref z d_z).Nonempty)
    (hc₂ : ∀ i : ↥(part.domesticNodes z), 0 < net.c₂ i.1) (hρ : 0 < ρ) :
    Measurable (fun y : (V → ℝ) × (↥(boundaryNodes net part z) → ℝ) ↦
      zonalSubproblemQuery net part ref z ρ y.1 y.2 d_z) :=
  (continuous_zonalSubproblemQuery hcomp hne hc₂ hρ).measurable

end SubproblemQueryTheory

/-! ### 4. Concrete Multi-Zone Instances and Exact 2-Bus Characterization -/

section ConcreteNetworks

/-- Parameterized 2-bus, 1-line (`0 → 1`) DC-OPF network. -/
def twoBusNetwork (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ) : DCOPFNetwork (Fin 2) (Fin 1) :=
  { s := fun _ ↦ 0, r := fun _ ↦ 1, β := fun _ ↦ β₀, fMax := fun _ ↦ f₀,
    pMin := pMin, pMax := pMax, c₂ := c₂, c₁ := c₁ }

@[simp, grind =] theorem twoBusNetwork_s (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ) (ℓ : Fin 1) :
    (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁).s ℓ = 0 := rfl

@[simp, grind =] theorem twoBusNetwork_r (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ) (ℓ : Fin 1) :
    (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁).r ℓ = 1 := rfl

@[simp, grind =] theorem twoBusNetwork_β (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ) (ℓ : Fin 1) :
    (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁).β ℓ = β₀ := rfl

@[simp, grind =] theorem twoBusNetwork_fMax (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ)
    (ℓ : Fin 1) : (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁).fMax ℓ = f₀ := rfl

@[simp, grind =] theorem twoBusNetwork_pMin (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ)
    (i : Fin 2) : (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁).pMin i = pMin i := rfl

@[simp, grind =] theorem twoBusNetwork_pMax (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ)
    (i : Fin 2) : (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁).pMax i = pMax i := rfl

@[simp, grind =] theorem twoBusNetwork_c₂ (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ)
    (i : Fin 2) : (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁).c₂ i = c₂ i := rfl

@[simp, grind =] theorem twoBusNetwork_c₁ (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ)
    (i : Fin 2) : (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁).c₁ i = c₁ i := rfl

/-- Two-zone partition of the 2-bus network (`zoneOf := id`). -/
def twoBusPartition : ZonalPartition (Fin 2) (Fin 2) := ⟨id⟩

theorem twoBusPartition_def : twoBusPartition = ⟨id⟩ := rfl

@[simp, grind =] theorem twoBusPartition_zoneOf (i : Fin 2) :
    twoBusPartition.zoneOf i = i := rfl

@[simp, grind =] theorem extendedNodes_twoBusNetwork (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ)
    (z : Fin 2) :
    extendedNodes (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁) twoBusPartition z = Finset.univ := by
  ext i
  fin_cases i <;> fin_cases z <;> simp [mem_extendedNodes_iff]

@[simp, grind =] theorem boundaryNodes_twoBusNetwork (β₀ f₀ : ℝ) (pMin pMax c₂ c₁ : Fin 2 → ℝ)
    (z : Fin 2) :
    boundaryNodes (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁) twoBusPartition z = Finset.univ := by
  ext i
  fin_cases z <;> simp [mem_boundaryNodes_iff, extendedNodes_twoBusNetwork]

/-- Compactness of `zonalGroundedFeasibleSet` on `twoBusNetwork` whenever `0 < β₀` and `0 ≤ f₀`. -/
theorem isCompact_zonalGroundedFeasibleSet_twoBusNetwork {β₀ f₀ : ℝ} {pMin pMax c₂ c₁ : Fin 2 → ℝ}
    (hβ₀ : 0 < β₀) (hf₀ : 0 ≤ f₀) (z : Fin 2) (d_z : ↥(twoBusPartition.domesticNodes z) → ℝ) :
    IsCompact (zonalGroundedFeasibleSet (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁)
      twoBusPartition 0 z d_z) := by
  set net := twoBusNetwork β₀ f₀ pMin pMax c₂ c₁
  refine isCompact_zonalGrounded_of_angle_bdd (f₀ / β₀)
    fun ⟨p_z, θ_z⟩ ⟨⟨_, hf_z, _⟩, href⟩ ⟨v, _⟩ ↦ ?_
  have h0 : (0 : Fin 2) ∈ extendedNodes net twoBusPartition z := by simp [net]
  have h1 : (1 : Fin 2) ∈ extendedNodes net twoBusPartition z := by simp [net]
  have hθ0 : θ_z ⟨0, h0⟩ = 0 := href h0
  have hflow := hf_z 0 (by fin_cases z <;> simp [net, twoBusNetwork, twoBusPartition])
  change -f₀ ≤ β₀ * (θ_z ⟨0, h0⟩ - θ_z ⟨1, h1⟩) ∧ β₀ * (θ_z ⟨0, h0⟩ - θ_z ⟨1, h1⟩) ≤ f₀ at hflow
  rw [hθ0, zero_sub, mul_neg] at hflow
  fin_cases v
  · change -(f₀ / β₀) ≤ θ_z ⟨0, h0⟩ ∧ θ_z ⟨0, h0⟩ ≤ f₀ / β₀
    rw [hθ0]; exact ⟨neg_nonpos.mpr (div_nonneg hf₀ hβ₀.le), div_nonneg hf₀ hβ₀.le⟩
  · change -(f₀ / β₀) ≤ θ_z ⟨1, h1⟩ ∧ θ_z ⟨1, h1⟩ ≤ f₀ / β₀
    exact ⟨by rw [← neg_div, div_le_iff₀ hβ₀]; linarith [hflow.2],
      by rw [le_div_iff₀ hβ₀]; linarith [hflow.1]⟩

/-- General `BaseAssumption` theorem for `twoBusNetwork` whenever `0 < β₀`, `0 < f₀`, `0 < c₂`,
`0 ≤ c₁`, `0 ≤ pMin`, and `pMin i < d i < pMax i`. -/
theorem baseAssumption_twoBusNetwork {β₀ f₀ : ℝ} {pMin pMax c₂ c₁ d : Fin 2 → ℝ}
    (hβ₀ : 0 < β₀) (hf₀ : 0 < f₀) (hc₂ : ∀ i, 0 < c₂ i) (hc₁ : ∀ i, 0 ≤ c₁ i)
    (hpMin : ∀ i, 0 ≤ pMin i) (hd : ∀ i, pMin i < d i ∧ d i < pMax i) :
    BaseAssumption (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁) twoBusPartition 0 d :=
  { c₂_pos := hc₂, c₁_nonneg := hc₁, pMin_nonneg := hpMin,
    zonal_compact := fun z ↦ isCompact_zonalGroundedFeasibleSet_twoBusNetwork hβ₀ hf₀.le z _,
    zonal_convex := fun z ↦ convex_zonalGroundedFeasibleSet _ twoBusPartition 0 z _,
    reduced_interior_nonempty := slater_imp_interior_nonempty 0 (p := d) (θ := 0)
      ⟨fun i ↦ ⟨(hd i).1.le, (hd i).2.le⟩,
        fun ℓ ↦ by fin_cases ℓ; simp [twoBusNetwork]; linarith,
        fun _ ↦ by simp [mulVec_zero]⟩ hd (fun ℓ ↦ by fin_cases ℓ; simp [twoBusNetwork, hf₀]) }

/-- Exact closed-form formula for Zone 1's grounded sub-problem query `zonalSubproblemQuery` on
`twoBusNetwork` with reference bus `0`: bus `0` has angle `0`, and bus `1` equals the projection
of the unconstrained quadratic minimizer onto the feasible angle interval `[lo, hi]`. -/
theorem twoBus_zonalSubproblemQuery_eq {β₀ f₀ ρ : ℝ} {pMin pMax c₂ c₁ θBar : Fin 2 → ℝ}
    (hβ₀ : 0 < β₀) (hf₀ : 0 ≤ f₀) (hc₂ : 0 < c₂ 1) (hρ : 0 < ρ)
    (μ₁ : ↥(boundaryNodes (twoBusNetwork β₀ f₀ pMin pMax c₂ c₁) twoBusPartition 1) → ℝ)
    (d₁ : ↥(twoBusPartition.domesticNodes 1) → ℝ)
    (hfeas : max (-f₀ / β₀) ((pMin 1 - d₁ ⟨1, by simp [twoBusPartition]⟩) / β₀) ≤
      min (f₀ / β₀) ((pMax 1 - d₁ ⟨1, by simp [twoBusPartition]⟩) / β₀)) :
    let net := twoBusNetwork β₀ f₀ pMin pMax c₂ c₁
    let h0 : (0 : Fin 2) ∈ boundaryNodes net twoBusPartition 1 := by simp [net]
    let h1 : (1 : Fin 2) ∈ boundaryNodes net twoBusPartition 1 := by simp [net]
    let dVal := d₁ ⟨1, by simp [twoBusPartition]⟩
    let lo := max (-f₀ / β₀) ((pMin 1 - dVal) / β₀)
    let hi := min (f₀ / β₀) ((pMax 1 - dVal) / β₀)
    let tUnc := (μ₁ ⟨1, h1⟩ + ρ * θBar 1 - c₁ 1 * β₀ - 2 * c₂ 1 * β₀ * dVal) /
      (2 * c₂ 1 * β₀ ^ 2 + ρ)
    zonalSubproblemQuery net twoBusPartition 0 1 ρ θBar μ₁ d₁ ⟨0, h0⟩ = 0 ∧
    zonalSubproblemQuery net twoBusPartition 0 1 ρ θBar μ₁ d₁ ⟨1, h1⟩ =
      max lo (min tUnc hi) := by
  intro net h0 h1 dVal lo hi tUnc
  have hdom1 : (1 : Fin 2) ∈ twoBusPartition.domesticNodes 1 := by simp [twoBusPartition]
  have hext0 : (0 : Fin 2) ∈ extendedNodes net twoBusPartition 1 := by simp [net]
  have hext1 : (1 : Fin 2) ∈ extendedNodes net twoBusPartition 1 := by simp [net]
  set tStar : ℝ := max lo (min tUnc hi)
  have htStar_lo : lo ≤ tStar := le_max_left _ _
  have htStar_hi : tStar ≤ hi := max_le hfeas (min_le_right _ _)
  have hB10 : net.busMatrix 1 0 = -β₀ := by
    rw [net.busMatrix_apply, Fintype.sum_unique]; simp [net, twoBusNetwork]
  have hB11 : net.busMatrix 1 1 = β₀ := by
    rw [net.busMatrix_apply, Fintype.sum_unique]; simp [net, twoBusNetwork]
  have hsum_bal : ∀ φ : ↥(extendedNodes net twoBusPartition 1) → ℝ,
      ∑ m : ↥(extendedNodes net twoBusPartition 1), net.busMatrix 1 m.1 * φ m =
        -β₀ * φ ⟨0, hext0⟩ + β₀ * φ ⟨1, hext1⟩ := fun φ ↦ by
    have hcoe : (∑ m : ↥(extendedNodes net twoBusPartition 1), net.busMatrix 1 m.1 * φ m) =
        net.busMatrix 1 0 * φ ⟨0, hext0⟩ + net.busMatrix 1 1 * φ ⟨1, hext1⟩ := by
      have heq : (Finset.univ : Finset ↥(extendedNodes net twoBusPartition 1)) =
          {⟨0, hext0⟩, ⟨1, hext1⟩} := by
        ext ⟨v, hv⟩; fin_cases v <;> simp
      rw [heq, Finset.sum_pair (by simp)]
    rw [hcoe, hB10, hB11]
  let xStar : (↥(twoBusPartition.domesticNodes 1) → ℝ) ×
      (↥(extendedNodes net twoBusPartition 1) → ℝ) :=
    (fun _ ↦ dVal + β₀ * tStar, fun m ↦ if m.1 = 0 then 0 else tStar)
  have hxStar_mem : xStar ∈ zonalGroundedFeasibleSet net twoBusPartition 0 1 d₁ := by
    refine ⟨⟨fun i ↦ ?_, fun ℓ _ ↦ ?_, fun i ↦ ?_⟩, fun _ ↦ by simp [xStar]⟩
    · rcases i with ⟨v, hv⟩
      have hv1 : v = 1 := by simpa [twoBusPartition] using hv
      subst hv1
      have hlo' : (pMin 1 - dVal) / β₀ ≤ tStar := (le_max_right _ _).trans htStar_lo
      have hhi' : tStar ≤ (pMax 1 - dVal) / β₀ := htStar_hi.trans (min_le_right _ _)
      change pMin 1 ≤ dVal + β₀ * tStar ∧ dVal + β₀ * tStar ≤ pMax 1
      rw [div_le_iff₀ hβ₀] at hlo'
      rw [le_div_iff₀ hβ₀] at hhi'
      exact ⟨by linarith, by linarith⟩
    · fin_cases ℓ
      have hlo' : -f₀ / β₀ ≤ tStar := (le_max_left _ _).trans htStar_lo
      have hhi' : tStar ≤ f₀ / β₀ := htStar_hi.trans (min_le_left _ _)
      change -f₀ ≤ β₀ * (0 - tStar) ∧ β₀ * (0 - tStar) ≤ f₀
      rw [div_le_iff₀ hβ₀] at hlo'
      rw [le_div_iff₀ hβ₀] at hhi'
      exact ⟨by linarith, by linarith⟩
    · rcases i with ⟨v, hv⟩
      have hv1 : v = 1 := by simpa [twoBusPartition] using hv
      subst hv1
      rw [hsum_bal]; simp [xStar, dVal]
  have hobj_eval : ∀ x ∈ zonalGroundedFeasibleSet net twoBusPartition 0 1 d₁,
      zonalSubproblemObj net twoBusPartition 1 ρ θBar μ₁ x =
        c₂ 1 * (dVal + β₀ * x.2 ⟨1, hext1⟩) ^ 2 + c₁ 1 * (dVal + β₀ * x.2 ⟨1, hext1⟩) +
        (μ₁ ⟨0, h0⟩ * θBar 0 + (ρ / 2) * (θBar 0) ^ 2) +
        μ₁ ⟨1, h1⟩ * (θBar 1 - x.2 ⟨1, hext1⟩) +
        (ρ / 2) * (θBar 1 - x.2 ⟨1, hext1⟩) ^ 2 := fun x hx ↦ by
    have hθ0 : x.2 ⟨0, hext0⟩ = 0 := hx.2 hext0
    have hbal := hx.1.2.2 ⟨1, hdom1⟩
    rw [hsum_bal, hθ0, mul_zero, zero_add] at hbal
    have hp1 : x.1 ⟨1, hdom1⟩ = dVal + β₀ * x.2 ⟨1, hext1⟩ := by linarith
    have hdom_u : (Finset.univ : Finset ↥(twoBusPartition.domesticNodes 1)) = {⟨1, hdom1⟩} := by
      ext ⟨v, hv⟩
      have hv1 : v = 1 := by simpa [twoBusPartition] using hv
      subst hv1; simp
    have hbnd_u : (Finset.univ : Finset ↥(boundaryNodes net twoBusPartition 1)) =
        {⟨0, h0⟩, ⟨1, h1⟩} := by
      ext ⟨v, hv⟩; fin_cases v <;> simp
    rw [zonalSubproblemObj_def, zonalLagrangian_def, zonalCost_def, hdom_u, hbnd_u,
      Finset.sum_singleton, Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
    simp only [restrictToBoundary_apply, hp1]
    rw [hx.2 (boundaryNodes_subset_extendedNodes net twoBusPartition 1 h0)]
    change c₂ 1 * (dVal + β₀ * x.2 ⟨1, hext1⟩) ^ 2 + c₁ 1 * (dVal + β₀ * x.2 ⟨1, hext1⟩) +
      (μ₁ ⟨0, h0⟩ * (θBar 0 - 0) + μ₁ ⟨1, h1⟩ * (θBar 1 - x.2 ⟨1, hext1⟩)) +
      ρ / 2 * ((θBar 0 - 0) ^ 2 + (θBar 1 - x.2 ⟨1, hext1⟩) ^ 2) = _
    ring
  have hxStar_min : IsMinOn (zonalSubproblemObj net twoBusPartition 1 ρ θBar μ₁)
      (zonalGroundedFeasibleSet net twoBusPartition 0 1 d₁) xStar := by
    intro x hx
    change zonalSubproblemObj net twoBusPartition 1 ρ θBar μ₁ xStar ≤
      zonalSubproblemObj net twoBusPartition 1 ρ θBar μ₁ x
    rw [hobj_eval xStar hxStar_mem, hobj_eval x hx]
    set t := x.2 ⟨1, hext1⟩
    have ht_lo : lo ≤ t := by
      have hθ0 : x.2 ⟨0, hext0⟩ = 0 := hx.2 hext0
      have hbal := hx.1.2.2 ⟨1, hdom1⟩
      rw [hsum_bal, hθ0, mul_zero, zero_add] at hbal
      have hbal' : t * β₀ = x.1 ⟨1, hdom1⟩ - dVal := by simpa [t, dVal, mul_comm] using hbal
      have hgen : pMin 1 ≤ x.1 ⟨1, hdom1⟩ ∧ x.1 ⟨1, hdom1⟩ ≤ pMax 1 := hx.1.1 ⟨1, hdom1⟩
      have hflow := hx.1.2.1 0 (by simp [net, twoBusNetwork, twoBusPartition])
      change -f₀ ≤ β₀ * (x.2 ⟨0, hext0⟩ - t) ∧ β₀ * (x.2 ⟨0, hext0⟩ - t) ≤ f₀ at hflow
      rw [hθ0] at hflow
      refine max_le ?_ ?_
      · rw [div_le_iff₀ hβ₀]; linarith [hflow.2]
      · rw [div_le_iff₀ hβ₀]; linarith [hgen.1, hbal']
    have ht_hi : t ≤ hi := by
      have hθ0 : x.2 ⟨0, hext0⟩ = 0 := hx.2 hext0
      have hbal := hx.1.2.2 ⟨1, hdom1⟩
      rw [hsum_bal, hθ0, mul_zero, zero_add] at hbal
      have hbal' : t * β₀ = x.1 ⟨1, hdom1⟩ - dVal := by simpa [t, dVal, mul_comm] using hbal
      have hgen : pMin 1 ≤ x.1 ⟨1, hdom1⟩ ∧ x.1 ⟨1, hdom1⟩ ≤ pMax 1 := hx.1.1 ⟨1, hdom1⟩
      have hflow := hx.1.2.1 0 (by simp [net, twoBusNetwork, twoBusPartition])
      change -f₀ ≤ β₀ * (x.2 ⟨0, hext0⟩ - t) ∧ β₀ * (x.2 ⟨0, hext0⟩ - t) ≤ f₀ at hflow
      rw [hθ0] at hflow
      refine le_min ?_ ?_
      · rw [le_div_iff₀ hβ₀]; linarith [hflow.1]
      · rw [le_div_iff₀ hβ₀]; linarith [hgen.2, hbal']
    have hA : 0 < 2 * c₂ 1 * β₀ ^ 2 + ρ := by positivity
    have hA_tUnc : (2 * c₂ 1 * β₀ ^ 2 + ρ) * tUnc =
        μ₁ ⟨1, h1⟩ + ρ * θBar 1 - c₁ 1 * β₀ - 2 * c₂ 1 * β₀ * dVal :=
      mul_div_cancel₀ _ hA.ne'
    have hprod : 0 ≤ (tStar - tUnc) * (t - tStar) := by
      by_cases h1c : tUnc < lo
      · have hts : tStar = lo := max_eq_left ((min_le_left _ _).trans h1c.le)
        rw [hts]; exact mul_nonneg (by linarith) (by linarith)
      · push Not at h1c
        by_cases h2c : hi < tUnc
        · have hts : tStar = hi := by
            rw [show tStar = max lo (min tUnc hi) from rfl, min_eq_right h2c.le,
              max_eq_right hfeas]
          rw [hts]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · push Not at h2c
          have hts : tStar = tUnc := by
            rw [show tStar = max lo (min tUnc hi) from rfl, min_eq_left h2c, max_eq_right h1c]
          rw [hts, sub_self, zero_mul]
    have hxStar_t : xStar.2 ⟨1, hext1⟩ = tStar := by simp [xStar]
    rw [hxStar_t]
    have hdiff : (c₂ 1 * (dVal + β₀ * t) ^ 2 + c₁ 1 * (dVal + β₀ * t) +
        (μ₁ ⟨0, h0⟩ * θBar 0 + ρ / 2 * θBar 0 ^ 2) + μ₁ ⟨1, h1⟩ * (θBar 1 - t) +
        ρ / 2 * (θBar 1 - t) ^ 2) -
        (c₂ 1 * (dVal + β₀ * tStar) ^ 2 + c₁ 1 * (dVal + β₀ * tStar) +
        (μ₁ ⟨0, h0⟩ * θBar 0 + ρ / 2 * θBar 0 ^ 2) + μ₁ ⟨1, h1⟩ * (θBar 1 - tStar) +
        ρ / 2 * (θBar 1 - tStar) ^ 2) =
        (2 * c₂ 1 * β₀ ^ 2 + ρ) / 2 * (t - tStar) ^ 2 +
        (2 * c₂ 1 * β₀ ^ 2 + ρ) * ((tStar - tUnc) * (t - tStar)) := by
      have hlin : (2 * c₂ 1 * β₀ ^ 2 + ρ) * (tStar - tUnc) =
          (2 * c₂ 1 * β₀ ^ 2 + ρ) * tStar -
            (μ₁ ⟨1, h1⟩ + ρ * θBar 1 - c₁ 1 * β₀ - 2 * c₂ 1 * β₀ * dVal) := by
        rw [mul_sub, hA_tUnc]
      calc _ = (2 * c₂ 1 * β₀ ^ 2 + ρ) / 2 * (t - tStar) ^ 2 +
              ((2 * c₂ 1 * β₀ ^ 2 + ρ) * tStar -
                (μ₁ ⟨1, h1⟩ + ρ * θBar 1 - c₁ 1 * β₀ - 2 * c₂ 1 * β₀ * dVal)) * (t - tStar) := by
            ring
        _ = (2 * c₂ 1 * β₀ ^ 2 + ρ) / 2 * (t - tStar) ^ 2 +
              (2 * c₂ 1 * β₀ ^ 2 + ρ) * ((tStar - tUnc) * (t - tStar)) := by
            rw [← hlin]; ring
    have hsq : 0 ≤ (2 * c₂ 1 * β₀ ^ 2 + ρ) / 2 * (t - tStar) ^ 2 := by positivity
    have hterm2 : 0 ≤ (2 * c₂ 1 * β₀ ^ 2 + ρ) * ((tStar - tUnc) * (t - tStar)) :=
      mul_nonneg hA.le hprod
    linarith
  have hq : restrictToBoundary net twoBusPartition 1 xStar.2 =
      zonalSubproblemQuery net twoBusPartition 0 1 ρ θBar μ₁ d₁ :=
    (zonalSubproblemQuery_eq_iff
      (isCompact_zonalGroundedFeasibleSet_twoBusNetwork hβ₀ hf₀ 1 d₁) ⟨xStar, hxStar_mem⟩
      (fun i ↦ by
        rcases i with ⟨v, hv⟩
        have hv1 : v = 1 := by simpa [twoBusPartition] using hv
        subst hv1; exact hc₂) hρ _).mpr ⟨xStar, hxStar_mem, hxStar_min, rfl⟩
  exact ⟨by rw [← hq]; simp [restrictToBoundary_apply, xStar],
    by rw [← hq]; simp [restrictToBoundary_apply, xStar, tStar]⟩

/-- Concrete 2-bus DC-OPF network (`β₀ = 10`, `f₀ = 100`, `p ∈ [0, 10]`, `c₂ = c₁ = 1`). -/
def twoBusConcreteNetwork : DCOPFNetwork (Fin 2) (Fin 1) :=
  twoBusNetwork 10 100 ![0, 0] ![10, 10] ![1, 1] ![1, 1]

theorem twoBusConcreteNetwork_def :
    twoBusConcreteNetwork = twoBusNetwork 10 100 ![0, 0] ![10, 10] ![1, 1] ![1, 1] := rfl

@[simp, grind =] theorem extendedNodes_twoBusConcreteNetwork (z : Fin 2) :
    extendedNodes twoBusConcreteNetwork twoBusPartition z = Finset.univ :=
  extendedNodes_twoBusNetwork 10 100 ![0, 0] ![10, 10] ![1, 1] ![1, 1] z

@[simp, grind =] theorem boundaryNodes_twoBusConcreteNetwork (z : Fin 2) :
    boundaryNodes twoBusConcreteNetwork twoBusPartition z = Finset.univ :=
  boundaryNodes_twoBusNetwork 10 100 ![0, 0] ![10, 10] ![1, 1] ![1, 1] z

@[simp, grind =] theorem twoBusConcreteNetwork_s (ℓ : Fin 1) :
    twoBusConcreteNetwork.s ℓ = 0 := rfl

@[simp, grind =] theorem twoBusConcreteNetwork_r (ℓ : Fin 1) :
    twoBusConcreteNetwork.r ℓ = 1 := rfl

@[simp, grind =] theorem twoBusConcreteNetwork_β (ℓ : Fin 1) :
    twoBusConcreteNetwork.β ℓ = 10 := rfl

@[simp, grind =] theorem twoBusConcreteNetwork_fMax (ℓ : Fin 1) :
    twoBusConcreteNetwork.fMax ℓ = 100 := rfl

@[simp, grind =] theorem twoBusConcreteNetwork_pMin (i : Fin 2) :
    twoBusConcreteNetwork.pMin i = (![0, 0] : Fin 2 → ℝ) i := rfl

@[simp, grind =] theorem twoBusConcreteNetwork_pMax (i : Fin 2) :
    twoBusConcreteNetwork.pMax i = (![10, 10] : Fin 2 → ℝ) i := rfl

@[simp, grind =] theorem twoBusConcreteNetwork_c₂ (i : Fin 2) :
    twoBusConcreteNetwork.c₂ i = (![1, 1] : Fin 2 → ℝ) i := rfl

@[simp, grind =] theorem twoBusConcreteNetwork_c₁ (i : Fin 2) :
    twoBusConcreteNetwork.c₁ i = (![1, 1] : Fin 2 → ℝ) i := rfl

/-- Instantiation of `BaseAssumption` on `twoBusConcreteNetwork` with load vector `d = ![5, 1]`. -/
theorem baseAssumption_twoBusConcreteNetwork :
    BaseAssumption twoBusConcreteNetwork twoBusPartition 0 ![5, 1] :=
  baseAssumption_twoBusNetwork (by norm_num) (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

/-- Concrete 3-bus, 2-line path network `0 - 1 - 2` with tie-line `(0, 1)` and internal `(1, 2)`. -/
def threeBusNetwork : DCOPFNetwork (Fin 3) (Fin 2) :=
  { s := fun ℓ ↦ if ℓ = 0 then 0 else 1, r := fun ℓ ↦ if ℓ = 0 then 1 else 2,
    β := fun _ ↦ 10, fMax := fun _ ↦ 100, pMin := fun _ ↦ 0, pMax := fun _ ↦ 10,
    c₂ := fun _ ↦ 1, c₁ := fun _ ↦ 1 }

@[simp, grind =] theorem threeBusNetwork_s (ℓ : Fin 2) :
    threeBusNetwork.s ℓ = if ℓ = 0 then 0 else 1 := rfl

@[simp, grind =] theorem threeBusNetwork_r (ℓ : Fin 2) :
    threeBusNetwork.r ℓ = if ℓ = 0 then 1 else 2 := rfl

@[simp, grind =] theorem threeBusNetwork_β (ℓ : Fin 2) : threeBusNetwork.β ℓ = 10 := rfl

@[simp, grind =] theorem threeBusNetwork_fMax (ℓ : Fin 2) : threeBusNetwork.fMax ℓ = 100 := rfl

@[simp, grind =] theorem threeBusNetwork_pMin (i : Fin 3) : threeBusNetwork.pMin i = 0 := rfl

@[simp, grind =] theorem threeBusNetwork_pMax (i : Fin 3) : threeBusNetwork.pMax i = 10 := rfl

@[simp, grind =] theorem threeBusNetwork_c₂ (i : Fin 3) : threeBusNetwork.c₂ i = 1 := rfl

@[simp, grind =] theorem threeBusNetwork_c₁ (i : Fin 3) : threeBusNetwork.c₁ i = 1 := rfl

/-- Two-zone partition of the 3-bus network with Zone `0 = {0}` and Zone `1 = {1, 2}`. -/
def threeBusPartition : ZonalPartition (Fin 3) (Fin 2) := ⟨fun i ↦ if i = 0 then 0 else 1⟩

theorem threeBusPartition_def :
    threeBusPartition = ⟨fun i ↦ if i = 0 then 0 else 1⟩ := rfl

@[simp, grind =] theorem threeBusPartition_zoneOf (i : Fin 3) :
    threeBusPartition.zoneOf i = if i = 0 then 0 else 1 := rfl

/-- On `threeBusNetwork`, bus `2 ∈ R_1 \ M_1` is strictly interior while `1 ∈ R_1 ∩ M_1`. -/
theorem threeBusNetwork_interior_boundary_witness :
    (2 : Fin 3) ∈ threeBusPartition.domesticNodes 1 ∧
      (2 : Fin 3) ∉ boundaryNodes threeBusNetwork threeBusPartition 1 ∧
      (1 : Fin 3) ∈ threeBusPartition.domesticNodes 1 ∧
      (1 : Fin 3) ∈ boundaryNodes threeBusNetwork threeBusPartition 1 := by
  simp [mem_boundaryNodes_iff, mem_extendedNodes_iff]

/-- Compactness of `zonalGroundedFeasibleSet` for both zones of `threeBusNetwork`. -/
theorem isCompact_zonalGroundedFeasibleSet_threeBusNetwork (z : Fin 2)
    (d_z : ↥(threeBusPartition.domesticNodes z) → ℝ) :
    IsCompact (zonalGroundedFeasibleSet threeBusNetwork threeBusPartition 0 z d_z) := by
  refine isCompact_zonalGrounded_of_angle_bdd 20 fun ⟨_, θ_z⟩ ⟨⟨_, hf_z, _⟩, href⟩ ⟨v, hv⟩ ↦ ?_
  have h0 : (0 : Fin 3) ∈ extendedNodes threeBusNetwork threeBusPartition z := by
    fin_cases z <;> simp [mem_extendedNodes_iff]
  have h1 : (1 : Fin 3) ∈ extendedNodes threeBusNetwork threeBusPartition z := by
    fin_cases z <;> simp [mem_extendedNodes_iff]
  have hθ0 : θ_z ⟨0, h0⟩ = 0 := href h0
  have hf0 := hf_z 0
    (by fin_cases z <;> simp [mem_zoneLines_iff])
  change (-100 : ℝ) ≤ 10 * (θ_z ⟨0, h0⟩ - θ_z ⟨1, h1⟩) ∧
    10 * (θ_z ⟨0, h0⟩ - θ_z ⟨1, h1⟩) ≤ 100 at hf0
  rw [hθ0] at hf0
  fin_cases v
  · change (-20 : ℝ) ≤ θ_z ⟨0, h0⟩ ∧ θ_z ⟨0, h0⟩ ≤ 20; rw [hθ0]; norm_num
  · change (-20 : ℝ) ≤ θ_z ⟨1, h1⟩ ∧ θ_z ⟨1, h1⟩ ≤ 20
    exact ⟨by linarith [hf0.2], by linarith [hf0.1]⟩
  · fin_cases z
    · simp [mem_extendedNodes_iff] at hv
    · have hf1 := hf_z 1 (by simp [mem_zoneLines_iff])
      change (-100 : ℝ) ≤ 10 * (θ_z ⟨1, h1⟩ - θ_z ⟨2, hv⟩) ∧
        10 * (θ_z ⟨1, h1⟩ - θ_z ⟨2, hv⟩) ≤ 100 at hf1
      change (-20 : ℝ) ≤ θ_z ⟨2, hv⟩ ∧ θ_z ⟨2, hv⟩ ≤ 20; exact ⟨by linarith, by linarith⟩

/-- Instantiation of `BaseAssumption` on `threeBusNetwork` with load vector `d = ![4, 2, 1]`. -/
theorem baseAssumption_threeBusNetwork :
    BaseAssumption threeBusNetwork threeBusPartition 0 ![4, 2, 1] := by
  have hd : ∀ i : Fin 3, threeBusNetwork.pMin i < (![4, 2, 1] : Fin 3 → ℝ) i ∧
      (![4, 2, 1] : Fin 3 → ℝ) i < threeBusNetwork.pMax i := fun i ↦ by
    fin_cases i <;> simp <;> norm_num
  exact
    { c₂_pos := fun _ ↦ by simp,
      c₁_nonneg := fun _ ↦ by simp,
      pMin_nonneg := fun _ ↦ by simp,
      zonal_compact := fun z ↦ isCompact_zonalGroundedFeasibleSet_threeBusNetwork z _,
      zonal_convex := fun z ↦
        convex_zonalGroundedFeasibleSet threeBusNetwork threeBusPartition 0 z _,
      reduced_interior_nonempty := slater_imp_interior_nonempty 0 (p := ![4, 2, 1]) (θ := 0)
        ⟨fun i ↦ ⟨(hd i).1.le, (hd i).2.le⟩, fun _ ↦ by simp,
          fun _ ↦ by simp [mulVec_zero]⟩ hd (fun _ ↦ by simp) }

end ConcreteNetworks

end Papers.arxiv_1910_10136
