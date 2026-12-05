module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.CostScalingBasic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Scale Initialization, Refine Iteration Bound, Alive/Dead Nodes & Lemma 3.7 (Section 3.2–3.3)

Formalizes the structural analysis of `Scale-Init` and `Refine` from Section 3.2–3.3 of
Agarwal, Chang, and Xiao (*Efficient Algorithms for Geometric Partial Matching*,
`arXiv:1903.09358`):

## Main definitions
* `scaleInitPot`, `scaleInitFlow`: `Scale-Init` potential shift and backward-arc desaturation
  (`main.tex:860-883`).
* `IsExcess`, `IsDeficit`, `IsAdmissibleResArc`, `AdmissibleReach`, `HasAdmissibleAugPath`,
  `RefineStepSpec`: admissible augmenting paths and one-iteration `Refine` contract.
* `IsDead`, `IsAlive`, `aliveA`, `aliveB`, `deadA`, `deadB`, `AlivePath`, `recoverDeadPot`:
  alive/dead partition, length-1/2/3 alive paths, and dead potential recovery (`main.tex:980-1104`).

## Main results
* `scaleInit_thetaOptimal`, `scaleInit_excess_le`, `scaleInit_pot_bounds`: correctness of
  `Scale-Init`.
* `refine_cut_excess_bound`, `lemma_refine_iters`: **Lemma 3.6** (`lemma:refine_iters`,
  `main.tex:913-946`), proving `Refine` terminates within `46 * Nat.sqrt k + 51` (`O(√k)`)
  iterations via the two-phase potential and cut-averaging argument.
* `recoverDeadPot_preserves_thetaOptimal`, `recoverDeadPot_weakly_admissible`: dead potential
  recovery preserves `θ`-optimality and turns weakly admissible alive paths into arc-wise
  admissible paths (`main.tex:1097-1103`).
* `lemma_cost_scale_count`: **Lemma 3.7** (`lemma:cost_scale_count`, `main.tex:1108-1112`),
  bounding explored nodes, blocking-flow support size, and incident/changed nodes by `O(k)`.
-/

namespace Papers.arxiv_1903_09358

public section

variable {r n : ℕ}

/-! ### Scale Initialization (`main.tex:860-883`) -/

/-- `Scale-Init` potential update: shift `A` by `θ`, `B` by `2θ`, and `t` by `3θ`, keeping `s`
fixed (`main.tex:864-866`). -/
@[expose] def scaleInitPot (θ : ℝ) (π : NetVertex r n → ℝ) : NetVertex r n → ℝ
  | .source => π .source
  | .left a => π (.left a) + θ
  | .right b => π (.right b) + 2 * θ
  | .sink => π .sink + 3 * θ

/-- `Scale-Init` pseudoflow update: desaturate every saturated arc whose backward residual arc has
reduced cost `< -θ` under `scaleInitPot θ π` (`main.tex:872-876`). -/
noncomputable def scaleInitFlow (c : Fin r × Fin n → ℝ) (θ : ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : IntPseudoflow r n := by
  classical
  let π' := scaleInitPot θ π
  exact fun e => if f e = true ∧ -e.reducedCost c π' < -θ then false else f e

theorem reducedCost_scaleInitPot (c : Fin r × Fin n → ℝ) (θ : ℝ) (π : NetVertex r n → ℝ)
    (e : NetArc r n) :
    e.reducedCost c (scaleInitPot θ π) = e.reducedCost c π + θ := by
  cases e <;> simp [NetArc.reducedCost_eq, scaleInitPot] <;> ring

theorem scaleInit_pot_bounds {θ : ℝ} (hθ : 0 ≤ θ) (π : NetVertex r n → ℝ) (v : NetVertex r n) :
    π v ≤ scaleInitPot θ π v ∧ scaleInitPot θ π v ≤ π v + 3 * θ := by
  cases v <;> simp only [scaleInitPot] <;> exact ⟨by linarith, by linarith⟩

theorem scaleInit_thetaOptimal {c : Fin r × Fin n → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    (hopt : IsThetaOptimal c (2 * θ) f π) :
    IsThetaOptimal c θ (scaleInitFlow c θ f π) (scaleInitPot θ π) := by
  classical
  intro ⟨e, fwd⟩ hres
  cases fwd
  · simp only [ResArc.inResidual_eq_ite, Bool.false_eq_true, ↓reduceIte, scaleInitFlow] at hres
    simp only [ResArc.reducedCost_eq_ite, Bool.false_eq_true, ↓reduceIte]
    split_ifs at hres with hcond
    push Not at hcond
    exact hcond hres
  · simp only [ResArc.inResidual_eq_ite, ↓reduceIte, scaleInitFlow] at hres
    simp only [ResArc.reducedCost_eq_ite, ↓reduceIte]
    split_ifs at hres with hcond
    · linarith [hcond.2]
    · have hfwd := hopt ⟨e, true⟩ (by simp [ResArc.inResidual_eq_ite, hres])
      simp only [ResArc.reducedCost_eq_ite, ↓reduceIte] at hfwd
      rw [reducedCost_scaleInitPot]
      linarith

theorem scaleInitFlow_imp (c : Fin r × Fin n → ℝ) (θ : ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (e : NetArc r n) :
    scaleInitFlow c θ f π e = true → f e = true := by
  classical
  intro he
  simp only [scaleInitFlow] at he
  split_ifs at he
  exact he

theorem scaleInit_excess_le (c : Fin r × Fin n → ℝ) (θ : ℝ) {k : ℕ}
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ} (hf : IsCirculation k f) :
    totalExcess k (scaleInitFlow c θ f π) ≤ 3 * k := by
  classical
  set f' := scaleInitFlow c θ f π
  have hle_f : ∀ e : NetArc r n, f' e = true → f e = true := by
    intro e he
    simp only [f', scaleInitFlow] at he
    split_ifs at he with hcond
    exact he
  have himb_le : ∀ v : NetVertex r n,
      (imbalance k f' v).toNat ≤
        (Finset.univ.filter fun e : NetArc r n => e.src = v ∧ f e = true).card := by
    intro v
    have hdiff : imbalance k f' v = imbalance k f' v - imbalance k f v := by rw [hf v, sub_zero]
    have hval_le : ∀ e : NetArc r n, flowVal (f' e) ≤ flowVal (f e) := by
      intro e
      cases h1 : f' e
      · cases f e <;> simp [flowVal_eq_ite]
      · simp [hle_f e h1, flowVal_eq_ite]
    have hin_le :
        (∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.dst = v), flowVal (f' e)) ≤
          ∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.dst = v), flowVal (f e) :=
      Finset.sum_le_sum fun e _ => hval_le e
    have hout_nn :
        (0 : ℤ) ≤ ∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.src = v), flowVal (f' e) :=
      Finset.sum_nonneg fun e _ => by cases f' e <;> simp [flowVal_eq_ite]
    have hout_card :
        (∑ e ∈ Finset.univ.filter (fun e : NetArc r n => e.src = v), flowVal (f e)) =
          ((Finset.univ.filter fun e : NetArc r n => e.src = v ∧ f e = true).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hs : e.src = v <;> cases f e <;> simp [hs, flowVal_eq_ite]
    have himb_upper : imbalance k f' v ≤
        ((Finset.univ.filter fun e : NetArc r n => e.src = v ∧ f e = true).card : ℤ) := by
      rw [hdiff]
      simp only [imbalance_eq_sub]
      linarith
    omega
  calc totalExcess k f'
    _ = ∑ v : NetVertex r n, (imbalance k f' v).toNat := rfl
    _ ≤ ∑ v : NetVertex r n,
          (Finset.univ.filter fun e : NetArc r n => e.src = v ∧ f e = true).card :=
        Finset.sum_le_sum fun v _ => himb_le v
    _ = (supp f).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      simp only [supp_eq_filter]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      cases f e <;> simp
    _ = 3 * k := lemma_supp_size_circulation hf

theorem zeroFlow_thetaOptimal {c : Fin r × Fin n → ℝ} (hc : ∀ e, 0 ≤ c e) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsThetaOptimal c θ (fun _ => false) (fun _ => 0) := by
  intro ⟨e, fwd⟩ hres
  cases fwd
  · simp [ResArc.inResidual_eq_ite] at hres
  · simp only [ResArc.reducedCost_eq_ite, ↓reduceIte, NetArc.reducedCost_eq, sub_zero, add_zero]
    cases e with
    | srcToLeft _ => simp; linarith
    | rightToSink _ => simp; linarith
    | bip a b => simp only [NetArc.cost_bip]; linarith [hc (a, b)]

theorem totalExcess_zeroFlow (k : ℕ) :
    totalExcess k (fun _ : NetArc r n => false) = k := by
  have himb : ∀ v : NetVertex r n,
      imbalance k (fun _ : NetArc r n => false) v = supply k v := by
    intro v
    cases v <;>
      simp [imbalance_source, imbalance_left, imbalance_right, imbalance_sink, flowVal_eq_ite]
  simp only [totalExcess_eq_sum]
  simp_rw [himb]
  rw [Finset.sum_eq_single (NetVertex.source (r := r) (n := n))]
  · simp
  · intro v _ hv
    cases v with
    | source => exact absurd rfl hv
    | left _ => simp
    | right _ => simp
    | sink => simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Admissible augmenting paths and Lemma 3.6 (`lemma:refine_iters`) -/

/-- A vertex `v` is an excess node if `φ_f(v) > 0`. -/
@[expose] def IsExcess (k : ℕ) (f : IntPseudoflow r n) (v : NetVertex r n) : Prop :=
  0 < imbalance k f v

theorem isExcess_iff (k : ℕ) (f : IntPseudoflow r n) (v : NetVertex r n) :
    IsExcess k f v ↔ 0 < imbalance k f v := Iff.rfl

/-- A vertex `v` is a deficit node if `φ_f(v) < 0`. -/
@[expose] def IsDeficit (k : ℕ) (f : IntPseudoflow r n) (v : NetVertex r n) : Prop :=
  imbalance k f v < 0

theorem isDeficit_iff (k : ℕ) (f : IntPseudoflow r n) (v : NetVertex r n) :
    IsDeficit k f v ↔ imbalance k f v < 0 := Iff.rfl

/-- A residual arc `e` is admissible for `(f, π)` if `e ∈ N_f` and `c_π(e) ≤ 0`. -/
@[expose] def IsAdmissibleResArc (c : Fin r × Fin n → ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (e : ResArc r n) : Prop :=
  e.inResidual f ∧ e.reducedCost c π ≤ 0

/-- Reachability along admissible residual arcs in `N_f`. -/
@[expose] def AdmissibleReach (c : Fin r × Fin n → ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (u v : NetVertex r n) : Prop :=
  Relation.ReflTransGen
    (fun x y => ∃ e : ResArc r n, IsAdmissibleResArc c f π e ∧ e.src = x ∧ e.dst = y) u v

/-- Existence of an admissible augmenting (excess-to-deficit) path in `N_f`. -/
@[expose] def HasAdmissibleAugPath (c : Fin r × Fin n → ℝ) (k : ℕ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : Prop :=
  ∃ u v : NetVertex r n, IsExcess k f u ∧ IsDeficit k f v ∧ AdmissibleReach c f π u v

/-- A residual arc `e` is strictly admissible for `(f, π)` if `e ∈ N_f` and `c_π(e) < 0`
(the Goldberg–Tarjan `[GHKT17]` blocking-flow admissibility criterion ensuring reversed arcs have
strictly positive reduced cost and cannot create new admissible paths). -/
@[expose] def IsStrictAdmissibleResArc (c : Fin r × Fin n → ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (e : ResArc r n) : Prop :=
  e.inResidual f ∧ e.reducedCost c π < 0

/-- Reachability along strictly admissible (`c_π < 0`) residual arcs in `N_f`. -/
@[expose] def StrictAdmissibleReach (c : Fin r × Fin n → ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (u v : NetVertex r n) : Prop :=
  Relation.ReflTransGen
    (fun x y => ∃ e : ResArc r n, IsStrictAdmissibleResArc c f π e ∧ e.src = x ∧ e.dst = y) u v

/-- Existence of a strictly admissible (`c_π < 0`) augmenting path in `N_f`. -/
@[expose] def HasStrictAdmissibleAugPath (c : Fin r × Fin n → ℝ) (k : ℕ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : Prop :=
  ∃ u v : NetVertex r n, IsExcess k f u ∧ IsDeficit k f v ∧ StrictAdmissibleReach c f π u v

/-- Contract for one iteration of `Refine` (Hungarian search + admissible blocking flow,
`main.tex:895-909`):
1. preserves `θ`-optimality;
2. excess vertex potentials are monotone nondecreasing;
3. deficit vertex potentials are never increased;
4. no new excess or deficit vertices are created;
5. total excess strictly decreases whenever positive;
6. no strictly admissible excess-to-deficit path remains (blocking flow property);
7. if no strictly admissible excess-to-deficit path existed initially, every remaining excess
   vertex's potential increases by at least `θ`. -/
structure RefineStepSpec (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f : IntPseudoflow r n) (π : NetVertex r n → ℝ)
    (f' : IntPseudoflow r n) (π' : NetVertex r n → ℝ) : Prop where
  thetaOpt : IsThetaOptimal c θ f' π'
  potMono : ∀ v, IsExcess k f' v → π v ≤ π' v
  deficitFixed : ∀ v, IsDeficit k f' v → π' v = π v
  excessSub : ∀ v, IsExcess k f' v → IsExcess k f v
  deficitSub : ∀ v, IsDeficit k f' v → IsDeficit k f v
  excessDrop : 0 < totalExcess k f → totalExcess k f' < totalExcess k f
  blocking : ¬HasStrictAdmissibleAugPath c k f' π'
  potJump : ¬HasStrictAdmissibleAugPath c k f π → ∀ v, IsExcess k f' v → π v + θ ≤ π' v

/-- Cut-crossing upper bound on total excess relative to any integral circulation `f₀`. -/
theorem cut_excess_le_crossing {k : ℕ} {f f₀ : IntPseudoflow r n}
    (hf₀ : IsCirculation k f₀) {S : Finset (NetVertex r n)}
    (hS_exc : ∀ v, IsExcess k f v → v ∈ S)
    (hS_def : ∀ v, IsDeficit k f v → v ∉ S) :
    totalExcess k f ≤
      (Finset.univ.filter fun e : NetArc r n =>
        f₀ e = true ∧ f e = false ∧ e.src ∈ S ∧ e.dst ∉ S).card +
      (Finset.univ.filter fun e : NetArc r n =>
        f e = true ∧ f₀ e = false ∧ e.dst ∈ S ∧ e.src ∉ S).card := by
  have hLHS : (totalExcess k f : ℤ) = ∑ v ∈ S, imbalance k f v := by
    simp only [totalExcess_eq_sum]
    rw [Nat.cast_sum]
    have hsplit : ∑ v : NetVertex r n, ((imbalance k f v).toNat : ℤ) =
        ∑ v ∈ S, ((imbalance k f v).toNat : ℤ) := by
      rw [Finset.sum_subset (Finset.subset_univ S)]
      intro v _ hv
      have hle : imbalance k f v ≤ 0 := not_lt.mp fun hpos => hv (hS_exc v hpos)
      omega
    rw [hsplit]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hnn : 0 ≤ imbalance k f v := not_lt.mp fun hneg => hS_def v hneg hv
    omega
  have hdiff : ∑ v ∈ S, imbalance k f v = ∑ v ∈ S, (imbalance k f v - imbalance k f₀ v) :=
    Finset.sum_congr rfl fun v _ => by rw [hf₀ v, sub_zero]
  have hcut :
      (∑ v ∈ S, (imbalance k f v - imbalance k f₀ v)) =
        ∑ e : NetArc r n,
          (((if e.dst ∈ S then (1 : ℤ) else 0) - (if e.src ∈ S then (1 : ℤ) else 0)) *
            (flowVal (f e) - flowVal (f₀ e))) := by
    have hexpand : ∀ v : NetVertex r n,
        imbalance k f v - imbalance k f₀ v =
          (∑ e : NetArc r n, if e.dst = v then flowVal (f e) - flowVal (f₀ e) else 0) -
          (∑ e : NetArc r n, if e.src = v then flowVal (f e) - flowVal (f₀ e) else 0) := by
      intro v
      simp only [imbalance_eq_sub]
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
      have h1 :
          (∑ e : NetArc r n, if e.dst = v then flowVal (f e) else 0) -
          (∑ e : NetArc r n, if e.dst = v then flowVal (f₀ e) else 0) =
          ∑ e : NetArc r n, if e.dst = v then flowVal (f e) - flowVal (f₀ e) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      have h2 :
          (∑ e : NetArc r n, if e.src = v then flowVal (f e) else 0) -
          (∑ e : NetArc r n, if e.src = v then flowVal (f₀ e) else 0) =
          ∑ e : NetArc r n, if e.src = v then flowVal (f e) - flowVal (f₀ e) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      linarith
    simp_rw [hexpand, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := S), Finset.sum_comm (s := S), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hd : (∑ v ∈ S, if e.dst = v then flowVal (f e) - flowVal (f₀ e) else 0) =
        (if e.dst ∈ S then (1 : ℤ) else 0) * (flowVal (f e) - flowVal (f₀ e)) := by
      simp [Finset.sum_ite_eq]
    have hs : (∑ v ∈ S, if e.src = v then flowVal (f e) - flowVal (f₀ e) else 0) =
        (if e.src ∈ S then (1 : ℤ) else 0) * (flowVal (f e) - flowVal (f₀ e)) := by
      simp [Finset.sum_ite_eq]
    rw [hd, hs]
    ring
  have hbound :
      (∑ e : NetArc r n,
          (((if e.dst ∈ S then (1 : ℤ) else 0) - (if e.src ∈ S then (1 : ℤ) else 0)) *
            (flowVal (f e) - flowVal (f₀ e)))) ≤
        ((Finset.univ.filter fun e : NetArc r n =>
            f₀ e = true ∧ f e = false ∧ e.src ∈ S ∧ e.dst ∉ S).card : ℤ) +
        ((Finset.univ.filter fun e : NetArc r n =>
            f e = true ∧ f₀ e = false ∧ e.dst ∈ S ∧ e.src ∉ S).card : ℤ) := by
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hs : e.src ∈ S <;> by_cases hd : e.dst ∈ S <;>
      cases f e <;> cases f₀ e <;> simp [hs, hd, flowVal_eq_ite]
  omega

/-- **Cut-Averaging Excess Lemma** (`[GHKT17]` Lemma 4, `main.tex:934-943`):
if `f₀` is a `2θ`-optimal circulation w.r.t. `π₀` (`0 < θ`), `(f, π)` is `θ`-optimal, every
deficit vertex has `π v ≤ π₀ v + 3θ`, and every excess vertex has `π v > π₀ v + (M + 3)θ`, then
`M * totalExcess k f ≤ 3 * (supp f₀).card + 3 * (supp f).card`. -/
theorem refine_cut_excess_bound {c : Fin r × Fin n → ℝ} {θ : ℝ} (hθ : 0 < θ) {k M : ℕ}
    {f f₀ : IntPseudoflow r n} {π π₀ : NetVertex r n → ℝ}
    (hf₀ : IsCirculation k f₀)
    (hopt₀ : IsThetaOptimal c (2 * θ) f₀ π₀)
    (hopt : IsThetaOptimal c θ f π)
    (hdef : ∀ v, IsDeficit k f v → π v ≤ π₀ v + 3 * θ)
    (hexc : ∀ v, IsExcess k f v → π₀ v + ((M + 3 : ℕ) : ℝ) * θ < π v) :
    M * totalExcess k f ≤ 3 * (supp f₀).card + 3 * (supp f).card := by
  classical
  let cut : ℕ → Finset (NetVertex r n) := fun j =>
    Finset.univ.filter fun v => π₀ v + (j : ℝ) * θ < π v
  have hcut_each : ∀ j ∈ Finset.Ico 3 (M + 3),
      totalExcess k f ≤
        (Finset.univ.filter fun e : NetArc r n =>
          f₀ e = true ∧ f e = false ∧ e.src ∈ cut j ∧ e.dst ∉ cut j).card +
        (Finset.univ.filter fun e : NetArc r n =>
          f e = true ∧ f₀ e = false ∧ e.dst ∈ cut j ∧ e.src ∉ cut j).card := by
    intro j hj
    have hj3 : 3 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjM : j < M + 3 := (Finset.mem_Ico.mp hj).2
    refine cut_excess_le_crossing hf₀ ?_ ?_
    · intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hj_le : (j : ℝ) * θ ≤ ((M + 3 : ℕ) : ℝ) * θ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hjM) (le_of_lt hθ)
      linarith [hexc v hv]
    · intro v hv hm
      have hgt : π₀ v + (j : ℝ) * θ < π v := (Finset.mem_filter.mp hm).2
      have h3 : (3 : ℝ) * θ ≤ (j : ℝ) * θ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj3) (le_of_lt hθ)
      linarith [hdef v hv]
  have hsum := Finset.sum_le_sum hcut_each
  rw [Finset.sum_const, Nat.card_Ico, show M + 3 - 3 = M by omega, smul_eq_mul,
    Finset.sum_add_distrib] at hsum
  have h1 :
      (∑ j ∈ Finset.Ico 3 (M + 3),
          (Finset.univ.filter fun e : NetArc r n =>
            f₀ e = true ∧ f e = false ∧ e.src ∈ cut j ∧ e.dst ∉ cut j).card) ≤
        3 * (supp f₀).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hsub : ∀ e : NetArc r n,
        (∑ j ∈ Finset.Ico 3 (M + 3),
          if f₀ e = true ∧ f e = false ∧ e.src ∈ cut j ∧ e.dst ∉ cut j then 1 else 0) ≤
          if e ∈ supp f₀ then 3 else 0 := by
      intro e
      by_cases hf0e : f₀ e = true
      · simp only [mem_supp, hf0e, ↓reduceIte]
        by_cases hfe : f e = false
        · have hfwd := hopt ⟨e, true⟩ (by simp [ResArc.inResidual_eq_ite, hfe])
          have hback := hopt₀ ⟨e, false⟩ (by simp [ResArc.inResidual_eq_ite, hf0e])
          simp only [ResArc.reducedCost_eq_ite, ↓reduceIte, Bool.false_eq_true,
            NetArc.reducedCost_eq] at hfwd hback
          have hgap : (π e.src - π₀ e.src) ≤ (π e.dst - π₀ e.dst) + 3 * θ := by linarith
          let F := (Finset.Ico 3 (M + 3)).filter fun j => e.src ∈ cut j ∧ e.dst ∉ cut j
          have hFeq :
              (∑ j ∈ Finset.Ico 3 (M + 3),
                if True ∧ f e = false ∧ e.src ∈ cut j ∧ e.dst ∉ cut j then 1 else 0) =
                F.card := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun j _ => by simp [hfe]
          rw [hFeq]
          by_cases hFne : F.Nonempty
          · set jmin := F.min' hFne
            have hjmin_mem : jmin ∈ F := Finset.min'_mem F hFne
            have hdst_not : e.dst ∉ cut jmin := (Finset.mem_filter.mp hjmin_mem).2.2
            have hdst_le : π e.dst ≤ π₀ e.dst + (jmin : ℝ) * θ := by
              simpa [cut] using hdst_not
            have hF_sub : F ⊆ Finset.Ico jmin (jmin + 3) := by
              intro j hj
              refine Finset.mem_Ico.mpr ⟨Finset.min'_le F j hj, ?_⟩
              have hsrc_in : π₀ e.src + (j : ℝ) * θ < π e.src :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2.1).2
              have hltR : (j : ℝ) * θ < ((jmin + 3 : ℕ) : ℝ) * θ := by
                push_cast; linarith
              have hltN : (j : ℝ) < ((jmin + 3 : ℕ) : ℝ) :=
                lt_of_mul_lt_mul_right hltR (le_of_lt hθ)
              exact_mod_cast hltN
            calc F.card
              _ ≤ (Finset.Ico jmin (jmin + 3)).card := Finset.card_le_card hF_sub
              _ = 3 := by simp
          · simp [Finset.not_nonempty_iff_eq_empty.mp hFne]
        · simp [hfe]
      · simp [mem_supp, hf0e]
    calc (∑ e : NetArc r n, ∑ j ∈ Finset.Ico 3 (M + 3),
            if f₀ e = true ∧ f e = false ∧ e.src ∈ cut j ∧ e.dst ∉ cut j then 1 else 0)
      _ ≤ ∑ e : NetArc r n, if e ∈ supp f₀ then 3 else 0 := Finset.sum_le_sum fun e _ => hsub e
      _ = 3 * (supp f₀).card := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul, mul_comm]
  have h2 :
      (∑ j ∈ Finset.Ico 3 (M + 3),
          (Finset.univ.filter fun e : NetArc r n =>
            f e = true ∧ f₀ e = false ∧ e.dst ∈ cut j ∧ e.src ∉ cut j).card) ≤
        3 * (supp f).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hsub : ∀ e : NetArc r n,
        (∑ j ∈ Finset.Ico 3 (M + 3),
          if f e = true ∧ f₀ e = false ∧ e.dst ∈ cut j ∧ e.src ∉ cut j then 1 else 0) ≤
          if e ∈ supp f then 3 else 0 := by
      intro e
      by_cases hfe : f e = true
      · simp only [mem_supp, hfe, ↓reduceIte]
        by_cases hf0e : f₀ e = false
        · have hback := hopt ⟨e, false⟩ (by simp [ResArc.inResidual_eq_ite, hfe])
          have hfwd := hopt₀ ⟨e, true⟩ (by simp [ResArc.inResidual_eq_ite, hf0e])
          simp only [ResArc.reducedCost_eq_ite, ↓reduceIte, Bool.false_eq_true,
            NetArc.reducedCost_eq] at hfwd hback
          have hgap : (π e.dst - π₀ e.dst) ≤ (π e.src - π₀ e.src) + 3 * θ := by linarith
          let F := (Finset.Ico 3 (M + 3)).filter fun j => e.dst ∈ cut j ∧ e.src ∉ cut j
          have hFeq :
              (∑ j ∈ Finset.Ico 3 (M + 3),
                if True ∧ f₀ e = false ∧ e.dst ∈ cut j ∧ e.src ∉ cut j then 1 else 0) =
                F.card := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun j _ => by simp [hf0e]
          rw [hFeq]
          by_cases hFne : F.Nonempty
          · set jmin := F.min' hFne
            have hjmin_mem : jmin ∈ F := Finset.min'_mem F hFne
            have hsrc_not : e.src ∉ cut jmin := (Finset.mem_filter.mp hjmin_mem).2.2
            have hsrc_le : π e.src ≤ π₀ e.src + (jmin : ℝ) * θ := by
              simpa [cut] using hsrc_not
            have hF_sub : F ⊆ Finset.Ico jmin (jmin + 3) := by
              intro j hj
              refine Finset.mem_Ico.mpr ⟨Finset.min'_le F j hj, ?_⟩
              have hdst_in : π₀ e.dst + (j : ℝ) * θ < π e.dst :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2.1).2
              have hltR : (j : ℝ) * θ < ((jmin + 3 : ℕ) : ℝ) * θ := by
                push_cast; linarith
              have hltN : (j : ℝ) < ((jmin + 3 : ℕ) : ℝ) :=
                lt_of_mul_lt_mul_right hltR (le_of_lt hθ)
              exact_mod_cast hltN
            calc F.card
              _ ≤ (Finset.Ico jmin (jmin + 3)).card := Finset.card_le_card hF_sub
              _ = 3 := by simp
          · simp [Finset.not_nonempty_iff_eq_empty.mp hFne]
        · simp [hf0e]
      · simp [mem_supp, hfe]
    calc (∑ e : NetArc r n, ∑ j ∈ Finset.Ico 3 (M + 3),
            if f e = true ∧ f₀ e = false ∧ e.dst ∈ cut j ∧ e.src ∉ cut j then 1 else 0)
      _ ≤ ∑ e : NetArc r n, if e ∈ supp f then 3 else 0 := Finset.sum_le_sum fun e _ => hsub e
      _ = 3 * (supp f).card := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul, mul_comm]
  omega

/-- **Lemma 3.6** (`lemma:refine_iters`, `main.tex:913-946`): starting from a `θ`-optimal
pseudoflow `(f₀', π₀')` with excess at most `3k` and `π₀ ≤ π₀' ≤ π₀ + 3θ` (when there exists a
`2θ`-optimal integral circulation `f_circ` w.r.t. `π₀`), any sequence of `RefineStepSpec`
iterations terminates in an integral circulation within `46 * Nat.sqrt k + 51` (`O(√k)`)
iterations. -/
theorem lemma_refine_iters {c : Fin r × Fin n → ℝ} {θ : ℝ} (hθ : 0 < θ) {k : ℕ}
    {f_circ : IntPseudoflow r n} {π₀ : NetVertex r n → ℝ}
    (hf_circ : IsCirculation k f_circ) (hopt_circ : IsThetaOptimal c (2 * θ) f_circ π₀)
    (seq : ℕ → IntPseudoflow r n × (NetVertex r n → ℝ))
    (hinit_opt : IsThetaOptimal c θ (seq 0).1 (seq 0).2)
    (hinit_exc : totalExcess k (seq 0).1 ≤ 3 * k)
    (hinit_pot_ge : ∀ v, IsExcess k (seq 0).1 v → π₀ v ≤ (seq 0).2 v)
    (hinit_pot_def : ∀ v, IsDeficit k (seq 0).1 v → (seq 0).2 v ≤ π₀ v + 3 * θ)
    (hstep : ∀ t, 0 < totalExcess k (seq t).1 →
      RefineStepSpec c k θ (seq t).1 (seq t).2 (seq (t + 1)).1 (seq (t + 1)).2)
    (hfix : ∀ t, totalExcess k (seq t).1 = 0 → seq (t + 1) = seq t) :
    IsCirculation k (seq (46 * Nat.sqrt k + 51)).1 ∧
      IsThetaOptimal c θ (seq (46 * Nat.sqrt k + 51)).1 (seq (46 * Nat.sqrt k + 51)).2 := by
  have hinv : ∀ t : ℕ,
      IsThetaOptimal c θ (seq t).1 (seq t).2 ∧
      totalExcess k (seq t).1 ≤ 3 * k ∧
      (∀ v, IsDeficit k (seq t).1 v → (seq t).2 v ≤ π₀ v + 3 * θ) ∧
      (0 < t → 0 < totalExcess k (seq t).1 →
        ¬HasStrictAdmissibleAugPath c k (seq t).1 (seq t).2) ∧
      (∀ v, IsExcess k (seq t).1 v → π₀ v + ((t - 1 : ℕ) : ℝ) * θ ≤ (seq t).2 v) := by
    intro t
    induction t with
    | zero =>
      refine ⟨hinit_opt, hinit_exc, hinit_pot_def, fun h => absurd h (Nat.lt_irrefl 0),
        fun v hv => by simpa using hinit_pot_ge v hv⟩
    | succ t ih =>
      rcases ih with ⟨hopt_t, hexc_t, hdef_t, hblock_t, hjump_t⟩
      by_cases hz : totalExcess k (seq t).1 = 0
      · have hEq := hfix t hz
        rw [hEq]
        refine ⟨hopt_t, hexc_t, hdef_t, fun _ hpos => absurd hz (Nat.ne_of_gt hpos), fun v hv => ?_⟩
        exfalso
        have hcirc := (totalExcess_eq_zero_iff k (seq t).1).mp hz
        have hv' : 0 < imbalance k (seq t).1 v := hv
        rw [hcirc v] at hv'
        exact lt_irrefl 0 hv'
      · have hpos : 0 < totalExcess k (seq t).1 := Nat.pos_of_ne_zero hz
        have hs := hstep t hpos
        refine ⟨hs.thetaOpt, le_trans (le_of_lt (hs.excessDrop hpos)) hexc_t,
          fun v hv => by
            rw [hs.deficitFixed v hv]; exact hdef_t v (hs.deficitSub v hv),
          fun _ _ => hs.blocking, fun v hv => ?_⟩
        have hv_prev : IsExcess k (seq t).1 v := hs.excessSub v hv
        cases t with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_mul, add_zero]
          exact le_trans (hinit_pot_ge v hv_prev) (hs.potMono v hv)
        | succ t' =>
          have hnb := hblock_t (Nat.succ_pos t') hpos
          have hj1 := hs.potJump hnb v hv
          have hj0 := hjump_t v hv_prev
          simp only [Nat.add_sub_cancel] at hj0 ⊢
          push_cast
          linarith
  -- Phase 1 end: `t₁ = Nat.sqrt k + 6`
  set t₁ := Nat.sqrt k + 6
  have hPhase1 : totalExcess k (seq t₁).1 ≤ 45 * (Nat.sqrt k + 1) := by
    rcases hinv t₁ with ⟨hopt1, hexc1, hdef1, _, hjump1⟩
    by_cases hk0 : k = 0
    · subst hk0; omega
    · set M := Nat.sqrt k + 1
      have hcut := refine_cut_excess_bound hθ hf_circ hopt_circ hopt1 hdef1 fun v hv => by
        have h1 := hjump1 v hv
        have hlt : ((M + 3 : ℕ) : ℝ) * θ < ((t₁ - 1 : ℕ) : ℝ) * θ :=
          mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : M + 3 < t₁ - 1)) hθ
        linarith
      have hsupp0 : (supp f_circ).card = 3 * k := lemma_supp_size_circulation hf_circ
      have hsupp1 : (supp (seq t₁).1).card ≤ 3 * k + 3 * totalExcess k (seq t₁).1 :=
        lemma_supp_size_pseudoflow k (seq t₁).1
      have hM_mul : M * totalExcess k (seq t₁).1 ≤ 45 * k := by omega
      have hsq : k < M * M := Nat.lt_succ_sqrt k
      have hlt : M * totalExcess k (seq t₁).1 < M * (45 * M) := by
        calc M * totalExcess k (seq t₁).1
          _ ≤ 45 * k := hM_mul
          _ < 45 * (M * M) := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = M * (45 * M) := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  -- Phase 2: `totalExcess` drops by at least 1 per step until 0
  have hdrop : ∀ m : ℕ, totalExcess k (seq (t₁ + m)).1 ≤ totalExcess k (seq t₁).1 - m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hz : totalExcess k (seq (t₁ + m)).1 = 0
      · have hEq : seq (t₁ + (m + 1)) = seq (t₁ + m) := by
          rw [← Nat.add_assoc]; exact hfix (t₁ + m) hz
        rw [hEq, hz]; exact Nat.zero_le _
      · have hpos : 0 < totalExcess k (seq (t₁ + m)).1 := Nat.pos_of_ne_zero hz
        have hs : totalExcess k (seq (t₁ + m + 1)).1 < totalExcess k (seq (t₁ + m)).1 :=
          (hstep (t₁ + m) hpos).excessDrop hpos
        rw [← Nat.add_assoc]
        omega
  have hfinal_idx : t₁ + 45 * (Nat.sqrt k + 1) = 46 * Nat.sqrt k + 51 := by ring
  have hzero : totalExcess k (seq (46 * Nat.sqrt k + 51)).1 = 0 := by
    have hd := hdrop (45 * (Nat.sqrt k + 1))
    rw [hfinal_idx] at hd
    omega
  exact ⟨(totalExcess_eq_zero_iff k _).mp hzero, (hinv (46 * Nat.sqrt k + 51)).1⟩

/-! ### Alive/Dead Nodes, Alive Paths, Dead Potential Recovery & Lemma 3.7 (`main.tex:980-1112`) -/

/-- A node `v` of `N` is **dead** if `v ∉ {s, t}`, `φ_f(v) = 0`, and no arc of `supp(f)` is
incident to `v` (`main.tex:980-982`). -/
@[expose] def IsDead (k : ℕ) (f : IntPseudoflow r n) (v : NetVertex r n) : Prop :=
  v ≠ .source ∧ v ≠ .sink ∧ imbalance k f v = 0 ∧ ∀ e ∈ supp f, e.src ≠ v ∧ e.dst ≠ v

/-- A node is **alive** if it is not dead (`s` and `t` are always alive). -/
@[expose] def IsAlive (k : ℕ) (f : IntPseudoflow r n) (v : NetVertex r n) : Prop :=
  ¬IsDead k f v

theorem isAlive_iff (k : ℕ) (f : IntPseudoflow r n) (v : NetVertex r n) :
    IsAlive k f v ↔ ¬IsDead k f v := Iff.rfl

/-- Alive vertices in `A` (`main.tex:983`). -/
def aliveA (k : ℕ) (f : IntPseudoflow r n) : Finset (Fin r) :=
  Finset.univ.filter fun a =>
    imbalance k f (.left a) ≠ 0 ∨ f (.srcToLeft a) = true ∨ ∃ b : Fin n, f (.bip a b) = true

/-- Alive vertices in `B` (`main.tex:983`). -/
def aliveB (k : ℕ) (f : IntPseudoflow r n) : Finset (Fin n) :=
  Finset.univ.filter fun b =>
    imbalance k f (.right b) ≠ 0 ∨ f (.rightToSink b) = true ∨ ∃ a : Fin r, f (.bip a b) = true

/-- Dead vertices in `A`. -/
def deadA (k : ℕ) (f : IntPseudoflow r n) : Finset (Fin r) := Finset.univ \ aliveA k f

/-- Dead vertices in `B`. -/
def deadB (k : ℕ) (f : IntPseudoflow r n) : Finset (Fin n) := Finset.univ \ aliveB k f

theorem mem_aliveA_iff (k : ℕ) (f : IntPseudoflow r n) (a : Fin r) :
    a ∈ aliveA k f ↔ IsAlive k f (.left a) := by
  rw [aliveA, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, IsAlive, IsDead]
  constructor
  · rintro (himb | hsrc | ⟨b, hbip⟩) ⟨_, _, h0, hsupp⟩
    · exact himb h0
    · exact (hsupp (.srcToLeft a) (mem_supp.mpr hsrc)).2 rfl
    · exact (hsupp (.bip a b) (mem_supp.mpr hbip)).1 rfl
  · intro h
    by_cases himb : imbalance k f (.left a) = 0
    · by_contra hnone
      push Not at hnone
      rcases hnone with ⟨_, hsrc, hbip⟩
      apply h
      refine ⟨by simp, by simp, himb, fun e he => ?_⟩
      have hfe := mem_supp.mp he
      cases e with
      | srcToLeft a' =>
        refine ⟨by simp, fun hEq => ?_⟩
        have ha : a' = a := NetVertex.left.inj hEq
        exact hsrc (ha ▸ hfe)
      | bip a' b =>
        refine ⟨fun hEq => ?_, by simp⟩
        have ha : a' = a := NetVertex.left.inj hEq
        exact hbip b (ha ▸ hfe)
      | rightToSink b => simp
    · exact Or.inl himb

theorem mem_aliveB_iff (k : ℕ) (f : IntPseudoflow r n) (b : Fin n) :
    b ∈ aliveB k f ↔ IsAlive k f (.right b) := by
  rw [aliveB, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, IsAlive, IsDead]
  constructor
  · rintro (himb | hsnk | ⟨a, hbip⟩) ⟨_, _, h0, hsupp⟩
    · exact himb h0
    · exact (hsupp (.rightToSink b) (mem_supp.mpr hsnk)).1 rfl
    · exact (hsupp (.bip a b) (mem_supp.mpr hbip)).2 rfl
  · intro h
    by_cases himb : imbalance k f (.right b) = 0
    · by_contra hnone
      push Not at hnone
      rcases hnone with ⟨_, hsnk, hbip⟩
      apply h
      refine ⟨by simp, by simp, himb, fun e he => ?_⟩
      have hfe := mem_supp.mp he
      cases e with
      | srcToLeft a => simp
      | bip a b' =>
        refine ⟨by simp, fun hEq => ?_⟩
        have hb : b' = b := NetVertex.right.inj hEq
        exact hbip a (hb ▸ hfe)
      | rightToSink b' =>
        refine ⟨fun hEq => ?_, by simp⟩
        have hb : b' = b := NetVertex.right.inj hEq
        exact hsnk (hb ▸ hfe)
    · exact Or.inl himb

theorem mem_deadA_iff (k : ℕ) (f : IntPseudoflow r n) (a : Fin r) :
    a ∈ deadA k f ↔ IsDead k f (.left a) := by
  simp [deadA, mem_aliveA_iff, IsAlive]

theorem mem_deadB_iff (k : ℕ) (f : IntPseudoflow r n) (b : Fin n) :
    b ∈ deadB k f ↔ IsDead k f (.right b) := by
  simp [deadB, mem_aliveB_iff, IsAlive]

/-- Cardinality of alive nodes in `A ∪ B` is bounded by `2 |supp(f)| + 2 · totalExcess(f)`
(hence `≤ 6k + 8 · totalExcess(f) = O(k)` when `totalExcess = O(k)`, `main.tex:984-985`). -/
theorem card_alive_le (k : ℕ) (f : IntPseudoflow r n) :
    (aliveA k f).card + (aliveB k f).card ≤ 2 * (supp f).card + 2 * totalExcess k f := by
  let V_alive := Finset.univ.filter fun v : NetVertex r n =>
    imbalance k f v ≠ 0 ∨ ∃ e ∈ supp f, e.src = v ∨ e.dst = v
  let V_imb := Finset.univ.filter fun v : NetVertex r n => imbalance k f v ≠ 0
  let V_inc := (supp f).image NetArc.src ∪ (supp f).image NetArc.dst
  have hsub : V_alive ⊆ V_imb ∪ V_inc := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with himb | ⟨e, he, hsrc | hdst⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, himb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, hsrc⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, hdst⟩))
  have hV_imb : V_imb.card ≤ totalExcess k f + totalDeficit k f := by
    simp only [totalExcess_eq_sum, totalDeficit_eq_sum]
    rw [← Finset.sum_add_distrib, Finset.card_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : imbalance k f v = 0
    · simp [h]
    · simp [h]; omega
  have hV_inc : V_inc.card ≤ 2 * (supp f).card := by
    calc V_inc.card
      _ ≤ ((supp f).image NetArc.src).card + ((supp f).image NetArc.dst).card :=
        Finset.card_union_le _ _
      _ ≤ (supp f).card + (supp f).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (supp f).card := by omega
  have hA_sub : (aliveA k f).image NetVertex.left ⊆ V_alive := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp ha).2 with h1 | h2 | ⟨b, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨.srcToLeft a, mem_supp.mpr h2, Or.inr rfl⟩
    · exact Or.inr ⟨.bip a b, mem_supp.mpr h3, Or.inl rfl⟩
  have hB_sub : (aliveB k f).image NetVertex.right ⊆ V_alive := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (Finset.mem_filter.mp hb).2 with h1 | h2 | ⟨a, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨.rightToSink b, mem_supp.mpr h2, Or.inl rfl⟩
    · exact Or.inr ⟨.bip a b, mem_supp.mpr h3, Or.inr rfl⟩
  have hdisj :
      Disjoint ((aliveA k f).image NetVertex.left) ((aliveB k f).image NetVertex.right) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
    cases hEq
  have hAB : (aliveA k f).card + (aliveB k f).card ≤ V_alive.card := by
    have hL : ((aliveA k f).image (NetVertex.left (n := n))).card = (aliveA k f).card :=
      Finset.card_image_of_injective _ fun _ _ h => NetVertex.left.inj h
    have hR : ((aliveB k f).image (NetVertex.right (r := r))).card = (aliveB k f).card :=
      Finset.card_image_of_injective _ fun _ _ h => NetVertex.right.inj h
    rw [← hL, ← hR, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  have hVal : V_alive.card ≤ V_imb.card + V_inc.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hte := totalExcess_eq_totalDeficit k f
  omega

/-- Dead potential recovery (`main.tex:1098-1103`): assign `π(a) ← π(s)` for every `a ∈ deadA`
and `π(b) ← π(t)` for every `b ∈ deadB`, keeping all alive potentials unchanged. -/
@[expose] def recoverDeadPot (k : ℕ) (f : IntPseudoflow r n) (π : NetVertex r n → ℝ) :
    NetVertex r n → ℝ
  | .source => π .source
  | .left a => if a ∈ deadA k f then π .source else π (.left a)
  | .right b => if b ∈ deadB k f then π .sink else π (.right b)
  | .sink => π .sink

/-- Alive-path `θ`-optimality: reduced cost of every alive-to-alive residual arc (length 1) and
every length-2 / length-3 alive path through dead vertices is at least `-θ` (`main.tex:995-1007`).
-/
@[expose] def AlivePathThetaOptimal (c : Fin r × Fin n → ℝ) (k : ℕ) (θ : ℝ)
    (f : IntPseudoflow r n) (π : NetVertex r n → ℝ) : Prop :=
  (∀ e : ResArc r n, e.inResidual f → IsAlive k f e.src → IsAlive k f e.dst →
    -θ ≤ e.reducedCost c π) ∧
  (∀ a ∈ deadA k f, ∀ b ∈ aliveB k f, -θ ≤ c (a, b) - π .source + π (.right b)) ∧
  (∀ a ∈ aliveA k f, ∀ b ∈ deadB k f, -θ ≤ c (a, b) - π (.left a) + π .sink) ∧
  (∀ a ∈ deadA k f, ∀ b ∈ deadB k f, -θ ≤ c (a, b) - π .source + π .sink)

theorem recoverDeadPot_eq_of_alive {k : ℕ} {f : IntPseudoflow r n} (π : NetVertex r n → ℝ)
    {v : NetVertex r n} (hv : IsAlive k f v) :
    recoverDeadPot k f π v = π v := by
  cases v with
  | source => rfl
  | sink => rfl
  | left a =>
    have hnd : a ∉ deadA k f := fun h => hv ((mem_deadA_iff k f a).mp h)
    simp [recoverDeadPot, hnd]
  | right b =>
    have hnd : b ∉ deadB k f := fun h => hv ((mem_deadB_iff k f b).mp h)
    simp [recoverDeadPot, hnd]

theorem scaleInit_alivePathThetaOptimal {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    {f₀ : IntPseudoflow r n} {π₀ : NetVertex r n → ℝ}
    (hf₀ : IsCirculation k f₀) (hopt₀ : IsThetaOptimal c (2 * θ) f₀ π₀)
    (hdeadA₀ : ∀ a ∈ deadA k f₀, π₀ (.left a) = π₀ .source)
    (hdeadB₀ : ∀ b ∈ deadB k f₀, π₀ (.right b) = π₀ .sink) :
    AlivePathThetaOptimal c k θ (scaleInitFlow c θ f₀ π₀) (scaleInitPot θ π₀) := by
  classical
  set f' := scaleInitFlow c θ f₀ π₀
  set π' := scaleInitPot θ π₀
  have hopt' : IsThetaOptimal c θ f' π' := scaleInit_thetaOptimal hθ hopt₀
  have hdeadA_ge : ∀ a ∈ deadA k f', π' .source ≤ π' (.left a) := by
    intro a ha
    have hd' := (mem_deadA_iff k f' a).mp ha
    have hidle' : f' (.srcToLeft a) = false :=
      Bool.eq_false_iff.mpr fun h => (hd'.2.2.2 (.srcToLeft a) (mem_supp.mpr h)).2 rfl
    by_cases hf0a : f₀ (.srcToLeft a) = true
    · -- `srcToLeft a` desaturated in `scaleInitFlow`, so `-c_{π'}(s→a) < -θ`
      have hdesat : -NetArc.reducedCost c π' (.srcToLeft a) < -θ := by
        by_contra hnot
        have htrue : f' (.srcToLeft a) = true := by
          simp only [f', scaleInitFlow, hf0a, true_and]
          exact ite_eq_right_iff.mpr fun h => absurd h hnot
        rw [hidle'] at htrue; cases htrue
      simp only [NetArc.reducedCost_srcToLeft] at hdesat
      linarith
    · -- `f₀ (.srcToLeft a) = false` and `f₀` is a circulation, so `a` was already dead in `f₀`
      have hf0a' : f₀ (.srcToLeft a) = false := Bool.eq_false_iff.mpr hf0a
      have ha_dead0 : a ∈ deadA k f₀ := by
        rw [mem_deadA_iff]
        refine ⟨by simp, by simp, hf₀ (.left a), fun e he => ?_⟩
        have hfe := mem_supp.mp he
        cases e with
        | srcToLeft a' =>
          refine ⟨by simp, fun h => ?_⟩
          have ha' : a' = a := NetVertex.left.inj h
          rw [ha', hf0a'] at hfe; cases hfe
        | bip a' b =>
          refine ⟨fun h => ?_, by simp⟩
          have ha' : a' = a := NetVertex.left.inj h
          have hbal := hf₀ (.left a)
          rw [imbalance_left, hf0a'] at hbal
          have hpos : 0 < (Finset.univ.filter fun y : Fin n => f₀ (.bip a y) = true).card :=
            Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha' ▸ hfe⟩⟩
          simp only [flowVal_eq_ite, Bool.false_eq_true, ↓reduceIte] at hbal
          omega
        | rightToSink b => simp
      have heq := hdeadA₀ a ha_dead0
      simp only [π', scaleInitPot, heq]
      linarith
  have hdeadB_le : ∀ b ∈ deadB k f', π' (.right b) ≤ π' .sink := by
    intro b hb
    have hd' := (mem_deadB_iff k f' b).mp hb
    have hidle' : f' (.rightToSink b) = false :=
      Bool.eq_false_iff.mpr fun h => (hd'.2.2.2 (.rightToSink b) (mem_supp.mpr h)).1 rfl
    by_cases hf0b : f₀ (.rightToSink b) = true
    · have hdesat : -NetArc.reducedCost c π' (.rightToSink b) < -θ := by
        by_contra hnot
        have htrue : f' (.rightToSink b) = true := by
          simp only [f', scaleInitFlow, hf0b, true_and]
          exact ite_eq_right_iff.mpr fun h => absurd h hnot
        rw [hidle'] at htrue; cases htrue
      simp only [NetArc.reducedCost_rightToSink] at hdesat
      linarith
    · have hf0b' : f₀ (.rightToSink b) = false := Bool.eq_false_iff.mpr hf0b
      have hb_dead0 : b ∈ deadB k f₀ := by
        rw [mem_deadB_iff]
        refine ⟨by simp, by simp, hf₀ (.right b), fun e he => ?_⟩
        have hfe := mem_supp.mp he
        cases e with
        | srcToLeft a => simp
        | bip a b' =>
          refine ⟨by simp, fun h => ?_⟩
          have hb' : b' = b := NetVertex.right.inj h
          have hbal := hf₀ (.right b)
          rw [imbalance_right, hf0b'] at hbal
          have hpos : 0 < (Finset.univ.filter fun x : Fin r => f₀ (.bip x b) = true).card :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb' ▸ hfe⟩⟩
          simp only [flowVal_eq_ite, Bool.false_eq_true, ↓reduceIte] at hbal
          omega
        | rightToSink b' =>
          refine ⟨fun h => ?_, by simp⟩
          have hb' : b' = b := NetVertex.right.inj h
          rw [hb', hf0b'] at hfe; cases hfe
      have heq := hdeadB₀ b hb_dead0
      simp only [π', scaleInitPot, heq]
      linarith
  refine ⟨fun e he _ _ => hopt' e he, ?_, ?_, ?_⟩
  · intro a ha b _
    have hidle : f' (.bip a b) = false := Bool.eq_false_iff.mpr fun h =>
      (((mem_deadA_iff k f' a).mp ha).2.2.2 (.bip a b) (mem_supp.mpr h)).1 rfl
    have hfwd := hopt' ⟨.bip a b, true⟩ (by simp [ResArc.inResidual_eq_ite, hidle])
    simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_bip] at hfwd
    linarith [hdeadA_ge a ha]
  · intro a _ b hb
    have hidle : f' (.bip a b) = false := Bool.eq_false_iff.mpr fun h =>
      (((mem_deadB_iff k f' b).mp hb).2.2.2 (.bip a b) (mem_supp.mpr h)).2 rfl
    have hfwd := hopt' ⟨.bip a b, true⟩ (by simp [ResArc.inResidual_eq_ite, hidle])
    simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_bip] at hfwd
    linarith [hdeadB_le b hb]
  · intro a ha b hb
    have hidle : f' (.bip a b) = false := Bool.eq_false_iff.mpr fun h =>
      (((mem_deadA_iff k f' a).mp ha).2.2.2 (.bip a b) (mem_supp.mpr h)).1 rfl
    have hfwd := hopt' ⟨.bip a b, true⟩ (by simp [ResArc.inResidual_eq_ite, hidle])
    simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_bip] at hfwd
    linarith [hdeadA_ge a ha, hdeadB_le b hb]

/-- **Dead potential recovery preserves `θ`-optimality** (`main.tex:1098-1101`):
given any `AlivePathThetaOptimal` pair `(f, π)` with `0 ≤ θ`, recovering dead potentials via
`recoverDeadPot k f π` yields a globally `θ`-optimal potential on every residual arc of `N_f`. -/
theorem recoverDeadPot_thetaOptimal {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    (halive : AlivePathThetaOptimal c k θ f π) :
    IsThetaOptimal c θ f (recoverDeadPot k f π) := by
  rcases halive with ⟨h1, h2A, h2B, h3⟩
  intro ⟨e, fwd⟩ hres
  by_cases hsrcA : IsAlive k f (ResArc.mk e fwd).src
  · by_cases hdstA : IsAlive k f (ResArc.mk e fwd).dst
    · have hrc := h1 ⟨e, fwd⟩ hres hsrcA hdstA
      cases fwd <;>
        simp only [ResArc.reducedCost_eq_ite, ↓reduceIte, Bool.false_eq_true,
          NetArc.reducedCost_eq] at hrc ⊢
      · have hs : IsAlive k f e.dst := hsrcA
        have hd : IsAlive k f e.src := hdstA
        rw [recoverDeadPot_eq_of_alive π hd, recoverDeadPot_eq_of_alive π hs]
        exact hrc
      · have hs : IsAlive k f e.src := hsrcA
        have hd : IsAlive k f e.dst := hdstA
        rw [recoverDeadPot_eq_of_alive π hs, recoverDeadPot_eq_of_alive π hd]
        exact hrc
    · -- `src` alive, `dst` dead
      have hdead_dst : IsDead k f (ResArc.mk e fwd).dst := by simpa [IsAlive] using hdstA
      cases fwd
      · -- backward residual arc cannot touch a dead vertex
        exfalso
        have hsupp : e ∈ supp f := mem_supp.mpr (by simpa [ResArc.inResidual_eq_ite] using hres)
        exact (hdead_dst.2.2.2 e hsupp).1 rfl
      · simp only [ResArc.reducedCost_eq_ite, ↓reduceIte, NetArc.reducedCost_eq]
        cases e with
        | srcToLeft a =>
          have ha : a ∈ deadA k f := (mem_deadA_iff k f a).mpr hdead_dst
          simp only [NetArc.cost_srcToLeft, NetArc.src_srcToLeft, NetArc.dst_srcToLeft,
            recoverDeadPot, ha, ↓reduceIte]
          linarith
        | bip a b =>
          have ha : a ∈ aliveA k f := (mem_aliveA_iff k f a).mpr hsrcA
          have hb : b ∈ deadB k f := (mem_deadB_iff k f b).mpr hdead_dst
          have ha_nd : a ∉ deadA k f := by simp [deadA, ha]
          simp only [NetArc.cost_bip, NetArc.src_bip, NetArc.dst_bip,
            recoverDeadPot, ha_nd, hb, ↓reduceIte]
          exact h2B a ha b hb
        | rightToSink b =>
          exact (hdead_dst.2.1 rfl).elim
  · -- `src` dead
    have hdead_src : IsDead k f (ResArc.mk e fwd).src := by simpa [IsAlive] using hsrcA
    cases fwd
    · exfalso
      have hsupp : e ∈ supp f := mem_supp.mpr (by simpa [ResArc.inResidual_eq_ite] using hres)
      exact (hdead_src.2.2.2 e hsupp).2 rfl
    · simp only [ResArc.reducedCost_eq_ite, ↓reduceIte, NetArc.reducedCost_eq]
      cases e with
      | srcToLeft a => exact (hdead_src.1 rfl).elim
      | rightToSink b =>
        have hb : b ∈ deadB k f := (mem_deadB_iff k f b).mpr hdead_src
        simp only [NetArc.cost_rightToSink, NetArc.src_rightToSink, NetArc.dst_rightToSink,
          recoverDeadPot, hb, ↓reduceIte]
        linarith
      | bip a b =>
        have ha : a ∈ deadA k f := (mem_deadA_iff k f a).mpr hdead_src
        by_cases hb : b ∈ deadB k f
        · simp only [NetArc.cost_bip, NetArc.src_bip, NetArc.dst_bip,
            recoverDeadPot, ha, hb, ↓reduceIte]
          exact h3 a ha b hb
        · have hbA : b ∈ aliveB k f := by simpa [deadB] using hb
          simp only [NetArc.cost_bip, NetArc.src_bip, NetArc.dst_bip,
            recoverDeadPot, ha, hb, ↓reduceIte]
          exact h2A a ha b hbA

/-- **Dead potential recovery makes weakly admissible alive paths arc-wise admissible**
(`main.tex:1101-1103`): under `π_rec = recoverDeadPot k f π`, every length-2 (`s → a → b` or
`a → b → t`) or length-3 (`s → a → b → t`) weakly admissible alive path consists solely of
admissible residual arcs (`c_{π_rec}(e) ≤ 0`). -/
theorem recoverDeadPot_weakly_admissible {c : Fin r × Fin n → ℝ} {k : ℕ}
    {f : IntPseudoflow r n} (π : NetVertex r n → ℝ) :
    let π' := recoverDeadPot k f π
    (∀ a ∈ deadA k f, ∀ b ∈ aliveB k f,
      c (a, b) - π .source + π (.right b) ≤ 0 →
      IsAdmissibleResArc c f π' ⟨.srcToLeft a, true⟩ ∧
      IsAdmissibleResArc c f π' ⟨.bip a b, true⟩) ∧
    (∀ a ∈ aliveA k f, ∀ b ∈ deadB k f,
      c (a, b) - π (.left a) + π .sink ≤ 0 →
      IsAdmissibleResArc c f π' ⟨.bip a b, true⟩ ∧
      IsAdmissibleResArc c f π' ⟨.rightToSink b, true⟩) ∧
    (∀ a ∈ deadA k f, ∀ b ∈ deadB k f,
      c (a, b) - π .source + π .sink ≤ 0 →
      IsAdmissibleResArc c f π' ⟨.srcToLeft a, true⟩ ∧
      IsAdmissibleResArc c f π' ⟨.bip a b, true⟩ ∧
      IsAdmissibleResArc c f π' ⟨.rightToSink b, true⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hle
    have hda := (mem_deadA_iff k f a).mp ha
    have hb_nd : b ∉ deadB k f := by simp [deadB, hb]
    have h1 : f (.srcToLeft a) = false :=
      Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.srcToLeft a) (mem_supp.mpr h)).2 rfl
    have h2 : f (.bip a b) = false :=
      Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.bip a b) (mem_supp.mpr h)).1 rfl
    refine ⟨⟨by simp [ResArc.inResidual_eq_ite, h1], ?_⟩,
      ⟨by simp [ResArc.inResidual_eq_ite, h2], ?_⟩⟩
    · simp [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
        recoverDeadPot, ha]
    · simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
        recoverDeadPot, ha, hb_nd] using hle
  · intro a ha b hb hle
    have hdb := (mem_deadB_iff k f b).mp hb
    have ha_nd : a ∉ deadA k f := by simp [deadA, ha]
    have h1 : f (.bip a b) = false :=
      Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.bip a b) (mem_supp.mpr h)).2 rfl
    have h2 : f (.rightToSink b) = false :=
      Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.rightToSink b) (mem_supp.mpr h)).1 rfl
    refine ⟨⟨by simp [ResArc.inResidual_eq_ite, h1], ?_⟩,
      ⟨by simp [ResArc.inResidual_eq_ite, h2], ?_⟩⟩
    · simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
        recoverDeadPot, ha_nd, hb] using hle
    · simp [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
        recoverDeadPot, hb]
  · intro a ha b hb hle
    have hda := (mem_deadA_iff k f a).mp ha
    have hdb := (mem_deadB_iff k f b).mp hb
    have h1 : f (.srcToLeft a) = false :=
      Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.srcToLeft a) (mem_supp.mpr h)).2 rfl
    have h2 : f (.bip a b) = false :=
      Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.bip a b) (mem_supp.mpr h)).1 rfl
    have h3 : f (.rightToSink b) = false :=
      Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.rightToSink b) (mem_supp.mpr h)).1 rfl
    refine ⟨⟨by simp [ResArc.inResidual_eq_ite, h1], ?_⟩,
      ⟨by simp [ResArc.inResidual_eq_ite, h2], ?_⟩,
      ⟨by simp [ResArc.inResidual_eq_ite, h3], ?_⟩⟩
    · simp [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
        recoverDeadPot, ha]
    · simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
        recoverDeadPot, ha, hb] using hle
    · simp [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
        recoverDeadPot, hb]

/-- Support of a residual pseudoflow `g`: the set of residual arcs active in `g`. -/
def resSupp (g : ResPseudoflow r n) : Finset (ResArc r n) :=
  Finset.univ.filter fun e => g e = true

theorem mem_resSupp {g : ResPseudoflow r n} {e : ResArc r n} :
    e ∈ resSupp g ↔ g e = true := by
  simp [resSupp]

/-- Vertices incident to a residual pseudoflow `g`. -/
def resIncident (g : ResPseudoflow r n) : Finset (NetVertex r n) :=
  (resSupp g).image ResArc.src ∪ (resSupp g).image ResArc.dst

theorem mem_resIncident {g : ResPseudoflow r n} {v : NetVertex r n} :
    v ∈ resIncident g ↔ ∃ e, g e = true ∧ (e.src = v ∨ e.dst = v) := by
  simp only [resIncident, Finset.mem_union, Finset.mem_image, mem_resSupp]
  constructor
  · rintro (⟨e, h1, h2⟩ | ⟨e, h1, h2⟩)
    · exact ⟨e, h1, Or.inl h2⟩
    · exact ⟨e, h1, Or.inr h2⟩
  · rintro ⟨e, h1, h2 | h2⟩
    · exact Or.inl ⟨e, h1, h2⟩
    · exact Or.inr ⟨e, h1, h2⟩

/-- **Lemma 3.7** (`lemma:cost_scale_count`, `main.tex:1108-1112`):
for any pseudoflow `f` with `totalExcess k f ≤ 3k` and any admissible residual pseudoflow `g`
such that `f' = augmentFlow f g` does not increase total excess (`totalExcess k f' ≤ 3k`):
1. the total number of alive nodes in `N` (including `s` and `t`) is at most `30k + 2 = O(k)`
   (so Hungarian search explores at most `O(k)` alive nodes and at most `2` dead interior nodes per
   relaxed alive path, i.e., `O(k)` nodes total);
2. `|resSupp g| ≤ 24k` and `|resIncident g| ≤ 48k = O(k)`;
3. every node whose alive/dead status changes between `f` and `f'` lies in `resIncident g` (hence
   at most `48k = O(k)` alive/dead BCP updates are required after augmentation). -/
theorem lemma_cost_scale_count {c : Fin r × Fin n → ℝ} {k : ℕ}
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ} {g : ResPseudoflow r n}
    (hf_exc : totalExcess k f ≤ 3 * k)
    (hg : IsAdmissibleResFlow c f π g)
    (hf'_exc : totalExcess k (augmentFlow f g) ≤ 3 * k) :
    (aliveA k f).card + (aliveB k f).card + 2 ≤ 30 * k + 2 ∧
    (resSupp g).card ≤ 24 * k ∧
    (resIncident g).card ≤ 48 * k ∧
    (∀ v : NetVertex r n, (IsAlive k f v ↔ ¬IsAlive k (augmentFlow f g) v) →
      v ∈ resIncident g) := by
  set f' := augmentFlow f g
  have hsupp_f : (supp f).card ≤ 12 * k := by
    have := lemma_supp_size_pseudoflow k f; omega
  have hsupp_f' : (supp f').card ≤ 12 * k := by
    have := lemma_supp_size_pseudoflow k f'; omega
  have halive_card : (aliveA k f).card + (aliveB k f).card + 2 ≤ 30 * k + 2 := by
    have := card_alive_le k f; omega
  -- Every `e ∈ resSupp g` has `e.arc ∈ supp f ∪ supp f'`, and `e ↦ e.arc` is injective
  -- because `g` is valid on `N_f` (cannot contain both `⟨a, true⟩` and `⟨a, false⟩`).
  have hmap_sub : (resSupp g).image ResArc.arc ⊆ supp f ∪ supp f' := by
    intro a ha
    obtain ⟨⟨a', fwd⟩, he, rfl⟩ := Finset.mem_image.mp ha
    have hge : g ⟨a', fwd⟩ = true := (Finset.mem_filter.mp he).2
    have hres := (hg ⟨a', fwd⟩ hge).1
    cases fwd
    · simp only [ResArc.inResidual_eq_ite, Bool.false_eq_true, ↓reduceIte] at hres
      exact Finset.mem_union_left _ (mem_supp.mpr hres)
    · simp only [ResArc.inResidual_eq_ite, ↓reduceIte] at hres
      have hf'a : f' a' = true := by simp [f', augmentFlow_eq_ite, hge, hres]
      exact Finset.mem_union_right _ (mem_supp.mpr hf'a)
  have hmap_inj : Set.InjOn ResArc.arc (resSupp g : Set (ResArc r n)) := by
    intro e₁ h1 e₂ h2 hEq
    have h1' := (hg e₁ (Finset.mem_filter.mp h1).2).1
    have h2' := (hg e₂ (Finset.mem_filter.mp h2).2).1
    rcases e₁ with ⟨a₁, fwd₁⟩; rcases e₂ with ⟨a₂, fwd₂⟩
    dsimp only at hEq; subst hEq
    cases fwd₁ <;> cases fwd₂
    · rfl
    · simp only [ResArc.inResidual_eq_ite, Bool.false_eq_true, ↓reduceIte] at h1' h2'
      rw [h1'] at h2'; cases h2'
    · simp only [ResArc.inResidual_eq_ite, Bool.false_eq_true, ↓reduceIte] at h1' h2'
      rw [h1'] at h2'; cases h2'
    · rfl
  have hresSupp_card : (resSupp g).card ≤ 24 * k := by
    calc (resSupp g).card
      _ = ((resSupp g).image ResArc.arc).card := (Finset.card_image_of_injOn hmap_inj).symm
      _ ≤ (supp f ∪ supp f').card := Finset.card_le_card hmap_sub
      _ ≤ (supp f).card + (supp f').card := Finset.card_union_le _ _
      _ ≤ 24 * k := by omega
  have hresInc_card : (resIncident g).card ≤ 48 * k := by
    calc (resIncident g).card
      _ ≤ ((resSupp g).image ResArc.src).card + ((resSupp g).image ResArc.dst).card :=
        Finset.card_union_le _ _
      _ ≤ (resSupp g).card + (resSupp g).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 48 * k := by omega
  refine ⟨halive_card, hresSupp_card, hresInc_card, ?_⟩
  intro v hchg
  by_contra hnotInc
  -- If `v ∉ resIncident g`, then every arc incident to `v` has `f' e = f e`, hence
  -- `imbalance k f' v = imbalance k f v` and incident support arcs agree, so `IsAlive` agrees.
  have hsame : ∀ e : NetArc r n, (e.src = v ∨ e.dst = v) → f' e = f e := by
    intro e hinc
    have hno_fwd : g ⟨e, true⟩ = false := by
      refine Bool.eq_false_iff.mpr fun h => hnotInc ?_
      have hm : (⟨e, true⟩ : ResArc r n) ∈ resSupp g :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨e, true⟩ : ResArc r n), h⟩
      rcases hinc with hs | hd
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨_, hm, by simpa [ResArc.src_eq_ite] using hs⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨_, hm, by simpa [ResArc.dst_eq_ite] using hd⟩)
    have hno_bwd : g ⟨e, false⟩ = false := by
      refine Bool.eq_false_iff.mpr fun h => hnotInc ?_
      have hm : (⟨e, false⟩ : ResArc r n) ∈ resSupp g :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨e, false⟩ : ResArc r n), h⟩
      rcases hinc with hs | hd
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨_, hm, by simpa [ResArc.dst_eq_ite] using hs⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨_, hm, by simpa [ResArc.src_eq_ite] using hd⟩)
    simp [f', augmentFlow_eq_ite, hno_fwd, hno_bwd]
  have himb_eq : imbalance k f' v = imbalance k f v := by
    simp only [imbalance_eq_sub]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hsame e (Or.inr (Finset.mem_filter.mp he).2)]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [hsame e (Or.inl (Finset.mem_filter.mp he).2)]
  have hdead_iff : IsDead k f v ↔ IsDead k f' v := by
    simp only [IsDead, himb_eq, mem_supp]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun e he => ?_⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun e he => ?_⟩⟩
    · refine ⟨fun hs => (h4 e (by rwa [← hsame e (Or.inl hs)])).1 hs,
        fun hd => (h4 e (by rwa [← hsame e (Or.inr hd)])).2 hd⟩
    · refine ⟨fun hs => (h4 e (by rwa [hsame e (Or.inl hs)])).1 hs,
        fun hd => (h4 e (by rwa [hsame e (Or.inr hd)])).2 hd⟩
  have halive_iff : IsAlive k f v ↔ IsAlive k f' v := not_congr hdead_iff
  tauto

/-! ### Strict-Admissibility Dead Potential Recovery (`π(deadA) = π(s) - θ`) -/

/-- Strict dead-potential recovery: sets `π(a) = π(s) - θ` on `deadA k f` and `π(b) = π(t) + θ` on
`deadB k f`, keeping all alive potentials unchanged. Every dead dummy arc `s → a` and `b → t` has
reduced cost `-θ < 0` (both `θ`-optimal and strictly admissible), and recovery unconditionally
preserves both `IsThetaOptimal` and `¬HasStrictAdmissibleAugPath`. -/
@[expose] def recoverDeadPotStrict (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : NetVertex r n → ℝ
  | .source => π .source
  | .left a => if a ∈ deadA k f then π .source - θ else π (.left a)
  | .right b => if b ∈ deadB k f then π .sink + θ else π (.right b)
  | .sink => π .sink

@[simp] theorem recoverDeadPotStrict_source (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : recoverDeadPotStrict k θ f π .source = π .source := rfl
@[simp] theorem recoverDeadPotStrict_sink (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) : recoverDeadPotStrict k θ f π .sink = π .sink := rfl
theorem recoverDeadPotStrict_left_eq (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (a : Fin r) :
    recoverDeadPotStrict k θ f π (.left a) =
      if a ∈ deadA k f then π .source - θ else π (.left a) := rfl
theorem recoverDeadPotStrict_right_eq (k : ℕ) (θ : ℝ) (f : IntPseudoflow r n)
    (π : NetVertex r n → ℝ) (b : Fin n) :
    recoverDeadPotStrict k θ f π (.right b) =
      if b ∈ deadB k f then π .sink + θ else π (.right b) := rfl

theorem recoverDeadPotStrict_eq_of_alive {k : ℕ} {θ : ℝ} {f : IntPseudoflow r n}
    (π : NetVertex r n → ℝ) {v : NetVertex r n} (hv : IsAlive k f v) :
    recoverDeadPotStrict k θ f π v = π v := by
  cases v with
  | source => rfl
  | sink => rfl
  | left a =>
    have hnd : a ∉ deadA k f := fun h => hv ((mem_deadA_iff k f a).mp h)
    simp [recoverDeadPotStrict, hnd]
  | right b =>
    have hnd : b ∉ deadB k f := fun h => hv ((mem_deadB_iff k f b).mp h)
    simp [recoverDeadPotStrict, hnd]

theorem recoverDeadPotStrict_le_left {c : Fin r × Fin n → ℝ} (k : ℕ) {θ : ℝ}
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ} (hopt : IsThetaOptimal c θ f π)
    (a : Fin r) : recoverDeadPotStrict k θ f π (.left a) ≤ π (.left a) := by
  by_cases ha : a ∈ deadA k f
  · have hda := (mem_deadA_iff k f a).mp ha
    have hidle : f (.srcToLeft a) = false :=
      Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.srcToLeft a) (mem_supp.mpr h)).2 rfl
    have hrc := hopt ⟨.srcToLeft a, true⟩ (by simp [ResArc.inResidual_eq_ite, hidle])
    simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_srcToLeft,
      recoverDeadPotStrict, ha, ↓reduceIte] at hrc ⊢
    linarith
  · simp [recoverDeadPotStrict, ha]

theorem le_recoverDeadPotStrict_right {c : Fin r × Fin n → ℝ} (k : ℕ) {θ : ℝ}
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ} (hopt : IsThetaOptimal c θ f π)
    (b : Fin n) : π (.right b) ≤ recoverDeadPotStrict k θ f π (.right b) := by
  by_cases hb : b ∈ deadB k f
  · have hdb := (mem_deadB_iff k f b).mp hb
    have hidle : f (.rightToSink b) = false :=
      Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.rightToSink b) (mem_supp.mpr h)).1 rfl
    have hrc := hopt ⟨.rightToSink b, true⟩ (by simp [ResArc.inResidual_eq_ite, hidle])
    simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_rightToSink,
      recoverDeadPotStrict, hb, ↓reduceIte] at hrc ⊢
    linarith
  · simp [recoverDeadPotStrict, hb]

/-- `recoverDeadPotStrict` unconditionally preserves `θ`-optimality for every `(f, π)`. -/
theorem recoverDeadPotStrict_thetaOptimal {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ} (hopt : IsThetaOptimal c θ f π) :
    IsThetaOptimal c θ f (recoverDeadPotStrict k θ f π) := by
  intro ⟨e, fwd⟩ hres
  have hbase := hopt ⟨e, fwd⟩ hres
  cases fwd
  · have hsupp : e ∈ supp f := mem_supp.mpr (by simpa [ResArc.inResidual_eq_ite] using hres)
    have hsrcA : IsAlive k f e.src := fun hd => (hd.2.2.2 e hsupp).1 rfl
    have hdstA : IsAlive k f e.dst := fun hd => (hd.2.2.2 e hsupp).2 rfl
    simp only [ResArc.reducedCost_mk_false, NetArc.reducedCost_eq] at hbase ⊢
    rw [recoverDeadPotStrict_eq_of_alive π hsrcA, recoverDeadPotStrict_eq_of_alive π hdstA]
    exact hbase
  · simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_eq] at hbase ⊢
    cases e with
    | srcToLeft a =>
      by_cases ha : a ∈ deadA k f
      · simp [recoverDeadPotStrict, ha]
      · simp only [NetArc.cost_srcToLeft, NetArc.src_srcToLeft, NetArc.dst_srcToLeft,
          recoverDeadPotStrict, ha, ↓reduceIte]
        exact hbase
    | rightToSink b =>
      by_cases hb : b ∈ deadB k f
      · simp [recoverDeadPotStrict, hb]
      · simp only [NetArc.cost_rightToSink, NetArc.src_rightToSink, NetArc.dst_rightToSink,
          recoverDeadPotStrict, hb, ↓reduceIte]
        exact hbase
    | bip a b =>
      simp only [NetArc.cost_bip, NetArc.src_bip, NetArc.dst_bip] at hbase ⊢
      have hA := recoverDeadPotStrict_le_left k hopt a
      have hB := le_recoverDeadPotStrict_right k hopt b
      linarith

private theorem strictAdmissibleReach_of_recoverDeadPotStrict {c : Fin r × Fin n → ℝ} {k : ℕ}
    {θ : ℝ} {f : IntPseudoflow r n} {π : NetVertex r n → ℝ} (hopt : IsThetaOptimal c θ f π)
    {u v : NetVertex r n} (hu : IsAlive k f u) (hv : IsAlive k f v)
    (hreach : StrictAdmissibleReach c f (recoverDeadPotStrict k θ f π) u v) :
    StrictAdmissibleReach c f π u v := by
  set π' := recoverDeadPotStrict k θ f π
  have lift1 : ∀ (a : ResArc r n), IsStrictAdmissibleResArc c f π a →
      StrictAdmissibleReach c f π a.src a.dst := fun a ha =>
    Relation.ReflTransGen.single ⟨a, ha, rfl, rfl⟩
  have hdeadA_step : ∀ a ∈ deadA k f, ∀ b, f (.bip a b) = false →
      c (a, b) - (π .source - θ) + π' (.right b) < 0 →
      IsStrictAdmissibleResArc c f π ⟨.srcToLeft a, true⟩ ∧
      IsStrictAdmissibleResArc c f π ⟨.bip a b, true⟩ ∧
      (b ∈ deadB k f → IsStrictAdmissibleResArc c f π ⟨.rightToSink b, true⟩) := by
    intro a ha b hbip hlt
    have hda := (mem_deadA_iff k f a).mp ha
    have hsrc_idle : f (.srcToLeft a) = false :=
      Bool.eq_false_iff.mpr fun h => (hda.2.2.2 (.srcToLeft a) (mem_supp.mpr h)).2 rfl
    have hopt_bip := hopt ⟨.bip a b, true⟩ (by simp [ResArc.inResidual_eq_ite, hbip])
    simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_bip] at hopt_bip
    have hA_le : π .source - θ ≤ π (.left a) := by
      simpa [recoverDeadPotStrict, ha] using recoverDeadPotStrict_le_left k hopt a
    have hB_le : π (.right b) ≤ π' (.right b) := le_recoverDeadPotStrict_right k hopt b
    refine ⟨⟨by simp [ResArc.inResidual_eq_ite, hsrc_idle], ?_⟩,
      ⟨by simp [ResArc.inResidual_eq_ite, hbip], ?_⟩, fun hb => ?_⟩
    · simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_srcToLeft]
      linarith
    · simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_bip]
      linarith
    · have hdb := (mem_deadB_iff k f b).mp hb
      have hsnk_idle : f (.rightToSink b) = false :=
        Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.rightToSink b) (mem_supp.mpr h)).1 rfl
      have hpiB : π' (.right b) = π .sink + θ := by simp [π', recoverDeadPotStrict, hb]
      refine ⟨by simp [ResArc.inResidual_eq_ite, hsnk_idle], ?_⟩
      simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_rightToSink]
      linarith
  have hdeadB_step : ∀ a ∈ aliveA k f, ∀ b ∈ deadB k f, f (.bip a b) = false →
      c (a, b) - π (.left a) + (π .sink + θ) < 0 →
      IsStrictAdmissibleResArc c f π ⟨.bip a b, true⟩ ∧
      IsStrictAdmissibleResArc c f π ⟨.rightToSink b, true⟩ := by
    intro a _ b hb hbip hlt
    have hdb := (mem_deadB_iff k f b).mp hb
    have hsnk_idle : f (.rightToSink b) = false :=
      Bool.eq_false_iff.mpr fun h => (hdb.2.2.2 (.rightToSink b) (mem_supp.mpr h)).1 rfl
    have hopt_bip := hopt ⟨.bip a b, true⟩ (by simp [ResArc.inResidual_eq_ite, hbip])
    simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_bip] at hopt_bip
    have hB_le : π (.right b) ≤ π .sink + θ := by
      simpa [recoverDeadPotStrict, hb] using le_recoverDeadPotStrict_right k hopt b
    refine ⟨⟨by simp [ResArc.inResidual_eq_ite, hbip], ?_⟩,
      ⟨by simp [ResArc.inResidual_eq_ite, hsnk_idle], ?_⟩⟩
    · simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_bip]
      linarith
    · simp only [ResArc.reducedCost_mk_true, NetArc.reducedCost_rightToSink]
      linarith
  suffices h : ∀ y, StrictAdmissibleReach c f π' u y →
      (IsAlive k f y → StrictAdmissibleReach c f π u y) ∧
      (∀ a, y = .left a → a ∈ deadA k f → StrictAdmissibleReach c f π u .source) ∧
      (∀ b, y = .right b → b ∈ deadB k f →
        StrictAdmissibleReach c f π u (.right b) ∧
        IsStrictAdmissibleResArc c f π ⟨.rightToSink b, true⟩) by
    exact (h v hreach).1 hv
  intro y huy
  induction huy with
  | refl =>
    refine ⟨fun _ => .refl, fun a hEq ha => absurd (hEq ▸ (mem_deadA_iff k f a).mp ha) hu,
      fun b hEq hb => absurd (hEq ▸ (mem_deadB_iff k f b).mp hb) hu⟩
  | @tail y z _ hstep ih =>
    rcases hstep with ⟨⟨e, fwd⟩, ⟨hres, hrc⟩, hsrc, hdst⟩
    by_cases hy : IsAlive k f y
    · -- `y` is alive
      have hxu : StrictAdmissibleReach c f π u y := ih.1 hy
      refine ⟨fun hz => ?_, fun a hz ha => ?_, fun b hz hb => ?_⟩
      · have hstep_pi : IsStrictAdmissibleResArc c f π ⟨e, fwd⟩ := by
          refine ⟨hres, ?_⟩
          cases fwd
          · simp only [ResArc.src_eq_ite, ResArc.dst_eq_ite, Bool.false_eq_true,
              ↓reduceIte] at hsrc hdst
            simp only [ResArc.reducedCost_eq_ite, Bool.false_eq_true, ↓reduceIte,
              NetArc.reducedCost_eq] at hrc ⊢
            have hs : IsAlive k f e.dst := hsrc ▸ hy
            have hd : IsAlive k f e.src := hdst ▸ hz
            simpa only [π', recoverDeadPotStrict_eq_of_alive π hd,
              recoverDeadPotStrict_eq_of_alive π hs] using hrc
          · simp only [ResArc.src_eq_ite, ResArc.dst_eq_ite, ↓reduceIte] at hsrc hdst
            simp only [ResArc.reducedCost_eq_ite, ↓reduceIte, NetArc.reducedCost_eq] at hrc ⊢
            have hs : IsAlive k f e.src := hsrc ▸ hy
            have hd : IsAlive k f e.dst := hdst ▸ hz
            simpa only [π', recoverDeadPotStrict_eq_of_alive π hs,
              recoverDeadPotStrict_eq_of_alive π hd] using hrc
        exact hxu.trans (hsrc ▸ hdst ▸ lift1 ⟨e, fwd⟩ hstep_pi)
      · have hda := (mem_deadA_iff k f a).mp ha
        cases fwd
        · exfalso
          have hsupp : e ∈ supp f := mem_supp.mpr (by simpa [ResArc.inResidual_eq_ite] using hres)
          exact (hda.2.2.2 e hsupp).1 (by simpa [ResArc.dst_eq_ite, hz] using hdst)
        · cases e with
          | srcToLeft _ =>
            have hy_eq : y = .source := by simpa [ResArc.src_eq_ite] using hsrc.symm
            exact hy_eq ▸ hxu
          | bip _ _ => simp [ResArc.dst_eq_ite, hz] at hdst
          | rightToSink _ => simp [ResArc.dst_eq_ite, hz] at hdst
      · have hdb := (mem_deadB_iff k f b).mp hb
        cases fwd
        · exfalso
          have hsupp : e ∈ supp f := mem_supp.mpr (by simpa [ResArc.inResidual_eq_ite] using hres)
          exact (hdb.2.2.2 e hsupp).1 (by simpa [ResArc.dst_eq_ite, hz] using hdst)
        · cases e with
          | srcToLeft _ => simp [ResArc.dst_eq_ite, hz] at hdst
          | rightToSink _ => simp [ResArc.dst_eq_ite, hz] at hdst
          | bip a b' =>
            have hb' : b = b' := by simpa [ResArc.dst_eq_ite, hz] using hdst.symm
            rcases hb' with rfl
            have hy_eq : y = .left a := by simpa [ResArc.src_eq_ite] using hsrc.symm
            have haA : a ∈ aliveA k f := (mem_aliveA_iff k f a).mpr (hy_eq ▸ hy)
            have ha_nd : a ∉ deadA k f := by simp [deadA, haA]
            have hbip : f (.bip a b) = false := by simpa [ResArc.inResidual_eq_ite] using hres
            have hrc' : c (a, b) - π (.left a) + (π .sink + θ) < 0 := by
              simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
                π', recoverDeadPotStrict, ha_nd, hb] using hrc
            obtain ⟨hab, hbt⟩ := hdeadB_step a haA b hb hbip hrc'
            exact ⟨(hy_eq ▸ hxu).trans (lift1 ⟨.bip a b, true⟩ hab), hbt⟩
    · -- `y` is dead
      have hyd : IsDead k f y := by simpa [IsAlive] using hy
      cases fwd
      · exfalso
        have hsupp : e ∈ supp f := mem_supp.mpr (by simpa [ResArc.inResidual_eq_ite] using hres)
        exact (hyd.2.2.2 e hsupp).2 (by simpa [ResArc.src_eq_ite] using hsrc)
      · cases e with
        | srcToLeft _ =>
          exfalso; exact hyd.1 (by simpa [ResArc.src_eq_ite] using hsrc.symm)
        | bip a b =>
          have hy_eq : y = .left a := by simpa [ResArc.src_eq_ite] using hsrc.symm
          have hz_eq : z = .right b := by simpa [ResArc.dst_eq_ite] using hdst.symm
          have ha : a ∈ deadA k f := (mem_deadA_iff k f a).mpr (hy_eq ▸ hyd)
          have hxs : StrictAdmissibleReach c f π u .source := ih.2.1 a hy_eq ha
          have hbip : f (.bip a b) = false := by simpa [ResArc.inResidual_eq_ite] using hres
          have hrc' : c (a, b) - (π .source - θ) + π' (.right b) < 0 := by
            simpa [ResArc.reducedCost_eq_ite, NetArc.reducedCost_eq,
              π', recoverDeadPotStrict, ha] using hrc
          obtain ⟨hsa, hab, hbt⟩ := hdeadA_step a ha b hbip hrc'
          have hxb : StrictAdmissibleReach c f π u (.right b) :=
            hxs.trans ((lift1 ⟨.srcToLeft a, true⟩ hsa).trans (lift1 ⟨.bip a b, true⟩ hab))
          refine ⟨fun _ => hz_eq ▸ hxb, fun _ hz' _ => by simp [hz_eq] at hz',
            fun b' hz' hb' => ?_⟩
          have hb_eq : b = b' := NetVertex.right.inj (hz_eq.symm.trans hz')
          subst hb_eq
          exact ⟨hxb, hbt hb'⟩
        | rightToSink b =>
          have hy_eq : y = .right b := by simpa [ResArc.src_eq_ite] using hsrc.symm
          have hz_eq : z = .sink := by simpa [ResArc.dst_eq_ite] using hdst.symm
          have hb : b ∈ deadB k f := (mem_deadB_iff k f b).mpr (hy_eq ▸ hyd)
          obtain ⟨hxb, hbt⟩ := ih.2.2 b hy_eq hb
          refine ⟨fun _ => hz_eq ▸ (hxb.trans (lift1 ⟨.rightToSink b, true⟩ hbt)),
            fun _ hz' _ => by simp [hz_eq] at hz', fun _ hz' _ => by simp [hz_eq] at hz'⟩

/-- `recoverDeadPotStrict` unconditionally preserves the blocking-flow property
`¬HasStrictAdmissibleAugPath` for every `θ`-optimal `(f, π)`. -/
theorem recoverDeadPotStrict_no_strict_augPath {c : Fin r × Fin n → ℝ} {k : ℕ} {θ : ℝ}
    {f : IntPseudoflow r n} {π : NetVertex r n → ℝ} (hopt : IsThetaOptimal c θ f π)
    (hno : ¬HasStrictAdmissibleAugPath c k f π) :
    ¬HasStrictAdmissibleAugPath c k f (recoverDeadPotStrict k θ f π) := by
  rintro ⟨u, v, hu, hv, hreach⟩
  have huA : IsAlive k f u := fun hd => ne_of_gt hu hd.2.2.1
  have hvA : IsAlive k f v := fun hd => ne_of_lt hv hd.2.2.1
  exact hno ⟨u, v, hu, hv, strictAdmissibleReach_of_recoverDeadPotStrict hopt huA hvA hreach⟩

end

end Papers.arxiv_1903_09358
