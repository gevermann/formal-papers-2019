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

public import Papers.arxiv_1903_09358.OrlinScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orlin Excess-Scaling Trace: `O(N log N)` Scales Bound and Cut-Recovery Positivity (Section 4.1)

Formalizes the multi-scale analysis of Orlin's excess-scaling protocol (`α = 3 / 4`, contraction
threshold `22 * (r + n) * Δ`) on the uncapacitated bipartite transportation network
(`main.tex:1141-1178`).

## Main definitions

* `orlinEpochLen`, `orlinMaxScales`, `orlinMaxAugs`: explicit `O(log N)` epoch length and
  `O(N log N)` scale / augmentation bounds for `N = r + n`.
* `OrlinSnap`, `ValidAugSeq`, `IsOrlinTrace`: snapshot of an excess-scaling phase and validity
  predicate for a sequence of phases.

## Main results

* `trace_scale_augs_le`: each scale performs at most `3 * (r + n)` augmentations.
* `orlin_forced_contraction_of_supply`: any supernode `z` entering Regime 1
  (`Δ ≤ 4 * |supply(z)|`) is contracted within `orlinEpochLen (r + n) + 1` phases.
* `orlin_empty_supp_of_large_Δ`: if `Δ > 4 * |supply(z)|` for every supernode `z`, the phase ends
  with empty uncontracted support.
* `orlin_scales_bound`: total active scales before termination is at most `orlinMaxScales (r + n)`.
* `orlin_final_cut_pos`: every contracted edge `e ∈ F_C` has strictly positive recovered flow
  `0 < orlinSetImb sd f (splitCompA F_C e)` at termination.
* `orlin_trace_optimal_transport`: extracts a provably optimal `TransportMap sd` at termination.
-/

namespace Papers.arxiv_1903_09358

public section

variable {r n : ℕ}

/-! ### Epoch Length, Bounds, and Trace Specification -/

/-- Epoch length `L(N) = 2 * Nat.log 2 (N + 1) + 10`, satisfying `2 ^ L ≥ 256 * (N + 1)^2`. -/
@[expose] def orlinEpochLen (N : ℕ) : ℕ :=
  2 * Nat.log 2 (N + 1) + 10

theorem orlinEpochLen_eq (N : ℕ) : orlinEpochLen N = 2 * Nat.log 2 (N + 1) + 10 := rfl

/-- Explicit `O(N log N)` bound on the number of active Orlin scales for `N = r + n`. -/
@[expose] def orlinMaxScales (N : ℕ) : ℕ :=
  N * (orlinEpochLen N + 2)

/-- Explicit `O(N log N)` bound on the total number of Orlin augmentations for `N = r + n`. -/
@[expose] def orlinMaxAugs (N : ℕ) : ℕ :=
  4 * N * (orlinEpochLen N + 1) + 10 * N + 2

theorem orlinMaxAugs_eq (N : ℕ) : orlinMaxAugs N = 4 * N * (orlinEpochLen N + 1) + 10 * N + 2 :=
  rfl

theorem two_pow_orlinEpochLen_ge (N : ℕ) :
    256 * (N + 1) ^ 2 ≤ 2 ^ orlinEpochLen N := by
  unfold orlinEpochLen
  have hlt : N + 1 < 2 ^ (Nat.log 2 (N + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N + 1)
  have hsq : (N + 1) ^ 2 ≤ (2 ^ (Nat.log 2 (N + 1) + 1)) ^ 2 := Nat.pow_le_pow_left (le_of_lt hlt) 2
  have hpow : 2 ^ (2 * Nat.log 2 (N + 1) + 10) = 256 * (2 ^ (Nat.log 2 (N + 1) + 1)) ^ 2 := by
    rw [← pow_mul, show (Nat.log 2 (N + 1) + 1) * 2 = 2 * Nat.log 2 (N + 1) + 2 by ring,
      show 2 * Nat.log 2 (N + 1) + 10 = 8 + (2 * Nat.log 2 (N + 1) + 2) by ring, pow_add]
    norm_num
  rw [hpow]
  exact Nat.mul_le_mul_left 256 hsq

/-- Snapshot of one excess-scaling phase `t` in Orlin's algorithm. -/
structure OrlinSnap (r n : ℕ) where
  /-- Contracted forest `F_C` during phase `t` (after phase-`t` contractions). -/
  F_C : Finset (Fin r × Fin n)
  /-- Uncontracted flow right after phase-`t` contractions (before augmentations). -/
  fStart : Fin r → Fin n → ℝ
  /-- Uncontracted flow at the end of phase `t` (after all `paths` are pushed). -/
  fEnd : Fin r → Fin n → ℝ
  /-- Scale parameter `Δ > 0` during phase `t`. -/
  Δ : ℝ
  /-- Potentials on `A` at the end of phase `t`. -/
  πA : Fin r → ℝ
  /-- Potentials on `B` at the end of phase `t`. -/
  πB : Fin n → ℝ
  /-- Augmenting paths pushed during phase `t`, together with their endpoints `(zS, zT)`. -/
  paths : List (List (OrlinArc r n) × Finset (Fin r ⊕ Fin n) × Finset (Fin r ⊕ Fin n))
  /-- Which side was empty at the end of phase `t` (`true` = no active excess, `false` = no
  active deficit). -/
  endedNoExcess : Bool

/-- Sequential validity of a list of `(P, zS, zT)` augmentations from `f` to `fEnd`. -/
def ValidAugSeq (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (F_C : Finset (Fin r × Fin n)) (Δ : ℝ) :
    (Fin r → Fin n → ℝ) →
    List (List (OrlinArc r n) × Finset (Fin r ⊕ Fin n) × Finset (Fin r ⊕ Fin n)) →
    (Fin r → Fin n → ℝ) → Prop
  | f, [], fEnd => fEnd = f
  | f, (P, zS, zT) :: rest, fEnd =>
    (∃ πA πB, IsContractedAugPath c sd F_C f πA πB Δ P zS zT) ∧
    ValidAugSeq c sd F_C Δ (pushPath Δ f P) rest fEnd

theorem validAugSeq_nil_iff {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} {f fEnd : Fin r → Fin n → ℝ} :
    ValidAugSeq c sd F_C Δ f [] fEnd ↔ fEnd = f := by
  unfold ValidAugSeq; rfl

theorem validAugSeq_cons_iff {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} {f fEnd : Fin r → Fin n → ℝ}
    {P zS zT rest} :
    ValidAugSeq c sd F_C Δ f ((P, zS, zT) :: rest) fEnd ↔
      (∃ πA πB, IsContractedAugPath c sd F_C f πA πB Δ P zS zT) ∧
      ValidAugSeq c sd F_C Δ (pushPath Δ f P) rest fEnd := by
  conv_lhs => unfold ValidAugSeq

/-- Validity of a sequence of Orlin excess-scaling phases `snap : ℕ → OrlinSnap r n` up to
horizon `T`. -/
structure IsOrlinTrace (c : Fin r × Fin n → ℝ) (sd : SupplyDemand (Fin r) (Fin n))
    (snap : ℕ → OrlinSnap r n) (T : ℕ) : Prop where
  init_FC : (snap 0).F_C = ∅
  init_fStart : (snap 0).fStart = fun _ _ => 0
  init_Δ : (snap 0).Δ = ∑ a : Fin r, (sd.supplyA a : ℝ)
  pos_Δ : ∀ t ≤ T, 0 < (snap t).Δ
  acyc_start : ∀ t ≤ T, (bipGraph ((snap t).F_C ∪ orlinSupp (snap t).fStart)).IsAcyclic
  acyc_end : ∀ t ≤ T, (bipGraph ((snap t).F_C ∪ orlinSupp (snap t).fEnd)).IsAcyclic
  zero_C_start : ∀ t ≤ T, ∀ e ∈ (snap t).F_C, (snap t).fStart e.1 e.2 = 0
  zero_C_end : ∀ t ≤ T, ∀ e ∈ (snap t).F_C, (snap t).fEnd e.1 e.2 = 0
  nn_end : ∀ t ≤ T, ∀ a b, 0 ≤ (snap t).fEnd a b
  int_start : ∀ t ≤ T, ∃ k : Fin r → Fin n → ℕ,
    ∀ a b, (snap t).fStart a b = (k a b : ℝ) * (snap t).Δ
  int_end : ∀ t ≤ T, ∃ k : Fin r → Fin n → ℕ,
    ∀ a b, (snap t).fEnd a b = (k a b : ℝ) * (snap t).Δ
  opt_end : ∀ t ≤ T, IsZeroOptimal c (snap t).fEnd (snap t).F_C (snap t).πA (snap t).πB
  aug_seq : ∀ t ≤ T, ValidAugSeq c sd (snap t).F_C (snap t).Δ
    (snap t).fStart (snap t).paths (snap t).fEnd
  contracted_all : ∀ t ≤ T, ∀ a b, (snap t).fStart a b < (22 * (r + n) : ℝ) * (snap t).Δ
  end_stopped : ∀ t ≤ T,
    if (snap t).endedNoExcess then
      ∀ z ∈ bipComps (snap t).F_C, orlinSetImb sd (snap t).fEnd z < (3 / 4 : ℝ) * (snap t).Δ
    else
      ∀ z ∈ bipComps (snap t).F_C, -(3 / 4 : ℝ) * (snap t).Δ < orlinSetImb sd (snap t).fEnd z
  step_FC_sub : ∀ t < T, (snap t).F_C ⊆ (snap (t + 1)).F_C
  step_Δ_le : ∀ t < T, (snap (t + 1)).Δ ≤ (snap t).Δ / 2
  step_Δ_cases : ∀ t < T,
    (snap (t + 1)).Δ = (snap t).Δ / 2 ∨
    (orlinSupp (snap t).fEnd = ∅ ∧
      ∃ z ∈ bipComps (snap t).F_C, (snap (t + 1)).Δ = orlinSetImb sd (snap t).fEnd z ∧
      ∀ w ∈ bipComps (snap t).F_C, orlinSetImb sd (snap t).fEnd w ≤ (snap (t + 1)).Δ)
  step_aggressive : ∀ t < T,
    orlinSupp (snap t).fEnd = ∅ →
    (∀ z ∈ bipComps (snap t).F_C, orlinSetImb sd (snap t).fEnd z < (3 / 4 : ℝ) * ((snap t).Δ / 2)) →
    0 < orlinPosExcess sd (snap t).F_C (snap t).fEnd →
    ∃ z ∈ bipComps (snap t).F_C, (snap (t + 1)).Δ = orlinSetImb sd (snap t).fEnd z ∧
      ∀ w ∈ bipComps (snap t).F_C, orlinSetImb sd (snap t).fEnd w ≤ (snap (t + 1)).Δ
  step_contract_thresh : ∀ t < T, ∀ e ∈ (snap (t + 1)).F_C \ (snap t).F_C,
    (22 * (r + n) : ℝ) * (snap (t + 1)).Δ ≤ (snap t).fEnd e.1 e.2
  step_fStart_eq : ∀ t < T, ∀ a b,
    (snap (t + 1)).fStart a b =
      if (a, b) ∈ (snap (t + 1)).F_C \ (snap t).F_C then 0 else (snap t).fEnd a b

/-! ### Basic Properties of `ValidAugSeq` and `IsOrlinTrace` -/

theorem validAugSeq_posExcess_le {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ {f fEnd : Fin r → Fin n → ℝ} {ps},
      ValidAugSeq c sd F_C Δ f ps fEnd →
      orlinPosExcess sd F_C fEnd + (ps.length : ℝ) * ((1 / 2 : ℝ) * Δ) ≤
        orlinPosExcess sd F_C f := by
  intro f fEnd ps
  induction ps generalizing f with
  | nil => intro h; subst h; simp
  | cons p rest ih =>
    rcases p with ⟨P, zS, zT⟩
    rintro ⟨⟨πA, πB, hP⟩, hrest⟩
    have h1 := orlinPosExcess_pushPath_le hΔ hP
    have h2 := ih hrest
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem validAugSeq_cut_bound {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (Fin r ⊕ Fin n)) (zStrad : Finset (Fin r ⊕ Fin n))
    (hstrad : ∀ z ∈ bipComps F_C, z ≠ zStrad → z ⊆ S ∨ Disjoint z S) :
    ∀ {f fEnd : Fin r → Fin n → ℝ} {ps},
      ValidAugSeq c sd F_C Δ f ps fEnd →
      |orlinSetImb sd fEnd S - orlinSetImb sd f S| ≤ (ps.length : ℝ) * (3 * Δ) := by
  intro f fEnd ps
  induction ps generalizing f with
  | nil => intro h; subst h; simp
  | cons p rest ih =>
    rcases p with ⟨P, zS, zT⟩
    rintro ⟨⟨πA, πB, hP⟩, hrest⟩
    have h1 := orlinSetImb_pushPath_cut_bound hΔ hP S zStrad hstrad
    have h2 := ih hrest
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |orlinSetImb sd fEnd S - orlinSetImb sd f S|
      _ = |(orlinSetImb sd fEnd S - orlinSetImb sd (pushPath Δ f P) S) +
            (orlinSetImb sd (pushPath Δ f P) S - orlinSetImb sd f S)| := by ring_nf
      _ ≤ |orlinSetImb sd fEnd S - orlinSetImb sd (pushPath Δ f P) S| +
            |orlinSetImb sd (pushPath Δ f P) S - orlinSetImb sd f S| := abs_add_le _ _
      _ ≤ (rest.length : ℝ) * (3 * Δ) + 3 * Δ := add_le_add h2 h1
      _ = ((rest.length : ℝ) + 1) * (3 * Δ) := by ring

theorem trace_Δ_pow_le {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T) :
    ∀ {t k : ℕ}, t + k ≤ T → (snap (t + k)).Δ ≤ (snap t).Δ / (2 : ℝ) ^ k := by
  intro t k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hle
    have h1 := htr.step_Δ_le (t + k) (by omega)
    have h2 := ih (by omega)
    have h3 : (snap (t + (k + 1))).Δ ≤ (snap (t + k)).Δ / 2 := by
      simpa [Nat.add_assoc] using h1
    calc (snap (t + (k + 1))).Δ
      _ ≤ (snap (t + k)).Δ / 2 := h3
      _ ≤ ((snap t).Δ / (2 : ℝ) ^ k) / 2 := by linarith
      _ = (snap t).Δ / (2 : ℝ) ^ (k + 1) := by rw [div_div, pow_succ]

theorem trace_FC_mono {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → t₂ ≤ T → (snap t₁).F_C ⊆ (snap t₂).F_C := by
  intro t₁ t₂ hle ht₂
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact Finset.Subset.rfl
  | succ t₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (by omega) (by omega)).trans (htr.step_FC_sub t₂ (by omega))

theorem trace_posExcess_end_le {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T)
    {t : ℕ} (ht : t ≤ T) :
    orlinPosExcess sd (snap t).F_C (snap t).fEnd ≤ (3 / 4 : ℝ) * (r + n : ℕ) * (snap t).Δ := by
  have hstop := htr.end_stopped t ht
  have hΔ := htr.pos_Δ t ht
  have hcard : ((bipComps (snap t).F_C).card : ℝ) ≤ (r + n : ℕ) := by
    exact_mod_cast card_bipComps_le (snap t).F_C
  split_ifs at hstop
  · rw [orlinPosExcess_eq_sum]
    calc ∑ z ∈ bipComps (snap t).F_C, max 0 (orlinSetImb sd (snap t).fEnd z)
      _ ≤ ∑ _z ∈ bipComps (snap t).F_C, (3 / 4 : ℝ) * (snap t).Δ :=
          Finset.sum_le_sum fun z hz => max_le (by linarith) (le_of_lt (hstop z hz))
      _ = ((bipComps (snap t).F_C).card : ℝ) * ((3 / 4 : ℝ) * (snap t).Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r + n : ℕ) * ((3 / 4 : ℝ) * (snap t).Δ) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (3 / 4 : ℝ) * (r + n : ℕ) * (snap t).Δ := by ring
  · rw [orlinPosExcess_eq_negDeficit, orlinNegDeficit_eq_sum]
    calc ∑ z ∈ bipComps (snap t).F_C, max 0 (-orlinSetImb sd (snap t).fEnd z)
      _ ≤ ∑ _z ∈ bipComps (snap t).F_C, (3 / 4 : ℝ) * (snap t).Δ :=
          Finset.sum_le_sum fun z hz => max_le (by linarith) (by linarith [hstop z hz])
      _ = ((bipComps (snap t).F_C).card : ℝ) * ((3 / 4 : ℝ) * (snap t).Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r + n : ℕ) * ((3 / 4 : ℝ) * (snap t).Δ) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (3 / 4 : ℝ) * (r + n : ℕ) * (snap t).Δ := by ring

theorem step_posExcess_contract_le {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T)
    {t : ℕ} (ht : t < T) :
    orlinPosExcess sd (snap (t + 1)).F_C (snap (t + 1)).fStart ≤
      orlinPosExcess sd (snap t).F_C (snap t).fEnd := by
  classical
  let D := (snap (t + 1)).F_C \ (snap t).F_C
  have hsub : (snap t).F_C ⊆ (snap (t + 1)).F_C := htr.step_FC_sub t ht
  have hacyc : (bipGraph (snap (t + 1)).F_C).IsAcyclic :=
    isAcyclic_bipGraph_mono Finset.subset_union_left (htr.acyc_start (t + 1) ht)
  suffices hgen : ∀ (D' : Finset (Fin r × Fin n)), Disjoint (snap t).F_C D' →
      (bipGraph ((snap t).F_C ∪ D')).IsAcyclic →
      orlinPosExcess sd ((snap t).F_C ∪ D')
        (fun a b => if (a, b) ∈ D' then 0 else (snap t).fEnd a b) ≤
      orlinPosExcess sd (snap t).F_C (snap t).fEnd by
    have hunion : (snap t).F_C ∪ D = (snap (t + 1)).F_C := Finset.union_sdiff_of_subset hsub
    have hspec := hgen D Finset.disjoint_sdiff (hunion.symm ▸ hacyc)
    have hf_eq : (snap (t + 1)).fStart =
        fun a b => if (a, b) ∈ D then 0 else (snap t).fEnd a b := by
      funext a b; exact htr.step_fStart_eq t ht a b
    rwa [hunion, ← hf_eq] at hspec
  intro D'
  induction D' using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert e D'' hne ih =>
    intro hdisj hacyc'
    have hdisj'' : Disjoint (snap t).F_C D'' := hdisj.mono_right (Finset.subset_insert _ _)
    have hunion_ins : (snap t).F_C ∪ insert e D'' = insert e ((snap t).F_C ∪ D'') := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hnot_in : e ∉ (snap t).F_C ∪ D'' := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun hm => Finset.disjoint_left.mp hdisj hm (Finset.mem_insert_self _ _), hne⟩
    have hacyc'' : (bipGraph ((snap t).F_C ∪ D'')).IsAcyclic :=
      isAcyclic_bipGraph_mono (hunion_ins ▸ Finset.subset_insert e _) hacyc'
    have hsep : ¬(bipGraph ((snap t).F_C ∪ D'')).Reachable (.inl e.1) (.inr e.2) := by
      have hner := not_reachable_erase_of_isAcyclic (hunion_ins ▸ hacyc')
        (Finset.mem_insert_self _ _)
      rwa [Finset.erase_insert hnot_in] at hner
    have hcf : (fun a b => if (a, b) ∈ insert e D'' then 0 else (snap t).fEnd a b) =
        contractFlow (fun a b => if (a, b) ∈ D'' then 0 else (snap t).fEnd a b) e := by
      funext a b
      rw [contractFlow_apply]
      simp only [Finset.mem_insert]
      by_cases h1 : a = e.1 ∧ b = e.2
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have hne' : (a, b) ≠ e := fun hEq => h1 ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
        simp [h1, hne']
    rw [hunion_ins, hcf]
    exact (orlinPosExcess_contract_le hsep).trans (ih hdisj'' hacyc'')

theorem trace_posExcess_start_le {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T)
    (hN : 1 ≤ r + n) {t : ℕ} (ht : t ≤ T) :
    orlinPosExcess sd (snap t).F_C (snap t).fStart ≤ (3 / 2 : ℝ) * (r + n : ℕ) * (snap t).Δ := by
  cases t with
  | zero =>
    rw [htr.init_FC, htr.init_fStart, htr.init_Δ, orlinPosExcess_empty_zero]
    have hN1 : (1 : ℝ) ≤ (r + n : ℕ) := by exact_mod_cast hN
    have hΔ0 : 0 < ∑ a : Fin r, (sd.supplyA a : ℝ) := htr.init_Δ ▸ htr.pos_Δ 0 (Nat.zero_le T)
    nlinarith
  | succ t =>
    have hcon := step_posExcess_contract_le htr ht
    rcases htr.step_Δ_cases t ht with hhalf | ⟨_, _, _, _, hmax⟩
    · have hend := trace_posExcess_end_le htr (Nat.le_of_lt ht)
      rw [hhalf]; linarith
    · have hΔ1 := htr.pos_Δ (t + 1) ht
      have hcard : ((bipComps (snap t).F_C).card : ℝ) ≤ (r + n : ℕ) := by
        exact_mod_cast card_bipComps_le (snap t).F_C
      have hle_end : orlinPosExcess sd (snap t).F_C (snap t).fEnd ≤
          (r + n : ℕ) * (snap (t + 1)).Δ := by
        rw [orlinPosExcess_eq_sum]
        calc ∑ z ∈ bipComps (snap t).F_C, max 0 (orlinSetImb sd (snap t).fEnd z)
          _ ≤ ∑ _z ∈ bipComps (snap t).F_C, (snap (t + 1)).Δ :=
              Finset.sum_le_sum fun z hz => max_le (le_of_lt hΔ1) (hmax z hz)
          _ = ((bipComps (snap t).F_C).card : ℝ) * (snap (t + 1)).Δ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (r + n : ℕ) * (snap (t + 1)).Δ := mul_le_mul_of_nonneg_right hcard (le_of_lt hΔ1)
      nlinarith

/-- Per-scale augmentation bound: each phase `t ≤ T` executes at most `3 * (r + n)`
augmentations. -/
theorem trace_scale_augs_le {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T)
    (hN : 1 ≤ r + n) {t : ℕ} (ht : t ≤ T) :
    (snap t).paths.length ≤ 3 * (r + n) := by
  have hΔ := htr.pos_Δ t ht
  have hdrop := validAugSeq_posExcess_le hΔ (htr.aug_seq t ht)
  have hstart := trace_posExcess_start_le htr hN ht
  have hnn := orlinPosExcess_nonneg sd (snap t).F_C (snap t).fEnd
  have hR : ((snap t).paths.length : ℝ) ≤ 3 * ((r + n : ℕ) : ℝ) := by nlinarith
  have hR' : ((snap t).paths.length : ℝ) ≤ ((3 * (r + n) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; exact hR
  exact_mod_cast hR'

/-! ### Forced Contraction Lemma, Empty Support Lemma, and `O(N log N)` Scales Bound -/

/-- **Regime-1 Forced Contraction Lemma**:
If supernode `z ∈ bipComps (snap t₀).F_C` has `Δ_{t₀} ≤ 4 * |orlinSetSupply sd z|` and
`t₀ + orlinEpochLen (r + n) < T`, then `z` MUST be merged by a contraction at or before phase
`t₀ + orlinEpochLen (r + n) + 1`. -/
theorem orlin_forced_contraction_of_supply {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {snap : ℕ → OrlinSnap r n} {T : ℕ}
    (htr : IsOrlinTrace c sd snap T) (hN : 1 ≤ r + n) {t₀ : ℕ}
    {z : Finset (Fin r ⊕ Fin n)} (hz₀ : z ∈ bipComps (snap t₀).F_C)
    (hreg1 : (snap t₀).Δ ≤ 4 * |orlinSetSupply sd z|)
    (hT : t₀ + orlinEpochLen (r + n) < T) :
    z ∉ bipComps (snap (t₀ + orlinEpochLen (r + n) + 1)).F_C := by
  classical
  set L := orlinEpochLen (r + n)
  set t₁ := t₀ + L
  intro hz_after
  have hz_t1 : z ∈ bipComps (snap t₁).F_C := by
    rcases mem_bipComps.mp hz₀ with ⟨v, rfl⟩
    have hv_after : bipComp (snap (t₁ + 1)).F_C v = bipComp (snap t₀).F_C v := by
      rcases mem_bipComps.mp hz_after with ⟨w, hw⟩
      have hvw : v ∈ bipComp (snap (t₁ + 1)).F_C w := hw ▸ mem_bipComp_self _ v
      rw [bipComp_eq_of_mem hvw, hw]
    have hsub1 : bipComp (snap t₀).F_C v ⊆ bipComp (snap t₁).F_C v := fun x hx =>
      mem_bipComp.mpr (bipGraph_reachable_mono (trace_FC_mono htr (by omega) (by omega))
        (mem_bipComp.mp hx))
    have hsub2 : bipComp (snap t₁).F_C v ⊆ bipComp (snap (t₁ + 1)).F_C v := fun x hx =>
      mem_bipComp.mpr (bipGraph_reachable_mono (htr.step_FC_sub t₁ hT) (mem_bipComp.mp hx))
    have hEq : bipComp (snap t₁).F_C v = bipComp (snap t₀).F_C v :=
      Finset.Subset.antisymm (hsub2.trans (hv_after ▸ Finset.Subset.rfl)) hsub1
    rw [← hEq]; exact bipComp_mem_bipComps _ v
  have hΔ₀ := htr.pos_Δ t₀ (by omega)
  have hΔ₁ := htr.pos_Δ t₁ (by omega)
  have hΔ_next := htr.pos_Δ (t₁ + 1) hT
  have hΔ_pow := trace_Δ_pow_le htr (t := t₀) (k := L) (by omega)
  have hΔ_step := htr.step_Δ_le t₁ hT
  have hN_pos : (1 : ℝ) ≤ (r + n : ℕ) := by exact_mod_cast hN
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hpow_le : (snap t₁).Δ * (256 * (r + n + 1 : ℝ) ^ 2) ≤ (snap t₀).Δ := by
    have h1 : (snap t₁).Δ * (2 : ℝ) ^ L ≤ (snap t₀).Δ := (le_div_iff₀ h2L_pos).mp hΔ_pow
    have h2 : (snap t₁).Δ * (256 * (r + n + 1 : ℝ) ^ 2) ≤ (snap t₁).Δ * (2 : ℝ) ^ L :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast two_pow_orlinEpochLen_ge (r + n))
        (le_of_lt hΔ₁)
    linarith
  have himb_le : |orlinSetImb sd (snap t₁).fEnd z| ≤ |orlinSetSupply sd z| / 2 := by
    have habs_le : |orlinSetImb sd (snap t₁).fEnd z| ≤
        2 * orlinPosExcess sd (snap t₁).F_C (snap t₁).fEnd := by
      rw [← sum_abs_orlinSetImb_eq]
      exact Finset.single_le_sum (f := fun w => |orlinSetImb sd (snap t₁).fEnd w|)
        (fun _ _ => abs_nonneg _) hz_t1
    have hend := trace_posExcess_end_le htr (t := t₁) (by omega)
    have hN_sq : ((r + n : ℕ) : ℝ) ≤ (r + n + 1 : ℝ) ^ 2 := by push_cast; nlinarith
    have h1 : 2 * orlinPosExcess sd (snap t₁).F_C (snap t₁).fEnd ≤
        (3 / 2 : ℝ) * (r + n : ℕ) * (snap t₁).Δ := by linarith
    nlinarith
  have hdiff_ge : (snap t₀).Δ / 8 ≤ |orlinSetSupply sd z - orlinSetImb sd (snap t₁).fEnd z| := by
    have htri : |orlinSetSupply sd z| - |orlinSetImb sd (snap t₁).fEnd z| ≤
        |orlinSetSupply sd z - orlinSetImb sd (snap t₁).fEnd z| := abs_sub_abs_le_abs_sub _ _
    linarith
  rw [orlinSetSupply_sub_setImb_eq (sd := sd) (htr.nn_end t₁ (by omega)) z] at hdiff_ge
  let S := orlinSupp (snap t₁).fEnd
  let cutS := S.filter fun e =>
    ((.inl e.1 : Fin r ⊕ Fin n) ∈ z ∧ (.inr e.2 : Fin r ⊕ Fin n) ∉ z) ∨
    ((.inl e.1 : Fin r ⊕ Fin n) ∉ z ∧ (.inr e.2 : Fin r ⊕ Fin n) ∈ z)
  have hsum_cut : ∑ e ∈ S,
        ((if (.inl e.1 : Fin r ⊕ Fin n) ∈ z then (snap t₁).fEnd e.1 e.2 else 0) -
         (if (.inr e.2 : Fin r ⊕ Fin n) ∈ z then (snap t₁).fEnd e.1 e.2 else 0)) =
      ∑ e ∈ cutS,
        ((if (.inl e.1 : Fin r ⊕ Fin n) ∈ z then (snap t₁).fEnd e.1 e.2 else 0) -
         (if (.inr e.2 : Fin r ⊕ Fin n) ∈ z then (snap t₁).fEnd e.1 e.2 else 0)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ S) fun e he hnot => ?_
    simp only [cutS, Finset.mem_filter, he, true_and] at hnot
    by_cases ha : (.inl e.1 : Fin r ⊕ Fin n) ∈ z <;>
      by_cases hb : (.inr e.2 : Fin r ⊕ Fin n) ∈ z <;> simp_all
  rw [hsum_cut] at hdiff_ge
  have hsum_le : |∑ e ∈ cutS,
        ((if (.inl e.1 : Fin r ⊕ Fin n) ∈ z then (snap t₁).fEnd e.1 e.2 else 0) -
         (if (.inr e.2 : Fin r ⊕ Fin n) ∈ z then (snap t₁).fEnd e.1 e.2 else 0))| ≤
      ∑ e ∈ cutS, (snap t₁).fEnd e.1 e.2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    have hnn := htr.nn_end t₁ (by omega) e.1 e.2
    by_cases ha : (.inl e.1 : Fin r ⊕ Fin n) ∈ z <;>
      by_cases hb : (.inr e.2 : Fin r ⊕ Fin n) ∈ z <;>
      simp [ha, hb, abs_neg, abs_of_nonneg hnn, hnn]
  have hcut_card : cutS.card ≤ r + n := by
    have hacyc_S : (bipGraph S).IsAcyclic :=
      isAcyclic_bipGraph_mono Finset.subset_union_right (htr.acyc_end t₁ (by omega))
    have hid := card_add_card_bipComps hacyc_S
    exact (Finset.card_le_card (Finset.filter_subset _ S)).trans (by omega)
  have hex_big : ∃ e ∈ cutS, (22 * (r + n) : ℝ) * (snap (t₁ + 1)).Δ ≤ (snap t₁).fEnd e.1 e.2 := by
    by_contra hno
    push Not at hno
    have hlt_sum : ∑ e ∈ cutS, (snap t₁).fEnd e.1 e.2 ≤
        (cutS.card : ℝ) * ((22 * (r + n) : ℝ) * (snap (t₁ + 1)).Δ) := by
      calc ∑ e ∈ cutS, (snap t₁).fEnd e.1 e.2
        _ ≤ ∑ _e ∈ cutS, ((22 * (r + n) : ℝ) * (snap (t₁ + 1)).Δ) :=
            Finset.sum_le_sum fun e he => le_of_lt (hno e he)
        _ = (cutS.card : ℝ) * ((22 * (r + n) : ℝ) * (snap (t₁ + 1)).Δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcut_R : (cutS.card : ℝ) ≤ (r + n : ℕ) := by exact_mod_cast hcut_card
    have h1 : (snap t₀).Δ / 8 ≤ (r + n : ℕ) * ((22 * (r + n) : ℝ) * (snap (t₁ + 1)).Δ) := by
      have h2 := le_trans (le_trans hdiff_ge hsum_le) hlt_sum
      have h3 : (cutS.card : ℝ) * ((22 * (r + n) : ℝ) * (snap (t₁ + 1)).Δ) ≤
          (r + n : ℕ) * ((22 * (r + n) : ℝ) * (snap (t₁ + 1)).Δ) :=
        mul_le_mul_of_nonneg_right hcut_R (by positivity)
      linarith
    push_cast at h1
    nlinarith
  obtain ⟨e, he_cut, hbig⟩ := hex_big
  have he_in_FC : e ∈ (snap (t₁ + 1)).F_C := by
    by_contra hnot
    have he_not_diff : e ∉ (snap (t₁ + 1)).F_C \ (snap t₁).F_C := fun hm =>
      hnot (Finset.mem_sdiff.mp hm).1
    have hEq := htr.step_fStart_eq t₁ hT e.1 e.2
    simp only [he_not_diff, ↓reduceIte] at hEq
    have hlt := htr.contracted_all (t₁ + 1) hT e.1 e.2
    linarith
  have hcut_prop := (Finset.mem_filter.mp he_cut).2
  rcases mem_bipComps.mp hz_after with ⟨v, hv⟩
  have hadj : (bipGraph (snap (t₁ + 1)).F_C).Adj (.inl e.1) (.inr e.2) :=
    bipGraph_adj_inl_inr.mpr he_in_FC
  rcases hcut_prop with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← hv] at ha hb
    exact hb (mem_bipComp.mpr ((mem_bipComp.mp ha).trans (SimpleGraph.Adj.reachable hadj)))
  · rw [← hv] at ha hb
    exact ha (mem_bipComp.mpr ((mem_bipComp.mp hb).trans (SimpleGraph.Adj.reachable hadj.symm)))

/-- **Regime-2 Empty-Support Lemma**:
If `Δ_t > 4 * |orlinSetSupply sd z|` for every supernode `z ∈ bipComps (snap t).F_C`, then at the
end of phase `t` the uncontracted support MUST be empty (`orlinSupp (snap t).fEnd = ∅`). -/
theorem orlin_empty_supp_of_large_Δ {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T)
    {t : ℕ} (ht : t ≤ T)
    (hlarge : ∀ z ∈ bipComps (snap t).F_C, 4 * |orlinSetSupply sd z| < (snap t).Δ) :
    orlinSupp (snap t).fEnd = ∅ := by
  classical
  set F_C := (snap t).F_C
  set f := (snap t).fEnd
  set S := orlinSupp f
  set Δ := (snap t).Δ
  have hΔ := htr.pos_Δ t ht
  by_contra hne
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hdisj : Disjoint F_C S := Finset.disjoint_left.mpr fun e hC hS => by
    have h0 := htr.zero_C_end t ht e hC
    have hpos := mem_orlinSupp.mp hS
    linarith
  obtain ⟨z₁, hz₁, hdeg1⟩ := exists_leaf_supernode hdisj (htr.acyc_end t ht) hS_ne
  obtain ⟨k, hk⟩ := htr.int_end t ht
  let netInt (z : Finset (Fin r ⊕ Fin n)) : ℤ :=
    ∑ e ∈ S, ((if (.inr e.2 : Fin r ⊕ Fin n) ∈ z then (k e.1 e.2 : ℤ) else 0) -
      (if (.inl e.1 : Fin r ⊕ Fin n) ∈ z then (k e.1 e.2 : ℤ) else 0))
  have himb_eq : ∀ z : Finset (Fin r ⊕ Fin n),
      orlinSetImb sd f z = orlinSetSupply sd z + (netInt z : ℝ) * Δ := fun z => by
    have hdiff := orlinSetSupply_sub_setImb_eq (sd := sd) (htr.nn_end t ht) z
    have hcast : (netInt z : ℝ) * Δ = -(orlinSetSupply sd z - orlinSetImb sd f z) := by
      rw [hdiff]
      simp only [netInt, Int.cast_sum, Int.cast_sub, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases ha : (.inl e.1 : Fin r ⊕ Fin n) ∈ z <;>
        by_cases hb : (.inr e.2 : Fin r ⊕ Fin n) ∈ z <;>
        simp [ha, hb, Δ, hk]
    linarith
  have hnet_z1_ne : netInt z₁ ≠ 0 := by
    rw [superDeg_eq_card] at hdeg1
    obtain ⟨e₁, he₁_eq⟩ := Finset.card_eq_one.mp hdeg1
    have he₁_mem : e₁ ∈ S.filter fun e =>
        (.inl e.1 : Fin r ⊕ Fin n) ∈ z₁ ∨ (.inr e.2 : Fin r ⊕ Fin n) ∈ z₁ := by
      rw [he₁_eq]; exact Finset.mem_singleton_self e₁
    have he₁_S : e₁ ∈ S := (Finset.mem_filter.mp he₁_mem).1
    have he₁_inc := (Finset.mem_filter.mp he₁_mem).2
    have hsep : ¬((.inl e₁.1 : Fin r ⊕ Fin n) ∈ z₁ ∧ (.inr e₁.2 : Fin r ⊕ Fin n) ∈ z₁) := by
      rintro ⟨ha, hb⟩
      rcases mem_bipComps.mp hz₁ with ⟨v, rfl⟩
      have hreach : (bipGraph F_C).Reachable (.inl e₁.1) (.inr e₁.2) :=
        (mem_bipComp.mp ha).symm.trans (mem_bipComp.mp hb)
      have hner := not_reachable_erase_of_isAcyclic (htr.acyc_end t ht)
        (Finset.mem_union_right F_C he₁_S)
      have hsub : F_C ⊆ (F_C ∪ S).erase e₁ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun hEq => Finset.disjoint_left.mp hdisj hx (hEq ▸ he₁_S),
          Finset.mem_union_left S hx⟩
      exact hner (bipGraph_reachable_mono hsub hreach)
    have hk_pos : 0 < k e₁.1 e₁.2 := by
      have hpos : 0 < (snap t).fEnd e₁.1 e₁.2 := mem_orlinSupp.mp he₁_S
      rw [hk] at hpos
      by_contra h0
      have hk0 : k e₁.1 e₁.2 = 0 := by omega
      rw [hk0] at hpos; simp at hpos
    have hsum_single : netInt z₁ =
        (if (.inr e₁.2 : Fin r ⊕ Fin n) ∈ z₁ then (k e₁.1 e₁.2 : ℤ) else 0) -
        (if (.inl e₁.1 : Fin r ⊕ Fin n) ∈ z₁ then (k e₁.1 e₁.2 : ℤ) else 0) := by
      dsimp only [netInt]
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun e : Fin r × Fin n => (.inl e.1 : Fin r ⊕ Fin n) ∈ z₁ ∨ (.inr e.2 : Fin r ⊕ Fin n) ∈ z₁)
        S)]
      · rw [he₁_eq, Finset.sum_singleton]
      · intro e he hnot
        simp only [Finset.mem_filter, he, true_and, not_or] at hnot
        simp [hnot.1, hnot.2]
    rw [hsum_single]
    rcases he₁_inc with ha | hb
    · have hnb : (.inr e₁.2 : Fin r ⊕ Fin n) ∉ z₁ := fun hb => hsep ⟨ha, hb⟩
      simp only [ha, hnb, ↓reduceIte, zero_sub]
      omega
    · have hna : (.inl e₁.1 : Fin r ⊕ Fin n) ∉ z₁ := fun ha => hsep ⟨ha, hb⟩
      simp only [hna, hb, ↓reduceIte, sub_zero]
      omega
  have hsum_net : ∑ z ∈ bipComps F_C, netInt z = 0 := by
    have hR : ((∑ z ∈ bipComps F_C, netInt z : ℤ) : ℝ) * Δ = 0 := by
      have h1 : ∑ z ∈ bipComps F_C, orlinSetImb sd f z =
          (∑ z ∈ bipComps F_C, orlinSetSupply sd z) +
          ((∑ z ∈ bipComps F_C, netInt z : ℤ) : ℝ) * Δ := by
        simp_rw [himb_eq, Finset.sum_add_distrib, ← Finset.sum_mul, Int.cast_sum]
      have h2 : ∑ z ∈ bipComps F_C, orlinSetSupply sd z = 0 := by
        simp_rw [orlinSetSupply_eq_sum]; rw [sum_bipComps]; exact sum_orlinVertSupply_eq_zero sd
      rw [sum_bipComps_orlinSetImb_eq_zero, h2, zero_add] at h1
      linarith
    have h0 : ((∑ z ∈ bipComps F_C, netInt z : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp hR).resolve_right (ne_of_gt hΔ)
    exact_mod_cast h0
  have hex_pos : ∃ z ∈ bipComps F_C, 1 ≤ netInt z := by
    by_contra hno; push Not at hno
    have hle0 : ∀ z ∈ bipComps F_C, netInt z ≤ 0 := fun z hz => by have := hno z hz; omega
    have hlt0 : netInt z₁ < 0 := by have := hle0 z₁ hz₁; omega
    have hsum_lt : ∑ z ∈ bipComps F_C, netInt z < 0 := by
      rw [← Finset.add_sum_erase _ _ hz₁]
      have hrest : ∑ z ∈ (bipComps F_C).erase z₁, netInt z ≤ 0 :=
        Finset.sum_nonpos fun z hz => hle0 z (Finset.mem_erase.mp hz).2
      omega
    omega
  have hex_neg : ∃ z ∈ bipComps F_C, netInt z ≤ -1 := by
    by_contra hno; push Not at hno
    have hge0 : ∀ z ∈ bipComps F_C, 0 ≤ netInt z := fun z hz => by have := hno z hz; omega
    have hgt0 : 0 < netInt z₁ := by have := hge0 z₁ hz₁; omega
    have hsum_gt : 0 < ∑ z ∈ bipComps F_C, netInt z := by
      rw [← Finset.add_sum_erase _ _ hz₁]
      have hrest : 0 ≤ ∑ z ∈ (bipComps F_C).erase z₁, netInt z :=
        Finset.sum_nonneg fun z hz => hge0 z (Finset.mem_erase.mp hz).2
      omega
    omega
  have hstop := htr.end_stopped t ht
  split_ifs at hstop
  · obtain ⟨zp, hzp, hge1⟩ := hex_pos
    have h1 := hstop zp hzp
    have h2 := hlarge zp hzp
    have h3 : (1 : ℝ) ≤ (netInt zp : ℝ) := by exact_mod_cast hge1
    have h4 := himb_eq zp
    have h5 : -|orlinSetSupply sd zp| ≤ orlinSetSupply sd zp := neg_abs_le _
    nlinarith
  · obtain ⟨zn, hzn, hle1⟩ := hex_neg
    have h1 := hstop zn hzn
    have h2 := hlarge zn hzn
    have h3 : (netInt zn : ℝ) ≤ -1 := by exact_mod_cast hle1
    have h4 := himb_eq zn
    have h5 : orlinSetSupply sd zn ≤ |orlinSetSupply sd zn| := le_abs_self _
    nlinarith

/-- **Orlin `O(N log N)` Scales Bound**:
If every phase `t < T` ends with positive excess, then `T ≤ orlinMaxScales (r + n)`. -/
theorem orlin_scales_bound {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T) (hN : 1 ≤ r + n)
    (hpos_all : ∀ t < T, 0 < orlinPosExcess sd (snap t).F_C (snap t).fEnd) :
    T ≤ orlinMaxScales (r + n) := by
  classical
  set L := orlinEpochLen (r + n)
  have hdrop : ∀ t₀, t₀ + (L + 2) ≤ T →
      (bipComps (snap (t₀ + (L + 2))).F_C).card + 1 ≤ (bipComps (snap t₀).F_C).card := by
    intro t₀ hle
    have hsub : (snap t₀).F_C ⊆ (snap (t₀ + (L + 2))).F_C := trace_FC_mono htr (by omega) hle
    have hacyc1 : (bipGraph (snap t₀).F_C).IsAcyclic :=
      isAcyclic_bipGraph_mono Finset.subset_union_left (htr.acyc_start t₀ (by omega))
    have hacyc2 : (bipGraph (snap (t₀ + (L + 2))).F_C).IsAcyclic :=
      isAcyclic_bipGraph_mono Finset.subset_union_left (htr.acyc_start (t₀ + (L + 2)) hle)
    have hid1 := card_add_card_bipComps hacyc1
    have hid2 := card_add_card_bipComps hacyc2
    suffices hne : (snap t₀).F_C ≠ (snap (t₀ + (L + 2))).F_C by
      have hssub : (snap t₀).F_C ⊂ (snap (t₀ + (L + 2))).F_C :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      have hlt := Finset.card_lt_card hssub
      omega
    intro hEq_FC
    by_cases hreg : ∃ z ∈ bipComps (snap t₀).F_C, (snap t₀).Δ ≤ 4 * |orlinSetSupply sd z|
    · obtain ⟨z, hz, hle_sup⟩ := hreg
      have hnot := orlin_forced_contraction_of_supply htr hN hz hle_sup (by omega)
      have hsub1 := trace_FC_mono htr (t₁ := t₀) (t₂ := t₀ + L + 1) (by omega) (by omega)
      have hsub2 := trace_FC_mono htr (t₁ := t₀ + L + 1) (t₂ := t₀ + (L + 2)) (by omega) hle
      have hEq1 : (snap (t₀ + L + 1)).F_C = (snap t₀).F_C :=
        Finset.Subset.antisymm (hEq_FC ▸ hsub2) hsub1
      exact hnot (hEq1.symm ▸ hz)
    · push Not at hreg
      have hemp := orlin_empty_supp_of_large_Δ htr (t := t₀) (by omega) hreg
      have hsmall : ∀ z ∈ bipComps (snap t₀).F_C,
          orlinSetImb sd (snap t₀).fEnd z < (3 / 4 : ℝ) * ((snap t₀).Δ / 2) := by
        intro z hz
        have hdiff := orlinSetSupply_sub_setImb_eq (sd := sd) (htr.nn_end t₀ (by omega)) z
        rw [hemp, Finset.sum_empty] at hdiff
        have himb : orlinSetImb sd (snap t₀).fEnd z = orlinSetSupply sd z := by linarith
        rw [himb]
        have h1 := hreg z hz
        have h2 : orlinSetSupply sd z ≤ |orlinSetSupply sd z| := le_abs_self _
        have h3 : 0 ≤ |orlinSetSupply sd z| := abs_nonneg _
        linarith
      obtain ⟨z, hz, hΔ1, _⟩ := htr.step_aggressive t₀ (by omega) hemp hsmall
        (hpos_all t₀ (by omega))
      have hsub_t1 := trace_FC_mono htr (t₁ := t₀) (t₂ := t₀ + 1) (by omega) (by omega)
      have hsub_t2 := trace_FC_mono htr (t₁ := t₀ + 1) (t₂ := t₀ + (L + 2)) (by omega) hle
      have hEq_t1 : (snap (t₀ + 1)).F_C = (snap t₀).F_C :=
        Finset.Subset.antisymm (hEq_FC ▸ hsub_t2) hsub_t1
      have hz1 : z ∈ bipComps (snap (t₀ + 1)).F_C := hEq_t1.symm ▸ hz
      have himb_z : orlinSetImb sd (snap t₀).fEnd z = orlinSetSupply sd z := by
        have hdiff := orlinSetSupply_sub_setImb_eq (sd := sd) (htr.nn_end t₀ (by omega)) z
        rw [hemp, Finset.sum_empty] at hdiff; linarith
      have hreg1 : (snap (t₀ + 1)).Δ ≤ 4 * |orlinSetSupply sd z| := by
        rw [hΔ1, himb_z]
        have h1 : orlinSetSupply sd z ≤ |orlinSetSupply sd z| := le_abs_self _
        have h2 : 0 ≤ |orlinSetSupply sd z| := abs_nonneg _
        linarith
      have hnot := orlin_forced_contraction_of_supply htr hN hz1 hreg1 (by omega)
      have hidx : t₀ + 1 + L + 1 = t₀ + (L + 2) := by omega
      rw [hidx, ← hEq_FC] at hnot
      exact hnot hz
  have hcomp_ind : ∀ q : ℕ, q * (L + 2) ≤ T →
      (bipComps (snap (q * (L + 2))).F_C).card + q ≤ r + n := by
    intro q
    induction q with
    | zero => intro _; simp [htr.init_FC, card_bipComps_empty]
    | succ q ih =>
      intro hle
      have h1 := ih (by rw [Nat.succ_mul] at hle; omega)
      have h2 := hdrop (q * (L + 2)) (by rw [Nat.succ_mul] at hle; exact hle)
      rw [show q * (L + 2) + (L + 2) = (q + 1) * (L + 2) by ring] at h2
      omega
  have hcomp_pos : ∀ t ≤ T, 1 ≤ (bipComps (snap t).F_C).card := fun t _ => by
    have hne : (Finset.univ : Finset (Fin r ⊕ Fin n)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 : Fintype.card (Fin r ⊕ Fin n) = 0 := by
        rw [← Finset.card_univ, hemp, Finset.card_empty]
      simp [Fintype.card_sum, Fintype.card_fin] at h0
      omega
    obtain ⟨v, _⟩ := hne
    exact Finset.card_pos.mpr ⟨bipComp (snap t).F_C v, bipComp_mem_bipComps _ v⟩
  set q := T / (L + 2)
  have hq_le : q * (L + 2) ≤ T := Nat.div_mul_le_self T (L + 2)
  have h1 := hcomp_ind q hq_le
  have h2 := hcomp_pos (q * (L + 2)) hq_le
  have hq_lt : q ≤ r + n - 1 := by omega
  have hT_lt : T < (q + 1) * (L + 2) := by
    have hrem : (L + 2) * q + T % (L + 2) = T := Nat.div_add_mod T (L + 2)
    have hmod : T % (L + 2) < L + 2 := Nat.mod_lt T (by omega)
    have heq : (q + 1) * (L + 2) = (L + 2) * q + (L + 2) := by ring
    omega
  unfold orlinMaxScales
  have : q + 1 ≤ r + n := by omega
  nlinarith

/-! ### Cut-Recovery Positivity and Optimality of Recovered Transport Map -/

/-- Helper: contracting a finite set `D` of edges whose endpoints either both lie in `S` or both lie
outside `S` leaves `orlinSetImb sd · S` unchanged; if `e ∈ D` crosses from `S` to `Sᶜ` and all
other `e' ∈ D` do not cross `S`, `orlinSetImb sd · S` increases by `+f e`. -/
private theorem setImb_zero_subset_eq {sd : SupplyDemand (Fin r) (Fin n)}
    (f : Fin r → Fin n → ℝ) (S : Finset (Fin r ⊕ Fin n)) :
    ∀ D : Finset (Fin r × Fin n),
      orlinSetImb sd (fun a b => if (a, b) ∈ D then 0 else f a b) S =
        orlinSetImb sd f S +
          ∑ e ∈ D, ((if (.inl e.1 : Fin r ⊕ Fin n) ∈ S then f e.1 e.2 else 0) -
            (if (.inr e.2 : Fin r ⊕ Fin n) ∈ S then f e.1 e.2 else 0)) := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D' hne ih =>
    have hcf : (fun a b => if (a, b) ∈ insert e D' then 0 else f a b) =
        contractFlow (fun a b => if (a, b) ∈ D' then 0 else f a b) e := by
      funext a b
      rw [contractFlow_apply]
      simp only [Finset.mem_insert]
      by_cases h1 : a = e.1 ∧ b = e.2
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have hne' : (a, b) ≠ e := fun hEq => h1 ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
        simp [h1, hne']
    rw [hcf, contractFlow_setImb, Finset.sum_insert hne, ih]
    simp only [hne, ↓reduceIte]
    ring

/-- **Cut-Recovery Positivity Theorem**:
At the end of phase `T`, every contracted edge `e ∈ (snap T).F_C` has strictly positive recovered
flow `0 < orlinSetImb sd (snap T).fEnd (splitCompA (snap T).F_C e)`. -/
theorem orlin_final_cut_pos {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T) (hN : 1 ≤ r + n)
    {e : Fin r × Fin n} (he : e ∈ (snap T).F_C) :
    0 < orlinSetImb sd (snap T).fEnd (splitCompA (snap T).F_C e) := by
  classical
  set F_fin := (snap T).F_C
  set S_a := splitCompA F_fin e
  have hacyc_fin : (bipGraph F_fin).IsAcyclic :=
    isAcyclic_bipGraph_mono Finset.subset_union_left (htr.acyc_end T le_rfl)
  -- Find the unique phase `t_e < T` where `e` was contracted (`e ∉ F_C t_e ∧ e ∈ F_C (t_e + 1)`).
  have hex_te : ∃ t_e < T, e ∉ (snap t_e).F_C ∧ e ∈ (snap (t_e + 1)).F_C := by
    let ks := (Finset.range (T + 1)).filter fun k => e ∈ (snap k).F_C
    have hne : ks.Nonempty :=
      ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he⟩⟩
    let kmin := ks.min' hne
    have hkmin_mem : kmin ∈ ks := Finset.min'_mem ks hne
    have hkmin_le : kmin ≤ T := by
      have := (Finset.mem_filter.mp hkmin_mem).1
      rw [Finset.mem_range] at this; omega
    have hkmin_in : e ∈ (snap kmin).F_C := (Finset.mem_filter.mp hkmin_mem).2
    have hkmin_pos : 0 < kmin := by
      by_contra h0
      have hk0 : kmin = 0 := by omega
      rw [hk0, htr.init_FC] at hkmin_in; simp at hkmin_in
    refine ⟨kmin - 1, by omega, ?_, by rwa [Nat.sub_add_cancel hkmin_pos]⟩
    intro hin
    have hmem' : kmin - 1 ∈ ks :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hin⟩
    have hle' := Finset.min'_le ks (kmin - 1) hmem'
    omega
  obtain ⟨t_e, ht_e, he_not, he_in⟩ := hex_te
  have he_diff : e ∈ (snap (t_e + 1)).F_C \ (snap t_e).F_C := Finset.mem_sdiff.mpr ⟨he_in, he_not⟩
  have hΔ_e : 0 < (snap (t_e + 1)).Δ := htr.pos_Δ (t_e + 1) (by omega)
  have hthresh := htr.step_contract_thresh t_e ht_e e he_diff
  -- Notice `t_e → t_e + 1` MUST be normal halving (since `fEnd t_e e ≥ 22 N Δ > 0`, `supp ≠ ∅`).
  have hhalf_e : (snap (t_e + 1)).Δ = (snap t_e).Δ / 2 := by
    rcases htr.step_Δ_cases t_e ht_e with h | ⟨hemp, _⟩
    · exact h
    · have hN_pos : (1 : ℝ) ≤ (r : ℝ) + (n : ℝ) := by exact_mod_cast hN
      have hpos : 0 < (snap t_e).fEnd e.1 e.2 := by nlinarith
      have hm : e ∈ orlinSupp (snap t_e).fEnd := mem_orlinSupp.mpr hpos
      rw [hemp] at hm; simp at hm
  -- Every edge `e' ∈ F_fin.erase e` has both endpoints in `S_a` or neither in `S_a`.
  have hsame_erase : ∀ e' ∈ F_fin.erase e,
      ((.inl e'.1 : Fin r ⊕ Fin n) ∈ S_a ↔ (.inr e'.2 : Fin r ⊕ Fin n) ∈ S_a) := by
    intro e' he'
    have hadj : (bipGraph (F_fin.erase e)).Adj (.inl e'.1) (.inr e'.2) :=
      bipGraph_adj_inl_inr.mpr he'
    simp only [S_a, mem_splitCompA]
    exact ⟨fun h => h.trans (SimpleGraph.Adj.reachable hadj),
      fun h => h.trans (SimpleGraph.Adj.reachable hadj.symm)⟩
  -- Step 1: At `t_e`, `S_a` is a union of supernodes of `F_C t_e`, giving `≤ 3 N Δ_{t_e+1}`.
  have hpre_bound : |orlinSetImb sd (snap t_e).fEnd S_a| ≤
      3 * (r + n : ℕ) * (snap (t_e + 1)).Δ := by
    have hsub_te : (snap t_e).F_C ⊆ F_fin.erase e := fun x hx =>
      Finset.mem_erase.mpr ⟨fun hEq => he_not (hEq ▸ hx), trace_FC_mono htr (by omega) le_rfl hx⟩
    have hunion_Sa : ∀ z ∈ bipComps (snap t_e).F_C, z ⊆ S_a ∨ Disjoint z S_a := by
      intro z hz
      rcases mem_bipComps.mp hz with ⟨v, rfl⟩
      by_cases hv : v ∈ S_a
      · left
        intro w hw
        exact mem_splitCompA.mpr ((mem_splitCompA.mp hv).trans
          (bipGraph_reachable_mono hsub_te (mem_bipComp.mp hw)))
      · right
        refine Finset.disjoint_left.mpr fun w hw hwS => hv ?_
        exact mem_splitCompA.mpr ((mem_splitCompA.mp hwS).trans
          (bipGraph_reachable_mono hsub_te (mem_bipComp.mp hw).symm))
    let Z_in := (bipComps (snap t_e).F_C).filter fun z => z ⊆ S_a
    have hSa_eq : S_a = Z_in.biUnion id := by
      ext v
      simp only [Finset.mem_biUnion, Z_in, Finset.mem_filter, id_eq]
      constructor
      · intro hv
        refine ⟨bipComp (snap t_e).F_C v, ⟨bipComp_mem_bipComps _ v, ?_⟩, mem_bipComp_self _ v⟩
        rcases hunion_Sa _ (bipComp_mem_bipComps (snap t_e).F_C v) with hsub | hdisj
        · exact hsub
        · exact absurd hv (Finset.disjoint_left.mp hdisj (mem_bipComp_self _ v))
      · rintro ⟨z, ⟨_, hsub⟩, hvz⟩; exact hsub hvz
    have hdisj_Z : Set.PairwiseDisjoint (Z_in : Set (Finset (Fin r ⊕ Fin n))) id :=
      fun z₁ h₁ z₂ h₂ hne =>
        bipComp_disjoint_of_ne (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne
    have hsum_Sa : orlinSetImb sd (snap t_e).fEnd S_a =
        ∑ z ∈ Z_in, orlinSetImb sd (snap t_e).fEnd z := by
      simp_rw [orlinSetImb_eq_sum]
      have hbi := Finset.sum_biUnion (s := Z_in) (t := id) (f := orlinVertImb sd (snap t_e).fEnd)
        hdisj_Z
      simpa [hSa_eq] using hbi
    rw [hsum_Sa]
    calc |∑ z ∈ Z_in, orlinSetImb sd (snap t_e).fEnd z|
      _ ≤ ∑ z ∈ Z_in, |orlinSetImb sd (snap t_e).fEnd z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ bipComps (snap t_e).F_C, |orlinSetImb sd (snap t_e).fEnd z| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
      _ = 2 * orlinPosExcess sd (snap t_e).F_C (snap t_e).fEnd := sum_abs_orlinSetImb_eq _ _ _
      _ ≤ 2 * ((3 / 4 : ℝ) * (r + n : ℕ) * (snap t_e).Δ) := by
          linarith [trace_posExcess_end_le htr (t := t_e) (by omega)]
      _ = 3 * (r + n : ℕ) * (snap (t_e + 1)).Δ := by rw [hhalf_e]; ring
  -- Step 2: Right after contracting at `t_e → t_e + 1`, `orlinSetImb ≥ 19 N Δ_{t_e+1}`.
  have hstart_ge : 19 * (r + n : ℕ) * (snap (t_e + 1)).Δ ≤
      orlinSetImb sd (snap (t_e + 1)).fStart S_a := by
    let D := (snap (t_e + 1)).F_C \ (snap t_e).F_C
    have hf_eq : (snap (t_e + 1)).fStart =
        fun a b => if (a, b) ∈ D then 0 else (snap t_e).fEnd a b := by
      funext a b; exact htr.step_fStart_eq t_e ht_e a b
    rw [hf_eq, setImb_zero_subset_eq]
    have hsum_D : ∑ e' ∈ D,
          ((if (.inl e'.1 : Fin r ⊕ Fin n) ∈ S_a then (snap t_e).fEnd e'.1 e'.2 else 0) -
           (if (.inr e'.2 : Fin r ⊕ Fin n) ∈ S_a then (snap t_e).fEnd e'.1 e'.2 else 0)) =
        (snap t_e).fEnd e.1 e.2 := by
      rw [← Finset.add_sum_erase _ _ he_diff]
      have ha_in : (.inl e.1 : Fin r ⊕ Fin n) ∈ S_a := mem_splitCompA_inl F_fin e
      have hb_not : (.inr e.2 : Fin r ⊕ Fin n) ∉ S_a := fun hm =>
        not_reachable_erase_of_isAcyclic hacyc_fin he (mem_splitCompA.mp hm)
      have hrest0 : ∑ e' ∈ D.erase e,
          ((if (.inl e'.1 : Fin r ⊕ Fin n) ∈ S_a then (snap t_e).fEnd e'.1 e'.2 else 0) -
           (if (.inr e'.2 : Fin r ⊕ Fin n) ∈ S_a then (snap t_e).fEnd e'.1 e'.2 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun e' he' => ?_
        have hne' := (Finset.mem_erase.mp he').1
        have hm' : e' ∈ F_fin.erase e := Finset.mem_erase.mpr
          ⟨hne', trace_FC_mono htr (by omega) le_rfl
            (Finset.mem_sdiff.mp (Finset.mem_erase.mp he').2).1⟩
        have hiff := hsame_erase e' hm'
        by_cases ha : (.inl e'.1 : Fin r ⊕ Fin n) ∈ S_a
        · simp [ha, hiff.mp ha]
        · have hb : (.inr e'.2 : Fin r ⊕ Fin n) ∉ S_a := fun hb => ha (hiff.mpr hb)
          simp [ha, hb]
      rw [hrest0, add_zero]
      simp [ha_in, hb_not]
    rw [hsum_D]
    have hneg : -(3 * (r + n : ℕ) * (snap (t_e + 1)).Δ) ≤ orlinSetImb sd (snap t_e).fEnd S_a :=
      (abs_le.mp hpre_bound).1
    have hth' : 22 * (r + n : ℕ) * (snap (t_e + 1)).Δ ≤ (snap t_e).fEnd e.1 e.2 := by
      simpa using hthresh
    linarith
  -- Step 3: For every `t` with `t_e + 1 ≤ t ≤ T`, `S_a` is straddled by at most one supernode
  -- `bipComp (snap t).F_C (.inl e.1)`, and contractions `t → t + 1` preserve `orlinSetImb S_a`.
  have hstrad_all : ∀ t, t_e + 1 ≤ t → t ≤ T →
      ∀ z ∈ bipComps (snap t).F_C, z ≠ bipComp (snap t).F_C (.inl e.1) →
        z ⊆ S_a ∨ Disjoint z S_a := by
    intro t ht1 ht2 z hz hne
    rcases mem_bipComps.mp hz with ⟨v, rfl⟩
    have hv_not : ¬(bipGraph (snap t).F_C).Reachable (.inl e.1) v := fun hr =>
      hne (bipComp_eq_iff.mpr hr).symm
    have hreach_erase : ∀ w, (bipGraph (snap t).F_C).Reachable v w →
        (bipGraph (F_fin.erase e)).Reachable v w := by
      intro w ⟨p⟩
      have hnot_e : s(.inl e.1, .inr e.2) ∉ p.edges := by
        intro hm
        -- If `p` uses edge `e`, then `v` is reachable from `.inl e.1` in `snap t`.
        have h_to_e : ∀ {u₁ u₂} (q : (bipGraph (snap t).F_C).Walk u₁ u₂),
            s(.inl e.1, .inr e.2) ∈ q.edges → (bipGraph (snap t).F_C).Reachable u₁ (.inl e.1) := by
          intro u₁ u₂ q
          induction q with
          | nil => intro h; simp at h
          | @cons x y z' hxy q' ih =>
            intro h
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
            rcases h with hEq | hmem
            · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact .rfl
              · exact SimpleGraph.Adj.reachable hxy
            · exact (SimpleGraph.Adj.reachable hxy).trans (ih hmem)
        exact hv_not (h_to_e p hm).symm
      refine ⟨p.transfer (bipGraph (F_fin.erase e)) fun e' he' => ?_⟩
      have hadj_t := p.edges_subset_edgeSet he'
      induction e' using Sym2.ind with
      | _ u₁ u₂ =>
        simp only [SimpleGraph.mem_edgeSet] at hadj_t ⊢
        rw [bipGraph_adj_iff_mem] at hadj_t
        rcases hadj_t with ⟨a', b', rfl, rfl, hm'⟩ | ⟨a', b', rfl, rfl, hm'⟩
        · refine bipGraph_adj_inl_inr.mpr (Finset.mem_erase.mpr ⟨?_,
            trace_FC_mono htr ht2 le_rfl hm'⟩)
          rintro rfl; exact hnot_e he'
        · refine bipGraph_adj_inr_inl.mpr (Finset.mem_erase.mpr ⟨?_,
            trace_FC_mono htr ht2 le_rfl hm'⟩)
          rintro rfl; exact hnot_e (by simpa [Sym2.eq_swap] using he')
    by_cases hv : v ∈ S_a
    · left; intro w hw
      exact mem_splitCompA.mpr ((mem_splitCompA.mp hv).trans (hreach_erase w (mem_bipComp.mp hw)))
    · right; refine Finset.disjoint_left.mpr fun w hw hwS => hv ?_
      exact mem_splitCompA.mpr
        ((mem_splitCompA.mp hwS).trans (hreach_erase w (mem_bipComp.mp hw)).symm)
  have hstep_pres : ∀ t, t_e + 1 ≤ t → t < T →
      orlinSetImb sd (snap (t + 1)).fStart S_a = orlinSetImb sd (snap t).fEnd S_a := by
    intro t ht1 ht2
    let D := (snap (t + 1)).F_C \ (snap t).F_C
    have hf_eq : (snap (t + 1)).fStart =
        fun a b => if (a, b) ∈ D then 0 else (snap t).fEnd a b := by
      funext a b; exact htr.step_fStart_eq t ht2 a b
    rw [hf_eq, setImb_zero_subset_eq]
    have h0 : ∑ e' ∈ D,
          ((if (.inl e'.1 : Fin r ⊕ Fin n) ∈ S_a then (snap t).fEnd e'.1 e'.2 else 0) -
           (if (.inr e'.2 : Fin r ⊕ Fin n) ∈ S_a then (snap t).fEnd e'.1 e'.2 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun e' he' => ?_
      have he_in_t : e ∈ (snap t).F_C := trace_FC_mono htr ht1 (by omega) he_in
      have hne' : e' ≠ e := fun hEq => (Finset.mem_sdiff.mp he').2 (hEq ▸ he_in_t)
      have hm' : e' ∈ F_fin.erase e := Finset.mem_erase.mpr
        ⟨hne', trace_FC_mono htr (by omega) le_rfl (Finset.mem_sdiff.mp he').1⟩
      have hiff := hsame_erase e' hm'
      by_cases ha : (.inl e'.1 : Fin r ⊕ Fin n) ∈ S_a
      · simp [ha, hiff.mp ha]
      · have hb : (.inr e'.2 : Fin r ⊕ Fin n) ∉ S_a := fun hb => ha (hiff.mpr hb)
        simp [ha, hb]
    rw [h0, add_zero]
  -- Step 4: Geometric sum over `j = 0 .. T - (t_e + 1)` gives total drop `< 18 N Δ_{t_e + 1}`!
  have hgeom : ∀ k : ℕ, t_e + 1 + k ≤ T →
      orlinSetImb sd (snap (t_e + 1)).fStart S_a -
        orlinSetImb sd (snap (t_e + 1 + k)).fEnd S_a ≤
      18 * (r + n : ℕ) * (snap (t_e + 1)).Δ * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro hle
      have hcut := validAugSeq_cut_bound hΔ_e S_a (bipComp (snap (t_e + 1)).F_C (.inl e.1))
        (hstrad_all (t_e + 1) le_rfl (by omega)) (htr.aug_seq (t_e + 1) (by omega))
      have haugs : ((snap (t_e + 1)).paths.length : ℝ) ≤ 3 * (r + n : ℕ) := by
        exact_mod_cast trace_scale_augs_le htr hN (t := t_e + 1) (by omega)
      have h1 : orlinSetImb sd (snap (t_e + 1)).fStart S_a -
          orlinSetImb sd (snap (t_e + 1)).fEnd S_a ≤
          ((snap (t_e + 1)).paths.length : ℝ) * (3 * (snap (t_e + 1)).Δ) := by
        linarith [(abs_le.mp hcut).1]
      have h2 : ((snap (t_e + 1)).paths.length : ℝ) * (3 * (snap (t_e + 1)).Δ) ≤
          9 * (r + n : ℕ) * (snap (t_e + 1)).Δ := by nlinarith
      simp only [Nat.add_zero]
      linarith
    | succ k ih =>
      intro hle
      have hih := ih (by omega)
      set t := t_e + 1 + (k + 1)
      have hΔt := htr.pos_Δ t hle
      have hcut := validAugSeq_cut_bound hΔt S_a (bipComp (snap t).F_C (.inl e.1))
        (hstrad_all t (by omega) hle) (htr.aug_seq t hle)
      have haugs : ((snap t).paths.length : ℝ) ≤ 3 * (r + n : ℕ) := by
        exact_mod_cast trace_scale_augs_le htr hN (t := t) hle
      have hstep := hstep_pres (t_e + 1 + k) (by omega) (by omega)
      have hΔ_pow := trace_Δ_pow_le htr (t := t_e + 1) (k := k + 1) hle
      have hdrop_t : orlinSetImb sd (snap (t_e + 1 + k)).fEnd S_a -
          orlinSetImb sd (snap t).fEnd S_a ≤ 9 * (r + n : ℕ) * (snap t).Δ := by
        have h1 : orlinSetImb sd (snap t).fStart S_a - orlinSetImb sd (snap t).fEnd S_a ≤
            ((snap t).paths.length : ℝ) * (3 * (snap t).Δ) := by linarith [(abs_le.mp hcut).1]
        have h2 : ((snap t).paths.length : ℝ) * (3 * (snap t).Δ) ≤
            9 * (r + n : ℕ) * (snap t).Δ := by nlinarith
        have hst : orlinSetImb sd (snap t).fStart S_a =
            orlinSetImb sd (snap (t_e + 1 + k)).fEnd S_a := by
          simpa [t, Nat.add_assoc] using hstep
        linarith
      have hpow_eq : (snap (t_e + 1)).Δ / (2 : ℝ) ^ (k + 1) =
          (snap (t_e + 1)).Δ * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      have hdrop_pow : 9 * (r + n : ℕ) * (snap t).Δ ≤
          9 * (r + n : ℕ) * ((snap (t_e + 1)).Δ * (1 / 2 : ℝ) ^ (k + 1)) := by
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_left hΔ_pow (by positivity)
      have halg : 18 * (r + n : ℕ) * (snap (t_e + 1)).Δ * (1 - (1 / 2 : ℝ) ^ (k + 1)) +
          9 * (r + n : ℕ) * ((snap (t_e + 1)).Δ * (1 / 2 : ℝ) ^ (k + 1)) =
          18 * (r + n : ℕ) * (snap (t_e + 1)).Δ * (1 - (1 / 2 : ℝ) ^ (k + 2)) := by
        rw [pow_succ]; ring
      linarith
  have hfinal := hgeom (T - (t_e + 1)) (by omega)
  rw [show t_e + 1 + (T - (t_e + 1)) = T by omega] at hfinal
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (T - (t_e + 1) + 1) := by positivity
  have hN_pos : (1 : ℝ) ≤ (r + n : ℕ) := by exact_mod_cast hN
  have hbase_pos : 0 < 18 * (r + n : ℕ) * (snap (t_e + 1)).Δ := by positivity
  have hlt1 : 18 * (r + n : ℕ) * (snap (t_e + 1)).Δ * (1 - (1 / 2 : ℝ) ^ (T - (t_e + 1) + 1)) <
      18 * (r + n : ℕ) * (snap (t_e + 1)).Δ := by nlinarith
  linarith

/-- **Optimal Transport Extraction at Trace Termination**:
When phase `T` ends with zero excess (`orlinPosExcess = 0`), `recoverTransportMap` extracts a
provably optimal real-valued transportation map `τ : TransportMap sd`. -/
theorem orlin_trace_optimal_transport {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T) (hN : 1 ≤ r + n)
    (hdone : orlinPosExcess sd (snap T).F_C (snap T).fEnd = 0) :
    ∃ τ : TransportMap sd, IsOptimalTransportMap c τ := by
  have hacyc : (bipGraph (snap T).F_C).IsAcyclic :=
    isAcyclic_bipGraph_mono Finset.subset_union_left (htr.acyc_end T le_rfl)
  have hbal : ∀ z ∈ bipComps (snap T).F_C, orlinSetImb sd (snap T).fEnd z = 0 :=
    (orlinPosExcess_eq_zero_iff sd (snap T).F_C (snap T).fEnd).mp hdone
  have hcut_nn : ∀ e ∈ (snap T).F_C,
      0 ≤ orlinSetImb sd (snap T).fEnd (splitCompA (snap T).F_C e) := fun e he =>
    le_of_lt (orlin_final_cut_pos htr hN he)
  exact ⟨recoverTransportMap hacyc (htr.nn_end T le_rfl) (htr.zero_C_end T le_rfl) hbal hcut_nn,
    isOptimalTransportMap_recoverTransportMap hacyc (htr.nn_end T le_rfl)
      (htr.zero_C_end T le_rfl) hbal hcut_nn (htr.opt_end T le_rfl)⟩

end

end Papers.arxiv_1903_09358
