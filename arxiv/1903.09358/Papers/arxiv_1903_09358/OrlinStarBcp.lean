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

public import Papers.arxiv_1903_09358.OrlinSearchCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Star-BCP Hungarian Search and Rewind for Orlin's Algorithm (Section 4.2, Lemma 4.2)

Implements the star-partitioned multi-BCP data structure (`Fin (r + 3)` instances: isolated active
deficits, multi-degree demand nodes `bipMulti F`, pooled light stars `B_<⋆`, and individual heavy
stars `B_a⋆` with `O(1)` lazy shift `heavyShift a`), the Hungarian search `starSearch` with
priority relaxation of `F = F_C ∪ orlinSupp f`, and the rewind mechanism (`main.tex:1217-1288`).

## Main definitions

* `idxIso`, `idxMulti`, `idxLight`, `idxHeavy`: the `r + 3` BCP indices in `Fin (r + 3)`.
* `starThresh`: heavy/light threshold `Nat.sqrt n + 1`.
* `StarBcpAligned`: alignment invariant of all `r + 3` BCP structures between augmentations.
* `runMultiOps`, `applyMultiOps`, `queryMultiIdxs`: batched multi-BCP update and query combinators.
* `starSearch`: Hungarian search + rewind returning an acyclic augmenting path and updated duals.

## Main results

* `costHoare_starSearch`: exact `CostHoare` specification of `starSearch` (`≤ r + 1` steps,
  `≤ starSearchBcpBudget r n` BCP ops, preserves `OrlinStateInv` and `StarBcpAligned`).
* `lemma_orlin_search_time` (**Lemma 4.2**, `main.tex:1285-1288`): when `r ≤ Nat.sqrt n`,
  `starSearch` terminates within `r + 1` steps and takes `O(r * √n * B)` time.
-/

namespace Papers.arxiv_1903_09358

open Cslib.DataStructure

public section

variable {r n : ℕ}

/-! ### Multi-BCP Index Layout and Batch Combinators -/

/-- BCP index `0`: isolated alive deficit vertices (`deg_F b = 0`). -/
@[expose] def idxIso (r : ℕ) : Fin (r + 3) := ⟨0, by omega⟩

/-- BCP index `1`: multi-degree demand vertices `bipMulti F` (`deg_F b ≥ 2`, card `≤ r`). -/
@[expose] def idxMulti (r : ℕ) : Fin (r + 3) := ⟨1, by omega⟩

/-- BCP index `2`: pooled light stars `⋃_{a light} bipStarOf F a`. -/
@[expose] def idxLight (r : ℕ) : Fin (r + 3) := ⟨2, by omega⟩

/-- BCP index `3 + a`: individual heavy star `bipStarOf F a`. -/
@[expose] def idxHeavy (a : Fin r) : Fin (r + 3) := ⟨3 + a.1, by omega⟩

@[simp] theorem idxHeavy_val (a : Fin r) : (idxHeavy a).1 = 3 + a.1 := rfl

theorem idxIso_ne_idxMulti : idxIso r ≠ idxMulti r := by simp [idxIso, idxMulti]
theorem idxIso_ne_idxLight : idxIso r ≠ idxLight r := by simp [idxIso, idxLight]
theorem idxMulti_ne_idxLight : idxMulti r ≠ idxLight r := by simp [idxMulti, idxLight]
theorem idxIso_ne_idxHeavy (a : Fin r) : idxIso r ≠ idxHeavy a := by
  intro h; have : 0 = 3 + a.1 := congrArg Fin.val h; omega
theorem idxMulti_ne_idxHeavy (a : Fin r) : idxMulti r ≠ idxHeavy a := by
  intro h; have : 1 = 3 + a.1 := congrArg Fin.val h; omega
theorem idxLight_ne_idxHeavy (a : Fin r) : idxLight r ≠ idxHeavy a := by
  intro h; have : 2 = 3 + a.1 := congrArg Fin.val h; omega
theorem idxHeavy_injective : Function.Injective (idxHeavy (r := r)) := by
  intro a₁ a₂ h; apply Fin.ext; have : 3 + a₁.1 = 3 + a₂.1 := congrArg Fin.val h; omega

/-- Heavy/light star threshold `s = Nat.sqrt n + 1` (`main.tex:1246-1253`). -/
@[expose] def starThresh (n : ℕ) : ℕ := Nat.sqrt n + 1

theorem starThresh_eq (n : ℕ) : starThresh n = Nat.sqrt n + 1 := rfl

/-- Execute a list of indexed BCP operations on `multiBcpSpec (Fin (r + 3)) c`. -/
noncomputable def runMultiOps {c : Fin r × Fin n → ℝ} :
    List (Fin (r + 3) × BcpOp r n) → (multiBcpSpec (Fin (r + 3)) c).Client Unit
  | [] => pure ()
  | (idx, op) :: rest => do
    let _ ← bcpCall idx op
    runMultiOps rest

/-- Pure state effect of `runMultiOps`. -/
noncomputable def applyMultiOps (c : Fin r × Fin n → ℝ)
    (ops : List (Fin (r + 3) × BcpOp r n)) (s : Fin (r + 3) → BcpState r n) :
    Fin (r + 3) → BcpState r n :=
  ops.foldl (fun st p => Function.update st p.1 (bcpStep c (st p.1) p.2).1) s

@[simp]
theorem applyMultiOps_nil (c : Fin r × Fin n → ℝ) (s : Fin (r + 3) → BcpState r n) :
    applyMultiOps c [] s = s := by
  unfold applyMultiOps; rfl

@[simp]
theorem applyMultiOps_cons (c : Fin r × Fin n → ℝ) (p : Fin (r + 3) × BcpOp r n)
    (ops : List (Fin (r + 3) × BcpOp r n)) (s : Fin (r + 3) → BcpState r n) :
    applyMultiOps c (p :: ops) s =
      applyMultiOps c ops (Function.update s p.1 (bcpStep c (s p.1) p.2).1) := by
  unfold applyMultiOps; rfl

theorem applyMultiOps_append (c : Fin r × Fin n → ℝ)
    (ops₁ ops₂ : List (Fin (r + 3) × BcpOp r n)) (s : Fin (r + 3) → BcpState r n) :
    applyMultiOps c (ops₁ ++ ops₂) s = applyMultiOps c ops₂ (applyMultiOps c ops₁ s) := by
  unfold applyMultiOps; exact List.foldl_append

theorem costHoare_runMultiOps {c : Fin r × Fin n → ℝ}
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (ops : List (Fin (r + 3) × BcpOp r n)) (s₀ : Fin (r + 3) → BcpState r n),
      (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (runMultiOps ops) (fun _ s => s = applyMultiOps c ops s₀) (fun _ => B * ops.length)
  | [], s₀ => StateTransitionSpec.CostHoare.pure () fun _ h => by simp [h]
  | (idx, op) :: rest, s₀ => by
    unfold runMultiOps
    let s₁ := Function.update s₀ idx (bcpStep c (s₀ idx) op).1
    have h1 : (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (bcpCall idx op) (fun _ s => s = s₁) (fun _ => B) :=
      costHoare_bcpCall bcpCharge hB idx op fun s hs => by subst hs; rfl
    have h2 := costHoare_runMultiOps (c := c) bcpCharge hB rest s₁
    exact h1.bind (fun _ => h2) fun _ _ _ _ _ => by
      simp only [List.length_cons]
      ring_nf; omega

/-- Helper: `applyMultiOps` leaves any index not mentioned in `ops` untouched. -/
theorem applyMultiOps_of_not_mem (c : Fin r × Fin n → ℝ)
    (ops : List (Fin (r + 3) × BcpOp r n)) (s : Fin (r + 3) → BcpState r n)
    (idx : Fin (r + 3)) (hnot : ∀ p ∈ ops, p.1 ≠ idx) :
    applyMultiOps c ops s idx = s idx := by
  induction ops generalizing s with
  | nil => simp
  | cons p rest ih =>
    rw [applyMultiOps_cons, ih _ fun q hq => hnot q (List.mem_cons_of_mem _ hq)]
    exact Function.update_of_ne (hnot p List.mem_cons_self).symm _ _

/-- Pure effect of inserting a list of `a`-elements into a single BCP index `idx`. -/
theorem applyMultiOps_insertA_same (c : Fin r × Fin n → ℝ) (idx : Fin (r + 3))
    (as : List (Fin r)) (w : Fin r → ℝ) (s : Fin (r + 3) → BcpState r n) :
    let st' := applyMultiOps c (as.map fun a => (idx, BcpOp.insertA a (w a))) s idx
    st'.activeA = (s idx).activeA ∪ as.toFinset ∧
    st'.activeB = (s idx).activeB ∧
    st'.weightB = (s idx).weightB ∧
    (∀ a ∈ as, st'.weightA a = w a) ∧
    (∀ a, a ∉ as → st'.weightA a = (s idx).weightA a) := by
  induction as generalizing s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, applyMultiOps_cons]
    let s₁ := Function.update s idx (bcpStep c (s idx) (.insertA a (w a))).1
    obtain ⟨hA, hB, hwB, hwA_in, hwA_out⟩ := ih s₁
    have hs1 : s₁ idx = { s idx with
        activeA := insert a (s idx).activeA,
        weightA := Function.update (s idx).weightA a (w a) } := by
      simp [s₁]
    refine ⟨?_, by rw [hB, hs1], by rw [hwB, hs1], ?_, ?_⟩
    · rw [hA, hs1]; ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
        List.mem_cons]; tauto
    · intro x hx
      by_cases hxr : x ∈ rest
      · exact hwA_in x hxr
      · have hxa : x = a := by
          rcases List.mem_cons.mp hx with rfl | hm
          · rfl
          · exact absurd hm hxr
        subst hxa
        rw [hwA_out x hxr, hs1]
        simp
    · intro x hx
      simp only [List.mem_cons, not_or] at hx
      rw [hwA_out x hx.2, hs1]
      exact Function.update_of_ne hx.1 _ _

/-- Pure effect of deleting a list of `a`-elements from a single BCP index `idx`. -/
theorem applyMultiOps_deleteA_same (c : Fin r × Fin n → ℝ) (idx : Fin (r + 3))
    (as : List (Fin r)) (s : Fin (r + 3) → BcpState r n) :
    let st' := applyMultiOps c (as.map fun a => (idx, BcpOp.deleteA a)) s idx
    st'.activeA = (s idx).activeA \ as.toFinset ∧
    st'.activeB = (s idx).activeB ∧
    st'.weightB = (s idx).weightB := by
  induction as generalizing s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, applyMultiOps_cons]
    let s₁ := Function.update s idx (bcpStep c (s idx) (.deleteA a)).1
    obtain ⟨hA, hB, hwB⟩ := ih s₁
    have hs1 : s₁ idx = { s idx with activeA := (s idx).activeA.erase a } := by simp [s₁]
    refine ⟨?_, by rw [hB, hs1], by rw [hwB, hs1]⟩
    rw [hA, hs1]; ext x; simp; tauto

/-- Pure effect of inserting a list of `b`-elements into a single BCP index `idx`. -/
theorem applyMultiOps_insertB_same (c : Fin r × Fin n → ℝ) (idx : Fin (r + 3))
    (bs : List (Fin n)) (w : Fin n → ℝ) (s : Fin (r + 3) → BcpState r n) :
    let st' := applyMultiOps c (bs.map fun b => (idx, BcpOp.insertB b (w b))) s idx
    st'.activeA = (s idx).activeA ∧
    st'.weightA = (s idx).weightA ∧
    st'.activeB = (s idx).activeB ∪ bs.toFinset ∧
    (∀ b ∈ bs, st'.weightB b = w b) ∧
    (∀ b, b ∉ bs → st'.weightB b = (s idx).weightB b) := by
  induction bs generalizing s with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, applyMultiOps_cons]
    let s₁ := Function.update s idx (bcpStep c (s idx) (.insertB b (w b))).1
    obtain ⟨hA, hwA, hB, hwB_in, hwB_out⟩ := ih s₁
    have hs1 : s₁ idx = { s idx with
        activeB := insert b (s idx).activeB,
        weightB := Function.update (s idx).weightB b (w b) } := by
      simp [s₁]
    refine ⟨by rw [hA, hs1], by rw [hwA, hs1], ?_, ?_, ?_⟩
    · rw [hB, hs1]; ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
        List.mem_cons]; tauto
    · intro x hx
      by_cases hxr : x ∈ rest
      · exact hwB_in x hxr
      · have hxb : x = b := by
          rcases List.mem_cons.mp hx with rfl | hm
          · rfl
          · exact absurd hm hxr
        subst hxb
        rw [hwB_out x hxr, hs1]
        simp
    · intro x hx
      simp only [List.mem_cons, not_or] at hx
      rw [hwB_out x hx.2, hs1]
      exact Function.update_of_ne hx.1 _ _

/-- Pure effect of deleting a list of `b`-elements from a single BCP index `idx`. -/
theorem applyMultiOps_deleteB_same (c : Fin r × Fin n → ℝ) (idx : Fin (r + 3))
    (bs : List (Fin n)) (s : Fin (r + 3) → BcpState r n) :
    let st' := applyMultiOps c (bs.map fun b => (idx, BcpOp.deleteB b)) s idx
    st'.activeA = (s idx).activeA ∧
    st'.weightA = (s idx).weightA ∧
    st'.activeB = (s idx).activeB \ bs.toFinset ∧
    st'.weightB = (s idx).weightB := by
  induction bs generalizing s with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, applyMultiOps_cons]
    let s₁ := Function.update s idx (bcpStep c (s idx) (.deleteB b)).1
    obtain ⟨hA, hwA, hB, hwB⟩ := ih s₁
    have hs1 : s₁ idx = { s idx with activeB := (s idx).activeB.erase b } := by simp [s₁]
    refine ⟨by rw [hA, hs1], by rw [hwA, hs1], ?_, by rw [hwB, hs1]⟩
    rw [hB, hs1]; ext x; simp; tauto

/-- Query a list of BCP indices and pick the pair minimizing `c (a, b) - πA a + πB b`. -/
noncomputable def queryMultiIdxs (c : Fin r × Fin n → ℝ) (πA : Fin r → ℝ) (πB : Fin n → ℝ) :
    List (Fin (r + 3)) → (multiBcpSpec (Fin (r + 3)) c).Client (Option (Fin r × Fin n))
  | [] => pure none
  | idx :: rest => do
    let res ← bcpCall idx .query
    let tail ← queryMultiIdxs c πA πB rest
    pure (match res, tail with
      | none, t => t
      | some p, none => some p
      | some p₁, some p₂ =>
        have := Classical.dec (c p₁ - πA p₁.1 + πB p₁.2 ≤ c p₂ - πA p₂.1 + πB p₂.2)
        if c p₁ - πA p₁.1 + πB p₁.2 ≤ c p₂ - πA p₂.1 + πB p₂.2 then some p₁ else some p₂)

/-- `CostHoare` rule for `queryMultiIdxs`: preserves all BCP states, costs `B * idxs.length`, and
returns a global minimum of `c (a, b) - πA a + πB b` whenever each queried BCP agrees with
`(πA, πB)` up to a per-instance additive offset. -/
theorem costHoare_queryMultiIdxs {c : Fin r × Fin n → ℝ} (πA : Fin r → ℝ) (πB : Fin n → ℝ)
    (bcpCharge : Fin (r + 3) → BcpState r n → BcpOp r n → ℕ) {B : ℕ}
    (hB : ∀ idx s op, bcpCharge idx s op ≤ B) :
    ∀ (idxs : List (Fin (r + 3))) (s₀ : Fin (r + 3) → BcpState r n),
      (∀ idx ∈ idxs, ∃ off : ℝ, ∀ a ∈ (s₀ idx).activeA, ∀ b ∈ (s₀ idx).activeB,
        c (a, b) - πA a + πB b = bcpPairCost c (s₀ idx).weightA (s₀ idx).weightB a b + off) →
      (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (queryMultiIdxs c πA πB idxs)
        (fun res s => s = s₀ ∧
          match res with
          | none => ∀ idx ∈ idxs, (s₀ idx).activeA = ∅ ∨ (s₀ idx).activeB = ∅
          | some p =>
            (∃ idx ∈ idxs, p.1 ∈ (s₀ idx).activeA ∧ p.2 ∈ (s₀ idx).activeB) ∧
            ∀ idx ∈ idxs, ∀ a ∈ (s₀ idx).activeA, ∀ b ∈ (s₀ idx).activeB,
              c p - πA p.1 + πB p.2 ≤ c (a, b) - πA a + πB b)
        (fun _ => B * idxs.length)
  | [], s₀, _ =>
    StateTransitionSpec.CostHoare.pure none fun _ hs => ⟨hs, fun _ h => by simp at h⟩
  | idx :: rest, s₀, hoff => by
    unfold queryMultiIdxs
    have h1 : (multiBcpSpec (Fin (r + 3)) c).CostHoare (multiBcpCharge bcpCharge) (· = s₀)
        (bcpCall idx .query) (fun res s => s = s₀ ∧ res = bcpQuery c (s₀ idx)) (fun _ => B) :=
      costHoare_bcpCall bcpCharge hB idx .query fun s hs => by
        subst hs; exact ⟨by simp, by rw [bcpStep_query]⟩
    have h2 := costHoare_queryMultiIdxs (c := c) πA πB bcpCharge hB rest s₀
      fun j hj => hoff j (List.mem_cons_of_mem _ hj)
    refine h1.bind (next := fun _ _ => B * rest.length) (fun res => ?_) fun _ _ _ _ _ => by
      simp only [List.length_cons, Nat.mul_succ]; omega
    refine (costHoare_and_left (Q := res = bcpQuery c (s₀ idx)) fun hres =>
      h2.bind (fun tail => StateTransitionSpec.CostHoare.pure _ fun s ⟨hs, htail⟩ => by
        refine ⟨hs, ?_⟩
        obtain ⟨off, hoff_idx⟩ := hoff idx List.mem_cons_self
        cases hq : res with
        | none =>
          have hnone : (s₀ idx).activeA = ∅ ∨ (s₀ idx).activeB = ∅ :=
            (bcpQuery_eq_none_iff c (s₀ idx)).mp (hq ▸ hres.symm)
          cases tail with
          | none =>
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hjr
            · exact hnone
            · exact htail j hjr
          | some p₂ =>
            obtain ⟨⟨j₂, hj₂, hp₂A, hp₂B⟩, hmin₂⟩ := htail
            refine ⟨⟨j₂, List.mem_cons_of_mem _ hj₂, hp₂A, hp₂B⟩, fun j hj a ha b hb => ?_⟩
            rcases List.mem_cons.mp hj with rfl | hjr
            · rcases hnone with hA | hB
              · simp [hA] at ha
              · simp [hB] at hb
            · exact hmin₂ j hjr a ha b hb
        | some p₁ =>
          have hp₁_mem := bcpQuery_some_mem (hq ▸ hres.symm)
          have hp₁_min : ∀ a ∈ (s₀ idx).activeA, ∀ b ∈ (s₀ idx).activeB,
              c p₁ - πA p₁.1 + πB p₁.2 ≤ c (a, b) - πA a + πB b := fun a ha b hb => by
            rw [hoff_idx p₁.1 hp₁_mem.1 p₁.2 hp₁_mem.2, hoff_idx a ha b hb]
            linarith [bcpQuery_some_min (hq ▸ hres.symm) ha hb]
          cases tail with
          | none =>
            refine ⟨⟨idx, List.mem_cons_self, hp₁_mem.1, hp₁_mem.2⟩, fun j hj a ha b hb => ?_⟩
            rcases List.mem_cons.mp hj with rfl | hjr
            · exact hp₁_min a ha b hb
            · rcases htail j hjr with hA | hB
              · simp [hA] at ha
              · simp [hB] at hb
          | some p₂ =>
            obtain ⟨⟨j₂, hj₂, hp₂A, hp₂B⟩, hmin₂⟩ := htail
            dsimp only
            split_ifs with hle
            · refine ⟨⟨idx, List.mem_cons_self, hp₁_mem.1, hp₁_mem.2⟩, fun j hj a ha b hb => ?_⟩
              rcases List.mem_cons.mp hj with rfl | hjr
              · exact hp₁_min a ha b hb
              · exact hle.trans (hmin₂ j hjr a ha b hb)
            · refine ⟨⟨j₂, List.mem_cons_of_mem _ hj₂, hp₂A, hp₂B⟩, fun j hj a ha b hb => ?_⟩
              rcases List.mem_cons.mp hj with rfl | hjr
              · exact (le_of_not_ge hle).trans (hp₁_min a ha b hb)
              · exact hmin₂ j hjr a ha b hb)
      fun _ _ _ _ _ => le_rfl).consequence (fun s ⟨hs, hres⟩ => ⟨hres, hs⟩)
      (fun _ _ ⟨_, h⟩ => h) (fun _ _ => le_rfl)

/-! ### Star-BCP Alignment Invariants (Between and During Searches) -/

/-- Alignment of the `r + 3` BCP data structures between augmentations (`activeA = ∅` everywhere,
`orlinAliveB sd Δ` partitioned across `idxIso`, `idxMulti`, `idxLight`, and heavy `idxHeavy a`). -/
structure StarBcpAligned (sd : SupplyDemand (Fin r) (Fin n)) (F : Finset (Fin r × Fin n))
    (πB : Fin n → ℝ) (Δ : ℝ) (isHeavy : Fin r → Bool) (heavyShift : Fin r → ℝ)
    (st : Fin (r + 3) → BcpState r n) : Prop where
  all_A_empty : ∀ idx : Fin (r + 3), (st idx).activeA = ∅
  iso_B : (st (idxIso r)).activeB = (orlinAliveB sd Δ).filter fun b => bipDegB F b = 0
  iso_wB : ∀ b ∈ (st (idxIso r)).activeB, (st (idxIso r)).weightB b = πB b
  multi_B : (st (idxMulti r)).activeB = bipMulti F
  multi_wB : ∀ b ∈ (st (idxMulti r)).activeB, (st (idxMulti r)).weightB b = πB b
  light_B : (st (idxLight r)).activeB = (bipStarAll F).filter fun b =>
    ∃ a : Fin r, isHeavy a = false ∧ b ∈ bipStarOf F a
  light_wB : ∀ b ∈ (st (idxLight r)).activeB, (st (idxLight r)).weightB b = πB b
  heavy_B : ∀ a : Fin r, (st (idxHeavy a)).activeB = if isHeavy a then bipStarOf F a else ∅
  heavy_wB : ∀ a : Fin r, ∀ b ∈ (st (idxHeavy a)).activeB,
    (st (idxHeavy a)).weightB b + heavyShift a = πB b
  heavy_lb : ∀ a : Fin r, isHeavy a = true → starThresh n ≤ (bipStarOf F a).card
  light_ub : ∀ a : Fin r, isHeavy a = false → (bipStarOf F a).card ≤ 2 * starThresh n

/-- Alignment of the `r + 3` BCP structures during a Hungarian search at visited set `X`,
base potentials `(πA₀, πB₀)`, cumulative dual shift `shift`, and entry-shift map `entryShift`. -/
structure StarSearchBcpAligned (sd : SupplyDemand (Fin r) (Fin n)) (F : Finset (Fin r × Fin n))
    (X : Finset (Fin r ⊕ Fin n)) (πA₀ : Fin r → ℝ) (πB₀ : Fin n → ℝ) (Δ : ℝ)
    (isHeavy : Fin r → Bool) (heavyShift : Fin r → ℝ)
    (shift : ℝ) (entryShift : Fin r ⊕ Fin n → ℝ)
    (st : Fin (r + 3) → BcpState r n) : Prop where
  entry_comp : ∀ u ∈ X, ∀ v, (bipGraph F).Adj u v → entryShift v = entryShift u
  active_A : ∀ idx : Fin (r + 3),
    (st idx).activeA =
      if idx = idxIso r ∨ idx = idxMulti r ∨ idx = idxLight r ∨
          ∃ a : Fin r, isHeavy a = true ∧ idx = idxHeavy a
      then searchXA X else ∅
  active_wA : ∀ idx : Fin (r + 3), ∀ a ∈ (st idx).activeA,
    (st idx).weightA a = πA₀ a - entryShift (.inl a)
  iso_B : (st (idxIso r)).activeB = (orlinAliveB sd Δ).filter fun b => bipDegB F b = 0
  iso_wB : ∀ b ∈ (st (idxIso r)).activeB, (st (idxIso r)).weightB b = πB₀ b
  multi_B : (st (idxMulti r)).activeB = bipMulti F \ searchXB X
  multi_wB : ∀ b ∈ (st (idxMulti r)).activeB, (st (idxMulti r)).weightB b = πB₀ b
  light_B : (st (idxLight r)).activeB = (bipStarAll F).filter fun b =>
    ∃ a : Fin r, isHeavy a = false ∧ a ∉ searchXA X ∧ b ∈ bipStarOf F a
  light_wB : ∀ b ∈ (st (idxLight r)).activeB, (st (idxLight r)).weightB b = πB₀ b
  heavy_B : ∀ a : Fin r, (st (idxHeavy a)).activeB = if isHeavy a then bipStarOf F a else ∅
  heavy_wB : ∀ a : Fin r, ∀ b ∈ (st (idxHeavy a)).activeB,
    (st (idxHeavy a)).weightB b + heavyShift a = πB₀ b
  heavy_lb : ∀ a : Fin r, isHeavy a = true → starThresh n ≤ (bipStarOf F a).card
  light_ub : ∀ a : Fin r, isHeavy a = false → (bipStarOf F a).card ≤ 2 * starThresh n

/-- Active BCP indices holding `searchXA X`: `idxIso`, `idxMulti`, `idxLight`, and heavy stars. -/
def activeStarIdxs (isHeavy : Fin r → Bool) : List (Fin (r + 3)) :=
  [idxIso r, idxMulti r, idxLight r] ++
    ((List.finRange r).filter fun a => isHeavy a).map idxHeavy

theorem mem_activeStarIdxs {isHeavy : Fin r → Bool} {idx : Fin (r + 3)} :
    idx ∈ activeStarIdxs isHeavy ↔
      idx = idxIso r ∨ idx = idxMulti r ∨ idx = idxLight r ∨
      ∃ a : Fin r, isHeavy a = true ∧ idx = idxHeavy a := by
  unfold activeStarIdxs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ((h | h | h) | ⟨a, ha, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩))
  · rintro (h | h | h | ⟨a, ha, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr ⟨a, ha, rfl⟩

theorem length_activeStarIdxs_le (isHeavy : Fin r → Bool) :
    (activeStarIdxs isHeavy).length ≤ r + 3 := by
  unfold activeStarIdxs
  have h1 : ((List.finRange r).filter fun a => isHeavy a).length ≤ r := by
    calc ((List.finRange r).filter fun a => isHeavy a).length
      _ ≤ (List.finRange r).length := List.length_filter_le _ _
      _ = r := List.length_finRange
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

/-- Queried BCP indices at visited `A`-set `XA`: `idxIso`, `idxMulti`, `idxLight`, and heavy stars
whose `a ∉ XA`. -/
def queryStarIdxs (isHeavy : Fin r → Bool) (XA : Finset (Fin r)) : List (Fin (r + 3)) :=
  [idxIso r, idxMulti r, idxLight r] ++
    ((List.finRange r).filter fun a => isHeavy a && decide (a ∉ XA)).map idxHeavy

theorem mem_queryStarIdxs {isHeavy : Fin r → Bool} {XA : Finset (Fin r)} {idx : Fin (r + 3)} :
    idx ∈ queryStarIdxs isHeavy XA ↔
      idx = idxIso r ∨ idx = idxMulti r ∨ idx = idxLight r ∨
      ∃ a : Fin r, isHeavy a = true ∧ a ∉ XA ∧ idx = idxHeavy a := by
  unfold queryStarIdxs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((h | h | h) | ⟨a, ⟨ha, hna⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, hna, rfl⟩))
  · rintro (h | h | h | ⟨a, ha, hna, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr ⟨a, ⟨ha, hna⟩, rfl⟩

theorem length_queryStarIdxs_le (isHeavy : Fin r → Bool) (XA : Finset (Fin r)) :
    (queryStarIdxs isHeavy XA).length ≤ r + 3 := by
  unfold queryStarIdxs
  have h1 : ((List.finRange r).filter fun a => isHeavy a && decide (a ∉ XA)).length ≤ r := by
    calc ((List.finRange r).filter _).length
      _ ≤ (List.finRange r).length := List.length_filter_le _ _
      _ = r := List.length_finRange
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

/-- Operations inserting a list of `a`-vertices into all `activeStarIdxs isHeavy`. -/
def insertAAllOps (isHeavy : Fin r → Bool) (as : List (Fin r)) (w : Fin r → ℝ) :
    List (Fin (r + 3) × BcpOp r n) :=
  (activeStarIdxs isHeavy).flatMap fun idx => as.map fun a => (idx, BcpOp.insertA a (w a))

/-- Operations deleting a list of `a`-vertices from all `activeStarIdxs isHeavy`. -/
def deleteAAllOps (isHeavy : Fin r → Bool) (as : List (Fin r)) :
    List (Fin (r + 3) × BcpOp r n) :=
  (activeStarIdxs isHeavy).flatMap fun idx => as.map fun a => (idx, BcpOp.deleteA a)

private theorem applyMultiOps_flatMap_disj (c : Fin r × Fin n → ℝ)
    (idxs : List (Fin (r + 3))) (hnd : idxs.Nodup)
    (mkOps : Fin (r + 3) → List (BcpOp r n)) (s : Fin (r + 3) → BcpState r n)
    (j : Fin (r + 3)) :
    applyMultiOps c (idxs.flatMap fun idx => (mkOps idx).map fun op => (idx, op)) s j =
      if j ∈ idxs then
        applyMultiOps c ((mkOps j).map fun op => (j, op)) s j
      else s j := by
  induction idxs generalizing s with
  | nil => simp
  | cons idx rest ih =>
    simp only [List.nodup_cons] at hnd
    rw [List.flatMap_cons, applyMultiOps_append, ih hnd.2]
    by_cases hj : j = idx
    · subst hj
      simp only [List.mem_cons, true_or, ↓reduceIte, hnd.1]
    · have hnot : ∀ p ∈ (mkOps idx).map (fun op => (idx, op)), p.1 ≠ j := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨op, _, rfl⟩
        exact fun h => hj h.symm
      have hsame : applyMultiOps c ((mkOps idx).map fun op => (idx, op)) s j = s j :=
        applyMultiOps_of_not_mem c _ s j hnot
      by_cases hjr : j ∈ rest
      · simp only [List.mem_cons, hj, hjr, or_true, ↓reduceIte]
        have hEq : ∀ (l : List (BcpOp r n)) (s₁ s₂ : Fin (r + 3) → BcpState r n),
            s₁ j = s₂ j →
            applyMultiOps c (l.map fun op => (j, op)) s₁ j =
              applyMultiOps c (l.map fun op => (j, op)) s₂ j := by
          intro l
          induction l with
          | nil => intro _ _ h; simpa using h
          | cons op l' ihl =>
            intro s₁ s₂ h
            simp only [List.map_cons, applyMultiOps_cons]
            exact ihl _ _ (by simp [h])
        exact hEq (mkOps j) _ s hsame
      · simp only [List.mem_cons, hj, hjr, or_self, ↓reduceIte]
        exact hsame

theorem nodup_activeStarIdxs (isHeavy : Fin r → Bool) : (activeStarIdxs isHeavy).Nodup := by
  unfold activeStarIdxs
  have hmap : (((List.finRange r).filter fun a => isHeavy a).map idxHeavy).Nodup :=
    ((List.nodup_finRange r).filter _).map idxHeavy_injective
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_map]
  refine ⟨?_, ?_, ?_, hmap⟩
  · push Not
    exact ⟨idxIso_ne_idxMulti, idxIso_ne_idxLight, fun a _ h => idxIso_ne_idxHeavy a h.symm⟩
  · push Not
    exact ⟨idxMulti_ne_idxLight, fun a _ h => idxMulti_ne_idxHeavy a h.symm⟩
  · push Not
    exact fun a _ h => idxLight_ne_idxHeavy a h.symm

theorem length_insertAAllOps_le (isHeavy : Fin r → Bool) (as : List (Fin r)) (w : Fin r → ℝ) :
    (insertAAllOps (n := n) isHeavy as w).length ≤ (r + 3) * as.length := by
  unfold insertAAllOps
  rw [List.length_flatMap]
  have hconst : ∀ (l : List (Fin (r + 3))),
      (l.map fun idx => (as.map fun a => (idx, (BcpOp.insertA a (w a) : BcpOp r n))).length).sum =
        l.length * as.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ _ ih =>
      rw [List.map_cons, List.sum_cons, List.length_map, List.length_cons, ih]; ring
  rw [hconst]
  exact Nat.mul_le_mul_right _ (length_activeStarIdxs_le isHeavy)

theorem length_deleteAAllOps_le (isHeavy : Fin r → Bool) (as : List (Fin r)) :
    (deleteAAllOps (n := n) isHeavy as).length ≤ (r + 3) * as.length := by
  unfold deleteAAllOps
  rw [List.length_flatMap]
  have hconst : ∀ (l : List (Fin (r + 3))),
      (l.map fun idx => (as.map fun a => (idx, (BcpOp.deleteA a : BcpOp r n))).length).sum =
        l.length * as.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ _ ih =>
      rw [List.map_cons, List.sum_cons, List.length_map, List.length_cons, ih]; ring
  rw [hconst]
  exact Nat.mul_le_mul_right _ (length_activeStarIdxs_le isHeavy)

/-! ### Component Addition and Rewind Operations -/

/-- Exact list of `A`-vertices in `S : Finset (Fin r)`. -/
def finsetToListA (S : Finset (Fin r)) : List (Fin r) :=
  (List.finRange r).filter (· ∈ S)

/-- Exact list of `B`-vertices in `S : Finset (Fin n)`. -/
def finsetToListB (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (· ∈ S)

theorem mem_finsetToListA {S : Finset (Fin r)} {a : Fin r} :
    a ∈ finsetToListA S ↔ a ∈ S := by
  unfold finsetToListA; simp

theorem mem_finsetToListB {S : Finset (Fin n)} {b : Fin n} :
    b ∈ finsetToListB S ↔ b ∈ S := by
  unfold finsetToListB; simp

theorem toFinset_finsetToListA (S : Finset (Fin r)) : (finsetToListA S).toFinset = S := by
  ext a; simp [mem_finsetToListA]

theorem toFinset_finsetToListB (S : Finset (Fin n)) : (finsetToListB S).toFinset = S := by
  ext b; simp [mem_finsetToListB]

theorem length_finsetToListA (S : Finset (Fin r)) : (finsetToListA S).length = S.card := by
  have hnd : (finsetToListA S).Nodup := (List.nodup_finRange r).filter _
  rw [← List.toFinset_card_of_nodup hnd, toFinset_finsetToListA]

theorem length_finsetToListB (S : Finset (Fin n)) : (finsetToListB S).length = S.card := by
  have hnd : (finsetToListB S).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd, toFinset_finsetToListB]

/-- BCP operations adding a disjoint `F`-closed set `C` (with `newA = searchXA C`,
`newMulti = bipMulti F ∩ searchXB C`) into the search at dual shift `shift`. -/
def addCompOps (F : Finset (Fin r × Fin n)) (isHeavy : Fin r → Bool)
    (πA₀ : Fin r → ℝ) (shift : ℝ) (C : Finset (Fin r ⊕ Fin n)) :
    List (Fin (r + 3) × BcpOp r n) :=
  let newA := finsetToListA (searchXA C)
  let newMulti := finsetToListB (bipMulti F ∩ searchXB C)
  let lightDel := (newA.filter fun a => !isHeavy a).flatMap fun a =>
    (finsetToListB (bipStarOf F a)).map fun b => (idxLight r, BcpOp.deleteB b)
  insertAAllOps isHeavy newA (fun a => πA₀ a - shift) ++
    (newMulti.map fun b => (idxMulti r, BcpOp.deleteB b)) ++ lightDel

theorem length_addCompOps_le (F : Finset (Fin r × Fin n)) (isHeavy : Fin r → Bool)
    (hlight : ∀ a : Fin r, isHeavy a = false → (bipStarOf F a).card ≤ 2 * starThresh n)
    (πA₀ : Fin r → ℝ) (shift : ℝ) (C : Finset (Fin r ⊕ Fin n)) :
    (addCompOps F isHeavy πA₀ shift C).length ≤
      (searchXA C).card * (r + 3 + 2 * starThresh n) + (bipMulti F ∩ searchXB C).card := by
  unfold addCompOps
  simp only [List.length_append, List.length_map, List.length_flatMap]
  have h1 := length_insertAAllOps_le (n := n) isHeavy (finsetToListA (searchXA C))
    (fun a => πA₀ a - shift)
  rw [length_finsetToListA] at h1
  have h2 : (finsetToListB (bipMulti F ∩ searchXB C)).length = (bipMulti F ∩ searchXB C).card :=
    length_finsetToListB _
  have h3 : (((finsetToListA (searchXA C)).filter fun a => !isHeavy a).map fun a =>
      (finsetToListB (bipStarOf F a)).length).sum ≤
      (searchXA C).card * (2 * starThresh n) := by
    have hle : ∀ l : List (Fin r), (∀ a ∈ l, isHeavy a = false) →
        (l.map fun a => (finsetToListB (bipStarOf F a)).length).sum ≤
          l.length * (2 * starThresh n) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro ha
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hhead : (finsetToListB (bipStarOf F a)).length ≤ 2 * starThresh n := by
          rw [length_finsetToListB]; exact hlight a (ha a List.mem_cons_self)
        have htail := ih fun x hx => ha x (List.mem_cons_of_mem _ hx)
        nlinarith
    have hfl := hle ((finsetToListA (searchXA C)).filter fun a => !isHeavy a) fun a ha => by
      have h := (List.mem_filter.mp ha).2
      simpa using h
    have hfl_len : ((finsetToListA (searchXA C)).filter fun a => !isHeavy a).length ≤
        (searchXA C).card :=
      (List.length_filter_le _ _).trans (le_of_eq (length_finsetToListA _))
    exact hfl.trans (Nat.mul_le_mul_right _ hfl_len)
  nlinarith

/-- BCP operations rewinding the search at visited set `X` back to `activeA = ∅`, updating `πB` on
`bipMulti F ∩ searchXB X` and light stars of `searchXA X`. -/
def rewindSearchOps (F : Finset (Fin r × Fin n)) (isHeavy : Fin r → Bool)
    (πB' : Fin n → ℝ) (X : Finset (Fin r ⊕ Fin n)) :
    List (Fin (r + 3) × BcpOp r n) :=
  let allA := finsetToListA (searchXA X)
  let reMulti := finsetToListB (bipMulti F ∩ searchXB X)
  let lightIns := (allA.filter fun a => !isHeavy a).flatMap fun a =>
    (finsetToListB (bipStarOf F a)).map fun b => (idxLight r, BcpOp.insertB b (πB' b))
  deleteAAllOps isHeavy allA ++
    (reMulti.map fun b => (idxMulti r, BcpOp.insertB b (πB' b))) ++ lightIns

theorem length_rewindSearchOps_le (F : Finset (Fin r × Fin n)) (isHeavy : Fin r → Bool)
    (hlight : ∀ a : Fin r, isHeavy a = false → (bipStarOf F a).card ≤ 2 * starThresh n)
    (πB' : Fin n → ℝ) (X : Finset (Fin r ⊕ Fin n)) :
    (rewindSearchOps F isHeavy πB' X).length ≤
      (searchXA X).card * (r + 3 + 2 * starThresh n) + (bipMulti F ∩ searchXB X).card := by
  unfold rewindSearchOps
  simp only [List.length_append, List.length_map, List.length_flatMap]
  have h1 := length_deleteAAllOps_le (n := n) isHeavy (finsetToListA (searchXA X))
  rw [length_finsetToListA] at h1
  have h2 : (finsetToListB (bipMulti F ∩ searchXB X)).length = (bipMulti F ∩ searchXB X).card :=
    length_finsetToListB _
  have h3 : (((finsetToListA (searchXA X)).filter fun a => !isHeavy a).map fun a =>
      (finsetToListB (bipStarOf F a)).length).sum ≤
      (searchXA X).card * (2 * starThresh n) := by
    have hle : ∀ l : List (Fin r), (∀ a ∈ l, isHeavy a = false) →
        (l.map fun a => (finsetToListB (bipStarOf F a)).length).sum ≤
          l.length * (2 * starThresh n) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro ha
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hhead : (finsetToListB (bipStarOf F a)).length ≤ 2 * starThresh n := by
          rw [length_finsetToListB]; exact hlight a (ha a List.mem_cons_self)
        have htail := ih fun x hx => ha x (List.mem_cons_of_mem _ hx)
        nlinarith
    have hfl := hle ((finsetToListA (searchXA X)).filter fun a => !isHeavy a) fun a ha => by
      have h := (List.mem_filter.mp ha).2
      simpa using h
    have hfl_len : ((finsetToListA (searchXA X)).filter fun a => !isHeavy a).length ≤
        (searchXA X).card :=
      (List.length_filter_le _ _).trans (le_of_eq (length_finsetToListA _))
    exact hfl.trans (Nat.mul_le_mul_right _ hfl_len)
  nlinarith

/-! ### Correctness of `addCompOps` and `rewindSearchOps` -/

/-- Transition from `StarBcpAligned` (empty `X`) to `StarSearchBcpAligned` at `X = ∅`. -/
theorem starSearchBcpAligned_empty {sd : SupplyDemand (Fin r) (Fin n)}
    {F : Finset (Fin r × Fin n)} {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ} {Δ : ℝ}
    {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ} {st : Fin (r + 3) → BcpState r n}
    (hal : StarBcpAligned sd F πB₀ Δ isHeavy heavyShift st) :
    StarSearchBcpAligned sd F ∅ πA₀ πB₀ Δ isHeavy heavyShift 0 (fun _ => 0) st := by
  refine ⟨fun _ h => by simp at h, fun idx => ?_, fun idx a ha => ?_, hal.iso_B, hal.iso_wB,
    ?_, hal.multi_wB, ?_, hal.light_wB, hal.heavy_B, hal.heavy_wB, hal.heavy_lb, hal.light_ub⟩
  · have hA0 : searchXA (∅ : Finset (Fin r ⊕ Fin n)) = ∅ := by ext a; simp
    rw [hal.all_A_empty idx, hA0]; split_ifs <;> rfl
  · rw [hal.all_A_empty idx] at ha; simp at ha
  · have hB0 : searchXB (∅ : Finset (Fin r ⊕ Fin n)) = ∅ := by ext b; simp
    rw [hal.multi_B, hB0, Finset.sdiff_empty]
  · rw [hal.light_B]
    ext b; simp only [Finset.mem_filter, mem_searchXA, Finset.notMem_empty, not_false_eq_true,
      true_and]

/-- Adding a disjoint `F`-closed set `C` at shift `shift` preserves `StarSearchBcpAligned`. -/
theorem starSearchBcpAligned_addComp {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F : Finset (Fin r × Fin n)}
    {X C : Finset (Fin r ⊕ Fin n)} {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ} {Δ : ℝ}
    {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ}
    {shift : ℝ} {entryShift : Fin r ⊕ Fin n → ℝ} {st : Fin (r + 3) → BcpState r n}
    (hal : StarSearchBcpAligned sd F X πA₀ πB₀ Δ isHeavy heavyShift shift entryShift st)
    (hdisj : Disjoint X C)
    (hXcl : ∀ u ∈ X, ∀ v, (bipGraph F).Adj u v → v ∈ X)
    (hCcl : ∀ u ∈ C, ∀ v, (bipGraph F).Adj u v → v ∈ C) :
    let entryShift' := fun v => if v ∈ C then shift else entryShift v
    StarSearchBcpAligned sd F (X ∪ C) πA₀ πB₀ Δ isHeavy heavyShift shift entryShift'
      (applyMultiOps c (addCompOps F isHeavy πA₀ shift C) st) := by
  classical
  dsimp only
  set entryShift' : Fin r ⊕ Fin n → ℝ := fun v => if v ∈ C then shift else entryShift v
  set newA := finsetToListA (searchXA C)
  set newMulti := finsetToListB (bipMulti F ∩ searchXB C)
  set lightBs : List (Fin n) :=
    (newA.filter fun a => !isHeavy a).flatMap fun a => finsetToListB (bipStarOf F a)
  have hlightDel_eq : ((newA.filter fun a => !isHeavy a).flatMap fun a =>
      (finsetToListB (bipStarOf F a)).map fun b => (idxLight r, (BcpOp.deleteB b : BcpOp r n))) =
      lightBs.map fun b => (idxLight r, (BcpOp.deleteB b : BcpOp r n)) := by
    simp [lightBs, List.map_flatMap]
  have hmem_lightBs : ∀ b : Fin n, b ∈ lightBs ↔
      ∃ a : Fin r, a ∈ searchXA C ∧ isHeavy a = false ∧ b ∈ bipStarOf F a := by
    intro b
    simp only [lightBs, List.mem_flatMap, List.mem_filter, mem_finsetToListA,
      Bool.not_eq_true', mem_finsetToListB, newA]
    tauto
  set s1 := applyMultiOps c (insertAAllOps isHeavy newA (fun a => πA₀ a - shift)) st
  set s2 := applyMultiOps c (newMulti.map fun b => (idxMulti r, BcpOp.deleteB b)) s1
  set s3 := applyMultiOps c (lightBs.map fun b => (idxLight r, BcpOp.deleteB b)) s2
  have hfinal_eq : applyMultiOps c (addCompOps F isHeavy πA₀ shift C) st = s3 := by
    unfold addCompOps
    rw [applyMultiOps_append, applyMultiOps_append, hlightDel_eq]
  rw [hfinal_eq]
  -- Effect of `s1` on each `idx`:
  have hs1_idx : ∀ idx : Fin (r + 3),
      s1 idx = if idx ∈ activeStarIdxs isHeavy then
        applyMultiOps c (newA.map fun a => (idx, BcpOp.insertA a (πA₀ a - shift))) st idx
      else st idx := fun idx => by
    have hmap : insertAAllOps (n := n) isHeavy newA (fun a => πA₀ a - shift) =
        (activeStarIdxs isHeavy).flatMap fun j =>
          (newA.map fun a => BcpOp.insertA a (πA₀ a - shift)).map fun op => (j, op) := by
      unfold insertAAllOps; simp [List.map_map, Function.comp_def]
    have h := applyMultiOps_flatMap_disj c (activeStarIdxs isHeavy) (nodup_activeStarIdxs isHeavy)
      (fun _ => newA.map fun a => BcpOp.insertA a (πA₀ a - shift)) st idx
    simpa only [s1, hmap, List.map_map, Function.comp_def] using h
  have hs1_A : ∀ idx : Fin (r + 3),
      (s1 idx).activeA = if idx ∈ activeStarIdxs isHeavy then searchXA (X ∪ C) else ∅ := by
    intro idx
    rw [hs1_idx idx]
    by_cases hm : idx ∈ activeStarIdxs isHeavy
    · simp only [hm, ↓reduceIte]
      have h := (applyMultiOps_insertA_same c idx newA (fun a => πA₀ a - shift) st).1
      rw [h, hal.active_A idx, toFinset_finsetToListA]
      simp only [mem_activeStarIdxs.mp hm, ↓reduceIte]
      ext a; simp
    · simp only [hm, ↓reduceIte, hal.active_A idx]
      have hnot : ¬(idx = idxIso r ∨ idx = idxMulti r ∨ idx = idxLight r ∨
          ∃ a : Fin r, isHeavy a = true ∧ idx = idxHeavy a) :=
        fun h => hm (mem_activeStarIdxs.mpr h)
      simp [hnot]
  have hs1_wA : ∀ idx : Fin (r + 3), ∀ a ∈ (s1 idx).activeA,
      (s1 idx).weightA a = πA₀ a - entryShift' (.inl a) := by
    intro idx a ha
    rw [hs1_A idx] at ha
    by_cases hm : idx ∈ activeStarIdxs isHeavy
    · simp only [hm, ↓reduceIte] at ha
      rw [hs1_idx idx]; simp only [hm, ↓reduceIte]
      have hspec := applyMultiOps_insertA_same c idx newA (fun a => πA₀ a - shift) st
      by_cases haC : a ∈ newA
      · rw [hspec.2.2.2.1 a haC]
        have hC : (.inl a : Fin r ⊕ Fin n) ∈ C := mem_searchXA.mp (mem_finsetToListA.mp haC)
        simp [entryShift', hC]
      · rw [hspec.2.2.2.2 a haC]
        have hnotC : (.inl a : Fin r ⊕ Fin n) ∉ C :=
          fun h => haC (mem_finsetToListA.mpr (mem_searchXA.mpr h))
        have haX : a ∈ searchXA X := by
          simp only [mem_searchXA, Finset.mem_union] at ha ⊢
          exact ha.resolve_right hnotC
        have ha_old : a ∈ (st idx).activeA := by
          rw [hal.active_A idx]; simp [mem_activeStarIdxs.mp hm, haX]
        rw [hal.active_wA idx a ha_old]
        simp [entryShift', hnotC]
    · simp [hm] at ha
  have hs1_B : ∀ idx : Fin (r + 3), (s1 idx).activeB = (st idx).activeB ∧
      (s1 idx).weightB = (st idx).weightB := fun idx => by
    rw [hs1_idx idx]
    split_ifs
    · exact ⟨(applyMultiOps_insertA_same c idx newA _ st).2.1,
        (applyMultiOps_insertA_same c idx newA _ st).2.2.1⟩
    · exact ⟨rfl, rfl⟩
  -- Effect of `s2` (`newMulti` from `idxMulti`) and `s3` (`lightBs` from `idxLight`).
  have hs2_ne : ∀ idx, idx ≠ idxMulti r → s2 idx = s1 idx := fun idx hne =>
    applyMultiOps_of_not_mem c _ s1 idx fun p hp => by
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hne.symm
  have hs3_ne : ∀ idx, idx ≠ idxLight r → s3 idx = s2 idx := fun idx hne =>
    applyMultiOps_of_not_mem c _ s2 idx fun p hp => by
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hne.symm
  have hs3_A : ∀ idx,
      (s3 idx).activeA = (s1 idx).activeA ∧ (s3 idx).weightA = (s1 idx).weightA := by
    intro idx
    by_cases hL : idx = idxLight r
    · subst hL
      have h3 := applyMultiOps_deleteB_same c (idxLight r) lightBs s2
      rw [h3.1, h3.2.1, hs2_ne _ idxMulti_ne_idxLight.symm]
      exact ⟨rfl, rfl⟩
    · rw [hs3_ne idx hL]
      by_cases hM : idx = idxMulti r
      · subst hM
        have h2 := applyMultiOps_deleteB_same c (idxMulti r) newMulti s1
        exact ⟨h2.1, h2.2.1⟩
      · rw [hs2_ne idx hM]; exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal.heavy_lb, hal.light_ub⟩
  · intro u hu v huv
    rcases Finset.mem_union.mp hu with huX | huC
    · have hvX : v ∈ X := hXcl u huX v huv
      have huN : u ∉ C := fun h => Finset.disjoint_left.mp hdisj huX h
      have hvN : v ∉ C := fun h => Finset.disjoint_left.mp hdisj hvX h
      simp only [entryShift', huN, hvN, ↓reduceIte]
      exact hal.entry_comp u huX v huv
    · have hvC : v ∈ C := hCcl u huC v huv
      simp [entryShift', huC, hvC]
  · intro idx
    rw [(hs3_A idx).1, hs1_A idx]
    by_cases hm : idx ∈ activeStarIdxs isHeavy
    · simp [hm, mem_activeStarIdxs.mp hm]
    · have hnot : ¬(idx = idxIso r ∨ idx = idxMulti r ∨ idx = idxLight r ∨
          ∃ a : Fin r, isHeavy a = true ∧ idx = idxHeavy a) :=
        fun h => hm (mem_activeStarIdxs.mpr h)
      simp [hm, hnot]
  · intro idx a ha
    rw [(hs3_A idx).2]
    exact hs1_wA idx a ((hs3_A idx).1 ▸ ha)
  · rw [hs3_ne _ idxIso_ne_idxLight, hs2_ne _ idxIso_ne_idxMulti, (hs1_B _).1, hal.iso_B]
  · intro b hb
    rw [hs3_ne _ idxIso_ne_idxLight, hs2_ne _ idxIso_ne_idxMulti] at hb ⊢
    rw [(hs1_B _).2]
    exact hal.iso_wB b ((hs1_B _).1 ▸ hb)
  · rw [hs3_ne _ idxMulti_ne_idxLight]
    have h2 := applyMultiOps_deleteB_same c (idxMulti r) newMulti s1
    rw [h2.2.2.1, (hs1_B _).1, hal.multi_B, toFinset_finsetToListB]
    ext b; simp only [Finset.mem_sdiff, Finset.mem_inter, mem_searchXB, Finset.mem_union]; tauto
  · intro b hb
    rw [hs3_ne _ idxMulti_ne_idxLight] at hb ⊢
    have h2 := applyMultiOps_deleteB_same c (idxMulti r) newMulti s1
    rw [h2.2.2.2, (hs1_B _).2]
    rw [h2.2.2.1, (hs1_B _).1] at hb
    exact hal.multi_wB b (Finset.mem_sdiff.mp hb).1
  · have h3 := applyMultiOps_deleteB_same c (idxLight r) lightBs s2
    rw [h3.2.2.1, hs2_ne _ idxMulti_ne_idxLight.symm, (hs1_B _).1, hal.light_B]
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset, hmem_lightBs,
      mem_searchXA, Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨hbS, a, hna, haX, hba⟩, hnot⟩
      refine ⟨hbS, a, hna, ⟨haX, fun haC => hnot ⟨a, haC, hna, hba⟩⟩, hba⟩
    · rintro ⟨hbS, a, hna, ⟨haX, haC⟩, hba⟩
      refine ⟨⟨hbS, a, hna, haX, hba⟩, ?_⟩
      rintro ⟨a', ha'C, _, hba'⟩
      have hEq : a' = a := (existsUnique_mem_bipStarOf hbS).unique hba' hba
      exact haC (hEq ▸ ha'C)
  · intro b hb
    have h3 := applyMultiOps_deleteB_same c (idxLight r) lightBs s2
    rw [h3.2.2.2, hs2_ne _ idxMulti_ne_idxLight.symm, (hs1_B _).2]
    rw [h3.2.2.1, hs2_ne _ idxMulti_ne_idxLight.symm, (hs1_B _).1] at hb
    exact hal.light_wB b (Finset.mem_sdiff.mp hb).1
  · intro a
    rw [hs3_ne _ (idxLight_ne_idxHeavy a).symm, hs2_ne _ (idxMulti_ne_idxHeavy a).symm,
      (hs1_B _).1, hal.heavy_B a]
  · intro a b hb
    rw [hs3_ne _ (idxLight_ne_idxHeavy a).symm, hs2_ne _ (idxMulti_ne_idxHeavy a).symm] at hb ⊢
    rw [(hs1_B _).2]
    exact hal.heavy_wB a b ((hs1_B _).1 ▸ hb)

/-- Rewinding `StarSearchBcpAligned` restores `StarBcpAligned` for the updated potentials `πB'` and
updated `heavyShift'`. -/
theorem starBcpAligned_rewind {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F : Finset (Fin r × Fin n)}
    {X : Finset (Fin r ⊕ Fin n)} {πA₀ : Fin r → ℝ} {πB₀ : Fin n → ℝ} {Δ : ℝ}
    {isHeavy : Fin r → Bool} {heavyShift : Fin r → ℝ}
    {shift : ℝ} {entryShift : Fin r ⊕ Fin n → ℝ} {st : Fin (r + 3) → BcpState r n}
    (hal : StarSearchBcpAligned sd F X πA₀ πB₀ Δ isHeavy heavyShift shift entryShift st)
    (halive_F : ∀ e ∈ F, e.2 ∈ orlinAliveB sd Δ)
    (hXcl : ∀ u ∈ X, ∀ v, (bipGraph F).Adj u v → v ∈ X)
    (hiso_disj : ∀ b ∈ orlinAliveB sd Δ, bipDegB F b = 0 → b ∉ searchXB X) :
    let πB' := fun b =>
      if b ∈ searchXB X then πB₀ b + (shift - entryShift (.inr b))
      else if b ∉ orlinAliveB sd Δ then πB₀ b + shift else πB₀ b
    let heavyShift' := fun a =>
      if a ∈ searchXA X then heavyShift a + (shift - entryShift (.inl a)) else heavyShift a
    StarBcpAligned sd F πB' Δ isHeavy heavyShift'
      (applyMultiOps c (rewindSearchOps F isHeavy πB' X) st) := by
  classical
  dsimp only
  set πB' : Fin n → ℝ := fun b =>
    if b ∈ searchXB X then πB₀ b + (shift - entryShift (.inr b))
    else if b ∉ orlinAliveB sd Δ then πB₀ b + shift else πB₀ b
  set heavyShift' : Fin r → ℝ := fun a =>
    if a ∈ searchXA X then heavyShift a + (shift - entryShift (.inl a)) else heavyShift a
  set allA := finsetToListA (searchXA X)
  set reMulti := finsetToListB (bipMulti F ∩ searchXB X)
  set lightBs : List (Fin n) :=
    (allA.filter fun a => !isHeavy a).flatMap fun a => finsetToListB (bipStarOf F a)
  have hlightIns_eq : ((allA.filter fun a => !isHeavy a).flatMap fun a =>
      (finsetToListB (bipStarOf F a)).map fun b =>
        (idxLight r, (BcpOp.insertB b (πB' b) : BcpOp r n))) =
      lightBs.map fun b => (idxLight r, (BcpOp.insertB b (πB' b) : BcpOp r n)) := by
    simp [lightBs, List.map_flatMap]
  have hmem_lightBs : ∀ b : Fin n, b ∈ lightBs ↔
      ∃ a : Fin r, a ∈ searchXA X ∧ isHeavy a = false ∧ b ∈ bipStarOf F a := by
    intro b
    simp only [lightBs, List.mem_flatMap, List.mem_filter, mem_finsetToListA,
      Bool.not_eq_true', mem_finsetToListB, allA]
    tauto
  have hF_alive_deg : ∀ b : Fin n, 1 ≤ bipDegB F b → b ∈ orlinAliveB sd Δ := fun b hdeg => by
    rw [bipDegB_eq_card] at hdeg
    have hpos : (Finset.univ.filter fun a : Fin r => (a, b) ∈ F).Nonempty := Finset.card_pos.mp hdeg
    obtain ⟨a, ha⟩ := hpos
    exact halive_F (a, b) (Finset.mem_filter.mp ha).2
  have hstar_edge : ∀ a : Fin r, ∀ b ∈ bipStarOf F a, (a, b) ∈ F := fun a b hb =>
    (mem_bipStarOf.mp hb).2
  have hstar_iff_X : ∀ a : Fin r, ∀ b ∈ bipStarOf F a, a ∈ searchXA X ↔ b ∈ searchXB X :=
    fun a b hb =>
      ⟨fun ha => mem_searchXB.mpr (hXcl _ (mem_searchXA.mp ha) _
          (bipGraph_adj_inl_inr.mpr (hstar_edge a b hb))),
       fun hbX => mem_searchXA.mpr (hXcl _ (mem_searchXB.mp hbX) _
          (bipGraph_adj_inr_inl.mpr (hstar_edge a b hb)))⟩
  set s1 := applyMultiOps c (deleteAAllOps isHeavy allA) st
  set s2 := applyMultiOps c (reMulti.map fun b => (idxMulti r, BcpOp.insertB b (πB' b))) s1
  set s3 := applyMultiOps c (lightBs.map fun b => (idxLight r, BcpOp.insertB b (πB' b))) s2
  have hfinal_eq : applyMultiOps c (rewindSearchOps F isHeavy πB' X) st = s3 := by
    unfold rewindSearchOps
    rw [applyMultiOps_append, applyMultiOps_append, hlightIns_eq]
  rw [hfinal_eq]
  have hs1_idx : ∀ idx : Fin (r + 3),
      s1 idx = if idx ∈ activeStarIdxs isHeavy then
        applyMultiOps c (allA.map fun a => (idx, BcpOp.deleteA a)) st idx
      else st idx := fun idx => by
    have hmap : deleteAAllOps (n := n) isHeavy allA =
        (activeStarIdxs isHeavy).flatMap fun j =>
          (allA.map fun a => BcpOp.deleteA a).map fun op => (j, op) := by
      unfold deleteAAllOps; simp [List.map_map, Function.comp_def]
    have h := applyMultiOps_flatMap_disj c (activeStarIdxs isHeavy) (nodup_activeStarIdxs isHeavy)
      (fun _ => allA.map fun a => BcpOp.deleteA a) st idx
    simpa only [s1, hmap, List.map_map, Function.comp_def] using h
  have hs1_A : ∀ idx : Fin (r + 3), (s1 idx).activeA = ∅ := fun idx => by
    rw [hs1_idx idx]
    by_cases hm : idx ∈ activeStarIdxs isHeavy
    · simp only [hm, ↓reduceIte]
      rw [(applyMultiOps_deleteA_same c idx allA st).1, hal.active_A idx, toFinset_finsetToListA]
      simp [mem_activeStarIdxs.mp hm]
    · simp only [hm, ↓reduceIte, hal.active_A idx]
      have hnot : ¬(idx = idxIso r ∨ idx = idxMulti r ∨ idx = idxLight r ∨
          ∃ a : Fin r, isHeavy a = true ∧ idx = idxHeavy a) :=
        fun h => hm (mem_activeStarIdxs.mpr h)
      simp [hnot]
  have hs1_B : ∀ idx : Fin (r + 3), (s1 idx).activeB = (st idx).activeB ∧
      (s1 idx).weightB = (st idx).weightB := fun idx => by
    rw [hs1_idx idx]
    split_ifs
    · exact ⟨(applyMultiOps_deleteA_same c idx allA st).2.1,
        (applyMultiOps_deleteA_same c idx allA st).2.2⟩
    · exact ⟨rfl, rfl⟩
  have hs2_ne : ∀ idx, idx ≠ idxMulti r → s2 idx = s1 idx := fun idx hne =>
    applyMultiOps_of_not_mem c _ s1 idx fun p hp => by
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hne.symm
  have hs3_ne : ∀ idx, idx ≠ idxLight r → s3 idx = s2 idx := fun idx hne =>
    applyMultiOps_of_not_mem c _ s2 idx fun p hp => by
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact hne.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal.heavy_lb, hal.light_ub⟩
  · intro idx
    by_cases hL : idx = idxLight r
    · subst hL
      rw [(applyMultiOps_insertB_same c (idxLight r) lightBs πB' s2).1,
        hs2_ne _ idxMulti_ne_idxLight.symm, hs1_A]
    · rw [hs3_ne idx hL]
      by_cases hM : idx = idxMulti r
      · subst hM
        rw [(applyMultiOps_insertB_same c (idxMulti r) reMulti πB' s1).1, hs1_A]
      · rw [hs2_ne idx hM, hs1_A]
  · rw [hs3_ne _ idxIso_ne_idxLight, hs2_ne _ idxIso_ne_idxMulti, (hs1_B _).1, hal.iso_B]
  · intro b hb
    rw [hs3_ne _ idxIso_ne_idxLight, hs2_ne _ idxIso_ne_idxMulti] at hb ⊢
    rw [(hs1_B _).2]
    have hb_iso : b ∈ (st (idxIso r)).activeB := (hs1_B _).1 ▸ hb
    rw [hal.iso_wB b hb_iso]
    rw [hal.iso_B] at hb_iso
    have ⟨hbal, hdeg0⟩ := Finset.mem_filter.mp hb_iso
    have hnotX := hiso_disj b hbal hdeg0
    simp only [πB', hnotX, hbal, not_true_eq_false, ↓reduceIte]
  · rw [hs3_ne _ idxMulti_ne_idxLight]
    rw [(applyMultiOps_insertB_same c (idxMulti r) reMulti πB' s1).2.2.1,
      (hs1_B _).1, hal.multi_B, toFinset_finsetToListB]
    ext b; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  · intro b hb
    rw [hs3_ne _ idxMulti_ne_idxLight] at hb ⊢
    have h2 := applyMultiOps_insertB_same c (idxMulti r) reMulti πB' s1
    by_cases hbm : b ∈ reMulti
    · exact h2.2.2.2.1 b hbm
    · rw [h2.2.2.2.2 b hbm, (hs1_B _).2]
      rw [h2.2.2.1, (hs1_B _).1, hal.multi_B, toFinset_finsetToListB] at hb
      have hbM : b ∈ bipMulti F := by
        rcases Finset.mem_union.mp hb with h1 | h2'
        · exact (Finset.mem_sdiff.mp h1).1
        · exact (Finset.mem_inter.mp h2').1
      have hb_notX : b ∉ searchXB X := fun hX =>
        hbm (mem_finsetToListB.mpr (Finset.mem_inter.mpr ⟨hbM, hX⟩))
      have hb_old : b ∈ (st (idxMulti r)).activeB := by
        rw [hal.multi_B]; exact Finset.mem_sdiff.mpr ⟨hbM, hb_notX⟩
      rw [hal.multi_wB b hb_old]
      have hbal : b ∈ orlinAliveB sd Δ :=
        hF_alive_deg b (by have := mem_bipMulti.mp hbM; omega)
      simp only [πB', hb_notX, hbal, not_true_eq_false, ↓reduceIte]
  · have h3 := applyMultiOps_insertB_same c (idxLight r) lightBs πB' s2
    rw [h3.2.2.1, hs2_ne _ idxMulti_ne_idxLight.symm, (hs1_B _).1, hal.light_B]
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, hmem_lightBs]
    constructor
    · rintro (⟨hbS, a, hna, _, hba⟩ | ⟨a, _, hna, hba⟩)
      · exact ⟨hbS, a, hna, hba⟩
      · exact ⟨(mem_bipStarOf.mp hba).1, a, hna, hba⟩
    · rintro ⟨hbS, a, hna, hba⟩
      by_cases haX : a ∈ searchXA X
      · exact Or.inr ⟨a, haX, hna, hba⟩
      · exact Or.inl ⟨hbS, a, hna, haX, hba⟩
  · intro b hb
    have h3 := applyMultiOps_insertB_same c (idxLight r) lightBs πB' s2
    by_cases hbl : b ∈ lightBs
    · exact h3.2.2.2.1 b hbl
    · rw [h3.2.2.2.2 b hbl, hs2_ne _ idxMulti_ne_idxLight.symm, (hs1_B _).2]
      rw [h3.2.2.1, hs2_ne _ idxMulti_ne_idxLight.symm, (hs1_B _).1] at hb
      have hb_old : b ∈ (st (idxLight r)).activeB := by
        rcases Finset.mem_union.mp hb with h1 | h2
        · exact h1
        · exact absurd (List.mem_toFinset.mp h2) hbl
      rw [hal.light_wB b hb_old]
      rw [hal.light_B] at hb_old
      obtain ⟨_, a, _, ha_notX, hba⟩ := Finset.mem_filter.mp hb_old
      have hb_notX : b ∉ searchXB X := fun hbX => ha_notX ((hstar_iff_X a b hba).mpr hbX)
      have hbal : b ∈ orlinAliveB sd Δ := halive_F (a, b) (hstar_edge a b hba)
      simp only [πB', hb_notX, hbal, not_true_eq_false, ↓reduceIte]
  · intro a
    rw [hs3_ne _ (idxLight_ne_idxHeavy a).symm, hs2_ne _ (idxMulti_ne_idxHeavy a).symm,
      (hs1_B _).1, hal.heavy_B a]
  · intro a b hb
    rw [hs3_ne _ (idxLight_ne_idxHeavy a).symm, hs2_ne _ (idxMulti_ne_idxHeavy a).symm] at hb ⊢
    rw [(hs1_B _).2]
    have hb_old : b ∈ (st (idxHeavy a)).activeB := (hs1_B _).1 ▸ hb
    have hba : b ∈ bipStarOf F a := by
      rw [hal.heavy_B a] at hb_old
      split_ifs at hb_old
      · exact hb_old
      · simp at hb_old
    have hw := hal.heavy_wB a b hb_old
    have hbal : b ∈ orlinAliveB sd Δ := halive_F (a, b) (hstar_edge a b hba)
    by_cases haX : a ∈ searchXA X
    · have hbX : b ∈ searchXB X := (hstar_iff_X a b hba).mp haX
      have hent : entryShift (.inr b) = entryShift (.inl a) :=
        hal.entry_comp _ (mem_searchXA.mp haX) _ (bipGraph_adj_inl_inr.mpr (hstar_edge a b hba))
      simp only [heavyShift', πB', haX, hbX, ↓reduceIte, hent]
      linarith
    · have hb_notX : b ∉ searchXB X := fun hbX => haX ((hstar_iff_X a b hba).mpr hbX)
      simp only [heavyShift', πB', haX, hb_notX, hbal, not_true_eq_false, ↓reduceIte]
      exact hw


end

end Papers.arxiv_1903_09358
