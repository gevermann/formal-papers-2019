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

public import Papers.arxiv_1903_09358.OrlinTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orlin `O(N log N)` Total Augmentations Bound (Section 4.1)

Proves the strongly polynomial `O((r + n) log(r + n))` bound on the total number of augmentations
across all excess-scaling phases of Orlin's algorithm (`main.tex:1170-1171`).

## Main results

* `orlin_augs_bound`: for any valid Orlin trace `IsOrlinTrace c sd snap T`, the total number of
  augmentations satisfies `∑ t ∈ Finset.range (T + 1), (snap t).paths.length ≤ orlinMaxAugs (r+n)`.
-/

namespace Papers.arxiv_1903_09358

public section

variable {r n : ℕ}

/-! ### Per-Supernode Source and Sink Hit Counts -/

/-- Number of augmentations in `ps` starting at supernode `z`. -/
def srcHits (ps : List (List (OrlinArc r n) × Finset (Fin r ⊕ Fin n) × Finset (Fin r ⊕ Fin n)))
    (z : Finset (Fin r ⊕ Fin n)) : ℕ :=
  (ps.filter fun p => decide (p.2.1 = z)).length

/-- Number of augmentations in `ps` ending at supernode `z`. -/
def snkHits (ps : List (List (OrlinArc r n) × Finset (Fin r ⊕ Fin n) × Finset (Fin r ⊕ Fin n)))
    (z : Finset (Fin r ⊕ Fin n)) : ℕ :=
  (ps.filter fun p => decide (p.2.2 = z)).length

private theorem srcHits_nil (z : Finset (Fin r ⊕ Fin n)) : srcHits ([] : List _) z = 0 := by
  unfold srcHits; rfl

private theorem snkHits_nil (z : Finset (Fin r ⊕ Fin n)) : snkHits ([] : List _) z = 0 := by
  unfold snkHits; rfl

private theorem srcHits_cons (p) (rest) (z : Finset (Fin r ⊕ Fin n)) :
    srcHits (p :: rest) z = (if p.2.1 = z then 1 else 0) + srcHits rest z := by
  unfold srcHits
  by_cases h : p.2.1 = z
  · simp [h]; omega
  · simp [h]

private theorem snkHits_cons (p) (rest) (z : Finset (Fin r ⊕ Fin n)) :
    snkHits (p :: rest) z = (if p.2.2 = z then 1 else 0) + snkHits rest z := by
  unfold snkHits
  by_cases h : p.2.2 = z
  · simp [h]; omega
  · simp [h]

theorem validAugSeq_length_eq_sum_srcHits {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} :
    ∀ {f fEnd : Fin r → Fin n → ℝ} {ps},
      ValidAugSeq c sd F_C Δ f ps fEnd →
      ps.length = ∑ z ∈ bipComps F_C, srcHits ps z := by
  intro f fEnd ps
  induction ps generalizing f with
  | nil => intro _; simp [srcHits_nil]
  | cons p rest ih =>
    rcases p with ⟨P, zS, zT⟩
    intro h
    obtain ⟨⟨πA, πB, hP⟩, hrest⟩ := validAugSeq_cons_iff.mp h
    have hih := ih hrest
    simp_rw [srcHits_cons, Finset.sum_add_distrib]
    have h1 : ∑ z ∈ bipComps F_C, (if zS = z then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq]; simp [hP.zS_mem]
    rw [h1, List.length_cons, hih]
    omega

theorem validAugSeq_length_eq_sum_snkHits {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} :
    ∀ {f fEnd : Fin r → Fin n → ℝ} {ps},
      ValidAugSeq c sd F_C Δ f ps fEnd →
      ps.length = ∑ z ∈ bipComps F_C, snkHits ps z := by
  intro f fEnd ps
  induction ps generalizing f with
  | nil => intro _; simp [snkHits_nil]
  | cons p rest ih =>
    rcases p with ⟨P, zS, zT⟩
    intro h
    obtain ⟨⟨πA, πB, hP⟩, hrest⟩ := validAugSeq_cons_iff.mp h
    have hih := ih hrest
    simp_rw [snkHits_cons, Finset.sum_add_distrib]
    have h1 : ∑ z ∈ bipComps F_C, (if zT = z then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq]; simp [hP.zT_mem]
    rw [h1, List.length_cons, hih]
    omega

theorem validAugSeq_imb_eq {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} :
    ∀ {f fEnd : Fin r → Fin n → ℝ} {ps},
      ValidAugSeq c sd F_C Δ f ps fEnd →
      ∀ z ∈ bipComps F_C,
        orlinSetImb sd fEnd z =
          orlinSetImb sd f z - (srcHits ps z : ℝ) * Δ + (snkHits ps z : ℝ) * Δ := by
  intro f fEnd ps
  induction ps generalizing f with
  | nil => intro h z _; rw [validAugSeq_nil_iff.mp h]; simp [srcHits_nil, snkHits_nil]
  | cons p rest ih =>
    rcases p with ⟨P, zS, zT⟩
    intro h z hz
    obtain ⟨⟨πA, πB, hP⟩, hrest⟩ := validAugSeq_cons_iff.mp h
    rw [ih hrest z hz, orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz,
      srcHits_cons, snkHits_cons]
    push_cast
    by_cases hS : z = zS
    · subst hS
      by_cases hT : z = zT
      · subst hT; simp; ring
      · have hTn : zT ≠ z := fun h => hT h.symm
        simp [hT, hTn]; ring
    · have hSn : zS ≠ z := fun h => hS h.symm
      by_cases hT : z = zT
      · subst hT; simp [hS, hSn]; ring
      · have hTn : zT ≠ z := fun h => hT h.symm
        simp [hS, hSn, hT, hTn]

private theorem validAugSeq_srcHits_zero_of_lt {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ {f fEnd : Fin r → Fin n → ℝ} {ps},
      ValidAugSeq c sd F_C Δ f ps fEnd →
      ∀ z ∈ bipComps F_C, orlinSetImb sd f z < (3 / 4 : ℝ) * Δ →
        srcHits ps z = 0 ∧ orlinSetImb sd fEnd z < (3 / 4 : ℝ) * Δ := by
  intro f fEnd ps
  induction ps generalizing f with
  | nil => intro h z _ hlt; rw [validAugSeq_nil_iff.mp h]; exact ⟨srcHits_nil z, hlt⟩
  | cons p rest ih =>
    rcases p with ⟨P, zS, zT⟩
    intro h z hz hlt
    obtain ⟨⟨πA, πB, hP⟩, hrest⟩ := validAugSeq_cons_iff.mp h
    have hneS : z ≠ zS := fun hEq => by linarith [hP.zS_active, hEq ▸ hlt]
    have hlt' : orlinSetImb sd (pushPath Δ f P) z < (3 / 4 : ℝ) * Δ := by
      rw [orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz]
      simp only [hneS, ↓reduceIte, sub_zero]
      by_cases hT : z = zT
      · simp only [hT, ↓reduceIte]; linarith [hP.zT_active]
      · simp only [hT, ↓reduceIte, add_zero]; exact hlt
    obtain ⟨h0, hend⟩ := ih hrest z hz hlt'
    refine ⟨?_, hend⟩
    rw [srcHits_cons]
    have hneS' : zS ≠ z := fun h => hneS h.symm
    simp [hneS', h0]

private theorem validAugSeq_snkHits_zero_of_gt {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ {f fEnd : Fin r → Fin n → ℝ} {ps},
      ValidAugSeq c sd F_C Δ f ps fEnd →
      ∀ z ∈ bipComps F_C, -(3 / 4 : ℝ) * Δ < orlinSetImb sd f z →
        snkHits ps z = 0 ∧ -(3 / 4 : ℝ) * Δ < orlinSetImb sd fEnd z := by
  intro f fEnd ps
  induction ps generalizing f with
  | nil => intro h z _ hgt; rw [validAugSeq_nil_iff.mp h]; exact ⟨snkHits_nil z, hgt⟩
  | cons p rest ih =>
    rcases p with ⟨P, zS, zT⟩
    intro h z hz hgt
    obtain ⟨⟨πA, πB, hP⟩, hrest⟩ := validAugSeq_cons_iff.mp h
    have hneT : z ≠ zT := fun hEq => by linarith [hP.zT_active, hEq ▸ hgt]
    have hgt' : -(3 / 4 : ℝ) * Δ < orlinSetImb sd (pushPath Δ f P) z := by
      rw [orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz]
      simp only [hneT, ↓reduceIte, add_zero]
      by_cases hS : z = zS
      · simp only [hS, ↓reduceIte]; linarith [hP.zS_active]
      · simp only [hS, ↓reduceIte, sub_zero]; exact hgt
    obtain ⟨h0, hend⟩ := ih hrest z hz hgt'
    refine ⟨?_, hend⟩
    rw [snkHits_cons]
    have hneT' : zT ≠ z := fun h => hneT h.symm
    simp [hneT', h0]

private theorem validAugSeq_srcHits_bound {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ {f fEnd : Fin r → Fin n → ℝ} {ps},
      ValidAugSeq c sd F_C Δ f ps fEnd →
      ∀ z ∈ bipComps F_C, 1 ≤ srcHits ps z →
        snkHits ps z = 0 ∧ ((srcHits ps z : ℝ) - 1 / 4) * Δ ≤ orlinSetImb sd f z := by
  intro f fEnd ps
  induction ps generalizing f with
  | nil => intro _ z _ h1; rw [srcHits_nil] at h1; omega
  | cons p rest ih =>
    rcases p with ⟨P, zS, zT⟩
    intro h z hz h1
    obtain ⟨⟨πA, πB, hP⟩, hrest⟩ := validAugSeq_cons_iff.mp h
    have hST : zS ≠ zT := fun hEq => by linarith [hP.zS_active, hP.zT_active, hEq ▸ hP.zS_active]
    by_cases hS : z = zS
    · subst hS
      have hneT : zT ≠ z := fun h => hST h.symm
      have hf' : orlinSetImb sd (pushPath Δ f P) z = orlinSetImb sd f z - Δ := by
        rw [orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz]
        simp [hST]
      have hgt' : -(3 / 4 : ℝ) * Δ < orlinSetImb sd (pushPath Δ f P) z := by
        linarith [hP.zS_active]
      have hsnk0 : snkHits rest z = 0 := (validAugSeq_snkHits_zero_of_gt hΔ hrest z hz hgt').1
      rw [snkHits_cons, srcHits_cons]
      simp only [hneT, ↓reduceIte, zero_add]
      refine ⟨hsnk0, ?_⟩
      by_cases hr0 : srcHits rest z = 0
      · rw [hr0]; push_cast; linarith [hP.zS_active]
      · have hih := (ih hrest z hz (by omega)).2
        rw [hf'] at hih
        push_cast; linarith
    · have hSn : zS ≠ z := fun h => hS h.symm
      rw [srcHits_cons] at h1 ⊢
      simp only [hSn, ↓reduceIte, zero_add] at h1 ⊢
      have hneT : z ≠ zT := by
        intro hEq
        subst hEq
        have hf' : orlinSetImb sd (pushPath Δ f P) z = orlinSetImb sd f z + Δ := by
          rw [orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz]
          simp [hS]
        have hlt' : orlinSetImb sd (pushPath Δ f P) z < (3 / 4 : ℝ) * Δ := by
          linarith [hP.zT_active]
        have h0 := (validAugSeq_srcHits_zero_of_lt hΔ hrest z hz hlt').1
        omega
      have hf' : orlinSetImb sd (pushPath Δ f P) z = orlinSetImb sd f z := by
        rw [orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz]
        simp [hS, hneT]
      obtain ⟨hsnk0, hbd⟩ := ih hrest z hz h1
      rw [hf'] at hbd
      rw [snkHits_cons]
      have hTn : zT ≠ z := fun h => hneT h.symm
      exact ⟨by simp [hTn, hsnk0], hbd⟩

private theorem validAugSeq_snkHits_bound {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {F_C : Finset (Fin r × Fin n)} {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ {f fEnd : Fin r → Fin n → ℝ} {ps},
      ValidAugSeq c sd F_C Δ f ps fEnd →
      ∀ z ∈ bipComps F_C, 1 ≤ snkHits ps z →
        srcHits ps z = 0 ∧ ((snkHits ps z : ℝ) - 1 / 4) * Δ ≤ -orlinSetImb sd f z := by
  intro f fEnd ps
  induction ps generalizing f with
  | nil => intro _ z _ h1; rw [snkHits_nil] at h1; omega
  | cons p rest ih =>
    rcases p with ⟨P, zS, zT⟩
    intro h z hz h1
    obtain ⟨⟨πA, πB, hP⟩, hrest⟩ := validAugSeq_cons_iff.mp h
    have hST : zS ≠ zT := fun hEq => by linarith [hP.zS_active, hP.zT_active, hEq ▸ hP.zS_active]
    by_cases hT : z = zT
    · subst hT
      have hneS : zS ≠ z := hST
      have hf' : orlinSetImb sd (pushPath Δ f P) z = orlinSetImb sd f z + Δ := by
        rw [orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz]
        simp [hneS.symm]
      have hlt' : orlinSetImb sd (pushPath Δ f P) z < (3 / 4 : ℝ) * Δ := by
        linarith [hP.zT_active]
      have hsrc0 : srcHits rest z = 0 := (validAugSeq_srcHits_zero_of_lt hΔ hrest z hz hlt').1
      rw [srcHits_cons, snkHits_cons]
      simp only [hneS, ↓reduceIte, zero_add]
      refine ⟨hsrc0, ?_⟩
      by_cases hr0 : snkHits rest z = 0
      · rw [hr0]; push_cast; linarith [hP.zT_active]
      · have hih := (ih hrest z hz (by omega)).2
        rw [hf'] at hih
        push_cast; linarith
    · have hTn : zT ≠ z := fun h => hT h.symm
      rw [snkHits_cons] at h1 ⊢
      simp only [hTn, ↓reduceIte, zero_add] at h1 ⊢
      have hneS : z ≠ zS := by
        intro hEq
        subst hEq
        have hf' : orlinSetImb sd (pushPath Δ f P) z = orlinSetImb sd f z - Δ := by
          rw [orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz]
          simp [hT]
        have hgt' : -(3 / 4 : ℝ) * Δ < orlinSetImb sd (pushPath Δ f P) z := by
          linarith [hP.zS_active]
        have h0 := (validAugSeq_snkHits_zero_of_gt hΔ hrest z hz hgt').1
        omega
      have hf' : orlinSetImb sd (pushPath Δ f P) z = orlinSetImb sd f z := by
        rw [orlinSetImb_pushPath_super hP.zS_mem hP.chain z hz]
        simp [hneS, hT]
      obtain ⟨hsrc0, hbd⟩ := ih hrest z hz h1
      rw [hf'] at hbd
      rw [srcHits_cons]
      have hSn : zS ≠ z := fun h => hneS h.symm
      exact ⟨by simp [hSn, hsrc0], hbd⟩

/-! ### Component-Merge Partition and Total Distinct Supernodes `≤ 2 * (r + n)` -/

private noncomputable def subComps (F₁ : Finset (Fin r × Fin n))
    (z : Finset (Fin r ⊕ Fin n)) : Finset (Finset (Fin r ⊕ Fin n)) :=
  (bipComps F₁).filter fun u => u ⊆ z

private theorem subComps_biUnion_eq {F₁ F₂ : Finset (Fin r × Fin n)} (hsub : F₁ ⊆ F₂)
    {z : Finset (Fin r ⊕ Fin n)} (hz : z ∈ bipComps F₂) :
    (subComps F₁ z).biUnion id = z := by
  classical
  rcases mem_bipComps.mp hz with ⟨v₀, rfl⟩
  ext v
  simp only [Finset.mem_biUnion, subComps, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨u, ⟨_, hu⟩, hv⟩; exact hu hv
  · intro hv
    refine ⟨bipComp F₁ v, ⟨bipComp_mem_bipComps F₁ v, fun w hw => ?_⟩, mem_bipComp_self F₁ v⟩
    exact mem_bipComp.mpr
      ((mem_bipComp.mp hv).trans (bipGraph_reachable_mono hsub (mem_bipComp.mp hw)))

private theorem subComps_card_pos {F₁ F₂ : Finset (Fin r × Fin n)} (hsub : F₁ ⊆ F₂)
    {z : Finset (Fin r ⊕ Fin n)} (hz : z ∈ bipComps F₂) :
    1 ≤ (subComps F₁ z).card := by
  rcases mem_bipComps.mp hz with ⟨v, rfl⟩
  refine Finset.card_pos.mpr ⟨bipComp F₁ v, Finset.mem_filter.mpr ⟨bipComp_mem_bipComps F₁ v, ?_⟩⟩
  intro w hw
  exact mem_bipComp.mpr (bipGraph_reachable_mono hsub (mem_bipComp.mp hw))

private theorem subComps_card_eq_one_iff {F₁ F₂ : Finset (Fin r × Fin n)} (hsub : F₁ ⊆ F₂)
    {z : Finset (Fin r ⊕ Fin n)} (hz : z ∈ bipComps F₂) :
    (subComps F₁ z).card = 1 ↔ z ∈ bipComps F₁ := by
  constructor
  · intro h1
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
    have hbi := subComps_biUnion_eq hsub hz
    rw [hu_eq, Finset.singleton_biUnion, id_eq] at hbi
    have hu_mem : u ∈ subComps F₁ z := by rw [hu_eq]; exact Finset.mem_singleton_self u
    exact hbi ▸ (Finset.mem_filter.mp hu_mem).1
  · intro hz1
    refine Finset.card_eq_one.mpr ⟨z, ?_⟩
    ext u
    simp only [subComps, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hu1, husub⟩
      rcases mem_bipComps.mp hu1 with ⟨v, rfl⟩
      have hvz : v ∈ z := husub (mem_bipComp_self F₁ v)
      rcases mem_bipComps.mp hz1 with ⟨w, rfl⟩
      exact bipComp_eq_of_mem hvz
    · rintro rfl; exact ⟨hz1, Finset.Subset.rfl⟩

private theorem sum_card_subComps {F₁ F₂ : Finset (Fin r × Fin n)} (hsub : F₁ ⊆ F₂) :
    ∑ z ∈ bipComps F₂, (subComps F₁ z).card = (bipComps F₁).card := by
  classical
  have hdisj : Set.PairwiseDisjoint (bipComps F₂ : Set (Finset (Fin r ⊕ Fin n))) (subComps F₁) := by
    intro z₁ h₁ z₂ h₂ hne
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    rcases mem_bipComps.mp (Finset.mem_filter.mp hu1).1 with ⟨v, rfl⟩
    have hv1 : v ∈ z₁ := (Finset.mem_filter.mp hu1).2 (mem_bipComp_self F₁ v)
    have hv2 : v ∈ z₂ := (Finset.mem_filter.mp hu2).2 (mem_bipComp_self F₁ v)
    exact Finset.disjoint_left.mp (bipComp_disjoint_of_ne h₁ h₂ hne) hv1 hv2
  have hunion : (bipComps F₂).biUnion (subComps F₁) = bipComps F₁ := by
    ext u
    simp only [Finset.mem_biUnion, subComps, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hu1, _⟩; exact hu1
    · intro hu1
      rcases mem_bipComps.mp hu1 with ⟨v, rfl⟩
      refine ⟨bipComp F₂ v, bipComp_mem_bipComps F₂ v, hu1, fun w hw => ?_⟩
      exact mem_bipComp.mpr (bipGraph_reachable_mono hsub (mem_bipComp.mp hw))
  rw [← Finset.card_biUnion hdisj, hunion]

private theorem sum_subComps_minus_one {F₁ F₂ : Finset (Fin r × Fin n)} (hsub : F₁ ⊆ F₂) :
    ∑ z ∈ bipComps F₂ \ bipComps F₁, ((subComps F₁ z).card - 1) =
      (bipComps F₁).card - (bipComps F₂).card := by
  classical
  have hcard_le : (bipComps F₂).card ≤ (bipComps F₁).card := by
    rw [← sum_card_subComps hsub]
    calc (bipComps F₂).card
      _ = ∑ _z ∈ bipComps F₂, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ z ∈ bipComps F₂, (subComps F₁ z).card :=
          Finset.sum_le_sum fun z hz => subComps_card_pos hsub hz
  have hall : ∑ z ∈ bipComps F₂, ((subComps F₁ z).card - 1) + (bipComps F₂).card =
      (bipComps F₁).card := by
    rw [← sum_card_subComps hsub]
    calc ∑ z ∈ bipComps F₂, ((subComps F₁ z).card - 1) + (bipComps F₂).card
      _ = ∑ z ∈ bipComps F₂, ((subComps F₁ z).card - 1) + ∑ _z ∈ bipComps F₂, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ z ∈ bipComps F₂, (((subComps F₁ z).card - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ z ∈ bipComps F₂, (subComps F₁ z).card :=
          Finset.sum_congr rfl fun z hz => Nat.sub_add_cancel (subComps_card_pos hsub hz)
  have hzero : ∑ z ∈ bipComps F₂, ((subComps F₁ z).card - 1) =
      ∑ z ∈ bipComps F₂ \ bipComps F₁, ((subComps F₁ z).card - 1) := by
    symm
    refine Finset.sum_subset Finset.sdiff_subset fun z hz hnot => ?_
    have hz1 : z ∈ bipComps F₁ := by
      by_contra h1
      exact hnot (Finset.mem_sdiff.mpr ⟨hz, h1⟩)
    rw [(subComps_card_eq_one_iff hsub hz).mpr hz1]; rfl
  omega

private theorem step_start_setImb_eq_sum_subComps {c : Fin r × Fin n → ℝ}
    {sd : SupplyDemand (Fin r) (Fin n)} {snap : ℕ → OrlinSnap r n} {T : ℕ}
    (htr : IsOrlinTrace c sd snap T) {t : ℕ} (ht : t < T)
    {z : Finset (Fin r ⊕ Fin n)} (hz : z ∈ bipComps (snap (t + 1)).F_C) :
    orlinSetImb sd (snap (t + 1)).fStart z =
      ∑ u ∈ subComps (snap t).F_C z, orlinSetImb sd (snap t).fEnd u := by
  classical
  -- Step 1: Contracting edges of `D ⊆ F_C (t + 1)` leaves `orlinSetImb · z` unchanged since every
  -- `e ∈ D` has both endpoints in `z` or neither in `z`.
  let D := (snap (t + 1)).F_C \ (snap t).F_C
  have hsame : ∀ e ∈ D, ((.inl e.1 : Fin r ⊕ Fin n) ∈ z ↔ (.inr e.2 : Fin r ⊕ Fin n) ∈ z) := by
    intro e he
    rcases mem_bipComps.mp hz with ⟨v, rfl⟩
    have hadj : (bipGraph (snap (t + 1)).F_C).Adj (.inl e.1) (.inr e.2) :=
      bipGraph_adj_inl_inr.mpr (Finset.mem_sdiff.mp he).1
    simp only [mem_bipComp]
    exact ⟨fun h => h.trans (SimpleGraph.Adj.reachable hadj),
      fun h => h.trans (SimpleGraph.Adj.reachable hadj.symm)⟩
  have hpres : orlinSetImb sd (snap (t + 1)).fStart z = orlinSetImb sd (snap t).fEnd z := by
    suffices hgen : ∀ D' : Finset (Fin r × Fin n), D' ⊆ D →
        orlinSetImb sd (fun a b => if (a, b) ∈ D' then 0 else (snap t).fEnd a b) z =
          orlinSetImb sd (snap t).fEnd z by
      have hf : (snap (t + 1)).fStart =
          fun a b => if (a, b) ∈ D then 0 else (snap t).fEnd a b := by
        funext a b; exact htr.step_fStart_eq t ht a b
      rw [hf]; exact hgen D Finset.Subset.rfl
    intro D'
    induction D' using Finset.induction_on with
    | empty => intro _; simp
    | @insert e D'' hne ih =>
      intro hsub
      have hcf : (fun a b => if (a, b) ∈ insert e D'' then 0 else (snap t).fEnd a b) =
          contractFlow (fun a b => if (a, b) ∈ D'' then 0 else (snap t).fEnd a b) e := by
        funext a b
        rw [contractFlow_apply]
        simp only [Finset.mem_insert]
        by_cases h1 : a = e.1 ∧ b = e.2
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · have hne' : (a, b) ≠ e := fun hEq => h1 ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
          simp [h1, hne']
      rw [hcf, contractFlow_setImb, ih ((Finset.subset_insert _ _).trans hsub)]
      have hiff := hsame e (hsub (Finset.mem_insert_self _ _))
      by_cases ha : (.inl e.1 : Fin r ⊕ Fin n) ∈ z
      · simp [ha, hiff.mp ha]
      · have hb : (.inr e.2 : Fin r ⊕ Fin n) ∉ z := fun hb => ha (hiff.mpr hb)
        simp [ha, hb]
  -- Step 2: Decompose `z` as disjoint union of `subComps (snap t).F_C z`.
  rw [hpres]
  have hdisj : Set.PairwiseDisjoint (subComps (snap t).F_C z : Set (Finset (Fin r ⊕ Fin n))) id :=
    fun u₁ h₁ u₂ h₂ hne =>
      bipComp_disjoint_of_ne (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne
  simp_rw [orlinSetImb_eq_sum]
  have hbi := Finset.sum_biUnion (s := subComps (snap t).F_C z) (t := id)
    (f := orlinVertImb sd (snap t).fEnd) hdisj
  simpa [subComps_biUnion_eq (htr.step_FC_sub t ht) hz] using hbi

private theorem trace_comp_sandwich {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T)
    {t₁ t₂ t₃ : ℕ} (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (h3T : t₃ ≤ T)
    {z : Finset (Fin r ⊕ Fin n)}
    (hz1 : z ∈ bipComps (snap t₁).F_C) (hz3 : z ∈ bipComps (snap t₃).F_C) :
    z ∈ bipComps (snap t₂).F_C := by
  rcases mem_bipComps.mp hz1 with ⟨v, rfl⟩
  have hv3 : bipComp (snap t₃).F_C v = bipComp (snap t₁).F_C v := by
    rcases mem_bipComps.mp hz3 with ⟨w, hw⟩
    have hvw : v ∈ bipComp (snap t₃).F_C w := hw ▸ mem_bipComp_self _ v
    rw [bipComp_eq_of_mem hvw, hw]
  have hsub1 : bipComp (snap t₁).F_C v ⊆ bipComp (snap t₂).F_C v := fun x hx =>
    mem_bipComp.mpr (bipGraph_reachable_mono (trace_FC_mono htr h12 (by omega)) (mem_bipComp.mp hx))
  have hsub2 : bipComp (snap t₂).F_C v ⊆ bipComp (snap t₃).F_C v := fun x hx =>
    mem_bipComp.mpr (bipGraph_reachable_mono (trace_FC_mono htr h23 h3T) (mem_bipComp.mp hx))
  have hEq : bipComp (snap t₂).F_C v = bipComp (snap t₁).F_C v :=
    Finset.Subset.antisymm (hsub2.trans (hv3 ▸ Finset.Subset.rfl)) hsub1
  rw [← hEq]; exact bipComp_mem_bipComps _ v

private theorem card_allSupernodes_le {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T) :
    ∀ k ≤ T,
      ((Finset.range (k + 1)).biUnion fun t => bipComps (snap t).F_C).card +
        (bipComps (snap k).F_C).card ≤ 2 * (r + n) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    simp [htr.init_FC, card_bipComps_empty]
    omega
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    have hsub : (snap k).F_C ⊆ (snap (k + 1)).F_C := htr.step_FC_sub k (by omega)
    have hunion_sub : ((Finset.range (k + 2)).biUnion fun t => bipComps (snap t).F_C) ⊆
        ((Finset.range (k + 1)).biUnion fun t => bipComps (snap t).F_C) ∪
          (bipComps (snap (k + 1)).F_C \ bipComps (snap k).F_C) := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨t, ht, hzt⟩
      rw [Finset.mem_range] at ht
      by_cases hlt : t < k + 1
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr hlt, hzt⟩)
      · have hEq : t = k + 1 := by omega
        subst hEq
        by_cases hprev : z ∈ bipComps (snap k).F_C
        · exact Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hprev⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzt, hprev⟩)
    have hnew_le : (bipComps (snap (k + 1)).F_C \ bipComps (snap k).F_C).card ≤
        (bipComps (snap k).F_C).card - (bipComps (snap (k + 1)).F_C).card := by
      rw [← sum_subComps_minus_one hsub]
      calc (bipComps (snap (k + 1)).F_C \ bipComps (snap k).F_C).card
        _ = ∑ _z ∈ bipComps (snap (k + 1)).F_C \ bipComps (snap k).F_C, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ z ∈ bipComps (snap (k + 1)).F_C \ bipComps (snap k).F_C,
              ((subComps (snap k).F_C z).card - 1) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hz2 := (Finset.mem_sdiff.mp hz).1
            have hz1 := (Finset.mem_sdiff.mp hz).2
            have hpos := subComps_card_pos hsub hz2
            have hne1 : (subComps (snap k).F_C z).card ≠ 1 := fun h1 =>
              hz1 ((subComps_card_eq_one_iff hsub hz2).mp h1)
            omega
    have hcard_u : ((Finset.range (k + 2)).biUnion fun t => bipComps (snap t).F_C).card ≤
        ((Finset.range (k + 1)).biUnion fun t => bipComps (snap t).F_C).card +
          (bipComps (snap (k + 1)).F_C \ bipComps (snap k).F_C).card :=
      (Finset.card_le_card hunion_sub).trans (Finset.card_union_le _ _)
    have hcard_mono : (bipComps (snap (k + 1)).F_C).card ≤ (bipComps (snap k).F_C).card := by
      rw [← sum_card_subComps hsub]
      calc (bipComps (snap (k + 1)).F_C).card
        _ = ∑ _z ∈ bipComps (snap (k + 1)).F_C, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ z ∈ bipComps (snap (k + 1)).F_C, (subComps (snap k).F_C z).card :=
            Finset.sum_le_sum fun z hz => subComps_card_pos hsub hz
    have hcard_u' : ((Finset.range (k + 1 + 1)).biUnion fun t => bipComps (snap t).F_C).card ≤
        ((Finset.range (k + 1)).biUnion fun t => bipComps (snap t).F_C).card +
          (bipComps (snap (k + 1)).F_C \ bipComps (snap k).F_C).card := hcard_u
    omega

/-! ### Main `O(N log N)` Total Augmentations Theorem -/

/-- **Orlin `O(N log N)` Total Augmentations Bound**:
Across all phases `0 .. T` of any valid Orlin trace, the total number of augmentations is at most
`orlinMaxAugs (r + n) = 4 * (r + n) * (orlinEpochLen (r + n) + 1) + 10 * (r + n) + 2`. -/
theorem orlin_augs_bound {c : Fin r × Fin n → ℝ} {sd : SupplyDemand (Fin r) (Fin n)}
    {snap : ℕ → OrlinSnap r n} {T : ℕ} (htr : IsOrlinTrace c sd snap T) (hN : 1 ≤ r + n) :
    ∑ t ∈ Finset.range (T + 1), (snap t).paths.length ≤ orlinMaxAugs (r + n) := by
  classical
  -- Phase 0 has at most 2 augmentations (`orlinPosExcess 0 = Δ_0`, each aug drops by `≥ Δ_0 / 2`).
  have hphase0 : (snap 0).paths.length ≤ 2 := by
    have hΔ0 := htr.pos_Δ 0 (Nat.zero_le T)
    have hdrop := validAugSeq_posExcess_le hΔ0 (htr.aug_seq 0 (Nat.zero_le T))
    have hnn := orlinPosExcess_nonneg sd (snap 0).F_C (snap 0).fEnd
    rw [htr.init_FC] at hnn
    rw [htr.init_FC, htr.init_fStart, orlinPosExcess_empty_zero, ← htr.init_Δ] at hdrop
    have hR : ((snap 0).paths.length : ℝ) ≤ (2 : ℕ) := by push_cast; nlinarith
    exact_mod_cast hR
  -- For each phase `t + 1` (`t < T`), choose the charged side `useSrc t` so EVERY pre-contraction
  -- component `u ∈ bipComps (snap t).F_C` has charged-side imbalance `< (3 / 2) * Δ_{t + 1}`.
  let useSrc (t : ℕ) : Bool :=
    (snap t).endedNoExcess || decide ((snap (t + 1)).Δ < (snap t).Δ / 2)
  let hits (t : ℕ) (z : Finset (Fin r ⊕ Fin n)) : ℕ :=
    if useSrc t then srcHits (snap (t + 1)).paths z else snkHits (snap (t + 1)).paths z
  have hlen_hits : ∀ t < T,
      (snap (t + 1)).paths.length = ∑ z ∈ bipComps (snap (t + 1)).F_C, hits t z := by
    intro t ht
    dsimp only [hits]
    cases useSrc t
    · exact validAugSeq_length_eq_sum_snkHits (htr.aug_seq (t + 1) ht)
    · exact validAugSeq_length_eq_sum_srcHits (htr.aug_seq (t + 1) ht)
  -- Per-component pre-contraction bound `< (3 / 2) * Δ_{t + 1}` on the charged side.
  have hpre_u : ∀ t < T, ∀ u ∈ bipComps (snap t).F_C,
      (if useSrc t then orlinSetImb sd (snap t).fEnd u else -orlinSetImb sd (snap t).fEnd u) <
        (3 / 2 : ℝ) * (snap (t + 1)).Δ := by
    intro t ht u hu
    have hΔ1 := htr.pos_Δ (t + 1) ht
    have hstop := htr.end_stopped t (Nat.le_of_lt ht)
    rcases htr.step_Δ_cases t ht with hhalf | ⟨_, _, _, _, hmax⟩
    · have hnotlt : ¬((snap (t + 1)).Δ < (snap t).Δ / 2) := by linarith
      have huse : useSrc t = (snap t).endedNoExcess := by simp [useSrc, hnotlt]
      rw [huse]
      cases hbool : (snap t).endedNoExcess
      · simp only [hbool, Bool.false_eq_true, ↓reduceIte] at hstop ⊢
        linarith [hstop u hu]
      · simp only [hbool, ↓reduceIte] at hstop ⊢
        linarith [hstop u hu]
    · by_cases hlt : (snap (t + 1)).Δ < (snap t).Δ / 2
      · have huse : useSrc t = true := by simp [useSrc, hlt]
        rw [huse]
        simp only [↓reduceIte]
        linarith [hmax u hu]
      · have hhalf : (snap (t + 1)).Δ = (snap t).Δ / 2 :=
          le_antisymm (htr.step_Δ_le t ht) (not_lt.mp hlt)
        have huse : useSrc t = (snap t).endedNoExcess := by simp [useSrc, hlt]
        rw [huse]
        cases hbool : (snap t).endedNoExcess
        · simp only [hbool, Bool.false_eq_true, ↓reduceIte] at hstop ⊢
          linarith [hstop u hu]
        · simp only [hbool, ↓reduceIte] at hstop ⊢
          linarith [hstop u hu]
  -- Bound `hits t z` in terms of `m = (subComps (snap t).F_C z).card`:
  -- specifically, `hits t z ≤ 1` when `m = 1`, and `hits t z ≤ 4 * (m - 1)` when `m ≥ 2`.
  have hhits_sub : ∀ t < T, ∀ z ∈ bipComps (snap (t + 1)).F_C,
      ((hits t z : ℝ) - 1 / 4) * (snap (t + 1)).Δ <
        (3 / 2 : ℝ) * ((subComps (snap t).F_C z).card : ℝ) * (snap (t + 1)).Δ := by
    intro t ht z hz
    have hΔ1 := htr.pos_Δ (t + 1) ht
    have hm_pos : 1 ≤ (subComps (snap t).F_C z).card :=
      subComps_card_pos (htr.step_FC_sub t ht) hz
    have hsum_lt :
        (if useSrc t then orlinSetImb sd (snap (t + 1)).fStart z
          else -orlinSetImb sd (snap (t + 1)).fStart z) <
          (3 / 2 : ℝ) * ((subComps (snap t).F_C z).card : ℝ) * (snap (t + 1)).Δ := by
      rw [step_start_setImb_eq_sum_subComps htr ht hz]
      have hne : (subComps (snap t).F_C z).Nonempty := Finset.card_pos.mp hm_pos
      cases huse : useSrc t
      · simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.sum_neg_distrib]
        calc ∑ u ∈ subComps (snap t).F_C z, -orlinSetImb sd (snap t).fEnd u
          _ < ∑ _u ∈ subComps (snap t).F_C z, (3 / 2 : ℝ) * (snap (t + 1)).Δ := by
              refine Finset.sum_lt_sum_of_nonempty hne fun u hu => ?_
              have h1 := hpre_u t ht u (Finset.mem_filter.mp hu).1
              simpa [huse] using h1
          _ = ((subComps (snap t).F_C z).card : ℝ) * ((3 / 2 : ℝ) * (snap (t + 1)).Δ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (3 / 2 : ℝ) * ((subComps (snap t).F_C z).card : ℝ) * (snap (t + 1)).Δ := by ring
      · simp only [↓reduceIte]
        calc ∑ u ∈ subComps (snap t).F_C z, orlinSetImb sd (snap t).fEnd u
          _ < ∑ _u ∈ subComps (snap t).F_C z, (3 / 2 : ℝ) * (snap (t + 1)).Δ := by
              refine Finset.sum_lt_sum_of_nonempty hne fun u hu => ?_
              have h1 := hpre_u t ht u (Finset.mem_filter.mp hu).1
              simpa [huse] using h1
          _ = ((subComps (snap t).F_C z).card : ℝ) * ((3 / 2 : ℝ) * (snap (t + 1)).Δ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (3 / 2 : ℝ) * ((subComps (snap t).F_C z).card : ℝ) * (snap (t + 1)).Δ := by ring
    by_cases h0 : hits t z = 0
    · rw [h0]; push_cast
      have hm1 : (1 : ℝ) ≤ (subComps (snap t).F_C z).card := by exact_mod_cast hm_pos
      nlinarith
    · have hge1 : 1 ≤ hits t z := by omega
      cases huse : useSrc t
      · simp only [hits, huse, Bool.false_eq_true, ↓reduceIte] at hge1 ⊢
        have hbd := (validAugSeq_snkHits_bound hΔ1 (htr.aug_seq (t + 1) ht) z hz hge1).2
        simp only [huse, Bool.false_eq_true, ↓reduceIte] at hsum_lt
        linarith
      · simp only [hits, huse, ↓reduceIte] at hge1 ⊢
        have hbd := (validAugSeq_srcHits_bound hΔ1 (htr.aug_seq (t + 1) ht) z hz hge1).2
        simp only [huse, ↓reduceIte] at hsum_lt
        linarith
  have hhits_unmerged_le1 : ∀ t < T, ∀ z ∈ bipComps (snap (t + 1)).F_C,
      z ∈ bipComps (snap t).F_C → hits t z ≤ 1 := by
    intro t ht z hz hz_prev
    have hΔ1 := htr.pos_Δ (t + 1) ht
    have hlt := hhits_sub t ht z hz
    rw [(subComps_card_eq_one_iff (htr.step_FC_sub t ht) hz).mpr hz_prev] at hlt
    push_cast at hlt
    have hlt2 : (hits t z : ℝ) < (2 : ℕ) := by push_cast; nlinarith
    have hnat : hits t z < 2 := by exact_mod_cast hlt2
    omega
  have hhits_new_le : ∀ t < T, ∀ z ∈ bipComps (snap (t + 1)).F_C \ bipComps (snap t).F_C,
      hits t z ≤ 4 * ((subComps (snap t).F_C z).card - 1) := by
    intro t ht z hz
    have hz2 := (Finset.mem_sdiff.mp hz).1
    have hz1 := (Finset.mem_sdiff.mp hz).2
    have hΔ1 := htr.pos_Δ (t + 1) ht
    have hlt := hhits_sub t ht z hz2
    have hm_pos := subComps_card_pos (htr.step_FC_sub t ht) hz2
    have hm_ne1 : (subComps (snap t).F_C z).card ≠ 1 := fun h1 =>
      hz1 ((subComps_card_eq_one_iff (htr.step_FC_sub t ht) hz2).mp h1)
    have hm_ge2 : 2 ≤ (subComps (snap t).F_C z).card := by omega
    have hm_ge2R : (2 : ℝ) ≤ (subComps (snap t).F_C z).card := by exact_mod_cast hm_ge2
    have hR : (hits t z : ℝ) < (2 * (subComps (snap t).F_C z).card : ℕ) := by
      push_cast; nlinarith
    have hnat : hits t z < 2 * (subComps (snap t).F_C z).card := by exact_mod_cast hR
    omega
  -- Split the sum over `t ∈ range T` into 3 buckets:
  -- (A) Newly born `z ∉ bipComps (snap t).F_C`
  -- (B) Unmerged Regime 1 `z ∈ bipComps (snap t).F_C ∧ Δ_{t+1} ≤ 4 * |supply(z)|`
  -- (C) Unmerged Regime 2 `z ∈ bipComps (snap t).F_C ∧ 4 * |supply(z)| < Δ_{t+1}`
  let allZ : Finset (Finset (Fin r ⊕ Fin n)) :=
    (Finset.range (T + 1)).biUnion fun t => bipComps (snap t).F_C
  have hallZ_card : allZ.card ≤ 2 * (r + n) := by
    have h := card_allSupernodes_le htr T le_rfl
    dsimp only [allZ]
    omega
  have hmem_allZ : ∀ t ≤ T, ∀ z ∈ bipComps (snap t).F_C, z ∈ allZ := fun t ht z hz =>
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by omega), hz⟩
  let bucketA (t : ℕ) : ℕ :=
    ∑ z ∈ bipComps (snap (t + 1)).F_C \ bipComps (snap t).F_C, hits t z
  let bucketB (t : ℕ) : ℕ :=
    ∑ z ∈ allZ, if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
        (snap (t + 1)).Δ ≤ 4 * |orlinSetSupply sd z| then hits t z else 0
  let bucketC (t : ℕ) : ℕ :=
    ∑ z ∈ allZ, if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
        4 * |orlinSetSupply sd z| < (snap (t + 1)).Δ then hits t z else 0
  have hsplit_t : ∀ t < T, (snap (t + 1)).paths.length = bucketA t + bucketB t + bucketC t := by
    intro t ht
    rw [hlen_hits t ht]
    have hBC : bucketB t + bucketC t =
        ∑ z ∈ (bipComps (snap (t + 1)).F_C).filter (fun z => z ∈ bipComps (snap t).F_C),
          hits t z := by
      dsimp only [bucketB, bucketC]
      rw [← Finset.sum_add_distrib]
      have hcomb : ∀ z ∈ allZ,
          (if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
              (snap (t + 1)).Δ ≤ 4 * |orlinSetSupply sd z| then hits t z else 0) +
          (if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
              4 * |orlinSetSupply sd z| < (snap (t + 1)).Δ then hits t z else 0) =
          if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C then hits t z else 0 := by
        intro z _
        by_cases h1 : z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C
        · by_cases h2 : (snap (t + 1)).Δ ≤ 4 * |orlinSetSupply sd z|
          · have h3 : ¬(4 * |orlinSetSupply sd z| < (snap (t + 1)).Δ) := not_lt.mpr h2
            simp [h1.1, h1.2, h2, h3]
          · have h3 : 4 * |orlinSetSupply sd z| < (snap (t + 1)).Δ := not_le.mp h2
            simp [h1.1, h1.2, h2, h3]
        · rcases not_and_or.mp h1 with hna | hnb
          · simp [hna]
          · simp [hnb]
      rw [Finset.sum_congr rfl hcomb]
      have hsub_all : (bipComps (snap (t + 1)).F_C).filter (fun z => z ∈ bipComps (snap t).F_C) ⊆
          allZ := fun z hz => hmem_allZ (t + 1) ht z (Finset.mem_filter.mp hz).1
      rw [← Finset.sum_subset hsub_all]
      · refine Finset.sum_congr rfl fun z hz => ?_
        have h := Finset.mem_filter.mp hz
        simp [h.1, h.2]
      · intro z _ hnot
        simp only [Finset.mem_filter] at hnot
        simp [hnot]
    rw [add_assoc, hBC]
    dsimp only [bucketA]
    have hdisj : Disjoint (bipComps (snap (t + 1)).F_C \ bipComps (snap t).F_C)
        ((bipComps (snap (t + 1)).F_C).filter fun z => z ∈ bipComps (snap t).F_C) :=
      Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : (bipComps (snap (t + 1)).F_C \ bipComps (snap t).F_C) ∪
        ((bipComps (snap (t + 1)).F_C).filter fun z => z ∈ bipComps (snap t).F_C) =
        bipComps (snap (t + 1)).F_C := by
      ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
      by_cases h : z ∈ bipComps (snap t).F_C <;> simp [h]
    rw [← Finset.sum_union hdisj, hunion]
  -- Bucket A bound: telescopes to `≤ 4 * (r + n)`.
  have hsumA : ∑ t ∈ Finset.range T, bucketA t ≤ 4 * (r + n) := by
    have hstepA : ∀ t < T, bucketA t ≤
        4 * ((bipComps (snap t).F_C).card - (bipComps (snap (t + 1)).F_C).card) := by
      intro t ht
      rw [← sum_subComps_minus_one (htr.step_FC_sub t ht), Finset.mul_sum]
      exact Finset.sum_le_sum fun z hz => hhits_new_le t ht z hz
    have htele : ∀ k ≤ T,
        ∑ t ∈ Finset.range k,
            ((bipComps (snap t).F_C).card - (bipComps (snap (t + 1)).F_C).card) +
          (bipComps (snap k).F_C).card = (bipComps (snap 0).F_C).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ]
        have hih := ih (by omega)
        have hsub := htr.step_FC_sub k (by omega)
        have hmono : (bipComps (snap (k + 1)).F_C).card ≤ (bipComps (snap k).F_C).card := by
          rw [← sum_card_subComps hsub]
          calc (bipComps (snap (k + 1)).F_C).card
            _ = ∑ _z ∈ bipComps (snap (k + 1)).F_C, 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ z ∈ bipComps (snap (k + 1)).F_C, (subComps (snap k).F_C z).card :=
                Finset.sum_le_sum fun z hz => subComps_card_pos hsub hz
        omega
    calc ∑ t ∈ Finset.range T, bucketA t
      _ ≤ ∑ t ∈ Finset.range T,
            4 * ((bipComps (snap t).F_C).card - (bipComps (snap (t + 1)).F_C).card) :=
          Finset.sum_le_sum fun t ht => hstepA t (Finset.mem_range.mp ht)
      _ = 4 * ∑ t ∈ Finset.range T,
            ((bipComps (snap t).F_C).card - (bipComps (snap (t + 1)).F_C).card) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (bipComps (snap 0).F_C).card := by
          have := htele T le_rfl; omega
      _ = 4 * (r + n) := by rw [htr.init_FC, card_bipComps_empty]
  -- Bucket B bound: each `z ∈ allZ` contributes at most `orlinEpochLen (r + n) + 1` hits.
  have hsumB : ∑ t ∈ Finset.range T, bucketB t ≤ 2 * (r + n) * (orlinEpochLen (r + n) + 1) := by
    set L := orlinEpochLen (r + n)
    dsimp only [bucketB]
    rw [Finset.sum_comm]
    have hperZ : ∀ z ∈ allZ,
        ∑ t ∈ Finset.range T,
          (if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
              (snap (t + 1)).Δ ≤ 4 * |orlinSetSupply sd z| then hits t z else 0) ≤ L + 1 := by
      intro z _
      let S1 := (Finset.range T).filter fun t =>
        z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
        (snap (t + 1)).Δ ≤ 4 * |orlinSetSupply sd z|
      have hle_card : ∑ t ∈ Finset.range T,
          (if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
              (snap (t + 1)).Δ ≤ 4 * |orlinSetSupply sd z| then hits t z else 0) ≤ S1.card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_le_sum fun t ht => ?_
        split_ifs with h
        · exact hhits_unmerged_le1 t (Finset.mem_range.mp ht) z h.1 h.2.1
        · exact Nat.zero_le _
      refine hle_card.trans ?_
      by_cases hemp : S1 = ∅
      · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · have hne : S1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        let t0 := S1.min' hne
        have ht0_mem : t0 ∈ S1 := Finset.min'_mem S1 hne
        have ht0_lt : t0 < T := Finset.mem_range.mp (Finset.mem_filter.mp ht0_mem).1
        have ht0_p := (Finset.mem_filter.mp ht0_mem).2
        have hsub_Icc : S1 ⊆ Finset.Icc t0 (t0 + L) := by
          intro t ht
          have hge : t0 ≤ t := Finset.min'_le S1 t ht
          have ht_lt : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          have ht_z : z ∈ bipComps (snap (t + 1)).F_C := (Finset.mem_filter.mp ht).2.1
          refine Finset.mem_Icc.mpr ⟨hge, ?_⟩
          by_contra hgt
          have hT_big : (t0 + 1) + L < T := by omega
          have hnot := orlin_forced_contraction_of_supply htr hN ht0_p.1 ht0_p.2.2 hT_big
          have hsand := trace_comp_sandwich htr (t₁ := t0 + 1) (t₂ := t0 + 1 + L + 1)
            (t₃ := t + 1) (by omega) (by omega) ht_lt ht0_p.1 ht_z
          exact hnot hsand
        calc S1.card
          _ ≤ (Finset.Icc t0 (t0 + L)).card := Finset.card_le_card hsub_Icc
          _ = L + 1 := by rw [Nat.card_Icc]; omega
    calc ∑ z ∈ allZ, ∑ t ∈ Finset.range T,
          (if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
              (snap (t + 1)).Δ ≤ 4 * |orlinSetSupply sd z| then hits t z else 0)
      _ ≤ ∑ _z ∈ allZ, (L + 1) := Finset.sum_le_sum hperZ
      _ = allZ.card * (L + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (r + n) * (L + 1) := Nat.mul_le_mul_right _ hallZ_card
  -- Bucket C bound: each `z ∈ allZ` has at most 1 hit in Regime 2 across the entire trace!
  have hsumC : ∑ t ∈ Finset.range T, bucketC t ≤ 2 * (r + n) := by
    dsimp only [bucketC]
    rw [Finset.sum_comm]
    have hperZ : ∀ z ∈ allZ,
        ∑ t ∈ Finset.range T,
          (if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
              4 * |orlinSetSupply sd z| < (snap (t + 1)).Δ then hits t z else 0) ≤ 1 := by
      intro z _
      let S2 := (Finset.range T).filter fun t =>
        z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
        4 * |orlinSetSupply sd z| < (snap (t + 1)).Δ ∧ 1 ≤ hits t z
      have hle_card : ∑ t ∈ Finset.range T,
          (if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
              4 * |orlinSetSupply sd z| < (snap (t + 1)).Δ then hits t z else 0) ≤ S2.card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_le_sum fun t ht => ?_
        split_ifs with h1 h2
        · exact hhits_unmerged_le1 t (Finset.mem_range.mp ht) z h1.1 h1.2.1
        · have h0 : hits t z = 0 := by
            by_contra hne
            exact h2 ⟨h1.1, h1.2.1, h1.2.2, by omega⟩
          omega
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      refine hle_card.trans ?_
      refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
      by_contra hne
      -- WLOG `t₁ < t₂` (symmetric by swapping).
      suffices hno_lt : ∀ a b, a ∈ S2 → b ∈ S2 → a < b → False by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hno_lt t₁ t₂ ht₁ ht₂ hlt
        · exact hno_lt t₂ t₁ ht₂ ht₁ hgt
      intro a b ha hb hab
      have ha_lt : a < T := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb_lt : b < T := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      obtain ⟨ha_z1, ha_z0, ha_reg2, ha_hit⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hb_z1, _, hb_reg2, hb_hit⟩ := (Finset.mem_filter.mp hb).2
      have hΔa := htr.pos_Δ (a + 1) ha_lt
      -- At phase `a + 1`, `hits a z = 1` forces `orlinSetImb sd (snap (a + 1)).fEnd z = supply(z)`.
      have hhit_eq1 : hits a z = 1 :=
        le_antisymm (hhits_unmerged_le1 a ha_lt z ha_z1 ha_z0) ha_hit
      have hend_eq_sup : orlinSetImb sd (snap (a + 1)).fEnd z = orlinSetSupply sd z := by
        obtain ⟨k, hk⟩ := htr.int_start (a + 1) ha_lt
        let Sst := orlinSupp (snap (a + 1)).fStart
        let m : ℤ := ∑ e ∈ Sst,
          ((if (.inr e.2 : Fin r ⊕ Fin n) ∈ z then (k e.1 e.2 : ℤ) else 0) -
           (if (.inl e.1 : Fin r ⊕ Fin n) ∈ z then (k e.1 e.2 : ℤ) else 0))
        have hnn_st : ∀ x y, 0 ≤ (snap (a + 1)).fStart x y := fun x y => by
          rw [hk]; positivity
        have hstart_eq : orlinSetImb sd (snap (a + 1)).fStart z =
            orlinSetSupply sd z + (m : ℝ) * (snap (a + 1)).Δ := by
          have hdiff := orlinSetSupply_sub_setImb_eq (sd := sd) hnn_st z
          have hcast : (m : ℝ) * (snap (a + 1)).Δ =
              -(orlinSetSupply sd z - orlinSetImb sd (snap (a + 1)).fStart z) := by
            rw [hdiff]
            simp only [m, Int.cast_sum, Int.cast_sub, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases h1 : (.inl e.1 : Fin r ⊕ Fin n) ∈ z <;>
              by_cases h2 : (.inr e.2 : Fin r ⊕ Fin n) ∈ z <;>
              simp [h1, h2, hk]
          linarith
        have himb_end := validAugSeq_imb_eq (htr.aug_seq (a + 1) ha_lt) z ha_z1
        have hpre_bound := hpre_u a ha_lt z ha_z0
        have hst_eq_prev : orlinSetImb sd (snap (a + 1)).fStart z =
            orlinSetImb sd (snap a).fEnd z := by
          rw [step_start_setImb_eq_sum_subComps htr ha_lt ha_z1]
          have hsc : subComps (snap a).F_C z = {z} := by
            ext u
            simp only [subComps, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hu, hus⟩
              rcases mem_bipComps.mp hu with ⟨v, rfl⟩
              rcases mem_bipComps.mp ha_z0 with ⟨w, rfl⟩
              exact bipComp_eq_of_mem (hus (mem_bipComp_self _ v))
            · rintro rfl; exact ⟨ha_z0, Finset.Subset.rfl⟩
          rw [hsc, Finset.sum_singleton]
        have hsup_lo : -|orlinSetSupply sd z| ≤ orlinSetSupply sd z := neg_abs_le _
        have hsup_hi : orlinSetSupply sd z ≤ |orlinSetSupply sd z| := le_abs_self _
        cases huse : useSrc a
        · simp only [hits, huse, Bool.false_eq_true, ↓reduceIte] at hhit_eq1
          obtain ⟨hsrc0, hbd⟩ := validAugSeq_snkHits_bound hΔa (htr.aug_seq (a + 1) ha_lt)
            z ha_z1 (by omega)
          simp only [huse, Bool.false_eq_true, ↓reduceIte] at hpre_bound
          rw [hhit_eq1] at hbd
          have hm_lt0 : (m : ℝ) < 0 := by nlinarith
          have hm_gt2 : (-2 : ℝ) < (m : ℝ) := by nlinarith
          have hm_int : m = -1 := by
            have h1 : m < 0 := by exact_mod_cast hm_lt0
            have h2 : -2 < m := by exact_mod_cast hm_gt2
            omega
          rw [himb_end, hsrc0, hhit_eq1, hstart_eq, hm_int]
          push_cast; ring
        · simp only [hits, huse, ↓reduceIte] at hhit_eq1
          obtain ⟨hsnk0, hbd⟩ := validAugSeq_srcHits_bound hΔa (htr.aug_seq (a + 1) ha_lt)
            z ha_z1 (by omega)
          simp only [huse, ↓reduceIte] at hpre_bound
          rw [hhit_eq1] at hbd
          have hm_gt0 : (0 : ℝ) < (m : ℝ) := by nlinarith
          have hm_lt2 : (m : ℝ) < 2 := by nlinarith
          have hm_int : m = 1 := by
            have h1 : 0 < m := by exact_mod_cast hm_gt0
            have h2 : m < 2 := by exact_mod_cast hm_lt2
            omega
          rw [himb_end, hsnk0, hhit_eq1, hstart_eq, hm_int]
          push_cast; ring
      -- Induct forward from `a + 1` to `b + 1`: `z` remains untouched and ends with `supply(z)`.
      have hstay : ∀ k, a + 1 + k ≤ b + 1 →
          orlinSetImb sd (snap (a + 1 + k)).fEnd z = orlinSetSupply sd z ∧
          (0 < k → srcHits (snap (a + 1 + k)).paths z = 0 ∧
            snkHits (snap (a + 1 + k)).paths z = 0) := by
        intro k
        induction k with
        | zero => intro _; exact ⟨by simpa using hend_eq_sup, fun h => by omega⟩
        | succ k ih =>
          intro hle
          have hprev := (ih (by omega)).1
          set j := a + 1 + k
          have hj_lt : j < T := by omega
          have hz_j : z ∈ bipComps (snap j).F_C :=
            trace_comp_sandwich htr (t₁ := a + 1) (t₂ := j) (t₃ := b + 1)
              (by omega) (by omega) hb_lt ha_z1 hb_z1
          have hz_j1 : z ∈ bipComps (snap (j + 1)).F_C :=
            trace_comp_sandwich htr (t₁ := a + 1) (t₂ := j + 1) (t₃ := b + 1)
              (by omega) (by omega) hb_lt ha_z1 hb_z1
          have hst_j1 : orlinSetImb sd (snap (j + 1)).fStart z = orlinSetSupply sd z := by
            rw [step_start_setImb_eq_sum_subComps htr hj_lt hz_j1]
            have hsc : subComps (snap j).F_C z = {z} := by
              ext u
              simp only [subComps, Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hu, hus⟩
                rcases mem_bipComps.mp hu with ⟨v, rfl⟩
                rcases mem_bipComps.mp hz_j with ⟨w, rfl⟩
                exact bipComp_eq_of_mem (hus (mem_bipComp_self _ v))
              · rintro rfl; exact ⟨hz_j, Finset.Subset.rfl⟩
            rw [hsc, Finset.sum_singleton, hprev]
          have hΔ_j1 : 0 < (snap (j + 1)).Δ := htr.pos_Δ (j + 1) hj_lt
          have hΔ_ge : (snap (b + 1)).Δ ≤ (snap (j + 1)).Δ := by
            have hpow := trace_Δ_pow_le htr (t := j + 1) (k := (b + 1) - (j + 1)) (by omega)
            rw [show j + 1 + ((b + 1) - (j + 1)) = b + 1 by omega] at hpow
            have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((b + 1) - (j + 1)) :=
              one_le_pow₀ (by norm_num)
            have hdiv : (snap (j + 1)).Δ / (2 : ℝ) ^ ((b + 1) - (j + 1)) ≤ (snap (j + 1)).Δ :=
              div_le_self (le_of_lt hΔ_j1) h2ge1
            linarith
          have hlt_src :
              orlinSetImb sd (snap (j + 1)).fStart z < (3 / 4 : ℝ) * (snap (j + 1)).Δ := by
            rw [hst_j1]; linarith [le_abs_self (orlinSetSupply sd z)]
          have hgt_snk :
              -(3 / 4 : ℝ) * (snap (j + 1)).Δ < orlinSetImb sd (snap (j + 1)).fStart z := by
            rw [hst_j1]; linarith [neg_abs_le (orlinSetSupply sd z)]
          have hsrc0 := (validAugSeq_srcHits_zero_of_lt hΔ_j1 (htr.aug_seq (j + 1) hj_lt)
            z hz_j1 hlt_src).1
          have hsnk0 := (validAugSeq_snkHits_zero_of_gt hΔ_j1 (htr.aug_seq (j + 1) hj_lt)
            z hz_j1 hgt_snk).1
          have hend_j1 : orlinSetImb sd (snap (j + 1)).fEnd z = orlinSetSupply sd z := by
            rw [validAugSeq_imb_eq (htr.aug_seq (j + 1) hj_lt) z hz_j1, hsrc0, hsnk0, hst_j1]
            simp
          have hj_eq : a + 1 + (k + 1) = j + 1 := by omega
          rw [hj_eq]
          exact ⟨hend_j1, fun _ => ⟨hsrc0, hsnk0⟩⟩
      have hb_zero := (hstay (b - a) (by omega)).2 (by omega)
      rw [show a + 1 + (b - a) = b + 1 by omega] at hb_zero
      dsimp only [hits] at hb_hit
      cases huse : useSrc b
      · simp only [huse, Bool.false_eq_true, ↓reduceIte] at hb_hit; omega
      · simp only [huse, ↓reduceIte] at hb_hit; omega
    calc ∑ z ∈ allZ, ∑ t ∈ Finset.range T,
          (if z ∈ bipComps (snap (t + 1)).F_C ∧ z ∈ bipComps (snap t).F_C ∧
              4 * |orlinSetSupply sd z| < (snap (t + 1)).Δ then hits t z else 0)
      _ ≤ ∑ _z ∈ allZ, 1 := Finset.sum_le_sum hperZ
      _ = allZ.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 2 * (r + n) := hallZ_card
  -- Combine phase 0 + buckets A, B, C.
  rw [Finset.sum_range_succ']
  have hsum_pos : ∑ t ∈ Finset.range T, (snap (t + 1)).paths.length =
      (∑ t ∈ Finset.range T, bucketA t) +
      (∑ t ∈ Finset.range T, bucketB t) +
      (∑ t ∈ Finset.range T, bucketC t) := by
    rw [Finset.sum_congr rfl fun t ht => hsplit_t t (Finset.mem_range.mp ht),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsum_pos]
  rw [orlinMaxAugs_eq]
  have h24 : 2 * (r + n) * (orlinEpochLen (r + n) + 1) ≤
      4 * (r + n) * (orlinEpochLen (r + n) + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

end

end Papers.arxiv_1903_09358
