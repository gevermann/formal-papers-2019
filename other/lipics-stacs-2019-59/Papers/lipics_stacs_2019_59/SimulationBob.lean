module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "A ZPP ${ }^{\text {NP
   }[1]}$ Lifting Theorem", lipics-stacs-2019-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.59. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_59.SimulationCore

/-!
# Bob Step of the Lemma 10 Simulation

When Bob sends a bit `s : (Fin n → Fin m → Bool) → Bool` at a node of a communication protocol `P`,
the simulator samples `b ∈ {0, 1}` according to Bob's marginal distribution on `Y`, halts with
`none` if the corresponding sub-rectangle `Y_b` has weight `< n⁻⁵`, and otherwise recurses on
`(X, Y_b)` without querying any new coordinates of `z`.
-/

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Probability Finset BigOperators

/-- Bundled state and recursive callbacks for a Bob-speaking node `.bob s p₀ p₁`. -/
public structure BobCtx {n m : ℕ} {α : Type*}
    (hn : 1024 ≤ n) (hm : m = n ^ 30)
    (s : (Fin n → Fin m → Bool) → Bool)
    (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α)
    (ρ : PartialAssignment n)
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) where
  hstruct : IsRhoStructured ρ X Y
  hYD : deficiency Y + 5 * ((Protocol.bob s p₀ p₁).depth : ℝ) * Real.logb 2 n +
    ((Protocol.bob s p₀ p₁).depth : ℝ) + (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ)
  /-- Inductive simulation oracle for the `0`-child protocol `p₀`. -/
  rec₀ : ∀ {Y₀ : Finset (Fin n → Fin m → Bool)},
    IsRhoStructured ρ X Y₀ →
    deficiency Y₀ + 5 * (p₀.depth : ℝ) * Real.logb 2 n + (p₀.depth : ℝ) +
      (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
    SimData p₀ ρ X Y₀
  /-- Inductive simulation oracle for the `1`-child protocol `p₁`. -/
  rec₁ : ∀ {Y₁ : Finset (Fin n → Fin m → Bool)},
    IsRhoStructured ρ X Y₁ →
    deficiency Y₁ + 5 * (p₁.depth : ℝ) * Real.logb 2 n + (p₁.depth : ℝ) +
      (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
    SimData p₁ ρ X Y₁

namespace BobCtx

variable {n m : ℕ} {α : Type*} {hn : 1024 ≤ n} {hm : m = n ^ 30}
variable {s : (Fin n → Fin m → Bool) → Bool}
variable {p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α}
variable {ρ : PartialAssignment n}
variable {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}

/-- Subset of Bob's inputs `Y` sending `0` (`false`). -/
@[expose] public def Y₀ (_d : BobCtx hn hm s p₀ p₁ ρ X Y) : Finset (Fin n → Fin m → Bool) :=
  Y.filter fun y => s y = false

/-- Subset of Bob's inputs `Y` sending `1` (`true`). -/
@[expose] public def Y₁ (_d : BobCtx hn hm s p₀ p₁ ρ X Y) : Finset (Fin n → Fin m → Bool) :=
  Y.filter fun y => s y = true

public theorem hYsplit (d : BobCtx hn hm s p₀ p₁ ρ X Y) : d.Y₀.card + d.Y₁.card = Y.card := by
  have hdisj : Disjoint d.Y₀ d.Y₁ := by
    rw [disjoint_left]; intro y h1 h2
    have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2
    rw [a1] at a2; cases a2
  have hu : d.Y₀ ∪ d.Y₁ = Y := by
    ext y; simp only [Y₀, Y₁, mem_union, mem_filter]
    cases s y <;> simp
  rw [← card_union_of_disjoint hdisj, hu]

public theorem hinv_b (d : BobCtx hn hm s p₀ p₁ ρ X Y)
    {Yb : Finset (Fin n → Fin m → Bool)}
    {pb : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α}
    (hYbsub : Yb ⊆ Y) (hdp : pb.depth + 1 ≤ (Protocol.bob s p₀ p₁).depth)
    (hlarge : Y.card ≤ Yb.card * n ^ 5) :
    IsRhoStructured ρ X Yb ∧
    deficiency Yb + 5 * (pb.depth : ℝ) * Real.logb 2 n + (pb.depth : ℝ) +
      (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) := by
  have hlogn_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have h5log : (2 : ℝ) ^ (5 * Real.logb 2 n) = (n : ℝ) ^ 5 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos, Real.rpow_ofNat]
  have hYbne : Yb.Nonempty := by
    by_contra hempty
    have h0 : Yb.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hempty)
    rw [h0, zero_mul] at hlarge
    have := d.hstruct.2.1.card_pos; omega
  have hst : IsRhoStructured ρ X Yb :=
    ⟨d.hstruct.1, hYbne, d.hstruct.2.2.1, d.hstruct.2.2.2.1,
      fun x hx y hy => d.hstruct.2.2.2.2 x hx y (hYbsub hy)⟩
  have hdef : deficiency Yb ≤ deficiency Y + 5 * Real.logb 2 n :=
    deficiency_filter_le d.hstruct.2.1 hYbne (by rw [h5log, mul_comm]; exact_mod_cast hlarge)
  have hdpR : (pb.depth : ℝ) + 1 ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by exact_mod_cast hdp
  have hYD' := d.hYD
  exact ⟨hst, by nlinarith⟩

/-- Recursive simulation data for the `0`-child when `Y₀` is sufficiently large. -/
@[expose] public noncomputable def child₀ (d : BobCtx hn hm s p₀ p₁ ρ X Y) :
    Option (SimData p₀ ρ X d.Y₀) :=
  if h : Y.card ≤ d.Y₀.card * n ^ 5 then
    have hi := d.hinv_b (filter_subset _ _) (by simp [Protocol.depth]) h
    some (d.rec₀ hi.1 hi.2)
  else none

/-- Recursive simulation data for the `1`-child when `Y₁` is sufficiently large. -/
@[expose] public noncomputable def child₁ (d : BobCtx hn hm s p₀ p₁ ρ X Y) :
    Option (SimData p₁ ρ X d.Y₁) :=
  if h : Y.card ≤ d.Y₁.card * n ^ 5 then
    have hi := d.hinv_b (filter_subset _ _) (by simp [Protocol.depth]) h
    some (d.rec₁ hi.1 hi.2)
  else none

/-- Refined subprotocol on Bob's `0`-branch. -/
@[expose] public noncomputable def pBar₀ (d : BobCtx hn hm s p₀ p₁ ρ X Y) :
    Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit :=
  match d.child₀ with | some c => c.pBar | none => protoMapUnit p₀

/-- Refined subprotocol on Bob's `1`-branch. -/
@[expose] public noncomputable def pBar₁ (d : BobCtx hn hm s p₀ p₁ ρ X Y) :
    Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit :=
  match d.child₁ with | some c => c.pBar | none => protoMapUnit p₁

/-- Combined refined protocol at a Bob node. -/
@[expose] public noncomputable def pBar (d : BobCtx hn hm s p₀ p₁ ρ X Y) :
    Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Unit :=
  .bob s d.pBar₀ d.pBar₁

/-- Branching probabilities `|Y₀| / |Y|` and `|Y₁| / |Y|` at a Bob node. -/
@[expose] public noncomputable def w (d : BobCtx hn hm s p₀ p₁ ρ X Y) : Fin 2 → ℝ := fun j =>
  if j.1 = 0 then (d.Y₀.card : ℝ) / (Y.card : ℝ) else (d.Y₁.card : ℝ) / (Y.card : ℝ)

public theorem hw (d : BobCtx hn hm s p₀ p₁ ρ X Y) (j : Fin 2) : 0 ≤ d.w j := by
  dsimp only [w]; split_ifs <;> positivity

public theorem hwsum (d : BobCtx hn hm s p₀ p₁ ρ X Y) : ∑ j : Fin 2, d.w j = 1 := by
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast d.hstruct.2.1.card_pos
  rw [Fin.sum_univ_two]
  simp only [w, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  rw [← add_div, ← Nat.cast_add, d.hYsplit, div_self hYpos.ne']

/-- Untruncated simulation tree on branch `j ∈ {0, 1}` of a Bob node. -/
@[expose] public noncomputable def rawBranch (d : BobCtx hn hm s p₀ p₁ ρ X Y) :
    Fin 2 → RandDT n (Option (List Bool)) := fun j =>
  if j.1 = 0 then
    match d.child₀ with | some c => c.rawT.map (Option.map (false :: ·)) | none => .leaf none
  else
    match d.child₁ with | some c => c.rawT.map (Option.map (true :: ·)) | none => .leaf none

/-- Budget-truncated simulation tree on branch `j ∈ {0, 1}` of a Bob node. -/
@[expose] public noncomputable def truncBranch (d : BobCtx hn hm s p₀ p₁ ρ X Y) :
    ℝ → Fin 2 → RandDT n (Option (List Bool)) := fun b j =>
  if j.1 = 0 then
    match d.child₀ with | some c => (c.truncT b).map (Option.map (false :: ·)) | none => .leaf none
  else
    match d.child₁ with | some c => (c.truncT b).map (Option.map (true :: ·)) | none => .leaf none

/-- Partial assignment attached to transcripts of `d.pBar`. -/
@[expose] public noncomputable def ρOf (d : BobCtx hn hm s p₀ p₁ ρ X Y) :
    List Bool → PartialAssignment n
  | false :: t' => match d.child₀ with | some c => c.ρOf t' | none => ρ
  | true :: t' => match d.child₁ with | some c => c.ρOf t' | none => ρ
  | [] => ρ

/-- Accumulated potential attached to transcripts of `d.pBar`. -/
@[expose] public noncomputable def potOf (d : BobCtx hn hm s p₀ p₁ ρ X Y) : List Bool → ℝ
  | false :: t' => match d.child₀ with | some c => c.potOf t' | none => 0
  | true :: t' => match d.child₁ with | some c => c.potOf t' | none => 0
  | [] => 0

public theorem hRef (d : BobCtx hn hm s p₀ p₁ ρ X Y) :
    IsRefinementOn X Y d.pBar (.bob s p₀ p₁) := by
  intro t ht
  simp only [pBar, protoLeafPaths_bob, mem_union, mem_image] at ht
  rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
  · have h0 : IsRefinementOn X d.Y₀ d.pBar₀ p₀ := by
      dsimp only [pBar₀]; cases hc : d.child₀ with
      | none => exact isRefinementOn_mapUnit X d.Y₀ p₀
      | some c => exact c.hRef
    obtain ⟨t'', ht'', h1, h2⟩ := h0 t' ht'
    exact ⟨false :: t'', mem_union_left _ (mem_image.mpr ⟨t'', ht'', rfl⟩), h1, h2⟩
  · have h1r : IsRefinementOn X d.Y₁ d.pBar₁ p₁ := by
      dsimp only [pBar₁]; cases hc : d.child₁ with
      | none => exact isRefinementOn_mapUnit X d.Y₁ p₁
      | some c => exact c.hRef
    obtain ⟨t'', ht'', h1, h2⟩ := h1r t' ht'
    exact ⟨true :: t'', mem_union_right _ (mem_image.mpr ⟨t'', ht'', rfl⟩), h1, h2⟩

public theorem hPotNN (d : BobCtx hn hm s p₀ p₁ ρ X Y) (t : List Bool) : 0 ≤ d.potOf t := by
  cases t with
  | nil => exact le_rfl
  | cons b t' =>
    cases b
    · dsimp only [potOf]; cases d.child₀ with | none => exact le_rfl | some c => exact c.hPotNN t'
    · dsimp only [potOf]; cases d.child₁ with | none => exact le_rfl | some c => exact c.hPotNN t'

public theorem hLeaf (d : BobCtx hn hm s p₀ p₁ ρ X Y)
    (b : ℝ) (t : List Bool) (hb : 0 ≤ b)
    (hmem : randLeafMem (some t) (.branch d.w d.hw d.hwsum (d.truncBranch b))) :
    t ∈ protoLeafPaths d.pBar ∧
    IsRhoStructured (d.ρOf t) (protoRectAux d.pBar X Y t).1 (protoRectAux d.pBar X Y t).2 ∧
    deficiency (protoRectAux d.pBar X Y t).2 ≤ (n : ℝ) ^ (5 / 2 : ℝ) ∧
    projDeficiency (freePos (d.ρOf t)) (protoRectAux d.pBar X Y t).1 ≤
      projDeficiency (freePos ρ) X + d.potOf t ∧
    d.potOf t ≤ b := by
  obtain ⟨j, hj⟩ := hmem
  fin_cases j
  · simp only [truncBranch, ↓reduceIte] at hj
    cases hc : d.child₀ with
    | none => rw [hc] at hj; cases hj
    | some c =>
      rw [hc] at hj
      obtain ⟨o, ho, hoeq⟩ := (randLeafMem_map_iff _ _ _).mp hj
      cases o with
      | none => cases hoeq
      | some t' =>
        simp only [Option.map_some, Option.some.injEq] at hoeq; subst hoeq
        obtain ⟨h1, h2, h3, h4, h5⟩ := c.hLeaf b t' hb ho
        refine ⟨mem_union_left _ (mem_image.mpr ⟨t', by simpa [pBar₀, hc] using h1, rfl⟩),
          ?_, ?_, ?_, ?_⟩
        · simpa [pBar, pBar₀, ρOf, hc, protoRectAux_output_nil, protoRectAux_output_cons,
          protoRectAux_alice_false, protoRectAux_alice_true, protoRectAux_alice_nil,
          protoRectAux_bob_false, protoRectAux_bob_true, protoRectAux_bob_nil, Y₀] using h2
        · simpa [pBar, pBar₀, hc, protoRectAux_output_nil, protoRectAux_output_cons,
          protoRectAux_alice_false, protoRectAux_alice_true, protoRectAux_alice_nil,
          protoRectAux_bob_false, protoRectAux_bob_true, protoRectAux_bob_nil, Y₀] using h3
        · simpa [pBar, pBar₀, ρOf, potOf, hc, protoRectAux_output_nil, protoRectAux_output_cons,
          protoRectAux_alice_false, protoRectAux_alice_true, protoRectAux_alice_nil,
          protoRectAux_bob_false, protoRectAux_bob_true, protoRectAux_bob_nil, Y₀] using h4
        · simpa [potOf, hc] using h5
  · simp only [truncBranch, one_ne_zero, ↓reduceIte] at hj
    cases hc : d.child₁ with
    | none => rw [hc] at hj; cases hj
    | some c =>
      rw [hc] at hj
      obtain ⟨o, ho, hoeq⟩ := (randLeafMem_map_iff _ _ _).mp hj
      cases o with
      | none => cases hoeq
      | some t' =>
        simp only [Option.map_some, Option.some.injEq] at hoeq; subst hoeq
        obtain ⟨h1, h2, h3, h4, h5⟩ := c.hLeaf b t' hb ho
        refine ⟨mem_union_right _ (mem_image.mpr ⟨t', by simpa [pBar₁, hc] using h1, rfl⟩),
          ?_, ?_, ?_, ?_⟩
        · simpa [pBar, pBar₁, ρOf, hc, protoRectAux_output_nil, protoRectAux_output_cons,
          protoRectAux_alice_false, protoRectAux_alice_true, protoRectAux_alice_nil,
          protoRectAux_bob_false, protoRectAux_bob_true, protoRectAux_bob_nil, Y₁] using h2
        · simpa [pBar, pBar₁, hc, protoRectAux_output_nil, protoRectAux_output_cons,
          protoRectAux_alice_false, protoRectAux_alice_true, protoRectAux_alice_nil,
          protoRectAux_bob_false, protoRectAux_bob_true, protoRectAux_bob_nil, Y₁] using h3
        · simpa [pBar, pBar₁, ρOf, potOf, hc, protoRectAux_output_nil, protoRectAux_output_cons,
          protoRectAux_alice_false, protoRectAux_alice_true, protoRectAux_alice_nil,
          protoRectAux_bob_false, protoRectAux_bob_true, protoRectAux_bob_nil, Y₁] using h4
        · simpa [potOf, hc] using h5

public theorem hCons (d : BobCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) (t : List Bool)
    (ht : ((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some t) ≠ 0) :
    ConsistentWith z (d.ρOf t) := by
  simp only [RandDT.evalPMF_branch, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two] at ht
  have hnot : ¬ (RandDT.finPMF d.w d.hw d.hwsum 0 * (d.rawBranch 0).evalPMF z (some t) = 0 ∧
      RandDT.finPMF d.w d.hw d.hwsum 1 * (d.rawBranch 1).evalPMF z (some t) = 0) := by
    intro ⟨h0, h1⟩; rw [h0, h1, add_zero] at ht; exact ht rfl
  rcases not_and_or.mp hnot with h0 | h1
  · have h0' : (d.rawBranch 0).evalPMF z (some t) ≠ 0 := fun h => h0 (by simp [h])
    simp only [rawBranch, Fin.val_zero, ↓reduceIte] at h0'
    cases hc : d.child₀ with
    | none => rw [hc] at h0'; simp [RandDT.evalPMF_leaf] at h0'
    | some c =>
      rw [hc, RandDT.evalPMF_map, PMF.map_apply] at h0'
      have hex : ∃ o, (some t = Option.map (false :: ·) o) ∧ c.rawT.evalPMF z o ≠ 0 := by
        by_contra hall; push Not at hall
        apply h0'; refine tsum_eq_zero_iff.mpr fun o => ?_
        by_cases he : some t = Option.map (false :: ·) o
        · simp [he, hall o he]
        · simp [he]
      obtain ⟨o, hoeq, ho⟩ := hex
      cases o with
      | none => cases hoeq
      | some t' =>
        simp only [Option.map_some, Option.some.injEq] at hoeq; subst hoeq
        simpa [ρOf, hc] using c.hCons z hz t' ho
  · have h1' : (d.rawBranch 1).evalPMF z (some t) ≠ 0 := fun h => h1 (by simp [h])
    simp only [rawBranch, Fin.val_one, one_ne_zero, ↓reduceIte] at h1'
    cases hc : d.child₁ with
    | none => rw [hc] at h1'; simp [RandDT.evalPMF_leaf] at h1'
    | some c =>
      rw [hc, RandDT.evalPMF_map, PMF.map_apply] at h1'
      have hex : ∃ o, (some t = Option.map (true :: ·) o) ∧ c.rawT.evalPMF z o ≠ 0 := by
        by_contra hall; push Not at hall
        apply h1'; refine tsum_eq_zero_iff.mpr fun o => ?_
        by_cases he : some t = Option.map (true :: ·) o
        · simp [he, hall o he]
        · simp [he]
      obtain ⟨o, hoeq, ho⟩ := hex
      cases o with
      | none => cases hoeq
      | some t' =>
        simp only [Option.map_some, Option.some.injEq] at hoeq; subst hoeq
        simpa [ρOf, hc] using c.hCons z hz t' ho

public theorem hRawLeaf (d : BobCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) (t : List Bool)
    (ht : ((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some t) ≠ 0) :
    t ∈ protoLeafPaths d.pBar := by
  simp only [RandDT.evalPMF_branch, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two] at ht
  have hnot : ¬ (RandDT.finPMF d.w d.hw d.hwsum 0 * (d.rawBranch 0).evalPMF z (some t) = 0 ∧
      RandDT.finPMF d.w d.hw d.hwsum 1 * (d.rawBranch 1).evalPMF z (some t) = 0) := by
    intro ⟨h0, h1⟩; rw [h0, h1, add_zero] at ht; exact ht rfl
  rcases not_and_or.mp hnot with h0 | h1
  · have h0' : (d.rawBranch 0).evalPMF z (some t) ≠ 0 := fun h => h0 (by simp [h])
    simp only [rawBranch, Fin.val_zero, ↓reduceIte] at h0'
    cases hc : d.child₀ with
    | none => rw [hc] at h0'; simp [RandDT.evalPMF_leaf] at h0'
    | some c =>
      rw [hc, RandDT.evalPMF_map, PMF.map_apply] at h0'
      have hex : ∃ o, (some t = Option.map (false :: ·) o) ∧ c.rawT.evalPMF z o ≠ 0 := by
        by_contra hall; push Not at hall
        apply h0'; refine tsum_eq_zero_iff.mpr fun o => ?_
        by_cases he : some t = Option.map (false :: ·) o
        · simp [he, hall o he]
        · simp [he]
      obtain ⟨o, hoeq, ho⟩ := hex
      cases o with
      | none => cases hoeq
      | some t' =>
        simp only [Option.map_some, Option.some.injEq] at hoeq; subst hoeq
        exact mem_union_left _ (mem_image.mpr
          ⟨t', by simpa [pBar₀, hc] using c.hRawLeaf z hz t' ho, rfl⟩)
  · have h1' : (d.rawBranch 1).evalPMF z (some t) ≠ 0 := fun h => h1 (by simp [h])
    simp only [rawBranch, Fin.val_one, one_ne_zero, ↓reduceIte] at h1'
    cases hc : d.child₁ with
    | none => rw [hc] at h1'; simp [RandDT.evalPMF_leaf] at h1'
    | some c =>
      rw [hc, RandDT.evalPMF_map, PMF.map_apply] at h1'
      have hex : ∃ o, (some t = Option.map (true :: ·) o) ∧ c.rawT.evalPMF z o ≠ 0 := by
        by_contra hall; push Not at hall
        apply h1'; refine tsum_eq_zero_iff.mpr fun o => ?_
        by_cases he : some t = Option.map (true :: ·) o
        · simp [he, hall o he]
        · simp [he]
      obtain ⟨o, hoeq, ho⟩ := hex
      cases o with
      | none => cases hoeq
      | some t' =>
        simp only [Option.map_some, Option.some.injEq] at hoeq; subst hoeq
        exact mem_union_right _ (mem_image.mpr
          ⟨t', by simpa [pBar₁, hc] using c.hRawLeaf z hz t' ho, rfl⟩)

public theorem hDepth (d : BobCtx hn hm s p₀ p₁ ρ X Y) (b : ℝ) (hb : 0 ≤ b) :
    ((RandDT.branch d.w d.hw d.hwsum (d.truncBranch b)).depth : ℝ) * (3 * Real.logb 2 n) ≤
      projDeficiency (freePos ρ) X + b := by
  simp only [RandDT.depth_branch]
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow 30 n (by omega)
  have hsup : ∀ j : Fin 2, ((d.truncBranch b j).depth : ℝ) * (3 * Real.logb 2 n) ≤
      projDeficiency (freePos ρ) X + b := by
    intro j
    have hpd0 : 0 ≤ projDeficiency (freePos ρ) X :=
      projDeficiency_nonneg_of_fixed hm1 d.hstruct.1 d.hstruct.2.2.2.1
    fin_cases j
    · simp only [truncBranch, ↓reduceIte]
      cases hc : d.child₀ with
      | none => simp [RandDT.depth_leaf]; linarith
      | some c => rw [RandDT.depth_map]; exact c.hDepth b hb
    · simp only [truncBranch, one_ne_zero, ↓reduceIte]
      cases hc : d.child₁ with
      | none => simp [RandDT.depth_leaf]; linarith
      | some c => rw [RandDT.depth_map]; exact c.hDepth b hb
  obtain ⟨j₀, _, hmax⟩ := exists_mem_eq_sup (univ : Finset (Fin 2)) ⟨0, mem_univ _⟩
    fun j => (d.truncBranch b j).depth
  rw [hmax]; exact hsup j₀

public theorem hTruncEq (d : BobCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) (b : ℝ) (hb : 0 ≤ b) (t : List Bool) :
    ((RandDT.branch d.w d.hw d.hwsum (d.truncBranch b)).evalPMF z) (some t) =
      if d.potOf t ≤ b then
        ((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some t)
      else 0 := by
  have hmap_cons : ∀ (bit : Bool) (T : RandDT n (Option (List Bool))) (t' : List Bool),
      ((T.map (Option.map (bit :: ·))).evalPMF z) (some (bit :: t')) =
        T.evalPMF z (some t') := by
    intro bit T t'
    rw [RandDT.evalPMF_map, PMF.map_apply, tsum_eq_single (some t')]
    · simp
    · intro o ho
      cases o with
      | none => simp
      | some t'' =>
        have hne : t' ≠ t'' := fun h => ho (congrArg some h.symm)
        simp [hne]
  have hmap_other : ∀ (bit₁ bit₂ : Bool) (T : RandDT n (Option (List Bool))) (t' : List Bool),
      bit₁ ≠ bit₂ →
      ((T.map (Option.map (bit₁ :: ·))).evalPMF z) (some (bit₂ :: t')) = 0 := by
    intro bit₁ bit₂ T t' hne
    rw [RandDT.evalPMF_map, PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun o => by cases o <;> simp [hne.symm]
  have hmap_nil : ∀ (bit : Bool) (T : RandDT n (Option (List Bool))),
      ((T.map (Option.map (bit :: ·))).evalPMF z) (some []) = 0 := by
    intro bit T
    rw [RandDT.evalPMF_map, PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun o => by cases o <;> simp
  simp only [RandDT.evalPMF_branch, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  cases t with
  | nil =>
    have h0 : (d.truncBranch b 0).evalPMF z (some []) = 0 ∧
        (d.rawBranch 0).evalPMF z (some []) = 0 := by
      simp only [truncBranch, rawBranch, Fin.val_zero, ↓reduceIte]
      cases d.child₀ with
      | none => simp [RandDT.evalPMF_leaf]
      | some c => exact ⟨hmap_nil _ _, hmap_nil _ _⟩
    have h1 : (d.truncBranch b 1).evalPMF z (some []) = 0 ∧
        (d.rawBranch 1).evalPMF z (some []) = 0 := by
      simp only [truncBranch, rawBranch, Fin.val_one, one_ne_zero, ↓reduceIte]
      cases d.child₁ with
      | none => simp [RandDT.evalPMF_leaf]
      | some c => exact ⟨hmap_nil _ _, hmap_nil _ _⟩
    simp [h0.1, h0.2, h1.1, h1.2]
  | cons bit t' =>
    cases bit with
    | false =>
      have h1 : (d.truncBranch b 1).evalPMF z (some (false :: t')) = 0 ∧
          (d.rawBranch 1).evalPMF z (some (false :: t')) = 0 := by
        simp only [truncBranch, rawBranch, Fin.val_one, one_ne_zero, ↓reduceIte]
        cases d.child₁ with
        | none => simp [RandDT.evalPMF_leaf]
        | some c => exact ⟨hmap_other true false _ t' (by decide),
            hmap_other true false _ t' (by decide)⟩
      rw [h1.1, h1.2]
      simp only [mul_zero, add_zero, truncBranch, rawBranch, Fin.val_zero, ↓reduceIte, potOf]
      cases hc : d.child₀ with
      | none => simp [RandDT.evalPMF_leaf]
      | some c =>
        rw [hmap_cons, hmap_cons, c.hTruncEq z hz b hb t']
        split_ifs <;> simp
    | true =>
      have h0 : (d.truncBranch b 0).evalPMF z (some (true :: t')) = 0 ∧
          (d.rawBranch 0).evalPMF z (some (true :: t')) = 0 := by
        simp only [truncBranch, rawBranch, Fin.val_zero, ↓reduceIte]
        cases d.child₀ with
        | none => simp [RandDT.evalPMF_leaf]
        | some c => exact ⟨hmap_other false true _ t' Bool.false_ne_true,
            hmap_other false true _ t' Bool.false_ne_true⟩
      rw [h0.1, h0.2]
      simp only [mul_zero, zero_add, truncBranch, rawBranch, Fin.val_one, one_ne_zero,
        ↓reduceIte, potOf]
      cases hc : d.child₁ with
      | none => simp [RandDT.evalPMF_leaf]
      | some c =>
        rw [hmap_cons, hmap_cons, c.hTruncEq z hz b hb t']
        split_ifs <;> simp

public theorem hExp (d : BobCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) :
    ∑ t ∈ protoLeafPaths d.pBar,
      (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some t)).toReal *
        (2 : ℝ) ^ (d.potOf t / 2) ≤
      (4 : ℝ) ^ (Protocol.bob s p₀ p₁).depth := by
  have hdisj_paths : Disjoint ((protoLeafPaths d.pBar₀).image (false :: ·))
      ((protoLeafPaths d.pBar₁).image (true :: ·)) := by
    rw [disjoint_left]; intro t h1 h2
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h⟩ := mem_image.mp h2; cases h
  simp only [pBar, protoLeafPaths_bob]
  rw [sum_union hdisj_paths, sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
    sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
  have hpart0 : ∑ t' ∈ protoLeafPaths d.pBar₀,
      (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some (false :: t'))).toReal *
        (2 : ℝ) ^ (d.potOf (false :: t') / 2) ≤ d.w 0 * (4 : ℝ) ^ p₀.depth := by
    cases hc : d.child₀ with
    | none =>
      have hzero : ∀ t' ∈ protoLeafPaths d.pBar₀,
          (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z)
            (some (false :: t'))).toReal = 0 := by
        intro t' _
        simp only [RandDT.evalPMF_leaf, RandDT.evalPMF_branch, PMF.bind_apply, tsum_fintype,
          Fin.sum_univ_two, rawBranch,
          Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, hc]
        have h1 : ((match d.child₁ with
            | some c => c.rawT.map (Option.map (true :: ·))
            | none => RandDT.leaf none).evalPMF z) (some (false :: t')) = 0 := by
          cases d.child₁ with
          | none => simp [RandDT.evalPMF_leaf]
          | some c =>
            dsimp only; rw [RandDT.evalPMF_map, PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun o => by cases o <;> simp
        rw [h1]; simp
      have : ∑ t' ∈ protoLeafPaths d.pBar₀,
          (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some (false :: t'))).toReal *
            (2 : ℝ) ^ (d.potOf (false :: t') / 2) = 0 :=
        sum_eq_zero fun t' ht' => by rw [hzero t' ht', zero_mul]
      rw [this]; exact mul_nonneg (d.hw 0) (by positivity)
    | some c =>
      have hterm : ∀ t' ∈ protoLeafPaths d.pBar₀,
          (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some (false :: t'))).toReal *
            (2 : ℝ) ^ (d.potOf (false :: t') / 2) =
          d.w 0 * ((c.rawT.evalPMF z (some t')).toReal * (2 : ℝ) ^ (c.potOf t' / 2)) := by
        intro t' _
        have h1 : (d.rawBranch 1).evalPMF z (some (false :: t')) = 0 := by
          simp only [rawBranch, Fin.val_one, one_ne_zero, ↓reduceIte]
          cases d.child₁ with
          | none => simp [RandDT.evalPMF_leaf]
          | some c₁ =>
            dsimp only; rw [RandDT.evalPMF_map, PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun o => by cases o <;> simp
        have h0 : (d.rawBranch 0).evalPMF z (some (false :: t')) = c.rawT.evalPMF z (some t') := by
          simp only [rawBranch, Fin.val_zero, ↓reduceIte, hc, RandDT.evalPMF_map, PMF.map_apply]
          rw [tsum_eq_single (some t')]
          · simp
          · intro o ho; cases o with | none => simp | some t'' =>
              have : t' ≠ t'' := fun h => ho (congrArg some h.symm); simp [this]
        simp only [RandDT.evalPMF_branch, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two, h1, h0,
          mul_zero, add_zero, ENNReal.toReal_mul, RandDT.finPMF_apply_toReal, potOf, hc]
        ring
      rw [sum_congr rfl hterm, ← mul_sum]
      have heq0 : d.pBar₀ = c.pBar := by simp [pBar₀, hc]
      rw [heq0]
      exact mul_le_mul_of_nonneg_left (c.hExp z hz) (d.hw 0)
  have hpart1 : ∑ t' ∈ protoLeafPaths d.pBar₁,
      (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some (true :: t'))).toReal *
        (2 : ℝ) ^ (d.potOf (true :: t') / 2) ≤ d.w 1 * (4 : ℝ) ^ p₁.depth := by
    cases hc : d.child₁ with
    | none =>
      have hzero : ∀ t' ∈ protoLeafPaths d.pBar₁,
          (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z)
            (some (true :: t'))).toReal = 0 := by
        intro t' _
        simp only [RandDT.evalPMF_leaf, RandDT.evalPMF_branch, PMF.bind_apply, tsum_fintype,
          Fin.sum_univ_two, rawBranch,
          Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, hc]
        have h0 : ((match d.child₀ with
            | some c => c.rawT.map (Option.map (false :: ·))
            | none => RandDT.leaf none).evalPMF z) (some (true :: t')) = 0 := by
          cases d.child₀ with
          | none => simp [RandDT.evalPMF_leaf]
          | some c =>
            dsimp only; rw [RandDT.evalPMF_map, PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun o => by cases o <;> simp
        rw [h0]; simp
      have : ∑ t' ∈ protoLeafPaths d.pBar₁,
          (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some (true :: t'))).toReal *
            (2 : ℝ) ^ (d.potOf (true :: t') / 2) = 0 :=
        sum_eq_zero fun t' ht' => by rw [hzero t' ht', zero_mul]
      rw [this]; exact mul_nonneg (d.hw 1) (by positivity)
    | some c =>
      have hterm : ∀ t' ∈ protoLeafPaths d.pBar₁,
          (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z) (some (true :: t'))).toReal *
            (2 : ℝ) ^ (d.potOf (true :: t') / 2) =
          d.w 1 * ((c.rawT.evalPMF z (some t')).toReal * (2 : ℝ) ^ (c.potOf t' / 2)) := by
        intro t' _
        have h0 : (d.rawBranch 0).evalPMF z (some (true :: t')) = 0 := by
          simp only [rawBranch, Fin.val_zero, ↓reduceIte]
          cases d.child₀ with
          | none => simp [RandDT.evalPMF_leaf]
          | some c₀ =>
            dsimp only; rw [RandDT.evalPMF_map, PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun o => by cases o <;> simp
        have h1 : (d.rawBranch 1).evalPMF z (some (true :: t')) = c.rawT.evalPMF z (some t') := by
          simp only [rawBranch, Fin.val_one, one_ne_zero, ↓reduceIte, hc, RandDT.evalPMF_map,
            PMF.map_apply]
          rw [tsum_eq_single (some t')]
          · simp
          · intro o ho; cases o with | none => simp | some t'' =>
              have : t' ≠ t'' := fun h => ho (congrArg some h.symm); simp [this]
        simp only [RandDT.evalPMF_branch, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two, h0, h1,
          mul_zero, zero_add, ENNReal.toReal_mul, RandDT.finPMF_apply_toReal, potOf, hc]
        ring
      rw [sum_congr rfl hterm, ← mul_sum]
      have heq1 : d.pBar₁ = c.pBar := by simp [pBar₁, hc]
      rw [heq1]
      exact mul_le_mul_of_nonneg_left (c.hExp z hz) (d.hw 1)
  have hpow0 : (4 : ℝ) ^ p₀.depth ≤ (4 : ℝ) ^ (Protocol.bob s p₀ p₁).depth :=
    pow_le_pow_right₀ (by norm_num) (by simp [Protocol.depth]; omega)
  have hpow1 : (4 : ℝ) ^ p₁.depth ≤ (4 : ℝ) ^ (Protocol.bob s p₀ p₁).depth :=
    pow_le_pow_right₀ (by norm_num) (by simp [Protocol.depth]; omega)
  have hws : d.w 0 + d.w 1 = 1 := by simpa [Fin.sum_univ_two] using d.hwsum
  have hcomb : d.w 0 * (4 : ℝ) ^ p₀.depth + d.w 1 * (4 : ℝ) ^ p₁.depth ≤
      (4 : ℝ) ^ (Protocol.bob s p₀ p₁).depth := by
    calc d.w 0 * (4 : ℝ) ^ p₀.depth + d.w 1 * (4 : ℝ) ^ p₁.depth
        ≤ d.w 0 * (4 : ℝ) ^ (Protocol.bob s p₀ p₁).depth +
          d.w 1 * (4 : ℝ) ^ (Protocol.bob s p₀ p₁).depth :=
          add_le_add (mul_le_mul_of_nonneg_left hpow0 (d.hw 0))
            (mul_le_mul_of_nonneg_left hpow1 (d.hw 1))
      _ = (d.w 0 + d.w 1) * (4 : ℝ) ^ (Protocol.bob s p₀ p₁).depth := by ring
      _ = (4 : ℝ) ^ (Protocol.bob s p₀ p₁).depth := by rw [hws, one_mul]
  linarith

public theorem hTV (d : BobCtx hn hm s p₀ p₁ ρ X Y)
    (z : Fin n → Bool) (hz : ConsistentWith z ρ) :
    ∃ hne : ((X ×ˢ Y).filter fun p => ind p.1 p.2 = z).Nonempty,
      IsTVClose (((Protocol.bob s p₀ p₁).depth : ℝ) * (400 / (n : ℝ) ^ 5))
        (((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z).map (toOptTranscript d.pBar))
        ((PMF.uniformOfFinset ((X ×ˢ Y).filter fun p => ind p.1 p.2 = z) hne).map
          fun p => some (protoTranscriptOf d.pBar p.1 p.2)) := by
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast d.hstruct.2.1.card_pos
  have hlogn_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hYD3 : deficiency Y ≤ (n : ℝ) ^ 3 := by
    have h1 : 0 ≤ 5 * ((Protocol.bob s p₀ p₁).depth : ℝ) * Real.logb 2 n +
        ((Protocol.bob s p₀ p₁).depth : ℝ) + (freePos ρ).card := by positivity
    linarith [d.hYD, rpow_five_halves_add_le_cube hn]
  obtain ⟨hne, _, htvY⟩ := (lemma8 (by omega) hm d.hstruct hYD3).1 z hz
  refine ⟨hne, ?_⟩
  set slice := (X ×ˢ Y).filter fun p => ind p.1 p.2 = z
  let pBob : PMF Bool := (PMF.uniformOfFinset Y d.hstruct.2.1).map s
  let qBob : PMF Bool := (PMF.uniformOfFinset slice hne).map (fun p => s p.2)
  have htv_bit : IsTVClose (64 / (n : ℝ) ^ 5) pBob qBob := by
    have h1 := isTVClose_map (isTVClose_symm htvY) s
    simpa [pBob, qBob, PMF.map_comp, Function.comp_def] using h1
  let simCond : Bool → PMF (Option (ProtoTranscript d.pBar)) := fun b =>
    if b then (d.rawBranch 1).evalPMF z |>.map (toOptTranscript d.pBar)
    else (d.rawBranch 0).evalPMF z |>.map (toOptTranscript d.pBar)
  let realCond : Bool → PMF (Option (ProtoTranscript d.pBar)) := fun b =>
    let sl_b := (X ×ˢ (Y.filter fun y => s y = b)).filter fun p => ind p.1 p.2 = z
    if h : sl_b.Nonempty then
      (PMF.uniformOfFinset sl_b h).map fun p => some (protoTranscriptOf d.pBar p.1 p.2)
    else PMF.pure none
  have hpBob_eq : ∀ b : Bool, (pBob b).toReal = if b then d.w 1 else d.w 0 := fun b => by
    simp only [pBob, PMF.map_apply]
    rw [tsum_eq_sum (s := Y) (fun y hy => by simp [PMF.uniformOfFinset_apply, hy])]
    rw [ENNReal.toReal_sum (fun y _ => by
      split_ifs
      · exact PMF.apply_ne_top _ y
      · exact ENNReal.zero_ne_top)]
    refine Eq.trans (sum_congr rfl (g := fun y => if s y = b then (1 : ℝ) / (Y.card : ℝ) else 0)
      fun y hy => ?_) ?_
    · by_cases h2 : s y = b
      · simp [PMF.uniformOfFinset_apply, hy, h2, ENNReal.toReal_inv]
      · have h2' : b ≠ s y := Ne.symm h2; simp [h2, h2']
    · rw [sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero, mul_one_div]
      cases b <;> simp [w, Y₀, Y₁]
  have hsim_eq : ((RandDT.branch d.w d.hw d.hwsum d.rawBranch).evalPMF z).map
      (toOptTranscript d.pBar) = pBob.bind simCond := by
    ext out
    simp only [RandDT.evalPMF_branch, PMF.map_bind, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two,
      Fintype.sum_bool, simCond, ↓reduceIte, Bool.false_eq_true]
    have hp0 : pBob false = RandDT.finPMF d.w d.hw d.hwsum 0 := by
      rw [← ENNReal.ofReal_toReal (pBob.apply_ne_top _), hpBob_eq false]; simp [RandDT.finPMF_apply]
    have hp1 : pBob true = RandDT.finPMF d.w d.hw d.hwsum 1 := by
      rw [← ENNReal.ofReal_toReal (pBob.apply_ne_top _), hpBob_eq true]; simp [RandDT.finPMF_apply]
    rw [hp0, hp1, add_comm]
  have hreal_eq : (PMF.uniformOfFinset slice hne).map
      (fun p => some (protoTranscriptOf d.pBar p.1 p.2)) = qBob.bind realCond := by
    have h := slice_cond_bind_eq hne (fun p => s p.2)
      (fun p => some (protoTranscriptOf d.pBar p.1 p.2)) (PMF.pure none)
    have hfilt : ∀ b : Bool,
        slice.filter (fun p => s p.2 = b) =
          (X ×ˢ (Y.filter fun y => s y = b)).filter fun p => ind p.1 p.2 = z := fun b => by
      ext ⟨x, y⟩; simp only [slice, mem_filter, mem_product]; tauto
    simpa only [qBob, realCond, hfilt] using h
  let δ : Bool → ℝ := fun b =>
    if b then
      if Y.card ≤ d.Y₁.card * n ^ 5 then (p₁.depth : ℝ) * (400 / (n : ℝ) ^ 5) else 1
    else
      if Y.card ≤ d.Y₀.card * n ^ 5 then (p₀.depth : ℝ) * (400 / (n : ℝ) ^ 5) else 1
  have hclose : ∀ b : Bool, IsTVClose (δ b) (simCond b) (realCond b) := fun b => by
    cases b with
    | false =>
      simp only [δ, simCond, realCond, Bool.false_eq_true, ↓reduceIte]
      by_cases hlg : Y.card ≤ d.Y₀.card * n ^ 5
      · simp only [hlg, ↓reduceIte]
        have hc : ∃ c, d.child₀ = some c := by simp [child₀, hlg]
        obtain ⟨c, hc⟩ := hc
        obtain ⟨hne₀, htv₀⟩ := c.hTV z hz
        have hne₀' : ((X ×ˢ (Y.filter fun y => s y = false)).filter
            fun p => ind p.1 p.2 = z).Nonempty := hne₀
        simp only [hne₀', ↓reduceDIte]
        let emb : Option (ProtoTranscript c.pBar) → Option (ProtoTranscript d.pBar) :=
          Option.map fun t => ⟨false :: t.1,
            mem_union_left _ (mem_image.mpr ⟨t.1, by simp [pBar₀, hc], rfl⟩)⟩
        have hmap_sim : ((d.rawBranch 0).evalPMF z).map (toOptTranscript d.pBar) =
            ((c.rawT.evalPMF z).map (toOptTranscript c.pBar)).map emb := by
          simp only [rawBranch, Fin.val_zero, ↓reduceIte, hc, RandDT.evalPMF_map, PMF.map_comp]
          congr 1; funext o
          cases o with
          | none => rfl
          | some t' =>
            by_cases ht' : t' ∈ protoLeafPaths c.pBar
            · have hmem : false :: t' ∈ protoLeafPaths d.pBar := by
                simp only [pBar, protoLeafPaths_bob, pBar₀, hc]
                exact mem_union_left _ (mem_image.mpr ⟨t', ht', rfl⟩)
              simp only [Function.comp_def, Option.map_some, toOptTranscript_some, emb, ht', hmem,
                ↓reduceDIte]
            · have hmem : false :: t' ∉ protoLeafPaths d.pBar := by
                simp only [pBar, protoLeafPaths_bob, pBar₀, hc, mem_union, mem_image, not_or,
                  not_exists, not_and]
                exact ⟨fun _ h1 h2 => ht' ((List.cons.inj h2).2 ▸ h1),
                  fun _ _ h2 => (by cases h2)⟩
              simp only [Function.comp_def, Option.map_some, toOptTranscript_some, emb, ht', hmem,
                ↓reduceDIte, Option.map_none]
        have hmap_real : (PMF.uniformOfFinset _ hne₀').map
              (fun p => some (protoTranscriptOf d.pBar p.1 p.2)) =
            ((PMF.uniformOfFinset _ hne₀).map
              (fun p => some (protoTranscriptOf c.pBar p.1 p.2))).map emb := by
          rw [PMF.map_comp]
          ext out
          simp only [PMF.map_apply]
          refine tsum_congr fun ⟨x, y⟩ => ?_
          by_cases hm' : (x, y) ∈ (X ×ˢ d.Y₀).filter fun p => ind p.1 p.2 = z
          · have hsy : s y = false :=
              (mem_filter.mp (mem_product.mp (mem_filter.mp hm').1).2).2
            have htr : protoTranscriptOf d.pBar x y =
                ⟨false :: (protoTranscriptOf c.pBar x y).1,
                  mem_union_left _ (mem_image.mpr ⟨_, by simp [pBar₀, hc], rfl⟩)⟩ := by
              apply Subtype.ext; simp [protoTranscriptOf_eq, pBar, pBar₀, hc, protoTrace_bob, hsy]
            simp [emb, Option.map_some, htr, Y₀, PMF.uniformOfFinset_apply]
          · simp only [Y₀] at hm'
            simp [PMF.uniformOfFinset_apply, hm', Y₀]
        rw [hmap_sim, hmap_real]
        exact isTVClose_map htv₀ emb
      · simp only [hlg, ↓reduceIte]; exact isTVClose_one _ _
    | true =>
      simp only [δ, simCond, realCond, ↓reduceIte]
      by_cases hlg : Y.card ≤ d.Y₁.card * n ^ 5
      · simp only [hlg, ↓reduceIte]
        have hc : ∃ c, d.child₁ = some c := by simp [child₁, hlg]
        obtain ⟨c, hc⟩ := hc
        obtain ⟨hne₁, htv₁⟩ := c.hTV z hz
        have hne₁' : ((X ×ˢ (Y.filter fun y => s y = true)).filter
            fun p => ind p.1 p.2 = z).Nonempty := hne₁
        simp only [hne₁', ↓reduceDIte]
        let emb : Option (ProtoTranscript c.pBar) → Option (ProtoTranscript d.pBar) :=
          Option.map fun t => ⟨true :: t.1,
            mem_union_right _ (mem_image.mpr ⟨t.1, by simp [pBar₁, hc], rfl⟩)⟩
        have hmap_sim : ((d.rawBranch 1).evalPMF z).map (toOptTranscript d.pBar) =
            ((c.rawT.evalPMF z).map (toOptTranscript c.pBar)).map emb := by
          simp only [rawBranch, Fin.val_one, one_ne_zero, ↓reduceIte, hc, RandDT.evalPMF_map,
            PMF.map_comp]
          congr 1; funext o
          cases o with
          | none => rfl
          | some t' =>
            by_cases ht' : t' ∈ protoLeafPaths c.pBar
            · have hmem : true :: t' ∈ protoLeafPaths d.pBar := by
                simp only [pBar, protoLeafPaths_bob, pBar₁, hc]
                exact mem_union_right _ (mem_image.mpr ⟨t', ht', rfl⟩)
              simp only [Function.comp_def, Option.map_some, toOptTranscript_some, emb, ht', hmem,
                ↓reduceDIte]
            · have hmem : true :: t' ∉ protoLeafPaths d.pBar := by
                simp only [pBar, protoLeafPaths_bob, pBar₁, hc, mem_union, mem_image, not_or,
                  not_exists, not_and]
                exact ⟨fun _ _ h2 => (by cases h2),
                  fun _ h1 h2 => ht' ((List.cons.inj h2).2 ▸ h1)⟩
              simp only [Function.comp_def, Option.map_some, toOptTranscript_some, emb, ht', hmem,
                ↓reduceDIte, Option.map_none]
        have hmap_real : (PMF.uniformOfFinset _ hne₁').map
              (fun p => some (protoTranscriptOf d.pBar p.1 p.2)) =
            ((PMF.uniformOfFinset _ hne₁).map
              (fun p => some (protoTranscriptOf c.pBar p.1 p.2))).map emb := by
          rw [PMF.map_comp]
          ext out
          simp only [PMF.map_apply]
          refine tsum_congr fun ⟨x, y⟩ => ?_
          by_cases hm' : (x, y) ∈ (X ×ˢ d.Y₁).filter fun p => ind p.1 p.2 = z
          · have hsy : s y = true :=
              (mem_filter.mp (mem_product.mp (mem_filter.mp hm').1).2).2
            have htr : protoTranscriptOf d.pBar x y =
                ⟨true :: (protoTranscriptOf c.pBar x y).1,
                  mem_union_right _ (mem_image.mpr ⟨_, by simp [pBar₁, hc], rfl⟩)⟩ := by
              apply Subtype.ext; simp [protoTranscriptOf_eq, pBar, pBar₁, hc, protoTrace_bob, hsy]
            simp [emb, Option.map_some, htr, Y₁, PMF.uniformOfFinset_apply]
          · simp only [Y₁] at hm'
            simp [PMF.uniformOfFinset_apply, hm', Y₁]
        rw [hmap_sim, hmap_real]
        exact isTVClose_map htv₁ emb
      · simp only [hlg, ↓reduceIte]; exact isTVClose_one _ _
  rw [hsim_eq, hreal_eq]
  refine isTVClose_mono (isTVClose_bind_mixture pBob qBob simCond realCond δ hclose) ?_
  have htv_le : (∑ b : Bool, |(pBob b).toReal - (qBob b).toReal|) / 2 ≤ 64 / (n : ℝ) ^ 5 := htv_bit
  have hsum_δ : ∑ b : Bool, (pBob b).toReal * δ b ≤
      2 / (n : ℝ) ^ 5 + (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) := by
    rw [Fintype.sum_bool, hpBob_eq true, hpBob_eq false]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hterm0 : d.w 0 * δ false ≤
        1 / (n : ℝ) ^ 5 +
          d.w 0 * (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) := by
      simp only [δ, Bool.false_eq_true, ↓reduceIte]
      by_cases hlg : Y.card ≤ d.Y₀.card * n ^ 5
      · simp only [hlg, ↓reduceIte]
        have hdp : (p₀.depth : ℝ) ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) - 1 := by
          have : p₀.depth + 1 ≤ (Protocol.bob s p₀ p₁).depth := by simp [Protocol.depth]
          have hR : (p₀.depth : ℝ) + 1 ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by
            exact_mod_cast this
          linarith
        have h1 : d.w 0 * ((p₀.depth : ℝ) * (400 / (n : ℝ) ^ 5)) ≤
            d.w 0 * (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) := by
          have := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdp (by positivity : (0 : ℝ) ≤ 400 / (n : ℝ) ^ 5))
            (d.hw 0)
          linarith
        linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 5 by positivity]
      · simp only [hlg, ↓reduceIte, mul_one]
        have hlt : (d.Y₀.card : ℝ) * (n : ℝ) ^ 5 < (Y.card : ℝ) := by
          exact_mod_cast (not_le.mp hlg)
        have hw0 : d.w 0 ≤ 1 / (n : ℝ) ^ 5 := by
          simp only [w, Fin.val_zero, ↓reduceIte]
          rw [div_le_div_iff₀ hYpos (by positivity)]; linarith
        have hdp0 : (0 : ℝ) ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) - 1 := by
          have : 1 ≤ (Protocol.bob s p₀ p₁).depth := by simp [Protocol.depth]
          have hR : (1 : ℝ) ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by exact_mod_cast this
          linarith
        have hnn : 0 ≤ d.w 0 * (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) :=
          mul_nonneg (mul_nonneg (d.hw 0) hdp0) (by positivity)
        linarith
    have hterm1 : d.w 1 * δ true ≤
        1 / (n : ℝ) ^ 5 +
          d.w 1 * (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) := by
      simp only [δ, ↓reduceIte]
      by_cases hlg : Y.card ≤ d.Y₁.card * n ^ 5
      · simp only [hlg, ↓reduceIte]
        have hdp : (p₁.depth : ℝ) ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) - 1 := by
          have : p₁.depth + 1 ≤ (Protocol.bob s p₀ p₁).depth := by simp [Protocol.depth]
          have hR : (p₁.depth : ℝ) + 1 ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by
            exact_mod_cast this
          linarith
        have h1 : d.w 1 * ((p₁.depth : ℝ) * (400 / (n : ℝ) ^ 5)) ≤
            d.w 1 * (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) := by
          have := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdp (by positivity : (0 : ℝ) ≤ 400 / (n : ℝ) ^ 5))
            (d.hw 1)
          linarith
        linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 5 by positivity]
      · simp only [hlg, ↓reduceIte, mul_one]
        have hlt : (d.Y₁.card : ℝ) * (n : ℝ) ^ 5 < (Y.card : ℝ) := by
          exact_mod_cast (not_le.mp hlg)
        have hw1 : d.w 1 ≤ 1 / (n : ℝ) ^ 5 := by
          simp only [w, Fin.val_one, one_ne_zero, ↓reduceIte]
          rw [div_le_div_iff₀ hYpos (by positivity)]; linarith
        have hdp0 : (0 : ℝ) ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) - 1 := by
          have : 1 ≤ (Protocol.bob s p₀ p₁).depth := by simp [Protocol.depth]
          have hR : (1 : ℝ) ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by exact_mod_cast this
          linarith
        have hnn : 0 ≤ d.w 1 * (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) :=
          mul_nonneg (mul_nonneg (d.hw 1) hdp0) (by positivity)
        linarith
    have hws : d.w 0 + d.w 1 = 1 := by simpa [Fin.sum_univ_two] using d.hwsum
    have hlin : d.w 1 * (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) +
        d.w 0 * (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) =
        (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) := by
      calc _ = (d.w 0 + d.w 1) *
            ((((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5)) := by ring
        _ = (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * (400 / (n : ℝ) ^ 5) := by
          rw [hws, one_mul]
    have h2n : 1 / (n : ℝ) ^ 5 + 1 / (n : ℝ) ^ 5 = 2 / (n : ℝ) ^ 5 := by ring
    linarith
  have h66 : 64 / (n : ℝ) ^ 5 + 2 / (n : ℝ) ^ 5 ≤ 400 / (n : ℝ) ^ 5 := by
    have : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
    rw [← add_div, div_le_div_iff_of_pos_right this]; norm_num
  linarith

end BobCtx

/-- Inductive step when Bob speaks at the root of `P`. -/
public noncomputable def simStepBob {n m : ℕ} {α : Type*}
    (hn : 1024 ≤ n) (hm : m = n ^ 30)
    (s : (Fin n → Fin m → Bool) → Bool)
    (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) α)
    {ρ : PartialAssignment n} {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hstruct : IsRhoStructured ρ X Y)
    (hYD : deficiency Y + 5 * ((Protocol.bob s p₀ p₁).depth : ℝ) * Real.logb 2 n +
      ((Protocol.bob s p₀ p₁).depth : ℝ) + (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ))
    (rec₀ : ∀ {Y₀ : Finset (Fin n → Fin m → Bool)},
      IsRhoStructured ρ X Y₀ →
      deficiency Y₀ + 5 * (p₀.depth : ℝ) * Real.logb 2 n + (p₀.depth : ℝ) +
        (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
      SimData p₀ ρ X Y₀)
    (rec₁ : ∀ {Y₁ : Finset (Fin n → Fin m → Bool)},
      IsRhoStructured ρ X Y₁ →
      deficiency Y₁ + 5 * (p₁.depth : ℝ) * Real.logb 2 n + (p₁.depth : ℝ) +
        (freePos ρ).card ≤ (n : ℝ) ^ (5 / 2 : ℝ) →
      SimData p₁ ρ X Y₁) :
    SimData (.bob s p₀ p₁) ρ X Y :=
  let d : BobCtx hn hm s p₀ p₁ ρ X Y :=
    { hstruct := hstruct, hYD := hYD, rec₀ := rec₀, rec₁ := rec₁ }
  { pBar := d.pBar
    ρOf := d.ρOf
    potOf := d.potOf
    rawT := .branch d.w d.hw d.hwsum d.rawBranch
    truncT := fun b => .branch d.w d.hw d.hwsum (d.truncBranch b)
    hRef := d.hRef
    hPotNN := d.hPotNN
    hLeaf := d.hLeaf
    hCons := d.hCons
    hRawLeaf := d.hRawLeaf
    hDepth := d.hDepth
    hTruncEq := d.hTruncEq
    hExp := d.hExp
    hTV := d.hTV }

end Papers.lipics_stacs_2019_59
