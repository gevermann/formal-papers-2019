module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, Yi-Hsiu Chen, Thibaut Horel,
   Salil Vadhan, "Unifying computational entropies via Kullback-Leibler divergence",
   arXiv:1902.11202, https://arxiv.org/abs/1902.11202, DOI:
   https://doi.org/10.1007/978-3-030-26951-7_28. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1902_11202.OnlineSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform

/-!
# Section 4.1 (Part 2): Rejection Sampling, Next-Block Inaccessible Relative Entropy, Lemmas 4.5–4.6

This module formalizes single-block and multi-block $T$-trial rejection sampling (Algorithm 1,
`algo:bounded`), next-block inaccessible relative entropy and $\delta$-min relative entropy
(Definition 4.4, `def:block-hard`), the conditional-law remarks (`sections/ie.tex:175-180`),
Lemma 4.5 (`lem:bkl-reduction`), and Lemma 4.6 (`lem:stexpectation`).

## Main definitions

* `Papers.arxiv_1902_11202.blockRejPMF`,
  `Papers.arxiv_1902_11202.OnlineBlockGen.toRejOnlineSimulator`: $T$-trial rejection-sampling
  simulator packaged as an `OnlineSimulator`.
* `Papers.arxiv_1902_11202.dummyJointPMF`,
  `Papers.arxiv_1902_11202.OnlineBlockGen.inaccStepPMF`,
  `Papers.arxiv_1902_11202.dummyInaccStepPMF`: conditional step distributions with dummy
  independent randomness.
* `Papers.arxiv_1902_11202.HasNextBlockInaccRelEntropy`,
  `Papers.arxiv_1902_11202.HasNextBlockInaccMinRelEntropy`: Definition 4.4 (`def:block-hard`).
* `Papers.arxiv_1902_11202.blockRejSuccessProb`: per-block rejection-sampling success
  probability $1 - (1 - p_i)^T$.

## Main results

* `Papers.arxiv_1902_11202.blockRejPMF_apply_some_toReal`,
  `Papers.arxiv_1902_11202.blockRejPMF_success_prob_toReal`: exact rejection-sampling laws.
* `Papers.arxiv_1902_11202.conditionalSnd_inaccStepPMF_eq`,
  `Papers.arxiv_1902_11202.conditionalSnd_dummyInaccStepPMF_eq`: conditional-law remarks.
* `Papers.arxiv_1902_11202.lemma_bkl_reduction_block`,
  `Papers.arxiv_1902_11202.lemma_bkl_reduction`: Lemma 4.5 (`lem:bkl-reduction`).
* `Papers.arxiv_1902_11202.lemma_stexpectation`: Lemma 4.6 (`lem:stexpectation`).
-/

public section

namespace Papers.arxiv_1902_11202

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Single-block rejection-sampling law (Algorithm 1, `algo:bounded`) -/

/-- Single-block $T$-trial rejection-sampling distribution on `Option (BitString s)` for
Algorithm 1 (`algo:bounded`). -/
@[expose] noncomputable def blockRejPMF {α : Type*} {s ℓ : ℕ}
    (f : α → BitString s → BitString ℓ) (T : ℕ) (rPrev : α) (y : BitString ℓ) :
    PMF (Option (BitString s)) :=
  (PMF.uniformOfFintype (Fin T → BitString s)).map fun trials =>
    let res := decodeBlockRej f T true rPrev y trials
    if res.1 then some res.2 else none

/-- One-step recurrence for `blockRejPMF`. -/
theorem blockRejPMF_succ {α : Type*} {s ℓ : ℕ}
    (f : α → BitString s → BitString ℓ) (T : ℕ) (rPrev : α) (y : BitString ℓ) :
    blockRejPMF f (T + 1) rPrev y =
      (PMF.uniformOfFintype (BitString s)).bind fun r0 =>
        if f rPrev r0 = y then PMF.pure (some r0) else blockRejPMF f T rPrev y := by
  classical
  let e : BitString s × (Fin T → BitString s) ≃ (Fin (T + 1) → BitString s) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun tr => (tr 0, tr ∘ Fin.succ)
      left_inv := fun ⟨r0, rest⟩ => Prod.ext (Fin.cons_zero (α := fun _ => BitString s) r0 rest)
        (funext fun j => Fin.cons_succ (α := fun _ => BitString s) r0 rest j)
      right_inv := fun tr => by
        funext j
        induction j using Fin.cases with
        | zero => exact Fin.cons_zero _ _
        | succ k => exact Fin.cons_succ (α := fun _ => BitString s) _ _ k }
  unfold blockRejPMF
  rw [← uniformOfFintype_map_equiv e, PMF.map_comp, ← uniformOfFintype_prod, PMF.map_bind]
  refine bind_congr_on_support _ _ _ fun r0 _ => ?_
  rw [PMF.map_comp]
  by_cases h : f rPrev r0 = y
  · simp only [h, ↓reduceIte]
    have hc : (((fun trials =>
        if (decodeBlockRej f (T + 1) true rPrev y trials).1 = true then
          some (decodeBlockRej f (T + 1) true rPrev y trials).2
        else none) ∘ e) ∘ fun b => (r0, b)) = fun _ => some r0 := by
      funext rest
      simp [e, decodeBlockRej_succ, h]
    rw [hc]; exact PMF.map_const _ _
  · simp only [h, ↓reduceIte]
    congr 1; funext rest
    simp [e, decodeBlockRej_succ, h, Function.comp_def]

/-- Exact point mass of `blockRejPMF` on `some r`:
`0` if `f rPrev r ≠ y`, and `(2^s)⁻¹ / p_y * (1 - (1 - p_y)^T)` if `f rPrev r = y`. -/
theorem blockRejPMF_apply_some_toReal {α : Type*} {s ℓ : ℕ}
    (f : α → BitString s → BitString ℓ) (T : ℕ) (rPrev : α) (y : BitString ℓ) (r : BitString s) :
    (blockRejPMF f T rPrev y (some r)).toReal =
      if f rPrev r = y then
        ((Fintype.card (BitString s) : ℝ)⁻¹ /
          ((PMF.uniformOfFintype (BitString s)).map (f rPrev) y).toReal) *
          (1 - (1 - ((PMF.uniformOfFintype (BitString s)).map (f rPrev) y).toReal) ^ T)
      else 0 := by
  classical
  set p : ℝ := ((PMF.uniformOfFintype (BitString s)).map (f rPrev) y).toReal
  set c : ℝ := (Fintype.card (BitString s) : ℝ)⁻¹
  induction T with
  | zero =>
    have h0 : blockRejPMF f 0 rPrev y (some r) = 0 := by
      unfold blockRejPMF
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun _ _ => by simp [decodeBlockRej_zero]
    simp [h0]
  | succ T ih =>
    rw [blockRejPMF_succ, bind_apply_toReal]
    by_cases hr : f rPrev r = y
    · simp only [hr, ↓reduceIte] at ih ⊢
      have hp_pos : 0 < p := by
        have hmem : y ∈ ((PMF.uniformOfFintype (BitString s)).map (f rPrev)).support :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, hr⟩
        exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmem) (PMF.apply_ne_top _ _)
      have hsum_ne : (∑ r0 : BitString s, if f rPrev r0 ≠ y then c else 0) = 1 - p := by
        have hp_eq : p = ∑ r0 : BitString s, if f rPrev r0 = y then c else 0 := by
          dsimp only [p, c]
          rw [map_apply_toReal]
          refine Finset.sum_congr rfl fun r0 _ => ?_
          rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          by_cases h0 : f rPrev r0 = y
          · simp [h0]
          · simp [h0, Ne.symm h0]
        have hcard0 : (Fintype.card (BitString s) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have htot : (∑ _r0 : BitString s, c) = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard0]
        have hsplit : (∑ r0 : BitString s, if f rPrev r0 = y then c else 0) +
            (∑ r0 : BitString s, if f rPrev r0 ≠ y then c else 0) = ∑ _r0 : BitString s, c := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r0 _ => by by_cases h : f rPrev r0 = y <;> simp [h]
        linarith
      have hterm (r0 : BitString s) :
          ((PMF.uniformOfFintype (BitString s)) r0).toReal *
            ((if f rPrev r0 = y then PMF.pure (some r0) else blockRejPMF f T rPrev y)
              (some r)).toReal =
          (if r0 = r then c else 0) +
            (if f rPrev r0 ≠ y then c else 0) * (blockRejPMF f T rPrev y (some r)).toReal := by
        rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        change c * _ = _
        by_cases h0 : f rPrev r0 = y
        · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
          by_cases heq : r0 = r
          · subst heq; simp [PMF.pure_apply]
          · simp [PMF.pure_apply, Ne.symm heq, heq]
        · have hne : r0 ≠ r := fun h => h0 (h ▸ hr)
          simp [h0, hne]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_mul, hsum_ne, ih]
      field_simp [hp_pos.ne']
      ring
    · simp only [hr, ↓reduceIte] at ih ⊢
      refine Finset.sum_eq_zero fun r0 _ => ?_
      by_cases h0 : f rPrev r0 = y
      · have hne : r0 ≠ r := fun h => hr (h ▸ h0)
        simp [h0, PMF.pure_apply, Ne.symm hne]
      · simp [h0, ih]

/-- Total success probability of `blockRejPMF` on target $y$:
$\Pr[\mathsf{blockRejPMF} \neq \bot] = 1 - (1 - p_y)^T$. -/
theorem blockRejPMF_success_prob_toReal {α : Type*} {s ℓ : ℕ}
    (f : α → BitString s → BitString ℓ) (T : ℕ) (rPrev : α) (y : BitString ℓ) :
    (∑ r : BitString s, (blockRejPMF f T rPrev y (some r)).toReal) =
      1 - (1 - ((PMF.uniformOfFintype (BitString s)).map (f rPrev) y).toReal) ^ T := by
  classical
  set p : ℝ := ((PMF.uniformOfFintype (BitString s)).map (f rPrev) y).toReal
  set c : ℝ := (Fintype.card (BitString s) : ℝ)⁻¹
  simp_rw [blockRejPMF_apply_some_toReal]
  by_cases hp : p = 0
  · have hnone : ∀ r : BitString s, f rPrev r ≠ y := fun r hr => by
      have hmem : y ∈ ((PMF.uniformOfFintype (BitString s)).map (f rPrev)).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, hr⟩
      have hpos : 0 < p :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmem) (PMF.apply_ne_top _ _)
      linarith
    have h0 : (∑ r : BitString s,
        if f rPrev r = y then (c / p) * (1 - (1 - p) ^ T) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp [hnone r]
    rw [h0, hp]; simp
  · have hp_eq : p = ∑ r : BitString s, if f rPrev r = y then c else 0 := by
      dsimp only [p, c]
      rw [map_apply_toReal]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      by_cases h0 : f rPrev r = y
      · simp [h0]
      · simp [h0, Ne.symm h0]
    calc ∑ r : BitString s, (if f rPrev r = y then (c / p) * (1 - (1 - p) ^ T) else 0)
        = (∑ r : BitString s, if f rPrev r = y then c else 0) * ((1 - (1 - p) ^ T) / p) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      _ = p * ((1 - (1 - p) ^ T) / p) := by rw [← hp_eq]
      _ = 1 - (1 - p) ^ T := mul_div_cancel₀ _ hp

/-- Rejection-sampling simulator packaged as an `OnlineSimulator G` using Algorithm 1
(`algo:bounded`) and `OnlineBlockGen.exists_rejSimCircuit`. -/
noncomputable def OnlineBlockGen.toRejOnlineSimulator {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) {T : ℕ} (hT : 1 ≤ T) :
    Σ' S : OnlineSimulator G,
      S.cost ≤ 10 * T * G.cost ∧
      (∀ i rPrev yi, S.stepKernel i rPrev yi = blockRejPMF (G.evalBlockStep i) T rPrev yi) ∧
      (∀ y, S.fullPMF y = G.rejSimPMF T y) := by
  classical
  let hEx := G.exists_rejSimCircuit hT
  let S_circ := Classical.choose hEx
  have hSpec := Classical.choose_spec hEx
  have hstep_consistent : ∀ (i : Fin m) (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2))
      (yi : BitString (ℓ i)) (ri : BitString (G.randLen i)),
      some ri ∈ (blockRejPMF (G.evalBlockStep i) T rPrev yi).support →
        G.evalBlockStep i rPrev ri = yi := by
    intro i rPrev yi ri hmem
    by_contra hne
    have h0 := blockRejPMF_apply_some_toReal (G.evalBlockStep i) T rPrev yi ri
    simp only [hne, ↓reduceIte] at h0
    have hpos : 0 < (blockRejPMF (G.evalBlockStep i) T rPrev yi (some ri)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmem) (PMF.apply_ne_top _ _)
    linarith
  have hloop_eq : ∀ (k : ℕ) (hk : k ≤ m) (yp : PrefixTuple ℓ k hk),
      onlineSimPrefixPMF G (fun i rPrev yi => blockRejPMF (G.evalBlockStep i) T rPrev yi) k hk yp =
        G.rejSimPrefixPMF T k hk yp := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk yp
      rw [onlineSimPrefixPMF_succ, OnlineBlockGen.rejSimPrefixPMF_succ, ih (Nat.le_of_succ_le hk)]
      refine bind_congr_on_support _ _ _ fun oPref _ => ?_
      cases oPref with
      | none => rfl
      | some rPrev =>
        change (blockRejPMF (G.evalBlockStep ⟨k, hk⟩) T rPrev (prefixLast hk yp)).map _ = _
        unfold blockRejPMF
        rw [PMF.map_comp]
        congr 1; funext tr
        simp only [Function.comp_apply]
        split_ifs <;> rfl
  let S : OnlineSimulator G :=
    { stepKernel := fun i rPrev yi => blockRejPMF (G.evalBlockStep i) T rPrev yi
      consistent := hstep_consistent
      flatCircuit := S_circ
      realizes := fun y => by
        rw [hSpec.2 y, OnlineBlockGen.rejSimPMF_eq, PMF.map_comp,
          hloop_eq m le_rfl ((prefixFullEquiv ℓ).symm y)]
        congr 1; funext o; cases o <;> rfl }
  refine ⟨S, hSpec.1, fun _ _ _ => rfl, fun y => ?_⟩
  simp only [OnlineSimulator.fullPMF_eq, OnlineSimulator.prefixPMF_eq, OnlineBlockGen.rejSimPMF_eq,
    S, hloop_eq]

/-! ### Next-block inaccessible relative entropy (Definition 4.4, `def:block-hard`) -/

/-- Dummy-randomness joint distribution $(R, Y)$ where $R$ is uniform on `BlockTuple G.randLen`
and independent of $Y$ (`sections/ie.tex:161-162`). -/
@[expose] noncomputable def dummyJointPMF {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (Y : PMF (BlockTuple ℓ)) :
    PMF (BlockTuple G.randLen × BlockTuple ℓ) :=
  (PMF.uniformOfFintype (BlockTuple G.randLen)).bind fun r => Y.map fun y => (r, y)

/-- Step-`i` conditional pair $((\widetilde{R}_{<i}, \widetilde{Y}_{<i}), \widetilde{Y}_i)$ for an
online $m$-block generator `G`. -/
@[expose] noncomputable def OnlineBlockGen.inaccStepPMF {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (i : Fin m) :
    PMF ((PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) ×
      PrefixTuple ℓ i.1 (Nat.le_of_succ_le i.2)) × BitString (ℓ i)) :=
  G.jointPMF.map fun p =>
    ((takePrefix i.1 (Nat.le_of_succ_le i.2) p.1, takePrefix i.1 (Nat.le_of_succ_le i.2) p.2),
      p.2 i)

theorem OnlineBlockGen.inaccStepPMF_eq_map {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (i : Fin m) :
    G.inaccStepPMF i =
      (PMF.uniformOfFintype (BlockTuple G.randLen)).map fun r =>
        ((takePrefix i.1 (Nat.le_of_succ_le i.2) r,
          takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)), G.eval r i) := by
  unfold OnlineBlockGen.inaccStepPMF
  rw [OnlineBlockGen.jointPMF_eq, PMF.map_comp]
  rfl

/-- Step-`i` conditional pair $((R_{<i}, Y_{<i}), Y_i)$ with dummy independent $R$. -/
@[expose] noncomputable def dummyInaccStepPMF {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (Y : PMF (BlockTuple ℓ)) (i : Fin m) :
    PMF ((PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) ×
      PrefixTuple ℓ i.1 (Nat.le_of_succ_le i.2)) × BitString (ℓ i)) :=
  (dummyJointPMF G Y).map fun p =>
    ((takePrefix i.1 (Nat.le_of_succ_le i.2) p.1, takePrefix i.1 (Nat.le_of_succ_le i.2) p.2),
      p.2 i)

/-- **Remark (`sections/ie.tex:175-180`), Part 1**: the conditional law
$\widetilde{Y}_i \mid \widetilde{R}_{<i} = r_{<i}, \widetilde{Y}_{<i} = y_{<i}$ is precisely
$\widetilde{\mathsf{G}}_i(r_{<i}, \widetilde{R}_i)$ for uniform $\widetilde{R}_i$. -/
theorem conditionalSnd_inaccStepPMF_eq {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (i : Fin m) (r : BlockTuple G.randLen) :
    conditionalSnd (G.inaccStepPMF i)
        (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
          takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) =
      (PMF.uniformOfFintype (BitString (G.randLen i))).map
        (G.evalBlockStep i (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) := by
  classical
  let rPrev := takePrefix i.1 (Nat.le_of_succ_le i.2) r
  let pref := (rPrev, takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))
  have hpref : pref ∈ ((G.inaccStepPMF i).map Prod.fst).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(pref, G.eval r i),
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, G.eval r),
        (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩, rfl⟩, rfl⟩
  let S : Finset (BlockTuple G.randLen) :=
    Finset.univ.filter fun r' => takePrefix i.1 (Nat.le_of_succ_le i.2) r' = rPrev
  have hS_agree : ∀ r' ∈ S, takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r') =
      takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r) := fun r' hr' => by
    have hpre : takePrefix i.1 (Nat.le_of_succ_le i.2) r' = rPrev := (Finset.mem_filter.mp hr').2
    funext j
    exact G.eval_eq_of_prefix_eq ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le i.2)⟩ fun k hk =>
      congrFun hpre ⟨k.1, lt_of_le_of_lt hk j.2⟩
  have hS_eval_i : ∀ r' ∈ S, G.eval r' i = G.evalBlockStep i rPrev (r' i) := fun r' hr' => by
    have hpre : takePrefix i.1 (Nat.le_of_succ_le i.2) r' = rPrev := (Finset.mem_filter.mp hr').2
    rw [G.eval_eq_evalBlockStep r' i, hpre]
  let Tail := (j : { j : Fin m // i.1 < j.1 }) → BitString (G.randLen j.1)
  let eS : S ≃ BitString (G.randLen i) × Tail :=
    { toFun := fun r' => (r'.1 i, fun j => r'.1 j.1)
      invFun := fun p =>
        ⟨fun j =>
          if hlt : j.1 < i.1 then rPrev ⟨j.1, hlt⟩
          else if heq : j = i then heq ▸ p.1
          else p.2 ⟨j, lt_of_le_of_ne (not_lt.mp hlt) (fun h => heq (Fin.ext h).symm)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          funext fun j => by rw [takePrefix_apply]; dsimp only; simp only [j.2, ↓reduceDIte]⟩⟩
      left_inv := fun ⟨r', hr'⟩ => by
        have hpre := (Finset.mem_filter.mp hr').2
        apply Subtype.ext; funext j
        by_cases hlt : j.1 < i.1
        · simp only [hlt, ↓reduceDIte]; exact (congrFun hpre ⟨j.1, hlt⟩).symm
        · by_cases heq : j = i
          · subst heq; simp
          · simp [hlt, heq]
      right_inv := fun ⟨ri, tail⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨j, hj⟩
          have hne : j ≠ i := fun h => ne_of_gt hj (congrArg Fin.val h)
          simp [not_lt.mpr hj.le, hne] }
  have hcard_S : S.card = Fintype.card (BitString (G.randLen i)) * Fintype.card Tail := by
    rw [← Fintype.card_coe, Fintype.card_congr eS, Fintype.card_prod]
  have hden : ((G.inaccStepPMF i).map Prod.fst) pref =
      (S.card : ℝ≥0∞) / (Fintype.card (BlockTuple G.randLen) : ℝ≥0∞) := by
    rw [OnlineBlockGen.inaccStepPMF_eq_map, PMF.map_comp, PMF.map_apply, tsum_fintype]
    simp only [Function.comp_apply]
    have hsum : (∑ r' : BlockTuple G.randLen,
        if pref = (takePrefix i.1 (Nat.le_of_succ_le i.2) r',
            takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r'))
        then (PMF.uniformOfFintype (BlockTuple G.randLen)) r' else 0) =
        ∑ _r' ∈ S, (Fintype.card (BlockTuple G.randLen) : ℝ≥0∞)⁻¹ := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun r' hr' => ?_
        have h1 : takePrefix i.1 (Nat.le_of_succ_le i.2) r' = rPrev := (Finset.mem_filter.mp hr').2
        have hEq : pref = (takePrefix i.1 (Nat.le_of_succ_le i.2) r',
            takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r')) :=
          Prod.ext h1.symm (hS_agree r' hr').symm
        simp [hEq, PMF.uniformOfFintype_apply]
      · intro r' _ hr'
        have hne : pref ≠ (takePrefix i.1 (Nat.le_of_succ_le i.2) r',
            takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r')) := fun h =>
          hr' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj h).1.symm⟩)
        simp [hne]
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_congr rfl fun r' _ => ?_).trans hsum
    split_ifs <;> rfl
  ext yi
  rw [conditionalSnd_apply _ _ hpref, hden]
  have hnum : G.inaccStepPMF i (pref, yi) =
      ((Finset.univ.filter fun ri : BitString (G.randLen i) =>
        G.evalBlockStep i rPrev ri = yi).card * Fintype.card Tail : ℕ) /
        (Fintype.card (BlockTuple G.randLen) : ℝ≥0∞) := by
    rw [OnlineBlockGen.inaccStepPMF_eq_map, PMF.map_apply, tsum_fintype]
    let Tset := S.filter fun r' => G.eval r' i = yi
    have hTcard : Tset.card =
        (Finset.univ.filter fun ri : BitString (G.randLen i) =>
          G.evalBlockStep i rPrev ri = yi).card * Fintype.card Tail := by
      let eT : Tset ≃ { ri : BitString (G.randLen i) // G.evalBlockStep i rPrev ri = yi } × Tail :=
        { toFun := fun ⟨r', hr'⟩ =>
            have hrS : r' ∈ S := (Finset.mem_filter.mp hr').1
            (⟨r' i, (hS_eval_i r' hrS).symm.trans (Finset.mem_filter.mp hr').2⟩, (eS ⟨r', hrS⟩).2)
          invFun := fun ⟨⟨ri, hri⟩, tail⟩ =>
            let sVal := eS.symm (ri, tail)
            ⟨sVal.1, Finset.mem_filter.mpr ⟨sVal.2, by
              rw [hS_eval_i sVal.1 sVal.2,
                show sVal.1 i = ri from congrArg Prod.fst (eS.apply_symm_apply (ri, tail)), hri]⟩⟩
          left_inv := fun ⟨r', hr'⟩ => by
            have hrS : r' ∈ S := (Finset.mem_filter.mp hr').1
            refine Subtype.ext ?_
            exact congrArg (Subtype.val : ↥S → _) (eS.symm_apply_apply ⟨r', hrS⟩)
          right_inv := fun ⟨⟨ri, hri⟩, tail⟩ => by
            have h := eS.apply_symm_apply (ri, tail)
            refine Prod.ext (Subtype.ext ?_) ?_
            · exact congrArg (Prod.fst : BitString (G.randLen i) × Tail → _) h
            · exact congrArg (Prod.snd : BitString (G.randLen i) × Tail → _) h }
      rw [← Fintype.card_coe, Fintype.card_congr eT, Fintype.card_prod, Fintype.card_subtype]
    rw [← hTcard, div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
    rw [← Finset.sum_subset (Finset.subset_univ Tset)]
    · refine Finset.sum_congr rfl fun r' hr' => ?_
      have hrS : r' ∈ S := (Finset.mem_filter.mp hr').1
      have hry : G.eval r' i = yi := (Finset.mem_filter.mp hr').2
      have hEq : (pref, yi) = ((takePrefix i.1 (Nat.le_of_succ_le i.2) r',
          takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r')), G.eval r' i) :=
        Prod.ext (Prod.ext (Finset.mem_filter.mp hrS).2.symm (hS_agree r' hrS).symm) hry.symm
      simp [hEq, PMF.uniformOfFintype_apply]
    · intro r' _ hr'
      have hne : (pref, yi) ≠ ((takePrefix i.1 (Nat.le_of_succ_le i.2) r',
          takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r')), G.eval r' i) := fun h => by
        have h1 := Prod.mk.inj h
        exact hr' (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj h1.1).1.symm⟩, h1.2.symm⟩)
      simp [hne]
  rw [hnum, hcard_S, uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set N := (Finset.univ.filter fun ri : BitString (G.randLen i) =>
    G.evalBlockStep i rPrev ri = yi).card
  set A := Fintype.card (BitString (G.randLen i))
  set B := Fintype.card Tail
  set C := Fintype.card (BlockTuple G.randLen)
  have hA0 : (A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB0 : (B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hC0 : (C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Nat.cast_mul, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top C)))
      (Or.inl (ENNReal.inv_ne_top.mpr hC0)),
    inv_inv, ENNReal.mul_inv (Or.inl hA0) (Or.inl (ENNReal.natCast_ne_top A))]
  calc (C : ℝ≥0∞) * ((A : ℝ≥0∞)⁻¹ * (B : ℝ≥0∞)⁻¹) *
          ((C : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * (B : ℝ≥0∞)))
      = ((A : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)) * ((B : ℝ≥0∞)⁻¹ * (B : ℝ≥0∞)) *
          ((C : ℝ≥0∞) * (C : ℝ≥0∞)⁻¹) := by ring
    _ = ((A : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)) * 1 * 1 := by
        rw [ENNReal.inv_mul_cancel hB0 (ENNReal.natCast_ne_top B),
          ENNReal.mul_inv_cancel hC0 (ENNReal.natCast_ne_top C)]
    _ = (A : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) := by simp

/-- **Remark (`sections/ie.tex:175-180`), Part 2**: the conditional law
$Y_i \mid R_{<i} = r_{<i}, Y_{<i} = y_{<i}$ (for dummy independent uniform $R$) is precisely
$Y_i \mid Y_{<i} = y_{<i}$. -/
theorem conditionalSnd_dummyInaccStepPMF_eq {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (Y : PMF (BlockTuple ℓ)) (i : Fin m)
    (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2))
    (yPrev : PrefixTuple ℓ i.1 (Nat.le_of_succ_le i.2))
    (hyPrev : yPrev ∈ ((blockStepPMF Y i).map Prod.fst).support) :
    conditionalSnd (dummyInaccStepPMF G Y i) (rPrev, yPrev) =
      conditionalSnd (blockStepPMF Y i) yPrev := by
  classical
  let e : BlockTuple G.randLen ≃
      PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) ×
        ((j : { j : Fin m // ¬ j.1 < i.1 }) → BitString (G.randLen j.1)) :=
    { toFun := fun r => (takePrefix i.1 (Nat.le_of_succ_le i.2) r, fun j => r j.1)
      invFun := fun p j => if h : j.1 < i.1 then p.1 ⟨j.1, h⟩ else p.2 ⟨j, h⟩
      left_inv := fun r => by funext j; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨p1, p2⟩ => by
        apply Prod.ext
        · funext j; dsimp only; rw [takePrefix_apply]; dsimp only; simp only [j.2, ↓reduceDIte]
        · funext ⟨j, hj⟩; simp [hj] }
  have hR : (PMF.uniformOfFintype (BlockTuple G.randLen)).map
      (takePrefix i.1 (Nat.le_of_succ_le i.2)) =
      PMF.uniformOfFintype (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) := by
    calc (PMF.uniformOfFintype (BlockTuple G.randLen)).map
          (takePrefix i.1 (Nat.le_of_succ_le i.2))
        = ((PMF.uniformOfFintype (BlockTuple G.randLen)).map e).map Prod.fst := by
          rw [PMF.map_comp]; rfl
      _ = _ := by rw [uniformOfFintype_map_equiv e, uniformOfFintype_prod_map_fst]
  have hjoint : dummyInaccStepPMF G Y i =
      (PMF.uniformOfFintype (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2))).bind fun r' =>
        (blockStepPMF Y i).map fun q => ((r', q.1), q.2) := by
    unfold dummyInaccStepPMF dummyJointPMF
    rw [blockStepPMF_eq, PMF.map_bind, ← hR, PMF.bind_map]
    refine bind_congr_on_support _ _ _ fun r _ => ?_
    simp only [PMF.map_comp, Function.comp_def]
    rfl
  have hfst : (dummyInaccStepPMF G Y i).map Prod.fst =
      (PMF.uniformOfFintype (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2))).bind fun r' =>
        ((blockStepPMF Y i).map Prod.fst).map fun y' => (r', y') := by
    rw [hjoint, PMF.map_bind]
    refine bind_congr_on_support _ _ _ fun r' _ => ?_
    simp only [PMF.map_comp, Function.comp_def]
  have hpref : (rPrev, yPrev) ∈ ((dummyInaccStepPMF G Y i).map Prod.fst).support := by
    rw [hfst]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨rPrev, mem_support_uniformOfFintype rPrev,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨yPrev, hyPrev, rfl⟩⟩
  have hden : ((dummyInaccStepPMF G Y i).map Prod.fst) (rPrev, yPrev) =
      (PMF.uniformOfFintype (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) rPrev) *
        ((blockStepPMF Y i).map Prod.fst) yPrev := by
    rw [hfst, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single rPrev]
    · rw [Cslib.Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    · intro r' _ hr'
      have h0 : (((blockStepPMF Y i).map Prod.fst).map fun y' => (r', y')) (rPrev, yPrev) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      rw [h0, mul_zero]
    · simp
  ext yi
  rw [conditionalSnd_apply _ _ hpref, conditionalSnd_apply _ _ hyPrev, hden]
  have hnum : dummyInaccStepPMF G Y i ((rPrev, yPrev), yi) =
      (PMF.uniformOfFintype (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) rPrev) *
        blockStepPMF Y i (yPrev, yi) := by
    rw [hjoint, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single rPrev]
    · exact congrArg _ (Cslib.Probability.PMF.map_apply_of_injective (blockStepPMF Y i)
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2) (yPrev, yi))
    · intro r' _ hr'
      have h0 : ((blockStepPMF Y i).map fun q => ((r', q.1), q.2)) ((rPrev, yPrev), yi) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      rw [h0, mul_zero]
    · simp
  rw [hnum]
  set c := PMF.uniformOfFintype (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) rPrev
  have hc0 : c ≠ 0 := (PMF.mem_support_iff _ _).mp (mem_support_uniformOfFintype rPrev)
  rw [ENNReal.mul_div_mul_left _ _ hc0 (PMF.apply_ne_top _ _)]

/-- **Definition 4.4, Part 1** (`def:block-hard`, `sections/ie.tex:150-162`):
$(Y_1, \dots, Y_m)$ has **next-block inaccessible relative entropy $(t, \Delta)$**. -/
@[expose] def HasNextBlockInaccRelEntropy {m : ℕ} {ℓ : Fin m → ℕ}
    (Y : PMF (BlockTuple ℓ)) (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ (G : OnlineBlockGen m ℓ), G.outputPMF.support ⊆ Y.support → G.cost ≤ t →
    (Δ : EReal) < ∑ i : Fin m, condKLDivBits (G.inaccStepPMF i) (dummyInaccStepPMF G Y i)

/-- **Definition 4.4, Part 2** (`def:block-hard`, `sections/ie.tex:162-173`):
$(Y_1, \dots, Y_m)$ has **next-block inaccessible $\delta$-min relative entropy $(t, \Delta)$**. -/
@[expose] def HasNextBlockInaccMinRelEntropy {m : ℕ} {ℓ : Fin m → ℕ}
    (Y : PMF (BlockTuple ℓ)) (t : ℕ) (δ Δ : ℝ) : Prop :=
  ∀ (G : OnlineBlockGen m ℓ), G.outputPMF.support ⊆ Y.support → G.cost ≤ t →
    ((PMF.uniformOfFintype (BlockTuple G.randLen)).toOuterMeasure
      { r | (∑ i : Fin m,
          condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G Y i)
            (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
              takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))
            (G.eval r i)) ≤ (Δ : EReal) }).toReal < δ

/-! ### Lemma 4.5 (`lem:bkl-reduction`) and Lemma 4.6 (`lem:stexpectation`) -/

/-- Exact rejection-sampling success probability for block $i$ given prefix randomness $r_{<i}$ and
target block $y_i$:
$\Pr[\widehat{Y}_i = y_i \mid Y_i = y_i, \widehat{R}_{<i} = r_{<i}] =
1 - (1 - \Pr[\widetilde{\mathsf{G}}_i(r_{<i}, \widetilde{R}_i) = y_i])^T$. -/
@[expose] noncomputable def blockRejSuccessProb {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (T : ℕ) (i : Fin m)
    (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) (yi : BitString (ℓ i)) : ℝ :=
  1 - (1 - ((PMF.uniformOfFintype (BitString (G.randLen i))).map
    (G.evalBlockStep i rPrev) yi).toReal) ^ T

theorem blockRejSuccessProb_eq {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (T : ℕ) (i : Fin m)
    (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) (yi : BitString (ℓ i)) :
    blockRejSuccessProb G T i rPrev yi =
      1 - (1 - ((PMF.uniformOfFintype (BitString (G.randLen i))).map
        (G.evalBlockStep i rPrev) yi).toReal) ^ T := rfl

theorem blockRejSuccessProb_eq_sum {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (T : ℕ) (i : Fin m)
    (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) (yi : BitString (ℓ i)) :
    blockRejSuccessProb G T i rPrev yi =
      ∑ ri : BitString (G.randLen i),
        (blockRejPMF (G.evalBlockStep i) T rPrev yi (some ri)).toReal :=
  (blockRejPMF_success_prob_toReal (G.evalBlockStep i) T rPrev yi).symm

/-- Marginalizing `onlineSimOptLoop` from `n` down to `k ≤ n` yields `onlineSimOptLoop` at `k`. -/
private theorem onlineSimOptLoop_map_take {m : ℕ} {ℓ : Fin m → ℕ} (G : OnlineBlockGen m ℓ)
    (stepKernel : (i : Fin m) → PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) →
      BitString (ℓ i) → PMF (Option (BitString (G.randLen i))))
    (y : BlockTuple ℓ) (k : ℕ) :
    ∀ (n : ℕ) (hn : n ≤ m) (hkn : k ≤ n),
      (onlineSimOptLoop G stepKernel y n hn).map
        (fun f (j : Fin k) => f ⟨j.1, lt_of_lt_of_le j.2 hkn⟩) =
      onlineSimOptLoop G stepKernel y k (le_trans hkn hn)
  | 0, hn, hkn => by
    obtain rfl : k = 0 := Nat.le_zero.mp hkn
    exact PMF.map_id _
  | n + 1, hn, hkn => by
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact PMF.map_id _
    · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
      rw [onlineSimOptLoop_succ, PMF.map_bind]
      have hstep :
          ∀ (pref : (j : Fin n) →
              Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hn)⟩)))
            (q : PMF (Option (BitString (G.randLen ⟨n, hn⟩)))),
            (PMF.map
              (fun (f : (j : Fin (n + 1)) →
                Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hn⟩)))
                (j : Fin k) => f ⟨j.1, lt_of_lt_of_le j.2 hkn⟩)
              (PMF.map
                (fun (oCur : Option (BitString (G.randLen ⟨n, hn⟩))) (j : Fin (n + 1)) =>
                  Fin.lastCases
                    (motive := fun j => Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hn⟩)))
                    oCur (fun j' => pref j') j) q)) =
            PMF.pure (fun j : Fin k => pref ⟨j.1, lt_of_lt_of_le j.2 hle⟩) := by
        intro pref q
        rw [PMF.map_comp]
        have hconst :
            ((fun (f : (j : Fin (n + 1)) →
                Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hn⟩)))
                (j : Fin k) => f ⟨j.1, lt_of_lt_of_le j.2 hkn⟩) ∘
              fun (oCur : Option (BitString (G.randLen ⟨n, hn⟩))) (j : Fin (n + 1)) =>
                Fin.lastCases
                  (motive := fun j => Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hn⟩)))
                  oCur (fun j' => pref j') j) =
            fun _ (j : Fin k) => pref ⟨j.1, lt_of_lt_of_le j.2 hle⟩ := by
          funext oCur j
          exact Fin.lastCases_castSucc
            (motive := fun j => Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hn⟩)))
            ⟨j.1, lt_of_lt_of_le j.2 hle⟩
        rw [hconst]; exact PMF.map_const q _
      calc (onlineSimOptLoop G stepKernel y n (Nat.le_of_succ_le hn)).bind (fun pref =>
              PMF.map
                (fun (f : (j : Fin (n + 1)) →
                  Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hn⟩)))
                  (j : Fin k) => f ⟨j.1, lt_of_lt_of_le j.2 hkn⟩)
                (PMF.map
                  (fun (oCur : Option (BitString (G.randLen ⟨n, hn⟩))) (j : Fin (n + 1)) =>
                    Fin.lastCases
                      (motive := fun j =>
                        Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hn⟩)))
                      oCur (fun j' => pref j') j) _))
          = (onlineSimOptLoop G stepKernel y n (Nat.le_of_succ_le hn)).bind
              (PMF.pure ∘ fun pref (j : Fin k) => pref ⟨j.1, lt_of_lt_of_le j.2 hle⟩) :=
            bind_congr_on_support _ _ _ fun pref _ => hstep pref _
        _ = _ := by
            rw [PMF.bind_pure_comp]
            exact onlineSimOptLoop_map_take G stepKernel y k n (Nat.le_of_succ_le hn) hle

/-- Prefix factorization of `simBlockOptPMF` at any all-`some` prefix. -/
private theorem simBlockOptPMF_prefix_apply_some {m : ℕ} {ℓ : Fin m → ℕ} {G : OnlineBlockGen m ℓ}
    (Y : PMF (BlockTuple ℓ)) (S : OnlineSimulator G)
    (k : ℕ) (hk : k ≤ m) (rP : PrefixTuple G.randLen k hk) (yP : PrefixTuple ℓ k hk) :
    ((OnlineSimulator.simBlockOptPMF Y S).map (depTake hk)) (fun j => (some (rP j), yP j)) =
      (Y.map (takePrefix k hk) yP) * S.prefixPMF k hk yP (some rP) := by
  classical
  rw [OnlineSimulator.simBlockOptPMF_eq, OnlineSimulator.prefixPMF_eq,
    PMF.map_bind, PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [PMF.map_comp]
  by_cases hy' : yP = takePrefix k hk y'
  · subst hy'
    simp only [↓reduceIte]
    congr 1
    have hfact : (depTake hk ∘ fun (rHat : (i : Fin m) → Option (BitString (G.randLen i))) i =>
          (rHat i, y' i)) =
        (fun (f : (j : Fin k) → Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hk⟩)))
          (j : Fin k) => (f j, takePrefix k hk y' j)) ∘
        (fun (rHat : (i : Fin m) → Option (BitString (G.randLen i))) (j : Fin k) =>
          rHat ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := rfl
    rw [hfact, ← PMF.map_comp]
    have hinj : Function.Injective
        (fun f : (j : Fin k) → Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) =>
          fun j => (f j, takePrefix k hk y' j)) :=
      fun _ _ h => funext fun j => (Prod.mk.inj (congrFun h j)).1
    rw [Cslib.Probability.PMF.map_apply_of_injective _ hinj (fun j => some (rP j)),
      onlineSimOptLoop_map_take G S.stepKernel y' k m le_rfl hk,
      onlineSimOptLoop_apply_some S.stepKernel y' k hk rP]
  · simp only [hy', ↓reduceIte, zero_mul]
    have h0 : (PMF.map (depTake hk ∘
        fun (rHat : (i : Fin m) → Option (BitString (G.randLen i))) i => (rHat i, y' i))
        (onlineSimOptLoop G S.stepKernel y' m le_rfl)) (fun j => (some (rP j), yP j)) = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun rHat _ => ?_
      have hne : (fun j => (some (rP j), yP j)) ≠
          depTake hk (fun i => (rHat i, y' i)) := fun h => by
        apply hy'; funext j
        exact (Prod.mk.inj (congrFun h j)).2
      simp [hne]
    rw [h0, mul_zero]

/-- Term-by-term samplewise decomposition of Lemma 4.5 (`lem:bkl-reduction`) for block `i`. -/
theorem lemma_bkl_reduction_block {m : ℕ} {ℓ : Fin m → ℕ}
    (Y : PMF (BlockTuple ℓ)) (G : OnlineBlockGen m ℓ)
    (hGsupp : G.outputPMF.support ⊆ Y.support) {T : ℕ} (hT : 1 ≤ T)
    (S : OnlineSimulator G)
    (hSkern : ∀ i rPrev yi, S.stepKernel i rPrev yi = blockRejPMF (G.evalBlockStep i) T rPrev yi)
    (i : Fin m) (r : BlockTuple G.randLen) :
    let y := G.eval r
    let rPrev := takePrefix i.1 (Nat.le_of_succ_le i.2) r
    let yPrev := takePrefix i.1 (Nat.le_of_succ_le i.2) y
    condSampleKLDiv (blockStepPMF (OnlineSimulator.genBlockOptPMF G) i)
        (blockStepPMF (OnlineSimulator.simBlockOptPMF Y S) i)
        (depTake (Nat.le_of_succ_le i.2) (fun j => (some (r j), y j))) (some (r i), y i) =
      condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G Y i) (rPrev, yPrev) (y i) +
        (Real.logb 2 (1 / blockRejSuccessProb G T i rPrev (y i)) : EReal) := by
  classical
  intro y rPrev yPrev
  have hy_supp : y ∈ Y.support :=
    hGsupp ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩)
  have hYstep_supp : (yPrev, y i) ∈ (blockStepPMF Y i).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy_supp, rfl⟩
  have hYpref_supp : yPrev ∈ ((blockStepPMF Y i).map Prod.fst).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(yPrev, y i), hYstep_supp, rfl⟩
  have hYi_cond_pos : 0 < (conditionalSnd (blockStepPMF Y i) yPrev (y i)).toReal := by
    have hm : y i ∈ (conditionalSnd (blockStepPMF Y i) yPrev).support :=
      (mem_support_conditionalSnd_iff _ _ hYpref_supp _).mpr hYstep_supp
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hm) (PMF.apply_ne_top _ _)
  let pDist := (PMF.uniformOfFintype (BitString (G.randLen i))).map (G.evalBlockStep i rPrev)
  have hGstep_eq : G.evalBlockStep i rPrev (r i) = y i :=
    (G.eval_eq_evalBlockStep r i).symm
  have hp_pos : 0 < (pDist (y i)).toReal := by
    have hm : y i ∈ pDist.support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨r i, mem_support_uniformOfFintype (r i), hGstep_eq⟩
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hm) (PMF.apply_ne_top _ _)
  have hp_le1 : (pDist (y i)).toReal ≤ 1 := toReal_apply_le_one pDist (y i)
  have hsucc_pos : 0 < blockRejSuccessProb G T i rPrev (y i) := by
    unfold blockRejSuccessProb
    have hlt : (1 - (pDist (y i)).toReal) ^ T < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  have hGstep_inacc : ((rPrev, yPrev), y i) ∈ (G.inaccStepPMF i).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, y),
      (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩, rfl⟩
  have hDstep_inacc : ((rPrev, yPrev), y i) ∈ (dummyInaccStepPMF G Y i).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, y),
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r,
        (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy_supp, rfl⟩⟩, rfl⟩
  have hRHS1 : condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G Y i) (rPrev, yPrev) (y i) =
      (Real.logb 2 ((pDist (y i)).toReal /
        (conditionalSnd (blockStepPMF Y i) yPrev (y i)).toReal) : EReal) := by
    rw [condSampleKLDiv_of_mem_support hGstep_inacc hDstep_inacc,
      conditionalSnd_inaccStepPMF_eq G i r,
      conditionalSnd_dummyInaccStepPMF_eq G Y i rPrev yPrev hYpref_supp]
    have hm1 : y i ∈ pDist.support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨r i, mem_support_uniformOfFintype (r i), hGstep_eq⟩
    have hm2 : y i ∈ (conditionalSnd (blockStepPMF Y i) yPrev).support :=
      (mem_support_conditionalSnd_iff _ _ hYpref_supp _).mpr hYstep_supp
    exact sampleKLDiv_of_mem_support hm1 hm2
  let Pstep := blockStepPMF (OnlineSimulator.genBlockOptPMF G) i
  let Qstep := blockStepPMF (OnlineSimulator.simBlockOptPMF Y S) i
  let xPrev := depTake (Nat.le_of_succ_le i.2) (fun j => (some (r j), y j))
  have hPstep_supp : (xPrev, (some (r i), y i)) ∈ Pstep.support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨fun j => (some (r j), y j),
      (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩, rfl⟩
  have hxPrev_P : xPrev ∈ (Pstep.map Prod.fst).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(xPrev, (some (r i), y i)), hPstep_supp, rfl⟩
  have hPcond : (conditionalSnd Pstep xPrev (some (r i), y i)).toReal =
      (Fintype.card (BitString (G.randLen i)) : ℝ)⁻¹ := by
    let Tail := (j : { j : Fin m // i.1 < j.1 }) → BitString (G.randLen j.1)
    let S1 := Finset.univ.filter fun r' : BlockTuple G.randLen =>
      takePrefix i.1 (Nat.le_of_succ_le i.2) r' = rPrev
    let S2 := S1.filter fun r' => r' i = r i
    have hS1_eq (r' : BlockTuple G.randLen) :
        (depTake (Nat.le_of_succ_le i.2) (fun j => (some (r' j), G.eval r' j)) = xPrev) ↔
          r' ∈ S1 := by
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; funext j; exact Option.some.inj (Prod.mk.inj (congrFun h j)).1
      · intro h; funext j
        have hrj := congrFun h j
        have hyj : G.eval r' ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le i.2)⟩ =
            y ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le i.2)⟩ :=
          G.eval_eq_of_prefix_eq _ fun k hk => congrFun h ⟨k.1, lt_of_le_of_lt hk j.2⟩
        exact Prod.ext (congrArg some hrj) hyj
    have hS2_eq (r' : BlockTuple G.randLen) :
        ((depTake (Nat.le_of_succ_le i.2) (fun j => (some (r' j), G.eval r' j)),
          (some (r' i), G.eval r' i)) = (xPrev, (some (r i), y i))) ↔ r' ∈ S2 := by
      simp only [S2, Finset.mem_filter, Prod.mk.injEq, hS1_eq]
      constructor
      · rintro ⟨h1, h2a, _⟩; exact ⟨h1, Option.some.inj h2a⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, congrArg some h2, ?_⟩
        exact G.eval_eq_of_prefix_eq i fun k hk => by
          rcases eq_or_lt_of_le hk with rfl | hlt
          · exact h2
          · exact congrFun (Finset.mem_filter.mp h1).2 ⟨k.1, hlt⟩
    let e1 : S1 ≃ BitString (G.randLen i) × Tail :=
      { toFun := fun r' => (r'.1 i, fun j => r'.1 j.1)
        invFun := fun p =>
          ⟨fun j =>
            if hlt : j.1 < i.1 then rPrev ⟨j.1, hlt⟩
            else if heq : j = i then heq ▸ p.1
            else p.2 ⟨j, lt_of_le_of_ne (not_lt.mp hlt) (fun h => heq (Fin.ext h).symm)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            funext fun j => by rw [takePrefix_apply]; dsimp only; simp only [j.2, ↓reduceDIte]⟩⟩
        left_inv := fun ⟨r', hr'⟩ => by
          have hpre := (Finset.mem_filter.mp hr').2
          apply Subtype.ext; funext j
          by_cases hlt : j.1 < i.1
          · simp only [hlt, ↓reduceDIte]; exact (congrFun hpre ⟨j.1, hlt⟩).symm
          · by_cases heq : j = i
            · subst heq; simp
            · simp [hlt, heq]
        right_inv := fun ⟨ri, tail⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨j, hj⟩
            have hne : j ≠ i := fun h => ne_of_gt hj (congrArg Fin.val h)
            simp [not_lt.mpr hj.le, hne] }
    let e2 : S2 ≃ Tail :=
      { toFun := fun r' j => r'.1 j.1
        invFun := fun tail =>
          let sVal := e1.symm (r i, tail)
          ⟨sVal.1, Finset.mem_filter.mpr ⟨sVal.2,
            congrArg Prod.fst (e1.apply_symm_apply (r i, tail))⟩⟩
        left_inv := fun ⟨r', hr'⟩ => Subtype.ext (by
          have hr1 := (Finset.mem_filter.mp hr').1
          have hri := (Finset.mem_filter.mp hr').2
          simpa [e1, hri] using congrArg Subtype.val (e1.symm_apply_apply ⟨r', hr1⟩))
        right_inv := fun tail => congrArg Prod.snd (e1.apply_symm_apply (r i, tail)) }
    have hcard1 : S1.card = Fintype.card (BitString (G.randLen i)) * Fintype.card Tail := by
      rw [← Fintype.card_coe, Fintype.card_congr e1, Fintype.card_prod]
    have hcard2 : S2.card = Fintype.card Tail := by
      rw [← Fintype.card_coe, Fintype.card_congr e2]
    have hPnum : Pstep (xPrev, (some (r i), y i)) =
        (S2.card : ℝ≥0∞) / (Fintype.card (BlockTuple G.randLen) : ℝ≥0∞) := by
      dsimp only [Pstep]
      rw [blockStepPMF_eq, OnlineSimulator.genBlockOptPMF_eq,
        PMF.map_comp, PMF.map_apply, tsum_fintype, div_eq_mul_inv, ← nsmul_eq_mul,
        ← Finset.sum_const]
      simp only [Function.comp_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S2)]
      · refine Finset.sum_congr rfl fun r' hr' => ?_
        have hEq := ((hS2_eq r').mpr hr').symm
        simp [hEq, PMF.uniformOfFintype_apply]
      · intro r' _ hr'
        have hne : (xPrev, (some (r i), y i)) ≠
            (depTake (Nat.le_of_succ_le i.2) (fun j => (some (r' j), G.eval r' j)),
              (some (r' i), G.eval r' i)) := fun h => hr' ((hS2_eq r').mp h.symm)
        simp [hne]
    have hPden : (Pstep.map Prod.fst) xPrev =
        (S1.card : ℝ≥0∞) / (Fintype.card (BlockTuple G.randLen) : ℝ≥0∞) := by
      dsimp only [Pstep]
      rw [blockStepPMF_eq, OnlineSimulator.genBlockOptPMF_eq,
        PMF.map_comp, PMF.map_comp, PMF.map_apply, tsum_fintype, div_eq_mul_inv, ← nsmul_eq_mul,
        ← Finset.sum_const]
      simp only [Function.comp_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S1)]
      · refine Finset.sum_congr rfl fun r' hr' => ?_
        have hEq := ((hS1_eq r').mpr hr').symm
        simp [hEq, PMF.uniformOfFintype_apply]
      · intro r' _ hr'
        have hne : xPrev ≠ depTake (Nat.le_of_succ_le i.2) (fun j => (some (r' j), G.eval r' j)) :=
          fun h => hr' ((hS1_eq r').mp h.symm)
        simp [hne]
    rw [conditionalSnd_apply _ _ hxPrev_P, hPnum, hPden, hcard1, hcard2]
    set A := Fintype.card (BitString (G.randLen i))
    set B := Fintype.card Tail
    set C := Fintype.card (BlockTuple G.randLen)
    have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_mul]
    field_simp [hA0, hB0, hC0]
  have hS_step (k : ℕ) (hk : k + 1 ≤ m) :
      S.prefixPMF (k + 1) hk (takePrefix (k + 1) hk y) (some (takePrefix (k + 1) hk r)) =
        S.prefixPMF k (Nat.le_of_succ_le hk) (takePrefix k (Nat.le_of_succ_le hk) y)
          (some (takePrefix k (Nat.le_of_succ_le hk) r)) *
          blockRejPMF (G.evalBlockStep ⟨k, hk⟩) T (takePrefix k (Nat.le_of_succ_le hk) r)
            (y ⟨k, hk⟩) (some (r ⟨k, hk⟩)) := by
    have hk0 : k ≤ m := Nat.le_of_succ_le hk
    rw [OnlineSimulator.prefixPMF_eq, onlineSimPrefixPMF_succ, PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single (some (takePrefix k hk0 r))]
    · congr 1
      dsimp only
      have hlast_y : prefixLast hk (takePrefix (k + 1) hk y) = y ⟨k, hk⟩ := rfl
      rw [hlast_y, hSkern]
      have hinj : Function.Injective (Option.map (prefixSnoc hk (takePrefix k hk0 r))) :=
        Option.map_injective fun _ _ h => by
          simpa [prefixLast_prefixSnoc] using congrArg (prefixLast hk) h
      have hsnoc : Option.map (prefixSnoc hk (takePrefix k hk0 r)) (some (r ⟨k, hk⟩)) =
          some (takePrefix (k + 1) hk r) := by
        simp only [Option.map_some]
        congr 1; funext j
        induction j using Fin.lastCases with
        | last => simp [takePrefix_apply]
        | cast j' => simp [takePrefix_apply]
      rw [← hsnoc, Cslib.Probability.PMF.map_apply_of_injective _ hinj]
    · intro o _ ho
      cases o with
      | none => simp
      | some rP' =>
        have hne : rP' ≠ takePrefix k hk0 r := fun h => ho (congrArg some h)
        have h0 : ((S.stepKernel ⟨k, hk⟩ rP' (prefixLast hk (takePrefix (k + 1) hk y))).map
            (Option.map (prefixSnoc hk rP'))) (some (takePrefix (k + 1) hk r)) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun oRi _ => ?_
          cases oRi with
          | none => simp
          | some ri =>
            have : some (takePrefix (k + 1) hk r) ≠ some (prefixSnoc hk rP' ri) := fun h => by
              apply hne; funext j
              simpa [takePrefix_apply] using (congrFun (Option.some.inj h) j.castSucc).symm
            simp [this]
        rw [h0, mul_zero]
    · simp
  have hS_pos : ∀ (k : ℕ) (hk : k ≤ m),
      S.prefixPMF k hk (takePrefix k hk y) (some (takePrefix k hk r)) ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 : takePrefix 0 (Nat.zero_le m) r = fun j => j.elim0 := funext fun j => j.elim0
      rw [h1]; simp [OnlineSimulator.prefixPMF_eq, onlineSimPrefixPMF_zero]
    | succ k ih =>
      intro hk
      rw [hS_step k hk]
      refine mul_ne_zero (ih (Nat.le_of_succ_le hk)) fun h0 => ?_
      have htoReal := blockRejPMF_apply_some_toReal (G.evalBlockStep ⟨k, hk⟩) T
        (takePrefix k (Nat.le_of_succ_le hk) r) (y ⟨k, hk⟩) (r ⟨k, hk⟩)
      rw [h0, ENNReal.toReal_zero] at htoReal
      have hstep_eq : G.evalBlockStep ⟨k, hk⟩ (takePrefix k (Nat.le_of_succ_le hk) r) (r ⟨k, hk⟩) =
          y ⟨k, hk⟩ := (G.eval_eq_evalBlockStep r ⟨k, hk⟩).symm
      simp only [hstep_eq, ↓reduceIte] at htoReal
      set pk := ((PMF.uniformOfFintype (BitString (G.randLen ⟨k, hk⟩))).map
        (G.evalBlockStep ⟨k, hk⟩ (takePrefix k (Nat.le_of_succ_le hk) r)) (y ⟨k, hk⟩)).toReal
      have hpk_pos : 0 < pk := by
        have hm : y ⟨k, hk⟩ ∈ ((PMF.uniformOfFintype (BitString (G.randLen ⟨k, hk⟩))).map
            (G.evalBlockStep ⟨k, hk⟩ (takePrefix k (Nat.le_of_succ_le hk) r))).support :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨r ⟨k, hk⟩, mem_support_uniformOfFintype _, hstep_eq⟩
        exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hm) (PMF.apply_ne_top _ _)
      have hpk_le1 : pk ≤ 1 := toReal_apply_le_one _ _
      have hlt1 : (1 - pk) ^ T < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
      have hpos_prod : 0 < ((Fintype.card (BitString (G.randLen ⟨k, hk⟩)) : ℝ)⁻¹ / pk) *
          (1 - (1 - pk) ^ T) :=
        mul_pos (div_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hpk_pos) (by linarith)
      linarith
  have hQden : (Qstep.map Prod.fst) xPrev =
      (Y.map (takePrefix i.1 (Nat.le_of_succ_le i.2)) yPrev) *
        S.prefixPMF i.1 (Nat.le_of_succ_le i.2) yPrev (some rPrev) := by
    have hmap : Qstep.map Prod.fst =
        (OnlineSimulator.simBlockOptPMF Y S).map (depTake (Nat.le_of_succ_le i.2)) := by
      dsimp only [Qstep]; rw [blockStepPMF_eq, PMF.map_comp]; rfl
    rw [hmap]
    exact simBlockOptPMF_prefix_apply_some Y S i.1 (Nat.le_of_succ_le i.2) rPrev yPrev
  have hxPrev_Q : xPrev ∈ (Qstep.map Prod.fst).support := by
    rw [PMF.mem_support_iff, hQden]
    refine mul_ne_zero ?_ (hS_pos i.1 (Nat.le_of_succ_le i.2))
    have hfst : (blockStepPMF Y i).map Prod.fst =
        Y.map (takePrefix i.1 (Nat.le_of_succ_le i.2)) := by
      rw [blockStepPMF_eq, PMF.map_comp]; rfl
    rw [← hfst]
    exact (PMF.mem_support_iff _ _).mp hYpref_supp
  have hQnum : Qstep (xPrev, (some (r i), y i)) =
      blockStepPMF Y i (yPrev, y i) *
        (S.prefixPMF i.1 (Nat.le_of_succ_le i.2) yPrev (some rPrev) *
          blockRejPMF (G.evalBlockStep i) T rPrev (y i) (some (r i))) := by
    let e := depPrefixSuccEquiv
      (α := fun j => Option (BitString (G.randLen j)) × BitString (ℓ j)) i.2
    have hQe : ((OnlineSimulator.simBlockOptPMF Y S).map (depTake i.2)).map e = Qstep := by
      rw [PMF.map_comp]; rfl
    have hEqQ := map_equiv_apply ((OnlineSimulator.simBlockOptPMF Y S).map (depTake i.2)) e
      (xPrev, (some (r i), y i))
    rw [hQe] at hEqQ
    rw [hEqQ]
    have hsymm : e.symm (xPrev, (some (r i), y i)) =
        fun j : Fin (i.1 + 1) => (some (takePrefix (i.1 + 1) i.2 r j),
          takePrefix (i.1 + 1) i.2 y j) := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [e, takePrefix_apply]
      | cast j' => simp [e, xPrev, depTake_apply, takePrefix_apply]
    rw [hsymm, simBlockOptPMF_prefix_apply_some Y S (i.1 + 1) i.2
      (takePrefix (i.1 + 1) i.2 r) (takePrefix (i.1 + 1) i.2 y), hS_step i.1 i.2]
    let eY := depPrefixSuccEquiv (α := fun j => BitString (ℓ j)) i.2
    have hYeq : Y.map (takePrefix (i.1 + 1) i.2) (takePrefix (i.1 + 1) i.2 y) =
        blockStepPMF Y i (yPrev, y i) := by
      have h1 := map_equiv_apply (Y.map (takePrefix (i.1 + 1) i.2)) eY (yPrev, y i)
      have h2 : (Y.map (takePrefix (i.1 + 1) i.2)).map eY = blockStepPMF Y i := by
        rw [PMF.map_comp]; rfl
      rw [h2] at h1
      rw [h1]; congr 1; funext j
      induction j using Fin.lastCases with
      | last => simp [eY, takePrefix_apply]
      | cast j' => simp [eY, yPrev, takePrefix_apply]
    rw [hYeq]
  have hQcond : (conditionalSnd Qstep xPrev (some (r i), y i)).toReal =
      (conditionalSnd (blockStepPMF Y i) yPrev (y i)).toReal *
        (blockRejPMF (G.evalBlockStep i) T rPrev (y i) (some (r i))).toReal := by
    rw [conditionalSnd_apply _ _ hxPrev_Q, hQnum, hQden, conditionalSnd_apply _ _ hYpref_supp]
    have hfstY : (blockStepPMF Y i).map Prod.fst =
        Y.map (takePrefix i.1 (Nat.le_of_succ_le i.2)) := by
      rw [blockStepPMF_eq, PMF.map_comp]; rfl
    rw [hfstY]
    set a := blockStepPMF Y i (yPrev, y i)
    set b := Y.map (takePrefix i.1 (Nat.le_of_succ_le i.2)) yPrev
    set d := S.prefixPMF i.1 (Nat.le_of_succ_le i.2) yPrev (some rPrev)
    set e := blockRejPMF (G.evalBlockStep i) T rPrev (y i) (some (r i))
    have hd0 : d ≠ 0 := hS_pos i.1 (Nat.le_of_succ_le i.2)
    have hcalc : a * (d * e) / (b * d) = (a / b) * e := by
      rw [show a * (d * e) = d * (a * e) by ring, mul_comm b d,
        ENNReal.mul_div_mul_left _ _ hd0 (PMF.apply_ne_top _ _), ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul]
      ring
    rw [hcalc, ENNReal.toReal_mul]
  have hQcond_val : (conditionalSnd Qstep xPrev (some (r i), y i)).toReal =
      (conditionalSnd (blockStepPMF Y i) yPrev (y i)).toReal *
        (((Fintype.card (BitString (G.randLen i)) : ℝ)⁻¹ / (pDist (y i)).toReal) *
          blockRejSuccessProb G T i rPrev (y i)) := by
    rw [hQcond, blockRejPMF_apply_some_toReal]
    simp only [hGstep_eq, ↓reduceIte, pDist, blockRejSuccessProb]
  have hQcond_pos : 0 < (conditionalSnd Qstep xPrev (some (r i), y i)).toReal := by
    rw [hQcond_val]
    exact mul_pos hYi_cond_pos (mul_pos
      (div_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hp_pos) hsucc_pos)
  have hmP : (some (r i), y i) ∈ (conditionalSnd Pstep xPrev).support := by
    rw [PMF.mem_support_iff]
    intro h0
    have h := hPcond
    rw [h0, ENNReal.toReal_zero] at h
    exact (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) h.symm
  have hmQ : (some (r i), y i) ∈ (conditionalSnd Qstep xPrev).support := by
    rw [PMF.mem_support_iff]
    intro h0
    rw [h0, ENNReal.toReal_zero] at hQcond_pos
    exact lt_irrefl _ hQcond_pos
  have hQstep_supp : (xPrev, (some (r i), y i)) ∈ Qstep.support :=
    (mem_support_conditionalSnd_iff _ _ hxPrev_Q _).mp hmQ
  rw [hRHS1]
  change condSampleKLDiv Pstep Qstep xPrev (some (r i), y i) = _
  rw [condSampleKLDiv_of_mem_support hPstep_supp hQstep_supp,
    sampleKLDiv_of_mem_support hmP hmQ, ← EReal.coe_add]
  congr 1
  rw [hPcond, hQcond_val]
  have hc0 : (Fintype.card (BitString (G.randLen i)) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hratio :
      (Fintype.card (BitString (G.randLen i)) : ℝ)⁻¹ /
        ((conditionalSnd (blockStepPMF Y i) yPrev (y i)).toReal *
          (((Fintype.card (BitString (G.randLen i)) : ℝ)⁻¹ / (pDist (y i)).toReal) *
            blockRejSuccessProb G T i rPrev (y i))) =
      ((pDist (y i)).toReal / (conditionalSnd (blockStepPMF Y i) yPrev (y i)).toReal) *
        (1 / blockRejSuccessProb G T i rPrev (y i)) := by
    field_simp [hc0, hp_pos.ne', hYi_cond_pos.ne', hsucc_pos.ne']
  rw [hratio, Real.logb_mul (div_pos hp_pos hYi_cond_pos).ne' (one_div_pos.mpr hsucc_pos).ne']

/-- **Lemma 4.5** (`lem:bkl-reduction`, `sections/ie.tex:185-241`): for any online $m$-block
generator `G` supported on `Y` and any $T \ge 1$, the rejection-sampling simulator
$\mathsf{Sim}^{\widetilde{\mathsf{G}}, T}$ has circuit cost at most
$10 \cdot T \cdot \mathrm{cost}(\widetilde{\mathsf{G}})$ and decomposes the per-block conditional
sample KL into the inaccessible relative entropy term plus the rejection-sampling error term. -/
theorem lemma_bkl_reduction {m : ℕ} {ℓ : Fin m → ℕ}
    (Y : PMF (BlockTuple ℓ)) (G : OnlineBlockGen m ℓ)
    (hGsupp : G.outputPMF.support ⊆ Y.support) {T : ℕ} (hT : 1 ≤ T) :
    ∃ S : OnlineSimulator G,
      S.cost ≤ 10 * T * G.cost ∧
      (∀ i rPrev yi, S.stepKernel i rPrev yi = blockRejPMF (G.evalBlockStep i) T rPrev yi) ∧
      (∀ y, S.fullPMF y = G.rejSimPMF T y) ∧
      ∀ r : BlockTuple G.randLen,
        let y := G.eval r
        (∑ i : Fin m,
          condSampleKLDiv (blockStepPMF (OnlineSimulator.genBlockOptPMF G) i)
            (blockStepPMF (OnlineSimulator.simBlockOptPMF Y S) i)
            (depTake (Nat.le_of_succ_le i.2) (fun j => (some (r j), y j))) (some (r i), y i)) =
        (∑ i : Fin m,
          condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G Y i)
            (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
              takePrefix i.1 (Nat.le_of_succ_le i.2) y) (y i)) +
        (∑ i : Fin m,
          (Real.logb 2 (1 / blockRejSuccessProb G T i
            (takePrefix i.1 (Nat.le_of_succ_le i.2) r) (y i)) : EReal)) := by
  obtain ⟨S, hScost, hSkern, hSfull⟩ := G.toRejOnlineSimulator hT
  refine ⟨S, hScost, hSkern, hSfull, fun r => ?_⟩
  dsimp only
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    lemma_bkl_reduction_block Y G hGsupp hT S hSkern i r

/-- **Lemma 4.6** (`lem:stexpectation`, `sections/ie.tex:250-285`): for any online $m$-block
generator `G`, block index `i`, prefix randomness $r_{<i}$, and $T \ge 1$,
$$\mathbb{E}_{y_i \leftarrow \widetilde{\mathsf{G}}_i(r_{<i}, \widetilde{R}_i)}\!\left[
  \log_2 \frac{1}{\Pr[\widehat{Y}_i = y_i \mid Y_i = y_i, \widehat{R}_{<i} = r_{<i}]}\right]
  \le \log_2\!\left(1 + \frac{2^{\ell_i} - 1}{T}\right).$$ -/
theorem lemma_stexpectation {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (i : Fin m)
    (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) {T : ℕ} (hT : 1 ≤ T) :
    (∑ yi : BitString (ℓ i),
      (((PMF.uniformOfFintype (BitString (G.randLen i))).map (G.evalBlockStep i rPrev)) yi).toReal *
        Real.logb 2 (1 / blockRejSuccessProb G T i rPrev yi)) ≤
      Real.logb 2 (1 + ((2 : ℝ) ^ (ℓ i) - 1) / (T : ℝ)) := by
  have hcard : (Fintype.card (BitString (ℓ i)) : ℝ) = (2 : ℝ) ^ (ℓ i) := by
    change (Fintype.card (Fin (ℓ i) → Bool) : ℝ) = (2 : ℝ) ^ (ℓ i); simp
  rw [← hcard]
  exact expected_log_inv_one_sub_pow_le
    ((PMF.uniformOfFintype (BitString (G.randLen i))).map (G.evalBlockStep i rPrev)) hT

end Papers.arxiv_1902_11202
