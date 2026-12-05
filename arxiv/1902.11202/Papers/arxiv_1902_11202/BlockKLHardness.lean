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

public import Papers.arxiv_1902_11202.RejectionSampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform

/-!
# Section 4.1 (Part 3): Witness Hardness Implies Next-Block Inaccessible KL (Theorem 4.7)

This module formalizes Theorem 4.7 (`thm:bkl-hard`, `sections/ie.tex:291-386`) of *Unifying
computational entropies via Kullback--Leibler divergence* (`arXiv:1902.11202`), proving that
witness hardness in relative entropy (resp. $\delta$-min relative entropy) implies next-block
inaccessible relative entropy (resp. $(\delta + \delta')$-min relative entropy) via Algorithm 1's
$T$-trial rejection-sampling simulator.

## Main definitions

* `Papers.arxiv_1902_11202.splitLastBlockEquiv`: cast-free equivalence splitting an
  $(m + 1)$-block tuple into its first $m$ blocks and its final block.

## Main results

* `Papers.arxiv_1902_11202.witness_bkl_sample_decomp`: exact samplewise decomposition combining
  the first $m$ rejection-sampled blocks with the $(m + 1)$-st witness block.
* `Papers.arxiv_1902_11202.thm_bkl_hard_expected`: Theorem 4.7, Part 1 (expected relative
  entropy).
* `Papers.arxiv_1902_11202.thm_bkl_hard_min`: Theorem 4.7, Part 2 ($\delta$-min relative
  entropy).
* `Papers.arxiv_1902_11202.thm_bkl_hard_asymptotic_params`: explicit universal-constant bound
  realizing $t' = \Omega(t \Delta' / (m^2 2^\ell))$ and
  $t' = \Omega(t \delta' \Delta' / (m^2 2^\ell))$.
-/

public section

namespace Papers.arxiv_1902_11202

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Cast-free `(m + 1)`-block splitting and helper lemmas -/

/-- Cast-free equivalence splitting `BlockTuple ℓ` (for `ℓ : Fin (m + 1) → ℕ`) into
`(BlockTuple (initLen ℓ), BitString (ℓ (Fin.last m)))`. -/
@[expose] def splitLastBlockEquiv {m : ℕ} (ℓ : Fin (m + 1) → ℕ) :
    BlockTuple ℓ ≃ BlockTuple (initLen ℓ) × BitString (ℓ (Fin.last m)) where
  toFun y := (fun j => y j.castSucc, y (Fin.last m))
  invFun p := Fin.lastCases p.2 p.1
  left_inv y := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv p := by
    apply Prod.ext
    · funext j; simp
    · simp

/-- Flattening a prefix of `rInit = fun j => r j.castSucc` agrees with flattening the same prefix
of `r`. -/
private theorem flattenPrefixEquiv_init {m : ℕ} {len : Fin (m + 1) → ℕ}
    (r : BlockTuple len) :
    ∀ (k : ℕ) (hk : k ≤ m) (q : Fin (prefixSum len k (Nat.le_succ_of_le hk))),
      flattenPrefixEquiv (initLen len) k hk (takePrefix k hk fun j => r j.castSucc)
        (Fin.cast (prefixSum_castSucc len k hk) q) =
      flattenPrefixEquiv len k (Nat.le_succ_of_le hk)
        (takePrefix k (Nat.le_succ_of_le hk) r) q
  | 0, _, q => q.elim0
  | k + 1, hk, q => by
    rw [flattenPrefixEquiv_succ_apply, flattenPrefixEquiv_succ_apply]
    induction q using Fin.addCases with
    | left q₁ =>
      have hc : Fin.cast (prefixSum_castSucc len (k + 1) hk) (Fin.castAdd _ q₁) =
          Fin.castAdd _ (Fin.cast (prefixSum_castSucc len k (Nat.le_of_succ_le hk)) q₁) := by
        ext; rfl
      rw [hc, Fin.append_left, Fin.append_left]
      exact flattenPrefixEquiv_init r k (Nat.le_of_succ_le hk) q₁
    | right q₂ =>
      have hc : Fin.cast (prefixSum_castSucc len (k + 1) hk) (Fin.natAdd _ q₂) =
          Fin.natAdd _ q₂ :=
        Fin.ext (congrArg (· + q₂.1) (prefixSum_castSucc len k (Nat.le_of_succ_le hk)))
      rw [hc, Fin.append_right, Fin.append_right]
      rfl

/-- Evaluating the witness circuit of `G.toTwoBlockGen` on `(flattenBlockEquiv _ rInit, rm)` equals
`G.eval (splitLastBlockEquiv.symm (rInit, rm)) (Fin.last m)`. -/
private theorem toTwoBlockGen_evalWit_eq {m : ℕ} {ℓ : Fin (m + 1) → ℕ}
    (G : OnlineBlockGen (m + 1) ℓ) (r : BlockTuple G.randLen) :
    G.toTwoBlockGen.witCircuit.circuit.eval interpretation
        (Fin.append (flattenBlockEquiv G.init.randLen fun j => r j.castSucc) (r (Fin.last m))) =
      G.eval r (Fin.last m) := by
  let rInit : BlockTuple G.init.randLen := fun j => r j.castSucc
  refine (OnlineBlockGen.evalWit_toTwoBlockGen_eq G
    (Fin.append (flattenBlockEquiv G.init.randLen rInit) (r (Fin.last m)))).trans ?_
  rw [OnlineBlockGen.eval_apply, OnlineBlockGen.evalBlock_eq]
  congr 1; funext p
  change Fin.append (flattenBlockEquiv G.init.randLen rInit) (r (Fin.last m)) (Fin.cast _ p) =
    flattenPrefixEquiv G.randLen (m + 1) le_rfl (takePrefix (m + 1) le_rfl r) p
  rw [flattenPrefixEquiv_succ_apply]
  induction p using Fin.addCases with
  | left p₁ =>
    have hc : Fin.cast (show prefixSum G.randLen (m + 1) le_rfl =
          prefixSum G.init.randLen m le_rfl + G.randLen (Fin.last m) from
          congrArg (· + G.randLen (Fin.last m)) (prefixSum_castSucc G.randLen m le_rfl))
        (Fin.castAdd (G.randLen (Fin.last m)) p₁) =
        Fin.castAdd (G.randLen (Fin.last m))
          (Fin.cast (prefixSum_castSucc G.randLen m le_rfl) p₁) := by ext; rfl
    exact ((congrArg (Fin.append (flattenBlockEquiv G.init.randLen rInit) (r (Fin.last m)))
      hc).trans (Fin.append_left _ _ _)).trans
      ((flattenPrefixEquiv_init r m le_rfl p₁).trans (Fin.append_left _ _ p₁).symm)
  | right p₂ =>
    have hc : Fin.cast (show prefixSum G.randLen (m + 1) le_rfl =
          prefixSum G.init.randLen m le_rfl + G.randLen (Fin.last m) from
          congrArg (· + G.randLen (Fin.last m)) (prefixSum_castSucc G.randLen m le_rfl))
        (Fin.natAdd (prefixSum G.randLen m (Nat.le_succ m)) p₂) =
        Fin.natAdd (prefixSum G.init.randLen m le_rfl) p₂ :=
      Fin.ext (congrArg (· + p₂.1) (prefixSum_castSucc G.randLen m le_rfl))
    exact ((congrArg (Fin.append (flattenBlockEquiv G.init.randLen rInit) (r (Fin.last m)))
      hc).trans (Fin.append_right _ _ p₂)).trans (Fin.append_right _ _ p₂).symm

/-- If `G.outputPMF` is supported on `YFull` and `YFull` is supported on `rel`, then
`G.toTwoBlockGen` is supported on `rel`. -/
private theorem toTwoBlockGen_supportedOn {m : ℕ} {ℓ : Fin (m + 1) → ℕ}
    {rel : BitString (prefixSum (initLen ℓ) m le_rfl) → BitString (ℓ (Fin.last m)) → Prop}
    {YW : PMF (BlockTuple (initLen ℓ) × BitString (ℓ (Fin.last m)))}
    (hYW : ∀ p ∈ YW.support, rel (flattenBlockEquiv (initLen ℓ) p.1) p.2)
    (G : OnlineBlockGen (m + 1) ℓ)
    (hGsupp : G.outputPMF.support ⊆ (YW.map (splitLastBlockEquiv ℓ).symm).support) :
    G.toTwoBlockGen.SupportedOn rel := by
  classical
  intro rFlat w hw
  let rInit := (flattenBlockEquiv G.init.randLen).symm rFlat
  have hrFlat : flattenBlockEquiv G.init.randLen rInit = rFlat :=
    (flattenBlockEquiv G.init.randLen).apply_symm_apply rFlat
  rw [← hrFlat, OnlineBlockGen.evalInst_toTwoBlockGen]
  rw [TwoBlockGen.evalWitPMF_eq, RandCircuit.evalPMF_eq] at hw
  rw [← hrFlat] at hw
  obtain ⟨rm, _, hrm⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  let rFull : BlockTuple G.randLen := (splitLastBlockEquiv G.randLen).symm (rInit, rm)
  have hrFull_init : (fun j : Fin m => rFull j.castSucc) = rInit :=
    funext fun j => Fin.lastCases_castSucc (motive := fun i => BitString (G.randLen i)) j
  have hrFull_last : rFull (Fin.last m) = rm :=
    Fin.lastCases_last (motive := fun i => BitString (G.randLen i))
  have hmemFull : G.eval rFull ∈ (YW.map (splitLastBlockEquiv ℓ).symm).support :=
    hGsupp ((PMF.mem_support_map_iff _ _ _).mpr ⟨rFull, mem_support_uniformOfFintype rFull, rfl⟩)
  obtain ⟨⟨yA, wA⟩, hYW_mem, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmemFull
  have hyA : yA = G.init.eval rInit := by
    funext j
    have h1 := congrFun hEq j.castSucc
    simp only [splitLastBlockEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc] at h1
    rw [h1, ← G.init_eval rFull j, hrFull_init]
  have hwA : wA = w := by
    have h1 := congrFun hEq (Fin.last m)
    simp only [splitLastBlockEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_last] at h1
    rw [h1, ← hrm, ← hrFull_init, ← hrFull_last]
    exact (toTwoBlockGen_evalWit_eq G rFull).symm
  rw [← hyA, ← hwA]
  exact hYW (yA, wA) hYW_mem

/-- Pushforward of uniform `BlockTuple G.randLen` to `G.toTwoBlockGen.jointOptPMF`. -/
private theorem toTwoBlockGen_jointOptPMF_eq_map {m : ℕ} {ℓ : Fin (m + 1) → ℕ}
    (G : OnlineBlockGen (m + 1) ℓ) :
    (PMF.uniformOfFintype (BlockTuple G.randLen)).map (fun r =>
        (some (flattenBlockEquiv G.init.randLen fun j => r j.castSucc),
          flattenBlockEquiv (initLen ℓ) (fun j => G.eval r j.castSucc), G.eval r (Fin.last m))) =
      G.toTwoBlockGen.jointOptPMF := by
  classical
  let eR : BlockTuple G.randLen ≃
      BitString G.toTwoBlockGen.randLen × BitString (G.randLen (Fin.last m)) :=
    (splitLastBlockEquiv G.randLen).trans
      (Equiv.prodCongr (flattenBlockEquiv G.init.randLen) (Equiv.refl _))
  rw [← uniformOfFintype_map_equiv eR.symm, PMF.map_comp, ← uniformOfFintype_prod, PMF.map_bind,
    TwoBlockGen.jointOptPMF_eq, TwoBlockGen.jointPMF_eq, PMF.map_bind]
  refine bind_congr_on_support _ _ _ fun rFlat _ => ?_
  rw [PMF.map_comp, PMF.map_comp, TwoBlockGen.evalWitPMF_eq, RandCircuit.evalPMF_eq, PMF.map_comp]
  refine congrArg (PMF.map · (PMF.uniformOfFintype (BitString (G.randLen (Fin.last m))))) ?_
  funext rm
  let rInit := (flattenBlockEquiv G.init.randLen).symm rFlat
  have hrFlat : flattenBlockEquiv G.init.randLen rInit = rFlat :=
    (flattenBlockEquiv G.init.randLen).apply_symm_apply rFlat
  let rFull := eR.symm (rFlat, rm)
  have hinit_eq : (fun j : Fin m => rFull j.castSucc) = rInit :=
    funext fun j => Fin.lastCases_castSucc (motive := fun i => BitString (G.randLen i)) j
  have hlast_eq : rFull (Fin.last m) = rm :=
    Fin.lastCases_last (motive := fun i => BitString (G.randLen i))
  have h1 : flattenBlockEquiv G.init.randLen (fun j => rFull j.castSucc) = rFlat := by
    rw [hinit_eq, hrFlat]
  have h2 : flattenBlockEquiv (initLen ℓ) (fun j => G.eval rFull j.castSucc) =
      G.toTwoBlockGen.evalInst rFlat := by
    have hy : (fun j : Fin m => G.eval rFull j.castSucc) = G.init.eval rInit := by
      funext j; rw [← G.init_eval rFull j, hinit_eq]
    rw [hy, ← hrFlat, OnlineBlockGen.evalInst_toTwoBlockGen]
  have h3 : G.eval rFull (Fin.last m) =
      G.toTwoBlockGen.witCircuit.circuit.eval interpretation (Fin.append rFlat rm) := by
    rw [← toTwoBlockGen_evalWit_eq G rFull, h1, hlast_eq]
  exact Prod.ext (congrArg some h1) (Prod.ext h2 h3)

/-- Expected rejection-sampling error for block `i` over full uniform randomness `r` is bounded by
$\log_2(1 + (2^{\ell_i} - 1) / T)$. -/
private theorem expected_block_rej_err_le {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (i : Fin m) {T : ℕ} (hT : 1 ≤ T) :
    (∑ r : BlockTuple G.randLen,
      ((PMF.uniformOfFintype (BlockTuple G.randLen)) r).toReal *
        Real.logb 2 (1 / blockRejSuccessProb G T i
          (takePrefix i.1 (Nat.le_of_succ_le i.2) r) (G.eval r i))) ≤
      Real.logb 2 (1 + ((2 : ℝ) ^ (ℓ i) - 1) / (T : ℝ)) := by
  classical
  let Tail := (j : { j : Fin m // i.1 < j.1 }) → BitString (G.randLen j.1)
  let e : BlockTuple G.randLen ≃
      PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) ×
        (BitString (G.randLen i) × Tail) :=
    { toFun := fun r => (takePrefix i.1 (Nat.le_of_succ_le i.2) r, (r i, fun j => r j.1))
      invFun := fun p j =>
        if hlt : j.1 < i.1 then p.1 ⟨j.1, hlt⟩
        else if heq : j = i then heq ▸ p.2.1
        else p.2.2 ⟨j, lt_of_le_of_ne (not_lt.mp hlt) (fun h => heq (Fin.ext h).symm)⟩
      left_inv := fun r => by
        funext j
        by_cases hlt : j.1 < i.1
        · simp [hlt, takePrefix_apply]
        · by_cases heq : j = i
          · subst heq; simp
          · simp [hlt, heq]
      right_inv := fun ⟨rPrev, ri, tail⟩ => by
        apply Prod.ext
        · funext j; dsimp only; rw [takePrefix_apply]; dsimp only; simp only [j.2, ↓reduceDIte]
        · apply Prod.ext
          · simp
          · funext ⟨j, hj⟩
            have hne : j ≠ i := fun h => ne_of_gt hj (congrArg Fin.val h)
            simp [not_lt.mpr hj.le, hne] }
  have heval_e (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2))
      (ri : BitString (G.randLen i)) (tail : Tail) :
      takePrefix i.1 (Nat.le_of_succ_le i.2) (e.symm (rPrev, (ri, tail))) = rPrev ∧
        G.eval (e.symm (rPrev, (ri, tail))) i = G.evalBlockStep i rPrev ri := by
    have hpre : takePrefix i.1 (Nat.le_of_succ_le i.2) (e.symm (rPrev, (ri, tail))) = rPrev :=
      congrArg Prod.fst (e.apply_symm_apply (rPrev, (ri, tail)))
    have hri : e.symm (rPrev, (ri, tail)) i = ri :=
      congrArg (fun p => p.2.1) (e.apply_symm_apply (rPrev, (ri, tail)))
    exact ⟨hpre, by rw [G.eval_eq_evalBlockStep _ i, hpre, hri]⟩
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hcard_eq : (Fintype.card (BlockTuple G.randLen) : ℝ) =
      (Fintype.card (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) : ℝ) *
        ((Fintype.card (BitString (G.randLen i)) : ℝ) * (Fintype.card Tail : ℝ)) := by
    have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_prod] at this
    exact_mod_cast this
  have hinner (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) :
      (∑ p : BitString (G.randLen i) × Tail,
        ((PMF.uniformOfFintype (BlockTuple G.randLen)) (e.symm (rPrev, p))).toReal *
          Real.logb 2 (1 / blockRejSuccessProb G T i
            (takePrefix i.1 (Nat.le_of_succ_le i.2) (e.symm (rPrev, p)))
            (G.eval (e.symm (rPrev, p)) i))) ≤
      (Fintype.card (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) : ℝ)⁻¹ *
        Real.logb 2 (1 + ((2 : ℝ) ^ (ℓ i) - 1) / (T : ℝ)) := by
    rw [Fintype.sum_prod_type]
    have hstep1 :
        (∑ ri : BitString (G.randLen i), ∑ tail : Tail,
          ((PMF.uniformOfFintype (BlockTuple G.randLen)) (e.symm (rPrev, (ri, tail)))).toReal *
            Real.logb 2 (1 / blockRejSuccessProb G T i
              (takePrefix i.1 (Nat.le_of_succ_le i.2) (e.symm (rPrev, (ri, tail))))
              (G.eval (e.symm (rPrev, (ri, tail))) i))) =
        (Fintype.card (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) : ℝ)⁻¹ *
          ∑ yi : BitString (ℓ i),
            (((PMF.uniformOfFintype (BitString (G.randLen i))).map
              (G.evalBlockStep i rPrev)) yi).toReal *
              Real.logb 2 (1 / blockRejSuccessProb G T i rPrev yi) := by
      have hTail0 : (Fintype.card Tail : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h1 : ∀ ri : BitString (G.randLen i),
          (∑ tail : Tail,
            ((PMF.uniformOfFintype (BlockTuple G.randLen)) (e.symm (rPrev, (ri, tail)))).toReal *
              Real.logb 2 (1 / blockRejSuccessProb G T i
                (takePrefix i.1 (Nat.le_of_succ_le i.2) (e.symm (rPrev, (ri, tail))))
                (G.eval (e.symm (rPrev, (ri, tail))) i))) =
          (Fintype.card (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) : ℝ)⁻¹ *
            ((Fintype.card (BitString (G.randLen i)) : ℝ)⁻¹ *
              Real.logb 2 (1 / blockRejSuccessProb G T i rPrev (G.evalBlockStep i rPrev ri))) := by
        intro ri
        have hconst : ∀ tail : Tail,
            ((PMF.uniformOfFintype (BlockTuple G.randLen)) (e.symm (rPrev, (ri, tail)))).toReal *
              Real.logb 2 (1 / blockRejSuccessProb G T i
                (takePrefix i.1 (Nat.le_of_succ_le i.2) (e.symm (rPrev, (ri, tail))))
                (G.eval (e.symm (rPrev, (ri, tail))) i)) =
            (Fintype.card (BlockTuple G.randLen) : ℝ)⁻¹ *
              Real.logb 2 (1 / blockRejSuccessProb G T i rPrev (G.evalBlockStep i rPrev ri)) := by
          intro tail
          rw [(heval_e rPrev ri tail).1, (heval_e rPrev ri tail).2, PMF.uniformOfFintype_apply,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eq]
        field_simp [hTail0]
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      have hgrp : ∀ yi : BitString (ℓ i),
          (((PMF.uniformOfFintype (BitString (G.randLen i))).map
            (G.evalBlockStep i rPrev)) yi).toReal *
            Real.logb 2 (1 / blockRejSuccessProb G T i rPrev yi) =
          ∑ ri : BitString (G.randLen i),
            if yi = G.evalBlockStep i rPrev ri then
              (Fintype.card (BitString (G.randLen i)) : ℝ)⁻¹ *
                Real.logb 2 (1 / blockRejSuccessProb G T i rPrev yi)
            else 0 := by
        intro yi
        rw [map_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ri _ => ?_
        split_ifs
        · rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        · simp
      simp_rw [hgrp]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ri _ => ?_
      simp
    rw [hstep1]
    exact mul_le_mul_of_nonneg_left (lemma_stexpectation G i rPrev hT)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc ∑ rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2),
        ∑ p : BitString (G.randLen i) × Tail,
          ((PMF.uniformOfFintype (BlockTuple G.randLen)) (e.symm (rPrev, p))).toReal *
            Real.logb 2 (1 / blockRejSuccessProb G T i
              (takePrefix i.1 (Nat.le_of_succ_le i.2) (e.symm (rPrev, p)))
              (G.eval (e.symm (rPrev, p)) i))
      ≤ ∑ _rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2),
          (Fintype.card (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) : ℝ)⁻¹ *
            Real.logb 2 (1 + ((2 : ℝ) ^ (ℓ i) - 1) / (T : ℝ)) :=
        Finset.sum_le_sum fun rPrev _ => hinner rPrev
    _ = Real.logb 2 (1 + ((2 : ℝ) ^ (ℓ i) - 1) / (T : ℝ)) := by
        have hP0 : (Fintype.card (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hP0, one_mul]

/-- Marginalizing the final randomness block `r (Fin.last m)` from the block-`i` rejection error. -/
private theorem expected_init_rej_err_eq {m : ℕ} {ℓ : Fin (m + 1) → ℕ}
    (G : OnlineBlockGen (m + 1) ℓ) (T : ℕ) (i : Fin m) :
    (∑ r : BlockTuple G.randLen,
      ((PMF.uniformOfFintype (BlockTuple G.randLen)) r).toReal *
        Real.logb 2 (1 / blockRejSuccessProb G.init T i
          (takePrefix i.1 (Nat.le_of_succ_le i.2) (fun j => r j.castSucc))
          (G.eval r i.castSucc))) =
    ∑ rInit : BlockTuple G.init.randLen,
      ((PMF.uniformOfFintype (BlockTuple G.init.randLen)) rInit).toReal *
        Real.logb 2 (1 / blockRejSuccessProb G.init T i
          (takePrefix i.1 (Nat.le_of_succ_le i.2) rInit) (G.init.eval rInit i)) := by
  classical
  let eSplit := splitLastBlockEquiv G.randLen
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
  have hcard : (Fintype.card (BlockTuple G.randLen) : ℝ) =
      (Fintype.card (BlockTuple G.init.randLen) : ℝ) *
        (Fintype.card (BitString (G.randLen (Fin.last m))) : ℝ) := by
    have := Fintype.card_congr eSplit
    rw [Fintype.card_prod] at this
    exact_mod_cast this
  refine Finset.sum_congr rfl fun (rInit : BlockTuple G.init.randLen) _ => ?_
  have hterm (rm : BitString (G.randLen (Fin.last m))) :
      ((PMF.uniformOfFintype (BlockTuple G.randLen)) (eSplit.symm (rInit, rm))).toReal *
        Real.logb 2 (1 / blockRejSuccessProb G.init T i
          (takePrefix i.1 (Nat.le_of_succ_le i.2) (fun j => eSplit.symm (rInit, rm) j.castSucc))
          (G.eval (eSplit.symm (rInit, rm)) i.castSucc)) =
      (Fintype.card (BlockTuple G.randLen) : ℝ)⁻¹ *
        Real.logb 2 (1 / blockRejSuccessProb G.init T i
          (takePrefix i.1 (Nat.le_of_succ_le i.2) rInit) (G.init.eval rInit i)) := by
    have hr0 : (fun j : Fin m => eSplit.symm (rInit, rm) j.castSucc) = rInit :=
      funext fun j => Fin.lastCases_castSucc (motive := fun k => BitString (G.randLen k)) j
    have hy0 : G.eval (eSplit.symm (rInit, rm)) i.castSucc = G.init.eval rInit i := by
      rw [← G.init_eval (eSplit.symm (rInit, rm)) i, hr0]
    rw [hr0, hy0, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [Finset.sum_congr rfl fun rm _ => hterm rm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
  have hM0 : (Fintype.card (BitString (G.randLen (Fin.last m))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hM0]

/-! ### Exact witness-block + rejection-sampling samplewise decomposition -/

private theorem ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    cases ha' : f a <;> cases hs' : ∑ i ∈ s, f i <;> simp_all

private theorem ereal_sum_ne_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem ereal_sum_eq_top_of_mem {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hnb : ∀ i ∈ s, f i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hi₀, htop]
  exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun i hi => hnb i (Finset.mem_of_mem_erase hi))

private theorem ereal_coe_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private theorem expected_rej_err_sum_lt {m : ℕ} {ℓ : Fin (m + 1) → ℕ} {ℓMax : ℕ}
    (G : OnlineBlockGen (m + 1) ℓ) (hℓ : ∀ i : Fin m, ℓ i.castSucc ≤ ℓMax)
    {B : ℝ} (hB : 0 < B) :
    let T := max 1 (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ ℓMax / (B * Real.log 2)))
    (∑ i : Fin m, ∑ rInit : BlockTuple G.init.randLen,
      ((PMF.uniformOfFintype (BlockTuple G.init.randLen)) rInit).toReal *
        Real.logb 2 (1 / blockRejSuccessProb G.init T i
          (takePrefix i.1 (Nat.le_of_succ_le i.2) rInit) (G.init.eval rInit i))) < B := by
  intro T
  have hT : 1 ≤ T := le_max_left _ _
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simpa using hB
  · have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    calc _ ≤ ∑ i : Fin m, Real.logb 2 (1 + ((2 : ℝ) ^ (ℓ i.castSucc) - 1) / (T : ℝ)) :=
          Finset.sum_le_sum fun i _ => expected_block_rej_err_le G.init i hT
      _ < ∑ i : Fin m, (2 : ℝ) ^ (ℓ i.castSucc) / ((T : ℝ) * Real.log 2) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using
              logb_one_add_sub_one_div_lt (L := 2 ^ ℓ i.castSucc)
                (Nat.one_le_pow _ _ (by omega)) hT
      _ ≤ ∑ _i : Fin m, (2 : ℝ) ^ ℓMax / ((T : ℝ) * Real.log 2) :=
          Finset.sum_le_sum fun i _ =>
            div_le_div_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hℓ i))
              (mul_pos hT_pos (Real.log_pos one_lt_two)).le
      _ = (m : ℝ) * (2 : ℝ) ^ ℓMax / ((T : ℝ) * Real.log 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
      _ ≤ B := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hceil : (m : ℝ) * (2 : ℝ) ^ ℓMax / (B * Real.log 2) ≤ (T : ℝ) :=
            (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
          rw [div_le_iff₀ (mul_pos hT_pos hlog2)]
          rw [div_le_iff₀ (mul_pos hB hlog2)] at hceil
          linarith

/-- Exact witness-block + rejection-sampling samplewise decomposition (`sections/ie.tex:329-368`):
for any online $(m + 1)$-block generator `G` supported on `YFull`, any $T \ge 1$, and its
rejection-sampling simulator `S` on `G.init`, the joint witness sample KL equals the $(m + 1)$-block
inaccessible sample KL plus the $m$-block rejection-sampling error. -/
theorem witness_bkl_sample_decomp {m : ℕ} {ℓ : Fin (m + 1) → ℕ}
    (YW : PMF (BlockTuple (initLen ℓ) × BitString (ℓ (Fin.last m))))
    (G : OnlineBlockGen (m + 1) ℓ)
    (hGsupp : G.outputPMF.support ⊆ (YW.map (splitLastBlockEquiv ℓ).symm).support)
    {T : ℕ} (hT : 1 ≤ T)
    (S : OnlineSimulator G.init)
    (hSkern : ∀ i rPrev yi,
      S.stepKernel i rPrev yi = blockRejPMF (G.init.evalBlockStep i) T rPrev yi)
    (r : BlockTuple G.randLen) :
    let YFull : PMF (BlockTuple ℓ) := YW.map (splitLastBlockEquiv ℓ).symm
    let YW_flat : PMF (BitString (prefixSum (initLen ℓ) m le_rfl) × BitString (ℓ (Fin.last m))) :=
      YW.map fun p => (flattenBlockEquiv (initLen ℓ) p.1, p.2)
    let rInit : BlockTuple G.init.randLen := fun j => r j.castSucc
    let y := G.eval r
    let yInit : BlockTuple (initLen ℓ) := fun j => y j.castSucc
    sampleKLDiv G.toTwoBlockGen.jointOptPMF (simJointPMF YW_flat S.flatCircuit.evalOptPMF)
        (some (flattenBlockEquiv G.init.randLen rInit),
          flattenBlockEquiv (initLen ℓ) yInit, y (Fin.last m)) =
      (∑ i : Fin (m + 1),
        condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)
          (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
            takePrefix i.1 (Nat.le_of_succ_le i.2) y) (y i)) +
      (∑ i : Fin m,
        (Real.logb 2 (1 / blockRejSuccessProb G.init T i
          (takePrefix i.1 (Nat.le_of_succ_le i.2) rInit) (yInit i)) : EReal)) := by
  classical
  intro YFull YW_flat rInit y yInit
  have hInit_eval : G.init.eval rInit = yInit := funext fun j => G.init_eval r j
  have hGinit_supp : G.init.outputPMF.support ⊆ (YW.map Prod.fst).support := by
    intro y0 hy0
    obtain ⟨r0, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy0
    let rFull : BlockTuple G.randLen :=
      (splitLastBlockEquiv G.randLen).symm (r0, fun _ => false)
    have hmemFull : G.eval rFull ∈ YFull.support :=
      hGsupp ((PMF.mem_support_map_iff _ _ _).mpr ⟨rFull, mem_support_uniformOfFintype rFull, rfl⟩)
    obtain ⟨⟨yA, wA⟩, hYW, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmemFull
    have hyA : yA = G.init.eval r0 := by
      funext j
      have h1 := congrFun hEq j.castSucc
      simp only [splitLastBlockEquiv, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc] at h1
      have hr0 : (fun k : Fin m => rFull k.castSucc) = r0 :=
        funext fun k => Fin.lastCases_castSucc (motive := fun i => BitString (G.randLen i)) k
      rw [h1, ← G.init_eval rFull j, hr0]
    exact (PMF.mem_support_map_iff Prod.fst YW _).mpr ⟨(yA, wA), hYW, hyA⟩
  let T3 := (Option (BitString G.toTwoBlockGen.randLen) ×
    BitString (prefixSum (initLen ℓ) m le_rfl)) × BitString (ℓ (Fin.last m))
  let P3 : PMF T3 := G.toTwoBlockGen.jointOptPMF.map fun t => ((t.1, t.2.1), t.2.2)
  let Q3 : PMF T3 := (simJointPMF YW_flat S.flatCircuit.evalOptPMF).map fun t =>
    ((t.1, t.2.1), t.2.2)
  let e3 : (Option (BitString G.toTwoBlockGen.randLen) ×
      BitString (prefixSum (initLen ℓ) m le_rfl) × BitString (ℓ (Fin.last m))) ≃ T3 :=
    { toFun := fun t => ((t.1, t.2.1), t.2.2)
      invFun := fun t => (t.1.1, t.1.2, t.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let zInst : Option (BitString G.toTwoBlockGen.randLen) ×
      BitString (prefixSum (initLen ℓ) m le_rfl) :=
    (some (flattenBlockEquiv G.init.randLen rInit), flattenBlockEquiv (initLen ℓ) yInit)
  let wVal := y (Fin.last m)
  have hWitLaw : G.toTwoBlockGen.evalWitPMF (flattenBlockEquiv G.init.randLen rInit) =
      (PMF.uniformOfFintype (BitString (G.randLen (Fin.last m)))).map
        (G.evalBlockStep (Fin.last m) (takePrefix m (Nat.le_succ m) r)) := by
    let rFlat : BitString G.toTwoBlockGen.randLen := flattenBlockEquiv G.init.randLen rInit
    change G.toTwoBlockGen.evalWitPMF rFlat = _
    rw [TwoBlockGen.evalWitPMF_eq, RandCircuit.evalPMF_eq]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (BitString (G.randLen (Fin.last m))))) ?_
    funext rm
    let rm' : BitString (G.randLen (Fin.last m)) := rm
    let r' : BlockTuple G.randLen := (splitLastBlockEquiv G.randLen).symm (rInit, rm')
    have hr'_init : (fun j : Fin m => r' j.castSucc) = rInit :=
      funext fun j => Fin.lastCases_castSucc (motive := fun i => BitString (G.randLen i)) j
    have hr'_last : r' (Fin.last m) = rm' :=
      Fin.lastCases_last (motive := fun i => BitString (G.randLen i))
    have hstep1 : G.toTwoBlockGen.witCircuit.circuit.eval interpretation (Fin.append rFlat rm) =
        G.toTwoBlockGen.witCircuit.circuit.eval interpretation
          (Fin.append (flattenBlockEquiv G.init.randLen fun j => r' j.castSucc)
            (r' (Fin.last m))) :=
      congrArg (G.toTwoBlockGen.witCircuit.circuit.eval interpretation)
        (congrArg₂ Fin.append (congrArg (flattenBlockEquiv G.init.randLen) hr'_init.symm)
          hr'_last.symm)
    exact hstep1.trans ((toTwoBlockGen_evalWit_eq G r').trans
      ((G.eval_eq_evalBlockStep r' (Fin.last m)).trans
        (congrArg₂ (G.evalBlockStep (Fin.last m))
          (funext fun j => congrFun hr'_init j) hr'_last)))
  have hmemP3 : (zInst, wVal) ∈ P3.support := by
    have hrm_eq : G.evalBlockStep (Fin.last m) (takePrefix m (Nat.le_succ m) r) (r (Fin.last m)) =
        wVal := (G.eval_eq_evalBlockStep r (Fin.last m)).symm
    have hmemWit : wVal ∈ (G.toTwoBlockGen.evalWitPMF
        (flattenBlockEquiv G.init.randLen rInit)).support := by
      rw [hWitLaw]
      exact (PMF.mem_support_map_iff _ _ _).mpr
        ⟨r (Fin.last m), mem_support_uniformOfFintype _, hrm_eq⟩
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨(zInst.1, zInst.2, wVal), ?_, rfl⟩
    refine (PMF.mem_support_map_iff _ _ _).mpr
      ⟨(flattenBlockEquiv G.init.randLen rInit, zInst.2, wVal), ?_, rfl⟩
    rw [TwoBlockGen.jointPMF_eq]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨flattenBlockEquiv G.init.randLen rInit,
      mem_support_uniformOfFintype _, (PMF.mem_support_map_iff _ _ _).mpr ⟨wVal, hmemWit, ?_⟩⟩
    rw [OnlineBlockGen.evalInst_toTwoBlockGen, hInit_eval]
  have hfstP3 : P3.map Prod.fst = G.toTwoBlockGen.randInstOptPMF := by
    dsimp only [P3]
    rw [TwoBlockGen.jointOptPMF_eq, TwoBlockGen.randInstOptPMF_eq, TwoBlockGen.jointPMF_eq,
      TwoBlockGen.randInstPMF_eq, PMF.map_comp, PMF.map_comp, PMF.map_bind, PMF.map_comp]
    simp_rw [PMF.map_comp]
    have hstep' (rFlat : BitString G.toTwoBlockGen.randLen) :
        PMF.map (fun _ => (some rFlat, G.toTwoBlockGen.evalInst rFlat))
          (G.toTwoBlockGen.evalWitPMF rFlat) =
        PMF.pure (some rFlat, G.toTwoBlockGen.evalInst rFlat) := PMF.map_const _ _
    simpa [Function.comp_def, hstep'] using
      (PMF.bind_pure_comp (fun rFlat => (some rFlat, G.toTwoBlockGen.evalInst rFlat))
        (PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen)))
  have hfstQ3 : Q3.map Prod.fst =
      simInstPMF ((YW.map Prod.fst).map (flattenBlockEquiv (initLen ℓ)))
        S.flatCircuit.evalOptPMF := by
    dsimp only [Q3, YW_flat]
    rw [simJointPMF_eq, simInstPMF_eq, PMF.map_bind, PMF.map_bind, PMF.bind_map, PMF.bind_map,
      PMF.bind_map]
    refine bind_congr_on_support _ _ _ fun _ _ => ?_
    simp only [PMF.map_comp, Function.comp_def]; rfl
  have hchain3 := sampleKLDiv_chain_rule P3 Q3 hmemP3
  rw [hfstP3, hfstQ3] at hchain3
  have hLHS_eq : sampleKLDiv G.toTwoBlockGen.jointOptPMF
      (simJointPMF YW_flat S.flatCircuit.evalOptPMF)
      (some (flattenBlockEquiv G.init.randLen rInit),
        flattenBlockEquiv (initLen ℓ) yInit, wVal) =
      condSampleKLDiv P3 Q3 zInst wVal +
        sampleKLDiv G.toTwoBlockGen.randInstOptPMF
          (simInstPMF ((YW.map Prod.fst).map (flattenBlockEquiv (initLen ℓ)))
            S.flatCircuit.evalOptPMF) zInst := by
    rw [← sampleKLDiv_map_equiv e3]; exact hchain3
  rw [hLHS_eq, Fin.sum_univ_castSucc]
  -- Part A: First `m` blocks.
  have hFirstM :
      sampleKLDiv G.toTwoBlockGen.randInstOptPMF
          (simInstPMF ((YW.map Prod.fst).map (flattenBlockEquiv (initLen ℓ)))
            S.flatCircuit.evalOptPMF) zInst =
        (∑ i : Fin m,
          condSampleKLDiv (G.inaccStepPMF i.castSucc) (dummyInaccStepPMF G YFull i.castSucc)
            (takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) r,
              takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) y) (y i.castSucc)) +
        (∑ i : Fin m,
          (Real.logb 2 (1 / blockRejSuccessProb G.init T i
            (takePrefix i.1 (Nat.le_of_succ_le i.2) rInit) (yInit i)) : EReal)) := by
    have hflat := sampleKLDiv_onlineSim_eq_flat (YW.map Prod.fst) G.init S rInit
    have hmemGen : (fun j => (some (rInit j), G.init.eval rInit j)) ∈
        (OnlineSimulator.genBlockOptPMF G.init).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨rInit, mem_support_uniformOfFintype rInit, rfl⟩
    have hmb := sampleKLDiv_multiblock_chain_rule
      (OnlineSimulator.genBlockOptPMF G.init)
      (OnlineSimulator.simBlockOptPMF (YW.map Prod.fst) S) hmemGen
    have hred : (∑ i : Fin m,
        condSampleKLDiv (blockStepPMF (OnlineSimulator.genBlockOptPMF G.init) i)
          (blockStepPMF (OnlineSimulator.simBlockOptPMF (YW.map Prod.fst) S) i)
          (depTake (Nat.le_of_succ_le i.2) (fun j => (some (rInit j), G.init.eval rInit j)))
          (some (rInit i), G.init.eval rInit i)) =
        (∑ i : Fin m,
          condSampleKLDiv (G.init.inaccStepPMF i) (dummyInaccStepPMF G.init (YW.map Prod.fst) i)
            (takePrefix i.1 (Nat.le_of_succ_le i.2) rInit,
              takePrefix i.1 (Nat.le_of_succ_le i.2) yInit) (yInit i)) +
        (∑ i : Fin m,
          (Real.logb 2 (1 / blockRejSuccessProb G.init T i
            (takePrefix i.1 (Nat.le_of_succ_le i.2) rInit) (yInit i)) : EReal)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa [hInit_eval] using
        lemma_bkl_reduction_block (YW.map Prod.fst) G.init hGinit_supp hT S hSkern i rInit
    have hmatch (i : Fin m) :
        condSampleKLDiv (G.init.inaccStepPMF i) (dummyInaccStepPMF G.init (YW.map Prod.fst) i)
          (takePrefix i.1 (Nat.le_of_succ_le i.2) rInit,
            takePrefix i.1 (Nat.le_of_succ_le i.2) yInit) (yInit i) =
        condSampleKLDiv (G.inaccStepPMF i.castSucc) (dummyInaccStepPMF G YFull i.castSucc)
          (takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) r,
            takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) y) (y i.castSucc) := by
      have hy_full : y ∈ YFull.support :=
        hGsupp ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩)
      have hyInit_supp : yInit ∈ (YW.map Prod.fst).support := by
        rw [← hInit_eval]
        exact hGinit_supp ((PMF.mem_support_map_iff _ _ _).mpr
          ⟨rInit, mem_support_uniformOfFintype _, rfl⟩)
      have hprefY1 : takePrefix i.1 (Nat.le_of_succ_le i.2) yInit ∈
          ((blockStepPMF (YW.map Prod.fst) i).map Prod.fst).support :=
        (PMF.mem_support_map_iff _ _ _).mpr
          ⟨(takePrefix i.1 (Nat.le_of_succ_le i.2) yInit, yInit i),
            (PMF.mem_support_map_iff _ _ _).mpr ⟨yInit, hyInit_supp, rfl⟩, rfl⟩
      have hprefY2 : takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) y ∈
          ((blockStepPMF YFull i.castSucc).map Prod.fst).support :=
        (PMF.mem_support_map_iff _ _ _).mpr
          ⟨(takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) y, y i.castSucc),
            (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy_full, rfl⟩, rfl⟩
      have hpG_eq : (PMF.uniformOfFintype (BitString (G.init.randLen i))).map
            (G.init.evalBlockStep i (takePrefix i.1 (Nat.le_of_succ_le i.2) rInit)) =
          (PMF.uniformOfFintype (BitString (G.randLen i.castSucc))).map
            (G.evalBlockStep i.castSucc
              (takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) r)) := by
        congr 1; funext ri
        let r' : BlockTuple G.randLen := Function.update r i.castSucc ri
        have h1 : G.init.evalBlockStep i (takePrefix i.1 (Nat.le_of_succ_le i.2) rInit) ri =
            G.init.eval (fun j => r' j.castSucc) i := by
          let rInit' : BlockTuple G.init.randLen := fun j => r' j.castSucc
          change _ = G.init.eval rInit' i
          rw [G.init.eval_eq_evalBlockStep rInit' i]
          have hri_eq : rInit' i = ri := Function.update_self i.castSucc ri r
          have hpre_eq : takePrefix i.1 (Nat.le_of_succ_le i.2) rInit' =
              takePrefix i.1 (Nat.le_of_succ_le i.2) rInit := by
            funext j'
            have hne : (⟨j'.1, lt_of_lt_of_le j'.2 (Nat.le_of_succ_le i.2)⟩ : Fin m).castSucc ≠
                i.castSucc := fun h => ne_of_lt j'.2 (congrArg Fin.val h)
            exact Function.update_of_ne hne ri r
          rw [hpre_eq, hri_eq]
        have h2 : G.evalBlockStep i.castSucc
              (takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) r) ri =
            G.eval r' i.castSucc := by
          let ri' : BitString (G.randLen i.castSucc) := ri
          change G.evalBlockStep i.castSucc
              (takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) r) ri' =
            G.eval (Function.update r i.castSucc ri') i.castSucc
          rw [G.eval_eq_evalBlockStep (Function.update r i.castSucc ri') i.castSucc]
          have hri_eq : Function.update r i.castSucc ri' i.castSucc = ri' :=
            Function.update_self i.castSucc ri' r
          have hpre_eq : takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2)
              (Function.update r i.castSucc ri') =
              takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) r := by
            funext j'
            have hne : (⟨j'.1, lt_of_lt_of_le j'.2 (Nat.le_of_succ_le i.castSucc.2)⟩ :
                Fin (m + 1)) ≠ i.castSucc := fun h => ne_of_lt j'.2 (congrArg Fin.val h)
            exact Function.update_of_ne hne ri' r
          rw [hpre_eq, hri_eq]
        rw [h1, h2, G.init_eval r' i]
      have hbEq : blockStepPMF (YW.map Prod.fst) i = blockStepPMF YFull i.castSucc := by
        dsimp only [YFull]
        rw [blockStepPMF_eq, blockStepPMF_eq, PMF.map_comp, PMF.map_comp]
        congr 1; funext ⟨y0, w0⟩
        simp only [Function.comp_apply, splitLastBlockEquiv, Equiv.coe_fn_symm_mk]
        exact Prod.ext (funext fun j => (Fin.lastCases_castSucc
          (motive := fun k => BitString (ℓ k))
          ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le i.2)⟩).symm)
          (Fin.lastCases_castSucc (motive := fun k => BitString (ℓ k)) i).symm
      have hG1m : ((takePrefix i.1 (Nat.le_of_succ_le i.2) rInit,
          takePrefix i.1 (Nat.le_of_succ_le i.2) yInit), yInit i) ∈
          (G.init.inaccStepPMF i).support :=
        hInit_eval ▸ (PMF.mem_support_map_iff _ _ _).mpr
          ⟨(rInit, G.init.eval rInit),
            (PMF.mem_support_map_iff _ _ _).mpr ⟨rInit, mem_support_uniformOfFintype _, rfl⟩, rfl⟩
      have hD1m : ((takePrefix i.1 (Nat.le_of_succ_le i.2) rInit,
          takePrefix i.1 (Nat.le_of_succ_le i.2) yInit), yInit i) ∈
          (dummyInaccStepPMF G.init (YW.map Prod.fst) i).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨(rInit, yInit),
          (PMF.mem_support_bind_iff _ _ _).mpr ⟨rInit, mem_support_uniformOfFintype _,
            (PMF.mem_support_map_iff _ _ _).mpr ⟨yInit, hyInit_supp, rfl⟩⟩, rfl⟩
      have hG2m : ((takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) r,
          takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) y), y i.castSucc) ∈
          (G.inaccStepPMF i.castSucc).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, y),
          (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype _, rfl⟩, rfl⟩
      have hD2m : ((takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) r,
          takePrefix i.castSucc.1 (Nat.le_of_succ_le i.castSucc.2) y), y i.castSucc) ∈
          (dummyInaccStepPMF G YFull i.castSucc).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, y),
          (PMF.mem_support_bind_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype _,
            (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy_full, rfl⟩⟩, rfl⟩
      rw [condSampleKLDiv_of_mem_support hG1m hD1m, condSampleKLDiv_of_mem_support hG2m hD2m,
        ← hInit_eval, conditionalSnd_inaccStepPMF_eq G.init i rInit, hInit_eval,
        conditionalSnd_inaccStepPMF_eq G i.castSucc r,
        conditionalSnd_dummyInaccStepPMF_eq G.init (YW.map Prod.fst) i _ _ hprefY1,
        conditionalSnd_dummyInaccStepPMF_eq G YFull i.castSucc _ _ hprefY2, hpG_eq, hbEq]
      rfl
    have hL : sampleKLDiv G.toTwoBlockGen.randInstOptPMF
        (simInstPMF ((YW.map Prod.fst).map (flattenBlockEquiv (initLen ℓ)))
          S.flatCircuit.evalOptPMF) zInst =
        sampleKLDiv (OnlineSimulator.genBlockOptPMF G.init)
          (OnlineSimulator.simBlockOptPMF (YW.map Prod.fst) S)
          (fun j => (some (rInit j), G.init.eval rInit j)) := by
      have hR_eq : G.toTwoBlockGen.randInstOptPMF =
          (PMF.uniformOfFintype (BitString (prefixSum G.init.randLen m le_rfl))).map
            fun rFlat => (some rFlat,
              (G.init.flatPrefixCircuit m le_rfl).eval interpretation rFlat) := by
        rw [TwoBlockGen.randInstOptPMF_eq, TwoBlockGen.randInstPMF_eq, PMF.map_comp]; rfl
      rw [hR_eq]
      exact hInit_eval ▸ hflat.symm
    rw [hL, hmb, hred]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hmatch i
  -- Part B: Witness block `Fin.last m`.
  have hLast : condSampleKLDiv P3 Q3 zInst wVal =
      condSampleKLDiv (G.inaccStepPMF (Fin.last m)) (dummyInaccStepPMF G YFull (Fin.last m))
        (takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) r,
          takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y) wVal := by
    have hy_full : y ∈ YFull.support :=
      hGsupp ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩)
    have hyInit_w_mem : (yInit, wVal) ∈ YW.support := by
      obtain ⟨p, hp, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy_full
      have : p = (yInit, wVal) := by
        apply Prod.ext
        · funext j
          have h1 := congrFun hEq j.castSucc
          simpa [splitLastBlockEquiv, yInit] using h1
        · have h1 := congrFun hEq (Fin.last m)
          simpa [splitLastBlockEquiv, wVal] using h1
      exact this ▸ hp
    have hyFlat_w_mem : (flattenBlockEquiv (initLen ℓ) yInit, wVal) ∈ YW_flat.support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(yInit, wVal), hyInit_w_mem, rfl⟩
    have hyFlat_supp : flattenBlockEquiv (initLen ℓ) yInit ∈ (YW_flat.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hyFlat_w_mem, rfl⟩
    have hS_pos_full : S.flatCircuit.evalOptPMF (flattenBlockEquiv (initLen ℓ) yInit)
        (some (flattenBlockEquiv G.init.randLen rInit)) ≠ 0 := by
      -- Follows from `S.realizes` and positivity of every block rejection trial on `G.init`.
      have hflat_kl := sampleKLDiv_onlineSim_eq_flat (YW.map Prod.fst) G.init S rInit
      have hmemGen : (fun j => (some (rInit j), G.init.eval rInit j)) ∈
          (OnlineSimulator.genBlockOptPMF G.init).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨rInit, mem_support_uniformOfFintype rInit, rfl⟩
      have hne_top_L : sampleKLDiv (OnlineSimulator.genBlockOptPMF G.init)
          (OnlineSimulator.simBlockOptPMF (YW.map Prod.fst) S)
          (fun j => (some (rInit j), G.init.eval rInit j)) ≠ ⊤ := by
        rw [sampleKLDiv_multiblock_chain_rule _ _ hmemGen]
        refine ereal_sum_ne_top _ fun i _ => ?_
        rw [lemma_bkl_reduction_block (YW.map Prod.fst) G.init hGinit_supp hT S hSkern i rInit]
        refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
        have hgi0 : G.init.inaccStepPMF i ((takePrefix i.1 _ rInit,
            takePrefix i.1 _ (G.init.eval rInit)), G.init.eval rInit i) ≠ 0 :=
          (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr
            ⟨(rInit, G.init.eval rInit),
              (PMF.mem_support_map_iff _ _ _).mpr ⟨rInit, mem_support_uniformOfFintype _, rfl⟩,
              rfl⟩)
        have hdi0 : dummyInaccStepPMF G.init (YW.map Prod.fst) i ((takePrefix i.1 _ rInit,
            takePrefix i.1 _ (G.init.eval rInit)), G.init.eval rInit i) ≠ 0 :=
          (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr
            ⟨(rInit, G.init.eval rInit),
              (PMF.mem_support_bind_iff _ _ _).mpr ⟨rInit, mem_support_uniformOfFintype _,
                (PMF.mem_support_map_iff _ _ _).mpr ⟨G.init.eval rInit,
                  hGinit_supp ((PMF.mem_support_map_iff _ _ _).mpr
                    ⟨rInit, mem_support_uniformOfFintype _, rfl⟩), rfl⟩⟩, rfl⟩)
        have hpG := (PMF.mem_support_map_iff Prod.fst _ _).mpr
          ⟨_, (PMF.mem_support_iff _ _).mpr hgi0, rfl⟩
        have hpD := (PMF.mem_support_map_iff Prod.fst _ _).mpr
          ⟨_, (PMF.mem_support_iff _ _).mpr hdi0, rfl⟩
        rw [condSampleKLDiv_of_mem_support ((PMF.mem_support_iff _ _).mpr hgi0)
            ((PMF.mem_support_iff _ _).mpr hdi0),
          sampleKLDiv_of_mem_support
            ((mem_support_conditionalSnd_iff _ _ hpG _).mpr ((PMF.mem_support_iff _ _).mpr hgi0))
            ((mem_support_conditionalSnd_iff _ _ hpD _).mpr ((PMF.mem_support_iff _ _).mpr hdi0))]
        exact EReal.coe_ne_top _
      intro h0
      let zInit : Option (BitString (prefixSum G.init.randLen m le_rfl)) ×
          BitString (prefixSum (initLen ℓ) m le_rfl) :=
        (some (flattenBlockEquiv G.init.randLen rInit), flattenBlockEquiv (initLen ℓ) yInit)
      have hQ0 : simInstPMF ((YW.map Prod.fst).map (flattenBlockEquiv (initLen ℓ)))
          S.flatCircuit.evalOptPMF zInit = 0 := by
        rw [simInstPMF_eq, PMF.bind_apply, tsum_fintype,
          Finset.sum_eq_single (flattenBlockEquiv (initLen ℓ) yInit)]
        · rw [Cslib.Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), h0,
            mul_zero]
        · intro yF _ hyF
          have hm0 : ((S.flatCircuit.evalOptPMF yF).map fun o => (o, yF)) zInit = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_eq_zero fun _ _ => by simp [zInit, Ne.symm hyF]
          rw [hm0, mul_zero]
        · simp
      have hP_mem : zInit ∈
          ((PMF.uniformOfFintype (BitString (prefixSum G.init.randLen m le_rfl))).map
            fun rFlat => (some rFlat,
              (G.init.flatPrefixCircuit m le_rfl).eval interpretation rFlat)).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨flattenBlockEquiv G.init.randLen rInit,
          mem_support_uniformOfFintype _,
          Prod.ext rfl (by rw [OnlineBlockGen.eval_flatPrefixCircuit, hInit_eval]; rfl)⟩
      rw [hflat_kl, hInit_eval] at hne_top_L
      exact hne_top_L
        (sampleKLDiv_of_mem_support_of_not_mem hP_mem ((PMF.apply_eq_zero_iff _ _).mp hQ0))
    have hmemQ3 : (zInst, wVal) ∈ Q3.support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(zInst.1, zInst.2, wVal),
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨(flattenBlockEquiv (initLen ℓ) yInit, wVal),
          hyFlat_w_mem, (PMF.mem_support_map_iff _ _ _).mpr
            ⟨some (flattenBlockEquiv G.init.randLen rInit),
              (PMF.mem_support_iff _ _).mpr hS_pos_full, rfl⟩⟩, rfl⟩
    have hzP3 : zInst ∈ (P3.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hmemP3, rfl⟩
    have hzQ3 : zInst ∈ (Q3.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hmemQ3, rfl⟩
    let rFlat : BitString G.toTwoBlockGen.randLen := flattenBlockEquiv G.init.randLen rInit
    have hcondP3 : conditionalSnd P3 zInst =
        (PMF.uniformOfFintype (BitString (G.randLen (Fin.last m)))).map
          (G.evalBlockStep (Fin.last m) (takePrefix m (Nat.le_succ m) r)) := by
      rw [← hWitLaw]
      ext w
      rw [conditionalSnd_apply _ _ hzP3, hfstP3]
      have hnum : P3 (zInst, w) =
          PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen) rFlat *
            G.toTwoBlockGen.evalWitPMF rFlat w := by
        dsimp only [P3]
        rw [TwoBlockGen.jointOptPMF_eq, TwoBlockGen.jointPMF_eq, PMF.map_comp, PMF.map_bind,
          PMF.bind_apply, tsum_fintype, Finset.sum_eq_single rFlat]
        · rw [PMF.map_comp]
          have hinj : Function.Injective (fun w' : BitString (ℓ (Fin.last m)) =>
              ((some rFlat, G.toTwoBlockGen.evalInst rFlat), w')) :=
            fun _ _ h => (Prod.mk.inj h).2
          have hEq : (zInst, w) = ((some rFlat, G.toTwoBlockGen.evalInst rFlat), w) :=
            Prod.ext (Prod.ext rfl (by
              change flattenBlockEquiv (initLen ℓ) yInit = G.toTwoBlockGen.evalInst rFlat
              rw [OnlineBlockGen.evalInst_toTwoBlockGen, hInit_eval])) rfl
          rw [hEq]
          exact congrArg _ (Cslib.Probability.PMF.map_apply_of_injective _ hinj w)
        · intro rF _ hrF
          refine mul_eq_zero.mpr (Or.inr ?_)
          rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun w' _ => ?_
          have hne : (zInst, w) ≠ ((some rF, G.toTwoBlockGen.evalInst rF), w') := fun h =>
            hrF (Option.some.inj (Prod.mk.inj (Prod.mk.inj h).1).1).symm
          simp [hne]
        · simp
      have hden : G.toTwoBlockGen.randInstOptPMF zInst =
          PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen) rFlat := by
        rw [TwoBlockGen.randInstOptPMF_eq, TwoBlockGen.randInstPMF_eq, PMF.map_comp]
        have hinj : Function.Injective (fun rF : BitString G.toTwoBlockGen.randLen =>
            (some rF, G.toTwoBlockGen.evalInst rF)) := fun _ _ h =>
          Option.some.inj (Prod.mk.inj h).1
        have hEq : zInst = (some rFlat, G.toTwoBlockGen.evalInst rFlat) :=
          Prod.ext rfl (by
            change flattenBlockEquiv (initLen ℓ) yInit = G.toTwoBlockGen.evalInst rFlat
            rw [OnlineBlockGen.evalInst_toTwoBlockGen, hInit_eval])
        rw [hEq]
        exact Cslib.Probability.PMF.map_apply_of_injective _ hinj rFlat
      rw [hnum, hden]
      have h1 : PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen) rFlat *
          G.toTwoBlockGen.evalWitPMF rFlat w /
          (PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen) rFlat * 1) =
          G.toTwoBlockGen.evalWitPMF rFlat w / 1 :=
        ENNReal.mul_div_mul_left _ _
          ((PMF.mem_support_iff _ _).mp (mem_support_uniformOfFintype rFlat))
          (PMF.apply_ne_top _ _)
      simpa only [mul_one, div_one] using h1
    have hcondQ3 : conditionalSnd Q3 zInst =
        conditionalSnd (blockStepPMF YFull (Fin.last m))
          (takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y) := by
      have hprefYFull : takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y ∈
          ((blockStepPMF YFull (Fin.last m)).map Prod.fst).support :=
        (PMF.mem_support_map_iff _ _ _).mpr
          ⟨(takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y, wVal),
            (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy_full, rfl⟩, rfl⟩
      ext w
      rw [conditionalSnd_apply _ _ hzQ3, conditionalSnd_apply _ _ hprefYFull]
      have hnum : Q3 (zInst, w) =
          YW_flat (flattenBlockEquiv (initLen ℓ) yInit, w) *
            S.flatCircuit.evalOptPMF (flattenBlockEquiv (initLen ℓ) yInit)
              (some (flattenBlockEquiv G.init.randLen rInit)) := by
        dsimp only [Q3]
        rw [simJointPMF_eq, PMF.map_bind, PMF.bind_apply, tsum_fintype,
          Finset.sum_eq_single (flattenBlockEquiv (initLen ℓ) yInit, w)]
        · rw [PMF.map_comp]
          have hinj : Function.Injective (fun o : Option (BitString G.toTwoBlockGen.randLen) =>
              ((o, flattenBlockEquiv (initLen ℓ) yInit), w)) :=
            fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1
          exact congrArg _ (Cslib.Probability.PMF.map_apply_of_injective _ hinj _)
        · intro p _ hp
          refine mul_eq_zero.mpr (Or.inr ?_)
          rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun o _ => ?_
          split_ifs with h
          · exact absurd (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2.symm (Prod.mk.inj h).2.symm) hp
          · rfl
        · simp
      have hden : (Q3.map Prod.fst) zInst =
          (YW_flat.map Prod.fst) (flattenBlockEquiv (initLen ℓ) yInit) *
            S.flatCircuit.evalOptPMF (flattenBlockEquiv (initLen ℓ) yInit)
              (some (flattenBlockEquiv G.init.randLen rInit)) := by
        rw [hfstQ3]
        have hYW_fst : (YW.map Prod.fst).map (flattenBlockEquiv (initLen ℓ)) =
            YW_flat.map Prod.fst := by
          unfold YW_flat; rw [PMF.map_comp, PMF.map_comp]; rfl
        rw [hYW_fst]
        let zInit : Option (BitString (prefixSum G.init.randLen m le_rfl)) ×
            BitString (prefixSum (initLen ℓ) m le_rfl) :=
          (some (flattenBlockEquiv G.init.randLen rInit), flattenBlockEquiv (initLen ℓ) yInit)
        change simInstPMF (YW_flat.map Prod.fst) S.flatCircuit.evalOptPMF zInit = _
        rw [simInstPMF_eq, PMF.bind_apply, tsum_fintype,
          Finset.sum_eq_single (flattenBlockEquiv (initLen ℓ) yInit)]
        · rw [Cslib.Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        · intro yF _ hyF
          have h0 : ((S.flatCircuit.evalOptPMF yF).map fun o => (o, yF)) zInit = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_eq_zero fun _ _ => by simp [zInit, Ne.symm hyF]
          rw [h0, mul_zero]
        · simp
      rw [hnum, hden, ENNReal.mul_div_mul_right _ _ hS_pos_full (PMF.apply_ne_top _ _)]
      let eFlat : (BlockTuple (initLen ℓ) × BitString (ℓ (Fin.last m))) ≃
          (BitString (prefixSum (initLen ℓ) m le_rfl) × BitString (ℓ (Fin.last m))) :=
        Equiv.prodCongr (flattenBlockEquiv (initLen ℓ)) (Equiv.refl _)
      have h1 : YW_flat (flattenBlockEquiv (initLen ℓ) yInit, w) = YW (yInit, w) :=
        Cslib.Probability.PMF.map_apply_of_injective YW eFlat.injective (yInit, w)
      have h2 : (YW_flat.map Prod.fst) (flattenBlockEquiv (initLen ℓ) yInit) =
          (YW.map Prod.fst) yInit := by
        have hYW_fst : YW_flat.map Prod.fst =
            (YW.map Prod.fst).map (flattenBlockEquiv (initLen ℓ)) := by
          unfold YW_flat; rw [PMF.map_comp, PMF.map_comp]; rfl
        rw [hYW_fst]
        exact Cslib.Probability.PMF.map_apply_of_injective _
          (flattenBlockEquiv (initLen ℓ)).injective _
      have h3 : blockStepPMF YFull (Fin.last m)
          (takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y, w) = YW (yInit, w) := by
        have heq_step : blockStepPMF YFull (Fin.last m) =
            YW.map (Equiv.prodCongr (prefixFullEquiv (initLen ℓ)).symm (Equiv.refl _)) := by
          dsimp only [YFull]
          rw [blockStepPMF_eq, PMF.map_comp]
          congr 1; funext ⟨y0, w0⟩
          simp only [Function.comp_apply, splitLastBlockEquiv, Equiv.coe_fn_symm_mk,
            Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
          exact Prod.ext (funext fun j => Fin.lastCases_castSucc
            (motive := fun k => BitString (ℓ k)) j)
            (Fin.lastCases_last (motive := fun k => BitString (ℓ k)))
        rw [heq_step]
        have harg : (takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y, w) =
            Equiv.prodCongr (prefixFullEquiv (initLen ℓ)).symm (Equiv.refl _) (yInit, w) :=
          Prod.ext (funext fun _ => rfl) rfl
        rw [harg]
        exact Cslib.Probability.PMF.map_apply_of_injective YW
          (Equiv.prodCongr (prefixFullEquiv (initLen ℓ)).symm (Equiv.refl _)).injective (yInit, w)
      have h4 : ((blockStepPMF YFull (Fin.last m)).map Prod.fst)
          (takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y) =
          (YW.map Prod.fst) yInit := by
        have hfst : (blockStepPMF YFull (Fin.last m)).map Prod.fst =
            (YW.map Prod.fst).map (prefixFullEquiv (initLen ℓ)).symm := by
          dsimp only [YFull]
          rw [blockStepPMF_eq, PMF.map_comp, PMF.map_comp, PMF.map_comp]
          congr 1; funext ⟨y0, w0⟩; funext j
          exact Fin.lastCases_castSucc (motive := fun k => BitString (ℓ k)) j
        rw [hfst]
        have harg : takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y =
            (prefixFullEquiv (initLen ℓ)).symm yInit := funext fun _ => rfl
        rw [harg]
        exact Cslib.Probability.PMF.map_apply_of_injective _
          (prefixFullEquiv (initLen ℓ)).symm.injective yInit
      rw [h1, h2, h3, h4]
    have hGlastm : ((takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) r,
        takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y), wVal) ∈
        (G.inaccStepPMF (Fin.last m)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, y),
        (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype _, rfl⟩, rfl⟩
    have hDlastm : ((takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) r,
        takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y), wVal) ∈
        (dummyInaccStepPMF G YFull (Fin.last m)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, y),
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype _,
          (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy_full, rfl⟩⟩, rfl⟩
    have hprefYFull : takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y ∈
        ((blockStepPMF YFull (Fin.last m)).map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr
        ⟨(takePrefix (Fin.last m).1 (Nat.le_of_succ_le (Fin.last m).2) y, wVal),
          (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy_full, rfl⟩, rfl⟩
    rw [condSampleKLDiv_of_mem_support hmemP3 hmemQ3,
      condSampleKLDiv_of_mem_support hGlastm hDlastm,
      hcondP3, hcondQ3, conditionalSnd_inaccStepPMF_eq G (Fin.last m) r,
      conditionalSnd_dummyInaccStepPMF_eq G YFull (Fin.last m) _ _ hprefYFull]
    rfl
  rw [hLast, hFirstM, ← add_assoc, add_comm (condSampleKLDiv _ _ _ _)]

/-! ### Theorem 4.7 (`thm:bkl-hard`) -/

/-- **Theorem 4.7, Part 1** (`thm:bkl-hard`, `sections/ie.tex:291-308`):
if $(\Pi, Y, W)$ has witness hardness $(t, \Delta)$ in relative entropy and every block of
$Y = (Y_1, \dots, Y_m)$ has length $\ell_i \le \ell_{\max}$, then for every $0 < \Delta'$,
setting $T = \max(1, \lceil m \cdot 2^{\ell_{\max}} / (\Delta' \ln 2) \rceil)$ and any $t'$ with
$10 \cdot T \cdot t' \le t$, $(Y_1, \dots, Y_m, W)$ has next-block inaccessible relative entropy
$(t', \Delta - \Delta')$. -/
theorem thm_bkl_hard_expected {m : ℕ} {ℓ : Fin (m + 1) → ℕ} {ℓMax t t' : ℕ}
    {rel : BitString (prefixSum (initLen ℓ) m le_rfl) → BitString (ℓ (Fin.last m)) → Prop}
    {YW : PMF (BlockTuple (initLen ℓ) × BitString (ℓ (Fin.last m)))}
    (hYW : ∀ p ∈ YW.support, rel (flattenBlockEquiv (initLen ℓ) p.1) p.2)
    (hℓ : ∀ i : Fin m, ℓ i.castSucc ≤ ℓMax)
    {Δ Δ' : ℝ} (hΔ' : 0 < Δ')
    (hWit : HasWitnessKLHardness rel
      (YW.map fun p => (flattenBlockEquiv (initLen ℓ) p.1, p.2)) t Δ)
    (ht' : 10 * max 1 (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ ℓMax / (Δ' * Real.log 2))) * t' ≤ t) :
    HasNextBlockInaccRelEntropy (YW.map (splitLastBlockEquiv ℓ).symm) t' (Δ - Δ') := by
  classical
  set T : ℕ := max 1 (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ ℓMax / (Δ' * Real.log 2)))
  have hT : 1 ≤ T := le_max_left _ _
  intro G hGsupp hGcost
  let YFull := YW.map (splitLastBlockEquiv ℓ).symm
  let YW_flat := YW.map fun p => (flattenBlockEquiv (initLen ℓ) p.1, p.2)
  have hG2_supp : G.toTwoBlockGen.SupportedOn rel := toTwoBlockGen_supportedOn hYW G hGsupp
  have hGinit_cost : G.init.cost ≤ G.cost := G.cost_init_le
  obtain ⟨S, hScost, hSkern, _⟩ := G.init.toRejOnlineSimulator hT
  have hG2_cost : G.toTwoBlockGen.cost ≤ t := by
    have := G.cost_toTwoBlockGen_le; have := Nat.le_mul_of_pos_left t' (show 0 < 10 * T by omega)
    omega
  have hS_cost : S.flatCircuit.cost ≤ t := by
    have := Nat.mul_le_mul_left (10 * T) (hGinit_cost.trans hGcost)
    have h2 : S.flatCircuit.cost = S.cost := rfl; omega
  let P_gen : PMF (Option (BitString G.toTwoBlockGen.randLen) ×
      BitString (prefixSum (initLen ℓ) m le_rfl) × BitString (ℓ (Fin.last m))) :=
    G.toTwoBlockGen.jointOptPMF
  let Q_sim : PMF (Option (BitString G.toTwoBlockGen.randLen) ×
      BitString (prefixSum (initLen ℓ) m le_rfl) × BitString (ℓ (Fin.last m))) :=
    simJointPMF YW_flat S.flatCircuit.evalOptPMF
  have hKL_lb : (Δ : EReal) ≤ klDivBits P_gen Q_sim :=
    hWit G.toTwoBlockGen hG2_supp hG2_cost S.flatCircuit hS_cost
  by_cases htop : ∃ i : Fin (m + 1),
      condKLDivBits (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i) = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    have hnb : ∀ i ∈ Finset.univ,
        condKLDivBits (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i) ≠ ⊥ := fun i _ =>
      condKLDivBits_ne_bot _ _
    rw [ereal_sum_eq_top_of_mem _ hnb (Finset.mem_univ i₀) hi₀]
    exact EReal.coe_lt_top _
  · push Not at htop
    let U := PMF.uniformOfFintype (BlockTuple G.randLen)
    let rInitOf (r : BlockTuple G.randLen) : BlockTuple G.init.randLen := fun j => r j.castSucc
    let phi : BlockTuple G.randLen →
        Option (BitString G.toTwoBlockGen.randLen) ×
          BitString (prefixSum (initLen ℓ) m le_rfl) × BitString (ℓ (Fin.last m)) :=
      fun r => (some (flattenBlockEquiv G.init.randLen (rInitOf r)),
        flattenBlockEquiv (initLen ℓ) (fun j => G.eval r j.castSucc), G.eval r (Fin.last m))
    have hphi_law : U.map phi = P_gen := toTwoBlockGen_jointOptPMF_eq_map G
    have hsub_i (i : Fin (m + 1)) :
        (G.inaccStepPMF i).support ⊆ (dummyInaccStepPMF G YFull i).support := by
      by_contra hnot
      exact htop i (condKLDivBits_eq_top_of_not_subset hnot)
    have hcond_coe (r : BlockTuple G.randLen) (i : Fin (m + 1)) :
        condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)
          (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
            takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i) =
        ((condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)
          (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
            takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i)).toReal : EReal) := by
      have hmem_i : ((takePrefix i.1 (Nat.le_of_succ_le i.2) r,
          takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)), G.eval r i) ∈
          (G.inaccStepPMF i).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, G.eval r),
          (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype _, rfl⟩, rfl⟩
      have hmemD_i := hsub_i i hmem_i
      have hp1 := (PMF.mem_support_map_iff Prod.fst _ _).mpr ⟨_, hmem_i, rfl⟩
      have hp2 := (PMF.mem_support_map_iff Prod.fst _ _).mpr ⟨_, hmemD_i, rfl⟩
      rw [condSampleKLDiv_of_mem_support hmem_i hmemD_i,
        sampleKLDiv_of_mem_support ((mem_support_conditionalSnd_iff _ _ hp1 _).mpr hmem_i)
          ((mem_support_conditionalSnd_iff _ _ hp2 _).mpr hmemD_i), EReal.toReal_coe]
    have hsub_joint : P_gen.support ⊆ Q_sim.support := by
      intro z hz
      rw [← hphi_law] at hz
      obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hdec := witness_bkl_sample_decomp YW G hGsupp hT S hSkern r
      have hne_top_rhs :
          (∑ i : Fin (m + 1),
            condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
                takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i)) +
          (∑ i : Fin m,
            (Real.logb 2 (1 / blockRejSuccessProb G.init T i
              (takePrefix i.1 (Nat.le_of_succ_le i.2) (rInitOf r))
              (G.eval r i.castSucc)) : EReal)) ≠ ⊤ :=
        EReal.add_ne_top
          (ereal_sum_ne_top _ fun i _ => by rw [hcond_coe r i]; exact EReal.coe_ne_top _)
          (ereal_sum_ne_top _ fun _ _ => EReal.coe_ne_top _)
      have hmem_phi : phi r ∈ P_gen.support :=
        hphi_law ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩
      by_contra hnot
      exact hne_top_rhs (hdec.symm.trans (sampleKLDiv_of_mem_support_of_not_mem hmem_phi hnot))
    have hExp_LHS : (klDivBits P_gen Q_sim).toReal =
        ∑ r : BlockTuple G.randLen, (U r).toReal * (sampleKLDiv P_gen Q_sim (phi r)).toReal := by
      rw [klDivBits_eq_sum hsub_joint, EReal.toReal_coe]
      have hgrp : ∀ z, (P_gen z).toReal * Real.logb 2 ((P_gen z).toReal / (Q_sim z).toReal) =
          ∑ r : BlockTuple G.randLen, if z = phi r then
            (U r).toReal * (sampleKLDiv P_gen Q_sim (phi r)).toReal else 0 := by
        intro z
        conv_lhs => arg 1; rw [← hphi_law]
        rw [map_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hz
        · subst hz
          have hm : phi r ∈ P_gen.support :=
            hphi_law ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩
          rw [sampleKLDiv_of_mem_support hm (hsub_joint hm), EReal.toReal_coe]
        · simp
      simp_rw [hgrp]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => by simp
    have hExp_inacc (i : Fin (m + 1)) :
        (condKLDivBits (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)).toReal =
        ∑ r : BlockTuple G.randLen, (U r).toReal *
          (condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)
            (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
              takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i)).toReal := by
      rw [condKLDivBits_eq_sum_sample (hsub_i i), EReal.toReal_coe]
      have hlaw : G.inaccStepPMF i = U.map fun r =>
          ((takePrefix i.1 (Nat.le_of_succ_le i.2) r,
            takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)), G.eval r i) :=
        G.inaccStepPMF_eq_map i
      have hsum := sum_map_mul U (fun r =>
          ((takePrefix i.1 (Nat.le_of_succ_le i.2) r,
            takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)), G.eval r i))
        (fun p => (condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i) p.1 p.2).toReal)
      rwa [← hlaw] at hsum
    have hExp_eq : (klDivBits P_gen Q_sim).toReal =
          (∑ i : Fin (m + 1),
            (condKLDivBits (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)).toReal) +
          (∑ i : Fin m, ∑ r : BlockTuple G.init.randLen,
            ((PMF.uniformOfFintype (BlockTuple G.init.randLen)) r).toReal *
              Real.logb 2 (1 / blockRejSuccessProb G.init T i
                (takePrefix i.1 (Nat.le_of_succ_le i.2) r) (G.init.eval r i))) := by
      rw [hExp_LHS]
      have hsum1 : (∑ i : Fin (m + 1),
          (condKLDivBits (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)).toReal) =
          ∑ r : BlockTuple G.randLen, ∑ i : Fin (m + 1), (U r).toReal *
            (condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
                takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i)).toReal := by
        rw [Finset.sum_congr rfl fun i _ => hExp_inacc i, Finset.sum_comm]
      have hsum2 : (∑ i : Fin m, ∑ r : BlockTuple G.init.randLen,
          ((PMF.uniformOfFintype (BlockTuple G.init.randLen)) r).toReal *
            Real.logb 2 (1 / blockRejSuccessProb G.init T i
              (takePrefix i.1 (Nat.le_of_succ_le i.2) r) (G.init.eval r i))) =
          ∑ r : BlockTuple G.randLen, ∑ i : Fin m, (U r).toReal *
            Real.logb 2 (1 / blockRejSuccessProb G.init T i
              (takePrefix i.1 (Nat.le_of_succ_le i.2) (rInitOf r)) (G.eval r i.castSucc)) := by
        rw [Finset.sum_congr rfl fun i _ => (expected_init_rej_err_eq G T i).symm, Finset.sum_comm]
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      congr 1
      have htoReal_sum :
          (∑ i : Fin (m + 1),
            condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
                takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i)) =
          ((∑ i : Fin (m + 1),
            (condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
                takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i)).toReal : ℝ) :
              EReal) := by
        rw [ereal_coe_sum]; exact Finset.sum_congr rfl fun i _ => hcond_coe r i
      have hdec' : sampleKLDiv P_gen Q_sim (phi r) =
          (∑ i : Fin (m + 1),
            condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
                takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i)) +
          ((∑ i : Fin m, Real.logb 2 (1 / blockRejSuccessProb G.init T i
              (takePrefix i.1 (Nat.le_of_succ_le i.2) (rInitOf r))
              (G.eval r i.castSucc)) : ℝ) : EReal) := by
        rw [ereal_coe_sum]; exact witness_bkl_sample_decomp YW G hGsupp hT S hSkern r
      rw [hdec', htoReal_sum, ← EReal.coe_add, EReal.toReal_coe]
    have hErr_lt := expected_rej_err_sum_lt G hℓ hΔ'
    have hKL_real : Δ ≤ (klDivBits P_gen Q_sim).toReal := by
      rw [klDivBits_eq_sum hsub_joint] at hKL_lb ⊢
      rw [EReal.toReal_coe]; exact EReal.coe_le_coe_iff.mp hKL_lb
    have hsum_coe : (∑ i : Fin (m + 1),
        condKLDivBits (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)) =
        ((∑ i : Fin (m + 1),
          (condKLDivBits (G.inaccStepPMF i)
            (dummyInaccStepPMF G YFull i)).toReal : ℝ) : EReal) := by
      rw [ereal_coe_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [condKLDivBits_eq_sum (hsub_i i), EReal.toReal_coe]
    rw [hsum_coe, EReal.coe_lt_coe_iff]
    linarith

/-- **Theorem 4.7, Part 2** (`thm:bkl-hard`, `sections/ie.tex:301-307`):
if $(\Pi, Y, W)$ has witness hardness $(t, \Delta)$ in $\delta$-min relative entropy and every
block of $Y = (Y_1, \dots, Y_m)$ has length $\ell_i \le \ell_{\max}$, then for every $0 < \Delta'$
and $0 < \delta'$ (with $0 \le \delta$), setting
$T = \max(1, \lceil m \cdot 2^{\ell_{\max}} / (\delta' \Delta' \ln 2) \rceil)$ and any $t'$ with
$10 \cdot T \cdot t' \le t$, $(Y_1, \dots, Y_m, W)$ has next-block inaccessible
$(\delta + \delta')$-min relative entropy $(t', \Delta - \Delta')$. -/
theorem thm_bkl_hard_min {m : ℕ} {ℓ : Fin (m + 1) → ℕ} {ℓMax t t' : ℕ}
    {rel : BitString (prefixSum (initLen ℓ) m le_rfl) → BitString (ℓ (Fin.last m)) → Prop}
    {YW : PMF (BlockTuple (initLen ℓ) × BitString (ℓ (Fin.last m)))}
    (hYW : ∀ p ∈ YW.support, rel (flattenBlockEquiv (initLen ℓ) p.1) p.2)
    (hℓ : ∀ i : Fin m, ℓ i.castSucc ≤ ℓMax)
    {δ δ' Δ Δ' : ℝ} (hδ0 : 0 ≤ δ) (hδ' : 0 < δ') (hΔ' : 0 < Δ')
    (hWit : HasWitnessMinKLHardness rel
      (YW.map fun p => (flattenBlockEquiv (initLen ℓ) p.1, p.2)) t δ Δ)
    (ht' : 10 * max 1 (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ ℓMax / (δ' * Δ' * Real.log 2))) * t' ≤ t) :
    HasNextBlockInaccMinRelEntropy (YW.map (splitLastBlockEquiv ℓ).symm) t' (δ + δ')
      (Δ - Δ') := by
  classical
  set T : ℕ := max 1 (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ ℓMax / (δ' * Δ' * Real.log 2)))
  have hT : 1 ≤ T := le_max_left _ _
  intro G hGsupp hGcost
  let YFull := YW.map (splitLastBlockEquiv ℓ).symm
  let YW_flat := YW.map fun p => (flattenBlockEquiv (initLen ℓ) p.1, p.2)
  have hG2_supp : G.toTwoBlockGen.SupportedOn rel := toTwoBlockGen_supportedOn hYW G hGsupp
  have hGinit_cost : G.init.cost ≤ G.cost := G.cost_init_le
  obtain ⟨S, hScost, hSkern, _⟩ := G.init.toRejOnlineSimulator hT
  have hG2_cost : G.toTwoBlockGen.cost ≤ t := by
    have := G.cost_toTwoBlockGen_le; have := Nat.le_mul_of_pos_left t' (show 0 < 10 * T by omega)
    omega
  have hS_cost : S.flatCircuit.cost ≤ t := by
    have := Nat.mul_le_mul_left (10 * T) (hGinit_cost.trans hGcost)
    have h2 : S.flatCircuit.cost = S.cost := rfl; omega
  let P_gen : PMF (Option (BitString G.toTwoBlockGen.randLen) ×
      BitString (prefixSum (initLen ℓ) m le_rfl) × BitString (ℓ (Fin.last m))) :=
    G.toTwoBlockGen.jointOptPMF
  let Q_sim : PMF (Option (BitString G.toTwoBlockGen.randLen) ×
      BitString (prefixSum (initLen ℓ) m le_rfl) × BitString (ℓ (Fin.last m))) :=
    simJointPMF YW_flat S.flatCircuit.evalOptPMF
  have hMin_lb : (Δ : EReal) ≤ minKLDiv δ P_gen Q_sim :=
    hWit G.toTwoBlockGen hG2_supp hG2_cost S.flatCircuit hS_cost
  let U := PMF.uniformOfFintype (BlockTuple G.randLen)
  let rInitOf (r : BlockTuple G.randLen) : BlockTuple G.init.randLen := fun j => r j.castSucc
  let inaccSum : BlockTuple G.randLen → EReal := fun r =>
    ∑ i : Fin (m + 1),
      condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G YFull i)
        (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
          takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i)
  let rejErr : BlockTuple G.randLen → ℝ := fun r =>
    ∑ i : Fin m,
      Real.logb 2 (1 / blockRejSuccessProb G.init T i
        (takePrefix i.1 (Nat.le_of_succ_le i.2) (rInitOf r)) (G.eval r i.castSucc))
  have hrej_nonneg (r : BlockTuple G.randLen) : 0 ≤ rejErr r := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [blockRejSuccessProb_eq]
    set pi := ((PMF.uniformOfFintype (BitString (G.init.randLen i))).map
      (G.init.evalBlockStep i (takePrefix i.1 (Nat.le_of_succ_le i.2) (rInitOf r)))
      (G.eval r i.castSucc)).toReal
    have hstep_eq : G.init.evalBlockStep i (takePrefix i.1 (Nat.le_of_succ_le i.2) (rInitOf r))
        (rInitOf r i) = G.eval r i.castSucc := by
      rw [← G.init_eval r i]
      exact (G.init.eval_eq_evalBlockStep (rInitOf r) i).symm
    have hpi_pos : 0 < pi :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr
        ⟨rInitOf r i, mem_support_uniformOfFintype _, hstep_eq⟩)) (PMF.apply_ne_top _ _)
    have hpi_le1 : pi ≤ 1 := toReal_apply_le_one _ _
    have hpow_ge : 0 ≤ (1 - pi) ^ T := pow_nonneg (by linarith) T
    have hpow_lt : (1 - pi) ^ T < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    exact Real.logb_nonneg (by norm_num) ((one_le_div (by linarith)).mpr (by linarith))
  have hExp_rej_lt : (∑ r : BlockTuple G.randLen, (U r).toReal * rejErr r) < δ' * Δ' := by
    simp_rw [rejErr, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => expected_init_rej_err_eq G T i]
    exact expected_rej_err_sum_lt G hℓ (mul_pos hδ' hΔ')
  have hMarkov : (∑ r : BlockTuple G.randLen,
      (U r).toReal * if Δ' ≤ rejErr r then (1 : ℝ) else 0) < δ' := by
    have hle : Δ' * (∑ r : BlockTuple G.randLen,
        (U r).toReal * if Δ' ≤ rejErr r then (1 : ℝ) else 0) ≤
        ∑ r : BlockTuple G.randLen, (U r).toReal * rejErr r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with h
      · nlinarith [ENNReal.toReal_nonneg (a := U r)]
      · nlinarith [ENNReal.toReal_nonneg (a := U r), hrej_nonneg r]
    nlinarith
  let phi : BlockTuple G.randLen →
      Option (BitString G.toTwoBlockGen.randLen) ×
        BitString (prefixSum (initLen ℓ) m le_rfl) × BitString (ℓ (Fin.last m)) :=
    fun r => (some (flattenBlockEquiv G.init.randLen (rInitOf r)),
      flattenBlockEquiv (initLen ℓ) (fun j => G.eval r j.castSucc), G.eval r (Fin.last m))
  have hphi_law : U.map phi = P_gen := toTwoBlockGen_jointOptPMF_eq_map G
  let good : Finset (BlockTuple G.randLen) :=
    Finset.univ.filter fun r => inaccSum r ≤ ((Δ - Δ' : ℝ) : EReal) ∧ rejErr r < Δ'
  have hGood_le : (∑ r : BlockTuple G.randLen,
      (U r).toReal * if inaccSum r ≤ ((Δ - Δ' : ℝ) : EReal) ∧ rejErr r < Δ' then (1 : ℝ) else 0) ≤
      δ := by
    by_cases hne : good.Nonempty
    · have hlt_Δ : ∀ r ∈ good, sampleKLDiv P_gen Q_sim (phi r) < (Δ : EReal) := fun r hr => by
        have ⟨hin, hre⟩ := (Finset.mem_filter.mp hr).2
        have hdec : sampleKLDiv P_gen Q_sim (phi r) = inaccSum r + (rejErr r : EReal) := by
          dsimp only [rejErr]; rw [ereal_coe_sum]
          exact witness_bkl_sample_decomp YW G hGsupp hT S hSkern r
        rw [hdec]
        calc inaccSum r + (rejErr r : EReal)
            ≤ ((Δ - Δ' : ℝ) : EReal) + (rejErr r : EReal) := add_le_add hin le_rfl
          _ = ((Δ - Δ' + rejErr r : ℝ) : EReal) := (EReal.coe_add _ _).symm
          _ < (Δ : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      let vals : Finset ℝ := good.image fun r => (sampleKLDiv P_gen Q_sim (phi r)).toReal
      have hvals_ne : vals.Nonempty := hne.image _
      set Δ₀ : ℝ := vals.max' hvals_ne
      have hΔ₀_lt : Δ₀ < Δ := by
        obtain ⟨r, hr, hrEq⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
        have hlt := hlt_Δ r hr
        rw [← EReal.coe_lt_coe_iff]; change ((vals.max' hvals_ne : ℝ) : EReal) < (Δ : EReal)
        rw [← hrEq, EReal.coe_toReal (ne_top_of_lt hlt) (sampleKLDiv_ne_bot _ _ _)]; exact hlt
      have hmin_lt : (Δ₀ : EReal) < minKLDiv δ P_gen Q_sim :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hΔ₀_lt) hMin_lb
      rw [lt_minKLDiv_iff, toOuterMeasure_toReal_eq_sum_ite] at hmin_lt
      have hrhs : (∑ z, (P_gen z).toReal *
          if sampleKLDiv P_gen Q_sim z ≤ (Δ₀ : EReal) then (1 : ℝ) else 0) =
          ∑ r : BlockTuple G.randLen, (U r).toReal *
            if sampleKLDiv P_gen Q_sim (phi r) ≤ (Δ₀ : EReal) then (1 : ℝ) else 0 := by
        have hs : ∀ z, (P_gen z).toReal *
            (if sampleKLDiv P_gen Q_sim z ≤ (Δ₀ : EReal) then (1 : ℝ) else 0) =
            ∑ r : BlockTuple G.randLen, if z = phi r then (U r).toReal *
              (if sampleKLDiv P_gen Q_sim z ≤ (Δ₀ : EReal) then (1 : ℝ) else 0) else 0 := by
          intro z; rw [← hphi_law, map_apply_toReal, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        simp_rw [hs]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by simp
      refine (Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans (hrhs ▸ hmin_lt.le)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hr_mem : r ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩
        apply h2
        rw [← EReal.coe_toReal (ne_top_of_lt (hlt_Δ r hr_mem)) (sampleKLDiv_ne_bot _ _ _),
          EReal.coe_le_coe_iff]
        exact Finset.le_max' vals _ (Finset.mem_image_of_mem _ hr_mem)
      · norm_num
      · exact le_rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : (∑ r : BlockTuple G.randLen, (U r).toReal *
          if inaccSum r ≤ ((Δ - Δ' : ℝ) : EReal) ∧ rejErr r < Δ' then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          have hnot : ¬ (inaccSum r ≤ ((Δ - Δ' : ℝ) : EReal) ∧ rejErr r < Δ') := fun h =>
            Finset.notMem_empty r (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
          simp only [hnot, ↓reduceIte, mul_zero]
      rw [h0]; exact hδ0
  rw [toOuterMeasure_toReal_eq_sum_ite]
  have hunion : (∑ r : BlockTuple G.randLen,
      (U r).toReal * if inaccSum r ≤ ((Δ - Δ' : ℝ) : EReal) then (1 : ℝ) else 0) ≤
      (∑ r : BlockTuple G.randLen,
        (U r).toReal * if inaccSum r ≤ ((Δ - Δ' : ℝ) : EReal) ∧ rejErr r < Δ' then (1 : ℝ) else 0) +
      (∑ r : BlockTuple G.randLen,
        (U r).toReal * if Δ' ≤ rejErr r then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases h1 : inaccSum r ≤ ((Δ - Δ' : ℝ) : EReal)
    · by_cases h2 : rejErr r < Δ'
      · simp only [h1, h2, not_le.mpr h2, and_true, ↓reduceIte, mul_one, mul_zero, add_zero, le_rfl]
      · simp only [h1, h2, not_lt.mp h2, and_false, ↓reduceIte, mul_one, mul_zero, zero_add, le_rfl]
    · simp only [h1, false_and, ↓reduceIte, mul_zero, zero_add]; split_ifs <;> positivity
  exact lt_of_le_of_lt hunion (add_lt_add_of_le_of_lt hGood_le hMarkov)

/-- Concrete universal-constant parameter lemma verifying the asymptotic bounds
$t' = \Omega(t \Delta' / (m \cdot 2^\ell))$ (and hence $\Omega(t \Delta' / (m^2 2^\ell))$)
in Theorem 4.7 (`thm:bkl-hard`, `sections/ie.tex:297-307`) with explicit constant $\ln 2 / 20$. -/
theorem thm_bkl_hard_asymptotic_params {m ℓMax t t' : ℕ} (hm : 1 ≤ m)
    {Δ' : ℝ} (hΔ' : 0 < Δ') (hΔ'_le : Δ' ≤ (m : ℝ) * (2 : ℝ) ^ ℓMax / Real.log 2)
    (ht' : (t' : ℝ) ≤ (Real.log 2 / 20) * (t : ℝ) * Δ' / ((m : ℝ) * (2 : ℝ) ^ ℓMax)) :
    10 * max 1 (Nat.ceil ((m : ℝ) * (2 : ℝ) ^ ℓMax / (Δ' * Real.log 2))) * t' ≤ t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ℓMax := by positivity
  set x : ℝ := (m : ℝ) * (2 : ℝ) ^ ℓMax / (Δ' * Real.log 2)
  have hx_ge1 : 1 ≤ x := by
    dsimp only [x]; rw [one_le_div (mul_pos hΔ' hlog2)]
    linarith [(le_div_iff₀ hlog2).mp hΔ'_le]
  have hT_le : ((max 1 (Nat.ceil x) : ℕ) : ℝ) ≤ 2 * x := by
    have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    have hmax : max 1 (Nat.ceil x) = Nat.ceil x :=
      max_eq_right (by exact_mod_cast le_trans hx_ge1 (Nat.le_ceil x))
    rw [hmax]; linarith
  have hreal : (10 * max 1 (Nat.ceil x) * t' : ℝ) ≤ (t : ℝ) := by
    have ht'_nn : (0 : ℝ) ≤ t' := Nat.cast_nonneg t'
    have hmul : (10 : ℝ) * ((max 1 (Nat.ceil x) : ℕ) : ℝ) * (t' : ℝ) ≤ 20 * x * (t' : ℝ) := by
      nlinarith
    have h1 : (t' : ℝ) ≤ (t : ℝ) / (20 * x) := by
      dsimp only [x]
      have hrew : (t : ℝ) / (20 * ((m : ℝ) * (2 : ℝ) ^ ℓMax / (Δ' * Real.log 2))) =
          (Real.log 2 / 20) * (t : ℝ) * Δ' / ((m : ℝ) * (2 : ℝ) ^ ℓMax) := by
        field_simp [hΔ'.ne', hlog2.ne', hm_pos.ne', h2_pos.ne']
      rwa [hrew]
    have hbound : 20 * x * (t' : ℝ) ≤ (t : ℝ) := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 20 * x)).mp h1]
    have hcast : ((10 * max 1 (Nat.ceil x) * t' : ℕ) : ℝ) =
        (10 : ℝ) * ((max 1 (Nat.ceil x) : ℕ) : ℝ) * (t' : ℝ) := by push_cast; ring
    linarith
  exact_mod_cast hreal

end Papers.arxiv_1902_11202
