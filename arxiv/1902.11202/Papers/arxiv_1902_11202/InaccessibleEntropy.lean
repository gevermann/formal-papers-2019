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

public import Papers.arxiv_1902_11202.BlockKLHardness
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform

/-!
# Section 4.2: Inaccessible Entropy and One-Way Functions (Def. 4.8, Thms. 4.9–4.10, Cor. 4.11)

This module formalizes Section 4.2 (`sections/ie.tex:396-545`) of *Unifying computational entropies
via Kullback--Leibler divergence* (`arXiv:1902.11202`), together with unconditional non-degenerate
joint-hypothesis non-vacuity witnesses for the headline theorems of the paper.

## Main definitions

* `Papers.arxiv_1902_11202.OnlineBlockGen.randPrefixStepPMF`: joint distribution
  $(\widetilde{R}_{<i}, \widetilde{Y}_i)$ of prefix randomness and the $i$-th output block.
* `Papers.arxiv_1902_11202.HasInaccessibleEntropy`,
  `Papers.arxiv_1902_11202.HasInaccessibleMaxEntropy`: inaccessible entropy and inaccessible
  $\delta$-max entropy (Definition 4.8, `def:ie`, adapted from [HRVW16]).
* `Papers.arxiv_1902_11202.owfBlockLen`, `Papers.arxiv_1902_11202.owfPairDist`,
  `Papers.arxiv_1902_11202.owfBlockDist`: block decomposition $(Y_1, \dots, Y_{n/\ell}, X)$ of
  $(f(X), X)$ for a function $f : \{0, 1\}^n \to \{0, 1\}^n$ and $\ell \mid n$.
* `Papers.arxiv_1902_11202.IsStrongOWFFamily`: strong one-way function family.

## Main results

* `Papers.arxiv_1902_11202.thm_nb_inacc_sample`,
  `Papers.arxiv_1902_11202.thm_nb_inacc_expected`,
  `Papers.arxiv_1902_11202.thm_nb_inacc`: Theorem 4.9 (`thm:nb-inacc`) showing that for every
  flat distribution, next-block inaccessible relative entropy (resp. $\delta$-min relative entropy)
  coincides with inaccessible entropy (resp. inaccessible $\delta$-max entropy).
* `Papers.arxiv_1902_11202.thm_owf_inaccessible_entropy`,
  `Papers.arxiv_1902_11202.thm_owf_inaccessible_max_entropy`,
  `Papers.arxiv_1902_11202.thm_owf_inaccessible_entropy_asymptotic`,
  `Papers.arxiv_1902_11202.thm_owf_inaccessible_max_entropy_asymptotic`: Theorem 4.10
  (`sections/ie.tex:495-509`), constructing inaccessible entropy and inaccessible $\delta$-max
  entropy from any $(t, \varepsilon)$-one-way function.
* `Papers.arxiv_1902_11202.cor_strong_owf_inaccessible_entropy`: Corollary 4.11
  (`sections/ie.tex:538-545`, Theorem 4.2 of [HRVW16]), obtaining super-logarithmic inaccessible
  entropy and negligible-failure max entropy from any strong one-way function family.
* `Papers.arxiv_1902_11202.nonvacuity_owf_inaccessible_entropy`,
  `Papers.arxiv_1902_11202.nonvacuity_search_hardness_and_nb_hire`: unconditional non-degenerate
  joint-hypothesis non-vacuity witnesses on $n = 2$ bits.
-/

public section

namespace Papers.arxiv_1902_11202

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Prefix-randomness step distribution and Definition 4.8 -/

/-- Joint distribution $(\widetilde{R}_{<i}, \widetilde{Y}_i)$ of the prefix randomness and $i$-th
block output of an online $m$-block generator `G` on uniform randomness. -/
@[expose] noncomputable def OnlineBlockGen.randPrefixStepPMF {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (i : Fin m) :
    PMF (PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) × BitString (ℓ i)) :=
  (PMF.uniformOfFintype (BlockTuple G.randLen)).map fun r =>
    (takePrefix i.1 (Nat.le_of_succ_le i.2) r, G.eval r i)

/-- Because $\widetilde{Y}_{<i}$ is a deterministic function of $\widetilde{R}_{<i}$, conditioning
$\widetilde{Y}_i$ on $\widetilde{R}_{<i}$ yields the exact same conditional distribution as
conditioning on $(\widetilde{R}_{<i}, \widetilde{Y}_{<i})$. -/
theorem conditionalSnd_randPrefixStepPMF_eq_inacc {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (i : Fin m) (r : BlockTuple G.randLen) :
    conditionalSnd (G.randPrefixStepPMF i) (takePrefix i.1 (Nat.le_of_succ_le i.2) r) =
      conditionalSnd (G.inaccStepPMF i)
        (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
          takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) := by
  classical
  set rPrev := takePrefix i.1 (Nat.le_of_succ_le i.2) r
  set yPrev := takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)
  have hagree : ∀ r' : BlockTuple G.randLen,
      takePrefix i.1 (Nat.le_of_succ_le i.2) r' = rPrev →
        takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r') = yPrev := by
    intro r' hr'
    funext j
    rw [takePrefix_apply]; dsimp only [yPrev]
    rw [takePrefix_apply, OnlineBlockGen.eval_apply, OnlineBlockGen.eval_apply,
      OnlineBlockGen.evalBlock_eq, OnlineBlockGen.evalBlock_eq]
    congr 2
    funext k
    have hk : k.1 < i.1 := lt_of_lt_of_le k.2 (Nat.succ_le_of_lt j.2)
    have h1 := congrFun hr' ⟨k.1, hk⟩
    simpa [takePrefix_apply, rPrev] using h1
  have hpref1 : rPrev ∈ ((G.randPrefixStepPMF i).map Prod.fst).support :=
    (PMF.mem_support_map_iff _ _ _).mpr
      ⟨(rPrev, G.eval r i), (PMF.mem_support_map_iff _ _ _).mpr
        ⟨r, mem_support_uniformOfFintype r, rfl⟩, rfl⟩
  have hpref2 : (rPrev, yPrev) ∈ ((G.inaccStepPMF i).map Prod.fst).support :=
    (PMF.mem_support_map_iff _ _ _).mpr
      ⟨((rPrev, yPrev), G.eval r i), (PMF.mem_support_map_iff _ _ _).mpr
        ⟨(r, G.eval r), (PMF.mem_support_map_iff _ _ _).mpr
          ⟨r, mem_support_uniformOfFintype r, rfl⟩, rfl⟩, rfl⟩
  have hden : ((G.randPrefixStepPMF i).map Prod.fst) rPrev =
      ((G.inaccStepPMF i).map Prod.fst) (rPrev, yPrev) := by
    unfold OnlineBlockGen.randPrefixStepPMF
    rw [OnlineBlockGen.inaccStepPMF_eq_map, PMF.map_comp, PMF.map_comp, PMF.map_apply,
      PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun r' _ => ?_
    simp only [Function.comp_apply]
    have hiff : rPrev = takePrefix i.1 (Nat.le_of_succ_le i.2) r' ↔
        (rPrev, yPrev) =
          (takePrefix i.1 (Nat.le_of_succ_le i.2) r',
            takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r')) :=
      ⟨fun h => Prod.ext h (hagree r' h.symm).symm, fun h => (Prod.mk.inj h).1⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  ext yi
  rw [conditionalSnd_apply _ _ hpref1, conditionalSnd_apply _ _ hpref2, hden]
  congr 1
  unfold OnlineBlockGen.randPrefixStepPMF
  rw [OnlineBlockGen.inaccStepPMF_eq_map, PMF.map_apply, PMF.map_apply,
    tsum_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun r' _ => ?_
  have hiff : (rPrev, yi) = (takePrefix i.1 (Nat.le_of_succ_le i.2) r', G.eval r' i) ↔
      ((rPrev, yPrev), yi) =
        ((takePrefix i.1 (Nat.le_of_succ_le i.2) r',
          takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r')), G.eval r' i) :=
    ⟨fun h => Prod.ext (Prod.ext (Prod.mk.inj h).1 (hagree r' (Prod.mk.inj h).1.symm).symm)
        (Prod.mk.inj h).2,
      fun h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- Explicit conditional law of $\widetilde{Y}_i \mid \widetilde{R}_{<i} = r_{<i}$. -/
theorem conditionalSnd_randPrefixStepPMF_eq {m : ℕ} {ℓ : Fin m → ℕ}
    (G : OnlineBlockGen m ℓ) (i : Fin m) (r : BlockTuple G.randLen) :
    conditionalSnd (G.randPrefixStepPMF i) (takePrefix i.1 (Nat.le_of_succ_le i.2) r) =
      (PMF.uniformOfFintype (BitString (G.randLen i))).map
        (G.evalBlockStep i (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) :=
  (conditionalSnd_randPrefixStepPMF_eq_inacc G i r).trans (conditionalSnd_inaccStepPMF_eq G i r)

/-- **Definition 4.8, Part 1** (`def:ie`, `sections/ie.tex:402-417`): a joint block distribution
$Y = (Y_1, \dots, Y_m)$ has **inaccessible entropy $(t, \Delta)$** if every online generator
$\widetilde{\mathsf{G}}$ of cost at most $t$ consistent with $Y$ satisfies
$\sum_i (H(Y_i \mid Y_{<i}) - H(\widetilde{Y}_i \mid \widetilde{R}_{<i})) > \Delta$. -/
@[expose] def HasInaccessibleEntropy {m : ℕ} {ℓ : Fin m → ℕ}
    (Y : PMF (BlockTuple ℓ)) (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ (G : OnlineBlockGen m ℓ), G.outputPMF.support ⊆ Y.support → G.cost ≤ t →
    Δ < ∑ i : Fin m, (conditionalEntropy (blockStepPMF Y i) -
      conditionalEntropy (G.randPrefixStepPMF i))

/-- **Definition 4.8, Part 2** (`def:ie`, `sections/ie.tex:419-428`): a joint block distribution
$Y = (Y_1, \dots, Y_m)$ has **inaccessible $\delta$-max entropy $(t, \Delta)$** if every online
generator $\widetilde{\mathsf{G}}$ of cost at most $t$ consistent with $Y$ satisfies
$\Pr_{r}[\sum_i (H^*_{y_i, y_{<i}}(Y_i \mid Y_{<i}) -
H^*_{y_i, r_{<i}}(\widetilde{Y}_i \mid \widetilde{R}_{<i})) \le \Delta] < \delta$. -/
@[expose] def HasInaccessibleMaxEntropy {m : ℕ} {ℓ : Fin m → ℕ}
    (Y : PMF (BlockTuple ℓ)) (t : ℕ) (δ Δ : ℝ) : Prop :=
  ∀ (G : OnlineBlockGen m ℓ), G.outputPMF.support ⊆ Y.support → G.cost ≤ t →
    ((PMF.uniformOfFintype (BlockTuple G.randLen)).toOuterMeasure
      { r | (∑ i : Fin m,
          (surprisal (conditionalSnd (blockStepPMF Y i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))) (G.eval r i) -
            surprisal (conditionalSnd (G.randPrefixStepPMF i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) (G.eval r i))) ≤ Δ }).toReal < δ

/-! ### Theorem 4.9 (`thm:nb-inacc`): equivalence with next-block inaccessible relative entropy -/

private theorem ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- **Theorem 4.9, Part 1 (samplewise identity)** (`thm:nb-inacc`, `sections/ie.tex:453-457`):
for any distribution $Y$, consistent online generator $\widetilde{\mathsf{G}}$, and randomness $r$,
$$\sum_{i} \bigl(H^*_{y_i, y_{<i}}(Y_i \mid Y_{<i}) -
  H^*_{y_i, r_{<i}}(\widetilde{Y}_i \mid \widetilde{R}_{<i})\bigr) =
  \sum_{i} \mathrm{KL}^*_{y_i, y_{<i}, r_{<i}}(\widetilde{Y}_i \mid \widetilde{R}_{<i},
  \widetilde{Y}_{<i} \| Y_i \mid R_{<i}, Y_{<i}).$$ -/
theorem thm_nb_inacc_sample {m : ℕ} {ℓ : Fin m → ℕ}
    (Y : PMF (BlockTuple ℓ)) (G : OnlineBlockGen m ℓ)
    (hGsupp : G.outputPMF.support ⊆ Y.support) (r : BlockTuple G.randLen) :
    ((∑ i : Fin m,
        (surprisal (conditionalSnd (blockStepPMF Y i)
            (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))) (G.eval r i) -
          surprisal (conditionalSnd (G.randPrefixStepPMF i)
            (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) (G.eval r i)) : ℝ) : EReal) =
      ∑ i : Fin m,
        condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G Y i)
          (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
            takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i) := by
  rw [ereal_coe_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy_mem : G.eval r ∈ Y.support :=
    hGsupp ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩)
  have hmemG : ((takePrefix i.1 (Nat.le_of_succ_le i.2) r,
      takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)), G.eval r i) ∈
      (G.inaccStepPMF i).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, G.eval r),
      (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩, rfl⟩
  have hmemD : ((takePrefix i.1 (Nat.le_of_succ_le i.2) r,
      takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)), G.eval r i) ∈
      (dummyInaccStepPMF G Y i).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, G.eval r),
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r,
        (PMF.mem_support_map_iff _ _ _).mpr ⟨G.eval r, hy_mem, rfl⟩⟩, rfl⟩
  have hmemR : (takePrefix i.1 (Nat.le_of_succ_le i.2) r, G.eval r i) ∈
      (G.randPrefixStepPMF i).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩
  have hmemY : (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r), G.eval r i) ∈
      (blockStepPMF Y i).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨G.eval r, hy_mem, rfl⟩
  have hprefR : takePrefix i.1 (Nat.le_of_succ_le i.2) r ∈
      ((G.randPrefixStepPMF i).map Prod.fst).support :=
    (PMF.mem_support_map_iff Prod.fst _ _).mpr ⟨_, hmemR, rfl⟩
  have hprefY : takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r) ∈
      ((blockStepPMF Y i).map Prod.fst).support :=
    (PMF.mem_support_map_iff Prod.fst _ _).mpr ⟨_, hmemY, rfl⟩
  rw [condSampleKLDiv_of_mem_support hmemG hmemD,
    ← conditionalSnd_randPrefixStepPMF_eq_inacc G i r,
    conditionalSnd_dummyInaccStepPMF_eq G Y i _ _ hprefY]
  exact (sampleKLDiv_eq_sub_surprisal
    ((mem_support_conditionalSnd_iff _ _ hprefR _).mpr hmemR)
    ((mem_support_conditionalSnd_iff _ _ hprefY _).mpr hmemY)).symm

/-- **Theorem 4.9, Part 2 (expected identity)** (`thm:nb-inacc`, `sections/ie.tex:461-465`):
for any flat distribution $Y$ and consistent online generator $\widetilde{\mathsf{G}}$,
$$\sum_{i} \bigl(H(Y_i \mid Y_{<i}) - H(\widetilde{Y}_i \mid \widetilde{R}_{<i})\bigr) =
  \sum_{i} \mathrm{KL}(\widetilde{Y}_i \mid \widetilde{R}_{<i}, \widetilde{Y}_{<i} \|
    Y_i \mid R_{<i}, Y_{<i}).$$ -/
theorem thm_nb_inacc_expected {m : ℕ} {ℓ : Fin m → ℕ}
    {Y : PMF (BlockTuple ℓ)} (hFlat : IsFlat Y) (G : OnlineBlockGen m ℓ)
    (hGsupp : G.outputPMF.support ⊆ Y.support) :
    ((∑ i : Fin m, (conditionalEntropy (blockStepPMF Y i) -
        conditionalEntropy (G.randPrefixStepPMF i)) : ℝ) : EReal) =
      ∑ i : Fin m, condKLDivBits (G.inaccStepPMF i) (dummyInaccStepPMF G Y i) := by
  classical
  let U := PMF.uniformOfFintype (BlockTuple G.randLen)
  have hsub_i (i : Fin m) :
      (G.inaccStepPMF i).support ⊆ (dummyInaccStepPMF G Y i).support := by
    intro z hz
    obtain ⟨⟨r, y⟩, hry, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨r', _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hry
    have hr' : r' = r := (Prod.mk.inj hEq).1
    have hy' : G.eval r = y := hr' ▸ (Prod.mk.inj hEq).2
    have hy_mem : y ∈ Y.support :=
      hGsupp (hy' ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩)
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, y),
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r,
        (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy_mem, rfl⟩⟩, rfl⟩
  have hRHS_i (i : Fin m) :
      condKLDivBits (G.inaccStepPMF i) (dummyInaccStepPMF G Y i) =
        ((∑ r : BlockTuple G.randLen, (U r).toReal *
          (condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G Y i)
            (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
              takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i)).toReal : ℝ) :
            EReal) := by
    rw [condKLDivBits_eq_sum_sample (hsub_i i)]
    congr 1
    have hlaw : G.inaccStepPMF i = U.map fun r =>
        ((takePrefix i.1 (Nat.le_of_succ_le i.2) r,
          takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)), G.eval r i) :=
      G.inaccStepPMF_eq_map i
    have hsum := sum_map_mul U (fun r =>
        ((takePrefix i.1 (Nat.le_of_succ_le i.2) r,
          takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)), G.eval r i))
      (fun p => (condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G Y i) p.1 p.2).toReal)
    rwa [← hlaw] at hsum
  have hRHS_eq : (∑ i : Fin m, condKLDivBits (G.inaccStepPMF i) (dummyInaccStepPMF G Y i)) =
      ((∑ r : BlockTuple G.randLen, (U r).toReal *
        ∑ i : Fin m,
          (surprisal (conditionalSnd (blockStepPMF Y i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))) (G.eval r i) -
            surprisal (conditionalSnd (G.randPrefixStepPMF i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) (G.eval r i)) : ℝ) : EReal) := by
    rw [Finset.sum_congr rfl fun i _ => hRHS_i i, ← ereal_coe_finset_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hy_mem : G.eval r ∈ Y.support :=
      hGsupp ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩)
    have hmemG : ((takePrefix i.1 (Nat.le_of_succ_le i.2) r,
        takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)), G.eval r i) ∈
        (G.inaccStepPMF i).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, G.eval r),
        (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩, rfl⟩
    have hmemD := hsub_i i hmemG
    have hmemR : (takePrefix i.1 (Nat.le_of_succ_le i.2) r, G.eval r i) ∈
        (G.randPrefixStepPMF i).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩
    have hmemY : (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r), G.eval r i) ∈
        (blockStepPMF Y i).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨G.eval r, hy_mem, rfl⟩
    have hprefR : takePrefix i.1 (Nat.le_of_succ_le i.2) r ∈
        ((G.randPrefixStepPMF i).map Prod.fst).support :=
      (PMF.mem_support_map_iff Prod.fst _ _).mpr ⟨_, hmemR, rfl⟩
    have hprefY : takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r) ∈
        ((blockStepPMF Y i).map Prod.fst).support :=
      (PMF.mem_support_map_iff Prod.fst _ _).mpr ⟨_, hmemY, rfl⟩
    rw [condSampleKLDiv_of_mem_support hmemG hmemD,
      ← conditionalSnd_randPrefixStepPMF_eq_inacc G i r,
      conditionalSnd_dummyInaccStepPMF_eq G Y i _ _ hprefY,
      sampleKLDiv_eq_sub_surprisal
        ((mem_support_conditionalSnd_iff _ _ hprefR _).mpr hmemR)
        ((mem_support_conditionalSnd_iff _ _ hprefY _).mpr hmemY),
      EReal.toReal_coe]
  rw [hRHS_eq]
  congr 1
  rw [Finset.sum_sub_distrib, ← entropy_multiblock_chain_rule Y, hFlat.entropy_eq_logb_card]
  have hY_const : Real.logb 2 (supportCard Y : ℝ) =
      ∑ r : BlockTuple G.randLen, (U r).toReal *
        ∑ i : Fin m, surprisal (conditionalSnd (blockStepPMF Y i)
          (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))) (G.eval r i) := by
    have hpt (r : BlockTuple G.randLen) :
        (∑ i : Fin m, surprisal (conditionalSnd (blockStepPMF Y i)
          (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))) (G.eval r i)) =
          Real.logb 2 (supportCard Y : ℝ) := by
      have hy_mem : G.eval r ∈ Y.support :=
        hGsupp ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩)
      have hchain := surprisal_multiblock_chain_rule Y hy_mem
      exact hchain.symm.trans (hFlat.surprisal_eq_logb_card hy_mem)
    simp_rw [hpt, ← Finset.sum_mul, sum_toReal U, one_mul]
  have hG_ent : (∑ i : Fin m, conditionalEntropy (G.randPrefixStepPMF i)) =
      ∑ r : BlockTuple G.randLen, (U r).toReal *
        ∑ i : Fin m, surprisal (conditionalSnd (G.randPrefixStepPMF i)
          (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) (G.eval r i) := by
    have hi (i : Fin m) : conditionalEntropy (G.randPrefixStepPMF i) =
        ∑ r : BlockTuple G.randLen, (U r).toReal *
          surprisal (conditionalSnd (G.randPrefixStepPMF i)
            (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) (G.eval r i) := by
      rw [conditionalEntropy_eq_sum_surprisal]
      exact sum_map_mul U (fun r => (takePrefix i.1 (Nat.le_of_succ_le i.2) r, G.eval r i))
        (fun p => surprisal (conditionalSnd (G.randPrefixStepPMF i) p.1) p.2)
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  rw [hY_const, hG_ent, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]

/-- **Theorem 4.9** (`thm:nb-inacc`, `sections/ie.tex:447-470`): for any flat block distribution
$Y = (Y_1, \dots, Y_m)$, next-block inaccessible $\delta$-min relative entropy $(t, \Delta)$ is
equivalent to inaccessible $\delta$-max entropy $(t, \Delta)$, and next-block inaccessible relative
entropy $(t, \Delta)$ is equivalent to inaccessible entropy $(t, \Delta)$. -/
theorem thm_nb_inacc {m : ℕ} {ℓ : Fin m → ℕ} {Y : PMF (BlockTuple ℓ)}
    (hFlat : IsFlat Y) (t : ℕ) (δ Δ : ℝ) :
    (HasNextBlockInaccMinRelEntropy Y t δ Δ ↔ HasInaccessibleMaxEntropy Y t δ Δ) ∧
      (HasNextBlockInaccRelEntropy Y t Δ ↔ HasInaccessibleEntropy Y t Δ) := by
  constructor
  · constructor <;> intro h G hGsupp hGcost
    · have hset : { r : BlockTuple G.randLen |
          (∑ i : Fin m, (surprisal (conditionalSnd (blockStepPMF Y i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))) (G.eval r i) -
            surprisal (conditionalSnd (G.randPrefixStepPMF i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) (G.eval r i))) ≤ Δ } =
          { r : BlockTuple G.randLen |
            (∑ i : Fin m, condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G Y i)
              (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
                takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))
              (G.eval r i)) ≤ (Δ : EReal) } := by
        ext r
        simp only [Set.mem_ofPred_eq, ← thm_nb_inacc_sample Y G hGsupp r, EReal.coe_le_coe_iff]
      rw [hset]; exact h G hGsupp hGcost
    · have hset : { r : BlockTuple G.randLen |
          (∑ i : Fin m, condSampleKLDiv (G.inaccStepPMF i) (dummyInaccStepPMF G Y i)
            (takePrefix i.1 (Nat.le_of_succ_le i.2) r,
              takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r)) (G.eval r i)) ≤ (Δ : EReal) } =
          { r : BlockTuple G.randLen |
            (∑ i : Fin m, (surprisal (conditionalSnd (blockStepPMF Y i)
                (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))) (G.eval r i) -
              surprisal (conditionalSnd (G.randPrefixStepPMF i)
                (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) (G.eval r i))) ≤ Δ } := by
        ext r
        simp only [Set.mem_ofPred_eq, ← thm_nb_inacc_sample Y G hGsupp r, EReal.coe_le_coe_iff]
      rw [hset]; exact h G hGsupp hGcost
  · constructor <;> intro h G hGsupp hGcost
    · have h1 := h G hGsupp hGcost
      rw [← thm_nb_inacc_expected hFlat G hGsupp, EReal.coe_lt_coe_iff] at h1
      exact h1
    · rw [← thm_nb_inacc_expected hFlat G hGsupp, EReal.coe_lt_coe_iff]
      exact h G hGsupp hGcost

/-! ### Block decomposition of `(f(X), X)` and Theorem 4.10 -/

/-- Block lengths `(ℓ, ..., ℓ, n)` for decomposing `(f(X), X)` into `m` blocks of length `ℓ`
followed by the `n`-bit witness block `X`. -/
@[expose] def owfBlockLen (m ℓ n : ℕ) : Fin (m + 1) → ℕ :=
  fun i => if i.1 < m then ℓ else n

/-- Sum of the first `k ≤ m` block lengths of `initLen (owfBlockLen m ℓ n)` equals `k * ℓ`. -/
theorem prefixSum_initLen_owfBlockLen_aux (m ℓ n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m), prefixSum (initLen (owfBlockLen m ℓ n)) k hk = k * ℓ
  | 0, _ => by simp [prefixSum]
  | k + 1, hk => by
    unfold prefixSum
    rw [prefixSum_initLen_owfBlockLen_aux m ℓ n k (Nat.le_of_succ_le hk)]
    have hlt : k < m := hk
    simp [owfBlockLen, hlt, Nat.add_mul]

/-- Total bit length of the `m` instance blocks equals `m * ℓ`. -/
theorem prefixSum_initLen_owfBlockLen (m ℓ n : ℕ) :
    prefixSum (initLen (owfBlockLen m ℓ n)) m le_rfl = m * ℓ :=
  prefixSum_initLen_owfBlockLen_aux m ℓ n m le_rfl

/-- Cast equivalence between the flattened `n / ℓ` blocks of length `ℓ` and `BitString n`. -/
@[expose] def owfInstCastEquiv {n ℓ : ℕ} (hdiv : ℓ ∣ n) :
    BitString (prefixSum (initLen (owfBlockLen (n / ℓ) ℓ n)) (n / ℓ) le_rfl) ≃ BitString n :=
  Equiv.arrowCongr
    (finCongr ((prefixSum_initLen_owfBlockLen (n / ℓ) ℓ n).trans (Nat.div_mul_cancel hdiv)))
    (Equiv.refl Bool)

/-- Cast equivalence between `BitString n` and the final witness block of `owfBlockLen`. -/
@[expose] def owfWitCastEquiv (m ℓ n : ℕ) :
    BitString n ≃ BitString (owfBlockLen m ℓ n (Fin.last m)) :=
  Equiv.arrowCongr (finCongr (show n = owfBlockLen m ℓ n (Fin.last m) by simp [owfBlockLen]))
    (Equiv.refl Bool)

/-- Joint instance-witness pair distribution `(blocks(f(X)), X)` for uniform `X : BitString n`. -/
@[expose] noncomputable def owfPairDist {n ℓ : ℕ} (f : BitString n → BitString n) (hdiv : ℓ ∣ n) :
    PMF (BlockTuple (initLen (owfBlockLen (n / ℓ) ℓ n)) ×
      BitString (owfBlockLen (n / ℓ) ℓ n (Fin.last (n / ℓ)))) :=
  (PMF.uniformOfFintype (BitString n)).map fun x =>
    ((flattenBlockEquiv (initLen (owfBlockLen (n / ℓ) ℓ n))).symm
        ((owfInstCastEquiv hdiv).symm (f x)),
      owfWitCastEquiv (n / ℓ) ℓ n x)

/-- Joint `(n / ℓ + 1)`-block distribution `(Y_1, ..., Y_{n/ℓ}, X)` decomposing `f(X)` into
`n / ℓ` blocks of length `ℓ` followed by `X`. -/
@[expose] noncomputable def owfBlockDist {n ℓ : ℕ} (f : BitString n → BitString n) (hdiv : ℓ ∣ n) :
    PMF (BlockTuple (owfBlockLen (n / ℓ) ℓ n)) :=
  (owfPairDist f hdiv).map (splitLastBlockEquiv (owfBlockLen (n / ℓ) ℓ n)).symm

/-- For every `f : BitString n → BitString n` and `ℓ ∣ n`, the block distribution
`(Y_1, ..., Y_{n/ℓ}, X)` is flat (`sections/ie.tex:440-442`). -/
theorem isFlat_owfBlockDist {n ℓ : ℕ} (f : BitString n → BitString n) (hdiv : ℓ ∣ n) :
    IsFlat (owfBlockDist f hdiv) := by
  unfold owfBlockDist owfPairDist
  rw [PMF.map_comp]
  refine isFlat_uniformOfFintype.map_of_injective fun x₁ x₂ h => ?_
  have h1 := (splitLastBlockEquiv (owfBlockLen (n / ℓ) ℓ n)).symm.injective h
  exact (owfWitCastEquiv (n / ℓ) ℓ n).injective (Prod.mk.inj h1).2

/-- Two `SearchProblem`s with the same relation and instance distribution have identical hardness
(independent of the `supported` proof field). -/
private theorem searchProblem_isHard_of_eq {yLen wLen t : ℕ} {ε : ℝ}
    {P Q : SearchProblem yLen wLen} (hQ : Q.IsHard t ε)
    (hrel : P.rel = Q.rel) (hdist : P.instDist = Q.instDist) : P.IsHard t ε := by
  cases P; cases Q; simp only at hrel hdist; subst hrel; subst hdist; exact hQ

/-- Transporting `(t, ε)`-hardness of `owfSearchProblem f` across equal bit-lengths `yLen = n`
and `wLen = n` without any circuit overhead. -/
private theorem isHard_of_cast_owf {n yLen wLen : ℕ} (hy : yLen = n) (hw : wLen = n)
    (f : BitString n → BitString n) {t : ℕ} {ε : ℝ} (hf : IsOneWayCircuit f t ε) :
    let eY : BitString yLen ≃ BitString n := Equiv.arrowCongr (finCongr hy) (Equiv.refl Bool)
    let eW : BitString n ≃ BitString wLen := Equiv.arrowCongr (finCongr hw.symm) (Equiv.refl Bool)
    let YW : PMF (BitString yLen × BitString wLen) :=
      (PMF.uniformOfFintype (BitString n)).map fun x => (eY.symm (f x), eW x)
    let rel : BitString yLen → BitString wLen → Prop := fun y w => f (eW.symm w) = eY y
    (SearchProblem.mk rel (YW.map Prod.fst) fun y h => by
      obtain ⟨⟨y', w⟩, hp, rfl⟩ := (PMF.mem_support_map_iff Prod.fst YW y).mp h
      obtain ⟨x, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      exact ⟨w, by
        have h1 := (Prod.mk.inj hEq).1
        have h2 := (Prod.mk.inj hEq).2
        dsimp only [rel]
        rw [← h1, ← h2, eW.symm_apply_apply, eY.apply_symm_apply]⟩).IsHard t ε := by
  subst hy; subst hw
  intro eY eW YW rel
  exact searchProblem_isHard_of_eq (owfSearchProblem_isHard_of_isOneWay hf) rfl
    (by dsimp only [YW]; rw [owfSearchProblem_instDist, PMF.map_comp]; rfl)

/-- **Theorem 4.10, Part 1** (`sections/ie.tex:495-503`): if $f : \{0, 1\}^n \to \{0, 1\}^n$ is
$(t, \varepsilon)$-one-way ($\varepsilon > 0$) and $\ell \mid n$, then for every $\Delta > 0$ and
$t'$ with $10 \cdot \max(1, \lceil (n / \ell) \cdot 2^\ell / (\Delta \ln 2) \rceil) \cdot t' \le
t / 2$, the block distribution $(Y_1, \dots, Y_{n/\ell}, X)$ has inaccessible entropy
$(t', \log_2(1/\varepsilon) - \Delta)$. -/
theorem thm_owf_inaccessible_entropy {n ℓ t t' : ℕ} {f : BitString n → BitString n}
    {ε Δ : ℝ} (hdiv : ℓ ∣ n) (hf : IsOneWayCircuit f t ε) (hε : 0 < ε) (hΔ : 0 < Δ)
    (ht' : 10 * max 1 (Nat.ceil (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ / (Δ * Real.log 2))) * t' ≤
      t / 2) :
    HasInaccessibleEntropy (owfBlockDist f hdiv) t' (Real.logb 2 (1 / ε) - Δ) := by
  let m := n / ℓ
  have hy : prefixSum (initLen (owfBlockLen m ℓ n)) m le_rfl = n :=
    (prefixSum_initLen_owfBlockLen m ℓ n).trans (Nat.div_mul_cancel hdiv)
  have hw : owfBlockLen m ℓ n (Fin.last m) = n := by simp [owfBlockLen]
  let eY := owfInstCastEquiv hdiv
  let eW := owfWitCastEquiv m ℓ n
  let rel : BitString (prefixSum (initLen (owfBlockLen m ℓ n)) m le_rfl) →
      BitString (owfBlockLen m ℓ n (Fin.last m)) → Prop :=
    fun y w => f (eW.symm w) = eY y
  have hYW_flat : (owfPairDist f hdiv).map
      (fun p => (flattenBlockEquiv (initLen (owfBlockLen m ℓ n)) p.1, p.2)) =
      (PMF.uniformOfFintype (BitString n)).map fun x => (eY.symm (f x), eW x) := by
    unfold owfPairDist
    rw [PMF.map_comp]
    congr 1; funext x
    simp only [m, eY, eW, Function.comp_apply, Equiv.apply_symm_apply]
  have hYW_supp : ∀ p ∈ (owfPairDist f hdiv).support,
      rel (flattenBlockEquiv (initLen (owfBlockLen m ℓ n)) p.1) p.2 := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    simp [rel, eY, eW, m]
  have hYW_flat_supp : ∀ p ∈ ((owfPairDist f hdiv).map
      fun p => (flattenBlockEquiv (initLen (owfBlockLen m ℓ n)) p.1, p.2)).support,
      rel p.1 p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact hYW_supp q hq
  have hHard := isHard_of_cast_owf hy hw f hf
  have hHard' : (SearchProblem.mk rel
      (((owfPairDist f hdiv).map fun p =>
        (flattenBlockEquiv (initLen (owfBlockLen m ℓ n)) p.1, p.2)).map Prod.fst)
      fun y hy' => by
        obtain ⟨⟨y', w⟩, hp, rfl⟩ := (PMF.mem_support_map_iff Prod.fst _ y).mp hy'
        exact ⟨w, hYW_flat_supp (y', w) hp⟩).IsHard t ε :=
    searchProblem_isHard_of_eq hHard rfl (congrArg (PMF.map Prod.fst) hYW_flat)
  have hWit := (thm_witness_kl_hard_ge (t' := t / 2) rel _ hYW_flat_supp hHard' hε zero_lt_one
    (by omega)).1
  have hℓ_le : ∀ i : Fin m, owfBlockLen m ℓ n i.castSucc ≤ ℓ := fun i => by
    simp [owfBlockLen, i.2]
  have hNbInacc := thm_bkl_hard_expected hYW_supp hℓ_le hΔ hWit ht'
  exact (thm_nb_inacc (isFlat_owfBlockDist f hdiv) t' 1 (Real.logb 2 (1 / ε) - Δ)).2.mp hNbInacc

/-- **Theorem 4.10, Part 2** (`sections/ie.tex:504-508`): if $f : \{0, 1\}^n \to \{0, 1\}^n$ is
$(t, \varepsilon)$-one-way ($\varepsilon > 0$) and $\ell \mid n$, then for every $\delta > 0$,
$\Delta > 0$, and $t'$ with
$10 \cdot \max(1, \lceil (n / \ell) \cdot 2^\ell / ((\delta / 2) \cdot \Delta \ln 2) \rceil) \cdot
t' \le t / 2$, the block distribution $(Y_1, \dots, Y_{n/\ell}, X)$ has inaccessible
$\delta$-max entropy $(t', \log_2(1/\varepsilon) - \log_2(2/\delta) - \Delta)$. -/
theorem thm_owf_inaccessible_max_entropy {n ℓ t t' : ℕ} {f : BitString n → BitString n}
    {ε δ Δ : ℝ} (hdiv : ℓ ∣ n) (hf : IsOneWayCircuit f t ε)
    (hε : 0 < ε) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (ht' : 10 * max 1 (Nat.ceil (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ /
        ((δ / 2) * Δ * Real.log 2))) * t' ≤ t / 2) :
    HasInaccessibleMaxEntropy (owfBlockDist f hdiv) t' δ
      (Real.logb 2 (1 / ε) - Real.logb 2 (2 / δ) - Δ) := by
  let m := n / ℓ
  have hy : prefixSum (initLen (owfBlockLen m ℓ n)) m le_rfl = n :=
    (prefixSum_initLen_owfBlockLen m ℓ n).trans (Nat.div_mul_cancel hdiv)
  have hw : owfBlockLen m ℓ n (Fin.last m) = n := by simp [owfBlockLen]
  let eY := owfInstCastEquiv hdiv
  let eW := owfWitCastEquiv m ℓ n
  let rel : BitString (prefixSum (initLen (owfBlockLen m ℓ n)) m le_rfl) →
      BitString (owfBlockLen m ℓ n (Fin.last m)) → Prop :=
    fun y w => f (eW.symm w) = eY y
  have hYW_flat : (owfPairDist f hdiv).map
      (fun p => (flattenBlockEquiv (initLen (owfBlockLen m ℓ n)) p.1, p.2)) =
      (PMF.uniformOfFintype (BitString n)).map fun x => (eY.symm (f x), eW x) := by
    unfold owfPairDist; rw [PMF.map_comp]; congr 1; funext x
    simp only [m, eY, eW, Function.comp_apply, Equiv.apply_symm_apply]
  have hYW_supp : ∀ p ∈ (owfPairDist f hdiv).support,
      rel (flattenBlockEquiv (initLen (owfBlockLen m ℓ n)) p.1) p.2 := by
    intro p hp; obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    simp [rel, eY, eW, m]
  have hYW_flat_supp : ∀ p ∈ ((owfPairDist f hdiv).map
      fun p => (flattenBlockEquiv (initLen (owfBlockLen m ℓ n)) p.1, p.2)).support,
      rel p.1 p.2 := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact hYW_supp q hq
  have hHard := isHard_of_cast_owf hy hw f hf
  have hHard' : (SearchProblem.mk rel
      (((owfPairDist f hdiv).map fun p =>
        (flattenBlockEquiv (initLen (owfBlockLen m ℓ n)) p.1, p.2)).map Prod.fst)
      fun y hy' => by
        obtain ⟨⟨y', w⟩, hp, rfl⟩ := (PMF.mem_support_map_iff Prod.fst _ y).mp hy'
        exact ⟨w, hYW_flat_supp (y', w) hp⟩).IsHard t ε :=
    searchProblem_isHard_of_eq hHard rfl (congrArg (PMF.map Prod.fst) hYW_flat)
  have hWit := (thm_witness_kl_hard_ge (t' := t / 2) rel _ hYW_flat_supp hHard' hε (half_pos hδ)
    (by omega)).2
  have hdiv2 : (1 : ℝ) / (δ / 2) = 2 / δ := by field_simp [hδ.ne']
  rw [hdiv2] at hWit
  have hℓ_le : ∀ i : Fin m, owfBlockLen m ℓ n i.castSucc ≤ ℓ := fun i => by
    simp [owfBlockLen, i.2]
  have hNbMin := thm_bkl_hard_min hYW_supp hℓ_le (half_pos hδ).le (half_pos hδ) hΔ hWit ht'
  rw [add_halves] at hNbMin
  exact (thm_nb_inacc (isFlat_owfBlockDist f hdiv) t' δ
    (Real.logb 2 (1 / ε) - Real.logb 2 (2 / δ) - Δ)).1.mp hNbMin

/-- Explicit asymptotic-constant form of **Theorem 4.10, Part 1**, showing
$t' = \Omega(t \cdot \Delta \cdot \ell^2 / (n^2 \cdot 2^\ell))$ (in fact
$\Omega(t \cdot \Delta \cdot \ell / (n \cdot 2^\ell))$). -/
theorem thm_owf_inaccessible_entropy_asymptotic {n ℓ t t' : ℕ} {f : BitString n → BitString n}
    {ε Δ : ℝ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hdiv : ℓ ∣ n) (hf : IsOneWayCircuit f t ε)
    (hε : 0 < ε) (hΔ : 0 < Δ) (hΔ_le : Δ ≤ ((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ / Real.log 2)
    (ht' : (t' : ℝ) ≤ (Real.log 2 / 20) * ((t / 2 : ℕ) : ℝ) * Δ * (ℓ : ℝ) ^ 2 /
      ((n : ℝ) ^ 2 * (2 : ℝ) ^ ℓ)) :
    HasInaccessibleEntropy (owfBlockDist f hdiv) t' (Real.logb 2 (1 / ε) - Δ) := by
  have hℓ_le_n : ℓ ≤ n := Nat.le_of_dvd hn hdiv
  have hm : 1 ≤ n / ℓ := Nat.div_pos hℓ_le_n hℓ
  have hmn : ((n / ℓ : ℕ) : ℝ) * (ℓ : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdiv
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht'_le : (t' : ℝ) ≤ (Real.log 2 / 20) * ((t / 2 : ℕ) : ℝ) * Δ /
      (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) := by
    refine ht'.trans ?_
    have hℓn : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓ_le_n
    have hmul_eq : (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) * (ℓ : ℝ) = (n : ℝ) * (2 : ℝ) ^ ℓ := by
      nlinarith
    have hfrac : (ℓ : ℝ) ^ 2 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ ℓ) ≤
        1 / (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) := by
      have hm_pos : (0 : ℝ) < (n / ℓ : ℕ) := by exact_mod_cast hm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg h2_pos.le (sub_nonneg.mpr hℓn)]
    have hcoeff : 0 ≤ (Real.log 2 / 20) * ((t / 2 : ℕ) : ℝ) * Δ := by positivity
    calc (Real.log 2 / 20) * ((t / 2 : ℕ) : ℝ) * Δ * (ℓ : ℝ) ^ 2 /
          ((n : ℝ) ^ 2 * (2 : ℝ) ^ ℓ)
        = ((Real.log 2 / 20) * ((t / 2 : ℕ) : ℝ) * Δ) *
            ((ℓ : ℝ) ^ 2 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ ℓ)) := by ring
      _ ≤ ((Real.log 2 / 20) * ((t / 2 : ℕ) : ℝ) * Δ) *
            (1 / (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ)) := mul_le_mul_of_nonneg_left hfrac hcoeff
      _ = (Real.log 2 / 20) * ((t / 2 : ℕ) : ℝ) * Δ /
            (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) := by ring
  exact thm_owf_inaccessible_entropy hdiv hf hε hΔ
    (thm_bkl_hard_asymptotic_params hm hΔ hΔ_le ht'_le)

/-- Explicit asymptotic-constant form of **Theorem 4.10, Part 2**, showing
$t' = \Omega(t \cdot \delta \cdot \Delta \cdot \ell^2 / (n^2 \cdot 2^\ell))$. -/
theorem thm_owf_inaccessible_max_entropy_asymptotic {n ℓ t t' : ℕ}
    {f : BitString n → BitString n} {ε δ Δ : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hdiv : ℓ ∣ n) (hf : IsOneWayCircuit f t ε)
    (hε : 0 < ε) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hδΔ_le : (δ / 2) * Δ ≤ ((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ / Real.log 2)
    (ht' : (t' : ℝ) ≤ (Real.log 2 / 40) * ((t / 2 : ℕ) : ℝ) * δ * Δ * (ℓ : ℝ) ^ 2 /
      ((n : ℝ) ^ 2 * (2 : ℝ) ^ ℓ)) :
    HasInaccessibleMaxEntropy (owfBlockDist f hdiv) t' δ
      (Real.logb 2 (1 / ε) - Real.logb 2 (2 / δ) - Δ) := by
  have hℓ_le_n : ℓ ≤ n := Nat.le_of_dvd hn hdiv
  have hm : 1 ≤ n / ℓ := Nat.div_pos hℓ_le_n hℓ
  have hmn : ((n / ℓ : ℕ) : ℝ) * (ℓ : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdiv
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht'_le : (t' : ℝ) ≤ (Real.log 2 / 20) * ((t / 2 : ℕ) : ℝ) * ((δ / 2) * Δ) /
      (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) := by
    refine ht'.trans ?_
    have hℓn : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓ_le_n
    have hmul_eq : (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) * (ℓ : ℝ) = (n : ℝ) * (2 : ℝ) ^ ℓ := by
      nlinarith
    have hfrac : (ℓ : ℝ) ^ 2 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ ℓ) ≤
        1 / (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) := by
      have hm_pos : (0 : ℝ) < (n / ℓ : ℕ) := by exact_mod_cast hm
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg h2_pos.le (sub_nonneg.mpr hℓn)]
    have hcoeff : 0 ≤ (Real.log 2 / 40) * ((t / 2 : ℕ) : ℝ) * δ * Δ := by positivity
    calc (Real.log 2 / 40) * ((t / 2 : ℕ) : ℝ) * δ * Δ * (ℓ : ℝ) ^ 2 /
          ((n : ℝ) ^ 2 * (2 : ℝ) ^ ℓ)
        = ((Real.log 2 / 40) * ((t / 2 : ℕ) : ℝ) * δ * Δ) *
            ((ℓ : ℝ) ^ 2 / ((n : ℝ) ^ 2 * (2 : ℝ) ^ ℓ)) := by ring
      _ ≤ ((Real.log 2 / 40) * ((t / 2 : ℕ) : ℝ) * δ * Δ) *
            (1 / (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ)) := mul_le_mul_of_nonneg_left hfrac hcoeff
      _ = (Real.log 2 / 20) * ((t / 2 : ℕ) : ℝ) * ((δ / 2) * Δ) /
            (((n / ℓ : ℕ) : ℝ) * (2 : ℝ) ^ ℓ) := by ring
  have hparam := thm_bkl_hard_asymptotic_params hm (mul_pos (half_pos hδ) hΔ) hδΔ_le ht'_le
  have hrew : (δ / 2) * Δ * Real.log 2 = ((δ / 2) * Δ) * Real.log 2 := rfl
  exact thm_owf_inaccessible_max_entropy hdiv hf hε hδ hΔ (hrew ▸ hparam)

/-! ### Corollary 4.11 (`sections/ie.tex:538-545`, Theorem 4.2 in [HRVW16]) -/

/-- A function family $f = \{f_n : \{0, 1\}^n \to \{0, 1\}^n\}_{n \in \mathbb{N}}$ is a **strong
one-way function** if for every polynomial exponent $c \in \mathbb{N}$, $f_n$ is
$(n^c, 1/n^c)$-one-way for all sufficiently large $n$. -/
@[expose] def IsStrongOWFFamily (f : ∀ n : ℕ, BitString n → BitString n) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, IsOneWayCircuit (f n) (n ^ c) (1 / (n : ℝ) ^ c)

/-- **Corollary 4.11** (`sections/ie.tex:538-545`, Theorem 4.2 of [HRVW16]):
for any strong one-way function family $f$ and any block-length schedule $\ell(n) = O(\log n)$
dividing $n$, the block decomposition $(f(X)_{1\dots \ell}, \dots, f(X)_{n-\ell+1\dots n}, X)$
achieves super-polynomial time ($n^c$), super-logarithmic inaccessible entropy ($c \log_2 n$), and
negligible-failure ($1 / n^c$) inaccessible max entropy for every $c \in \mathbb{N}$ and all
sufficiently large $n$. -/
theorem cor_strong_owf_inaccessible_entropy
    (f : ∀ n : ℕ, BitString n → BitString n) (hf : IsStrongOWFFamily f)
    (ℓ : ℕ → ℕ) (hℓ_div : ∀ n ≥ 1, ℓ n ∣ n)
    (hℓ_log : ∃ C k : ℕ, 1 ≤ C ∧ ∀ n ≥ 1, (2 : ℝ) ^ (ℓ n) ≤ (C : ℝ) * (n : ℝ) ^ k) :
    ∀ c : ℕ, ∃ N : ℕ, ∀ (n : ℕ) (hn1 : 1 ≤ n), N ≤ n →
      HasInaccessibleEntropy (owfBlockDist (f n) (hℓ_div n hn1)) (n ^ c)
        ((c : ℝ) * Real.logb 2 (n : ℝ)) ∧
        HasInaccessibleMaxEntropy (owfBlockDist (f n) (hℓ_div n hn1)) (n ^ c) (1 / (n : ℝ) ^ c)
          ((c : ℝ) * Real.logb 2 (n : ℝ)) := by
  obtain ⟨C, k, hC, h2ℓ⟩ := hℓ_log
  intro c
  let c₀ : ℕ := 2 * c + k + 5
  obtain ⟨N₀, hN₀⟩ := hf c₀
  let N : ℕ := max (max N₀ 4) (200 * C)
  refine ⟨N, fun n hn1 hn => ?_⟩
  let hdiv : ℓ n ∣ n := hℓ_div n hn1
  have hn_ge_N₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_ge_4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_ge_200C : 200 * C ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : 1 ≤ n := hn1
  have hOWF := hN₀ n hn_ge_N₀
  have hε_pos : 0 < 1 / (n : ℝ) ^ c₀ := by positivity
  have hδ_pos : 0 < 1 / (n : ℝ) ^ c := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogb_n_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_4
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.logb_pow]; simp
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
  have hlog_inv_eps : Real.logb 2 (1 / (1 / (n : ℝ) ^ c₀)) = (c₀ : ℝ) * Real.logb 2 (n : ℝ) := by
    rw [one_div_one_div, Real.logb_pow]
  have hlog_two_div_δ : Real.logb 2 (2 / (1 / (n : ℝ) ^ c)) =
      1 + (c : ℝ) * Real.logb 2 (n : ℝ) := by
    rw [div_eq_mul_inv, one_div, inv_inv, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one one_lt_two, Real.logb_pow]
  have h2ℓ_n : (2 : ℝ) ^ (ℓ n) ≤ (C : ℝ) * (n : ℝ) ^ k := h2ℓ n hn_ge1
  have hm_le_n : ((n / ℓ n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n (ℓ n)
  have hpow_n_ge_1 : (1 : ℝ) ≤ (n : ℝ) ^ c := one_le_pow₀ (by exact_mod_cast hn_ge1)
  have hbound_T2 :
      (10 * max 1 (Nat.ceil (((n / ℓ n : ℕ) : ℝ) * (2 : ℝ) ^ (ℓ n) /
        (((1 / (n : ℝ) ^ c) / 2) * 1 * Real.log 2))) * n ^ c : ℕ) ≤ n ^ c₀ / 2 := by
    set x : ℝ := ((n / ℓ n : ℕ) : ℝ) * (2 : ℝ) ^ (ℓ n) /
      (((1 / (n : ℝ) ^ c) / 2) * 1 * Real.log 2)
    have hx_le : x ≤ 4 * (C : ℝ) * (n : ℝ) ^ (c + k + 1) := by
      dsimp only [x]
      have hden_ge : 1 / (4 * (n : ℝ) ^ c) ≤ ((1 / (n : ℝ) ^ c) / 2) * 1 * Real.log 2 := by
        have hnc : (0 : ℝ) < (n : ℝ) ^ c := by positivity
        rw [div_le_iff₀ (by positivity)]
        have : ((1 / (n : ℝ) ^ c) / 2) * 1 * Real.log 2 * (4 * (n : ℝ) ^ c) = 2 * Real.log 2 := by
          field_simp [hnc.ne']; ring
        linarith
      have hnum_le : ((n / ℓ n : ℕ) : ℝ) * (2 : ℝ) ^ (ℓ n) ≤ (C : ℝ) * (n : ℝ) ^ (k + 1) := by
        calc ((n / ℓ n : ℕ) : ℝ) * (2 : ℝ) ^ (ℓ n)
            ≤ (n : ℝ) * ((C : ℝ) * (n : ℝ) ^ k) :=
              mul_le_mul hm_le_n h2ℓ_n (by positivity) (by positivity)
          _ = (C : ℝ) * (n : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      calc ((n / ℓ n : ℕ) : ℝ) * (2 : ℝ) ^ (ℓ n) /
            (((1 / (n : ℝ) ^ c) / 2) * 1 * Real.log 2)
          ≤ ((C : ℝ) * (n : ℝ) ^ (k + 1)) / (1 / (4 * (n : ℝ) ^ c)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = 4 * (C : ℝ) * (n : ℝ) ^ (c + k + 1) := by
            rw [div_eq_mul_inv, one_div, inv_inv, show c + k + 1 = (k + 1) + c by omega, pow_add]
            ring
    have hT_le : ((max 1 (Nat.ceil x) : ℕ) : ℝ) ≤ 5 * (C : ℝ) * (n : ℝ) ^ (c + k + 1) := by
      have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (c + k + 1) := by
        have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
        have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (c + k + 1) := one_le_pow₀ (by exact_mod_cast hn_ge1)
        nlinarith
      rcases le_total 1 (Nat.ceil x) with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle]; push_cast; linarith
    have hreal : ((10 * max 1 (Nat.ceil x) * n ^ c : ℕ) : ℝ) ≤ ((n ^ c₀ / 2 : ℕ) : ℝ) := by
      have hdiv_ge : (n : ℝ) ^ c₀ / 2 - 1 ≤ ((n ^ c₀ / 2 : ℕ) : ℝ) := by
        have hmod : n ^ c₀ = 2 * (n ^ c₀ / 2) + n ^ c₀ % 2 := (Nat.div_add_mod _ 2).symm
        have hrem : (n ^ c₀ % 2 : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
        have hmodR : (n : ℝ) ^ c₀ = 2 * ((n ^ c₀ / 2 : ℕ) : ℝ) + ((n ^ c₀ % 2 : ℕ) : ℝ) := by
          exact_mod_cast hmod
        have hremR : ((n ^ c₀ % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hrem
        linarith
      have h10T : ((10 * max 1 (Nat.ceil x) * n ^ c : ℕ) : ℝ) ≤
          50 * (C : ℝ) * (n : ℝ) ^ (2 * c + k + 1) := by
        have hcast : ((10 * max 1 (Nat.ceil x) * n ^ c : ℕ) : ℝ) =
            10 * ((max 1 (Nat.ceil x) : ℕ) : ℝ) * (n : ℝ) ^ c := by push_cast; ring
        rw [hcast]
        calc 10 * ((max 1 (Nat.ceil x) : ℕ) : ℝ) * (n : ℝ) ^ c
            ≤ 10 * (5 * (C : ℝ) * (n : ℝ) ^ (c + k + 1)) * (n : ℝ) ^ c := by gcongr
          _ = 50 * (C : ℝ) * (n : ℝ) ^ (2 * c + k + 1) := by
              rw [show 2 * c + k + 1 = (c + k + 1) + c by omega, pow_add]; ring
      have hn4 : (200 * (C : ℝ)) * (n : ℝ) ^ (2 * c + k + 1) ≤ (n : ℝ) ^ c₀ := by
        have h200 : 200 * (C : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_200C
        have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn_ge1)
        calc 200 * (C : ℝ) * (n : ℝ) ^ (2 * c + k + 1)
            ≤ (n : ℝ) * (n : ℝ) ^ (2 * c + k + 1) * (n : ℝ) ^ 3 := by
              have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (2 * c + k + 1) := by positivity
              nlinarith [mul_le_mul_of_nonneg_right h200 hpos]
          _ = (n : ℝ) ^ c₀ := by
              symm
              rw [show c₀ = 1 + (2 * c + k + 1) + 3 by omega, pow_add, pow_add, pow_one]
      have h50 : (1 : ℝ) ≤ 50 * (C : ℝ) * (n : ℝ) ^ (2 * c + k + 1) := by
        have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
        have hp1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * c + k + 1) := one_le_pow₀ (by exact_mod_cast hn_ge1)
        nlinarith
      linarith
    exact_mod_cast hreal
  have hbound_T1 :
      (10 * max 1 (Nat.ceil (((n / ℓ n : ℕ) : ℝ) * (2 : ℝ) ^ (ℓ n) / (1 * Real.log 2))) *
        n ^ c : ℕ) ≤ n ^ c₀ / 2 := by
    refine le_trans ?_ hbound_T2
    gcongr
    have : (1 : ℝ) / (n : ℝ) ^ c ≤ 1 := div_le_one_of_le₀ hpow_n_ge_1 (by positivity)
    linarith
  have h1 := thm_owf_inaccessible_entropy hdiv hOWF hε_pos zero_lt_one hbound_T1
  have h2 := thm_owf_inaccessible_max_entropy hdiv hOWF hε_pos hδ_pos zero_lt_one hbound_T2
  constructor
  · intro G hGsupp hGcost
    have hlt := h1 G hGsupp hGcost
    rw [hlog_inv_eps] at hlt
    have hc₀_ge : (c : ℝ) * Real.logb 2 (n : ℝ) ≤ (c₀ : ℝ) * Real.logb 2 (n : ℝ) - 1 := by
      have hc_diff : (1 : ℝ) ≤ (c₀ : ℝ) - (c : ℝ) := by
        have : c + 1 ≤ c₀ := by omega
        have hR : (c : ℝ) + 1 ≤ (c₀ : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    linarith
  · intro G hGsupp hGcost
    have hlt := h2 G hGsupp hGcost
    rw [hlog_inv_eps, hlog_two_div_δ] at hlt
    have hsub : (c : ℝ) * Real.logb 2 (n : ℝ) ≤
        (c₀ : ℝ) * Real.logb 2 (n : ℝ) - (1 + (c : ℝ) * Real.logb 2 (n : ℝ)) - 1 := by
      have hc_diff : (1 : ℝ) ≤ (c₀ : ℝ) - 2 * (c : ℝ) := by
        have : 2 * c + 1 ≤ c₀ := by omega
        have hR : 2 * (c : ℝ) + 1 ≤ (c₀ : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hmono : ((PMF.uniformOfFintype (BlockTuple G.randLen)).toOuterMeasure
        { r | (∑ i : Fin (n / ℓ n + 1),
            (surprisal (conditionalSnd (blockStepPMF (owfBlockDist (f n) hdiv) i)
                (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))) (G.eval r i) -
              surprisal (conditionalSnd (G.randPrefixStepPMF i)
                (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) (G.eval r i))) ≤
          (c : ℝ) * Real.logb 2 (n : ℝ) }).toReal ≤
        ((PMF.uniformOfFintype (BlockTuple G.randLen)).toOuterMeasure
        { r | (∑ i : Fin (n / ℓ n + 1),
            (surprisal (conditionalSnd (blockStepPMF (owfBlockDist (f n) hdiv) i)
                (takePrefix i.1 (Nat.le_of_succ_le i.2) (G.eval r))) (G.eval r i) -
              surprisal (conditionalSnd (G.randPrefixStepPMF i)
                (takePrefix i.1 (Nat.le_of_succ_le i.2) r)) (G.eval r i))) ≤
          (c₀ : ℝ) * Real.logb 2 (n : ℝ) - (1 + (c : ℝ) * Real.logb 2 (n : ℝ)) - 1 }).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((PMF.uniformOfFintype (BlockTuple G.randLen)).toOuterMeasure.mono
          fun _ hr => le_trans hr hsub)
    exact lt_of_le_of_lt hmono hlt

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- One-gate De Morgan circuit outputting the constant bit `b` on all `outLen` output wires. -/
private def constBitCircuit (b : Bool) (inLen outLen : ℕ) :
    Circuit Boolean.signature inLen outLen where
  size := 1
  program := .gate .empty ⟨Boolean.Op.const b, Fin.elim0⟩
  outputs := fun _ => .gate 0

private theorem eval_constBitCircuit (b : Bool) (inLen outLen : ℕ) (x : BitString inLen) :
    (constBitCircuit b inLen outLen).eval Boolean.interpretation x = fun _ => b := by
  funext k
  exact Program.eval_gate_last .empty ⟨Boolean.Op.const b, Fin.elim0⟩ Boolean.interpretation x

/-- Unconditional non-degenerate joint-hypothesis witness on $n = 2$ bits ($\ell = 1$, $m = 2$,
3 blocks, $t = 20000$, $t' = 50$) showing that all hypotheses of Theorem 4.10, Theorem 4.9, and
Theorem 4.7 are jointly inhabited, and that a concrete online block generator of cost $\le t'$
consistent with `owfBlockDist id` actually exists (so the universal quantifiers over generators
are non-vacuous). -/
theorem nonvacuity_owf_inaccessible_entropy :
    let hdiv : (1 : ℕ) ∣ 2 := one_dvd 2
    let f : BitString 2 → BitString 2 := id
    IsOneWayCircuit f 20000 1 ∧
      HasInaccessibleEntropy (owfBlockDist f hdiv) 50 (Real.logb 2 (1 / (1 : ℝ)) - 1) ∧
      HasInaccessibleMaxEntropy (owfBlockDist f hdiv) 50 1
        (Real.logb 2 (1 / (1 : ℝ)) - Real.logb 2 (2 / (1 : ℝ)) - 1) ∧
      ∃ G : OnlineBlockGen (2 / 1 + 1) (owfBlockLen (2 / 1) 1 2),
        G.outputPMF.support ⊆ (owfBlockDist f hdiv).support ∧ G.cost ≤ 50 := by
  intro hdiv f
  have hOWF : IsOneWayCircuit f 20000 1 := fun A _ => toReal_apply_le_one _ true
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  have hT1 : 10 * max 1 (Nat.ceil (((2 / 1 : ℕ) : ℝ) * (2 : ℝ) ^ 1 / (1 * Real.log 2))) * 50 ≤
      20000 / 2 := by
    have hle : ((2 / 1 : ℕ) : ℝ) * (2 : ℝ) ^ 1 / (1 * Real.log 2) ≤ 8 := by
      rw [div_le_iff₀ (by linarith)]; norm_num; linarith
    have hc : Nat.ceil (((2 / 1 : ℕ) : ℝ) * (2 : ℝ) ^ 1 / (1 * Real.log 2)) ≤ 8 :=
      Nat.ceil_le.mpr (by exact_mod_cast hle)
    omega
  have hT2 : 10 * max 1 (Nat.ceil (((2 / 1 : ℕ) : ℝ) * (2 : ℝ) ^ 1 /
      (((1 : ℝ) / 2) * 1 * Real.log 2))) * 50 ≤ 20000 / 2 := by
    have hle : ((2 / 1 : ℕ) : ℝ) * (2 : ℝ) ^ 1 / (((1 : ℝ) / 2) * 1 * Real.log 2) ≤ 16 := by
      rw [div_le_iff₀ (by linarith)]; norm_num; linarith
    have hc : Nat.ceil (((2 / 1 : ℕ) : ℝ) * (2 : ℝ) ^ 1 /
        (((1 : ℝ) / 2) * 1 * Real.log 2)) ≤ 16 :=
      Nat.ceil_le.mpr (by exact_mod_cast hle)
    omega
  refine ⟨hOWF,
    thm_owf_inaccessible_entropy hdiv hOWF zero_lt_one zero_lt_one hT1,
    thm_owf_inaccessible_max_entropy hdiv hOWF zero_lt_one zero_lt_one zero_lt_one hT2, ?_⟩
  -- Explicit constant-zero 3-block online generator supported on `(0, 0, 00)` in `owfBlockDist id`.
  let G : OnlineBlockGen (2 / 1 + 1) (owfBlockLen (2 / 1) 1 2) :=
    { randLen := fun _ => 0
      blockCircuit := fun i => constBitCircuit false _ (owfBlockLen (2 / 1) 1 2 i) }
  refine ⟨G, ?_, ?_⟩
  · intro y hy
    obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    unfold owfBlockDist owfPairDist
    rw [PMF.map_comp]
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨fun _ => false, mem_support_uniformOfFintype _, ?_⟩
    have hflat0 : (flattenBlockEquiv (initLen (owfBlockLen (2 / 1) 1 2))).symm
        ((owfInstCastEquiv hdiv).symm (f fun _ => false)) = fun _ _ => false := by
      rw [Equiv.symm_apply_eq]
      have hpref : ∀ (k : ℕ) (hk : k ≤ 2 / 1),
          flattenPrefixEquiv (initLen (owfBlockLen (2 / 1) 1 2)) k hk
            (takePrefix k hk fun _ _ => false) = fun _ => false := by
        intro k
        induction k with
        | zero => intro _; funext j; exact j.elim0
        | succ k ih =>
          intro hk
          funext p
          rw [flattenPrefixEquiv_succ_apply]
          induction p using Fin.addCases with
          | left p₁ =>
            rw [Fin.append_left]
            exact congrFun (ih (Nat.le_of_succ_le hk)) p₁
          | right p₂ => rw [Fin.append_right]; rfl
      exact (hpref (2 / 1) le_rfl).symm
    have hwit0 : owfWitCastEquiv (2 / 1) 1 2 (fun _ => false) = fun _ => false := rfl
    change (splitLastBlockEquiv (owfBlockLen (2 / 1) 1 2)).symm
      ((flattenBlockEquiv (initLen (owfBlockLen (2 / 1) 1 2))).symm
        ((owfInstCastEquiv hdiv).symm (f fun _ => false)),
        owfWitCastEquiv (2 / 1) 1 2 (fun _ => false)) = G.eval r
    rw [hflat0, hwit0]
    funext i
    have hGev : G.eval r i = fun _ => false := eval_constBitCircuit false _ _ _
    rw [hGev]
    induction i using Fin.lastCases with
    | last =>
      change Fin.lastCases (fun _ => false) (fun _ _ => false) (Fin.last (2 / 1)) = fun _ => false
      exact Fin.lastCases_last
    | cast j =>
      change Fin.lastCases (motive := fun i => BitString (owfBlockLen (2 / 1) 1 2 i))
          (fun _ => false) (fun _ _ => false) j.castSucc = fun _ => false
      exact Fin.lastCases_castSucc (motive := fun i => BitString (owfBlockLen (2 / 1) 1 2 i)) j
  · rw [OnlineBlockGen.cost_eq]
    simp [G, constBitCircuit, owfBlockLen, Fin.sum_univ_three]

/-- Unconditional non-degenerate joint-hypothesis witness on $n = 2$ bits showing that Theorem 3.4,
Theorem 3.8, and Theorem 4.3 are jointly inhabited with genuine non-trivial circuits and
generators of cost $\le t'$. -/
theorem nonvacuity_search_hardness_and_nb_hire :
    let P := owfSearchProblem (id : BitString 2 → BitString 2)
    let YW : PMF (BitString 2 × BitString 2) :=
      (PMF.uniformOfFintype (BitString 2)).map fun x => (x, x)
    HasKLHardness P 50 (Real.logb 2 (1 / (1 : ℝ))) ∧
      HasWitnessKLHardness (owfRel (id : BitString 2 → BitString 2)) YW 50
        (Real.logb 2 (1 / (1 : ℝ))) ∧
      ∃ (G : TwoBlockGen 2 2) (S : RandOptCircuit 2 G.randLen),
        G.SupportedOn P.rel ∧ G.cost ≤ 50 ∧ S.cost ≤ 50 := by
  intro P YW
  have hOWF : IsOneWayCircuit (id : BitString 2 → BitString 2) 100 1 :=
    fun A _ => toReal_apply_le_one _ true
  have hHard : P.IsHard 100 1 := owfSearchProblem_isHard_of_isOneWay hOWF
  have hYW_supp : ∀ p ∈ YW.support, owfRel (id : BitString 2 → BitString 2) p.1 p.2 := by
    intro p hp; obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp; rfl
  have hHard' : (SearchProblem.mk (owfRel (id : BitString 2 → BitString 2))
      (YW.map Prod.fst) fun y hy => by
        obtain ⟨⟨y', w⟩, hp, rfl⟩ := (PMF.mem_support_map_iff Prod.fst YW y).mp hy
        exact ⟨w, hYW_supp (y', w) hp⟩).IsHard 100 1 :=
    searchProblem_isHard_of_eq hHard rfl
      (by dsimp only [P, YW]; rw [owfSearchProblem_instDist, PMF.map_comp]; rfl)
  refine ⟨(thm_kl_hard_ge hHard zero_lt_one zero_lt_one (by omega)).1,
    (thm_witness_kl_hard_ge _ YW hYW_supp hHard' zero_lt_one zero_lt_one (by omega)).1, ?_⟩
  let G : TwoBlockGen 2 2 :=
    { randLen := 2
      instCircuit := Circuit.id Boolean.signature 2
      witCircuit := RandCircuit.id 2 }
  let S : RandOptCircuit 2 2 :=
    RandCircuit.ofCircuit ((constBitCircuit true 2 1).append (Circuit.id Boolean.signature 2))
  refine ⟨G, S, ?_, ?_, ?_⟩
  · intro r w hw
    change w ∈ ((RandCircuit.id 2).evalPMF r).support at hw
    rw [RandCircuit.evalPMF_id, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    rfl
  · rw [TwoBlockGen.cost_eq]; simp [G, RandCircuit.cost_id]
  · simp [S, G, RandCircuit.cost_ofCircuit, constBitCircuit]

end Papers.arxiv_1902_11202
