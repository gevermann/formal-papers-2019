module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Laure Ehresmann, Manuel Lafond, Lata
   Narayanan, Jaroslav Opatrny, "Distributed Pattern Formation in a Ring", arXiv:1905.08856,
   https://arxiv.org/abs/1905.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1905_08856.TwoColourTermination
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Termination Time Analysis and Lower Bound (Section 2.2)

Formalizes the sharp termination-time analysis of Algorithm 2 from
Section 2.2, including the partition $B_1, \ldots, B_L$ into groups of
size $n_b^*$, $(t)$-cooperativeness, Lemma 2.7, Theorem 2.2, and both the $3k + 4$ upper bound
and $\Omega(k)$ agent-model lower
bound of Corollary 2.2.

## Main definitions

- `blueGroup`: 1-indexed group $l \in \{1, \ldots, L\}$ containing the `i`-th blue agent.
- `blueGroupCount`: number of groups $L = \lceil N_b / n_b^* \rceil$.
- `IsCooperative`: $(t)$-cooperativeness of blue agent `b_i` along an Algorithm 2 run.
- `runMoves`: execution of an arbitrary finite sequence of agent-model permutations.
- `halfRedHalfBlueConfig`: adversarial initial configuration for Corollary 2.2.

## Main results

- `cappedRoundPerm_bluePosAt`: order-preserving trajectory tracking for individual blue agents.
- `lemma_cooperative`: Lemma 2.7, every blue agent in $B_l$
  is $(2l + 2)$-cooperative.
- `theorem_time_bound`: Theorem 2.2, termination in at most
  $2 N_b / n_b^* + k + 4$ steps for all valid configurations and even $k > 0$.
- `corollary_homogeneous_upper`: Corollary 2.2 upper bound $3k + 4$.
- `corollary_homogeneous_lower`: Corollary 2.2 lower bound $T \ge k / 8$
  for any algorithm in the collision-free local-move agent model.
-/

public section

namespace Papers.arxiv_1905_08856

/-! ### Blue-agent trajectory tracking and in-block rank -/

private theorem strictMono_fin_eq_id {N : ℕ} {f : Fin N → Fin N} (hf : StrictMono f)
    (i : Fin N) : f i = i := by
  have hge : ∀ n : ℕ, ∀ (j : Fin N), j.val = n → n ≤ (f j).val := by
    intro n
    induction n with
    | zero => intro _ _; omega
    | succ n ih =>
      intro j hj
      have hj' : n < N := by omega
      have h1 := ih ⟨n, hj'⟩ rfl
      have hlt : (⟨n, hj'⟩ : Fin N) < j := by change n < j.val; omega
      have h2 := hf hlt
      have : (f ⟨n, hj'⟩).val < (f j).val := h2
      omega
  have hle : ∀ d : ℕ, ∀ (j : Fin N), j.val + 1 + d = N → (f j).val ≤ j.val := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have := (f j).isLt
      omega
    | succ d ih =>
      intro j hj
      have hj' : j.val + 1 < N := by omega
      have h1 := ih ⟨j.val + 1, hj'⟩ (by dsimp only; omega)
      dsimp only at h1
      have hlt : j < ⟨j.val + 1, hj'⟩ := by change j.val < j.val + 1; omega
      have h2 : (f j).val < (f ⟨j.val + 1, hj'⟩).val := hf hlt
      omega
  exact Fin.ext (le_antisymm (hle (N - (i.val + 1)) i (by omega)) (hge i.val i rfl))

/-- When block `k - 1` has no blue deficit, `cappedRoundPerm` maps the `i`-th blue agent of `C`
exactly to the `i`-th blue agent of `cappedStep cap nb hnb r C`. -/
theorem cappedRoundPerm_bluePosAt {k p : ℕ} (hk : 0 < k) (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hlast : nb ⟨k - 1, by omega⟩ ≤ blueCount (C ⟨k - 1, by omega⟩))
    (i : Fin (totalBlue C)) :
    cappedRoundPerm cap nb hnb r C (bluePosAt C i) =
      bluePosAt (cappedStep cap nb hnb r C)
        (i.cast (totalBlue_cappedStep cap nb hnb r C).symm) := by
  set C' := cappedStep cap nb hnb r C
  set π := cappedRoundPerm cap nb hnb r C
  have htot : totalBlue C' = totalBlue C := totalBlue_cappedStep cap nb hnb r C
  have himg_blue : ∀ m : Fin (totalBlue C), C' (π (bluePosAt C m)).1 (π (bluePosAt C m)).2 =
      TwoColour.blue := by
    intro m
    have h1 : C' = applyPerm π C := cappedStep_eq_applyPerm cap nb hnb r C
    rw [h1, applyPerm_apply, Equiv.symm_apply_apply]
    exact bluePosAt_is_blue C m
  have hex : ∀ m : Fin (totalBlue C),
      ∃ j : Fin (totalBlue C), bluePosAt C' (j.cast htot.symm) = π (bluePosAt C m) := by
    intro m
    obtain ⟨j', hj', _⟩ := bluePosAt_bijective_blue C' (π (bluePosAt C m)) (himg_blue m)
    exact ⟨j'.cast htot, by simpa using hj'⟩
  choose f hf using hex
  have hmono : StrictMono f := by
    intro a b hab
    have hlt1 : ringIdx (bluePosAt C a) < ringIdx (bluePosAt C b) :=
      bluePosAt_strictMono_ringIdx C hab
    have hlt2 : ringIdx (π (bluePosAt C a)) < ringIdx (π (bluePosAt C b)) :=
      cappedRoundPerm_blue_strictMono_linear hk cap nb hnb r C hlast
        (bluePosAt_is_blue C a) (bluePosAt_is_blue C b) hlt1
    rw [← hf a, ← hf b] at hlt2
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · rw [heq] at hlt2; omega
    · have hlt3 : ringIdx (bluePosAt C' ((f b).cast htot.symm)) <
          ringIdx (bluePosAt C' ((f a).cast htot.symm)) :=
        bluePosAt_strictMono_ringIdx C' hgt
      omega
  have hfi : f i = i := strictMono_fin_eq_id hmono i
  have hspec := hf i
  rw [hfi] at hspec
  exact hspec.symm

theorem blueBlockAt_cappedStep_eq {k p : ℕ} (hk : 0 < k) (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hlast : nb ⟨k - 1, by omega⟩ ≤ blueCount (C ⟨k - 1, by omega⟩))
    (i : Fin (totalBlue C)) :
    blueBlockAt (cappedStep cap nb hnb r C)
        (i.cast (totalBlue_cappedStep cap nb hnb r C).symm) =
      (cappedRoundPerm cap nb hnb r C (bluePosAt C i)).1 := by
  rw [blueBlockAt_eq_fst, cappedRoundPerm_bluePosAt hk cap nb hnb r C hlast i]

theorem blueBlockAt_cappedStep_step {k p : ℕ} (hk : 0 < k) (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hlast : nb ⟨k - 1, by omega⟩ ≤ blueCount (C ⟨k - 1, by omega⟩))
    (i : Fin (totalBlue C)) :
    blueBlockAt (cappedStep cap nb hnb r C)
        (i.cast (totalBlue_cappedStep cap nb hnb r C).symm) = blueBlockAt C i ∨
      (0 < (blueBlockAt C i).val ∧
        (blueBlockAt (cappedStep cap nb hnb r C)
          (i.cast (totalBlue_cappedStep cap nb hnb r C).symm)).val + 1 =
            (blueBlockAt C i).val) := by
  rw [blueBlockAt_cappedStep_eq hk cap nb hnb r C hlast i, blueBlockAt_eq_fst]
  exact cappedRoundPerm_blue_block_step hk cap nb hnb r C hlast (bluePosAt_is_blue C i)

theorem blueBlockAt_cappedStep_le {k p : ℕ} (hk : 0 < k) (cap : ℕ) (nb : Fin k → ℕ)
    (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hlast : nb ⟨k - 1, by omega⟩ ≤ blueCount (C ⟨k - 1, by omega⟩))
    (i : Fin (totalBlue C)) :
    (blueBlockAt (cappedStep cap nb hnb r C)
        (i.cast (totalBlue_cappedStep cap nb hnb r C).symm)).val ≤
      (blueBlockAt C i).val := by
  rcases blueBlockAt_cappedStep_step hk cap nb hnb r C hlast i with heq | ⟨_, hdec⟩
  · rw [heq]
  · omega

/-- The 0-indexed rank of blue agent `b_i` within its block `a = blueBlockAt C i` equals the
number of blue agents `m < i` currently located in block `a`. -/
theorem blueRankInBlock_eq {k p : ℕ} (C : Config k p TwoColour) (i : Fin (totalBlue C)) :
    rankBefore (fun s ↦ C (blueBlockAt C i) s == TwoColour.blue) (bluePosAt C i).2 =
      (Finset.univ.filter fun m : Fin (totalBlue C) ↦
        blueBlockAt C m = blueBlockAt C i ∧ m < i).card := by
  rw [rankBefore_eq_card]
  symm
  refine Finset.card_bij (fun m _ ↦ (bluePosAt C m).2) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    have hlt_ring := bluePosAt_strictMono_ringIdx C hm.2
    rw [ringIdx_lt_iff] at hlt_ring
    have hblk : (bluePosAt C m).1 = (bluePosAt C i).1 := by
      rw [← blueBlockAt_eq_fst, ← blueBlockAt_eq_fst]; exact hm.1
    have hlt_pos : (bluePosAt C m).2 < (bluePosAt C i).2 := by
      rcases hlt_ring with hbad | ⟨_, hs⟩
      · rw [hblk] at hbad; omega
      · exact hs
    refine ⟨?_, hlt_pos⟩
    have hblue := bluePosAt_is_blue C m
    rw [blueBlockAt_eq_fst, ← hblk, hblue]
    rfl
  · intro m₁ hm₁ m₂ hm₂ hpos2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
    have hblk12 : (bluePosAt C m₁).1 = (bluePosAt C m₂).1 := by
      rw [← blueBlockAt_eq_fst, ← blueBlockAt_eq_fst]; exact hm₁.1.trans hm₂.1.symm
    have hpos : bluePosAt C m₁ = bluePosAt C m₂ := Prod.ext hblk12 hpos2
    obtain ⟨m₀, _, huniq⟩ := bluePosAt_bijective_blue C (bluePosAt C m₁) (bluePosAt_is_blue C m₁)
    exact (huniq m₁ rfl).trans (huniq m₂ hpos.symm).symm
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hs
    obtain ⟨m, hm, _⟩ := bluePosAt_bijective_blue C (blueBlockAt C i, s) hs.1
    refine ⟨m, ?_, by rw [hm]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hblk : blueBlockAt C m = blueBlockAt C i := by rw [blueBlockAt_eq_fst, hm]
    refine ⟨hblk, ?_⟩
    have hring : ringIdx (bluePosAt C m) < ringIdx (bluePosAt C i) := by
      rw [hm, ringIdx_lt_iff]
      exact Or.inr ⟨blueBlockAt_eq_fst C i, hs.2⟩
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · omega
    · have := bluePosAt_strictMono_ringIdx C hgt; omega

private theorem blueBlockAt_congr {k p : ℕ} {C₁ C₂ : Config k p TwoColour}
    (hC : C₁ = C₂) {i₁ : Fin (totalBlue C₁)} {i₂ : Fin (totalBlue C₂)}
    (hi : i₁.val = i₂.val) :
    blueBlockAt C₁ i₁ = blueBlockAt C₂ i₂ := by
  subst hC
  exact congrArg (blueBlockAt C₁) (Fin.ext hi)

/-! ### Even-`k` window parity and one-step movement criteria -/

private theorem relOffset_succ_mod_two {k : ℕ} (hk : 0 < k) (heven : Even k)
    (r : ℕ) (j : Fin k) :
    relOffset (r + 1) j % 2 = (relOffset r j + 1) % 2 := by
  obtain ⟨m, hm⟩ := heven
  have h2dvd : 2 ∣ k := ⟨m, by omega⟩
  rw [relOffset_eq_mod, relOffset_eq_mod, Nat.mod_mod_of_dvd _ h2dvd]
  have hmod_r : (j.val + k - r % k) % k % 2 = (j.val + k - r % k) % 2 :=
    Nat.mod_mod_of_dvd _ h2dvd
  have hlt1 : r % k < k := Nat.mod_lt r hk
  have hr1 : (r + 1) % k = if r % k + 1 < k then r % k + 1 else 0 := by
    by_cases h : r % k + 1 < k
    · simp only [h, ↓reduceIte]
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
      exact Nat.mod_eq_of_lt h
    · simp only [h, ↓reduceIte]
      have heq : r % k + 1 = k := by omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), heq, Nat.mod_self]
  rw [hr1]
  split_ifs <;> omega

private theorem isActiveLeft_even_iff {k : ℕ} (heven : Even k) (r : ℕ) (j : Fin k) :
    IsActiveLeft k r j ↔ relOffset r j % 2 = 0 := by
  obtain ⟨m, hm⟩ := heven
  have h2k : 2 * (k / 2) = k := by omega
  rw [isActiveLeft_iff, h2k]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨relOffset_lt r j, h⟩⟩

private theorem relOffset_prevBlock_mod_two {k : ℕ} (heven : Even k)
    (r : ℕ) (j : Fin k) :
    relOffset r (prevBlock j) % 2 = (relOffset r j + 1) % 2 := by
  obtain ⟨m, hm⟩ := heven
  have h2dvd : 2 ∣ k := ⟨m, by omega⟩
  have hnext := relOffset_nextBlock r (prevBlock j)
  rw [nextBlock_prevBlock] at hnext
  have hmod : relOffset r j % 2 = (relOffset r (prevBlock j) + 1) % 2 := by
    rw [hnext, Nat.mod_mod_of_dvd _ h2dvd]
  omega

private theorem isActiveLeft_even_prevBlock_iff {k : ℕ} (heven : Even k)
    (r : ℕ) (j : Fin k) :
    IsActiveLeft k r (prevBlock j) ↔ ¬ IsActiveLeft k r j := by
  rw [isActiveLeft_even_iff heven, isActiveLeft_even_iff heven,
    relOffset_prevBlock_mod_two heven]
  omega

private theorem isActiveLeft_even_succ_iff {k : ℕ} (hk : 0 < k) (heven : Even k)
    (r : ℕ) (j : Fin k) :
    IsActiveLeft k (r + 1) j ↔ ¬ IsActiveLeft k r j := by
  rw [isActiveLeft_even_iff heven, isActiveLeft_even_iff heven,
    relOffset_succ_mod_two hk heven]
  omega

private theorem blueBlockAt_cappedStep_stay_of_activeLeft {k p : ℕ} (hk : 0 < k)
    (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hlast : nb ⟨k - 1, by omega⟩ ≤ blueCount (C ⟨k - 1, by omega⟩))
    (i : Fin (totalBlue C)) (hact : IsActiveLeft k r (blueBlockAt C i)) :
    blueBlockAt (cappedStep cap nb hnb r C)
        (i.cast (totalBlue_cappedStep cap nb hnb r C).symm) = blueBlockAt C i := by
  rw [blueBlockAt_cappedStep_eq hk cap nb hnb r C hlast i]
  obtain ⟨hlt, heven⟩ := (isActiveLeft_iff (blueBlockAt C i)).mp hact
  set m : Fin (k / 2) := ⟨relOffset r (blueBlockAt C i) / 2, by omega⟩
  have hL : windowLeft r m = blueBlockAt C i := windowLeft_eq_of_relOffset r hlt heven
  have hpos_eq : bluePosAt C i = (windowLeft r m, (bluePosAt C i).2) :=
    Prod.ext (by rw [← blueBlockAt_eq_fst, hL]) rfl
  rw [hpos_eq, cappedRoundPerm_windowLeft]
  dsimp only
  have hblue : C (windowLeft r m) (bluePosAt C i).2 = TwoColour.blue := by
    rw [hL, blueBlockAt_eq_fst]
    exact bluePosAt_is_blue C i
  have hf := cappedWindowPerm_blue_false cap (nb (windowLeft r m)) (hnb (windowLeft r m))
    (C (windowLeft r m)) (C (windowRight r m)) hblue
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte, hL]

private theorem min_le_rank_of_stay_activePrev {k p : ℕ} (hk : 0 < k)
    (cap : ℕ) (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p) (r : ℕ) (C : Config k p TwoColour)
    (hlast : nb ⟨k - 1, by omega⟩ ≤ blueCount (C ⟨k - 1, by omega⟩))
    (i : Fin (totalBlue C)) (hpos_blk : 0 < (blueBlockAt C i).val)
    (hact : IsActiveLeft k r ⟨(blueBlockAt C i).val - 1, by omega⟩)
    (hstay : blueBlockAt (cappedStep cap nb hnb r C)
        (i.cast (totalBlue_cappedStep cap nb hnb r C).symm) = blueBlockAt C i) :
    min cap (nb ⟨(blueBlockAt C i).val - 1, by omega⟩ -
        blueCount (C ⟨(blueBlockAt C i).val - 1, by omega⟩)) ≤
      (Finset.univ.filter fun m : Fin (totalBlue C) ↦
        blueBlockAt C m = blueBlockAt C i ∧ m < i).card := by
  set a := blueBlockAt C i
  set ap : Fin k := ⟨a.val - 1, by omega⟩
  set s := (Finset.univ.filter fun m : Fin (totalBlue C) ↦ blueBlockAt C m = a ∧ m < i).card
  obtain ⟨hlt, heven⟩ := (isActiveLeft_iff ap).mp hact
  set m : Fin (k / 2) := ⟨relOffset r ap / 2, by omega⟩
  have hL : windowLeft r m = ap := windowLeft_eq_of_relOffset r hlt heven
  have hnext : nextBlock ap = a := by
    ext; rw [nextBlock_val]; dsimp only [ap]
    have ha := a.isLt
    rw [show a.val - 1 + 1 = a.val by omega, Nat.mod_eq_of_lt ha]
  have hR : windowRight r m = a := by rw [windowRight_eq_nextBlock, hL, hnext]
  have hrank_eq : rankBefore (fun q ↦ C a q == TwoColour.blue) (bluePosAt C i).2 = s :=
    blueRankInBlock_eq C i
  have hrank_ge : transferAmount cap (nb ap) (C ap) (C a) ≤ s := by
    by_contra hlt_tr
    have hlt' : rankBefore (fun q ↦ C (windowRight r m) q == TwoColour.blue) (bluePosAt C i).2 <
        transferAmount cap (nb (windowLeft r m)) (C (windowLeft r m)) (C (windowRight r m)) := by
      rw [hL, hR, hrank_eq]; omega
    have hblue : C (windowRight r m) (bluePosAt C i).2 = TwoColour.blue := by
      rw [hR]; simp only [a, blueBlockAt_eq_fst]; exact bluePosAt_is_blue C i
    have hmv := (cappedWindowPerm_blue_true_of_rank_lt cap (nb (windowLeft r m))
      (hnb (windowLeft r m)) (C (windowLeft r m)) (C (windowRight r m)) hblue hlt').1
    have hblk := blueBlockAt_cappedStep_eq hk cap nb hnb r C hlast i
    rw [hstay] at hblk
    have hpos_eq : bluePosAt C i = (windowRight r m, (bluePosAt C i).2) :=
      Prod.ext (by rw [← blueBlockAt_eq_fst, hR]) rfl
    rw [hpos_eq, cappedRoundPerm_windowRight] at hblk
    dsimp only at hblk
    rw [hmv] at hblk
    simp only [Bool.false_eq_true, ↓reduceIte, hL] at hblk
    have hval := congrArg Fin.val hblk
    dsimp only [ap] at hval
    omega
  have hs_lt : s < blueCount (C a) := by
    rw [← card_blueBlockAt_eq C a]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1
    · intro heq
      have hi_mem : i ∈ Finset.univ.filter fun m : Fin (totalBlue C) ↦ blueBlockAt C m = a := by
        simp [a]
      rw [← heq] at hi_mem
      simp at hi_mem
  by_cases hdef : blueCount (C ap) < nb ap
  · rw [transferAmount_of_lt cap (nb ap) (C ap) (C a) hdef] at hrank_ge
    omega
  · have : nb ap - blueCount (C ap) = 0 := by omega
    omega

/-! ### Blue-agent groups $B_1, \ldots, B_L$ and Lemma 2.7 -/

/-- 1-indexed group $l \in \{1, \ldots, L\}$ of the `i`-th blue agent (0-indexed `i`),
corresponding to $B_l = \{b_{(l-1)n_b^* + 1}, \ldots, b_{l n_b^*}\}$ in Section 2.2. -/
def blueGroup {k : ℕ} (nb : Fin k → ℕ) (i : ℕ) : ℕ :=
  i / minBlueReq nb + 1

/-- Number of blue-agent groups $L = \lceil N_b / n_b^* \rceil$ in Section 2.2. -/
def blueGroupCount {k p : ℕ} (nb : Fin k → ℕ) (C : Config k p TwoColour) : ℕ :=
  (totalBlue C + minBlueReq nb - 1) / minBlueReq nb

theorem blueGroup_pos {k : ℕ} (nb : Fin k → ℕ) (i : ℕ) : 0 < blueGroup nb i := by
  unfold blueGroup; exact Nat.succ_pos _

theorem blueGroup_mono {k : ℕ} (nb : Fin k → ℕ) {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂) :
    blueGroup nb i₁ ≤ blueGroup nb i₂ := by
  unfold blueGroup
  exact Nat.add_le_add_right (Nat.div_le_div_right hle) 1

theorem blueGroup_le_count {k p : ℕ} {nb : Fin k → ℕ} (hmin : 0 < minBlueReq nb)
    (C : Config k p TwoColour) (i : Fin (totalBlue C)) :
    blueGroup nb i.val ≤ blueGroupCount nb C := by
  unfold blueGroup blueGroupCount
  have hi : i.val + 1 ≤ totalBlue C := i.isLt
  have h1 : i.val / minBlueReq nb + 1 = (i.val + minBlueReq nb) / minBlueReq nb := by
    rw [Nat.add_div_right _ hmin]
  rw [h1]
  exact Nat.div_le_div_right (by omega)

theorem card_blueGroup_le {k p : ℕ} {nb : Fin k → ℕ} (hmin : 0 < minBlueReq nb)
    (C : Config k p TwoColour) (l : ℕ) :
    (Finset.univ.filter fun m : Fin (totalBlue C) ↦ blueGroup nb m.val = l).card ≤
      minBlueReq nb := by
  have hle : (Finset.univ.filter fun m : Fin (totalBlue C) ↦ blueGroup nb m.val = l).card ≤
      (Finset.range (minBlueReq nb)).card := by
    refine Finset.card_le_card_of_injOn (fun m ↦ m.val % minBlueReq nb) ?_ ?_
    · intro m _
      exact Finset.mem_range.mpr (Nat.mod_lt m.val hmin)
    · intro m₁ hm₁ m₂ hm₂ hmod
      dsimp only at hmod
      have h1 : blueGroup nb m₁.val = l := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
      have h2 : blueGroup nb m₂.val = l := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
      unfold blueGroup at h1 h2
      have hdiv : m₁.val / minBlueReq nb = m₂.val / minBlueReq nb := by omega
      apply Fin.ext
      have hd1 := Nat.div_add_mod m₁.val (minBlueReq nb)
      have hd2 := Nat.div_add_mod m₂.val (minBlueReq nb)
      rw [hdiv, hmod] at hd1
      omega
  simpa using hle

private theorem hasNonNegSuffix_algo2RunFrom {k p : ℕ} {hk : 0 < k}
    {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p) (r₀ : ℕ) {C : Config k p TwoColour} {d : ℤ}
    (hd : 0 ≤ d) (hinv : HasNonNegSuffix hk nb C d) (t : ℕ) :
    HasNonNegSuffix hk nb (algo2RunFrom nb hnb r₀ C t) d := by
  rw [algo2RunFrom_eq]
  exact hasNonNegSuffix_cappedRunFrom (minBlueReq nb) hnb r₀ hd hinv t

/-- An agent `b_i` is `t`-cooperative along `algo2RunFrom nb hnb r₀ C` (Section 2.2) if in every
1-indexed round `w + 1 ≥ t` (0-indexed round `w`), either `b_i` moves strictly left or `b_i` has
already reached its destination block `destBlock nb i.val`. -/
def IsCooperative {k p : ℕ} (nb : Fin k → ℕ) (hnb : ∀ j, nb j ≤ p)
    (r₀ : ℕ) (C : Config k p TwoColour) (t : ℕ) (i : Fin (totalBlue C)) : Prop :=
  ∀ w : ℕ, t ≤ w + 1 →
    (blueBlockAt (algo2RunFrom nb hnb r₀ C (w + 1))
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w + 1)).symm)).val <
      (blueBlockAt (algo2RunFrom nb hnb r₀ C w)
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C w).symm)).val ∨
    (blueBlockAt (algo2RunFrom nb hnb r₀ C w)
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C w).symm)).val =
      destBlock nb i.val

/-- Core Case (*) step of Lemma 2.7: if every agent in
`B_1 ∪ ... ∪ B_{l-1}` is cooperative from 0-indexed round `2 * l - 1` onward, then no agent
`b_i ∈ B_l` can be blocked in an active window `[S_{a-1} | S_a]` at any round `u ≥ 2 * l`. -/
private theorem cooperative_case_star {k p : ℕ} (hk : 0 < k) (heven : Even k)
    {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p) (hpos : ∀ j, 0 < nb j)
    (r₀ : ℕ) {C : Config k p TwoColour} (hvalid : IsValidTwo nb C)
    (hinv : HasNonNegSuffix hk nb C 0)
    (l : ℕ)
    (hIH : ∀ m : Fin (totalBlue C), blueGroup nb m.val < l →
      ∀ v : ℕ, 2 * l ≤ v + 1 →
        (blueBlockAt (algo2RunFrom nb hnb r₀ C (v + 1))
            (m.cast (totalBlue_algo2RunFrom nb hnb r₀ C (v + 1)).symm)).val <
          (blueBlockAt (algo2RunFrom nb hnb r₀ C v)
            (m.cast (totalBlue_algo2RunFrom nb hnb r₀ C v).symm)).val ∨
        (blueBlockAt (algo2RunFrom nb hnb r₀ C v)
            (m.cast (totalBlue_algo2RunFrom nb hnb r₀ C v).symm)).val =
          destBlock nb m.val)
    {i : Fin (totalBlue C)} (hgrp : blueGroup nb i.val = l)
    {u : ℕ} (hu : 2 * l ≤ u)
    (hnot_dest : (blueBlockAt (algo2RunFrom nb hnb r₀ C u)
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C u).symm)).val ≠
      destBlock nb i.val)
    (hnot_move : ¬ (blueBlockAt (algo2RunFrom nb hnb r₀ C (u + 1))
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (u + 1)).symm)).val <
      (blueBlockAt (algo2RunFrom nb hnb r₀ C u)
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C u).symm)).val)
    (hact : IsActiveLeft k (r₀ + u)
      (prevBlock (blueBlockAt (algo2RunFrom nb hnb r₀ C u)
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C u).symm)))) :
    False := by
  have hmin_pos : 0 < minBlueReq nb := minBlueReq_pos hk hpos
  have hl_pos : 0 < l := by rw [← hgrp]; exact blueGroup_pos nb i.val
  set Cu := algo2RunFrom nb hnb r₀ C u
  set Cu1 := algo2RunFrom nb hnb r₀ C (u + 1)
  have htot_u : totalBlue Cu = totalBlue C := totalBlue_algo2RunFrom nb hnb r₀ C u
  have htot_u1 : totalBlue Cu1 = totalBlue C := totalBlue_algo2RunFrom nb hnb r₀ C (u + 1)
  have hval_u : IsValidTwo nb Cu := isValidTwo_algo2RunFrom hnb r₀ hvalid u
  have hinv_u : HasNonNegSuffix hk nb Cu 0 :=
    hasNonNegSuffix_algo2RunFrom hnb r₀ le_rfl hinv u
  have hlast_u : nb ⟨k - 1, by omega⟩ ≤ blueCount (Cu ⟨k - 1, by omega⟩) :=
    hasNonNegSuffix_last_ge le_rfl hinv_u
  set iu : Fin (totalBlue Cu) := i.cast htot_u.symm
  set a : Fin k := blueBlockAt Cu iu
  have hdisp_i : 0 ≤ displacement nb Cu iu := displacement_nonneg hval_u hinv_u iu
  rw [displacement_eq] at hdisp_i
  have hiu_val : iu.val = i.val := rfl
  have hdest_lt : destBlock nb i.val < a.val := by
    have hdisp' : 0 ≤ (a.val : ℤ) - (destBlock nb i.val : ℤ) := by
      simpa only [a, hiu_val] using hdisp_i
    have hne : a.val ≠ destBlock nb i.val := hnot_dest
    omega
  have ha_pos : 0 < a.val := by omega
  set ap : Fin k := ⟨a.val - 1, by omega⟩
  have hprev_eq : prevBlock a = ap := by
    ext; rw [prevBlock_val]; dsimp only [ap]
    have ha_lt := a.isLt
    have h1 : a.val + k - 1 = (a.val - 1) + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hact_ap : IsActiveLeft k (r₀ + u) ap := by rwa [← hprev_eq]
  have hstep_eq : Cu1 = cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu := by
    simp only [Cu1, Cu, algo2RunFrom_eq, cappedRunFrom_succ]
  have hstay_i : blueBlockAt (cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu)
      (iu.cast (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu).symm) = a := by
    have hle := blueBlockAt_cappedStep_le hk (minBlueReq nb) nb hnb (r₀ + u) Cu hlast_u iu
    have hcongr := blueBlockAt_congr hstep_eq
      (i₁ := i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (u + 1)).symm)
      (i₂ := iu.cast (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu).symm) rfl
    have hge : a.val ≤ (blueBlockAt (cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu)
        (iu.cast (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu).symm)).val := by
      have : ¬ (blueBlockAt (cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu)
          (iu.cast (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu).symm)).val <
          a.val := by
        rw [← hcongr]; exact hnot_move
      omega
    exact Fin.ext (le_antisymm hle hge)
  have hmin_le := min_le_rank_of_stay_activePrev hk (minBlueReq nb) nb hnb (r₀ + u) Cu hlast_u
    iu ha_pos hact_ap hstay_i
  have hap_eq : (⟨(blueBlockAt Cu iu).val - 1, by omega⟩ : Fin k) = ap := Fin.ext rfl
  rw [hap_eq] at hmin_le
  set U : Finset (Fin (totalBlue Cu)) := Finset.univ.filter fun m ↦ blueBlockAt Cu m = ap
  set A : Finset (Fin (totalBlue Cu)) :=
    Finset.univ.filter fun m ↦ blueBlockAt Cu m = a ∧ m ≤ iu
  set A_lt : Finset (Fin (totalBlue Cu)) :=
    Finset.univ.filter fun m ↦ blueBlockAt Cu m = a ∧ m < iu
  have hU_card : U.card = blueCount (Cu ap) := card_blueBlockAt_eq Cu ap
  have hA_card : A.card = A_lt.card + 1 := by
    have hsplit : A = insert iu A_lt := by
      ext m
      simp only [A, A_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hblk, hle⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hblk, hlt⟩
      · rintro (rfl | ⟨hblk, hlt⟩)
        · exact ⟨rfl, le_rfl⟩
        · exact ⟨hblk, le_of_lt hlt⟩
    have hnotmem : iu ∉ A_lt := by simp [A_lt]
    rw [hsplit, Finset.card_insert_of_notMem hnotmem]
  have hdisj : Disjoint U A := by
    rw [Finset.disjoint_left]
    intro m hmU hmA
    simp only [U, A, Finset.mem_filter, Finset.mem_univ, true_and] at hmU hmA
    have h1 := congrArg Fin.val (hmU.symm.trans hmA.1)
    dsimp only [ap] at h1
    omega
  have hU_lt_i : ∀ m ∈ U, m < iu := by
    intro m hm
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    by_contra hge
    have hmono := blueBlockAt_mono Cu (not_lt.mp hge)
    rw [hm] at hmono
    dsimp only [ap] at hmono
    omega
  have hU_lt_l_dest : ∀ m ∈ U, blueGroup nb m.val < l → destBlock nb m.val = ap.val := by
    intro m hm hglt
    have hm_blk : blueBlockAt Cu m = ap := (Finset.mem_filter.mp hm).2
    have hstay_m : blueBlockAt (cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu)
        (m.cast (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu).symm) = ap := by
      rw [← hm_blk]
      exact blueBlockAt_cappedStep_stay_of_activeLeft hk (minBlueReq nb) nb hnb (r₀ + u) Cu
        hlast_u m (by rwa [hm_blk])
    have hcoop := hIH (m.cast htot_u) hglt u (by omega)
    have hcongr_u : blueBlockAt Cu ((m.cast htot_u).cast htot_u.symm) = blueBlockAt Cu m :=
      blueBlockAt_congr rfl rfl
    have hcongr_u1 : blueBlockAt Cu1 ((m.cast htot_u).cast htot_u1.symm) =
        blueBlockAt (cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu)
          (m.cast (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu).symm) :=
      blueBlockAt_congr hstep_eq rfl
    rcases hcoop with hmov | hdst
    · have hmov' : (blueBlockAt (cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu)
          (m.cast (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + u) Cu).symm)).val <
          (blueBlockAt Cu m).val := by
        change (blueBlockAt Cu1 ((m.cast htot_u).cast htot_u1.symm)).val <
          (blueBlockAt Cu ((m.cast htot_u).cast htot_u.symm)).val at hmov
        rwa [hcongr_u, hcongr_u1] at hmov
      rw [hstay_m, hm_blk] at hmov'
      omega
    · change (blueBlockAt Cu ((m.cast htot_u).cast htot_u.symm)).val = destBlock nb m.val at hdst
      rw [hcongr_u, hm_blk] at hdst
      exact hdst.symm
  -- Split on whether some agent in `S_{a-1}` still has destination strictly left of `a - 1`
  by_cases hmoving : ∃ m ∈ U, destBlock nb m.val < ap.val
  · -- Subcase 1: every agent in `U ∪ A` belongs to group `B_l`
    obtain ⟨m₀, hm₀U, hm₀_dest⟩ := hmoving
    have hm₀_grp : blueGroup nb m₀.val = l := by
      have hle_grp : blueGroup nb m₀.val ≤ l := by
        rw [← hgrp]
        exact blueGroup_mono nb (le_of_lt (hU_lt_i m₀ hm₀U))
      by_contra hne
      have hlt_grp : blueGroup nb m₀.val < l := by omega
      have hdst := hU_lt_l_dest m₀ hm₀U hlt_grp
      omega
    have htot_sum : totalBlue Cu = ∑ j : Fin k, nb j := isValidTwo_totalBlue hval_u
    have hU_sub : U ⊆ Finset.univ.filter fun m : Fin (totalBlue Cu) ↦ blueGroup nb m.val = l := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle_grp : blueGroup nb m.val ≤ l := by
        rw [← hgrp]
        exact blueGroup_mono nb (le_of_lt (hU_lt_i m hm))
      by_contra hne
      have hlt_grp : blueGroup nb m.val < l := by omega
      have hdst_m := hU_lt_l_dest m hm hlt_grp
      have hm_lt_m₀ : m.val < m₀.val := by
        by_contra hge
        have h1 := blueGroup_mono nb (not_lt.mp hge)
        omega
      have hdm := destBlock_mono (le_of_lt hm_lt_m₀) (by rw [← htot_sum]; exact m₀.isLt)
      omega
    have hA_sub : A ⊆ Finset.univ.filter fun m : Fin (totalBlue Cu) ↦ blueGroup nb m.val = l := by
      intro m hm
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      have hm₀_lt : m₀ < m := by
        by_contra hge
        have hmono := blueBlockAt_mono Cu (not_lt.mp hge)
        have hm₀_blk : blueBlockAt Cu m₀ = ap := (Finset.mem_filter.mp hm₀U).2
        rw [hm₀_blk, hm.1] at hmono
        dsimp only [ap] at hmono
        omega
      have h1 : l ≤ blueGroup nb m.val := by
        rw [← hm₀_grp]; exact blueGroup_mono nb (le_of_lt hm₀_lt)
      have h2 : blueGroup nb m.val ≤ l := by
        rw [← hgrp]; exact blueGroup_mono nb hm.2
      omega
    have hunion_le : (U ∪ A).card ≤ minBlueReq nb :=
      le_trans (Finset.card_le_card (Finset.union_subset hU_sub hA_sub))
        (card_blueGroup_le hmin_pos Cu l)
    rw [Finset.card_union_of_disjoint hdisj, hU_card, hA_card] at hunion_le
    have hmin_ap : minBlueReq nb ≤ nb ap := minBlueReq_le nb ap
    omega
  · -- Subcase 2: every agent in `U` has destination `a - 1`
    push Not at hmoving
    have hU_dest : ∀ m ∈ U, destBlock nb m.val = ap.val := by
      intro m hm
      have hge := hmoving m hm
      have hdisp_m := displacement_nonneg hval_u hinv_u m
      rw [displacement_eq] at hdisp_m
      have hm_blk : blueBlockAt Cu m = ap := (Finset.mem_filter.mp hm).2
      rw [hm_blk] at hdisp_m
      omega
    -- Deduce `minBlueReq nb ≤ A_lt.card` in both `U = ∅` and `U.Nonempty`
    have hmin_le_s : minBlueReq nb ≤ A_lt.card := by
      by_cases hU_emp : U = ∅
      · have hz0 : blueCount (Cu ap) = 0 := by rw [← hU_card, hU_emp, Finset.card_empty]
        have hmin_ap : minBlueReq nb ≤ nb ap := minBlueReq_le nb ap
        rw [hz0, Nat.sub_zero] at hmin_le
        omega
      · obtain ⟨m₀, hm₀U⟩ := Finset.nonempty_iff_ne_empty.mpr hU_emp
        have hm₀_dest : destBlock nb m₀.val = ap.val := hU_dest m₀ hm₀U
        have htot_sum : totalBlue Cu = ∑ j : Fin k, nb j := isValidTwo_totalBlue hval_u
        have hA_dest : ∀ m ∈ A, destBlock nb m.val = ap.val := by
          intro m hm
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hm₀_lt : m₀ < m := by
            by_contra hge
            have hmono := blueBlockAt_mono Cu (not_lt.mp hge)
            have hm₀_blk : blueBlockAt Cu m₀ = ap := (Finset.mem_filter.mp hm₀U).2
            rw [hm₀_blk, hm.1] at hmono
            dsimp only [ap] at hmono
            omega
          have h1 := destBlock_mono (le_of_lt hm₀_lt) (by rw [← htot_sum]; exact m.isLt)
          have h2 := destBlock_mono hm.2 (by rw [← htot_sum]; exact iu.isLt)
          change destBlock nb iu.val < a.val at hdest_lt
          dsimp only [ap] at hm₀_dest ⊢
          omega
        have hUA_sub : U ∪ A ⊆
            Finset.univ.filter fun m : Fin (totalBlue Cu) ↦ destBlock nb m.val = ap.val := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_union.mp hm with hmU | hmA
          · exact hU_dest m hmU
          · exact hA_dest m hmA
        have hcard_dest : (Finset.univ.filter fun m : Fin (totalBlue Cu) ↦
            destBlock nb m.val = ap.val).card = nb ap := by
          have hbij : (Finset.univ.filter fun m : Fin (totalBlue Cu) ↦
              destBlock nb m.val = ap.val).card =
              (Finset.univ.filter fun m : Fin (∑ j : Fin k, nb j) ↦
                destBlock nb m.val = ap.val).card := by
            refine Finset.card_bij (fun m _ ↦ m.cast htot_sum) ?_ ?_ ?_
            · intro m hm; simpa using hm
            · intro m₁ _ m₂ _ h
              have hv := congrArg Fin.val h
              exact Fin.ext hv
            · intro m hm
              exact ⟨m.cast htot_sum.symm, by simpa using hm, by ext; rfl⟩
          rw [hbij, card_destBlock_eq nb ap]
        have hunion_le : (U ∪ A).card ≤ nb ap := by
          rw [← hcard_dest]; exact Finset.card_le_card hUA_sub
        rw [Finset.card_union_of_disjoint hdisj, hU_card, hA_card] at hunion_le
        omega
    -- Since `|A| = s + 1 > n_b^* ≥ |B_l|`, some `h ∈ A` belongs to `B_1 ∪ ... ∪ B_{l-1}`
    have hex_h : ∃ h ∈ A, blueGroup nb h.val < l := by
      by_contra hno
      push Not at hno
      have hA_sub : A ⊆ Finset.univ.filter fun m : Fin (totalBlue Cu) ↦ blueGroup nb m.val = l := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := hno m hm
        have h2 : blueGroup nb m.val ≤ l := by
          rw [← hgrp]; exact blueGroup_mono nb (Finset.mem_filter.mp hm).2.2
        omega
      have hle := le_trans (Finset.card_le_card hA_sub) (card_blueGroup_le hmin_pos Cu l)
      omega
    obtain ⟨h, hhA, hh_grp⟩ := hex_h
    have hh_blk : blueBlockAt Cu h = a := (Finset.mem_filter.mp hhA).2.1
    have hh_le_i : h ≤ iu := (Finset.mem_filter.mp hhA).2.2
    have htot_sum : totalBlue Cu = ∑ j : Fin k, nb j := isValidTwo_totalBlue hval_u
    have hh_dest_lt : destBlock nb h.val < a.val := by
      have h1 := destBlock_mono hh_le_i (by rw [← htot_sum]; exact iu.isLt)
      change destBlock nb iu.val < a.val at hdest_lt
      omega
    -- Inspect the previous round `u' = u - 1 ≥ 2 * l - 1`
    have hu_pos : 0 < u := by omega
    set u' := u - 1
    have hu'_succ : u' + 1 = u := by omega
    set Cu' := algo2RunFrom nb hnb r₀ C u'
    have htot_u' : totalBlue Cu' = totalBlue C := totalBlue_algo2RunFrom nb hnb r₀ C u'
    have hinv_u' : HasNonNegSuffix hk nb Cu' 0 :=
      hasNonNegSuffix_algo2RunFrom hnb r₀ le_rfl hinv u'
    have hlast_u' : nb ⟨k - 1, by omega⟩ ≤ blueCount (Cu' ⟨k - 1, by omega⟩) :=
      hasNonNegSuffix_last_ge le_rfl hinv_u'
    have hCu_eq_succ : algo2RunFrom nb hnb r₀ C (u' + 1) = Cu := by rw [hu'_succ]
    have hstep_u' : Cu = cappedStep (minBlueReq nb) nb hnb (r₀ + u') Cu' := by
      rw [← hCu_eq_succ, algo2RunFrom_eq, cappedRunFrom_succ, ← algo2RunFrom_eq]
    have hact_a_u' : IsActiveLeft k (r₀ + u') a := by
      have h1 : IsActiveLeft k (r₀ + u' + 1) (prevBlock a) := by
        rw [show r₀ + u' + 1 = r₀ + u by omega, hprev_eq]; exact hact_ap
      rw [isActiveLeft_even_prevBlock_iff heven, isActiveLeft_even_succ_iff hk heven] at h1
      exact not_not.mp h1
    set h' : Fin (totalBlue Cu') := (h.cast htot_u).cast htot_u'.symm
    have hh'_step := blueBlockAt_cappedStep_step hk (minBlueReq nb) nb hnb (r₀ + u') Cu' hlast_u' h'
    have hcur : blueBlockAt (cappedStep (minBlueReq nb) nb hnb (r₀ + u') Cu')
        (h'.cast (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + u') Cu').symm) = a := by
      rw [← blueBlockAt_congr hstep_u' rfl]
      exact hh_blk
    -- `h` could not have been in block `a` at round `u'` (by IH at round `u'`)
    have hh'_ne_a : blueBlockAt Cu' h' ≠ a := by
      intro heq_a
      have hcoop := hIH (h.cast htot_u) hh_grp u' (by omega)
      have hcongr_h : blueBlockAt (algo2RunFrom nb hnb r₀ C (u' + 1))
          ((h.cast htot_u).cast (totalBlue_algo2RunFrom nb hnb r₀ C (u' + 1)).symm) =
          blueBlockAt Cu h := blueBlockAt_congr hCu_eq_succ rfl
      rcases hcoop with hmov | hdst
      · rw [hcongr_h, hh_blk] at hmov
        have hval2 : (blueBlockAt Cu' h').val = a.val := congrArg Fin.val heq_a
        change a.val < (blueBlockAt Cu' h').val at hmov
        omega
      · have hval2 : (blueBlockAt Cu' h').val = a.val := congrArg Fin.val heq_a
        change (blueBlockAt Cu' h').val = destBlock nb h.val at hdst
        omega
    -- Therefore `h` moved into `a` from `a + 1` during round `u'`
    have hh'_gt_a : a.val < (blueBlockAt Cu' h').val := by
      rw [hcur] at hh'_step
      rcases hh'_step with heq | ⟨_, hdec⟩
      · exact absurd heq.symm hh'_ne_a
      · omega
    -- Hence block `a` had NO blue agents at start of round `u'`
    have hzero_u' : blueCount (Cu' a) = 0 := by
      rw [← card_blueBlockAt_eq Cu' a, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hr_lt_h' : r < h' := by
        by_contra hge
        have hmono := blueBlockAt_mono Cu' (not_lt.mp hge)
        rw [hr] at hmono
        omega
      have hr_grp : blueGroup nb r.val < l :=
        lt_of_le_of_lt (blueGroup_mono nb (le_of_lt hr_lt_h')) hh_grp
      have hr_dest : destBlock nb r.val < a.val :=
        lt_of_le_of_lt (destBlock_mono (le_of_lt hr_lt_h') (by rw [← htot_sum]; exact h.isLt))
          hh_dest_lt
      have hstay_r := blueBlockAt_cappedStep_stay_of_activeLeft hk (minBlueReq nb) nb hnb
        (r₀ + u') Cu' hlast_u' r (by rwa [hr])
      have hcoop := hIH (r.cast htot_u') hr_grp u' (by omega)
      have hcongr_r1 : blueBlockAt (algo2RunFrom nb hnb r₀ C (u' + 1))
          ((r.cast htot_u').cast (totalBlue_algo2RunFrom nb hnb r₀ C (u' + 1)).symm) =
          blueBlockAt (cappedStep (minBlueReq nb) nb hnb (r₀ + u') Cu')
            (r.cast (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + u') Cu').symm) :=
        blueBlockAt_congr (hCu_eq_succ.trans hstep_u') rfl
      have hcongr_r0 : blueBlockAt Cu' ((r.cast htot_u').cast htot_u'.symm) =
          blueBlockAt Cu' r := blueBlockAt_congr rfl rfl
      rcases hcoop with hmov | hdst
      · change (blueBlockAt (algo2RunFrom nb hnb r₀ C (u' + 1)) _).val <
          (blueBlockAt Cu' _).val at hmov
        rw [hcongr_r1, hcongr_r0, hstay_r, hr] at hmov
        omega
      · change (blueBlockAt Cu' _).val = destBlock nb r.val at hdst
        rw [hcongr_r0, hr] at hdst
        omega
    -- Therefore at most `n_b^*` blue agents entered block `a` in round `u'`, so `n_b(Cu a) ≤ n_b^*`
    have hcount_le : blueCount (Cu a) ≤ minBlueReq nb := by
      obtain ⟨hlt_a, heven_a⟩ := (isActiveLeft_iff a).mp hact_a_u'
      set m : Fin (k / 2) := ⟨relOffset (r₀ + u') a / 2, by omega⟩
      have hL_a : windowLeft (r₀ + u') m = a := windowLeft_eq_of_relOffset (r₀ + u') hlt_a heven_a
      rw [hstep_u', ← hL_a, blueCount_cappedStep_windowLeft, hL_a, hzero_u', Nat.zero_add]
      exact transferAmount_le_cap (minBlueReq nb) _ _ _
    have hs_lt_a : A_lt.card < blueCount (Cu a) := by
      rw [← card_blueBlockAt_eq Cu a]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro x hx; simp only [A_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.1
      · intro heq
        have hi_mem : iu ∈
            Finset.univ.filter fun m : Fin (totalBlue Cu) ↦ blueBlockAt Cu m = a := by
          simp [a]
        rw [← heq] at hi_mem
        simp [A_lt] at hi_mem
    omega

/-- **Lemma 2.7**:
for even $k > 0$, positive $n_b(j) > 0$, and any valid configuration normalized with
$y(\mathcal{C}_0, 0) = 0$ (`HasNonNegSuffix hk nb C 0`), every blue agent $b_i \in B_l$ is
$(2l + 2)$-cooperative along `algo2RunFrom nb hnb r₀ C`. -/
theorem lemma_cooperative {k p : ℕ} (hk : 0 < k) (heven : Even k)
    {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p) (hpos : ∀ j, 0 < nb j)
    (r₀ : ℕ) {C : Config k p TwoColour} (hvalid : IsValidTwo nb C)
    (hinv : HasNonNegSuffix hk nb C 0) :
    ∀ l : ℕ, ∀ i : Fin (totalBlue C), blueGroup nb i.val = l →
      IsCooperative nb hnb r₀ C (2 * l + 2) i := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro i hgrp w hw
    have hIH : ∀ m : Fin (totalBlue C), blueGroup nb m.val < l →
        ∀ v : ℕ, 2 * l ≤ v + 1 →
          (blueBlockAt (algo2RunFrom nb hnb r₀ C (v + 1))
              (m.cast (totalBlue_algo2RunFrom nb hnb r₀ C (v + 1)).symm)).val <
            (blueBlockAt (algo2RunFrom nb hnb r₀ C v)
              (m.cast (totalBlue_algo2RunFrom nb hnb r₀ C v).symm)).val ∨
          (blueBlockAt (algo2RunFrom nb hnb r₀ C v)
              (m.cast (totalBlue_algo2RunFrom nb hnb r₀ C v).symm)).val =
            destBlock nb m.val := by
      intro m hm v hv
      have hcoop_m := ih (blueGroup nb m.val) hm m rfl
      exact hcoop_m v (by omega)
    by_contra hcontra
    push Not at hcontra
    obtain ⟨hnot_move, hnot_dest⟩ := hcontra
    set Cw := algo2RunFrom nb hnb r₀ C w
    have htot_w : totalBlue Cw = totalBlue C := totalBlue_algo2RunFrom nb hnb r₀ C w
    set iw : Fin (totalBlue Cw) := i.cast htot_w.symm
    set a := blueBlockAt Cw iw
    by_cases hstar : IsActiveLeft k (r₀ + w) (prevBlock a)
    · -- Case (*): `S_a` is in active window `[S_{a-1} | S_a]` at round `w`
      exact cooperative_case_star hk heven hnb hpos r₀ hvalid hinv l hIH hgrp
        (by omega) hnot_dest (not_lt.mpr hnot_move) hstar
    · -- Case (**): `S_a` is in active window `[S_a | S_{a+1}]` at round `w`; inspect round `w - 1`
      have hl_pos : 0 < l := by rw [← hgrp]; exact blueGroup_pos nb i.val
      have hw_pos : 0 < w := by omega
      set w' := w - 1
      have hw'_succ : w' + 1 = w := by omega
      set Cw' := algo2RunFrom nb hnb r₀ C w'
      have htot_w' : totalBlue Cw' = totalBlue C := totalBlue_algo2RunFrom nb hnb r₀ C w'
      have hinv_w' : HasNonNegSuffix hk nb Cw' 0 :=
        hasNonNegSuffix_algo2RunFrom hnb r₀ le_rfl hinv w'
      have hlast_w' : nb ⟨k - 1, by omega⟩ ≤ blueCount (Cw' ⟨k - 1, by omega⟩) :=
        hasNonNegSuffix_last_ge le_rfl hinv_w'
      have hCw_eq_succ : algo2RunFrom nb hnb r₀ C (w' + 1) = Cw := by rw [hw'_succ]
      have hstep_w' : Cw = cappedStep (minBlueReq nb) nb hnb (r₀ + w') Cw' := by
        rw [← hCw_eq_succ, algo2RunFrom_eq, cappedRunFrom_succ, ← algo2RunFrom_eq]
      have hact_a_w : IsActiveLeft k (r₀ + w) a := by
        rwa [isActiveLeft_even_prevBlock_iff heven, not_not] at hstar
      have hact_prev_w' : IsActiveLeft k (r₀ + w') (prevBlock a) := by
        rw [isActiveLeft_even_prevBlock_iff heven]
        intro hact_a_w'
        have : ¬ IsActiveLeft k (r₀ + w' + 1) a := by
          rw [isActiveLeft_even_succ_iff hk heven]; exact not_not.mpr hact_a_w'
        rw [show r₀ + w' + 1 = r₀ + w by omega] at this
        exact this hact_a_w
      -- Show `b_i` was already in block `a` at round `w'` (could not enter from `a + 1`)
      set iw' : Fin (totalBlue Cw') := i.cast htot_w'.symm
      have hstep_i := blueBlockAt_cappedStep_step hk (minBlueReq nb) nb hnb (r₀ + w') Cw'
        hlast_w' iw'
      have hcur_a : blueBlockAt (cappedStep (minBlueReq nb) nb hnb (r₀ + w') Cw')
          (iw'.cast (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + w') Cw').symm) = a :=
        (blueBlockAt_congr hstep_w' (i₁ := iw) rfl).symm
      have hiw'_eq_a : blueBlockAt Cw' iw' = a := by
        rw [hcur_a] at hstep_i
        rcases hstep_i with heq | ⟨_, hdec⟩
        · exact heq.symm
        · exfalso
          have hnext_eq : nextBlock a = blueBlockAt Cw' iw' := by
            ext; rw [nextBlock_val]
            have hlt' := (blueBlockAt Cw' iw').isLt
            rw [hdec, Nat.mod_eq_of_lt hlt']
          have hact_next_w' : IsActiveLeft k (r₀ + w') (blueBlockAt Cw' iw') := by
            rw [← hnext_eq]
            have h1 := isActiveLeft_even_prevBlock_iff heven (r₀ + w') (nextBlock a)
            rw [prevBlock_nextBlock] at h1
            have hnot_a : ¬ IsActiveLeft k (r₀ + w') a := by
              rwa [isActiveLeft_even_prevBlock_iff heven] at hact_prev_w'
            exact not_not.mp (mt h1.mpr hnot_a)
          have hstay := blueBlockAt_cappedStep_stay_of_activeLeft hk (minBlueReq nb) nb hnb
            (r₀ + w') Cw' hlast_w' iw' hact_next_w'
          rw [hcur_a] at hstay
          have := congrArg Fin.val hstay
          omega
      have hnot_dest_w' : (blueBlockAt (algo2RunFrom nb hnb r₀ C w')
          (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C w').symm)).val ≠
          destBlock nb i.val := by
        change (blueBlockAt Cw' iw').val ≠ destBlock nb i.val
        rw [hiw'_eq_a]; exact hnot_dest
      have hnot_move_w' : ¬ (blueBlockAt (algo2RunFrom nb hnb r₀ C (w' + 1))
          (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w' + 1)).symm)).val <
          (blueBlockAt (algo2RunFrom nb hnb r₀ C w')
            (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C w').symm)).val := by
        have h1 : blueBlockAt (algo2RunFrom nb hnb r₀ C (w' + 1))
            (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w' + 1)).symm) = a :=
          blueBlockAt_congr hCw_eq_succ rfl
        have h2 : (blueBlockAt (algo2RunFrom nb hnb r₀ C w')
            (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C w').symm)).val =
            a.val := congrArg Fin.val hiw'_eq_a
        rw [h1]
        omega
      have hact_w' : IsActiveLeft k (r₀ + w')
          (prevBlock (blueBlockAt (algo2RunFrom nb hnb r₀ C w')
            (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C w').symm))) := by
        change IsActiveLeft k (r₀ + w') (prevBlock (blueBlockAt Cw' iw'))
        rw [hiw'_eq_a]; exact hact_prev_w'
      exact cooperative_case_star hk heven hnb hpos r₀ hvalid hinv l hIH hgrp
        (by omega) hnot_dest_w' hnot_move_w' hact_w'

/-! ### Theorem 2.2 -/

private theorem algo2RunFrom_time_bound_normalized {k p : ℕ} (hk : 0 < k) (heven : Even k)
    {nb : Fin k → ℕ} (hnb : ∀ j, nb j ≤ p) (hpos : ∀ j, 0 < nb j)
    (r₀ : ℕ) {C : Config k p TwoColour} (hvalid : IsValidTwo nb C)
    (hinv : HasNonNegSuffix hk nb C 0) :
    let T₀ := 2 * blueGroupCount nb C + k
    SatisfiesTwo nb (algo2RunFrom nb hnb r₀ C T₀) := by
  intro T₀
  have hmin_pos : 0 < minBlueReq nb := minBlueReq_pos hk hpos
  set L := blueGroupCount nb C
  set w₀ := 2 * L + 1
  have hreach_all : ∀ i : Fin (totalBlue C),
      (blueBlockAt (algo2RunFrom nb hnb r₀ C T₀)
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C T₀).symm)).val =
        destBlock nb i.val := by
    intro i
    have hgrp_le : blueGroup nb i.val ≤ L := blueGroup_le_count hmin_pos C i
    have hcoop := lemma_cooperative hk heven hnb hpos r₀ hvalid hinv (blueGroup nb i.val) i rfl
    have hdec : ∀ m : ℕ,
        (blueBlockAt (algo2RunFrom nb hnb r₀ C (w₀ + m))
          (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + m)).symm)).val =
          destBlock nb i.val ∨
        (blueBlockAt (algo2RunFrom nb hnb r₀ C (w₀ + m))
          (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + m)).symm)).val + m ≤
          (blueBlockAt (algo2RunFrom nb hnb r₀ C w₀)
            (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C w₀).symm)).val := by
      intro m
      induction m with
      | zero => right; simp
      | succ m ih =>
        set Cm := algo2RunFrom nb hnb r₀ C (w₀ + m)
        set Cm1 := algo2RunFrom nb hnb r₀ C (w₀ + (m + 1))
        have hval_m1 : IsValidTwo nb Cm1 := isValidTwo_algo2RunFrom hnb r₀ hvalid (w₀ + (m + 1))
        have hinv_m : HasNonNegSuffix hk nb Cm 0 :=
          hasNonNegSuffix_algo2RunFrom hnb r₀ le_rfl hinv (w₀ + m)
        have hlast_m : nb ⟨k - 1, by omega⟩ ≤ blueCount (Cm ⟨k - 1, by omega⟩) :=
          hasNonNegSuffix_last_ge le_rfl hinv_m
        have hinv_m1 : HasNonNegSuffix hk nb Cm1 0 :=
          hasNonNegSuffix_algo2RunFrom hnb r₀ le_rfl hinv (w₀ + (m + 1))
        have hdisp_m1 := displacement_nonneg hval_m1 hinv_m1
          (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + (m + 1))).symm)
        rw [displacement_eq] at hdisp_m1
        have hdest_le_m1 : destBlock nb i.val ≤
            (blueBlockAt Cm1
              (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + (m + 1))).symm)).val := by
          have h1 : (0 : ℤ) ≤ ((blueBlockAt Cm1
              (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + (m + 1))).symm)).val : ℤ) -
              (destBlock nb i.val : ℤ) := by
            simpa only [Fin.val_cast] using hdisp_m1
          omega
        have hstep_eq : Cm1 = cappedStep (minBlueReq nb) nb hnb (r₀ + (w₀ + m)) Cm := by
          have hadd : w₀ + (m + 1) = (w₀ + m) + 1 := by omega
          simp only [Cm1, hadd, algo2RunFrom_eq, cappedRunFrom_succ, Cm]
        have hcongr_step : blueBlockAt Cm1
            (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + (m + 1))).symm) =
            blueBlockAt (cappedStep (minBlueReq nb) nb hnb (r₀ + (w₀ + m)) Cm)
              ((i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + m)).symm).cast
                (totalBlue_cappedStep (minBlueReq nb) nb hnb (r₀ + (w₀ + m)) Cm).symm) :=
          blueBlockAt_congr hstep_eq rfl
        have hstep_le : (blueBlockAt Cm1
            (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + (m + 1))).symm)).val ≤
            (blueBlockAt Cm
              (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + m)).symm)).val := by
          rw [hcongr_step]
          exact blueBlockAt_cappedStep_le hk (minBlueReq nb) nb hnb (r₀ + (w₀ + m)) Cm hlast_m _
        rcases ih with hdst | hbound
        · left
          change (blueBlockAt Cm (i.cast _)).val = destBlock nb i.val at hdst
          change (blueBlockAt Cm1 (i.cast _)).val = destBlock nb i.val
          omega
        · have hstep_coop := hcoop (w₀ + m) (by omega)
          have hcongr_add : blueBlockAt (algo2RunFrom nb hnb r₀ C (w₀ + m + 1))
              (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + m + 1)).symm) =
              blueBlockAt Cm1
                (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + (m + 1))).symm) :=
            blueBlockAt_congr (by simp only [Cm1, Nat.add_assoc]) rfl
          rcases hstep_coop with hlt | hdst
          · right
            rw [hcongr_add] at hlt
            change (blueBlockAt Cm1 (i.cast _)).val < (blueBlockAt Cm (i.cast _)).val at hlt
            change (blueBlockAt Cm (i.cast _)).val + m ≤ _ at hbound
            change (blueBlockAt Cm1 (i.cast _)).val + (m + 1) ≤ _
            omega
          · left
            change (blueBlockAt Cm (i.cast _)).val = destBlock nb i.val at hdst
            change (blueBlockAt Cm1 (i.cast _)).val = destBlock nb i.val
            omega
    have hT₀_eq : T₀ = w₀ + (k - 1) := by dsimp only [T₀, w₀, L]; omega
    have hcongr_T₀ : blueBlockAt (algo2RunFrom nb hnb r₀ C T₀)
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C T₀).symm) =
        blueBlockAt (algo2RunFrom nb hnb r₀ C (w₀ + (k - 1)))
          (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + (k - 1))).symm) :=
      blueBlockAt_congr (by rw [hT₀_eq]) rfl
    rw [hcongr_T₀]
    rcases hdec (k - 1) with hdst | hbound
    · exact hdst
    · have hval_T : IsValidTwo nb (algo2RunFrom nb hnb r₀ C (w₀ + (k - 1))) :=
        isValidTwo_algo2RunFrom hnb r₀ hvalid (w₀ + (k - 1))
      have hinv_T : HasNonNegSuffix hk nb (algo2RunFrom nb hnb r₀ C (w₀ + (k - 1))) 0 :=
        hasNonNegSuffix_algo2RunFrom hnb r₀ le_rfl hinv (w₀ + (k - 1))
      have hdisp_T := displacement_nonneg hval_T hinv_T
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + (k - 1))).symm)
      rw [displacement_eq] at hdisp_T
      have hlt_k := (blueBlockAt (algo2RunFrom nb hnb r₀ C w₀)
        (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C w₀).symm)).isLt
      have hdest_le_T : destBlock nb i.val ≤
          (blueBlockAt (algo2RunFrom nb hnb r₀ C (w₀ + (k - 1)))
            (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + (k - 1))).symm)).val := by
        have h1 : (0 : ℤ) ≤ ((blueBlockAt (algo2RunFrom nb hnb r₀ C (w₀ + (k - 1)))
            (i.cast (totalBlue_algo2RunFrom nb hnb r₀ C (w₀ + (k - 1))).symm)).val : ℤ) -
            (destBlock nb i.val : ℤ) := by
          simpa only [Fin.val_cast] using hdisp_T
        omega
      omega
  have hval_T : IsValidTwo nb (algo2RunFrom nb hnb r₀ C T₀) :=
    isValidTwo_algo2RunFrom hnb r₀ hvalid T₀
  have hinv_T : HasNonNegSuffix hk nb (algo2RunFrom nb hnb r₀ C T₀) 0 :=
    hasNonNegSuffix_algo2RunFrom hnb r₀ le_rfl hinv T₀
  apply satisfiesTwo_of_configDist_eq_zero hval_T hinv_T
  rw [configDist_eq_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [displacement_eq]
  have htot := totalBlue_algo2RunFrom nb hnb r₀ C T₀
  have h1 := hreach_all (j.cast htot)
  have h2 : ((j.cast htot).cast htot.symm) = j := by ext; rfl
  rw [h2, Fin.val_cast] at h1
  change ((blueBlockAt (algo2RunFrom nb hnb r₀ C T₀) j).val : ℤ) - (destBlock nb j.val : ℤ) = 0
  omega

/-- **Theorem 2.2**:
given even $k > 0$, positive $n_b(j) > 0$ and $n_r(j) \ge 0$ with $n_b(j) + n_r(j) = p$ for all
$j$, and any valid input configuration `C`, Algorithm 2 terminates
within $T = \lfloor 2 N_b / n_b^* \rfloor + k + 4 \le \frac{2 N_b}{n_b^*} + k + 4$ time steps,
reaching $n_b(S_j) = n_b(j)$ and $n_r(S_j) = n_r(j)$ in every block, and no agent ever moves
again thereafter. -/
theorem theorem_time_bound {k p : ℕ} (hk : 0 < k) (heven : Even k)
    {nb nr : Fin k → ℕ} (hsum : ∀ j, nb j + nr j = p) (hpos : ∀ j, 0 < nb j)
    {C : Config k p TwoColour} (hvalid : IsValidTwo nb C) :
    let hnb : ∀ j, nb j ≤ p := fun j ↦ by have := hsum j; omega
    let T := 2 * totalBlue C / minBlueReq nb + k + 4
    (T : ℚ) ≤ 2 * (totalBlue C : ℚ) / (minBlueReq nb : ℚ) + (k : ℚ) + 4 ∧
      (∀ j : Fin k, blueCount (algo2Run nb hnb C T j) = nb j ∧
        redCount (algo2Run nb hnb C T j) = nr j) ∧
      ∀ t : ℕ, T ≤ t →
        algo2RoundPerm nb hnb t (algo2Run nb hnb C t) = 1 ∧
          algo2Run nb hnb C t = algo2Run nb hnb C T := by
  intro hnb T
  have hmin_pos : 0 < minBlueReq nb := minBlueReq_pos hk hpos
  have hsum0 : ∑ j : Fin k, surplus nb C j = 0 := sum_surplus_eq_zero hvalid
  obtain ⟨i₀, hi₀⟩ := exists_maxCumSurplus_eq_total hk nb C (by omega)
  let s : ℕ := i₀.val
  let nb' : Fin k → ℕ := rotateReq s nb
  let hnb' : ∀ j, nb' j ≤ p := rotateReq_le s hnb
  let C' : Config k p TwoColour := rotateConfig s C
  let r₀' : ℕ := 0 + (k - s % k)
  have hpos' : ∀ j : Fin k, 0 < nb' j := fun j ↦ by
    dsimp only [nb']; rw [rotateReq_apply]; exact hpos _
  have hvalid' : IsValidTwo nb' C' := isValidTwo_rotate hvalid s
  have hmax' : maxCumSurplus nb' C' ⟨0, hk⟩ = 0 := by
    dsimp only [nb', C']
    rw [maxCumSurplus_rotate]
    have hsh : shiftBlock ⟨0, hk⟩ s = i₀ := by
      ext; simp [shiftBlock_val, s, Nat.mod_eq_of_lt i₀.isLt]
    rw [hsh, hi₀, hsum0]
  have hinv0 : HasNonNegSuffix hk nb' C' 0 :=
    hasNonNegSuffix_of_maxCumSurplus_eq hk nb' C' (sum_surplus_eq_zero hvalid') hmax'
  set T₀ := 2 * blueGroupCount nb' C' + k
  have hsat_T₀ : SatisfiesTwo nb' (algo2RunFrom nb' hnb' r₀' C' T₀) :=
    algo2RunFrom_time_bound_normalized hk heven hnb' hpos' r₀' hvalid' hinv0
  have hT₀_le : T₀ ≤ T := by
    have htot' : totalBlue C' = totalBlue C := totalBlue_rotateConfig s C
    have hmin' : minBlueReq nb' = minBlueReq nb := minBlueReq_rotate nb s
    have hL_le : blueGroupCount nb' C' ≤ totalBlue C / minBlueReq nb + 1 := by
      unfold blueGroupCount
      rw [htot', hmin']
      have h1 : totalBlue C + minBlueReq nb - 1 ≤ totalBlue C + minBlueReq nb := by omega
      calc (totalBlue C + minBlueReq nb - 1) / minBlueReq nb
          ≤ (totalBlue C + minBlueReq nb) / minBlueReq nb := Nat.div_le_div_right h1
        _ = totalBlue C / minBlueReq nb + 1 := Nat.add_div_right _ hmin_pos
    have h2div : 2 * (totalBlue C / minBlueReq nb) ≤ 2 * totalBlue C / minBlueReq nb := by
      rw [Nat.le_div_iff_mul_le hmin_pos]
      have hdm := Nat.div_mul_le_self (totalBlue C) (minBlueReq nb)
      calc 2 * (totalBlue C / minBlueReq nb) * minBlueReq nb
          = 2 * ((totalBlue C / minBlueReq nb) * minBlueReq nb) := by ring
        _ ≤ 2 * totalBlue C := Nat.mul_le_mul_left 2 hdm
    dsimp only [T₀, T]
    omega
  have hge_T₀' : ∀ j : Fin k, nb' j ≤ blueCount (algo2RunFrom nb' hnb' r₀' C' T₀ j) := by
    intro j
    rw [satisfiesTwo_iff] at hsat_T₀
    exact le_of_eq (hsat_T₀ j).symm
  have hconst' : ∀ n, algo2RunFrom nb' hnb' r₀' C' (T₀ + n) =
      algo2RunFrom nb' hnb' r₀' C' T₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, algo2RunFrom_eq, cappedRunFrom_succ, ← algo2RunFrom_eq, ih]
      exact cappedStep_eq_self_of_forall_ge (minBlueReq nb') nb' hnb' _ _ hge_T₀'
  have hsat_T' : SatisfiesTwo nb' (algo2RunFrom nb' hnb' r₀' C' T) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hT₀_le
    rw [hm, hconst' m]
    exact hsat_T₀
  have hsat_T : ∀ j : Fin k, blueCount (algo2Run nb hnb C T j) = nb j := by
    intro j
    obtain ⟨j₀, hj₀⟩ := (shiftBlock_bijective s).2 j
    rw [satisfiesTwo_iff] at hsat_T'
    have h1 := hsat_T' j₀
    have hrot : algo2RunFrom nb' hnb' r₀' C' T = rotateConfig s (algo2Run nb hnb C T) := by
      rw [algo2Run_eq]
      exact (rotateConfig_algo2RunFrom nb hnb 0 s C T).symm
    rw [hrot, rotateConfig_apply] at h1
    have hj_eq : shiftBlock j₀ s = j := hj₀
    have hnb_eq : nb' j₀ = nb j := by dsimp only [nb']; rw [rotateReq_apply, hj_eq]
    rw [hj_eq, hnb_eq] at h1
    exact h1
  have hge_T : ∀ j : Fin k, nb j ≤ blueCount (algo2Run nb hnb C T j) := fun j ↦
    le_of_eq (hsat_T j).symm
  have hq_bound : (T : ℚ) ≤ 2 * (totalBlue C : ℚ) / (minBlueReq nb : ℚ) + (k : ℚ) + 4 := by
    have hmin_q : (0 : ℚ) < (minBlueReq nb : ℚ) := by exact_mod_cast hmin_pos
    have hdiv_le : ((2 * totalBlue C / minBlueReq nb : ℕ) : ℚ) ≤
        2 * (totalBlue C : ℚ) / (minBlueReq nb : ℚ) := by
      rw [le_div_iff₀ hmin_q]
      have hnat : (2 * totalBlue C / minBlueReq nb) * minBlueReq nb ≤ 2 * totalBlue C :=
        Nat.div_mul_le_self _ _
      exact_mod_cast hnat
    have hT_cast : (T : ℚ) = ((2 * totalBlue C / minBlueReq nb : ℕ) : ℚ) + (k : ℚ) + 4 := by
      dsimp only [T]; push_cast; ring
    linarith
  refine ⟨hq_bound, fun j ↦ ⟨hsat_T j, ?_⟩, fun t ht ↦ ?_⟩
  · have hbr := blueCount_add_redCount (algo2Run nb hnb C T j)
    have hbn := hsum j
    have hb := hsat_T j
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hconst : ∀ n, algo2Run nb hnb C (T + n) = algo2Run nb hnb C T := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [algo2Run_eq, algo2RunFrom_eq, ← Nat.add_assoc, cappedRunFrom_succ,
          ← algo2RunFrom_eq, ← algo2Run_eq, ih]
        exact cappedStep_eq_self_of_forall_ge (minBlueReq nb) nb hnb _ _ hge_T
    refine ⟨?_, hconst m⟩
    rw [hconst m, algo2RoundPerm_eq]
    exact cappedRoundPerm_eq_one_of_forall_ge (minBlueReq nb) nb hnb _ _ hge_T

/-! ### Corollary 2.2: homogeneous upper bound and $\Omega(k)$ lower bound -/

/-- **Corollary 2.2, upper bound**:
when all blocks have the same blue requirement $n_b(j) = m$ ($0 < m \le p$) and $k > 0$ is even,
Algorithm 2 terminates in at most $3k + 4$ steps. -/
theorem corollary_homogeneous_upper {k p m : ℕ} (hk : 0 < k) (heven : Even k)
    (hm_pos : 0 < m) (hm_le : m ≤ p) {C : Config k p TwoColour}
    (hvalid : IsValidTwo (fun _ : Fin k ↦ m) C) :
    let hnb : ∀ _ : Fin k, m ≤ p := fun _ ↦ hm_le
    let T := 3 * k + 4
    (∀ j : Fin k, blueCount (algo2Run (fun _ ↦ m) hnb C T j) = m ∧
      redCount (algo2Run (fun _ ↦ m) hnb C T j) = p - m) ∧
      ∀ t : ℕ, T ≤ t →
        algo2RoundPerm (fun _ ↦ m) hnb t (algo2Run (fun _ ↦ m) hnb C t) = 1 ∧
          algo2Run (fun _ ↦ m) hnb C t = algo2Run (fun _ ↦ m) hnb C T := by
  intro hnb T
  have hsum : ∀ _ : Fin k, m + (p - m) = p := fun _ ↦ by omega
  have hpos : ∀ _ : Fin k, 0 < m := fun _ ↦ hm_pos
  have hthm := theorem_time_bound hk heven hsum hpos hvalid
  have htot : totalBlue C = k * m := by
    have h := isValidTwo_totalBlue hvalid
    simpa using h
  have hmin : minBlueReq (fun _ : Fin k ↦ m) = m := minBlueReq_const hk m
  have hTeq : 2 * totalBlue C / minBlueReq (fun _ : Fin k ↦ m) + k + 4 = T := by
    rw [htot, hmin, show 2 * (k * m) = (2 * k) * m by ring, Nat.mul_div_cancel _ hm_pos]
    dsimp only [T]; omega
  rcases hthm with ⟨_, hsat, hstay⟩
  rw [hTeq] at hsat hstay
  exact ⟨hsat, hstay⟩

/-- Execute a finite sequence of `T` permutations on an initial configuration `C`. -/
def runMoves {k p : ℕ} {α : Type*} (C : Config k p α) :
    (T : ℕ) → (Fin T → Equiv.Perm (Fin k × Fin p)) → Config k p α
  | 0, _ => C
  | t + 1, moves =>
    applyPerm (moves ⟨t, Nat.lt_succ_self t⟩)
      (runMoves C t (fun i ↦ moves ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

/-- Adversarial initial configuration of Corollary 2.2: the first `k / 2`
blocks contain only red agents and the remaining blocks contain only blue agents. -/
def halfRedHalfBlueConfig (k p : ℕ) : Config k p TwoColour :=
  fun j _ ↦ if j.val < k / 2 then TwoColour.red else TwoColour.blue

theorem halfRedHalfBlueConfig_apply (k p : ℕ) (j : Fin k) (r : Fin p) :
    halfRedHalfBlueConfig k p j r = if j.val < k / 2 then TwoColour.red else TwoColour.blue := by
  rfl

theorem halfRedHalfBlueConfig_isValidTwo {k p : ℕ} (heven_k : Even k) (heven_p : Even p) :
    IsValidTwo (fun _ : Fin k ↦ p / 2) (halfRedHalfBlueConfig k p) := by
  refine isValidTwo_mk (fun _ ↦ Nat.div_le_self p 2) ?_
  rw [totalBlue_eq_sum]
  have hblk : ∀ j : Fin k, blueCount (halfRedHalfBlueConfig k p j) =
      if j.val < k / 2 then 0 else p := by
    intro j
    rw [blueCount_eq_card]
    unfold halfRedHalfBlueConfig
    split_ifs with hj
    · simp
    · simp
  simp_rw [hblk]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ.filter fun j : Fin k ↦ ¬ j.val < k / 2).card = k - k / 2 := by
    have hbij : (Finset.univ.filter fun j : Fin k ↦ ¬ j.val < k / 2).card =
        (Finset.range (k - k / 2)).card := by
      refine Finset.card_bij (fun j _ ↦ j.val - k / 2) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact Finset.mem_range.mpr (by have := j.isLt; omega)
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro s hs
        have hs_lt := Finset.mem_range.mp hs
        refine ⟨⟨k / 2 + s, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        omega
    rw [hbij, Finset.card_range]
  rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨mk, rfl⟩ := heven_k
  obtain ⟨mp, rfl⟩ := heven_p
  have h1 : (mk + mk) / 2 = mk := by omega
  have h2 : (mp + mp) / 2 = mp := by omega
  rw [h1, h2]
  have : mk + mk - mk = mk := by omega
  rw [this]
  ring

private def leftHalfBlueCount {k p : ℕ} (C : Config k p TwoColour) : ℕ :=
  ∑ j : Fin k with j.val < k / 2, blueCount (C j)

private theorem leftHalfBlueCount_eq_card {k p : ℕ} (C : Config k p TwoColour) :
    leftHalfBlueCount C =
      (Finset.univ.filter fun u : Fin k × Fin p ↦
        u.1.val < k / 2 ∧ C u.1 u.2 = TwoColour.blue).card := by
  unfold leftHalfBlueCount
  have hbi : (Finset.univ.filter fun u : Fin k × Fin p ↦
      u.1.val < k / 2 ∧ C u.1 u.2 = TwoColour.blue) =
      (Finset.univ.filter fun j : Fin k ↦ j.val < k / 2).biUnion
        (fun j ↦ (Finset.univ.filter fun s : Fin p ↦ C j s = TwoColour.blue).map
          ⟨fun s ↦ (j, s), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
    ext ⟨j, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨hj, hc⟩; exact ⟨j, hj, s, hc, rfl⟩
    · rintro ⟨j', hj', s', hc', hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hj', hc'⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_map, blueCount_eq_card]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨j, s⟩ h1 h2
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, _, h1'⟩ := h1
    obtain ⟨_, _, h2'⟩ := h2
    exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)

private theorem leftHalfBlueCount_applyPerm_le {k p : ℕ} (hk : 2 ≤ k)
    {π : Equiv.Perm (Fin k × Fin p)} (hloc : IsLocalMove π) (C : Config k p TwoColour) :
    leftHalfBlueCount (applyPerm π C) ≤ leftHalfBlueCount C + 2 * p := by
  rw [leftHalfBlueCount_eq_card, leftHalfBlueCount_eq_card]
  set S_new := Finset.univ.filter fun v : Fin k × Fin p ↦
    v.1.val < k / 2 ∧ applyPerm π C v.1 v.2 = TwoColour.blue
  set S_src := Finset.univ.filter fun u : Fin k × Fin p ↦
    (π u).1.val < k / 2 ∧ C u.1 u.2 = TwoColour.blue
  have hcard_eq : S_new.card = S_src.card := by
    refine Finset.card_bij (fun v _ ↦ π.symm v) ?_ ?_ ?_
    · intro v hv
      simp only [S_new, S_src, Finset.mem_filter, Finset.mem_univ, true_and,
        applyPerm_apply, Equiv.apply_symm_apply] at hv ⊢
      exact hv
    · intro _ _ _ _ h; exact π.symm.injective h
    · intro u hu
      simp only [S_src, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨π u, ?_, Equiv.symm_apply_apply π u⟩
      simp only [S_new, Finset.mem_filter, Finset.mem_univ, true_and, applyPerm_apply]
      rw [Prod.mk.eta, Equiv.symm_apply_apply]
      exact hu
  rw [hcard_eq]
  set S_old := Finset.univ.filter fun u : Fin k × Fin p ↦
    u.1.val < k / 2 ∧ C u.1 u.2 = TwoColour.blue
  set B₁ : Finset (Fin k × Fin p) := Finset.univ.filter fun u ↦ u.1.val = k / 2
  set B₂ : Finset (Fin k × Fin p) := Finset.univ.filter fun u ↦ u.1.val = k - 1
  have hsub : S_src ⊆ S_old ∪ (B₁ ∪ B₂) := by
    intro u hu
    simp only [S_src, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    by_cases hlt : u.1.val < k / 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hu.2⟩)
    · apply Finset.mem_union_right
      have hadj := adjacentOrSame_iff.mp (isLocalMove_iff.mp hloc u)
      rcases hadj with heq | hnext | hprev
      · rw [← heq] at hlt; exact absurd hu.1 hlt
      · have hval := congrArg Fin.val hnext
        rw [nextBlock_val] at hval
        by_cases hwrap : u.1.val + 1 < k
        · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
        · have : u.1.val = k - 1 := by have := u.1.isLt; omega
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
      · have hval := congrArg Fin.val hprev
        rw [prevBlock_val] at hval
        by_cases hu0 : u.1.val = 0
        · omega
        · have hu_lt := u.1.isLt
          have h1 : u.1.val + k - 1 = (u.1.val - 1) + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
          have : u.1.val = k / 2 := by omega
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
  have hB₁_card : B₁.card = p := by
    have hbij : B₁.card = (Finset.univ : Finset (Fin p)).card := by
      refine Finset.card_bij (fun u _ ↦ u.2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ h2
        simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        exact Prod.ext (Fin.ext (hu₁.trans hu₂.symm)) h2
      · intro s _
        exact ⟨(⟨k / 2, by omega⟩, s), by simp [B₁], rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hB₂_card : B₂.card = p := by
    have hbij : B₂.card = (Finset.univ : Finset (Fin p)).card := by
      refine Finset.card_bij (fun u _ ↦ u.2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ h2
        simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        exact Prod.ext (Fin.ext (hu₁.trans hu₂.symm)) h2
      · intro s _
        exact ⟨(⟨k - 1, by omega⟩, s), by simp [B₂], rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  calc S_src.card
      ≤ (S_old ∪ (B₁ ∪ B₂)).card := Finset.card_le_card hsub
    _ ≤ S_old.card + (B₁ ∪ B₂).card := Finset.card_union_le _ _
    _ ≤ S_old.card + (B₁.card + B₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ = S_old.card + 2 * p := by rw [hB₁_card, hB₂_card]; omega

/-- **Corollary 2.2, $\Omega(k)$ lower bound**:
for any even $k > 0$ and even $p > 0$, any collision-free local-move algorithm (arbitrary sequence
of permutations satisfying `IsLocalMove`) that transforms `halfRedHalfBlueConfig k p` into a
configuration satisfying the homogeneous requirement $n_b(j) = p / 2$ for every block requires
at least $k / 8$ time steps ($k \le 8 T$). -/
theorem corollary_homogeneous_lower {k p T : ℕ} (hk : 0 < k) (heven_k : Even k)
    (hp : 0 < p) (heven_p : Even p)
    (moves : Fin T → Equiv.Perm (Fin k × Fin p))
    (hlocal : ∀ t : Fin T, IsLocalMove (moves t))
    (hsat : SatisfiesTwo (fun _ : Fin k ↦ p / 2)
      (runMoves (halfRedHalfBlueConfig k p) T moves)) :
    k ≤ 8 * T ∧ (k : ℚ) / 8 ≤ (T : ℚ) := by
  have hk2 : 2 ≤ k := by obtain ⟨m, hm⟩ := heven_k; omega
  have hrun_le : ∀ n : ℕ, ∀ (ms : Fin n → Equiv.Perm (Fin k × Fin p)),
      (∀ t, IsLocalMove (ms t)) →
      leftHalfBlueCount (runMoves (halfRedHalfBlueConfig k p) n ms) ≤
        leftHalfBlueCount (halfRedHalfBlueConfig k p) + n * (2 * p) := by
    intro n
    induction n with
    | zero => intro _ _; simp [runMoves]
    | succ n ih =>
      intro ms hms
      simp only [runMoves]
      have h1 := leftHalfBlueCount_applyPerm_le hk2 (hms ⟨n, Nat.lt_succ_self n⟩)
        (runMoves (halfRedHalfBlueConfig k p) n (fun i ↦ ms ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      have h2 := ih (fun i ↦ ms ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i ↦ hms _)
      calc leftHalfBlueCount _
          ≤ leftHalfBlueCount _ + 2 * p := h1
        _ ≤ leftHalfBlueCount (halfRedHalfBlueConfig k p) + n * (2 * p) + 2 * p :=
            Nat.add_le_add_right h2 (2 * p)
        _ = leftHalfBlueCount (halfRedHalfBlueConfig k p) + (n + 1) * (2 * p) := by ring
  have h0 : leftHalfBlueCount (halfRedHalfBlueConfig k p) = 0 := by
    unfold leftHalfBlueCount
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [blueCount_eq_card]
    simp [halfRedHalfBlueConfig, hj]
  have hT_eq : leftHalfBlueCount (runMoves (halfRedHalfBlueConfig k p) T moves) =
      (k / 2) * (p / 2) := by
    unfold leftHalfBlueCount
    rw [satisfiesTwo_iff] at hsat
    have hsum_eq : ∑ j : Fin k with j.val < k / 2,
        blueCount (runMoves (halfRedHalfBlueConfig k p) T moves j) =
        ∑ _j : Fin k with _j.val < k / 2, (p / 2) :=
      Finset.sum_congr rfl fun j _ ↦ hsat j
    rw [hsum_eq, Finset.sum_const, smul_eq_mul]
    congr 1
    have hbij : (Finset.univ.filter fun j : Fin k ↦ j.val < k / 2).card =
        (Finset.range (k / 2)).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro s hs
        have hs_lt := Finset.mem_range.mp hs
        exact ⟨⟨s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_lt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hbound := hrun_le T moves hlocal
  rw [h0, zero_add, hT_eq] at hbound
  have hk_mul : k * p ≤ (8 * T) * p := by
    obtain ⟨mk, rfl⟩ := heven_k
    obtain ⟨mp, rfl⟩ := heven_p
    have h1 : (mk + mk) / 2 = mk := by omega
    have h2 : (mp + mp) / 2 = mp := by omega
    rw [h1, h2] at hbound
    have h4 : 4 * (mk * mp) ≤ 4 * (T * (2 * (mp + mp))) := Nat.mul_le_mul_left 4 hbound
    linarith
  have hk_le : k ≤ 8 * T := Nat.le_of_mul_le_mul_right hk_mul hp
  refine ⟨hk_le, ?_⟩
  have hq : (k : ℚ) ≤ 8 * (T : ℚ) := by exact_mod_cast hk_le
  linarith

end Papers.arxiv_1905_08856
