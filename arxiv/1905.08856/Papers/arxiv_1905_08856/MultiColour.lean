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

public import Papers.arxiv_1905_08856.MultiColourAlgo
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Multi-Colour Termination Theorems (Section 3 & Section 3.1)

Formalizes Theorem 3.1 for Problems P1 and P3 in $O(nk)$ steps and
Theorem 3.2 for the restricted lower-bounded Problem P2
in $O(nk)$ steps (both directly via Algorithm 4 and via the Algorithm 2 two-colour reduction of
Section 3.1 ).

## Main results

- `theorem_termination_q_P1`: Theorem 3.1 for Problem P1 in
  $T = 3 n k$ steps ($O(nk)$).
- `theorem_termination_q_P3`: Theorem 3.1 for Problem P3 in
  $T = 3 n k + 2$ steps ($O(nk)$).
- `theorem_termination_lower_bounded`: Theorem 3.2 for
  restricted Problem P2 using Algorithm 4 in $T = 3 n k$ steps ($O(nk)$).
- `theorem_termination_lower_bounded_algo2`: Section 3.1 reduction of
  restricted Problem P2 to Algorithm 2 in $T = 3 n k$ steps ($O(nk)$).
-/

public section

namespace Papers.arxiv_1905_08856

/-! ### Phase convergence and Theorem 3.1 -/

private theorem algo4Run_phases_converge {k p q : ℕ} (hk : 0 < k) (hq : 0 < q)
    {req : Fin q → Fin k → ℕ} (hpos : ∀ i : Fin q, i.val + 1 < q → ∀ j : Fin k, 0 < req i j)
    (target : Option (Config k p (Fin q)))
    {C : Config k p (Fin q)} (hvalid : IsValidP1 req C) :
    let T := 3 * (k * p) * k
    ∀ c : Fin q, ∀ j : Fin k, blockCount c (algo4Run req target C T j) = req c j := by
  intro T
  obtain ⟨hsum_eq, htot_eq⟩ := isValidP1_iff.mp hvalid
  have hsum_le : ∀ j : Fin k, ∑ c : Fin q, req c j ≤ p := fun j ↦ le_of_eq (hsum_eq j)
  have hphase : ∀ m : ℕ, m ≤ q - 1 →
      ∃ Tm : ℕ, Tm ≤ ∑ c : Fin q with c.val < m, 3 * (totalCount c C * (k - 1)) ∧
        ∀ c : Fin q, c.val < m → ∀ j : Fin k,
          blockCount c (algo4Run req target C Tm j) = req c j := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨0, Nat.zero_le _, fun c hc ↦ ?_⟩
      omega
    | succ m ih =>
      obtain ⟨Tm, hTm_le, hTm_pref⟩ := ih (by omega)
      set i : Fin q := ⟨m, by omega⟩
      have hi_lt : i.val + 1 < q := by dsimp only [i]; omega
      have hsum_split : (∑ c : Fin q with c.val < m + 1, 3 * (totalCount c C * (k - 1))) =
          (∑ c : Fin q with c.val < m, 3 * (totalCount c C * (k - 1))) +
            3 * (totalCount i C * (k - 1)) := by
        have hset : (Finset.univ.filter fun c : Fin q ↦ c.val < m + 1) =
            insert i (Finset.univ.filter fun c : Fin q ↦ c.val < m) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            by_cases heq : c.val = m
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (by omega)
          · rintro (rfl | h)
            · dsimp only [i]; omega
            · omega
        have hnot : i ∉ Finset.univ.filter fun c : Fin q ↦ c.val < m := by simp [i]
        rw [hset, Finset.sum_insert hnot, add_comm]
      by_cases hk2 : 2 ≤ k
      · have hp_pos : 0 < p := by
          have h1 := hpos i hi_lt ⟨0, hk⟩
          have h2 : req i ⟨0, hk⟩ ≤ p := req_le_of_sum_le hsum_le i ⟨0, hk⟩
          omega
        set Cm := algo4Run req target C Tm
        have htot_m : totalCount i Cm = totalCount i C := by
          dsimp only [Cm]; rw [algo4Run_eq]; exact totalCount_algo4RunFrom req target 0 i C Tm
        set Δ := 3 * (totalCount i C * (k - 1))
        refine ⟨Tm + Δ, by rw [hsum_split]; omega, ?_⟩
        have hpref_i : ∀ ℓ : Fin q, ℓ < i → ∀ j : Fin k, blockCount ℓ (Cm j) = req ℓ j :=
          fun ℓ hℓ ↦ hTm_pref ℓ hℓ
        have hrun_add : algo4Run req target C (Tm + Δ) = algo4RunFrom req target Tm Cm Δ := by
          rw [algo4Run_eq, algo4RunFrom_add, Nat.zero_add, ← algo4Run_eq]
        rw [hrun_add]
        obtain ⟨hpres, hcoupl⟩ := algo4RunFrom_projColour_blueCount hk2 req hsum_le target Tm Cm
          i hi_lt hpref_i Δ
        have hexcess : ∑ j : Fin k, req i j ≤ totalBlue (projColour i Cm) := by
          rw [totalBlue_projColour, htot_m, htot_eq i]
        obtain ⟨hge, hstay⟩ := cappedRunFrom_terminates_excess hk hp_pos
          (req_le_of_sum_le hsum_le i) (hpos i hi_lt) Tm hexcess
        set Δ₀ := (if k % 2 = 0 then 2 else 3) * (totalBlue (projColour i Cm) * (k - 1))
        have hΔ₀_le : Δ₀ ≤ Δ := by
          have h1 : (if k % 2 = 0 then 2 else 3) ≤ 3 := by split_ifs <;> omega
          have h2 : totalBlue (projColour i Cm) = totalCount i C := by
            rw [totalBlue_projColour, htot_m]
          dsimp only [Δ₀, Δ]
          rw [h2]
          exact Nat.mul_le_mul_right _ h1
        have hconst := (hstay Δ hΔ₀_le).2
        have hge_i : ∀ j : Fin k, req i j ≤ blockCount i (algo4RunFrom req target Tm Cm Δ j) := by
          intro j
          rw [hcoupl j, hconst]
          exact hge j
        have heq_i : ∀ j : Fin k, blockCount i (algo4RunFrom req target Tm Cm Δ j) = req i j := by
          intro j
          by_contra hne
          have hgt : req i j < blockCount i (algo4RunFrom req target Tm Cm Δ j) :=
            lt_of_le_of_ne (hge_i j) (Ne.symm hne)
          have hstrict : ∑ j' : Fin k, req i j' <
              ∑ j' : Fin k, blockCount i (algo4RunFrom req target Tm Cm Δ j') :=
            Finset.sum_lt_sum (fun j' _ ↦ hge_i j') ⟨j, Finset.mem_univ j, hgt⟩
          have htot_end : ∑ j' : Fin k, blockCount i (algo4RunFrom req target Tm Cm Δ j') =
              ∑ j' : Fin k, req i j' := by
            rw [← totalCount_eq_sum, totalCount_algo4RunFrom, htot_m, htot_eq i]
          omega
        intro c hc j
        by_cases hcm : c.val < m
        · exact hpres c hcm j
        · have hci : c = i := Fin.ext (by dsimp only [i]; omega)
          rw [hci]; exact heq_i j
      · have hk1 : k = 1 := by omega
        refine ⟨Tm, by rw [hsum_split]; omega, fun c _ j ↦ ?_⟩
        have htot_eq_blk : totalCount c (algo4Run req target C Tm) =
            blockCount c (algo4Run req target C Tm j) := by
          rw [totalCount_eq_sum]
          have : (Finset.univ : Finset (Fin k)) = {j} := by
            ext j'; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
          rw [this, Finset.sum_singleton]
        have hreq_eq_blk : ∑ j' : Fin k, req c j' = req c j := by
          have : (Finset.univ : Finset (Fin k)) = {j} := by
            ext j'; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
          rw [this, Finset.sum_singleton]
        rw [← htot_eq_blk, algo4Run_eq, totalCount_algo4RunFrom, htot_eq c, hreq_eq_blk]
  obtain ⟨Tq, hTq_le, hTq_pref⟩ := hphase (q - 1) le_rfl
  have hTq_all : ∀ c : Fin q, ∀ j : Fin k, blockCount c (algo4Run req target C Tq j) = req c j := by
    intro c j
    by_cases hc : c.val < q - 1
    · exact hTq_pref c hc j
    · have hc_val : c.val = q - 1 := by have := c.isLt; omega
      have hsum_blk : ∑ x : Fin q, blockCount x (algo4Run req target C Tq j) = p :=
        sum_blockCount_eq _
      have hsum_req : ∑ x : Fin q, req x j = p := hsum_eq j
      have hsplit : ∀ f : Fin q → ℕ,
          ∑ x : Fin q, f x = (∑ x : Fin q with x.val < q - 1, f x) + f c := by
        intro f
        have huniv : (Finset.univ : Finset (Fin q)) =
            insert c (Finset.univ.filter fun x : Fin q ↦ x.val < q - 1) := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
          by_cases hx : x.val < q - 1
          · exact Or.inr hx
          · exact Or.inl (Fin.ext (by have := x.isLt; omega))
        have hnot : c ∉ Finset.univ.filter fun x : Fin q ↦ x.val < q - 1 := by simp [hc]
        conv_lhs => rw [huniv]
        rw [Finset.sum_insert hnot, add_comm]
      have heq_lt : (∑ x : Fin q with x.val < q - 1,
            blockCount x (algo4Run req target C Tq j)) =
          ∑ x : Fin q with x.val < q - 1, req x j :=
        Finset.sum_congr rfl fun x hx ↦ hTq_pref x (Finset.mem_filter.mp hx).2 j
      rw [hsplit (fun x ↦ blockCount x (algo4Run req target C Tq j)), heq_lt] at hsum_blk
      rw [hsplit (fun x ↦ req x j)] at hsum_req
      omega
  have hTq_bound : Tq ≤ T := by
    calc Tq
        ≤ ∑ c : Fin q with c.val < q - 1, 3 * (totalCount c C * (k - 1)) := hTq_le
      _ ≤ ∑ c : Fin q, 3 * (totalCount c C * (k - 1)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 3 * ((∑ c : Fin q, totalCount c C) * (k - 1)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 3 * ((k * p) * (k - 1)) := by rw [sum_totalCount_eq C]
      _ ≤ 3 * ((k * p) * k) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (k * p) (Nat.sub_le k 1))
      _ = T := by dsimp only [T]; ring
  have hpres_all : ∀ D : Config k p (Fin q),
      (∀ c : Fin q, ∀ j : Fin k, blockCount c (D j) = req c j) →
      ∀ r : ℕ, ∀ c : Fin q, ∀ j : Fin k, blockCount c (algo4Step req target r D j) = req c j := by
    intro D hD r c j
    by_cases hk2 : 2 ≤ k
    · rw [algo4Step_eq_applyPerm, algo4RoundPerm_of_ge_two hk2]
      by_cases hlt : relOffset r j < 2 * (k / 2)
      · set m : Fin (k / 2) := ⟨relOffset r j / 2, by omega⟩
        have hfm_none : firstMismatch (fun x ↦ req x (windowLeft r m))
            (fun x ↦ req x (windowRight r m))
            (D (windowLeft r m)) (D (windowRight r m)) = none := by
          rw [firstMismatch_eq_none_iff]
          intro x _; exact ⟨hD x _, hD x _⟩
        by_cases heven : relOffset r j % 2 = 0
        · have hj : j = windowLeft r m := (windowLeft_eq_of_relOffset r hlt heven).symm
          rw [hj, applyPerm_roundPerm_windowLeft, algo3WindowPerm_of_none hfm_none]
          cases target with
          | none =>
            rw [Option.map_none, applyWindowLeft_one]; exact hD c (windowLeft r m)
          | some P =>
            rw [Option.map_some, blockCount_applyWindowLeft_blockPairPerm]
            exact hD c (windowLeft r m)
        · have hodd : relOffset r j % 2 = 1 := by omega
          have hj : j = windowRight r m := (windowRight_eq_of_relOffset r hlt hodd).symm
          rw [hj, applyPerm_roundPerm_windowRight, algo3WindowPerm_of_none hfm_none]
          cases target with
          | none =>
            rw [Option.map_none, applyWindowRight_one]; exact hD c (windowRight r m)
          | some P =>
            rw [Option.map_some, blockCount_applyWindowRight_blockPairPerm]
            exact hD c (windowRight r m)
      · rw [applyPerm_roundPerm_outside r _ D hlt]; exact hD c j
    · cases target with
      | none =>
        rw [algo4Step_eq_applyPerm, algo4RoundPerm_lt_two_none hk2, applyPerm_one]
        exact hD c j
      | some P =>
        rw [blockCount_eq_card, ← hD c j, blockCount_eq_card]
        set σ := rearrangeBlockPerm (D j) (P j)
        refine Finset.card_bij (fun s _ ↦ σ.symm s) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          rwa [algo4Step_lt_two_some hk2] at hs
        · intro _ _ _ _ h; exact σ.symm.injective h
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          refine ⟨σ s, ?_, Equiv.symm_apply_apply σ s⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, algo4Step_lt_two_some hk2]
          have hσ : (rearrangeBlockPerm (D j) (P j)).symm (σ s) = s := Equiv.symm_apply_apply σ s
          rw [hσ]
          exact hs
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hTq_bound
  rw [hd]
  have hstay_all : ∀ n : ℕ, ∀ c : Fin q, ∀ j : Fin k,
      blockCount c (algo4Run req target C (Tq + n) j) = req c j := by
    intro n
    induction n with
    | zero => exact hTq_all
    | succ n ih =>
      rw [← Nat.add_assoc, algo4Run_eq, algo4RunFrom_succ, ← algo4Run_eq]
      exact hpres_all _ ih _
  exact hstay_all d

/-- **Theorem 3.1, Problem P1**:
given $k > 0$, $q > 0$, positive requirements $n_i(j) > 0$ for all $1 \le i \le q - 1$ and all
blocks $j$, and a valid initial configuration `C` for Problem P1, Algorithm 4 reaches a
configuration satisfying Problem P1 within
$T = 3 n k$ steps ($O(nk)$ where $n = k p$), and no agent ever moves again thereafter. -/
theorem theorem_termination_q_P1 {k p q : ℕ} (hk : 0 < k) (hq : 0 < q)
    {req : Fin q → Fin k → ℕ} (hpos : ∀ i : Fin q, i.val + 1 < q → ∀ j : Fin k, 0 < req i j)
    {C : Config k p (Fin q)} (hvalid : IsValidP1 req C) :
    let T := 3 * (k * p) * k
    SatisfiesP1 req (algo4Run req none C T) ∧
      ∀ t : ℕ, T ≤ t →
        algo4RoundPerm req none t (algo4Run req none C t) = 1 ∧
          algo4Run req none C t = algo4Run req none C T := by
  intro T
  have hsat : SatisfiesP1 req (algo4Run req none C T) :=
    satisfiesP1_iff.mpr (algo4Run_phases_converge hk hq hpos none hvalid)
  have hperm1 : ∀ D : Config k p (Fin q), SatisfiesP1 req D →
      ∀ r : ℕ, algo4RoundPerm req none r D = 1 := by
    intro D hD r
    rw [satisfiesP1_iff] at hD
    by_cases hk2 : 2 ≤ k
    · rw [algo4RoundPerm_of_ge_two hk2]
      apply roundPerm_eq_one_of_all_one
      intro m
      have hfm : firstMismatch (fun i ↦ req i (windowLeft r m))
          (fun i ↦ req i (windowRight r m)) (D (windowLeft r m)) (D (windowRight r m)) = none := by
        rw [firstMismatch_eq_none_iff]
        intro i _; exact ⟨hD i _, hD i _⟩
      rw [algo3WindowPerm_of_none hfm, Option.map_none]
    · exact algo4RoundPerm_lt_two_none hk2 req r D
  refine ⟨hsat, fun t ht ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hconst : ∀ n : ℕ, algo4Run req none C (T + n) = algo4Run req none C T := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, algo4Run_eq, algo4RunFrom_succ, ← algo4Run_eq, ih,
        algo4Step_eq_applyPerm, hperm1 _ hsat, applyPerm_one]
  refine ⟨?_, hconst m⟩
  rw [hconst m]
  exact hperm1 _ hsat _

/-- **Theorem 3.1, Problem P3**:
given $k > 0$, $q > 0$, a target pattern configuration `P` with positive counts
$n_i(P_j) > 0$ for all $1 \le i \le q - 1$ and all blocks $j$, and a valid initial configuration
`C` for Problem P3, Algorithm 4 reaches `C_T = P` within
$T = 3 n k + 2$ steps ($O(nk)$ where $n = k p$), and no agent ever moves again thereafter. -/
theorem theorem_termination_q_P3 {k p q : ℕ} (hk : 0 < k) (hq : 0 < q)
    {P C : Config k p (Fin q)}
    (hpos : ∀ i : Fin q, i.val + 1 < q → ∀ j : Fin k, 0 < blockCount i (P j))
    (hvalid : IsValidP3 P C) :
    let req : Fin q → Fin k → ℕ := fun i j ↦ blockCount i (P j)
    let T := 3 * (k * p) * k + 2
    SatisfiesP3 P (algo4Run req (some P) C T) ∧
      ∀ t : ℕ, T ≤ t →
        algo4RoundPerm req (some P) t (algo4Run req (some P) C t) = 1 ∧
          algo4Run req (some P) C t = algo4Run req (some P) C T := by
  intro req T
  have hvalP1 : IsValidP1 req C := by
    rw [isValidP1_iff]
    refine ⟨fun j ↦ sum_blockCount_eq (P j), fun i ↦ ?_⟩
    rw [isValidP3_iff.mp hvalid i, totalCount_eq_sum]
  set T₁ := 3 * (k * p) * k
  have hcnt_T₁ : ∀ c : Fin q, ∀ j : Fin k,
      blockCount c (algo4Run req (some P) C T₁ j) = blockCount c (P j) :=
    algo4Run_phases_converge hk hq hpos (some P) hvalP1
  have hrearr_step : ∀ (D : Config k p (Fin q)),
      (∀ c : Fin q, ∀ j : Fin k, blockCount c (D j) = blockCount c (P j)) →
      ∀ r : ℕ,
        (∀ c : Fin q, ∀ j : Fin k, blockCount c (algo4Step req (some P) r D j) =
          blockCount c (P j)) ∧
        (∀ j : Fin k, D j = P j → algo4Step req (some P) r D j = P j) ∧
        (∀ j : Fin k, (2 ≤ k → relOffset r j < 2 * (k / 2)) →
          algo4Step req (some P) r D j = P j) := by
    intro D hD r
    have hwin_eq : ∀ (hk2 : 2 ≤ k) (m : Fin (k / 2)),
        algo4Step req (some P) r D (windowLeft r m) = P (windowLeft r m) ∧
        algo4Step req (some P) r D (windowRight r m) = P (windowRight r m) := by
      intro hk2 m
      have hfm : firstMismatch (fun i ↦ req i (windowLeft r m))
          (fun i ↦ req i (windowRight r m)) (D (windowLeft r m)) (D (windowRight r m)) = none := by
        rw [firstMismatch_eq_none_iff]
        intro i _; exact ⟨hD i _, hD i _⟩
      rw [algo4Step_eq_applyPerm, algo4RoundPerm_of_ge_two hk2]
      constructor
      · rw [applyPerm_roundPerm_windowLeft, algo3WindowPerm_of_none hfm, Option.map_some]
        funext s
        rw [applyWindowLeft_blockPairPerm]
        exact rearrangeBlockPerm_apply_symm (fun c ↦ hD c (windowLeft r m)) s
      · rw [applyPerm_roundPerm_windowRight, algo3WindowPerm_of_none hfm, Option.map_some]
        funext s
        rw [applyWindowRight_blockPairPerm]
        exact rearrangeBlockPerm_apply_symm (fun c ↦ hD c (windowRight r m)) s
    have hcov : ∀ j : Fin k, (2 ≤ k → relOffset r j < 2 * (k / 2)) →
        algo4Step req (some P) r D j = P j := by
      intro j hj
      by_cases hk2 : 2 ≤ k
      · have hlt := hj hk2
        set m : Fin (k / 2) := ⟨relOffset r j / 2, by omega⟩
        by_cases heven : relOffset r j % 2 = 0
        · rw [← windowLeft_eq_of_relOffset r hlt heven]; exact (hwin_eq hk2 m).1
        · rw [← windowRight_eq_of_relOffset r hlt (by omega)]; exact (hwin_eq hk2 m).2
      · funext s
        rw [algo4Step_lt_two_some hk2]
        exact rearrangeBlockPerm_apply_symm (fun c ↦ hD c j) s
    refine ⟨?_, ?_, hcov⟩
    · intro c j
      by_cases hk2 : 2 ≤ k
      · by_cases hlt : relOffset r j < 2 * (k / 2)
        · rw [hcov j (fun _ ↦ hlt)]
        · rw [algo4Step_eq_applyPerm, algo4RoundPerm_of_ge_two hk2,
            applyPerm_roundPerm_outside r _ D hlt]
          exact hD c j
      · rw [hcov j (fun h ↦ absurd h hk2)]
    · intro j hDj
      by_cases hk2 : 2 ≤ k
      · by_cases hlt : relOffset r j < 2 * (k / 2)
        · exact hcov j (fun _ ↦ hlt)
        · rw [algo4Step_eq_applyPerm, algo4RoundPerm_of_ge_two hk2,
            applyPerm_roundPerm_outside r _ D hlt, hDj]
      · exact hcov j (fun h ↦ absurd h hk2)
  set D₀ := algo4Run req (some P) C T₁
  set D₁ := algo4Step req (some P) T₁ D₀
  set D₂ := algo4Step req (some P) (T₁ + 1) D₁
  have hD₂_eq : algo4Run req (some P) C T = D₂ := by
    dsimp only [D₂, D₁, D₀, T]
    rw [algo4Run_eq, algo4RunFrom_succ, algo4RunFrom_succ, Nat.zero_add, Nat.zero_add,
      ← algo4Run_eq]
  obtain ⟨hcnt_D₁, _, hcov_D₁⟩ := hrearr_step D₀ hcnt_T₁ T₁
  obtain ⟨_, hpres_D₂, hcov_D₂⟩ := hrearr_step D₁ hcnt_D₁ (T₁ + 1)
  have hD₂_P : D₂ = P := by
    funext j
    by_cases hk2 : 2 ≤ k
    · by_cases hlt1 : relOffset T₁ j < 2 * (k / 2)
      · exact hpres_D₂ j (hcov_D₁ j (fun _ ↦ hlt1))
      · apply hcov_D₂ j
        intro _
        have hlt_k : relOffset T₁ j < k := relOffset_lt T₁ j
        have hlast : relOffset T₁ j = k - 1 := by omega
        rw [relOffset_succ_round, hlast]
        have h1 : k - 1 + k - 1 = (k - 2) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    · exact hcov_D₂ j (fun h ↦ absurd h hk2)
  have hsat : SatisfiesP3 P (algo4Run req (some P) C T) := by
    rw [satisfiesP3_iff, hD₂_eq, hD₂_P]
  have hperm1 : ∀ r : ℕ, algo4RoundPerm req (some P) r P = 1 := by
    intro r
    by_cases hk2 : 2 ≤ k
    · rw [algo4RoundPerm_of_ge_two hk2]
      apply roundPerm_eq_one_of_all_one
      intro m
      have hfm : firstMismatch (fun i ↦ req i (windowLeft r m))
          (fun i ↦ req i (windowRight r m))
          (P (windowLeft r m)) (P (windowRight r m)) = none := by
        rw [firstMismatch_eq_none_iff]
        intro i _; exact ⟨rfl, rfl⟩
      rw [algo3WindowPerm_of_none hfm, Option.map_some]
      dsimp only
      rw [rearrangeBlockPerm_self, rearrangeBlockPerm_self, blockPairPerm_one]
    · exact algo4RoundPerm_lt_two_some_self hk2 req P r
  refine ⟨hsat, fun t ht ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hconst : ∀ n : ℕ, algo4Run req (some P) C (T + n) = algo4Run req (some P) C T := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, algo4Run_eq, algo4RunFrom_succ, ← algo4Run_eq, ih,
        algo4Step_eq_applyPerm, satisfiesP3_iff.mp hsat, hperm1, applyPerm_one]
  refine ⟨?_, hconst m⟩
  rw [hconst m, satisfiesP3_iff.mp hsat]
  exact hperm1 _

/-! ### Section 3.1: lower-bounded Problem P2 -/

/-- **Theorem 3.2**:
for the restricted lower-bounded Problem P2 where $n_1(j) > 0$ and $n_i(j) = 0$ for all
$2 \le i \le q$ and all blocks $j$, given any valid input configuration `C` for Problem P2,
Algorithm 4 terminates within $T = 3 n k$ steps ($O(nk)$ where
$n = k p$) in a configuration satisfying Problem P2 ($n_i(S_j) \ge n_i(j)$ for all $i, j$),
and no agent ever moves again thereafter. -/
theorem theorem_termination_lower_bounded {k p q : ℕ} (hk : 0 < k) (hq : 0 < q)
    {req : Fin q → Fin k → ℕ}
    (hpos0 : ∀ j : Fin k, 0 < req ⟨0, hq⟩ j)
    (hzero : ∀ i : Fin q, 0 < i.val → ∀ j : Fin k, req i j = 0)
    {C : Config k p (Fin q)} (hvalid : IsValidP2 req C) :
    let T := 3 * (k * p) * k
    SatisfiesP2 req (algo4Run req none C T) ∧
      ∀ t : ℕ, T ≤ t →
        algo4RoundPerm req none t (algo4Run req none C t) = 1 ∧
          algo4Run req none C t = algo4Run req none C T := by
  intro T
  obtain ⟨hsum_le, hexcess_all⟩ := isValidP2_iff.mp hvalid
  set c0 : Fin q := ⟨0, hq⟩
  have hperm1_of_sat : ∀ D : Config k p (Fin q), SatisfiesP2 req D →
      ∀ r : ℕ, algo4RoundPerm req none r D = 1 := by
    intro D hD r
    rw [satisfiesP2_iff] at hD
    by_cases hk2 : 2 ≤ k
    · rw [algo4RoundPerm_of_ge_two hk2]
      apply roundPerm_eq_one_of_all_one
      intro m
      rw [Option.map_none]
      exact algo3WindowPerm_of_ge (fun i ↦ hD i (windowLeft r m))
    · exact algo4RoundPerm_lt_two_none hk2 req r D
  have hsat : SatisfiesP2 req (algo4Run req none C T) := by
    rw [satisfiesP2_iff]
    intro i j
    by_cases hi0 : 0 < i.val
    · rw [hzero i hi0 j]; exact Nat.zero_le _
    · have hi_eq : i = c0 := Fin.ext (by dsimp only [c0]; omega)
      rw [hi_eq]
      by_cases hq2 : 2 ≤ q
      · by_cases hk2 : 2 ≤ k
        · have hc0_lt : c0.val + 1 < q := by dsimp only [c0]; omega
          have hpref0 : ∀ ℓ : Fin q, ℓ < c0 → ∀ j' : Fin k, blockCount ℓ (C j') = req ℓ j' := by
            intro ℓ hℓ; exact absurd hℓ (by dsimp only [c0]; intro h; exact Nat.not_lt_zero _ h)
          obtain ⟨_, hcoupl⟩ := algo4RunFrom_projColour_blueCount hk2 req hsum_le none 0 C c0
            hc0_lt hpref0 T
          have hreq0 : ∀ j' : Fin k, req c0 j' ≤ p := req_le_of_sum_le hsum_le c0
          have hp_pos : 0 < p := by
            have := hpos0 ⟨0, hk⟩; have := hreq0 ⟨0, hk⟩; omega
          have hexcess0 : ∑ j' : Fin k, req c0 j' ≤ totalBlue (projColour c0 C) := by
            rw [totalBlue_projColour]; exact hexcess_all c0
          obtain ⟨hge, hstay⟩ := cappedRunFrom_terminates_excess hk hp_pos hreq0 hpos0 0 hexcess0
          set T₀ := (if k % 2 = 0 then 2 else 3) * (totalBlue (projColour c0 C) * (k - 1))
          have hT₀_le : T₀ ≤ T := by
            have hstep : (if k % 2 = 0 then 2 else 3) ≤ 3 := by split_ifs <;> omega
            have htb : totalBlue (projColour c0 C) ≤ k * p := totalBlue_le _
            have hmul : totalBlue (projColour c0 C) * (k - 1) ≤ (k * p) * k :=
              Nat.mul_le_mul htb (Nat.sub_le k 1)
            calc T₀
                ≤ 3 * (totalBlue (projColour c0 C) * (k - 1)) := Nat.mul_le_mul_right _ hstep
              _ ≤ 3 * ((k * p) * k) := Nat.mul_le_mul_left 3 hmul
              _ = T := by dsimp only [T]; ring
          have hconst := (hstay T hT₀_le).2
          rw [algo4Run_eq, hcoupl j, hconst]
          exact hge j
        · have hk1 : k = 1 := by omega
          have htot_eq_blk : totalCount c0 (algo4Run req none C T) =
              blockCount c0 (algo4Run req none C T j) := by
            rw [totalCount_eq_sum]
            have : (Finset.univ : Finset (Fin k)) = {j} := by
              ext j'; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
            rw [this, Finset.sum_singleton]
          have hreq_eq_blk : ∑ j' : Fin k, req c0 j' = req c0 j := by
            have : (Finset.univ : Finset (Fin k)) = {j} := by
              ext j'; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
            rw [this, Finset.sum_singleton]
          rw [← htot_eq_blk, algo4Run_eq, totalCount_algo4RunFrom, ← hreq_eq_blk]
          exact hexcess_all c0
      · have hq1 : q = 1 := by omega
        have hblk_p : blockCount c0 (algo4Run req none C T j) = p := by
          rw [blockCount_eq_card]
          have huniv : (Finset.univ.filter fun r : Fin p ↦
              algo4Run req none C T j r = c0) = Finset.univ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            ext; dsimp only [c0]; have := (algo4Run req none C T j r).isLt; omega
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        rw [hblk_p]
        exact req_le_of_sum_le hsum_le c0 j
  refine ⟨hsat, fun t ht ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hconst : ∀ n : ℕ, algo4Run req none C (T + n) = algo4Run req none C T := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, algo4Run_eq, algo4RunFrom_succ, ← algo4Run_eq, ih,
        algo4Step_eq_applyPerm, hperm1_of_sat _ hsat, applyPerm_one]
  refine ⟨?_, hconst m⟩
  rw [hconst m]
  exact hperm1_of_sat _ hsat _

/-- **Section 3.1, Algorithm 2 two-colour reduction**:
collapsing all colours $\{c_2, \ldots, c_q\}$ to red (`projColour ⟨0, hq⟩ C`) and running
Algorithm 2 also solves the restricted lower-bounded Problem P2
within $T = 3 n k$ steps ($O(nk)$), and no agent ever moves again thereafter. -/
theorem theorem_termination_lower_bounded_algo2 {k p q : ℕ} (hk : 0 < k) (hq : 0 < q)
    {req : Fin q → Fin k → ℕ}
    (hpos0 : ∀ j : Fin k, 0 < req ⟨0, hq⟩ j)
    {C : Config k p (Fin q)} (hvalid : IsValidP2 req C) :
    let c0 : Fin q := ⟨0, hq⟩
    let hnb : ∀ j : Fin k, req c0 j ≤ p :=
      req_le_of_sum_le (isValidP2_iff.mp hvalid).1 c0
    let T := 3 * (k * p) * k
    (∀ j : Fin k, req c0 j ≤ blueCount (algo2Run (req c0) hnb (projColour c0 C) T j)) ∧
      ∀ t : ℕ, T ≤ t →
        algo2RoundPerm (req c0) hnb t (algo2Run (req c0) hnb (projColour c0 C) t) = 1 ∧
          algo2Run (req c0) hnb (projColour c0 C) t =
            algo2Run (req c0) hnb (projColour c0 C) T := by
  intro c0 hnb T
  have hexcess : ∑ j : Fin k, req c0 j ≤ totalBlue (projColour c0 C) := by
    rw [totalBlue_projColour]
    exact (isValidP2_iff.mp hvalid).2 c0
  obtain ⟨hge, hstay⟩ := cappedRunFrom_terminates_excess hk (minBlueReq_pos hk hpos0) hnb hpos0 0
    hexcess
  set T₀ := (if k % 2 = 0 then 2 else 3) * (totalBlue (projColour c0 C) * (k - 1))
  have hT₀_le : T₀ ≤ T := by
    have hstep : (if k % 2 = 0 then 2 else 3) ≤ 3 := by split_ifs <;> omega
    have htb : totalBlue (projColour c0 C) ≤ k * p := totalBlue_le _
    have hmul : totalBlue (projColour c0 C) * (k - 1) ≤ (k * p) * k :=
      Nat.mul_le_mul htb (Nat.sub_le k 1)
    calc T₀
        ≤ 3 * (totalBlue (projColour c0 C) * (k - 1)) := Nat.mul_le_mul_right _ hstep
      _ ≤ 3 * ((k * p) * k) := Nat.mul_le_mul_left 3 hmul
      _ = T := by dsimp only [T]; ring
  have hconst_T := (hstay T hT₀_le).2
  refine ⟨fun j ↦ ?_, fun t ht ↦ ?_⟩
  · rw [algo2Run_eq, algo2RunFrom_eq, hconst_T]; exact hge j
  · have ht' := hstay t (le_trans hT₀_le ht)
    rw [← hconst_T] at ht'
    simpa only [Nat.zero_add, algo2Run_eq, algo2RunFrom_eq, algo2RoundPerm_eq] using ht'

end Papers.arxiv_1905_08856
