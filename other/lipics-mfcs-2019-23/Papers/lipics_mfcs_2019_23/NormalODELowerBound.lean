module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bournez and Arnaud Durand, "Recursion
   Schemes, Discrete Differential Equations and Characterization of Polynomial Time Computations",
   lipics-mfcs-2019-23, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.23. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_23.NormalODE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lower Bound and Literal Refutation of Theorem 40 (Section 6, Part 4)

Formalizes the polynomial-interval counting lower bound proving that parity `y ↦ (y 0 % 2 : ℤ)`
cannot be represented by any normal linear length-ODE at clock `ℓ(y)^c`, yielding a literal
refutation of Theorem 40 of Bournez and Durand (MFCS 2019).
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing.MultiTapeTM ComputableInPolyTime Cslib

private def SgPoly.sgSize {V : Type*} : SgPoly V → ℕ
  | .var _ | .const _ => 1
  | .add a b | .sub a b | .mul a b => a.sgSize + b.sgSize + 1
  | .sg a => a.sgSize + 1

private theorem sgSize_pos {V : Type*} (P : SgPoly V) : 1 ≤ P.sgSize := by
  cases P <;> simp [SgPoly.sgSize]

private theorem lenZ_intSucc_cases_lb (x : ℕ) :
    (lenZ ((x + 1 : ℕ) : ℤ) - lenZ (x : ℤ) = 0 ∧
      bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ)) ∨
    (lenZ ((x + 1 : ℕ) : ℤ) - lenZ (x : ℤ) = 1 ∧
      bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ) + 1) := by
  have hdiff : bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ) ∨
      bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ) + 1 := by
    by_cases hx0 : x = 0
    · subst hx0; decide
    · have hb1 : bitLen (x : ℤ) = x.size := bitLen_eq_size_of_ne_zero hx0
      have hb2 : bitLen ((x + 1 : ℕ) : ℤ) = (x + 1).size :=
        bitLen_eq_size_of_ne_zero (Nat.succ_ne_zero x)
      rw [hb1, hb2]
      have hle1 : x.size ≤ (x + 1).size := Nat.size_le_size (Nat.le_succ x)
      have hle2 : (x + 1).size ≤ x.size + 1 := by
        have h1 : (x + 1).size ≤ max x.size 1 + 1 := Nat.size_add_le_max x 1
        have hxpos : 1 ≤ x.size := Nat.lt_size.mpr (by omega)
        omega
      omega
  rcases hdiff with heq | hsucc
  · left
    refine ⟨?_, heq⟩
    rw [lenZ_eq, lenZ_eq, heq, sub_self]
  · right
    refine ⟨?_, hsucc⟩
    rw [lenZ_eq, lenZ_eq, hsucc, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

private theorem interval_avoid_finset :
    ∀ (n a b : ℕ) (S : Finset ℕ),
      a < b → S.card ≤ n →
      ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
        (∀ y, a' ≤ y → y < b' - 1 → y ∉ S) ∧
        b - a ≤ (n + 1) * (b' - a') := by
  intro n
  induction n with
  | zero =>
    intro a b S hab hcard
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨a, b, le_rfl, hab, le_rfl, fun y _ _ => by simp [hS0], ?_⟩
    simp
  | succ n ih =>
    intro a b S hab hcard
    let T := S ∩ Finset.Ico a (b - 1)
    by_cases hne : T.Nonempty
    · let m := T.min' hne
      have hm_mem : m ∈ T := Finset.min'_mem T hne
      have hm_S : m ∈ S := (Finset.mem_inter.mp hm_mem).1
      have hm_Ico : m ∈ Finset.Ico a (b - 1) := (Finset.mem_inter.mp hm_mem).2
      rw [Finset.mem_Ico] at hm_Ico
      have hleft_avoid : ∀ y, a ≤ y → y < (m + 1) - 1 → y ∉ S := by
        intro y hy1 hy2 hyS
        have hyT : y ∈ T := Finset.mem_inter.mpr ⟨hyS, Finset.mem_Ico.mpr ⟨hy1, by omega⟩⟩
        have hle := Finset.min'_le T y hyT
        change m ≤ y at hle
        omega
      let S' := S.filter (fun y => m < y)
      have hm_nmem : m ∉ S.filter (fun y => m < y) := by simp
      have hsub : S' ⊂ S := by
        refine (Finset.filter_subset _ _).ssubset_of_ne ?_
        intro heq
        change m ∉ S.filter (fun y => m < y) at hm_nmem
        rw [heq] at hm_nmem
        exact hm_nmem hm_S
      have hcard' : S'.card ≤ n :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub) hcard)
      obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hav₂, hlen₂⟩ := ih (m + 1) b S' (by omega) hcard'
      have hav₂' : ∀ y, a₂ ≤ y → y < b₂ - 1 → y ∉ S := by
        intro y hy1 hy2 hyS
        have hy_gt : m < y := by omega
        exact hav₂ y hy1 hy2 (Finset.mem_filter.mpr ⟨hyS, hy_gt⟩)
      by_cases hcmp : m + 1 - a ≤ b₂ - a₂
      · refine ⟨a₂, b₂, by omega, hab₂, hb₂, hav₂', ?_⟩
        calc b - a = (m + 1 - a) + (b - (m + 1)) := by omega
          _ ≤ (b₂ - a₂) + (n + 1) * (b₂ - a₂) := Nat.add_le_add hcmp hlen₂
          _ = (n + 1 + 1) * (b₂ - a₂) := by ring
      · refine ⟨a, m + 1, le_rfl, by omega, by omega, hleft_avoid, ?_⟩
        have hcmp2 : b₂ - a₂ ≤ m + 1 - a := by omega
        calc b - a = (m + 1 - a) + (b - (m + 1)) := by omega
          _ ≤ (m + 1 - a) + (n + 1) * (b₂ - a₂) := Nat.add_le_add_left hlen₂ _
          _ ≤ (m + 1 - a) + (n + 1) * (m + 1 - a) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hcmp2) _
          _ = (n + 1 + 1) * (m + 1 - a) := by ring
    · refine ⟨a, b, le_rfl, hab, le_rfl, fun y hy1 hy2 hyS => ?_, ?_⟩
      · apply hne
        exact ⟨y, Finset.mem_inter.mpr ⟨hyS, Finset.mem_Ico.mpr ⟨hy1, hy2⟩⟩⟩
      · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem interval_const_sign_of_poly (P : Polynomial ℤ) (a b : ℕ) (hab : a < b) :
    ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      (∀ y₁ y₂, a' ≤ y₁ → y₁ < b' → a' ≤ y₂ → y₂ < b' →
        sgInt (P.eval (y₁ : ℤ)) = sgInt (P.eval (y₂ : ℤ))) ∧
      b - a ≤ (3 * P.natDegree + 1) * (b' - a') := by
  by_cases hP0 : P = 0
  · refine ⟨a, b, le_rfl, hab, le_rfl, fun y₁ y₂ _ _ _ _ => ?_, ?_⟩
    · simp [hP0]
    · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · let PR : Polynomial ℝ := P.map (Int.castRingHom ℝ)
    have hPR0 : PR ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP0
    have hdeg_le : PR.roots.toFinset.card ≤ P.natDegree := by
      calc PR.roots.toFinset.card ≤ Multiset.card PR.roots := Multiset.toFinset_card_le _
        _ ≤ PR.natDegree := Polynomial.card_roots' PR
        _ ≤ P.natDegree := Polynomial.natDegree_map_le
    let S : Finset ℕ := (Finset.Ico a (b - 1)).filter
      (fun y : ℕ => decide (sgInt (P.eval (y : ℤ)) ≠ sgInt (P.eval ((y + 1 : ℕ) : ℤ))))
    let S₀ : Finset ℕ := S.filter (fun y : ℕ => decide (P.eval (y : ℤ) = 0))
    let S₁ : Finset ℕ := S.filter (fun y : ℕ => decide (P.eval ((y + 1 : ℕ) : ℤ) = 0))
    let S₂ : Finset ℕ := S.filter (fun y : ℕ =>
      decide (P.eval (y : ℤ) ≠ 0 ∧ P.eval ((y + 1 : ℕ) : ℤ) ≠ 0))
    have hS_sub : S ⊆ S₀ ∪ S₁ ∪ S₂ := by
      intro y hy
      by_cases h0 : P.eval (y : ℤ) = 0
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inl (Finset.mem_filter.mpr ⟨hy, decide_eq_true h0⟩))))
      · by_cases h1 : P.eval ((y + 1 : ℕ) : ℤ) = 0
        · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
            (.inr (Finset.mem_filter.mpr ⟨hy, decide_eq_true h1⟩))))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hy, decide_eq_true ⟨h0, h1⟩⟩))
    have hS₀_card : S₀.card ≤ PR.roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun y : ℕ => (y : ℝ)) ?_ ?_
      · intro y hy
        have h0 : P.eval (y : ℤ) = 0 := by simpa [S₀] using (Finset.mem_filter.mp hy).2
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPR0,
          Polynomial.IsRoot.def, Polynomial.eval_map]
        change Polynomial.eval₂ (Int.castRingHom ℝ) ((Int.castRingHom ℝ) (y : ℤ)) P = 0
        rw [Polynomial.eval₂_hom]
        simp [h0]
      · intro x _ y _ hxy
        exact Nat.cast_injective hxy
    have hS₁_card : S₁.card ≤ PR.roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun y : ℕ => ((y + 1 : ℕ) : ℝ)) ?_ ?_
      · intro y hy
        have h1 : P.eval ((y + 1 : ℕ) : ℤ) = 0 := by
          simpa [S₁] using (Finset.mem_filter.mp hy).2
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPR0,
          Polynomial.IsRoot.def, Polynomial.eval_map]
        change Polynomial.eval₂ (Int.castRingHom ℝ)
          ((Int.castRingHom ℝ) ((y + 1 : ℕ) : ℤ)) P = 0
        rw [Polynomial.eval₂_hom]
        change ((P.eval ((y + 1 : ℕ) : ℤ) : ℤ) : ℝ) = 0
        rw [h1]
        exact Int.cast_zero
      · intro x _ y _ hxy
        have : x + 1 = y + 1 := Nat.cast_injective hxy
        omega
    have hS₂_exists : ∀ y ∈ S₂, ∃ r : ℝ,
        (y : ℝ) < r ∧ r < ((y + 1 : ℕ) : ℝ) ∧ PR.eval r = 0 := by
      intro y hy
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hyne : sgInt (P.eval (y : ℤ)) ≠ sgInt (P.eval ((y + 1 : ℕ) : ℤ)) := by
        simpa [S] using (Finset.mem_filter.mp hyS).2
      have hnz : P.eval (y : ℤ) ≠ 0 ∧ P.eval ((y + 1 : ℕ) : ℤ) ≠ 0 := by
        simpa [S₂] using (Finset.mem_filter.mp hy).2
      have hcont : ContinuousOn (fun t : ℝ => PR.eval t) (Set.Icc (y : ℝ) ((y + 1 : ℕ) : ℝ)) :=
        PR.continuous.continuousOn
      have hle : (y : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ y
      have hev0 : PR.eval (y : ℝ) = ((P.eval (y : ℤ) : ℤ) : ℝ) := by
        rw [Polynomial.eval_map]
        change Polynomial.eval₂ (Int.castRingHom ℝ) ((Int.castRingHom ℝ) (y : ℤ)) P = _
        rw [Polynomial.eval₂_hom]
        rfl
      have hev1 : PR.eval ((y + 1 : ℕ) : ℝ) = ((P.eval ((y + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        rw [Polynomial.eval_map]
        change Polynomial.eval₂ (Int.castRingHom ℝ)
          ((Int.castRingHom ℝ) ((y + 1 : ℕ) : ℤ)) P = _
        rw [Polynomial.eval₂_hom]
        rfl
      have hopp : (P.eval (y : ℤ) < 0 ∧ 0 < P.eval ((y + 1 : ℕ) : ℤ)) ∨
          (0 < P.eval (y : ℤ) ∧ P.eval ((y + 1 : ℕ) : ℤ) < 0) := by
        have := hnz.1; have := hnz.2
        by_cases ha : 0 < P.eval (y : ℤ) <;> by_cases hb : 0 < P.eval ((y + 1 : ℕ) : ℤ)
        · simp only [sgInt_eq, ha, hb, ↓reduceIte] at hyne; exact absurd rfl hyne
        · right; exact ⟨ha, by omega⟩
        · left; exact ⟨by omega, hb⟩
        · simp only [sgInt_eq, ha, hb, ↓reduceIte] at hyne; exact absurd rfl hyne
      obtain ⟨r, hr_mem, hr_root⟩ : ∃ r ∈ Set.Icc (y : ℝ) ((y + 1 : ℕ) : ℝ), PR.eval r = 0 := by
        rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · refine intermediate_value_Icc hle hcont ?_
          rw [hev0, hev1]
          exact ⟨by exact_mod_cast ha.le, by exact_mod_cast hb.le⟩
        · refine intermediate_value_Icc' hle hcont ?_
          rw [hev0, hev1]
          exact ⟨by exact_mod_cast hb.le, by exact_mod_cast ha.le⟩
      have hr_ne0 : r ≠ (y : ℝ) := by
        intro h; subst h; rw [hev0] at hr_root
        exact hnz.1 (by exact_mod_cast hr_root)
      have hr_ne1 : r ≠ ((y + 1 : ℕ) : ℝ) := by
        intro h; rw [h, hev1] at hr_root
        exact hnz.2 (by exact_mod_cast hr_root)
      refine ⟨r, lt_of_le_of_ne hr_mem.1 (Ne.symm hr_ne0),
        lt_of_le_of_ne hr_mem.2 hr_ne1, hr_root⟩
    let rootOf : ℕ → ℝ := fun y =>
      if h : y ∈ S₂ then Classical.choose (hS₂_exists y h) else 0
    have hS₂_card : S₂.card ≤ PR.roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn rootOf ?_ ?_
      · intro y hy
        rw [Finset.mem_coe] at hy
        have hspec := Classical.choose_spec (hS₂_exists y hy)
        have hroot : rootOf y = Classical.choose (hS₂_exists y hy) := by
          dsimp only [rootOf]; split_ifs; rfl
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPR0,
          Polynomial.IsRoot.def, hroot]
        exact hspec.2.2
      · intro x hx y hy hxy
        rw [Finset.mem_coe] at hx hy
        have hx_eq : rootOf x = Classical.choose (hS₂_exists x hx) := by
          dsimp only [rootOf]; split_ifs; rfl
        have hy_eq : rootOf y = Classical.choose (hS₂_exists y hy) := by
          dsimp only [rootOf]; split_ifs; rfl
        rw [hx_eq, hy_eq] at hxy
        have hsx := Classical.choose_spec (hS₂_exists x hx)
        have hsy := Classical.choose_spec (hS₂_exists y hy)
        rw [hxy] at hsx
        have hx1 : (x : ℝ) < ((y + 1 : ℕ) : ℝ) := hsx.1.trans hsy.2.1
        have hy1 : (y : ℝ) < ((x + 1 : ℕ) : ℝ) := hsy.1.trans hsx.2.1
        have hx1' : x < y + 1 := by exact_mod_cast hx1
        have hy1' : y < x + 1 := by exact_mod_cast hy1
        omega
    have hS_card : S.card ≤ 3 * P.natDegree := by
      calc S.card ≤ (S₀ ∪ S₁ ∪ S₂).card := Finset.card_le_card hS_sub
        _ ≤ (S₀ ∪ S₁).card + S₂.card := Finset.card_union_le _ _
        _ ≤ S₀.card + S₁.card + S₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ P.natDegree + P.natDegree + P.natDegree :=
            Nat.add_le_add (Nat.add_le_add (hS₀_card.trans hdeg_le) (hS₁_card.trans hdeg_le))
              (hS₂_card.trans hdeg_le)
        _ = 3 * P.natDegree := by ring
    obtain ⟨a', b', ha', hab', hb', hav, hlen⟩ :=
      interval_avoid_finset (3 * P.natDegree) a b S hab hS_card
    have hconst : ∀ k : ℕ, a' + k < b' →
        sgInt (P.eval ((a' + k : ℕ) : ℤ)) = sgInt (P.eval (a' : ℤ)) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : a' + k < b' - 1 := by omega
        have hnmem : a' + k ∉ S := hav (a' + k) (by omega) hk'
        have hmem_Ico : a' + k ∈ Finset.Ico a (b - 1) := by
          rw [Finset.mem_Ico]; omega
        have heq_step : sgInt (P.eval ((a' + k : ℕ) : ℤ)) =
            sgInt (P.eval (((a' + k) + 1 : ℕ) : ℤ)) := by
          by_contra hne
          exact hnmem (Finset.mem_filter.mpr ⟨hmem_Ico,
            by simp only [decide_eq_true_eq]; exact hne⟩)
        rw [← Nat.add_assoc, ← heq_step, ih (by omega)]
    refine ⟨a', b', ha', hab', hb', fun y₁ y₂ hy₁a hy₁b hy₂a hy₂b => ?_, hlen⟩
    have h1 := hconst (y₁ - a') (by omega)
    have h2 := hconst (y₂ - a') (by omega)
    have hy1eq : a' + (y₁ - a') = y₁ := by omega
    have hy2eq : a' + (y₂ - a') = y₂ := by omega
    rw [hy1eq] at h1
    rw [hy2eq] at h2
    exact h1.trans h2.symm

private theorem sgPoly_const_on_subinterval {d : ℕ} (V : Fin d → Polynomial ℤ) (D : ℕ)
    (hD1 : 1 ≤ D) (hVD : ∀ i, (V i).natDegree ≤ D) (x : ℕ) :
    ∀ (E : SgPoly (LinearODEVar d 0 1)) (a b : ℕ), a < b →
      ∃ (a' b' : ℕ) (R : Polynomial ℤ),
        a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
        R.natDegree ≤ E.sgSize * D ∧
        b - a ≤ (3 * (E.sgSize * D) + 1) ^ E.sgSize * (b' - a') ∧
        ∀ y, a' ≤ y → y < b' →
          E.eval (Sum.elim (fun i => (V i).eval (y : ℤ))
            (mkLinearAuxEnv Fin.elim0 x (fun _ => y))) = R.eval (y : ℤ) := by
  intro E
  induction E with
  | var v =>
    intro a b hab
    have hmul_id : b - a ≤ (3 * (1 * D) + 1) ^ 1 * (b - a) :=
      Nat.le_mul_of_pos_left (b - a) (by rw [pow_one]; omega)
    rcases v with i | j | ⟨⟨⟩⟩ | k
    · refine ⟨a, b, V i, le_rfl, hab, le_rfl, ?_, ?_, fun _ _ _ => rfl⟩
      · simpa [SgPoly.sgSize] using hVD i
      · simpa [SgPoly.sgSize] using hmul_id
    · exact Fin.elim0 j
    · refine ⟨a, b, Polynomial.C (x : ℤ), le_rfl, hab, le_rfl, by simp [SgPoly.sgSize],
        ?_, fun _ _ _ => by simp [SgPoly.eval_var, mkLinearAuxEnv_inr_inl]⟩
      simpa [SgPoly.sgSize] using hmul_id
    · refine ⟨a, b, Polynomial.X, le_rfl, hab, le_rfl, ?_, ?_,
        fun y _ _ => by simp [SgPoly.eval_var, mkLinearAuxEnv_inr_inr]⟩
      · simpa [SgPoly.sgSize] using hD1
      · simpa [SgPoly.sgSize] using hmul_id
  | const c =>
    intro a b hab
    have hmul_id : b - a ≤ (3 * (1 * D) + 1) ^ 1 * (b - a) :=
      Nat.le_mul_of_pos_left (b - a) (by rw [pow_one]; omega)
    refine ⟨a, b, Polynomial.C c, le_rfl, hab, le_rfl, by simp [SgPoly.sgSize], ?_,
      fun _ _ _ => by simp [SgPoly.eval_const]⟩
    simpa [SgPoly.sgSize] using hmul_id
  | add P Q ihP ihQ =>
    intro a b hab
    obtain ⟨a₁, b₁, R₁, ha₁, hab₁, hb₁, hdeg₁, hlen₁, hev₁⟩ := ihP a b hab
    obtain ⟨a₂, b₂, R₂, ha₂, hab₂, hb₂, hdeg₂, hlen₂, hev₂⟩ := ihQ a₁ b₁ hab₁
    have hszP : P.sgSize ≤ (P.add Q).sgSize := by simp [SgPoly.sgSize]; omega
    have hszQ : Q.sgSize ≤ (P.add Q).sgSize := by simp [SgPoly.sgSize]; omega
    refine ⟨a₂, b₂, R₁ + R₂, ha₁.trans ha₂, hab₂, hb₂.trans hb₁, ?_, ?_, fun y hy1 hy2 => ?_⟩
    · calc (R₁ + R₂).natDegree ≤ max R₁.natDegree R₂.natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max (P.sgSize * D) (Q.sgSize * D) := max_le_max hdeg₁ hdeg₂
        _ ≤ (P.add Q).sgSize * D := by
            simp only [SgPoly.sgSize]
            exact max_le (Nat.mul_le_mul_right D (by omega)) (Nat.mul_le_mul_right D (by omega))
    · have h1 : 3 * (P.sgSize * D) + 1 ≤ 3 * ((P.add Q).sgSize * D) + 1 := by
        have := Nat.mul_le_mul_right D hszP; omega
      have h2 : 3 * (Q.sgSize * D) + 1 ≤ 3 * ((P.add Q).sgSize * D) + 1 := by
        have := Nat.mul_le_mul_right D hszQ; omega
      calc b - a ≤ (3 * (P.sgSize * D) + 1) ^ P.sgSize * (b₁ - a₁) := hlen₁
        _ ≤ (3 * (P.sgSize * D) + 1) ^ P.sgSize *
              ((3 * (Q.sgSize * D) + 1) ^ Q.sgSize * (b₂ - a₂)) :=
            Nat.mul_le_mul_left _ hlen₂
        _ ≤ (3 * ((P.add Q).sgSize * D) + 1) ^ P.sgSize *
              ((3 * ((P.add Q).sgSize * D) + 1) ^ Q.sgSize * (b₂ - a₂)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1 _)
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 _))
        _ = (3 * ((P.add Q).sgSize * D) + 1) ^ (P.sgSize + Q.sgSize) * (b₂ - a₂) := by
            rw [← mul_assoc, ← pow_add]
        _ ≤ (3 * ((P.add Q).sgSize * D) + 1) ^ (P.add Q).sgSize * (b₂ - a₂) := by
            refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ?_)
            simp [SgPoly.sgSize]
    · simp only [SgPoly.eval_add, Polynomial.eval_add]
      rw [hev₁ y (ha₂.trans hy1) (hy2.trans_le hb₂), hev₂ y hy1 hy2]
  | sub P Q ihP ihQ =>
    intro a b hab
    obtain ⟨a₁, b₁, R₁, ha₁, hab₁, hb₁, hdeg₁, hlen₁, hev₁⟩ := ihP a b hab
    obtain ⟨a₂, b₂, R₂, ha₂, hab₂, hb₂, hdeg₂, hlen₂, hev₂⟩ := ihQ a₁ b₁ hab₁
    have hszP : P.sgSize ≤ (P.sub Q).sgSize := by simp [SgPoly.sgSize]; omega
    have hszQ : Q.sgSize ≤ (P.sub Q).sgSize := by simp [SgPoly.sgSize]; omega
    refine ⟨a₂, b₂, R₁ - R₂, ha₁.trans ha₂, hab₂, hb₂.trans hb₁, ?_, ?_, fun y hy1 hy2 => ?_⟩
    · calc (R₁ - R₂).natDegree ≤ max R₁.natDegree R₂.natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ max (P.sgSize * D) (Q.sgSize * D) := max_le_max hdeg₁ hdeg₂
        _ ≤ (P.sub Q).sgSize * D := by
            simp only [SgPoly.sgSize]
            exact max_le (Nat.mul_le_mul_right D (by omega)) (Nat.mul_le_mul_right D (by omega))
    · have h1 : 3 * (P.sgSize * D) + 1 ≤ 3 * ((P.sub Q).sgSize * D) + 1 := by
        have := Nat.mul_le_mul_right D hszP; omega
      have h2 : 3 * (Q.sgSize * D) + 1 ≤ 3 * ((P.sub Q).sgSize * D) + 1 := by
        have := Nat.mul_le_mul_right D hszQ; omega
      calc b - a ≤ (3 * (P.sgSize * D) + 1) ^ P.sgSize * (b₁ - a₁) := hlen₁
        _ ≤ (3 * (P.sgSize * D) + 1) ^ P.sgSize *
              ((3 * (Q.sgSize * D) + 1) ^ Q.sgSize * (b₂ - a₂)) :=
            Nat.mul_le_mul_left _ hlen₂
        _ ≤ (3 * ((P.sub Q).sgSize * D) + 1) ^ P.sgSize *
              ((3 * ((P.sub Q).sgSize * D) + 1) ^ Q.sgSize * (b₂ - a₂)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1 _)
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 _))
        _ = (3 * ((P.sub Q).sgSize * D) + 1) ^ (P.sgSize + Q.sgSize) * (b₂ - a₂) := by
            rw [← mul_assoc, ← pow_add]
        _ ≤ (3 * ((P.sub Q).sgSize * D) + 1) ^ (P.sub Q).sgSize * (b₂ - a₂) := by
            refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ?_)
            simp [SgPoly.sgSize]
    · simp only [SgPoly.eval_sub, Polynomial.eval_sub]
      rw [hev₁ y (ha₂.trans hy1) (hy2.trans_le hb₂), hev₂ y hy1 hy2]
  | mul P Q ihP ihQ =>
    intro a b hab
    obtain ⟨a₁, b₁, R₁, ha₁, hab₁, hb₁, hdeg₁, hlen₁, hev₁⟩ := ihP a b hab
    obtain ⟨a₂, b₂, R₂, ha₂, hab₂, hb₂, hdeg₂, hlen₂, hev₂⟩ := ihQ a₁ b₁ hab₁
    have hszP : P.sgSize ≤ (P.mul Q).sgSize := by simp [SgPoly.sgSize]; omega
    have hszQ : Q.sgSize ≤ (P.mul Q).sgSize := by simp [SgPoly.sgSize]; omega
    refine ⟨a₂, b₂, R₁ * R₂, ha₁.trans ha₂, hab₂, hb₂.trans hb₁, ?_, ?_, fun y hy1 hy2 => ?_⟩
    · calc (R₁ * R₂).natDegree ≤ R₁.natDegree + R₂.natDegree := Polynomial.natDegree_mul_le
        _ ≤ P.sgSize * D + Q.sgSize * D := Nat.add_le_add hdeg₁ hdeg₂
        _ ≤ (P.mul Q).sgSize * D := by
            simp only [SgPoly.sgSize]
            nlinarith
    · have h1 : 3 * (P.sgSize * D) + 1 ≤ 3 * ((P.mul Q).sgSize * D) + 1 := by
        have := Nat.mul_le_mul_right D hszP; omega
      have h2 : 3 * (Q.sgSize * D) + 1 ≤ 3 * ((P.mul Q).sgSize * D) + 1 := by
        have := Nat.mul_le_mul_right D hszQ; omega
      calc b - a ≤ (3 * (P.sgSize * D) + 1) ^ P.sgSize * (b₁ - a₁) := hlen₁
        _ ≤ (3 * (P.sgSize * D) + 1) ^ P.sgSize *
              ((3 * (Q.sgSize * D) + 1) ^ Q.sgSize * (b₂ - a₂)) :=
            Nat.mul_le_mul_left _ hlen₂
        _ ≤ (3 * ((P.mul Q).sgSize * D) + 1) ^ P.sgSize *
              ((3 * ((P.mul Q).sgSize * D) + 1) ^ Q.sgSize * (b₂ - a₂)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1 _)
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 _))
        _ = (3 * ((P.mul Q).sgSize * D) + 1) ^ (P.sgSize + Q.sgSize) * (b₂ - a₂) := by
            rw [← mul_assoc, ← pow_add]
        _ ≤ (3 * ((P.mul Q).sgSize * D) + 1) ^ (P.mul Q).sgSize * (b₂ - a₂) := by
            refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ?_)
            simp [SgPoly.sgSize]
    · simp only [SgPoly.eval_mul, Polynomial.eval_mul]
      rw [hev₁ y (ha₂.trans hy1) (hy2.trans_le hb₂), hev₂ y hy1 hy2]
  | sg P ihP =>
    intro a b hab
    obtain ⟨a₁, b₁, R₁, ha₁, hab₁, hb₁, hdeg₁, hlen₁, hev₁⟩ := ihP a b hab
    obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hconst, hlen₂⟩ :=
      interval_const_sign_of_poly R₁ a₁ b₁ hab₁
    have hszP : P.sgSize ≤ (P.sg).sgSize := by simp [SgPoly.sgSize]
    refine ⟨a₂, b₂, Polynomial.C (sgInt (R₁.eval (a₂ : ℤ))), ha₁.trans ha₂, hab₂,
      hb₂.trans hb₁, by simp [SgPoly.sgSize], ?_, fun y hy1 hy2 => ?_⟩
    · have h1 : 3 * (P.sgSize * D) + 1 ≤ 3 * ((P.sg).sgSize * D) + 1 := by
        have := Nat.mul_le_mul_right D hszP; omega
      have h2 : 3 * R₁.natDegree + 1 ≤ 3 * ((P.sg).sgSize * D) + 1 := by
        have : R₁.natDegree ≤ (P.sg).sgSize * D :=
          hdeg₁.trans (Nat.mul_le_mul_right D hszP)
        omega
      calc b - a ≤ (3 * (P.sgSize * D) + 1) ^ P.sgSize * (b₁ - a₁) := hlen₁
        _ ≤ (3 * (P.sgSize * D) + 1) ^ P.sgSize * ((3 * R₁.natDegree + 1) * (b₂ - a₂)) :=
            Nat.mul_le_mul_left _ hlen₂
        _ ≤ (3 * ((P.sg).sgSize * D) + 1) ^ P.sgSize *
              ((3 * ((P.sg).sgSize * D) + 1) * (b₂ - a₂)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1 _)
              (Nat.mul_le_mul_right _ h2)
        _ = (3 * ((P.sg).sgSize * D) + 1) ^ (P.sg).sgSize * (b₂ - a₂) := by
            simp only [SgPoly.sgSize, pow_succ]
            ring
    · simp only [SgPoly.eval_sg, Polynomial.eval_C]
      rw [hev₁ y (ha₂.trans hy1) (hy2.trans_le hb₂)]
      exact hconst y a₂ hy1 hy2 le_rfl hab₂

private theorem sgPolyFin_const_on_subinterval {d : ℕ} (V : Fin d → Polynomial ℤ) (D : ℕ)
    (hD1 : 1 ≤ D) (hVD : ∀ i, (V i).natDegree ≤ D) (x S : ℕ) (hS1 : 1 ≤ S) :
    ∀ {n : ℕ} (E : Fin n → SgPoly (LinearODEVar d 0 1)) (a b : ℕ),
      (∀ k, (E k).sgSize ≤ S) → a < b →
      ∃ (a' b' : ℕ) (R : Fin n → Polynomial ℤ),
        a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
        (∀ k, (R k).natDegree ≤ S * D) ∧
        b - a ≤ ((3 * (S * D) + 1) ^ S) ^ n * (b' - a') ∧
        ∀ k y, a' ≤ y → y < b' →
          (E k).eval (Sum.elim (fun i => (V i).eval (y : ℤ))
            (mkLinearAuxEnv Fin.elim0 x (fun _ => y))) = (R k).eval (y : ℤ)
  | 0, _, a, b, _, hab =>
    ⟨a, b, finZeroElim, le_rfl, hab, le_rfl, fun k => Fin.elim0 k, by simp,
      fun k => Fin.elim0 k⟩
  | n + 1, E, a, b, hES, hab => by
    obtain ⟨a₁, b₁, R₁, ha₁, hab₁, hb₁, hdeg₁, hlen₁, hev₁⟩ :=
      sgPoly_const_on_subinterval V D hD1 hVD x (E (Fin.last n)) a b hab
    obtain ⟨a₂, b₂, R₀, ha₂, hab₂, hb₂, hdeg₀, hlen₀, hev₀⟩ :=
      sgPolyFin_const_on_subinterval V D hD1 hVD x S hS1
        (fun k : Fin n => E k.castSucc) a₁ b₁ (fun k => hES k.castSucc) hab₁
    have hS_last := hES (Fin.last n)
    refine ⟨a₂, b₂, Fin.snoc R₀ R₁, ha₁.trans ha₂, hab₂, hb₂.trans hb₁, ?_, ?_, ?_⟩
    · intro k
      cases k using Fin.lastCases with
      | cast j => simpa using hdeg₀ j
      | last =>
        simpa using hdeg₁.trans (Nat.mul_le_mul_right D hS_last)
    · have hbase : 3 * ((E (Fin.last n)).sgSize * D) + 1 ≤ 3 * (S * D) + 1 := by
        have := Nat.mul_le_mul_right D hS_last
        omega
      have hpow : (3 * ((E (Fin.last n)).sgSize * D) + 1) ^ (E (Fin.last n)).sgSize ≤
          (3 * (S * D) + 1) ^ S :=
        calc (3 * ((E (Fin.last n)).sgSize * D) + 1) ^ (E (Fin.last n)).sgSize
            ≤ (3 * (S * D) + 1) ^ (E (Fin.last n)).sgSize := Nat.pow_le_pow_left hbase _
          _ ≤ (3 * (S * D) + 1) ^ S := Nat.pow_le_pow_right (by omega) hS_last
      calc b - a ≤ (3 * ((E (Fin.last n)).sgSize * D) + 1) ^ (E (Fin.last n)).sgSize * (b₁ - a₁) :=
            hlen₁
        _ ≤ (3 * (S * D) + 1) ^ S * (((3 * (S * D) + 1) ^ S) ^ n * (b₂ - a₂)) :=
            Nat.mul_le_mul hpow hlen₀
        _ = ((3 * (S * D) + 1) ^ S) ^ (n + 1) * (b₂ - a₂) := by
            rw [← mul_assoc, ← pow_succ']
    · intro k y hy1 hy2
      cases k using Fin.lastCases with
      | cast j => simpa using hev₀ j y hy1 hy2
      | last => simpa using hev₁ y (ha₂.trans hy1) (hy2.trans_le hb₂)

private theorem odeSteps_poly_on_subinterval {d : ℕ}
    (u : EssentiallyLinearODEData d 0 1) (S_u : ℕ)
    (hS_pos : 1 ≤ S_u)
    (hSA : ∀ i j, (u.A i j).sgSize ≤ S_u)
    (hSB : ∀ i, (u.B i).sgSize ≤ S_u) :
    ∀ (J : List ℕ) (V : Fin d → Polynomial ℤ) (a b : ℕ),
      (∀ i, (V i).natDegree ≤ 1) →
      a < b →
      (∀ t ∈ J, lenZ ((t + 1 : ℕ) : ℤ) - lenZ (t : ℤ) = 1) →
      ∃ (a' b' : ℕ) (V' : Fin d → Polynomial ℤ),
        a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
        (∀ i, (V' i).natDegree ≤ (S_u + 1) ^ J.length) ∧
        b - a ≤ ((3 * (S_u * (S_u + 1) ^ J.length) + 1) ^ (S_u * (d * d + d))) ^ J.length *
          (b' - a') ∧
        ∀ y, a' ≤ y → y < b' →
          J.foldl (fun acc t =>
            lodeStep (fun s _ => lenZ (s : ℤ)) (fun s t' y' => u.evalRhs s Fin.elim0 t' y')
              acc t (fun _ => y)) (fun i => (V i).eval (y : ℤ)) =
          fun i => (V' i).eval (y : ℤ) := by
  intro J
  induction J using List.reverseRecOn with
  | nil =>
    intro V a b hV hab _
    exact ⟨a, b, V, le_rfl, hab, le_rfl, by simpa using hV, by simp, fun _ _ _ => rfl⟩
  | append_singleton J t ih =>
    intro V a b hV hab htJ
    have hJ : ∀ s ∈ J, lenZ ((s + 1 : ℕ) : ℤ) - lenZ (s : ℤ) = 1 :=
      fun s hs => htJ s (by simp [hs])
    have ht1 : lenZ ((t + 1 : ℕ) : ℤ) - lenZ (t : ℤ) = 1 := htJ t (by simp)
    obtain ⟨a₁, b₁, V₁, ha₁, hab₁, hb₁, hdeg₁, hlen₁, hev₁⟩ := ih V a b hV hab hJ
    let D := (S_u + 1) ^ J.length
    have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
    let EA : Fin (d * d) → SgPoly (LinearODEVar d 0 1) :=
      fun k => u.A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    obtain ⟨a₂, b₂, RA, ha₂, hab₂, hb₂, hdegA, hlenA, hevA⟩ :=
      sgPolyFin_const_on_subinterval V₁ D hD1 hdeg₁ t S_u hS_pos EA a₁ b₁
        (fun k => hSA _ _) hab₁
    obtain ⟨a₃, b₃, RB, ha₃, hab₃, hb₃, hdegB, hlenB, hevB⟩ :=
      sgPolyFin_const_on_subinterval V₁ D hD1 hdeg₁ t S_u hS_pos u.B a₂ b₂ hSB hab₂
    let V' : Fin d → Polynomial ℤ := fun i =>
      V₁ i + (∑ j : Fin d, RA (finProdFinEquiv (i, j)) * V₁ j + RB i)
    refine ⟨a₃, b₃, V', ha₁.trans (ha₂.trans ha₃), hab₃, hb₃.trans (hb₂.trans hb₁), ?_, ?_, ?_⟩
    · intro i
      rw [List.length_append, List.length_singleton, pow_succ']
      have hV1i : (V₁ i).natDegree ≤ (S_u + 1) * D :=
        (hdeg₁ i).trans (Nat.le_mul_of_pos_left D (by omega))
      have hBi : (RB i).natDegree ≤ (S_u + 1) * D :=
        (hdegB i).trans (Nat.mul_le_mul_right D (by omega))
      have hsum : (∑ j : Fin d, RA (finProdFinEquiv (i, j)) * V₁ j).natDegree ≤ (S_u + 1) * D := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun j _ => ?_
        calc (RA (finProdFinEquiv (i, j)) * V₁ j).natDegree
            ≤ (RA (finProdFinEquiv (i, j))).natDegree + (V₁ j).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ S_u * D + D := Nat.add_le_add (hdegA _) (hdeg₁ j)
          _ = (S_u + 1) * D := by ring
      calc (V' i).natDegree
          ≤ max (V₁ i).natDegree (max (∑ j : Fin d, RA (finProdFinEquiv (i, j)) * V₁ j).natDegree
              (RB i).natDegree) :=
            (Polynomial.natDegree_add_le _ _).trans
              (max_le_max_left _ (Polynomial.natDegree_add_le _ _))
        _ ≤ (S_u + 1) * D := max_le hV1i (max_le hsum hBi)
    · rw [List.length_append, List.length_singleton]
      let D' := (S_u + 1) ^ (J.length + 1)
      let B := (3 * (S_u * D') + 1) ^ (S_u * (d * d + d))
      have hDD' : D ≤ D' := by
        dsimp only [D, D']
        exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      have hbase : 3 * (S_u * D) + 1 ≤ 3 * (S_u * D') + 1 := by
        have := Nat.mul_le_mul_left S_u hDD'
        omega
      have hstepA : ((3 * (S_u * D) + 1) ^ S_u) ^ (d * d) ≤
          (3 * (S_u * D') + 1) ^ (S_u * (d * d)) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_left hbase _
      have hstepB : ((3 * (S_u * D) + 1) ^ S_u) ^ d ≤
          (3 * (S_u * D') + 1) ^ (S_u * d) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_left hbase _
      have hstep_comb :
          (((3 * (S_u * D) + 1) ^ S_u) ^ (d * d)) * (((3 * (S_u * D) + 1) ^ S_u) ^ d) ≤ B := by
        calc (((3 * (S_u * D) + 1) ^ S_u) ^ (d * d)) * (((3 * (S_u * D) + 1) ^ S_u) ^ d)
            ≤ (3 * (S_u * D') + 1) ^ (S_u * (d * d)) *
                (3 * (S_u * D') + 1) ^ (S_u * d) := Nat.mul_le_mul hstepA hstepB
          _ = (3 * (S_u * D') + 1) ^ (S_u * (d * d) + S_u * d) := (pow_add _ _ _).symm
          _ = B := by simp only [B, Nat.mul_add]
      have hprev :
          ((3 * (S_u * D) + 1) ^ (S_u * (d * d + d))) ^ J.length ≤ B ^ J.length := by
        refine Nat.pow_le_pow_left (Nat.pow_le_pow_left hbase _) _
      calc b - a ≤ ((3 * (S_u * D) + 1) ^ (S_u * (d * d + d))) ^ J.length * (b₁ - a₁) := hlen₁
        _ ≤ B ^ J.length * (((3 * (S_u * D) + 1) ^ S_u) ^ (d * d) *
              (((3 * (S_u * D) + 1) ^ S_u) ^ d * (b₃ - a₃))) :=
            Nat.mul_le_mul hprev (hlenA.trans (Nat.mul_le_mul_left _ hlenB))
        _ = B ^ J.length *
              ((((3 * (S_u * D) + 1) ^ S_u) ^ (d * d)) * (((3 * (S_u * D) + 1) ^ S_u) ^ d)) *
              (b₃ - a₃) := by ring
        _ ≤ B ^ J.length * B * (b₃ - a₃) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep_comb)
        _ = B ^ (J.length + 1) * (b₃ - a₃) := by rw [← pow_succ]
    · intro y hy1 hy2
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hev₁ y (ha₂.trans (ha₃.trans hy1)) (hy2.trans_le (hb₃.trans hb₂))]
      funext i
      simp only [lodeStep_eq, ht1, one_mul, EssentiallyLinearODEData.evalRhs_eq,
        EssentiallyLinearODEData.evalA_eq, EssentiallyLinearODEData.evalB_eq, Pi.add_apply,
        Matrix.mulVec, dotProduct]
      have hB_y := hevB i y hy1 hy2
      have hA_y : ∀ j : Fin d, (u.A i j).eval
          (Sum.elim (fun k => (V₁ k).eval (y : ℤ))
            (mkLinearAuxEnv Fin.elim0 t (fun _ => y))) =
          (RA (finProdFinEquiv (i, j))).eval (y : ℤ) := by
        intro j
        have h := hevA (finProdFinEquiv (i, j)) y (ha₃.trans hy1) (hy2.trans_le hb₃)
        dsimp only [EA] at h
        rw [finProdFinEquiv.symm_apply_apply] at h
        exact h
      rw [hB_y]
      simp_rw [hA_y]
      dsimp only [V']
      rw [Polynomial.eval_add, Polynomial.eval_add]
      change _ = (V₁ i).eval (y : ℤ) +
          ((Polynomial.evalRingHom (y : ℤ)) (∑ j, RA (finProdFinEquiv (i, j)) * V₁ j) +
            (RB i).eval (y : ℤ))
      rw [map_sum]
      simp [Polynomial.eval_mul]

private theorem poly_sq_lt_two_pow_sub_one (C : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ C * (m + 1) ^ 2 < 2 ^ m - 1 := by
  let A : ℕ := 2 * C + 2
  have hex : ∃ k : ℕ, A * (4 * k + 4) ^ 2 < 2 ^ k := by
    let B : ℕ := (A + 1) * (4 * (2 + 2)) ^ 2
    let m₀ : ℕ := B + 1
    refine ⟨(2 + 1) * m₀, ?_⟩
    have hm1 : 1 ≤ m₀ := Nat.succ_le_succ (Nat.zero_le _)
    have hm_pow : m₀ + 1 ≤ 2 ^ m₀ := by
      have hge : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          by_cases hn0 : n = 0
          · subst hn0; decide
          · have := ih (by omega); rw [pow_succ']; omega
      exact hge m₀ hm1
    have hk1 : 4 * ((2 + 1) * m₀) + 4 ≤ (4 * (2 + 2)) * (m₀ + 1) := by nlinarith
    have hpow1 : (4 * ((2 + 1) * m₀) + 4) ^ 2 ≤ (4 * (2 + 2)) ^ 2 * (m₀ + 1) ^ 2 := by
      calc (4 * ((2 + 1) * m₀) + 4) ^ 2 ≤ ((4 * (2 + 2)) * (m₀ + 1)) ^ 2 :=
          Nat.pow_le_pow_left hk1 2
        _ = (4 * (2 + 2)) ^ 2 * (m₀ + 1) ^ 2 := mul_pow _ _ 2
    have hpow2 : (m₀ + 1) ^ 2 ≤ (2 ^ m₀) ^ 2 := Nat.pow_le_pow_left hm_pow 2
    have hA : B < 2 ^ m₀ := Nat.lt_trans (Nat.lt_succ_self B) Nat.lt_two_pow_self
    have hpos_pow : 0 < (2 ^ m₀) ^ 2 := by positivity
    calc A * (4 * ((2 + 1) * m₀) + 4) ^ 2
        ≤ (A + 1) * ((4 * (2 + 2)) ^ 2 * (m₀ + 1) ^ 2) := Nat.mul_le_mul (Nat.le_succ A) hpow1
      _ = B * (m₀ + 1) ^ 2 := by ring
      _ ≤ B * (2 ^ m₀) ^ 2 := Nat.mul_le_mul_left B hpow2
      _ < (2 ^ m₀) * (2 ^ m₀) ^ 2 := Nat.mul_lt_mul_of_pos_right hA hpos_pow
      _ = (2 ^ m₀) ^ (2 + 1) := (pow_succ' (2 ^ m₀) 2).symm
      _ = 2 ^ ((2 + 1) * m₀) := by rw [← pow_mul, Nat.mul_comm]
  obtain ⟨k, hk⟩ := hex
  have hkpos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp [A] at hk
  refine ⟨k, hkpos, ?_⟩
  have hsq : (k + 1) ^ 2 ≤ (4 * k + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hmul : 2 * C * (k + 1) ^ 2 < 2 ^ k := by
    calc 2 * C * (k + 1) ^ 2 ≤ A * (4 * k + 4) ^ 2 :=
          Nat.mul_le_mul (by simp [A]) hsq
      _ < 2 ^ k := hk
  have hk_ge1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  by_cases hC0 : C = 0
  · subst hC0
    have h2pow : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hkpos
    simp only [Nat.zero_mul]
    omega
  · have hpos : 1 ≤ C * (k + 1) ^ 2 := Nat.mul_pos (Nat.pos_of_ne_zero hC0) hk_ge1
    have hmul' : C * (k + 1) ^ 2 + C * (k + 1) ^ 2 < 2 ^ k := by linarith
    omega

/-- Literal refutation of Theorem 40: `y ↦ (y 0 % 2 : ℤ)` is polynomial-time computable,
yet cannot equal `g ((bitLen (y 0)) ^ c) y i₀` for any normal linear length-ODE `g`, `c`,
and coordinate `i₀`. -/
theorem not_fptime_iff_normalLinearLengthODE_literal :
    let parity : (Fin 1 → ℕ) → ℤ := fun y => ((y 0 % 2 : ℕ) : ℤ)
    ComputableInPolyTime parity (encPi encNat) encIntBin ∧
      ¬ ∃ (d c : ℕ) (g : ℕ → (Fin 1 → ℕ) → (Fin d → ℤ)) (h0 : 0 < d),
        IsNormalLinearLengthODE g ∧
        ∀ y : Fin 1 → ℕ, parity y = g ((bitLen (y 0 : ℤ)) ^ c) y ⟨0, h0⟩ := by
  dsimp only
  refine ⟨intBin_natCast.comp (binary_mod' (pi_apply encNat 0) (const 2)), ?_⟩
  rintro ⟨d, c, g, h0, ⟨u, v₀, hv₀, hlin⟩, hparity⟩
  let S_u : ℕ := max 1 (max
    (Finset.univ.sup fun ij : Fin d × Fin d => (u.A ij.1 ij.2).sgSize)
    (Finset.univ.sup fun i : Fin d => (u.B i).sgSize))
  have hS_pos : 1 ≤ S_u := le_max_left _ _
  have hSA : ∀ i j, (u.A i j).sgSize ≤ S_u := fun i j =>
    (Finset.le_sup (f := fun ij : Fin d × Fin d => (u.A ij.1 ij.2).sgSize)
      (Finset.mem_univ (i, j))).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hSB : ∀ i, (u.B i).sgSize ≤ S_u := fun i =>
    (Finset.le_sup (f := fun i : Fin d => (u.B i).sgSize)
      (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _))
  let B_u : ℕ := S_u + 1
  let M_u : ℕ := S_u * (d * d + d)
  let baseSz : ℕ := (3 * S_u * B_u + 4).size
  let C_tot : ℕ := 2 * (baseSz * M_u + baseSz + 2) * (c + 1) ^ 2
  obtain ⟨m, hm1, hm_bound⟩ := poly_sq_lt_two_pow_sub_one C_tot
  let n : ℕ := 2 ^ m
  have hn1 : 1 ≤ n := Nat.one_le_pow _ _ (by omega)
  let a0 : ℕ := 2 ^ (n - 1)
  let b0 : ℕ := 2 ^ n
  have hab0 : a0 < b0 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hlen_ab0 : b0 - a0 = 2 ^ (n - 1) := by
    have heq : 2 ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn1]
    dsimp only [a0, b0]
    rw [heq, pow_succ]
    omega
  let T : ℕ := n ^ c
  let J := jumpList (fun s _ => lenZ (s : ℤ)) T (fun _ : Fin 1 => 0)
  have hJ_len : J.length ≤ c * m := by
    have hJe : J = (List.range (T.size - 1)).map (fun j => 2 ^ (j + 1) - 1) :=
      jumpList_lenZ_eq T (fun _ : Fin 1 => 0)
    have hTeq : T = 2 ^ (c * m) := by
      dsimp only [T, n]
      rw [← pow_mul, Nat.mul_comm]
    rw [hJe, List.length_map, List.length_range, hTeq, Nat.size_pow]
    omega
  have hV0_exists : ∃ V₀ : Fin d → Polynomial ℤ,
      (∀ i, (V₀ i).natDegree ≤ 1) ∧ ∀ y : ℕ, v₀ (fun _ => y) = fun i => (V₀ i).eval (y : ℤ) := by
    have hi_fun : ∀ i : Fin d, ∃ P : Polynomial ℤ,
        P.natDegree ≤ 1 ∧ ∀ y : ℕ, v₀ (fun _ => y) i = P.eval (y : ℤ) := by
      intro i
      rcases hv₀ i with ⟨z, hz⟩ | ⟨j, hj⟩
      · exact ⟨Polynomial.C z, by simp, fun y => by simp [hz]⟩
      · exact ⟨Polynomial.X, by simp, fun y => by simp [hj]⟩
    choose V₀ hV0 using hi_fun
    exact ⟨V₀, fun i => (hV0 i).1, fun y => funext fun i => (hV0 i).2 y⟩
  obtain ⟨V₀, hV0_deg, hV0_eval⟩ := hV0_exists
  have hJ_jump : ∀ t ∈ J, lenZ ((t + 1 : ℕ) : ℤ) - lenZ (t : ℤ) = 1 := by
    intro t ht
    rw [mem_jumpList] at ht
    rcases lenZ_intSucc_cases_lb t with ⟨hd, _⟩ | ⟨hd, _⟩
    · exfalso; apply ht.2
      simp only [lenZ_eq] at hd ⊢; omega
    · exact hd
  obtain ⟨a', b', V', ha', hab', hb', hdeg', hlen', hev'⟩ :=
    odeSteps_poly_on_subinterval u S_u hS_pos hSA hSB J V₀ a0 b0 hV0_deg hab0 hJ_jump
  let D_K : ℕ := B_u ^ J.length
  let divK : ℕ := ((3 * (S_u * D_K) + 1) ^ M_u) ^ J.length
  have hBu_le : B_u ≤ 3 * S_u * B_u + 4 := by
    have h1 : B_u ≤ 1 * B_u := by omega
    have h3 : 1 ≤ 3 * S_u := by omega
    calc B_u ≤ 1 * B_u := h1
      _ ≤ (3 * S_u) * B_u := Nat.mul_le_mul_right B_u h3
      _ ≤ 3 * S_u * B_u + 4 := Nat.le_add_right _ 4
  have hD_bound : 2 * D_K + 2 ≤ 2 ^ (baseSz * (c * m + 1) + 2) := by
    have hlt_sz : B_u < 2 ^ baseSz :=
      hBu_le.trans_lt (Nat.lt_size_self (3 * S_u * B_u + 4))
    have hpow : D_K ≤ (2 ^ baseSz) ^ J.length := Nat.pow_le_pow_left hlt_sz.le _
    rw [← pow_mul] at hpow
    have hexp : baseSz * J.length ≤ baseSz * (c * m + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hpow2 : D_K ≤ 2 ^ (baseSz * (c * m + 1)) :=
      hpow.trans (Nat.pow_le_pow_right (by decide) hexp)
    calc 2 * D_K + 2 ≤ 2 * 2 ^ (baseSz * (c * m + 1)) + 2 := by omega
      _ ≤ 4 * 2 ^ (baseSz * (c * m + 1)) := by
          have := Nat.one_le_two_pow (n := baseSz * (c * m + 1)); omega
      _ = 2 ^ 2 * 2 ^ (baseSz * (c * m + 1)) := rfl
      _ = 2 ^ (baseSz * (c * m + 1) + 2) := by rw [← pow_add]; ring_nf
  have hdiv_bound : divK ≤ 2 ^ (baseSz * M_u * (c * m + 1) * (c * m + 1)) := by
    have hpow1 : 3 * (S_u * D_K) + 1 ≤ (3 * S_u * B_u + 4) ^ (J.length + 1) := by
      have hge1 : 1 ≤ B_u ^ J.length := Nat.one_le_pow _ _ (by omega)
      have hSu_le : S_u ≤ S_u * B_u := Nat.le_mul_of_pos_right S_u (by omega)
      have h3_le : 3 * S_u ≤ 3 * S_u * B_u := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left 3 hSu_le
      calc 3 * (S_u * D_K) + 1
          = (3 * S_u) * D_K + 1 := by ring
        _ ≤ (3 * S_u * B_u) * D_K + D_K :=
            Nat.add_le_add (Nat.mul_le_mul_right D_K h3_le) hge1
        _ = (3 * S_u * B_u + 1) * D_K := by ring
        _ ≤ (3 * S_u * B_u + 4) * B_u ^ J.length :=
            Nat.mul_le_mul_right D_K (by omega)
        _ ≤ (3 * S_u * B_u + 4) * (3 * S_u * B_u + 4) ^ J.length :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBu_le _)
        _ = (3 * S_u * B_u + 4) ^ (J.length + 1) := (pow_succ' _ _).symm
    have hlt_sz : 3 * S_u * B_u + 4 < 2 ^ baseSz := Nat.lt_size_self _
    have hpow2 : 3 * (S_u * D_K) + 1 ≤ (2 ^ baseSz) ^ (J.length + 1) :=
      hpow1.trans (Nat.pow_le_pow_left hlt_sz.le _)
    have hpow3 : divK ≤ (((2 ^ baseSz) ^ (J.length + 1)) ^ M_u) ^ J.length :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hpow2 M_u) J.length
    rw [← pow_mul, ← pow_mul, ← pow_mul] at hpow3
    have hexp : baseSz * ((J.length + 1) * M_u * J.length) ≤
        baseSz * M_u * (c * m + 1) * (c * m + 1) := by
      have h1 : (J.length + 1) * M_u * J.length ≤ M_u * (c * m + 1) * (c * m + 1) := by
        calc (J.length + 1) * M_u * J.length
            = M_u * (J.length + 1) * J.length := by ring
          _ ≤ M_u * (c * m + 1) * (c * m + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      calc baseSz * ((J.length + 1) * M_u * J.length)
          ≤ baseSz * (M_u * (c * m + 1) * (c * m + 1)) := Nat.mul_le_mul_left _ h1
        _ = baseSz * M_u * (c * m + 1) * (c * m + 1) := by ring
    have hpow3' : divK ≤ 2 ^ (baseSz * ((J.length + 1) * M_u * J.length)) := by
      convert hpow3 using 2
      ring
    exact hpow3'.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
  have hprod_bound : (2 * D_K + 2) * divK ≤ 2 ^ (n - 1) := by
    have h1_le : 1 ≤ (c + 1) ^ 2 * (m + 1) ^ 2 :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos c)) (Nat.pow_pos (Nat.succ_pos m))
    have hcm1 : c * m + 1 ≤ (c + 1) * (m + 1) := by
      have hmul_le : c * m ≤ c * (m + 1) := Nat.mul_le_mul_left c (Nat.le_succ m)
      have hring : (c + 1) * (m + 1) = c * m + c + m + 1 := by ring
      omega
    have hcm1_sq : (c * m + 1) * (c * m + 1) ≤ (c + 1) ^ 2 * (m + 1) ^ 2 := by
      calc (c * m + 1) * (c * m + 1) ≤ ((c + 1) * (m + 1)) * ((c + 1) * (m + 1)) :=
            Nat.mul_le_mul hcm1 hcm1
        _ = (c + 1) ^ 2 * (m + 1) ^ 2 := by ring
    have hterm1 : baseSz * (c * m + 1) ≤ baseSz * ((c + 1) ^ 2 * (m + 1) ^ 2) :=
      Nat.mul_le_mul_left _ ((Nat.le_mul_self (c * m + 1)).trans hcm1_sq)
    have hterm2 : 2 ≤ 2 * ((c + 1) ^ 2 * (m + 1) ^ 2) := Nat.le_mul_of_pos_right 2 h1_le
    have hterm3 : baseSz * M_u * (c * m + 1) * (c * m + 1) ≤
        baseSz * M_u * ((c + 1) ^ 2 * (m + 1) ^ 2) := by
      rw [mul_assoc (baseSz * M_u)]
      exact Nat.mul_le_mul_left _ hcm1_sq
    have hexp : baseSz * (c * m + 1) + 2 + baseSz * M_u * (c * m + 1) * (c * m + 1) ≤
        C_tot * (m + 1) ^ 2 := by
      calc baseSz * (c * m + 1) + 2 + baseSz * M_u * (c * m + 1) * (c * m + 1)
          ≤ baseSz * ((c + 1) ^ 2 * (m + 1) ^ 2) + 2 * ((c + 1) ^ 2 * (m + 1) ^ 2) +
              baseSz * M_u * ((c + 1) ^ 2 * (m + 1) ^ 2) :=
            Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
        _ = (baseSz * M_u + baseSz + 2) * (c + 1) ^ 2 * (m + 1) ^ 2 := by ring
        _ ≤ C_tot * (m + 1) ^ 2 := by
            have h2 : baseSz * M_u + baseSz + 2 ≤ 2 * (baseSz * M_u + baseSz + 2) := by omega
            calc (baseSz * M_u + baseSz + 2) * (c + 1) ^ 2 * (m + 1) ^ 2
                ≤ (2 * (baseSz * M_u + baseSz + 2)) * (c + 1) ^ 2 * (m + 1) ^ 2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
              _ = C_tot * (m + 1) ^ 2 := rfl
    calc (2 * D_K + 2) * divK
        ≤ 2 ^ (baseSz * (c * m + 1) + 2) *
            2 ^ (baseSz * M_u * (c * m + 1) * (c * m + 1)) := Nat.mul_le_mul hD_bound hdiv_bound
      _ = 2 ^ (baseSz * (c * m + 1) + 2 + baseSz * M_u * (c * m + 1) * (c * m + 1)) :=
          (pow_add _ _ _).symm
      _ ≤ 2 ^ (C_tot * (m + 1) ^ 2) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) hm_bound.le
  have hlen_sub : 2 * D_K + 2 ≤ b' - a' := by
    have hmul : (2 * D_K + 2) * divK ≤ divK * (b' - a') := by
      calc (2 * D_K + 2) * divK ≤ 2 ^ (n - 1) := hprod_bound
        _ = b0 - a0 := hlen_ab0.symm
        _ ≤ divK * (b' - a') := hlen'
    have hdiv_pos : 0 < divK := by positivity
    rw [Nat.mul_comm divK (b' - a')] at hmul
    exact Nat.le_of_mul_le_mul_right hmul hdiv_pos
  let Q_fin := V' ⟨0, h0⟩
  have hQ_eval : ∀ y : ℕ, a' ≤ y → y < b' →
      Q_fin.eval (y : ℤ) = ((y % 2 : ℕ) : ℤ) := by
    intro y hy1 hy2
    have hy_a0 : a0 ≤ y := ha'.trans hy1
    have hy_b0 : y < b0 := hy2.trans_le hb'
    have hy_pos : y ≠ 0 := by
      have ha0_pos : 1 ≤ a0 := Nat.one_le_two_pow
      omega
    have hy_size : y.size = n := by
      have hlt : n - 1 < y.size := Nat.lt_size.mpr hy_a0
      have hle : y.size ≤ n := Nat.size_le.mpr hy_b0
      omega
    have hy_bl : bitLen (y : ℤ) = n := by
      rw [bitLen_eq_size_of_ne_zero hy_pos, hy_size]
    have hpar := hparity (fun _ => y)
    rw [hy_bl] at hpar
    have hJ_y : jumpList (fun s _ => lenZ (s : ℤ)) T (fun _ : Fin 1 => y) = J := by
      simp only [J, jumpList_eq]
    have hlode := isLODE_eq_foldl hlin.2 T (fun _ => y)
    rw [hJ_y] at hlode
    have h0_eq : g 0 (fun _ => y) = fun i => (V₀ i).eval (y : ℤ) := by
      rw [hlin.1 (fun _ => y), hV0_eval y]
    have hfold_eq : J.foldl
        (fun acc s => lodeStep (fun s _ => lenZ (s : ℤ))
          (fun s t' y' => u.evalRhs s Fin.elim0 t' y') acc s (fun _ => y))
        (g 0 (fun _ => y)) = fun i => (V' i).eval (y : ℤ) := by
      rw [h0_eq]
      exact hev' y hy1 hy2
    have hfe : (fun (_ : ℕ) (_ : Fin 1 → ℕ) => (0 : Fin 0 → ℤ)) = fun _ _ => Fin.elim0 :=
      funext fun _ => funext fun _ => funext fun j => Fin.elim0 j
    rw [hfe, hfold_eq] at hlode
    have hg0 := congrFun hlode ⟨0, h0⟩
    rw [← hg0, ← hpar]
  let P01 : Polynomial ℤ := Q_fin * (Q_fin - 1)
  have hP01_zero : P01 = 0 := by
    by_contra hne
    have hdegP : P01.natDegree ≤ 2 * D_K := by
      have hq_deg : Q_fin.natDegree ≤ D_K := hdeg' ⟨0, h0⟩
      calc P01.natDegree ≤ Q_fin.natDegree + (Q_fin - 1).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ Q_fin.natDegree + max Q_fin.natDegree (1 : Polynomial ℤ).natDegree :=
            Nat.add_le_add_left (Polynomial.natDegree_sub_le Q_fin 1) Q_fin.natDegree
        _ ≤ D_K + D_K := by
            have h1deg : (1 : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_one
            omega
        _ = 2 * D_K := by ring
    have hroots : (Finset.Ico a' b').card ≤ P01.roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun y : ℕ => (y : ℤ)) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_Ico] at hy
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
          Polynomial.IsRoot.def]
        simp only [P01, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          hQ_eval y hy.1 hy.2]
        have hmod := Nat.mod_two_eq_zero_or_one y
        rcases hmod with h | h <;> simp [h]
      · intro x _ y _ hxy
        exact Nat.cast_injective hxy
    have hcard : (Finset.Ico a' b').card ≤ 2 * D_K :=
      hroots.trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P01).trans hdegP))
    rw [Nat.card_Ico] at hcard
    omega
  have hQ_01 : Q_fin = 0 ∨ Q_fin = 1 := by
    rcases mul_eq_zero.mp hP01_zero with h | h
    · left; exact h
    · right; exact sub_eq_zero.mp h
  have hdiff : Q_fin.eval (a' : ℤ) = Q_fin.eval ((a' + 1 : ℕ) : ℤ) := by
    rcases hQ_01 with h | h <;> simp [h]
  have ha1_lt : a' + 1 < b' := by omega
  rw [hQ_eval a' le_rfl hab', hQ_eval (a' + 1) (by omega) ha1_lt] at hdiff
  omega

end Papers.lipics_mfcs_2019_23
