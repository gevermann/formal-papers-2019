module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz Bachmann (1950), English translation by
   Martin Dowd (2019), "A Translation of 'Die Normalfunktionen und das Problem der ausgezeichneten
   Folgen von Ordnungszahlen' by Heinz Bachmann", arXiv:1903.04609,
   https://arxiv.org/abs/1903.04609. Original German article (1950) and 2019 English translation
   (posted with permission of the journal editors under CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original author, translator, or
   copyright holders is implied. See README.md.
-/

public import Papers.arxiv_1903_04609.Defs

/-!
# Second-Class Normal Hierarchy and Index Decomposition (§4.1–§4.2)

This module constructs Bachmann's length-`ω_ 2 + 2` hierarchy `sec4F ζ` (`ζ ≤ ω_ 2 + 1`) of
normal functions of the second class (`IsNormalClass 2`) on `[1, ω_ 2)`, establishes its
limit-value, intersection/derivative coherence (Condition II), and evaluation formulas, proves
the existence and uniqueness of the maximal index `ζ ≤ ω_ 2 + 1` with
`η ∈ segVal (ω_ 2) (sec4F ζ)`, and defines the canonical index-argument-threshold triple
`(sec4LastIndex, sec4Arg, sec4Rho)`.

## Main declarations

- `sec4F`: Bachmann's hierarchy `F_ζ` of normal functions of the second class for `ζ ≤ ω_ 2 + 1`.
- `sec4F_isNormalClass`: every `sec4F ζ` (`ζ ≤ ω_ 2 + 1`) is normal of class `2`.
- `sec4F_values_limit`: every value of `sec4F ζ` on `[1, ω_ 2)` is a limit ordinal.
- `sec4F_condII`: derivative-inclusion and limit-intersection properties of `sec4F` below `ω_ 2`.
- `sec4F_exists_last`: maximal index `ζ ≤ ω_ 2 + 1` with `η ∈ segVal (ω_ 2) (sec4F ζ)` for any
  `η ∈ segVal (ω_ 2) (sec4F 0)`.
- `sec4LastIndex`, `sec4Arg`, `sec4Rho`: maximal `sec4F`-index `ζ ≤ ω_ 2 + 1`, unique preimage
  `ξ'_η`, and Case G critical threshold `ρ < ξ'_η`.

## Source correspondence

Corresponds to `main.tex`, §4.1 (lines 803–832) and the maximal
index / Case G threshold assertions in §4.2.2b (lines 880–890, 937–948).

-/

public section

open Cardinal Order Ordinal Set
open scoped Ordinal

namespace Papers.arxiv_1903_04609

/-! ### §4.1 Definition and evaluation of `sec4F` -/

/-- Bachmann's sequence `F_ζ(ξ)` (`ζ ≤ ω_ 2 + 1`) of normal functions of the second class (§4.1):
`F_0(ξ) = ω₁ ^ ξ`, `F_{ζ+1} = segDeriv (ω_ 2) F_ζ`, `F_ζ = segInter (ω_ 2) (F_{ζ'})_{ζ' < ζ}`
at limit `ζ < ω_ 2`, and `F_{ω_ 2}(ξ) = F_ξ(1)`. -/
noncomputable def sec4F : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun ζ rec ↦
    if ζ = 0 then fun ξ ↦ ω₁ ^ ξ
    else if hs : ∃ ζ', ζ = ζ' + 1 then
      segDeriv (ω_ 2) (rec hs.choose ((lt_add_one _).trans_eq hs.choose_spec.symm))
    else if ζ = ω_ 2 then
      fun ξ ↦ if hξ : ξ < ζ then rec ξ hξ 1 else 0
    else segInter (ω_ 2) fun ζ' : Set.Iio ζ ↦ rec ζ'.1 (Set.mem_Iio.1 ζ'.2)

/-- Evaluation of `sec4F` at `0`: `sec4F 0 ξ = ω₁ ^ ξ`. -/
@[simp]
lemma sec4F_zero (ξ : Ordinal.{0}) : sec4F 0 ξ = ω₁ ^ ξ := by
  rw [sec4F, WellFoundedLT.fix_eq]
  simp

/-- Evaluation of `sec4F` at a successor ordinal `ζ + 1`:
`sec4F (ζ + 1) = segDeriv (ω_ 2) (sec4F ζ)`. -/
lemma sec4F_add_one (ζ : Ordinal.{0}) :
    sec4F (ζ + 1) = segDeriv (ω_ 2) (sec4F ζ) := by
  have hne : ζ + 1 ≠ 0 := (zero_lt_one.trans_le le_add_self).ne'
  have hex : ∃ ζ', ζ + 1 = ζ' + 1 := ⟨ζ, rfl⟩
  have hch : hex.choose = ζ := add_one_inj.1 hex.choose_spec.symm
  rw [sec4F, WellFoundedLT.fix_eq, ite_eq_right hne, dite_eq_left hex]
  congr 1
  change sec4F hex.choose = sec4F ζ
  rw [hch]

/-- Evaluation of `sec4F` at `ω_ 2` for `ξ < ω_ 2`: `sec4F (ω_ 2) ξ = sec4F ξ 1`. -/
lemma sec4F_omega2 {ξ : Ordinal.{0}} (hξ : ξ < ω_ 2) :
    sec4F (ω_ 2) ξ = sec4F ξ 1 := by
  have hne0 : (ω_ 2 : Ordinal.{0}) ≠ 0 := (omega_pos 2).ne'
  have hnot_succ : ¬ ∃ ζ', (ω_ 2 : Ordinal.{0}) = ζ' + 1 := fun ⟨ζ', hζ'⟩ ↦
    not_isSuccLimit_succ ζ' (succ_eq_add_one ζ' ▸ hζ' ▸ isSuccLimit_omega 2)
  rw [sec4F, WellFoundedLT.fix_eq, ite_eq_right hne0, dite_eq_right hnot_succ]
  split_ifs
  · dsimp only
    rw [dite_eq_left hξ]
  · contradiction

/-- Evaluation of `sec4F` at a limit ordinal `ζ ≠ ω_ 2`:
`sec4F ζ = segInter (ω_ 2) fun ζ' : Set.Iio ζ ↦ sec4F ζ'.1`. -/
lemma sec4F_limit {ζ : Ordinal.{0}} (hζ : IsSuccLimit ζ) (hne : ζ ≠ ω_ 2) :
    sec4F ζ = segInter (ω_ 2) fun ζ' : Set.Iio ζ ↦ sec4F ζ'.1 := by
  have hnot_succ : ¬ ∃ ζ', ζ = ζ' + 1 := fun ⟨ζ', hζ'⟩ ↦
    not_isSuccLimit_succ ζ' (succ_eq_add_one ζ' ▸ hζ' ▸ hζ)
  rw [sec4F, WellFoundedLT.fix_eq, ite_eq_right hζ.ne_zero, dite_eq_right hnot_succ,
    ite_eq_right hne]

/-! ### Normality, limit values, and Condition II below `ω_ 2` -/

private lemma sec4F_zero_isNormal : IsNormalClass 2 (sec4F 0) := by
  have h1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
  have h2 : (ω₁ : Ordinal.{0}) < (ℵ_ (2 : Ordinal.{0})).ord := by
    rw [ord_aleph]
    exact omega1_lt_omega2
  have hn : IsNormalOn (ℵ_ (2 : Ordinal.{0})).ord (ω₁ ^ ·) :=
    isNormalOn_opow_of_ord (aleph0_le_aleph 2) h1 h2
  rw [ord_aleph] at hn
  refine isNormalOn_congr hn fun x _ _ ↦ (sec4F_zero x).symm

private lemma sec4F_zero_values_limit :
    ∀ z ∈ segVal (ω_ 2) (sec4F 0), IsSuccLimit z := by
  rintro z ⟨x, hx, rfl⟩
  rw [sec4F_zero]
  exact isSuccLimit_opow_left (isSuccLimit_omega 1) (zero_lt_one.trans_le hx.1).ne'

private lemma isNormalClass_aleph_ord {f : Ordinal.{0} → Ordinal.{0}} (h : IsNormalClass 2 f) :
    IsNormalOn (ℵ_ (2 : Ordinal.{0})).ord f := by
  rw [ord_aleph]
  exact h

private lemma sec4F_lt_omega2_props :
    ∀ ζ < ω_ 2,
      IsNormalClass 2 (sec4F ζ) ∧
      (∀ z ∈ segVal (ω_ 2) (sec4F ζ), IsSuccLimit z) ∧
      (1 ≤ ζ → segVal (ω_ 2) (sec4F ζ) ⊆
        ⋂ ν < ζ, segVal (ω_ 2) (segDeriv (ω_ 2) (sec4F ν))) ∧
      (IsSuccLimit ζ → segVal (ω_ 2) (sec4F ζ) =
        ⋂ ν : Set.Iio ζ, segVal (ω_ 2) (sec4F ν.1)) := by
  intro ζ hζ
  induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    rcases zero_or_succ_or_isSuccLimit ζ with rfl | ⟨ζ', rfl⟩ | hlim
    · refine ⟨sec4F_zero_isNormal, sec4F_zero_values_limit, ?_, ?_⟩
      · intro h1
        exact absurd h1 (by simp)
      · intro hlim0
        exact absurd hlim0 not_isSuccLimit_zero
    · rw [succ_eq_add_one] at hζ ⊢
      have hζ' : ζ' < ω_ 2 := (lt_add_one ζ').trans hζ
      obtain ⟨hnorm', hlim', hcond', _⟩ := ih ζ' (lt_add_one ζ') hζ'
      have hnorm : IsNormalClass 2 (sec4F (ζ' + 1)) := by
        rw [sec4F_add_one]
        exact sec1_deriv_normal_of_regular zero_lt_two isRegular_aleph2 hnorm'
      have hsub_deriv : segVal (ω_ 2) (sec4F (ζ' + 1)) ⊆
          segVal (ω_ 2) (sec4F ζ') := by
        rw [sec4F_add_one, ← ord_aleph]
        exact (isNormalClass_aleph_ord hnorm').segVal_segDeriv_subset
          isRegular_aleph2 aleph2_ne_aleph0
      have hval_lim : ∀ z ∈ segVal (ω_ 2) (sec4F (ζ' + 1)), IsSuccLimit z :=
        fun z hz ↦ hlim' z (hsub_deriv hz)
      have hcond : 1 ≤ ζ' + 1 → segVal (ω_ 2) (sec4F (ζ' + 1)) ⊆
          ⋂ ν < ζ' + 1, segVal (ω_ 2) (segDeriv (ω_ 2) (sec4F ν)) := by
        intro _ z hz
        rw [Set.mem_iInter]
        intro ν
        rw [Set.mem_iInter]
        intro hν
        rcases (lt_add_one_iff.1 hν).eq_or_lt with rfl | hνζ'
        · simpa [sec4F_add_one] using hz
        · have h1ζ' : 1 ≤ ζ' := one_le_iff_pos.2 ((bot_le (a := ν)).trans_lt hνζ')
          exact Set.mem_iInter.1 (Set.mem_iInter.1 (hcond' h1ζ' (hsub_deriv hz)) ν) hνζ'
      refine ⟨hnorm, hval_lim, hcond, fun hl ↦ absurd hl (not_isSuccLimit_succ ζ')⟩
    · have hne : ζ ≠ ω_ 2 := hζ.ne
      have h3 := sec2_theorem3 (k := 2) zero_lt_two isRegular_aleph2 hlim hζ hlim
        (fun _ _ h _ ↦ h) (fun _ h ↦ h) hlim.iSup_Iio
        (fun μ hμ ↦ (ih μ hμ (hμ.trans hζ)).1)
        (fun μ hμ ↦ (ih μ hμ (hμ.trans hζ)).2.1)
        (fun μ hμ1 hμζ ↦ (ih μ hμζ (hμζ.trans hζ)).2.2.1 hμ1)
      rw [← sec4F_limit hlim hne] at h3
      rcases h3 with ⟨hnorm, hval_eq, _⟩
      have hval_lim : ∀ z ∈ segVal (ω_ 2) (sec4F ζ), IsSuccLimit z := by
        intro z hz
        rw [hval_eq] at hz
        exact (ih 0 hlim.bot_lt (hlim.bot_lt.trans hζ)).2.1 z
          (Set.mem_iInter.1 hz ⟨0, hlim.bot_lt⟩)
      have hcond : 1 ≤ ζ → segVal (ω_ 2) (sec4F ζ) ⊆
          ⋂ ν < ζ, segVal (ω_ 2) (segDeriv (ω_ 2) (sec4F ν)) := by
        intro _ z hz
        rw [hval_eq] at hz
        rw [Set.mem_iInter]
        intro ν
        rw [Set.mem_iInter]
        intro hν
        have hν1 : ν + 1 < ζ := hlim.add_one_lt hν
        simpa [sec4F_add_one] using Set.mem_iInter.1 hz ⟨ν + 1, hν1⟩
      exact ⟨hnorm, hval_lim, hcond, fun _ ↦ hval_eq⟩

/-- Every `sec4F ζ` (`ζ ≤ ω_ 2 + 1`) is a normal function of the second class (`IsNormalClass 2`).
-/
theorem sec4F_isNormalClass {ζ : Ordinal.{0}} (hζ : ζ ≤ ω_ 2 + 1) :
    IsNormalClass 2 (sec4F ζ) := by
  rcases lt_or_ge ζ (ω_ 2) with hlt | hge
  · exact (sec4F_lt_omega2_props ζ hlt).1
  · have hdiag : IsNormalClass 2 (fun x ↦ sec4F x 1) :=
      sec2_diag_normal (k := 2) zero_lt_two isRegular_aleph2
        (fun μ hμ ↦ (sec4F_lt_omega2_props μ hμ).1)
        (fun μ hμ1 hμ ↦ (sec4F_lt_omega2_props μ hμ).2.2.1 hμ1)
        (fun μ hμ hlim ↦ (sec4F_lt_omega2_props μ hμ).2.2.2 hlim)
        (fun μ hμ ↦ (sec4F_lt_omega2_props μ hμ).2.1)
    have hnorm2 : IsNormalClass 2 (sec4F (ω_ 2)) :=
      isNormalOn_congr hdiag fun x _ hx2 ↦ (sec4F_omega2 hx2).symm
    rcases (lt_add_one_iff.1 (hζ.trans_lt (lt_add_one (ω_ 2 + 1)))).eq_or_lt with h1 | h1
    · rw [h1, sec4F_add_one]
      exact sec1_deriv_normal_of_regular zero_lt_two isRegular_aleph2 hnorm2
    · have heq : ζ = ω_ 2 := le_antisymm (lt_add_one_iff.1 h1) hge
      exact heq ▸ hnorm2

/-- Every value of `sec4F ζ` (`ζ ≤ ω_ 2 + 1`) on `[1, ω_ 2)` is a limit ordinal. -/
theorem sec4F_values_limit {ζ : Ordinal.{0}} (hζ : ζ ≤ ω_ 2 + 1) :
    ∀ z ∈ segVal (ω_ 2) (sec4F ζ), IsSuccLimit z := by
  rcases lt_or_ge ζ (ω_ 2) with hlt | hge
  · exact (sec4F_lt_omega2_props ζ hlt).2.1
  · have hlim2 : ∀ z ∈ segVal (ω_ 2) (sec4F (ω_ 2)), IsSuccLimit z := by
      rintro z ⟨x, hx, rfl⟩
      rw [sec4F_omega2 hx.2]
      exact (sec4F_lt_omega2_props x hx.2).2.1 _ ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
    rcases le_or_gt ζ (ω_ 2) with hle2 | hgt2
    · exact (le_antisymm hle2 hge) ▸ hlim2
    · have heq : ζ = ω_ 2 + 1 := le_antisymm hζ (add_one_le_of_lt hgt2)
      subst heq
      intro z hz
      rw [sec4F_add_one] at hz
      have hnorm2 := isNormalClass_aleph_ord
        (sec4F_isNormalClass (le_of_lt (lt_add_one (ω_ 2))))
      have hsub := hnorm2.segVal_segDeriv_subset isRegular_aleph2 aleph2_ne_aleph0
      rw [ord_aleph] at hsub
      exact hlim2 z (hsub hz)

/-- Condition II for `sec4F` below `ω_ 2`:
value sets nest under derivatives and commute with intersections at limit indices `< ω_ 2`. -/
theorem sec4F_condII {μ : Ordinal.{0}} (hμ : μ < ω_ 2) :
    (1 ≤ μ → segVal (ω_ 2) (sec4F μ) ⊆
      ⋂ ν < μ, segVal (ω_ 2) (segDeriv (ω_ 2) (sec4F ν))) ∧
    (IsSuccLimit μ → segVal (ω_ 2) (sec4F μ) =
      ⋂ ν : Set.Iio μ, segVal (ω_ 2) (sec4F ν.1)) :=
  ⟨(sec4F_lt_omega2_props μ hμ).2.2.1, (sec4F_lt_omega2_props μ hμ).2.2.2⟩

/-! ### Basic monotonicity, fixed-point, and evaluation API for `sec4F` -/

/-- For `ζ < ω_ 2`, `ζ ≤ sec4F ζ 1`. -/
lemma sec4F_le_index {ζ : Ordinal.{0}} (hζ : ζ < ω_ 2) : ζ ≤ sec4F ζ 1 := by
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · exact bot_le
  · have h1 : 1 ≤ ζ := one_le_iff_ne_zero.2 hζ0
    rw [← sec4F_omega2 hζ]
    exact (sec4F_isNormalClass (le_of_lt (lt_add_one (ω_ 2)))).le_apply h1 hζ

/-- Every value `sec4F β ξ` (`1 ≤ ξ < ω_ 2`) is a fixed point of `sec4F α` whenever
`α < β < ω_ 2`. -/
lemma sec4F_fp_of_lt {α β : Ordinal.{0}} (hαβ : α < β) (hβ : β < ω_ 2)
    {ξ : Ordinal.{0}} (hξ1 : 1 ≤ ξ) (hξ2 : ξ < ω_ 2) :
    sec4F α (sec4F β ξ) = sec4F β ξ := by
  have hβ1 : 1 ≤ β := one_le_iff_pos.2 ((bot_le (a := α)).trans_lt hαβ)
  have hmem : sec4F β ξ ∈ segVal (ω_ 2) (segDeriv (ω_ 2) (sec4F α)) :=
    Set.mem_iInter.1 (Set.mem_iInter.1 ((sec4F_condII hβ).1 hβ1 ⟨ξ, ⟨hξ1, hξ2⟩, rfl⟩) α) hαβ
  have hnorm := isNormalClass_aleph_ord
    (sec4F_isNormalClass ((hαβ.trans hβ).le.trans (le_of_lt (lt_add_one (ω_ 2)))))
  rw [← ord_aleph] at hmem
  exact ((hnorm.mem_segVal_segDeriv_iff isRegular_aleph2 aleph2_ne_aleph0).1 hmem).2.2

/-- Value-set nesting `segVal (ω_ 2) (sec4F β) ⊆ segVal (ω_ 2) (sec4F α)` for `α ≤ β < ω_ 2`. -/
lemma sec4F_segVal_subset {α β : Ordinal.{0}} (hαβ : α ≤ β) (hβ : β < ω_ 2) :
    segVal (ω_ 2) (sec4F β) ⊆ segVal (ω_ 2) (sec4F α) := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact Set.Subset.rfl
  · rintro _ ⟨ξ, hξ, rfl⟩
    have hnorm := sec4F_isNormalClass (hβ.le.trans (le_of_lt (lt_add_one (ω_ 2))))
    have hico := hnorm.mapsTo hξ.1 hξ.2
    exact ⟨sec4F β ξ, hico, sec4F_fp_of_lt hlt hβ hξ.1 hξ.2⟩

/-- Also for `ζ ≤ ω_ 2`, `segVal (ω_ 2) (sec4F (ζ + 1)) ⊆ segVal (ω_ 2) (sec4F ζ)`. -/
lemma sec4F_segVal_add_one_subset {ζ : Ordinal.{0}} (hζ : ζ ≤ ω_ 2) :
    segVal (ω_ 2) (sec4F (ζ + 1)) ⊆ segVal (ω_ 2) (sec4F ζ) := by
  rw [sec4F_add_one, ← ord_aleph]
  have hnorm := isNormalClass_aleph_ord
    (sec4F_isNormalClass (hζ.trans (le_of_lt (lt_add_one (ω_ 2)))))
  exact hnorm.segVal_segDeriv_subset isRegular_aleph2 aleph2_ne_aleph0

/-- Characterization of fixed points of `sec4F ζ` (`ζ ≤ ω_ 2`) in `[1, ω_ 2)`. -/
lemma sec4F_apply_eq_self_iff {ζ : Ordinal.{0}} (hζ : ζ ≤ ω_ 2) {ξ : Ordinal.{0}} :
    1 ≤ ξ ∧ ξ < ω_ 2 ∧ sec4F ζ ξ = ξ ↔ ξ ∈ segVal (ω_ 2) (sec4F (ζ + 1)) := by
  have hnorm := isNormalClass_aleph_ord
    (sec4F_isNormalClass (hζ.trans (le_of_lt (lt_add_one (ω_ 2)))))
  rw [sec4F_add_one]
  conv_rhs => rw [← ord_aleph 2]
  rw [hnorm.mem_segVal_segDeriv_iff isRegular_aleph2 aleph2_ne_aleph0, ord_aleph]

/-- Limit iteration formula for `sec4F (ζ + 1) 1` when `ζ ≤ ω_ 2`. -/
lemma sec4F_add_one_apply_one {ζ : Ordinal.{0}} (hζ : ζ ≤ ω_ 2) :
    sec4F (ζ + 1) 1 = ⨆ n : ℕ, (sec4F ζ)^[n] 1 ∧ StrictMono (fun n : ℕ ↦ (sec4F ζ)^[n] 1) := by
  have hζ' : ζ ≤ ω_ 2 + 1 := hζ.trans (le_of_lt (lt_add_one (ω_ 2)))
  have h := sec2_theorem2 (k := 2) zero_lt_two isRegular_aleph2
    (sec4F_isNormalClass hζ') (sec4F_values_limit hζ')
  rw [sec4F_add_one]
  exact ⟨h.1, h.2.1⟩

/-- Limit iteration formula for `sec4F (ζ + 1) (x + 1)` when `ζ ≤ ω_ 2` and `1 ≤ x`,
`x + 1 < ω_ 2`. -/
lemma sec4F_add_one_apply_add_one {ζ : Ordinal.{0}} (hζ : ζ ≤ ω_ 2)
    {x : Ordinal.{0}} (hx1 : 1 ≤ x) (hx2 : x + 1 < ω_ 2) :
    sec4F (ζ + 1) (x + 1) = ⨆ n : ℕ, (sec4F ζ)^[n] (sec4F (ζ + 1) x + 1) ∧
      StrictMono (fun n : ℕ ↦ (sec4F ζ)^[n] (sec4F (ζ + 1) x + 1)) := by
  have hζ' : ζ ≤ ω_ 2 + 1 := hζ.trans (le_of_lt (lt_add_one (ω_ 2)))
  have h := sec2_theorem2 (k := 2) zero_lt_two isRegular_aleph2
    (sec4F_isNormalClass hζ') (sec4F_values_limit hζ')
  rw [sec4F_add_one]
  exact h.2.2 x hx1 hx2

/-- Limit formula for `sec4F ζ 1` at limit `ζ < ω_ 2`. -/
lemma sec4F_limit_apply_one {ζ : Ordinal.{0}} (hlim : IsSuccLimit ζ) (hζ : ζ < ω_ 2) :
    sec4F ζ 1 = ⨆ ν : Set.Iio ζ, sec4F ν.1 1 ∧ StrictMono (fun ν : Set.Iio ζ ↦ sec4F ν.1 1) := by
  have h3 := sec2_theorem3 (k := 2) zero_lt_two isRegular_aleph2 hlim hζ hlim
    (fun _ _ h _ ↦ h) (fun _ h ↦ h) hlim.iSup_Iio
    (fun μ hμ ↦ sec4F_isNormalClass ((hμ.trans hζ).le.trans (le_of_lt (lt_add_one (ω_ 2)))))
    (fun μ hμ ↦ sec4F_values_limit ((hμ.trans hζ).le.trans (le_of_lt (lt_add_one (ω_ 2)))))
    (fun μ hμ1 hμζ ↦ (sec4F_condII (hμζ.trans hζ)).1 hμ1)
  rw [← sec4F_limit hlim hζ.ne] at h3
  exact ⟨h3.2.2.1, h3.2.2.2.1⟩

/-- Limit formula for `sec4F ζ (x + 1)` at limit `ζ < ω_ 2` when `1 ≤ x`, `x + 1 < ω_ 2`. -/
lemma sec4F_limit_apply_add_one {ζ : Ordinal.{0}} (hlim : IsSuccLimit ζ) (hζ : ζ < ω_ 2)
    {x : Ordinal.{0}} (hx1 : 1 ≤ x) (hx2 : x + 1 < ω_ 2) :
    sec4F ζ (x + 1) = ⨆ ν : Set.Iio ζ, sec4F ν.1 (sec4F ζ x + 1) ∧
      StrictMono (fun ν : Set.Iio ζ ↦ sec4F ν.1 (sec4F ζ x + 1)) := by
  have h3 := sec2_theorem3 (k := 2) zero_lt_two isRegular_aleph2 hlim hζ hlim
    (fun _ _ h _ ↦ h) (fun _ h ↦ h) hlim.iSup_Iio
    (fun μ hμ ↦ sec4F_isNormalClass ((hμ.trans hζ).le.trans (le_of_lt (lt_add_one (ω_ 2)))))
    (fun μ hμ ↦ sec4F_values_limit ((hμ.trans hζ).le.trans (le_of_lt (lt_add_one (ω_ 2)))))
    (fun μ hμ1 hμζ ↦ (sec4F_condII (hμζ.trans hζ)).1 hμ1)
  rw [← sec4F_limit hlim hζ.ne] at h3
  exact h3.2.2.2.2 x hx1 hx2

/-- Continuity of `sec4F ζ` at limit arguments `x ∈ [1, ω_ 2)`. -/
lemma sec4F_apply_limit {ζ : Ordinal.{0}} (hζ : ζ ≤ ω_ 2 + 1)
    {x : Ordinal.{0}} (hx1 : 1 ≤ x) (hx2 : x < ω_ 2) (hx_lim : IsSuccLimit x) :
    sec4F ζ x = ⨆ y : Set.Ico 1 x, sec4F ζ y.1 :=
  (sec4F_isNormalClass hζ).limit_eq hx1 hx2 hx_lim

/-! ### Maximal index theorem for `sec4F` -/

/-- Every ordinal `η ∈ segVal (ω_ 2) (sec4F 0)` admits a unique largest index `ζ ≤ ω_ 2 + 1`
such that `η ∈ segVal (ω_ 2) (sec4F ζ)` and `η ∉ segVal (ω_ 2) (sec4F ζ')` for all
`ζ < ζ' ≤ ω_ 2 + 1` (§4.2.2b, `main.tex:880–890`). -/
theorem sec4F_exists_last {η : Ordinal.{0}} (hη : η ∈ segVal (ω_ 2) (sec4F 0)) :
    ∃! ζ ≤ ω_ 2 + 1,
      η ∈ segVal (ω_ 2) (sec4F ζ) ∧
      ∀ ζ', ζ < ζ' → ζ' ≤ ω_ 2 + 1 → η ∉ segVal (ω_ 2) (sec4F ζ') := by
  have hη2 : η < ω_ 2 := ((sec4F_isNormalClass bot_le).segVal_subset_Ico hη).2
  let S : Set Ordinal.{0} := {ζ | ζ < ω_ 2 ∧ η ∈ segVal (ω_ 2) (sec4F ζ)}
  have h0S : (0 : Ordinal.{0}) ∈ S := ⟨omega_pos 2, hη⟩
  have hS_bd : ∀ ζ ∈ S, ζ ≤ η := by
    rintro ζ ⟨hζ2, x, hx, hfx⟩
    have hle1 : sec4F ζ 1 ≤ sec4F ζ x :=
      (sec4F_isNormalClass (hζ2.le.trans (le_of_lt (lt_add_one (ω_ 2))))).monotoneOn
        le_rfl hx.1 hx.2
    exact (sec4F_le_index hζ2).trans (hle1.trans_eq hfx)
  by_cases h2p1 : η ∈ segVal (ω_ 2) (sec4F (ω_ 2 + 1))
  · refine ⟨ω_ 2 + 1, ⟨le_rfl, h2p1, fun _ h1 h2 ↦ absurd (h1.trans_le h2) (lt_irrefl _)⟩,
      fun μ ⟨hμ1, _, hμmax⟩ ↦ le_antisymm hμ1 ?_⟩
    by_contra! hlt
    exact hμmax (ω_ 2 + 1) hlt le_rfl h2p1
  by_cases h2 : η ∈ segVal (ω_ 2) (sec4F (ω_ 2))
  · refine ⟨ω_ 2, ⟨le_of_lt (lt_add_one (ω_ 2)), h2, fun ζ' h1 h2' ↦ ?_⟩,
      fun μ ⟨hμ1, hμmem, hμmax⟩ ↦ ?_⟩
    · have heq : ζ' = ω_ 2 + 1 := le_antisymm h2' (add_one_le_of_lt h1)
      exact heq ▸ h2p1
    · rcases lt_trichotomy μ (ω_ 2) with hlt | rfl | hgt
      · exact absurd h2 (hμmax (ω_ 2) hlt (le_of_lt (lt_add_one (ω_ 2))))
      · rfl
      · have heq : μ = ω_ 2 + 1 := le_antisymm hμ1 (add_one_le_of_lt hgt)
        exact absurd (heq ▸ hμmem) h2p1
  · set ζ₀ := sSup S
    have hbdd : BddAbove S := ⟨η, hS_bd⟩
    have hζ₀_le : ζ₀ ≤ η := csSup_le ⟨0, h0S⟩ hS_bd
    have hζ₀_lt : ζ₀ < ω_ 2 := hζ₀_le.trans_lt hη2
    have hζ₀_mem : η ∈ segVal (ω_ 2) (sec4F ζ₀) := by
      rcases zero_or_succ_or_isSuccLimit ζ₀ with h0 | ⟨ν, hν⟩ | hlim
      · rwa [h0]
      · have hν_lt : ν < ζ₀ := hν ▸ lt_succ ν
        have hex : ∃ ζ ∈ S, ν < ζ := by
          by_contra! hnot
          exact hν_lt.not_ge (csSup_le ⟨0, h0S⟩ hnot)
        obtain ⟨ζ, hζS, hνζ⟩ := hex
        have hζ_le : ζ ≤ ζ₀ := le_csSup hbdd hζS
        have hζ_eq : ζ = ζ₀ := le_antisymm hζ_le (hν ▸ succ_le_of_lt hνζ)
        exact hζ_eq ▸ hζS.2
      · rw [(sec4F_condII hζ₀_lt).2 hlim, Set.mem_iInter]
        intro ⟨ν, hν⟩
        by_contra hnot
        have hle_ν : ∀ ζ ∈ S, ζ ≤ ν := by
          intro ζ hζS
          by_contra! hνζ
          exact hnot (sec4F_segVal_subset hνζ.le hζS.1 hζS.2)
        exact hν.not_ge (csSup_le ⟨0, h0S⟩ hle_ν)
    refine ⟨ζ₀, ⟨hζ₀_lt.le.trans (le_of_lt (lt_add_one (ω_ 2))), hζ₀_mem, fun ζ' h1 h2' ↦ ?_⟩,
      fun μ ⟨hμ1, hμmem, hμmax⟩ ↦ ?_⟩
    · rcases lt_or_ge ζ' (ω_ 2) with hlt' | hge'
      · intro hmem'
        exact h1.not_ge (le_csSup hbdd ⟨hlt', hmem'⟩)
      · rcases le_or_gt ζ' (ω_ 2) with hle' | hgt'
        · exact (le_antisymm hle' hge') ▸ h2
        · exact (le_antisymm h2' (add_one_le_of_lt hgt')) ▸ h2p1
    · rcases lt_trichotomy μ ζ₀ with hlt | rfl | hgt
      · exact absurd hζ₀_mem (hμmax ζ₀ hlt (hζ₀_lt.le.trans (le_of_lt (lt_add_one (ω_ 2)))))
      · rfl
      · rcases lt_or_ge μ (ω_ 2) with hμ2 | hμ2
        · exact absurd (le_csSup hbdd ⟨hμ2, hμmem⟩) hgt.not_ge
        · rcases le_or_gt μ (ω_ 2) with hle2 | hgt2
          · exact absurd ((le_antisymm hle2 hμ2) ▸ hμmem) h2
          · exact absurd ((le_antisymm hμ1 (add_one_le_of_lt hgt2)) ▸ hμmem) h2p1

/-- Every value in `segVal (ω_ 2) (sec4F ζ)` (`ζ ≤ ω_ 2 + 1`) already lies in
`segVal (ω_ 2) (sec4F 0)`. -/
lemma sec4F_mem_segVal_zero_of_mem {ζ η : Ordinal.{0}} (hζ : ζ ≤ ω_ 2 + 1)
    (hη : η ∈ segVal (ω_ 2) (sec4F ζ)) :
    η ∈ segVal (ω_ 2) (sec4F 0) := by
  rcases lt_or_ge ζ (ω_ 2) with hlt | hge
  · exact sec4F_segVal_subset bot_le hlt hη
  · have hmem2 : η ∈ segVal (ω_ 2) (sec4F (ω_ 2)) := by
      rcases le_or_gt ζ (ω_ 2) with hle | hgt
      · exact (le_antisymm hle hge) ▸ hη
      · have heq : ζ = ω_ 2 + 1 := le_antisymm hζ (add_one_le_of_lt hgt)
        exact sec4F_segVal_add_one_subset le_rfl (heq ▸ hη)
    obtain ⟨x, hx, rfl⟩ := hmem2
    rw [sec4F_omega2 hx.2]
    exact sec4F_segVal_subset bot_le hx.2 ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩

/-- At the maximal index `ζ ≤ ω_ 2 + 1` for `η ≤ sec4F (ω_ 2 + 1) 1`, any preimage
`ξ ∈ [1, ω_ 2)` with `sec4F ζ ξ = η` satisfies `ξ < η`. -/
lemma sec4F_last_arg_lt_self {ζ ξ η : Ordinal.{0}} (hζ : ζ ≤ ω_ 2 + 1)
    (hη : η ≤ sec4F (ω_ 2 + 1) 1) (hmax : ∀ ζ', ζ < ζ' → ζ' ≤ ω_ 2 + 1 →
      η ∉ segVal (ω_ 2) (sec4F ζ'))
    (hξ1 : 1 ≤ ξ) (hξ2 : ξ < ω_ 2) (hfx : sec4F ζ ξ = η) : ξ < η := by
  have hle : ξ ≤ η := hfx ▸ (sec4F_isNormalClass hζ).le_apply hξ1 hξ2
  refine hle.lt_of_ne fun heq ↦ ?_
  have hη_ico := (sec4F_isNormalClass hζ).mapsTo hξ1 hξ2
  rw [hfx] at hη_ico
  rcases lt_or_ge ζ (ω_ 2 + 1) with hlt | hge
  · have hmem : η ∈ segVal (ω_ 2) (sec4F (ζ + 1)) :=
      (sec4F_apply_eq_self_iff (lt_add_one_iff.1 hlt)).1
        ⟨hη_ico.1, hη_ico.2, (congrArg (sec4F ζ) heq.symm).trans hfx⟩
    exact hmax (ζ + 1) (lt_add_one ζ) (add_one_le_of_lt hlt) hmem
  · have heq2 : ζ = ω_ 2 + 1 := le_antisymm hζ hge
    subst heq2
    have hnorm := sec4F_isNormalClass le_rfl
    have hle1 : ξ ≤ 1 := (hnorm.le_iff hξ1 hξ2 le_rfl (one_lt_omega_of_ord 2)).1 (hfx ▸ hη)
    have hξ_eq : ξ = 1 := le_antisymm hle1 hξ1
    have hlim : IsSuccLimit η :=
      sec4F_values_limit le_rfl η ⟨ξ, ⟨hξ1, hξ2⟩, hfx⟩
    have h1η : 1 < η := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlim)
    exact h1η.ne (hξ_eq.symm.trans heq)

/-! ### Canonical `sec4F` index, argument, and Case G threshold -/

/-- Maximal `sec4F`-index `ζ ≤ ω_ 2 + 1` such that `η ∈ segVal (ω_ 2) (sec4F ζ)` (§4.2.2b). -/
noncomputable def sec4LastIndex (η : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : η ∈ segVal (ω_ 2) (sec4F 0) then (sec4F_exists_last h).choose else 0

/-- `sec4LastIndex η ≤ ω_ 2 + 1`. -/
lemma sec4LastIndex_le {η : Ordinal.{0}} (hη : η ∈ segVal (ω_ 2) (sec4F 0)) :
    sec4LastIndex η ≤ ω_ 2 + 1 := by
  classical
  rw [sec4LastIndex, dite_eq_left hη]
  exact (sec4F_exists_last hη).choose_spec.1.1

/-- `η ∈ segVal (ω_ 2) (sec4F (sec4LastIndex η))`. -/
lemma mem_segVal_sec4F_lastIndex {η : Ordinal.{0}}
    (hη : η ∈ segVal (ω_ 2) (sec4F 0)) :
    η ∈ segVal (ω_ 2) (sec4F (sec4LastIndex η)) := by
  classical
  rw [sec4LastIndex, dite_eq_left hη]
  exact (sec4F_exists_last hη).choose_spec.1.2.1

/-- `η ∉ segVal (ω_ 2) (sec4F ζ')` for all `sec4LastIndex η < ζ' ≤ ω_ 2 + 1`. -/
lemma notMem_segVal_sec4F_of_lastIndex_lt {η ζ' : Ordinal.{0}}
    (hη : η ∈ segVal (ω_ 2) (sec4F 0))
    (hlt : sec4LastIndex η < ζ') (hζ' : ζ' ≤ ω_ 2 + 1) :
    η ∉ segVal (ω_ 2) (sec4F ζ') := by
  classical
  rw [sec4LastIndex, dite_eq_left hη] at hlt
  exact (sec4F_exists_last hη).choose_spec.1.2.2 ζ' hlt hζ'

/-- Uniqueness characterization of `sec4LastIndex η`. -/
lemma sec4LastIndex_eq_of_spec {η ζ : Ordinal.{0}}
    (hζ : ζ ≤ ω_ 2 + 1) (hmem : η ∈ segVal (ω_ 2) (sec4F ζ))
    (hmax : ∀ ζ', ζ < ζ' → ζ' ≤ ω_ 2 + 1 → η ∉ segVal (ω_ 2) (sec4F ζ')) :
    sec4LastIndex η = ζ := by
  classical
  have hη : η ∈ segVal (ω_ 2) (sec4F 0) := sec4F_mem_segVal_zero_of_mem hζ hmem
  rw [sec4LastIndex, dite_eq_left hη]
  exact ((sec4F_exists_last hη).unique (sec4F_exists_last hη).choose_spec.1 ⟨hζ, hmem, hmax⟩)

/-- Unique preimage `ξ'_η ∈ [1, ω_ 2)` with `sec4F (sec4LastIndex η) ξ'_η = η` (§4.2.2b). -/
noncomputable def sec4Arg (η : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : η ∈ segVal (ω_ 2) (sec4F 0) then
    (mem_segVal_iff.1 (mem_segVal_sec4F_lastIndex h)).choose
  else 0

/-- `1 ≤ sec4Arg η` for `η ∈ segVal (ω_ 2) (sec4F 0)`. -/
lemma one_le_sec4Arg {η : Ordinal.{0}} (hη : η ∈ segVal (ω_ 2) (sec4F 0)) :
    1 ≤ sec4Arg η := by
  classical
  rw [sec4Arg, dite_eq_left hη]
  exact (mem_segVal_iff.1 (mem_segVal_sec4F_lastIndex hη)).choose_spec.1

/-- `sec4Arg η < ω_ 2` for `η ∈ segVal (ω_ 2) (sec4F 0)`. -/
lemma sec4Arg_lt_omega2 {η : Ordinal.{0}} (hη : η ∈ segVal (ω_ 2) (sec4F 0)) :
    sec4Arg η < ω_ 2 := by
  classical
  rw [sec4Arg, dite_eq_left hη]
  exact (mem_segVal_iff.1 (mem_segVal_sec4F_lastIndex hη)).choose_spec.2.1

/-- Defining equation `sec4F (sec4LastIndex η) (sec4Arg η) = η`. -/
lemma sec4F_lastIndex_sec4Arg {η : Ordinal.{0}} (hη : η ∈ segVal (ω_ 2) (sec4F 0)) :
    sec4F (sec4LastIndex η) (sec4Arg η) = η := by
  classical
  rw [sec4Arg, dite_eq_left hη]
  exact (mem_segVal_iff.1 (mem_segVal_sec4F_lastIndex hη)).choose_spec.2.2

/-- Injectivity characterization of `sec4Arg η`. -/
lemma sec4Arg_eq_of_eq {η ξ : Ordinal.{0}} (hη : η ∈ segVal (ω_ 2) (sec4F 0))
    (hξ1 : 1 ≤ ξ) (hξ2 : ξ < ω_ 2) (heq : sec4F (sec4LastIndex η) ξ = η) :
    sec4Arg η = ξ := by
  have hnorm := sec4F_isNormalClass (sec4LastIndex_le hη)
  exact (hnorm.eq_iff (one_le_sec4Arg hη) (sec4Arg_lt_omega2 hη) hξ1 hξ2).1
    ((sec4F_lastIndex_sec4Arg hη).trans heq.symm)

/-- `sec4Arg η < η` whenever `η ∈ segVal (ω_ 2) (sec4F 0)` and `η ≤ sec4F (ω_ 2 + 1) 1`. -/
lemma sec4Arg_lt_self {η : Ordinal.{0}} (hη : η ∈ segVal (ω_ 2) (sec4F 0))
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) : sec4Arg η < η :=
  sec4F_last_arg_lt_self (sec4LastIndex_le hη) hle
    (fun _ h1 h2 ↦ notMem_segVal_sec4F_of_lastIndex_lt hη h1 h2)
    (one_le_sec4Arg hη) (sec4Arg_lt_omega2 hη) (sec4F_lastIndex_sec4Arg hη)

/-- At `η = sec4F (ω_ 2 + 1) 1`, `sec4LastIndex η = ω_ 2 + 1` and `sec4Arg η = 1`. -/
lemma sec4LastIndex_eq_omega2_add_one :
    sec4LastIndex (sec4F (ω_ 2 + 1) 1) = ω_ 2 + 1 ∧
      sec4Arg (sec4F (ω_ 2 + 1) 1) = 1 := by
  have hmem : sec4F (ω_ 2 + 1) 1 ∈ segVal (ω_ 2) (sec4F (ω_ 2 + 1)) :=
    ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
  have hζ : sec4LastIndex (sec4F (ω_ 2 + 1) 1) = ω_ 2 + 1 :=
    sec4LastIndex_eq_of_spec le_rfl hmem fun _ h1 h2 ↦ absurd (h1.trans_le h2) (lt_irrefl _)
  have hη0 := sec4F_mem_segVal_zero_of_mem le_rfl hmem
  refine ⟨hζ, sec4Arg_eq_of_eq hη0 le_rfl (one_lt_omega_of_ord 2) ?_⟩
  rw [hζ]

/-- For `ω₁ < η` with `sec4LastIndex η < ω_ 2`, `1 < sec4Arg η`. -/
lemma one_lt_sec4Arg_of_lt_omega2 {η : Ordinal.{0}}
    (hη : η ∈ segVal (ω_ 2) (sec4F 0)) (hω1 : ω₁ < η)
    (hζ : sec4LastIndex η < ω_ 2) : 1 < sec4Arg η := by
  refine (one_le_sec4Arg hη).lt_of_ne fun heq ↦ ?_
  have hfx := sec4F_lastIndex_sec4Arg hη
  rw [← heq] at hfx
  rcases eq_or_ne (sec4LastIndex η) 0 with h0 | hne0
  · rw [h0, sec4F_zero, opow_one] at hfx
    exact hω1.ne hfx
  · have hmem2 : η ∈ segVal (ω_ 2) (sec4F (ω_ 2)) :=
      ⟨sec4LastIndex η, ⟨one_le_iff_ne_zero.2 hne0, hζ⟩, (sec4F_omega2 hζ).trans hfx⟩
    exact notMem_segVal_sec4F_of_lastIndex_lt hη hζ (le_of_lt (lt_add_one (ω_ 2))) hmem2

/-- For `η ∈ segVal (ω_ 2) (sec4F 0)` with `η ≤ sec4F (ω_ 2 + 1) 1`,
`sec4LastIndex η = ω_ 2 + 1 ↔ η = sec4F (ω_ 2 + 1) 1`. -/
lemma sec4LastIndex_eq_omega2_add_one_iff {η : Ordinal.{0}}
    (hη : η ∈ segVal (ω_ 2) (sec4F 0)) (hle : η ≤ sec4F (ω_ 2 + 1) 1) :
    sec4LastIndex η = ω_ 2 + 1 ↔ η = sec4F (ω_ 2 + 1) 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sec4LastIndex_eq_omega2_add_one.1⟩
  have hnorm := sec4F_isNormalClass (le_rfl : ω_ 2 + 1 ≤ ω_ 2 + 1)
  have hle1 : sec4F (ω_ 2 + 1) 1 ≤ η := by
    rw [← sec4F_lastIndex_sec4Arg hη, h]
    exact hnorm.monotoneOn le_rfl (one_le_sec4Arg hη) (sec4Arg_lt_omega2 hη)
  exact le_antisymm hle hle1

/-- Case G critical threshold `ρ` below `η` (`0` if `η < sec4F (ζ + 1) 1`, else the greatest
fixed point `sec4F (ζ + 1) μ < η`). -/
noncomputable def sec4Rho (η : Ordinal.{0}) : Ordinal.{0} :=
  let ζ := sec4LastIndex η
  if η < sec4F (ζ + 1) 1 then 0
  else sec4F (ζ + 1) (sSup {μ : Ordinal.{0} | 1 ≤ μ ∧ μ < ω_ 2 ∧ sec4F (ζ + 1) μ < η})

/-- Bounds and characterizing interval for `sec4Rho η` when `sec4LastIndex η ≤ ω_ 2`. -/
lemma sec4Rho_spec {η : Ordinal.{0}} (hη : η ∈ segVal (ω_ 2) (sec4F 0))
    (hζ : sec4LastIndex η ≤ ω_ 2) :
    sec4Rho η < ω_ 2 ∧
    (0 < sec4Arg η → sec4Rho η < sec4Arg η) ∧
    ((η < sec4F (sec4LastIndex η + 1) 1 ∧ sec4Rho η = 0) ∨
      ∃ μ, 1 ≤ μ ∧ μ < ω_ 2 ∧ sec4Rho η = sec4F (sec4LastIndex η + 1) μ ∧
        sec4F (sec4LastIndex η + 1) μ < η ∧ η < sec4F (sec4LastIndex η + 1) (μ + 1)) := by
  set ζ := sec4LastIndex η
  have hζ1 : ζ + 1 ≤ ω_ 2 + 1 := by gcongr
  have hnorm1 := sec4F_isNormalClass hζ1
  have hnorm0 := sec4F_isNormalClass (hζ.trans (le_of_lt (lt_add_one (ω_ 2))))
  have hnot : η ∉ segVal (ω_ 2) (sec4F (ζ + 1)) :=
    notMem_segVal_sec4F_of_lastIndex_lt hη (lt_add_one ζ) hζ1
  by_cases hlt : η < sec4F (ζ + 1) 1
  · have hρ0 : sec4Rho η = 0 := ite_eq_left_iff.2 fun h ↦ absurd hlt h
    exact ⟨hρ0 ▸ omega_pos 2, fun hpos ↦ hρ0 ▸ hpos, Or.inl ⟨hlt, hρ0⟩⟩
  · have hgt : sec4F (ζ + 1) 1 < η :=
      (not_lt.1 hlt).lt_of_ne fun heq ↦ hnot ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, heq⟩
    have hη2 : η < ω_ 2 := ((sec4F_isNormalClass bot_le).segVal_subset_Ico hη).2
    let T : Set Ordinal.{0} := {μ : Ordinal.{0} | 1 ≤ μ ∧ μ < ω_ 2 ∧ sec4F (ζ + 1) μ < η}
    have h1T : (1 : Ordinal.{0}) ∈ T := ⟨le_rfl, one_lt_omega_of_ord 2, hgt⟩
    have hT_bd : ∀ μ ∈ T, μ ≤ η := fun μ hμ ↦
      ((hnorm1.le_apply hμ.1 hμ.2.1).trans_lt hμ.2.2).le
    have hbdd : BddAbove T := ⟨η, hT_bd⟩
    set μ₀ := sSup T
    have hμ₀_1 : 1 ≤ μ₀ := le_csSup hbdd h1T
    have hμ₀_le : μ₀ ≤ η := csSup_le ⟨1, h1T⟩ hT_bd
    have hμ₀_2 : μ₀ < ω_ 2 := hμ₀_le.trans_lt hη2
    have hμ₀_lt : sec4F (ζ + 1) μ₀ < η := by
      rcases zero_or_succ_or_isSuccLimit μ₀ with h0 | ⟨ν, hν⟩ | hlim
      · exact absurd (h0 ▸ hμ₀_1) (by simp)
      · have hν_lt : ν < μ₀ := hν ▸ lt_succ ν
        have hex : ∃ μ ∈ T, ν < μ := by
          by_contra! hnot_ex
          exact hν_lt.not_ge (csSup_le ⟨1, h1T⟩ hnot_ex)
        obtain ⟨μ, hμT, hνμ⟩ := hex
        have hμ_eq : μ = μ₀ := le_antisymm (le_csSup hbdd hμT) (hν ▸ succ_le_of_lt hνμ)
        exact hμ_eq ▸ hμT.2.2
      · have hle_sup : sec4F (ζ + 1) μ₀ ≤ η := by
          rw [sec4F_apply_limit hζ1 hμ₀_1 hμ₀_2 hlim]
          refine Ordinal.iSup_le fun y ↦ ?_
          have hex : ∃ μ ∈ T, y.1 < μ := by
            by_contra! hnot_ex
            exact y.2.2.not_ge (csSup_le ⟨1, h1T⟩ hnot_ex)
          obtain ⟨μ, hμT, hyμ⟩ := hex
          exact (hnorm1.monotoneOn y.2.1 hyμ.le hμT.2.1).trans hμT.2.2.le
        exact hle_sup.lt_of_ne fun heq ↦ hnot ⟨μ₀, ⟨hμ₀_1, hμ₀_2⟩, heq⟩
    have hμ₀1_2 : μ₀ + 1 < ω_ 2 := (isSuccLimit_omega 2).add_one_lt hμ₀_2
    have hμ₀1_gt : η < sec4F (ζ + 1) (μ₀ + 1) := by
      have hge : η ≤ sec4F (ζ + 1) (μ₀ + 1) := by
        by_contra! hlt1
        have hmem1 : μ₀ + 1 ∈ T := ⟨hμ₀_1.trans le_self_add, hμ₀1_2, hlt1⟩
        exact (lt_add_one μ₀).not_ge (le_csSup hbdd hmem1)
      exact hge.lt_of_ne fun heq ↦
        hnot ⟨μ₀ + 1, ⟨hμ₀_1.trans le_self_add, hμ₀1_2⟩, heq.symm⟩
    have hρ_eq : sec4Rho η = sec4F (ζ + 1) μ₀ := ite_eq_right_iff.2 fun h ↦ absurd h hlt
    have hρ_ico := hnorm1.mapsTo hμ₀_1 hμ₀_2
    have hρ_fp : sec4F ζ (sec4Rho η) = sec4Rho η := by
      rw [hρ_eq]
      exact ((sec4F_apply_eq_self_iff hζ).2 ⟨μ₀, ⟨hμ₀_1, hμ₀_2⟩, rfl⟩).2.2
    have hρ_lt_arg : sec4Rho η < sec4Arg η := by
      have hlt_f : sec4F ζ (sec4Rho η) < sec4F ζ (sec4Arg η) := by
        rw [hρ_fp, sec4F_lastIndex_sec4Arg hη, hρ_eq]
        exact hμ₀_lt
      exact (hnorm0.lt_iff (hρ_eq ▸ hρ_ico.1) (hρ_eq ▸ hρ_ico.2)
        (one_le_sec4Arg hη) (sec4Arg_lt_omega2 hη)).1 hlt_f
    exact ⟨hρ_eq ▸ hρ_ico.2, fun _ ↦ hρ_lt_arg,
      Or.inr ⟨μ₀, hμ₀_1, hμ₀_2, hρ_eq, hμ₀_lt, hμ₀1_gt⟩⟩

/-- In Case G, `sec4Rho η + ξ < sec4F (sec4LastIndex η) (sec4Rho η + ξ)` for
`1 ≤ ξ ≤ sec4Arg η - sec4Rho η`. -/
lemma sec4F_lastIndex_add_rho_lt {η ξ : Ordinal.{0}}
    (hη : η ∈ segVal (ω_ 2) (sec4F 0)) (hζ : sec4LastIndex η ≤ ω_ 2)
    (hξ1 : 1 ≤ ξ) (hξ_le : ξ ≤ sec4Arg η - sec4Rho η) :
    sec4Rho η + ξ < sec4F (sec4LastIndex η) (sec4Rho η + ξ) := by
  set ζ := sec4LastIndex η
  obtain ⟨_, hρ_lt, hcases⟩ := sec4Rho_spec hη hζ
  have harg_pos : 0 < sec4Arg η := zero_lt_one.trans_le (one_le_sec4Arg hη)
  have hle_arg : sec4Rho η + ξ ≤ sec4Arg η := by
    calc sec4Rho η + ξ ≤ sec4Rho η + (sec4Arg η - sec4Rho η) := by gcongr
      _ = sec4Arg η := Ordinal.add_sub_cancel_of_le (hρ_lt harg_pos).le
  have h1_sum : 1 ≤ sec4Rho η + ξ := hξ1.trans le_add_self
  have h2_sum : sec4Rho η + ξ < ω_ 2 := hle_arg.trans_lt (sec4Arg_lt_omega2 hη)
  have hnorm0 := sec4F_isNormalClass (hζ.trans (le_of_lt (lt_add_one (ω_ 2))))
  have hle_f : sec4Rho η + ξ ≤ sec4F ζ (sec4Rho η + ξ) := hnorm0.le_apply h1_sum h2_sum
  refine hle_f.lt_of_ne fun heq ↦ ?_
  have hmem : sec4Rho η + ξ ∈ segVal (ω_ 2) (sec4F (ζ + 1)) :=
    (sec4F_apply_eq_self_iff hζ).1 ⟨h1_sum, h2_sum, heq.symm⟩
  obtain ⟨ν, hν1, hν2, hνeq⟩ := mem_segVal_iff.1 hmem
  have hnorm1 := sec4F_isNormalClass (by gcongr : ζ + 1 ≤ ω_ 2 + 1)
  rcases hcases with ⟨hlt1, _⟩ | ⟨μ, hμ1, hμ2, hρeq, _, hμ1gt⟩
  · have hle1 : sec4F (ζ + 1) 1 ≤ sec4Rho η + ξ :=
      hνeq ▸ hnorm1.monotoneOn le_rfl hν1 hν2
    have hle_arg_eta : sec4Arg η ≤ η :=
      (hnorm0.le_apply (one_le_sec4Arg hη) (sec4Arg_lt_omega2 hη)).trans_eq
        (sec4F_lastIndex_sec4Arg hη)
    exact (hle1.trans (hle_arg.trans hle_arg_eta)).not_gt hlt1
  · have hlt_ρ : sec4F (ζ + 1) μ < sec4F (ζ + 1) ν := by
      rw [← hρeq, hνeq]
      exact lt_add_of_pos_right _ (zero_lt_one.trans_le hξ1)
    have hμν : μ < ν := (hnorm1.lt_iff hμ1 hμ2 hν1 hν2).1 hlt_ρ
    have hμ1_2 : μ + 1 < ω_ 2 := (isSuccLimit_omega 2).add_one_lt hμ2
    have hle1 : sec4F (ζ + 1) (μ + 1) ≤ sec4Arg η := by
      calc sec4F (ζ + 1) (μ + 1) ≤ sec4F (ζ + 1) ν :=
          hnorm1.monotoneOn (hμ1.trans le_self_add) (add_one_le_of_lt hμν) hν2
        _ = sec4Rho η + ξ := hνeq
        _ ≤ sec4Arg η := hle_arg
    have hfp1 : sec4F ζ (sec4F (ζ + 1) (μ + 1)) = sec4F (ζ + 1) (μ + 1) :=
      ((sec4F_apply_eq_self_iff hζ).2 ⟨μ + 1, ⟨hμ1.trans le_self_add, hμ1_2⟩, rfl⟩).2.2
    have harg_lt : sec4Arg η < sec4F (ζ + 1) (μ + 1) := by
      have h12 := hnorm1.mapsTo (hμ1.trans le_self_add) hμ1_2
      refine (hnorm0.lt_iff (one_le_sec4Arg hη) (sec4Arg_lt_omega2 hη) h12.1 h12.2).1 ?_
      rw [sec4F_lastIndex_sec4Arg hη, hfp1]
      exact hμ1gt
    exact (hle1.trans_lt harg_lt).false

/-- Threshold invariance `sec4Rho η' = sec4Rho η` when `sec4LastIndex η' = sec4LastIndex η` and
`sec4Rho η < η' < η` (or `sec4Rho η = 0`). -/
lemma sec4Rho_eq_of_lt {η η' : Ordinal.{0}}
    (hη : η ∈ segVal (ω_ 2) (sec4F 0)) (hζ : sec4LastIndex η ≤ ω_ 2)
    (hζeq : sec4LastIndex η' = sec4LastIndex η)
    (hlo : sec4Rho η = 0 ∨ sec4Rho η < η') (hhi : η' < η) :
    sec4Rho η' = sec4Rho η := by
  set ζ := sec4LastIndex η
  have hnorm1 := sec4F_isNormalClass (by gcongr : ζ + 1 ≤ ω_ 2 + 1)
  rcases (sec4Rho_spec hη hζ).2.2 with ⟨hlt1, hρ0⟩ | ⟨μ, hμ1, hμ2, hρeq, _, hμ1gt⟩
  · have hlt1' : η' < sec4F (sec4LastIndex η' + 1) 1 := hζeq.symm ▸ (hhi.trans hlt1)
    rw [hρ0]
    exact ite_eq_left_iff.2 fun h ↦ absurd hlt1' h
  · have hρ_pos : 1 ≤ sec4Rho η := hρeq ▸ hnorm1.one_le hμ1 hμ2
    have hlt_η' : sec4Rho η < η' := hlo.resolve_left (zero_lt_one.trans_le hρ_pos).ne'
    have hge1' : sec4F (sec4LastIndex η' + 1) 1 ≤ η' := by
      rw [hζeq]
      exact (hnorm1.monotoneOn le_rfl hμ1 hμ2).trans (hρeq ▸ hlt_η'.le)
    have hnot1' : ¬ η' < sec4F (sec4LastIndex η' + 1) 1 := hge1'.not_gt
    have hρ'_eq : sec4Rho η' = sec4F (sec4LastIndex η' + 1)
        (sSup {ν : Ordinal.{0} | 1 ≤ ν ∧ ν < ω_ 2 ∧ sec4F (sec4LastIndex η' + 1) ν < η'}) :=
      ite_eq_right_iff.2 fun h ↦ absurd h hnot1'
    rw [hρ'_eq, hζeq, hρeq]
    congr 1
    let T' : Set Ordinal.{0} :=
      {ν : Ordinal.{0} | 1 ≤ ν ∧ ν < ω_ 2 ∧ sec4F (ζ + 1) ν < η'}
    have hμT' : μ ∈ T' := ⟨hμ1, hμ2, hρeq ▸ hlt_η'⟩
    have hbd' : ∀ ν ∈ T', ν ≤ μ := by
      intro ν hν
      rw [← lt_add_one_iff]
      refine (hnorm1.lt_iff hν.1 hν.2.1 (hμ1.trans le_self_add)
        ((isSuccLimit_omega 2).add_one_lt hμ2)).1 ?_
      exact hν.2.2.trans (hhi.trans hμ1gt)
    exact le_antisymm (csSup_le ⟨μ, hμT'⟩ hbd') (le_csSup ⟨μ, hbd'⟩ hμT')

/-- When `ζ ≤ ω_ 2`, `1 < ξ' < ω_ 2`, and `sec4F ζ ξ' ∉ segVal (ω_ 2) (sec4F (ζ + 1))`,
`sec4LastIndex (sec4F ζ ξ') = ζ` and `sec4Arg (sec4F ζ ξ') = ξ'`. -/
lemma sec4LastIndex_eq_of_one_lt_arg {ζ ξ' : Ordinal.{0}} (hζ : ζ ≤ ω_ 2)
    (h1 : 1 < ξ') (h2 : ξ' < ω_ 2)
    (hnot : sec4F ζ ξ' ∉ segVal (ω_ 2) (sec4F (ζ + 1))) :
    sec4LastIndex (sec4F ζ ξ') = ζ ∧ sec4Arg (sec4F ζ ξ') = ξ' := by
  have hζ_le : ζ ≤ ω_ 2 + 1 := hζ.trans (le_of_lt (lt_add_one (ω_ 2)))
  have hmem : sec4F ζ ξ' ∈ segVal (ω_ 2) (sec4F ζ) := ⟨ξ', ⟨h1.le, h2⟩, rfl⟩
  have hmax : ∀ ζ', ζ < ζ' → ζ' ≤ ω_ 2 + 1 →
      sec4F ζ ξ' ∉ segVal (ω_ 2) (sec4F ζ') := by
    intro ζ' hζζ' hζ'le hmem'
    rcases eq_or_lt_of_le hζ with rfl | hζ_lt2
    · exact hnot ((le_antisymm hζ'le (add_one_le_of_lt hζζ')) ▸ hmem')
    · rcases lt_or_ge ζ' (ω_ 2) with hζ'2 | hζ'ge
      · exact hnot (sec4F_segVal_subset (add_one_le_of_lt hζζ') hζ'2 hmem')
      · have hmem2 : sec4F ζ ξ' ∈ segVal (ω_ 2) (sec4F (ω_ 2)) := by
          rcases eq_or_lt_of_le hζ'ge with rfl | hgt
          · exact hmem'
          · exact sec4F_segVal_add_one_subset le_rfl
              ((le_antisymm hζ'le (add_one_le_of_lt hgt)) ▸ hmem')
        obtain ⟨μ, hμ1, hμ2, hμeq⟩ := mem_segVal_iff.1 hmem2
        rw [sec4F_omega2 hμ2] at hμeq
        rcases lt_trichotomy μ ζ with hlt | rfl | hgt
        · have hnorm_ζ := sec4F_isNormalClass hζ_le
          have hfp := sec4F_fp_of_lt hlt hζ_lt2 h1.le h2
          have h1f : 1 < sec4F ζ ξ' := h1.trans_le (hnorm_ζ.le_apply h1.le h2)
          have hf_lt : sec4F ζ ξ' < ω_ 2 := hnorm_ζ.lt h1.le h2
          have hlt' := (sec4F_isNormalClass ((hlt.trans hζ_lt2).le.trans
            (le_of_lt (lt_add_one (ω_ 2))))).strictMonoOn le_rfl h1f hf_lt
          exact hlt'.ne (hμeq.trans hfp.symm)
        · have hlt' := (sec4F_isNormalClass hζ_le).strictMonoOn le_rfl h1 h2
          exact hlt'.ne hμeq
        · exact hnot (sec4F_segVal_subset (add_one_le_of_lt hgt) hμ2 ⟨1, ⟨le_rfl,
            one_lt_omega_of_ord 2⟩, hμeq⟩)
  have hlast := sec4LastIndex_eq_of_spec hζ_le hmem hmax
  have h0 := sec4F_mem_segVal_zero_of_mem hζ_le hmem
  exact ⟨hlast, sec4Arg_eq_of_eq h0 h1.le h2 (by rw [hlast])⟩

/-- For `ζ ≤ ω_ 2` and `1 < ξ' < ω_ 2`, if `η = sec4F ζ ξ'` lies in a Case G interval
`(sec4F (ζ + 1) μ, sec4F (ζ + 1) (μ + 1))` (or `< sec4F (ζ + 1) 1` with `ρ = 0`), then
`sec4LastIndex η = ζ`, `sec4Arg η = ξ'`, and `sec4Rho η = ρ`. -/
lemma sec4_lastIndex_arg_rho_of_gap {η ζ ξ' ρ : Ordinal.{0}} (hζ : ζ ≤ ω_ 2)
    (h1 : 1 < ξ') (h2 : ξ' < ω_ 2) (hηeq : η = sec4F ζ ξ')
    (hgap : (η < sec4F (ζ + 1) 1 ∧ ρ = 0) ∨
      ∃ μ, 1 ≤ μ ∧ μ < ω_ 2 ∧ ρ = sec4F (ζ + 1) μ ∧
        sec4F (ζ + 1) μ < η ∧ η < sec4F (ζ + 1) (μ + 1)) :
    sec4LastIndex η = ζ ∧ sec4Arg η = ξ' ∧ sec4Rho η = ρ := by
  have hnot1 : sec4F ζ ξ' ∉ segVal (ω_ 2) (sec4F (ζ + 1)) := by
    rintro ⟨ν, hν, hνeq⟩
    rw [← hηeq] at hνeq
    have hnorm1 := sec4F_isNormalClass (by gcongr : ζ + 1 ≤ ω_ 2 + 1)
    rcases hgap with ⟨hlt1, _⟩ | ⟨μ, hμ1, hμ2, _, hμlt, hμ1gt⟩
    · exact (hnorm1.monotoneOn le_rfl hν.1 hν.2).not_gt (hνeq ▸ hlt1)
    · rcases le_or_gt ν μ with hle_μ | hgt_μ
      · exact ((hnorm1.monotoneOn hν.1 hle_μ hμ2).trans_lt hμlt).ne hνeq
      · exact (hμ1gt.trans_le (hnorm1.monotoneOn (hμ1.trans le_self_add)
          (add_one_le_of_lt hgt_μ) hν.2)).ne hνeq.symm
  obtain ⟨hlast, harg⟩ := sec4LastIndex_eq_of_one_lt_arg hζ h1 h2 hnot1
  rw [← hηeq] at hlast harg
  refine ⟨hlast, harg, ?_⟩
  rcases hgap with ⟨hlt1, rfl⟩ | ⟨μ, hμ1, hμ2, rfl, hμlt, hμ1gt⟩
  · rw [sec4Rho]
    exact ite_eq_left_iff.2 fun h ↦ absurd (hlast ▸ hlt1) h
  · have hnorm1 := sec4F_isNormalClass (by gcongr : ζ + 1 ≤ ω_ 2 + 1)
    have hnot1' : ¬ η < sec4F (sec4LastIndex η + 1) 1 := by
      rw [hlast]
      exact ((hnorm1.monotoneOn le_rfl hμ1 hμ2).trans_lt hμlt).le.not_gt
    have hρ_eq : sec4Rho η = sec4F (sec4LastIndex η + 1)
        (sSup {ν : Ordinal.{0} | 1 ≤ ν ∧ ν < ω_ 2 ∧
          sec4F (sec4LastIndex η + 1) ν < η}) := by
      rw [sec4Rho]
      exact ite_eq_right_iff.2 fun h ↦ absurd h hnot1'
    rw [hρ_eq, hlast]
    congr 1
    let T : Set Ordinal.{0} :=
      {ν : Ordinal.{0} | 1 ≤ ν ∧ ν < ω_ 2 ∧ sec4F (ζ + 1) ν < η}
    have hbd : ∀ ν ∈ T, ν ≤ μ := fun ν hν ↦ by
      rw [← lt_add_one_iff]
      exact (hnorm1.lt_iff hν.1 hν.2.1 (hμ1.trans le_self_add)
        ((isSuccLimit_omega 2).add_one_lt hμ2)).1 (hν.2.2.trans hμ1gt)
    exact le_antisymm (csSup_le ⟨μ, ⟨hμ1, hμ2, hμlt⟩⟩ hbd)
      (le_csSup ⟨μ, hbd⟩ ⟨hμ1, hμ2, hμlt⟩)

end Papers.arxiv_1903_04609
