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
# Limit Analysis of Veblen-Type Hierarchies (§5)

This module formalizes §5 of Heinz Bachmann (1950), `arXiv:1903.04609`, analyzing the structural
properties required of a transfinite hierarchy `phi` of class-1 normal functions indexed up to
a limit ordinal `Λ ≤ ω_ 2`.

## Main declarations

- `BachmannCoreSystem`, `BachmannSystem`: §5.1 systems of length `Λ ≤ ω_ 2` under conditions
  1)–2) and 1)–4), respectively.
- `sec5_theorem1_restricted`, `sec5_theorem1`: §5.2 Theorem 1 and its remark, proving empty
  common-value intersection along any strictly ascending `ω₁`-sequence below `Λ`.
- `sec5_theorem2`, `sec5_theorem2'`: §5.2 Theorems 2 and 2' (`Λ < ω_ 2` and `IsThirdKind Λ`).
- `BachmannSystem.exists_last_phi`, `BachmannSystem.distSeq`, `sec5_theorem3`: §5.2 Theorem 3,
  extracting maximal indices and building distinguished `ω`-sequences for all limit `y < ω₁`.

## Source correspondence

Corresponds to `main.tex`, §5 (lines 1486–1789).

## Formalization notes

- §5.1 (line 1525): `1 ≤ x < τ_η` is repaired to `0 ≤ x < τ_η` for condition 2b, matching §3.2.
- §5.1 (lines 1537, 1549–1550): `Lim_{x < Ω} η_x` for second-kind `η` is a typo for
  `Lim_{x < τ_η} η_x`, and `Lim_{ν < λ} = Λ`, `Vφ_ν` stand for `Lim_{ν < λ} η_ν = Λ`, `Vφ_{η_ν}`.
- §5.2 Theorem 1 (lines 1596, 1605): prints `η` for `α` and omits `<` in `Lim η_x' Λ`.
- §5.2 Theorem 2' (lines 1656–1667): prints `Vφ_n` for `Vφ_{ζ_n}`, and `Vφ_{η_{m+1}}` for
  `Vφ_{η_m + 1}`.
- §5.2 Theorem 3 (lines 1695–1697): prints `1 ≤ x₀ < ω` instead of `1 ≤ x₀ < y`, and uses
  the repaired index `x₁' = x₁ - 1` (not `x₁`) from §3.3.
-/

public section

open Cardinal Order Ordinal Set
open scoped Ordinal

namespace Papers.arxiv_1903_04609

/-! ### §5.1 Core and full Bachmann systems -/

/-- A sequence `{phi η}` of class-1 normal functions of limit length `Λ ≤ ω_ 2` satisfying
Bachmann's §5.1 conditions 1) and 2). -/
structure BachmannCoreSystem (Λ : Ordinal.{0}) where
  /-- `Λ` is a limit ordinal. -/
  Λ_lim : IsSuccLimit Λ
  /-- `Λ` lies in or at the end of the third number class. -/
  Λ_le : Λ ≤ ω_ 2
  /-- Hierarchy of class-1 normal functions `η ↦ phi η`. -/
  phi : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}
  /-- Assigned sequence length `τ_η ≤ ω₁` for limit ordinals `η < Λ`. -/
  tau : Ordinal.{0} → Ordinal.{0}
  /-- Assigned ascending sequence `x ↦ seq η x` for limit ordinals `η < Λ`. -/
  seq : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}
  /-- Each `phi η` (`η < Λ`) is normal of class 1. -/
  phi_isNormal : ∀ η < Λ, IsNormalClass 1 (phi η)
  /-- Condition 1a): `phi 0 x = ω ^ x` on `[1, ω₁)`. -/
  phi_zero : ∀ x, 1 ≤ x → x < ω₁ → phi 0 x = ω ^ x
  /-- Condition 1b): `phi (η + 1) = segDeriv ω₁ (phi η)` on `[1, ω₁)`. -/
  phi_succ : ∀ η, η + 1 < Λ → ∀ x, 1 ≤ x → x < ω₁ →
    phi (η + 1) x = segDeriv ω₁ (phi η) x
  /-- Coherence of `(tau η, seq η)` as an ascending sequence of limit length `≤ ω₁` to `η`. -/
  limit_seq : ∀ η < Λ, IsSuccLimit η → 0 < tau η ∧ tau η ≤ ω₁ ∧ IsSuccLimit (tau η) ∧
    (∀ ⦃a b⦄, a < b → b < tau η → seq η a < seq η b) ∧ (⨆ x : Iio (tau η), seq η x.1) = η
  /-- Condition 1c): at second-kind limits (`tau η < ω₁`), `Vφ_η = ⋂ x < tau η, Vφ_{η_x}`. -/
  phi_secondKind : ∀ η < Λ, IsSuccLimit η → tau η < ω₁ →
    segVal ω₁ (phi η) = ⋂ x : Iio (tau η), segVal ω₁ (phi (seq η x.1))
  /-- Condition 1d): at third-kind limits (`tau η = ω₁`), `phi η x = phi (seq η x) 1`. -/
  phi_thirdKind : ∀ η < Λ, IsSuccLimit η → tau η = ω₁ →
    ∀ x, 1 ≤ x → x < ω₁ → phi η x = phi (seq η x) 1
  /-- Condition 2a): for limit `x < tau η`, `seq η x` is limit with matching initial sequence. -/
  cond2a : ∀ η < Λ, IsSuccLimit η → ∀ x < tau η, IsSuccLimit x →
    IsSuccLimit (seq η x) ∧ tau (seq η x) = x ∧ ∀ x' < x, seq (seq η x) x' = seq η x'
  /-- Condition 2b): thinning arrow `seq η x + 1 → seq η (x + 1)` for `x < tau η`. -/
  cond2b : ∀ η < Λ, IsSuccLimit η → ∀ x < tau η, arrowRel ω₁ phi (seq η x + 1) (seq η (x + 1))

/-- A full Bachmann system of length `Λ ≤ ω_ 2` satisfying §5.1 conditions 1)–4). -/
structure BachmannSystem (Λ : Ordinal.{0}) extends BachmannCoreSystem Λ where
  /-- Condition 3): second-kind `η < Λ` with `phi η 1 = tau η` embeds into a third-kind `η̃`. -/
  cond3 : ∀ η < Λ, IsSuccLimit η → tau η < ω₁ → phi η 1 = tau η →
    ∃ η_tilde < Λ, IsSuccLimit η_tilde ∧ tau η_tilde = ω₁ ∧ η < η_tilde ∧
      (∀ x < tau η, seq η_tilde x = seq η x) ∧ seq η_tilde (tau η) = η
  /-- Condition 4): any ascending sequence of limit length converging to `Λ` has empty `⋂`. -/
  cond4 : ∀ (lam : Ordinal.{0}) (η' : Ordinal.{0} → Ordinal.{0}), IsSuccLimit lam →
    (∀ ν < lam, η' ν < Λ) → (∀ ⦃a b⦄, a < b → b < lam → η' a < η' b) →
    (⨆ ν : Iio lam, η' ν.1) = Λ → (⋂ ν : Iio lam, segVal ω₁ (phi (η' ν.1))) = ∅

namespace BachmannCoreSystem

private lemma seq_lt {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η x : Ordinal.{0}}
    (hη : η < Λ) (hl : IsSuccLimit η) (hx : x < S.tau η) : S.seq η x < η := by
  have hi := S.limit_seq η hη hl; have hx1 := hi.2.2.1.add_one_lt hx
  exact (hi.2.2.2.1 (lt_add_one x) hx1).trans_le
    ((Ordinal.le_iSup (fun y : Iio (S.tau η) ↦ S.seq η y.1) ⟨x + 1, hx1⟩).trans_eq hi.2.2.2.2)

private lemma isNormalOn_phi {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) : IsNormalOn (ℵ_ (1 : Ordinal.{0})).ord (S.phi η) := by
  rw [ord_aleph]; exact S.phi_isNormal η hη

private lemma segVal_succ_subset {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) : segVal ω₁ (S.phi (η + 1)) ⊆ segVal ω₁ (S.phi η) := by
  rintro _ ⟨x, hx, rfl⟩; rw [S.phi_succ η (S.Λ_lim.add_one_lt hη) x hx.1 hx.2]
  have hs := (S.isNormalOn_phi hη).segVal_segDeriv_subset isRegular_aleph1 aleph1_ne_aleph0
  rw [ord_aleph] at hs; exact hs ⟨x, hx, rfl⟩

private lemma phi_succ_fp {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η z : Ordinal.{0}}
    (hη : η < Λ) (hz : z ∈ segVal ω₁ (S.phi (η + 1))) : S.phi η z = z := by
  obtain ⟨x, hx1, hxω, rfl⟩ := mem_segVal_iff.1 hz
  rw [S.phi_succ η (S.Λ_lim.add_one_lt hη) x hx1 hxω]
  have hf := (S.isNormalOn_phi hη).segDeriv_fp isRegular_aleph1 aleph1_ne_aleph0 hx1
  rw [ord_aleph] at hf; exact hf hxω

/-- Every value in `segVal ω₁ (S.phi η)` (`η < Λ`) is a limit ordinal. -/
lemma phi_values_limit {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) :
    ∀ η < Λ, ∀ z ∈ segVal ω₁ (S.phi η), IsSuccLimit z := by
  intro η hη; induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro z hz; rcases zero_or_succ_or_isSuccLimit η with rfl | ⟨η', rfl⟩ | hl
    · obtain ⟨x, hx1, hxω, rfl⟩ := mem_segVal_iff.1 hz; rw [S.phi_zero x hx1 hxω]
      exact isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans_le hx1).ne'
    · exact ih η' (lt_succ η') ((lt_succ η').trans hη) z
        (S.segVal_succ_subset ((lt_succ η').trans hη) (succ_eq_add_one η' ▸ hz))
    · have hi := S.limit_seq η hη hl; rcases hi.2.1.eq_or_lt with ht | ht
      · obtain ⟨x, hx1, hxω, rfl⟩ := mem_segVal_iff.1 hz
        rw [S.phi_thirdKind η hη hl ht x hx1 hxω]
        have hlt := S.seq_lt hη hl (ht.symm ▸ hxω)
        exact ih _ hlt (hlt.trans hη) _ ⟨1, ⟨le_rfl, one_lt_omega_of_ord 1⟩, rfl⟩
      · rw [S.phi_secondKind η hη hl ht, mem_iInter] at hz
        have hlt := S.seq_lt hη hl hi.1; exact ih _ hlt (hlt.trans hη) _ (hz ⟨0, hi.1⟩)

/-- One-step arrow `η → η + 1` for all `η < Λ`. -/
lemma arrowRel_succ {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) : arrowRel ω₁ S.phi η (η + 1) := arrowRel_add_one_iff.2 (S.segVal_succ_subset hη)

private lemma exists_seq_ge_of_lt {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) (hl : IsSuccLimit η) {x ζ : Ordinal.{0}} (hx : x < S.tau η)
    (h1 : S.seq η x < ζ) (h2 : ζ < η) : ∃ z < S.tau η, x < z ∧ ζ ≤ S.seq η z := by
  obtain ⟨z, hz⟩ := Ordinal.lt_iSup_iff.1 ((S.limit_seq η hη hl).2.2.2.2.symm ▸ h2)
  refine ⟨z.1, z.2, ?_, hz.le⟩; by_contra! hzx
  rcases hzx.eq_or_lt with rfl | hlt
  · exact (h1.trans hz).false
  · exact (h1.trans hz).not_gt ((S.limit_seq η hη hl).2.2.2.1 hlt hx)

private lemma arrowRel_seq_and_secondKind {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) :
    ∀ η < Λ, IsSuccLimit η →
      (∀ ⦃x y⦄, x < y → y < S.tau η → arrowRel ω₁ S.phi (S.seq η x) (S.seq η y)) ∧
      (S.tau η < ω₁ → ∀ x < S.tau η, arrowRel ω₁ S.phi (S.seq η x) η) := by
  intro η hη hl; induction η using WellFoundedLT.induction with
  | ind η ih =>
    have hp : ∀ ⦃x y⦄, x < y → y < S.tau η → arrowRel ω₁ S.phi (S.seq η x) (S.seq η y) := by
      intro x y hxy hy; induction y using WellFoundedLT.induction generalizing x with
      | ind y ihy =>
        rcases zero_or_succ_or_isSuccLimit y with rfl | ⟨y', rfl⟩ | hy_l
        · exact absurd hxy not_lt_bot
        · rw [succ_eq_add_one] at hxy hy ⊢; have hy' := (lt_add_one y').trans hy
          have hs := arrowRel_trans (lt_add_one _)
            (S.arrowRel_succ ((S.seq_lt hη hl hy').trans hη)) (S.cond2b η hη hl y' hy')
          rcases (lt_add_one_iff.1 hxy).eq_or_lt with rfl | hxy'
          · exact hs
          · exact arrowRel_trans ((S.limit_seq η hη hl).2.2.2.1 hxy' hy')
              (ihy y' (lt_add_one y') hxy' hy') hs
        · have hc := S.cond2a η hη hl y hy hy_l
          have hsub := (ih _ (S.seq_lt hη hl hy) ((S.seq_lt hη hl hy).trans hη) hc.1).2
          rw [hc.2.1] at hsub
          have hr := hsub (hy.trans_le (S.limit_seq η hη hl).2.1) x hxy
          rwa [hc.2.2 x hxy] at hr
    refine ⟨hp, fun ht x hx η' hlt hle ↦ ?_⟩
    rcases hle.eq_or_lt with heq | hη'
    · intro z hz; rw [heq, S.phi_secondKind η hη hl ht] at hz; exact mem_iInter.1 hz ⟨x, hx⟩
    · obtain ⟨z, hz, hxz, hlez⟩ := S.exists_seq_ge_of_lt hη hl hx hlt hη'
      exact hp hxz hz η' hlt hlez

/-- `S.seq η x → S.seq η y` for any `x < y < S.tau η`. -/
lemma arrowRel_seq_pair {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) (hl : IsSuccLimit η) {x y : Ordinal.{0}} (hxy : x < y) (hy : y < S.tau η) :
    arrowRel ω₁ S.phi (S.seq η x) (S.seq η y) :=
  (S.arrowRel_seq_and_secondKind η hη hl).1 hxy hy

/-- At any second-kind limit `η < Λ`, `S.seq η x → η` for all `x < S.tau η`. -/
lemma arrowRel_secondKind {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) (hl : IsSuccLimit η) (ht : S.tau η < ω₁) {x : Ordinal.{0}} (hx : x < S.tau η) :
    arrowRel ω₁ S.phi (S.seq η x) η :=
  (S.arrowRel_seq_and_secondKind η hη hl).2 ht x hx

/-- For any limit `η < Λ`, `x < S.tau η`, and `S.seq η x < ζ < η`, `Vφ_ζ ⊆ Vφ_{S.seq η x}`. -/
lemma segVal_subset_of_seq_lt_lt {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) (hl : IsSuccLimit η) {x ζ : Ordinal.{0}} (hx : x < S.tau η)
    (h1 : S.seq η x < ζ) (h2 : ζ < η) :
    segVal ω₁ (S.phi ζ) ⊆ segVal ω₁ (S.phi (S.seq η x)) := by
  obtain ⟨z, hz, hxz, hlez⟩ := S.exists_seq_ge_of_lt hη hl hx h1 h2
  exact S.arrowRel_seq_pair hη hl hxz hz ζ h1 hlez

private lemma segVal_subset_seq_add_one {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ)
    {η : Ordinal.{0}} (hη : η < Λ) (hl : IsSuccLimit η) {a b η' : Ordinal.{0}} (hab : a < b)
    (hb : b < S.tau η) (h1 : S.seq η a < η') (h2 : η' ≤ S.seq η b) :
    segVal ω₁ (S.phi η') ⊆ segVal ω₁ (S.phi (S.seq η a + 1)) := by
  have hi := S.limit_seq η hη hl; have ha := hab.trans hb; have ha1 := hi.2.2.1.add_one_lt ha
  have hstep : segVal ω₁ (S.phi (S.seq η (a + 1))) ⊆ segVal ω₁ (S.phi (S.seq η a + 1)) := by
    rcases (add_one_le_of_lt (hi.2.2.2.1 (lt_add_one a) ha1)).eq_or_lt with h | h
    · rw [h]
    · exact S.cond2b η hη hl a ha (S.seq η (a + 1)) h le_rfl
  rcases le_or_gt η' (S.seq η (a + 1)) with hle | hgt
  · rcases (add_one_le_of_lt h1).eq_or_lt with h | h
    · rw [h]
    · exact S.cond2b η hη hl a ha η' h hle
  · have ha1_b : a + 1 < b := by
      by_contra! hba; exact hgt.not_ge (h2.trans (hba.eq_or_lt.elim (· ▸ le_rfl)
        fun h ↦ (hi.2.2.2.1 h ha1).le))
    exact (S.arrowRel_seq_pair hη hl ha1_b hb η' hgt h2).trans hstep

/-- Monotonicity of `x ↦ S.phi (S.seq η x) 1` along `S.seq η`. -/
lemma phi_seq_one_strictMono {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) (hl : IsSuccLimit η) {a b : Ordinal.{0}} (hab : a < b) (hb : b < S.tau η) :
    S.phi (S.seq η a) 1 < S.phi (S.seq η b) 1 := by
  have ha_lt := (S.seq_lt hη hl (hab.trans hb)).trans hη
  have hb_lt := (S.seq_lt hη hl hb).trans hη
  have hsub := S.segVal_subset_seq_add_one hη hl hab hb ((S.limit_seq η hη hl).2.2.2.1 hab hb)
    le_rfl
  have hb_ico := (S.phi_isNormal _ hb_lt).mapsTo le_rfl (one_lt_omega_of_ord 1)
  have h1_lt := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit
    (S.phi_values_limit _ ha_lt _ ⟨1, ⟨le_rfl, one_lt_omega_of_ord 1⟩, rfl⟩))
  exact (S.phi_isNormal _ ha_lt).one_apply_lt_of_fp h1_lt hb_ico.1 hb_ico.2
    (S.phi_succ_fp ha_lt (hsub ⟨1, ⟨le_rfl, one_lt_omega_of_ord 1⟩, rfl⟩))

private lemma le_phi_seq_one {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) (hl : IsSuccLimit η) {x : Ordinal.{0}} (hx : x < S.tau η) :
    x ≤ S.phi (S.seq η x) 1 := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases zero_or_succ_or_isSuccLimit x with rfl | ⟨w, rfl⟩ | _
    · exact bot_le
    · rw [succ_eq_add_one] at hx ⊢; rw [add_one_le_iff]
      exact (ih w (lt_add_one w) ((lt_add_one w).trans hx)).trans_lt
        (S.phi_seq_one_strictMono hη hl (lt_add_one w) hx)
    · exact le_of_forall_lt fun z hz ↦ (ih z hz (hz.trans hx)).trans_lt
        (S.phi_seq_one_strictMono hη hl hz hx)

/-- At any second-kind limit `η < Λ`, `S.tau η ≤ S.phi η 1` (the sharp direction of §3.2). -/
lemma tau_le_phi_one {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) (hl : IsSuccLimit η) (ht : S.tau η < ω₁) : S.tau η ≤ S.phi η 1 := by
  conv_lhs => rw [← (S.limit_seq η hη hl).2.2.1.iSup_Iio]
  refine Ordinal.iSup_le fun x ↦ ?_
  have hsub : segVal ω₁ (S.phi η) ⊆ segVal ω₁ (S.phi (S.seq η x.1)) := by
    rw [S.phi_secondKind η hη hl ht]; exact iInter_subset _ x
  exact (S.le_phi_seq_one hη hl x.2).trans ((S.phi_isNormal _
    ((S.seq_lt hη hl x.2).trans hη)).le_of_segVal_subset (S.phi_isNormal η hη) hsub le_rfl
    (one_lt_omega_of_ord 1))

/-- Along any third-kind limit `η < Λ`, `⋂ x < ω₁, segVal ω₁ (S.phi (S.seq η x)) = ∅`. -/
lemma iInter_seq_omega1_empty {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) {η : Ordinal.{0}}
    (hη : η < Λ) (hl : IsSuccLimit η) (ht : S.tau η = ω₁) :
    (⋂ x : Iio ω₁, segVal ω₁ (S.phi (S.seq η x.1))) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro α hα; rw [mem_iInter] at hα
  have h0 : (0 : Ordinal.{0}) < ω₁ := (one_lt_omega_of_ord 1).bot_lt
  have hα_lt := ((S.phi_isNormal _ ((S.seq_lt hη hl (ht.symm ▸ h0)).trans hη)).segVal_subset_Ico
    (hα ⟨0, h0⟩)).2
  have hα1 := (isSuccLimit_omega 1).add_one_lt hα_lt
  obtain ⟨z, hz1, hzω, hzeq⟩ := mem_segVal_iff.1 (hα ⟨α + 1, hα1⟩)
  exact (lt_add_one α).not_ge (((S.le_phi_seq_one hη hl (ht.symm ▸ hα1)).trans
    ((S.phi_isNormal _ ((S.seq_lt hη hl (ht.symm ▸ hα1)).trans hη)).monotoneOn
      le_rfl hz1 hzω)).trans_eq hzeq)

/-- Every value set `segVal ω₁ (S.phi η)` (`η < Λ`) is contained in `segVal ω₁ (S.phi 0)`. -/
lemma segVal_subset_zero {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) :
    ∀ η < Λ, segVal ω₁ (S.phi η) ⊆ segVal ω₁ (S.phi 0) := by
  intro η hη; induction η using WellFoundedLT.induction with
  | ind η ih =>
    rcases zero_or_succ_or_isSuccLimit η with rfl | ⟨η', rfl⟩ | hl
    · exact Subset.rfl
    · exact (S.segVal_succ_subset ((lt_succ η').trans hη)).trans
        (ih η' (lt_succ η') ((lt_succ η').trans hη))
    · have hi := S.limit_seq η hη hl; rcases hi.2.1.eq_or_lt with ht | ht
      · intro z hz; obtain ⟨x, hx1, hxω, rfl⟩ := mem_segVal_iff.1 hz
        rw [S.phi_thirdKind η hη hl ht x hx1 hxω]; have hlt := S.seq_lt hη hl (ht.symm ▸ hxω)
        exact ih _ hlt (hlt.trans hη) ⟨1, ⟨le_rfl, one_lt_omega_of_ord 1⟩, rfl⟩
      · intro z hz; rw [S.phi_secondKind η hη hl ht] at hz; have hlt := S.seq_lt hη hl hi.1
        exact ih _ hlt (hlt.trans hη) (mem_iInter.1 hz ⟨0, hi.1⟩)

end BachmannCoreSystem

/-! ### §5.2 Theorems 1, 2, and 2' -/

/-- §5.2 Remark on Theorem 1 (`main.tex:1571, 1602`): assuming only conditions 1) and 2), any
strictly ascending `ω₁`-sequence below `Λ` whose supremum is `< Λ` has empty intersection. -/
theorem sec5_theorem1_restricted {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ)
    {η' : Ordinal.{0} → Ordinal.{0}} (hsm : ∀ ⦃a b⦄, a < b → b < ω₁ → η' a < η' b)
    (hsup_lt : (⨆ x : Iio ω₁, η' x.1) < Λ) :
    (⋂ x : Iio ω₁, segVal ω₁ (S.phi (η' x.1))) = ∅ := by
  set η : Ordinal.{0} := ⨆ x : Iio ω₁, η' x.1
  have h3 : IsThirdKind η := (isThirdKind_iff_exists_seq_omega1 η).2 ⟨η', hsm, rfl⟩
  have htau : S.tau η = ω₁ := by
    have hi := S.limit_seq η hsup_lt h3.1
    refine hi.2.1.eq_or_lt.resolve_right fun hlt ↦ aleph1_ne_aleph0 (h3.2.symm.trans ?_)
    exact ((isSecondKind_iff_exists_seq_lt_omega1 η).2
      ⟨S.tau η, hlt, hi.2.2.1, S.seq η, hi.2.2.2.1, hi.2.2.2.2.symm⟩).2
  rw [eq_empty_iff_forall_notMem]; intro α hα; rw [mem_iInter] at hα
  have hmem : α ∈ ⋂ x₀ : Iio ω₁, segVal ω₁ (S.phi (S.seq η x₀.1)) := by
    rw [mem_iInter]; intro x₀; have hx₀ : x₀.1 < S.tau η := by rw [htau]; exact x₀.2
    obtain ⟨x₁, hx₁⟩ := Ordinal.lt_iSup_iff.1 (S.seq_lt hsup_lt h3.1 hx₀)
    have hx₁s : x₁.1 + 1 < ω₁ := (isSuccLimit_omega 1).add_one_lt x₁.2
    exact S.segVal_subset_of_seq_lt_lt hsup_lt h3.1 hx₀ hx₁ ((hsm (lt_add_one x₁.1) hx₁s).trans_le
      (Ordinal.le_iSup (fun x : Iio ω₁ ↦ η' x.1) ⟨x₁.1 + 1, hx₁s⟩)) (hα x₁)
  rw [S.iInter_seq_omega1_empty hsup_lt h3.1 htau] at hmem; exact hmem

/-- §5.2 Theorem 1 (`main.tex:1571`): in a full Bachmann system, any strictly ascending
`ω₁`-sequence below `Λ` has empty common-value intersection. -/
theorem sec5_theorem1 {Λ : Ordinal.{0}} (S : BachmannSystem Λ)
    {η' : Ordinal.{0} → Ordinal.{0}} (hlt : ∀ x < ω₁, η' x < Λ)
    (hsm : ∀ ⦃a b⦄, a < b → b < ω₁ → η' a < η' b) :
    (⋂ x : Iio ω₁, segVal ω₁ (S.phi (η' x.1))) = ∅ := by
  rcases (Ordinal.iSup_le fun x : Iio ω₁ ↦ (hlt x.1 x.2).le).eq_or_lt with heq | hlt_sup
  · exact S.cond4 ω₁ η' (isSuccLimit_omega 1) hlt hsm heq
  · exact sec5_theorem1_restricted S.toBachmannCoreSystem hsm hlt_sup

private lemma card_Iio_omega1_lt_cof_omega2 :
    Cardinal.lift.{0, 1} #(Iio (ω₁ : Ordinal.{0})) <
      (Ordinal.lift.{1, 0} (ω_ (2 : Ordinal.{0}))).cof := by
  have hcof : (ω_ (2 : Ordinal.{0})).cof = ℵ_ 2 := by rw [← ord_aleph, isRegular_aleph2.cof_ord]
  rw [Cardinal.lift_id'.{0, 1}, ← Ordinal.lift_cof, hcof, cardinalMk_Iio, card_omega,
    Cardinal.lift_lt, aleph_lt_aleph, ← one_add_one_eq_two]; exact lt_add_one 1

private lemma nat_iSup_lt_omega1 {f : ℕ → Ordinal.{0}} (hf : ∀ n : ℕ, f n < ω₁) :
    (⨆ n : ℕ, f n) < ω₁ := Ordinal.iSup_lt_of_lt_cof (by
  rw [Cardinal.mk_nat, ← ord_aleph, isRegular_aleph1.cof_ord]; exact aleph0_lt_aleph_one) hf

private noncomputable def ordSeqOfNat (f : ℕ → Ordinal.{0}) (ν : Ordinal.{0}) : Ordinal.{0} := by
  classical exact if hν : ν < ω then f (lt_omega0.1 hν).choose else 0

private lemma ordSeqOfNat_apply_nat (f : ℕ → Ordinal.{0}) (n : ℕ) :
    ordSeqOfNat f (n : Ordinal.{0}) = f n := by
  classical have hn := natCast_lt_omega0 n
  rw [ordSeqOfNat, dite_eq_left hn, Nat.cast_inj.1 (lt_omega0.1 hn).choose_spec.symm]

private lemma ordSeqOfNat_compose_iSup (f : ℕ → Ordinal.{0}) (F : Ordinal.{0} → Ordinal.{0}) :
    (⨆ ν : Iio (ω : Ordinal.{0}), F (ordSeqOfNat f ν.1)) = ⨆ n : ℕ, F (f n) := by
  classical refine le_antisymm (Ordinal.iSup_le fun ν ↦ ?_) (Ordinal.iSup_le fun n ↦ ?_)
  · rw [ordSeqOfNat, dite_eq_left (mem_Iio.1 ν.2)]; exact Ordinal.le_iSup (fun m ↦ F (f m)) _
  · simpa only [ordSeqOfNat_apply_nat] using Ordinal.le_iSup
      (fun ν : Iio (ω : Ordinal.{0}) ↦ F (ordSeqOfNat f ν.1)) ⟨n, natCast_lt_omega0 n⟩

private lemma ordSeqOfNat_spec {f : ℕ → Ordinal.{0}} {a : Ordinal.{0}}
    (hf_lt : ∀ n, f n < a) (hf_sm : StrictMono f) :
    (∀ ν < ω, ordSeqOfNat f ν < a) ∧
    (∀ ⦃x y⦄, x < y → y < ω → ordSeqOfNat f x < ordSeqOfNat f y) ∧
    (⨆ ν : Iio (ω : Ordinal.{0}), ordSeqOfNat f ν.1) = ⨆ n : ℕ, f n := by
  classical refine ⟨fun ν hν ↦ ?_, fun x y hxy hy ↦ ?_, ordSeqOfNat_compose_iSup f id⟩
  · rw [ordSeqOfNat, dite_eq_left hν]; exact hf_lt _
  · have hx := hxy.trans hy; rw [ordSeqOfNat, dite_eq_left hx, ordSeqOfNat, dite_eq_left hy]
    refine hf_sm ?_
    rwa [← Nat.cast_lt (α := Ordinal.{0}), ← (lt_omega0.1 hx).choose_spec,
      ← (lt_omega0.1 hy).choose_spec]

/-- §5.2 Theorem 2 (`main.tex:1607`): assuming only conditions 1) and 2), the length `Λ` of a
Bachmann core system satisfies `Λ < ω_ 2`. -/
theorem sec5_theorem2 {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ) : Λ < ω_ 2 := by
  classical refine S.Λ_le.lt_of_ne fun heq ↦ ?_
  have hcof2 : (ω_ (2 : Ordinal.{0})).cof = ℵ_ 2 := by rw [← ord_aleph, isRegular_aleph2.cof_ord]
  have h1lt2 : (1 : Ordinal.{0}) < 2 := by rw [← one_add_one_eq_two]; exact lt_add_one 1
  have hbdd : ∀ α ∈ segVal ω₁ (S.phi 0),
      ∃ η_α < ω_ 2, ∀ η, η_α < η → η < ω_ 2 → α ∉ segVal ω₁ (S.phi η) := by
    intro α _; by_contra! hunbdd
    set T' : Set Ordinal.{0} := {η | η < ω_ 2 ∧ α ∈ segVal ω₁ (S.phi η)} ∪ Ici (ω_ 2)
    have hTu : ¬ BddAbove T' := not_bddAbove_iff.2 fun b ↦ ⟨max b (ω_ 2) + 1,
      Or.inr ((le_max_right b (ω_ 2)).trans (lt_add_one _).le),
      (le_max_left b (ω_ 2)).trans_lt (lt_add_one _)⟩
    have hTlt : ∀ x < ω₁, enumOrd T' x < ω_ 2 := fun x hx ↦ by
      induction x using WellFoundedLT.induction with
      | ind x ih =>
        have hc : Cardinal.lift.{0, 1} #(Iio x) < (Ordinal.lift.{1, 0} (ω_ 2)).cof := by
          rw [Cardinal.lift_id'.{0, 1}, ← Ordinal.lift_cof, hcof2, cardinalMk_Iio,
            Cardinal.lift_lt]
          exact (lt_ord.1 (by rwa [ord_aleph] : x < (ℵ_ (1 : Ordinal.{0})).ord)).trans
            (aleph_lt_aleph.2 h1lt2)
        obtain ⟨η, hηb, hη2, hηm⟩ := hunbdd _ (Ordinal.lift_iSup_lt_of_lt_cof hc fun y ↦
          (isSuccLimit_omega 2).add_one_lt (ih y.1 y.2 (y.2.trans hx)))
        exact (enumOrd_le_of_forall_lt (Or.inl ⟨hη2, hηm⟩) fun y hy ↦ (lt_add_one _).trans_le
          ((Ordinal.le_iSup (fun z : Iio x ↦ enumOrd T' z.1 + 1) ⟨y, hy⟩).trans hηb.le)).trans_lt
          hη2
    have hTs : ∀ x : Iio ω₁, enumOrd T' x.1 < ω_ 2 ∧ α ∈ segVal ω₁ (S.phi (enumOrd T' x.1)) :=
      fun x ↦ (enumOrd_mem hTu x.1).resolve_right (hTlt x.1 x.2).not_ge
    have hs : (⨆ x : Iio ω₁, enumOrd T' x.1) < Λ := heq ▸
      Ordinal.lift_iSup_lt_of_lt_cof card_Iio_omega1_lt_cof_omega2 fun x ↦ (hTs x).1
    have hmem := mem_iInter.2 fun x : Iio ω₁ ↦ (hTs x).2
    rw [sec5_theorem1_restricted S (fun _ _ h _ ↦ enumOrd_strictMono hTu h) hs] at hmem
    exact hmem
  choose η_of hη_lt hη_out using fun x : Iio ω₁ ↦ hbdd (S.phi 0 (max x.1 1))
    ⟨max x.1 1, ⟨le_max_right _ _, max_lt x.2 (one_lt_omega_of_ord 1)⟩, rfl⟩
  set H : Ordinal.{0} := ⨆ x : Iio ω₁, η_of x
  have hH1 : H + 1 < Λ := heq ▸ (isSuccLimit_omega 2).add_one_lt
    (Ordinal.lift_iSup_lt_of_lt_cof card_Iio_omega1_lt_cof_omega2 hη_lt)
  have hzm : S.phi (H + 1) 1 ∈ segVal ω₁ (S.phi (H + 1)) :=
    ⟨1, ⟨le_rfl, one_lt_omega_of_ord 1⟩, rfl⟩
  obtain ⟨x, hx1, hxω, hx_eq⟩ := mem_segVal_iff.1 (S.segVal_subset_zero _ hH1 hzm)
  exact hη_out ⟨x, hxω⟩ _ ((Ordinal.le_iSup η_of ⟨x, hxω⟩).trans_lt (lt_add_one _))
    (heq ▸ hH1) (by rwa [max_eq_left hx1, hx_eq])

private lemma tail_subset_succ_of_lt {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ)
    {α : Ordinal.{0}} : ∀ β < Λ, α + 1 ≤ β → ∃ y < ω₁,
      ∀ z ∈ segVal ω₁ (S.phi β), y < z → z ∈ segVal ω₁ (S.phi (α + 1)) := by
  intro β hβ hle; induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨0, (one_lt_omega_of_ord 1).bot_lt, fun _ hz _ ↦ hz⟩
    · rcases zero_or_succ_or_isSuccLimit β with rfl | ⟨β', rfl⟩ | hl
      · exact absurd hlt not_lt_bot
      · rw [succ_eq_add_one] at hβ hlt ⊢; have hβ' := (lt_add_one β').trans hβ
        obtain ⟨y, hy, hs⟩ := ih β' (lt_add_one β') hβ' (lt_add_one_iff.1 hlt)
        exact ⟨y, hy, fun z hz hzy ↦ hs z (S.segVal_succ_subset hβ' hz) hzy⟩
      · have hi := S.limit_seq β hβ hl
        obtain ⟨x₀, hx₀⟩ := Ordinal.lt_iSup_iff.1 (hi.2.2.2.2.symm ▸ ((lt_add_one α).trans hlt))
        obtain ⟨y₁, hy₁, hy₁s⟩ := ih _ (S.seq_lt hβ hl x₀.2) ((S.seq_lt hβ hl x₀.2).trans hβ)
          (add_one_le_of_lt hx₀)
        rcases hi.2.1.eq_or_lt with ht | ht
        · set x₁ : Ordinal.{0} := max x₀.1 1
          have hx₁ : x₁ < ω₁ := max_lt (ht ▸ x₀.2) (one_lt_omega_of_ord 1)
          refine ⟨max y₁ (S.phi β x₁), max_lt hy₁ ((S.phi_isNormal β hβ).lt (le_max_right _ _)
            hx₁), fun z hz hzy ↦ ?_⟩
          obtain ⟨x, hx1, hxω, rfl⟩ := mem_segVal_iff.1 hz
          have hx₁_x := ((S.phi_isNormal β hβ).lt_iff (le_max_right _ _) hx₁ hx1 hxω).1
            ((le_max_right _ _).trans_lt hzy)
          have hsub := (S.arrowRel_seq_pair hβ hl ((le_max_left _ _).trans_lt hx₁_x)
            (ht.symm ▸ hxω)).subset (hi.2.2.2.1 ((le_max_left _ _).trans_lt hx₁_x)
              (ht.symm ▸ hxω))
          refine hy₁s _ (hsub ?_) ((le_max_left _ _).trans_lt hzy)
          rw [S.phi_thirdKind β hβ hl ht x hx1 hxω]
          exact ⟨1, ⟨le_rfl, one_lt_omega_of_ord 1⟩, rfl⟩
        · exact ⟨y₁, hy₁, fun z hz hzy ↦ hy₁s z (by
            rw [S.phi_secondKind β hβ hl ht] at hz; exact mem_iInter.1 hz x₀) hzy⟩

/-- §5.2 Theorem 2' (core form using conditions 1), 2), and 4)): `Λ` cannot be of the second
kind, hence `Λ` is of the third kind with `ω₁ ≤ Λ < ω_ 2`. -/
theorem sec5_theorem2'_of_cond4 {Λ : Ordinal.{0}} (S : BachmannCoreSystem Λ)
    (hcond4 : ∀ (lam : Ordinal.{0}) (η' : Ordinal.{0} → Ordinal.{0}), IsSuccLimit lam →
      (∀ ν < lam, η' ν < Λ) → (∀ ⦃a b⦄, a < b → b < lam → η' a < η' b) →
      (⨆ ν : Iio lam, η' ν.1) = Λ → (⋂ ν : Iio lam, segVal ω₁ (S.phi (η' ν.1))) = ∅) :
    ¬ IsSecondKind Λ ∧ IsThirdKind Λ ∧ ω₁ ≤ Λ ∧ Λ < ω_ 2 := by
  have hΛ_lt : Λ < ω_ 2 := sec5_theorem2 S
  have hnot2 : ¬ IsSecondKind Λ := by
    intro h2; obtain ⟨η', hη'_sm, hη'_sup⟩ := (isSecondKind_iff_exists_seq_nat Λ).1 h2
    have hη'_lt : ∀ m : ℕ, η' m < Λ := fun m ↦
      (hη'_sm (Nat.lt_succ_self m)).trans_le (hη'_sup ▸ Ordinal.le_iSup η' (m + 1))
    choose ym hym_lt hym_sub using fun m : ℕ ↦ tail_subset_succ_of_lt S (η' (m + 1))
      (hη'_lt (m + 1)) (add_one_le_of_lt (hη'_sm (Nat.lt_succ_self m)))
    set y₀ : Ordinal.{0} := ⨆ m : ℕ, ym m
    let g : ℕ → Ordinal.{0} := Nat.rec (y₀ + 1) fun m gm ↦ S.phi (η' (m + 1)) (gm + 1)
    have hg_bd : ∀ k : ℕ, y₀ < g k ∧ g k < ω₁ := fun k ↦ by
      induction k with
      | zero =>
        exact ⟨lt_add_one y₀, (isSuccLimit_omega 1).add_one_lt (nat_iSup_lt_omega1 hym_lt)⟩
      | succ k ih =>
        have hkω := (isSuccLimit_omega 1).add_one_lt ih.2
        exact ⟨ih.1.trans ((lt_add_one _).trans_le ((S.phi_isNormal _ (hη'_lt (k + 1))).le_apply
          le_add_self hkω)), (S.phi_isNormal _ (hη'_lt (k + 1))).lt le_add_self hkω⟩
    have hg_sm : StrictMono g := strictMono_nat_of_lt_succ fun k ↦ (lt_add_one _).trans_le
      ((S.phi_isNormal _ (hη'_lt (k + 1))).le_apply le_add_self
        ((isSuccLimit_omega 1).add_one_lt (hg_bd k).2))
    have hg_mem : ∀ k m : ℕ, m ≤ k → 1 ≤ k → g k ∈ segVal ω₁ (S.phi (η' m)) := fun k ↦ by
      induction k with
      | zero => intro _ _ h0; exact absurd h0 (by simp)
      | succ k _ =>
        intro m _ _
        have hdown : ∀ d m, m + d = k + 1 → g (k + 1) ∈ segVal ω₁ (S.phi (η' m)) := fun d ↦ by
          induction d with
          | zero =>
            intro m hd; rw [add_zero] at hd; rw [hd]
            exact ⟨g k + 1, ⟨le_add_self, (isSuccLimit_omega 1).add_one_lt (hg_bd k).2⟩, rfl⟩
          | succ d ihd => intro m hd; exact S.segVal_succ_subset (hη'_lt m) (hym_sub m _
              (ihd (m + 1) (by omega)) ((Ordinal.le_iSup ym m).trans_lt (hg_bd (k + 1)).1))
        exact hdown (k + 1 - m) m (by omega)
    set z : Ordinal.{0} := ⨆ k : ℕ, g k
    have hz_lt : z < ω₁ := nat_iSup_lt_omega1 fun k ↦ (hg_bd k).2
    have hord := ordSeqOfNat_spec hη'_lt hη'_sm
    have hempty := hcond4 ω (ordSeqOfNat η') isSuccLimit_omega0 hord.1 hord.2.1
      (hord.2.2.trans hη'_sup.symm)
    have hz_inter : z ∈ ⋂ ν : Iio (ω : Ordinal.{0}), segVal ω₁ (S.phi (ordSeqOfNat η' ν.1)) := by
      classical
      refine mem_iInter.2 fun ν ↦ ?_; rw [ordSeqOfNat, dite_eq_left (mem_Iio.1 ν.2)]
      set m := (lt_omega0.1 (mem_Iio.1 ν.2)).choose
      let pre : ℕ → Ordinal.{0} :=
        fun j ↦ (mem_segVal_iff.1 (hg_mem (m + 1 + j) m (by omega) (by omega))).choose
      have hp : ∀ j : ℕ, 1 ≤ pre j ∧ pre j < ω₁ ∧ S.phi (η' m) (pre j) = g (m + 1 + j) :=
        fun j ↦ (mem_segVal_iff.1 (hg_mem (m + 1 + j) m (by omega) (by omega))).choose_spec
      have hps : StrictMono pre := fun a b hab ↦ ((S.phi_isNormal _ (hη'_lt m)).lt_iff
        (hp a).1 (hp a).2.1 (hp b).1 (hp b).2.1).1
        (by rw [(hp a).2.2, (hp b).2.2]; exact hg_sm (by omega))
      have hpsup : (⨆ j : ℕ, pre j) < ω₁ := (Ordinal.iSup_le fun j ↦ ((S.phi_isNormal _
        (hη'_lt m)).le_apply (hp j).1 (hp j).2.1).trans
          ((hp j).2.2.symm ▸ Ordinal.le_iSup g (m + 1 + j))).trans_lt hz_lt
      have hseq : (⨆ j : ℕ, S.phi (η' m) (pre j)) = z := le_antisymm
        (Ordinal.iSup_le fun j ↦ (hp j).2.2 ▸ Ordinal.le_iSup g (m + 1 + j))
        (Ordinal.iSup_le fun k ↦ (hg_sm.monotone (by omega : k ≤ m + 1 + k)).trans
          ((hp k).2.2 ▸ Ordinal.le_iSup (fun j ↦ S.phi (η' m) (pre j)) k))
      exact ⟨⨆ j : ℕ, pre j, ⟨(hp 0).1.trans (Ordinal.le_iSup pre 0), hpsup⟩,
        ((S.phi_isNormal _ (hη'_lt m)).apply_iSup_of_isSuccLimit
          hps (fun j ↦ (hp j).1) hpsup).1.trans hseq⟩
    rw [hempty] at hz_inter; exact hz_inter
  have h3 : IsThirdKind Λ :=
    (sec1_thirdClass_limit_classification S.Λ_lim hΛ_lt).1.resolve_left hnot2
  obtain ⟨f, hf_sm, hf_sup⟩ := (isThirdKind_iff_exists_seq_omega1 Λ).1 h3
  exact ⟨hnot2, h3, (sec1_limit_length_bounds (isSuccLimit_omega 1) hf_sm hf_sup).2, hΛ_lt⟩

/-- §5.2 Theorem 2' (`main.tex:1636`): in any full Bachmann system, `Λ` is of the third kind and
satisfies `ω₁ ≤ Λ < ω_ 2`. -/
theorem sec5_theorem2' {Λ : Ordinal.{0}} (S : BachmannSystem Λ) :
    ¬ IsSecondKind Λ ∧ IsThirdKind Λ ∧ ω₁ ≤ Λ ∧ Λ < ω_ 2 :=
  sec5_theorem2'_of_cond4 S.toBachmannCoreSystem S.cond4

/-! ### §5.2 Theorem 3: Maximal-index lemma and distinguished sequences -/

/-- Maximal-index lemma (§5.2 Theorem 3c, `main.tex:1700`): every `y ∈ segVal ω₁ (S.phi 0)`
admits a greatest index `η < Λ` such that `y ∈ segVal ω₁ (S.phi η)`. -/
lemma BachmannSystem.exists_last_phi {Λ : Ordinal.{0}} (S : BachmannSystem Λ) {y : Ordinal.{0}}
    (hy : y ∈ segVal ω₁ (S.phi 0)) :
    ∃ η < Λ, y ∈ segVal ω₁ (S.phi η) ∧ ∀ η', η < η' → η' < Λ → y ∉ segVal ω₁ (S.phi η') := by
  classical
  set T : Set Ordinal.{0} := {η | η < Λ ∧ y ∈ segVal ω₁ (S.phi η)}
  have h0T : (0 : Ordinal.{0}) ∈ T := ⟨S.Λ_lim.bot_lt, hy⟩
  by_contra! hno; set η_sup : Ordinal.{0} := sSup T
  have hsup_le : η_sup ≤ Λ := csSup_le ⟨0, h0T⟩ fun _ h ↦ h.1.le
  have hlt_sup : ∀ η ∈ T, η < η_sup := fun η hη ↦
    let ⟨_, h1, h2, h3⟩ := hno η hη.1 hη.2; h1.trans_le (le_csSup ⟨Λ, fun _ h ↦ h.1.le⟩ ⟨h2, h3⟩)
  have hcof : ∀ a < η_sup, ∃ η ∈ T, a < η := fun a ha ↦ by
    by_contra! hle; exact ha.not_ge (csSup_le ⟨0, h0T⟩ hle)
  have hlim_sup : IsSuccLimit η_sup := ⟨not_isMin_iff.2 ⟨0, hlt_sup 0 h0T⟩, fun a ha ↦
    let ⟨η, hηT, haη⟩ := hcof a ha.lt; ha.2 haη (hlt_sup η hηT)⟩
  have hlam := isSuccLimit_ord (aleph0_le_cof_iff.2 (one_lt_cof_iff.2 hlim_sup))
  obtain ⟨g, hg⟩ := exists_isFundamentalSeq (rfl : η_sup.cof.ord = η_sup.cof.ord)
  let step : ∀ ν, (∀ μ < ν, Ordinal.{0}) → Ordinal.{0} := fun ν rec ↦
    if hν : ν ∈ Iio η_sup.cof.ord then
      let b := max (g ⟨ν, hν⟩).1 (⨆ μ : Iio ν, rec μ.1 μ.2 + 1)
      if hb : b < η_sup then (hcof b hb).choose else 0
    else 0
  let hfun : Ordinal.{0} → Ordinal.{0} := WellFoundedLT.fix step
  have hfs : ∀ (ν : Ordinal.{0}) (hν : ν ∈ Iio η_sup.cof.ord),
      hfun ν ∈ T ∧ (g ⟨ν, hν⟩).1 < hfun ν ∧ ∀ μ < ν, hfun μ < hfun ν := fun ν hν ↦ by
    induction ν using WellFoundedLT.induction with
    | ind ν ih =>
      have hb_lt : max (g ⟨ν, hν⟩).1 (⨆ μ : Iio ν, hfun μ.1 + 1) < η_sup := max_lt (g ⟨ν, hν⟩).2
        (Ordinal.lift_iSup_lt_of_lt_cof (by
          rw [Cardinal.lift_id'.{0, 1}, ← Ordinal.lift_cof, cardinalMk_Iio, Cardinal.lift_lt]
          exact lt_ord.1 hν) fun μ ↦ hlim_sup.add_one_lt
            (hlt_sup _ (ih μ.1 μ.2 (mem_Iio.2 ((mem_Iio.1 μ.2).trans hν))).1))
      have heq : hfun ν = (hcof _ hb_lt).choose := by
        change WellFoundedLT.fix step ν = _; rw [WellFoundedLT.fix_eq]; dsimp only [step]
        rw [dite_eq_left hν, dite_eq_left hb_lt]
      have hch := (hcof _ hb_lt).choose_spec; rw [← heq] at hch
      refine ⟨hch.1, (le_max_left _ _).trans_lt hch.2, fun μ hμ ↦ lt_trans ((lt_add_one
        (hfun μ)).trans_le ((Ordinal.le_iSup (fun m : Iio ν ↦ hfun m.1 + 1) ⟨μ, hμ⟩).trans
          (le_max_right _ _))) hch.2⟩
  have hsup : (⨆ ν : Iio η_sup.cof.ord, hfun ν.1) = η_sup := by
    refine le_antisymm (Ordinal.iSup_le fun ν ↦ (hlt_sup _ (hfs ν.1 ν.2).1).le) ?_
    conv_lhs => rw [← hg.iSup_eq (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hlam))]
    exact Ordinal.iSup_le fun ν ↦
      (hfs ν.1 ν.2).2.1.le.trans (Ordinal.le_iSup (fun x : Iio η_sup.cof.ord ↦ hfun x.1) ν)
  rcases hsup_le.eq_or_lt with heq | hlt
  · have hi := mem_iInter.2 fun ν : Iio η_sup.cof.ord ↦ (hfs ν.1 ν.2).1.2
    rw [S.cond4 η_sup.cof.ord hfun hlam (fun ν hν ↦ (hfs ν hν).1.1)
      (fun a b hab hb ↦ (hfs b hb).2.2 a hab) (hsup.trans heq)] at hi; exact hi
  · rcases (S.limit_seq η_sup hlt hlim_sup).2.1.eq_or_lt with ht | ht
    · have h3 : IsThirdKind η_sup := (isThirdKind_iff_exists_seq_omega1 η_sup).2 ⟨S.seq η_sup,
        fun a b hab hb ↦ (S.limit_seq η_sup hlt hlim_sup).2.2.2.1 hab (ht.symm ▸ hb),
        ht ▸ (S.limit_seq η_sup hlt hlim_sup).2.2.2.2.symm⟩
      have hlam_eq : η_sup.cof.ord = ω₁ := by rw [h3.2, ord_aleph]
      have hsup1 : (⨆ ν : Iio ω₁, hfun ν.1) = η_sup := by rwa [← hlam_eq]
      have hi := mem_iInter.2 fun ν : Iio ω₁ ↦ (hfs ν.1 (hlam_eq.symm ▸ ν.2)).1.2
      rw [sec5_theorem1_restricted S.toBachmannCoreSystem
        (fun a b hab hb ↦ (hfs b (hlam_eq.symm ▸ hb)).2.2 a hab) (hsup1.symm ▸ hlt)] at hi
      exact hi
    · have hm : y ∈ segVal ω₁ (S.phi η_sup) := by
        rw [S.phi_secondKind η_sup hlt hlim_sup ht, mem_iInter]; intro x
        have hx : S.seq η_sup x.1 < ⨆ ν : Iio η_sup.cof.ord, hfun ν.1 := by
          rw [hsup]; exact S.seq_lt hlt hlim_sup x.2
        obtain ⟨ν, hν⟩ := Ordinal.lt_iSup_iff.1 hx
        exact S.segVal_subset_of_seq_lt_lt hlt hlim_sup x.2 hν
          (hlt_sup _ (hfs ν.1 ν.2).1) (hfs ν.1 ν.2).1.2
      exact (hlt_sup η_sup ⟨hlt, hm⟩).false

private lemma mem_succ_of_fp {Λ : Ordinal.{0}} (S : BachmannSystem Λ) {η y : Ordinal.{0}}
    (hη : η < Λ) (hy1 : 1 ≤ y) (hyω : y < ω₁) (hfp : S.phi η y = y) :
    y ∈ segVal ω₁ (S.phi (η + 1)) := by
  have hiff : y ∈ segVal ω₁ (segDeriv ω₁ (S.phi η)) ↔ 1 ≤ y ∧ y < ω₁ ∧ S.phi η y = y := by
    have h := (S.isNormalOn_phi hη).mem_segVal_segDeriv_iff (y := y)
      isRegular_aleph1 aleph1_ne_aleph0
    rwa [ord_aleph] at h
  obtain ⟨z, hz1, hzω, hz_eq⟩ := mem_segVal_iff.1 (hiff.2 ⟨hy1, hyω, hfp⟩)
  rw [← S.phi_succ η (S.Λ_lim.add_one_lt hη) z hz1 hzω] at hz_eq; exact ⟨z, ⟨hz1, hzω⟩, hz_eq⟩

private noncomputable def regressChain {Λ : Ordinal.{0}} (S : BachmannSystem Λ) :
    Ordinal.{0} → Ordinal.{0} → Ordinal.{0} × Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun η rec x ↦
    if h3 : η < Λ ∧ IsSuccLimit η ∧ S.tau η = ω₁ ∧ 1 ≤ x ∧ x < ω₁ then
      rec (S.seq η x) (S.seq_lt h3.1 h3.2.1 (h3.2.2.1.symm ▸ h3.2.2.2.2)) 1
    else (η, x)

private lemma regressChain_spec {Λ : Ordinal.{0}} (S : BachmannSystem Λ) {y : Ordinal.{0}}
    (hy_lim : IsSuccLimit y) : ∀ η < Λ, ∀ x, 1 ≤ x → x < ω₁ → S.phi η x = y →
      (∀ η', η < η' → η' < Λ → ¬ IsSuccLimit η' → y ∉ segVal ω₁ (S.phi η')) →
      let p := regressChain S η x
      p.1 < Λ ∧ 1 ≤ p.2 ∧ p.2 < ω₁ ∧ (p.2 = x ∨ p.2 = 1) ∧ S.phi p.1 p.2 = y ∧
        ¬ (IsSuccLimit p.1 ∧ S.tau p.1 = ω₁) ∧ (IsSuccLimit p.1 → S.tau p.1 < y) := by
  classical
  intro η; induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη x hx1 hxω hxy hmax; by_cases h3 : IsSuccLimit η ∧ S.tau η = ω₁
    · have hc : η < Λ ∧ IsSuccLimit η ∧ S.tau η = ω₁ ∧ 1 ≤ x ∧ x < ω₁ :=
        ⟨hη, h3.1, h3.2, hx1, hxω⟩
      have hseq_η := S.seq_lt hη h3.1 (h3.2.symm ▸ hxω)
      have hy_1 : S.phi (S.seq η x) 1 = y := by
        rw [← S.phi_thirdKind η hη h3.1 h3.2 x hx1 hxω, hxy]
      have hmax1 : ∀ η', S.seq η x < η' → η' < Λ → ¬ IsSuccLimit η' →
          y ∉ segVal ω₁ (S.phi η') := fun η' h1 hΛ hnlim hmem ↦ by
        rcases lt_trichotomy η' η with hlt_η | rfl | hgt_η
        · obtain ⟨z, hz⟩ := Ordinal.lt_iSup_iff.1
            ((h3.2 ▸ (S.limit_seq η hη h3.1).2.2.2.2).symm ▸ hlt_η)
          have hxz : x < z.1 := by
            by_contra! hzx; rcases hzx.eq_or_lt with rfl | hlt_zx
            · exact (h1.trans hz).false
            · exact (h1.trans hz).not_gt
                ((S.limit_seq η hη h3.1).2.2.2.1 hlt_zx (h3.2.symm ▸ hxω))
          have hfp := S.phi_succ_fp (hseq_η.trans hη)
            (S.segVal_subset_seq_add_one hη h3.1 hxz (h3.2.symm ▸ z.2) h1 hz.le hmem)
          have h1_lt : 1 < y := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hy_lim)
          exact h1_lt.ne (((S.phi_isNormal _ (hseq_η.trans hη)).eq_iff le_rfl
            (one_lt_omega_of_ord 1) h1_lt.le (hy_1 ▸ (S.phi_isNormal _ (hseq_η.trans hη)).lt
              le_rfl (one_lt_omega_of_ord 1))).1 (hy_1.trans hfp.symm))
        · exact hnlim h3.1
        · exact hmax η' hgt_η hΛ hnlim hmem
      have hr := ih _ hseq_η (hseq_η.trans hη) 1 le_rfl (one_lt_omega_of_ord 1) hy_1 hmax1
      rw [regressChain, WellFoundedLT.fix_eq, dite_eq_left hc]
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1.elim Or.inr Or.inr, hr.2.2.2.2⟩
    · have hc : ¬ (η < Λ ∧ IsSuccLimit η ∧ S.tau η = ω₁ ∧ 1 ≤ x ∧ x < ω₁) :=
        fun h ↦ h3 ⟨h.2.1, h.2.2.1⟩
      rw [regressChain, WellFoundedLT.fix_eq, dite_eq_right hc]
      refine ⟨hη, hx1, hxω, Or.inl rfl, hxy, h3, fun hl ↦ ?_⟩
      have htl := (S.limit_seq η hη hl).2.1.lt_of_ne fun heq ↦ h3 ⟨hl, heq⟩
      refine (hxy ▸ (S.tau_le_phi_one hη hl htl).trans
        ((S.phi_isNormal η hη).monotoneOn le_rfl hx1 hxω)).lt_of_ne fun h_eq ↦ ?_
      have hphi1 : S.phi η 1 = S.tau η := le_antisymm
        (h_eq ▸ hxy ▸ (S.phi_isNormal η hη).monotoneOn le_rfl hx1 hxω)
        (S.tau_le_phi_one hη hl htl)
      obtain ⟨ηt, hηt_Λ, hηt_lim, hηt_tau, hη_lt, _, hηt_seq⟩ := S.cond3 η hη hl htl hphi1
      have htau1 : 1 ≤ S.tau η :=
        (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit (S.limit_seq η hη hl).2.2.1)).le
      have hfp : S.phi ηt (S.tau η) = S.tau η := by
        rw [S.phi_thirdKind ηt hηt_Λ hηt_lim hηt_tau (S.tau η) htau1 htl, hηt_seq, hphi1]
      exact hmax (ηt + 1) (hη_lt.trans (lt_add_one ηt)) (S.Λ_lim.add_one_lt hηt_Λ)
        (succ_eq_add_one ηt ▸ not_isSuccLimit_succ ηt)
        (h_eq ▸ mem_succ_of_fp S hηt_Λ htau1 htl hfp)

private lemma last_phi_arg_lt {Λ : Ordinal.{0}} (S : BachmannSystem Λ) {y η x : Ordinal.{0}}
    (hη : η < Λ) (hx1 : 1 ≤ x) (hxω : x < ω₁) (hxy : S.phi η x = y)
    (hmax : ∀ η', η < η' → η' < Λ → y ∉ segVal ω₁ (S.phi η')) : x < y :=
  ((S.phi_isNormal η hη).le_apply hx1 hxω |>.trans_eq hxy).lt_of_ne fun heq ↦
    hmax (η + 1) (lt_add_one η) (S.Λ_lim.add_one_lt hη)
      (mem_succ_of_fp S hη (heq ▸ hx1) (heq ▸ hxω) (heq ▸ hxy))

private noncomputable def distSeqLeaf {Λ : Ordinal.{0}} (S : BachmannSystem Λ)
    (p1 p2 : Ordinal.{0}) (seqTau : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0} := by
  classical exact
    if p1 = 0 then
      if hx : ∃ x'', p2 = x'' + 1 then fun n ↦ S.phi 0 hx.choose * (1 + (n : Ordinal.{0}))
      else fun n ↦ (1 + n : Ordinal.{0})
    else if hs : ∃ ζ', p1 = ζ' + 1 then
      if p2 = 1 then fun n ↦ (S.phi hs.choose)^[n] 1
      else if hx : ∃ x'', p2 = x'' + 1 then
        fun n ↦ (S.phi hs.choose)^[n] (S.phi p1 hx.choose + 1)
      else fun n ↦ (1 + n : Ordinal.{0})
    else if p2 = 1 then fun n ↦ S.phi (S.seq p1 (seqTau n)) 1
    else if hx : ∃ x'', p2 = x'' + 1 then
      fun n ↦ S.phi (S.seq p1 (seqTau n)) (S.phi p1 hx.choose + 1)
    else fun n ↦ (1 + n : Ordinal.{0})

/-- Distinguished `ω`-sequence construction (§5.2 Theorem 3, `main.tex:1680`) for countable limit
ordinals `< ω₁` inside a full Bachmann system `S : BachmannSystem Λ`. -/
noncomputable def BachmannSystem.distSeq {Λ : Ordinal.{0}} (S : BachmannSystem Λ) :
    Ordinal.{0} → ℕ → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun y rec ↦
    if y = ω then fun n ↦ (1 + n : Ordinal.{0})
    else if h_rng : ω < y ∧ y < ω₁ ∧ IsSuccLimit y then
      if hy0 : y ∈ segVal ω₁ (S.phi 0) then
        let hlast := S.exists_last_phi hy0
        let hxy := mem_segVal_iff.1 hlast.choose_spec.2.1; let hx := hxy.choose_spec
        if IsSuccLimit hxy.choose then
          fun n ↦ S.phi hlast.choose (rec hxy.choose (last_phi_arg_lt S hlast.choose_spec.1 hx.1
            hx.2.1 hx.2.2 hlast.choose_spec.2.2) n)
        else
          let p := regressChain S hlast.choose hxy.choose
          distSeqLeaf S p.1 p.2 fun n ↦ if ht : S.tau p.1 < y then rec (S.tau p.1) ht n else 0
      else
        let x₀ := Ordinal.log ω y
        if y % ω ^ x₀ ≠ 0 then
          fun n ↦ ω ^ x₀ * (y / ω ^ x₀) +
            rec (y % ω ^ x₀) (Ordinal.mod_opow_log_lt_self ω (omega0_pos.trans h_rng.1).ne') n
        else if hop : ω ^ x₀ < y then
          if hx₁s : ∃ x₁', y / ω ^ x₀ = x₁' + 1 then
            fun n ↦ ω ^ x₀ * hx₁s.choose + rec (ω ^ x₀) hop n
          else fun n ↦ (1 + n : Ordinal.{0})
        else fun n ↦ (1 + n : Ordinal.{0})
    else fun n ↦ (1 + n : Ordinal.{0})

private lemma iSup_add_left {a : Ordinal.{0}} {f : ℕ → Ordinal.{0}} :
    (⨆ n : ℕ, (a + f n)) = a + ⨆ n : ℕ, f n := by
  refine le_antisymm (Ordinal.iSup_le fun n ↦ (isNormal_add_right a).monotone
    (Ordinal.le_iSup f n)) (le_of_forall_lt fun z hz ↦ ?_)
  rcases lt_or_ge z a with hza | haz
  · exact hza.trans_le (le_self_add.trans (Ordinal.le_iSup (fun n ↦ a + f n) 0))
  · rw [← Ordinal.add_sub_cancel_of_le haz, add_lt_add_iff_left] at hz
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hz; rw [← Ordinal.add_sub_cancel_of_le haz]
    exact ((add_lt_add_iff_left a).2 hn).trans_le (Ordinal.le_iSup (fun m ↦ a + f m) n)

private lemma iSup_mul_one_add {a : Ordinal.{0}} (ha : 0 < a) :
    (⨆ n : ℕ, a * (1 + (n : Ordinal.{0}))) = a * ω := by
  refine le_antisymm (Ordinal.iSup_le fun n ↦ ((isNormal_mul_right ha).strictMono
    (isPrincipal_add_omega0 one_lt_omega0 (natCast_lt_omega0 n))).le) ?_
  rw [(isNormal_mul_right ha).apply_of_isSuccLimit isSuccLimit_omega0]
  refine Ordinal.iSup_le fun y ↦ ?_; obtain ⟨n, hn⟩ := lt_omega0.1 y.2; rw [hn]
  exact ((isNormal_mul_right ha).monotone (le_add_self : (n : Ordinal.{0}) ≤ 1 + n)).trans
    (Ordinal.le_iSup (fun m : ℕ ↦ a * (1 + (m : Ordinal.{0}))) n)

private lemma distSeq_secondKind_iter {Λ : Ordinal.{0}} (S : BachmannSystem Λ) {p1 : Ordinal.{0}}
    (hp1_lt : p1 < Λ) (hp1_lim : IsSuccLimit p1) (htau_lt : S.tau p1 < ω₁)
    {s : ℕ → Ordinal.{0}} (hs_asc : IsAscendingSeq (S.tau p1) s) :
    (S.phi p1 1 = ⨆ n : ℕ, S.phi (S.seq p1 (s n)) 1 ∧
      StrictMono fun n : ℕ ↦ S.phi (S.seq p1 (s n)) 1) ∧
    (∀ a, 1 ≤ a → a + 1 < ω₁ → S.phi p1 (a + 1) =
      ⨆ n : ℕ, S.phi (S.seq p1 (s n)) (S.phi p1 a + 1) ∧
      StrictMono fun n : ℕ ↦ S.phi (S.seq p1 (s n)) (S.phi p1 a + 1)) := by
  have hσ := ordSeqOfNat_spec (fun n ↦ hs_asc.lt n) hs_asc.1
  have hcI : ∀ μ, 1 ≤ μ → μ < S.tau p1 → segVal ω₁ (S.phi (S.seq p1 μ)) ⊆
      ⋂ ν < μ, segVal ω₁ (segDeriv ω₁ (S.phi (S.seq p1 ν))) := fun μ _ hμ z hz ↦ by
    rw [mem_iInter]; intro ν; rw [mem_iInter]; intro hνμ
    have hν_lt := (S.seq_lt hp1_lt hp1_lim (hνμ.trans hμ)).trans hp1_lt
    obtain ⟨w, hw1, hwω, hwe⟩ := mem_segVal_iff.1 (S.segVal_subset_seq_add_one hp1_lt hp1_lim hνμ
      hμ ((S.limit_seq p1 hp1_lt hp1_lim).2.2.2.1 hνμ hμ) le_rfl hz)
    rw [S.phi_succ _ (S.Λ_lim.add_one_lt hν_lt) w hw1 hwω] at hwe; exact ⟨w, ⟨hw1, hwω⟩, hwe⟩
  have ht3 := sec2_theorem3 zero_lt_one isRegular_aleph1 (S.limit_seq p1 hp1_lt hp1_lim).2.2.1
    htau_lt isSuccLimit_omega0 hσ.2.1 hσ.1 (hσ.2.2.trans hs_asc.2)
    (fun μ hμ ↦ S.phi_isNormal _ ((S.seq_lt hp1_lt hp1_lim hμ).trans hp1_lt))
    (fun μ hμ ↦ S.phi_values_limit _ ((S.seq_lt hp1_lt hp1_lim hμ).trans hp1_lt)) hcI
  set ψ := segInter ω₁ fun μ : Iio (S.tau p1) ↦ S.phi (S.seq p1 μ.1)
  have hψ_ext : ∀ t, 1 ≤ t → t < ω₁ → ψ t = S.phi p1 t := fun t ht1 htω ↦ by
    have hψn : IsNormalOn (ℵ_ (1 : Ordinal.{0})).ord ψ := by
      rw [ord_aleph]; exact ht3.1
    have heqv : segVal (ℵ_ (1 : Ordinal.{0})).ord ψ = segVal (ℵ_ (1 : Ordinal.{0})).ord
        (S.phi p1) := by rw [ord_aleph, ht3.2.1, S.phi_secondKind p1 hp1_lt hp1_lim htau_lt]
    rw [← ord_aleph] at htω; exact hψn.ext_of_segVal_eq (S.isNormalOn_phi hp1_lt) heqv ht1 htω
  have hsm_nat : ∀ {F : Ordinal.{0} → Ordinal.{0}},
      StrictMono (fun ν : Iio ω ↦ F (ordSeqOfNat s ν.1)) →
      StrictMono (fun n : ℕ ↦ F (s n)) := fun h a b hab ↦ by
    simpa only [ordSeqOfNat_apply_nat] using
      h (show (⟨a, natCast_lt_omega0 a⟩ : Iio ω) < ⟨b, natCast_lt_omega0 b⟩ from
        Subtype.mk_lt_mk.2 (Nat.cast_lt.2 hab))
  refine ⟨⟨?_, hsm_nat (F := fun ξ ↦ S.phi (S.seq p1 ξ) 1) ht3.2.2.2.1⟩, fun a ha1 haω ↦ ?_⟩
  · rw [← hψ_ext 1 le_rfl (one_lt_omega_of_ord 1), ht3.2.2.1,
      ordSeqOfNat_compose_iSup s (fun ξ ↦ S.phi (S.seq p1 ξ) 1)]
  · have hs := ht3.2.2.2.2 a ha1 haω
    rw [hψ_ext a ha1 ((lt_add_one a).trans haω),
      hψ_ext (a + 1) (ha1.trans le_self_add) haω] at hs
    refine ⟨?_, hsm_nat (F := fun ξ ↦ S.phi (S.seq p1 ξ) (S.phi p1 a + 1)) hs.2⟩
    rw [hs.1, ordSeqOfNat_compose_iSup s (fun ξ ↦ S.phi (S.seq p1 ξ) (S.phi p1 a + 1))]

private lemma distSeqLeaf_spec {Λ : Ordinal.{0}} (S : BachmannSystem Λ) {y p1 p2 : Ordinal.{0}}
    (hyω : y < ω₁) (hne : y ≠ ω) (hp1_lt : p1 < Λ) (hp2_1 : 1 ≤ p2) (hp2_ω : p2 < ω₁)
    (hp2_nlim : ¬ IsSuccLimit p2) (hphi : S.phi p1 p2 = y)
    (htau_lt : IsSuccLimit p1 → S.tau p1 < y)
    {seqTau : ℕ → Ordinal.{0}} (hseqTau : IsSuccLimit p1 → IsAscendingSeq (S.tau p1) seqTau) :
    0 < distSeqLeaf S p1 p2 seqTau 0 ∧ IsAscendingSeq y (distSeqLeaf S p1 p2 seqTau) := by
  classical
  have hx_succ : ∃ x'', p2 = x'' + 1 := by
    rcases zero_or_succ_or_isSuccLimit p2 with h0 | ⟨x'', h''⟩ | hlim_p2
    · exact absurd (h0 ▸ hp2_1) (by simp)
    · exact ⟨x'', h''.symm.trans (succ_eq_add_one x'')⟩
    · exact absurd hlim_p2 hp2_nlim
  have pred_ge : ∀ h1 : p2 ≠ 1, 1 ≤ hx_succ.choose := fun h1 ↦ by
    by_contra! hlt; exact h1 (by rw [hx_succ.choose_spec, lt_one_iff.1 hlt, zero_add])
  by_cases hp0 : p1 = 0
  · rw [distSeqLeaf, ite_eq_left hp0, dite_eq_left hx_succ]
    have hp2_ne1 : p2 ≠ 1 := fun h1 ↦
      hne (by rw [← hphi, hp0, h1, S.phi_zero 1 le_rfl (one_lt_omega_of_ord 1), opow_one])
    have hch_ge := pred_ge hp2_ne1
    have hch_lt := (lt_add_one hx_succ.choose).trans (hx_succ.choose_spec ▸ hp2_ω)
    have hpos := zero_lt_one.trans_le ((S.phi_isNormal 0 S.Λ_lim.bot_lt).one_le hch_ge hch_lt)
    refine ⟨mul_pos hpos (zero_lt_one.trans_le le_self_add), fun a b hab ↦
      (isNormal_mul_right hpos).strictMono ((add_lt_add_iff_left 1).2 (Nat.cast_lt.2 hab)), ?_⟩
    rw [iSup_mul_one_add hpos]; conv_rhs => rw [← hphi, hp0, hx_succ.choose_spec]
    rw [S.phi_zero hx_succ.choose hch_ge hch_lt, S.phi_zero (hx_succ.choose + 1)
      (hch_ge.trans le_self_add) (hx_succ.choose_spec ▸ hp2_ω), opow_add, opow_one]
  · by_cases hp_succ : ∃ ζ', p1 = ζ' + 1
    · set ζ' := hp_succ.choose
      have hζ'_lt := (lt_add_one ζ').trans (hp_succ.choose_spec ▸ hp1_lt)
      have ht2 := sec2_theorem2 zero_lt_one isRegular_aleph1
        (S.phi_isNormal ζ' hζ'_lt) (S.phi_values_limit ζ' hζ'_lt)
      by_cases hp2_eq1 : p2 = 1
      · rw [distSeqLeaf, ite_eq_right hp0, dite_eq_left hp_succ, ite_eq_left hp2_eq1]
        refine ⟨by simp, ht2.2.1, ?_⟩; conv_rhs => rw [← hphi, hp2_eq1, hp_succ.choose_spec]
        rw [S.phi_succ ζ' (hp_succ.choose_spec ▸ hp1_lt) 1 le_rfl (one_lt_omega_of_ord 1), ht2.1]
      · rw [distSeqLeaf, ite_eq_right hp0, dite_eq_left hp_succ, ite_eq_right hp2_eq1,
          dite_eq_left hx_succ]
        have hch_ge := pred_ge hp2_eq1
        have hch_lt1 : hx_succ.choose + 1 < ω₁ := hx_succ.choose_spec ▸ hp2_ω
        have hspec := ht2.2.2 hx_succ.choose hch_ge hch_lt1
        have hd : segDeriv ω₁ (S.phi ζ') hx_succ.choose = S.phi p1 hx_succ.choose := by
          rw [hp_succ.choose_spec]; exact (S.phi_succ ζ' (hp_succ.choose_spec ▸ hp1_lt)
            hx_succ.choose hch_ge ((lt_add_one _).trans hch_lt1)).symm
        rw [hd] at hspec; refine ⟨by simp, hspec.2, ?_⟩
        conv_rhs => rw [← hphi, hp_succ.choose_spec, hx_succ.choose_spec, S.phi_succ ζ'
          (hp_succ.choose_spec ▸ hp1_lt) (hx_succ.choose + 1) (hch_ge.trans le_self_add) hch_lt1]
        exact hspec.1.symm
    · have hp_lim : IsSuccLimit p1 := by
        rcases zero_or_succ_or_isSuccLimit p1 with h0 | ⟨ζ', hζ'⟩ | hlim_p1
        · exact absurd h0 hp0
        · exact absurd ⟨ζ', hζ'.symm.trans (succ_eq_add_one ζ')⟩ hp_succ
        · exact hlim_p1
      have hiter := distSeq_secondKind_iter S hp1_lt hp_lim ((htau_lt hp_lim).trans hyω)
        (hseqTau hp_lim)
      have hseq0_lt := (S.seq_lt hp1_lt hp_lim ((hseqTau hp_lim).lt 0)).trans hp1_lt
      by_cases hp2_eq1 : p2 = 1
      · rw [distSeqLeaf, ite_eq_right hp0, dite_eq_right hp_succ, ite_eq_left hp2_eq1]
        refine ⟨zero_lt_one.trans_le ((S.phi_isNormal _ hseq0_lt).one_le le_rfl
          (one_lt_omega_of_ord 1)), hiter.1.2, by rw [← hiter.1.1, ← hp2_eq1, hphi]⟩
      · rw [distSeqLeaf, ite_eq_right hp0, dite_eq_right hp_succ, ite_eq_right hp2_eq1,
          dite_eq_left hx_succ]
        have hch_ge := pred_ge hp2_eq1
        have hch_lt1 : hx_succ.choose + 1 < ω₁ := hx_succ.choose_spec ▸ hp2_ω
        have hs := hiter.2 hx_succ.choose hch_ge hch_lt1
        have harg_lt := (isSuccLimit_omega 1).add_one_lt
          ((S.phi_isNormal p1 hp1_lt).lt hch_ge ((lt_add_one _).trans hch_lt1))
        refine ⟨zero_lt_one.trans_le ((S.phi_isNormal _ hseq0_lt).one_le le_add_self harg_lt),
          hs.2, ?_⟩
        have hp2_eq : p2 = hx_succ.choose + 1 := hx_succ.choose_spec
        conv_rhs => rw [← hphi, hp2_eq]
        exact hs.1.symm

private lemma distSeq_cnf_case {Λ : Ordinal.{0}} (S : BachmannSystem Λ) {y : Ordinal.{0}}
    (hωy : ω < y) (hyω : y < ω₁) (hy_lim : IsSuccLimit y) (hy0 : y ∉ segVal ω₁ (S.phi 0))
    (ih : ∀ z < y, z < ω₁ → IsSuccLimit z → 0 < S.distSeq z 0 ∧ IsAscendingSeq z (S.distSeq z)) :
    0 < S.distSeq y 0 ∧ IsAscendingSeq y (S.distSeq y) := by
  classical
  set x₀ := Ordinal.log ω y; set x₁ := y / ω ^ x₀; set x₂ := y % ω ^ x₀
  have hne := hωy.ne'; have hrng : ω < y ∧ y < ω₁ ∧ IsSuccLimit y := ⟨hωy, hyω, hy_lim⟩
  have hy0_ne := (omega0_pos.trans hωy).ne'; have hb_pos : 0 < ω ^ x₀ := opow_pos _ omega0_pos
  have hx₀_ge : 1 ≤ x₀ := one_le_iff_pos.2 (Ordinal.log_pos one_lt_omega0 hy0_ne hωy.le)
  have hx₀_lt : x₀ < y := (Ordinal.log_le_self ω y).lt_of_ne fun heq ↦ hy0 (by
    have hle := Ordinal.opow_log_le_self ω hy0_ne; rw [heq] at hle
    have h1y := (one_lt_omega0.trans hωy).le
    exact ⟨y, ⟨h1y, hyω⟩, (S.phi_zero y h1y hyω).trans
      (le_antisymm hle (Ordinal.right_le_opow y one_lt_omega0))⟩)
  have hx₁_ge : 1 ≤ x₁ := by
    rw [one_le_iff_pos, Ordinal.div_pos hb_pos.ne']; exact Ordinal.opow_log_le_self ω hy0_ne
  have hx₁_lt : x₁ < ω := by
    have hlt := Ordinal.lt_opow_succ_log_self one_lt_omega0 y
    rw [succ_eq_add_one, opow_add_one] at hlt
    conv_lhs at hlt => rw [← Ordinal.div_add_mod y (ω ^ x₀)]
    exact (isNormal_mul_right hb_pos).strictMono.lt_iff_lt.1 (le_self_add.trans_lt hlt)
  have hy_div : ω ^ x₀ * x₁ + x₂ = y := Ordinal.div_add_mod y (ω ^ x₀)
  by_cases hx₂ : x₂ ≠ 0
  · have hx₂_lt := Ordinal.mod_opow_log_lt_self ω hy0_ne
    have hx₂_lim : IsSuccLimit x₂ := by
      rcases zero_or_succ_or_isSuccLimit x₂ with h0 | ⟨w, hw⟩ | hlim
      · exact absurd h0 hx₂
      · exact absurd (by rw [← hy_div, ← hw, succ_eq_add_one, ← add_assoc, ← succ_eq_add_one] :
          y = succ (ω ^ x₀ * x₁ + w)) (fun heq ↦ not_isSuccLimit_succ _ (heq ▸ hy_lim))
      · exact hlim
    have heq : S.distSeq y = fun n ↦ ω ^ x₀ * x₁ + S.distSeq x₂ n := by
      ext n; rw [BachmannSystem.distSeq, WellFoundedLT.fix_eq, ite_eq_right hne,
        dite_eq_left hrng, dite_eq_right hy0, ite_eq_left hx₂]
    obtain ⟨hx2_0, hx2_sm, hx2_sup⟩ := ih x₂ hx₂_lt (hx₂_lt.trans hyω) hx₂_lim
    rw [heq]; refine ⟨hx2_0.trans_le le_add_self,
      fun a b hab ↦ (isNormal_add_right _).strictMono (hx2_sm hab), ?_⟩
    rw [iSup_add_left, hx2_sup, hy_div]
  · have hx₂0 : x₂ = 0 := not_ne_iff.1 hx₂
    have h1_lt_x1 : 1 < x₁ := hx₁_ge.lt_of_ne fun h1 ↦ hy0 ⟨x₀, ⟨hx₀_ge, hx₀_lt.trans hyω⟩, by
      rw [S.phi_zero x₀ hx₀_ge (hx₀_lt.trans hyω), ← hy_div, hx₂0, add_zero, h1.symm, mul_one]⟩
    obtain ⟨k, hk⟩ := lt_omega0.1 hx₁_lt
    have hk2 : 2 ≤ k := by rw [hk] at h1_lt_x1; exact_mod_cast h1_lt_x1
    have hx₁s : ∃ x₁', x₁ = x₁' + 1 := ⟨((k - 1 : ℕ) : Ordinal.{0}), by
      rw [hk, show (1 : Ordinal.{0}) = ((1 : ℕ) : Ordinal.{0}) from Nat.cast_one.symm,
        ← Nat.cast_add, Nat.sub_add_cancel (by omega)]⟩
    have hopow_lt : ω ^ x₀ < y := by
      rw [← hy_div, hx₂0, add_zero]; conv_lhs => rw [← mul_one (ω ^ x₀)]
      exact (isNormal_mul_right hb_pos).strictMono h1_lt_x1
    have heq : S.distSeq y = fun n ↦ ω ^ x₀ * hx₁s.choose + S.distSeq (ω ^ x₀) n := by
      ext n; rw [BachmannSystem.distSeq, WellFoundedLT.fix_eq, ite_eq_right hne,
        dite_eq_left hrng, dite_eq_right hy0, ite_eq_right hx₂, dite_eq_left hopow_lt,
        dite_eq_left hx₁s]
    obtain ⟨hp0, hp_sm, hp_sup⟩ := ih (ω ^ x₀) hopow_lt (hopow_lt.trans hyω)
      (isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans_le hx₀_ge).ne')
    rw [heq]; refine ⟨hp0.trans_le le_add_self,
      fun a b hab ↦ (isNormal_add_right _).strictMono (hp_sm hab), ?_⟩
    rw [iSup_add_left, hp_sup, ← mul_add_one, ← hx₁s.choose_spec,
      ← add_zero (ω ^ x₀ * x₁), ← hx₂0, hy_div]

/-- §5.2 Theorem 3 (`main.tex:1680`): in a full Bachmann system, `S.distSeq y` is a positive
strictly ascending `ω`-sequence converging to `y` for every limit ordinal `y < ω₁`. -/
theorem sec5_theorem3 {Λ : Ordinal.{0}} (S : BachmannSystem Λ) :
    ∀ y < ω₁, IsSuccLimit y → 0 < S.distSeq y 0 ∧ IsAscendingSeq y (S.distSeq y) := by
  classical
  intro y; induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro hyω hy_lim
    rcases (omega0_le_of_isSuccLimit hy_lim).eq_or_lt with rfl | hωy
    · have heq : S.distSeq ω = fun n : ℕ ↦ (1 + n : Ordinal.{0}) := by
        ext n; rw [BachmannSystem.distSeq, WellFoundedLT.fix_eq, ite_eq_left rfl]
      rw [heq]; refine ⟨by simp, fun _ _ hmn ↦ (add_lt_add_iff_left 1).2 (Nat.cast_lt.2 hmn),
        by simp⟩
    · have hne : y ≠ ω := hωy.ne'
      have hrng : ω < y ∧ y < ω₁ ∧ IsSuccLimit y := ⟨hωy, hyω, hy_lim⟩
      by_cases hy0 : y ∈ segVal ω₁ (S.phi 0)
      · have hlast := S.exists_last_phi hy0
        set η := hlast.choose; have hspec := hlast.choose_spec
        have hxy := mem_segVal_iff.1 hspec.2.1; set x := hxy.choose; have hx := hxy.choose_spec
        by_cases hx_lim : IsSuccLimit x
        · have hx_lt := last_phi_arg_lt S hspec.1 hx.1 hx.2.1 hx.2.2 hspec.2.2
          have heq : S.distSeq y = fun n ↦ S.phi η (S.distSeq x n) := by
            ext n; rw [BachmannSystem.distSeq, WellFoundedLT.fix_eq, ite_eq_right hne,
              dite_eq_left hrng, dite_eq_left hy0, ite_eq_left hx_lim]
          obtain ⟨hx0, hx_sm, hx_sup⟩ := ih x hx_lt (hx_lt.trans hyω) hx_lim
          have hx_mem : ∀ n, 1 ≤ S.distSeq x n ∧ S.distSeq x n < ω₁ := fun n ↦
            ⟨one_le_iff_pos.2 (hx0.trans_le (hx_sm.monotone (Nat.zero_le n))),
              (IsAscendingSeq.lt ⟨hx_sm, hx_sup⟩ n).trans hx.2.1⟩
          have hord := ordSeqOfNat_spec
            (fun n ↦ (IsAscendingSeq.lt ⟨hx_sm, hx_sup⟩ n).trans (hx_lt.trans hyω)) hx_sm
          have hc := sec2_theorem1 (S.phi_isNormal η hspec.1) hx.2.1 isSuccLimit_omega0
            (by rw [← Nat.cast_zero, ordSeqOfNat_apply_nat]; exact hx0)
            hord.2.1 (hord.2.2.trans hx_sup).symm
          rw [heq]; refine ⟨zero_lt_one.trans_le ((S.phi_isNormal η hspec.1).one_le
            (hx_mem 0).1 (hx_mem 0).2), fun a b hab ↦ (S.phi_isNormal η hspec.1).strictMonoOn
              (hx_mem a).1 (hx_sm hab) (hx_mem b).2, ?_⟩
          rw [← hx.2.2, hc.1, ordSeqOfNat_compose_iSup]
        · have hp := regressChain_spec S hy_lim η hspec.1 x hx.1 hx.2.1 hx.2.2
            fun η' h1 h2 _ ↦ hspec.2.2 η' h1 h2
          set p := regressChain S η x
          let seqTau : ℕ → Ordinal.{0} := fun n ↦
            if htau : S.tau p.1 < y then S.distSeq (S.tau p.1) n else 0
          have heq : S.distSeq y = distSeqLeaf S p.1 p.2 seqTau := by
            ext n; rw [BachmannSystem.distSeq, WellFoundedLT.fix_eq, ite_eq_right hne,
              dite_eq_left hrng, dite_eq_left hy0, ite_eq_right hx_lim]; rfl
          have hp2_nlim : ¬ IsSuccLimit p.2 := hp.2.2.2.1.elim (· ▸ hx_lim)
            fun h ↦ by rw [h, ← zero_add (1 : Ordinal.{0})]; exact not_isSuccLimit_succ 0
          have hseqTau : IsSuccLimit p.1 → IsAscendingSeq (S.tau p.1) seqTau := fun hlim ↦ by
            have htau_lt := hp.2.2.2.2.2.2 hlim
            have heq_t : seqTau = S.distSeq (S.tau p.1) := funext fun n ↦ dite_eq_left htau_lt
            rw [heq_t]; exact (ih _ htau_lt (htau_lt.trans hyω)
              (S.limit_seq p.1 hp.1 hlim).2.2.1).2
          rw [heq]; exact distSeqLeaf_spec S hyω hne hp.1 hp.2.1 hp.2.2.1 hp2_nlim
            hp.2.2.2.2.1 hp.2.2.2.2.2.2 hseqTau
      · exact distSeq_cnf_case S hωy hyω hy_lim hy0 ih

end Papers.arxiv_1903_04609
