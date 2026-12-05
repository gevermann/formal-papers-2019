module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Loff and Sagnik Mukhopadhyay, "Lifting
   Theorems for Equality", lipics-stacs-2019-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_50.Thickness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Projection Lemma

Formalization of Section 4 of `lipics-stacs-2019-50` ("Lifting Theorems for Equality"):
Claim 29 (random coordinate bipartition survival), Lemma 28 (the Projection Lemma, in both
existential and decision-tree continuation form), and Lemma 30 (realizing any consistent target
vector `z` inside a thick square).
-/

public section

namespace Papers.lipics_stacs_2019_50

open Finset Cslib Cslib.BitString

/-! ### Survival under coordinate bipartitions (Procedure 2 & Claim 29) -/

/-- Surviving elements of `S_{I \ E₀}` under a family of bipartitions `w : E₀ → {0,1}^n → Bool`,
retaining the side with label `b` on each coordinate in `E₀` (Procedure 2). -/
def survSet {n p : ℕ} {I E₀ : Finset (Fin p)} (hE₀ : E₀ ⊆ I)
    (S : Finset (↥I → BitString n)) (w : ↥E₀ → BitString n → Bool) (b : Bool) :
    Finset (↥(I \ E₀) → BitString n) :=
  (S.filter fun s => ∀ i : ↥E₀, w i (s ⟨i.1, hE₀ i.2⟩) = b).image
    (restrictSubset Finset.sdiff_subset)

theorem survSet_subset_projSubset {n p : ℕ} {I E₀ : Finset (Fin p)} (hE₀ : E₀ ⊆ I)
    (S : Finset (↥I → BitString n)) (w : ↥E₀ → BitString n → Bool) (b : Bool) :
    survSet hE₀ S w b ⊆ projSubset Finset.sdiff_subset S := by
  intro s' hs'
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
  exact (mem_projSubset_iff _ _ _).mpr ⟨s, (Finset.mem_filter.mp hs).1, rfl⟩

private theorem survSet_neg_true_eq_false {n p : ℕ} {I E₀ : Finset (Fin p)} (hE₀ : E₀ ⊆ I)
    (S : Finset (↥I → BitString n)) (w : ↥E₀ → BitString n → Bool) :
    survSet hE₀ S (fun i x => !w i x) true = survSet hE₀ S w false := by
  simp only [survSet, Bool.not_eq_true']

private def castAssign {n p : ℕ} {J₁ J₂ : Finset (Fin p)} (h : J₁ = J₂)
    (s : ↥J₁ → BitString n) : ↥J₂ → BitString n :=
  fun j => s ⟨j.1, h ▸ j.2⟩

private theorem card_filter_avoid_set {n : ℕ} (T : Finset (BitString n)) :
    (Finset.univ.filter fun f : BitString n → Bool => ∀ x ∈ T, f x = false).card =
      2 ^ (2 ^ n - T.card) := by
  classical
  let e : {f : BitString n → Bool // ∀ x ∈ T, f x = false} ≃ (↥(Tᶜ) → Bool) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g =>
        ⟨fun x => if h : x ∈ T then false else g ⟨x, Finset.mem_compl.mpr h⟩,
         fun x hx => by simp [hx]⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ T
        · simp [hx, hf x hx]
        · simp [hx]
      right_inv := fun g => by
        funext ⟨x, hx⟩
        have hnot : x ∉ T := Finset.mem_compl.mp hx
        simp [hnot] }
  have h1 : (Finset.univ.filter fun f : BitString n → Bool => ∀ x ∈ T, f x = false).card =
      Fintype.card {f : BitString n → Bool // ∀ x ∈ T, f x = false} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_compl, BitString.card]

private theorem card_filter_hit_set_ge {n : ℕ} (T : Finset (BitString n)) {τ : ℝ}
    (hT : τ * (2 : ℝ) ^ n ≤ (T.card : ℝ)) :
    (1 - (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n))) * (Fintype.card (BitString n → Bool) : ℝ) ≤
      ((Finset.univ.filter fun f : BitString n → Bool => ∃ x ∈ T, f x = true).card : ℝ) := by
  classical
  let hit := Finset.univ.filter fun f : BitString n → Bool => ∃ x ∈ T, f x = true
  let miss := Finset.univ.filter fun f : BitString n → Bool => ∀ x ∈ T, f x = false
  have hcomp : hit.card + miss.card = Fintype.card (BitString n → Bool) := by
    have hmiss : miss = Finset.univ.filter fun f : BitString n → Bool =>
        ¬∃ x ∈ T, f x = true := by
      ext f
      simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
        Bool.not_eq_true]
    rw [hmiss, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have htot : Fintype.card (BitString n → Bool) = 2 ^ (2 ^ n) := by
    rw [Fintype.card_fun, Fintype.card_bool, BitString.card]
  have hmiss_card : miss.card = 2 ^ (2 ^ n - T.card) := card_filter_avoid_set T
  have hTle : T.card ≤ 2 ^ n := by
    have := Finset.card_le_univ T
    rwa [BitString.card] at this
  have hpow_mul : (2 : ℝ) ^ (2 ^ n - T.card) * (2 : ℝ) ^ T.card = (2 : ℝ) ^ (2 ^ n) := by
    rw [← pow_add, Nat.sub_add_cancel hTle]
  have hmiss_eq : (miss.card : ℝ) = (2 : ℝ) ^ (-(T.card : ℝ)) * (2 : ℝ) ^ (2 ^ n) := by
    rw [hmiss_card, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ T.card := by positivity
    symm
    rw [inv_mul_eq_iff_eq_mul₀ hpos.ne']
    linarith [hpow_mul]
  have hmono : (2 : ℝ) ^ (-(T.card : ℝ)) ≤ (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hhit : (hit.card : ℝ) = (Fintype.card (BitString n → Bool) : ℝ) - (miss.card : ℝ) := by
    have : (hit.card : ℝ) + (miss.card : ℝ) = (Fintype.card (BitString n → Bool) : ℝ) := by
      exact_mod_cast hcomp
    linarith
  rw [hhit, hmiss_eq, htot, Nat.cast_pow, Nat.cast_ofNat]
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) by positivity]

private theorem bernoulli_real {δ : ℝ} (hδ1 : δ ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * δ ≤ (1 - δ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : 0 ≤ 1 - δ := by linarith
    have hmul : (1 - (k : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ k * (1 - δ) :=
      mul_le_mul_of_nonneg_right ih h1
    have hsq : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
    nlinarith

private theorem card_surv_ge {n p : ℕ} (E₀ : Finset (Fin p)) :
    ∀ {I F : Finset (Fin p)} (hFI : F ⊆ I) (hE₀F : E₀ ⊆ F)
      (S : Finset (↥I → BitString n)) {τ : ℝ}, 0 ≤ τ → IsThick S F τ →
      ∀ (s' : ↥(I \ E₀) → BitString n), s' ∈ projSubset Finset.sdiff_subset S →
      (1 - (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n))) ^ E₀.card *
          (Fintype.card (↥E₀ → BitString n → Bool) : ℝ) ≤
        ((Finset.univ.filter fun w : ↥E₀ → BitString n → Bool =>
            s' ∈ survSet (hE₀F.trans hFI) S w true).card : ℝ) := by
  classical
  induction E₀ using Finset.induction_on with
  | empty =>
    intro I F hFI hE₀F S τ _ _ s' hs'
    have hfilt : (Finset.univ.filter fun w : ↥(∅ : Finset (Fin p)) → BitString n → Bool =>
        s' ∈ survSet (hE₀F.trans hFI) S w true) = Finset.univ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨s, hsS, hseq⟩ := (mem_projSubset_iff _ _ _).mp hs'
      refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, fun i => ?_⟩, hseq⟩
      exact absurd i.2 (Finset.notMem_empty i.1)
    rw [hfilt, Finset.card_univ, Finset.card_empty, pow_zero, one_mul]
  | insert i E₁ hiE₁ ih =>
    intro I F hFI hE₀F S τ hτ hthick s' hs'
    have hiF : i ∈ F := hE₀F (Finset.mem_insert_self i E₁)
    have hiI : i ∈ I := hFI hiF
    have hE₁Fe : E₁ ⊆ F.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun hji => hiE₁ (hji ▸ hj), hE₀F (Finset.mem_insert_of_mem hj)⟩
    have hFeIe : F.erase i ⊆ I.erase i := Finset.erase_subset_erase i hFI
    obtain ⟨s₀, hs₀S, hs₀eq⟩ := (mem_projSubset_iff _ _ _).mp hs'
    let t₀ := restrictErase i s₀
    have ht₀_mem : t₀ ∈ projErase S i := (mem_projErase_iff _ _ _).mpr ⟨s₀, hs₀S, rfl⟩
    let T := extAt S i hiI t₀
    have hT_card : τ * (2 : ℝ) ^ n ≤ (T.card : ℝ) :=
      (isThick_iff S F τ).mp hthick i hiF hiI t₀ ht₀_mem
    have hEq : (I.erase i) \ E₁ = I \ insert i E₁ := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
      tauto
    let eW : (↥(insert i E₁) → BitString n → Bool) ≃
        (BitString n → Bool) × (↥E₁ → BitString n → Bool) :=
      { toFun := fun w =>
          (w ⟨i, Finset.mem_insert_self i E₁⟩, fun j => w ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        invFun := fun p j =>
          if h : j.1 = i then p.1
          else p.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
        left_inv := fun w => by
          funext ⟨k, hk⟩
          by_cases hki : k = i
          · subst hki; simp
          · simp [hki]
        right_inv := fun ⟨wi, w1⟩ => by
          apply Prod.ext
          · simp
          · funext j
            have hji : j.1 ≠ i := fun h => hiE₁ (h ▸ j.2)
            simp [hji] }
    let goodWi := Finset.univ.filter fun wi : BitString n → Bool => ∃ x ∈ T, wi x = true
    let Uof : (BitString n → Bool) → Finset (BitString n) :=
      fun wi => Finset.univ.filter fun x => wi x = true
    let S1of : (BitString n → Bool) → Finset (↥(I.erase i) → BitString n) :=
      fun wi => restrictCoordProj S i hiI (Uof wi)
    let goodW1 : (BitString n → Bool) → Finset (↥E₁ → BitString n → Bool) :=
      fun wi => Finset.univ.filter fun w1 =>
        castAssign hEq.symm s' ∈ survSet (hE₁Fe.trans hFeIe) (S1of wi) w1 true
    have hstep_iff : ∀ wi w1,
        s' ∈ survSet (hE₀F.trans hFI) S (eW.symm (wi, w1)) true ↔
          castAssign hEq.symm s' ∈ survSet (hE₁Fe.trans hFeIe) (S1of wi) w1 true := by
      intro wi w1
      constructor
      · intro hmem
        obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp hmem
        have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
        have hsw : ∀ j : ↥(insert i E₁),
            eW.symm (wi, w1) j (s ⟨j.1, (hE₀F.trans hFI) j.2⟩) = true :=
          (Finset.mem_filter.mp hs).2
        have hsi : wi (s ⟨i, hiI⟩) = true := by
          simpa [eW] using hsw ⟨i, Finset.mem_insert_self i E₁⟩
        have hr_mem : restrictErase i s ∈ S1of wi :=
          (mem_restrictCoordProj_iff S i hiI (Uof wi) _).mpr ⟨s, hsS, by simp [Uof, hsi], rfl⟩
        refine Finset.mem_image.mpr ⟨restrictErase i s, Finset.mem_filter.mpr ⟨hr_mem, ?_⟩, ?_⟩
        · intro j
          have hji : j.1 ≠ i := fun h => hiE₁ (h ▸ j.2)
          have := hsw ⟨j.1, Finset.mem_insert_of_mem j.2⟩
          simpa [eW, hji] using this
        · funext ⟨k, hk⟩
          have hki : k ∈ I \ insert i E₁ := hEq ▸ hk
          have := congrFun hseq ⟨k, hki⟩
          simpa [castAssign] using this
      · intro hmem
        obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
        have hrS1 : r ∈ S1of wi := (Finset.mem_filter.mp hr).1
        have hrw1 : ∀ j : ↥E₁, w1 j (r ⟨j.1, (hE₁Fe.trans hFeIe) j.2⟩) = true :=
          (Finset.mem_filter.mp hr).2
        obtain ⟨s, hsS, hsiU, hsr⟩ := (mem_restrictCoordProj_iff S i hiI (Uof wi) r).mp hrS1
        have hsi : wi (s ⟨i, hiI⟩) = true := by simpa [Uof] using hsiU
        refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, ?_⟩, ?_⟩
        · intro ⟨k, hk⟩
          by_cases hki : k = i
          · subst hki
            simpa [eW] using hsi
          · have hkE₁ : k ∈ E₁ := (Finset.mem_insert.mp hk).resolve_left hki
            have h1 := hrw1 ⟨k, hkE₁⟩
            rw [← hsr] at h1
            simpa [eW, hki] using h1
        · funext ⟨k, hk⟩
          have hk' : k ∈ (I.erase i) \ E₁ := hEq.symm ▸ hk
          have h1 := congrFun hreq ⟨k, hk'⟩
          rw [← hsr] at h1
          simpa [castAssign] using h1
    have hcard_eq :
        (Finset.univ.filter fun w : ↥(insert i E₁) → BitString n → Bool =>
            s' ∈ survSet (hE₀F.trans hFI) S w true).card =
          ∑ wi : BitString n → Bool, (goodW1 wi).card := by
      have hbij :
          (Finset.univ.filter fun w : ↥(insert i E₁) → BitString n → Bool =>
              s' ∈ survSet (hE₀F.trans hFI) S w true).card =
            (Finset.univ.sigma goodW1).card := by
        refine Finset.card_bij (fun w _ => ⟨(eW w).1, (eW w).2⟩) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, goodW1, Finset.mem_filter]
          have : eW.symm ((eW w).1, (eW w).2) = w := eW.symm_apply_apply w
          exact (hstep_iff (eW w).1 (eW w).2).mp (this.symm ▸ hw)
        · intro w₁ _ w₂ _ h
          have h1 : (eW w₁).1 = (eW w₂).1 := (Sigma.mk.inj_iff.mp h).1
          have h2 : (eW w₁).2 = (eW w₂).2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact eW.injective (Prod.ext h1 h2)
        · intro ⟨wi, w1⟩ hmem
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, goodW1, Finset.mem_filter] at hmem
          refine ⟨eW.symm (wi, w1), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hstep_iff wi w1).mpr hmem
          · simp
      rw [hbij, Finset.card_sigma]
    have hgoodW1_ge : ∀ wi ∈ goodWi,
        (1 - (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n))) ^ E₁.card *
            (Fintype.card (↥E₁ → BitString n → Bool) : ℝ) ≤
          ((goodW1 wi).card : ℝ) := by
      intro wi hwi
      simp only [goodWi, Finset.mem_filter, Finset.mem_univ, true_and] at hwi
      obtain ⟨x, hxT, hwx⟩ := hwi
      have hxS : joinAt i hiI x t₀ ∈ S := (mem_extAt_iff S i hiI t₀ x).mp hxT
      have ht₀_in_S1 : t₀ ∈ S1of wi :=
        (mem_restrictCoordProj_iff S i hiI (Uof wi) t₀).mpr
          ⟨joinAt i hiI x t₀, hxS, by simp [Uof, hwx], restrictErase_joinAt i hiI x t₀⟩
      have hs'_in_proj : castAssign hEq.symm s' ∈ projSubset Finset.sdiff_subset (S1of wi) := by
        refine (mem_projSubset_iff _ _ _).mpr ⟨t₀, ht₀_in_S1, ?_⟩
        funext ⟨k, hk⟩
        have hk' : k ∈ I \ insert i E₁ := hEq ▸ hk
        have := congrFun hs₀eq ⟨k, hk'⟩
        simpa [castAssign, t₀] using this
      have hthick1 : IsThick (S1of wi) (F.erase i) τ :=
        lemma_24_isThick_restrictCoordProj hFI hiF hthick (Uof wi)
      exact ih hFeIe hE₁Fe (S1of wi) hτ hthick1 (castAssign hEq.symm s') hs'_in_proj
    have hδ_le_one : (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n)) ≤ 1 := by
      have hnonneg : 0 ≤ τ * (2 : ℝ) ^ n := by positivity
      calc (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := by norm_num
    have h1mδ : 0 ≤ 1 - (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n)) := by linarith
    have hcard_eW : (Fintype.card (↥(insert i E₁) → BitString n → Bool) : ℝ) =
        (Fintype.card (BitString n → Bool) : ℝ) *
          (Fintype.card (↥E₁ → BitString n → Bool) : ℝ) := by
      have := Fintype.card_congr eW
      rw [this, Fintype.card_prod, Nat.cast_mul]
    rw [hcard_eq, Finset.card_insert_of_notMem hiE₁, pow_succ', hcard_eW, Nat.cast_sum]
    calc (1 - (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n))) * (1 - (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n))) ^ E₁.card *
          ((Fintype.card (BitString n → Bool) : ℝ) *
            (Fintype.card (↥E₁ → BitString n → Bool) : ℝ))
        = ((1 - (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n))) * (Fintype.card (BitString n → Bool) : ℝ)) *
          ((1 - (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n))) ^ E₁.card *
            (Fintype.card (↥E₁ → BitString n → Bool) : ℝ)) := by ring
      _ ≤ (goodWi.card : ℝ) *
          ((1 - (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n))) ^ E₁.card *
            (Fintype.card (↥E₁ → BitString n → Bool) : ℝ)) := by
            gcongr
            exact card_filter_hit_set_ge T hT_card
      _ = ∑ _wi ∈ goodWi,
          ((1 - (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n))) ^ E₁.card *
            (Fintype.card (↥E₁ → BitString n → Bool) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ wi ∈ goodWi, ((goodW1 wi).card : ℝ) := by
            gcongr with wi hwi
            exact hgoodW1_ge wi hwi
      _ ≤ ∑ wi ∈ Finset.univ, ((goodW1 wi).card : ℝ) := by
            exact Finset.sum_le_univ_sum_of_nonneg fun wi => Nat.cast_nonneg _

/-- **Claim 29.** If `S` is `τ`-thick on `F ⊆ I`, `E₀ ⊆ F`, and `p ≤ (1 / 12) · 2^{τ · 2^n}`,
then there exists a family of bipartitions `w : E₀ → {0,1}^n → Bool` such that
`|X ∩ Y| ≥ (1 / 2) · |S_{I \ E₀}|`. -/
theorem claim_29_exists_partition {n p : ℕ} {I F E₀ : Finset (Fin p)}
    (hFI : F ⊆ I) (hE₀F : E₀ ⊆ F) (S : Finset (↥I → BitString n)) {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hp_bound : (p : ℝ) ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ (τ * (2 : ℝ) ^ n))
    (hthick : IsThick S F τ) :
    ∃ w : ↥E₀ → BitString n → Bool,
      (1 / 2 : ℝ) * ((projSubset (J := I \ E₀) Finset.sdiff_subset S).card : ℝ) ≤
        ((survSet (hE₀F.trans hFI) S w true ∩
            survSet (hE₀F.trans hFI) S w false).card : ℝ) := by
  classical
  let P := projSubset (J := I \ E₀) Finset.sdiff_subset S
  let W := (Finset.univ : Finset (↥E₀ → BitString n → Bool))
  let δ : ℝ := (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n))
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    calc δ = (2 : ℝ) ^ (-(τ * (2 : ℝ) ^ n)) := rfl
      _ ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (by positivity))
      _ = 1 := by norm_num
  have hsumX :
      (1 - (E₀.card : ℝ) * δ) * (P.card : ℝ) * (W.card : ℝ) ≤
        ∑ w ∈ W, ((survSet (hE₀F.trans hFI) S w true).card : ℝ) := by
    have hswap :
        ∑ w ∈ W, ((survSet (hE₀F.trans hFI) S w true).card : ℝ) =
          ∑ s' ∈ P, ((W.filter fun w => s' ∈ survSet (hE₀F.trans hFI) S w true).card : ℝ) := by
      have hnat :
          ∑ w ∈ W, (survSet (hE₀F.trans hFI) S w true).card =
            ∑ s' ∈ P, (W.filter fun w => s' ∈ survSet (hE₀F.trans hFI) S w true).card := by
        calc ∑ w ∈ W, (survSet (hE₀F.trans hFI) S w true).card
            = ∑ w ∈ W, (P.filter fun s' => s' ∈ survSet (hE₀F.trans hFI) S w true).card := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (survSet_subset_projSubset (hE₀F.trans hFI) S w true)]
          _ = ∑ w ∈ W, ∑ s' ∈ P, if s' ∈ survSet (hE₀F.trans hFI) S w true then 1 else 0 := by
                refine Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
          _ = ∑ s' ∈ P, ∑ w ∈ W, if s' ∈ survSet (hE₀F.trans hFI) S w true then 1 else 0 :=
                Finset.sum_comm
          _ = ∑ s' ∈ P, (W.filter fun w => s' ∈ survSet (hE₀F.trans hFI) S w true).card := by
                refine Finset.sum_congr rfl fun s' _ => by rw [Finset.card_filter]
      exact_mod_cast hnat
    rw [hswap]
    have hWcard : (W.card : ℝ) = (Fintype.card (↥E₀ → BitString n → Bool) : ℝ) := by
      simp [W]
    calc (1 - (E₀.card : ℝ) * δ) * (P.card : ℝ) * (W.card : ℝ)
        = ∑ _s' ∈ P, (1 - (E₀.card : ℝ) * δ) * (W.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ _s' ∈ P, (1 - δ) ^ E₀.card * (W.card : ℝ) := by
            gcongr
            exact bernoulli_real hδ1 E₀.card
      _ ≤ ∑ s' ∈ P, ((W.filter fun w => s' ∈ survSet (hE₀F.trans hFI) S w true).card : ℝ) := by
            gcongr with s' hs'
            rw [hWcard]
            exact card_surv_ge E₀ hFI hE₀F S hτ hthick s' hs'
  have hsumY :
      ∑ w ∈ W, ((survSet (hE₀F.trans hFI) S w false).card : ℝ) =
        ∑ w ∈ W, ((survSet (hE₀F.trans hFI) S w true).card : ℝ) := by
    refine Finset.sum_bij (fun w _ => fun i x => !w i x) ?_ ?_ ?_ ?_
    · intro w _; exact Finset.mem_univ _
    · intro w₁ _ w₂ _ h
      funext i x
      have := congrFun (congrFun h i) x
      cases h1 : w₁ i x <;> cases h2 : w₂ i x <;> simp_all
    · intro w _
      refine ⟨fun i x => !w i x, Finset.mem_univ _, ?_⟩
      funext i x
      simp
    · intro w _
      rw [survSet_neg_true_eq_false]
  have hinter_pt : ∀ w ∈ W,
      ((survSet (hE₀F.trans hFI) S w true).card : ℝ) +
          ((survSet (hE₀F.trans hFI) S w false).card : ℝ) - (P.card : ℝ) ≤
        ((survSet (hE₀F.trans hFI) S w true ∩
            survSet (hE₀F.trans hFI) S w false).card : ℝ) := by
    intro w _
    have hunion := Finset.card_union_add_card_inter
      (survSet (hE₀F.trans hFI) S w true) (survSet (hE₀F.trans hFI) S w false)
    have hsub : survSet (hE₀F.trans hFI) S w true ∪ survSet (hE₀F.trans hFI) S w false ⊆ P :=
      Finset.union_subset (survSet_subset_projSubset _ _ _ _) (survSet_subset_projSubset _ _ _ _)
    have hle : (survSet (hE₀F.trans hFI) S w true ∪ survSet (hE₀F.trans hFI) S w false).card ≤
        P.card := Finset.card_le_card hsub
    have h1 : ((survSet (hE₀F.trans hFI) S w true ∪ survSet (hE₀F.trans hFI) S w false).card : ℝ) +
        ((survSet (hE₀F.trans hFI) S w true ∩ survSet (hE₀F.trans hFI) S w false).card : ℝ) =
        ((survSet (hE₀F.trans hFI) S w true).card : ℝ) +
        ((survSet (hE₀F.trans hFI) S w false).card : ℝ) := by exact_mod_cast hunion
    have h2 : ((survSet (hE₀F.trans hFI) S w true ∪
        survSet (hE₀F.trans hFI) S w false).card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hle
    linarith
  have hE₀_le_p : (E₀.card : ℝ) ≤ (p : ℝ) := by
    have : E₀.card ≤ Fintype.card (Fin p) := Finset.card_le_univ E₀
    simpa using (Nat.cast_le (α := ℝ).mpr this)
  have h2Eδ : 2 * (E₀.card : ℝ) * δ ≤ 1 / 2 := by
    have hpδ : (p : ℝ) * δ ≤ 1 / 12 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (τ * (2 : ℝ) ^ n) := by positivity
      have hmul : δ * (2 : ℝ) ^ (τ * (2 : ℝ) ^ n) = 1 := by
        dsimp only [δ]
        rw [Real.rpow_neg (by norm_num), inv_mul_cancel₀ hpos.ne']
      nlinarith
    have : (E₀.card : ℝ) * δ ≤ (p : ℝ) * δ := mul_le_mul_of_nonneg_right hE₀_le_p hδ0
    linarith
  have hsum_inter :
      (1 / 2 : ℝ) * (P.card : ℝ) * (W.card : ℝ) ≤
        ∑ w ∈ W, ((survSet (hE₀F.trans hFI) S w true ∩
            survSet (hE₀F.trans hFI) S w false).card : ℝ) := by
    have hstep1 :
        ∑ w ∈ W, (((survSet (hE₀F.trans hFI) S w true).card : ℝ) +
            ((survSet (hE₀F.trans hFI) S w false).card : ℝ) - (P.card : ℝ)) ≤
          ∑ w ∈ W, ((survSet (hE₀F.trans hFI) S w true ∩
              survSet (hE₀F.trans hFI) S w false).card : ℝ) :=
      Finset.sum_le_sum hinter_pt
    have hstep2 :
        ∑ w ∈ W, (((survSet (hE₀F.trans hFI) S w true).card : ℝ) +
            ((survSet (hE₀F.trans hFI) S w false).card : ℝ) - (P.card : ℝ)) =
          (∑ w ∈ W, ((survSet (hE₀F.trans hFI) S w true).card : ℝ)) +
            (∑ w ∈ W, ((survSet (hE₀F.trans hFI) S w false).card : ℝ)) -
              (W.card : ℝ) * (P.card : ℝ) := by
      simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hstep2, hsumY] at hstep1
    have hP0 : (0 : ℝ) ≤ (P.card : ℝ) * (W.card : ℝ) := by positivity
    nlinarith
  have hWne : W.Nonempty := Finset.univ_nonempty
  have hsum_le :
      ∑ _w ∈ W, (1 / 2 : ℝ) * (P.card : ℝ) ≤
        ∑ w ∈ W, ((survSet (hE₀F.trans hFI) S w true ∩
            survSet (hE₀F.trans hFI) S w false).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  obtain ⟨w, _, hw⟩ := Finset.exists_le_of_sum_le hWne hsum_le
  exact ⟨w, hw⟩

/-! ### Procedure 3: Constructing the projected square -/

/-- Construct the projected square `𝒮'` from `Sq`, `E₀ ⊆ Sq.I`, and bipartitions `w`
(Procedure 3). -/
private noncomputable def buildProjectedSquare {n p : ℕ} (Sq : Square n p) {E₀ : Finset (Fin p)}
    (hE₀ : E₀ ⊆ Sq.I) (w : ↥E₀ → BitString n → Bool) : Square n p :=
  let extA : (↥(Sq.I \ E₀) → BitString n) → (↥Sq.I → BitString n) := fun s' =>
    @dite _ (∃ s ∈ Sq.S, (∀ j : ↥E₀, w j (s ⟨j.1, hE₀ j.2⟩) = true) ∧
        restrictSubset Finset.sdiff_subset s = s') (Classical.propDecidable _)
      (fun h => h.choose) (fun _ => fun _ => fun _ => false)
  let extB : (↥(Sq.I \ E₀) → BitString n) → (↥Sq.I → BitString n) := fun s' =>
    @dite _ (∃ s ∈ Sq.S, (∀ j : ↥E₀, w j (s ⟨j.1, hE₀ j.2⟩) = false) ∧
        restrictSubset Finset.sdiff_subset s = s') (Classical.propDecidable _)
      (fun h => h.choose) (fun _ => fun _ => fun _ => false)
  { I := Sq.I \ E₀
    S := survSet hE₀ Sq.S w true ∩ survSet hE₀ Sq.S w false
    α := fun s' i => joinCompl (extA s') (Sq.α (extA s')) i.1
    β := fun s' i => joinCompl (extB s') (Sq.β (extB s')) i.1
    dead_ne := by
      intro s' hs' t' ht' ⟨i, hi⟩
      have hs'X : s' ∈ survSet hE₀ Sq.S w true := (Finset.mem_inter.mp hs').1
      have ht'Y : t' ∈ survSet hE₀ Sq.S w false := (Finset.mem_inter.mp ht').2
      have hexA : ∃ s ∈ Sq.S, (∀ j : ↥E₀, w j (s ⟨j.1, hE₀ j.2⟩) = true) ∧
          restrictSubset Finset.sdiff_subset s = s' := by
        obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp hs'X
        exact ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2, hseq⟩
      have hexB : ∃ s ∈ Sq.S, (∀ j : ↥E₀, w j (s ⟨j.1, hE₀ j.2⟩) = false) ∧
          restrictSubset Finset.sdiff_subset s = t' := by
        obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp ht'Y
        exact ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2, hseq⟩
      have hA_spec := hexA.choose_spec
      have hB_spec := hexB.choose_spec
      have hA_eq : extA s' = hexA.choose := by
        dsimp only [extA]; split_ifs; rfl
      have hB_eq : extB t' = hexB.choose := by
        dsimp only [extB]; split_ifs; rfl
      rw [hA_eq, hB_eq]
      have hi_not : i ∉ Sq.I \ E₀ := Finset.mem_compl.mp hi
      by_cases hiI : i ∈ Sq.I
      · have hiE₀ : i ∈ E₀ := by
          by_contra hnot
          exact hi_not (Finset.mem_sdiff.mpr ⟨hiI, hnot⟩)
        rw [joinCompl_of_mem _ _ hiI, joinCompl_of_mem _ _ hiI]
        intro heq
        have h1 := hA_spec.2.1 ⟨i, hiE₀⟩
        have h2 := hB_spec.2.1 ⟨i, hiE₀⟩
        rw [heq] at h1
        exact Bool.noConfusion (h1.symm.trans h2)
      · rw [joinCompl_of_notMem _ _ hiI, joinCompl_of_notMem _ _ hiI]
        exact Sq.dead_ne hexA.choose hA_spec.1 hexB.choose hB_spec.1 ⟨i, Finset.mem_compl.mpr hiI⟩ }

private theorem buildProjectedSquare_A_subset {n p : ℕ} (Sq : Square n p) {E₀ : Finset (Fin p)}
    (hE₀ : E₀ ⊆ Sq.I) (w : ↥E₀ → BitString n → Bool) :
    (buildProjectedSquare Sq hE₀ w).A ⊆ Sq.A := by
  intro x hx
  obtain ⟨s', hs', rfl⟩ := (Square.mem_A_iff _ _).mp hx
  dsimp only [buildProjectedSquare] at s' hs' ⊢
  have hs'X : s' ∈ survSet hE₀ Sq.S w true := (Finset.mem_inter.mp hs').1
  have hexA : ∃ s ∈ Sq.S, (∀ j : ↥E₀, w j (s ⟨j.1, hE₀ j.2⟩) = true) ∧
      restrictSubset Finset.sdiff_subset s = s' := by
    obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp hs'X
    exact ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2, hseq⟩
  refine (Square.mem_A_iff _ _).mpr ⟨hexA.choose, hexA.choose_spec.1, ?_⟩
  funext i
  by_cases hi : i ∈ Sq.I \ E₀
  · have hiI : i ∈ Sq.I := (Finset.mem_sdiff.mp hi).1
    rw [joinCompl_of_mem _ _ hiI, joinCompl_of_mem _ _ hi]
    exact (restrictSubset_apply Finset.sdiff_subset hexA.choose ⟨i, hi⟩).symm.trans
      (congrFun hexA.choose_spec.2.2 ⟨i, hi⟩)
  · rw [joinCompl_of_notMem _ _ hi]
    split_ifs with h
    · rfl
    · exact absurd hexA h

private theorem buildProjectedSquare_B_subset {n p : ℕ} (Sq : Square n p) {E₀ : Finset (Fin p)}
    (hE₀ : E₀ ⊆ Sq.I) (w : ↥E₀ → BitString n → Bool) :
    (buildProjectedSquare Sq hE₀ w).B ⊆ Sq.B := by
  intro y hy
  obtain ⟨s', hs', rfl⟩ := (Square.mem_B_iff _ _).mp hy
  dsimp only [buildProjectedSquare] at s' hs' ⊢
  have hs'Y : s' ∈ survSet hE₀ Sq.S w false := (Finset.mem_inter.mp hs').2
  have hexB : ∃ s ∈ Sq.S, (∀ j : ↥E₀, w j (s ⟨j.1, hE₀ j.2⟩) = false) ∧
      restrictSubset Finset.sdiff_subset s = s' := by
    obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp hs'Y
    exact ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2, hseq⟩
  refine (Square.mem_B_iff _ _).mpr ⟨hexB.choose, hexB.choose_spec.1, ?_⟩
  funext i
  by_cases hi : i ∈ Sq.I \ E₀
  · have hiI : i ∈ Sq.I := (Finset.mem_sdiff.mp hi).1
    rw [joinCompl_of_mem _ _ hiI, joinCompl_of_mem _ _ hi]
    exact (restrictSubset_apply Finset.sdiff_subset hexB.choose ⟨i, hi⟩).symm.trans
      (congrFun hexB.choose_spec.2.2 ⟨i, hi⟩)
  · rw [joinCompl_of_notMem _ _ hi]
    split_ifs with h
    · rfl
    · exact absurd hexB h

/-! ### Lemma 30: Realizing consistent target strings inside a thick square -/

/-- **Lemma 30.** Let `𝒮 = ⟨n, p, R = A × B, I, S, α, β⟩` be a nonempty square which is `τ`-thick
on `F ⊆ I`, with `p ≤ (1 / 12) · 2^{τ · 2^n}` and `0 ≤ τ`. For any `z ∈ {0, 1}^p` with `z_i = 1`
on `I \ F` and `z_i = 0` on `[p] \ I`, there exists `(x, y) ∈ A × B` with `Eq^p(x, y) = z`. -/
theorem lemma_30_exists_pair_eq {n p : ℕ} (Sq : Square n p) (F : Finset (Fin p))
    (hFI : F ⊆ Sq.I) (hS : Sq.S.Nonempty) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp_bound : (p : ℝ) ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ (τ * (2 : ℝ) ^ n))
    (hthick : Sq.IsThick F τ) (z : Fin p → Bool)
    (hz_one : ∀ i ∈ Sq.I \ F, z i = true) (hz_zero : ∀ i ∉ Sq.I, z i = false) :
    ∃ x ∈ Sq.A, ∃ y ∈ Sq.B, ∀ i : Fin p, eqGadget n (x i) (y i) = z i := by
  let E₀ : Finset (Fin p) := F.filter fun i => z i = false
  have hE₀F : E₀ ⊆ F := Finset.filter_subset _ _
  have hE₀I : E₀ ⊆ Sq.I := hE₀F.trans hFI
  obtain ⟨w, hw⟩ := claim_29_exists_partition hFI hE₀F Sq.S hτ hp_bound
    ((Square.isThick_iff Sq F τ).mp hthick)
  let Sq' := buildProjectedSquare Sq hE₀I w
  have hproj_ne : (projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).Nonempty :=
    projSubset_nonempty _ hS
  have hproj_pos : (0 : ℝ) < ((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hproj_ne
  have hSq'_pos : 0 < Sq'.S.card := by
    have : (0 : ℝ) < (Sq'.S.card : ℝ) := by
      change (0 : ℝ) < ((survSet hE₀I Sq.S w true ∩ survSet hE₀I Sq.S w false).card : ℝ)
      linarith
    exact_mod_cast this
  obtain ⟨s', hs'⟩ := Finset.card_pos.mp hSq'_pos
  let x := joinCompl s' (Sq'.α s')
  let y := joinCompl s' (Sq'.β s')
  have hx : x ∈ Sq.A :=
    buildProjectedSquare_A_subset Sq hE₀I w ((Square.mem_A_iff Sq' x).mpr ⟨s', hs', rfl⟩)
  have hy : y ∈ Sq.B :=
    buildProjectedSquare_B_subset Sq hE₀I w ((Square.mem_B_iff Sq' y).mpr ⟨s', hs', rfl⟩)
  refine ⟨x, hx, y, hy, fun i => ?_⟩
  by_cases hi : i ∈ Sq'.I
  · have hxy : x i = y i := by
      simp only [x, y, joinCompl_of_mem _ _ hi]
    have hzi : z i = true := by
      have hiI : i ∈ Sq.I := (Finset.mem_sdiff.mp hi).1
      have hiNotE₀ : i ∉ E₀ := (Finset.mem_sdiff.mp hi).2
      by_cases hiF : i ∈ F
      · by_contra hne
        have hfalse : z i = false := Bool.eq_false_iff.mpr hne
        exact hiNotE₀ (Finset.mem_filter.mpr ⟨hiF, hfalse⟩)
      · exact hz_one i (Finset.mem_sdiff.mpr ⟨hiI, hiF⟩)
    rw [hzi, eqGadget_eq_true_iff]
    exact hxy
  · have hne : x i ≠ y i := by
      simp only [x, y, joinCompl_of_notMem _ _ hi]
      exact Sq'.dead_ne s' hs' s' hs' ⟨i, Finset.mem_compl.mpr hi⟩
    have hzi : z i = false := by
      by_cases hiI : i ∈ Sq.I
      · have hiE₀ : i ∈ E₀ := by
          by_contra hnot
          exact hi (Finset.mem_sdiff.mpr ⟨hiI, hnot⟩)
        exact (Finset.mem_filter.mp hiE₀).2
      · exact hz_zero i hiI
    rw [hzi, eqGadget_eq_false_iff]
    exact hne

/-! ### Procedure 1 and Lemma 28 (The Projection Lemma) -/

private theorem card_projErase_projSubset_eq {n p : ℕ} {I E₀ : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) (i : Fin p) :
    (projErase (projSubset (J := I \ E₀) Finset.sdiff_subset S) i).card =
      (projSubset (J := I \ insert i E₀) Finset.sdiff_subset S).card := by
  have hEq : (I \ E₀).erase i = I \ insert i E₀ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto
  refine Finset.card_bij (fun f _ => castAssign hEq f) ?_ ?_ ?_
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := (mem_projErase_iff _ _ _).mp hf
    obtain ⟨s, hs, rfl⟩ := (mem_projSubset_iff _ _ _).mp hg
    refine (mem_projSubset_iff _ _ _).mpr ⟨s, hs, ?_⟩
    funext ⟨k, hk⟩
    simp [castAssign]
  · intro f₁ _ f₂ _ h
    funext ⟨k, hk⟩
    have := congrFun h ⟨k, hEq ▸ hk⟩
    simpa [castAssign] using this
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := (mem_projSubset_iff _ _ _).mp hg
    refine ⟨restrictErase i (restrictSubset Finset.sdiff_subset s),
      (mem_projErase_iff _ _ _).mpr
        ⟨restrictSubset Finset.sdiff_subset s, (mem_projSubset_iff _ _ _).mpr ⟨s, hs, rfl⟩, rfl⟩,
      ?_⟩
    funext ⟨k, hk⟩
    simp [castAssign]

private theorem projection_step_density {n p : ℕ} {I E₀ : Finset (Fin p)}
    (S : Finset (↥I → BitString n)) {i : Fin p} (hiI : i ∈ I) (hiE₀ : i ∉ E₀)
    {φ : ℝ} (hφ : 0 < φ)
    (hlt : ((projSubset (J := I \ E₀) Finset.sdiff_subset S).card : ℝ) <
      φ * (2 : ℝ) ^ n *
        ((projErase (projSubset (J := I \ E₀) Finset.sdiff_subset S) i).card : ℝ)) :
    (1 / φ) * (((projSubset (J := I \ E₀) Finset.sdiff_subset S).card : ℝ) /
        (2 : ℝ) ^ (n * (I \ E₀).card)) ≤
      ((projSubset (J := I \ insert i E₀) Finset.sdiff_subset S).card : ℝ) /
        (2 : ℝ) ^ (n * (I \ insert i E₀).card) := by
  have hcard_eq := card_projErase_projSubset_eq S (E₀ := E₀) i
  rw [hcard_eq] at hlt
  have hmem : i ∈ I \ E₀ := Finset.mem_sdiff.mpr ⟨hiI, hiE₀⟩
  have hEq : (I \ E₀).erase i = I \ insert i E₀ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto
  have hcard_sdiff : (I \ insert i E₀).card + 1 = (I \ E₀).card := by
    rw [← hEq, Finset.card_erase_add_one hmem]
  have hpow : (2 : ℝ) ^ (n * (I \ E₀).card) =
      (2 : ℝ) ^ n * (2 : ℝ) ^ (n * (I \ insert i E₀).card) := by
    rw [← hcard_sdiff, Nat.mul_add, Nat.mul_one, pow_add, mul_comm]
  rw [hpow, one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n * (I \ insert i E₀).card) := by positivity
  nlinarith

/-- Shared leaf construction for Procedure 1: once `S_{I \ E₀}` is `φ`-average-thick on `F \ E`,
construct a projected square `Sq'` satisfying properties (i)–(iv) of Lemma 28. -/
private theorem exists_projected_square_of_avgThick {n p : ℕ} (Sq : Square n p)
    {F E E₀ : Finset (Fin p)} (hFI : F ⊆ Sq.I) (hEF : E ⊆ F) (hE₀E : E₀ ⊆ E)
    {τ φ : ℝ} (hτ : 0 ≤ τ) (hφ : 0 < φ)
    (hp_bound : (p : ℝ) ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ (τ * (2 : ℝ) ^ n))
    (hthick : Sq.IsThick F τ)
    (havg : IsAvgThick (projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S) (F \ E) φ)
    (hdens : (1 / φ) ^ E₀.card * Sq.density ≤
      ((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
        (2 : ℝ) ^ (n * (Sq.I \ E₀).card)) :
    ∃ Sq' : Square n p,
      Sq'.A ⊆ Sq.A ∧ Sq'.B ⊆ Sq.B ∧ Sq'.I = Sq.I \ E₀ ∧
      (1 / (2 * φ)) ^ E₀.card * Sq.density ≤ Sq'.density ∧
      Sq'.IsAvgThick (F \ E) (φ / 2) ∧
      (Sq.S.Nonempty → Sq'.S.Nonempty) := by
  by_cases hE₀_empty : E₀ = ∅
  · subst hE₀_empty
    have havg_sq : Sq.IsAvgThick (F \ E) φ :=
      (Square.isAvgThick_iff Sq (F \ E) φ).mpr
        ((isAvgThick_projSubset_sdiff_empty_iff Sq.S (F \ E) φ).mp havg)
    refine ⟨Sq, Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp,
      havg_sq.mono_param (by linarith), id⟩
  · have hE₀_pos : 1 ≤ E₀.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE₀_empty)
    have hE₀F : E₀ ⊆ F := hE₀E.trans hEF
    have hE₀I : E₀ ⊆ Sq.I := hE₀F.trans hFI
    obtain ⟨w, hw⟩ := claim_29_exists_partition hFI hE₀F Sq.S hτ hp_bound
      ((Square.isThick_iff Sq F τ).mp hthick)
    let Sq' := buildProjectedSquare Sq hE₀I w
    have hSq'_dens : (1 / (2 * φ)) ^ E₀.card * Sq.density ≤ Sq'.density := by
      have hhalf : (1 / 2 : ℝ) ^ E₀.card ≤ (1 / 2 : ℝ) := by
        calc (1 / 2 : ℝ) ^ E₀.card ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) hE₀_pos
          _ = 1 / 2 := pow_one _
      have hsplit : (1 / (2 * φ)) ^ E₀.card = (1 / 2 : ℝ) ^ E₀.card * (1 / φ) ^ E₀.card := by
        rw [← mul_pow]; ring_nf
      rw [hsplit, Square.density_eq Sq']
      change (1 / 2 : ℝ) ^ E₀.card * (1 / φ) ^ E₀.card * Sq.density ≤
        ((survSet hE₀I Sq.S w true ∩ survSet hE₀I Sq.S w false).card : ℝ) /
          (2 : ℝ) ^ (n * (Sq.I \ E₀).card)
      calc (1 / 2 : ℝ) ^ E₀.card * (1 / φ) ^ E₀.card * Sq.density
          ≤ (1 / 2 : ℝ) * ((1 / φ) ^ E₀.card * Sq.density) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hhalf
              (mul_nonneg (by positivity) Sq.density_nonneg)
        _ ≤ (1 / 2 : ℝ) * (((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
              (2 : ℝ) ^ (n * (Sq.I \ E₀).card)) := by gcongr
        _ = ((1 / 2 : ℝ) * ((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ)) /
              (2 : ℝ) ^ (n * (Sq.I \ E₀).card) := by ring
        _ ≤ ((survSet hE₀I Sq.S w true ∩ survSet hE₀I Sq.S w false).card : ℝ) /
              (2 : ℝ) ^ (n * (Sq.I \ E₀).card) := by gcongr
    have hSq'_avg : Sq'.IsAvgThick (F \ E) (φ / 2) := by
      have hsub : Sq'.S ⊆ projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S :=
        Finset.inter_subset_left.trans (survSet_subset_projSubset hE₀I Sq.S w true)
      have h := havg.subset_large hsub (by norm_num : (0 : ℝ) ≤ 1 / 2) hφ.le hw
      exact (Square.isAvgThick_iff Sq' (F \ E) (φ / 2)).mpr
        (by simpa only [show (1 / 2 : ℝ) * φ = φ / 2 by ring] using h)
    have hSq'_ne : Sq.S.Nonempty → Sq'.S.Nonempty := by
      intro hne
      have hpos : (0 : ℝ) <
          ((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (projSubset_nonempty _ hne)
      have : (0 : ℝ) < (Sq'.S.card : ℝ) := by
        change (0 : ℝ) < ((survSet hE₀I Sq.S w true ∩ survSet hE₀I Sq.S w false).card : ℝ)
        linarith
      exact Finset.card_pos.mp (by exact_mod_cast this)
    exact ⟨Sq', buildProjectedSquare_A_subset Sq hE₀I w, buildProjectedSquare_B_subset Sq hE₀I w,
      rfl, hSq'_dens, hSq'_avg, hSq'_ne⟩

private theorem initial_proj_density {n p : ℕ} (Sq : Square n p) (φ : ℝ) :
    (1 / φ) ^ (∅ : Finset (Fin p)).card * Sq.density ≤
      ((projSubset (J := Sq.I \ ∅) Finset.sdiff_subset Sq.S).card : ℝ) /
        (2 : ℝ) ^ (n * (Sq.I \ ∅).card) := by
  rw [Finset.card_empty, pow_zero, one_mul, card_projSubset_sdiff_empty, Finset.sdiff_empty,
    Square.density_eq]

/-- Continuation-passing tree version of **Lemma 28 (The Projection Lemma)**:
given a square `Sq` that is `τ`-thick on `F ⊆ Sq.I` with `p ≤ (1 / 12) · 2^{τ · 2^n}`,
`Procedure 1` queries a subset `E ⊆ F` (forming a decision tree) and at every leaf produces a
projected square `Sq'` satisfying properties (i)–(iv) of Lemma 28, then invokes a continuation
tree `cont`. -/
theorem lemma_28_projection_tree {n p : ℕ} {C : Type*} (Sq : Square n p) (F : Finset (Fin p))
    (hFI : F ⊆ Sq.I) {τ φ : ℝ} (hτ : 0 ≤ τ) (hφ : 0 < φ)
    (hp_bound : (p : ℝ) ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ (τ * (2 : ℝ) ^ n))
    (hthick : Sq.IsThick F τ)
    (P : (Fin p → Bool) → C → Prop)
    (B : ℝ) (hB : 0 ≤ B)
    (hcont : ∀ (E E₀ : Finset (Fin p)) (Sq' : Square n p),
      E ⊆ F → E₀ ⊆ E →
      Sq'.A ⊆ Sq.A → Sq'.B ⊆ Sq.B →
      Sq'.I = Sq.I \ E₀ →
      (1 / (2 * φ)) ^ E₀.card * Sq.density ≤ Sq'.density →
      Sq'.IsAvgThick (F \ E) (φ / 2) →
      (Sq.S.Nonempty → Sq'.S.Nonempty) →
      ∃ t : DecisionTree (Fin p) C,
        (∀ z : Fin p → Bool,
          (∀ i ∈ E \ E₀, z i = true) → (∀ i ∈ E₀, z i = false) → P z (t.eval z)) ∧
        B * (1 / (2 * φ)) ^ zeroDepth t * Sq'.density ≤ 1) :
    ∃ t : DecisionTree (Fin p) C,
      (∀ z : Fin p → Bool, P z (t.eval z)) ∧
      B * (1 / (2 * φ)) ^ zeroDepth t * Sq.density ≤ 1 := by
  classical
  suffices hrec : ∀ k : ℕ, ∀ (E E₀ : Finset (Fin p)),
      (F \ E).card ≤ k → E ⊆ F → E₀ ⊆ E →
      (1 / φ) ^ E₀.card * Sq.density ≤
        ((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
          (2 : ℝ) ^ (n * (Sq.I \ E₀).card) →
      ∃ t : DecisionTree (Fin p) C,
        (∀ z : Fin p → Bool,
          (∀ i ∈ E \ E₀, z i = true) → (∀ i ∈ E₀, z i = false) → P z (t.eval z)) ∧
        B * (1 / (2 * φ)) ^ (zeroDepth t + E₀.card) * Sq.density ≤ 1 by
    obtain ⟨t, hP, hbd⟩ := hrec F.card ∅ ∅ (by simp) (Finset.empty_subset _)
      (Finset.empty_subset _) (initial_proj_density Sq φ)
    refine ⟨t, fun z => hP z (by simp) (by simp), by simpa using hbd⟩
  have hleaf : ∀ (E E₀ : Finset (Fin p)), E ⊆ F → E₀ ⊆ E →
      IsAvgThick (projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S) (F \ E) φ →
      (1 / φ) ^ E₀.card * Sq.density ≤
        ((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
          (2 : ℝ) ^ (n * (Sq.I \ E₀).card) →
      ∃ t : DecisionTree (Fin p) C,
        (∀ z : Fin p → Bool,
          (∀ i ∈ E \ E₀, z i = true) → (∀ i ∈ E₀, z i = false) → P z (t.eval z)) ∧
        B * (1 / (2 * φ)) ^ (zeroDepth t + E₀.card) * Sq.density ≤ 1 := by
    intro E E₀ hEF hE₀E havg hdens
    obtain ⟨Sq', hA, hBsub, hI, hSq'_dens, hSq'_avg, hSq'_ne⟩ :=
      exists_projected_square_of_avgThick Sq hFI hEF hE₀E hτ hφ hp_bound hthick havg hdens
    obtain ⟨t, hP, hbd⟩ := hcont E E₀ Sq' hEF hE₀E hA hBsub hI hSq'_dens hSq'_avg hSq'_ne
    refine ⟨t, hP, ?_⟩
    calc B * (1 / (2 * φ)) ^ (zeroDepth t + E₀.card) * Sq.density
        = B * (1 / (2 * φ)) ^ zeroDepth t * ((1 / (2 * φ)) ^ E₀.card * Sq.density) := by
          rw [pow_add]; ring
      _ ≤ B * (1 / (2 * φ)) ^ zeroDepth t * Sq'.density := by gcongr
      _ ≤ 1 := hbd
  intro k
  induction k with
  | zero =>
    intro E E₀ hk hEF hE₀E hdens
    have hFE_empty : F \ E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    exact hleaf E E₀ hEF hE₀E (hFE_empty ▸ isAvgThick_empty _ _) hdens
  | succ k ih =>
    intro E E₀ hk hEF hE₀E hdens
    by_cases havg : IsAvgThick (projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S) (F \ E) φ
    · exact hleaf E E₀ hEF hE₀E havg hdens
    · rw [isAvgThick_iff] at havg
      push Not at havg
      obtain ⟨i, hiFE, hlt⟩ := havg
      have hiF : i ∈ F := (Finset.mem_sdiff.mp hiFE).1
      have hiNotE : i ∉ E := (Finset.mem_sdiff.mp hiFE).2
      have hiNotE₀ : i ∉ E₀ := fun h => hiNotE (hE₀E h)
      have hcard_next : (F \ insert i E).card ≤ k := by
        have hEq : F \ insert i E = (F \ E).erase i := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          tauto
        rw [hEq]
        have := Finset.card_erase_add_one hiFE
        omega
      have hEF' : insert i E ⊆ F := Finset.insert_subset hiF hEF
      have hdens_false :
          (1 / φ) ^ (insert i E₀).card * Sq.density ≤
            ((projSubset (J := Sq.I \ insert i E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
              (2 : ℝ) ^ (n * (Sq.I \ insert i E₀).card) := by
        rw [Finset.card_insert_of_notMem hiNotE₀, pow_succ']
        calc (1 / φ) * (1 / φ) ^ E₀.card * Sq.density
            = (1 / φ) * ((1 / φ) ^ E₀.card * Sq.density) := by ring
          _ ≤ (1 / φ) * (((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
                (2 : ℝ) ^ (n * (Sq.I \ E₀).card)) := by gcongr
          _ ≤ ((projSubset (J := Sq.I \ insert i E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
                (2 : ℝ) ^ (n * (Sq.I \ insert i E₀).card) :=
              projection_step_density Sq.S (hFI hiF) hiNotE₀ hφ hlt
      obtain ⟨t₀, hP₀, hbd₀⟩ :=
        ih (insert i E) (insert i E₀) hcard_next hEF' (Finset.insert_subset_insert i hE₀E)
          hdens_false
      obtain ⟨t₁, hP₁, hbd₁⟩ :=
        ih (insert i E) E₀ hcard_next hEF' (hE₀E.trans (Finset.subset_insert i E)) hdens
      refine ⟨DecisionTree.node i t₀ t₁, ?_, ?_⟩
      · intro z hz1 hz0
        simp only [DecisionTree.eval_node]
        cases hzi : z i
        · simp only [Bool.cond_false]
          refine hP₀ z (fun j hj => ?_) (fun j hj => ?_)
          · have hjE : j ∈ E :=
              (Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1).resolve_left fun h =>
                (Finset.mem_sdiff.mp hj).2 (h ▸ Finset.mem_insert_self i E₀)
            have hjNotE₀ : j ∉ E₀ := fun h =>
              (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem h)
            exact hz1 j (Finset.mem_sdiff.mpr ⟨hjE, hjNotE₀⟩)
          · rcases Finset.mem_insert.mp hj with rfl | hjold
            · exact hzi
            · exact hz0 j hjold
        · simp only [Bool.cond_true]
          refine hP₁ z (fun j hj => ?_) hz0
          rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1 with rfl | hjold
          · exact hzi
          · exact hz1 j (Finset.mem_sdiff.mpr ⟨hjold, (Finset.mem_sdiff.mp hj).2⟩)
      · simp only [zeroDepth_node]
        rcases le_total (zeroDepth t₀ + 1) (zeroDepth t₁) with hle | hle
        · rw [max_eq_right hle]
          exact hbd₁
        · rw [max_eq_left hle]
          have hcard_ins : (insert i E₀).card = E₀.card + 1 := Finset.card_insert_of_notMem hiNotE₀
          have hadd : zeroDepth t₀ + 1 + E₀.card = zeroDepth t₀ + (insert i E₀).card := by omega
          rw [hadd]
          exact hbd₀

/-- **Lemma 28 (The Projection Lemma).** Let `𝒮 = ⟨n, p, R = A × B, I, S, α, β⟩` be a square,
`τ, φ ∈ [0, 1]`, `p ≤ (1 / 12) · 2^{τ · 2^n}`, and suppose `𝒮` is `τ`-thick, but not
`φ`-average-thick, on `F ⊆ I`. Then there is a decision-tree query procedure that on any
`z ∈ {0, 1}^p` queries a nonempty set `E = E(z) ⊆ F` and constructs a square `𝒮'` with:
(i) `A' ⊆ A` and `B' ⊆ B`;
(ii) `I' = I \ E₀` where `E₀ = {i ∈ E | z_i = 0}`;
(iii) `Density(𝒮') ≥ (1 / (2 φ))^{|E₀|} · Density(𝒮)`;
(iv) `𝒮'` is `(φ / 2)`-average-thick on `F \ E`. -/
theorem lemma_28_projection {n p : ℕ} (Sq : Square n p) (F : Finset (Fin p))
    (hFI : F ⊆ Sq.I) {τ φ : ℝ} (hτ : 0 ≤ τ)
    (hp_bound : (p : ℝ) ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ (τ * (2 : ℝ) ^ n))
    (hthick : Sq.IsThick F τ) (hnot_avg : ¬ Sq.IsAvgThick F φ) :
    ∃ (t : DecisionTree (Fin p) (Finset (Fin p) × Finset (Fin p) × Square n p)),
      ∀ z : Fin p → Bool,
        let E := (t.eval z).1
        let E₀ := (t.eval z).2.1
        let Sq' := (t.eval z).2.2
        E.Nonempty ∧ E ⊆ F ∧ E = t.queries z ∧ E₀ = E.filter (fun i => z i = false) ∧
        Sq'.A ⊆ Sq.A ∧ Sq'.B ⊆ Sq.B ∧ Sq'.I = Sq.I \ E₀ ∧
        (1 / (2 * φ)) ^ E₀.card * Sq.density ≤ Sq'.density ∧
        Sq'.IsAvgThick (F \ E) (φ / 2) := by
  classical
  have hφpos : 0 < φ := by
    by_contra hle
    exact hnot_avg (Square.isAvgThick_of_nonpos Sq F (not_lt.mp hle))
  suffices hrec : ∀ k : ℕ, ∀ (E E₀ : Finset (Fin p)),
      (F \ E).card ≤ k → E ⊆ F → E₀ ⊆ E →
      (E.Nonempty ∨
        ¬ IsAvgThick (projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S) (F \ E) φ) →
      (1 / φ) ^ E₀.card * Sq.density ≤
        ((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
          (2 : ℝ) ^ (n * (Sq.I \ E₀).card) →
      ∃ t : DecisionTree (Fin p) (Finset (Fin p) × Finset (Fin p) × Square n p),
        ∀ z : Fin p → Bool,
          (∀ i ∈ E \ E₀, z i = true) → (∀ i ∈ E₀, z i = false) →
          let E' := (t.eval z).1
          let E₀' := (t.eval z).2.1
          let Sq' := (t.eval z).2.2
          E'.Nonempty ∧ E' ⊆ F ∧ E' = E ∪ t.queries z ∧
          E₀' = E'.filter (fun i => z i = false) ∧
          Sq'.A ⊆ Sq.A ∧ Sq'.B ⊆ Sq.B ∧ Sq'.I = Sq.I \ E₀' ∧
          (1 / (2 * φ)) ^ E₀'.card * Sq.density ≤ Sq'.density ∧
          Sq'.IsAvgThick (F \ E') (φ / 2) by
    have hnot_proj :
        ¬ IsAvgThick (projSubset (J := Sq.I \ ∅) Finset.sdiff_subset Sq.S) (F \ ∅) φ := by
      intro h
      have hEq : F \ ∅ = F := Finset.sdiff_empty
      rw [hEq, isAvgThick_projSubset_sdiff_empty_iff] at h
      exact hnot_avg ((Square.isAvgThick_iff Sq F φ).mpr h)
    obtain ⟨t, ht⟩ := hrec F.card ∅ ∅ (by simp) (Finset.empty_subset _) (Finset.empty_subset _)
      (Or.inr hnot_proj) (initial_proj_density Sq φ)
    refine ⟨t, fun z => ?_⟩
    simpa only [Finset.empty_union] using ht z (by simp) (by simp)
  have hleaf : ∀ (E E₀ : Finset (Fin p)), E ⊆ F → E₀ ⊆ E → E.Nonempty →
      IsAvgThick (projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S) (F \ E) φ →
      (1 / φ) ^ E₀.card * Sq.density ≤
        ((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
          (2 : ℝ) ^ (n * (Sq.I \ E₀).card) →
      ∃ t : DecisionTree (Fin p) (Finset (Fin p) × Finset (Fin p) × Square n p),
        ∀ z : Fin p → Bool,
          (∀ i ∈ E \ E₀, z i = true) → (∀ i ∈ E₀, z i = false) →
          let E' := (t.eval z).1
          let E₀' := (t.eval z).2.1
          let Sq' := (t.eval z).2.2
          E'.Nonempty ∧ E' ⊆ F ∧ E' = E ∪ t.queries z ∧
          E₀' = E'.filter (fun i => z i = false) ∧
          Sq'.A ⊆ Sq.A ∧ Sq'.B ⊆ Sq.B ∧ Sq'.I = Sq.I \ E₀' ∧
          (1 / (2 * φ)) ^ E₀'.card * Sq.density ≤ Sq'.density ∧
          Sq'.IsAvgThick (F \ E') (φ / 2) := by
    intro E E₀ hEF hE₀E hEne havg hdens
    obtain ⟨Sq', hA, hBsub, hI, hSq'_dens, hSq'_avg, _⟩ :=
      exists_projected_square_of_avgThick Sq hFI hEF hE₀E hτ hφpos hp_bound hthick havg hdens
    refine ⟨DecisionTree.leaf (E, E₀, Sq'), fun z hz1 hz0 => ?_⟩
    dsimp only [DecisionTree.eval_leaf, DecisionTree.queries_leaf]
    refine ⟨hEne, hEF, by simp, ?_, hA, hBsub, hI, hSq'_dens, hSq'_avg⟩
    ext i
    simp only [Finset.mem_filter]
    constructor
    · intro hi0; exact ⟨hE₀E hi0, hz0 i hi0⟩
    · rintro ⟨hiE, hzi⟩
      by_contra hnot
      have := hz1 i (Finset.mem_sdiff.mpr ⟨hiE, hnot⟩)
      exact Bool.noConfusion (this.symm.trans hzi)
  intro k
  induction k with
  | zero =>
    intro E E₀ hk hEF hE₀E hne_or hdens
    have hFE_empty : F \ E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    have havg : IsAvgThick (projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S) (F \ E) φ :=
      hFE_empty ▸ isAvgThick_empty _ _
    exact hleaf E E₀ hEF hE₀E (hne_or.resolve_right fun h => h havg) havg hdens
  | succ k ih =>
    intro E E₀ hk hEF hE₀E hne_or hdens
    by_cases havg : IsAvgThick (projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S) (F \ E) φ
    · exact hleaf E E₀ hEF hE₀E (hne_or.resolve_right fun h => h havg) havg hdens
    · rw [isAvgThick_iff] at havg
      push Not at havg
      obtain ⟨i, hiFE, hlt⟩ := havg
      have hiF : i ∈ F := (Finset.mem_sdiff.mp hiFE).1
      have hiNotE : i ∉ E := (Finset.mem_sdiff.mp hiFE).2
      have hiNotE₀ : i ∉ E₀ := fun h => hiNotE (hE₀E h)
      have hcard_next : (F \ insert i E).card ≤ k := by
        have hEq : F \ insert i E = (F \ E).erase i := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          tauto
        rw [hEq]
        have := Finset.card_erase_add_one hiFE
        omega
      have hEF' : insert i E ⊆ F := Finset.insert_subset hiF hEF
      have hdens_false :
          (1 / φ) ^ (insert i E₀).card * Sq.density ≤
            ((projSubset (J := Sq.I \ insert i E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
              (2 : ℝ) ^ (n * (Sq.I \ insert i E₀).card) := by
        rw [Finset.card_insert_of_notMem hiNotE₀, pow_succ']
        calc (1 / φ) * (1 / φ) ^ E₀.card * Sq.density
            = (1 / φ) * ((1 / φ) ^ E₀.card * Sq.density) := by ring
          _ ≤ (1 / φ) * (((projSubset (J := Sq.I \ E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
                (2 : ℝ) ^ (n * (Sq.I \ E₀).card)) := by gcongr
          _ ≤ ((projSubset (J := Sq.I \ insert i E₀) Finset.sdiff_subset Sq.S).card : ℝ) /
                (2 : ℝ) ^ (n * (Sq.I \ insert i E₀).card) :=
              projection_step_density Sq.S (hFI hiF) hiNotE₀ hφpos hlt
      obtain ⟨t₀, ht₀⟩ :=
        ih (insert i E) (insert i E₀) hcard_next hEF' (Finset.insert_subset_insert i hE₀E)
          (Or.inl (Finset.insert_nonempty i E)) hdens_false
      obtain ⟨t₁, ht₁⟩ :=
        ih (insert i E) E₀ hcard_next hEF' (hE₀E.trans (Finset.subset_insert i E))
          (Or.inl (Finset.insert_nonempty i E)) hdens
      refine ⟨DecisionTree.node i t₀ t₁, fun z hz1 hz0 => ?_⟩
      simp only [DecisionTree.eval_node, DecisionTree.queries_node]
      cases hzi : z i
      · simp only [Bool.cond_false]
        have h := ht₀ z (fun j hj => by
          have hjE : j ∈ E :=
            (Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1).resolve_left fun h =>
              (Finset.mem_sdiff.mp hj).2 (h ▸ Finset.mem_insert_self i E₀)
          have hjNotE₀ : j ∉ E₀ := fun h =>
            (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem h)
          exact hz1 j (Finset.mem_sdiff.mpr ⟨hjE, hjNotE₀⟩))
          (fun j hj => (Finset.mem_insert.mp hj).elim (fun h => h ▸ hzi) (hz0 j))
        simpa only [Finset.insert_union, Finset.union_insert] using h
      · simp only [Bool.cond_true]
        have h := ht₁ z (fun j hj =>
          (Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1).elim (fun h => h ▸ hzi)
            (fun hjold => hz1 j (Finset.mem_sdiff.mpr ⟨hjold, (Finset.mem_sdiff.mp hj).2⟩)))
          hz0
        simpa only [Finset.insert_union, Finset.union_insert] using h

end Papers.lipics_stacs_2019_50
