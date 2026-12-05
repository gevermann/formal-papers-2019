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

public import Papers.arxiv_1903_04609.BachmannSeq
public import Papers.arxiv_1903_04609.VeblenDistSeq

/-!
# Bachmann's Hierarchy of Class-1 Normal Functions (§4.3)

This module constructs Bachmann's extended hierarchy `sec4VeblenPhi` (`𝔉₁`) of class-1 normal
functions up to `sec4F (ω_ 2 + 1) 1`, establishes its agreement with Veblen's hierarchy
`veblenPhi` (`𝔉₀`) up to `ω₁ ^ ω₁ + 1`, and proves Propositions 1–3 and the existence theorem
for `𝔉₁` (Conditions 1) and 2)) in §4.3 of Heinz Bachmann (1950), `arXiv:1903.04609`.

## Main declarations

- `sec4VeblenPhi`: Bachmann's hierarchy `ϕ_η` (`𝔉₁`) of class-1 normal functions for
  `η ≤ sec4F (ω_ 2 + 1) 1`.
- `sec4Len_eq_veblenLen`, `sec4Seq_eq_veblenSeq`, `sec4VeblenPhi_eq_veblenPhi`: agreement with
  §3 (`veblenLen`, `veblenSeq`, `veblenPhi`) on `η ≤ ω₁ ^ ω₁` and `η ≤ ω₁ ^ ω₁ + 1`.
- `sec4_prop1`: Proposition 1 (`main.tex:1060–1123`) lifting arrow relations along second-class
  normal functions and segment maps.
- `sec4_prop2`, `isPrincipal_add_opow`: Proposition 2 (`main.tex:1142–1161`), Hausdorff's
  additive-principal power lemma and residue invariance on `segVal (ω_ 2) (sec4F 0)` and
  `segVal ω₁ (sec4VeblenPhi 0)`.
- `sec4_prop3`: Proposition 3 (`main.tex:1163–1286`), step arrows
  `sec4Phi η ξ + 1 → sec4Phi η (ξ + 1)` across Cases A–G.
- `sec4VeblenPhi_spec`, `sec4VeblenPhi_normal`, `sec4VeblenPhi_values_limit`,
  `sec4VeblenPhi_arrow`, `sec4VeblenPhi_tau_le_phi_one`, `sec4VeblenPhi_segVal_subset_zero`:
  full existence and properties 1)–2) of `𝔉₁` for all `η ≤ sec4F (ω_ 2 + 1) 1`.

## Source correspondence

Corresponds to `main.tex`, §4.3 (lines 972–1309).

-/

public section

open Cardinal Order Ordinal Set
open scoped Ordinal

namespace Papers.arxiv_1903_04609

/-! ### Private ordinal and bound conveniences -/

private lemma one_lt_omega1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
private lemma isSuccLimit_omega1 : IsSuccLimit (ω₁ : Ordinal.{0}) := isSuccLimit_omega 1
private lemma omega1_pos : (0 : Ordinal.{0}) < ω₁ := zero_lt_one.trans one_lt_omega1
private lemma omega1_ne_zero : (ω₁ : Ordinal.{0}) ≠ 0 := omega1_pos.ne'
private lemma isPrincipal_add_omega1 : IsPrincipal (· + ·) (ω₁ : Ordinal.{0}) :=
  isPrincipal_add_omega 1
private lemma isSuccLimit_omega2 : IsSuccLimit (ω_ 2 : Ordinal.{0}) := isSuccLimit_omega 2

private lemma not_isSuccLimit_of_add_one {a b : Ordinal.{0}} (h : a = b + 1) : ¬ IsSuccLimit a :=
  h ▸ succ_eq_add_one b ▸ not_isSuccLimit_succ b

private lemma base_omega1_unique' {e q r : Ordinal.{0}} (hq0 : q ≠ 0) (hqω : q < ω₁)
    (hr : r < ω₁ ^ e) : log ω₁ (ω₁ ^ e * q + r) = e ∧
      (ω₁ ^ e * q + r) / ω₁ ^ log ω₁ (ω₁ ^ e * q + r) = q ∧
      (ω₁ ^ e * q + r) % ω₁ ^ log ω₁ (ω₁ ^ e * q + r) = r := by
  have hl : log ω₁ (ω₁ ^ e * q + r) = e := by
    rw [log_opow_mul_add one_lt_omega1 hq0 hr, log_eq_zero hqω, add_zero]
  exact ⟨hl, by rw [hl, mul_add_div _ (opow_ne_zero _ omega1_ne_zero), div_eq_zero_of_lt hr,
    add_zero], by rw [hl, mul_add_mod_self, mod_eq_of_lt hr]⟩

/-- Strict bound `ω₁ ^ ω₁ < sec4F 1 1`. -/
lemma opow_omega1_lt_sec4F_one_one : (ω₁ : Ordinal.{0}) ^ ω₁ < sec4F 1 1 := by
  obtain ⟨hs, hsm⟩ := sec4F_add_one_apply_one (omega_pos 2).le; rw [zero_add] at hs
  exact (by simp [Function.iterate_succ_apply'] : (sec4F 0)^[2] 1 = (ω₁ : Ordinal.{0}) ^ ω₁) ▸
    (hsm (by decide : 2 < 3)).trans_le (hs ▸ Ordinal.le_iSup _ 3)

/-- Strict bound `sec4F 1 1 < sec4F ω₁ 1`. -/
lemma sec4F_one_one_lt_omega1_one : sec4F 1 1 < sec4F ω₁ 1 := by
  rw [← sec4F_omega2 (one_lt_omega_of_ord 2), ← sec4F_omega2 omega1_lt_omega2]
  exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).strictMonoOn le_rfl one_lt_omega1
    omega1_lt_omega2

/-- Strict bound `sec4F ω₁ 1 < sec4F (ω_ 2 + 1) 1`. -/
lemma sec4F_omega1_one_lt_top : sec4F ω₁ 1 < sec4F (ω_ 2 + 1) 1 := by
  have hn := sec4F_isNormalClass (lt_add_one (ω_ 2)).le
  have hfp := (sec4F_apply_eq_self_iff le_rfl).2 ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
  have h1 : 1 < sec4F (ω_ 2) 1 := sec4F_omega2 (one_lt_omega_of_ord 2) ▸
    one_lt_omega0.trans_le (omega0_le_of_isSuccLimit
      (sec4F_values_limit (by simp) _ ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩))
  have hlt := sec4F_omega2 (one_lt_omega_of_ord 2) ▸
    hn.one_apply_lt_of_fp h1 hfp.1 hfp.2.1 hfp.2.2
  rw [← sec4F_omega2 omega1_lt_omega2, ← hfp.2.2]
  exact hn.strictMonoOn one_lt_omega1.le
    (((right_le_opow ω₁ one_lt_omega1).trans_lt opow_omega1_lt_sec4F_one_one).trans hlt) hfp.2.1

private lemma opow_omega1_lt_top : (ω₁ : Ordinal.{0}) ^ ω₁ < sec4F (ω_ 2 + 1) 1 :=
  opow_omega1_lt_sec4F_one_one.trans (sec4F_one_one_lt_omega1_one.trans sec4F_omega1_one_lt_top)

/-! ### §4.3 Definition and evaluation of `sec4VeblenPhi` (`𝔉₁`) -/

/-- Bachmann's extended hierarchy `ϕ_η` (`𝔉₁`, `η ≤ sec4F (ω_ 2 + 1) 1`) of class-1 normal
functions (§4.3). -/
noncomputable def sec4VeblenPhi : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun η rec ↦
    if η = 0 then fun x ↦ (ω : Ordinal.{0}) ^ x
    else if hsucc : ∃ η', η = η' + 1 then
      segDeriv ω₁
        (rec hsucc.choose ((lt_add_one hsucc.choose).trans_eq hsucc.choose_spec.symm))
    else if sec4Len η < ω₁ then
      segInter ω₁ fun x : Set.Iio (sec4Len η) ↦
        if hlt : sec4Seq η x.1 < η then rec (sec4Seq η x.1) hlt else fun _ ↦ 0
    else fun x ↦ if hlt : sec4Seq η x < η then rec (sec4Seq η x) hlt 1 else 0

/-- Evaluation of `sec4VeblenPhi 0` (`1)(a)`). -/
@[simp]
lemma sec4VeblenPhi_zero (x : Ordinal.{0}) : sec4VeblenPhi 0 x = (ω : Ordinal.{0}) ^ x := by
  classical
  rw [sec4VeblenPhi, WellFoundedLT.fix_eq, ite_eq_left rfl]

/-- Evaluation of `sec4VeblenPhi` at successor indices (`1)(b)`). -/
lemma sec4VeblenPhi_add_one (η : Ordinal.{0}) :
    sec4VeblenPhi (η + 1) = segDeriv ω₁ (sec4VeblenPhi η) := by
  classical
  have hex : ∃ w, η + 1 = w + 1 := ⟨η, rfl⟩
  rw [sec4VeblenPhi, WellFoundedLT.fix_eq, ite_eq_right (add_pos_of_right zero_lt_one η).ne',
    dite_eq_left hex]; dsimp only; rw [add_one_inj.1 hex.choose_spec.symm]

/-- Evaluation of `sec4VeblenPhi` at second-kind limit indices (`1)(c)`). -/
lemma sec4VeblenPhi_secondKind {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hlen : sec4Len η < ω₁) :
    sec4VeblenPhi η = segInter ω₁ fun x : Set.Iio (sec4Len η) ↦
      sec4VeblenPhi (sec4Seq η x.1) := by
  classical
  have hnot : ¬ ∃ w, η = w + 1 := fun ⟨_, hw⟩ ↦ not_isSuccLimit_of_add_one hw hlim
  rw [sec4VeblenPhi, WellFoundedLT.fix_eq, ite_eq_right hlim.ne_zero, dite_eq_right hnot,
    ite_eq_left hlen]; congr 1; funext x; exact dite_eq_left (sec4Seq_lt hlim hle x.2)

/-- Evaluation of `sec4VeblenPhi` at third-kind limit indices (`1)(d)`). -/
lemma sec4VeblenPhi_thirdKind {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hlen : sec4Len η = ω₁) {x : Ordinal.{0}} (hx : x < ω₁) :
    sec4VeblenPhi η x = sec4VeblenPhi (sec4Seq η x) 1 := by
  classical
  have hnot : ¬ ∃ w, η = w + 1 := fun ⟨_, hw⟩ ↦ not_isSuccLimit_of_add_one hw hlim
  rw [sec4VeblenPhi, WellFoundedLT.fix_eq, ite_eq_right hlim.ne_zero, dite_eq_right hnot,
    ite_eq_right hlen.not_lt]; exact dite_eq_left (sec4Seq_lt hlim hle (hlen ▸ hx))

/-! ### Agreement of `𝔉₁` with Veblen's hierarchy `𝔉₀` up to `ω₁ ^ ω₁ + 1` -/

private lemma notMem_segVal_sec4F_of_lt_F11 {η ζ' : Ordinal.{0}} (hη : η < sec4F 1 1)
    (hζ'1 : 1 ≤ ζ') (hζ'2 : ζ' ≤ ω_ 2 + 1) : η ∉ segVal (ω_ 2) (sec4F ζ') := by
  intro hm; have h1 : η ∈ segVal (ω_ 2) (sec4F 1) := by
    rcases lt_or_ge ζ' (ω_ 2) with hlt | hge
    · exact sec4F_segVal_subset hζ'1 hlt hm
    · obtain ⟨_, hy1, hy2, hye⟩ := mem_segVal_iff.1 ((le_or_gt ζ' (ω_ 2)).elim
        (fun h ↦ le_antisymm h hge ▸ hm)
        fun h ↦ sec4F_segVal_add_one_subset le_rfl (le_antisymm hζ'2 (add_one_le_of_lt h) ▸ hm))
      rw [sec4F_omega2 hy2] at hye
      exact sec4F_segVal_subset hy1 hy2 ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, hye⟩
  obtain ⟨_, hz1, hz2, hze⟩ := mem_segVal_iff.1 h1
  exact hη.not_ge (hze ▸ (sec4F_isNormalClass (by simp : (1 : Ordinal.{0}) ≤ ω_ 2 + 1)
    ).monotoneOn le_rfl hz1 hz2)

private lemma base_omega1_zero' {e q η : Ordinal.{0}} (hq0 : q ≠ 0) (hqω : q < ω₁)
    (h : η = ω₁ ^ e * q) : log ω₁ η = e ∧ η / ω₁ ^ log ω₁ η = q ∧ η % ω₁ ^ log ω₁ η = 0 :=
  (by simpa using h : η = ω₁ ^ e * q + 0) ▸ base_omega1_unique' hq0 hqω (opow_pos e omega1_pos)

private lemma sec4_eq_veblen_aux : ∀ η : Ordinal.{0}, IsSuccLimit η → η ≤ ω₁ ^ ω₁ →
    sec4Len η = veblenLen η ∧ ∀ x, sec4Seq η x = veblenSeq η x := by
  intro η; induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hlim hle; rcases le_or_gt η ω₁ with hω1 | hω1
    · exact ⟨(sec4Len_of_le_omega1 hω1).trans (veblenLen_le_omega1_eq hω1).symm,
        fun x ↦ (sec4Seq_of_le_omega1 hω1 x).trans (veblenSeq_le_omega1_eq hω1 x).symm⟩
    · have htop := hle.trans opow_omega1_lt_top.le
      have hnot : ∀ ζ' ξ', 1 ≤ ζ' → ζ' ≤ ω_ 2 + 1 → 1 ≤ ξ' → ξ' < ω_ 2 → η ≠ sec4F ζ' ξ' :=
        fun _ _ h1 h2 h3 h4 he ↦ notMem_segVal_sec4F_of_lt_F11
          (hle.trans_lt opow_omega1_lt_sec4F_one_one) h1 h2 ⟨_, ⟨h3, h4⟩, he.symm⟩
      have hl := sec4Len_of_omega1_lt hlim hω1 htop; have hs := sec4Seq_of_omega1_lt hlim hω1 htop
      rcases sec4_cases_spec hlim hω1 htop with
        ⟨_, _, ξ₂, _, _, h1ξ₁, hξ₁lt, hξ₂lim, hξ₂lt, hηeq, hξeq, hΦeq⟩ |
        ⟨ξ₀, ξ₁', h1ξ₀, _, h1ξ₁', hξ₁'lt, hηeq, hξeq, hΦeq⟩ |
        ⟨_, ξ₁, _, _, hξ₁lim, hξ₁lt, hηeq, hξeq, hΦeq⟩ | ⟨_, _, _, hηeq, hξeq, hΦeq⟩ |
        ⟨_, _, _, _, hξ''2, hηeq, _, _, _⟩ | ⟨_, _, hηeq, _, _, _⟩ |
        ⟨_, _, hζlim, hζ2, _, hξ''2, hηeq, _, _, _⟩ |
        ⟨ζ, ξ', ρ, hζ2, hξ'lim, hξ'2, _, hρc, hηeq, hξeq, hΦeq⟩
      · obtain ⟨hg, hd, hm⟩ :=
          hηeq ▸ base_omega1_unique' (zero_lt_one.trans_le h1ξ₁).ne' hξ₁lt hξ₂lt
        have hlt2 := hξ₂lt.trans_le ((le_mul_left _ (zero_lt_one.trans_le h1ξ₁)).trans
          (le_self_add.trans_eq hηeq.symm))
        rw [hl, hξeq]; simp_rw [hs, hξeq, hΦeq]; rcases lt_or_ge ξ₂ ω₁ with hω | hω
        · exact ⟨by rw [sec4Len_of_le_omega1 hω.le, veblenLen_alpha hω1 (hm ▸ hξ₂lim.ne_zero)
              (hm ▸ hω), hm], fun x ↦ by rw [sec4Seq_of_le_omega1 hω.le,
              veblenSeq_alpha hω1 (hm ▸ hξ₂lim.ne_zero) (hm ▸ hω), hd, hg]⟩
        · obtain ⟨il, iseq⟩ := ih ξ₂ hlt2 hξ₂lim (hlt2.le.trans hle)
          exact ⟨by rw [il, veblenLen_rec hω1 (hm ▸ hω), hm],
            fun x ↦ by rw [iseq, veblenSeq_rec hω1 (hm ▸ hω), hd, hm, hg]⟩
      · obtain ⟨hg, hd, hm⟩ :=
          base_omega1_zero' (add_pos_of_right zero_lt_one ξ₁').ne' hξ₁'lt hηeq
        rw [hl, hξeq]; simp_rw [hs, hξeq, hΦeq]; rcases eq_or_lt_of_le h1ξ₀ with rfl | h1_lt
        · rw [opow_one]; refine ⟨?_, fun x ↦ ?_⟩ <;> simp only [sec4Len_of_le_omega1 le_rfl,
            sec4Seq_of_le_omega1 le_rfl, veblenLen_delta hω1 hm hd (by rw [hg, zero_add]),
            veblenSeq_delta hω1 hm hd (by rw [hg, zero_add]), hg, opow_zero, one_mul, opow_one]
        · have hpow_lt : ω₁ ^ ξ₀ < η := hηeq ▸ (mul_one _).symm.trans_lt
            ((isNormal_mul_right (opow_pos ξ₀ omega1_pos)).strictMono
              ((lt_add_one (1 : Ordinal.{0})).trans_le (add_le_add h1ξ₁' le_rfl)))
          have hgt : ω₁ < (ω₁ : Ordinal.{0}) ^ ξ₀ :=
            (opow_one ω₁).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega1).2 h1_lt)
          obtain ⟨il, iseq⟩ := ih _ hpow_lt (isSuccLimit_opow_left isSuccLimit_omega1
            (zero_lt_one.trans h1_lt).ne') (hpow_lt.le.trans hle)
          obtain ⟨hg0, hd0, hm0⟩ :=
            base_omega1_zero' one_ne_zero one_lt_omega1 (mul_one (ω₁ ^ ξ₀)).symm
          have hd0' := hd0.trans (zero_add 1).symm
          rcases zero_or_succ_or_isSuccLimit ξ₀ with rfl | ⟨e', he'⟩ | hle'
          · exact absurd h1_lt not_lt_bot
          · rw [succ_eq_add_one] at he'; subst he'; refine ⟨?_, fun x ↦ ?_⟩ <;>
              simp only [il, iseq, veblenLen_delta hgt hm0 hd0' hg0, veblenLen_delta hω1 hm hd hg,
                veblenSeq_delta hgt hm0 hd0' hg0, veblenSeq_delta hω1 hm hd hg, hg0, hg, mul_zero,
                zero_add]
          · refine ⟨?_, fun x ↦ ?_⟩ <;> simp only [il, iseq, veblenLen_gamma hgt hm0 hd0'
              (hg0.symm ▸ hle'), veblenLen_gamma hω1 hm hd (hg.symm ▸ hle'), veblenSeq_gamma hgt
              hm0 hd0' (hg0.symm ▸ hle'), veblenSeq_gamma hω1 hm hd (hg.symm ▸ hle'), hg0, hg,
              mul_zero, zero_add]
      · obtain ⟨hg, hd, hm⟩ := base_omega1_zero' hξ₁lim.ne_zero hξ₁lt hηeq
        exact ⟨by rw [hl, hξeq, sec4Len_of_le_omega1 hξ₁lt.le,
            veblenLen_beta hω1 hm (hd ▸ hξ₁lim), hd], fun x ↦ by rw [hs, hξeq, hΦeq,
            sec4Seq_of_le_omega1 hξ₁lt.le, veblenSeq_beta hω1 hm (hd ▸ hξ₁lim), hg]⟩
      · obtain ⟨hg, hd, hm⟩ :=
          base_omega1_zero' one_ne_zero one_lt_omega1 (hηeq.trans (mul_one _).symm)
        refine ⟨?_, fun x ↦ ?_⟩ <;> simp only [hl, hs, hξeq, hΦeq, sec4Len_of_le_omega1 le_rfl,
          sec4Seq_of_le_omega1 le_rfl, veblenLen_delta hω1 hm (hd.trans (zero_add 1).symm) hg,
          veblenSeq_delta hω1 hm (hd.trans (zero_add 1).symm) hg, hg, mul_zero, zero_add]
      · exact absurd hηeq (hnot _ _ le_add_self (by gcongr) le_add_self hξ''2)
      · exact absurd hηeq (hnot _ _ le_add_self (by gcongr) le_rfl (one_lt_omega_of_ord 2))
      · exact absurd hηeq (hnot _ _ (one_le_iff_pos.2 hζlim.bot_lt) (hζ2.le.trans le_self_add)
          le_add_self hξ''2)
      · rcases eq_or_ne ζ 0 with rfl | hζ0
        · have hρ0 : ρ = 0 := hρc.elim (·.2) fun ⟨μ, hμ1, hμ2, _, hlt, _⟩ ↦
            absurd (((sec4F_isNormalClass (by simp : (1 : Ordinal.{0}) ≤ ω_ 2 + 1)).monotoneOn
              le_rfl hμ1 hμ2).trans_lt (zero_add (1 : Ordinal.{0}) ▸ hlt) |>.trans
              (hle.trans_lt opow_omega1_lt_sec4F_one_one)) (lt_irrefl _)
          subst hρ0; rw [sec4F_zero] at hηeq
          have hξ'_le : ξ' ≤ ω₁ := le_of_not_gt fun hgt ↦
            (hle.trans_lt ((opow_lt_opow_iff_right one_lt_omega1).2 hgt)).ne' hηeq.symm
          obtain ⟨hg, hd, hm⟩ :=
            base_omega1_zero' one_ne_zero one_lt_omega1 (hηeq.trans (mul_one _).symm)
          refine ⟨?_, fun x ↦ ?_⟩ <;> simp only [hl, hs, hξeq, hΦeq, Ordinal.sub_zero,
            sec4Len_of_le_omega1 hξ'_le, sec4Seq_of_le_omega1 hξ'_le, zero_add, sec4F_zero,
            veblenLen_gamma hω1 hm (hd.trans (zero_add 1).symm) (hg ▸ hξ'lim),
            veblenSeq_gamma hω1 hm (hd.trans (zero_add 1).symm) (hg ▸ hξ'lim), hg, mul_zero]
        · exact absurd hηeq (hnot _ _ (one_le_iff_ne_zero.2 hζ0)
            (hζ2.trans le_self_add) (one_le_iff_pos.2 hξ'lim.bot_lt) hξ'2)

/-- Agreement of `sec4Len` with `veblenLen` for all limit ordinals `η ≤ ω₁ ^ ω₁` (§4.3). -/
lemma sec4Len_eq_veblenLen {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hle : η ≤ ω₁ ^ ω₁) :
    sec4Len η = veblenLen η := (sec4_eq_veblen_aux η hlim hle).1

/-- Agreement of `sec4Seq` with `veblenSeq` for all limit ordinals `η ≤ ω₁ ^ ω₁` (§4.3). -/
lemma sec4Seq_eq_veblenSeq {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hle : η ≤ ω₁ ^ ω₁)
    (x : Ordinal.{0}) : sec4Seq η x = veblenSeq η x := (sec4_eq_veblen_aux η hlim hle).2 x

/-- Agreement of `sec4VeblenPhi` (`𝔉₁`) with Veblen's `veblenPhi` (`𝔉₀`) for all
`η ≤ ω₁ ^ ω₁ + 1` and `1 ≤ x < ω₁` (`main.tex:1005–1009`). -/
theorem sec4VeblenPhi_eq_veblenPhi :
    ∀ η ≤ ω₁ ^ ω₁ + 1, ∀ x, 1 ≤ x → x < ω₁ → sec4VeblenPhi η x = veblenPhi η x := by
  intro η; induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hle x hx1 hxω; rcases zero_or_succ_or_isSuccLimit η with rfl | ⟨η', rfl⟩ | hlim
    · rw [sec4VeblenPhi_zero, veblenPhi_zero]
    · rw [succ_eq_add_one] at hle ⊢; have hη' := le_self_add.trans hle
      have hih := ih η' (lt_add_one η') hη'
      have hns := isNormalOn_congr (veblenPhi_normal hη') fun z h1 hω ↦ (hih z h1 hω).symm
      rw [sec4VeblenPhi_add_one, veblenPhi_add_one]
      refine (sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hns).ext_of_segVal_eq
        (sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 (veblenPhi_normal hη'))
        (Set.ext fun y ↦ by
          simp only [mem_segVal_segDeriv_omega1_iff hns,
            mem_segVal_segDeriv_omega1_iff (veblenPhi_normal hη')]
          exact ⟨fun ⟨h1, hω, h⟩ ↦ ⟨h1, hω, (hih y h1 hω).symm.trans h⟩,
            fun ⟨h1, hω, h⟩ ↦ ⟨h1, hω, (hih y h1 hω).trans h⟩⟩) hx1 hxω
    · have hpow : η ≤ ω₁ ^ ω₁ := lt_add_one_iff.1 ((lt_of_le_of_ne hle fun heq ↦
        not_isSuccLimit_succ (ω₁ ^ ω₁) (succ_eq_add_one (ω₁ ^ ω₁) ▸ heq ▸ hlim)))
      have htop := hpow.trans opow_omega1_lt_top.le; have hleq := sec4Len_eq_veblenLen hlim hpow
      rcases (veblenLen_le_omega1 hlim hpow).lt_or_eq with hlen | hlen
      · rw [sec4VeblenPhi_secondKind hlim htop (hleq ▸ hlen), veblenPhi_secondKind hlim hpow hlen]
        have hm : ∀ μ, μ < veblenLen η → ∀ z, 1 ≤ z → z < ω₁ →
            sec4VeblenPhi (sec4Seq η μ) z = veblenPhi (veblenSeq η μ) z := fun μ hμ z h1 hω ↦
          sec4Seq_eq_veblenSeq hlim hpow μ ▸ ih _ (veblenSeq_lt hlim hpow hμ)
            ((veblenSeq_lt hlim hpow hμ).le.trans hle) z h1 hω
        have h1 := isNormalOn_segInter_omega1 (isSuccLimit_sec4Len hlim htop) (hleq ▸ hlen)
          fun μ ↦ isNormalOn_congr (veblenPhi_normal ((veblenSeq_lt hlim hpow
            (hleq ▸ μ.2)).le.trans (hpow.trans le_self_add)))
            fun z h1 hω ↦ (hm μ.1 (hleq ▸ μ.2) z h1 hω).symm
        have h2 := isNormalOn_segInter_omega1 (isSuccLimit_veblenLen hlim hpow) hlen fun μ ↦
          veblenPhi_normal ((veblenSeq_lt hlim hpow μ.2).le.trans (hpow.trans le_self_add))
        refine h1.1.ext_of_segVal_eq h2.1 (by
          rw [h1.2, h2.2]; ext y; simp only [Set.mem_iInter, mem_segVal_iff]
          exact ⟨fun hy ⟨μ, hμ⟩ ↦ let ⟨z, h1, hω, h⟩ := hy ⟨μ, hleq ▸ hμ⟩
              ⟨z, h1, hω, (hm μ hμ z h1 hω).symm.trans h⟩,
            fun hy ⟨μ, hμ⟩ ↦ let ⟨z, h1, hω, h⟩ := hy ⟨μ, hleq ▸ hμ⟩
              ⟨z, h1, hω, (hm μ (hleq ▸ hμ) z h1 hω).trans h⟩⟩) hx1 hxω
      · have hlt := veblenSeq_lt hlim hpow (hlen ▸ hxω)
        rw [sec4VeblenPhi_thirdKind hlim htop (hleq.trans hlen) hxω,
          veblenPhi_thirdKind hlim hpow hlen hxω, sec4Seq_eq_veblenSeq hlim hpow x]
        exact ih _ hlt (hlt.le.trans hle) 1 le_rfl one_lt_omega1

/-! ### Arrow invariants, Proposition 1, and Proposition 2 (§4.3) -/

private lemma segVal_sec4VeblenPhi_secondKind_of {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hlen : sec4Len η < ω₁)
    (hsub : ∀ μ < sec4Len η, IsNormalClass 1 (sec4VeblenPhi (sec4Seq η μ))) :
    segVal ω₁ (sec4VeblenPhi η) =
      ⋂ μ : Set.Iio (sec4Len η), segVal ω₁ (sec4VeblenPhi (sec4Seq η μ.1)) :=
  sec4VeblenPhi_secondKind hlim hle hlen ▸
    (isNormalOn_segInter_omega1 (isSuccLimit_sec4Len hlim hle) hlen fun μ ↦ hsub μ.1 μ.2).2

private lemma sec4Seq_cofinal_le {η a μ : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (ha : a < sec4Len η) (hμ : μ < η) :
    ∃ b, a ≤ b ∧ b < sec4Len η ∧ μ ≤ sec4Seq η b :=
  let ⟨y, hy⟩ := Ordinal.lt_iSup_iff.1 ((sec4Seq_iSup hlim hle).symm ▸ hμ)
  ⟨max a y.1, le_max_left _ _, max_lt ha y.2, hy.le.trans ((le_max_right a y.1).eq_or_lt.elim
    (· ▸ le_rfl) fun h ↦ (sec4Seq_strictMono hlim hle h (max_lt ha y.2)).le)⟩

private lemma arrowRel_seq_pair {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hnorm : ∀ μ < η, IsNormalClass 1 (sec4VeblenPhi μ))
    (hstep : ∀ x < sec4Len η, arrowRel ω₁ sec4VeblenPhi (sec4Seq η x + 1) (sec4Seq η (x + 1))) :
    ∀ a b, a < b → b < sec4Len η → arrowRel ω₁ sec4VeblenPhi (sec4Seq η a) (sec4Seq η b) := by
  intro a b hab hb; induction b using WellFoundedLT.induction generalizing a with
  | ind b ihb =>
    rcases zero_or_succ_or_isSuccLimit b with rfl | ⟨b', rfl⟩ | hb_lim
    · exact absurd hab not_lt_bot
    · rw [succ_eq_add_one] at hab hb ⊢; have hb' := (lt_add_one b').trans hb
      have hs := arrowRel_trans (lt_add_one _) (arrowRel_add_one_iff.2 (sec4VeblenPhi_add_one _ ▸
        segVal_segDeriv_subset_omega1 (hnorm _ (sec4Seq_lt hlim hle hb')))) (hstep b' hb')
      exact (lt_add_one_iff.1 hab).eq_or_lt.elim (· ▸ hs) fun h ↦
        arrowRel_trans (sec4Seq_strictMono hlim hle h hb') (ihb b' (lt_add_one b') a h hb') hs
    · intro μ hμlo hμhi; have hsub := isSuccLimit_sec4Seq_of_limit hlim hle hb_lim hb
      have hinit := sec4_seq_init_seg hlim hle hb_lim hb; rcases hμhi.lt_or_eq with hμlt | rfl
      · obtain ⟨x', hx'⟩ := Ordinal.lt_iSup_iff.1
          ((sec4Seq_limit_eq hlim hle hb_lim hb).symm ▸ hμlt)
        have hc := max_lt (hb_lim.add_one_lt hab) x'.2
        exact ihb _ hc a ((lt_add_one a).trans_le (le_max_left _ _)) (hc.trans hb) μ hμlo
          (hx'.le.trans ((le_max_right (a + 1) x'.1).eq_or_lt.elim (· ▸ le_rfl)
            fun h ↦ (sec4Seq_strictMono hlim hle h (hc.trans hb)).le))
      · intro z hz; rw [segVal_sec4VeblenPhi_secondKind_of hsub.1 hsub.2 (hinit.1.symm ▸
          hb.trans_le (sec4Len_le_omega1 hlim hle)) fun i hi ↦ hnorm _ ((sec4Seq_lt hsub.1 hsub.2
          hi).trans (sec4Seq_lt hlim hle hb))] at hz
        exact hinit.2 a hab ▸ Set.mem_iInter.1 hz ⟨a, hinit.1.symm ▸ hab⟩

private lemma arrowRel_seq_one {ν : Ordinal.{0}} (hlim : IsSuccLimit ν)
    (hle : ν ≤ sec4F (ω_ 2 + 1) 1) (hnorm : ∀ μ < ν, IsNormalClass 1 (sec4VeblenPhi μ))
    (harr : ∀ a b, a < b → b < sec4Len ν →
      arrowRel ω₁ sec4VeblenPhi (sec4Seq ν a) (sec4Seq ν b)) :
    arrowRel ω₁ sec4VeblenPhi (sec4Seq ν 1) ν := by
  intro μ h1μ hμν; rcases hμν.lt_or_eq with hlt | rfl
  · obtain ⟨b, h2b, hb, hμb⟩ := sec4Seq_cofinal_le hlim hle ((natCast_lt_omega0 2).trans_le
      (omega0_le_of_isSuccLimit (isSuccLimit_sec4Len hlim hle))) hlt
    exact harr 1 b (one_lt_two.trans_le h2b) hb μ h1μ hμb
  · rcases (sec4Len_le_omega1 hlim hle).lt_or_eq with hlen | hlen
    · intro z hz; rw [segVal_sec4VeblenPhi_secondKind_of hlim hle hlen fun x hx ↦
        hnorm _ (sec4Seq_lt hlim hle hx)] at hz
      exact Set.mem_iInter.1 hz
        ⟨1, one_lt_omega0.trans_le (omega0_le_of_isSuccLimit (isSuccLimit_sec4Len hlim hle))⟩
    · intro z hz; obtain ⟨w, hw1, hwω, rfl⟩ := mem_segVal_iff.1 hz
      rw [sec4VeblenPhi_thirdKind hlim hle hlen hwω]
      have hm : sec4VeblenPhi (sec4Seq μ w) 1 ∈ segVal ω₁ (sec4VeblenPhi (sec4Seq μ w)) :=
        ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩
      exact hw1.eq_or_lt.elim (· ▸ hm) fun h1w ↦
        (harr 1 w h1w (hlen ▸ hwω)).subset (sec4Seq_strictMono hlim hle h1w (hlen ▸ hwω)) hm

private lemma arrowAbove_aux {η a η' : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (ha : a < sec4Len η) (hlo : sec4Seq η a < η') (hhi : η' < η)
    (hstep : arrowRel ω₁ sec4VeblenPhi (sec4Seq η a + 1) (sec4Seq η (a + 1)))
    (harr : ∀ x y, x < y → y < sec4Len η →
      arrowRel ω₁ sec4VeblenPhi (sec4Seq η x) (sec4Seq η y)) :
    segVal ω₁ (sec4VeblenPhi η') ⊆ segVal ω₁ (sec4VeblenPhi (sec4Seq η a + 1)) := by
  have h1l := isSuccLimit_sec4Len hlim hle
  obtain ⟨b, hab, hb, hη'b⟩ := sec4Seq_cofinal_le hlim hle (h1l.add_one_lt ha) hhi
  have harr' := arrowRel_trans_le hstep (hab.eq_or_lt.elim (· ▸ arrowRel_self _)
    fun h ↦ harr (a + 1) b h hb) (add_one_le_of_lt (sec4Seq_strictMono hlim hle (lt_add_one a)
      (h1l.add_one_lt ha)))
  exact (add_one_le_of_lt hlo).eq_or_lt.elim (· ▸ Subset.rfl) fun h ↦ harr' η' h hη'b

private lemma smallArrow_aux {P : Ordinal.{0} → Prop} (hdown : ∀ {a b}, a < b → P b → P a)
    (htop : ∀ {α}, P α → α ≤ sec4F (ω_ 2 + 1) 1)
    (hsucc : ∀ {α}, P α → arrowRel ω₁ sec4VeblenPhi α (α + 1))
    (hseq1 : ∀ {α}, P α → IsSuccLimit α → arrowRel ω₁ sec4VeblenPhi (sec4Seq α 1) α)
    {k : Ordinal.{0}} (hk2 : k ≤ 2) : ∀ α, P α → k < α → arrowRel ω₁ sec4VeblenPhi k α := by
  intro α; induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hkα; rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨α', rfl⟩ | hlim
    · exact absurd hkα not_lt_bot
    · rw [succ_eq_add_one] at hα hkα ⊢; have hα' := hdown (lt_add_one α') hα
      exact (lt_add_one_iff.1 hkα).eq_or_lt.elim (·.symm ▸ hsucc hα')
        fun h ↦ arrowRel_trans h (ih α' (lt_add_one α') hα' h) (hsucc hα')
    · have hs := sec4Seq_lt hlim (htop hα) (one_lt_omega0.trans_le
        (omega0_le_of_isSuccLimit (isSuccLimit_sec4Len hlim (htop hα))))
      have hk := hk2.trans (two_le_sec4Seq_one hlim (htop hα))
      exact arrowRel_trans_le (hk.eq_or_lt.elim (· ▸ arrowRel_self k)
        fun h ↦ ih _ hs (hdown hs hα) h) (hseq1 hα hlim) hk

private structure Cond12Below (η₀ : Ordinal.{0}) : Prop where
  top : η₀ ≤ sec4F (ω_ 2 + 1) 1
  norm : ∀ η < η₀, IsNormalClass 1 (sec4VeblenPhi η)
  val : ∀ η < η₀, ∀ z ∈ segVal ω₁ (sec4VeblenPhi η), IsSuccLimit z
  step : ∀ η < η₀, IsSuccLimit η → ∀ x < sec4Len η,
    arrowRel ω₁ sec4VeblenPhi (sec4Seq η x + 1) (sec4Seq η (x + 1))

private lemma Cond12Below.seqArrow {η₀ η} (hc : Cond12Below η₀) (hη : η < η₀)
    (hl : IsSuccLimit η) :
    ∀ a b, a < b → b < sec4Len η → arrowRel ω₁ sec4VeblenPhi (sec4Seq η a) (sec4Seq η b) :=
  arrowRel_seq_pair hl (hη.le.trans hc.top) (fun _ hμ ↦ hc.norm _ (hμ.trans hη))
    (hc.step η hη hl)
private lemma Cond12Below.seqOneArrow {η₀ ν} (hc : Cond12Below η₀) (hν : ν < η₀)
    (hl : IsSuccLimit ν) : arrowRel ω₁ sec4VeblenPhi (sec4Seq ν 1) ν :=
  arrowRel_seq_one hl (hν.le.trans hc.top) (fun _ hμ ↦ hc.norm _ (hμ.trans hν))
    (hc.seqArrow hν hl)
private lemma Cond12Below.succArrow {η₀ α} (hc : Cond12Below η₀) (hα : α < η₀) :
    arrowRel ω₁ sec4VeblenPhi α (α + 1) :=
  arrowRel_add_one_iff.2 (sec4VeblenPhi_add_one α ▸ segVal_segDeriv_subset_omega1 (hc.norm α hα))
private lemma Cond12Below.smallArrow {η₀ k} (hc : Cond12Below η₀) (hk2 : k ≤ 2) :
    ∀ α < η₀, k < α → arrowRel ω₁ sec4VeblenPhi k α :=
  smallArrow_aux (fun h hb ↦ h.trans hb) (fun h ↦ h.le.trans hc.top) (fun h ↦ hc.succArrow h)
    (fun h hl ↦ hc.seqOneArrow h hl) hk2
private lemma Cond12Below.seqZeroArrow {η₀ ν} (hc : Cond12Below η₀) (hν : ν < η₀)
    (hl : IsSuccLimit ν) :
    arrowRel ω₁ sec4VeblenPhi (sec4Seq ν 0 + 1) ν ∧ arrowRel ω₁ sec4VeblenPhi (sec4Seq ν 0) ν :=
  let ht := hν.le.trans hc.top
  let hs1 := arrowRel_trans_le (by simpa using hc.step ν hν hl 0 (sec4Len_pos hl ht))
    (hc.seqOneArrow hν hl) (add_one_le_of_lt (sec4Seq_strictMono hl ht zero_lt_one
      (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit (isSuccLimit_sec4Len hl ht)))))
  ⟨hs1, arrowRel_trans (lt_add_one _) (hc.succArrow ((sec4Seq_lt hl ht
    (sec4Len_pos hl ht)).trans hν)) hs1⟩

private lemma sec4_prop1_aux {η₀ : Ordinal.{0}} (hc : Cond12Below η₀)
    {F : Ordinal.{0} → Ordinal.{0}} {α β : Ordinal.{0}} (hα1 : 1 ≤ α) (hαβ : α < β)
    (hF_le : ∀ x, 1 ≤ x → x ≤ β → x ≤ F x) (hF_sm : ∀ ⦃a b⦄, 1 ≤ a → a < b → b ≤ β → F a < F b)
    (hF_step : ∀ ξ, α ≤ ξ → ξ < β → arrowRel ω₁ sec4VeblenPhi (F ξ + 1) (F (ξ + 1)))
    (hF_lim : ∀ ζ, α < ζ → ζ ≤ β → IsSuccLimit ζ → IsSuccLimit (F ζ) ∧
      sec4Len (F ζ) = sec4Len ζ ∧ ∀ x < sec4Len ζ, sec4Seq (F ζ) x = F (sec4Seq ζ x))
    (hαβ_arr : arrowRel ω₁ sec4VeblenPhi α β) (hFβ : F β < η₀) :
    arrowRel ω₁ sec4VeblenPhi (F α) (F β) := by
  have hF_sub : ∀ ζ, α < ζ → ζ ≤ β →
      segVal ω₁ (sec4VeblenPhi (F ζ)) ⊆ segVal ω₁ (sec4VeblenPhi (F α)) := by
    intro ζ hαζ hζβ; induction ζ using WellFoundedLT.induction with
    | ind ζ ih =>
      have hFζ :=
        hζβ.eq_or_lt.elim (· ▸ hFβ) fun h ↦ (hF_sm (hα1.trans hαζ.le) h le_rfl).trans hFβ
      rcases zero_or_succ_or_isSuccLimit ζ with rfl | ⟨ζ', rfl⟩ | hlim
      · exact absurd hαζ not_lt_bot
      · rw [succ_eq_add_one] at hαζ hζβ ⊢; have hαζ' := lt_add_one_iff.1 hαζ
        have hs := (arrowRel_trans (lt_add_one _) (hc.succArrow ((hF_sm (hα1.trans hαζ')
          (lt_add_one ζ') hζβ).trans hFζ)) (hF_step ζ' hαζ' ((lt_add_one ζ').trans_le hζβ))
          ).subset (hF_sm (hα1.trans hαζ') (lt_add_one ζ') hζβ)
        exact hαζ'.eq_or_lt.elim (· ▸ hs)
          fun h ↦ hs.trans (ih ζ' (lt_add_one _) h ((lt_add_one ζ').le.trans hζβ))
      · obtain ⟨hFl, hleq, hseq⟩ := hF_lim ζ hαζ hζβ hlim; have hFζt := hFζ.le.trans hc.top
        have hζ_lt := (hF_le ζ (hα1.trans hαζ.le) hζβ).trans_lt hFζ
        have hζt := hζ_lt.le.trans hc.top
        rcases (sec4Len_le_omega1 hlim hζt).lt_or_eq with hlen | hlen
        · obtain ⟨x₀, hx₀⟩ := Ordinal.lt_iSup_iff.1 ((sec4Seq_iSup hlim hζt).symm ▸ hαζ)
          intro z hz; rw [segVal_sec4VeblenPhi_secondKind_of hFl hFζt (hleq ▸ hlen) fun y hy ↦
            hc.norm _ ((sec4Seq_lt hFl hFζt hy).trans hFζ)] at hz
          exact ih _ (sec4Seq_lt hlim hζt x₀.2) hx₀ ((sec4Seq_lt hlim hζt x₀.2).le.trans hζβ)
            (hseq x₀.1 x₀.2 ▸ Set.mem_iInter.1 hz ⟨x₀.1, lt_of_lt_of_eq x₀.2 hleq.symm⟩)
        · have h1l : 1 < sec4Len ζ := hlen ▸ one_lt_omega1; have hs1 := sec4Seq_lt hlim hζt h1l
          have hsub_s : segVal ω₁ (sec4VeblenPhi (F ζ)) ⊆
              segVal ω₁ (sec4VeblenPhi (F (sec4Seq ζ 1))) := fun z hz ↦ by
            obtain ⟨w, hw1, hwω, rfl⟩ := mem_segVal_iff.1 hz
            rw [sec4VeblenPhi_thirdKind hFl hFζt (hleq.trans hlen) hwω, ← hseq 1 h1l]
            have hm : sec4VeblenPhi (sec4Seq (F ζ) w) 1 ∈
                segVal ω₁ (sec4VeblenPhi (sec4Seq (F ζ) w)) := ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩
            exact hw1.eq_or_lt.elim (· ▸ hm) fun h1w ↦ (hc.seqArrow hFζ hFl 1 w h1w
              ((hleq.trans hlen) ▸ hwω)).subset (sec4Seq_strictMono hFl hFζt h1w
                ((hleq.trans hlen) ▸ hwω)) hm
          refine ((le_or_gt α (sec4Seq ζ 1)).elim id fun hs1_lt ↦ False.elim ?_).eq_or_lt.elim
            (· ▸ hsub_s) fun h ↦ hsub_s.trans (ih _ hs1 h (hs1.le.trans hζβ))
          have hs1_η₀ := hs1.trans hζ_lt
          have hfp := ((mem_segVal_segDeriv_omega1_iff (hc.norm _ hs1_η₀)).1
            (sec4VeblenPhi_add_one _ ▸ arrowAbove_aux hlim hζt h1l hs1_lt hαζ
              (hc.step ζ hζ_lt hlim 1 h1l) (hc.seqArrow hζ_lt hlim)
              ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩)).2.2
          have hico := (hc.norm α (hαζ.trans hζ_lt)).mapsTo le_rfl one_lt_omega1
          exact (((hc.norm α (hαζ.trans hζ_lt)).le_of_segVal_subset (hc.norm ζ hζ_lt)
            (hαβ_arr ζ hαζ hζβ) le_rfl one_lt_omega1).trans_lt (sec4VeblenPhi_thirdKind hlim
            hζt hlen one_lt_omega1 ▸ (hc.norm _ hs1_η₀).one_apply_lt_of_fp
            (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit (hc.val _ hs1_η₀ _
              ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩))) hico.1 hico.2 hfp)).false
  intro μ hμ_lo hμ_hi; let S : Set Ordinal.{0} := {ζ | α ≤ ζ ∧ ζ ≤ β ∧ F ζ ≤ μ}
  have hαS : α ∈ S := ⟨le_rfl, hαβ.le, hμ_lo.le⟩; have hbdd : BddAbove S := ⟨β, fun _ h ↦ h.2.1⟩
  have hαγ := le_csSup hbdd hαS; have hγβ := csSup_le ⟨α, hαS⟩ fun _ h ↦ h.2.1
  have hFγ_le : F (sSup S) ≤ μ := hαγ.eq_or_lt.elim (· ▸ hμ_lo.le) fun hαγ_lt ↦ by
    rcases zero_or_succ_or_isSuccLimit (sSup S) with h0 | ⟨ν, hν⟩ | hlim
    · exact absurd (h0 ▸ hαγ) (not_le.2 (zero_lt_one.trans_le hα1))
    · obtain ⟨ζ, hζS, hνζ⟩ : ∃ ζ ∈ S, ν < ζ := by
        by_contra! hnot; exact (hν ▸ lt_succ ν).not_ge (csSup_le ⟨α, hαS⟩ hnot)
      exact (le_antisymm (hν ▸ succ_le_of_lt hνζ) (le_csSup hbdd hζS)) ▸ hζS.2.2
    · obtain ⟨hFl, hleq, hseq⟩ := hF_lim (sSup S) hαγ_lt hγβ hlim
      have hFγ := hγβ.eq_or_lt.elim (· ▸ hFβ) fun h ↦ (hF_sm (hα1.trans hαγ) h le_rfl).trans hFβ
      have hγt := (hF_le (sSup S) (hα1.trans hαγ) hγβ).trans (hFγ.le.trans hc.top)
      rw [← sec4Seq_iSup hFl (hFγ.le.trans hc.top)]; refine Ordinal.iSup_le fun x ↦ ?_
      have hx := lt_of_lt_of_eq x.2 hleq; rw [hseq x.1 hx]
      obtain ⟨ζ, hζS, hxz⟩ := (lt_csSup_iff hbdd ⟨α, hαS⟩).1 (sec4Seq_lt hlim hγt hx)
      exact (hF_sm (one_le_sec4Seq hlim hγt hx) hxz hζS.2.1).le.trans hζS.2.2
  rcases hFγ_le.eq_or_lt with hFγ_eq | hFγ_lt
  · exact hFγ_eq.symm ▸ hF_sub (sSup S)
      (hαγ.lt_of_ne fun heq ↦ hμ_lo.ne ((congrArg F heq).trans hFγ_eq)) hγβ
  · have hγβ' : sSup S < β := hγβ.lt_of_ne fun heq ↦ hμ_hi.not_gt (heq ▸ hFγ_lt)
    have hμ_lt : μ < F (sSup S + 1) := by
      by_contra! hle1
      exact (lt_add_one (sSup S)).not_ge
        (le_csSup hbdd ⟨hαγ.trans le_self_add, add_one_le_of_lt hγβ', hle1⟩)
    have hsub := (arrowRel_trans (lt_add_one (F (sSup S))) (hc.succArrow ((hF_sm
      (hα1.trans hαγ) hγβ' le_rfl).trans hFβ)) (hF_step (sSup S) hαγ hγβ')) μ hFγ_lt hμ_lt.le
    exact hαγ.eq_or_lt.elim (· ▸ hsub) fun h ↦ hsub.trans (hF_sub (sSup S) h hγβ)

/-- Proposition 1 (`main.tex:1060–1123`): under Conditions `1)` and `2)` below `η₀`, any
segment-normal function `F` on `[1, β]` (`1 ≤ α < β`, `F β < η₀`) satisfying step arrows
`F ξ + 1 → F (ξ + 1)` and matching sequences at limits preserves `α → β` as `F α → F β`. -/
theorem sec4_prop1 {η₀ : Ordinal.{0}} (hη₀ : η₀ ≤ sec4F (ω_ 2 + 1) 1)
    (hnorm : ∀ η < η₀, IsNormalClass 1 (sec4VeblenPhi η))
    (hval : ∀ η < η₀, ∀ z ∈ segVal ω₁ (sec4VeblenPhi η), IsSuccLimit z)
    (hstep : ∀ η < η₀, IsSuccLimit η → ∀ x < sec4Len η,
      arrowRel ω₁ sec4VeblenPhi (sec4Seq η x + 1) (sec4Seq η (x + 1)))
    {F : Ordinal.{0} → Ordinal.{0}} {α β : Ordinal.{0}}
    (hα1 : 1 ≤ α) (hαβ : α < β) (hF_le : ∀ x, 1 ≤ x → x ≤ β → x ≤ F x)
    (hF_sm : ∀ ⦃a b⦄, 1 ≤ a → a < b → b ≤ β → F a < F b)
    (hF_step : ∀ ξ, α ≤ ξ → ξ < β → arrowRel ω₁ sec4VeblenPhi (F ξ + 1) (F (ξ + 1)))
    (hF_lim : ∀ ζ, α < ζ → ζ ≤ β → IsSuccLimit ζ → IsSuccLimit (F ζ) ∧
      sec4Len (F ζ) = sec4Len ζ ∧ ∀ x < sec4Len ζ, sec4Seq (F ζ) x = F (sec4Seq ζ x))
    (hαβ_arr : arrowRel ω₁ sec4VeblenPhi α β) (hFβ : F β < η₀) :
    arrowRel ω₁ sec4VeblenPhi (F α) (F β) :=
  sec4_prop1_aux ⟨hη₀, hnorm, hval, hstep⟩ hα1 hαβ hF_le hF_sm hF_step hF_lim hαβ_arr hFβ

/-- Hausdorff's residue lemma (`main.tex:1147–1158`): every power `ρ ^ ξ` (`1 ≤ ξ`) of an
additive-principal ordinal `ρ` is additive-principal. -/
lemma isPrincipal_add_opow {ρ : Ordinal.{0}} (hρ : IsPrincipal (· + ·) ρ) (ξ : Ordinal.{0}) :
    IsPrincipal (· + ·) (ρ ^ ξ) := Ordinal.isPrincipal_add_opow_of_isPrincipal_add hρ ξ

/-- Proposition 2 (`main.tex:1142–1161`): every ordinal `α` in `segVal (ω_ 2) (sec4F 0)` or
`segVal ω₁ (sec4VeblenPhi 0)` is additive-principal (`β < α → β + α = α ∧ α - β = α`). -/
theorem sec4_prop2 {α β : Ordinal.{0}}
    (hα : α ∈ segVal (ω_ 2) (sec4F 0) ∨ α ∈ segVal ω₁ (sec4VeblenPhi 0))
    (hβα : β < α) : β + α = α ∧ α - β = α := by
  have hp : IsPrincipal (· + ·) α := hα.elim
    (fun ⟨ξ, _, he⟩ ↦ he ▸ sec4F_zero ξ ▸ isPrincipal_add_opow isPrincipal_add_omega1 ξ)
    fun ⟨x, _, he⟩ ↦ he ▸ sec4VeblenPhi_zero x ▸ isPrincipal_add_omega0_opow x
  have hadd := hp.add_eq_right hβα; exact ⟨hadd, (isNormal_add_right β).strictMono.injective
    ((Ordinal.add_sub_cancel_of_le hβα.le).trans hadd.symm)⟩

/-! ### Case-elimination helpers and Proposition 3 (§4.3) -/

private lemma notMem_segVal0_of_base {e q r : Ordinal.{0}} (hq0 : q ≠ 0) (hqω : q < ω₁)
    (hr : r < ω₁ ^ e) (hqr : q ≠ 1 ∨ r ≠ 0) :
    ω₁ ^ e * q + r ∉ segVal (ω_ 2) (sec4F 0) := by
  rintro ⟨k, _, hkeq⟩; rw [sec4F_zero] at hkeq
  obtain ⟨_, hd, hm⟩ := base_omega1_unique' hq0 hqω hr
  obtain ⟨_, hd', hm'⟩ := base_omega1_unique' one_ne_zero one_lt_omega1 (opow_pos k omega1_pos)
  rw [(by simpa using hkeq : (ω₁ : Ordinal.{0}) ^ k * 1 + 0 = ω₁ ^ e * q + r)] at hd' hm'
  exact hqr.elim (fun h ↦ h (hd.symm.trans hd')) fun h ↦ h (hm.symm.trans hm')

private lemma sec4F_notMem_succ_of_not_lim {ζ a : Ordinal.{0}} (hζ : ζ ≤ ω_ 2) (ha1 : 1 ≤ a)
    (ha2 : a < ω_ 2) (hna : ¬ IsSuccLimit a) :
    sec4F ζ a ∉ segVal (ω_ 2) (sec4F (ζ + 1)) := by
  intro hm; have hn := sec4F_isNormalClass (hζ.trans (lt_add_one (ω_ 2)).le)
  have hfp := ((sec4F_apply_eq_self_iff hζ).2 hm).2.2; have hico := hn.mapsTo ha1 ha2
  exact hna (((hn.eq_iff ha1 ha2 hico.1 hico.2).1 hfp.symm) ▸
    sec4F_values_limit (hζ.trans (lt_add_one (ω_ 2)).le) _ ⟨a, ⟨ha1, ha2⟩, rfl⟩)

/-- Lower bound `ω₁ ^ x ≤ sec4F ζ x` for all `ζ ≤ ω_ 2 + 1` and `1 ≤ x < ω_ 2`. -/
lemma sec4F_zero_le {ζ x : Ordinal.{0}} (hζ : ζ ≤ ω_ 2 + 1) (hx1 : 1 ≤ x)
    (hx2 : x < ω_ 2) : ω₁ ^ x ≤ sec4F ζ x := by
  rw [← sec4F_zero]; exact (sec4F_isNormalClass bot_le).le_of_segVal_subset
    (sec4F_isNormalClass hζ) (fun _ hy ↦ sec4F_mem_segVal_zero_of_mem hζ hy) hx1 hx2

/-- Sequence evaluation for limit ordinals in `ω₁`-Cantor normal form `ω₁ ^ ξ₀ * q + r`. -/
lemma sec4_cantor_seq {ξ₀ q r η' : Ordinal.{0}} (h1ξ₀ : 1 ≤ ξ₀) (hq0 : q ≠ 0) (hqω : q < ω₁)
    (hr : r < ω₁ ^ ξ₀) (hqr : q ≠ 1 ∨ r ≠ 0) (hlim : IsSuccLimit η')
    (hη' : η' = ω₁ ^ ξ₀ * q + r) (htop : η' ≤ sec4F (ω_ 2 + 1) 1) :
    (IsSuccLimit r → sec4Len η' = sec4Len r ∧ ∀ x, sec4Seq η' x = ω₁ ^ ξ₀ * q + sec4Seq r x) ∧
    (r = 0 → ∀ c, q = c + 1 → sec4Len η' = sec4Len (ω₁ ^ ξ₀) ∧
      ∀ x, sec4Seq η' x = ω₁ ^ ξ₀ * c + sec4Seq (ω₁ ^ ξ₀) x) ∧
    (r = 0 → IsSuccLimit q → sec4Len η' = sec4Len q ∧
      ∀ x, sec4Seq η' x = ω₁ ^ ξ₀ * sec4Seq q x) := by
  have hpow : (ω₁ : Ordinal.{0}) ≤ ω₁ ^ ξ₀ := by simpa using opow_le_opow_right omega1_pos h1ξ₀
  have hω1 : ω₁ < η' := hpow.trans_lt <| (eq_or_ne q 1).elim
    (fun h ↦ hη'.symm ▸ h.symm ▸ (mul_one (ω₁ ^ ξ₀)).symm ▸ lt_add_of_pos_right _
      (pos_iff_ne_zero.2 (hqr.resolve_left (not_not.2 h))))
    fun h ↦ hη' ▸ ((mul_one (ω₁ ^ ξ₀)).symm.trans_lt ((isNormal_mul_right
      (opow_pos ξ₀ omega1_pos)).strictMono
        ((one_le_iff_ne_zero.2 hq0).lt_of_ne h.symm))).trans_le le_self_add
  have hn0 := hη' ▸ notMem_segVal0_of_base hq0 hqω hr hqr
  obtain ⟨hg, hd, hm⟩ := hη' ▸ base_omega1_unique' hq0 hqω hr
  have hl := sec4Len_of_omega1_lt hlim hω1 htop; have hs := sec4Seq_of_omega1_lt hlim hω1 htop
  have hnoF : ∀ {ζ' ξ' : Ordinal.{0}}, ζ' ≤ ω_ 2 + 1 → 1 ≤ ξ' → ξ' < ω_ 2 → η' = sec4F ζ' ξ' →
      False := fun h1 h2 h3 he ↦ hn0 (sec4F_mem_segVal_zero_of_mem h1 ⟨_, ⟨h2, h3⟩, he.symm⟩)
  rcases sec4_cases_spec hlim hω1 htop with
    ⟨_, _, _, _, _, h1₁, h₁lt, h₂l, h₂lt, hηq, hξq, hΦq⟩ |
    ⟨ξ₀', ξ₁', _, _, _, h₁lt, hηq, hξq, hΦq⟩ | ⟨ξ₀', ξ₁', _, _, h₁l, h₁lt, hηq, hξq, hΦq⟩ |
    ⟨_, _, h2, hηq, _, _⟩ | ⟨ζ', _, _, _, h2, hηq, _, _, _⟩ | ⟨ζ', _, hηq, _, _, _⟩ |
    ⟨ζ, _, _, hζ2, _, h2, hηq, _, _, _⟩ | ⟨ζ, ξ', _, hζ2, hξ'l, hξ'2, _, _, hηq, _, _⟩
  · obtain ⟨hg', hd', hm'⟩ := hηq ▸ base_omega1_unique' (zero_lt_one.trans_le h1₁).ne' h₁lt h₂lt
    rw [hg'.symm.trans hg, hd'.symm.trans hd] at hΦq; rw [hm'.symm.trans hm] at hξq
    exact ⟨fun _ ↦ ⟨by rw [hl, hξq], fun x ↦ by rw [hs, hξq, hΦq]⟩,
      fun h _ _ ↦ absurd (h ▸ hm'.symm.trans hm) h₂l.ne_zero,
      fun h _ ↦ absurd (h ▸ hm'.symm.trans hm) h₂l.ne_zero⟩
  · obtain ⟨hg', hd', hm'⟩ := (by simpa using hηq.symm : ω₁ ^ ξ₀' * (ξ₁' + 1) + 0 = η') ▸
      base_omega1_unique' (add_pos_of_right zero_lt_one ξ₁').ne' h₁lt (opow_pos ξ₀' omega1_pos)
    rw [hg'.symm.trans hg] at hξq; exact ⟨fun h ↦ absurd (hm'.symm.trans hm).symm h.ne_zero,
      fun _ c hc ↦ by rw [hg'.symm.trans hg, add_one_inj.1 (hd'.symm.trans (hd.trans hc))] at hΦq
                      exact ⟨by rw [hl, hξq], fun x ↦ by rw [hs, hξq, hΦq]⟩,
      fun _ h ↦ absurd (hd'.symm.trans hd ▸ h) (not_isSuccLimit_of_add_one rfl)⟩
  · obtain ⟨hg', hd', hm'⟩ := (by simpa using hηq.symm : ω₁ ^ ξ₀' * ξ₁' + 0 = η') ▸
      base_omega1_unique' h₁l.ne_zero h₁lt (opow_pos ξ₀' omega1_pos)
    rw [hg'.symm.trans hg] at hΦq; rw [hd'.symm.trans hd] at hξq
    exact ⟨fun h ↦ absurd (hm'.symm.trans hm).symm h.ne_zero,
      fun _ _ hc ↦ absurd (hc ▸ hd'.symm.trans hd ▸ h₁l) (not_isSuccLimit_of_add_one rfl),
      fun _ _ ↦ ⟨by rw [hl, hξq], fun x ↦ by rw [hs, hξq, hΦq]⟩⟩
  · exact (hn0 ⟨_, ⟨le_add_self, h2⟩, by simpa [sec4F_zero] using hηq.symm⟩).elim
  · exact (hnoF (by gcongr : ζ' + 1 ≤ ω_ 2 + 1) le_add_self h2 hηq).elim
  · exact (hnoF (by gcongr : ζ' + 1 ≤ ω_ 2 + 1) le_rfl (one_lt_omega_of_ord 2) hηq).elim
  · exact (hnoF (hζ2.le.trans (lt_add_one (ω_ 2)).le) le_add_self h2 hηq).elim
  · exact (hnoF (hζ2.trans (lt_add_one (ω_ 2)).le) (one_le_iff_pos.2 hξ'l.bot_lt) hξ'2 hηq).elim

private lemma sec4_succ_F_one_lastIndex {ζ' : Ordinal.{0}} (hζ' : ζ' < ω_ 2) :
    sec4LastIndex (sec4F (ζ' + 1) 1) = ω_ 2 ∧ sec4Arg (sec4F (ζ' + 1) 1) = ζ' + 1 := by
  have hζ'1 := isSuccLimit_omega2.add_one_lt hζ'; rcases eq_or_ne ζ' 0 with rfl | hζ'0
  · have hn : sec4F 1 1 ∉ segVal (ω_ 2) (sec4F (ω_ 2 + 1)) := fun ⟨_, hw, h⟩ ↦
      ((h ▸ (sec4F_isNormalClass le_rfl).monotoneOn le_rfl hw.1 hw.2).trans_lt
        (sec4F_one_one_lt_omega1_one.trans sec4F_omega1_one_lt_top)).false
    have hl := sec4LastIndex_eq_of_spec (lt_add_one (ω_ 2)).le
      ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, by rw [sec4F_omega2 (one_lt_omega_of_ord 2)]⟩
      fun _ h1 h2 ↦ (le_antisymm h2 (add_one_le_of_lt h1)) ▸ hn
    have h0 := sec4F_mem_segVal_zero_of_mem (hζ'1.le.trans (lt_add_one (ω_ 2)).le)
      ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
    rw [zero_add]; exact ⟨hl, sec4Arg_eq_of_eq (by simpa using h0) le_rfl (one_lt_omega_of_ord 2)
      (by rw [hl, sec4F_omega2 (one_lt_omega_of_ord 2)])⟩
  · have h1ζ' := (lt_add_one 1).trans_le (add_le_add (one_le_iff_ne_zero.2 hζ'0) le_rfl)
    simpa [sec4F_omega2 hζ'1] using sec4LastIndex_eq_of_one_lt_arg (le_rfl : (ω_ 2) ≤ ω_ 2)
      h1ζ' hζ'1 (sec4F_notMem_succ_of_not_lim (le_rfl : (ω_ 2) ≤ ω_ 2) h1ζ'.le hζ'1
        (not_isSuccLimit_of_add_one rfl))

private lemma sec4_li_arg_succ {ζ ξ'' : Ordinal.{0}} (hζ : ζ ≤ ω_ 2) (h1 : 1 ≤ ξ'')
    (h2 : ξ'' + 1 < ω_ 2) :
    sec4LastIndex (sec4F ζ (ξ'' + 1)) = ζ ∧ sec4Arg (sec4F ζ (ξ'' + 1)) = ξ'' + 1 :=
  sec4LastIndex_eq_of_one_lt_arg hζ ((lt_add_one 1).trans_le (add_le_add h1 le_rfl)) h2
    (sec4F_notMem_succ_of_not_lim hζ le_add_self h2 (not_isSuccLimit_of_add_one rfl))

/-- Case classification for limit `η ∈ segVal (ω_ 2) (sec4F 0)` (`ω₁ < η ≤ sec4F (ω_ 2 + 1) 1`)
via `sec4LastIndex η` and `sec4Arg η`. -/
lemma sec4_cases_lastIndex_arg {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (h0 : η ∈ segVal (ω_ 2) (sec4F 0)) :
    (∃ ξ'', 1 ≤ ξ'' ∧ ξ'' + 1 < ω_ 2 ∧ sec4LastIndex η = 0 ∧ sec4Arg η = ξ'' + 1 ∧
      sec4Len η = ω₁ ∧ ∀ x, sec4Seq η x = ω₁ ^ ξ'' * (1 + x)) ∨
    (∃ ζ' ξ'', ζ' < ω_ 2 ∧ 1 ≤ ξ'' ∧ ξ'' + 1 < ω_ 2 ∧ sec4LastIndex η = ζ' + 1 ∧
      sec4Arg η = ξ'' + 1 ∧ sec4Len η = ω ∧ sec4Seq η 0 = sec4F ζ' (sec4F (ζ' + 1) ξ'' + 1) ∧
      sec4Seq η 1 = (sec4F ζ')^[2] (sec4F (ζ' + 1) ξ'' + 1)) ∨
    (∃ ζ', ζ' ≤ ω_ 2 ∧ ((ζ' < ω_ 2 ∧ sec4LastIndex η = ω_ 2 ∧ sec4Arg η = ζ' + 1) ∨
        (ζ' = ω_ 2 ∧ sec4LastIndex η = ω_ 2 + 1 ∧ sec4Arg η = 1)) ∧
      sec4Len η = ω ∧ ∀ n : ℕ, sec4Seq η n = (sec4F ζ')^[n + 1] 1) ∨
    (∃ ζ ξ'', IsSuccLimit ζ ∧ ζ < ω_ 2 ∧ 1 ≤ ξ'' ∧ ξ'' + 1 < ω_ 2 ∧ sec4LastIndex η = ζ ∧
      sec4Arg η = ξ'' + 1 ∧ sec4Len η = sec4Len ζ ∧
      ∀ x < sec4Len ζ, sec4Seq η x = sec4F (sec4Seq ζ x) (sec4F ζ ξ'' + 1)) ∨
    (∃ ζ ξ' ρ, ζ ≤ ω_ 2 ∧ IsSuccLimit ξ' ∧ ξ' < ω_ 2 ∧ ρ < ξ' ∧ sec4LastIndex η = ζ ∧
      sec4Arg η = ξ' ∧ sec4Rho η = ρ ∧ sec4Len η = sec4Len (ξ' - ρ) ∧
      ∀ x, sec4Seq η x = sec4F ζ (ρ + sec4Seq (ξ' - ρ) x)) := by
  have hl := sec4Len_of_omega1_lt hlim hω1 hle; have hs := sec4Seq_of_omega1_lt hlim hω1 hle
  rcases sec4_cases_spec hlim hω1 hle with
    ⟨_, _, _, _, _, h1₁, h₁lt, _, h₂lt, hηq, _, _⟩ | ⟨_, ξ₁', _, _, h1', h₁lt, hηq, _, _⟩ |
    ⟨_, _, _, _, h₁l, h₁lt, hηq, _, _⟩ | ⟨ξ'', h1, h2, hηq, hξq, hΦq⟩ |
    ⟨ζ', ξ'', hζ'2, h1, h2, hηq, hξq, hΦn, _⟩ | ⟨ζ', hζ'2, hηq, hξq, hΦn, _⟩ |
    ⟨ζ, ξ'', hζl, hζ2, h1, h2, hηq, hξq, hΦlt, _⟩ |
    ⟨ζ, ξ', ρ, hζ2, hξ'l, hξ'2, hρlt, hρc, hηq, hξq, hΦq⟩
  · exact absurd h0 (hηq ▸ notMem_segVal0_of_base (zero_lt_one.trans_le h1₁).ne' h₁lt h₂lt
      (Or.inr ‹IsSuccLimit _›.ne_zero))
  · exact absurd h0 ((by simpa using hηq : η = _ + 0) ▸ notMem_segVal0_of_base
      (add_pos_of_right zero_lt_one ξ₁').ne' h₁lt (opow_pos _ omega1_pos)
      (Or.inl ((lt_add_one 1).trans_le (add_le_add h1' le_rfl)).ne'))
  · exact absurd h0 ((by simpa using hηq : η = _ + 0) ▸ notMem_segVal0_of_base h₁l.ne_zero h₁lt
      (opow_pos _ omega1_pos) (Or.inl (one_lt_omega0.trans_le
        (omega0_le_of_isSuccLimit h₁l)).ne'))
  · obtain ⟨hli, ha⟩ := sec4_li_arg_succ (omega_pos 2).le h1 h2; rw [sec4F_zero, ← hηq] at hli ha
    exact Or.inl ⟨ξ'', h1, h2, hli, ha, by rw [hl, hξq, sec4Len_of_le_omega1 le_rfl],
      fun x ↦ by rw [hs, hξq, sec4Seq_of_le_omega1 le_rfl, hΦq]⟩
  · obtain ⟨hli, ha⟩ := sec4_li_arg_succ (isSuccLimit_omega2.add_one_lt hζ'2).le h1 h2
    rw [← hηq] at hli ha; exact Or.inr (Or.inl ⟨ζ', ξ'', hζ'2, h1, h2, hli, ha,
      sec4Len_eq_omega_of_xi hlim hω1 hle hξq,
      by rw [← Nat.cast_zero, sec4Seq_of_xi_eq_omega hlim hω1 hle hξq 0]; simpa using hΦn 1,
      by rw [← Nat.cast_one, sec4Seq_of_xi_eq_omega hlim hω1 hle hξq 1]; simpa using hΦn 2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ζ', hζ'2, hζ'2.eq_or_lt.elim
      (fun h ↦ Or.inr ⟨h, (h ▸ hηq) ▸ sec4LastIndex_eq_omega2_add_one⟩)
      (fun h ↦ Or.inl ⟨h, hηq ▸ sec4_succ_F_one_lastIndex h⟩),
      sec4Len_eq_omega_of_xi hlim hω1 hle hξq,
      fun n ↦ by rw [sec4Seq_of_xi_eq_omega hlim hω1 hle hξq n, hΦn (n + 1)]⟩))
  · obtain ⟨hli, ha⟩ := sec4_li_arg_succ hζ2.le h1 h2; rw [← hηq] at hli ha
    have hζt := (sec4F_le_index hζ2).trans (((sec4F_isNormalClass (hζ2.le.trans
      (lt_add_one (ω_ 2)).le)).monotoneOn le_rfl (le_add_self : 1 ≤ ξ'' + 1) h2).trans
        (hηq ▸ hle))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ζ, ξ'', hζl, hζ2, h1, h2, hli, ha, by rw [hl, hξq],
      fun x hx ↦ by rw [hs, hξq, hΦlt _ (sec4Seq_lt hζl hζt hx)]⟩)))
  · obtain ⟨hli, ha, hρ⟩ := sec4_lastIndex_arg_rho_of_gap hζ2
      (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hξ'l)) hξ'2 hηq hρc
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ζ, ξ', ρ, hζ2, hξ'l, hξ'2, hρlt, hli, ha, hρ,
      by rw [hl, hξq], fun x ↦ by rw [hs, hξq, hΦq]⟩)))

/-- Sequence evaluation for `sec4F ζ (ξ'' + 1)` with `ζ < ω_ 2`, `1 ≤ ξ''`, `ξ'' + 1 < ω_ 2`. -/
lemma sec4_F_succ_arg_seq {ζ ξ'' : Ordinal.{0}} (hζ : ζ < ω_ 2) (h1 : 1 ≤ ξ'')
    (h2 : ξ'' + 1 < ω_ 2) (htop : sec4F ζ (ξ'' + 1) ≤ sec4F (ω_ 2 + 1) 1) :
    IsSuccLimit (sec4F ζ (ξ'' + 1)) ∧ (ζ = 0 → sec4Len (ω₁ ^ (ξ'' + 1)) = ω₁ ∧
      ∀ x, sec4Seq (ω₁ ^ (ξ'' + 1)) x = ω₁ ^ ξ'' * (1 + x)) ∧
    (∀ ζ', ζ = ζ' + 1 → sec4Len (sec4F (ζ' + 1) (ξ'' + 1)) = ω ∧
      sec4Seq (sec4F (ζ' + 1) (ξ'' + 1)) 0 = sec4F ζ' (sec4F (ζ' + 1) ξ'' + 1) ∧
      sec4Seq (sec4F (ζ' + 1) (ξ'' + 1)) 1 = (sec4F ζ')^[2] (sec4F (ζ' + 1) ξ'' + 1)) ∧
    (IsSuccLimit ζ → sec4Len (sec4F ζ (ξ'' + 1)) = sec4Len ζ ∧ ∀ x < sec4Len ζ,
      sec4Seq (sec4F ζ (ξ'' + 1)) x = sec4F (sec4Seq ζ x) (sec4F ζ ξ'' + 1)) := by
  have hζl := hζ.le.trans (lt_add_one (ω_ 2)).le
  have hlim := sec4F_values_limit hζl _ ⟨ξ'' + 1, ⟨le_add_self, h2⟩, rfl⟩
  have hpow : (ω₁ : Ordinal.{0}) < ω₁ ^ (ξ'' + 1) := (opow_one ω₁).symm.trans_lt
    ((opow_lt_opow_iff_right one_lt_omega1).2 ((lt_add_one 1).trans_le (add_le_add h1 le_rfl)))
  obtain ⟨hl, ha⟩ := sec4_li_arg_succ hζ.le h1 h2
  rcases sec4_cases_lastIndex_arg hlim (hpow.trans_le (sec4F_zero_le hζl le_add_self h2)) htop
    (sec4F_mem_segVal_zero_of_mem hζl ⟨ξ'' + 1, ⟨le_add_self, h2⟩, rfl⟩) with
    ⟨_, _, _, hhl, hha, hlen, hsx⟩ | ⟨_, _, _, _, _, hhl, hha, hlen, hs0, hs1⟩ |
    ⟨_, _, hidx, _, _⟩ | ⟨_, _, hζ₁l, _, _, _, hhl, hha, hlen, hseq⟩ |
    ⟨_, _, _, _, hξ'l, _, _, _, hha, _, _, _⟩
  · obtain rfl := hl.symm.trans hhl; obtain rfl := add_one_inj.1 (ha.symm.trans hha)
    rw [sec4F_zero] at hlen hsx; exact ⟨hlim, fun _ ↦ ⟨hlen, hsx⟩,
      fun _ h ↦ absurd h.symm (by simp), fun hl ↦ absurd hl not_isSuccLimit_zero⟩
  · obtain rfl := hl.symm.trans hhl; obtain rfl := add_one_inj.1 (ha.symm.trans hha)
    exact ⟨hlim, fun h ↦ absurd h (add_pos_of_right zero_lt_one _).ne',
      fun _ h ↦ add_one_inj.1 h ▸ ⟨hlen, hs0, hs1⟩,
      fun hl ↦ absurd hl (not_isSuccLimit_of_add_one rfl)⟩
  · exact absurd hidx (not_or.2 ⟨fun h ↦ hζ.ne (hl.symm.trans h.2.1),
      fun h ↦ (hζ.trans (lt_add_one (ω_ 2))).ne (hl.symm.trans h.2.1)⟩)
  · obtain rfl := hl.symm.trans hhl; obtain rfl := add_one_inj.1 (ha.symm.trans hha)
    exact ⟨hlim, fun h ↦ absurd h hζ₁l.ne_zero,
      fun _ h ↦ absurd (h ▸ hζ₁l) (not_isSuccLimit_of_add_one rfl), fun _ ↦ ⟨hlen, hseq⟩⟩
  · exact absurd (ha.symm.trans hha ▸ hξ'l) (not_isSuccLimit_of_add_one rfl)

/-- Sequence evaluation for `sec4F (ζ' + 1) 1` with `ζ' ≤ ω_ 2`. -/
lemma sec4_succ_F_one_seq {ζ' : Ordinal.{0}} (hζ' : ζ' ≤ ω_ 2)
    (htop : sec4F (ζ' + 1) 1 ≤ sec4F (ω_ 2 + 1) 1) :
    IsSuccLimit (sec4F (ζ' + 1) 1) ∧ sec4Len (sec4F (ζ' + 1) 1) = ω ∧
      ∀ n : ℕ, sec4Seq (sec4F (ζ' + 1) 1) n = (sec4F ζ')^[n + 1] 1 := by
  have hζ'1 : ζ' + 1 ≤ ω_ 2 + 1 := by gcongr
  have hlim := sec4F_values_limit hζ'1 _ ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
  have h11_le : sec4F 1 1 ≤ sec4F (ζ' + 1) 1 := hζ'.eq_or_lt.elim
    (· ▸ (sec4F_one_one_lt_omega1_one.trans sec4F_omega1_one_lt_top).le) fun h ↦ by
      have h1 := isSuccLimit_omega2.add_one_lt h
      rw [← sec4F_omega2 (one_lt_omega_of_ord 2), ← sec4F_omega2 h1]
      exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).monotoneOn le_rfl le_add_self h1
  have hω1 : ω₁ < sec4F (ζ' + 1) 1 :=
    ((right_le_opow ω₁ one_lt_omega1).trans_lt opow_omega1_lt_sec4F_one_one).trans_le h11_le
  have hidx_eq : (ζ' < ω_ 2 ∧ sec4LastIndex (sec4F (ζ' + 1) 1) = ω_ 2 ∧
      sec4Arg (sec4F (ζ' + 1) 1) = ζ' + 1) ∨ (ζ' = ω_ 2 ∧
      sec4LastIndex (sec4F (ζ' + 1) 1) = ω_ 2 + 1 ∧ sec4Arg (sec4F (ζ' + 1) 1) = 1) :=
    hζ'.eq_or_lt.elim (fun h ↦ Or.inr ⟨h, h ▸ sec4LastIndex_eq_omega2_add_one⟩)
      fun h ↦ Or.inl ⟨h, sec4_succ_F_one_lastIndex h⟩
  have hω2_li := hidx_eq.elim (fun h ↦ h.2.1.ge) fun h ↦ le_self_add.trans h.2.1.ge
  rcases sec4_cases_lastIndex_arg hlim hω1 htop
    (sec4F_mem_segVal_zero_of_mem hζ'1 ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩) with
    ⟨_, _, _, hhl, _⟩ | ⟨_, _, hζ₁2, _, _, hhl, _⟩ | ⟨_, _, hidx, hlen, hsn⟩ |
    ⟨_, _, _, hζ2, _, _, hhl, _⟩ | ⟨_, _, _, _, hξ'l, _, _, _, hha, _⟩
  · exact absurd (hω2_li.trans_eq hhl) (omega_pos 2).not_ge
  · exact absurd (hω2_li.trans_eq hhl) (isSuccLimit_omega2.add_one_lt hζ₁2).not_ge
  · rcases hidx_eq with ⟨_, hl, ha⟩ | ⟨rfl, hl, _⟩
    · refine hidx.elim (fun h ↦ ?_) fun h ↦ absurd (hl.symm.trans h.2.1) (lt_add_one (ω_ 2)).ne
      obtain rfl := add_one_inj.1 (h.2.2.symm.trans ha); exact ⟨hlim, hlen, hsn⟩
    · refine hidx.elim (fun h ↦ absurd (hl.symm.trans h.2.1) (lt_add_one (ω_ 2)).ne') fun h ↦ ?_
      obtain rfl := h.1; exact ⟨hlim, hlen, hsn⟩
  · exact absurd (hω2_li.trans_eq hhl) hζ2.not_ge
  · exact absurd (hha ▸ hξ'l) (hidx_eq.elim
      (fun h ↦ by rw [h.2.2]; exact not_isSuccLimit_of_add_one rfl)
      fun h ↦ by rw [h.2.2]; exact not_isSuccLimit_of_add_one (zero_add 1).symm)

/-- Sequence evaluation for `sec4F ζ (ρ + y)` in Case G. -/
lemma sec4_caseG_seq {ζ y ρ η' : Ordinal.{0}} (hζ : ζ ≤ ω_ 2)
    (hy_lim : IsSuccLimit y) (h1sum : 1 < ρ + y) (hsum2 : ρ + y < ω_ 2)
    (hη' : η' = sec4F ζ (ρ + y)) (hω1 : ω₁ < η') (htop : η' ≤ sec4F (ω_ 2 + 1) 1)
    (hgap : (η' < sec4F (ζ + 1) 1 ∧ ρ = 0) ∨ ∃ μ, 1 ≤ μ ∧ μ < ω_ 2 ∧ ρ = sec4F (ζ + 1) μ ∧
      sec4F (ζ + 1) μ < η' ∧ η' < sec4F (ζ + 1) (μ + 1)) :
    IsSuccLimit η' ∧ sec4Len η' = sec4Len y ∧ ∀ x, sec4Seq η' x = sec4F ζ (ρ + sec4Seq y x) := by
  have hζl := hζ.trans (lt_add_one (ω_ 2)).le
  have hlim := hη' ▸ sec4F_values_limit hζl _ ⟨ρ + y, ⟨h1sum.le, hsum2⟩, rfl⟩
  obtain ⟨hl, ha, hρ⟩ := sec4_lastIndex_arg_rho_of_gap hζ h1sum hsum2 hη' hgap
  have hsuml := isSuccLimit_add ρ hy_lim
  rcases sec4_cases_lastIndex_arg hlim hω1 htop
    (sec4F_mem_segVal_zero_of_mem hζl ⟨ρ + y, ⟨h1sum.le, hsum2⟩, hη'.symm⟩) with
    ⟨_, _, _, _, hha, _⟩ | ⟨_, _, _, _, _, _, hha, _⟩ | ⟨_, _, hidx, _⟩ |
    ⟨_, _, _, _, _, _, _, hha, _⟩ | ⟨_, _, _, _, _, _, _, hhl, hha, hhρ, hlen, hseq⟩
  · exact absurd (ha.symm.trans hha ▸ hsuml) (not_isSuccLimit_of_add_one rfl)
  · exact absurd (ha.symm.trans hha ▸ hsuml) (not_isSuccLimit_of_add_one rfl)
  · exact hidx.elim
      (fun h ↦ absurd (ha.symm.trans h.2.2 ▸ hsuml) (not_isSuccLimit_of_add_one rfl))
      fun h ↦ absurd (ha.symm.trans h.2.2 ▸ hsuml) (not_isSuccLimit_of_add_one (zero_add 1).symm)
  · exact absurd (ha.symm.trans hha ▸ hsuml) (not_isSuccLimit_of_add_one rfl)
  · rw [hha.symm.trans ha, hhρ.symm.trans hρ, Ordinal.add_sub_cancel] at hlen hseq
    exact ⟨hlim, hlen, fun x ↦ (hhl.symm.trans hl) ▸ hseq x⟩

/-- Sequence invariance along `sec4Phi η y` for limit ordinals `y < sec4Xi η`. -/
lemma sec4Phi_limit_seq {η y : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hy_lim : IsSuccLimit y) (hy_lt : y < sec4Xi η) :
    IsSuccLimit (sec4Phi η y) ∧ sec4Len (sec4Phi η y) = sec4Len y ∧
      ∀ x < sec4Len y, sec4Seq (sec4Phi η y) x = sec4Phi η (sec4Seq y x) := by
  have hns := sec4Phi_isNormal_seg hlim hω1 hle
  have hy_lt_η := (hns.2.2.1 (one_lt_omega0.le.trans (omega0_le_of_isSuccLimit hy_lim))
    hy_lt le_rfl).trans_eq hns.1
  have htop := hy_lt_η.le.trans hle
  have h2y := (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hy_lim)).ne'
  let T := IsSuccLimit (sec4Phi η y) ∧ sec4Len (sec4Phi η y) = sec4Len y ∧
    ∀ x < sec4Len y, sec4Seq (sec4Phi η y) x = sec4Phi η (sec4Seq y x)
  let hAdd : ∀ {ξ₀ q : Ordinal.{0}}, 1 ≤ ξ₀ → 1 ≤ q → q < ω₁ → y < ω₁ ^ ξ₀ →
      sec4Phi η = (fun ξ ↦ ω₁ ^ ξ₀ * q + ξ) → T := fun {ξ₀ q} h10 hq1 hqω hy0 hΦ ↦ by
    have hl : IsSuccLimit (sec4Phi η y) := hΦ ▸ isSuccLimit_add _ hy_lim
    have h := (sec4_cantor_seq h10 (zero_lt_one.trans_le hq1).ne' hqω hy0
      (Or.inr hy_lim.ne_zero) hl (by rw [hΦ]) htop).1 hy_lim
    exact ⟨hl, h.1, fun x _ ↦ (h.2 x).trans (by rw [hΦ])⟩
  let hMul : ∀ {ξ₀ : Ordinal.{0}}, 1 ≤ ξ₀ → y < ω₁ → sec4Phi η = (fun ξ ↦ ω₁ ^ ξ₀ * ξ) → T :=
    fun {ξ₀} h10 hyω hΦ ↦ by
      have hl : IsSuccLimit (sec4Phi η y) :=
        hΦ ▸ isSuccLimit_mul_right (opow_pos ξ₀ omega1_pos) hy_lim
      have h := (sec4_cantor_seq h10 hy_lim.ne_zero hyω (opow_pos ξ₀ omega1_pos) (Or.inl h2y)
        hl (by rw [hΦ]; simp) htop).2.2 rfl hy_lim
      exact ⟨hl, h.1, fun x _ ↦ (h.2 x).trans (by rw [hΦ])⟩
  rcases sec4_cases_spec hlim hω1 hle with
    ⟨ξ₀, ξ₁, _, h1ξ₀, _, h1ξ₁, hξ₁lt, _, hξ₂lt, _, hξeq, hΦeq⟩ |
    ⟨ξ₀, ξ₁', h1ξ₀, _, h1ξ₁', hξ₁'lt, _, hξeq, hΦeq⟩ |
    ⟨ξ₀, ξ₁, h1ξ₀, _, _, hξ₁lt, _, hξeq, hΦeq⟩ | ⟨ξ'', h1ξ'', _, _, hξeq, hΦeq⟩ |
    ⟨_, _, _, _, _, _, hξeq, _, _⟩ | ⟨_, _, _, hξeq, _, _⟩ |
    ⟨ζ, ξ'', _, hζ2, h1ξ'', hξ''2, hηeq, hξeq, hΦlt, _⟩ |
    ⟨ζ, ξ', ρ, hζ2, _, hξ'2, hρlt, hρc, _, hξeq, hΦeq⟩
  · exact hAdd h1ξ₀ h1ξ₁ hξ₁lt ((hξeq ▸ hy_lt).trans hξ₂lt) hΦeq
  · exact hAdd h1ξ₀ h1ξ₁' ((lt_add_one ξ₁').trans hξ₁'lt) (hξeq ▸ hy_lt) hΦeq
  · exact hMul h1ξ₀ ((hξeq ▸ hy_lt).trans hξ₁lt) hΦeq
  · exact hMul h1ξ'' (hξeq ▸ hy_lt) hΦeq
  · exact absurd (omega0_le_of_isSuccLimit hy_lim) (hξeq ▸ hy_lt).not_ge
  · exact absurd (omega0_le_of_isSuccLimit hy_lim) (hξeq ▸ hy_lt).not_ge
  · have hyζ : y < ζ := hξeq ▸ hy_lt; have hξ''lt := (lt_add_one ξ'').trans hξ''2
    have hnζ := sec4F_isNormalClass (hζ2.le.trans (lt_add_one (ω_ 2)).le)
    have h := sec4_F_succ_arg_seq (hyζ.trans hζ2) (hnζ.one_le h1ξ'' hξ''lt)
      (isSuccLimit_omega2.add_one_lt (hnζ.lt h1ξ'' hξ''lt)) ((hΦlt y hyζ).symm ▸ htop)
    have hls := h.2.2.2 hy_lim; rw [← hΦlt y hyζ] at hls h
    have hy_top := (hyζ.trans_le (sec4F_le_index hζ2)).le.trans
      ((hnζ.monotoneOn le_rfl (le_add_self : 1 ≤ ξ'' + 1) hξ''2).trans (hηeq ▸ hle))
    exact ⟨h.1, hls.1, fun x hx ↦ by rw [hls.2 x hx, sec4F_fp_of_lt hyζ hζ2 h1ξ'' hξ''lt,
      hΦlt (sec4Seq y x) ((sec4Seq_lt hy_lim hy_top hx).trans hyζ)]⟩
  · have hsum2 : ρ + y < ω_ 2 := (((isNormal_add_right ρ).strictMono (hξeq ▸ hy_lt)).trans_eq
      (Ordinal.add_sub_cancel_of_le hρlt.le)).trans hξ'2
    have h1sum : 1 < ρ + y :=
      (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hy_lim)).trans_le le_add_self
    have hω1' : ω₁ < sec4Phi η y := hΦeq ▸ ((opow_one ω₁).symm.trans_lt
      ((opow_lt_opow_iff_right one_lt_omega1).2 h1sum)).trans_le
        (sec4F_zero_le (hζ2.trans (lt_add_one (ω_ 2)).le) h1sum.le hsum2)
    have h := sec4_caseG_seq hζ2 hy_lim h1sum hsum2 (by rw [hΦeq]) hω1' htop (hρc.elim
      (fun h ↦ Or.inl ⟨hy_lt_η.trans h.1, h.2⟩) fun ⟨μ, h1, h2, hρe, _, hhi⟩ ↦
        Or.inr ⟨μ, h1, h2, hρe, by
          have hfp := ((sec4F_apply_eq_self_iff hζ2).2 ⟨μ, ⟨h1, h2⟩, rfl⟩).2.2
          have hico := (sec4F_isNormalClass (by gcongr : ζ + 1 ≤ ω_ 2 + 1)).mapsTo h1 h2
          rw [hΦeq]; dsimp only; rw [hρe]; nth_rw 1 [← hfp]
          exact (sec4F_isNormalClass (hζ2.trans (lt_add_one (ω_ 2)).le)).strictMonoOn
            hico.1 (hρe ▸ lt_add_of_pos_right _ hy_lim.bot_lt) (hρe ▸ hsum2), hy_lt_η.trans hhi⟩)
    exact ⟨h.1, h.2.1, fun x _ ↦ hΦeq ▸ h.2.2 x⟩

private lemma sec4_prop3_add_mul {η₀ ξ₀ c : Ordinal.{0}} (hc : Cond12Below η₀) (h1ξ₀ : 1 ≤ ξ₀)
    (h1c : 1 ≤ c) (hcω : c + 1 < ω₁) (hlt : ω₁ ^ ξ₀ * (c + 1) < η₀) :
    arrowRel ω₁ sec4VeblenPhi (ω₁ ^ ξ₀ * c + 1) (ω₁ ^ ξ₀ * (c + 1)) := by
  have h1β : 1 < ω₁ ^ ξ₀ :=
    one_lt_omega1.trans_le (by simpa using opow_le_opow_right omega1_pos h1ξ₀)
  have hFβ : ω₁ ^ ξ₀ * c + ω₁ ^ ξ₀ = ω₁ ^ ξ₀ * (c + 1) := (mul_add_one (ω₁ ^ ξ₀) c).symm
  rw [← hFβ]; refine sec4_prop1_aux hc le_rfl h1β
    (fun _ _ _ ↦ le_add_self) (fun _ _ _ hab _ ↦ (isNormal_add_right _).strictMono hab)
    (fun _ _ _ ↦ by rw [add_assoc]; exact arrowRel_self _) (fun ζ _ hζβ hζl ↦ ?_)
    (hc.smallArrow one_le_two _ (lt_of_le_of_lt le_add_self (hFβ ▸ hlt)) h1β) (hFβ ▸ hlt)
  have htop := ((add_le_add le_rfl hζβ).trans_eq hFβ).trans (hlt.le.trans hc.top)
  rcases hζβ.eq_or_lt with rfl | hltβ
  · have hl := mul_add_one (ω₁ ^ ξ₀) c ▸ isSuccLimit_add _
      (isSuccLimit_opow_left isSuccLimit_omega1 (zero_lt_one.trans_le h1ξ₀).ne')
    have h := (sec4_cantor_seq h1ξ₀ (add_pos_of_right zero_lt_one c).ne' hcω
      (opow_pos ξ₀ omega1_pos) (Or.inl ((lt_add_one 1).trans_le (add_le_add h1c le_rfl)).ne')
      hl (by simp) (hFβ ▸ htop)).2.1 rfl c rfl; exact ⟨hFβ ▸ hl, hFβ ▸ h.1, fun x _ ↦ hFβ ▸ h.2 x⟩
  · have hl := isSuccLimit_add (ω₁ ^ ξ₀ * c) hζl
    have h := (sec4_cantor_seq h1ξ₀ (zero_lt_one.trans_le h1c).ne' ((lt_add_one c).trans hcω)
      hltβ (Or.inr hζl.ne_zero) hl rfl htop).1 hζl; exact ⟨hl, h.1, fun x _ ↦ h.2 x⟩

private lemma sec4_prop3_F_step {η₀ : Ordinal.{0}} (hc : Cond12Below η₀) :
    ∀ ζ ≤ ω_ 2, ∀ ξ, 1 ≤ ξ → ξ + 1 < ω_ 2 → sec4F ζ (ξ + 1) < η₀ →
      arrowRel ω₁ sec4VeblenPhi (sec4F ζ ξ + 1) (sec4F ζ (ξ + 1)) := by
  have hjoin : ∀ {w α' a ν : Ordinal.{0}}, α' ≤ ω_ 2 → 1 ≤ a → a < ω_ 2 → IsSuccLimit ν →
      ν < η₀ → sec4Seq ν 0 = sec4F α' a → w + 1 ≤ a →
      arrowRel ω₁ sec4VeblenPhi (w + 1) (sec4Seq ν 0) → arrowRel ω₁ sec4VeblenPhi (w + 1) ν :=
    fun hα' ha1 ha2 hlν hν_lt hs0 hua h1 ↦ arrowRel_trans ((hua.trans (hs0 ▸
      (sec4F_isNormalClass (hα'.trans (lt_add_one (ω_ 2)).le)).le_apply ha1 ha2)).lt_of_ne
        fun h ↦ not_isSuccLimit_of_add_one h.symm (hs0 ▸ sec4F_values_limit (hα'.trans
          (lt_add_one (ω_ 2)).le) _ ⟨_, ⟨ha1, ha2⟩, rfl⟩)) h1 (hc.seqZeroArrow hν_lt hlν).2
  intro ζ; induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    intro hζ2 ξ hξ1 hξ2 hlt; rcases zero_or_succ_or_isSuccLimit ζ with rfl | ⟨ζ', rfl⟩ | hζlim
    · simp only [sec4F_zero] at hlt ⊢; have h2ω := (natCast_lt_omega0 2).trans omega_lt_omega1
      have h1 : arrowRel ω₁ sec4VeblenPhi (ω₁ ^ ξ + 1) (ω₁ ^ ξ * 2) := by
        simpa [mul_one, one_add_one_eq_two] using sec4_prop3_add_mul hc hξ1 (c := 1) le_rfl
          (by simpa [one_add_one_eq_two] using h2ω)
          (by simpa [one_add_one_eq_two] using ((opow_add_one ω₁ ξ ▸ (isNormal_mul_right
            (opow_pos ξ omega1_pos)).strictMono h2ω).trans hlt))
      obtain ⟨hlp, h0p, _⟩ := sec4_F_succ_arg_seq (omega_pos 2) hξ1 hξ2
        (by simpa [sec4F_zero] using hlt.le.trans hc.top)
      have hlt2 : ω₁ ^ ξ + 1 < ω₁ ^ ξ * 2 := by
        rw [← one_add_one_eq_two, mul_add_one, mul_one]; exact (add_lt_add_iff_left _).2
          (one_lt_omega1.trans_le (by simpa using opow_le_opow_right omega1_pos hξ1))
      exact arrowRel_trans hlt2 h1 (((by simpa [one_add_one_eq_two] using (h0p rfl).2 1) :
        sec4Seq (ω₁ ^ (ξ + 1)) 1 = ω₁ ^ ξ * 2) ▸
          hc.seqOneArrow hlt (by simpa [sec4F_zero] using hlp))
    · rw [succ_eq_add_one] at hζ2 hlt ⊢; have hζ' := (lt_add_one ζ').trans_le hζ2
      obtain ⟨hlν, _, hsp, _⟩ := sec4_F_succ_arg_seq (isSuccLimit_omega2.add_one_lt hζ')
        hξ1 hξ2 (hlt.le.trans hc.top); obtain ⟨_, hs0, _⟩ := hsp ζ' rfl
      have hns := sec4F_isNormalClass (hζ2.trans (lt_add_one (ω_ 2)).le)
      have ha2 := isSuccLimit_omega2.add_one_lt (hns.lt hξ1 ((lt_add_one ξ).trans hξ2))
      exact hjoin hζ'.le le_add_self ha2 hlν hlt hs0 le_rfl (by
        rw [hs0]; nth_rw 1 [← ((sec4F_apply_eq_self_iff hζ'.le).2
          ⟨ξ, ⟨hξ1, (lt_add_one ξ).trans hξ2⟩, rfl⟩).2.2]
        exact ih ζ' (lt_add_one _) hζ'.le _ (hns.one_le hξ1 ((lt_add_one ξ).trans hξ2)) ha2
          (hs0 ▸ (sec4Seq_lt hlν (hlt.le.trans hc.top)
            (sec4Len_pos hlν (hlt.le.trans hc.top))).trans hlt))
    · rcases hζ2.eq_or_lt with rfl | hζ_lt2
      · have hξ_lt2 := (lt_add_one ξ).trans hξ2; rw [sec4F_omega2 hξ2] at hlt ⊢
        rw [sec4F_omega2 hξ_lt2]
        obtain ⟨hlν, _, hsn⟩ := sec4_succ_F_one_seq hξ_lt2.le (hlt.le.trans hc.top)
        rw [← (by simpa using hsn 0 : sec4Seq (sec4F (ξ + 1) 1) 0 = sec4F ξ 1)]
        exact (hc.seqZeroArrow hlt hlν).1
      · have hnζ := sec4F_isNormalClass (hζ_lt2.le.trans (lt_add_one (ω_ 2)).le)
        have hδ2 := isSuccLimit_omega2.add_one_lt (hnζ.lt hξ1 ((lt_add_one ξ).trans hξ2))
        obtain ⟨hlν, _, _, hlp⟩ := sec4_F_succ_arg_seq hζ_lt2 hξ1 hξ2 (hlt.le.trans hc.top)
        obtain ⟨hlen_ν, hseq_ν⟩ := hlp hζlim
        have hζt : ζ ≤ sec4F (ω_ 2 + 1) 1 := (sec4F_le_index hζ_lt2).trans
          ((hnζ.monotoneOn le_rfl (le_add_self : 1 ≤ ξ + 1) hξ2).trans (hlt.le.trans hc.top))
        have h0l := sec4Len_pos hζlim hζt; have hζ₀ := sec4Seq_lt hζlim hζt h0l
        have hs0 := hseq_ν 0 h0l
        refine hjoin (hζ₀.le.trans hζ_lt2.le) le_add_self hδ2 hlν hlt hs0 le_rfl ?_
        rw [hs0]; nth_rw 1 [← sec4F_fp_of_lt hζ₀ hζ_lt2 hξ1 ((lt_add_one ξ).trans hξ2)]
        exact ih _ hζ₀ (hζ₀.le.trans hζ_lt2.le) _
          (hnζ.one_le hξ1 ((lt_add_one ξ).trans hξ2)) hδ2
          (hs0 ▸ (sec4Seq_lt hlν (hlt.le.trans hc.top) (hlen_ν ▸ h0l)).trans hlt)

private lemma sec4_prop3_iter {η₀ ζ' a B : Ordinal.{0}} (hc : Cond12Below η₀) (hζ' : ζ' ≤ ω_ 2)
    (hsm : StrictMono (fun k : ℕ ↦ (sec4F ζ')^[k] (a + 1)))
    (hlt_B : ∀ n : ℕ, 1 ≤ n → (sec4F ζ')^[n] (a + 1) < B)
    (hgap : ∀ u, a < u → u < B → (a = 0 ∧ u < sec4F (ζ' + 1) 1) ∨
      ∃ ξ'', 1 ≤ ξ'' ∧ ξ'' + 1 < ω_ 2 ∧ a = sec4F (ζ' + 1) ξ'' ∧
        a < u ∧ u < sec4F (ζ' + 1) (ξ'' + 1)) (hB : B ≤ sec4F (ω_ 2 + 1) 1) :
    ∀ n : ℕ, 1 ≤ n → (sec4F ζ')^[n + 1] (a + 1) < η₀ →
      arrowRel ω₁ sec4VeblenPhi ((sec4F ζ')^[n] (a + 1) + 1) ((sec4F ζ')^[n + 1] (a + 1)) := by
  let F : Ordinal.{0} → Ordinal.{0} := fun u ↦ sec4F ζ' (a + u)
  have hζ'_le := hζ'.trans (lt_add_one (ω_ 2)).le; have hnorm := sec4F_isNormalClass hζ'_le
  have hB2 := hB.trans_lt ((sec4F_isNormalClass le_rfl).lt le_rfl (one_lt_omega_of_ord 2))
  have hm_mem : ∀ m : ℕ, (sec4F ζ')^[m + 1] (a + 1) ∈ segVal (ω_ 2) (sec4F 0) :=
    fun m ↦ Function.iterate_succ_apply' _ _ _ ▸ sec4F_mem_segVal_zero_of_mem hζ'_le ⟨_,
      ⟨le_add_self.trans (hsm.monotone (Nat.zero_le m)),
        ((hsm (Nat.lt_succ_self m)).trans (hlt_B (m + 1) (Nat.succ_pos m))).trans hB2⟩, rfl⟩
  have hiter : ∀ k : ℕ, 1 ≤ k → F ((sec4F ζ')^[k] (a + 1)) = (sec4F ζ')^[k + 1] (a + 1) :=
    fun k hk ↦ let ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk); hm ▸ by
      dsimp only [F]; rw [(sec4_prop2 (Or.inl (hm_mem m)) ((lt_add_one a).trans
        (hsm (Nat.succ_pos m)))).1, ← Function.iterate_succ_apply' (sec4F ζ') (m + 1)]
  have hstep_gen : ∀ n : ℕ, 1 ≤ n → ∀ u, 1 ≤ u → u < (sec4F ζ')^[n] (a + 1) →
      (sec4F ζ')^[n + 1] (a + 1) < η₀ →
      arrowRel ω₁ sec4VeblenPhi (u + 1) ((sec4F ζ')^[n] (a + 1)) →
      arrowRel ω₁ sec4VeblenPhi (F u + 1) ((sec4F ζ')^[n + 1] (a + 1)) := by
    intro n hn1 u hu1 huβ hlt_next harr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn1)
    set β := (sec4F ζ')^[m + 1] (a + 1); have hβ2 := (hlt_B (m + 1) (Nat.succ_pos m)).trans hB2
    have hFβ : F β < η₀ := (hiter (m + 1) (Nat.succ_pos m)).symm ▸ hlt_next
    have hβ_lim : IsSuccLimit β := by
      simpa only [β, Function.iterate_succ_apply'] using
        sec4F_values_limit hζ'_le _ ⟨_, ⟨le_add_self.trans (hsm.monotone (Nat.zero_le m)),
          (hsm (Nat.lt_succ_self m)).trans hβ2⟩, rfl⟩
    have haβ := (sec4_prop2 (Or.inl (hm_mem m)) ((lt_add_one a).trans (hsm (Nat.succ_pos m)))).1
    have hsum2 : ∀ {x}, x ≤ β → a + x < ω_ 2 :=
      fun h ↦ ((add_le_add le_rfl h).trans_eq haβ).trans_lt hβ2
    have hF_sm : ∀ ⦃x y⦄, 1 ≤ x → x < y → y ≤ β → F x < F y := fun x y hx1 hxy hyβ ↦
      hnorm.strictMonoOn (hx1.trans le_add_self) ((add_lt_add_iff_left a).2 hxy) (hsum2 hyβ)
    have hF_step : ∀ ξ, 1 ≤ ξ → ξ < β → arrowRel ω₁ sec4VeblenPhi (F ξ + 1) (F (ξ + 1)) := by
      intro ξ hξ1 hξβ; have hξ1_lt := hβ_lim.add_one_lt hξβ; dsimp only [F]; rw [← add_assoc]
      exact sec4_prop3_F_step hc ζ' hζ' (a + ξ) (hξ1.trans le_add_self)
        (add_assoc a ξ 1 ▸ hsum2 hξ1_lt.le) (by simpa [F, add_assoc] using
          (hF_sm (hξ1.trans le_self_add) hξ1_lt le_rfl).trans hFβ)
    have hu1_lt := hβ_lim.add_one_lt huβ
    have h2 := sec4_prop1_aux hc (hu1.trans le_self_add) hu1_lt
      (fun x hx1 hxβ ↦ le_add_self.trans (hnorm.le_apply (hx1.trans le_add_self) (hsum2 hxβ)))
      hF_sm (fun ξ h1ξ hξβ ↦ hF_step ξ (hu1.trans (le_self_add.trans h1ξ)) hξβ)
      (fun z huz hzβ hzlim ↦ by
        have hz1 := (hu1.trans_lt (lt_add_one u)).trans huz
        have h1s : 1 < a + z := hz1.trans_le le_add_self
        have hFz_B : F z < B := ((hzβ.eq_or_lt.elim (· ▸ le_rfl) fun h ↦
          (hF_sm hz1.le h le_rfl).le).trans_eq (hiter (m + 1) (Nat.succ_pos m))).trans_lt
            (hlt_B (m + 2) (Nat.succ_pos _))
        have hω1z : ω₁ < F z := ((opow_one ω₁).symm.trans_lt ((opow_lt_opow_iff_right
          one_lt_omega1).2 h1s)).trans_le (sec4F_zero_le hζ'_le h1s.le (hsum2 hzβ))
        have hs := sec4_caseG_seq hζ' hzlim h1s (hsum2 hzβ) rfl hω1z (hFz_B.le.trans hB)
          ((hgap (F z) ((lt_add_of_pos_right a (zero_lt_one.trans hz1)).trans_le
            (hnorm.le_apply h1s.le (hsum2 hzβ))) hFz_B).elim (fun h ↦ Or.inl ⟨h.2, h.1⟩)
            fun ⟨ξ'', h1, h2, h3, h4, h5⟩ ↦ Or.inr ⟨ξ'', h1, (lt_add_one _).trans h2, h3,
              h3 ▸ h4, h5⟩)
        exact ⟨hs.1, hs.2.1, fun x _ ↦ hs.2.2 x⟩) harr hFβ
    rw [← hiter (m + 1) (Nat.succ_pos m)]
    exact (add_one_le_of_lt (hF_sm hu1 (lt_add_one u) hu1_lt.le)).eq_or_lt.elim
      (· ▸ h2) fun h ↦ arrowRel_trans h (hF_step u hu1 huβ) h2
  intro n; induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hlt_next; rcases m with _ | k
    · have h2_lt : (2 : Ordinal.{0}) < (sec4F ζ')^[1] (a + 1) :=
        ((natCast_lt_omega0 2).trans omega_lt_omega1).trans_le (Function.iterate_one _ ▸
          (by simpa using opow_le_opow_right omega1_pos (le_add_self : 1 ≤ a + 1) :
            ω₁ ≤ ω₁ ^ (a + 1)).trans (sec4F_zero_le hζ'_le le_add_self
              (((hsm (Nat.lt_succ_self 0)).trans (hlt_B 1 le_rfl)).trans hB2)))
      rw [show (sec4F ζ')^[1] (a + 1) = F 1 by simp [F]]; exact hstep_gen 1 le_rfl 1 le_rfl
        (one_lt_two.trans h2_lt) hlt_next ((one_add_one_eq_two : (1 : Ordinal.{0}) + 1 = 2).symm ▸
        hc.smallArrow le_rfl _ (hlt_next.trans' (hsm (Nat.lt_succ_self 1))) h2_lt)
    · exact (hiter (k + 1) (Nat.succ_pos k)).symm ▸ hstep_gen (k + 2) (Nat.succ_pos _) _
        (le_add_self.trans (hsm.monotone (Nat.zero_le _))) (hsm (Nat.lt_succ_self (k + 1)))
        hlt_next (ih (Nat.succ_pos k) ((hsm (Nat.lt_succ_self (k + 2))).trans hlt_next))

private lemma sec4_prop3_aux {η₀ : Ordinal.{0}} (hc : Cond12Below η₀) {η : Ordinal.{0}}
    (hlim : IsSuccLimit η) (hω1 : ω₁ < η) (hle : η ≤ sec4F (ω_ 2 + 1) 1) {ξ : Ordinal.{0}}
    (hξ1 : 1 ≤ ξ) (hξ_lt : ξ < sec4Xi η) (hΦ_lt : sec4Phi η (ξ + 1) < η₀) :
    arrowRel ω₁ sec4VeblenPhi (sec4Phi η ξ + 1) (sec4Phi η (ξ + 1)) := by
  rcases sec4_cases_spec hlim hω1 hle with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hΦeq⟩ | ⟨_, _, _, _, _, _, _, _, hΦeq⟩ |
    ⟨ξ₀, ξ₁, h1ξ₀, _, _, hξ₁lt, _, hξeq, hΦeq⟩ | ⟨ξ'', h1ξ'', _, _, hξeq, hΦeq⟩ |
    ⟨ζ', ξ'', hζ'2, h1ξ'', hξ''2, hηeq, hξeq, hΦnat, _⟩ | ⟨ζ', hζ'2, hηeq, hξeq, hΦnat, _⟩ |
    ⟨ζ, ξ'', hζlim, hζ2, h1ξ'', hξ''2, _, hξeq, hΦlt, _⟩ |
    ⟨ζ, ξ', ρ, hζ2, hξ'lim, hξ'2, hρlt, _, _, hξeq, hΦeq⟩
  · rw [hΦeq]; dsimp only; rw [add_assoc]; exact arrowRel_self _
  · rw [hΦeq]; dsimp only; rw [add_assoc]; exact arrowRel_self _
  · rw [hΦeq]; exact sec4_prop3_add_mul hc h1ξ₀ hξ1
      ((‹IsSuccLimit ξ₁›.add_one_lt (hξeq ▸ hξ_lt)).trans hξ₁lt) (by simpa [hΦeq] using hΦ_lt)
  · rw [hΦeq]; exact sec4_prop3_add_mul hc h1ξ'' hξ1
      (isSuccLimit_omega1.add_one_lt (hξeq ▸ hξ_lt)) (by simpa [hΦeq] using hΦ_lt)
  · obtain ⟨n, rfl⟩ := lt_omega0.1 (hξeq ▸ hξ_lt); have hn1 : 1 ≤ n := by exact_mod_cast hξ1
    have h1 : (n : Ordinal.{0}) + 1 = (n + 1 : ℕ) := by norm_cast
    rw [h1, hΦnat (n + 1)] at hΦ_lt; rw [hΦnat n, h1, hΦnat (n + 1)]
    obtain ⟨hsup, hsm⟩ := sec4F_add_one_apply_add_one hζ'2.le h1ξ'' hξ''2
    exact sec4_prop3_iter hc hζ'2.le hsm (fun k _ ↦ (hsm (Nat.lt_succ_self k)).trans_le
      (hsup ▸ Ordinal.le_iSup _ (k + 1)))
      (fun _ _ hhi ↦ Or.inr ⟨ξ'', h1ξ'', hξ''2, rfl, ‹_›, hhi⟩) (hηeq ▸ hle) n hn1 hΦ_lt
  · obtain ⟨n, rfl⟩ := lt_omega0.1 (hξeq ▸ hξ_lt); have hn1 : 1 ≤ n := by exact_mod_cast hξ1
    have h1 : (n : Ordinal.{0}) + 1 = (n + 1 : ℕ) := by norm_cast
    rw [h1, hΦnat (n + 1)] at hΦ_lt; rw [hΦnat n, h1, hΦnat (n + 1)]
    obtain ⟨hsup, hsm⟩ := sec4F_add_one_apply_one hζ'2
    simpa only [zero_add] using sec4_prop3_iter hc hζ'2 (a := 0) (B := sec4F (ζ' + 1) 1)
      (by simpa only [zero_add] using hsm) (fun k _ ↦ by
        rw [zero_add]; exact (hsm (Nat.lt_succ_self k)).trans_le
          (hsup ▸ Ordinal.le_iSup _ (k + 1))) (fun _ _ hhi ↦ Or.inl ⟨rfl, hhi⟩) (hηeq ▸ hle)
      n hn1 (by simpa only [zero_add] using hΦ_lt)
  · have hξ_lt_ζ : ξ < ζ := hξeq ▸ hξ_lt; have hξ1_lt := hζlim.add_one_lt hξ_lt_ζ
    have hν_lt : sec4F (ξ + 1) (sec4F ζ ξ'' + 1) < η₀ := by rwa [← hΦlt (ξ + 1) hξ1_lt]
    rw [hΦlt ξ hξ_lt_ζ, hΦlt (ξ + 1) hξ1_lt]
    have hnζ := sec4F_isNormalClass (hζ2.le.trans (lt_add_one (ω_ 2)).le)
    obtain ⟨hlim_ν, _, hp, _⟩ := sec4_F_succ_arg_seq (hξ1_lt.trans hζ2)
      (hnζ.one_le h1ξ'' ((lt_add_one ξ'').trans hξ''2)) (isSuccLimit_omega2.add_one_lt
      (hnζ.lt h1ξ'' ((lt_add_one ξ'').trans hξ''2))) (hν_lt.le.trans hc.top)
    obtain ⟨_, hs0, _⟩ := hp ξ rfl
    rw [sec4F_fp_of_lt hξ1_lt hζ2 h1ξ'' ((lt_add_one ξ'').trans hξ''2)] at hs0
    rw [← hs0]; exact (hc.seqZeroArrow hν_lt hlim_ν).1
  · rw [hΦeq]; dsimp only; rw [← add_assoc]
    have hsum_lt := ((isNormal_add_right ρ).strictMono
      ((isSuccLimit_sub hξ'lim.isSuccPrelimit hρlt).add_one_lt (hξeq ▸ hξ_lt))).trans_eq
        (Ordinal.add_sub_cancel_of_le hρlt.le)
    exact sec4_prop3_F_step hc ζ hζ2 (ρ + ξ) (hξ1.trans le_add_self)
      ((add_assoc ρ ξ 1 ▸ hsum_lt).trans hξ'2) (by simpa [hΦeq, add_assoc] using hΦ_lt)

/-- Proposition 3 (`main.tex:1163–1286`): under Conditions `1)` and `2)` below `η₀`,
`sec4Phi η ξ + 1 → sec4Phi η (ξ + 1)` for all `1 ≤ ξ < sec4Xi η` with `sec4Phi η (ξ + 1) < η₀`. -/
theorem sec4_prop3 {η₀ : Ordinal.{0}} (hη₀ : η₀ ≤ sec4F (ω_ 2 + 1) 1)
    (hnorm : ∀ η < η₀, IsNormalClass 1 (sec4VeblenPhi η))
    (hval : ∀ η < η₀, ∀ z ∈ segVal ω₁ (sec4VeblenPhi η), IsSuccLimit z)
    (hstep : ∀ η < η₀, IsSuccLimit η → ∀ x < sec4Len η,
      arrowRel ω₁ sec4VeblenPhi (sec4Seq η x + 1) (sec4Seq η (x + 1)))
    {η ξ : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hξ1 : 1 ≤ ξ) (hξ_lt : ξ < sec4Xi η)
    (hΦ_lt : sec4Phi η (ξ + 1) < η₀) :
    arrowRel ω₁ sec4VeblenPhi (sec4Phi η ξ + 1) (sec4Phi η (ξ + 1)) :=
  sec4_prop3_aux ⟨hη₀, hnorm, hval, hstep⟩ hlim hω1 hle hξ1 hξ_lt hΦ_lt

/-! ### Existence and Properties 1)–2) of `𝔉₁` (`sec4VeblenPhi`) up to `sec4F (ω_ 2 + 1) 1` -/

private lemma sec4VeblenPhi_hcond_of {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1)
    (hstep : ∀ x < sec4Len η, arrowRel ω₁ sec4VeblenPhi (sec4Seq η x + 1) (sec4Seq η (x + 1)))
    (harrow : ∀ a b, a < b → b < sec4Len η →
      arrowRel ω₁ sec4VeblenPhi (sec4Seq η a) (sec4Seq η b)) :
    ∀ μ, 1 ≤ μ → μ < sec4Len η → segVal ω₁ (sec4VeblenPhi (sec4Seq η μ)) ⊆
      ⋂ ν < μ, segVal ω₁ (segDeriv ω₁ (sec4VeblenPhi (sec4Seq η ν))) := by
  intro μ _ hμ z hz; simp only [Set.mem_iInter]; intro ν hνμ; have hν1 := add_one_le_of_lt hνμ
  have hz1 : z ∈ segVal ω₁ (sec4VeblenPhi (sec4Seq η (ν + 1))) := hν1.eq_or_lt.elim
    (· ▸ hz) fun h ↦ (harrow (ν + 1) μ h hμ).subset (sec4Seq_strictMono hlim hle h hμ) hz
  rw [← sec4VeblenPhi_add_one (sec4Seq η ν)]
  exact (add_one_le_of_lt (sec4Seq_strictMono hlim hle (lt_add_one ν)
    (hν1.trans_lt hμ))).eq_or_lt.elim (· ▸ hz1) fun h ↦ (hstep ν (hνμ.trans hμ)).subset h hz1

private lemma sec4VeblenPhi_cond12 :
    ∀ η : Ordinal.{0}, η ≤ sec4F (ω_ 2 + 1) 1 → IsNormalClass 1 (sec4VeblenPhi η) ∧
      (∀ z ∈ segVal ω₁ (sec4VeblenPhi η), IsSuccLimit z) ∧
      (IsSuccLimit η → ∀ x < sec4Len η,
        arrowRel ω₁ sec4VeblenPhi (sec4Seq η x + 1) (sec4Seq η (x + 1))) ∧
      (IsSuccLimit η → ∀ a b, a < b → b < sec4Len η →
        arrowRel ω₁ sec4VeblenPhi (sec4Seq η a) (sec4Seq η b)) := by
  intro η; induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hle; rcases zero_or_succ_or_isSuccLimit η with rfl | ⟨η', rfl⟩ | hlim
    · have hop := isNormalOn_opow_of_ord (aleph0_le_aleph 1) one_lt_omega0 (by simp)
      rw [ord_aleph] at hop; exact ⟨isNormalOn_congr hop fun x _ _ ↦ (sec4VeblenPhi_zero x).symm,
        fun _ ⟨x, hx, he⟩ ↦ he ▸ sec4VeblenPhi_zero x ▸ isSuccLimit_opow_left isSuccLimit_omega0
          (one_le_iff_pos.1 hx.1).ne', fun h ↦ absurd h not_isSuccLimit_zero,
        fun h ↦ absurd h not_isSuccLimit_zero⟩
    · rw [succ_eq_add_one] at hle ⊢
      obtain ⟨hn', hl', _, _⟩ := ih η' (lt_add_one η') (le_self_add.trans hle)
      rw [sec4VeblenPhi_add_one]
      exact ⟨sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hn',
        fun _ hz ↦ hl' _ (segVal_segDeriv_subset_omega1 hn' hz),
        fun h ↦ absurd h (not_isSuccLimit_of_add_one rfl),
        fun h ↦ absurd h (not_isSuccLimit_of_add_one rfl)⟩
    · have hc : Cond12Below η := ⟨hle, fun μ hμ ↦ (ih μ hμ (hμ.le.trans hle)).1,
        fun μ hμ ↦ (ih μ hμ (hμ.le.trans hle)).2.1, fun μ hμ ↦ (ih μ hμ (hμ.le.trans hle)).2.2.1⟩
      have hstep : ∀ x < sec4Len η,
          arrowRel ω₁ sec4VeblenPhi (sec4Seq η x + 1) (sec4Seq η (x + 1)) := fun x hx ↦ by
        rcases le_or_gt η ω₁ with hω1 | hω1
        · rw [sec4Seq_of_le_omega1 hω1, sec4Seq_of_le_omega1 hω1, add_assoc]
          exact arrowRel_self _
        · set ξ := sec4Xi η; have hξl := isSuccLimit_sec4Xi hlim hω1 hle
          have hξlt := sec4Xi_lt hlim hω1 hle; have hξle := hξlt.le.trans hle
          have hns := sec4Phi_isNormal_seg hlim hω1 hle
          have hx' : x < sec4Len ξ := sec4Len_of_omega1_lt hlim hω1 hle ▸ hx
          have hx1' := (isSuccLimit_sec4Len hξl hξle).add_one_lt hx'
          have ha1 := one_le_sec4Seq hξl hξle hx'; have halt := sec4Seq_lt hξl hξle hx'
          have hblt := sec4Seq_lt hξl hξle hx1'
          have h1 := sec4_prop3_aux hc hlim hω1 hle ha1 halt
            ((hns.2.2.1 (ha1.trans le_self_add) (hξl.add_one_lt halt) le_rfl).trans_eq hns.1)
          rw [sec4Seq_of_omega1_lt hlim hω1 hle, sec4Seq_of_omega1_lt hlim hω1 hle]
          rcases (add_one_le_of_lt (sec4Seq_strictMono hξl hξle (lt_add_one x) hx1')).eq_or_lt
            with heq | hlt_ab
          · rwa [← heq]
          · have h2 := sec4_prop1_aux hc le_add_self hlt_ab
              (fun z hz1 hzb ↦ (hns.2.1 z hz1 (hzb.trans hblt.le)).le)
              (fun u v hu1 huv hvb ↦ hns.2.2.1 hu1 huv (hvb.trans hblt.le))
              (fun ζ hlo hζb ↦ sec4_prop3_aux hc hlim hω1 hle
                ((ha1.trans le_self_add).trans hlo) (hζb.trans hblt)
                ((hns.2.2.1 ((ha1.trans le_self_add).trans (hlo.trans le_self_add))
                  (hξl.add_one_lt (hζb.trans hblt)) le_rfl).trans_eq hns.1))
              (fun ζ _ hζb hζl ↦ sec4Phi_limit_seq hlim hω1 hle hζl (hζb.trans_lt hblt))
              ((ih ξ hξlt hξle).2.2.1 hξl x hx')
              ((hns.2.2.1 (one_le_sec4Seq hξl hξle hx1') hblt le_rfl).trans_eq hns.1)
            exact (add_one_le_of_lt (hns.2.2.1 ha1 (lt_add_one _)
              (hξl.add_one_lt halt).le)).eq_or_lt.elim (· ▸ h2) fun h ↦ arrowRel_trans h h1 h2
      have harrow := arrowRel_seq_pair hlim hle hc.norm hstep
      rcases (sec4Len_le_omega1 hlim hle).lt_or_eq with hlen | hlen
      · rw [sec4VeblenPhi_secondKind hlim hle hlen]
        have hnv := isNormalOn_segInter_omega1 (isSuccLimit_sec4Len hlim hle) hlen
          fun μ ↦ hc.norm _ (sec4Seq_lt hlim hle μ.2)
        exact ⟨hnv.1, fun z hz ↦ hc.val _ (sec4Seq_lt hlim hle (sec4Len_pos hlim hle)) z
          (Set.mem_iInter.1 (hnv.2 ▸ hz) ⟨0, sec4Len_pos hlim hle⟩),
          fun _ ↦ hstep, fun _ ↦ harrow⟩
      · have hdiag : IsNormalClass 1 (fun x ↦ sec4VeblenPhi (sec4Seq η x) 1) :=
          sec2_diag_normal zero_lt_one isRegular_aleph1
            (fun μ hμ ↦ hc.norm _ (sec4Seq_lt hlim hle (hlen ▸ by simpa using hμ)))
            (fun μ hμ1 hμ ↦ sec4VeblenPhi_hcond_of hlim hle hstep harrow μ hμ1
              (hlen ▸ by simpa using hμ))
            (fun μ hμ hμl ↦ by
              have hμlt : μ < sec4Len η := hlen ▸ by simpa using hμ
              have hsub := isSuccLimit_sec4Seq_of_limit hlim hle hμl hμlt
              have hinit := sec4_seq_init_seg hlim hle hμl hμlt
              rw [segVal_sec4VeblenPhi_secondKind_of hsub.1 hsub.2 (hinit.1.symm ▸ by simpa using
                hμ) fun i hi ↦ hc.norm _ ((sec4Seq_lt hsub.1 hsub.2 hi).trans
                  (sec4Seq_lt hlim hle hμlt))]
              ext z; simp only [Set.mem_iInter]
              exact ⟨fun h ⟨i, hi⟩ ↦ hinit.2 i hi ▸ h ⟨i, hinit.1.symm ▸ hi⟩,
                fun h ⟨i, hi⟩ ↦ lt_of_lt_of_eq hi hinit.1 |> fun h' ↦ hinit.2 i h' ▸ h ⟨i, h'⟩⟩)
            (fun μ hμ ↦ hc.val _ (sec4Seq_lt hlim hle (hlen ▸ by simpa using hμ)))
        exact ⟨isNormalOn_congr hdiag fun x _ hx ↦
            (sec4VeblenPhi_thirdKind hlim hle hlen (by simpa using hx)).symm,
          fun _ hz ↦ let ⟨_, _, hxω, hzx⟩ := mem_segVal_iff.1 hz
            hzx ▸ sec4VeblenPhi_thirdKind hlim hle hlen hxω ▸ hc.val _
              (sec4Seq_lt hlim hle (hlen ▸ hxω)) _ ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩,
          fun _ ↦ hstep, fun _ ↦ harrow⟩

/-- Existence theorem for `𝔉₁` (§4.3, `main.tex:972–1002`): for every `η ≤ sec4F (ω_ 2 + 1) 1`,
`sec4VeblenPhi η` is a class-1 normal function taking limit values, and at limit `η`, `sec4Seq η`
satisfies Property `2)(b)`. -/
theorem sec4VeblenPhi_spec {η : Ordinal.{0}} (hle : η ≤ sec4F (ω_ 2 + 1) 1) :
    IsNormalClass 1 (sec4VeblenPhi η) ∧ (∀ z ∈ segVal ω₁ (sec4VeblenPhi η), IsSuccLimit z) ∧
    (IsSuccLimit η → ∀ x < sec4Len η,
      arrowRel ω₁ sec4VeblenPhi (sec4Seq η x + 1) (sec4Seq η (x + 1))) :=
  let h := sec4VeblenPhi_cond12 η hle; ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every `sec4VeblenPhi η` (`η ≤ sec4F (ω_ 2 + 1) 1`) is normal of class `1`. -/
lemma sec4VeblenPhi_normal {η : Ordinal.{0}} (hle : η ≤ sec4F (ω_ 2 + 1) 1) :
    IsNormalClass 1 (sec4VeblenPhi η) := (sec4VeblenPhi_cond12 η hle).1

/-- Every value in `segVal ω₁ (sec4VeblenPhi η)` (`η ≤ sec4F (ω_ 2 + 1) 1`) is a limit ordinal. -/
lemma sec4VeblenPhi_values_limit {η : Ordinal.{0}} (hle : η ≤ sec4F (ω_ 2 + 1) 1)
    {z : Ordinal.{0}} (hz : z ∈ segVal ω₁ (sec4VeblenPhi η)) : IsSuccLimit z :=
  (sec4VeblenPhi_cond12 η hle).2.1 z hz

/-- Property `2)(b)` (`main.tex:996–997`): for limit `η ≤ sec4F (ω_ 2 + 1) 1` and `x < sec4Len η`,
`sec4Seq η x + 1 → sec4Seq η (x + 1)`. -/
lemma sec4VeblenPhi_arrow {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) {x : Ordinal.{0}} (hx : x < sec4Len η) :
    arrowRel ω₁ sec4VeblenPhi (sec4Seq η x + 1) (sec4Seq η (x + 1)) :=
  (sec4VeblenPhi_cond12 η hle).2.2.1 hlim x hx

/-- Step arrow `sec4F ζ ξ + 1 → sec4F ζ (ξ + 1)` from Proposition 3 Case G. -/
lemma sec4VeblenPhi_F_step_arrow {ζ ξ : Ordinal.{0}} (hζ : ζ ≤ ω_ 2) (hξ1 : 1 ≤ ξ)
    (hξ2 : ξ + 1 < ω_ 2) (hlt : sec4F ζ (ξ + 1) < sec4F (ω_ 2 + 1) 1) :
    arrowRel ω₁ sec4VeblenPhi (sec4F ζ ξ + 1) (sec4F ζ (ξ + 1)) :=
  sec4_prop3_F_step ⟨le_rfl, fun _ h ↦ sec4VeblenPhi_normal h.le,
    fun _ h _ hz ↦ sec4VeblenPhi_values_limit h.le hz,
    fun _ h hl _ hx ↦ sec4VeblenPhi_arrow hl h.le hx⟩ ζ hζ ξ hξ1 hξ2 hlt

/-- For limit `η ≤ sec4F (ω_ 2 + 1) 1` and `a < b < sec4Len η`, `sec4Seq η a → sec4Seq η b`. -/
lemma sec4VeblenPhi_arrow_of_lt {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) {a b : Ordinal.{0}} (hab : a < b) (hb : b < sec4Len η) :
    arrowRel ω₁ sec4VeblenPhi (sec4Seq η a) (sec4Seq η b) :=
  (sec4VeblenPhi_cond12 η hle).2.2.2 hlim a b hab hb

/-- Value-set arrow along `sec4Seq ν 1 → ν` for limit `ν ≤ sec4F (ω_ 2 + 1) 1`. -/
lemma sec4VeblenPhi_arrow_seq_one {ν : Ordinal.{0}} (hlim : IsSuccLimit ν)
    (hle : ν ≤ sec4F (ω_ 2 + 1) 1) : arrowRel ω₁ sec4VeblenPhi (sec4Seq ν 1) ν :=
  arrowRel_seq_one hlim hle (fun _ hμ ↦ sec4VeblenPhi_normal (hμ.le.trans hle))
    (fun _ _ hab hb ↦ sec4VeblenPhi_arrow_of_lt hlim hle hab hb)

/-- For limit `η ≤ sec4F (ω_ 2 + 1) 1`, `a < sec4Len η`, and `sec4Seq η a < η' < η`, we have
`segVal ω₁ (sec4VeblenPhi η') ⊆ segVal ω₁ (sec4VeblenPhi (sec4Seq η a + 1))`. -/
lemma sec4VeblenPhi_arrow_above {η a η' : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (ha : a < sec4Len η) (hlo : sec4Seq η a < η') (hhi : η' < η) :
    segVal ω₁ (sec4VeblenPhi η') ⊆ segVal ω₁ (sec4VeblenPhi (sec4Seq η a + 1)) :=
  arrowAbove_aux hlim hle ha hlo hhi (sec4VeblenPhi_arrow hlim hle ha)
    (fun _ _ hab hb ↦ sec4VeblenPhi_arrow_of_lt hlim hle hab hb)

/-- Remark 1 (`main.tex:1280–1286`): `k → α` for `k ≤ 2` and `k < α ≤ sec4F (ω_ 2 + 1) 1`. -/
lemma sec4VeblenPhi_smallArrow {k : Ordinal.{0}} (hk2 : k ≤ 2) :
    ∀ α ≤ sec4F (ω_ 2 + 1) 1, k < α → arrowRel ω₁ sec4VeblenPhi k α :=
  smallArrow_aux (fun h hb ↦ h.le.trans hb) (fun h ↦ h) (fun h ↦ arrowRel_add_one_iff.2
      (sec4VeblenPhi_add_one _ ▸ segVal_segDeriv_subset_omega1 (sec4VeblenPhi_normal h)))
    (fun h hl ↦ sec4VeblenPhi_arrow_seq_one hl h) hk2

/-- Value-set intersection at second-kind `η ≤ sec4F (ω_ 2 + 1) 1`. -/
lemma sec4VeblenPhi_secondKind_segVal {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hlen : sec4Len η < ω₁) :
    segVal ω₁ (sec4VeblenPhi η) =
      ⋂ μ : Set.Iio (sec4Len η), segVal ω₁ (sec4VeblenPhi (sec4Seq η μ.1)) :=
  segVal_sec4VeblenPhi_secondKind_of hlim hle hlen
    fun _ hμ ↦ sec4VeblenPhi_normal ((sec4Seq_lt hlim hle hμ).le.trans hle)

/-- Limit formula at `1` and `x + 1` for second-kind `sec4VeblenPhi η` (§2 Theorem 3). -/
lemma sec4VeblenPhi_secondKind_eq_iSup {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hlen : sec4Len η < ω₁) :
    sec4VeblenPhi η 1 = ⨆ x : Set.Iio (sec4Len η), sec4VeblenPhi (sec4Seq η x.1) 1 ∧
      StrictMono (fun x : Set.Iio (sec4Len η) ↦ sec4VeblenPhi (sec4Seq η x.1) 1) ∧
      ∀ x, 1 ≤ x → x + 1 < ω₁ → sec4VeblenPhi η (x + 1) =
          ⨆ ν : Set.Iio (sec4Len η), sec4VeblenPhi (sec4Seq η ν.1) (sec4VeblenPhi η x + 1) ∧
        StrictMono (fun ν : Set.Iio (sec4Len η) ↦
          sec4VeblenPhi (sec4Seq η ν.1) (sec4VeblenPhi η x + 1)) :=
  sec4VeblenPhi_secondKind hlim hle hlen ▸ (sec2_theorem3 zero_lt_one isRegular_aleph1
    (isSuccLimit_sec4Len hlim hle) hlen (isSuccLimit_sec4Len hlim hle) (fun _ _ h _ ↦ h)
    (fun _ h ↦ h) (isSuccLimit_sec4Len hlim hle).iSup_Iio
    (fun _ hμ ↦ sec4VeblenPhi_normal ((sec4Seq_lt hlim hle hμ).le.trans hle))
    (fun _ hμ _ hz ↦ sec4VeblenPhi_values_limit ((sec4Seq_lt hlim hle hμ).le.trans hle) hz)
    (sec4VeblenPhi_hcond_of hlim hle (fun _ hx ↦ sec4VeblenPhi_arrow hlim hle hx)
      (fun _ _ hab hb ↦ sec4VeblenPhi_arrow_of_lt hlim hle hab hb))).2.2

/-- Limit formula at `1` for second-kind `sec4VeblenPhi η`. -/
lemma sec4VeblenPhi_secondKind_one_eq_iSup {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hlen : sec4Len η < ω₁) :
    sec4VeblenPhi η 1 = ⨆ x : Set.Iio (sec4Len η), sec4VeblenPhi (sec4Seq η x.1) 1 ∧
      StrictMono (fun x : Set.Iio (sec4Len η) ↦ sec4VeblenPhi (sec4Seq η x.1) 1) :=
  let h := sec4VeblenPhi_secondKind_eq_iSup hlim hle hlen; ⟨h.1, h.2.1⟩

/-- Length lower bound `sec4Len η ≤ sec4VeblenPhi η 1` for second-kind `η ≤ sec4F (ω_ 2 + 1) 1`.
-/
theorem sec4VeblenPhi_tau_le_phi_one {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hlen : sec4Len η < ω₁) :
    sec4Len η ≤ sec4VeblenPhi η 1 :=
  let ⟨hsup, hsm⟩ := sec4VeblenPhi_secondKind_one_eq_iSup hlim hle hlen
  (sec1_limit_length_bounds (isSuccLimit_sec4Len hlim hle)
    (f := fun x ↦ sec4VeblenPhi (sec4Seq η x) 1)
    (fun a b hab hb ↦ hsm (show (⟨a, hab.trans hb⟩ : Set.Iio (sec4Len η)) < ⟨b, hb⟩ from hab))
    hsup).2

/-- Every value set `segVal ω₁ (sec4VeblenPhi η)` (`η ≤ sec4F (ω_ 2 + 1) 1`) is a subset of
`segVal ω₁ (sec4VeblenPhi 0)`. -/
lemma sec4VeblenPhi_segVal_subset_zero :
    ∀ η : Ordinal.{0}, η ≤ sec4F (ω_ 2 + 1) 1 →
      segVal ω₁ (sec4VeblenPhi η) ⊆ segVal ω₁ (sec4VeblenPhi 0) :=
  fun η hle ↦ (eq_or_lt_of_le (bot_le : 0 ≤ η)).elim (· ▸ Subset.rfl)
    fun h ↦ sec4VeblenPhi_smallArrow (bot_le : (0 : Ordinal.{0}) ≤ 2) η hle h η h le_rfl

end Papers.arxiv_1903_04609
