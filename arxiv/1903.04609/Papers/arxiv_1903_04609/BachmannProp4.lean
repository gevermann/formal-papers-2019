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

public import Papers.arxiv_1903_04609.BachmannHierarchy

/-!
# Bachmann's §4.4 Comparison Lemmas and Proposition 4

This module formalizes the §4.4 monotonicity and embedding results of Heinz Bachmann (1950),
`arXiv:1903.04609`:

- Order monotonicity along `sec4Phi` (`sec4VeblenPhi_le_of_phi`), along `ω₁ ^ ξ₀ * ξ₁`
  (`sec4VeblenPhi_opow_mul_le`), and across `segVal (ω_ 2) (sec4F ζ)` below `sec4F ω₁ 1`
  (`sec4VeblenPhi_caseF_mono`).
- Sequence decomposition of `sec4F ζ 1` at limit `ζ ≤ ω₁` (`sec4F_lim_one_xi_phi`).
- Proposition 4 (`sec4_prop4`, `main.tex:1319–1406`): every second-kind limit `η < sec4F ω₁ 1`
  satisfying `sec4VeblenPhi η 1 = sec4Len η` embeds into a third-kind `η' ≤ sec4F ω₁ 1`.

## Source correspondence

Corresponds to `main.tex`, §4.4 (lines 1315–1406).
-/

public section

namespace Papers.arxiv_1903_04609

open Cardinal Order Ordinal Set
open scoped Ordinal

/-! ### Private ordinal and bound conveniences -/

private lemma one_lt_omega1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
private lemma isSuccLimit_omega1 : IsSuccLimit (ω₁ : Ordinal.{0}) := isSuccLimit_omega 1
private lemma omega1_pos : (0 : Ordinal.{0}) < ω₁ := zero_lt_one.trans one_lt_omega1
private lemma omega1_ne_zero : (ω₁ : Ordinal.{0}) ≠ 0 := omega1_pos.ne'
private lemma isSuccLimit_omega2 : IsSuccLimit (ω_ 2 : Ordinal.{0}) := isSuccLimit_omega 2

private lemma omega1_le_sec4F_top : (ω₁ : Ordinal.{0}) ≤ sec4F (ω_ 2 + 1) 1 :=
  (right_le_opow ω₁ one_lt_omega1).trans
    (opow_omega1_lt_sec4F_one_one.trans (sec4F_one_one_lt_omega1_one.trans
      sec4F_omega1_one_lt_top)).le

private lemma not_isSuccLimit_of_add_one {a b : Ordinal.{0}} (h : a = b + 1) : ¬ IsSuccLimit a :=
  h ▸ succ_eq_add_one b ▸ not_isSuccLimit_succ b

private lemma one_add_of_omega0_le {x : Ordinal.{0}} (hx : ω ≤ x) : 1 + x = x :=
  add_of_omega0_le one_lt_omega0 hx

private lemma one_add_lt_of_isSuccLimit {x η : Ordinal.{0}} (hη : IsSuccLimit η) (hx : x < η) :
    1 + x < η := by
  rcases lt_or_ge x ω with hxω | hωx
  · exact (isPrincipal_add_omega0 one_lt_omega0 hxω).trans_le (omega0_le_of_isSuccLimit hη)
  · rwa [one_add_of_omega0_le hωx]

private lemma sec4F_omega1_one_lt_omega2 : sec4F ω₁ 1 < ω_ 2 :=
  sec4F_omega1_one_lt_top.trans ((sec4F_isNormalClass le_rfl).lt le_rfl (one_lt_omega_of_ord 2))

private lemma sec4F_omega1_one_lim : IsSuccLimit (sec4F ω₁ 1) :=
  sec4F_values_limit (omega1_lt_omega2.le.trans (lt_add_one (ω_ 2)).le) _
    ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩

private lemma sec4F_fp_omega1_one {ζ : Ordinal.{0}} (hζ : ζ < ω₁) :
    sec4F ζ (sec4F ω₁ 1) = sec4F ω₁ 1 :=
  sec4F_fp_of_lt hζ omega1_lt_omega2 le_rfl (one_lt_omega_of_ord 2)

private lemma sec4VeblenPhi_one_lt_of_deriv {α η : Ordinal.{0}} (hη : η ≤ sec4F (ω_ 2 + 1) 1)
    (hα : α < η) (hmem : sec4VeblenPhi η 1 ∈ segVal ω₁ (sec4VeblenPhi (α + 1))) :
    sec4VeblenPhi α 1 < sec4VeblenPhi η 1 := by
  have hα_top : α ≤ sec4F (ω_ 2 + 1) 1 := hα.le.trans hη
  have hnorm_α := sec4VeblenPhi_normal hα_top
  rw [sec4VeblenPhi_add_one] at hmem
  have hfp := (mem_segVal_segDeriv_omega1_iff hnorm_α).1 hmem
  have h1_lt : 1 < sec4VeblenPhi α 1 := one_lt_omega0.trans_le
    (omega0_le_of_isSuccLimit (sec4VeblenPhi_values_limit hα_top ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩))
  exact hnorm_α.one_apply_lt_of_fp h1_lt hfp.1 hfp.2.1 hfp.2.2

private lemma sec4VeblenPhi_le_of_arrowRel {α β : Ordinal.{0}} (hβ : β ≤ sec4F (ω_ 2 + 1) 1)
    (hαβ : α < β) (harr : arrowRel ω₁ sec4VeblenPhi (α + 1) β) :
    sec4VeblenPhi α 1 < sec4VeblenPhi β 1 := by
  have hle : α + 1 ≤ β := add_one_le_of_lt hαβ
  have hmem : sec4VeblenPhi β 1 ∈ segVal ω₁ (sec4VeblenPhi (α + 1)) :=
    hle.eq_or_lt.elim (fun h ↦ h ▸ ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩)
      fun h ↦ harr β h le_rfl ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩
  exact sec4VeblenPhi_one_lt_of_deriv hβ hαβ hmem

private lemma sec4VeblenPhi_ge_omega {η : Ordinal.{0}} (hη : η ≤ sec4F (ω_ 2 + 1) 1) :
    ω ≤ sec4VeblenPhi η 1 := by
  obtain ⟨z, ⟨hz1, _⟩, hzeq⟩ :=
    sec4VeblenPhi_segVal_subset_zero η hη ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩
  rw [sec4VeblenPhi_zero] at hzeq
  exact hzeq ▸ (by simpa using opow_le_opow_right omega0_pos hz1)

private lemma sec4F_zeta_lt_omega1 {ζ ξ : Ordinal.{0}} (hζ : ζ < ω_ 2) (hξ1 : 1 ≤ ξ)
    (hξ2 : ξ < ω_ 2) (hlt : sec4F ζ ξ < sec4F ω₁ 1) : ζ < ω₁ := by
  by_contra! hω1
  have hle1 : sec4F ω₁ 1 ≤ sec4F ζ 1 := by
    rw [← sec4F_omega2 omega1_lt_omega2, ← sec4F_omega2 hζ]
    exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).monotoneOn one_lt_omega1.le hω1 hζ
  have hle2 : sec4F ζ 1 ≤ sec4F ζ ξ :=
    (sec4F_isNormalClass (hζ.le.trans (lt_add_one (ω_ 2)).le)).monotoneOn le_rfl hξ1 hξ2
  exact hlt.not_ge (hle1.trans hle2)

private lemma sec4F_lt_omega1_arg {ξ₁ ξ₂ : Ordinal.{0}} (hξ₁ : ξ₁ < ω₁) (h1 : 1 ≤ ξ₂)
    (h2 : ξ₂ < ω_ 2) (hlt : sec4F ξ₁ 1 < sec4F ξ₂ 1) : ξ₁ < ξ₂ := by
  by_contra! hle
  rcases eq_or_ne ξ₂ 0 with rfl | hξ₂0
  · exact absurd h1 (by simp)
  · have hle' : sec4F ξ₂ 1 ≤ sec4F ξ₁ 1 := by
      rw [← sec4F_omega2 h2, ← sec4F_omega2 (hξ₁.trans omega1_lt_omega2)]
      exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).monotoneOn
        (one_le_iff_ne_zero.2 hξ₂0) hle (hξ₁.trans omega1_lt_omega2)
    exact hlt.not_ge hle'

private lemma opow_add_one_lt_sec4F_omega1_one {ξ₀ η : Ordinal.{0}} (hω : ω₁ ^ ξ₀ < η)
    (hη : η < sec4F ω₁ 1) : ω₁ ^ (ξ₀ + 1) < sec4F ω₁ 1 := by
  have hfp : ω₁ ^ sec4F ω₁ 1 = sec4F ω₁ 1 := by
    simpa [sec4F_zero] using sec4F_fp_omega1_one omega1_pos
  have hξ₀ : ξ₀ < sec4F ω₁ 1 := by
    by_contra! hle
    exact (hω.trans hη).not_ge (hfp ▸ (isNormal_opow one_lt_omega1).monotone hle)
  exact hfp ▸ (isNormal_opow one_lt_omega1).strictMono (sec4F_omega1_one_lim.add_one_lt hξ₀)

private lemma notMem_segVal0_opow_mul_add {e q r : Ordinal.{0}} (hq0 : q ≠ 0) (hqω : q < ω₁)
    (hr : r < ω₁ ^ e) (hqr : q ≠ 1 ∨ r ≠ 0) :
    ω₁ ^ e * q + r ∉ segVal (ω_ 2) (sec4F 0) := by
  rintro ⟨k, _, hkeq⟩; rw [sec4F_zero] at hkeq
  have hl : log ω₁ (ω₁ ^ e * q + r) = e := by
    rw [log_opow_mul_add one_lt_omega1 hq0 hr, log_eq_zero hqω, add_zero]
  have hdiv1 : (ω₁ ^ e * q + r) / ω₁ ^ log ω₁ (ω₁ ^ e * q + r) = q := by
    rw [hl, mul_add_div _ (opow_ne_zero _ omega1_ne_zero), div_eq_zero_of_lt hr, add_zero]
  have hmod1 : (ω₁ ^ e * q + r) % ω₁ ^ log ω₁ (ω₁ ^ e * q + r) = r := by
    rw [hl, mul_add_mod_self, mod_eq_of_lt hr]
  have hdiv0 : (ω₁ : Ordinal.{0}) ^ k / ω₁ ^ log ω₁ (ω₁ ^ k) = 1 := by
    rw [log_opow one_lt_omega1, Ordinal.div_self (opow_ne_zero k omega1_ne_zero)]
  have hmod0 : (ω₁ : Ordinal.{0}) ^ k % ω₁ ^ log ω₁ (ω₁ ^ k) = 0 := by
    rw [log_opow one_lt_omega1, Ordinal.mod_self]
  rw [← hkeq] at hdiv1 hmod1
  exact hqr.elim (fun h ↦ h (hdiv1.symm.trans hdiv0)) fun h ↦ h (hmod1.symm.trans hmod0)

private lemma sec4F_lim_one_ne_succ_arg {ζ α ξ'' : Ordinal.{0}} (hζl : IsSuccLimit ζ)
    (hζ2 : ζ < ω_ 2) (hα2 : α < ω_ 2) (h1 : 1 ≤ ξ'') (h2 : ξ'' + 1 < ω_ 2) :
    sec4F ζ 1 ≠ sec4F α (ξ'' + 1) := by
  intro heq
  rcases lt_trichotomy α ζ with hlt | rfl | hgt
  · have hfp := sec4F_fp_of_lt hlt hζ2 le_rfl (one_lt_omega_of_ord 2)
    have hnorm := sec4F_isNormalClass (hα2.le.trans (lt_add_one (ω_ 2)).le)
    have h1_lt : 1 ≤ sec4F ζ 1 :=
      (sec4F_isNormalClass (hζ2.le.trans (lt_add_one (ω_ 2)).le)).one_le le_rfl
        (one_lt_omega_of_ord 2)
    have h2_lt : sec4F ζ 1 < ω_ 2 :=
      (sec4F_isNormalClass (hζ2.le.trans (lt_add_one (ω_ 2)).le)).lt le_rfl
        (one_lt_omega_of_ord 2)
    have hinj := (hnorm.eq_iff h1_lt h2_lt (h1.trans le_self_add) h2).1 (hfp.trans heq)
    exact not_isSuccLimit_of_add_one hinj
      (sec4F_values_limit (hζ2.le.trans (lt_add_one (ω_ 2)).le) _
        ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩)
  · have hnorm := sec4F_isNormalClass (hζ2.le.trans (lt_add_one (ω_ 2)).le)
    exact (hnorm.strictMonoOn le_rfl ((lt_add_one 1).trans_le (add_le_add h1 le_rfl)) h2).ne heq
  · have h1_lt : sec4F ζ 1 < sec4F α 1 := by
      rw [← sec4F_omega2 hζ2, ← sec4F_omega2 hα2]
      exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).strictMonoOn
        (one_le_iff_pos.2 hζl.bot_lt) hgt hα2
    have h2_lt : sec4F α 1 < sec4F α (ξ'' + 1) :=
      (sec4F_isNormalClass (hα2.le.trans (lt_add_one (ω_ 2)).le)).strictMonoOn le_rfl
        ((lt_add_one 1).trans_le (add_le_add h1 le_rfl)) h2
    exact (h1_lt.trans h2_lt).ne heq

/-- Decomposition of `sec4Xi`, `sec4Phi`, `sec4Len`, and `sec4Seq` at `sec4F ζ 1` for any
limit ordinal `ζ ≤ ω₁`. -/
lemma sec4F_lim_one_xi_phi {ζ : Ordinal.{0}} (hζl : IsSuccLimit ζ) (hζ1 : ζ ≤ ω₁) :
    IsSuccLimit (sec4F ζ 1) ∧ ω₁ < sec4F ζ 1 ∧ sec4F ζ 1 < sec4F (ω_ 2 + 1) 1 ∧
      sec4Xi (sec4F ζ 1) = ζ ∧
      (∀ x, 1 ≤ x → x ≤ ζ → sec4Phi (sec4F ζ 1) x = sec4F x 1) ∧
      sec4Len (sec4F ζ 1) = sec4Len ζ ∧
      ∀ x < sec4Len ζ, sec4Seq (sec4F ζ 1) x = sec4F (sec4Seq ζ x) 1 := by
  have hζ2 : ζ < ω_ 2 := hζ1.trans_lt omega1_lt_omega2
  have hlim : IsSuccLimit (sec4F ζ 1) := sec4F_values_limit (hζ2.le.trans (lt_add_one (ω_ 2)).le)
    _ ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
  have h1ζ : 1 < ζ := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hζl)
  have h11_lt : sec4F 1 1 < sec4F ζ 1 := by
    rw [← sec4F_omega2 (one_lt_omega_of_ord 2), ← sec4F_omega2 hζ2]
    exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).strictMonoOn le_rfl h1ζ hζ2
  have hω1_lt : ω₁ < sec4F ζ 1 :=
    ((right_le_opow ω₁ one_lt_omega1).trans_lt opow_omega1_lt_sec4F_one_one).trans h11_lt
  have htop_lt : sec4F ζ 1 < sec4F (ω_ 2 + 1) 1 := hζ1.eq_or_lt.elim
    (· ▸ sec4F_omega1_one_lt_top) fun hlt1 ↦
      (show sec4F ζ 1 < sec4F ω₁ 1 by
        rw [← sec4F_omega2 hζ2, ← sec4F_omega2 omega1_lt_omega2]
        exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).strictMonoOn
          (one_le_iff_pos.2 hζl.bot_lt) hlt1 omega1_lt_omega2).trans sec4F_omega1_one_lt_top
  have h0 : sec4F ζ 1 ∈ segVal (ω_ 2) (sec4F 0) :=
    sec4F_mem_segVal_zero_of_mem (hζ2.le.trans (lt_add_one (ω_ 2)).le)
      ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
  have hnot : sec4F (ω_ 2) ζ ∉ segVal (ω_ 2) (sec4F (ω_ 2 + 1)) := by
    rintro ⟨u, ⟨hu1, hu2⟩, hueq⟩
    have hle := (sec4F_isNormalClass le_rfl).monotoneOn le_rfl hu1 hu2
    rw [hueq, sec4F_omega2 hζ2] at hle
    exact htop_lt.not_ge hle
  obtain ⟨hli, ha⟩ := sec4LastIndex_eq_of_one_lt_arg le_rfl h1ζ hζ2 hnot
  rw [sec4F_omega2 hζ2] at hli ha
  have hρ0 : sec4Rho (sec4F ζ 1) = 0 := by
    rcases (sec4Rho_spec h0 (hli ▸ le_rfl)).2.2 with ⟨_, h⟩ | ⟨μ, h1, h2, _, hlt_μ, _⟩
    · exact h
    · have hge := (sec4F_isNormalClass le_rfl).monotoneOn le_rfl h1 h2
      rw [hli] at hlt_μ
      exact absurd (hlt_μ.trans htop_lt) hge.not_gt
  rcases sec4_cases_spec hlim hω1_lt htop_lt.le with
    ⟨_, _, _, _, _, h1₁, h₁lt, h₂l, h₂lt, hηq, _, _⟩ |
    ⟨_, ξ₁', _, _, h1', h₁lt, hηq, _, _⟩ |
    ⟨_, _, _, _, h₁l, h₁lt, hηq, _, _⟩ |
    ⟨ξ'', h1, h2, hηq, _, _⟩ |
    ⟨ζ', ξ'', hζ'2, h1, h2, hηq, _, _, _⟩ |
    ⟨ζ', hζ'2, hηq, _, _, _⟩ |
    ⟨α, ξ'', _, hα2, h1, h2, hηq, _, _, _⟩ |
    ⟨α, ξ', ρ, hα2, hξ'l, hξ'2, _, hgap, hηq, hξeq, hΦeq⟩
  · exact absurd h0 (hηq ▸ notMem_segVal0_opow_mul_add (zero_lt_one.trans_le h1₁).ne'
      h₁lt h₂lt (Or.inr h₂l.ne_zero))
  · exact absurd h0 ((by simpa using hηq : sec4F ζ 1 = _ + 0) ▸ notMem_segVal0_opow_mul_add
      (add_pos_of_right zero_lt_one ξ₁').ne' h₁lt (opow_pos _ omega1_pos)
      (Or.inl ((lt_add_one 1).trans_le (add_le_add h1' le_rfl)).ne'))
  · exact absurd h0 ((by simpa using hηq : sec4F ζ 1 = _ + 0) ▸ notMem_segVal0_opow_mul_add
      h₁l.ne_zero h₁lt (opow_pos _ omega1_pos)
      (Or.inl (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit h₁l)).ne'))
  · exact absurd (sec4F_zero (ξ'' + 1) ▸ hηq)
      (sec4F_lim_one_ne_succ_arg hζl hζ2 (omega_pos 2) h1 h2)
  · exact absurd hηq (sec4F_lim_one_ne_succ_arg hζl hζ2 (isSuccLimit_omega2.add_one_lt hζ'2) h1 h2)
  · rcases hζ'2.eq_or_lt with rfl | hlt2
    · exact absurd hηq htop_lt.ne
    · have heq := (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).eq_iff
        (one_le_iff_pos.2 hζl.bot_lt) hζ2 le_add_self (isSuccLimit_omega2.add_one_lt hlt2) |>.1
        (by rwa [sec4F_omega2 hζ2, sec4F_omega2 (isSuccLimit_omega2.add_one_lt hlt2)])
      exact absurd (heq ▸ hζl) (not_isSuccLimit_of_add_one rfl)
  · exact absurd hηq (sec4F_lim_one_ne_succ_arg hζl hζ2 hα2 h1 h2)
  · have h1ξ' : 1 < ξ' := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hξ'l)
    obtain ⟨hli', ha', hρ'⟩ := sec4_lastIndex_arg_rho_of_gap hα2 h1ξ' hξ'2 hηq hgap
    obtain rfl := hli'.symm.trans hli
    obtain rfl := ha.symm.trans ha'
    obtain rfl := hρ0.symm.trans hρ'
    rw [Ordinal.sub_zero] at hξeq
    have hlen_eq : sec4Len (sec4F ζ 1) = sec4Len ζ := by
      rw [sec4Len_of_omega1_lt hlim hω1_lt htop_lt.le, hξeq]
    have hphi_eq : ∀ x, 1 ≤ x → x ≤ ζ → sec4Phi (sec4F ζ 1) x = sec4F x 1 := fun x _ hxζ ↦ by
      rw [hΦeq]; dsimp only; rw [zero_add]; exact sec4F_omega2 (hxζ.trans_lt hζ2)
    have hseq_eq : ∀ x < sec4Len ζ, sec4Seq (sec4F ζ 1) x = sec4F (sec4Seq ζ x) 1 := by
      intro x hx
      rw [sec4Seq_of_omega1_lt hlim hω1_lt htop_lt.le, hξeq, hΦeq]; dsimp only; rw [zero_add]
      exact sec4F_omega2 ((sec4Seq_lt hζl (hζ1.trans omega1_le_sec4F_top) hx).trans hζ2)
    exact ⟨hlim, hω1_lt, htop_lt, hξeq, hphi_eq, hlen_eq, hseq_eq⟩

/-! ### Monotonicity and Comparison Lemmas for §4.4 -/

/-- Pointwise dominance `sec4VeblenPhi ξ x ≤ sec4VeblenPhi (sec4Phi η ξ) x` for `1 ≤ ξ ≤ sec4Xi η`
and `1 ≤ x < ω₁` (`main.tex:1337–1339`). -/
theorem sec4VeblenPhi_le_of_phi {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) :
    ∀ ξ, 1 ≤ ξ → ξ ≤ sec4Xi η → ∀ x, 1 ≤ x → x < ω₁ →
      sec4VeblenPhi ξ x ≤ sec4VeblenPhi (sec4Phi η ξ) x := by
  have hns := sec4Phi_isNormal_seg hlim hω1 hle
  have htop : ∀ {u}, 1 ≤ u → u ≤ sec4Xi η → sec4Phi η u ≤ sec4F (ω_ 2 + 1) 1 := fun hu1 hule ↦
    ((hule.eq_or_lt.elim (· ▸ le_rfl) fun h ↦ (hns.2.2.1 hu1 h le_rfl).le).trans_eq hns.1).trans
      hle
  have h1_top : (1 : Ordinal.{0}) ≤ sec4F (ω_ 2 + 1) 1 := one_lt_omega1.le.trans omega1_le_sec4F_top
  intro ξ; induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hξ1 hξle x hx1 hxω
    rcases zero_or_succ_or_isSuccLimit ξ with rfl | ⟨ξ', rfl⟩ | hξlim
    · exact absurd hξ1 (by simp)
    · rw [succ_eq_add_one] at hξ1 hξle ⊢
      rcases eq_or_ne ξ' 0 with rfl | hξ'0
      · rw [zero_add] at hξle ⊢
        have h1lt : 1 < sec4Phi η 1 := hns.2.1 1 le_rfl hξle
        have harr := sec4VeblenPhi_smallArrow one_le_two (sec4Phi η 1) (htop le_rfl hξle) h1lt
        exact (sec4VeblenPhi_normal h1_top).le_of_segVal_subset
          (sec4VeblenPhi_normal (htop le_rfl hξle)) (harr (sec4Phi η 1) h1lt le_rfl) hx1 hxω
      · have hξ'1 : 1 ≤ ξ' := one_le_iff_ne_zero.2 hξ'0
        have hξ'lt : ξ' + 1 < sec4Xi η :=
          hξle.lt_of_ne fun heq ↦ not_isSuccLimit_of_add_one heq.symm
            (isSuccLimit_sec4Xi hlim hω1 hle)
        have hΦlt : sec4Phi η (ξ' + 1) < sec4F (ω_ 2 + 1) 1 :=
          ((hns.2.2.1 hξ1 hξ'lt le_rfl).trans_eq hns.1).trans_le hle
        have harr := sec4_prop3 le_rfl (fun _ h ↦ sec4VeblenPhi_normal h.le)
          (fun _ h _ hz ↦ sec4VeblenPhi_values_limit h.le hz)
          (fun _ h hl _ hx ↦ sec4VeblenPhi_arrow hl h.le hx)
          hlim hω1 hle hξ'1 (lt_of_lt_of_le (lt_add_one ξ') hξle) hΦlt
        have hstep_le : sec4Phi η ξ' + 1 ≤ sec4Phi η (ξ' + 1) :=
          add_one_le_of_lt (hns.2.2.1 hξ'1 (lt_add_one ξ') hξle)
        have hsub1 : segVal ω₁ (sec4VeblenPhi (sec4Phi η (ξ' + 1))) ⊆
            segVal ω₁ (sec4VeblenPhi (sec4Phi η ξ' + 1)) := hstep_le.eq_or_lt.elim
          (· ▸ Subset.rfl) fun h ↦ harr (sec4Phi η (ξ' + 1)) h le_rfl
        have hsub2 : segVal ω₁ (sec4VeblenPhi (sec4Phi η (ξ' + 1))) ⊆
            segVal ω₁ (sec4VeblenPhi (ξ' + 1)) := by
          intro z hz
          have htop' : sec4Phi η ξ' ≤ sec4F (ω_ 2 + 1) 1 :=
            htop hξ'1 ((lt_add_one ξ').le.trans hξle)
          have htop_ξ' : ξ' ≤ sec4F (ω_ 2 + 1) 1 :=
            ((lt_add_one ξ').le.trans hξle).trans ((sec4Xi_lt hlim hω1 hle).le.trans hle)
          have hmem_d := hsub1 hz
          rw [sec4VeblenPhi_add_one] at hmem_d ⊢
          have hfp := (mem_segVal_segDeriv_omega1_iff (sec4VeblenPhi_normal htop')).1 hmem_d
          have hle_z := (sec4VeblenPhi_normal htop_ξ').le_apply hfp.1 hfp.2.1
          have hih_z := ih ξ' (lt_add_one ξ') hξ'1 ((lt_add_one ξ').le.trans hξle) z hfp.1 hfp.2.1
          exact (mem_segVal_segDeriv_omega1_iff (sec4VeblenPhi_normal htop_ξ')).2
            ⟨hfp.1, hfp.2.1, le_antisymm (hih_z.trans_eq hfp.2.2) hle_z⟩
        have htop_succ : ξ' + 1 ≤ sec4F (ω_ 2 + 1) 1 :=
          hξle.trans ((sec4Xi_lt hlim hω1 hle).le.trans hle)
        exact (sec4VeblenPhi_normal htop_succ).le_of_segVal_subset
          (sec4VeblenPhi_normal (htop hξ1 hξle)) hsub2 hx1 hxω
    · have hξ_lt_top : ξ ≤ sec4F (ω_ 2 + 1) 1 := hξle.trans ((sec4Xi_lt hlim hω1 hle).le.trans hle)
      have hΦ_eq : IsSuccLimit (sec4Phi η ξ) ∧ sec4Len (sec4Phi η ξ) = sec4Len ξ ∧
          ∀ a < sec4Len ξ, sec4Seq (sec4Phi η ξ) a = sec4Phi η (sec4Seq ξ a) := by
        rcases hξle.eq_or_lt with rfl | hlt
        · rw [hns.1]; exact ⟨hlim, sec4Len_of_omega1_lt hlim hω1 hle,
            fun a _ ↦ sec4Seq_of_omega1_lt hlim hω1 hle a⟩
        · exact sec4Phi_limit_seq hlim hω1 hle hξlim hlt
      have hΦ_top : sec4Phi η ξ ≤ sec4F (ω_ 2 + 1) 1 := htop hξ1 hξle
      rcases (sec4Len_le_omega1 hξlim hξ_lt_top).lt_or_eq with hlen | hlen
      · obtain ⟨hsup1, _, hsup_succ⟩ := sec4VeblenPhi_secondKind_eq_iSup hξlim hξ_lt_top hlen
        obtain ⟨hΦsup1, _, hΦsup_succ⟩ :=
          sec4VeblenPhi_secondKind_eq_iSup hΦ_eq.1 hΦ_top (hΦ_eq.2.1.symm ▸ hlen)
        have hpt : ∀ z, 1 ≤ z → z < ω₁ → sec4VeblenPhi ξ z ≤ sec4VeblenPhi (sec4Phi η ξ) z := by
          intro z; induction z using WellFoundedLT.induction with
          | ind z ihz =>
            intro hz1 hzω
            rcases zero_or_succ_or_isSuccLimit z with rfl | ⟨w, rfl⟩ | hzlim
            · exact absurd hz1 (by simp)
            · rw [succ_eq_add_one] at hz1 hzω ⊢
              rcases eq_or_ne w 0 with rfl | hw0
              · rw [zero_add, hsup1, hΦsup1]
                refine Ordinal.iSup_le fun a ↦ ?_
                have ha_lt := sec4Seq_lt hξlim hξ_lt_top a.2
                have ha1 := one_le_sec4Seq hξlim hξ_lt_top a.2
                have ha_lt_Φ : a.1 < sec4Len (sec4Phi η ξ) := by rw [hΦ_eq.2.1]; exact a.2
                have hle_sup := Ordinal.le_iSup (fun b : Set.Iio (sec4Len (sec4Phi η ξ)) ↦
                  sec4VeblenPhi (sec4Seq (sec4Phi η ξ) b.1) 1) ⟨a.1, ha_lt_Φ⟩
                dsimp only at hle_sup
                rw [hΦ_eq.2.2 a.1 a.2] at hle_sup
                exact (ih _ ha_lt ha1 (ha_lt.le.trans hξle) 1 le_rfl one_lt_omega1).trans hle_sup
              · have hw1 : 1 ≤ w := one_le_iff_ne_zero.2 hw0
                have hwω : w < ω₁ := (lt_add_one w).trans hzω
                rw [(hsup_succ w hw1 hzω).1, (hΦsup_succ w hw1 hzω).1]
                refine Ordinal.iSup_le fun a ↦ ?_
                have ha_lt := sec4Seq_lt hξlim hξ_lt_top a.2
                have ha1 := one_le_sec4Seq hξlim hξ_lt_top a.2
                have ha_lt_Φ : a.1 < sec4Len (sec4Phi η ξ) := by rw [hΦ_eq.2.1]; exact a.2
                have hseq_top : sec4Seq (sec4Phi η ξ) a.1 ≤ sec4F (ω_ 2 + 1) 1 :=
                  (sec4Seq_lt hΦ_eq.1 hΦ_top ha_lt_Φ).le.trans hΦ_top
                have harg1 : 1 ≤ sec4VeblenPhi ξ w + 1 := le_add_self
                have hargω : sec4VeblenPhi ξ w + 1 < ω₁ :=
                  isSuccLimit_omega1.add_one_lt ((sec4VeblenPhi_normal hξ_lt_top).lt hw1 hwω)
                have harg_le : sec4VeblenPhi ξ w + 1 ≤ sec4VeblenPhi (sec4Phi η ξ) w + 1 :=
                  add_le_add (ihz w (lt_add_one w) hw1 hwω) le_rfl
                have hargΦω : sec4VeblenPhi (sec4Phi η ξ) w + 1 < ω₁ :=
                  isSuccLimit_omega1.add_one_lt ((sec4VeblenPhi_normal hΦ_top).lt hw1 hwω)
                have h1 := ih _ ha_lt ha1 (ha_lt.le.trans hξle) _ harg1 hargω
                rw [← hΦ_eq.2.2 a.1 a.2] at h1
                exact (h1.trans ((sec4VeblenPhi_normal hseq_top).monotoneOn harg1 harg_le
                  hargΦω)).trans (Ordinal.le_iSup (fun b : Set.Iio (sec4Len (sec4Phi η ξ)) ↦
                    sec4VeblenPhi (sec4Seq (sec4Phi η ξ) b.1)
                      (sec4VeblenPhi (sec4Phi η ξ) w + 1)) ⟨a.1, ha_lt_Φ⟩)
            · rw [(sec4VeblenPhi_normal hξ_lt_top).limit_eq hz1 hzω hzlim,
                (sec4VeblenPhi_normal hΦ_top).limit_eq hz1 hzω hzlim]
              exact Ordinal.iSup_le fun y ↦ (ihz y.1 y.2.2 y.2.1 (y.2.2.trans hzω)).trans
                (Ordinal.le_iSup (fun u : Set.Ico 1 z ↦ sec4VeblenPhi (sec4Phi η ξ) u.1) y)
        exact hpt x hx1 hxω
      · rw [sec4VeblenPhi_thirdKind hξlim hξ_lt_top hlen hxω,
          sec4VeblenPhi_thirdKind hΦ_eq.1 hΦ_top (hΦ_eq.2.1.trans hlen) hxω,
          hΦ_eq.2.2 x (hlen ▸ hxω)]
        have hx_lt := sec4Seq_lt hξlim hξ_lt_top (hlen ▸ hxω)
        exact ih _ hx_lt (one_le_sec4Seq hξlim hξ_lt_top (hlen ▸ hxω)) (hx_lt.le.trans hξle)
          1 le_rfl one_lt_omega1

/-- Pointwise dominance `sec4VeblenPhi (ω₁ ^ ξ₀) 1 ≤ sec4VeblenPhi (ω₁ ^ ξ₀ * ξ₁) 1` for
`1 ≤ ξ₀`, `1 ≤ ξ₁ < ω₁`, and `ω₁ ^ ξ₀ * ξ₁ ≤ sec4F (ω_ 2 + 1) 1`. -/
lemma sec4VeblenPhi_opow_mul_le {ξ₀ ξ₁ : Ordinal.{0}} (h1ξ₀ : 1 ≤ ξ₀)
    (h1ξ₁ : 1 ≤ ξ₁) (hξ₁ω : ξ₁ < ω₁) (htop : ω₁ ^ ξ₀ * ξ₁ ≤ sec4F (ω_ 2 + 1) 1) :
    sec4VeblenPhi (ω₁ ^ ξ₀) 1 ≤ sec4VeblenPhi (ω₁ ^ ξ₀ * ξ₁) 1 := by
  induction ξ₁ using WellFoundedLT.induction with
  | ind ξ₁ ih =>
    rcases eq_or_lt_of_le h1ξ₁ with rfl | hlt1
    · rw [mul_one]
    · rcases zero_or_succ_or_isSuccLimit ξ₁ with rfl | ⟨c, rfl⟩ | hqlim
      · exact absurd h1ξ₁ (by simp)
      · rw [succ_eq_add_one] at hlt1 hξ₁ω htop ⊢
        have hc1 : 1 ≤ c := one_le_iff_ne_zero.2 fun h ↦ hlt1.ne (by simp [h])
        have hcω : c < ω₁ := (lt_add_one c).trans hξ₁ω
        have htop_c : ω₁ ^ ξ₀ * c ≤ sec4F (ω_ 2 + 1) 1 :=
          ((isNormal_mul_right (opow_pos ξ₀ omega1_pos)).monotone (lt_add_one c).le).trans htop
        have h1β : 1 < ω₁ ^ ξ₀ :=
          one_lt_omega1.trans_le (by simpa using opow_le_opow_right omega1_pos h1ξ₀)
        have hFβ : ω₁ ^ ξ₀ * c + ω₁ ^ ξ₀ = ω₁ ^ ξ₀ * (c + 1) := (mul_add_one (ω₁ ^ ξ₀) c).symm
        have hlt_top : ω₁ ^ ξ₀ * (c + 1) < sec4F (ω_ 2 + 1) 1 := htop.lt_of_ne fun heq ↦
          notMem_segVal0_opow_mul_add (add_pos_of_right zero_lt_one c).ne' hξ₁ω
            (opow_pos ξ₀ omega1_pos) (Or.inl ((lt_add_one 1).trans_le (add_le_add hc1 le_rfl)).ne')
            (by rw [add_zero, heq]; exact (sec4F_mem_segVal_zero_of_mem le_rfl
              ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩))
        have hsmall := sec4VeblenPhi_smallArrow one_le_two (ω₁ ^ ξ₀)
          ((le_mul_left _ (zero_lt_one.trans_le hc1)).trans htop_c) h1β
        have harr := sec4_prop1 le_rfl (fun _ h ↦ sec4VeblenPhi_normal h.le)
          (fun _ h _ hz ↦ sec4VeblenPhi_values_limit h.le hz)
          (fun _ h hl _ hx ↦ sec4VeblenPhi_arrow hl h.le hx)
          le_rfl h1β (fun _ _ _ ↦ le_add_self)
          (fun _ _ _ hab _ ↦ (isNormal_add_right _).strictMono hab)
          (fun _ _ _ ↦ by rw [add_assoc]; exact arrowRel_self _)
          (fun ζ _ hζβ hζl ↦ by
            have hl := isSuccLimit_add (ω₁ ^ ξ₀ * c) hζl
            rcases hζβ.eq_or_lt with rfl | hζ_lt
            · have heq' : ω₁ ^ ξ₀ * c + ω₁ ^ ξ₀ = ω₁ ^ ξ₀ * (c + 1) + 0 := by rw [hFβ, add_zero]
              have hc' := (sec4_cantor_seq h1ξ₀ (add_pos_of_right zero_lt_one c).ne' hξ₁ω
                (opow_pos ξ₀ omega1_pos) (Or.inl ((lt_add_one 1).trans_le (add_le_add hc1
                le_rfl)).ne') hl heq' (hFβ.symm ▸ htop)).2.1 rfl c rfl
              exact ⟨hl, hc'.1, fun x _ ↦ hc'.2 x⟩
            · have h := (sec4_cantor_seq h1ξ₀ (zero_lt_one.trans_le hc1).ne' hcω hζ_lt
                (Or.inr hζl.ne_zero) hl rfl
                (((add_le_add le_rfl hζ_lt.le).trans_eq hFβ).trans htop)).1 hζl
              exact ⟨hl, h.1, fun x _ ↦ h.2 x⟩)
          hsmall (by rw [hFβ]; exact hlt_top)
        rw [hFβ] at harr
        exact (ih c (lt_add_one c) hc1 hcω htop_c).trans
          (sec4VeblenPhi_le_of_arrowRel htop (hFβ ▸ lt_add_of_pos_right _ (opow_pos ξ₀ omega1_pos))
            harr).le
      · have hl : IsSuccLimit (ω₁ ^ ξ₀ * ξ₁) :=
          isSuccLimit_mul_right (opow_pos ξ₀ omega1_pos) hqlim
        have hcs := (sec4_cantor_seq h1ξ₀ hqlim.ne_zero hξ₁ω (opow_pos ξ₀ omega1_pos)
          (Or.inl (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hqlim)).ne') hl
          (add_zero _).symm htop).2.2 rfl hqlim
        have hlen : sec4Len (ω₁ ^ ξ₀ * ξ₁) = ξ₁ := hcs.1.trans (sec4Len_of_le_omega1 hξ₁ω.le)
        have hsup := (sec4VeblenPhi_secondKind_one_eq_iSup hl htop
          (by rw [hlen]; exact hξ₁ω)).1
        have h0 : (0 : Ordinal.{0}) < sec4Len (ω₁ ^ ξ₀ * ξ₁) := by rw [hlen]; exact hqlim.bot_lt
        have hs0 : sec4Seq (ω₁ ^ ξ₀ * ξ₁) 0 = ω₁ ^ ξ₀ := by
          rw [hcs.2 0, sec4Seq_of_le_omega1 hξ₁ω.le, add_zero, mul_one]
        calc sec4VeblenPhi (ω₁ ^ ξ₀) 1 = sec4VeblenPhi (sec4Seq (ω₁ ^ ξ₀ * ξ₁) 0) 1 := by rw [hs0]
          _ ≤ sec4VeblenPhi (ω₁ ^ ξ₀ * ξ₁) 1 := hsup ▸ Ordinal.le_iSup
              (fun x : Set.Iio (sec4Len (ω₁ ^ ξ₀ * ξ₁)) ↦
                sec4VeblenPhi (sec4Seq (ω₁ ^ ξ₀ * ξ₁) x.1) 1) ⟨0, h0⟩

/-- Order comparison on `segVal (ω_ 2) (sec4F ζ)` strictly below `sec4F ω₁ 1` (`main.tex:1382`). -/
lemma sec4VeblenPhi_caseF_mono :
    ∀ η' < sec4F ω₁ 1, ∀ ζ < ω₁, η' ∈ segVal (ω_ 2) (sec4F ζ) →
      sec4VeblenPhi (sec4F ζ 1) 1 ≤ sec4VeblenPhi η' 1 ∧
      (sec4F ζ 1 < η' → sec4VeblenPhi (sec4F ζ 1) 1 < sec4VeblenPhi η' 1) := by
  intro η'; induction η' using WellFoundedLT.induction with
  | ind η' ih =>
    intro hη' ζ hζ hmem
    have htop : η' ≤ sec4F (ω_ 2 + 1) 1 := (hη'.trans sec4F_omega1_one_lt_top).le
    have hζ_le : ζ ≤ ω_ 2 + 1 := (hζ.trans omega1_lt_omega2).le.trans (lt_add_one (ω_ 2)).le
    have hge1 : sec4F ζ 1 ≤ η' := by
      obtain ⟨x, hx1, hx2, rfl⟩ := mem_segVal_iff.1 hmem
      exact (sec4F_isNormalClass hζ_le).monotoneOn le_rfl hx1 hx2
    rcases hge1.eq_or_lt with h_eq | hlt1
    · exact ⟨h_eq ▸ le_rfl, fun h ↦ absurd (h_eq ▸ h) (lt_irrefl _)⟩
    · suffices hstrict : sec4VeblenPhi (sec4F ζ 1) 1 < sec4VeblenPhi η' 1 from
        ⟨hstrict.le, fun _ ↦ hstrict⟩
      have hstep_succ : ∀ {α x : Ordinal.{0}}, α < ω₁ → 1 ≤ x → x + 1 < ω_ 2 →
          η' = sec4F α (x + 1) → ζ ≤ α → sec4VeblenPhi (sec4F ζ 1) 1 < sec4VeblenPhi η' 1 := by
        intro α x hα hx1 hx2 heq hζα
        set η'' := sec4F α x
        have hα2 : α < ω_ 2 := hα.trans omega1_lt_omega2
        have hαl : α ≤ ω_ 2 + 1 := hα2.le.trans (lt_add_one (ω_ 2)).le
        have hη''_lt : η'' < η' := heq ▸ (sec4F_isNormalClass hαl).strictMonoOn hx1
          (lt_add_one x) hx2
        have hη''_mem : η'' ∈ segVal (ω_ 2) (sec4F ζ) :=
          sec4F_segVal_subset hζα hα2 ⟨x, ⟨hx1, (lt_add_one x).trans hx2⟩, rfl⟩
        have harr := sec4VeblenPhi_F_step_arrow hα2.le hx1 hx2
          (heq ▸ (hη'.trans sec4F_omega1_one_lt_top))
        have hlt_phi := sec4VeblenPhi_le_of_arrowRel htop hη''_lt (by simpa only [← heq] using harr)
        exact (ih η'' hη''_lt (hη''_lt.trans hη') ζ hζ hη''_mem).1.trans_lt hlt_phi
      have hω1_lt : ω₁ < η' :=
        (show (ω₁ : Ordinal.{0}) ≤ sec4F ζ 1 by
          simpa [sec4F_zero] using sec4F_zero_le hζ_le le_rfl (one_lt_omega_of_ord 2)).trans_lt
          hlt1
      have hlim : IsSuccLimit η' := sec4F_values_limit hζ_le _ hmem
      have h0 : η' ∈ segVal (ω_ 2) (sec4F 0) := sec4F_mem_segVal_zero_of_mem hζ_le hmem
      have hlast_ge : ζ ≤ sec4LastIndex η' := by
        by_contra! hgt
        exact notMem_segVal_sec4F_of_lastIndex_lt h0 hgt hζ_le hmem
      have hstep_seq_lt : ∀ {a : Ordinal.{0}}, a + 1 < sec4Len η' →
          sec4Len η' < ω₁ → sec4Seq η' a ∈ segVal (ω_ 2) (sec4F ζ) →
          sec4VeblenPhi (sec4F ζ 1) 1 < sec4VeblenPhi η' 1 := by
        intro a ha1 hlen hseq_mem
        have ha : a < sec4Len η' := (lt_add_one a).trans ha1
        have hs_lt := sec4Seq_lt hlim htop ha
        obtain ⟨hsup, hsm⟩ := sec4VeblenPhi_secondKind_one_eq_iSup hlim htop hlen
        have hlt_phi : sec4VeblenPhi (sec4Seq η' a) 1 < sec4VeblenPhi η' 1 :=
          (hsm (show (⟨a, ha⟩ : Set.Iio (sec4Len η')) < ⟨a + 1, ha1⟩ from lt_add_one a)).trans_le
            (hsup ▸ Ordinal.le_iSup (fun y : Set.Iio (sec4Len η') ↦
              sec4VeblenPhi (sec4Seq η' y.1) 1) ⟨a + 1, ha1⟩)
        exact (ih _ hs_lt (hs_lt.trans hη') ζ hζ hseq_mem).1.trans_lt hlt_phi
      rcases sec4_cases_lastIndex_arg hlim hω1_lt htop h0 with
        ⟨ξ'', h1, h2, hli, ha, _, _⟩ | ⟨α', ξ'', hα'2, h1, h2, hli, ha, hlen, hs0, _⟩ |
        ⟨α', hα'2, hidx, hlen, hsn⟩ | ⟨α', ξ'', hα'l, hα'2, h1, h2, hli, ha, hlen, hseq⟩ |
        ⟨α', ξ', ρ, hα'2, hξ'l, hξ'2, hρlt, hli, ha, hρ, hlen, hseq⟩
      · have hζ0 : ζ = 0 := le_antisymm (hli ▸ hlast_ge) bot_le
        have heq : η' = sec4F 0 (ξ'' + 1) := by rw [← hli, ← ha, sec4F_lastIndex_sec4Arg h0]
        exact hstep_succ omega1_pos h1 h2 heq (hζ0 ▸ le_rfl)
      · have hζle : ζ ≤ α' + 1 := hli ▸ hlast_ge
        have heq : η' = sec4F (α' + 1) (ξ'' + 1) := by
          rw [← hli, ← ha, sec4F_lastIndex_sec4Arg h0]
        have hα'1 : α' < ω₁ := (lt_add_one α').trans
          (sec4F_zeta_lt_omega1 (isSuccLimit_omega2.add_one_lt hα'2) le_add_self h2 (heq ▸ hη'))
        rcases hζle.eq_or_lt with rfl | hlt
        · exact hstep_succ (isSuccLimit_omega1.add_one_lt hα'1) h1 h2 heq le_rfl
        · refine hstep_seq_lt (show (0 : Ordinal.{0}) + 1 < sec4Len η' by
            rw [hlen, zero_add]; exact one_lt_omega0) (hlen ▸ omega_lt_omega1) ?_
          rw [hs0]; exact sec4F_segVal_subset (lt_add_one_iff.1 hlt) hα'2 ⟨_, ⟨le_add_self,
            (isSuccLimit_omega 2).add_one_lt ((sec4F_isNormalClass (by gcongr)).lt h1
            ((lt_add_one ξ'').trans h2))⟩, rfl⟩
      · rcases hidx with ⟨hα'lt2, hli, ha⟩ | ⟨rfl, hli, _⟩
        · have heq : η' = sec4F (α' + 1) 1 := by
            rw [← sec4F_omega2 (isSuccLimit_omega2.add_one_lt hα'lt2), ← hli, ← ha,
              sec4F_lastIndex_sec4Arg h0]
          have hζlt : ζ < α' + 1 :=
            sec4F_lt_omega1_arg hζ le_add_self (isSuccLimit_omega2.add_one_lt hα'lt2)
              (by rw [← heq]; exact hlt1)
          refine hstep_seq_lt (show (0 : Ordinal.{0}) + 1 < sec4Len η' by
            rw [hlen, zero_add]; exact one_lt_omega0) (hlen ▸ omega_lt_omega1) ?_
          have hs0 : sec4Seq η' 0 = sec4F α' 1 := by simpa using hsn 0
          rw [hs0]; exact sec4F_segVal_subset (lt_add_one_iff.1 hζlt) hα'lt2
            ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
        · exfalso; have heq : η' = sec4F (ω_ 2 + 1) 1 :=
            (sec4LastIndex_eq_omega2_add_one_iff h0 htop).1 hli
          exact sec4F_omega1_one_lt_top.not_ge (heq ▸ hη'.le)
      · have hζle : ζ ≤ α' := hli ▸ hlast_ge
        have heq : η' = sec4F α' (ξ'' + 1) := by rw [← hli, ← ha, sec4F_lastIndex_sec4Arg h0]
        have hα'1 : α' < ω₁ := sec4F_zeta_lt_omega1 hα'2 le_add_self h2 (heq ▸ hη')
        rcases hζle.eq_or_lt with rfl | hlt
        · exact hstep_succ hα'1 h1 h2 heq le_rfl
        · have hlen_eq : sec4Len η' = α' := by rw [hlen, sec4Len_of_le_omega1 hα'1.le]
          refine hstep_seq_lt (hlen_eq ▸ hα'l.add_one_lt hlt) (hlen_eq ▸ hα'1) ?_
          rw [hseq ζ (by rw [sec4Len_of_le_omega1 hα'1.le]; exact hlt),
            sec4Seq_of_le_omega1 hα'1.le]
          have h1ζ_lt : 1 + ζ < α' := one_add_lt_of_isSuccLimit hα'l hlt
          exact sec4F_segVal_subset le_add_self (h1ζ_lt.trans hα'2) ⟨_, ⟨le_add_self,
            (isSuccLimit_omega 2).add_one_lt ((sec4F_isNormalClass (hα'2.le.trans
              (lt_add_one (ω_ 2)).le)).lt h1 ((lt_add_one ξ'').trans h2))⟩, rfl⟩
      · have heq : η' = sec4F α' ξ' := by rw [← hli, ← ha, sec4F_lastIndex_sec4Arg h0]
        have h1ξ' : 1 ≤ ξ' := one_lt_omega0.le.trans (omega0_le_of_isSuccLimit hξ'l)
        rcases hα'2.eq_or_lt with rfl | hα'lt2
        · have heq' : η' = sec4F ξ' 1 := by rwa [sec4F_omega2 hξ'2] at heq
          have hξ'1 : ξ' < ω₁ := by
            by_contra! hω1
            have hle' : sec4F ω₁ 1 ≤ sec4F ξ' 1 := by
              rw [← sec4F_omega2 omega1_lt_omega2, ← sec4F_omega2 hξ'2]
              exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).monotoneOn one_lt_omega1.le hω1
                hξ'2
            exact hη'.not_ge (heq' ▸ hle')
          have hρ0 : ρ = 0 := by
            rcases (sec4Rho_spec h0 (hli ▸ le_rfl)).2.2 with ⟨_, h⟩ | ⟨μ, h1, h2, _, hlt_μ, _⟩
            · exact hρ.symm.trans h
            · have hge := (sec4F_isNormalClass le_rfl).monotoneOn le_rfl h1 h2
              rw [hli] at hlt_μ
              exact absurd (hlt_μ.trans hη') (sec4F_omega1_one_lt_top.le.trans hge).not_gt
          have hζlt : ζ < ξ' := sec4F_lt_omega1_arg hζ h1ξ' hξ'2 (heq' ▸ hlt1)
          have hlen_eq : sec4Len η' = ξ' := by
            rw [hlen, hρ0, Ordinal.sub_zero, sec4Len_of_le_omega1 hξ'1.le]
          refine hstep_seq_lt (hlen_eq ▸ hξ'l.add_one_lt hζlt) (hlen_eq ▸ hξ'1) ?_
          rw [hseq ζ, hρ0, zero_add, Ordinal.sub_zero, sec4Seq_of_le_omega1 hξ'1.le,
            sec4F_omega2 ((one_add_lt_of_isSuccLimit hξ'l hζlt).trans hξ'2)]
          exact sec4F_segVal_subset le_add_self ((one_add_lt_of_isSuccLimit hξ'l hζlt).trans hξ'2)
            ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
        · have hα'1 : α' < ω₁ := sec4F_zeta_lt_omega1 hα'lt2 h1ξ' hξ'2 (heq ▸ hη')
          have hζle : ζ ≤ α' := hli ▸ hlast_ge
          have hd_lim : IsSuccLimit (ξ' - ρ) := isSuccLimit_sub hξ'l.isSuccPrelimit hρlt
          have hd_top : ξ' - ρ ≤ sec4F (ω_ 2 + 1) 1 :=
            (sub_le_self ξ' ρ).trans ((heq ▸ (sec4F_isNormalClass (hα'lt2.le.trans
              (lt_add_one (ω_ 2)).le)).le_apply h1ξ' hξ'2).trans htop)
          have hsub_lt2 : ∀ x < sec4Len (ξ' - ρ), ρ + sec4Seq (ξ' - ρ) x < ω_ 2 := fun x hx ↦ by
            calc ρ + sec4Seq (ξ' - ρ) x < ρ + (ξ' - ρ) :=
                (isNormal_add_right ρ).strictMono (sec4Seq_lt hd_lim hd_top hx)
              _ = ξ' := Ordinal.add_sub_cancel_of_le hρlt.le
              _ < ω_ 2 := hξ'2
          rcases (sec4Len_le_omega1 hd_lim hd_top).lt_or_eq with hdl | hdl
          · refine hstep_seq_lt (show (0 : Ordinal.{0}) + 1 < sec4Len η' by
              rw [hlen, zero_add]
              exact one_lt_omega0.trans_le (omega0_le_of_isSuccLimit (isSuccLimit_sec4Len hd_lim
                hd_top))) (hlen ▸ hdl) ?_
            have h0d := sec4Len_pos hd_lim hd_top
            rw [hseq 0]
            exact sec4F_segVal_subset hζle hα'lt2 ⟨_, ⟨(one_le_sec4Seq hd_lim hd_top h0d).trans
              le_add_self, hsub_lt2 0 h0d⟩, rfl⟩
          · have hlen_eq : sec4Len η' = ω₁ := hlen.trans hdl
            have h1d : 1 < sec4Len (ξ' - ρ) := hdl ▸ one_lt_omega1
            set η'' := sec4Seq η' 1
            have hs1_lt : η'' < η' := sec4Seq_lt hlim htop (hlen_eq ▸ one_lt_omega1)
            have hs1_eq : η'' = sec4F α' (ρ + sec4Seq (ξ' - ρ) 1) := hseq 1
            have hs1_mem : η'' ∈ segVal (ω_ 2) (sec4F ζ) := by
              rw [hs1_eq]
              exact sec4F_segVal_subset hζle hα'lt2 ⟨ρ + sec4Seq (ξ' - ρ) 1,
                ⟨(one_le_sec4Seq hd_lim hd_top h1d).trans le_add_self, hsub_lt2 1 h1d⟩, rfl⟩
            have h2_le := two_le_sec4Seq_one hd_lim hd_top
            have h1_lt_arg : 1 < ρ + sec4Seq (ξ' - ρ) 1 :=
              (one_lt_two.trans_le h2_le).trans_le le_add_self
            have hgt_F1 : sec4F ζ 1 < η'' := by
              have hle1 : sec4F ζ 1 ≤ sec4F α' 1 := by
                rcases eq_or_ne ζ α' with rfl | _
                · exact le_rfl
                · rcases eq_or_lt_of_le (bot_le : 0 ≤ ζ) with rfl | hζ0
                  · simpa [sec4F_zero] using sec4F_zero_le (hα'lt2.le.trans (lt_add_one (ω_ 2)).le)
                      le_rfl (one_lt_omega_of_ord 2)
                  · rw [← sec4F_omega2 (hζ.trans omega1_lt_omega2),
                      ← sec4F_omega2 (hα'1.trans omega1_lt_omega2)]
                    exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).monotoneOn
                      (one_le_iff_pos.2 hζ0) hζle (hα'1.trans omega1_lt_omega2)
              have hlt_a := (sec4F_isNormalClass (hα'lt2.le.trans
                (lt_add_one (ω_ 2)).le)).strictMonoOn le_rfl h1_lt_arg (hsub_lt2 1 h1d)
              exact hle1.trans_lt (hs1_eq ▸ hlt_a)
            rw [sec4VeblenPhi_thirdKind hlim htop hlen_eq one_lt_omega1]
            exact (ih η'' hs1_lt (hs1_lt.trans hη') ζ hζ hs1_mem).2 hgt_F1

/-! ### §4.4 Proposition 4 -/

private lemma sec4_prop4_caseG_sub {ζ ξ' ρ η : Ordinal.{0}} (hζ : ζ < ω_ 2)
    (hlim : IsSuccLimit η) (hω1 : ω₁ < η) (hη : η < sec4F ω₁ 1) (hξ'l : IsSuccLimit ξ')
    (hξ'2 : ξ' < ω_ 2) (hρlt : ρ < ξ') (hηeq : η = sec4F ζ ξ') (hξeq : sec4Xi η = ξ' - ρ)
    (hΦeq : sec4Phi η = fun x ↦ sec4F ζ (ρ + x))
    (hgap : (η < sec4F (ζ + 1) 1 ∧ ρ = 0) ∨ ∃ μ, 1 ≤ μ ∧ μ < ω_ 2 ∧ ρ = sec4F (ζ + 1) μ ∧
      sec4F (ζ + 1) μ < η ∧ η < sec4F (ζ + 1) (μ + 1))
    (ih : ∀ η' < η, η' < sec4F ω₁ 1 → IsSuccLimit η' → sec4Len η' < ω₁ →
      sec4VeblenPhi η' 1 = sec4Len η' →
      ∃ ηt : Ordinal.{0}, IsSuccLimit ηt ∧ sec4Len ηt = ω₁ ∧ η' < ηt ∧ ηt ≤ sec4F ω₁ 1 ∧
        (∀ x < sec4Len η', sec4Seq ηt x = sec4Seq η' x) ∧
        sec4Seq ηt (sec4Len η') = η' ∧ sec4Len η' ∈ segVal ω₁ (sec4VeblenPhi (ηt + 1)))
    (hlen : sec4Len η < ω₁) (hphi : sec4VeblenPhi η 1 = sec4Len η) :
    ∃ ηt : Ordinal.{0}, IsSuccLimit ηt ∧ sec4Len ηt = ω₁ ∧ η < ηt ∧ ηt ≤ sec4F ω₁ 1 ∧
      (∀ x < sec4Len η, sec4Seq ηt x = sec4Seq η x) ∧
      sec4Seq ηt (sec4Len η) = η ∧ sec4Len η ∈ segVal ω₁ (sec4VeblenPhi (ηt + 1)) := by
  have htop : η ≤ sec4F (ω_ 2 + 1) 1 := (hη.trans sec4F_omega1_one_lt_top).le
  have h1ξ' : 1 ≤ ξ' := one_lt_omega0.le.trans (omega0_le_of_isSuccLimit hξ'l)
  have hζ1 : ζ < ω₁ := sec4F_zeta_lt_omega1 hζ h1ξ' hξ'2 (hηeq ▸ hη)
  set ξ := ξ' - ρ
  have hξ_lim : IsSuccLimit ξ := hξeq ▸ isSuccLimit_sec4Xi hlim hω1 htop
  have hξ_lt : ξ < η := hξeq ▸ sec4Xi_lt hlim hω1 htop
  have hξ_lt1 : ξ < sec4F ω₁ 1 := hξ_lt.trans hη
  have hlen_eq : sec4Len η = sec4Len ξ := hξeq ▸ sec4Len_of_omega1_lt hlim hω1 htop
  have hξ_phi : sec4VeblenPhi ξ 1 = sec4Len ξ := by
    have hle1 := (sec4VeblenPhi_le_of_phi hlim hω1 htop (sec4Xi η)
      (one_lt_omega0.le.trans (omega0_le_of_isSuccLimit (isSuccLimit_sec4Xi hlim hω1 htop)))
      le_rfl 1 le_rfl one_lt_omega1).trans_eq (congrFun (congrArg sec4VeblenPhi
      (sec4Phi_apply_xi hlim hω1 htop)) 1)
    have hle1' : sec4VeblenPhi ξ 1 ≤ sec4Len ξ := by
      have h := hξeq ▸ hle1
      rwa [hphi, hlen_eq] at h
    have hge1 := sec4VeblenPhi_tau_le_phi_one hξ_lim
      (hξ_lt1.le.trans sec4F_omega1_one_lt_top.le) (hlen_eq ▸ hlen)
    exact le_antisymm hle1' hge1
  obtain ⟨ξt, hξt_lim, hξt_len, hξt_gt, hξt_le, hξt_seq, hξt_end, _⟩ :=
    ih ξ hξ_lt hξ_lt1 hξ_lim (hlen_eq ▸ hlen) hξ_phi
  have hζp1_2 : ζ + 1 < ω_ 2 := isSuccLimit_omega2.add_one_lt hζ
  have hζp1_1 : ζ + 1 < ω₁ := isSuccLimit_omega1.add_one_lt hζ1
  have hB : ∃ B, B < sec4F ω₁ 1 ∧ B ∈ segVal (ω_ 2) (sec4F (ζ + 1)) ∧ η < B ∧ ρ < B ∧
      ((B = sec4F (ζ + 1) 1 ∧ ρ = 0) ∨ ∃ μ, 1 ≤ μ ∧ μ < ω_ 2 ∧ ρ = sec4F (ζ + 1) μ ∧
        ρ < η ∧ B = sec4F (ζ + 1) (μ + 1)) := by
    rcases hgap with ⟨hlt, hρ0⟩ | ⟨μ, hμ1, hμ2, hρe, hlt_η, hlt_hi⟩
    · refine ⟨sec4F (ζ + 1) 1, ?_, ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩, hlt,
        hρ0 ▸ zero_lt_one.trans_le ((sec4F_isNormalClass (hζp1_2.le.trans
          (lt_add_one (ω_ 2)).le)).one_le le_rfl (one_lt_omega_of_ord 2)), Or.inl ⟨rfl, hρ0⟩⟩
      rw [← sec4F_omega2 hζp1_2, ← sec4F_omega2 omega1_lt_omega2]
      exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).strictMonoOn
        le_add_self hζp1_1 omega1_lt_omega2
    · have hnorm1 := sec4F_isNormalClass (hζp1_2.le.trans (lt_add_one (ω_ 2)).le)
      have hμ_lt1 : μ < sec4F ω₁ 1 := by
        have hlt_fp : sec4F (ζ + 1) μ < sec4F (ζ + 1) (sec4F ω₁ 1) :=
          (sec4F_fp_omega1_one hζp1_1).symm ▸ (hlt_η.trans hη)
        have h1_F : 1 ≤ sec4F ω₁ 1 := one_lt_omega1.le.trans (by
          simpa [sec4F_zero] using sec4F_zero_le (omega1_lt_omega2.le.trans
            (lt_add_one (ω_ 2)).le) le_rfl (one_lt_omega_of_ord 2))
        exact (hnorm1.lt_iff hμ1 hμ2 h1_F sec4F_omega1_one_lt_omega2).1 hlt_fp
      have hμ1_lt : sec4F (ζ + 1) (μ + 1) < sec4F ω₁ 1 := (sec4F_fp_omega1_one hζp1_1) ▸
        hnorm1.strictMonoOn (hμ1.trans le_self_add) (sec4F_omega1_one_lim.add_one_lt hμ_lt1)
          sec4F_omega1_one_lt_omega2
      exact ⟨sec4F (ζ + 1) (μ + 1), hμ1_lt, ⟨μ + 1, ⟨hμ1.trans le_self_add,
        isSuccLimit_omega2.add_one_lt hμ2⟩, rfl⟩, hlt_hi, hρe ▸ (hlt_η.trans hlt_hi),
        Or.inr ⟨μ, hμ1, hμ2, hρe, hρe ▸ hlt_η, rfl⟩⟩
  obtain ⟨B, hB_lt1, hB_mem, hηB, hρB, hB_cases⟩ := hB
  rcases lt_or_ge ξt B with hltB | hgeB
  · have hB0 := sec4F_mem_segVal_zero_of_mem (hζp1_2.le.trans (lt_add_one (ω_ 2)).le) hB_mem
    have hsum_ltB : ρ + ξt < B := by
      calc ρ + ξt < ρ + B := (isNormal_add_right ρ).strictMono hltB
        _ = B := (sec4_prop2 (Or.inl hB0) hρB).1
    have hB2 : B < ω_ 2 := hB_lt1.trans sec4F_omega1_one_lt_omega2
    have hsum_lt2 : ρ + ξt < ω_ 2 := hsum_ltB.trans hB2
    have h1_sum : 1 < ρ + ξt :=
      (one_lt_omega1.trans_le (hξt_len ▸ sec4Len_le_self hξt_lim
        (hξt_le.trans sec4F_omega1_one_lt_top.le))).trans_le le_add_self
    set ηt := sec4F ζ (ρ + ξt)
    have hB_fp : sec4F ζ B = B := ((sec4F_apply_eq_self_iff hζ.le).2 hB_mem).2.2
    have hηt_ltB : ηt < B := hB_fp ▸ (sec4F_isNormalClass (hζ.le.trans (lt_add_one (ω_ 2)).le)
      ).strictMonoOn h1_sum.le hsum_ltB hB2
    have hηt_lt1 : ηt < sec4F ω₁ 1 := hηt_ltB.trans hB_lt1
    have hη_lt_ηt : η < ηt := by
      have hξ'_lt : ξ' < ρ + ξt := by
        calc ξ' = ρ + (ξ' - ρ) := (Ordinal.add_sub_cancel_of_le hρlt.le).symm
          _ < ρ + ξt := (isNormal_add_right ρ).strictMono hξt_gt
      exact hηeq ▸ (sec4F_isNormalClass (hζ.le.trans (lt_add_one (ω_ 2)).le)).strictMonoOn
        h1ξ' hξ'_lt hsum_lt2
    have hcg := sec4_caseG_seq hζ.le hξt_lim h1_sum hsum_lt2 rfl (hω1.trans hη_lt_ηt)
      (hηt_lt1.trans sec4F_omega1_one_lt_top).le (hB_cases.elim
        (fun h ↦ Or.inl ⟨h.1 ▸ hηt_ltB, h.2⟩)
        fun ⟨μ, h1, h2, hρe, hlt_η, hBeq⟩ ↦
          Or.inr ⟨μ, h1, h2, hρe, hρe ▸ (hlt_η.trans hη_lt_ηt), hBeq ▸ hηt_ltB⟩)
    have hηt_len : sec4Len ηt = ω₁ := hcg.2.1.trans hξt_len
    have hseq_eta : ∀ x, sec4Seq η x = sec4F ζ (ρ + sec4Seq ξ x) := fun x ↦ by
      rw [sec4Seq_of_omega1_lt hlim hω1 htop, hΦeq, hξeq]
    have hηt_end : sec4Seq ηt (sec4Len η) = η := by
      rw [hcg.2.2 (sec4Len η), hlen_eq, hξt_end, Ordinal.add_sub_cancel_of_le hρlt.le, ← hηeq]
    refine ⟨ηt, hcg.1, hηt_len, hη_lt_ηt, hηt_lt1.le,
      fun x hx ↦ by rw [hcg.2.2 x, hξt_seq x (hlen_eq ▸ hx), hseq_eta], hηt_end, ?_⟩
    rw [sec4VeblenPhi_add_one]
    have ht_top := hηt_lt1.le.trans sec4F_omega1_one_lt_top.le
    refine (mem_segVal_segDeriv_omega1_iff (sec4VeblenPhi_normal ht_top)).2
      ⟨one_le_iff_pos.2 (sec4Len_pos hlim htop), hlen, ?_⟩
    rw [sec4VeblenPhi_thirdKind hcg.1 ht_top hηt_len hlen, hηt_end, hphi]
  · exfalso
    have hη_lt_ξt : η < ξt := hηB.trans_le hgeB
    have hξt_top : ξt ≤ sec4F (ω_ 2 + 1) 1 := hξt_le.trans sec4F_omega1_one_lt_top.le
    have hsub := sec4VeblenPhi_arrow_above hξt_lim hξt_top (hξt_len ▸ (hlen_eq ▸ hlen))
      (by rwa [hξt_end]) hη_lt_ξt
    have hlt_phi := sec4VeblenPhi_one_lt_of_deriv htop (by rwa [hξt_end])
      (hsub ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩)
    rw [hξt_end] at hlt_phi
    have htau_le := sec4VeblenPhi_tau_le_phi_one hξ_lim
      (hξ_lt1.le.trans sec4F_omega1_one_lt_top.le) (hlen_eq ▸ hlen)
    exact (htau_le.trans_lt hlt_phi).ne (hphi.trans hlen_eq).symm

/-- §4.4 Proposition 4 (`main.tex:1319–1406`): if `η < sec4F ω₁ 1` is of the second kind and
`sec4VeblenPhi η 1 = sec4Len η`, there exists third-kind `ηt` (`η < ηt ≤ sec4F ω₁ 1`) such that
`sec4Seq ηt x = sec4Seq η x` for `x < sec4Len η`, `sec4Seq ηt (sec4Len η) = η`, and
`sec4Len η ∈ segVal ω₁ (sec4VeblenPhi (ηt + 1))`. -/
theorem sec4_prop4 {η : Ordinal.{0}} (hη : η < sec4F ω₁ 1) (hlim : IsSuccLimit η)
    (hlen : sec4Len η < ω₁) (hphi : sec4VeblenPhi η 1 = sec4Len η) :
    ∃ ηt : Ordinal.{0}, IsSuccLimit ηt ∧ sec4Len ηt = ω₁ ∧ η < ηt ∧ ηt ≤ sec4F ω₁ 1 ∧
      (∀ x < sec4Len η, sec4Seq ηt x = sec4Seq η x) ∧
      sec4Seq ηt (sec4Len η) = η ∧ sec4Len η ∈ segVal ω₁ (sec4VeblenPhi (ηt + 1)) := by
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    have htop : η ≤ sec4F (ω_ 2 + 1) 1 := (hη.trans sec4F_omega1_one_lt_top).le
    have hmem_succ : ∀ {ηt : Ordinal.{0}}, IsSuccLimit ηt → ηt ≤ sec4F ω₁ 1 →
        sec4Len ηt = ω₁ → sec4Seq ηt (sec4Len η) = η →
        sec4Len η ∈ segVal ω₁ (sec4VeblenPhi (ηt + 1)) := fun {ηt} htl htle htlen htend ↦ by
      rw [sec4VeblenPhi_add_one]
      have ht_top : ηt ≤ sec4F (ω_ 2 + 1) 1 := htle.trans sec4F_omega1_one_lt_top.le
      refine (mem_segVal_segDeriv_omega1_iff (sec4VeblenPhi_normal ht_top)).2
        ⟨one_le_iff_pos.2 (sec4Len_pos hlim htop), hlen, ?_⟩
      rw [sec4VeblenPhi_thirdKind htl ht_top htlen hlen, htend, hphi]
    rcases lt_or_ge η ω₁ with hω1 | hω1
    · have hω1_leF : (ω₁ : Ordinal.{0}) ≤ sec4F ω₁ 1 := by
        simpa [sec4F_zero] using sec4F_zero_le
          (omega1_lt_omega2.le.trans (lt_add_one (ω_ 2)).le) le_rfl (one_lt_omega_of_ord 2)
      have hend : sec4Seq ω₁ (sec4Len η) = η := by
        rw [sec4Seq_of_le_omega1 le_rfl, sec4Len_of_le_omega1 hω1.le,
          one_add_of_omega0_le (omega0_le_of_isSuccLimit hlim)]
      exact ⟨ω₁, isSuccLimit_omega1, sec4Len_of_le_omega1 le_rfl, hω1, hω1_leF,
        fun x _ ↦ by rw [sec4Seq_of_le_omega1 le_rfl, sec4Seq_of_le_omega1 hω1.le], hend,
        hmem_succ isSuccLimit_omega1 hω1_leF (sec4Len_of_le_omega1 le_rfl) hend⟩
    · have hω1_lt : ω₁ < η := hω1.lt_of_ne fun h ↦ by
        rw [← h, sec4Len_of_le_omega1 le_rfl] at hlen; exact hlen.false
      rcases sec4_cases_spec hlim hω1_lt htop with
        ⟨ξ₀, ξ₁, ξ₂, h1ξ₀, hξ₀2, h1ξ₁, hξ₁lt, hξ₂l, hξ₂lt, hηeq, hξeq, hΦeq⟩ |
        ⟨ξ₀, ξ₁', h1ξ₀, hξ₀2, h1ξ₁', hξ₁'lt, hηeq, hξeq, hΦeq⟩ |
        ⟨ξ₀, ξ₁, h1ξ₀, hξ₀2, hξ₁l, hξ₁lt, hηeq, hξeq, hΦeq⟩ |
        ⟨ξ'', _, _, _, hξeq, _⟩ |
        ⟨_, _, _, _, _, _, hξeq, _, _⟩ |
        ⟨_, _, _, hξeq, _, _⟩ |
        ⟨ζ, ξ'', hζl, hζ2, h1ξ'', hξ''2, hηeq, hξeq, _, _⟩ |
        ⟨ζ, ξ', ρ, hζ2, hξ'l, hξ'2, hρlt, hgap, hηeq, hξeq, hΦeq⟩
      · -- Case A
        have hξ₂_lt_η : ξ₂ < η := hηeq ▸ hξ₂lt.trans_le ((le_mul_left _
          (zero_lt_one.trans_le h1ξ₁)).trans le_self_add)
        have hlen_eq : sec4Len η = sec4Len ξ₂ := hξeq ▸ sec4Len_of_omega1_lt hlim hω1_lt htop
        have hξ₂_phi : sec4VeblenPhi ξ₂ 1 = sec4Len ξ₂ := by
          have hle1 := (sec4VeblenPhi_le_of_phi hlim hω1_lt htop (sec4Xi η)
            (hξeq ▸ (one_lt_omega0.le.trans (omega0_le_of_isSuccLimit hξ₂l))) le_rfl
            1 le_rfl one_lt_omega1).trans_eq (congrFun (congrArg sec4VeblenPhi
            (sec4Phi_apply_xi hlim hω1_lt htop)) 1)
          have hle1' : sec4VeblenPhi ξ₂ 1 ≤ sec4Len ξ₂ := by
            have h := hξeq ▸ hle1
            rwa [hphi, hlen_eq] at h
          have hge1 := sec4VeblenPhi_tau_le_phi_one hξ₂l
            ((hξ₂_lt_η.trans hη).trans sec4F_omega1_one_lt_top).le (hlen_eq ▸ hlen)
          exact le_antisymm hle1' hge1
        obtain ⟨xit, hxitl, hxitlen, hxitgt, hxitle, hxitseq, hxitend, _⟩ :=
          ih ξ₂ hξ₂_lt_η (hξ₂_lt_η.trans hη) hξ₂l (hlen_eq ▸ hlen) hξ₂_phi
        rcases le_or_gt xit (ω₁ ^ ξ₀) with hle_pow | hgt_pow
        · have hpow_lt1 : ω₁ ^ (ξ₀ + 1) < sec4F ω₁ 1 :=
            opow_add_one_lt_sec4F_omega1_one (hηeq ▸ (le_mul_left _ (zero_lt_one.trans_le
              h1ξ₁)).trans_lt (lt_add_of_pos_right _ hξ₂l.bot_lt)) hη
          set ηt := ω₁ ^ ξ₀ * ξ₁ + xit
          have hηt_lt_next : ηt < ω₁ ^ (ξ₀ + 1) := by
            have h1 : ηt ≤ ω₁ ^ ξ₀ * ξ₁ + ω₁ ^ ξ₀ := by dsimp only [ηt]; gcongr
            rw [← mul_add_one] at h1
            have h2 := (isNormal_mul_right (opow_pos ξ₀ omega1_pos)).strictMono
              (isSuccLimit_omega1.add_one_lt hξ₁lt)
            exact h1.trans_lt (h2.trans_eq (opow_add_one ω₁ ξ₀).symm)
          have hηt_lt1 : ηt < sec4F ω₁ 1 := hηt_lt_next.trans hpow_lt1
          have hηt_lim : IsSuccLimit ηt := isSuccLimit_add _ hxitl
          have hlen_seq : sec4Len ηt = ω₁ ∧ ∀ x, sec4Seq ηt x = ω₁ ^ ξ₀ * ξ₁ + sec4Seq xit x := by
            rcases hle_pow.eq_or_lt with heq | hlt_pow
            · have hηt_eq : ηt = ω₁ ^ ξ₀ * (ξ₁ + 1) + 0 := by
                dsimp only [ηt]; rw [heq, ← mul_add_one, add_zero]
              have hp := (sec4_cantor_seq h1ξ₀ (add_pos_of_right zero_lt_one ξ₁).ne'
                (isSuccLimit_omega1.add_one_lt hξ₁lt) (opow_pos ξ₀ omega1_pos)
                (Or.inl ((lt_add_one 1).trans_le (add_le_add h1ξ₁ le_rfl)).ne') hηt_lim hηt_eq
                (hηt_lt1.trans sec4F_omega1_one_lt_top).le).2.1 rfl ξ₁ rfl
              exact ⟨(heq ▸ hp.1).trans hxitlen, fun x ↦ (hp.2 x).trans (by rw [heq])⟩
            · have hp := (sec4_cantor_seq h1ξ₀ (zero_lt_one.trans_le h1ξ₁).ne' hξ₁lt hlt_pow
                (Or.inr hxitl.ne_zero) hηt_lim rfl
                (hηt_lt1.trans sec4F_omega1_one_lt_top).le).1 hxitl
              exact ⟨hp.1.trans hxitlen, hp.2⟩
          have hseq_eta : ∀ x, sec4Seq η x = ω₁ ^ ξ₀ * ξ₁ + sec4Seq ξ₂ x := fun x ↦ by
            rw [sec4Seq_of_omega1_lt hlim hω1_lt htop, hΦeq, hξeq]
          have hη_lt_ηt : η < ηt := by
            rw [hηeq]; exact (add_lt_add_iff_left _).2 hxitgt
          have hηt_end : sec4Seq ηt (sec4Len η) = η := by
            rw [hlen_seq.2, hlen_eq, hxitend, hηeq]
          exact ⟨ηt, hηt_lim, hlen_seq.1, hη_lt_ηt, hηt_lt1.le,
            fun x hx ↦ by rw [hlen_seq.2, hxitseq x (hlen_eq ▸ hx), hseq_eta], hηt_end,
            hmem_succ hηt_lim hηt_lt1.le hlen_seq.1 hηt_end⟩
        · exfalso
          have hη1 : ω₁ ^ ξ₀ * ξ₁ + ξ₂ ≤ sec4F (ω_ 2 + 1) 1 := hηeq ▸ htop
          have hη_lt1 : ω₁ ^ ξ₀ * ξ₁ + ξ₂ < sec4F (ω_ 2 + 1) 1 :=
            hηeq ▸ hη.trans sec4F_omega1_one_lt_top
          have hxittop := hxitle.trans sec4F_omega1_one_lt_top.le
          have hsub := sec4VeblenPhi_arrow_above hxitl hxittop (hxitlen ▸ (hlen_eq ▸ hlen))
            (by rwa [hxitend]) hgt_pow
          have hpow_top : ω₁ ^ ξ₀ ≤ sec4F (ω_ 2 + 1) 1 :=
            (hgt_pow.le.trans hxitle).trans sec4F_omega1_one_lt_top.le
          have h1 := sec4VeblenPhi_one_lt_of_deriv hpow_top (by rwa [hxitend])
            (hsub ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩)
          rw [hxitend] at h1
          have h2 := sec4VeblenPhi_opow_mul_le h1ξ₀ h1ξ₁ hξ₁lt (le_self_add.trans hη1)
          have htop1 : ω₁ ^ ξ₀ * ξ₁ + 1 ≤ sec4F (ω_ 2 + 1) 1 :=
            (add_le_add le_rfl (one_lt_omega0.le.trans (omega0_le_of_isSuccLimit hξ₂l))).trans hη1
          have h3 : sec4VeblenPhi (ω₁ ^ ξ₀ * ξ₁) 1 < sec4VeblenPhi (ω₁ ^ ξ₀ * ξ₁ + 1) 1 :=
            sec4VeblenPhi_one_lt_of_deriv htop1 (lt_add_one _) (by
              rw [sec4VeblenPhi_add_one]; exact ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩)
          have harr := sec4_prop1 le_rfl (fun _ h ↦ sec4VeblenPhi_normal h.le)
            (fun _ h _ hz ↦ sec4VeblenPhi_values_limit h.le hz)
            (fun _ h hl _ hx ↦ sec4VeblenPhi_arrow hl h.le hx)
            le_rfl (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hξ₂l))
            (fun _ _ _ ↦ le_add_self) (fun _ _ _ hab _ ↦ (isNormal_add_right _).strictMono hab)
            (fun _ _ _ ↦ by rw [add_assoc]; exact arrowRel_self _)
            (fun ζ _ hζlt hζl ↦ by
              have hl := isSuccLimit_add (ω₁ ^ ξ₀ * ξ₁) hζl
              have hc := (sec4_cantor_seq h1ξ₀ (zero_lt_one.trans_le h1ξ₁).ne' hξ₁lt
                (hζlt.trans_lt hξ₂lt) (Or.inr hζl.ne_zero) hl rfl
                ((add_le_add le_rfl hζlt).trans hη1)).1 hζl
              exact ⟨hl, hc.1, fun x _ ↦ hc.2 x⟩)
            (sec4VeblenPhi_smallArrow one_le_two ξ₂ ((hξ₂_lt_η.trans hη).trans
              sec4F_omega1_one_lt_top).le (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hξ₂l)))
            hη_lt1
          rw [← hηeq] at harr
          have h4 := harr.subset (hηeq ▸ (add_lt_add_iff_left _).2
            (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hξ₂l)))
          have h5 : sec4VeblenPhi (ω₁ ^ ξ₀ * ξ₁ + 1) 1 ≤ sec4VeblenPhi η 1 :=
            (sec4VeblenPhi_normal htop1).le_of_segVal_subset
              (sec4VeblenPhi_normal htop) h4 le_rfl one_lt_omega1
          have htau := sec4VeblenPhi_tau_le_phi_one hξ₂l
            ((hξ₂_lt_η.trans hη).trans sec4F_omega1_one_lt_top).le (hlen_eq ▸ hlen)
          exact ((htau.trans_lt h1).trans (h2.trans_lt (h3.trans_le h5))).ne
            (hphi.trans hlen_eq).symm
      · -- Case B
        exfalso
        have hη1 : ω₁ ^ ξ₀ * (ξ₁' + 1) ≤ sec4F (ω_ 2 + 1) 1 := hηeq ▸ htop
        have hlen_eq : sec4Len η = sec4Len (ω₁ ^ ξ₀) := hξeq ▸ sec4Len_of_omega1_lt hlim hω1_lt htop
        have hpow_lim : IsSuccLimit (ω₁ ^ ξ₀) :=
          isSuccLimit_opow_left isSuccLimit_omega1 (zero_lt_one.trans_le h1ξ₀).ne'
        have h1β : 1 < ω₁ ^ ξ₀ :=
          one_lt_omega1.trans_le (by simpa using opow_le_opow_right omega1_pos h1ξ₀)
        have hpow_lt : ω₁ ^ ξ₀ < η := hηeq ▸ ((mul_one _).symm.trans_lt
          ((isNormal_mul_right (opow_pos ξ₀ omega1_pos)).strictMono
            ((lt_add_one 1).trans_le (add_le_add h1ξ₁' le_rfl))))
        have hpow_top : ω₁ ^ ξ₀ ≤ sec4F (ω_ 2 + 1) 1 := hpow_lt.le.trans htop
        have htau := sec4VeblenPhi_tau_le_phi_one hpow_lim hpow_top (hlen_eq ▸ hlen)
        have h2 := sec4VeblenPhi_opow_mul_le h1ξ₀ h1ξ₁' ((lt_add_one ξ₁').trans hξ₁'lt)
          (((isNormal_mul_right (opow_pos ξ₀ omega1_pos)).monotone
            (lt_add_one ξ₁').le).trans hη1)
        have htop1 : ω₁ ^ ξ₀ * ξ₁' + 1 ≤ sec4F (ω_ 2 + 1) 1 := by
          rw [mul_add_one] at hη1; exact (add_le_add le_rfl h1β.le).trans hη1
        have h3 : sec4VeblenPhi (ω₁ ^ ξ₀ * ξ₁') 1 < sec4VeblenPhi (ω₁ ^ ξ₀ * ξ₁' + 1) 1 :=
          sec4VeblenPhi_one_lt_of_deriv htop1 (lt_add_one _) (by
            rw [sec4VeblenPhi_add_one]; exact ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩)
        have harr := sec4_prop1 le_rfl (fun _ h ↦ sec4VeblenPhi_normal h.le)
          (fun _ h _ hz ↦ sec4VeblenPhi_values_limit h.le hz)
          (fun _ h hl _ hx ↦ sec4VeblenPhi_arrow hl h.le hx)
          le_rfl h1β
          (fun _ _ _ ↦ le_add_self) (fun _ _ _ hab _ ↦ (isNormal_add_right _).strictMono hab)
          (fun _ _ _ ↦ by rw [add_assoc]; exact arrowRel_self _)
          (fun ζ _ hζlt hζl ↦ by
            have hl := isSuccLimit_add (ω₁ ^ ξ₀ * ξ₁') hζl
            rcases hζlt.eq_or_lt with rfl | hζ_lt
            · have heq' : ω₁ ^ ξ₀ * ξ₁' + ω₁ ^ ξ₀ = ω₁ ^ ξ₀ * (ξ₁' + 1) + 0 := by
                rw [mul_add_one, add_zero]
              have hc := (sec4_cantor_seq h1ξ₀ (add_pos_of_right zero_lt_one ξ₁').ne' hξ₁'lt
                (opow_pos ξ₀ omega1_pos) (Or.inl ((lt_add_one 1).trans_le (add_le_add h1ξ₁'
                le_rfl)).ne') hl heq' (by rw [mul_add_one] at hη1; exact hη1)).2.1 rfl ξ₁' rfl
              exact ⟨hl, hc.1, fun x _ ↦ hc.2 x⟩
            · have hc := (sec4_cantor_seq h1ξ₀ (zero_lt_one.trans_le h1ξ₁').ne'
                ((lt_add_one ξ₁').trans hξ₁'lt) hζ_lt (Or.inr hζl.ne_zero) hl rfl
                (by rw [mul_add_one] at hη1; exact (add_le_add le_rfl hζ_lt.le).trans hη1)).1
                hζl
              exact ⟨hl, hc.1, fun x _ ↦ hc.2 x⟩)
          (sec4VeblenPhi_smallArrow one_le_two (ω₁ ^ ξ₀) hpow_top h1β)
          (by rw [← mul_add_one, ← hηeq]; exact hη.trans sec4F_omega1_one_lt_top)
        rw [← mul_add_one, ← hηeq] at harr
        have h4 := harr.subset (hηeq ▸ (by
          rw [mul_add_one]; exact (add_lt_add_iff_left _).2 h1β))
        have h5 : sec4VeblenPhi (ω₁ ^ ξ₀ * ξ₁' + 1) 1 ≤ sec4VeblenPhi η 1 :=
          (sec4VeblenPhi_normal htop1).le_of_segVal_subset (sec4VeblenPhi_normal htop) h4 le_rfl
            one_lt_omega1
        exact (htau.trans_lt (h2.trans_lt (h3.trans_le h5))).ne (hphi.trans hlen_eq).symm
      · -- Case C
        have hpow_lt1 : ω₁ ^ (ξ₀ + 1) < sec4F ω₁ 1 :=
          opow_add_one_lt_sec4F_omega1_one (hηeq ▸ (mul_one _).symm.trans_lt
            ((isNormal_mul_right (opow_pos ξ₀ omega1_pos)).strictMono
              (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hξ₁l)))) hη
        set ηt := ω₁ ^ (ξ₀ + 1)
        have hηt_lt1 : ηt < sec4F ω₁ 1 := hpow_lt1
        have hη_lt_ηt : η < ηt := calc
          η = ω₁ ^ ξ₀ * ξ₁ := hηeq
          _ < ω₁ ^ ξ₀ * ω₁ := (isNormal_mul_right (opow_pos ξ₀ omega1_pos)).strictMono hξ₁lt
          _ = ηt := (opow_add_one ω₁ ξ₀).symm
        have hηt_lim : IsSuccLimit ηt :=
          isSuccLimit_opow_left isSuccLimit_omega1 (add_pos_of_right zero_lt_one ξ₀).ne'
        have hηt_top : ηt ≤ sec4F (ω_ 2 + 1) 1 := (hηt_lt1.trans sec4F_omega1_one_lt_top).le
        have hseq_pow := (sec4_F_succ_arg_seq (omega_pos 2) h1ξ₀
          (isSuccLimit_omega2.add_one_lt hξ₀2)
          (show sec4F 0 (ξ₀ + 1) ≤ sec4F (ω_ 2 + 1) 1 by rw [sec4F_zero]; exact hηt_top)).2.1 rfl
        have hlen_t : sec4Len ηt = ω₁ := hseq_pow.1
        have hseq_t : ∀ x, sec4Seq ηt x = ω₁ ^ ξ₀ * (1 + x) := hseq_pow.2
        have hcs_η := (sec4_cantor_seq h1ξ₀ hξ₁l.ne_zero hξ₁lt (opow_pos ξ₀ omega1_pos)
          (Or.inl (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hξ₁l)).ne') hlim
          (by rw [hηeq, add_zero]) htop).2.2 rfl hξ₁l
        have hlen_η : sec4Len η = ξ₁ := hcs_η.1.trans (sec4Len_of_le_omega1 hξ₁lt.le)
        have hηt_end : sec4Seq ηt (sec4Len η) = η := by
          rw [hlen_η, hseq_t, one_add_of_omega0_le (omega0_le_of_isSuccLimit hξ₁l), hηeq]
        exact ⟨ηt, hηt_lim, hlen_t, hη_lt_ηt, hηt_lt1.le, fun x _ ↦ by
          rw [hseq_t, hcs_η.2 x, sec4Seq_of_le_omega1 hξ₁lt.le], hηt_end,
          hmem_succ hηt_lim hηt_lt1.le hlen_t hηt_end⟩
      · -- Case D
        exfalso; rw [sec4Len_of_omega1_lt hlim hω1_lt htop, hξeq,
          sec4Len_of_le_omega1 le_rfl] at hlen
        exact hlen.false
      · -- Case E
        exfalso
        have hlen_ω : sec4Len η = ω := sec4Len_eq_omega_of_xi hlim hω1_lt htop hξeq
        obtain ⟨hsup, hsm⟩ :=
          sec4VeblenPhi_secondKind_one_eq_iSup hlim htop (hlen_ω ▸ omega_lt_omega1)
        have hs0_lt := sec4Seq_lt hlim htop (hlen_ω ▸ omega0_pos)
        have hge := sec4VeblenPhi_ge_omega (hs0_lt.le.trans htop)
        have hlt_phi : sec4VeblenPhi (sec4Seq η 0) 1 < sec4VeblenPhi η 1 :=
          (hsm (show (⟨0, hlen_ω ▸ omega0_pos⟩ : Set.Iio (sec4Len η)) <
            ⟨1, hlen_ω ▸ one_lt_omega0⟩ from Subtype.mk_lt_mk.2 zero_lt_one)).trans_le
            (hsup ▸ Ordinal.le_iSup (fun y : Set.Iio (sec4Len η) ↦
              sec4VeblenPhi (sec4Seq η y.1) 1) ⟨1, hlen_ω ▸ one_lt_omega0⟩)
        exact (hge.trans_lt hlt_phi).ne (hphi.trans hlen_ω).symm
      · -- Case E'
        exfalso
        have hlen_ω : sec4Len η = ω := sec4Len_eq_omega_of_xi hlim hω1_lt htop hξeq
        obtain ⟨hsup, hsm⟩ :=
          sec4VeblenPhi_secondKind_one_eq_iSup hlim htop (hlen_ω ▸ omega_lt_omega1)
        have hs0_lt := sec4Seq_lt hlim htop (hlen_ω ▸ omega0_pos)
        have hge := sec4VeblenPhi_ge_omega (hs0_lt.le.trans htop)
        have hlt_phi : sec4VeblenPhi (sec4Seq η 0) 1 < sec4VeblenPhi η 1 :=
          (hsm (show (⟨0, hlen_ω ▸ omega0_pos⟩ : Set.Iio (sec4Len η)) <
            ⟨1, hlen_ω ▸ one_lt_omega0⟩ from Subtype.mk_lt_mk.2 zero_lt_one)).trans_le
            (hsup ▸ Ordinal.le_iSup (fun y : Set.Iio (sec4Len η) ↦
              sec4VeblenPhi (sec4Seq η y.1) 1) ⟨1, hlen_ω ▸ one_lt_omega0⟩)
        exact (hge.trans_lt hlt_phi).ne (hphi.trans hlen_ω).symm
      · -- Case F
        exfalso
        have hζ1 : ζ < ω₁ := sec4F_zeta_lt_omega1 hζ2 le_add_self hξ''2 (hηeq ▸ hη)
        have hlen_ζ : sec4Len η = ζ := by
          rw [sec4Len_of_omega1_lt hlim hω1_lt htop, hξeq, sec4Len_of_le_omega1 hζ1.le]
        have hζ_top : ζ ≤ sec4F (ω_ 2 + 1) 1 := hζ1.le.trans omega1_le_sec4F_top
        have h1 : ζ ≤ sec4VeblenPhi ζ 1 := by
          simpa [sec4Len_of_le_omega1 hζ1.le] using
            sec4VeblenPhi_tau_le_phi_one hζl hζ_top (by rw [sec4Len_of_le_omega1 hζ1.le]; exact hζ1)
        obtain ⟨hF1l, hF1_ω1, hF1_top, hxi_eq, hphi_eq, _, _⟩ :=
          sec4F_lim_one_xi_phi hζl hζ1.le
        have h2 : sec4VeblenPhi ζ 1 ≤ sec4VeblenPhi (sec4F ζ 1) 1 := by
          have h := sec4VeblenPhi_le_of_phi hF1l hF1_ω1 hF1_top.le ζ
            (one_lt_omega0.le.trans (omega0_le_of_isSuccLimit hζl)) (by rw [hxi_eq])
            1 le_rfl one_lt_omega1
          rwa [hphi_eq ζ (one_lt_omega0.le.trans (omega0_le_of_isSuccLimit hζl)) le_rfl] at h
        have hlt_F : sec4F ζ 1 < η := hηeq ▸ (sec4F_isNormalClass (hζ2.le.trans
          (lt_add_one (ω_ 2)).le)).strictMonoOn le_rfl
          ((lt_add_one 1).trans_le (add_le_add h1ξ'' le_rfl)) hξ''2
        have h3 := (sec4VeblenPhi_caseF_mono η hη ζ hζ1
          ⟨ξ'' + 1, ⟨le_add_self, hξ''2⟩, hηeq.symm⟩).2 hlt_F
        exact (h1.trans_lt (h2.trans_lt h3)).ne (hphi.trans hlen_ζ).symm
      · -- Case G
        rcases hζ2.eq_or_lt with rfl | hζ_lt2
        · have hηeq' : η = sec4F ξ' 1 := by rwa [sec4F_omega2 hξ'2] at hηeq
          have hξ'1 : ξ' < ω₁ := by
            by_contra! hω1'
            have hle' : sec4F ω₁ 1 ≤ sec4F ξ' 1 := by
              rw [← sec4F_omega2 omega1_lt_omega2, ← sec4F_omega2 hξ'2]
              exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).monotoneOn one_lt_omega1.le hω1'
                hξ'2
            exact hη.not_ge (hηeq' ▸ hle')
          have hρ0 : ρ = 0 := by
            rcases hgap with ⟨_, h⟩ | ⟨μ, h1, h2, _, hlt_μ, _⟩
            · exact h
            · have hge := (sec4F_isNormalClass le_rfl).monotoneOn le_rfl h1 h2
              exact absurd (hlt_μ.trans hη) (sec4F_omega1_one_lt_top.le.trans hge).not_gt
          have hlen_ξ' : sec4Len η = ξ' := by
            rw [sec4Len_of_omega1_lt hlim hω1_lt htop, hξeq, hρ0, Ordinal.sub_zero,
              sec4Len_of_le_omega1 hξ'1.le]
          obtain ⟨hF_lim, _, _, _, _, hF_len, hF_seq⟩ :=
            sec4F_lim_one_xi_phi isSuccLimit_omega1 le_rfl
          have hF_len' : sec4Len (sec4F ω₁ 1) = ω₁ := hF_len.trans (sec4Len_of_le_omega1 le_rfl)
          have hend : sec4Seq (sec4F ω₁ 1) (sec4Len η) = η := by
            rw [hF_seq (sec4Len η) (by rw [sec4Len_of_le_omega1 le_rfl, hlen_ξ']; exact hξ'1),
              sec4Seq_of_le_omega1 le_rfl, hlen_ξ',
              one_add_of_omega0_le (omega0_le_of_isSuccLimit hξ'l), ← hηeq']
          refine ⟨sec4F ω₁ 1, hF_lim, hF_len', hη, le_rfl, fun x hx ↦ ?_, hend,
            hmem_succ hF_lim le_rfl hF_len' hend⟩
          have hx' : x < ξ' := hlen_ξ' ▸ hx
          rw [hF_seq x (by rw [sec4Len_of_le_omega1 le_rfl]; exact hx'.trans hξ'1),
            sec4Seq_of_le_omega1 le_rfl, sec4Seq_of_omega1_lt hlim hω1_lt htop, hΦeq]
          dsimp only
          rw [hξeq, hρ0, Ordinal.sub_zero, zero_add, sec4Seq_of_le_omega1 hξ'1.le,
            sec4F_omega2 ((one_add_lt_of_isSuccLimit hξ'l hx').trans hξ'2)]
        · exact sec4_prop4_caseG_sub hζ_lt2 hlim hω1_lt hη hξ'l hξ'2 hρlt hηeq hξeq hΦeq
            hgap ih hlen hphi

end Papers.arxiv_1903_04609
