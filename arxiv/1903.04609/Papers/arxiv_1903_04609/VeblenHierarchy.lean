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
# Veblen's Hierarchy of Class-1 Normal Functions (§3.1–§3.2)

This module formalizes §3.1 and §3.2 of Heinz Bachmann (1950), `arXiv:1903.04609`:

- Fundamental sequences `veblenSeq η` of limit length `veblenLen η ≤ ω₁` for limit ordinals
  `η ≤ ω₁ ^ ω₁` (§3.1), including subsequence coherence `2)(a)` and lower-bound property `2)(b)`.
- Veblen's sequence `veblenPhi` (`𝔉₀`) of class-1 normal functions indexed by `η ≤ ω₁ ^ ω₁ + 1`
  (§3.2), the arrow relation `3)` (`veblenSeq η x + 1 → veblenSeq η (x + 1)`), the inequality
  `veblenLen η ≤ veblenPhi η 1` (repairing `main.tex:570`), the counterexample
  `erratum_sec3_phi_le_tau`, and the embedding proposition `veblen_prop_tilde` (`η̃`).

## Main declarations

- `veblenLen`, `veblenSeq`: fundamental sequence lengths and terms for limit `η ≤ ω₁ ^ ω₁`.
- `veblenPhi`: Veblen's class-1 normal function hierarchy `φ_η` for `η ≤ ω₁ ^ ω₁ + 1`.
- `veblenPhi_normal`, `veblenPhi_isSuccLimit`, `veblenPhi_arrow`: normality, limit values, and `3)`.
- `veblen_tau_le_phi_one`, `erratum_sec3_phi_le_tau`: repair and counterexample for `main.tex:570`.
- `veblen_prop_tilde`: §3.2 proposition constructing third-kind `η̃` when `φ_η(1) = τ_η`.

## Source correspondence

Corresponds to `main.tex`, §3.1 (lines 380–450) and §3.2
(lines 451–606).

## Formalization notes

- §3.1 (`main.tex:434`): Case γ states `$x_n$ is of the second kind`, while line 409 uses the same
  formula for `η = Ω^Ω` (`x_n = Ω`, third kind); unified via `IsSuccLimit e`. Line 439 prints
  `$x_n \ge 0$` for `$x_n' \ge 0$`, and line 453 prints `$\phi_n$` for `$\phi_\eta$`.
- §3.2 (`main.tex:570`): asserts `$\phi_{\eta_0}(1) \le \tau_{\eta_0}$` for second-kind `η_0`,
  reversing `τ_{η_0} ≤ φ_{η_0}(1)` (`erratum_sec3_phi_le_tau`, repaired by `veblen_tau_le_phi_one`).
- §3.2 (`main.tex:581, 599–600, 604`): minor notation typos (`\eta\tilde`, `$x_\eta = \tau_\eta$`,
  `$\phi_{\tilde\eta}(\tau_{\tilde\eta}) = \phi_{\eta_{\tau_\eta}}(1)$`).
-/

public section

namespace Papers.arxiv_1903_04609

open Cardinal Order Ordinal Set
open scoped Ordinal

/-! ### Helper arithmetic on `ω₁` and base-`ω₁` decompositions -/

private lemma isSuccLimit_omega1 : IsSuccLimit (ω₁ : Ordinal.{0}) := isSuccLimit_omega 1
private lemma one_lt_omega1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
private lemma omega1_ne_zero : (ω₁ : Ordinal.{0}) ≠ 0 := (zero_lt_one.trans one_lt_omega1).ne'
private lemma omega1_pos : (0 : Ordinal.{0}) < ω₁ := zero_lt_one.trans one_lt_omega1
private lemma isPrincipal_add_omega1 : IsPrincipal (· + ·) (ω₁ : Ordinal.{0}) :=
  isPrincipal_add_omega 1
private lemma isSuccLimit_omega1_opow_omega1 : IsSuccLimit ((ω₁ : Ordinal.{0}) ^ ω₁) :=
  isSuccLimit_opow_left isSuccLimit_omega1 omega1_ne_zero

private lemma opow_iSup {a : Ordinal.{0}} (ha : 1 < a) {ι : Type*} [Small.{0} ι] [Nonempty ι]
    (f : ι → Ordinal.{0}) : a ^ ⨆ i, f i = ⨆ i, a ^ f i :=
  (isNormal_opow ha).leftOrdContinuous.map_ciSup bddAbove_of_small

private lemma one_add_lt_of_isSuccLimit {x η : Ordinal.{0}} (hη : IsSuccLimit η) (hx : x < η) :
    1 + x < η := by
  rcases lt_or_ge x ω with hxω | hωx
  · exact (isPrincipal_add_omega0 one_lt_omega0 hxω).trans_le (omega0_le_of_isSuccLimit hη)
  · rwa [add_of_omega0_le one_lt_omega0 hωx]

private lemma isSuccLimit_of_add_eq {a r : Ordinal.{0}} (hr : r ≠ 0) (h : IsSuccLimit (a + r)) :
    IsSuccLimit r := by
  rcases zero_or_succ_or_isSuccLimit r with rfl | ⟨w, rfl⟩ | hw
  · exact absurd rfl hr
  · rw [succ_eq_add_one, ← add_assoc, ← succ_eq_add_one] at h
    exact absurd h (not_isSuccLimit_succ _)
  · exact hw

private lemma iSup_Iio_one_add {η : Ordinal.{0}} (hη : IsSuccLimit η) :
    (⨆ x : Set.Iio η, (1 : Ordinal.{0}) + x.1) = η := by
  refine le_antisymm (Ordinal.iSup_le fun x ↦ (one_add_lt_of_isSuccLimit hη x.2).le)
    (le_of_forall_lt fun y hy ↦ (lt_add_one y).trans_le ((le_add_self : y + 1 ≤ 1 + (y + 1)).trans
      (Ordinal.le_iSup (fun x : Set.Iio η ↦ 1 + x.1) ⟨y + 1, hη.add_one_lt hy⟩)))

private lemma base_omega1_decomp {η : Ordinal.{0}} (hω : ω₁ < η) (hη : η ≤ ω₁ ^ ω₁) :
    1 ≤ log ω₁ η ∧ log ω₁ η ≤ ω₁ ∧ 1 ≤ η / ω₁ ^ log ω₁ η ∧
      η / ω₁ ^ log ω₁ η < ω₁ ∧ η % ω₁ ^ log ω₁ η < ω₁ ^ log ω₁ η ∧
      ω₁ ^ log ω₁ η * (η / ω₁ ^ log ω₁ η) + η % ω₁ ^ log ω₁ η = η := by
  have hη0 : η ≠ 0 := (omega1_pos.trans hω).ne'
  refine ⟨one_le_iff_pos.2 (log_pos one_lt_omega1 hη0 hω.le), ?_,
    one_le_iff_pos.2 (div_opow_log_pos ω₁ hη0), div_opow_log_lt η one_lt_omega1,
    mod_lt _ (opow_ne_zero _ omega1_ne_zero), div_add_mod η _⟩
  have h := log_mono_right (ω₁ : Ordinal.{0}) hη; rwa [log_opow one_lt_omega1] at h

private lemma base_omega1_unique {e q r : Ordinal.{0}} (hq0 : q ≠ 0) (hqω : q < ω₁)
    (hr : r < ω₁ ^ e) :
    log ω₁ (ω₁ ^ e * q + r) = e ∧
      (ω₁ ^ e * q + r) / ω₁ ^ log ω₁ (ω₁ ^ e * q + r) = q ∧
      (ω₁ ^ e * q + r) % ω₁ ^ log ω₁ (ω₁ ^ e * q + r) = r := by
  have hne : (ω₁ : Ordinal.{0}) ^ e ≠ 0 := opow_ne_zero _ omega1_ne_zero
  have hlog : log ω₁ (ω₁ ^ e * q + r) = e := by
    rw [log_opow_mul_add one_lt_omega1 hq0 hr, log_eq_zero hqω, add_zero]
  exact ⟨hlog, by rw [hlog, mul_add_div _ hne, Ordinal.div_eq_zero_of_lt hr, add_zero],
    by rw [hlog, mul_add_mod_self, mod_eq_of_lt hr]⟩

private lemma one_lt_q_of_eq_omega1_mul {η q : Ordinal.{0}} (hω : ω₁ < η)
    (heq : η = ω₁ ^ (1 : Ordinal.{0}) * q) : 1 < q := by
  rw [opow_one] at heq; rw [heq] at hω; by_contra! hq
  have : ω₁ * q ≤ ω₁ * 1 := (isNormal_mul_right omega1_pos).monotone hq
  rw [mul_one] at this; exact hω.not_ge this

private lemma exists_add_one_of_not_isSuccLimit {o : Ordinal.{0}} (hpos : 1 ≤ o)
    (hnlim : ¬ IsSuccLimit o) : ∃ o', o = o' + 1 := by
  rcases zero_or_succ_or_isSuccLimit o with rfl | ⟨o', rfl⟩ | hlim
  · exact absurd hpos (by simp)
  · exact ⟨o', succ_eq_add_one o'⟩
  · exact absurd hlim hnlim

/-! ### §3.1 Fundamental sequences `veblenLen` (`τ_η`) and `veblenSeq` (`η_x`) -/

/-- Length `τ_η` of the fundamental sequence assigned to a limit ordinal `η ≤ ω₁ ^ ω₁` (§3.1). -/
noncomputable def veblenLen : Ordinal.{0} → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun η rec ↦
    if η ≤ ω₁ then η
    else
      let e := log ω₁ η
      let q := η / ω₁ ^ e
      let r := η % ω₁ ^ e
      if r ≠ 0 ∧ r < ω₁ then r
      else if hlt : ω₁ ≤ r ∧ r < η then rec r hlt.2
      else if IsSuccLimit q then q
      else if IsSuccLimit e then e
      else ω₁

/-- Fundamental sequence `η_x` (`x < veblenLen η`) assigned to a limit ordinal `η ≤ ω₁ ^ ω₁`
(§3.1). -/
noncomputable def veblenSeq : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun η rec x ↦
    if η ≤ ω₁ then 1 + x
    else
      let e := log ω₁ η
      let q := η / ω₁ ^ e
      let r := η % ω₁ ^ e
      if r ≠ 0 ∧ r < ω₁ then ω₁ ^ e * q + (1 + x)
      else if hlt : ω₁ ≤ r ∧ r < η then ω₁ ^ e * q + rec r hlt.2 x
      else if IsSuccLimit q then ω₁ ^ e * (1 + x)
      else
        let q' := if hq : ∃ q', q = q' + 1 then hq.choose else 0
        if IsSuccLimit e then ω₁ ^ e * q' + ω₁ ^ (1 + x)
        else
          let e' := if he : ∃ e', e = e' + 1 then he.choose else 0
          ω₁ ^ e * q' + ω₁ ^ e' * (1 + x)

section EvalLemmas

lemma veblenLen_le_omega1_eq {η : Ordinal.{0}} (hη : η ≤ ω₁) : veblenLen η = η := by
  classical
  rw [veblenLen, WellFoundedLT.fix_eq, ite_eq_left hη]

lemma veblenSeq_le_omega1_eq {η : Ordinal.{0}} (hη : η ≤ ω₁) (x : Ordinal.{0}) :
    veblenSeq η x = 1 + x := by
  classical
  rw [veblenSeq, WellFoundedLT.fix_eq, ite_eq_left hη]

lemma veblenLen_alpha {η : Ordinal.{0}} (hη : ω₁ < η)
    (hr0 : η % ω₁ ^ log ω₁ η ≠ 0) (hrω : η % ω₁ ^ log ω₁ η < ω₁) :
    veblenLen η = η % ω₁ ^ log ω₁ η := by
  classical
  rw [veblenLen, WellFoundedLT.fix_eq, ite_eq_right hη.not_ge]
  exact ite_eq_left ⟨hr0, hrω⟩

lemma veblenSeq_alpha {η : Ordinal.{0}} (hη : ω₁ < η)
    (hr0 : η % ω₁ ^ log ω₁ η ≠ 0) (hrω : η % ω₁ ^ log ω₁ η < ω₁) (x : Ordinal.{0}) :
    veblenSeq η x = ω₁ ^ log ω₁ η * (η / ω₁ ^ log ω₁ η) + (1 + x) := by
  classical
  rw [veblenSeq, WellFoundedLT.fix_eq, ite_eq_right hη.not_ge]
  exact ite_eq_left ⟨hr0, hrω⟩

lemma veblenLen_rec {η : Ordinal.{0}} (hη : ω₁ < η) (hr : ω₁ ≤ η % ω₁ ^ log ω₁ η) :
    veblenLen η = veblenLen (η % ω₁ ^ log ω₁ η) := by
  classical
  have hlt : η % ω₁ ^ log ω₁ η < η := mod_opow_log_lt_self ω₁ (omega1_pos.trans hη).ne'
  rw [veblenLen, WellFoundedLT.fix_eq, ite_eq_right hη.not_ge]; dsimp only
  rw [ite_eq_right (fun h ↦ h.2.not_ge hr), dite_eq_left ⟨hr, hlt⟩]

lemma veblenSeq_rec {η : Ordinal.{0}} (hη : ω₁ < η) (hr : ω₁ ≤ η % ω₁ ^ log ω₁ η)
    (x : Ordinal.{0}) :
    veblenSeq η x = ω₁ ^ log ω₁ η * (η / ω₁ ^ log ω₁ η) +
      veblenSeq (η % ω₁ ^ log ω₁ η) x := by
  classical
  have hlt : η % ω₁ ^ log ω₁ η < η := mod_opow_log_lt_self ω₁ (omega1_pos.trans hη).ne'
  rw [veblenSeq, WellFoundedLT.fix_eq, ite_eq_right hη.not_ge]; dsimp only
  rw [ite_eq_right (fun h ↦ h.2.not_ge hr), dite_eq_left ⟨hr, hlt⟩]

lemma veblenLen_beta {η : Ordinal.{0}} (hη : ω₁ < η) (hr : η % ω₁ ^ log ω₁ η = 0)
    (hq : IsSuccLimit (η / ω₁ ^ log ω₁ η)) : veblenLen η = η / ω₁ ^ log ω₁ η := by
  classical
  rw [veblenLen, WellFoundedLT.fix_eq, ite_eq_right hη.not_ge]; dsimp only
  rw [hr, ite_eq_right (by simp), dite_eq_right (fun h ↦ omega1_pos.not_ge h.1), ite_eq_left hq]

lemma veblenSeq_beta {η : Ordinal.{0}} (hη : ω₁ < η) (hr : η % ω₁ ^ log ω₁ η = 0)
    (hq : IsSuccLimit (η / ω₁ ^ log ω₁ η)) (x : Ordinal.{0}) :
    veblenSeq η x = ω₁ ^ log ω₁ η * (1 + x) := by
  classical
  rw [veblenSeq, WellFoundedLT.fix_eq, ite_eq_right hη.not_ge]; dsimp only
  rw [hr, ite_eq_right (by simp), dite_eq_right (fun h ↦ omega1_pos.not_ge h.1), ite_eq_left hq]

private lemma not_isSuccLimit_of_add_one {a b : Ordinal.{0}} (h : a = b + 1) :
    ¬ IsSuccLimit a := h ▸ succ_eq_add_one b ▸ not_isSuccLimit_succ b

lemma veblenLen_gamma {η : Ordinal.{0}} (hη : ω₁ < η) (hr : η % ω₁ ^ log ω₁ η = 0)
    {q' : Ordinal.{0}} (hq : η / ω₁ ^ log ω₁ η = q' + 1) (he : IsSuccLimit (log ω₁ η)) :
    veblenLen η = log ω₁ η := by
  classical
  rw [veblenLen, WellFoundedLT.fix_eq, ite_eq_right hη.not_ge]; dsimp only
  rw [hr, ite_eq_right (by simp), dite_eq_right (fun h ↦ omega1_pos.not_ge h.1),
    ite_eq_right (not_isSuccLimit_of_add_one hq), ite_eq_left he]

lemma veblenSeq_gamma {η : Ordinal.{0}} (hη : ω₁ < η) (hr : η % ω₁ ^ log ω₁ η = 0)
    {q' : Ordinal.{0}} (hq : η / ω₁ ^ log ω₁ η = q' + 1) (he : IsSuccLimit (log ω₁ η))
    (x : Ordinal.{0}) : veblenSeq η x = ω₁ ^ log ω₁ η * q' + ω₁ ^ (1 + x) := by
  classical
  have hex : ∃ w, η / ω₁ ^ log ω₁ η = w + 1 := ⟨q', hq⟩
  rw [veblenSeq, WellFoundedLT.fix_eq, ite_eq_right hη.not_ge]; dsimp only
  rw [hr, ite_eq_right (by simp), dite_eq_right (fun h ↦ omega1_pos.not_ge h.1),
    ite_eq_right (not_isSuccLimit_of_add_one hq), dite_eq_left hex,
    add_one_inj.1 (hex.choose_spec.symm.trans hq), ite_eq_left he]

lemma veblenLen_delta {η : Ordinal.{0}} (hη : ω₁ < η) (hr : η % ω₁ ^ log ω₁ η = 0)
    {q' e' : Ordinal.{0}} (hq : η / ω₁ ^ log ω₁ η = q' + 1) (he : log ω₁ η = e' + 1) :
    veblenLen η = ω₁ := by
  classical
  rw [veblenLen, WellFoundedLT.fix_eq, ite_eq_right hη.not_ge]; dsimp only
  rw [hr, ite_eq_right (by simp), dite_eq_right (fun h ↦ omega1_pos.not_ge h.1),
    ite_eq_right (not_isSuccLimit_of_add_one hq), ite_eq_right (not_isSuccLimit_of_add_one he)]

lemma veblenSeq_delta {η : Ordinal.{0}} (hη : ω₁ < η) (hr : η % ω₁ ^ log ω₁ η = 0)
    {q' e' : Ordinal.{0}} (hq : η / ω₁ ^ log ω₁ η = q' + 1) (he : log ω₁ η = e' + 1)
    (x : Ordinal.{0}) : veblenSeq η x = ω₁ ^ log ω₁ η * q' + ω₁ ^ e' * (1 + x) := by
  classical
  have hex_q : ∃ w, η / ω₁ ^ log ω₁ η = w + 1 := ⟨q', hq⟩
  have hex_e : ∃ w, log ω₁ η = w + 1 := ⟨e', he⟩
  rw [veblenSeq, WellFoundedLT.fix_eq, ite_eq_right hη.not_ge]; dsimp only
  rw [hr, ite_eq_right (by simp), dite_eq_right (fun h ↦ omega1_pos.not_ge h.1),
    ite_eq_right (not_isSuccLimit_of_add_one hq), dite_eq_left hex_q,
    add_one_inj.1 (hex_q.choose_spec.symm.trans hq), ite_eq_right (not_isSuccLimit_of_add_one he),
    dite_eq_left hex_e, add_one_inj.1 (hex_e.choose_spec.symm.trans he)]

end EvalLemmas

private lemma veblen_of_alpha {η e q r : Ordinal.{0}} (hω : ω₁ < η) (hq0 : q ≠ 0) (hqω : q < ω₁)
    (hr_lt : r < ω₁ ^ e) (hsum : η = ω₁ ^ e * q + r) (hr0 : r ≠ 0) (hrω : r < ω₁) :
    veblenLen η = r ∧ ∀ x, veblenSeq η x = ω₁ ^ e * q + (1 + x) := by
  subst hsum
  obtain ⟨hlog, hdiv, hmod⟩ := base_omega1_unique hq0 hqω hr_lt
  have hr0' : (ω₁ ^ e * q + r) % ω₁ ^ log ω₁ (ω₁ ^ e * q + r) ≠ 0 := by rwa [hmod]
  have hrω' : (ω₁ ^ e * q + r) % ω₁ ^ log ω₁ (ω₁ ^ e * q + r) < ω₁ := by rwa [hmod]
  exact ⟨by rw [veblenLen_alpha hω hr0' hrω', hmod],
    fun x ↦ by rw [veblenSeq_alpha hω hr0' hrω', hdiv, hlog]⟩

private lemma veblen_of_rec {η e q r : Ordinal.{0}} (hω : ω₁ < η) (hq0 : q ≠ 0) (hqω : q < ω₁)
    (hr_lt : r < ω₁ ^ e) (hsum : η = ω₁ ^ e * q + r) (hrω : ω₁ ≤ r) :
    veblenLen η = veblenLen r ∧ ∀ x, veblenSeq η x = ω₁ ^ e * q + veblenSeq r x := by
  subst hsum
  obtain ⟨hlog, hdiv, hmod⟩ := base_omega1_unique hq0 hqω hr_lt
  have hrω' : ω₁ ≤ (ω₁ ^ e * q + r) % ω₁ ^ log ω₁ (ω₁ ^ e * q + r) := by rwa [hmod]
  exact ⟨by rw [veblenLen_rec hω hrω', hmod],
    fun x ↦ by rw [veblenSeq_rec hω hrω', hdiv, hmod, hlog]⟩

private lemma veblen_of_beta {η e q : Ordinal.{0}} (hω : ω₁ < η) (hqω : q < ω₁)
    (hsum : η = ω₁ ^ e * q) (hqlim : IsSuccLimit q) :
    veblenLen η = q ∧ ∀ x, veblenSeq η x = ω₁ ^ e * (1 + x) := by
  have hsum' : η = ω₁ ^ e * q + 0 := by simpa using hsum
  subst hsum'
  obtain ⟨hlog, hdiv, hmod⟩ := base_omega1_unique hqlim.ne_zero hqω (opow_pos e omega1_pos)
  have hqlim' : IsSuccLimit ((ω₁ ^ e * q + 0) / ω₁ ^ log ω₁ (ω₁ ^ e * q + 0)) := by rwa [hdiv]
  exact ⟨by rw [veblenLen_beta hω hmod hqlim', hdiv],
    fun x ↦ by rw [veblenSeq_beta hω hmod hqlim', hlog]⟩

private lemma veblen_of_gamma {η e q' : Ordinal.{0}} (hω : ω₁ < η) (hqω : q' + 1 < ω₁)
    (hsum : η = ω₁ ^ e * (q' + 1)) (helim : IsSuccLimit e) :
    veblenLen η = e ∧ ∀ x, veblenSeq η x = ω₁ ^ e * q' + ω₁ ^ (1 + x) := by
  have hsum' : η = ω₁ ^ e * (q' + 1) + 0 := by simpa using hsum
  subst hsum'
  obtain ⟨hlog, hdiv, hmod⟩ := base_omega1_unique (add_pos_of_right zero_lt_one q').ne' hqω
    (opow_pos e omega1_pos)
  have helim' : IsSuccLimit (log ω₁ (ω₁ ^ e * (q' + 1) + 0)) := by rwa [hlog]
  exact ⟨by rw [veblenLen_gamma hω hmod hdiv helim', hlog],
    fun x ↦ by rw [veblenSeq_gamma hω hmod hdiv helim', hlog]⟩

private lemma veblen_of_delta {η e' q' : Ordinal.{0}} (hω : ω₁ < η) (hqω : q' + 1 < ω₁)
    (hsum : η = ω₁ ^ (e' + 1) * (q' + 1)) :
    veblenLen η = ω₁ ∧ ∀ x, veblenSeq η x = ω₁ ^ (e' + 1) * q' + ω₁ ^ e' * (1 + x) := by
  have hsum' : η = ω₁ ^ (e' + 1) * (q' + 1) + 0 := by simpa using hsum
  subst hsum'
  obtain ⟨hlog, hdiv, hmod⟩ := base_omega1_unique (add_pos_of_right zero_lt_one q').ne' hqω
    (opow_pos (e' + 1) omega1_pos)
  exact ⟨veblenLen_delta hω hmod hdiv hlog,
    fun x ↦ by rw [veblenSeq_delta hω hmod hdiv hlog, hlog]⟩

private lemma veblen_of_opow_gamma {e : Ordinal.{0}} (hω : ω₁ < (ω₁ : Ordinal.{0}) ^ e)
    (helim : IsSuccLimit e) :
    veblenLen (ω₁ ^ e) = e ∧ ∀ x, veblenSeq (ω₁ ^ e) x = ω₁ ^ (1 + x) := by
  have h := veblen_of_gamma (q' := 0) hω (by simpa using one_lt_omega1) (by simp) helim
  simpa [mul_zero, zero_add] using h

private lemma veblen_of_opow_delta {e' : Ordinal.{0}} (hω : ω₁ < (ω₁ : Ordinal.{0}) ^ (e' + 1)) :
    veblenLen (ω₁ ^ (e' + 1)) = ω₁ ∧
      ∀ x, veblenSeq (ω₁ ^ (e' + 1)) x = ω₁ ^ e' * (1 + x) := by
  have h := veblen_of_delta (q' := 0) (e' := e') hω (by simpa using one_lt_omega1) (by simp)
  simpa [mul_zero, zero_add] using h

private lemma isSuccLimit_veblen_basic :
    ∀ η : Ordinal.{0}, IsSuccLimit η → η ≤ ω₁ ^ ω₁ →
      IsSuccLimit (veblenLen η) ∧ veblenLen η ≤ ω₁ ∧
        0 < veblenSeq η 0 ∧ (ω₁ < η → ω₁ ≤ veblenSeq η 0) ∧
        (∀ ⦃a b⦄, a < b → b < veblenLen η → veblenSeq η a < veblenSeq η b) ∧
        (∀ x < veblenLen η, veblenSeq η x < η) ∧
        (⨆ x : Set.Iio (veblenLen η), veblenSeq η x.1) = η := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη_lim hη_le
    rcases le_or_gt η ω₁ with hω | hω
    · rw [veblenLen_le_omega1_eq hω]; simp_rw [veblenSeq_le_omega1_eq hω]
      exact ⟨hη_lim, hω, by simp, fun h ↦ absurd h hω.not_gt,
        fun _ _ hab _ ↦ (add_lt_add_iff_left 1).2 hab,
        fun _ hx ↦ one_add_lt_of_isSuccLimit hη_lim hx, iSup_Iio_one_add hη_lim⟩
    · obtain ⟨he1, heω, hq1, hqω, _, hsum⟩ := base_omega1_decomp hω hη_le
      set e := log ω₁ η; set q := η / ω₁ ^ e; set r := η % ω₁ ^ e
      have hωe_pos : 0 < (ω₁ : Ordinal.{0}) ^ e := opow_pos e omega1_pos
      have hωe_ge : ω₁ ≤ (ω₁ : Ordinal.{0}) ^ e := by
        simpa using opow_le_opow_right omega1_pos he1
      by_cases hr0 : r = 0
      · have hη_eq : η = ω₁ ^ e * q := by simpa [hr0] using hsum.symm
        by_cases hqlim : IsSuccLimit q
        · rw [veblenLen_beta hω hr0 hqlim]; simp_rw [veblenSeq_beta hω hr0 hqlim]
          have : Nonempty (Set.Iio q) := ⟨⟨0, hqlim.bot_lt⟩⟩
          exact ⟨hqlim, hqω.le, by simpa using hωe_pos, fun _ ↦ by simpa using hωe_ge,
            fun _ _ hab _ ↦ (isNormal_mul_right hωe_pos).strictMono ((add_lt_add_iff_left 1).2 hab),
            fun _ hx ↦ lt_of_lt_of_eq ((isNormal_mul_right hωe_pos).strictMono
              (one_add_lt_of_isSuccLimit hqlim hx)) hη_eq.symm,
            by rw [← mul_iSup, iSup_Iio_one_add hqlim, ← hη_eq]⟩
        · obtain ⟨q', hq'⟩ := exists_add_one_of_not_isSuccLimit hq1 hqlim
          by_cases helim : IsSuccLimit e
          · rw [veblenLen_gamma hω hr0 hq' helim]; simp_rw [veblenSeq_gamma hω hr0 hq' helim]
            have hadd_sum : ω₁ ^ e * q' + ω₁ ^ e = η := by rw [hη_eq, hq', mul_add_one]
            have : Nonempty (Set.Iio e) := ⟨⟨0, helim.bot_lt⟩⟩
            refine ⟨helim, heω, (opow_pos _ omega1_pos).trans_le le_add_self, fun _ ↦ by simp,
              fun _ _ hab _ ↦ (isNormal_add_right _).strictMono
                ((opow_lt_opow_iff_right one_lt_omega1).2 ((add_lt_add_iff_left 1).2 hab)),
              fun _ hx ↦ lt_of_lt_of_eq ((isNormal_add_right _).strictMono
                ((opow_lt_opow_iff_right one_lt_omega1).2
                  (one_add_lt_of_isSuccLimit helim hx))) hadd_sum,
              by rw [← add_iSup, ← opow_iSup one_lt_omega1, iSup_Iio_one_add helim, hadd_sum]⟩
          · obtain ⟨e', he'⟩ := exists_add_one_of_not_isSuccLimit he1 helim
            rw [veblenLen_delta hω hr0 hq' he']; simp_rw [veblenSeq_delta hω hr0 hq' he']
            have hadd_sum : ω₁ ^ e * q' + ω₁ ^ e' * ω₁ = η := by
              rw [← opow_add_one, ← he', hη_eq, hq', mul_add_one]
            have hωe'_pos : 0 < (ω₁ : Ordinal.{0}) ^ e' := opow_pos e' omega1_pos
            have : Nonempty (Set.Iio (ω₁ : Ordinal.{0})) := ⟨⟨0, isSuccLimit_omega1.bot_lt⟩⟩
            refine ⟨isSuccLimit_omega1, le_rfl,
              (by simpa using hωe'_pos : 0 < ω₁ ^ e' * (1 + 0)).trans_le le_add_self, ?_,
              fun _ _ hab _ ↦ (isNormal_add_right _).strictMono
                ((isNormal_mul_right hωe'_pos).strictMono ((add_lt_add_iff_left 1).2 hab)),
              fun _ hx ↦ lt_of_lt_of_eq ((isNormal_add_right _).strictMono
                ((isNormal_mul_right hωe'_pos).strictMono
                  (one_add_lt_of_isSuccLimit isSuccLimit_omega1 hx))) hadd_sum,
              by rw [← add_iSup, ← mul_iSup, iSup_Iio_one_add isSuccLimit_omega1, hadd_sum]⟩
            intro _
            rcases eq_or_ne e' 0 with rfl | he'0
            · have hq_gt : 1 < q := one_lt_q_of_eq_omega1_mul hω (by simpa [he'] using hη_eq)
              have hq'_ge : 1 ≤ q' := by
                by_contra! hq'0
                rw [lt_one_iff.1 hq'0, zero_add] at hq'; exact hq_gt.ne' hq'
              exact (hωe_ge.trans (le_mul_left _ (zero_lt_one.trans_le hq'_ge))).trans le_self_add
            · have hωe'_ge : ω₁ ≤ (ω₁ : Ordinal.{0}) ^ e' := by
                simpa using opow_le_opow_right omega1_pos (one_le_iff_ne_zero.2 he'0)
              simpa using hωe'_ge.trans le_add_self
      · have hr_lim : IsSuccLimit r := isSuccLimit_of_add_eq hr0 (hsum ▸ hη_lim)
        rcases lt_or_ge r ω₁ with hrω | hrω
        · rw [veblenLen_alpha hω hr0 hrω]; simp_rw [veblenSeq_alpha hω hr0 hrω]
          have : Nonempty (Set.Iio r) := ⟨⟨0, hr_lim.bot_lt⟩⟩
          exact ⟨hr_lim, hrω.le, by simp,
            fun _ ↦ (hωe_ge.trans (le_mul_left _ (zero_lt_one.trans_le hq1))).trans le_self_add,
            fun _ _ hab _ ↦ (isNormal_add_right _).strictMono ((add_lt_add_iff_left 1).2 hab),
            fun _ hx ↦ lt_of_lt_of_eq ((isNormal_add_right _).strictMono
              (one_add_lt_of_isSuccLimit hr_lim hx)) hsum,
            by rw [← add_iSup, iSup_Iio_one_add hr_lim, hsum]⟩
        · have hr_lt_η : r < η := mod_opow_log_lt_self ω₁ (omega1_pos.trans hω).ne'
          obtain ⟨ih_lim, ih_le, ih_pos, _, ih_sm, ih_lt, ih_sup⟩ :=
            ih r hr_lt_η hr_lim (hr_lt_η.le.trans hη_le)
          rw [veblenLen_rec hω hrω]; simp_rw [veblenSeq_rec hω hrω]
          have : Nonempty (Set.Iio (veblenLen r)) := ⟨⟨0, ih_lim.bot_lt⟩⟩
          exact ⟨ih_lim, ih_le, ih_pos.trans_le le_add_self,
            fun _ ↦ (hωe_ge.trans (le_mul_left _ (zero_lt_one.trans_le hq1))).trans le_self_add,
            fun _ _ hab hb ↦ (isNormal_add_right _).strictMono (ih_sm hab hb),
            fun x hx ↦ lt_of_lt_of_eq ((isNormal_add_right _).strictMono (ih_lt x hx)) hsum,
            by rw [← add_iSup, ih_sup, hsum]⟩

/-- For a limit ordinal `η ≤ ω₁ ^ ω₁`, `veblenLen η` is a limit ordinal. -/
lemma isSuccLimit_veblenLen {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁) :
    IsSuccLimit (veblenLen η) := (isSuccLimit_veblen_basic η hη_lim hη_le).1

/-- For a limit ordinal `η ≤ ω₁ ^ ω₁`, `0 < veblenLen η`. -/
lemma veblenLen_pos {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁) :
    0 < veblenLen η := (isSuccLimit_veblenLen hη_lim hη_le).bot_lt

/-- For a limit ordinal `η ≤ ω₁ ^ ω₁`, `veblenLen η ≤ ω₁`. -/
lemma veblenLen_le_omega1 {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁) :
    veblenLen η ≤ ω₁ := (isSuccLimit_veblen_basic η hη_lim hη_le).2.1

/-- For a limit ordinal `η ≤ ω₁ ^ ω₁`, `veblenLen η ≤ η`. -/
lemma veblenLen_le_self {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁) :
    veblenLen η ≤ η := by
  rcases le_or_gt η ω₁ with hω | hω
  · rw [veblenLen_le_omega1_eq hω]
  · exact (veblenLen_le_omega1 hη_lim hη_le).trans hω.le

/-- For a limit ordinal `η ≤ ω₁ ^ ω₁`, `0 < veblenSeq η 0`. -/
lemma veblenSeq_pos {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁) :
    0 < veblenSeq η 0 := (isSuccLimit_veblen_basic η hη_lim hη_le).2.2.1

private lemma omega1_le_veblenSeq_zero {η : Ordinal.{0}} (hη_lim : IsSuccLimit η)
    (hη_le : η ≤ ω₁ ^ ω₁) (hω : ω₁ < η) : ω₁ ≤ veblenSeq η 0 :=
  (isSuccLimit_veblen_basic η hη_lim hη_le).2.2.2.1 hω

/-- Strict monotonicity of `veblenSeq η` below `veblenLen η`. -/
lemma veblenSeq_strictMono {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁) :
    ∀ ⦃a b⦄, a < b → b < veblenLen η → veblenSeq η a < veblenSeq η b :=
  (isSuccLimit_veblen_basic η hη_lim hη_le).2.2.2.2.1

/-- Monotonicity of `veblenSeq η` below `veblenLen η`. -/
lemma veblenSeq_mono {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁)
    {a b : Ordinal.{0}} (hab : a ≤ b) (hb : b < veblenLen η) :
    veblenSeq η a ≤ veblenSeq η b :=
  hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (veblenSeq_strictMono hη_lim hη_le h hb).le

/-- Every term `veblenSeq η x` (`x < veblenLen η`) is strictly below `η`. -/
lemma veblenSeq_lt {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁)
    {x : Ordinal.{0}} (hx : x < veblenLen η) : veblenSeq η x < η :=
  (isSuccLimit_veblen_basic η hη_lim hη_le).2.2.2.2.2.1 x hx

/-- `1 ≤ veblenSeq η x` for all `x < veblenLen η`. -/
lemma one_le_veblenSeq {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁)
    {x : Ordinal.{0}} (hx : x < veblenLen η) : 1 ≤ veblenSeq η x :=
  one_le_iff_pos.2 ((veblenSeq_pos hη_lim hη_le).trans_le
    (veblenSeq_mono hη_lim hη_le bot_le hx))

/-- Limit equality `⨆ x < veblenLen η, veblenSeq η x = η`. -/
lemma veblenSeq_iSup {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁) :
    (⨆ x : Set.Iio (veblenLen η), veblenSeq η x.1) = η :=
  (isSuccLimit_veblen_basic η hη_lim hη_le).2.2.2.2.2.2

private lemma veblenSeq_limit_subseq_aux :
    ∀ η : Ordinal.{0}, IsSuccLimit η → η ≤ ω₁ ^ ω₁ → ∀ x : Ordinal.{0},
      IsSuccLimit x → x < veblenLen η →
      IsSuccLimit (veblenSeq η x) ∧ veblenLen (veblenSeq η x) = x ∧
        ∀ x' < x, veblenSeq (veblenSeq η x) x' = veblenSeq η x' := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη_lim hη_le x hx_lim hx_lt
    have h1x : 1 + x = x := add_of_omega0_le one_lt_omega0 (omega0_le_of_isSuccLimit hx_lim)
    rcases le_or_gt η ω₁ with hω | hω
    · rw [veblenLen_le_omega1_eq hω] at hx_lt
      have hxω : x ≤ ω₁ := hx_lt.le.trans hω
      rw [veblenSeq_le_omega1_eq hω, h1x]
      exact ⟨hx_lim, veblenLen_le_omega1_eq hxω, fun x' _ ↦ by
        rw [veblenSeq_le_omega1_eq hxω, veblenSeq_le_omega1_eq hω]⟩
    · obtain ⟨he1, _, hq1, hqω, hrlt, hsum⟩ := base_omega1_decomp hω hη_le
      set e := log ω₁ η; set q := η / ω₁ ^ e; set r := η % ω₁ ^ e
      have hωe_ge : ω₁ ≤ (ω₁ : Ordinal.{0}) ^ e := by
        simpa using opow_le_opow_right omega1_pos he1
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
      by_cases hr0 : r = 0
      · have hη_eq : η = ω₁ ^ e * q := by simpa [hr0] using hsum.symm
        by_cases hqlim : IsSuccLimit q
        · rw [veblenLen_beta hω hr0 hqlim] at hx_lt; rw [veblenSeq_beta hω hr0 hqlim, h1x]
          have h1x_lt : 1 < x := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hx_lim)
          have hζ_gt : ω₁ < ω₁ ^ e * x := hωe_ge.trans_lt (by
            simpa using (isNormal_mul_right (opow_pos e omega1_pos)).strictMono h1x_lt)
          obtain ⟨hlen, hseq⟩ := veblen_of_beta hζ_gt (hx_lt.trans hqω) rfl hx_lim
          exact ⟨isSuccLimit_mul_right (opow_pos e omega1_pos) hx_lim, hlen, fun x' _ ↦ by
            rw [hseq, veblenSeq_beta hω hr0 hqlim]⟩
        · obtain ⟨q', hq'⟩ := exists_add_one_of_not_isSuccLimit hq1 hqlim
          by_cases helim : IsSuccLimit e
          · rw [veblenLen_gamma hω hr0 hq' helim] at hx_lt
            rw [veblenSeq_gamma hω hr0 hq' helim, h1x]
            have hωx_gt : ω₁ < (ω₁ : Ordinal.{0}) ^ x := left_lt_opow one_lt_omega1
              (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hx_lim))
            obtain ⟨hlen_ωx, hseq_ωx⟩ := veblen_of_opow_gamma hωx_gt hx_lim
            rcases eq_or_ne q' 0 with rfl | hq'0
            · simp only [mul_zero, zero_add]
              exact ⟨isSuccLimit_opow one_lt_omega1 hx_lim, hlen_ωx, fun x' _ ↦ by
                rw [hseq_ωx, veblenSeq_gamma hω hr0 hq' helim, mul_zero, zero_add]⟩
            · have hq'ω : q' < ω₁ := (lt_add_one q').trans (hq' ▸ hqω)
              have hωx_lt_e : (ω₁ : Ordinal.{0}) ^ x < ω₁ ^ e :=
                (opow_lt_opow_iff_right one_lt_omega1).2 hx_lt
              obtain ⟨hlen, hseq⟩ := veblen_of_rec (hωx_gt.trans_le le_add_self) hq'0 hq'ω
                hωx_lt_e rfl hωx_gt.le
              exact ⟨isSuccLimit_add _ (isSuccLimit_opow one_lt_omega1 hx_lim), hlen.trans hlen_ωx,
                fun x' _ ↦ by rw [hseq, hseq_ωx, veblenSeq_gamma hω hr0 hq' helim]⟩
          · obtain ⟨e', he'⟩ := exists_add_one_of_not_isSuccLimit he1 helim
            rw [veblenLen_delta hω hr0 hq' he'] at hx_lt
            rw [veblenSeq_delta hω hr0 hq' he', h1x]
            rcases eq_or_ne e' 0 with rfl | he'0
            · rw [opow_zero, one_mul]
              have hq_gt : 1 < q := one_lt_q_of_eq_omega1_mul hω (by simpa [he'] using hη_eq)
              have hq'0 : q' ≠ 0 := fun h0 ↦ by rw [h0, zero_add] at hq'; exact hq_gt.ne' hq'
              have hζ_gt : ω₁ < ω₁ ^ e * q' + x := (hωe_ge.trans (le_mul_left _
                (pos_iff_ne_zero.2 hq'0))).trans_lt (lt_add_of_pos_right _ hx_lim.bot_lt)
              obtain ⟨hlen, hseq⟩ := veblen_of_alpha hζ_gt hq'0 ((lt_add_one q').trans (hq' ▸ hqω))
                (hx_lt.trans_le hωe_ge) rfl hx_lim.ne_zero hx_lt
              exact ⟨isSuccLimit_add _ hx_lim, hlen, fun x' _ ↦ by
                rw [hseq, veblenSeq_delta hω hr0 hq' he', opow_zero, one_mul]⟩
            · have hωe'_pos : 0 < (ω₁ : Ordinal.{0}) ^ e' := opow_pos _ omega1_pos
              have hωe'_ge : ω₁ ≤ (ω₁ : Ordinal.{0}) ^ e' := by
                simpa using opow_le_opow_right omega1_pos (one_le_iff_ne_zero.2 he'0)
              have hωe'x_lim : IsSuccLimit (ω₁ ^ e' * x) := isSuccLimit_mul_right hωe'_pos hx_lim
              have h1x_lt : 1 < x := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hx_lim)
              have hωe'x_gt : ω₁ < ω₁ ^ e' * x := hωe'_ge.trans_lt (by
                simpa using (isNormal_mul_right hωe'_pos).strictMono h1x_lt)
              obtain ⟨hlen_sub, hseq_sub⟩ := veblen_of_beta hωe'x_gt hx_lt rfl hx_lim
              rcases eq_or_ne q' 0 with rfl | hq'0
              · simp only [mul_zero, zero_add]
                exact ⟨hωe'x_lim, hlen_sub, fun x' _ ↦ by
                  rw [hseq_sub, veblenSeq_delta hω hr0 hq' he', mul_zero, zero_add]⟩
              · have hωe'x_lt : ω₁ ^ e' * x < ω₁ ^ e := by
                  rw [he', opow_add_one]; exact (isNormal_mul_right hωe'_pos).strictMono hx_lt
                obtain ⟨hlen, hseq⟩ := veblen_of_rec (hωe'x_gt.trans_le le_add_self) hq'0
                  ((lt_add_one q').trans (hq' ▸ hqω)) hωe'x_lt rfl hωe'x_gt.le
                exact ⟨isSuccLimit_add _ hωe'x_lim, hlen.trans hlen_sub, fun x' _ ↦ by
                  rw [hseq, hseq_sub, veblenSeq_delta hω hr0 hq' he']⟩
      · have hr_lim : IsSuccLimit r := isSuccLimit_of_add_eq hr0 (hsum ▸ hη_lim)
        rcases lt_or_ge r ω₁ with hrω | hrω
        · rw [veblenLen_alpha hω hr0 hrω] at hx_lt; rw [veblenSeq_alpha hω hr0 hrω, h1x]
          have hζ_gt : ω₁ < ω₁ ^ e * q + x := (hωe_ge.trans (le_mul_left _
            (zero_lt_one.trans_le hq1))).trans_lt (lt_add_of_pos_right _ hx_lim.bot_lt)
          obtain ⟨hlen, hseq⟩ := veblen_of_alpha hζ_gt hq0 hqω ((hx_lt.trans hrω).trans_le hωe_ge)
            rfl hx_lim.ne_zero (hx_lt.trans hrω)
          exact ⟨isSuccLimit_add _ hx_lim, hlen, fun x' _ ↦ by
            rw [hseq, veblenSeq_alpha hω hr0 hrω]⟩
        · have hr_lt_η : r < η := mod_opow_log_lt_self ω₁ (omega1_pos.trans hω).ne'
          rw [veblenLen_rec hω hrω] at hx_lt
          obtain ⟨ih_lim, ih_len, ih_seq⟩ := ih r hr_lt_η hr_lim (hr_lt_η.le.trans hη_le) x
            hx_lim hx_lt
          rw [veblenSeq_rec hω hrω]
          set rx := veblenSeq r x
          have hrx_lt : rx < r := veblenSeq_lt hr_lim (hr_lt_η.le.trans hη_le) hx_lt
          have hζ_gt : ω₁ < ω₁ ^ e * q + rx :=
            (hωe_ge.trans (le_mul_left _ (zero_lt_one.trans_le hq1))).trans_lt
              (lt_add_of_pos_right _ ((veblenSeq_pos hr_lim (hr_lt_η.le.trans hη_le)).trans_le
                (veblenSeq_mono hr_lim (hr_lt_η.le.trans hη_le) bot_le hx_lt)))
          refine ⟨isSuccLimit_add _ ih_lim, ?_, fun x' hx' ↦ ?_⟩
          · rcases lt_or_ge rx ω₁ with hrxω | hrxω
            · exact ((veblen_of_alpha hζ_gt hq0 hqω (hrx_lt.trans hrlt) rfl ih_lim.ne_zero
                hrxω).1).trans ((veblenLen_le_omega1_eq hrxω.le).symm.trans ih_len)
            · exact ((veblen_of_rec hζ_gt hq0 hqω (hrx_lt.trans hrlt) rfl hrxω).1).trans ih_len
          · rcases lt_or_ge rx ω₁ with hrxω | hrxω
            · rw [(veblen_of_alpha hζ_gt hq0 hqω (hrx_lt.trans hrlt) rfl ih_lim.ne_zero hrxω).2,
                veblenSeq_rec hω hrω, ← veblenSeq_le_omega1_eq hrxω.le, ih_seq x' hx']
            · rw [(veblen_of_rec hζ_gt hq0 hqω (hrx_lt.trans hrlt) rfl hrxω).2,
                ih_seq x' hx', veblenSeq_rec hω hrω]

/-- Property `2)(a)` (`main.tex:480`): for any limit `x < veblenLen η`, `veblenSeq η x` is a limit
ordinal with `veblenLen (veblenSeq η x) = x` and identical initial segment `x' < x`. -/
lemma veblenSeq_limit_subseq {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁)
    {x : Ordinal.{0}} (hx_lim : IsSuccLimit x) (hx_lt : x < veblenLen η) :
    IsSuccLimit (veblenSeq η x) ∧ veblenLen (veblenSeq η x) = x ∧
      ∀ x' < x, veblenSeq (veblenSeq η x) x' = veblenSeq η x' :=
  veblenSeq_limit_subseq_aux η hη_lim hη_le x hx_lim hx_lt

private lemma between_omega1_opow_mul_zero {e a η' : Ordinal.{0}} (he1 : 1 ≤ e)
    (ha1 : 1 ≤ a) (haω : a < ω₁) (hlo : ω₁ ^ e * a < η') (hhi : η' ≤ ω₁ ^ e * (a + 1)) :
    ω₁ ^ e * a ≤ veblenSeq η' 0 := by
  have hωe_ge : ω₁ ≤ (ω₁ : Ordinal.{0}) ^ e := by
    simpa using opow_le_opow_right omega1_pos he1
  have hω' : ω₁ < η' := (hωe_ge.trans (le_mul_left _ (zero_lt_one.trans_le ha1))).trans_lt hlo
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha1).ne'
  rcases hhi.eq_or_lt with rfl | hlt
  · have ha1_lt : a + 1 < ω₁ := isSuccLimit_omega1.add_one_lt haω
    by_cases helim : IsSuccLimit e
    · rw [(veblen_of_gamma hω' ha1_lt rfl helim).2 0]; exact le_self_add
    · obtain ⟨e', rfl⟩ := exists_add_one_of_not_isSuccLimit he1 helim
      rw [(veblen_of_delta hω' ha1_lt rfl).2 0]; exact le_self_add
  · set r' := η' - ω₁ ^ e * a
    have hsum' : ω₁ ^ e * a + r' = η' := Ordinal.add_sub_cancel_of_le hlo.le
    have hr'0 : r' ≠ 0 := fun h0 ↦ by rw [h0, add_zero] at hsum'; exact hlo.ne hsum'
    have hr'_lt : r' < ω₁ ^ e := (add_lt_add_iff_left _).1
      (calc ω₁ ^ e * a + r' = η' := hsum'
        _ < ω₁ ^ e * (a + 1) := hlt
        _ = ω₁ ^ e * a + ω₁ ^ e := mul_add_one _ _)
    rcases lt_or_ge r' ω₁ with hr'ω | hr'ω
    · rw [(veblen_of_alpha hω' ha0 haω hr'_lt hsum'.symm hr'0 hr'ω).2 0]; exact le_self_add
    · rw [(veblen_of_rec hω' ha0 haω hr'_lt hsum'.symm hr'ω).2 0]; exact le_self_add

private lemma between_omega1_opow_succ_zero {a η' : Ordinal.{0}} (ha1 : 1 ≤ a) (ha_lt : a < ω₁)
    (hη'_lim : IsSuccLimit η') (hlo : ω₁ ^ a < η') (hhi : η' ≤ ω₁ ^ (a + 1)) :
    ω₁ ^ a ≤ veblenSeq η' 0 := by
  have hω' : ω₁ < η' :=
    (by simpa using opow_le_opow_right omega1_pos ha1 : ω₁ ≤ (ω₁ : Ordinal.{0}) ^ a).trans_lt hlo
  rcases hhi.eq_or_lt with rfl | hlt
  · rw [(veblen_of_opow_delta hω').2 0]; simp
  · have hη'_lt : η' < ω₁ ^ ω₁ := hlt.trans
      ((opow_lt_opow_iff_right one_lt_omega1).2 (isSuccLimit_omega1.add_one_lt ha_lt))
    obtain ⟨he1, _, hq1, _, _, hsum⟩ := base_omega1_decomp hω' hη'_lt.le
    set e := log ω₁ η'; set q := η' / ω₁ ^ e; set r := η' % ω₁ ^ e
    have he_eq : e = a := le_antisymm
      (lt_add_one_iff.1 ((lt_opow_iff_log_lt one_lt_omega1 hη'_lim.ne_zero).1 hlt))
      ((opow_le_iff_le_log one_lt_omega1 hη'_lim.ne_zero).1 hlo.le)
    have hωa_le : ω₁ ^ a ≤ ω₁ ^ e * q := he_eq ▸ le_mul_left _ (zero_lt_one.trans_le hq1)
    by_cases hr0 : r = 0
    · have hη_eq : η' = ω₁ ^ e * q := by simpa [hr0] using hsum.symm
      by_cases hqlim : IsSuccLimit q
      · rw [veblenSeq_beta hω' hr0 hqlim, show log ω₁ η' = e from rfl, he_eq, add_zero, mul_one]
      · obtain ⟨q', hq'⟩ := exists_add_one_of_not_isSuccLimit hq1 hqlim
        have hq'1 : 1 ≤ q' := by
          by_contra! hq'0
          have hq1_eq : q = 1 := by rw [hq', lt_one_iff.1 hq'0, zero_add]
          rw [hq1_eq, mul_one, he_eq] at hη_eq; exact hlo.ne hη_eq.symm
        have hle_q' : ω₁ ^ a ≤ ω₁ ^ e * q' := he_eq ▸ le_mul_left _ (zero_lt_one.trans_le hq'1)
        by_cases helim : IsSuccLimit e
        · rw [veblenSeq_gamma hω' hr0 hq' helim]; exact hle_q'.trans le_self_add
        · obtain ⟨e', he'⟩ := exists_add_one_of_not_isSuccLimit he1 helim
          rw [veblenSeq_delta hω' hr0 hq' he']; exact hle_q'.trans le_self_add
    · rcases lt_or_ge r ω₁ with hrω | hrω
      · rw [veblenSeq_alpha hω' hr0 hrω]; exact hωa_le.trans le_self_add
      · rw [veblenSeq_rec hω' hrω]; exact hωa_le.trans le_self_add

private lemma not_isSuccLimit_between_add_one {a b η' : Ordinal.{0}} (hη'_lim : IsSuccLimit η')
    (hlo : a + b < η') (hhi : η' ≤ a + (b + 1)) : False := by
  rw [← add_assoc] at hhi
  have hne : η' ≠ a + b + 1 := fun heq ↦
    not_isSuccLimit_succ _ (succ_eq_add_one (a + b) ▸ heq ▸ hη'_lim)
  exact ((lt_add_one_iff.1 (hhi.lt_of_ne hne)).trans_lt hlo).false

private lemma veblenSeq_zero_le_of_between_aux :
    ∀ η : Ordinal.{0}, IsSuccLimit η → η ≤ ω₁ ^ ω₁ → ∀ {x η' : Ordinal.{0}},
      x < veblenLen η → IsSuccLimit η' → veblenSeq η x < η' → η' ≤ veblenSeq η (x + 1) →
      veblenSeq η x ≤ veblenSeq η' 0 := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη_lim hη_le x η' hx hη'_lim hlo hhi
    rcases le_or_gt η ω₁ with hω | hω
    · rw [veblenSeq_le_omega1_eq hω] at hlo hhi
      exact absurd hhi (not_isSuccLimit_between_add_one hη'_lim hlo)
    · obtain ⟨he1, _, hq1, hqω, hrlt, hsum⟩ := base_omega1_decomp hω hη_le
      set e := log ω₁ η; set q := η / ω₁ ^ e; set r := η % ω₁ ^ e
      have hωe_ge : ω₁ ≤ (ω₁ : Ordinal.{0}) ^ e := by
        simpa using opow_le_opow_right omega1_pos he1
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
      by_cases hr0 : r = 0
      · by_cases hqlim : IsSuccLimit q
        · rw [veblenLen_beta hω hr0 hqlim] at hx; rw [veblenSeq_beta hω hr0 hqlim] at hlo hhi ⊢
          rw [← add_assoc] at hhi
          exact between_omega1_opow_mul_zero he1 le_self_add
            ((one_add_lt_of_isSuccLimit hqlim hx).trans hqω) hlo hhi
        · obtain ⟨q', hq'⟩ := exists_add_one_of_not_isSuccLimit hq1 hqlim
          by_cases helim : IsSuccLimit e
          · rw [veblenLen_gamma hω hr0 hq' helim] at hx
            rw [veblenSeq_gamma hω hr0 hq' helim] at hlo hhi ⊢
            have ha_lt_e : 1 + x < e := one_add_lt_of_isSuccLimit helim hx
            have ha_lt_ω1 : 1 + x < ω₁ :=
              ha_lt_e.trans_le (base_omega1_decomp hω hη_le).2.1
            rw [← add_assoc] at hhi
            rcases eq_or_ne q' 0 with rfl | hq'0
            · simp only [mul_zero, zero_add] at hlo hhi ⊢
              exact between_omega1_opow_succ_zero le_self_add ha_lt_ω1 hη'_lim hlo hhi
            · set r' := η' - ω₁ ^ e * q'
              have hsum' : ω₁ ^ e * q' + r' = η' :=
                Ordinal.add_sub_cancel_of_le (le_self_add.trans hlo.le)
              have hr'_lo : ω₁ ^ (1 + x) < r' :=
                (add_lt_add_iff_left _).1 (hsum'.symm ▸ hlo)
              have hr'_hi : r' ≤ ω₁ ^ ((1 + x) + 1) :=
                (add_le_add_iff_left _).1 (hsum'.symm ▸ hhi)
              have hr'_lim : IsSuccLimit r' :=
                isSuccLimit_of_add_eq ((opow_pos _ omega1_pos).trans hr'_lo).ne' (hsum' ▸ hη'_lim)
              have hr'_lt_e : r' < ω₁ ^ e := hr'_hi.trans_lt
                ((opow_lt_opow_iff_right one_lt_omega1).2 (helim.add_one_lt ha_lt_e))
              have hr'_ge_ω1 : ω₁ ≤ r' :=
                ((by simpa using opow_le_opow_right omega1_pos (le_self_add : 1 ≤ 1 + x) :
                  ω₁ ≤ (ω₁ : Ordinal.{0}) ^ (1 + x)).trans_lt hr'_lo).le
              have hη'_gt : ω₁ < η' := (hωe_ge.trans (le_mul_left _ (pos_iff_ne_zero.2
                hq'0))).trans_lt (lt_of_le_of_lt le_self_add hlo)
              rw [(veblen_of_rec hη'_gt hq'0 ((lt_add_one q').trans (hq' ▸ hqω)) hr'_lt_e
                hsum'.symm hr'_ge_ω1).2 0]
              exact (add_le_add_iff_left _).2
                (between_omega1_opow_succ_zero le_self_add ha_lt_ω1 hr'_lim hr'_lo hr'_hi)
          · obtain ⟨e', he'⟩ := exists_add_one_of_not_isSuccLimit he1 helim
            rw [veblenLen_delta hω hr0 hq' he'] at hx
            rw [veblenSeq_delta hω hr0 hq' he'] at hlo hhi ⊢
            rcases eq_or_ne e' 0 with rfl | he'0
            · rw [opow_zero, one_mul] at hlo hhi ⊢
              rw [← add_assoc 1 x 1] at hhi
              exact absurd hhi (not_isSuccLimit_between_add_one hη'_lim hlo)
            · have he'1 : 1 ≤ e' := one_le_iff_ne_zero.2 he'0
              have haω : 1 + x < ω₁ := isPrincipal_add_omega1 one_lt_omega1 hx
              rw [← add_assoc] at hhi
              rcases eq_or_ne q' 0 with rfl | hq'0
              · simp only [mul_zero, zero_add] at hlo hhi ⊢
                exact between_omega1_opow_mul_zero he'1 le_self_add haω hlo hhi
              · set r' := η' - ω₁ ^ e * q'
                have hsum' : ω₁ ^ e * q' + r' = η' :=
                  Ordinal.add_sub_cancel_of_le (le_self_add.trans hlo.le)
                have hr'_lo : ω₁ ^ e' * (1 + x) < r' :=
                  (add_lt_add_iff_left _).1 (hsum'.symm ▸ hlo)
                have hr'_hi : r' ≤ ω₁ ^ e' * ((1 + x) + 1) :=
                  (add_le_add_iff_left _).1 (hsum'.symm ▸ hhi)
                have hr'_lt_e : r' < ω₁ ^ e := hr'_hi.trans_lt (by
                  rw [he', opow_add_one]
                  exact (isNormal_mul_right (opow_pos _ omega1_pos)).strictMono
                    (isSuccLimit_omega1.add_one_lt haω))
                have hr'_ge_ω1 : ω₁ ≤ r' :=
                  (((by simpa using opow_le_opow_right omega1_pos he'1 :
                    ω₁ ≤ (ω₁ : Ordinal.{0}) ^ e').trans
                      (le_mul_left _ (zero_lt_one.trans_le le_self_add))).trans_lt hr'_lo).le
                have hη'_gt : ω₁ < η' := (hωe_ge.trans (le_mul_left _ (pos_iff_ne_zero.2
                  hq'0))).trans_lt (lt_of_le_of_lt le_self_add hlo)
                rw [(veblen_of_rec hη'_gt hq'0 ((lt_add_one q').trans (hq' ▸ hqω)) hr'_lt_e
                  hsum'.symm hr'_ge_ω1).2 0]
                exact (add_le_add_iff_left _).2
                  (between_omega1_opow_mul_zero he'1 le_self_add haω hr'_lo hr'_hi)
      · have hr_lim : IsSuccLimit r := isSuccLimit_of_add_eq hr0 (hsum ▸ hη_lim)
        rcases lt_or_ge r ω₁ with hrω | hrω
        · rw [veblenSeq_alpha hω hr0 hrω] at hlo hhi
          rw [← add_assoc 1 x 1] at hhi
          exact absurd hhi (not_isSuccLimit_between_add_one hη'_lim hlo)
        · have hr_lt_η : r < η := mod_opow_log_lt_self ω₁ (omega1_pos.trans hω).ne'
          rw [veblenLen_rec hω hrω] at hx; rw [veblenSeq_rec hω hrω] at hlo hhi ⊢
          set r' := η' - ω₁ ^ e * q
          have hsum' : ω₁ ^ e * q + r' = η' :=
            Ordinal.add_sub_cancel_of_le (le_self_add.trans hlo.le)
          have hr'_lo : veblenSeq r x < r' := (add_lt_add_iff_left _).1 (hsum'.symm ▸ hlo)
          have hr'_hi : r' ≤ veblenSeq r (x + 1) := (add_le_add_iff_left _).1 (hsum'.symm ▸ hhi)
          have hr'_lim : IsSuccLimit r' := isSuccLimit_of_add_eq
            (((veblenSeq_pos hr_lim (hr_lt_η.le.trans hη_le)).trans_le
              (veblenSeq_mono hr_lim (hr_lt_η.le.trans hη_le) bot_le hx)).trans hr'_lo).ne'
              (hsum' ▸ hη'_lim)
          have hr_gt_ω1 : ω₁ < r := hrω.lt_of_ne fun hr_eq ↦ by
            rw [← hr_eq, veblenSeq_le_omega1_eq le_rfl] at hr'_lo hr'_hi
            exact absurd hr'_hi (not_isSuccLimit_between_add_one hr'_lim hr'_lo)
          have hr'_gt_ω1 : ω₁ < r' :=
            (omega1_le_veblenSeq_zero hr_lim (hr_lt_η.le.trans hη_le) hr_gt_ω1).trans_lt
              ((veblenSeq_mono hr_lim (hr_lt_η.le.trans hη_le) bot_le hx).trans_lt hr'_lo)
          have hr'_lt_r : r' < r := hr'_hi.trans_lt (veblenSeq_lt hr_lim (hr_lt_η.le.trans hη_le)
            ((isSuccLimit_veblenLen hr_lim (hr_lt_η.le.trans hη_le)).add_one_lt hx))
          have hη'_gt : ω₁ < η' :=
            (hωe_ge.trans (le_mul_left _ (zero_lt_one.trans_le hq1))).trans_lt
              (lt_of_le_of_lt le_self_add hlo)
          rw [(veblen_of_rec hη'_gt hq0 hqω (hr'_lt_r.trans hrlt) hsum'.symm hr'_gt_ω1.le).2 0]
          exact (add_le_add_iff_left _).2
            (ih r hr_lt_η hr_lim (hr_lt_η.le.trans hη_le) hx hr'_lim hr'_lo hr'_hi)

/-- Property `2)(b)` (`main.tex:484`): if `η'` is a limit ordinal with
`veblenSeq η x < η' ≤ veblenSeq η (x + 1)` (`x < veblenLen η`), then
`veblenSeq η x ≤ veblenSeq η' 0`. -/
lemma veblenSeq_zero_le_of_between {η : Ordinal.{0}} (hη_lim : IsSuccLimit η)
    (hη_le : η ≤ ω₁ ^ ω₁) {x η' : Ordinal.{0}} (hx : x < veblenLen η) (hη'_lim : IsSuccLimit η')
    (hlo : veblenSeq η x < η') (hhi : η' ≤ veblenSeq η (x + 1)) :
    veblenSeq η x ≤ veblenSeq η' 0 :=
  veblenSeq_zero_le_of_between_aux η hη_lim hη_le hx hη'_lim hlo hhi

/-! ### §3.2 Veblen's hierarchy `veblenPhi` (`𝔉₀`) -/

/-- Veblen's transfinite sequence `φ_η` (`𝔉₀`, `η ≤ ω₁ ^ ω₁ + 1`) of class-1 normal functions
(§3.2). -/
noncomputable def veblenPhi : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun η rec ↦
    if η = 0 then fun x ↦ (ω : Ordinal.{0}) ^ x
    else if hsucc : ∃ η', η = η' + 1 then
      segDeriv ω₁
        (rec hsucc.choose ((lt_add_one hsucc.choose).trans_eq hsucc.choose_spec.symm))
    else if veblenLen η < ω₁ then
      segInter ω₁ fun x : Set.Iio (veblenLen η) ↦
        if hlt : veblenSeq η x.1 < η then rec (veblenSeq η x.1) hlt else fun _ ↦ 0
    else fun x ↦
      if hlt : veblenSeq η x < η then rec (veblenSeq η x) hlt 1 else 0

/-- Evaluation of `veblenPhi 0` (`1)(a)`). -/
@[simp]
lemma veblenPhi_zero (x : Ordinal.{0}) : veblenPhi 0 x = (ω : Ordinal.{0}) ^ x := by
  classical
  rw [veblenPhi, WellFoundedLT.fix_eq, ite_eq_left rfl]

/-- Evaluation of `veblenPhi` at successor indices (`1)(b)`). -/
lemma veblenPhi_add_one (η : Ordinal.{0}) :
    veblenPhi (η + 1) = segDeriv ω₁ (veblenPhi η) := by
  classical
  have hne : η + 1 ≠ 0 := (zero_lt_one.trans_le le_add_self).ne'
  have hex : ∃ w, η + 1 = w + 1 := ⟨η, rfl⟩
  have hch : hex.choose = η := add_one_inj.1 hex.choose_spec.symm
  rw [veblenPhi, WellFoundedLT.fix_eq, ite_eq_right hne, dite_eq_left hex]
  dsimp only; rw [hch]

/-- Evaluation of `veblenPhi` at second-kind limit indices (`1)(c)`). -/
lemma veblenPhi_secondKind {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁)
    (hlen : veblenLen η < ω₁) :
    veblenPhi η = segInter ω₁ fun x : Set.Iio (veblenLen η) ↦
      veblenPhi (veblenSeq η x.1) := by
  classical
  have hnot : ¬ ∃ w, η = w + 1 := fun ⟨_, hw⟩ ↦ not_isSuccLimit_of_add_one hw hη_lim
  rw [veblenPhi, WellFoundedLT.fix_eq, ite_eq_right hη_lim.ne_zero, dite_eq_right hnot,
    ite_eq_left hlen]
  congr 1; funext x; dsimp only
  exact dite_eq_left (veblenSeq_lt hη_lim hη_le x.2)

/-- Evaluation of `veblenPhi` at third-kind limit indices (`1)(d)`). -/
lemma veblenPhi_thirdKind {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁)
    (hlen : veblenLen η = ω₁) {x : Ordinal.{0}} (hx : x < ω₁) :
    veblenPhi η x = veblenPhi (veblenSeq η x) 1 := by
  classical
  have hnot : ¬ ∃ w, η = w + 1 := fun ⟨_, hw⟩ ↦ not_isSuccLimit_of_add_one hw hη_lim
  rw [veblenPhi, WellFoundedLT.fix_eq, ite_eq_right hη_lim.ne_zero, dite_eq_right hnot,
    ite_eq_right hlen.not_lt]
  exact dite_eq_left (veblenSeq_lt hη_lim hη_le (hlen ▸ hx))

/-- Values of `segDeriv ω₁ f` lie in `segVal ω₁ f` for any class-1 normal function `f`. -/
lemma segVal_segDeriv_subset_omega1 {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass 1 f) :
    segVal ω₁ (segDeriv ω₁ f) ⊆ segVal ω₁ f := by
  have hf' : IsNormalOn (ℵ_ (1 : Ordinal.{0})).ord f := by rwa [ord_aleph]
  have h := hf'.segVal_segDeriv_subset isRegular_aleph1 aleph1_ne_aleph0
  rwa [ord_aleph] at h

/-- Fixed-point membership characterization for `segDeriv ω₁ f`. -/
lemma mem_segVal_segDeriv_omega1_iff {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass 1 f)
    {y : Ordinal.{0}} :
    y ∈ segVal ω₁ (segDeriv ω₁ f) ↔ 1 ≤ y ∧ y < ω₁ ∧ f y = y := by
  have hf' : IsNormalOn (ℵ_ (1 : Ordinal.{0})).ord f := by rwa [ord_aleph]
  have h := hf'.mem_segVal_segDeriv_iff isRegular_aleph1 aleph1_ne_aleph0 (y := y)
  rwa [ord_aleph] at h

/-- Common-value intersection of `< ω₁` many class-1 normal functions is normal of class 1. -/
lemma isNormalOn_segInter_omega1 {lam : Ordinal.{0}} (hlam : IsSuccLimit lam) (hlamω : lam < ω₁)
    {f : Set.Iio lam → Ordinal.{0} → Ordinal.{0}}
    (hf : ∀ μ : Set.Iio lam, IsNormalClass 1 (f μ)) :
    IsNormalClass 1 (segInter ω₁ f) ∧
      segVal ω₁ (segInter ω₁ f) = ⋂ μ : Set.Iio lam, segVal ω₁ (f μ) := by
  have : Nonempty (Set.Iio lam) := ⟨⟨0, hlam.bot_lt⟩⟩
  have hι : Cardinal.lift.{0} #(Set.Iio lam) < Cardinal.lift.{1} (ℵ_ (1 : Ordinal.{0})) := by
    rwa [Cardinal.lift_id'.{0, 1}, cardinalMk_Iio, Cardinal.lift_lt, ← lt_ord, ord_aleph]
  have h := isNormalOn_segInter isRegular_aleph1 aleph1_ne_aleph0 hι
    fun μ ↦ by have hμ := hf μ; rwa [ord_aleph]
  rwa [ord_aleph] at h

private lemma segVal_veblenPhi_secondKind_of_ih {η : Ordinal.{0}} (hη_lim : IsSuccLimit η)
    (hη_le : η ≤ ω₁ ^ ω₁) (hlen : veblenLen η < ω₁)
    (hsub : ∀ μ < veblenLen η, IsNormalClass 1 (veblenPhi (veblenSeq η μ))) :
    segVal ω₁ (veblenPhi η) =
      ⋂ μ : Set.Iio (veblenLen η), segVal ω₁ (veblenPhi (veblenSeq η μ.1)) := by
  rw [veblenPhi_secondKind hη_lim hη_le hlen]
  exact (isNormalOn_segInter_omega1 (isSuccLimit_veblenLen hη_lim hη_le) hlen
    fun μ ↦ hsub μ.1 μ.2).2

private lemma veblenPhi_arrow_one_of_ih {ν : Ordinal.{0}} (hν_lim : IsSuccLimit ν)
    (hν_le : ν ≤ ω₁ ^ ω₁) (hsub_norm : ∀ μ < ν, IsNormalClass 1 (veblenPhi μ))
    (harrow : ∀ a b, a < b → b < veblenLen ν →
      arrowRel ω₁ veblenPhi (veblenSeq ν a) (veblenSeq ν b)) :
    arrowRel ω₁ veblenPhi (veblenSeq ν 1) ν := by
  intro μ h1μ hμν
  rcases hμν.lt_or_eq with hlt | rfl
  · have hsup : μ < ⨆ y : Set.Iio (veblenLen ν), veblenSeq ν y.1 := by
      rwa [veblenSeq_iSup hν_lim hν_le]
    obtain ⟨y, hy⟩ := Ordinal.lt_iSup_iff.1 hsup
    have h2 : (2 : Ordinal.{0}) < veblenLen ν := (natCast_lt_omega0 2).trans_le
      (omega0_le_of_isSuccLimit (isSuccLimit_veblenLen hν_lim hν_le))
    set b := max 2 y.1
    have hb_lt : b < veblenLen ν := max_lt h2 y.2
    exact harrow 1 b (one_lt_two.trans_le (le_max_left 2 y.1)) hb_lt μ h1μ
      (hy.le.trans (veblenSeq_mono hν_lim hν_le (le_max_right 2 y.1) hb_lt))
  · rcases (veblenLen_le_omega1 hν_lim hν_le).lt_or_eq with hlen | hlen
    · have hval := segVal_veblenPhi_secondKind_of_ih hν_lim hν_le hlen
        fun x hx ↦ hsub_norm (veblenSeq μ x) (veblenSeq_lt hν_lim hν_le hx)
      intro z hz; rw [hval] at hz
      have h1len : 1 < veblenLen μ :=
        one_lt_omega0.trans_le (omega0_le_of_isSuccLimit (isSuccLimit_veblenLen hν_lim hν_le))
      exact Set.mem_iInter.1 hz ⟨1, h1len⟩
    · intro z hz
      obtain ⟨w, hw1, hwω, rfl⟩ := mem_segVal_iff.1 hz
      rw [veblenPhi_thirdKind hν_lim hν_le hlen hwω]
      have hmem : veblenPhi (veblenSeq μ w) 1 ∈ segVal ω₁ (veblenPhi (veblenSeq μ w)) :=
        ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩
      rcases hw1.eq_or_lt with rfl | h1w
      · exact hmem
      · exact (harrow 1 w h1w (hlen ▸ hwω)).subset
          (veblenSeq_strictMono hν_lim hν_le h1w (hlen ▸ hwω)) hmem

private lemma veblenPhi_spec :
    ∀ η : Ordinal.{0}, η ≤ ω₁ ^ ω₁ + 1 →
      IsNormalClass 1 (veblenPhi η) ∧
      (∀ z ∈ segVal ω₁ (veblenPhi η), IsSuccLimit z) ∧
      (IsSuccLimit η → ∀ x < veblenLen η,
        arrowRel ω₁ veblenPhi (veblenSeq η x + 1) (veblenSeq η (x + 1))) ∧
      (IsSuccLimit η → ∀ a b, a < b → b < veblenLen η →
        arrowRel ω₁ veblenPhi (veblenSeq η a) (veblenSeq η b)) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη_le
    rcases zero_or_succ_or_isSuccLimit η with rfl | ⟨η', rfl⟩ | hη_lim
    · have hnorm0 : IsNormalClass 1 (veblenPhi 0) := by
        have hop := isNormalOn_opow_of_ord (aleph0_le_aleph 1) one_lt_omega0 (by simp)
        rw [ord_aleph] at hop
        exact isNormalOn_congr hop (fun x _ _ ↦ (veblenPhi_zero x).symm)
      have hlim0 : ∀ z ∈ segVal ω₁ (veblenPhi 0), IsSuccLimit z := by
        rintro z ⟨x, ⟨hx1, _⟩, rfl⟩; rw [veblenPhi_zero]
        exact isSuccLimit_opow_left isSuccLimit_omega0 (one_le_iff_pos.1 hx1).ne'
      exact ⟨hnorm0, hlim0, fun h ↦ absurd h not_isSuccLimit_zero,
        fun h ↦ absurd h not_isSuccLimit_zero⟩
    · rw [succ_eq_add_one] at hη_le ⊢
      obtain ⟨hnorm', hlim', _, _⟩ := ih η' (lt_add_one η') (le_self_add.trans hη_le)
      rw [veblenPhi_add_one]
      exact ⟨sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hnorm',
        fun z hz ↦ hlim' z (segVal_segDeriv_subset_omega1 hnorm' hz),
        fun h ↦ absurd h (succ_eq_add_one η' ▸ not_isSuccLimit_succ η'),
        fun h ↦ absurd h (succ_eq_add_one η' ▸ not_isSuccLimit_succ η')⟩
    · have hη_le_pow : η ≤ ω₁ ^ ω₁ := lt_add_one_iff.1 (lt_of_le_of_ne hη_le fun heq ↦
        not_isSuccLimit_succ (ω₁ ^ ω₁) (succ_eq_add_one (ω₁ ^ ω₁) ▸ heq ▸ hη_lim))
      have hstep : ∀ x < veblenLen η,
          arrowRel ω₁ veblenPhi (veblenSeq η x + 1) (veblenSeq η (x + 1)) := by
        intro x hx
        have hchain : ∀ ζ : Ordinal.{0}, ζ ≤ veblenSeq η (x + 1) →
            veblenSeq η x + 1 ≤ ζ → arrowRel ω₁ veblenPhi (veblenSeq η x + 1) ζ := by
          intro ζ
          induction ζ using WellFoundedLT.induction with
          | ind ζ ihζ =>
            intro hζ_hi hζ_lo
            rcases hζ_lo.eq_or_lt with rfl | hlt_lo
            · exact arrowRel_self _
            · have hζ_lt_η : ζ < η := hζ_hi.trans_lt (veblenSeq_lt hη_lim hη_le_pow
                ((isSuccLimit_veblenLen hη_lim hη_le_pow).add_one_lt hx))
              rcases zero_or_succ_or_isSuccLimit ζ with rfl | ⟨ζ', rfl⟩ | hζ_lim
              · exact absurd hlt_lo not_lt_bot
              · have hζ'_lt : ζ' < succ ζ' := lt_succ ζ'
                have hζ'_hi : ζ' ≤ veblenSeq η (x + 1) := (le_succ ζ').trans hζ_hi
                have hζ'_lo : veblenSeq η x + 1 ≤ ζ' := lt_succ_iff.1 hlt_lo
                have hζ'_lt_η : ζ' < η := hζ'_lt.trans hζ_lt_η
                rw [succ_eq_add_one]
                have h2 : arrowRel ω₁ veblenPhi ζ' (ζ' + 1) := by
                  rw [arrowRel_add_one_iff, veblenPhi_add_one]
                  exact segVal_segDeriv_subset_omega1 (ih ζ' hζ'_lt_η (hζ'_lt_η.le.trans hη_le)).1
                exact arrowRel_trans_le (ihζ ζ' hζ'_lt hζ'_hi hζ'_lo) h2 hζ'_lo
              · have h0_le := veblenSeq_zero_le_of_between hη_lim hη_le_pow hx hζ_lim
                  ((lt_add_one _).trans hlt_lo) hζ_hi
                have hζ_le_pow : ζ ≤ ω₁ ^ ω₁ := hζ_lt_η.le.trans hη_le_pow
                have h1len : 1 < veblenLen ζ := one_lt_omega0.trans_le
                  (omega0_le_of_isSuccLimit (isSuccLimit_veblenLen hζ_lim hζ_le_pow))
                have hζ1_lt : veblenSeq ζ 1 < ζ := veblenSeq_lt hζ_lim hζ_le_pow h1len
                have hlo1 : veblenSeq η x + 1 ≤ veblenSeq ζ 1 := add_one_le_of_lt
                  (h0_le.trans_lt (veblenSeq_strictMono hζ_lim hζ_le_pow zero_lt_one h1len))
                have ih_ζ := ih ζ hζ_lt_η (hζ_lt_η.le.trans hη_le)
                have h2 := veblenPhi_arrow_one_of_ih hζ_lim hζ_le_pow
                  (fun μ hμ ↦ (ih μ (hμ.trans hζ_lt_η) ((hμ.trans hζ_lt_η).le.trans hη_le)).1)
                  (ih_ζ.2.2.2 hζ_lim)
                exact arrowRel_trans_le (ihζ (veblenSeq ζ 1) hζ1_lt (hζ1_lt.le.trans hζ_hi) hlo1)
                  h2 hlo1
        exact hchain (veblenSeq η (x + 1)) le_rfl (add_one_le_of_lt (veblenSeq_strictMono hη_lim
          hη_le_pow (lt_add_one x) ((isSuccLimit_veblenLen hη_lim hη_le_pow).add_one_lt hx)))
      have harrow : ∀ a b, a < b → b < veblenLen η →
          arrowRel ω₁ veblenPhi (veblenSeq η a) (veblenSeq η b) := by
        intro a b hab hb
        induction b using WellFoundedLT.induction generalizing a with
        | ind b ihb =>
          rcases zero_or_succ_or_isSuccLimit b with rfl | ⟨b', rfl⟩ | hb_lim
          · exact absurd hab not_lt_bot
          · rw [succ_eq_add_one] at hab hb ⊢
            have hb'_lt : b' < veblenLen η := (lt_add_one b').trans hb
            have hseq_b' : veblenSeq η b' < η := veblenSeq_lt hη_lim hη_le_pow hb'_lt
            have hstep_b' : arrowRel ω₁ veblenPhi (veblenSeq η b') (veblenSeq η (b' + 1)) := by
              have h1 : arrowRel ω₁ veblenPhi (veblenSeq η b') (veblenSeq η b' + 1) := by
                rw [arrowRel_add_one_iff, veblenPhi_add_one]
                exact segVal_segDeriv_subset_omega1
                  (ih (veblenSeq η b') hseq_b' (hseq_b'.le.trans hη_le)).1
              exact arrowRel_trans (lt_add_one _) h1 (hstep b' hb'_lt)
            rcases (lt_add_one_iff.1 hab).eq_or_lt with rfl | hab'
            · exact hstep_b'
            · exact arrowRel_trans (veblenSeq_strictMono hη_lim hη_le_pow hab' hb'_lt)
                (ihb b' (lt_add_one b') a hab' hb'_lt) hstep_b'
          · intro μ hμ_lo hμ_hi
            have hsubseq := veblenSeq_limit_subseq hη_lim hη_le_pow hb_lim hb
            have hsb_lt : veblenSeq η b < η := veblenSeq_lt hη_lim hη_le_pow hb
            have hsb_le : veblenSeq η b ≤ ω₁ ^ ω₁ := hsb_lt.le.trans hη_le_pow
            rcases hμ_hi.lt_or_eq with hμ_lt | rfl
            · have hsup : μ < ⨆ x' : Set.Iio (veblenLen (veblenSeq η b)),
                  veblenSeq (veblenSeq η b) x'.1 := by rwa [veblenSeq_iSup hsubseq.1 hsb_le]
              obtain ⟨x', hx'⟩ := Ordinal.lt_iSup_iff.1 hsup
              have hx'b : x'.1 < b := lt_of_lt_of_eq x'.2 hsubseq.2.1
              rw [hsubseq.2.2 x'.1 hx'b] at hx'
              set c := max (a + 1) x'.1
              have hc_lt : c < b := max_lt (hb_lim.add_one_lt hab) hx'b
              exact ihb c hc_lt a ((lt_add_one a).trans_le (le_max_left _ _)) (hc_lt.trans hb) μ
                hμ_lo (hx'.le.trans (veblenSeq_mono hη_lim hη_le_pow (le_max_right _ _)
                  (hc_lt.trans hb)))
            · have hbω : b < ω₁ := hb.trans_le (veblenLen_le_omega1 hη_lim hη_le_pow)
              have hlen_sub : veblenLen (veblenSeq η b) < ω₁ := hsubseq.2.1.symm ▸ hbω
              have hval := segVal_veblenPhi_secondKind_of_ih hsubseq.1 hsb_le hlen_sub fun i hi ↦
                (ih _ ((veblenSeq_lt hsubseq.1 hsb_le hi).trans hsb_lt)
                  (((veblenSeq_lt hsubseq.1 hsb_le hi).trans hsb_lt).le.trans hη_le)).1
              intro z hz; rw [hval] at hz
              have hmem := Set.mem_iInter.1 hz ⟨a, hsubseq.2.1.symm ▸ hab⟩
              rwa [hsubseq.2.2 a hab] at hmem
      have hcond : ∀ μ, 1 ≤ μ → μ < veblenLen η →
          segVal ω₁ (veblenPhi (veblenSeq η μ)) ⊆
            ⋂ ν < μ, segVal ω₁ (segDeriv ω₁ (veblenPhi (veblenSeq η ν))) := by
        intro μ _ hμ z hz; simp only [Set.mem_iInter]; intro ν hνμ
        have hν1_le : ν + 1 ≤ μ := add_one_le_of_lt hνμ
        have hz_ν1 : z ∈ segVal ω₁ (veblenPhi (veblenSeq η (ν + 1))) := by
          rcases hν1_le.eq_or_lt with rfl | hlt
          · exact hz
          · exact (harrow (ν + 1) μ hlt hμ).subset
              (veblenSeq_strictMono hη_lim hη_le_pow hlt hμ) hz
        rw [← veblenPhi_add_one (veblenSeq η ν)]
        have hle_succ : veblenSeq η ν + 1 ≤ veblenSeq η (ν + 1) :=
          add_one_le_of_lt (veblenSeq_strictMono hη_lim hη_le_pow (lt_add_one ν)
            (hν1_le.trans_lt hμ))
        rcases hle_succ.eq_or_lt with heq | hlt
        · rwa [heq]
        · exact (hstep ν (hνμ.trans hμ)).subset hlt hz_ν1
      have hsub_norm : ∀ μ < veblenLen η, IsNormalClass 1 (veblenPhi (veblenSeq η μ)) :=
        fun μ hμ ↦ (ih _ (veblenSeq_lt hη_lim hη_le_pow hμ)
          ((veblenSeq_lt hη_lim hη_le_pow hμ).le.trans hη_le)).1
      have hsub_lim : ∀ μ < veblenLen η,
          ∀ z ∈ segVal ω₁ (veblenPhi (veblenSeq η μ)), IsSuccLimit z :=
        fun μ hμ ↦ (ih _ (veblenSeq_lt hη_lim hη_le_pow hμ)
          ((veblenSeq_lt hη_lim hη_le_pow hμ).le.trans hη_le)).2.1
      rcases (veblenLen_le_omega1 hη_lim hη_le_pow).lt_or_eq with hlen | hlen
      · rw [veblenPhi_secondKind hη_lim hη_le_pow hlen]
        have hnorm_val := isNormalOn_segInter_omega1 (isSuccLimit_veblenLen hη_lim hη_le_pow) hlen
          (fun μ ↦ hsub_norm μ.1 μ.2)
        refine ⟨hnorm_val.1, fun z hz ↦ ?_, fun _ ↦ hstep, fun _ ↦ harrow⟩
        rw [hnorm_val.2] at hz
        exact hsub_lim 0 (veblenLen_pos hη_lim hη_le_pow) z
          (Set.mem_iInter.1 hz ⟨0, veblenLen_pos hη_lim hη_le_pow⟩)
      · have hdiag : IsNormalClass 1 (fun x ↦ veblenPhi (veblenSeq η x) 1) := by
          refine sec2_diag_normal zero_lt_one isRegular_aleph1
            (fun μ hμ ↦ hsub_norm μ (hlen ▸ by simpa using hμ))
            (fun μ hμ1 hμ ↦ hcond μ hμ1 (hlen ▸ by simpa using hμ)) ?_
            (fun μ hμ ↦ hsub_lim μ (hlen ▸ by simpa using hμ))
          intro μ hμ hμ_lim
          have hμ_lt : μ < veblenLen η := hlen ▸ by simpa using hμ
          have hsubseq := veblenSeq_limit_subseq hη_lim hη_le_pow hμ_lim hμ_lt
          have hsμ_lt : veblenSeq η μ < η := veblenSeq_lt hη_lim hη_le_pow hμ_lt
          have hsμ_le : veblenSeq η μ ≤ ω₁ ^ ω₁ := hsμ_lt.le.trans hη_le_pow
          have hlen_sub : veblenLen (veblenSeq η μ) < ω₁ :=
            hsubseq.2.1.symm ▸ by simpa using hμ
          have hval := segVal_veblenPhi_secondKind_of_ih hsubseq.1 hsμ_le hlen_sub fun i hi ↦
            (ih _ ((veblenSeq_lt hsubseq.1 hsμ_le hi).trans hsμ_lt)
              (((veblenSeq_lt hsubseq.1 hsμ_le hi).trans hsμ_lt).le.trans hη_le)).1
          rw [hval]; ext z; simp only [Set.mem_iInter]
          refine ⟨fun h ⟨i, hi⟩ ↦ ?_, fun h ⟨i, hi⟩ ↦ ?_⟩
          · have hm := h ⟨i, hsubseq.2.1.symm ▸ hi⟩; rwa [hsubseq.2.2 i hi] at hm
          · have hi' : i < μ := lt_of_lt_of_eq hi hsubseq.2.1
            have hm := h ⟨i, hi'⟩; rwa [← hsubseq.2.2 i hi'] at hm
        have hnorm : IsNormalClass 1 (veblenPhi η) := isNormalOn_congr hdiag fun x _ hx ↦
          (veblenPhi_thirdKind hη_lim hη_le_pow hlen (by simpa using hx)).symm
        refine ⟨hnorm, fun z hz ↦ ?_, fun _ ↦ hstep, fun _ ↦ harrow⟩
        obtain ⟨x, _, hxω, rfl⟩ := mem_segVal_iff.1 hz
        rw [veblenPhi_thirdKind hη_lim hη_le_pow hlen hxω]
        exact hsub_lim x (hlen ▸ hxω) _ ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩

/-- Every function `veblenPhi η` (`η ≤ ω₁ ^ ω₁ + 1`) is a normal function of class 1 (§3.2). -/
lemma veblenPhi_normal {η : Ordinal.{0}} (hη : η ≤ ω₁ ^ ω₁ + 1) :
    IsNormalClass 1 (veblenPhi η) := (veblenPhi_spec η hη).1

/-- Every value in `segVal ω₁ (veblenPhi η)` (`η ≤ ω₁ ^ ω₁ + 1`) is a limit ordinal (§3.2). -/
lemma veblenPhi_isSuccLimit {η : Ordinal.{0}} (hη : η ≤ ω₁ ^ ω₁ + 1) {z : Ordinal.{0}}
    (hz : z ∈ segVal ω₁ (veblenPhi η)) : IsSuccLimit z := (veblenPhi_spec η hη).2.1 z hz

/-- Property `3)` (`main.tex:493`): for limit `η ≤ ω₁ ^ ω₁` and `x < veblenLen η`,
`veblenSeq η x + 1 → veblenSeq η (x + 1)`. -/
lemma veblenPhi_arrow {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁)
    {x : Ordinal.{0}} (hx : x < veblenLen η) :
    arrowRel ω₁ veblenPhi (veblenSeq η x + 1) (veblenSeq η (x + 1)) :=
  (veblenPhi_spec η (hη_le.trans le_self_add)).2.2.1 hη_lim x hx

/-- For limit `η ≤ ω₁ ^ ω₁` and `a < b < veblenLen η`, `veblenSeq η a → veblenSeq η b`. -/
lemma veblenPhi_arrow_of_lt {η : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁)
    {a b : Ordinal.{0}} (hab : a < b) (hb : b < veblenLen η) :
    arrowRel ω₁ veblenPhi (veblenSeq η a) (veblenSeq η b) :=
  (veblenPhi_spec η (hη_le.trans le_self_add)).2.2.2 hη_lim a b hab hb

/-- Value-set arrow along the first step `veblenSeq ν 1 → ν` for limit `ν ≤ ω₁ ^ ω₁`. -/
lemma veblenPhi_arrow_seq_one {ν : Ordinal.{0}} (hν_lim : IsSuccLimit ν) (hν_le : ν ≤ ω₁ ^ ω₁) :
    arrowRel ω₁ veblenPhi (veblenSeq ν 1) ν :=
  veblenPhi_arrow_one_of_ih hν_lim hν_le
    (fun _ hμ ↦ veblenPhi_normal (hμ.le.trans (hν_le.trans le_self_add)))
    (fun _ _ hab hb ↦ veblenPhi_arrow_of_lt hν_lim hν_le hab hb)

/-- For limit `η ≤ ω₁ ^ ω₁`, `a < veblenLen η`, and `veblenSeq η a < η' < η`, we have
`segVal ω₁ (veblenPhi η') ⊆ segVal ω₁ (veblenPhi (veblenSeq η a + 1))`. -/
lemma veblenPhi_arrow_above {η a η' : Ordinal.{0}} (hη_lim : IsSuccLimit η) (hη_le : η ≤ ω₁ ^ ω₁)
    (ha : a < veblenLen η) (hlo : veblenSeq η a < η') (hhi : η' < η) :
    segVal ω₁ (veblenPhi η') ⊆ segVal ω₁ (veblenPhi (veblenSeq η a + 1)) := by
  have hsup : η' < ⨆ b : Set.Iio (veblenLen η), veblenSeq η b.1 := by
    rwa [veblenSeq_iSup hη_lim hη_le]
  obtain ⟨b', hb'⟩ := Ordinal.lt_iSup_iff.1 hsup
  have hlen_lim := isSuccLimit_veblenLen hη_lim hη_le
  set b := max (a + 1) b'.1
  have hb_len : b < veblenLen η := max_lt (hlen_lim.add_one_lt ha) b'.2
  have harr1 := veblenPhi_arrow hη_lim hη_le ha
  have harr2 : arrowRel ω₁ veblenPhi (veblenSeq η (a + 1)) (veblenSeq η b) := by
    rcases (le_max_left (a + 1) b'.1).eq_or_lt with heq | hlt
    · rw [heq]; exact arrowRel_self _
    · exact veblenPhi_arrow_of_lt hη_lim hη_le hlt hb_len
  have harr := arrowRel_trans_le harr1 harr2
    (add_one_le_of_lt (veblenSeq_strictMono hη_lim hη_le (lt_add_one a) (hlen_lim.add_one_lt ha)))
  have hη'_le_b : η' ≤ veblenSeq η b :=
    hb'.le.trans (veblenSeq_mono hη_lim hη_le (le_max_right _ _) hb_len)
  rcases (add_one_le_of_lt hlo).eq_or_lt with rfl | hlt
  · exact Subset.rfl
  · exact harr η' hlt hη'_le_b

private lemma veblenPhi_secondKind_hcond {η : Ordinal.{0}} (hη_lim : IsSuccLimit η)
    (hη_le : η ≤ ω₁ ^ ω₁) :
    ∀ μ, 1 ≤ μ → μ < veblenLen η →
      segVal ω₁ (veblenPhi (veblenSeq η μ)) ⊆
        ⋂ ν < μ, segVal ω₁ (segDeriv ω₁ (veblenPhi (veblenSeq η ν))) := by
  intro μ _ hμ z hz; simp only [Set.mem_iInter]; intro ν hνμ
  have hν1_le : ν + 1 ≤ μ := add_one_le_of_lt hνμ
  have hz_ν1 : z ∈ segVal ω₁ (veblenPhi (veblenSeq η (ν + 1))) := by
    rcases hν1_le.eq_or_lt with rfl | hlt
    · exact hz
    · exact (veblenPhi_arrow_of_lt hη_lim hη_le hlt hμ).subset
        (veblenSeq_strictMono hη_lim hη_le hlt hμ) hz
  rw [← veblenPhi_add_one (veblenSeq η ν)]
  have hle_succ : veblenSeq η ν + 1 ≤ veblenSeq η (ν + 1) :=
    add_one_le_of_lt (veblenSeq_strictMono hη_lim hη_le (lt_add_one ν) (hν1_le.trans_lt hμ))
  rcases hle_succ.eq_or_lt with heq | hlt
  · rwa [heq]
  · exact (veblenPhi_arrow hη_lim hη_le (hνμ.trans hμ)).subset hlt hz_ν1

/-- Limit formula at `1` and `x + 1` for second-kind `veblenPhi η` (`main.tex:570` / §2 Thm 3). -/
lemma veblenPhi_secondKind_eq_iSup {η : Ordinal.{0}} (hη_lim : IsSuccLimit η)
    (hη_le : η ≤ ω₁ ^ ω₁) (hlen : veblenLen η < ω₁) :
    veblenPhi η 1 = ⨆ x : Set.Iio (veblenLen η), veblenPhi (veblenSeq η x.1) 1 ∧
      StrictMono (fun x : Set.Iio (veblenLen η) ↦ veblenPhi (veblenSeq η x.1) 1) ∧
      ∀ x, 1 ≤ x → x + 1 < ω₁ →
        veblenPhi η (x + 1) =
          ⨆ ν : Set.Iio (veblenLen η), veblenPhi (veblenSeq η ν.1) (veblenPhi η x + 1) ∧
        StrictMono (fun ν : Set.Iio (veblenLen η) ↦
          veblenPhi (veblenSeq η ν.1) (veblenPhi η x + 1)) := by
  have h3 := sec2_theorem3 zero_lt_one isRegular_aleph1
    (isSuccLimit_veblenLen hη_lim hη_le) hlen
    (isSuccLimit_veblenLen hη_lim hη_le) (fun _ _ h _ ↦ h) (fun _ h ↦ h)
    (isSuccLimit_veblenLen hη_lim hη_le).iSup_Iio
    (fun μ hμ ↦ veblenPhi_normal ((veblenSeq_lt hη_lim hη_le hμ).le.trans
      (hη_le.trans le_self_add)))
    (fun μ hμ z hz ↦ veblenPhi_isSuccLimit ((veblenSeq_lt hη_lim hη_le hμ).le.trans
      (hη_le.trans le_self_add)) hz)
    (veblenPhi_secondKind_hcond hη_lim hη_le)
  rw [veblenPhi_secondKind hη_lim hη_le hlen]
  exact ⟨h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩

/-- Limit formula at `1` for second-kind `veblenPhi η` (`main.tex:570` / §2 Theorem 3). -/
lemma veblenPhi_secondKind_one_eq_iSup {η : Ordinal.{0}} (hη_lim : IsSuccLimit η)
    (hη_le : η ≤ ω₁ ^ ω₁) (hlen : veblenLen η < ω₁) :
    veblenPhi η 1 = ⨆ x : Set.Iio (veblenLen η), veblenPhi (veblenSeq η x.1) 1 ∧
      StrictMono (fun x : Set.Iio (veblenLen η) ↦ veblenPhi (veblenSeq η x.1) 1) :=
  ⟨(veblenPhi_secondKind_eq_iSup hη_lim hη_le hlen).1,
    (veblenPhi_secondKind_eq_iSup hη_lim hη_le hlen).2.1⟩

/-- Repair of §3.2 (`main.tex:570`): for second-kind `η ≤ ω₁ ^ ω₁`,
`veblenLen η ≤ veblenPhi η 1`. -/
theorem veblen_tau_le_phi_one {η : Ordinal.{0}} (hη_lim : IsSuccLimit η)
    (hη_le : η ≤ ω₁ ^ ω₁) (hlen : veblenLen η < ω₁) :
    veblenLen η ≤ veblenPhi η 1 := by
  obtain ⟨hsup, hsm⟩ := veblenPhi_secondKind_one_eq_iSup hη_lim hη_le hlen
  exact (sec1_limit_length_bounds (isSuccLimit_veblenLen hη_lim hη_le)
    (f := fun x ↦ veblenPhi (veblenSeq η x) 1)
    (fun a b hab hb ↦ hsm (show (⟨a, hab.trans hb⟩ : Set.Iio (veblenLen η)) < ⟨b, hb⟩ from hab))
    hsup).2

/-- Counterexample to §3.2 (`main.tex:570`): `veblenLen ω = ω < veblenPhi ω 1`, refuting
`veblenPhi η 1 ≤ veblenLen η` for second-kind `η`. -/
theorem erratum_sec3_phi_le_tau :
    IsSuccLimit (ω : Ordinal.{0}) ∧ (ω : Ordinal.{0}) ≤ ω₁ ^ ω₁ ∧
      veblenLen ω < ω₁ ∧ veblenLen ω < veblenPhi ω 1 := by
  have hω_le : (ω : Ordinal.{0}) ≤ ω₁ ^ ω₁ :=
    omega_lt_omega1.le.trans (left_lt_opow one_lt_omega1 one_lt_omega1).le
  have hlen : veblenLen ω = ω := veblenLen_le_omega1_eq omega_lt_omega1.le
  have hlen_lt : veblenLen ω < ω₁ := by rw [hlen]; exact omega_lt_omega1
  refine ⟨isSuccLimit_omega0, hω_le, hlen_lt, ?_⟩
  have h1_lt : (ω : Ordinal.{0}) < veblenPhi 1 1 := by
    have h2 : (veblenPhi 0)^[2] 1 = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) := by
      simp [Function.iterate_succ_apply']
    have hseg := (sec2_theorem2 zero_lt_one isRegular_aleph1
      (veblenPhi_normal bot_le) (fun z hz ↦ veblenPhi_isSuccLimit bot_le hz)).1
    have hphi1 : veblenPhi 1 1 = segDeriv ω₁ (veblenPhi 0) 1 := by
      have h := congrFun (veblenPhi_add_one 0) 1; rwa [zero_add] at h
    exact (left_lt_opow one_lt_omega0 one_lt_omega0).trans_le
      (h2 ▸ hphi1 ▸ hseg ▸ Ordinal.le_iSup (fun n : ℕ ↦ (veblenPhi 0)^[n] 1) 2)
  have hsup := (veblenPhi_secondKind_one_eq_iSup isSuccLimit_omega0 hω_le hlen_lt).1
  have h0_lt : (0 : Ordinal.{0}) < veblenLen ω := by rw [hlen]; exact omega0_pos
  have hseq0 : veblenSeq ω 0 = 1 := by simp [veblenSeq_le_omega1_eq omega_lt_omega1.le]
  calc veblenLen ω = ω := hlen
    _ < veblenPhi 1 1 := h1_lt
    _ = veblenPhi (veblenSeq ω 0) 1 := by rw [hseq0]
    _ ≤ veblenPhi ω 1 := by
      rw [hsup]
      exact Ordinal.le_iSup (fun x : Set.Iio (veblenLen ω) ↦ veblenPhi (veblenSeq ω x.1) 1)
        ⟨0, h0_lt⟩

/-- Every value set `segVal ω₁ (veblenPhi η)` (`η ≤ ω₁ ^ ω₁ + 1`) is a subset of
`segVal ω₁ (veblenPhi 0)`. -/
lemma veblenPhi_segVal_subset_zero :
    ∀ η : Ordinal.{0}, η ≤ ω₁ ^ ω₁ + 1 → segVal ω₁ (veblenPhi η) ⊆ segVal ω₁ (veblenPhi 0) := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη_le z hz
    rcases zero_or_succ_or_isSuccLimit η with rfl | ⟨η', rfl⟩ | hη_lim
    · exact hz
    · rw [succ_eq_add_one] at hη_le hz; rw [veblenPhi_add_one] at hz
      have hη'_le : η' ≤ ω₁ ^ ω₁ + 1 := (le_self_add : η' ≤ η' + 1).trans hη_le
      exact ih η' (lt_succ η') hη'_le (segVal_segDeriv_subset_omega1 (veblenPhi_normal hη'_le) hz)
    · have hη_pow : η ≤ ω₁ ^ ω₁ := lt_add_one_iff.1 ((lt_of_le_of_ne hη_le fun h ↦
        not_isSuccLimit_succ (ω₁ ^ ω₁) (succ_eq_add_one (ω₁ ^ ω₁) ▸ h ▸ hη_lim)))
      rcases (veblenLen_le_omega1 hη_lim hη_pow).lt_or_eq with hlen | hlen
      · have hval := segVal_veblenPhi_secondKind_of_ih hη_lim hη_pow hlen
          fun μ hμ ↦ veblenPhi_normal ((veblenSeq_lt hη_lim hη_pow hμ).le.trans hη_le)
        rw [hval] at hz
        have h0_lt : veblenSeq η 0 < η := veblenSeq_lt hη_lim hη_pow (veblenLen_pos hη_lim hη_pow)
        exact ih (veblenSeq η 0) h0_lt (h0_lt.le.trans hη_le)
          (Set.mem_iInter.1 hz ⟨0, veblenLen_pos hη_lim hη_pow⟩)
      · obtain ⟨x, _, hxω, rfl⟩ := mem_segVal_iff.1 hz
        rw [veblenPhi_thirdKind hη_lim hη_pow hlen hxω]
        have hx_lt : veblenSeq η x < η := veblenSeq_lt hη_lim hη_pow (hlen ▸ hxω)
        exact ih (veblenSeq η x) hx_lt (hx_lt.le.trans hη_le) ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩

private lemma veblen_opow_omega1_len : veblenLen ((ω₁ : Ordinal.{0}) ^ ω₁) = ω₁ :=
  (veblen_of_opow_gamma (left_lt_opow one_lt_omega1 one_lt_omega1) isSuccLimit_omega1).1

private lemma veblen_opow_omega1_seq (a : Ordinal.{0}) :
    veblenSeq ((ω₁ : Ordinal.{0}) ^ ω₁) a = ω₁ ^ (1 + a) :=
  (veblen_of_opow_gamma (left_lt_opow one_lt_omega1 one_lt_omega1) isSuccLimit_omega1).2 a

private lemma veblenPhi_opow_lt_of_lt {x η : Ordinal.{0}} (hx1 : 1 ≤ x) (hxω : x < ω₁)
    (hlo : ω₁ ^ x < η) (hhi : η < ω₁ ^ ω₁) :
    x ≤ veblenPhi (ω₁ ^ x) 1 ∧ veblenPhi (ω₁ ^ x) 1 < veblenPhi η 1 := by
  have hlen_pow := veblen_opow_omega1_len
  have hseq_pow := veblen_opow_omega1_seq
  have hex_a : ∃ a < ω₁, 1 + a = x := by
    rcases lt_or_ge x ω with hxω0 | hωx
    · obtain ⟨n, rfl⟩ := lt_omega0.1 hxω0
      have hn : 1 ≤ n := by simpa using hx1
      refine ⟨((n - 1 : ℕ) : Ordinal.{0}), (natCast_lt_omega0 _).trans omega_lt_omega1, ?_⟩
      norm_cast; omega
    · exact ⟨x, hxω, add_of_omega0_le one_lt_omega0 hωx⟩
  obtain ⟨a, haω, ha_eq⟩ := hex_a
  have hx_le : x ≤ veblenPhi (ω₁ ^ x) 1 := by
    rcases lt_or_ge x ω with hxω0 | hωx
    · have hηx_le : (ω₁ : Ordinal.{0}) ^ x ≤ ω₁ ^ ω₁ + 1 := hlo.le.trans (hhi.le.trans le_self_add)
      have h01 : (ω : Ordinal.{0}) ≤ veblenPhi (ω₁ ^ x) 1 := by
        simpa using (veblenPhi_normal bot_le).le_of_segVal_subset (veblenPhi_normal hηx_le)
          (veblenPhi_segVal_subset_zero ((ω₁ : Ordinal.{0}) ^ x) hηx_le) le_rfl one_lt_omega1
      exact hxω0.le.trans h01
    · have hthird := veblenPhi_thirdKind isSuccLimit_omega1_opow_omega1 le_rfl hlen_pow hxω
      rw [hseq_pow, add_of_omega0_le one_lt_omega0 hωx] at hthird
      exact hthird ▸ (veblenPhi_normal le_self_add).le_apply hx1 hxω
  refine ⟨hx_le, ?_⟩
  have hη_mem : veblenPhi η 1 ∈ segVal ω₁ (veblenPhi (ω₁ ^ x + 1)) := by
    have hmem : veblenPhi η 1 ∈ segVal ω₁ (veblenPhi η) := ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩
    have hsub := veblenPhi_arrow_above isSuccLimit_omega1_opow_omega1 le_rfl
      (lt_of_lt_of_eq haω hlen_pow.symm) (by rwa [hseq_pow, ha_eq]) hhi hmem
    rwa [hseq_pow, ha_eq] at hsub
  rw [veblenPhi_add_one] at hη_mem
  have hnormx := veblenPhi_normal (hlo.le.trans (hhi.le.trans le_self_add))
  have hfp := ((mem_segVal_segDeriv_omega1_iff hnormx).1 hη_mem).2.2
  have h1_lt : 1 < veblenPhi (ω₁ ^ x) 1 :=
    one_lt_omega0.trans_le (omega0_le_of_isSuccLimit (veblenPhi_isSuccLimit
      (hlo.le.trans (hhi.le.trans le_self_add)) ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩))
  have hη1_ico := (veblenPhi_normal (hhi.le.trans le_self_add)).mapsTo le_rfl one_lt_omega1
  exact hnormx.one_apply_lt_of_fp h1_lt hη1_ico.1 hη1_ico.2 hfp

private lemma omega1_opow_mul_add_le {e q x : Ordinal.{0}} (hqω : q < ω₁) (hx : x ≤ ω₁ ^ e) :
    ω₁ ^ e * q + x ≤ ω₁ ^ (e + 1) :=
  calc ω₁ ^ e * q + x ≤ ω₁ ^ e * q + ω₁ ^ e := (add_le_add_iff_left _).2 hx
    _ = ω₁ ^ e * (q + 1) := (mul_add_one _ _).symm
    _ ≤ ω₁ ^ e * ω₁ := (isNormal_mul_right (opow_pos e omega1_pos)).monotone
      (isSuccLimit_omega1.add_one_lt hqω).le
    _ = ω₁ ^ (e + 1) := (opow_add_one _ _).symm

private lemma veblen_prop_tilde_aux :
    ∀ η : Ordinal.{0}, η < ω₁ ^ ω₁ → IsSuccLimit η → veblenLen η < ω₁ →
      (ω₁ : Ordinal.{0}) ^ veblenLen η < η ∨
        ∃ ηt : Ordinal.{0}, IsSuccLimit ηt ∧ veblenLen ηt = ω₁ ∧ η < ηt ∧
          (ηt ≤ ω₁ ^ (log ω₁ η + 1) ∨ (η = ω₁ ^ log ω₁ η ∧ ηt = ω₁ ^ ω₁)) ∧
          (∀ x < veblenLen η, veblenSeq ηt x = veblenSeq η x) ∧
          veblenSeq ηt (veblenLen η) = η := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη_lt hη_lim hlen
    rcases lt_or_ge η ω₁ with hηω | hωη
    · exact Or.inr ⟨ω₁, isSuccLimit_omega1, veblenLen_le_omega1_eq le_rfl, hηω,
        Or.inl (by simp [log_eq_zero hηω]),
        fun x _ ↦ by rw [veblenSeq_le_omega1_eq le_rfl, veblenSeq_le_omega1_eq hηω.le],
        by rw [veblenSeq_le_omega1_eq le_rfl, veblenLen_le_omega1_eq hηω.le,
          add_of_omega0_le one_lt_omega0 (omega0_le_of_isSuccLimit hη_lim)]⟩
    · have hω : ω₁ < η := hωη.lt_of_ne fun h ↦ by
        rw [← h, veblenLen_le_omega1_eq le_rfl] at hlen; exact hlen.false
      obtain ⟨he1, _, hq1, hqω, hrlt, hsum⟩ := base_omega1_decomp hω hη_lt.le
      set e := log ω₁ η; set q := η / ω₁ ^ e; set r := η % ω₁ ^ e
      have he_lt : e < ω₁ := (lt_opow_iff_log_lt one_lt_omega1 hη_lim.ne_zero).1 hη_lt
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
      by_cases hr0 : r = 0
      · have hη_eq : η = ω₁ ^ e * q := by simpa [hr0] using hsum.symm
        by_cases hqlim : IsSuccLimit q
        · obtain ⟨hlen_η, hseq_η⟩ := veblen_of_beta hω hqω hη_eq hqlim
          have hηt_gt : ω₁ < (ω₁ : Ordinal.{0}) ^ (e + 1) := by
            simpa using (opow_lt_opow_iff_right one_lt_omega1).2
              (lt_add_of_le_of_pos he1 zero_lt_one)
          obtain ⟨hlen_t, hseq_t⟩ := veblen_of_opow_delta hηt_gt
          exact Or.inr ⟨ω₁ ^ (e + 1), isSuccLimit_opow_left isSuccLimit_omega1
            (add_pos_of_right zero_lt_one e).ne', hlen_t,
            hη_eq ▸ (opow_add_one ω₁ e ▸
              (isNormal_mul_right (opow_pos e omega1_pos)).strictMono hqω),
            Or.inl le_rfl, fun x _ ↦ by rw [hseq_t, hseq_η],
            by rw [hlen_η, hseq_t, add_of_omega0_le one_lt_omega0 (omega0_le_of_isSuccLimit hqlim),
              ← hη_eq]⟩
        · obtain ⟨q', hq'⟩ := exists_add_one_of_not_isSuccLimit hq1 hqlim
          by_cases helim : IsSuccLimit e
          · have hη_eq' : η = ω₁ ^ e * (q' + 1) := hq' ▸ hη_eq
            obtain ⟨hlen_η, hseq_η⟩ := veblen_of_gamma hω (hq' ▸ hqω) hη_eq' helim
            rcases eq_or_ne q' 0 with rfl | hq'0
            · exact Or.inr ⟨ω₁ ^ ω₁, isSuccLimit_omega1_opow_omega1, veblen_opow_omega1_len,
                hη_lt, Or.inr ⟨by simpa using hη_eq', rfl⟩,
                fun x _ ↦ by rw [veblen_opow_omega1_seq, hseq_η, mul_zero, zero_add],
                by rw [hlen_η, veblen_opow_omega1_seq, add_of_omega0_le one_lt_omega0
                  (omega0_le_of_isSuccLimit helim), hη_eq', zero_add, mul_one]⟩
            · refine Or.inl ?_; rw [hlen_η, hη_eq']
              have h1q : 1 < q' + 1 := (one_le_iff_ne_zero.2 hq'0).trans_lt (lt_add_one q')
              simpa using (isNormal_mul_right (opow_pos e omega1_pos)).strictMono h1q
          · obtain ⟨e', he'⟩ := exists_add_one_of_not_isSuccLimit he1 helim
            exact absurd ((veblen_of_delta hω (hq' ▸ hqω) (he' ▸ hq' ▸ hη_eq)).1 ▸ hlen)
              (lt_irrefl _)
      · have hr_lim : IsSuccLimit r := isSuccLimit_of_add_eq hr0 (hsum ▸ hη_lim)
        rcases lt_or_ge r ω₁ with hrω | hrω
        · obtain ⟨hlen_η, hseq_η⟩ := veblen_of_alpha hω hq0 hqω hrlt hsum.symm hr0 hrω
          set ηt := ω₁ ^ e * q + ω₁
          have hηt_gt_η : η < ηt := by
            dsimp only [ηt]; rw [← hsum]; exact (add_lt_add_iff_left _).2 hrω
          have hηt_gt : ω₁ < ηt := hω.trans hηt_gt_η
          have hηt_le : ηt ≤ ω₁ ^ (e + 1) := omega1_opow_mul_add_le hqω
            (by simpa using opow_le_opow_right omega1_pos he1)
          have hlen_seq : veblenLen ηt = ω₁ ∧ ∀ x, veblenSeq ηt x = ω₁ ^ e * q + (1 + x) := by
            rcases eq_or_ne e 1 with he1_eq | he1'
            · have heq : ηt = ω₁ ^ ((0 : Ordinal.{0}) + 1) * (q + 1) := by
                simp only [ηt, he1_eq, zero_add, opow_one, mul_add_one]
              simpa [he1_eq] using veblen_of_delta hηt_gt (isSuccLimit_omega1.add_one_lt hqω) heq
            · have hω1_lt_e : (ω₁ : Ordinal.{0}) < ω₁ ^ e := by
                simpa using (opow_lt_opow_iff_right one_lt_omega1).2 (he1.lt_of_ne (Ne.symm he1'))
              obtain ⟨hl, hs⟩ := veblen_of_rec hηt_gt hq0 hqω hω1_lt_e rfl le_rfl
              exact ⟨hl.trans (veblenLen_le_omega1_eq le_rfl), fun x ↦ by
                rw [hs, veblenSeq_le_omega1_eq le_rfl]⟩
          exact Or.inr ⟨ηt, isSuccLimit_add _ isSuccLimit_omega1, hlen_seq.1, hηt_gt_η,
            Or.inl hηt_le, fun x _ ↦ by rw [hlen_seq.2, hseq_η], by
              rw [hlen_η, hlen_seq.2, add_of_omega0_le one_lt_omega0
                (omega0_le_of_isSuccLimit hr_lim), hsum]⟩
        · have hr_lt_η : r < η := mod_opow_log_lt_self ω₁ (omega1_pos.trans hω).ne'
          obtain ⟨hlen_η, hseq_η⟩ := veblen_of_rec hω hq0 hqω hrlt hsum.symm hrω
          rcases ih r hr_lt_η (hr_lt_η.trans hη_lt) hr_lim (hlen_η ▸ hlen) with hpow |
            ⟨rt, hrt_lim, hrt_len, hrt_gt, hrt_bd, hrt_seq, hrt_eq⟩
          · rw [hlen_η]; exact Or.inl (hpow.trans hr_lt_η)
          · rcases hrt_bd with hrt_log | ⟨hr_pow, rfl⟩
            · have hlog_r_lt : log ω₁ r < e :=
                (lt_opow_iff_log_lt one_lt_omega1 hr_lim.ne_zero).1 hrlt
              have hrt_le_e : rt ≤ ω₁ ^ e := hrt_log.trans ((opow_le_opow_iff_right
                one_lt_omega1).2 (add_one_le_of_lt hlog_r_lt))
              rcases hrt_le_e.lt_or_eq with hrt_lt_e | hrt_eq_e
              · set ηt := ω₁ ^ e * q + rt
                have hηt_gt_η : η < ηt := by
                  dsimp only [ηt]; rw [← hsum]; exact (add_lt_add_iff_left _).2 hrt_gt
                have hηt_le : ηt ≤ ω₁ ^ (e + 1) := omega1_opow_mul_add_le hqω hrt_lt_e.le
                obtain ⟨hl, hs⟩ := veblen_of_rec (hω.trans hηt_gt_η) hq0 hqω hrt_lt_e rfl
                  (hrω.trans hrt_gt.le)
                exact Or.inr ⟨ηt, isSuccLimit_add _ hrt_lim, hl.trans hrt_len, hηt_gt_η,
                  Or.inl hηt_le, fun x hx ↦ by rw [hs, hseq_η, hrt_seq x (hlen_η ▸ hx)],
                  by rw [hs, hlen_η, hrt_eq, hsum]⟩
              · have hnot_lim_e : ¬ IsSuccLimit e := by
                  intro helim
                  have hωe_gt : ω₁ < (ω₁ : Ordinal.{0}) ^ e :=
                    hrω.trans_lt (hrt_gt.trans_eq hrt_eq_e)
                  have hlen_e := (veblen_of_opow_gamma hωe_gt helim).1
                  rw [← hrt_eq_e, hrt_len] at hlen_e; exact he_lt.ne hlen_e.symm
                obtain ⟨e', he'⟩ := exists_add_one_of_not_isSuccLimit he1 hnot_lim_e
                set ηt := ω₁ ^ e * (q + 1)
                have hηt_gt_η : η < ηt := by
                  dsimp only [ηt]; rw [← hsum, mul_add_one]; exact (add_lt_add_iff_left _).2 hrlt
                have hηt_le : ηt ≤ ω₁ ^ (e + 1) := by
                  rw [opow_add_one]; exact (isNormal_mul_right (opow_pos e omega1_pos)).monotone
                    (isSuccLimit_omega1.add_one_lt hqω).le
                obtain ⟨hl, hs⟩ := veblen_of_delta (hω.trans hηt_gt_η)
                  (isSuccLimit_omega1.add_one_lt hqω)
                  (show ηt = ω₁ ^ (e' + 1) * (q + 1) by dsimp only [ηt]; rw [he'])
                have hrt_seq_eq' : ∀ x, veblenSeq rt x = ω₁ ^ e' * (1 + x) := fun x ↦ by
                  have hrt_eq' : rt = ω₁ ^ (e' + 1) := hrt_eq_e.trans (congrArg _ he')
                  rw [hrt_eq']; exact (veblen_of_opow_delta (hrt_eq' ▸ hrω.trans_lt hrt_gt)).2 x
                refine Or.inr ⟨ηt, ?_, hl, hηt_gt_η, Or.inl hηt_le, fun x hx ↦ ?_, ?_⟩
                · rw [show ηt = ω₁ ^ e * q + ω₁ ^ e from mul_add_one _ _]
                  exact isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega1
                    (one_le_iff_pos.1 he1).ne')
                · rw [hs, ← he', hseq_η, ← hrt_seq_eq' x, hrt_seq x (hlen_η ▸ hx)]
                · rw [hs, ← he', hlen_η, ← hrt_seq_eq' _, hrt_eq, hsum]
            · have hω_lt_r : ω₁ < r := hrω.lt_of_ne fun h ↦ by
                rw [← h, veblenLen_le_omega1_eq le_rfl] at hlen_η; exact (hlen_η ▸ hlen).false
              set c := log ω₁ r; have hr_pow' : r = ω₁ ^ c := hr_pow
              have hc_gt : 1 < c :=
                (one_le_iff_pos.2 (log_pos one_lt_omega1 hr_lim.ne_zero hrω)).lt_of_ne fun heq ↦
                  hω_lt_r.ne (by
                    change 1 = c at heq; rw [← heq, opow_one] at hr_pow'; exact hr_pow'.symm)
              have hclim : IsSuccLimit c := by
                by_contra hc_not
                obtain ⟨c', hc'⟩ := exists_add_one_of_not_isSuccLimit hc_gt.le hc_not
                have hlen_r := (veblen_of_opow_delta (hc' ▸ hr_pow' ▸ hω_lt_r)).1
                rw [← hc', ← hr_pow'] at hlen_r; exact (hlen_η ▸ hlen_r ▸ hlen).false
              have hlen_r := (veblen_of_opow_gamma (hr_pow' ▸ hω_lt_r) hclim).1
              rw [← hr_pow'] at hlen_r
              refine Or.inl ?_; rw [hlen_η, hlen_r, ← hr_pow']; exact hr_lt_η

/-- §3.2 Proposition (`main.tex:577`): if `η < ω₁ ^ ω₁` is of the second kind and
`veblenPhi η 1 = veblenLen η`, then there exists third-kind `η̃` (`η < η̃ ≤ ω₁ ^ ω₁`) extending the
sequence of `η` at `veblenLen η` so that `veblenLen η ∈ segVal ω₁ (veblenPhi (η̃ + 1))`. -/
theorem veblen_prop_tilde {η : Ordinal.{0}} (hη_lt : η < ω₁ ^ ω₁) (hη_lim : IsSuccLimit η)
    (hlen : veblenLen η < ω₁) (hphi : veblenPhi η 1 = veblenLen η) :
    ∃ ηt : Ordinal.{0}, IsSuccLimit ηt ∧ veblenLen ηt = ω₁ ∧ η < ηt ∧ ηt ≤ ω₁ ^ ω₁ ∧
      (∀ x < veblenLen η, veblenSeq ηt x = veblenSeq η x) ∧
      veblenSeq ηt (veblenLen η) = η ∧ veblenLen η ∈ segVal ω₁ (veblenPhi (ηt + 1)) := by
  have h1_le : 1 ≤ veblenLen η := one_le_iff_pos.2 (veblenLen_pos hη_lim hη_lt.le)
  rcases veblen_prop_tilde_aux η hη_lt hη_lim hlen with hpow |
    ⟨ηt, hηt_lim, hηt_len, hηt_gt, hηt_bd, hseq_eq, hseq_end⟩
  · obtain ⟨hle, hlt⟩ := veblenPhi_opow_lt_of_lt h1_le hlen hpow hη_lt
    exact absurd (hphi ▸ hle.trans_lt hlt) (lt_irrefl _)
  · have hηt_le : ηt ≤ ω₁ ^ ω₁ := by
      rcases hηt_bd with hbd | ⟨_, rfl⟩
      · have hlog_lt := (lt_opow_iff_log_lt one_lt_omega1 hη_lim.ne_zero).1 hη_lt
        exact hbd.trans ((opow_le_opow_iff_right one_lt_omega1).2
          (isSuccLimit_omega1.add_one_lt hlog_lt).le)
      · exact le_rfl
    refine ⟨ηt, hηt_lim, hηt_len, hηt_gt, hηt_le, hseq_eq, hseq_end, ?_⟩
    rw [veblenPhi_add_one]
    have hfp : veblenPhi ηt (veblenLen η) = veblenLen η := by
      rw [veblenPhi_thirdKind hηt_lim hηt_le hηt_len hlen, hseq_end, hphi]
    exact (mem_segVal_segDeriv_omega1_iff (veblenPhi_normal (hηt_le.trans le_self_add))).2
      ⟨h1_le, hlen, hfp⟩

end Papers.arxiv_1903_04609
