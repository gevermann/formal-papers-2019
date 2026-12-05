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

public import Papers.arxiv_1903_04609.BachmannClassTwo

/-!
# Distinguished Sequences in the Second Number Class (§4.2)

This module formalizes Bachmann's three-step assignment (`main.tex:833–971`) of distinguished
ascending sequences `sec4Seq η` of limit length `sec4Len η ≤ ω₁` to every limit ordinal
`η ≤ sec4F (ω_ 2 + 1) 1`, via the eight Cases A–G defining `(sec4Xi η, sec4Phi η)` and the
transfinite recursion defining `(sec4Len η, sec4Seq η)`.

## Main declarations

- `sec4Xi`, `sec4Phi`: Step-2 ordinal `ξ_η < η` and normal-segment map `Φ_η` on `[1, ξ_η]`.
- `sec4_cases_spec`: exhaustive Case A–G characterization for limit `ω₁ < η ≤ sec4F (ω_ 2 + 1) 1`.
- `sec4Xi_lt`, `isSuccLimit_sec4Xi`, `sec4Phi_apply_xi`, `sec4Phi_gt`, `sec4Phi_isNormal_seg`:
  monotonicity, continuity, and growth of `sec4Phi` on `[1, sec4Xi η]`.
- `sec4Len`, `sec4Seq`: Step-3 sequence length `τ_η ≤ ω₁` and ascending sequence `η_x`.
- `sec4Len_pos`, `sec4Len_le_omega1`, `isSuccLimit_sec4Len`, `sec4Len_le_self`, `sec4Seq_pos`,
  `sec4Seq_lt`, `sec4Seq_strictMono`, `sec4Seq_limit_eq`, `sec4Seq_iSup`, `sec4_seq_init_seg`:
  length bounds, limit convergence, and initial-segment coherence Property (2)(a).

## Source correspondence

Corresponds to `main.tex`, §4.2 (lines 833–971) and Case G at
`ζ = ω_ 2` (lines 1384–1388), plus Property (2)(a) in §4.3 (lines 993–995, 1030–1056).

## Formalization notes

- §4.2.2a (`main.tex:860`): `VF_ω` is repaired to `VF_0` (`segVal (ω_ 2) (sec4F 0)`).
- §4.2.2b (`main.tex:906`): Case F applies to any limit `ζ < ω_ 2`, not only `ω₁ ≤ ζ < ω_ 2`.
- §4.2.2b (`main.tex:926, 932`): Case E' takes `1 ≤ ξ < ω`, `Φ_η(ξ) = F_{ζ'}^ξ(1)`, `Φ_η(ω) = η`.
-/

public section

open Cardinal Order Ordinal Set
open scoped Ordinal

namespace Papers.arxiv_1903_04609

/-! ### Private ordinal predecessor, iteration, and normal-limit helpers -/

private lemma if_true' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := ite_eq_left_iff.2 fun h ↦ absurd hc h

private lemma if_false' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := ite_eq_right_iff.2 fun h ↦ absurd h hc

private noncomputable def ordPred (x : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : ∃ y, x = y + 1 then h.choose else 0

private lemma ordPred_add_one (y : Ordinal.{0}) : ordPred (y + 1) = y := by
  classical
  have hex : ∃ z, y + 1 = z + 1 := ⟨y, rfl⟩
  rw [ordPred, dite_eq_left hex]
  exact add_one_inj.1 hex.choose_spec.symm

private lemma add_one_ordPred_of_ne_zero {x : Ordinal.{0}} (hx0 : x ≠ 0)
    (hnot : ¬ IsSuccLimit x) : ordPred x + 1 = x := by
  rcases zero_or_succ_or_isSuccLimit x with rfl | ⟨y, rfl⟩ | hlim
  · exact absurd rfl hx0
  · rw [succ_eq_add_one, ordPred_add_one]
  · exact absurd hlim hnot

private noncomputable def iterPhi (f : Ordinal.{0} → Ordinal.{0})
    (d η ξ : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : ξ < ω then f^[(lt_omega0.1 h).choose] d else η

private lemma iterPhi_nat (f : Ordinal.{0} → Ordinal.{0}) (d η : Ordinal.{0}) (n : ℕ) :
    iterPhi f d η (n : Ordinal.{0}) = f^[n] d := by
  classical
  have hn : (n : Ordinal.{0}) < ω := natCast_lt_omega0 n
  rw [iterPhi, dite_eq_left hn]
  have hch : (lt_omega0.1 hn).choose = n :=
    Nat.cast_inj.1 (lt_omega0.1 hn).choose_spec.symm
  rw [hch]

private lemma iterPhi_omega (f : Ordinal.{0} → Ordinal.{0}) (d η : Ordinal.{0}) :
    iterPhi f d η ω = η := by
  classical
  rw [iterPhi, dite_eq_right (lt_irrefl (ω : Ordinal.{0}))]

private lemma iterPhi_props {f : Ordinal.{0} → Ordinal.{0}} {d η : Ordinal.{0}}
    (hsm : StrictMono (fun n : ℕ ↦ f^[n] d)) (hsup : ⨆ n : ℕ, f^[n] d = η)
    (hω : ω ≤ f^[1] d) (hη : ω < η) :
    (∀ ξ, 1 ≤ ξ → ξ ≤ ω → ξ < iterPhi f d η ξ) ∧
    (∀ ⦃a b⦄, 1 ≤ a → a < b → b ≤ ω → iterPhi f d η a < iterPhi f d η b) ∧
    (∀ ⦃x⦄, 1 ≤ x → x ≤ ω → IsSuccLimit x →
      iterPhi f d η x = ⨆ y : Set.Ico 1 x, iterPhi f d η y.1) := by
  refine ⟨fun ξ h1 hω' ↦ ?_, fun a b ha hab hb ↦ ?_, fun x hx1 hxω hxlim ↦ ?_⟩
  · rcases hω'.eq_or_lt with rfl | hlt
    · simpa [iterPhi_omega] using hη
    · obtain ⟨n, rfl⟩ := lt_omega0.1 hlt
      have hn1 : 1 ≤ n := by exact_mod_cast h1
      rw [iterPhi_nat]
      exact (natCast_lt_omega0 n).trans_le (hω.trans (hsm.monotone hn1))
  · rcases hb.eq_or_lt with rfl | hltb
    · obtain ⟨m, rfl⟩ := lt_omega0.1 hab
      rw [iterPhi_nat, iterPhi_omega, ← hsup]
      exact (hsm (Nat.lt_succ_self m)).trans_le (Ordinal.le_iSup (fun n : ℕ ↦ f^[n] d) (m + 1))
    · obtain ⟨m, rfl⟩ := lt_omega0.1 (hab.trans hltb)
      obtain ⟨n, rfl⟩ := lt_omega0.1 hltb
      rw [iterPhi_nat, iterPhi_nat]
      exact hsm (Nat.cast_lt.1 hab)
  · have hxeq : x = ω := le_antisymm hxω (omega0_le_of_isSuccLimit hxlim)
    subst hxeq
    rw [iterPhi_omega]
    conv_lhs => rw [← hsup]
    refine le_antisymm (Ordinal.iSup_le fun n ↦ ?_) (Ordinal.iSup_le fun y ↦ ?_)
    · rcases eq_or_ne n 0 with rfl | hn0
      · have h1 : (1 : Ordinal.{0}) ∈ Set.Ico (1 : Ordinal.{0}) ω := ⟨le_rfl, one_lt_omega0⟩
        have hle : f^[0] d ≤ f^[1] d := (hsm zero_lt_one).le
        rw [← iterPhi_nat f d η 1, Nat.cast_one] at hle
        exact hle.trans (Ordinal.le_iSup (fun z : Set.Ico 1 ω ↦ iterPhi f d η z.1) ⟨1, h1⟩)
      · have hn : (n : Ordinal.{0}) ∈ Set.Ico (1 : Ordinal.{0}) ω :=
          ⟨by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0, natCast_lt_omega0 n⟩
        rw [← iterPhi_nat f d η n]
        exact Ordinal.le_iSup (fun z : Set.Ico 1 ω ↦ iterPhi f d η z.1) ⟨n, hn⟩
    · obtain ⟨n, hn⟩ := lt_omega0.1 y.2.2
      rw [hn, iterPhi_nat]
      exact Ordinal.le_iSup (fun m : ℕ ↦ f^[m] d) n

private lemma isNormal_limit_Ico {f : Ordinal.{0} → Ordinal.{0}} (hf : Order.IsNormal f)
    {x : Ordinal.{0}} (hxlim : IsSuccLimit x) :
    f x = ⨆ y : Set.Ico 1 x, f y.1 := by
  have h1x : 1 < x := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hxlim)
  rw [hf.apply_of_isSuccLimit hxlim]
  refine le_antisymm (Ordinal.iSup_le fun y ↦ ?_)
    (Ordinal.iSup_le fun y ↦ Ordinal.le_iSup (fun z : Set.Iio x ↦ f z.1) ⟨y.1, y.2.2⟩)
  rcases lt_or_ge y.1 1 with hy1 | hy1
  · exact (hf.monotone hy1.le).trans (Ordinal.le_iSup (fun z : Set.Ico 1 x ↦ f z.1)
      ⟨1, le_rfl, h1x⟩)
  · exact Ordinal.le_iSup (fun z : Set.Ico 1 x ↦ f z.1) ⟨y.1, hy1, y.2⟩

private lemma one_add_of_omega0_le {x : Ordinal.{0}} (hx : ω ≤ x) : 1 + x = x := by
  have h1w : (1 : Ordinal.{0}) + ω = ω := by
    refine le_antisymm ?_ le_add_self
    rw [(isNormal_add_right 1).apply_of_isSuccLimit isSuccLimit_omega0]
    refine Ordinal.iSup_le fun n ↦ ?_
    obtain ⟨m, hm⟩ := lt_omega0.1 n.2
    rw [hm, show (1 : Ordinal.{0}) = ((1 : ℕ) : Ordinal.{0}) from Nat.cast_one.symm,
      ← Nat.cast_add]
    exact (natCast_lt_omega0 (1 + m)).le
  rw [← Ordinal.add_sub_cancel_of_le hx, ← add_assoc, h1w]

private lemma one_add_lt_of_isSuccLimit {x η : Ordinal.{0}} (hη : IsSuccLimit η)
    (hx : x < η) : 1 + x < η := by
  rcases lt_or_ge x ω with hxω | hxω
  · obtain ⟨m, rfl⟩ := lt_omega0.1 hxω
    rw [show (1 : Ordinal.{0}) = ((1 : ℕ) : Ordinal.{0}) from Nat.cast_one.symm, ← Nat.cast_add]
    exact (natCast_lt_omega0 (1 + m)).trans_le (omega0_le_of_isSuccLimit hη)
  · rwa [one_add_of_omega0_le hxω]

/-! ### §4.2 Step 2: `sec4Xi`, `sec4Phi`, Cases A–G, and segment-normality -/

/-- Step-2 limit ordinal `ξ_η < η` assigned to limit `η ∈ (ω₁, sec4F (ω_ 2 + 1) 1]` (§4.2.2). -/
noncomputable def sec4Xi (η : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if η ∈ segVal (ω_ 2) (sec4F 0) then
    let ζ := sec4LastIndex η
    let ξ' := sec4Arg η
    if IsSuccLimit ξ' then ξ' - sec4Rho η
    else if ζ = 0 then ω₁
    else if ζ = ω_ 2 ∨ ζ = ω_ 2 + 1 then ω
    else if ∃ ζ', ζ = ζ' + 1 then ω
    else ζ
  else
    let ξ₀ := Ordinal.log ω₁ η
    let ξ₁ := η / ω₁ ^ ξ₀
    let ξ₂ := η % ω₁ ^ ξ₀
    if IsSuccLimit ξ₂ then ξ₂
    else if IsSuccLimit ξ₁ then ξ₁
    else ω₁ ^ ξ₀

/-- Step-2 normal-segment map `Φ_η` on `[1, sec4Xi η]` for limit
`η ∈ (ω₁, sec4F (ω_ 2 + 1) 1]` (§4.2.2). -/
noncomputable def sec4Phi (η : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} := by
  classical
  exact if η ∈ segVal (ω_ 2) (sec4F 0) then
    let ζ := sec4LastIndex η
    let ξ' := sec4Arg η
    let ξ'' := ordPred ξ'
    if IsSuccLimit ξ' then fun ξ ↦ sec4F ζ (sec4Rho η + ξ)
    else if ζ = 0 then fun ξ ↦ ω₁ ^ ξ'' * ξ
    else if ζ = ω_ 2 then iterPhi (sec4F ξ'') 1 η
    else if ζ = ω_ 2 + 1 then iterPhi (sec4F (ω_ 2)) 1 η
    else if ∃ ζ', ζ = ζ' + 1 then iterPhi (sec4F (ordPred ζ)) (sec4F ζ ξ'' + 1) η
    else fun ξ ↦ if ξ < ζ then sec4F ξ (sec4F ζ ξ'' + 1) else η
  else
    let ξ₀ := Ordinal.log ω₁ η
    let ξ₁ := η / ω₁ ^ ξ₀
    let ξ₂ := η % ω₁ ^ ξ₀
    if IsSuccLimit ξ₂ then fun ξ ↦ ω₁ ^ ξ₀ * ξ₁ + ξ
    else if IsSuccLimit ξ₁ then fun ξ ↦ ω₁ ^ ξ₀ * ξ
    else fun ξ ↦ ω₁ ^ ξ₀ * ordPred ξ₁ + ξ

/-- Exhaustive Case A–G characterization for limit `η` with `ω₁ < η ≤ sec4F (ω_ 2 + 1) 1`
(§4.2.2a–b, repairing `VF_ω` to `VF_0`, generalizing Case F to any limit `ζ < ω_ 2`, and
fixing Case E' on `1 ≤ ξ < ω`). -/
theorem sec4_cases_spec {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) :
    (∃ ξ₀ ξ₁ ξ₂, 1 ≤ ξ₀ ∧ ξ₀ < ω_ 2 ∧ 1 ≤ ξ₁ ∧ ξ₁ < ω₁ ∧ IsSuccLimit ξ₂ ∧
      ξ₂ < ω₁ ^ ξ₀ ∧ η = ω₁ ^ ξ₀ * ξ₁ + ξ₂ ∧
      sec4Xi η = ξ₂ ∧ sec4Phi η = fun ξ ↦ ω₁ ^ ξ₀ * ξ₁ + ξ) ∨
    (∃ ξ₀ ξ₁', 1 ≤ ξ₀ ∧ ξ₀ < ω_ 2 ∧ 1 ≤ ξ₁' ∧ ξ₁' + 1 < ω₁ ∧
      η = ω₁ ^ ξ₀ * (ξ₁' + 1) ∧ sec4Xi η = ω₁ ^ ξ₀ ∧
      sec4Phi η = fun ξ ↦ ω₁ ^ ξ₀ * ξ₁' + ξ) ∨
    (∃ ξ₀ ξ₁, 1 ≤ ξ₀ ∧ ξ₀ < ω_ 2 ∧ IsSuccLimit ξ₁ ∧ ξ₁ < ω₁ ∧
      η = ω₁ ^ ξ₀ * ξ₁ ∧ sec4Xi η = ξ₁ ∧ sec4Phi η = fun ξ ↦ ω₁ ^ ξ₀ * ξ) ∨
    (∃ ξ'', 1 ≤ ξ'' ∧ ξ'' + 1 < ω_ 2 ∧ η = ω₁ ^ (ξ'' + 1) ∧
      sec4Xi η = ω₁ ∧ sec4Phi η = fun ξ ↦ ω₁ ^ ξ'' * ξ) ∨
    (∃ ζ' ξ'', ζ' < ω_ 2 ∧ 1 ≤ ξ'' ∧ ξ'' + 1 < ω_ 2 ∧
      η = sec4F (ζ' + 1) (ξ'' + 1) ∧ sec4Xi η = ω ∧
      (∀ n : ℕ, sec4Phi η (n : Ordinal.{0}) =
        (sec4F ζ')^[n] (sec4F (ζ' + 1) ξ'' + 1)) ∧
      sec4Phi η ω = η) ∨
    (∃ ζ', ζ' ≤ ω_ 2 ∧ η = sec4F (ζ' + 1) 1 ∧ sec4Xi η = ω ∧
      (∀ n : ℕ, sec4Phi η (n : Ordinal.{0}) = (sec4F ζ')^[n] 1) ∧ sec4Phi η ω = η) ∨
    (∃ ζ ξ'', IsSuccLimit ζ ∧ ζ < ω_ 2 ∧ 1 ≤ ξ'' ∧ ξ'' + 1 < ω_ 2 ∧
      η = sec4F ζ (ξ'' + 1) ∧ sec4Xi η = ζ ∧
      (∀ ξ < ζ, sec4Phi η ξ = sec4F ξ (sec4F ζ ξ'' + 1)) ∧ sec4Phi η ζ = η) ∨
    (∃ ζ ξ' ρ, ζ ≤ ω_ 2 ∧ IsSuccLimit ξ' ∧ ξ' < ω_ 2 ∧ ρ < ξ' ∧
      ((η < sec4F (ζ + 1) 1 ∧ ρ = 0) ∨
        ∃ μ, 1 ≤ μ ∧ μ < ω_ 2 ∧ ρ = sec4F (ζ + 1) μ ∧
          sec4F (ζ + 1) μ < η ∧ η < sec4F (ζ + 1) (μ + 1)) ∧
      η = sec4F ζ ξ' ∧ sec4Xi η = ξ' - ρ ∧
      sec4Phi η = fun ξ ↦ sec4F ζ (ρ + ξ)) := by
  classical
  have hη2 : η < ω_ 2 :=
    hle.trans_lt ((sec4F_isNormalClass le_rfl).lt le_rfl (one_lt_omega_of_ord 2))
  by_cases h0 : η ∈ segVal (ω_ 2) (sec4F 0)
  · set ζ := sec4LastIndex η
    set ξ' := sec4Arg η
    have hζ_le : ζ ≤ ω_ 2 + 1 := sec4LastIndex_le h0
    have hξ'1 : 1 ≤ ξ' := one_le_sec4Arg h0
    have hξ'2 : ξ' < ω_ 2 := sec4Arg_lt_omega2 h0
    have hfx : sec4F ζ ξ' = η := sec4F_lastIndex_sec4Arg h0
    by_cases hξ'lim : IsSuccLimit ξ'
    · have hζ2 : ζ ≤ ω_ 2 := by
        refine le_of_not_gt fun hgt ↦ ?_
        have heq2p1 : ζ = ω_ 2 + 1 := le_antisymm hζ_le (add_one_le_of_lt hgt)
        have hη_eq := (sec4LastIndex_eq_omega2_add_one_iff h0 hle).1 heq2p1
        have hξ'1_eq : ξ' = 1 := by
          simpa [ξ', hη_eq] using sec4LastIndex_eq_omega2_add_one.2
        have h1_succ : IsSuccLimit (1 : Ordinal.{0}) := hξ'1_eq ▸ hξ'lim
        exact not_isSuccLimit_succ (0 : Ordinal.{0}) (by simpa [succ_eq_add_one] using h1_succ)
      obtain ⟨_, hρ_lt, hρ_cases⟩ := sec4Rho_spec h0 hζ2
      have hξ_eq : sec4Xi η = ξ' - sec4Rho η := by
        rw [sec4Xi]; dsimp
        rw [if_true' h0, if_true' (hξ'lim : IsSuccLimit (sec4Arg η))]
      have hΦ_eq : sec4Phi η = fun ξ ↦ sec4F ζ (sec4Rho η + ξ) := by
        rw [sec4Phi]; dsimp
        rw [if_true' h0, if_true' (hξ'lim : IsSuccLimit (sec4Arg η))]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨ζ, ξ', sec4Rho η, hζ2, hξ'lim, hξ'2, hρ_lt (zero_lt_one.trans_le hξ'1),
          hρ_cases, hfx.symm, hξ_eq, hΦ_eq⟩))))))
    · have hξ'0 : ξ' ≠ 0 := (zero_lt_one.trans_le hξ'1).ne'
      set ξ'' := ordPred ξ'
      have hξ'_succ : ξ'' + 1 = ξ' := add_one_ordPred_of_ne_zero hξ'0 hξ'lim
      have hξ''2 : ξ'' + 1 < ω_ 2 := hξ'_succ.symm ▸ hξ'2
      by_cases hζ0 : ζ = 0
      · have h1ξ'' : 1 ≤ ξ'' := by
          have hlt1 : 1 < ξ' :=
            one_lt_sec4Arg_of_lt_omega2 h0 hω1 (by change ζ < ω_ 2; rw [hζ0]; exact omega_pos 2)
          refine one_le_iff_ne_zero.2 fun hz ↦ hlt1.ne ?_
          rw [← hξ'_succ, hz, zero_add]
        have hη_eq : η = ω₁ ^ (ξ'' + 1) := by
          rw [← hfx, hζ0, sec4F_zero, hξ'_succ]
        have hξ_eq : sec4Xi η = ω₁ := by
          rw [sec4Xi]; dsimp
          rw [if_true' h0, if_false' (hξ'lim : ¬ IsSuccLimit (sec4Arg η)),
            if_true' (hζ0 : sec4LastIndex η = 0)]
        have hΦ_eq : sec4Phi η = fun ξ ↦ ω₁ ^ ξ'' * ξ := by
          rw [sec4Phi]; dsimp
          rw [if_true' h0, if_false' (hξ'lim : ¬ IsSuccLimit (sec4Arg η)),
            if_true' (hζ0 : sec4LastIndex η = 0)]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ξ'', h1ξ'', hξ''2, hη_eq, hξ_eq, hΦ_eq⟩)))
      · by_cases hζ2 : ζ = ω_ 2
        · have hζ'_lt : ξ'' < ω_ 2 := (lt_add_one ξ'').trans hξ''2
          have hη_eq : η = sec4F (ξ'' + 1) 1 := by
            rw [← hfx, hζ2, sec4F_omega2 hξ'2, hξ'_succ]
          have hξ_eq : sec4Xi η = ω := by
            rw [sec4Xi]; dsimp
            rw [if_true' h0, if_false' (hξ'lim : ¬ IsSuccLimit (sec4Arg η)),
              if_false' (hζ0 : sec4LastIndex η ≠ 0),
              if_true' (Or.inl hζ2 : sec4LastIndex η = ω_ 2 ∨ sec4LastIndex η = ω_ 2 + 1)]
          have hΦ_eq : sec4Phi η = iterPhi (sec4F ξ'') 1 η := by
            rw [sec4Phi]; dsimp
            rw [if_true' h0, if_false' (hξ'lim : ¬ IsSuccLimit (sec4Arg η)),
              if_false' (hζ0 : sec4LastIndex η ≠ 0), if_true' (hζ2 : sec4LastIndex η = ω_ 2)]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨ξ'', hζ'_lt.le, hη_eq, hξ_eq,
              fun n ↦ by rw [hΦ_eq, iterPhi_nat],
              by rw [hΦ_eq, iterPhi_omega]⟩)))))
        · by_cases hζ2p1 : ζ = ω_ 2 + 1
          · have hη_eq : η = sec4F (ω_ 2 + 1) 1 :=
              (sec4LastIndex_eq_omega2_add_one_iff h0 hle).1 hζ2p1
            have hξ_eq : sec4Xi η = ω := by
              rw [sec4Xi]; dsimp
              rw [if_true' h0, if_false' (hξ'lim : ¬ IsSuccLimit (sec4Arg η)),
                if_false' (hζ0 : sec4LastIndex η ≠ 0),
                if_true' (Or.inr hζ2p1 : sec4LastIndex η = ω_ 2 ∨ sec4LastIndex η = ω_ 2 + 1)]
            have hΦ_eq : sec4Phi η = iterPhi (sec4F (ω_ 2)) 1 η := by
              rw [sec4Phi]; dsimp
              rw [if_true' h0, if_false' (hξ'lim : ¬ IsSuccLimit (sec4Arg η)),
                if_false' (hζ0 : sec4LastIndex η ≠ 0), if_false' (hζ2 : sec4LastIndex η ≠ ω_ 2),
                if_true' (hζ2p1 : sec4LastIndex η = ω_ 2 + 1)]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨ω_ 2, le_rfl, hη_eq, hξ_eq,
                fun n ↦ by rw [hΦ_eq, iterPhi_nat],
                by rw [hΦ_eq, iterPhi_omega]⟩)))))
          · have hζ_lt2 : ζ < ω_ 2 := by
              rcases lt_or_ge ζ (ω_ 2) with hlt | hge
              · exact hlt
              · exfalso
                rcases (lt_add_one_iff.1 (hζ_le.trans_lt (lt_add_one (ω_ 2 + 1)))).eq_or_lt
                  with h1 | h1
                · exact hζ2p1 h1
                · exact hζ2 (le_antisymm (lt_add_one_iff.1 h1) hge)
            have h1ξ'' : 1 ≤ ξ'' := by
              have hlt1 : 1 < ξ' := one_lt_sec4Arg_of_lt_omega2 h0 hω1 hζ_lt2
              refine one_le_iff_ne_zero.2 fun hz ↦ hlt1.ne ?_
              rw [← hξ'_succ, hz, zero_add]
            by_cases hζ_succ : ∃ ζ', ζ = ζ' + 1
            · set ζ' := ordPred ζ
              have hζ_eq : ζ' + 1 = ζ := add_one_ordPred_of_ne_zero hζ0
                (fun hl ↦ let ⟨a, ha⟩ := hζ_succ
                  not_isSuccLimit_succ a (succ_eq_add_one a ▸ ha ▸ hl))
              have hζ'_lt : ζ' < ω_ 2 := (lt_add_one ζ').trans (hζ_eq.symm ▸ hζ_lt2)
              have hη_eq : η = sec4F (ζ' + 1) (ξ'' + 1) := by
                rw [← hfx, hζ_eq, hξ'_succ]
              have hξ_eq : sec4Xi η = ω := by
                rw [sec4Xi]; dsimp
                rw [if_true' h0, if_false' (hξ'lim : ¬ IsSuccLimit (sec4Arg η)),
                  if_false' (hζ0 : sec4LastIndex η ≠ 0),
                  if_false' (not_or.2 ⟨hζ2, hζ2p1⟩ :
                    ¬ (sec4LastIndex η = ω_ 2 ∨ sec4LastIndex η = ω_ 2 + 1)),
                  if_true' (hζ_succ : ∃ ζ', sec4LastIndex η = ζ' + 1)]
              have hΦ_eq : sec4Phi η = iterPhi (sec4F ζ') (sec4F (ζ' + 1) ξ'' + 1) η := by
                rw [sec4Phi]; dsimp
                rw [if_true' h0, if_false' (hξ'lim : ¬ IsSuccLimit (sec4Arg η)),
                  if_false' (hζ0 : sec4LastIndex η ≠ 0), if_false' (hζ2 : sec4LastIndex η ≠ ω_ 2),
                  if_false' (hζ2p1 : sec4LastIndex η ≠ ω_ 2 + 1),
                  if_true' (hζ_succ : ∃ ζ', sec4LastIndex η = ζ' + 1)]
                change iterPhi (sec4F ζ') (sec4F ζ ξ'' + 1) η = _
                rw [hζ_eq]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨ζ', ξ'', hζ'_lt, h1ξ'', hξ''2, hη_eq, hξ_eq,
                  fun n ↦ by rw [hΦ_eq, iterPhi_nat],
                  by rw [hΦ_eq, iterPhi_omega]⟩))))
            · have hζ_lim : IsSuccLimit ζ := by
                rcases zero_or_succ_or_isSuccLimit ζ with h' | ⟨a, ha⟩ | hl
                · exact absurd h' hζ0
                · exact absurd ⟨a, succ_eq_add_one a ▸ ha.symm⟩ hζ_succ
                · exact hl
              have hη_eq : η = sec4F ζ (ξ'' + 1) := by rw [← hfx, hξ'_succ]
              have hξ_eq : sec4Xi η = ζ := by
                rw [sec4Xi]; dsimp
                rw [if_true' h0, if_false' (hξ'lim : ¬ IsSuccLimit (sec4Arg η)),
                  if_false' (hζ0 : sec4LastIndex η ≠ 0),
                  if_false' (not_or.2 ⟨hζ2, hζ2p1⟩ :
                    ¬ (sec4LastIndex η = ω_ 2 ∨ sec4LastIndex η = ω_ 2 + 1)),
                  if_false' (hζ_succ : ¬ ∃ ζ', sec4LastIndex η = ζ' + 1)]
              have hΦ_eq :
                  sec4Phi η = fun ξ ↦ if ξ < ζ then sec4F ξ (sec4F ζ ξ'' + 1) else η := by
                rw [sec4Phi]; dsimp
                rw [if_true' h0, if_false' (hξ'lim : ¬ IsSuccLimit (sec4Arg η)),
                  if_false' (hζ0 : sec4LastIndex η ≠ 0), if_false' (hζ2 : sec4LastIndex η ≠ ω_ 2),
                  if_false' (hζ2p1 : sec4LastIndex η ≠ ω_ 2 + 1),
                  if_false' (hζ_succ : ¬ ∃ ζ', sec4LastIndex η = ζ' + 1)]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨ζ, ξ'', hζ_lim, hζ_lt2, h1ξ'', hξ''2, hη_eq, hξ_eq,
                  fun ξ hlt ↦ by rw [hΦ_eq]; exact ite_eq_left_iff.2 fun h ↦ absurd hlt h,
                  by rw [hΦ_eq]; exact ite_eq_right_iff.2 fun h ↦ absurd h (lt_irrefl ζ)⟩))))))
  · set ξ₀ := Ordinal.log ω₁ η
    set ξ₁ := η / ω₁ ^ ξ₀
    set ξ₂ := η % ω₁ ^ ξ₀
    have hη0 : η ≠ 0 := hlim.ne_zero
    have h1ω1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
    have h1ξ₀ : 1 ≤ ξ₀ := one_le_iff_pos.2 (Ordinal.log_pos h1ω1 hη0 hω1.le)
    have hξ₀_2 : ξ₀ < ω_ 2 := (Ordinal.log_le_self ω₁ η).trans_lt hη2
    have h1ξ₁ : 1 ≤ ξ₁ := one_le_iff_pos.2 (Ordinal.div_opow_log_pos ω₁ hη0)
    have hξ₁_lt : ξ₁ < ω₁ := Ordinal.div_opow_log_lt η h1ω1
    have hξ₂_lt : ξ₂ < ω₁ ^ ξ₀ :=
      Ordinal.mod_lt _ (Ordinal.opow_ne_zero _ (omega_pos 1).ne')
    have hdecomp : η = ω₁ ^ ξ₀ * ξ₁ + ξ₂ := (Ordinal.div_add_mod η (ω₁ ^ ξ₀)).symm
    by_cases hξ₂_lim : IsSuccLimit ξ₂
    · have hξ_eq : sec4Xi η = ξ₂ := by
        rw [sec4Xi]; dsimp
        rw [if_false' h0, if_true' (hξ₂_lim : IsSuccLimit (η % ω₁ ^ Ordinal.log ω₁ η))]
      have hΦ_eq : sec4Phi η = fun ξ ↦ ω₁ ^ ξ₀ * ξ₁ + ξ := by
        rw [sec4Phi]; dsimp
        rw [if_false' h0, if_true' (hξ₂_lim : IsSuccLimit (η % ω₁ ^ Ordinal.log ω₁ η))]
      exact Or.inl ⟨ξ₀, ξ₁, ξ₂, h1ξ₀, hξ₀_2, h1ξ₁, hξ₁_lt, hξ₂_lim, hξ₂_lt, hdecomp,
        hξ_eq, hΦ_eq⟩
    · have hξ₂_0 : ξ₂ = 0 := by
        rcases zero_or_succ_or_isSuccLimit ξ₂ with h' | ⟨a, ha⟩ | hl
        · exact h'
        · exfalso
          have hsucc_η : η = (ω₁ ^ ξ₀ * ξ₁ + a) + 1 := by
            rw [hdecomp, ← ha, succ_eq_add_one, add_assoc]
          exact not_isSuccLimit_succ (ω₁ ^ ξ₀ * ξ₁ + a)
            (succ_eq_add_one (ω₁ ^ ξ₀ * ξ₁ + a) ▸ hsucc_η ▸ hlim)
        · exact absurd hl hξ₂_lim
      have hdecomp0 : η = ω₁ ^ ξ₀ * ξ₁ := by simpa [hξ₂_0] using hdecomp
      by_cases hξ₁_lim : IsSuccLimit ξ₁
      · have hξ_eq : sec4Xi η = ξ₁ := by
          rw [sec4Xi]; dsimp
          rw [if_false' h0, if_false' (hξ₂_lim : ¬ IsSuccLimit (η % ω₁ ^ Ordinal.log ω₁ η)),
            if_true' (hξ₁_lim : IsSuccLimit (η / ω₁ ^ Ordinal.log ω₁ η))]
        have hΦ_eq : sec4Phi η = fun ξ ↦ ω₁ ^ ξ₀ * ξ := by
          rw [sec4Phi]; dsimp
          rw [if_false' h0, if_false' (hξ₂_lim : ¬ IsSuccLimit (η % ω₁ ^ Ordinal.log ω₁ η)),
            if_true' (hξ₁_lim : IsSuccLimit (η / ω₁ ^ Ordinal.log ω₁ η))]
        exact Or.inr (Or.inr (Or.inl ⟨ξ₀, ξ₁, h1ξ₀, hξ₀_2, hξ₁_lim, hξ₁_lt, hdecomp0,
          hξ_eq, hΦ_eq⟩))
      · set ξ₁' := ordPred ξ₁
        have hξ₁_succ : ξ₁' + 1 = ξ₁ :=
          add_one_ordPred_of_ne_zero (zero_lt_one.trans_le h1ξ₁).ne' hξ₁_lim
        have h1ξ₁' : 1 ≤ ξ₁' := by
          refine one_le_iff_ne_zero.2 fun h' ↦ h0 ?_
          have heq1 : ξ₁ = 1 := by rw [← hξ₁_succ, h', zero_add]
          exact ⟨ξ₀, ⟨h1ξ₀, hξ₀_2⟩, by rw [sec4F_zero, hdecomp0, heq1, mul_one]⟩
        have hξ_eq : sec4Xi η = ω₁ ^ ξ₀ := by
          rw [sec4Xi]; dsimp
          rw [if_false' h0, if_false' (hξ₂_lim : ¬ IsSuccLimit (η % ω₁ ^ Ordinal.log ω₁ η)),
            if_false' (hξ₁_lim : ¬ IsSuccLimit (η / ω₁ ^ Ordinal.log ω₁ η))]
        have hΦ_eq : sec4Phi η = fun ξ ↦ ω₁ ^ ξ₀ * ξ₁' + ξ := by
          rw [sec4Phi]; dsimp
          rw [if_false' h0, if_false' (hξ₂_lim : ¬ IsSuccLimit (η % ω₁ ^ Ordinal.log ω₁ η)),
            if_false' (hξ₁_lim : ¬ IsSuccLimit (η / ω₁ ^ Ordinal.log ω₁ η))]
        exact Or.inr (Or.inl ⟨ξ₀, ξ₁', h1ξ₀, hξ₀_2, h1ξ₁', hξ₁_succ.symm ▸ hξ₁_lt,
          hξ₁_succ.symm ▸ hdecomp0, hξ_eq, hΦ_eq⟩)

private lemma sec4Phi_case_props {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) :
    IsSuccLimit (sec4Xi η) ∧ sec4Xi η < η ∧ sec4Phi η (sec4Xi η) = η ∧
    (∀ ξ, 1 ≤ ξ → ξ ≤ sec4Xi η → ξ < sec4Phi η ξ) ∧
    (∀ ⦃a b⦄, 1 ≤ a → a < b → b ≤ sec4Xi η → sec4Phi η a < sec4Phi η b) ∧
    (∀ ⦃x⦄, 1 ≤ x → x ≤ sec4Xi η → IsSuccLimit x →
      sec4Phi η x = ⨆ y : Set.Ico 1 x, sec4Phi η y.1) := by
  have h1ω1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
  rcases sec4_cases_spec hlim hω1 hle with
    ⟨ξ₀, ξ₁, ξ₂, _, _, h1ξ₁, _, hξ₂lim, hξ₂lt, hηeq, hξeq, hΦeq⟩ |
    ⟨ξ₀, ξ₁', h1ξ₀, _, h1ξ₁', _, hηeq, hξeq, hΦeq⟩ |
    ⟨ξ₀, ξ₁, h1ξ₀, _, hξ₁lim, hξ₁lt, hηeq, hξeq, hΦeq⟩ |
    ⟨ξ'', h1ξ'', _, hηeq, hξeq, hΦeq⟩ |
    ⟨ζ', ξ'', hζ'2, h1ξ'', hξ''2, hηeq, hξeq, hΦnat, hΦω⟩ |
    ⟨ζ', hζ'2, hηeq, hξeq, hΦnat, hΦω⟩ |
    ⟨ζ, ξ'', hζlim, hζ2, h1ξ'', hξ''2, hηeq, hξeq, hΦlt, hΦζ⟩ |
    ⟨ζ, ξ', ρ, hζ2, hξ'lim, hξ'2, hρlt, hρ_cases, hηeq, hξeq, hΦeq⟩
  · -- Case A
    have hlt_η : ξ₂ < η := hξ₂lt.trans_le ((Ordinal.le_mul_left (ω₁ ^ ξ₀)
      (zero_lt_one.trans_le h1ξ₁)).trans (le_self_add.trans_eq hηeq.symm))
    have hnorm : Order.IsNormal (fun ξ ↦ ω₁ ^ ξ₀ * ξ₁ + ξ) := isNormal_add_right _
    refine ⟨hξeq ▸ hξ₂lim, hξeq ▸ hlt_η, by rw [hξeq, hΦeq]; dsimp only; rw [← hηeq],
      fun ξ _ hξle ↦ ?_,
      fun a b _ hab _ ↦ by rw [hΦeq]; exact hnorm.strictMono hab,
      fun x _ _ hxlim ↦ by rw [hΦeq]; exact isNormal_limit_Ico hnorm hxlim⟩
    rw [hΦeq]; dsimp only
    have h1 : ξ < ω₁ ^ ξ₀ := (hξeq ▸ hξle).trans_lt hξ₂lt
    have h2 : ω₁ ^ ξ₀ ≤ ω₁ ^ ξ₀ * ξ₁ := Ordinal.le_mul_left _ (zero_lt_one.trans_le h1ξ₁)
    exact (h1.trans_le h2).trans_le le_self_add
  · -- Case B
    have hpos_pow : 0 < ω₁ ^ ξ₀ := Ordinal.opow_pos ξ₀ (omega_pos 1)
    have hlim_pow : IsSuccLimit (ω₁ ^ ξ₀) :=
      isSuccLimit_opow_left (isSuccLimit_omega 1) (zero_lt_one.trans_le h1ξ₀).ne'
    have hlt_η : ω₁ ^ ξ₀ < η := by
      rw [hηeq]
      calc ω₁ ^ ξ₀ = ω₁ ^ ξ₀ * 1 := (mul_one _).symm
        _ < ω₁ ^ ξ₀ * (ξ₁' + 1) :=
          (isNormal_mul_right hpos_pow).strictMono
            ((lt_add_one (1 : Ordinal.{0})).trans_le (by gcongr))
    have hnorm : Order.IsNormal (fun ξ ↦ ω₁ ^ ξ₀ * ξ₁' + ξ) := isNormal_add_right _
    refine ⟨hξeq ▸ hlim_pow, hξeq ▸ hlt_η, ?_, fun ξ _ hξle ↦ ?_,
      fun a b _ hab _ ↦ by rw [hΦeq]; exact hnorm.strictMono hab,
      fun x _ _ hxlim ↦ by rw [hΦeq]; exact isNormal_limit_Ico hnorm hxlim⟩
    · rw [hξeq, hΦeq]; dsimp only; rw [← mul_add_one, ← hηeq]
    · rw [hΦeq]; dsimp only
      rcases (hξeq ▸ hξle).eq_or_lt with hxeq | hlt
      · rw [hxeq, ← mul_add_one, ← hηeq]
        exact hlt_η
      · exact (hlt.trans_le (Ordinal.le_mul_left _ (zero_lt_one.trans_le h1ξ₁'))).trans_le
          le_self_add
  · -- Case C
    have hpos_pow : 0 < ω₁ ^ ξ₀ := Ordinal.opow_pos ξ₀ (omega_pos 1)
    have hle_pow : ω₁ ≤ ω₁ ^ ξ₀ := by
      simpa using Ordinal.opow_le_opow_right (omega_pos 1) h1ξ₀
    have hlt_η : ξ₁ < η := by
      rw [hηeq]
      exact (hξ₁lt.trans_le hle_pow).trans_le (Ordinal.le_mul_left _ hξ₁lim.bot_lt)
    have hnorm : Order.IsNormal (fun ξ ↦ ω₁ ^ ξ₀ * ξ) := isNormal_mul_right hpos_pow
    refine ⟨hξeq ▸ hξ₁lim, hξeq ▸ hlt_η, by rw [hξeq, hΦeq]; dsimp only; rw [← hηeq],
      fun ξ hξ1 hξle ↦ ?_,
      fun a b _ hab _ ↦ by rw [hΦeq]; exact hnorm.strictMono hab,
      fun x _ _ hxlim ↦ by rw [hΦeq]; exact isNormal_limit_Ico hnorm hxlim⟩
    rw [hΦeq]; dsimp only
    have hlt_ω1 : ξ < ω₁ := (hξeq ▸ hξle).trans_lt hξ₁lt
    exact (hlt_ω1.trans_le hle_pow).trans_le (Ordinal.le_mul_left _ (zero_lt_one.trans_le hξ1))
  · -- Case D
    have hpos_pow : 0 < ω₁ ^ ξ'' := Ordinal.opow_pos ξ'' (omega_pos 1)
    have hle_pow : ω₁ ≤ ω₁ ^ ξ'' := by
      simpa using Ordinal.opow_le_opow_right (omega_pos 1) h1ξ''
    have hlt_η : ω₁ < η := by
      conv_lhs => rw [← opow_one ω₁]
      rw [hηeq, opow_lt_opow_iff_right h1ω1]
      exact (lt_add_one (1 : Ordinal.{0})).trans_le (by gcongr)
    have hnorm : Order.IsNormal (fun ξ ↦ ω₁ ^ ξ'' * ξ) := isNormal_mul_right hpos_pow
    refine ⟨hξeq ▸ isSuccLimit_omega 1, hξeq ▸ hlt_η,
      by rw [hξeq, hΦeq]; dsimp only; rw [← opow_add_one, ← hηeq], fun ξ hξ1 hξle ↦ ?_,
      fun a b _ hab _ ↦ by rw [hΦeq]; exact hnorm.strictMono hab,
      fun x _ _ hxlim ↦ by rw [hΦeq]; exact isNormal_limit_Ico hnorm hxlim⟩
    rw [hΦeq]; dsimp only
    rcases (hξeq ▸ hξle).eq_or_lt with hxeq | hlt
    · rw [hxeq, ← opow_add_one, ← hηeq]
      exact hlt_η
    · exact (hlt.trans_le hle_pow).trans_le (Ordinal.le_mul_left _ (zero_lt_one.trans_le hξ1))
  · -- Case E
    set δ := sec4F (ζ' + 1) ξ'' + 1
    obtain ⟨hsup, hsm⟩ := sec4F_add_one_apply_add_one hζ'2.le h1ξ'' hξ''2
    rw [← hηeq] at hsup
    have hnorm_succ := sec4F_isNormalClass (by gcongr : ζ' + 1 ≤ ω_ 2 + 1)
    have hval_lim : IsSuccLimit (sec4F (ζ' + 1) ξ'') :=
      sec4F_values_limit (by gcongr : ζ' + 1 ≤ ω_ 2 + 1) _
        ⟨ξ'', ⟨h1ξ'', (lt_add_one ξ'').trans hξ''2⟩, rfl⟩
    have hω_le_1 : ω ≤ (sec4F ζ')^[1] δ := by
      have hδ1 : 1 ≤ δ := le_add_self
      have hδ2 : δ < ω_ 2 := (isSuccLimit_omega 2).add_one_lt
        (hnorm_succ.lt h1ξ'' ((lt_add_one ξ'').trans hξ''2))
      have hle_δ : δ ≤ sec4F ζ' δ := (sec4F_isNormalClass (hζ'2.le.trans
        (le_of_lt (lt_add_one (ω_ 2))))).le_apply hδ1 hδ2
      exact (omega0_le_of_isSuccLimit hval_lim).trans (le_self_add.trans hle_δ)
    have hlt_η : ω < η := omega_lt_omega1.trans hω1
    have hip := iterPhi_props hsm hsup.symm hω_le_1 hlt_η
    have hagree : ∀ ξ, 1 ≤ ξ → ξ ≤ ω → sec4Phi η ξ = iterPhi (sec4F ζ') δ η ξ := by
      intro ξ _ hω'
      rcases hω'.eq_or_lt with rfl | hlt
      · rw [hΦω, iterPhi_omega]
      · obtain ⟨n, rfl⟩ := lt_omega0.1 hlt
        rw [hΦnat, iterPhi_nat]
    refine ⟨hξeq ▸ isSuccLimit_omega0, hξeq ▸ hlt_η, hξeq ▸ hΦω, fun ξ h1 hle' ↦ ?_,
      fun a b ha hab hb ↦ ?_, fun x hx1 hx_le hxlim ↦ ?_⟩
    · rw [hagree ξ h1 (hξeq ▸ hle')]; exact hip.1 ξ h1 (hξeq ▸ hle')
    · rw [hagree a ha (hab.le.trans (hξeq ▸ hb)), hagree b (ha.trans hab.le) (hξeq ▸ hb)]
      exact hip.2.1 ha hab (hξeq ▸ hb)
    · rw [hagree x hx1 (hξeq ▸ hx_le), hip.2.2 hx1 (hξeq ▸ hx_le) hxlim]
      exact iSup_congr fun y ↦ (hagree y.1 y.2.1 (y.2.2.le.trans (hξeq ▸ hx_le))).symm
  · -- Case E'
    obtain ⟨hsup, hsm⟩ := sec4F_add_one_apply_one hζ'2
    rw [← hηeq] at hsup
    have hval_lim : IsSuccLimit ((sec4F ζ')^[1] 1) :=
      sec4F_values_limit (hζ'2.trans (le_of_lt (lt_add_one (ω_ 2)))) _
        ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
    have hω_le_1 : ω ≤ (sec4F ζ')^[1] 1 := omega0_le_of_isSuccLimit hval_lim
    have hlt_η : ω < η := omega_lt_omega1.trans hω1
    have hip := iterPhi_props hsm hsup.symm hω_le_1 hlt_η
    have hagree : ∀ ξ, 1 ≤ ξ → ξ ≤ ω → sec4Phi η ξ = iterPhi (sec4F ζ') 1 η ξ := by
      intro ξ _ hω'
      rcases hω'.eq_or_lt with rfl | hlt
      · rw [hΦω, iterPhi_omega]
      · obtain ⟨n, rfl⟩ := lt_omega0.1 hlt
        rw [hΦnat, iterPhi_nat]
    refine ⟨hξeq ▸ isSuccLimit_omega0, hξeq ▸ hlt_η, hξeq ▸ hΦω, fun ξ h1 hle' ↦ ?_,
      fun a b ha hab hb ↦ ?_, fun x hx1 hx_le hxlim ↦ ?_⟩
    · rw [hagree ξ h1 (hξeq ▸ hle')]; exact hip.1 ξ h1 (hξeq ▸ hle')
    · rw [hagree a ha (hab.le.trans (hξeq ▸ hb)), hagree b (ha.trans hab.le) (hξeq ▸ hb)]
      exact hip.2.1 ha hab (hξeq ▸ hb)
    · rw [hagree x hx1 (hξeq ▸ hx_le), hip.2.2 hx1 (hξeq ▸ hx_le) hxlim]
      exact iSup_congr fun y ↦ (hagree y.1 y.2.1 (y.2.2.le.trans (hξeq ▸ hx_le))).symm
  · -- Case F
    set δ := sec4F ζ ξ'' + 1
    have hζ_le : ζ ≤ ω_ 2 + 1 := hζ2.le.trans (le_of_lt (lt_add_one (ω_ 2)))
    have hnorm_ζ := sec4F_isNormalClass hζ_le
    have hξ''_lt : ξ'' < ω_ 2 := (lt_add_one ξ'').trans hξ''2
    have hδ1 : 1 ≤ δ := le_add_self
    have hδ2 : δ < ω_ 2 := (isSuccLimit_omega 2).add_one_lt (hnorm_ζ.lt h1ξ'' hξ''_lt)
    have hlt_η : ζ < η := by
      have hle1 : ζ ≤ sec4F ζ 1 := sec4F_le_index hζ2
      have h1_lt : (1 : Ordinal.{0}) < ξ'' + 1 :=
        (lt_add_one (1 : Ordinal.{0})).trans_le (by gcongr)
      have hlt1 : sec4F ζ 1 < sec4F ζ (ξ'' + 1) := hnorm_ζ.strictMonoOn le_rfl h1_lt hξ''2
      exact hle1.trans_lt (hlt1.trans_eq hηeq.symm)
    have hmono_lt : ∀ ⦃α β⦄, α < β → β < ζ → sec4F α δ < sec4F β δ := by
      intro α β hαβ hβζ
      have hβ2 : β < ω_ 2 := hβζ.trans hζ2
      have hα_le : α ≤ ω_ 2 + 1 :=
        ((hαβ.trans hβζ).trans hζ2).le.trans (le_of_lt (lt_add_one (ω_ 2)))
      have hβ_le : β ≤ ω_ 2 + 1 := hβ2.le.trans (le_of_lt (lt_add_one (ω_ 2)))
      have hfp : sec4F α (sec4F β δ) = sec4F β δ := sec4F_fp_of_lt hαβ hβ2 hδ1 hδ2
      have hlt_δ : δ < sec4F β δ := by
        refine ((sec4F_isNormalClass hβ_le).le_apply hδ1 hδ2).lt_of_ne fun heq ↦ ?_
        have hval : IsSuccLimit (sec4F β δ) :=
          sec4F_values_limit hβ_le _ ⟨δ, ⟨hδ1, hδ2⟩, rfl⟩
        have hlim_δ : IsSuccLimit δ := heq ▸ hval
        dsimp only [δ] at hlim_δ
        rw [← succ_eq_add_one] at hlim_δ
        exact not_isSuccLimit_succ _ hlim_δ
      rw [← hfp]
      exact (sec4F_isNormalClass hα_le).strictMonoOn hδ1 hlt_δ
        ((sec4F_isNormalClass hβ_le).lt hδ1 hδ2)
    have hsup_ζ : ⨆ ν : Set.Iio ζ, sec4F ν.1 δ = η := by
      rw [hηeq, (sec4F_limit_apply_add_one hζlim hζ2 h1ξ'' hξ''2).1]
    have hsm_lt : ∀ ⦃a b⦄, 1 ≤ a → a < b → b ≤ ζ → sec4Phi η a < sec4Phi η b := by
      intro a b _ hab hbζ
      rcases hbζ.eq_or_lt with hbeq | hb_lt
      · rw [hbeq, hΦlt a (hbeq ▸ hab), hΦζ, ← hsup_ζ]
        have ha1 : a + 1 < ζ := hζlim.add_one_lt (hbeq ▸ hab)
        exact (hmono_lt (lt_add_one a) ha1).trans_le
          (Ordinal.le_iSup (fun ν : Set.Iio ζ ↦ sec4F ν.1 δ) ⟨a + 1, ha1⟩)
      · rw [hΦlt a (hab.trans hb_lt), hΦlt b hb_lt]
        exact hmono_lt hab hb_lt
    refine ⟨hξeq ▸ hζlim, hξeq ▸ hlt_η, hξeq ▸ hΦζ, fun ξ _ hξle ↦ ?_,
      fun a b ha hab hb ↦ hsm_lt ha hab (hξeq ▸ hb), fun x _ hx_le hxlim ↦ ?_⟩
    · rcases (hξeq ▸ hξle).eq_or_lt with rfl | hlt
      · simpa [hΦζ] using hlt_η
      · rw [hΦlt ξ hlt]
        have hle_diag : ξ ≤ sec4F ξ 1 := sec4F_le_index (hlt.trans hζ2)
        have h1_lt_δ : 1 < δ := (lt_add_one _).trans_le' (hnorm_ζ.one_le h1ξ'' hξ''_lt)
        exact hle_diag.trans_lt ((sec4F_isNormalClass ((hlt.trans hζ2).le.trans
          (le_of_lt (lt_add_one (ω_ 2))))).strictMonoOn le_rfl h1_lt_δ hδ2)
    · have hx_ζ : x ≤ ζ := hξeq ▸ hx_le
      have hsup_x : sec4Phi η x = ⨆ ν : Set.Iio x, sec4F ν.1 δ := by
        rcases hx_ζ.eq_or_lt with hxeq | hx_lt
        · rw [hxeq, hΦζ, hsup_ζ]
        · rw [hΦlt x hx_lt]
          have hfp_x : sec4F x (sec4F ζ ξ'') = sec4F ζ ξ'' :=
            sec4F_fp_of_lt hx_lt hζ2 h1ξ'' hξ''_lt
          have hl := (sec4F_limit_apply_add_one hxlim (hx_lt.trans hζ2)
            (hnorm_ζ.one_le h1ξ'' hξ''_lt) hδ2).1
          rwa [hfp_x] at hl
      rw [hsup_x]
      refine le_antisymm (Ordinal.iSup_le fun ν ↦ ?_) (Ordinal.iSup_le fun y ↦ ?_)
      · rcases lt_or_ge ν.1 1 with hν1 | hν1
        · have h1x : 1 < x := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hxlim)
          have h01 : sec4F ν.1 δ ≤ sec4Phi η 1 := by
            rw [hΦlt 1 (h1x.trans_le hx_ζ), lt_one_iff.1 hν1]
            exact (hmono_lt zero_lt_one (h1x.trans_le hx_ζ)).le
          exact h01.trans (Ordinal.le_iSup (fun y : Set.Ico 1 x ↦ sec4Phi η y.1) ⟨1, le_rfl, h1x⟩)
        · rw [← hΦlt ν.1 (ν.2.trans_le hx_ζ)]
          exact Ordinal.le_iSup (fun y : Set.Ico 1 x ↦ sec4Phi η y.1) ⟨ν.1, hν1, ν.2⟩
      · rw [hΦlt y.1 (y.2.2.trans_le hx_ζ)]
        exact Ordinal.le_iSup (fun ν : Set.Iio x ↦ sec4F ν.1 δ) ⟨y.1, y.2.2⟩
  · -- Case G
    have h1ξ' : 1 < ξ' := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hξ'lim)
    obtain ⟨hlast, harg, hρeq⟩ :=
      sec4_lastIndex_arg_rho_of_gap hζ2 h1ξ' hξ'2 hηeq hρ_cases
    have h0 : η ∈ segVal (ω_ 2) (sec4F 0) :=
      sec4F_mem_segVal_zero_of_mem (hζ2.trans (le_of_lt (lt_add_one (ω_ 2))))
        ⟨ξ', ⟨h1ξ'.le, hξ'2⟩, hηeq.symm⟩
    have hξlim : IsSuccLimit (ξ' - ρ) := isSuccLimit_sub hξ'lim.isSuccPrelimit hρlt
    have hlt_η : ξ' - ρ < η := (sub_le_self ξ' ρ).trans_lt (harg ▸ sec4Arg_lt_self h0 hle)
    have hρ2 : ρ < (ℵ_ (2 : Ordinal.{0})).ord := by
      rw [ord_aleph]
      exact hρlt.trans hξ'2
    have hnorm_comp : IsNormalClass 2 (fun ξ ↦ sec4F ζ (ρ + ξ)) := by
      have h_add : IsNormalOn (ω_ 2) (ρ + ·) := by
        simpa only [ord_aleph] using isNormalOn_add_of_ord (aleph0_le_aleph 2) hρ2
      exact (sec4F_isNormalClass (hζ2.trans (le_of_lt (lt_add_one (ω_ 2))))).comp h_add
    have hsub_lt2 : ξ' - ρ < ω_ 2 := (sub_le_self ξ' ρ).trans_lt hξ'2
    refine ⟨hξeq ▸ hξlim, hξeq ▸ hlt_η, ?_, fun ξ hξ1 hξle ↦ ?_,
      fun a b ha hab hb ↦ ?_, fun x hx1 hx_le hxlim ↦ ?_⟩
    · rw [hξeq, hΦeq]; dsimp only; rw [Ordinal.add_sub_cancel_of_le hρlt.le, ← hηeq]
    · rw [hΦeq]; dsimp only
      have hle_sub : ξ ≤ sec4Arg η - sec4Rho η := by rw [harg, hρeq, ← hξeq]; exact hξle
      have hlt_f := sec4F_lastIndex_add_rho_lt h0 (hlast ▸ hζ2) hξ1 hle_sub
      rw [hlast, hρeq] at hlt_f
      exact le_add_self.trans_lt hlt_f
    · rw [hΦeq]
      exact hnorm_comp.strictMonoOn ha hab ((hξeq ▸ hb).trans_lt hsub_lt2)
    · rw [hΦeq]
      exact hnorm_comp.limit_eq hx1 ((hξeq ▸ hx_le).trans_lt hsub_lt2) hxlim

/-- Step-2 ordinal `sec4Xi η` is strictly below `η`. -/
lemma sec4Xi_lt {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) : sec4Xi η < η :=
  (sec4Phi_case_props hlim hω1 hle).2.1

/-- Step-2 ordinal `sec4Xi η` lies strictly below `ω_ 2`. -/
lemma sec4Xi_lt_omega2 {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) : sec4Xi η < ω_ 2 :=
  (sec4Xi_lt hlim hω1 hle).trans (hle.trans_lt
    ((sec4F_isNormalClass le_rfl).lt le_rfl (one_lt_omega_of_ord 2)))

/-- Step-2 ordinal `sec4Xi η` is a limit ordinal. -/
lemma isSuccLimit_sec4Xi {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) : IsSuccLimit (sec4Xi η) :=
  (sec4Phi_case_props hlim hω1 hle).1

/-- `sec4Phi η (sec4Xi η) = η`. -/
lemma sec4Phi_apply_xi {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) : sec4Phi η (sec4Xi η) = η :=
  (sec4Phi_case_props hlim hω1 hle).2.2.1

/-- `ξ < sec4Phi η ξ` for all `1 ≤ ξ ≤ sec4Xi η`. -/
lemma sec4Phi_gt {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) {ξ : Ordinal.{0}} (hξ1 : 1 ≤ ξ) (hξ_le : ξ ≤ sec4Xi η) :
    ξ < sec4Phi η ξ :=
  (sec4Phi_case_props hlim hω1 hle).2.2.2.1 ξ hξ1 hξ_le

/-- Segment normality of `sec4Phi η` on `[1, sec4Xi η]`: strict monotonicity and limit
continuity on `[1, sec4Xi η]`, together with `sec4Phi η (sec4Xi η) = η` and `ξ < sec4Phi η ξ`.
-/
theorem sec4Phi_isNormal_seg {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) :
    sec4Phi η (sec4Xi η) = η ∧
    (∀ ξ, 1 ≤ ξ → ξ ≤ sec4Xi η → ξ < sec4Phi η ξ) ∧
    (∀ ⦃a b⦄, 1 ≤ a → a < b → b ≤ sec4Xi η → sec4Phi η a < sec4Phi η b) ∧
    (∀ ⦃x⦄, 1 ≤ x → x ≤ sec4Xi η → IsSuccLimit x →
      sec4Phi η x = ⨆ y : Set.Ico 1 x, sec4Phi η y.1) :=
  (sec4Phi_case_props hlim hω1 hle).2.2

/-- Continuity of `sec4Phi η` along any strictly ascending sequence of limit length `lam`
whose supremum `x` lies in `[1, sec4Xi η]`. -/
lemma sec4Phi_apply_iSup {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) {lam : Ordinal.{0}} (hlam : IsSuccLimit lam)
    {g : Ordinal.{0} → Ordinal.{0}} (hg0 : 1 ≤ g 0)
    (hg : ∀ ⦃a b⦄, a < b → b < lam → g a < g b)
    (hx_le : (⨆ ν : Set.Iio lam, g ν.1) ≤ sec4Xi η) :
    sec4Phi η (⨆ ν : Set.Iio lam, g ν.1) = ⨆ ν : Set.Iio lam, sec4Phi η (g ν.1) ∧
      ∀ ⦃a b⦄, a < b → b < lam → sec4Phi η (g a) < sec4Phi η (g b) := by
  set x := ⨆ ν : Set.Iio lam, g ν.1
  have hg1 : ∀ ν : Set.Iio lam, 1 ≤ g ν.1 := fun ν ↦ by
    rcases eq_or_ne ν.1 0 with h0 | hne
    · exact h0 ▸ hg0
    · exact hg0.trans (hg (pos_iff_ne_zero.2 hne) ν.2).le
  have hg_lt : ∀ ν : Set.Iio lam, g ν.1 < x := fun ν ↦ by
    have hsucc : ν.1 + 1 < lam := hlam.add_one_lt ν.2
    exact (hg (lt_add_one ν.1) hsucc).trans_le
      (Ordinal.le_iSup (fun μ : Set.Iio lam ↦ g μ.1) ⟨ν.1 + 1, hsucc⟩)
  have hx1 : 1 ≤ x := hg0.trans (Ordinal.le_iSup (fun μ : Set.Iio lam ↦ g μ.1) ⟨0, hlam.bot_lt⟩)
  have hx_lim : IsSuccLimit x := by
    refine ⟨not_isMin_iff.2 ⟨0, zero_lt_one.trans_le hx1⟩, fun a ha ↦ ?_⟩
    obtain ⟨ν, hν⟩ := Ordinal.lt_iSup_iff.1 ha.lt
    exact ha.2 hν (hg_lt ν)
  have hnorm := sec4Phi_isNormal_seg hlim hω1 hle
  have hsm : ∀ ⦃a b⦄, a < b → b < lam → sec4Phi η (g a) < sec4Phi η (g b) := fun a b hab hb ↦
    hnorm.2.2.1 (hg1 ⟨a, hab.trans hb⟩) (hg hab hb) ((hg_lt ⟨b, hb⟩).le.trans hx_le)
  refine ⟨?_, hsm⟩
  rw [hnorm.2.2.2 hx1 hx_le hx_lim]
  refine le_antisymm (Ordinal.iSup_le fun y ↦ ?_) (Ordinal.iSup_le fun ν ↦ ?_)
  · obtain ⟨ν, hν⟩ := Ordinal.lt_iSup_iff.1 y.2.2
    exact (hnorm.2.2.1 y.2.1 hν ((hg_lt ν).le.trans hx_le)).le.trans
      (Ordinal.le_iSup (fun μ : Set.Iio lam ↦ sec4Phi η (g μ.1)) ν)
  · exact Ordinal.le_iSup (fun y : Set.Ico 1 x ↦ sec4Phi η y.1) ⟨g ν.1, hg1 ν, hg_lt ν⟩

private lemma sec4Xi_sec4Phi_add_mul_aux {ξ₀ c y η' : Ordinal.{0}}
    (h1ξ₀ : 1 ≤ ξ₀) (h1c : 1 ≤ c) (hc : c < ω₁)
    (hy_lim : IsSuccLimit y) (hy_lt : y < ω₁ ^ ξ₀) (hη' : η' = ω₁ ^ ξ₀ * c + y) :
    ω₁ < η' ∧ sec4Xi η' = y ∧ ∀ ξ, sec4Phi η' ξ = ω₁ ^ ξ₀ * c + ξ := by
  classical
  have h1ω1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
  have hω1_lt : ω₁ < η' := by
    have h1 : ω₁ ≤ ω₁ ^ ξ₀ := by simpa using Ordinal.opow_le_opow_right (omega_pos 1) h1ξ₀
    rw [hη']
    exact (h1.trans (Ordinal.le_mul_left _ (zero_lt_one.trans_le h1c))).trans_lt
      (lt_add_of_pos_right _ hy_lim.bot_lt)
  have hnot0 : η' ∉ segVal (ω_ 2) (sec4F 0) := by
    rintro ⟨k, _, hkeq⟩
    rw [sec4F_zero, hη'] at hkeq
    have hlog := Ordinal.log_opow_mul_add h1ω1 (zero_lt_one.trans_le h1c).ne' hy_lt
    rw [Ordinal.log_eq_zero hc, add_zero, ← hkeq, Ordinal.log_opow h1ω1] at hlog
    have hgt_pow : ω₁ ^ ξ₀ < ω₁ ^ k := by
      rw [hkeq]
      exact (Ordinal.le_mul_left _ (zero_lt_one.trans_le h1c)).trans_lt
        (lt_add_of_pos_right _ hy_lim.bot_lt)
    exact hgt_pow.ne' (congrArg (ω₁ ^ ·) hlog)
  have hdiv : η' / ω₁ ^ ξ₀ = c := by
    rw [hη', Ordinal.mul_add_div _ (Ordinal.opow_ne_zero _ (omega_pos 1).ne'),
      Ordinal.div_eq_zero_of_lt hy_lt, add_zero]
  have hmod : η' % ω₁ ^ ξ₀ = y := by
    rw [hη', Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hy_lt]
  have hlog : Ordinal.log ω₁ η' = ξ₀ := by
    rw [hη', Ordinal.log_opow_mul_add h1ω1 (zero_lt_one.trans_le h1c).ne' hy_lt,
      Ordinal.log_eq_zero hc, add_zero]
  refine ⟨hω1_lt, ?_, fun ξ ↦ ?_⟩
  · rw [sec4Xi]; dsimp
    rw [if_false' hnot0, hlog, hmod, if_true' hy_lim]
  · rw [sec4Phi]; dsimp
    rw [if_false' hnot0, hlog, hmod, hdiv, if_true' hy_lim]

private lemma sec4Xi_sec4Phi_mul_aux {ξ₀ y η' : Ordinal.{0}}
    (h1ξ₀ : 1 ≤ ξ₀) (hy_lim : IsSuccLimit y) (hy_lt : y < ω₁) (hη' : η' = ω₁ ^ ξ₀ * y) :
    ω₁ < η' ∧ sec4Xi η' = y ∧ ∀ ξ, sec4Phi η' ξ = ω₁ ^ ξ₀ * ξ := by
  classical
  have h1ω1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
  have h1y : 1 < y := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hy_lim)
  have hlt_pow : ω₁ ^ ξ₀ < ω₁ ^ ξ₀ * y := by
    calc ω₁ ^ ξ₀ = ω₁ ^ ξ₀ * 1 := (mul_one _).symm
      _ < ω₁ ^ ξ₀ * y := (isNormal_mul_right (Ordinal.opow_pos ξ₀ (omega_pos 1))).strictMono h1y
  have hω1_lt : ω₁ < η' := by
    have h1 : ω₁ ≤ ω₁ ^ ξ₀ := by simpa using Ordinal.opow_le_opow_right (omega_pos 1) h1ξ₀
    exact hη' ▸ h1.trans_lt hlt_pow
  have hnot0 : η' ∉ segVal (ω_ 2) (sec4F 0) := by
    rintro ⟨k, _, hkeq⟩
    rw [sec4F_zero, hη'] at hkeq
    have hlog := Ordinal.log_opow_mul h1ω1 ξ₀ hy_lim.ne_zero
    rw [Ordinal.log_eq_zero hy_lt, add_zero, ← hkeq, Ordinal.log_opow h1ω1] at hlog
    exact (hkeq ▸ hlt_pow).ne' (congrArg (ω₁ ^ ·) hlog)
  have hdiv : η' / ω₁ ^ ξ₀ = y := by
    rw [hη', Ordinal.mul_div_cancel _ (Ordinal.opow_ne_zero _ (omega_pos 1).ne')]
  have hmod : η' % ω₁ ^ ξ₀ = 0 := by rw [hη', Ordinal.mul_mod]
  have hlog : Ordinal.log ω₁ η' = ξ₀ := by
    rw [hη', Ordinal.log_opow_mul h1ω1 ξ₀ hy_lim.ne_zero, Ordinal.log_eq_zero hy_lt, add_zero]
  refine ⟨hω1_lt, ?_, fun ξ ↦ ?_⟩
  · rw [sec4Xi]; dsimp
    rw [if_false' hnot0, hlog, hmod, hdiv, if_false' not_isSuccLimit_zero, if_true' hy_lim]
  · rw [sec4Phi]; dsimp
    rw [if_false' hnot0, hlog, hmod, hdiv, if_false' not_isSuccLimit_zero, if_true' hy_lim]

private lemma sec4Xi_sec4Phi_of_isSuccLimit {η y : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hω1 : ω₁ < η) (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hy_lim : IsSuccLimit y)
    (hy_lt : y < sec4Xi η) :
    IsSuccLimit (sec4Phi η y) ∧ ω₁ < sec4Phi η y ∧ sec4Phi η y < η ∧
      sec4Xi (sec4Phi η y) = y ∧
      ∀ ξ, 1 ≤ ξ → ξ < y → sec4Phi (sec4Phi η y) ξ = sec4Phi η ξ := by
  classical
  have h1y : 1 ≤ y := one_lt_omega0.le.trans (omega0_le_of_isSuccLimit hy_lim)
  have hnorm := sec4Phi_isNormal_seg hlim hω1 hle
  have hη'_lim : IsSuccLimit (sec4Phi η y) := by
    rw [hnorm.2.2.2 h1y hy_lt.le hy_lim]
    have h1x : 1 < y := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hy_lim)
    have hpos : 0 < ⨆ z : Set.Ico 1 y, sec4Phi η z.1 :=
      (zero_lt_one.trans (hnorm.2.1 1 le_rfl (le_trans h1y hy_lt.le))).trans_le
        (Ordinal.le_iSup (fun z : Set.Ico 1 y ↦ sec4Phi η z.1) ⟨1, le_rfl, h1x⟩)
    refine ⟨not_isMin_iff.2 ⟨0, hpos⟩, fun a ha ↦ ?_⟩
    obtain ⟨z, hz⟩ := Ordinal.lt_iSup_iff.1 ha.lt
    have hz1 : z.1 + 1 < y := hy_lim.add_one_lt z.2.2
    exact ha.2 hz ((hnorm.2.2.1 z.2.1 (lt_add_one z.1) (hz1.le.trans hy_lt.le)).trans_le
      (Ordinal.le_iSup (fun w : Set.Ico 1 y ↦ sec4Phi η w.1)
        ⟨z.1 + 1, z.2.1.trans le_self_add, hz1⟩))
  have hη'_lt : sec4Phi η y < η := by
    conv_rhs => rw [← hnorm.1]
    exact hnorm.2.2.1 h1y hy_lt le_rfl
  have h1ω1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
  rcases sec4_cases_spec hlim hω1 hle with
    ⟨ξ₀, ξ₁, ξ₂, h1ξ₀, _, h1ξ₁, hξ₁lt, _, hξ₂lt, _, hξeq, hΦeq⟩ |
    ⟨ξ₀, ξ₁', h1ξ₀, _, h1ξ₁', hξ₁'lt, _, hξeq, hΦeq⟩ |
    ⟨ξ₀, ξ₁, h1ξ₀, _, _, hξ₁lt, _, hξeq, hΦeq⟩ |
    ⟨ξ'', h1ξ'', _, _, hξeq, hΦeq⟩ |
    ⟨_, _, _, _, _, _, hξeq, _, _⟩ |
    ⟨_, _, _, hξeq, _, _⟩ |
    ⟨ζ, ξ'', _, hζ2, h1ξ'', hξ''2, _, hξeq, hΦlt, _⟩ |
    ⟨ζ, ξ', ρ, hζ2, hξ'lim, hξ'2, hρlt, hρ_cases, hηeq, hξeq, hΦeq⟩
  · have hη' : sec4Phi η y = ω₁ ^ ξ₀ * ξ₁ + y := by rw [hΦeq]
    obtain ⟨hω1', hxi', hphi'⟩ := sec4Xi_sec4Phi_add_mul_aux h1ξ₀ h1ξ₁ hξ₁lt hy_lim
      ((hξeq ▸ hy_lt).trans hξ₂lt) hη'
    exact ⟨hη'_lim, hω1', hη'_lt, hxi', fun ξ _ _ ↦ by rw [hphi', hΦeq]⟩
  · have hη' : sec4Phi η y = ω₁ ^ ξ₀ * ξ₁' + y := by rw [hΦeq]
    obtain ⟨hω1', hxi', hphi'⟩ := sec4Xi_sec4Phi_add_mul_aux h1ξ₀ h1ξ₁'
      ((lt_add_one ξ₁').trans hξ₁'lt) hy_lim (hξeq ▸ hy_lt) hη'
    exact ⟨hη'_lim, hω1', hη'_lt, hxi', fun ξ _ _ ↦ by rw [hphi', hΦeq]⟩
  · have hη' : sec4Phi η y = ω₁ ^ ξ₀ * y := by rw [hΦeq]
    obtain ⟨hω1', hxi', hphi'⟩ := sec4Xi_sec4Phi_mul_aux h1ξ₀ hy_lim
      ((hξeq ▸ hy_lt).trans hξ₁lt) hη'
    exact ⟨hη'_lim, hω1', hη'_lt, hxi', fun ξ _ _ ↦ by rw [hphi', hΦeq]⟩
  · have hη' : sec4Phi η y = ω₁ ^ ξ'' * y := by rw [hΦeq]
    obtain ⟨hω1', hxi', hphi'⟩ := sec4Xi_sec4Phi_mul_aux h1ξ'' hy_lim (hξeq ▸ hy_lt) hη'
    exact ⟨hη'_lim, hω1', hη'_lt, hxi', fun ξ _ _ ↦ by rw [hphi', hΦeq]⟩
  · exact absurd (omega0_le_of_isSuccLimit hy_lim) (hξeq ▸ hy_lt).not_ge
  · exact absurd (omega0_le_of_isSuccLimit hy_lim) (hξeq ▸ hy_lt).not_ge
  · have hy_lt_ζ : y < ζ := hξeq ▸ hy_lt
    have hy2 : y < ω_ 2 := hy_lt_ζ.trans hζ2
    set δ := sec4F ζ ξ'' + 1
    have hη'_eq : sec4Phi η y = sec4F y δ := hΦlt y hy_lt_ζ
    have hζ_le : ζ ≤ ω_ 2 + 1 := hζ2.le.trans (le_of_lt (lt_add_one (ω_ 2)))
    have hnorm_ζ := sec4F_isNormalClass hζ_le
    have hnorm_y := sec4F_isNormalClass (hy2.le.trans (le_of_lt (lt_add_one (ω_ 2))))
    have hξ''_lt : ξ'' < ω_ 2 := (lt_add_one ξ'').trans hξ''2
    have hδ1 : 1 ≤ δ := le_add_self
    have hδ2 : δ < ω_ 2 := (isSuccLimit_omega 2).add_one_lt (hnorm_ζ.lt h1ξ'' hξ''_lt)
    have h1δ : 1 < δ := (lt_add_one _).trans_le' (hnorm_ζ.one_le h1ξ'' hξ''_lt)
    have hω1_lt : ω₁ < sec4Phi η y := by
      rw [hη'_eq]
      have hm := sec4F_mem_segVal_zero_of_mem hζ_le ⟨ξ'', ⟨h1ξ'', hξ''_lt⟩, rfl⟩
      obtain ⟨x, hx1, _, hxeq⟩ := mem_segVal_iff.1 hm
      have hω1_le : ω₁ ≤ sec4F ζ ξ'' := by
        rw [← hxeq, sec4F_zero]
        simpa using (isNormal_opow h1ω1).monotone hx1
      exact hω1_le.trans_lt ((lt_add_one _).trans_le (hnorm_y.le_apply hδ1 hδ2))
    have hnot1 : sec4F y δ ∉ segVal (ω_ 2) (sec4F (y + 1)) := by
      intro hmem
      have hfp : sec4F y (sec4F y δ) = sec4F y δ := ((sec4F_apply_eq_self_iff hy2.le).2 hmem).2.2
      have hico := hnorm_y.mapsTo hδ1 hδ2
      have hinj : δ = sec4F y δ := (hnorm_y.eq_iff hδ1 hδ2 hico.1 hico.2).1 hfp.symm
      have hlim_δ : IsSuccLimit (sec4F ζ ξ'' + 1) := by
        rw [hη'_eq, ← hinj] at hη'_lim
        exact hη'_lim
      rw [← succ_eq_add_one] at hlim_δ
      exact not_isSuccLimit_succ _ hlim_δ
    obtain ⟨hlast', harg'⟩ := sec4LastIndex_eq_of_one_lt_arg hy2.le h1δ hδ2 hnot1
    rw [← hη'_eq] at hlast' harg'
    have h0' : sec4Phi η y ∈ segVal (ω_ 2) (sec4F 0) :=
      sec4F_mem_segVal_zero_of_mem (hy2.le.trans (le_of_lt (lt_add_one (ω_ 2))))
        ⟨δ, ⟨hδ1, hδ2⟩, hη'_eq.symm⟩
    have hnot_succ : ¬ ∃ a, y = a + 1 := fun ⟨a, ha⟩ ↦
      not_isSuccLimit_succ a (succ_eq_add_one a ▸ ha ▸ hy_lim)
    have hnot_lim_δ : ¬ IsSuccLimit δ := by
      intro hl
      dsimp only [δ] at hl
      rw [← succ_eq_add_one] at hl
      exact not_isSuccLimit_succ _ hl
    have hξ'_eq : sec4Xi (sec4Phi η y) = y := by
      rw [sec4Xi]; dsimp
      rw [if_true' h0', hlast', harg', if_false' hnot_lim_δ,
        if_false' hy_lim.ne_zero,
        if_false' (not_or.2 ⟨hy2.ne, fun heq ↦ hnot_succ ⟨ω_ 2, heq⟩⟩),
        if_false' hnot_succ]
    refine ⟨hη'_lim, hω1_lt, hη'_lt, hξ'_eq, fun ξ _ hξy ↦ ?_⟩
    have hfp_y : sec4F y (sec4F ζ ξ'') = sec4F ζ ξ'' := sec4F_fp_of_lt hy_lt_ζ hζ2 h1ξ'' hξ''_lt
    have hΦ'_eq : sec4Phi (sec4Phi η y) ξ = sec4F ξ (sec4F y (sec4F ζ ξ'') + 1) := by
      rw [sec4Phi]; dsimp
      rw [if_true' h0', hlast', harg', if_false' hnot_lim_δ,
        if_false' hy_lim.ne_zero, if_false' hy2.ne,
        if_false' (fun heq ↦ hnot_succ ⟨ω_ 2, heq⟩),
        if_false' hnot_succ, if_true' hξy, ordPred_add_one]
    rw [hΦ'_eq, hfp_y, hΦlt ξ (hξy.trans hy_lt_ζ)]
  · have hy_lt' : y < ξ' - ρ := hξeq ▸ hy_lt
    have hsum_lt : ρ + y < ξ' := by
      calc ρ + y < ρ + (ξ' - ρ) := (isNormal_add_right ρ).strictMono hy_lt'
        _ = ξ' := Ordinal.add_sub_cancel_of_le hρlt.le
    have hsum_lt2 : ρ + y < ω_ 2 := hsum_lt.trans hξ'2
    have h1_sum : 1 ≤ ρ + y := h1y.trans le_add_self
    have h1_lt_sum : 1 < ρ + y :=
      (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hy_lim)).trans_le le_add_self
    have hη'_eq : sec4Phi η y = sec4F ζ (ρ + y) := by rw [hΦeq]
    have hζ_le : ζ ≤ ω_ 2 + 1 := hζ2.trans (le_of_lt (lt_add_one (ω_ 2)))
    have hnorm_ζ := sec4F_isNormalClass hζ_le
    have h1ξ' : 1 < ξ' := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hξ'lim)
    have hω1_lt : ω₁ < sec4Phi η y := by
      rw [hη'_eq]
      have h0_1 : sec4F ζ 1 ∈ segVal (ω_ 2) (sec4F 0) :=
        sec4F_mem_segVal_zero_of_mem hζ_le ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
      obtain ⟨x, hx1, _, hxeq⟩ := mem_segVal_iff.1 h0_1
      have hω1_le : ω₁ ≤ sec4F ζ 1 := by
        rw [← hxeq, sec4F_zero]
        simpa using (isNormal_opow h1ω1).monotone hx1
      exact hω1_le.trans_lt (hnorm_ζ.strictMonoOn le_rfl h1_lt_sum hsum_lt2)
    have hnot1 : sec4F ζ (ρ + y) ∉ segVal (ω_ 2) (sec4F (ζ + 1)) := by
      intro hmem
      have hfp : sec4F ζ (sec4F ζ (ρ + y)) = sec4F ζ (ρ + y) :=
        ((sec4F_apply_eq_self_iff hζ2).2 hmem).2.2
      have hico := hnorm_ζ.mapsTo h1_sum hsum_lt2
      have hinj : ρ + y = sec4F ζ (ρ + y) :=
        (hnorm_ζ.eq_iff h1_sum hsum_lt2 hico.1 hico.2).1 hfp.symm
      have hmem_sum : ρ + y ∈ segVal (ω_ 2) (sec4F (ζ + 1)) := by
        rw [hinj]; exact hmem
      obtain ⟨ν, hν1, hν2, hνeq⟩ := mem_segVal_iff.1 hmem_sum
      have hnorm1 := sec4F_isNormalClass (by gcongr : ζ + 1 ≤ ω_ 2 + 1)
      rcases hρ_cases with ⟨hlt1, rfl⟩ | ⟨μ, hμ1, hμ2, rfl, _, hμ1gt⟩
      · have hle_f1 : sec4F (ζ + 1) 1 ≤ y := by
          simpa [hνeq] using hnorm1.monotoneOn le_rfl hν1 hν2
        have hle_y_η : y ≤ η := by
          rw [zero_add] at hsum_lt
          exact hsum_lt.le.trans (hηeq ▸ hnorm_ζ.le_apply h1ξ'.le hξ'2)
        exact (hle_f1.trans hle_y_η).not_gt hlt1
      · have hμ1_2 : μ + 1 < ω_ 2 := (isSuccLimit_omega 2).add_one_lt hμ2
        have hlt_ν : μ < ν := (hnorm1.lt_iff hμ1 hμ2 hν1 hν2).1
          (hνeq ▸ lt_add_of_pos_right _ hy_lim.bot_lt)
        have hle1 : sec4F (ζ + 1) (μ + 1) ≤ sec4F (ζ + 1) μ + y := by
          calc sec4F (ζ + 1) (μ + 1) ≤ sec4F (ζ + 1) ν :=
              hnorm1.monotoneOn (hμ1.trans le_self_add) (add_one_le_of_lt hlt_ν) hν2
            _ = sec4F (ζ + 1) μ + y := hνeq
        have hfp1 : sec4F ζ (sec4F (ζ + 1) (μ + 1)) = sec4F (ζ + 1) (μ + 1) :=
          ((sec4F_apply_eq_self_iff hζ2).2
            ⟨μ + 1, ⟨hμ1.trans le_self_add, hμ1_2⟩, rfl⟩).2.2
        have h12 := hnorm1.mapsTo (hμ1.trans le_self_add) hμ1_2
        have hlt_ξ' : ξ' < sec4F (ζ + 1) (μ + 1) := by
          refine (hnorm_ζ.lt_iff h1ξ'.le hξ'2 h12.1 h12.2).1 ?_
          rw [← hηeq, hfp1]
          exact hμ1gt
        exact (hle1.trans_lt (hsum_lt.trans hlt_ξ')).false
    obtain ⟨hlast', harg'⟩ := sec4LastIndex_eq_of_one_lt_arg hζ2 h1_lt_sum hsum_lt2 hnot1
    rw [← hη'_eq] at hlast' harg'
    have h0 : η ∈ segVal (ω_ 2) (sec4F 0) :=
      sec4F_mem_segVal_zero_of_mem hζ_le ⟨ξ', ⟨h1ξ'.le, hξ'2⟩, hηeq.symm⟩
    have h0' : sec4Phi η y ∈ segVal (ω_ 2) (sec4F 0) :=
      sec4F_mem_segVal_zero_of_mem hζ_le ⟨ρ + y, ⟨h1_sum, hsum_lt2⟩, hη'_eq.symm⟩
    obtain ⟨hlast, _, hρ_eq⟩ := sec4_lastIndex_arg_rho_of_gap hζ2 h1ξ' hξ'2 hηeq hρ_cases
    have hρ'_eq : sec4Rho (sec4Phi η y) = ρ := by
      rw [← hρ_eq]
      refine sec4Rho_eq_of_lt h0 (hlast ▸ hζ2) (hlast' ▸ hlast.symm) ?_ hη'_lt
      rcases hρ_cases with ⟨_, rfl⟩ | ⟨μ, hμ1, hμ2, rfl, _, _⟩
      · exact Or.inl hρ_eq
      · refine Or.inr ?_
        have hfp_ρ : sec4F ζ (sec4F (ζ + 1) μ) = sec4F (ζ + 1) μ :=
          ((sec4F_apply_eq_self_iff hζ2).2 ⟨μ, ⟨hμ1, hμ2⟩, rfl⟩).2.2
        have hico_ρ := (sec4F_isNormalClass (by gcongr : ζ + 1 ≤ ω_ 2 + 1)).mapsTo hμ1 hμ2
        rw [hρ_eq, hη'_eq]
        conv_lhs => rw [← hfp_ρ]
        exact hnorm_ζ.strictMonoOn hico_ρ.1 (lt_add_of_pos_right _ hy_lim.bot_lt) hsum_lt2
    have hsum_lim : IsSuccLimit (ρ + y) := isSuccLimit_add ρ hy_lim
    have hξ'_eq : sec4Xi (sec4Phi η y) = y := by
      rw [sec4Xi]; dsimp
      rw [if_true' h0', harg', if_true' hsum_lim, hρ'_eq, Ordinal.add_sub_cancel]
    refine ⟨hη'_lim, hω1_lt, hη'_lt, hξ'_eq, fun ξ _ _ ↦ ?_⟩
    rw [sec4Phi]; dsimp
    rw [if_true' h0', hlast', harg', if_true' hsum_lim, hρ'_eq, hΦeq]

/-! ### §4.2 Step 3: `sec4Len`, `sec4Seq`, convergence, and Property (2)(a) -/

private noncomputable def sec4Pair :
    Ordinal.{0} → Ordinal.{0} × (Ordinal.{0} → Ordinal.{0}) := by
  classical
  exact WellFoundedLT.fix fun η rec ↦
    if η ≤ ω₁ then (η, fun x ↦ 1 + x)
    else if hlt : sec4Xi η < η then
      let p := rec (sec4Xi η) hlt
      (p.1, fun x ↦ sec4Phi η (p.2 x))
    else (0, fun _ ↦ 0)

/-- Step-3 sequence length `τ_η ≤ ω₁` for limit `η ≤ sec4F (ω_ 2 + 1) 1` (§4.2.3). -/
noncomputable def sec4Len (η : Ordinal.{0}) : Ordinal.{0} :=
  (sec4Pair η).1

/-- Step-3 distinguished ascending sequence `η_x` (`x < sec4Len η`) converging to limit
`η ≤ sec4F (ω_ 2 + 1) 1` (§4.2.3). -/
noncomputable def sec4Seq (η x : Ordinal.{0}) : Ordinal.{0} :=
  (sec4Pair η).2 x

/-- Evaluation of `sec4Len` for `η ≤ ω₁`: `sec4Len η = η`. -/
lemma sec4Len_of_le_omega1 {η : Ordinal.{0}} (hη : η ≤ ω₁) : sec4Len η = η := by
  classical
  rw [sec4Len, sec4Pair, WellFoundedLT.fix_eq]
  split_ifs
  rfl

/-- Evaluation of `sec4Seq` for `η ≤ ω₁`: `sec4Seq η x = 1 + x`. -/
lemma sec4Seq_of_le_omega1 {η : Ordinal.{0}} (hη : η ≤ ω₁) (x : Ordinal.{0}) :
    sec4Seq η x = 1 + x := by
  classical
  rw [sec4Seq, sec4Pair, WellFoundedLT.fix_eq]
  split_ifs
  rfl

/-- Evaluation of `sec4Len` for limit `η` with `ω₁ < η ≤ sec4F (ω_ 2 + 1) 1`:
`sec4Len η = sec4Len (sec4Xi η)`. -/
lemma sec4Len_of_omega1_lt {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) : sec4Len η = sec4Len (sec4Xi η) := by
  classical
  have hlt : sec4Xi η < η := sec4Xi_lt hlim hω1 hle
  conv_lhs => rw [sec4Len, sec4Pair, WellFoundedLT.fix_eq]
  dsimp
  split_ifs
  · exact absurd ‹_› hω1.not_ge
  · rfl

/-- Evaluation of `sec4Seq` for limit `η` with `ω₁ < η ≤ sec4F (ω_ 2 + 1) 1`:
`sec4Seq η x = sec4Phi η (sec4Seq (sec4Xi η) x)`. -/
lemma sec4Seq_of_omega1_lt {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (x : Ordinal.{0}) :
    sec4Seq η x = sec4Phi η (sec4Seq (sec4Xi η) x) := by
  classical
  have hlt : sec4Xi η < η := sec4Xi_lt hlim hω1 hle
  conv_lhs => rw [sec4Seq, sec4Pair, WellFoundedLT.fix_eq]
  dsimp
  split_ifs
  · exact absurd ‹_› hω1.not_ge
  · rfl

/-- When `sec4Xi η = ω`, `sec4Len η = ω`. -/
lemma sec4Len_eq_omega_of_xi {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hxi : sec4Xi η = ω) : sec4Len η = ω := by
  rw [sec4Len_of_omega1_lt hlim hω1 hle, hxi, sec4Len_of_le_omega1 omega_lt_omega1.le]

/-- When `sec4Xi η = ω`, `sec4Seq η n = sec4Phi η (n + 1)` for all `n : ℕ`. -/
lemma sec4Seq_of_xi_eq_omega {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hω1 : ω₁ < η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hxi : sec4Xi η = ω) (n : ℕ) :
    sec4Seq η (n : Ordinal.{0}) = sec4Phi η ((n + 1 : ℕ) : Ordinal.{0}) := by
  rw [sec4Seq_of_omega1_lt hlim hω1 hle, hxi, sec4Seq_of_le_omega1 omega_lt_omega1.le]
  congr 1
  rw [show (1 : Ordinal.{0}) = ((1 : ℕ) : Ordinal.{0}) from Nat.cast_one.symm, ← Nat.cast_add,
    Nat.add_comm]

private lemma omega1_le_sec4F_top : (ω₁ : Ordinal.{0}) ≤ sec4F (ω_ 2 + 1) 1 := by
  have hmem : sec4F (ω_ 2 + 1) 1 ∈ segVal (ω_ 2) (sec4F 0) :=
    sec4F_mem_segVal_zero_of_mem le_rfl ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
  obtain ⟨x, hx1, _, hxeq⟩ := mem_segVal_iff.1 hmem
  rw [← hxeq, sec4F_zero]
  simpa using (isNormal_opow (one_lt_omega_of_ord 1)).monotone hx1

private lemma sec4Seq_props :
    ∀ η ≤ sec4F (ω_ 2 + 1) 1, IsSuccLimit η →
      0 < sec4Len η ∧
      sec4Len η ≤ ω₁ ∧
      IsSuccLimit (sec4Len η) ∧
      sec4Len η ≤ η ∧
      (∀ x < sec4Len η, 1 ≤ sec4Seq η x) ∧
      (∀ ⦃a b⦄, a < b → b < sec4Len η → sec4Seq η a < sec4Seq η b) ∧
      (∀ x < sec4Len η, sec4Seq η x < η) ∧
      (⨆ x : Set.Iio (sec4Len η), sec4Seq η x.1 = η) ∧
      (∀ ⦃μ⦄, IsSuccLimit μ → μ < sec4Len η →
        IsSuccLimit (sec4Seq η μ) ∧ sec4Seq η μ ≤ sec4F (ω_ 2 + 1) 1 ∧
        sec4Len (sec4Seq η μ) = μ ∧ ∀ x < μ, sec4Seq (sec4Seq η μ) x = sec4Seq η x) := by
  intro η hle hlim
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    rcases le_or_gt η ω₁ with hω1 | hω1
    · have hsup : (⨆ x : Set.Iio η, 1 + x.1) = η := by
        refine le_antisymm (Ordinal.iSup_le fun x ↦ (one_add_lt_of_isSuccLimit hlim x.2).le) ?_
        refine le_of_forall_lt fun y hy ↦ ?_
        exact (lt_add_one y).trans_le ((le_add_self : y + 1 ≤ 1 + (y + 1)).trans
          (Ordinal.le_iSup (fun x : Set.Iio η ↦ 1 + x.1) ⟨y + 1, hlim.add_one_lt hy⟩))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun μ hμ hμη ↦ ?_⟩
      · rw [sec4Len_of_le_omega1 hω1]; exact hlim.bot_lt
      · rw [sec4Len_of_le_omega1 hω1]; exact hω1
      · rw [sec4Len_of_le_omega1 hω1]; exact hlim
      · rw [sec4Len_of_le_omega1 hω1]
      · intro x _
        rw [sec4Seq_of_le_omega1 hω1]; exact le_self_add
      · intro a b hab _
        rw [sec4Seq_of_le_omega1 hω1, sec4Seq_of_le_omega1 hω1]
        exact (isNormal_add_right 1).strictMono hab
      · intro x hx
        rw [sec4Len_of_le_omega1 hω1] at hx
        rw [sec4Seq_of_le_omega1 hω1]
        exact one_add_lt_of_isSuccLimit hlim hx
      · rw [sec4Len_of_le_omega1 hω1]
        simpa only [sec4Seq_of_le_omega1 hω1] using hsup
      · rw [sec4Len_of_le_omega1 hω1] at hμη
        have hseq_eq : sec4Seq η μ = μ := by
          rw [sec4Seq_of_le_omega1 hω1]
          exact one_add_of_omega0_le (omega0_le_of_isSuccLimit hμ)
        rw [hseq_eq]
        have hμ_le : μ ≤ ω₁ := hμη.le.trans hω1
        refine ⟨hμ, hμ_le.trans omega1_le_sec4F_top, sec4Len_of_le_omega1 hμ_le, fun x _ ↦ ?_⟩
        rw [sec4Seq_of_le_omega1 hμ_le, sec4Seq_of_le_omega1 hω1]
    · set ξ := sec4Xi η
      have hξ_lim : IsSuccLimit ξ := isSuccLimit_sec4Xi hlim hω1 hle
      have hξ_lt : ξ < η := sec4Xi_lt hlim hω1 hle
      have hξ_le : ξ ≤ sec4F (ω_ 2 + 1) 1 := hξ_lt.le.trans hle
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8, ih9⟩ := ih ξ hξ_lt hξ_le hξ_lim
      have hnorm := sec4Phi_isNormal_seg hlim hω1 hle
      have hlen_eq : sec4Len η = sec4Len ξ := sec4Len_of_omega1_lt hlim hω1 hle
      have hseq_eq : ∀ x, sec4Seq η x = sec4Phi η (sec4Seq ξ x) :=
        sec4Seq_of_omega1_lt hlim hω1 hle
      refine ⟨hlen_eq ▸ ih1, hlen_eq ▸ ih2, hlen_eq ▸ ih3,
        hlen_eq ▸ (ih4.trans hξ_lt.le), ?_, ?_, ?_, ?_, fun μ hμ hμη ↦ ?_⟩
      · intro x hx
        rw [hlen_eq] at hx
        rw [hseq_eq]
        have hlt_gt := hnorm.2.1 (sec4Seq ξ x) (ih5 x hx) (ih7 x hx).le
        exact (ih5 x hx).trans hlt_gt.le
      · intro a b hab hb
        rw [hlen_eq] at hb
        rw [hseq_eq, hseq_eq]
        exact hnorm.2.2.1 (ih5 a (hab.trans hb)) (ih6 hab hb) (ih7 b hb).le
      · intro x hx
        rw [hlen_eq] at hx
        rw [hseq_eq]
        conv_rhs => rw [← hnorm.1]
        exact hnorm.2.2.1 (ih5 x hx) (ih7 x hx) le_rfl
      · rw [hlen_eq]
        have hcs := sec4Phi_apply_iSup hlim hω1 hle ih3 (ih5 0 ih1) ih6 ih8.le
        have hlhs : sec4Phi η (⨆ x : Set.Iio (sec4Len ξ), sec4Seq ξ x.1) = η := by
          rw [ih8, hnorm.1]
        have hsup_eq : (⨆ x : Set.Iio (sec4Len ξ), sec4Seq η x.1) = η := by
          rw [iSup_congr fun (x : Set.Iio (sec4Len ξ)) ↦ hseq_eq x.1, ← hcs.1, hlhs]
        exact hsup_eq
      · rw [hlen_eq] at hμη
        obtain ⟨hy_lim, _, hy_len, hy_seq⟩ := ih9 hμ hμη
        have hy_lt : sec4Seq ξ μ < ξ := ih7 μ hμη
        obtain ⟨hη'_lim, hω1', hη'_lt, hxi', hphi'⟩ :=
          sec4Xi_sec4Phi_of_isSuccLimit hlim hω1 hle hy_lim hy_lt
        have hη'_le : sec4Phi η (sec4Seq ξ μ) ≤ sec4F (ω_ 2 + 1) 1 := hη'_lt.le.trans hle
        rw [hseq_eq μ]
        refine ⟨hη'_lim, hη'_le, ?_, fun x hx ↦ ?_⟩
        · rw [sec4Len_of_omega1_lt hη'_lim hω1' hη'_le, hxi', hy_len]
        · rw [sec4Seq_of_omega1_lt hη'_lim hω1' hη'_le, hxi', hy_seq x hx, hseq_eq x]
          exact hphi' (sec4Seq ξ x) (ih5 x (hx.trans hμη)) (ih6 hx hμη)

/-- `0 < sec4Len η` for every limit `η ≤ sec4F (ω_ 2 + 1) 1`. -/
lemma sec4Len_pos {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hle : η ≤ sec4F (ω_ 2 + 1) 1) :
    0 < sec4Len η :=
  (sec4Seq_props η hle hlim).1

/-- `sec4Len η ≤ ω₁` for every limit `η ≤ sec4F (ω_ 2 + 1) 1`. -/
lemma sec4Len_le_omega1 {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) : sec4Len η ≤ ω₁ :=
  (sec4Seq_props η hle hlim).2.1

/-- `sec4Len η` is a limit ordinal for every limit `η ≤ sec4F (ω_ 2 + 1) 1`. -/
lemma isSuccLimit_sec4Len {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) : IsSuccLimit (sec4Len η) :=
  (sec4Seq_props η hle hlim).2.2.1

/-- `sec4Len η ≤ η` for every limit `η ≤ sec4F (ω_ 2 + 1) 1`. -/
lemma sec4Len_le_self {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) : sec4Len η ≤ η :=
  (sec4Seq_props η hle hlim).2.2.2.1

/-- Every term `sec4Seq η x` (`x < sec4Len η`) satisfies `1 ≤ sec4Seq η x` and `0 < sec4Seq η x`.
-/
lemma one_le_sec4Seq {η x : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hx : x < sec4Len η) : 1 ≤ sec4Seq η x :=
  (sec4Seq_props η hle hlim).2.2.2.2.1 x hx

/-- Every term `sec4Seq η x` (`x < sec4Len η`) is positive (`0 < sec4Seq η x`). -/
lemma sec4Seq_pos {η x : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hx : x < sec4Len η) : 0 < sec4Seq η x :=
  zero_lt_one.trans_le (one_le_sec4Seq hlim hle hx)

/-- Strict monotonicity of `sec4Seq η` on `[0, sec4Len η)`. -/
lemma sec4Seq_strictMono {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) ⦃a b : Ordinal.{0}⦄ (hab : a < b)
    (hb : b < sec4Len η) : sec4Seq η a < sec4Seq η b :=
  (sec4Seq_props η hle hlim).2.2.2.2.2.1 hab hb

/-- Every term `sec4Seq η x` (`x < sec4Len η`) satisfies `2 ≤ sec4Seq η 1` at `x = 1`. -/
lemma two_le_sec4Seq_one {η : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) : 2 ≤ sec4Seq η 1 := by
  have h1 : (1 : Ordinal.{0}) < sec4Len η :=
    one_lt_omega0.trans_le (omega0_le_of_isSuccLimit (isSuccLimit_sec4Len hlim hle))
  have h0 : 1 ≤ sec4Seq η 0 := one_le_sec4Seq hlim hle (sec4Len_pos hlim hle)
  have hlt : sec4Seq η 0 < sec4Seq η 1 := sec4Seq_strictMono hlim hle zero_lt_one h1
  rw [← one_add_one_eq_two, add_one_le_iff]
  exact h0.trans_lt hlt

/-- Every term `sec4Seq η x` (`x < sec4Len η`) lies strictly below `η`. -/
lemma sec4Seq_lt {η x : Ordinal.{0}} (hlim : IsSuccLimit η) (hle : η ≤ sec4F (ω_ 2 + 1) 1)
    (hx : x < sec4Len η) : sec4Seq η x < η :=
  (sec4Seq_props η hle hlim).2.2.2.2.2.2.1 x hx

/-- Limit convergence `⨆ x < sec4Len η, sec4Seq η x = η`. -/
theorem sec4Seq_iSup {η : Ordinal.{0}} (hlim : IsSuccLimit η) (hle : η ≤ sec4F (ω_ 2 + 1) 1) :
    ⨆ x : Set.Iio (sec4Len η), sec4Seq η x.1 = η :=
  (sec4Seq_props η hle hlim).2.2.2.2.2.2.2.1

/-- At any limit index `μ < sec4Len η`, `sec4Seq η μ` is a limit ordinal
`≤ sec4F (ω_ 2 + 1) 1`. -/
lemma isSuccLimit_sec4Seq_of_limit {η μ : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hμ : IsSuccLimit μ) (hμη : μ < sec4Len η) :
    IsSuccLimit (sec4Seq η μ) ∧ sec4Seq η μ ≤ sec4F (ω_ 2 + 1) 1 :=
  ⟨((sec4Seq_props η hle hlim).2.2.2.2.2.2.2.2 hμ hμη).1,
    ((sec4Seq_props η hle hlim).2.2.2.2.2.2.2.2 hμ hμη).2.1⟩

/-- Initial-segment coherence Property (2)(a) (`main.tex:993–995, 1030–1056`): for any limit
`μ < sec4Len η`, `sec4Len (sec4Seq η μ) = μ` and `sec4Seq (sec4Seq η μ) x = sec4Seq η x` for all
`x < μ`. -/
theorem sec4_seq_init_seg {η μ : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hμ : IsSuccLimit μ) (hμη : μ < sec4Len η) :
    sec4Len (sec4Seq η μ) = μ ∧ ∀ x < μ, sec4Seq (sec4Seq η μ) x = sec4Seq η x :=
  ⟨((sec4Seq_props η hle hlim).2.2.2.2.2.2.2.2 hμ hμη).2.2.1,
    ((sec4Seq_props η hle hlim).2.2.2.2.2.2.2.2 hμ hμη).2.2.2⟩

/-- Continuity of `sec4Seq η` at limit indices `μ < sec4Len η`:
`sec4Seq η μ = ⨆ x : Set.Iio μ, sec4Seq η x.1`. -/
theorem sec4Seq_limit_eq {η μ : Ordinal.{0}} (hlim : IsSuccLimit η)
    (hle : η ≤ sec4F (ω_ 2 + 1) 1) (hμ : IsSuccLimit μ) (hμη : μ < sec4Len η) :
    sec4Seq η μ = ⨆ x : Set.Iio μ, sec4Seq η x.1 := by
  obtain ⟨hμ_lim, hμ_le⟩ := isSuccLimit_sec4Seq_of_limit hlim hle hμ hμη
  obtain ⟨hlen_eq, hseq_eq⟩ := sec4_seq_init_seg hlim hle hμ hμη
  have hsup := (sec4Seq_iSup hμ_lim hμ_le).symm
  rw [hlen_eq] at hsup
  exact hsup.trans (iSup_congr fun x ↦ hseq_eq x.1 x.2)

end Papers.arxiv_1903_04609
