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

public import Papers.arxiv_1903_04609.BachmannProp4

/-!
# Bachmann's Distinguished Sequences up to `H(1)` and Comparison with Veblen (§4.4)

This module formalizes the §4.4 distinguished-sequence theorem up to `H(1)` and the comparison
with Veblen's bound `E(1)` in Heinz Bachmann (1950), `arXiv:1903.04609`:

- Existence and uniqueness of the maximal hierarchy index `sec4MaxIdx y ≤ sec4F ω₁ 1`
  (`sec4MaxIdx_spec`) and construction of distinguished ascending `ω`-sequences `sec4DistSeq y`
  for limit ordinals `y < bachmannH1 := sec4VeblenPhi (sec4F ω₁ 1 + 1) 1` (`sec4_distSeq_valid`).
- Comparison of `bachmannH1` with Veblen's bound `veblenE1 := veblenPhi (ω₁ ^ ω₁ + 1) 1`
  (`sec4_H1_gt_chain`, `sec4_H1_lt_top`) and counterexample `erratum_sec4_E1_eq_F0_sq` refuting
  the literal misprint `ϕ_{F_0^2(1)}(1) = E(1)`.

## Main declarations

- `bachmannH1`, `veblenE1`: Bachmann's limit `H(1)` and Veblen's limit `E(1)`.
- `sec4MaxIdx`, `sec4MaxIdx_spec`, `exists_sec4MaxIdx`: maximal `𝔉₁`-index below `H(1)`.
- `sec4DistSeq`, `sec4_distSeq_valid`: distinguished `ω`-sequences up to `H(1)`.
- `sec4_E1_eq_F0_omega1`, `sec4_H1_eq`, `sec4_F_omega1_phi_eq_F2`, `sec4_H1_gt_chain`,
  `sec4_H1_lt_top`, `erratum_sec4_E1_eq_F0_sq`: comparison between `H(1)` and `E(1)`.

## Source correspondence

Corresponds to `main.tex`, §4.4 (lines 1310–1485).

## Formalization notes

- §4.4 (`main.tex:1313, 1427, 1477`): line 1313 writes `F_{\Omega^{(1)}+1}` while Remark 2 and
  lines 1426–1484 build distinguished sequences on the initial segment up to
  `H(1) = ϕ_{F_Ω(1)+1}(1)`; line 1427 prints `H(1) = ϕ_{F_Ω(1)}(1)` for `ϕ_{F_Ω(1)+1}(1)` and
  line 1477 omits `(1)` in `ϕ_{F_Ω(1)+1}`.
- §4.4 (`main.tex:1344, 1381, 1390, 1398–1400, 1459–1464`): typographical slips (`τ_ξ` for
  `τ_{ξ_η}`, `ξ_η = Ω` / `F_{ξ_η(1)}(1)` for `ζ < Ω` / `F_ζ(1)`, `ρ + ξ_η` for `ρ + \tilde{ξ}_η`,
  `F_{ζ_1}(μ+1)` for `F_{ζ+1}(μ+1)`, `\tilde{ξ}` for `\tilde{ξ}_η`, and `Vϕ_{η+1}` for
  `Vϕ_{\tilde{η}+1}`).
- §4.4 (`main.tex:1484`): prints `ϕ_{F_0^2(1)}(1) = E(1)` instead of `ϕ_{F_0^2(1)+1}(1) = E(1)`
  (`erratum_sec4_E1_eq_F0_sq`).
-/

public section

namespace Papers.arxiv_1903_04609

open Cardinal Order Ordinal Set
open scoped Ordinal

/-! ### Private ordinal and supremum conveniences -/

private lemma one_lt_omega1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
private lemma isSuccLimit_omega1 : IsSuccLimit (ω₁ : Ordinal.{0}) := isSuccLimit_omega 1
private lemma omega1_pos : (0 : Ordinal.{0}) < ω₁ := zero_lt_one.trans one_lt_omega1

private lemma not_isSuccLimit_of_add_one {a b : Ordinal.{0}} (h : a = b + 1) : ¬ IsSuccLimit a :=
  h ▸ succ_eq_add_one b ▸ not_isSuccLimit_succ b

private lemma exists_add_one_of_not_isSuccLimit {o : Ordinal.{0}} (hpos : 1 ≤ o)
    (hnlim : ¬ IsSuccLimit o) : ∃ o', o = o' + 1 := by
  rcases zero_or_succ_or_isSuccLimit o with rfl | ⟨o', rfl⟩ | hlim
  · exact absurd hpos (by simp)
  · exact ⟨o', succ_eq_add_one o'⟩
  · exact absurd hlim hnlim

private noncomputable def predOrd (o : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : ∃ o', o = o' + 1 then h.choose else 0

private lemma predOrd_add_one {o : Ordinal.{0}} (hpos : 1 ≤ o) (hnlim : ¬ IsSuccLimit o) :
    predOrd o + 1 = o := by
  classical
  obtain ⟨w, hw⟩ := exists_add_one_of_not_isSuccLimit hpos hnlim
  have hex : ∃ o', o = o' + 1 := ⟨w, hw⟩
  rw [predOrd, dite_eq_left hex]
  exact hex.choose_spec.symm

private lemma predOrd_lt {o : Ordinal.{0}} (hpos : 1 ≤ o) (hnlim : ¬ IsSuccLimit o) :
    predOrd o < o := by
  have h := predOrd_add_one hpos hnlim
  conv_rhs => rw [← h]
  exact lt_add_one (predOrd o)

private lemma isSuccLimit_of_add_eq {a r : Ordinal.{0}} (hr : r ≠ 0) (h : IsSuccLimit (a + r)) :
    IsSuccLimit r := by
  rcases zero_or_succ_or_isSuccLimit r with rfl | ⟨w, rfl⟩ | hw
  · exact absurd rfl hr
  · rw [succ_eq_add_one, ← add_assoc, ← succ_eq_add_one] at h
    exact absurd h (not_isSuccLimit_succ _)
  · exact hw

private lemma iSup_one_add_nat : (⨆ n : ℕ, (1 : Ordinal.{0}) + n) = ω := by
  refine le_antisymm (Ordinal.iSup_le fun n ↦
    (isPrincipal_add_omega0 one_lt_omega0 (natCast_lt_omega0 n)).le)
    (le_of_forall_lt fun y hy ↦ ?_)
  obtain ⟨m, rfl⟩ := lt_omega0.1 hy
  exact (Nat.cast_lt.2 (Nat.lt_succ_self m)).trans_le
    (le_add_self.trans (Ordinal.le_iSup (fun n : ℕ ↦ (1 : Ordinal.{0}) + n) (m + 1)))

private lemma iSup_comp_of_iSup_eq {y lam : Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}}
    {σ : ℕ → Ordinal.{0}} (hf : StrictMono (fun x : Set.Iio lam ↦ f x.1))
    (hy : y = ⨆ x : Set.Iio lam, f x.1) (hσ : IsAscendingSeq lam σ) :
    StrictMono (fun n : ℕ ↦ f (σ n)) ∧ (⨆ n : ℕ, f (σ n)) = y := by
  have hsm : StrictMono (fun n : ℕ ↦ f (σ n)) := fun m n hmn ↦
    @hf ⟨σ m, hσ.lt m⟩ ⟨σ n, hσ.lt n⟩ (Subtype.mk_lt_mk.2 (hσ.1 hmn))
  refine ⟨hsm, le_antisymm ?_ ?_⟩
  · rw [hy]; exact Ordinal.iSup_le fun n ↦
      Ordinal.le_iSup (fun x : Set.Iio lam ↦ f x.1) ⟨σ n, hσ.lt n⟩
  · rw [hy]; refine Ordinal.iSup_le fun x ↦ ?_
    have hx : x.1 < ⨆ n, σ n := by rw [hσ.2]; exact x.2
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
    exact (@hf x ⟨σ n, hσ.lt n⟩ (Subtype.mk_lt_mk.2 hn)).le.trans
      (Ordinal.le_iSup (fun m : ℕ ↦ f (σ m)) n)

private lemma sec4F_omega1_one_lt_omega2 : sec4F ω₁ 1 < ω_ 2 :=
  sec4F_omega1_one_lt_top.trans ((sec4F_isNormalClass le_rfl).lt le_rfl (one_lt_omega_of_ord 2))

private lemma sec4F_omega1_one_add_one_le_top : sec4F ω₁ 1 + 1 ≤ sec4F (ω_ 2 + 1) 1 :=
  add_one_le_of_lt sec4F_omega1_one_lt_top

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

/-! ### Maximal `𝔉₁` Index and Distinguished Sequences up to `H(1)` -/

/-- Veblen's ordinal bound `E(1) = φ_{Ω^Ω + 1}(1)` (§3.3, §4.4). -/
noncomputable def veblenE1 : Ordinal.{0} :=
  veblenPhi (ω₁ ^ ω₁ + 1) 1

/-- Bachmann's ordinal bound `H(1) = ϕ_{F_Ω(1) + 1}(1)` (§4.4, `main.tex:1427, 1477`). -/
noncomputable def bachmannH1 : Ordinal.{0} :=
  sec4VeblenPhi (sec4F ω₁ 1 + 1) 1

private lemma bachmannH1_lt_omega1 : bachmannH1 < ω₁ :=
  (sec4VeblenPhi_normal sec4F_omega1_one_add_one_le_top).lt le_rfl one_lt_omega1

/-- Maximal `𝔉₁`-index `η ≤ sec4F ω₁ 1` such that `y ∈ segVal ω₁ (sec4VeblenPhi η)` (§4.4). -/
noncomputable def sec4MaxIdx (y : Ordinal.{0}) : Ordinal.{0} :=
  sSup {η : Ordinal.{0} | η ≤ sec4F ω₁ 1 ∧ y ∈ segVal ω₁ (sec4VeblenPhi η)}

/-- Every `y ∈ segVal ω₁ (sec4VeblenPhi 0)` with `y < bachmannH1` admits a largest `𝔉₁`-level
`η = sec4MaxIdx y ≤ sec4F ω₁ 1` containing `y` in its value set (`main.tex:1440–1446`). -/
theorem sec4MaxIdx_spec {y : Ordinal.{0}} (hy0 : y ∈ segVal ω₁ (sec4VeblenPhi 0))
    (hyH : y < bachmannH1) :
    sec4MaxIdx y ≤ sec4F ω₁ 1 ∧ y ∈ segVal ω₁ (sec4VeblenPhi (sec4MaxIdx y)) ∧
      ∀ η', sec4MaxIdx y < η' → η' ≤ sec4F ω₁ 1 + 1 → y ∉ segVal ω₁ (sec4VeblenPhi η') := by
  let S : Set Ordinal.{0} := {η : Ordinal.{0} | η ≤ sec4F ω₁ 1 ∧ y ∈ segVal ω₁ (sec4VeblenPhi η)}
  have hS_ne : S.Nonempty := ⟨0, bot_le, hy0⟩
  have hS_bdd : BddAbove S := ⟨sec4F ω₁ 1, fun _ h ↦ h.1⟩
  have hη_le : sec4MaxIdx y ≤ sec4F ω₁ 1 := csSup_le hS_ne fun _ h ↦ h.1
  have hy_top : y ∉ segVal ω₁ (sec4VeblenPhi (sec4F ω₁ 1 + 1)) := by
    rintro ⟨x, ⟨hx1, hxω⟩, rfl⟩
    exact hyH.not_ge ((sec4VeblenPhi_normal sec4F_omega1_one_add_one_le_top).monotoneOn
      le_rfl hx1 hxω)
  have hmem : sec4MaxIdx y ∈ S := by
    by_contra hnot
    have hne0 : sec4MaxIdx y ≠ 0 := fun h0 ↦ hnot (h0 ▸ ⟨bot_le, hy0⟩)
    have hcof : ∀ a < sec4MaxIdx y, ∃ η' ∈ S, a < η' ∧ η' < sec4MaxIdx y := by
      intro a ha
      obtain ⟨η', hη'S, haη'⟩ := (lt_csSup_iff hS_bdd hS_ne).1 ha
      have hη'_le : η' ≤ sec4MaxIdx y := le_csSup hS_bdd hη'S
      exact ⟨η', hη'S, haη', hη'_le.lt_of_ne fun heq ↦ hnot (heq ▸ hη'S)⟩
    rcases zero_or_succ_or_isSuccLimit (sec4MaxIdx y) with h0 | ⟨ν, hν⟩ | hlim
    · exact hne0 h0
    · obtain ⟨η', _, hlo, hhi⟩ := hcof ν (hν ▸ lt_succ ν)
      rw [← hν, lt_succ_iff] at hhi
      exact (hlo.trans_le hhi).false
    · have hη_top : sec4MaxIdx y ≤ sec4F (ω_ 2 + 1) 1 := hη_le.trans sec4F_omega1_one_lt_top.le
      rcases (sec4Len_le_omega1 hlim hη_top).lt_or_eq with hlen | hlen
      · have hy_inter : y ∈ segVal ω₁ (sec4VeblenPhi (sec4MaxIdx y)) := by
          rw [sec4VeblenPhi_secondKind_segVal hlim hη_top hlen, Set.mem_iInter]
          intro ⟨x, hx⟩
          obtain ⟨η', hη'S, hlo, hhi⟩ := hcof (sec4Seq (sec4MaxIdx y) x)
            (sec4Seq_lt hlim hη_top hx)
          have hsub := sec4VeblenPhi_arrow_above hlim hη_top hx hlo hhi hη'S.2
          rw [sec4VeblenPhi_add_one] at hsub
          exact segVal_segDeriv_subset_omega1
            (sec4VeblenPhi_normal ((sec4Seq_lt hlim hη_top hx).le.trans hη_top)) hsub
        exact hnot ⟨hη_le, hy_inter⟩
      · have hyω : y < ω₁ := (sec4VeblenPhi_normal bot_le).segVal_subset_Ico hy0 |>.2
        have hy1_ω : y + 1 < ω₁ := isSuccLimit_omega1.add_one_lt hyω
        obtain ⟨η', hη'S, hlo, hhi⟩ := hcof (sec4Seq (sec4MaxIdx y) (y + 1))
          (sec4Seq_lt hlim hη_top (hlen ▸ hy1_ω))
        have hsub := sec4VeblenPhi_arrow_above hlim hη_top (hlen ▸ hy1_ω) hlo hhi hη'S.2
        rw [sec4VeblenPhi_add_one] at hsub
        have hs_le : sec4Seq (sec4MaxIdx y) (y + 1) ≤ sec4F (ω_ 2 + 1) 1 :=
          (sec4Seq_lt hlim hη_top (hlen ▸ hy1_ω)).le.trans hη_top
        have hnorm_s := sec4VeblenPhi_normal hs_le
        have hmem_d := (mem_segVal_segDeriv_omega1_iff hnorm_s).1 hsub
        have hs1_lim := sec4VeblenPhi_values_limit hs_le ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩
        have hs1_lt : sec4VeblenPhi (sec4Seq (sec4MaxIdx y) (y + 1)) 1 < y :=
          hnorm_s.one_apply_lt_of_fp (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hs1_lim))
            hmem_d.1 hmem_d.2.1 hmem_d.2.2
        have hthird := sec4VeblenPhi_thirdKind hlim hη_top hlen hy1_ω
        have hle_app := (sec4VeblenPhi_normal hη_top).le_apply (le_add_self : 1 ≤ y + 1) hy1_ω
        rw [hthird] at hle_app
        exact (lt_add_one y).not_ge (hs1_lt.le.trans' hle_app)
  refine ⟨hη_le, hmem.2, fun η' hgt hη'_le ↦ ?_⟩
  rcases lt_or_eq_of_le hη'_le with hlt | rfl
  · rw [lt_add_one_iff] at hlt
    exact fun hyη' ↦ hgt.not_ge (le_csSup hS_bdd ⟨hlt, hyη'⟩)
  · exact hy_top

/-- Existence of the maximal `𝔉₁`-index `η ≤ sec4F ω₁ 1` for `y ∈ segVal ω₁ (sec4VeblenPhi 0)`
below `H(1)` (`main.tex:1440–1446`). -/
theorem exists_sec4MaxIdx {y : Ordinal.{0}} (hy0 : y ∈ segVal ω₁ (sec4VeblenPhi 0))
    (hyH : y < bachmannH1) :
    ∃ η ≤ sec4F ω₁ 1, y ∈ segVal ω₁ (sec4VeblenPhi η) ∧
      ∀ η', η < η' → η' ≤ sec4F ω₁ 1 + 1 → y ∉ segVal ω₁ (sec4VeblenPhi η') :=
  ⟨sec4MaxIdx y, sec4MaxIdx_spec hy0 hyH⟩

private noncomputable def sec4VeblenArg (y : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : ∃ x, 1 ≤ x ∧ x < ω₁ ∧ sec4VeblenPhi (sec4MaxIdx y) x = y then h.choose else 0

private lemma sec4VeblenArg_spec {y : Ordinal.{0}} (hy0 : y ∈ segVal ω₁ (sec4VeblenPhi 0))
    (hyH : y < bachmannH1) :
    1 ≤ sec4VeblenArg y ∧ sec4VeblenArg y < ω₁ ∧
      sec4VeblenPhi (sec4MaxIdx y) (sec4VeblenArg y) = y ∧ sec4VeblenArg y < y := by
  classical
  obtain ⟨hη_le, hmem, hmax⟩ := sec4MaxIdx_spec hy0 hyH
  have hex : ∃ x, 1 ≤ x ∧ x < ω₁ ∧ sec4VeblenPhi (sec4MaxIdx y) x = y := mem_segVal_iff.1 hmem
  have hspec : 1 ≤ sec4VeblenArg y ∧ sec4VeblenArg y < ω₁ ∧
      sec4VeblenPhi (sec4MaxIdx y) (sec4VeblenArg y) = y := by
    simpa [sec4VeblenArg, dite_eq_left hex] using hex.choose_spec
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  have hη_top := hη_le.trans sec4F_omega1_one_lt_top.le
  have hle : sec4VeblenArg y ≤ y := by
    calc sec4VeblenArg y ≤ sec4VeblenPhi (sec4MaxIdx y) (sec4VeblenArg y) :=
          (sec4VeblenPhi_normal hη_top).le_apply hspec.1 hspec.2.1
      _ = y := hspec.2.2
  refine hle.lt_of_ne fun heq ↦ ?_
  have hfp : sec4VeblenPhi (sec4MaxIdx y) y = y :=
    (congrArg (sec4VeblenPhi (sec4MaxIdx y)) heq.symm).trans hspec.2.2
  have hmem_next : y ∈ segVal ω₁ (sec4VeblenPhi (sec4MaxIdx y + 1)) := by
    rw [sec4VeblenPhi_add_one]
    exact (mem_segVal_segDeriv_omega1_iff (sec4VeblenPhi_normal hη_top)).2
      ⟨heq ▸ hspec.1, heq ▸ hspec.2.1, hfp⟩
  exact hmax (sec4MaxIdx y + 1) (lt_add_one _) (add_le_add hη_le le_rfl) hmem_next

private lemma not_mem_sec4_segVal_between_arrow {y ζ a : Ordinal.{0}} (hζ_lim : IsSuccLimit ζ)
    (hζ_le : ζ ≤ sec4F ω₁ 1) (ha : a < sec4Len ζ) (hveb : y = sec4VeblenPhi (sec4Seq ζ a) 1) :
    ∀ η', sec4Seq ζ a < η' → η' < ζ → y ∉ segVal ω₁ (sec4VeblenPhi η') := by
  intro η' hlo hhi hyη'
  have hζ_top := hζ_le.trans sec4F_omega1_one_lt_top.le
  have hsub := sec4VeblenPhi_arrow_above hζ_lim hζ_top ha hlo hhi hyη'
  rw [sec4VeblenPhi_add_one] at hsub
  have hs_top : sec4Seq ζ a ≤ sec4F (ω_ 2 + 1) 1 := (sec4Seq_lt hζ_lim hζ_top ha).le.trans hζ_top
  have hnorm := sec4VeblenPhi_normal hs_top
  have hmem_d := (mem_segVal_segDeriv_omega1_iff hnorm).1 hsub
  have h1_lt : 1 < sec4VeblenPhi (sec4Seq ζ a) 1 := one_lt_omega0.trans_le
    (omega0_le_of_isSuccLimit (sec4VeblenPhi_values_limit hs_top ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩))
  exact (hnorm.one_apply_lt_of_fp h1_lt hmem_d.1 hmem_d.2.1 hmem_d.2.2).ne (by rw [← hveb])

private noncomputable def sec4ThirdKindEnd : Ordinal.{0} → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun ζ rec ↦
    if h : IsSuccLimit ζ ∧ sec4Len ζ = ω₁ ∧ sec4Seq ζ 1 < ζ then rec (sec4Seq ζ 1) h.2.2 else ζ

private lemma sec4ThirdKindEnd_spec {y : Ordinal.{0}} :
    ∀ ζ : Ordinal.{0}, 1 ≤ ζ → ζ < sec4F ω₁ 1 → y = sec4VeblenPhi ζ 1 →
      (∀ η', ζ < η' → η' ≤ sec4F ω₁ 1 + 1 → ¬ IsSuccLimit η' →
        y ∉ segVal ω₁ (sec4VeblenPhi η')) →
      1 ≤ sec4ThirdKindEnd ζ ∧ sec4ThirdKindEnd ζ < sec4F ω₁ 1 ∧
        y = sec4VeblenPhi (sec4ThirdKindEnd ζ) 1 ∧
        ¬ (IsSuccLimit (sec4ThirdKindEnd ζ) ∧ sec4Len (sec4ThirdKindEnd ζ) = ω₁) ∧
        ∀ η', sec4ThirdKindEnd ζ < η' → η' ≤ sec4F ω₁ 1 + 1 → ¬ IsSuccLimit η' →
          y ∉ segVal ω₁ (sec4VeblenPhi η') := by
  classical
  intro ζ; induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    intro hζ1 hζ_lt hy hno
    have hζ_top := (hζ_lt.trans sec4F_omega1_one_lt_top).le
    by_cases h3 : IsSuccLimit ζ ∧ sec4Len ζ = ω₁
    · have h1len : (1 : Ordinal.{0}) < sec4Len ζ := h3.2 ▸ one_lt_omega1
      have hseq_lt : sec4Seq ζ 1 < ζ := sec4Seq_lt h3.1 hζ_top h1len
      have hcond : IsSuccLimit ζ ∧ sec4Len ζ = ω₁ ∧ sec4Seq ζ 1 < ζ := ⟨h3.1, h3.2, hseq_lt⟩
      rw [sec4ThirdKindEnd, WellFoundedLT.fix_eq, dite_eq_left hcond]
      have hy1 : y = sec4VeblenPhi (sec4Seq ζ 1) 1 := by
        rwa [sec4VeblenPhi_thirdKind h3.1 hζ_top h3.2 one_lt_omega1] at hy
      have hno1 : ∀ η', sec4Seq ζ 1 < η' → η' ≤ sec4F ω₁ 1 + 1 → ¬ IsSuccLimit η' →
          y ∉ segVal ω₁ (sec4VeblenPhi η') := by
        intro η' hlo hhi hnlim
        rcases lt_trichotomy η' ζ with hηζ | rfl | hζη
        · exact not_mem_sec4_segVal_between_arrow h3.1 hζ_lt.le h1len hy1 η' hlo hηζ
        · exact absurd h3.1 hnlim
        · exact hno η' hζη hhi hnlim
      exact ih (sec4Seq ζ 1) hseq_lt (one_le_sec4Seq h3.1 hζ_top h1len) (hseq_lt.trans hζ_lt) hy1
        hno1
    · rw [sec4ThirdKindEnd, WellFoundedLT.fix_eq, dite_eq_right (fun h ↦ h3 ⟨h.1, h.2.1⟩)]
      exact ⟨hζ1, hζ_lt, hy, h3, hno⟩

/-- Bachmann's §4.4 distinguished `ω`-sequence `sec4DistSeq y : ℕ → Ordinal.{0}` for every limit
ordinal `y < bachmannH1 = sec4VeblenPhi (sec4F ω₁ 1 + 1) 1`. -/
noncomputable def sec4DistSeq : Ordinal.{0} → ℕ → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun y rec ↦
    if y = ω then fun n ↦ 1 + (n : Ordinal.{0})
    else if ¬ (ω < y ∧ IsSuccLimit y ∧ y < bachmannH1) then fun _ ↦ 0
    else if y ∈ segVal ω₁ (sec4VeblenPhi 0) then
      let η := sec4MaxIdx y
      let x := sec4VeblenArg y
      if IsSuccLimit x then
        if hxy : x < y then fun n ↦ sec4VeblenPhi η (rec x hxy n) else fun _ ↦ 0
      else
        let x' := predOrd x
        if η = 0 then fun n ↦ sec4VeblenPhi 0 x' * (1 + (n : Ordinal.{0}))
        else if ¬ IsSuccLimit η then
          let η' := predOrd η
          if x' = 0 then fun n ↦ (sec4VeblenPhi η')^[n] 1
          else fun n ↦ (sec4VeblenPhi η')^[n] (sec4VeblenPhi η x' + 1)
        else if sec4Len η < ω₁ then
          if hlen : sec4Len η < y then
            if x' = 0 then fun n ↦ sec4VeblenPhi (sec4Seq η (rec (sec4Len η) hlen n)) 1
            else fun n ↦
              sec4VeblenPhi (sec4Seq η (rec (sec4Len η) hlen n)) (sec4VeblenPhi η x' + 1)
          else fun _ ↦ 0
        else
          let ζ := sec4ThirdKindEnd (sec4Seq η (x' + 1))
          if ¬ IsSuccLimit ζ then fun n ↦ (sec4VeblenPhi (predOrd ζ))^[n] 1
          else if hlen : sec4Len ζ < y then
            fun n ↦ sec4VeblenPhi (sec4Seq ζ (rec (sec4Len ζ) hlen n)) 1
          else fun _ ↦ 0
    else
      let e := log ω y
      let q := y / ω ^ e
      let r := y % ω ^ e
      if r ≠ 0 then
        if hry : r < y then fun n ↦ ω ^ e * q + rec r hry n else fun _ ↦ 0
      else
        let q' := predOrd q
        if hωe : ω ^ e < y then fun n ↦ ω ^ e * q' + rec (ω ^ e) hωe n else fun _ ↦ 0

/-- Evaluation of `sec4DistSeq` at `ω` (`main.tex:1430`). -/
@[simp]
lemma sec4DistSeq_omega0 (n : ℕ) : sec4DistSeq ω n = 1 + (n : Ordinal.{0}) := by
  classical
  rw [sec4DistSeq, WellFoundedLT.fix_eq, ite_eq_left rfl]

/-- Main theorem of §4.4 (`main.tex:1426–1470`): for every limit ordinal `y < bachmannH1`,
`sec4DistSeq y` starts above `0` and is a strictly ascending `ω`-sequence converging to `y`. -/
theorem sec4_distSeq_valid :
    ∀ y : Ordinal.{0}, IsSuccLimit y → y < bachmannH1 →
      0 < sec4DistSeq y 0 ∧ IsAscendingSeq y (sec4DistSeq y) := by
  classical
  intro y; induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro hy_lim hyH
    rcases eq_or_ne y ω with rfl | hneω
    · rw [isAscendingSeq_def]
      refine ⟨by simp, fun m n hmn ↦ ?_, by simp_rw [sec4DistSeq_omega0]; exact iSup_one_add_nat⟩
      simp only [sec4DistSeq_omega0]
      exact (add_lt_add_iff_left (1 : Ordinal.{0})).2 (Nat.cast_lt.2 hmn)
    · have hωy : ω < y := (omega0_le_of_isSuccLimit hy_lim).lt_of_ne (Ne.symm hneω)
      have hcond : ω < y ∧ IsSuccLimit y ∧ y < bachmannH1 := ⟨hωy, hy_lim, hyH⟩
      have hfix : sec4DistSeq y =
          if y ∈ segVal ω₁ (sec4VeblenPhi 0) then
            let η := sec4MaxIdx y; let x := sec4VeblenArg y
            if IsSuccLimit x then
              if hxy : x < y then fun n ↦ sec4VeblenPhi η (sec4DistSeq x n) else fun _ ↦ 0
            else
              let x' := predOrd x
              if η = 0 then fun n ↦ sec4VeblenPhi 0 x' * (1 + (n : Ordinal.{0}))
              else if ¬ IsSuccLimit η then
                let η' := predOrd η
                if x' = 0 then fun n ↦ (sec4VeblenPhi η')^[n] 1
                else fun n ↦ (sec4VeblenPhi η')^[n] (sec4VeblenPhi η x' + 1)
              else if sec4Len η < ω₁ then
                if hlen : sec4Len η < y then
                  if x' = 0 then fun n ↦
                    sec4VeblenPhi (sec4Seq η (sec4DistSeq (sec4Len η) n)) 1
                  else fun n ↦
                    sec4VeblenPhi (sec4Seq η (sec4DistSeq (sec4Len η) n))
                      (sec4VeblenPhi η x' + 1)
                else fun _ ↦ 0
              else
                let ζ := sec4ThirdKindEnd (sec4Seq η (x' + 1))
                if ¬ IsSuccLimit ζ then fun n ↦ (sec4VeblenPhi (predOrd ζ))^[n] 1
                else if hlen : sec4Len ζ < y then
                  fun n ↦ sec4VeblenPhi (sec4Seq ζ (sec4DistSeq (sec4Len ζ) n)) 1
                else fun _ ↦ 0
          else
            let e := log ω y; let q := y / ω ^ e; let r := y % ω ^ e
            if r ≠ 0 then
              if hry : r < y then fun n ↦ ω ^ e * q + sec4DistSeq r n else fun _ ↦ 0
            else
              let q' := predOrd q
              if hωe : ω ^ e < y then fun n ↦ ω ^ e * q' + sec4DistSeq (ω ^ e) n
              else fun _ ↦ 0 := by
        rw [sec4DistSeq, WellFoundedLT.fix_eq, ite_eq_right hneω, ite_eq_right (not_not.2 hcond)]
      rw [hfix]
      by_cases hy0 : y ∈ segVal ω₁ (sec4VeblenPhi 0)
      · rw [ite_eq_left hy0]; dsimp only
        set η := sec4MaxIdx y; set x := sec4VeblenArg y
        obtain ⟨hη_le, _, hmax⟩ := sec4MaxIdx_spec hy0 hyH
        change η ≤ sec4F ω₁ 1 at hη_le
        change ∀ η', η < η' → η' ≤ sec4F ω₁ 1 + 1 → y ∉ segVal ω₁ (sec4VeblenPhi η') at hmax
        have hη_top : η ≤ sec4F (ω_ 2 + 1) 1 := hη_le.trans sec4F_omega1_one_lt_top.le
        obtain ⟨hx1, hxω, hphi_eq, hxy⟩ := sec4VeblenArg_spec hy0 hyH
        change 1 ≤ x at hx1; change x < ω₁ at hxω
        change sec4VeblenPhi η x = y at hphi_eq; change x < y at hxy
        by_cases hxlim : IsSuccLimit x
        · rw [ite_eq_left hxlim, dite_eq_left hxy]
          obtain ⟨ih0, ih_asc⟩ := ih x hxy hxlim (hxy.trans hyH)
          have hg1 : ∀ n : ℕ, 1 ≤ sec4DistSeq x n := fun n ↦
            one_le_iff_pos.2 (ih0.trans_le (ih_asc.1.monotone (Nat.zero_le n)))
          have hnorm := sec4VeblenPhi_normal hη_top
          obtain ⟨hsup, hsm⟩ := hnorm.apply_iSup_of_isSuccLimit ih_asc.1 hg1 (ih_asc.2.symm ▸ hxω)
          refine ⟨zero_lt_one.trans_le (hnorm.one_le (hg1 0) ((ih_asc.lt 0).trans hxω)), ?_⟩
          rw [isAscendingSeq_def]; exact ⟨hsm, hsup.symm.trans (by rw [ih_asc.2, hphi_eq])⟩
        · rw [ite_eq_right hxlim]
          set x' := predOrd x
          have hx'_eq : x' + 1 = x := predOrd_add_one hx1 hxlim
          have hx'_lt : x' < x := predOrd_lt hx1 hxlim
          have hx'_ω : x' < ω₁ := hx'_lt.trans hxω
          rcases eq_or_ne η 0 with hη0 | hη0
          · rw [ite_eq_left hη0]
            have hx'1 : 1 ≤ x' := by
              by_contra! hx'0
              have h0 : x' = 0 := lt_one_iff.1 hx'0
              rw [hη0, ← hx'_eq, h0, zero_add, sec4VeblenPhi_zero, opow_one] at hphi_eq
              exact hωy.ne hphi_eq
            have h0_pos : 0 < sec4VeblenPhi 0 x' := by
              rw [sec4VeblenPhi_zero]; exact opow_pos x' omega0_pos
            refine ⟨by rw [Nat.cast_zero, add_zero, mul_one]; exact h0_pos, ?_⟩
            rw [isAscendingSeq_def]
            refine ⟨fun m n hmn ↦ (isNormal_mul_right h0_pos).strictMono
              ((add_lt_add_iff_left (1 : Ordinal.{0})).2 (Nat.cast_lt.2 hmn)), ?_⟩
            rw [← mul_iSup, iSup_one_add_nat, sec4VeblenPhi_zero, ← opow_add_one, hx'_eq]
            rw [hη0, sec4VeblenPhi_zero] at hphi_eq
            exact hphi_eq
          · rw [ite_eq_right hη0]
            have hη1 : 1 ≤ η := one_le_iff_ne_zero.2 hη0
            by_cases hηlim : IsSuccLimit η
            · rw [ite_eq_right (not_not.2 hηlim)]
              have hlen_le := sec4Len_le_omega1 hηlim hη_top
              have hlen_lim := isSuccLimit_sec4Len hηlim hη_top
              by_cases hlen : sec4Len η < ω₁
              · rw [ite_eq_left hlen]
                have hη_lt1 : η < sec4F ω₁ 1 := hη_le.lt_of_ne fun heq ↦ by
                  have hF := (sec4F_lim_one_xi_phi isSuccLimit_omega1 le_rfl).2.2.2.2.2.1
                  rw [heq, hF, sec4Len_of_le_omega1 le_rfl] at hlen
                  exact hlen.false
                have hlen_lt_y : sec4Len η < y := by
                  have hle_phi := sec4VeblenPhi_tau_le_phi_one hηlim hη_top hlen
                  rcases eq_or_ne x' 0 with hx'0 | hx'0
                  · have hphi1_eq : sec4VeblenPhi η 1 = y := by
                      rwa [← hx'_eq, hx'0, zero_add] at hphi_eq
                    refine (hle_phi.trans_eq hphi1_eq).lt_of_ne fun heq ↦ ?_
                    obtain ⟨ηt, _, _, hgt, hηt_le, _, _, hmem_t⟩ :=
                      sec4_prop4 hη_lt1 hηlim hlen (hphi1_eq.trans heq.symm)
                    exact hmax (ηt + 1) (hgt.trans (lt_add_one ηt)) (add_le_add hηt_le le_rfl)
                      (heq ▸ hmem_t)
                  · have hx'1 : 1 ≤ x' := one_le_iff_ne_zero.2 hx'0
                    have h1_lt_x : 1 < x := by rw [← hx'_eq]; exact hx'1.trans_lt (lt_add_one x')
                    exact hle_phi.trans_lt ((sec4VeblenPhi_normal hη_top).strictMonoOn le_rfl
                      h1_lt_x hxω |>.trans_eq hphi_eq)
                rw [dite_eq_left hlen_lt_y]
                obtain ⟨_, ih_asc⟩ := ih (sec4Len η) hlen_lt_y hlen_lim (hlen_lt_y.trans hyH)
                obtain ⟨hsup1, hsm1, hsup_succ⟩ :=
                  sec4VeblenPhi_secondKind_eq_iSup hηlim hη_top hlen
                by_cases hx'0 : x' = 0
                · rw [ite_eq_left hx'0]
                  have hphi1_eq : sec4VeblenPhi η 1 = y := by
                    rwa [← hx'_eq, hx'0, zero_add] at hphi_eq
                  obtain ⟨hsm_out, hsup_out⟩ := iSup_comp_of_iSup_eq
                    (f := fun μ ↦ sec4VeblenPhi (sec4Seq η μ) 1) hsm1 hsup1 ih_asc
                  have hs0_top : sec4Seq η (sec4DistSeq (sec4Len η) 0) ≤ sec4F (ω_ 2 + 1) 1 :=
                    (sec4Seq_lt hηlim hη_top (ih_asc.lt 0)).le.trans hη_top
                  refine ⟨zero_lt_one.trans_le ((sec4VeblenPhi_normal hs0_top).one_le le_rfl
                    one_lt_omega1), ?_⟩
                  rw [isAscendingSeq_def]; exact ⟨hsm_out, hsup_out.trans hphi1_eq⟩
                · rw [ite_eq_right hx'0]
                  have hx'1 : 1 ≤ x' := one_le_iff_ne_zero.2 hx'0
                  obtain ⟨hsup_x', hsm_x'⟩ := hsup_succ x' hx'1 (hx'_eq ▸ hxω)
                  have hcomp := iSup_comp_of_iSup_eq
                    (f := fun μ ↦ sec4VeblenPhi (sec4Seq η μ) (sec4VeblenPhi η x' + 1))
                    hsm_x' hsup_x' ih_asc
                  have ha_ico : 1 ≤ sec4VeblenPhi η x' + 1 ∧ sec4VeblenPhi η x' + 1 < ω₁ :=
                    ⟨le_add_self, isSuccLimit_omega1.add_one_lt
                      ((sec4VeblenPhi_normal hη_top).lt hx'1 hx'_ω)⟩
                  have hs0_top : sec4Seq η (sec4DistSeq (sec4Len η) 0) ≤ sec4F (ω_ 2 + 1) 1 :=
                    (sec4Seq_lt hηlim hη_top (ih_asc.lt 0)).le.trans hη_top
                  refine ⟨zero_lt_one.trans_le ((sec4VeblenPhi_normal hs0_top).one_le ha_ico.1
                    ha_ico.2), ?_⟩
                  rw [isAscendingSeq_def]; exact ⟨hcomp.1, hcomp.2.trans (hx'_eq ▸ hphi_eq)⟩
              · rw [ite_eq_right hlen]
                have hlen_eq : sec4Len η = ω₁ := le_antisymm hlen_le (not_lt.1 hlen)
                set ζ₁ := sec4Seq η (x' + 1)
                have hζ₁_1 : 1 ≤ ζ₁ := one_le_sec4Seq hηlim hη_top (hlen_eq ▸ (hx'_eq ▸ hxω))
                have hζ₁_lt : ζ₁ < η := sec4Seq_lt hηlim hη_top (hlen_eq ▸ (hx'_eq ▸ hxω))
                have hy_ζ₁ : y = sec4VeblenPhi ζ₁ 1 := by
                  rw [← hphi_eq, ← hx'_eq]; exact sec4VeblenPhi_thirdKind hηlim hη_top hlen_eq
                    (hx'_eq ▸ hxω)
                have hno_ζ₁ : ∀ η', ζ₁ < η' → η' ≤ sec4F ω₁ 1 + 1 → ¬ IsSuccLimit η' →
                    y ∉ segVal ω₁ (sec4VeblenPhi η') := by
                  intro η' hlo hhi hnlim
                  rcases lt_trichotomy η' η with hlt | rfl | hgt
                  · exact not_mem_sec4_segVal_between_arrow hηlim hη_le
                      (hlen_eq ▸ (hx'_eq ▸ hxω)) hy_ζ₁ η' hlo hlt
                  · exact absurd hηlim hnlim
                  · exact hmax η' hgt hhi
                obtain ⟨hζ1, hζ_lt1, hy_ζ, hζ_not3, hno_ζ⟩ := sec4ThirdKindEnd_spec ζ₁ hζ₁_1
                  (hζ₁_lt.trans_le hη_le) hy_ζ₁ hno_ζ₁
                set ζ := sec4ThirdKindEnd ζ₁
                have hζ_top := (hζ_lt1.trans sec4F_omega1_one_lt_top).le
                by_cases hζlim : IsSuccLimit ζ
                · rw [ite_eq_right (not_not.2 hζlim)]
                  have hζ_len : sec4Len ζ < ω₁ :=
                    (sec4Len_le_omega1 hζlim hζ_top).lt_of_ne fun h ↦ hζ_not3 ⟨hζlim, h⟩
                  have hlen_lt_y : sec4Len ζ < y := by
                    have hle := sec4VeblenPhi_tau_le_phi_one hζlim hζ_top hζ_len
                    refine (hle.trans hy_ζ.symm.le).lt_of_ne fun heq ↦ ?_
                    obtain ⟨μ, _, _, hgt, hμ_le, _, _, hmem_μ⟩ :=
                      sec4_prop4 hζ_lt1 hζlim hζ_len (hy_ζ.symm.trans heq.symm)
                    exact hno_ζ (μ + 1) (hgt.trans (lt_add_one μ)) (add_le_add hμ_le le_rfl)
                      (not_isSuccLimit_of_add_one rfl) (heq ▸ hmem_μ)
                  rw [dite_eq_left hlen_lt_y]
                  obtain ⟨_, ih_asc⟩ := ih (sec4Len ζ) hlen_lt_y
                    (isSuccLimit_sec4Len hζlim hζ_top) (hlen_lt_y.trans hyH)
                  obtain ⟨hsup1, hsm1⟩ := sec4VeblenPhi_secondKind_one_eq_iSup hζlim hζ_top hζ_len
                  obtain ⟨hsm_out, hsup_out⟩ := iSup_comp_of_iSup_eq
                    (f := fun μ ↦ sec4VeblenPhi (sec4Seq ζ μ) 1) hsm1 hsup1 ih_asc
                  have hs0_top : sec4Seq ζ (sec4DistSeq (sec4Len ζ) 0) ≤ sec4F (ω_ 2 + 1) 1 :=
                    (sec4Seq_lt hζlim hζ_top (ih_asc.lt 0)).le.trans hζ_top
                  refine ⟨zero_lt_one.trans_le ((sec4VeblenPhi_normal hs0_top).one_le le_rfl
                    one_lt_omega1), ?_⟩
                  rw [isAscendingSeq_def]; exact ⟨hsm_out, hsup_out.trans hy_ζ.symm⟩
                · rw [ite_eq_left hζlim]
                  set ζ' := predOrd ζ
                  have hζ'_eq : ζ' + 1 = ζ := predOrd_add_one hζ1 hζlim
                  have hζ'_top : ζ' ≤ sec4F (ω_ 2 + 1) 1 := (predOrd_lt hζ1 hζlim).le.trans hζ_top
                  obtain ⟨hsup, hsm, _⟩ := sec2_theorem2 zero_lt_one isRegular_aleph1
                    (sec4VeblenPhi_normal hζ'_top)
                    (fun _ hz ↦ sec4VeblenPhi_values_limit hζ'_top hz)
                  have hderiv_eq : segDeriv ω₁ (sec4VeblenPhi ζ') 1 = y := by
                    rw [← sec4VeblenPhi_add_one, hζ'_eq, ← hy_ζ]
                  refine ⟨by simp, ?_⟩
                  rw [isAscendingSeq_def]; exact ⟨hsm, hsup.symm.trans hderiv_eq⟩
            · rw [ite_eq_left hηlim]
              set η' := predOrd η
              have hη'_eq : η' + 1 = η := predOrd_add_one hη1 hηlim
              have hη'_top : η' ≤ sec4F (ω_ 2 + 1) 1 := (predOrd_lt hη1 hηlim).le.trans hη_top
              obtain ⟨hsup1, hsm1, hsup_succ⟩ := sec2_theorem2 zero_lt_one isRegular_aleph1
                (sec4VeblenPhi_normal hη'_top)
                (fun _ hz ↦ sec4VeblenPhi_values_limit hη'_top hz)
              by_cases hx'0 : x' = 0
              · rw [ite_eq_left hx'0]
                have hderiv_eq : segDeriv ω₁ (sec4VeblenPhi η') 1 = y := by
                  rw [← sec4VeblenPhi_add_one, hη'_eq]; rwa [← hx'_eq, hx'0, zero_add] at hphi_eq
                refine ⟨by simp, ?_⟩
                rw [isAscendingSeq_def]; exact ⟨hsm1, hsup1.symm.trans hderiv_eq⟩
              · rw [ite_eq_right hx'0]
                have hx'1 : 1 ≤ x' := one_le_iff_ne_zero.2 hx'0
                obtain ⟨hsup_s, hsm_s⟩ := hsup_succ x' hx'1 (hx'_eq ▸ hxω)
                have hderiv_eq : segDeriv ω₁ (sec4VeblenPhi η') (x' + 1) = y := by
                  rw [← sec4VeblenPhi_add_one, hη'_eq, hx'_eq, hphi_eq]
                have hseq_eq : (fun n : ℕ ↦ (sec4VeblenPhi η')^[n] (sec4VeblenPhi η x' + 1)) =
                    fun n : ℕ ↦ (sec4VeblenPhi η')^[n]
                      (segDeriv ω₁ (sec4VeblenPhi η') x' + 1) := by
                  rw [← sec4VeblenPhi_add_one, hη'_eq]
                refine ⟨by simp, ?_⟩
                rw [isAscendingSeq_def, hseq_eq]; exact ⟨hsm_s, hsup_s.symm.trans hderiv_eq⟩
      · rw [ite_eq_right hy0]; dsimp only
        set e := log ω y; set q := y / ω ^ e; set r := y % ω ^ e
        have he1 : 1 ≤ e := one_le_iff_pos.2 (log_pos one_lt_omega0 hy_lim.ne_zero hωy.le)
        have hq1 : 1 ≤ q := one_le_iff_pos.2 (div_opow_log_pos ω hy_lim.ne_zero)
        have hqω : q < ω := div_opow_log_lt y one_lt_omega0
        have hsum : ω ^ e * q + r = y := div_add_mod y _
        by_cases hr0 : r ≠ 0
        · have hry : r < y := mod_opow_log_lt_self ω hy_lim.ne_zero
          rw [ite_eq_left hr0, dite_eq_left hry]
          have hr_lim : IsSuccLimit r := isSuccLimit_of_add_eq hr0 (hsum ▸ hy_lim)
          obtain ⟨ih0, ih_asc⟩ := ih r hry hr_lim (hry.trans hyH)
          refine ⟨ih0.trans_le le_add_self, ?_⟩
          rw [isAscendingSeq_def]
          exact ⟨fun _ _ hmn ↦ (isNormal_add_right _).strictMono (ih_asc.1 hmn),
            by rw [← add_iSup, ih_asc.2, hsum]⟩
        · have hr_zero : r = 0 := not_not.1 hr0
          have hy_eq : y = ω ^ e * q := by simpa [hr_zero] using hsum.symm
          have hq_gt : 1 < q := by
            refine hq1.lt_of_ne fun hq_eq ↦ hy0 ?_
            have hy_pow : y = ω ^ e := by rw [hy_eq, ← hq_eq, mul_one]
            have heω1 : e < ω₁ := (log_le_self ω y).trans_lt (hyH.trans bachmannH1_lt_omega1)
            exact ⟨e, ⟨he1, heω1⟩, by rw [sec4VeblenPhi_zero, hy_pow]⟩
          have hq_nlim : ¬ IsSuccLimit q := fun hlim ↦ (omega0_le_of_isSuccLimit hlim).not_gt hqω
          have hωe_lt : ω ^ e < y := by
            rw [hy_eq]; simpa using (isNormal_mul_right (opow_pos e omega0_pos)).strictMono hq_gt
          rw [ite_eq_right hr0, dite_eq_left hωe_lt]
          have hωe_lim : IsSuccLimit (ω ^ e) :=
            isSuccLimit_opow_left isSuccLimit_omega0 (one_le_iff_pos.1 he1).ne'
          obtain ⟨ih0, ih_asc⟩ := ih (ω ^ e) hωe_lt hωe_lim (hωe_lt.trans hyH)
          refine ⟨ih0.trans_le le_add_self, ?_⟩
          rw [isAscendingSeq_def]
          refine ⟨fun _ _ hmn ↦ (isNormal_add_right _).strictMono (ih_asc.1 hmn), ?_⟩
          rw [← add_iSup, ih_asc.2, ← mul_add_one, predOrd_add_one hq1 hq_nlim, ← hy_eq]

/-! ### Comparison of `H(1)` with Veblen's Bound `E(1)` -/

/-- Exact identities for `veblenE1` (`main.tex:1476`):
`E(1) = sec4VeblenPhi (ω₁ ^ ω₁ + 1) 1 = sec4VeblenPhi (sec4F 0 ω₁ + 1) 1 =
sec4VeblenPhi ((sec4F 0)^[2] 1 + 1) 1`. -/
theorem sec4_E1_eq_F0_omega1 :
    veblenE1 = sec4VeblenPhi (ω₁ ^ ω₁ + 1) 1 ∧
    veblenE1 = sec4VeblenPhi (sec4F 0 ω₁ + 1) 1 ∧
    veblenE1 = sec4VeblenPhi ((sec4F 0)^[2] 1 + 1) 1 := by
  have h1 : veblenE1 = sec4VeblenPhi (ω₁ ^ ω₁ + 1) 1 :=
    (sec4VeblenPhi_eq_veblenPhi (ω₁ ^ ω₁ + 1) le_rfl 1 le_rfl one_lt_omega1).symm
  have h2 : (sec4F 0)^[2] 1 = ω₁ ^ ω₁ := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, sec4F_zero, opow_one]
  exact ⟨h1, by simpa [sec4F_zero] using h1, h2 ▸ h1⟩

/-- Exact identities for `bachmannH1` (`main.tex:1477`):
`H(1) = sec4VeblenPhi (sec4F ω₁ 1 + 1) 1 = sec4VeblenPhi (sec4F (ω_ 2) ω₁ + 1) 1`. -/
theorem sec4_H1_eq :
    bachmannH1 = sec4VeblenPhi (sec4F ω₁ 1 + 1) 1 ∧
    bachmannH1 = sec4VeblenPhi (sec4F (ω_ 2) ω₁ + 1) 1 :=
  ⟨rfl, by rw [sec4F_omega2 omega1_lt_omega2]; rfl⟩

/-- Key third-kind equality `sec4VeblenPhi (sec4F ω₁ 1) 1 = sec4VeblenPhi (sec4F 2 1) 1`
(`main.tex:1481–1482`). -/
theorem sec4_F_omega1_phi_eq_F2 :
    sec4VeblenPhi (sec4F ω₁ 1) 1 = sec4VeblenPhi (sec4F 2 1) 1 := by
  obtain ⟨hlim, _, htop, _, _, hlen, hseq⟩ := sec4F_lim_one_xi_phi isSuccLimit_omega1 le_rfl
  have hlen1 : sec4Len (sec4F ω₁ 1) = ω₁ := hlen.trans (sec4Len_of_le_omega1 le_rfl)
  have h1ω : (1 : Ordinal.{0}) < sec4Len ω₁ := by
    rw [sec4Len_of_le_omega1 le_rfl]; exact one_lt_omega1
  rw [sec4VeblenPhi_thirdKind hlim htop.le hlen1 one_lt_omega1, hseq 1 h1ω,
    sec4Seq_of_le_omega1 le_rfl, one_add_one_eq_two]

/-- Strict chain of inequalities comparing `E(1)` and `H(1)` (`main.tex:1480–1484`):
`ϕ_{F_0^2(1)}(1) < E(1) < ϕ_{F_1(1)}(1) < ϕ_{F_2(1)}(1) = ϕ_{F_Ω(1)}(1) < H(1)`. -/
theorem sec4_H1_gt_chain :
    sec4VeblenPhi ((sec4F 0)^[2] 1) 1 < veblenE1 ∧
    veblenE1 < sec4VeblenPhi (sec4F 1 1) 1 ∧
    sec4VeblenPhi (sec4F 1 1) 1 < sec4VeblenPhi (sec4F 2 1) 1 ∧
    sec4VeblenPhi (sec4F 2 1) 1 = sec4VeblenPhi (sec4F ω₁ 1) 1 ∧
    sec4VeblenPhi (sec4F ω₁ 1) 1 < bachmannH1 := by
  have hpow_lt1 := opow_omega1_lt_sec4F_one_one.trans sec4F_one_one_lt_omega1_one
  have hpow_top : (ω₁ : Ordinal.{0}) ^ ω₁ + 1 ≤ sec4F (ω_ 2 + 1) 1 :=
    add_one_le_of_lt (hpow_lt1.trans sec4F_omega1_one_lt_top)
  have hE1 := sec4_E1_eq_F0_omega1
  have hlt0 : sec4VeblenPhi ((sec4F 0)^[2] 1) 1 < veblenE1 := by
    rw [hE1.2.2]
    exact sec4VeblenPhi_one_lt_of_deriv (by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, sec4F_zero,
        opow_one] using hpow_top) (lt_add_one _) (by
          rw [sec4VeblenPhi_add_one]; exact ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩)
  have h1_lt : sec4F 1 1 < sec4F (ω_ 2 + 1) 1 :=
    sec4F_one_one_lt_omega1_one.trans sec4F_omega1_one_lt_top
  obtain ⟨hlim1, hlen1, hseq1⟩ :=
    sec4_succ_F_one_seq (omega_pos 2).le (by rw [zero_add]; exact h1_lt.le)
  rw [zero_add] at hlim1 hlen1 hseq1
  have hlt_E_F1 : veblenE1 < sec4VeblenPhi (sec4F 1 1) 1 := by
    obtain ⟨hsup1, hsm1⟩ :=
      sec4VeblenPhi_secondKind_one_eq_iSup hlim1 h1_lt.le (hlen1 ▸ omega_lt_omega1)
    have h2 : sec4Seq (sec4F 1 1) ((2 : ℕ) : Ordinal.{0}) = (sec4F 0)^[3] 1 := hseq1 2
    have hs1_eq : (sec4F 0)^[2] 1 + 1 = ω₁ ^ ω₁ + 1 := by
      simp [Function.iterate_succ_apply']
    have hlt23 : (sec4F 0)^[2] 1 + 1 < (sec4F 0)^[3] 1 := by
      have h12 : (sec4F 0)^[2] 1 < (sec4F 0)^[3] 1 :=
        (sec4F_add_one_apply_one (omega_pos 2).le).2 (by decide : 2 < 3)
      have hpow3_eq : (sec4F 0)^[3] 1 = sec4F 0 (ω₁ ^ ω₁) := by
        simp [Function.iterate_succ_apply', sec4F_zero, opow_one]
      have hl : IsSuccLimit ((sec4F 0)^[3] 1) := by
        rw [hpow3_eq]
        exact sec4F_values_limit ((omega_pos 2).le.trans (lt_add_one (ω_ 2)).le) _
          ⟨ω₁ ^ ω₁, ⟨one_lt_omega1.le.trans (right_le_opow ω₁ one_lt_omega1), hpow_lt1.trans
            sec4F_omega1_one_lt_omega2⟩, rfl⟩
      exact hl.add_one_lt h12
    have harr := sec4VeblenPhi_arrow hlim1 h1_lt.le (hlen1 ▸ (natCast_lt_omega0 1))
    rw [show ((1 : ℕ) : Ordinal.{0}) + 1 = ((2 : ℕ) : Ordinal.{0}) by norm_cast,
      hseq1 1, hs1_eq] at harr
    have hle_2 : veblenE1 ≤ sec4VeblenPhi (sec4Seq (sec4F 1 1) ((2 : ℕ) : Ordinal.{0})) 1 := by
      rw [hE1.1]
      exact (sec4VeblenPhi_normal hpow_top).le_of_segVal_subset
        (sec4VeblenPhi_normal ((sec4Seq_lt hlim1 h1_lt.le (hlen1 ▸ natCast_lt_omega0 2)).le.trans
          h1_lt.le)) (harr _ (by rw [h2, ← hs1_eq]; exact hlt23) le_rfl) le_rfl one_lt_omega1
    have hlt_23 : sec4VeblenPhi (sec4Seq (sec4F 1 1) ((2 : ℕ) : Ordinal.{0})) 1 <
        sec4VeblenPhi (sec4Seq (sec4F 1 1) ((3 : ℕ) : Ordinal.{0})) 1 :=
      hsm1 (show (⟨((2 : ℕ) : Ordinal.{0}), hlen1 ▸ natCast_lt_omega0 2⟩ :
        Set.Iio (sec4Len (sec4F 1 1))) < ⟨((3 : ℕ) : Ordinal.{0}),
        hlen1 ▸ natCast_lt_omega0 3⟩ from Subtype.mk_lt_mk.2 (Nat.cast_lt.2 (by decide)))
    exact hle_2.trans_lt (hlt_23.trans_le (hsup1 ▸ Ordinal.le_iSup
      (fun x : Set.Iio (sec4Len (sec4F 1 1)) ↦ sec4VeblenPhi (sec4Seq (sec4F 1 1) x.1) 1)
      ⟨((3 : ℕ) : Ordinal.{0}), hlen1 ▸ natCast_lt_omega0 3⟩))
  have h2_omega : (2 : Ordinal.{0}) < ω := by simp
  have h2_omega1 : (2 : Ordinal.{0}) < ω₁ := h2_omega.trans omega_lt_omega1
  have h2_omega2 : (2 : Ordinal.{0}) < ω_ 2 := h2_omega1.trans omega1_lt_omega2
  have h2_lt : sec4F 2 1 < sec4F (ω_ 2 + 1) 1 := by
    rw [← sec4F_omega2 h2_omega2]
    exact ((sec4F_isNormalClass (lt_add_one (ω_ 2)).le).strictMonoOn
      (by norm_cast : (1 : Ordinal.{0}) ≤ 2) h2_omega1 omega1_lt_omega2).trans_eq
      (sec4F_omega2 omega1_lt_omega2) |>.trans sec4F_omega1_one_lt_top
  obtain ⟨hlim2, hlen2, hseq2⟩ := sec4_succ_F_one_seq (one_lt_omega1.le.trans omega1_lt_omega2.le)
    (by rw [one_add_one_eq_two]; exact h2_lt.le)
  rw [one_add_one_eq_two] at hlim2 hlen2 hseq2
  have hlt_F1_F2 : sec4VeblenPhi (sec4F 1 1) 1 < sec4VeblenPhi (sec4F 2 1) 1 := by
    obtain ⟨hsup2, hsm2⟩ :=
      sec4VeblenPhi_secondKind_one_eq_iSup hlim2 h2_lt.le (hlen2 ▸ omega_lt_omega1)
    have hs0 : sec4Seq (sec4F 2 1) 0 = sec4F 1 1 := by simpa using hseq2 0
    rw [← hs0]
    exact (hsm2 (show (⟨0, hlen2 ▸ omega0_pos⟩ : Set.Iio (sec4Len (sec4F 2 1))) <
      ⟨1, hlen2 ▸ one_lt_omega0⟩ from Subtype.mk_lt_mk.2 zero_lt_one)).trans_le
      (hsup2 ▸ Ordinal.le_iSup (fun x : Set.Iio (sec4Len (sec4F 2 1)) ↦
        sec4VeblenPhi (sec4Seq (sec4F 2 1) x.1) 1) ⟨1, hlen2 ▸ one_lt_omega0⟩)
  have hlt_H1 : sec4VeblenPhi (sec4F ω₁ 1) 1 < bachmannH1 :=
    sec4VeblenPhi_one_lt_of_deriv sec4F_omega1_one_add_one_le_top (lt_add_one _)
      ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩
  exact ⟨hlt0, hlt_E_F1, hlt_F1_F2, sec4_F_omega1_phi_eq_F2.symm, hlt_H1⟩

/-- Strict bound `bachmannH1 < sec4VeblenPhi (sec4F (ω_ 2 + 1) 1) 1` separating the initial
segment `≤ sec4F ω₁ 1` (Remark 2, `main.tex:1407–1428`) from the literal `F_{\Omega^{(1)}+1}` bound
at `main.tex:1313`. -/
theorem sec4_H1_lt_top : bachmannH1 < sec4VeblenPhi (sec4F (ω_ 2 + 1) 1) 1 := by
  obtain ⟨hlim_top, hlen_top, hseq_top⟩ := sec4_succ_F_one_seq le_rfl le_rfl
  obtain ⟨hsup_top, hsm_top⟩ :=
    sec4VeblenPhi_secondKind_one_eq_iSup hlim_top le_rfl (hlen_top ▸ omega_lt_omega1)
  have h11_2 : sec4F 1 1 < ω_ 2 :=
    (sec4F_one_one_lt_omega1_one.trans sec4F_omega1_one_lt_omega2)
  have h11_top : sec4F 1 1 < sec4F (ω_ 2 + 1) 1 :=
    sec4F_one_one_lt_omega1_one.trans sec4F_omega1_one_lt_top
  have h11_ω1 : ω₁ < sec4F 1 1 := (right_le_opow ω₁ one_lt_omega1).trans_lt
    opow_omega1_lt_sec4F_one_one
  have hs1 : sec4Seq (sec4F (ω_ 2 + 1) 1) 1 = sec4F (sec4F 1 1) 1 := by
    simpa [sec4F_omega2 (one_lt_omega_of_ord 2), sec4F_omega2 h11_2] using hseq_top 1
  have hs1_lt : sec4F (sec4F 1 1) 1 < sec4F (ω_ 2 + 1) 1 :=
    hs1 ▸ sec4Seq_lt hlim_top le_rfl (hlen_top ▸ one_lt_omega0)
  have hs1_lim : IsSuccLimit (sec4F (sec4F 1 1) 1) :=
    sec4F_values_limit (h11_2.le.trans (lt_add_one (ω_ 2)).le) _
      ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
  have h11_lim : IsSuccLimit (sec4F 1 1) :=
    sec4F_values_limit ((one_lt_omega_of_ord 2).le.trans (lt_add_one (ω_ 2)).le) _
      ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
  have hlt_11 : sec4F 1 1 < sec4F (sec4F 1 1) 1 := by
    have h11_eq := sec4F_omega2 (one_lt_omega_of_ord 2)
    rw [← sec4F_omega2 h11_2]
    conv_lhs => rw [← h11_eq]
    exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).strictMonoOn le_rfl
      (one_lt_omega1.trans h11_ω1) h11_2
  have hs1_ω1 : ω₁ < sec4F (sec4F 1 1) 1 := h11_ω1.trans hlt_11
  have h11_not : sec4F (ω_ 2) (sec4F 1 1) ∉ segVal (ω_ 2) (sec4F (ω_ 2 + 1)) := by
    rintro ⟨u, ⟨hu1, hu2⟩, hueq⟩
    rw [sec4F_omega2 h11_2] at hueq
    exact hs1_lt.not_ge (hueq ▸ (sec4F_isNormalClass le_rfl).monotoneOn le_rfl hu1 hu2)
  obtain ⟨hli11, ha11⟩ :=
    sec4LastIndex_eq_of_one_lt_arg le_rfl (one_lt_omega1.trans h11_ω1) h11_2 h11_not
  rw [sec4F_omega2 h11_2] at hli11 ha11
  have h0_s1 : sec4F (sec4F 1 1) 1 ∈ segVal (ω_ 2) (sec4F 0) :=
    sec4F_mem_segVal_zero_of_mem (h11_2.le.trans (lt_add_one (ω_ 2)).le)
      ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
  have hρ_s1 : sec4Rho (sec4F (sec4F 1 1) 1) = 0 := by
    rcases (sec4Rho_spec h0_s1 (hli11 ▸ le_rfl)).2.2 with ⟨_, h⟩ | ⟨μ, h1, h2, _, hlt_μ, _⟩
    · exact h
    · rw [hli11] at hlt_μ
      exact absurd (hlt_μ.trans hs1_lt)
        ((sec4F_isNormalClass le_rfl).monotoneOn le_rfl h1 h2).not_gt
  obtain ⟨_, hlen_11, hseq_11⟩ :=
    sec4_succ_F_one_seq (omega_pos 2).le (by rw [zero_add]; exact h11_top.le)
  rw [zero_add] at hlen_11 hseq_11
  rcases sec4_cases_lastIndex_arg hs1_lim hs1_ω1 hs1_lt.le h0_s1 with
    ⟨_, _, _, hhl, _⟩ | ⟨_, _, hα2, _, _, hhl, _⟩ | ⟨_, _, hidx, _⟩ |
    ⟨_, _, _, hα2, _, _, hhl, _⟩ | ⟨α, ξ', ρ, hα2, _, hξ'2, _, hhl, hha, hhρ, hlen_s1, hseq_s1⟩
  · exact absurd (hli11.symm.trans hhl) (omega_pos 2).ne'
  · exact absurd (hli11.symm.trans hhl) ((isSuccLimit_omega 2).add_one_lt hα2).ne'
  · rcases hidx with ⟨_, _, ha'⟩ | ⟨_, _, ha'⟩
    · exact absurd (ha11.symm.trans ha' ▸ h11_lim) (not_isSuccLimit_of_add_one rfl)
    · exact absurd (ha11.symm.trans ha' ▸ h11_lim) (not_isSuccLimit_of_add_one (zero_add 1).symm)
  · exact absurd (hli11.symm.trans hhl) hα2.ne'
  · obtain rfl := hli11.symm.trans hhl
    obtain rfl := ha11.symm.trans hha
    obtain rfl := hρ_s1.symm.trans hhρ
    rw [Ordinal.sub_zero] at hlen_s1 hseq_s1
    have hlen_s1' : sec4Len (sec4F (sec4F 1 1) 1) = ω := hlen_s1.trans hlen_11
    have hseq0_s1 : sec4Seq (sec4F (sec4F 1 1) 1) 0 = sec4F ω₁ 1 := by
      have hs0 : sec4Seq (sec4F 1 1) 0 = ω₁ := by
        simpa [sec4F_zero] using hseq_11 0
      rw [hseq_s1 0, zero_add, hs0, sec4F_omega2 omega1_lt_omega2]
    have hseq1_s1 : sec4Seq (sec4F (sec4F 1 1) 1) 1 = sec4F (ω₁ ^ ω₁) 1 := by
      have hs1' : sec4Seq (sec4F 1 1) 1 = ω₁ ^ ω₁ := by
        simpa [Function.iterate_succ_apply', sec4F_zero] using hseq_11 1
      rw [hseq_s1 1, zero_add, hs1', sec4F_omega2 (opow_omega1_lt_sec4F_one_one.trans
        (sec4F_one_one_lt_omega1_one.trans sec4F_omega1_one_lt_omega2))]
    have harr := sec4VeblenPhi_arrow hs1_lim hs1_lt.le (hlen_s1' ▸ omega0_pos)
    rw [hseq0_s1, zero_add, hseq1_s1] at harr
    have hlt_pow : sec4F ω₁ 1 + 1 < sec4F (ω₁ ^ ω₁) 1 := by
      have h1 : sec4F ω₁ 1 < sec4F (ω₁ ^ ω₁) 1 := by
        rw [← sec4F_omega2 omega1_lt_omega2, ← sec4F_omega2 (opow_omega1_lt_sec4F_one_one.trans
          (sec4F_one_one_lt_omega1_one.trans sec4F_omega1_one_lt_omega2))]
        exact (sec4F_isNormalClass (lt_add_one (ω_ 2)).le).strictMonoOn one_lt_omega1.le
          (left_lt_opow one_lt_omega1 one_lt_omega1) (opow_omega1_lt_sec4F_one_one.trans
            (sec4F_one_one_lt_omega1_one.trans sec4F_omega1_one_lt_omega2))
      have hl := sec4F_values_limit ((opow_omega1_lt_sec4F_one_one.trans
        (sec4F_one_one_lt_omega1_one.trans sec4F_omega1_one_lt_omega2)).le.trans
        (lt_add_one (ω_ 2)).le) _ ⟨1, ⟨le_rfl, one_lt_omega_of_ord 2⟩, rfl⟩
      exact hl.add_one_lt h1
    have hle_1 : bachmannH1 ≤ sec4VeblenPhi (sec4F (ω₁ ^ ω₁) 1) 1 := by
      rw [bachmannH1]
      exact (sec4VeblenPhi_normal sec4F_omega1_one_add_one_le_top).le_of_segVal_subset
        (sec4VeblenPhi_normal ((hseq1_s1 ▸ sec4Seq_lt hs1_lim hs1_lt.le
          (hlen_s1' ▸ one_lt_omega0)).le.trans hs1_lt.le))
        (harr _ hlt_pow le_rfl) le_rfl one_lt_omega1
    obtain ⟨hsup_s1, hsm_s1⟩ :=
      sec4VeblenPhi_secondKind_one_eq_iSup hs1_lim hs1_lt.le (hlen_s1' ▸ omega_lt_omega1)
    have hlt_12 : sec4VeblenPhi (sec4Seq (sec4F (sec4F 1 1) 1) 1) 1 <
        sec4VeblenPhi (sec4F (sec4F 1 1) 1) 1 :=
      (hsm_s1 (show (⟨1, hlen_s1' ▸ one_lt_omega0⟩ : Set.Iio (sec4Len (sec4F (sec4F 1 1) 1))) <
        ⟨2, hlen_s1' ▸ natCast_lt_omega0 2⟩ from
        Subtype.mk_lt_mk.2 (one_lt_two : (1 : Ordinal.{0}) < 2))).trans_le
          (hsup_s1 ▸ Ordinal.le_iSup (fun x : Set.Iio (sec4Len (sec4F (sec4F 1 1) 1)) ↦
            sec4VeblenPhi (sec4Seq (sec4F (sec4F 1 1) 1) x.1) 1)
            ⟨2, hlen_s1' ▸ natCast_lt_omega0 2⟩)
    rw [hseq1_s1] at hlt_12
    have hlt_top :
        sec4VeblenPhi (sec4F (sec4F 1 1) 1) 1 < sec4VeblenPhi (sec4F (ω_ 2 + 1) 1) 1 := by
      rw [← hs1]
      exact (hsm_top (show (⟨1, hlen_top ▸ one_lt_omega0⟩ :
        Set.Iio (sec4Len (sec4F (ω_ 2 + 1) 1))) < ⟨2, hlen_top ▸ natCast_lt_omega0 2⟩ from
        Subtype.mk_lt_mk.2 (one_lt_two : (1 : Ordinal.{0}) < 2))).trans_le
          (hsup_top ▸ Ordinal.le_iSup (fun x : Set.Iio (sec4Len (sec4F (ω_ 2 + 1) 1)) ↦
            sec4VeblenPhi (sec4Seq (sec4F (ω_ 2 + 1) 1) x.1) 1)
            ⟨2, hlen_top ▸ natCast_lt_omega0 2⟩)
    exact hle_1.trans_lt (hlt_12.trans hlt_top)

/-- Counterexample to the literal misprint `ϕ_{F_0^2(1)}(1) = E(1)` (`main.tex:1484`):
`sec4VeblenPhi ((sec4F 0)^[2] 1) 1 < veblenE1` and hence `≠ veblenE1`. -/
theorem erratum_sec4_E1_eq_F0_sq :
    sec4VeblenPhi ((sec4F 0)^[2] 1) 1 < veblenE1 ∧
      sec4VeblenPhi ((sec4F 0)^[2] 1) 1 ≠ veblenE1 :=
  ⟨sec4_H1_gt_chain.1, sec4_H1_gt_chain.1.ne⟩

end Papers.arxiv_1903_04609
