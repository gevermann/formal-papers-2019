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

public import Papers.arxiv_1903_04609.Equivalences

/-!
# Equivalences `3 ↔ 4`, Global Distinguished-Sequence Reductions, and Comments (§7.1–§7.2)

This module completes §7 of Heinz Bachmann (1950), `arXiv:1903.04609`:

- Constructive equivalence `3 ↔ 4` (`prob3ToProb4`, `prob4ToProb3`, `sec7_equiv_3_4`), repairing
  the omitted initial interval `1 ≤ z < f 1` in `main.tex:2128–2130` via `ψ (f 1) z`.
- §7.2 Comment 1 (`main.tex:2149–2198`): disproof of the full difference constraints `(2a) ∧ (2b)`
  at `Ordinal.epsilon 0 + ω` (`sec7_comment1_counterexample`), together with the constructive
  equivalence between `FullDistSeqProblem` and `WeakDiffDistSeqProblem` (retaining only `(2b)`).
- §7.2 Comment 2 (`main.tex:2199–2217`): constructive equivalence between `Problem1` (on `Vφ₀`)
  and `FullDistSeqProblem` (all countable limit ordinals `< ω₁`).
- Non-vacuity (`exists_fullDistSeqProblem`) and joint equivalence (`sec7_problems_tfae`).

## Main declarations

- `prob3ToProb4`, `prob3ToProb4_spec`, `prob4ToProb3`, `prob4ToProb3_spec`, `sec7_equiv_3_4`:
  constructive equivalence `3 ↔ 4`.
- `sec7_comment1_counterexample`, `not_exists_fullDiffDistSeqProblem`, `distSeqToProb2bOnly`,
  `sec7_comment1_equiv_2b`: §7.2 Comment 1.
- `cnfExtend`, `prob1ToFullDistSeq`, `sec7_comment2_equiv`: §7.2 Comment 2 via Cantor normal form.
- `exists_fullDistSeqProblem`, `sec7_problems_tfae`: non-vacuity and full `List.TFAE`.

## Source correspondence

Corresponds to `main.tex`, §7.1 (lines 2121–2145) and §7.2
(lines 2147–2218).

## Formalization notes

- §7.1 (`main.tex:2128–2130`): prints `F(f(x)=f(x)` and `F(f(x+y)=f(x)+\psi_{f(x+1)}(y)` for
  `F(f(x)+y)=f(x)+\psi_{f(x+1)}(y)` (`1 ≤ y < f(x+1)`), and omits the initial segment
  `1 ≤ z < f 1` (repaired here via `ψ (f 1) z`).
- §7.2 (`main.tex:2160, 2190`): prints `\{Delta y_{n_0+1}` for `\Delta y_{n_0+1}` and omits
  `x_2 > 0` before the `x_2` subcase (`x_2 = 0` is handled in the subsequent subcase).
-/

public section

namespace Papers.arxiv_1903_04609

open Cardinal Order Ordinal Set
open scoped Ordinal

/-! ### Private ordinal and normal-function helpers -/

private lemma one_lt_omega1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
private lemma isSuccLimit_omega1 : IsSuccLimit (ω₁ : Ordinal.{0}) := isSuccLimit_omega 1

private lemma isSuccLimit_of_add_eq {a r : Ordinal.{0}} (hr : r ≠ 0)
    (h : IsSuccLimit (a + r)) : IsSuccLimit r := by
  rcases zero_or_succ_or_isSuccLimit r with rfl | ⟨w, rfl⟩ | hw
  · exact absurd rfl hr
  · rw [succ_eq_add_one, ← add_assoc, ← succ_eq_add_one] at h
    exact absurd h (not_isSuccLimit_succ _)
  · exact hw

private lemma iSup_Ico_eq_of_eq {a b : Ordinal.{0}} {g : Ordinal.{0} → Ordinal.{0}} (h : a = b) :
    (⨆ t : Set.Ico 1 a, g t.1) = ⨆ t : Set.Ico 1 b, g t.1 := by
  subst h; rfl

private lemma iSup_Ico_one_shift {g : Ordinal.{0} → Ordinal.{0}} {a x : Ordinal.{0}}
    (hx : IsSuccLimit x) (hax : a < x)
    (hg : ∀ ⦃u v⦄, 1 ≤ u → u ≤ v → v < x → g u ≤ g v) :
    (⨆ z : Set.Ico 1 x, g z.1) = ⨆ t : Set.Ico 1 (x - a), g (a + t.1) := by
  set d := x - a
  have hsum : a + d = x := Ordinal.add_sub_cancel_of_le hax.le
  have hd0 : d ≠ 0 := fun h0 ↦ hax.not_ge (by simpa [h0] using hsum.symm.le)
  have hdlim : IsSuccLimit d := isSuccLimit_of_add_eq hd0 (hsum ▸ hx)
  have h1d : 1 < d := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hdlim)
  refine le_antisymm (Ordinal.iSup_le fun z ↦ ?_) (Ordinal.iSup_le fun t ↦ ?_)
  · rcases le_or_gt z.1 a with hza | haz
    · have ha1 : a + 1 < x := by
        rw [← hsum]; exact (add_lt_add_iff_left a).2 h1d
      exact (hg z.2.1 (hza.trans le_self_add) ha1).trans
        (Ordinal.le_iSup (fun t : Set.Ico 1 d ↦ g (a + t.1)) ⟨1, le_rfl, h1d⟩)
    · have ht1 : 1 ≤ z.1 - a := one_le_iff_pos.2 (Ordinal.lt_sub.2 (by simpa using haz))
      have htd : z.1 - a < d := by
        rw [← add_lt_add_iff_left a, Ordinal.add_sub_cancel_of_le haz.le, hsum]
        exact z.2.2
      have hle := Ordinal.le_iSup (fun t : Set.Ico 1 d ↦ g (a + t.1)) ⟨z.1 - a, ht1, htd⟩
      rwa [Ordinal.add_sub_cancel_of_le haz.le] at hle
  · have h1t : 1 ≤ a + t.1 := by
      rcases eq_or_ne a 0 with rfl | ha0
      · simpa using t.2.1
      · exact (one_le_iff_ne_zero.2 ha0).trans le_self_add
    have htx : a + t.1 < x := by rw [← hsum]; exact (add_lt_add_iff_left a).2 t.2.2
    exact Ordinal.le_iSup (fun z : Set.Ico 1 x ↦ g z.1) ⟨a + t.1, h1t, htx⟩

private lemma segVal_omega1_dirSupClosed {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass 1 f)
    {t : Set Ordinal.{0}} (ht : t ⊆ segVal ω₁ f) (ht_ne : t.Nonempty)
    {b : Ordinal.{0}} (hb : b < ω₁) (hbd : ∀ y ∈ t, y ≤ b) :
    sSup t ∈ segVal ω₁ f := by
  have hnorm := hf.isNormal_segExtend isSuccLimit_omega1
  have hrange : t ⊆ range (segExtend ω₁ f) := by
    intro y hy
    obtain ⟨x, hx1, hxω, rfl⟩ := mem_segVal_iff.1 (ht hy)
    exact ⟨x, segExtend_of_Ico hx1 hxω⟩
  have hbdd : BddAbove t := ⟨b, hbd⟩
  obtain ⟨x, hx⟩ := hnorm.dirSupClosed_range hrange ht_ne (.of_linearOrder _)
    (isLUB_csSup ht_ne hbdd)
  have ⟨y₀, hy₀⟩ := ht_ne
  have hy₀_ge : 1 ≤ y₀ := (hf.segVal_subset_Ico (ht hy₀)).1
  have h1s : 1 ≤ sSup t := hy₀_ge.trans (le_csSup hbdd hy₀)
  have hs_lt : sSup t < ω₁ := (csSup_le ht_ne hbd).trans_lt hb
  have hx1 : 1 ≤ x := by
    by_contra! hx1
    rw [lt_one_iff.1 hx1, segExtend_zero] at hx
    exact (zero_lt_one.trans_le h1s).ne hx
  have hxω : x < ω₁ := by
    by_contra! hωx
    rw [segExtend_of_le hωx one_lt_omega1.le] at hx
    exact (hs_lt.trans_le hωx).ne hx.symm
  rw [segExtend_of_Ico hx1 hxω] at hx
  exact mem_segVal_iff.2 ⟨x, hx1, hxω, hx⟩

private lemma ord_add_sub_add_cancel {a b c : Ordinal.{0}} (hcb : c ≤ b) :
    (a + b) - (a + c) = b - c := by
  apply (isNormal_add_right (a + c)).strictMono.injective
  dsimp only
  rw [Ordinal.add_sub_cancel_of_le ((add_le_add_iff_left a).2 hcb), add_assoc,
    Ordinal.add_sub_cancel_of_le hcb]

private noncomputable def predOrd (o : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : ∃ o', o = o' + 1 then h.choose else 0

private lemma predOrd_add_one {o : Ordinal.{0}} (hpos : 1 ≤ o) (hnlim : ¬ IsSuccLimit o) :
    predOrd o + 1 = o := by
  classical
  rcases zero_or_succ_or_isSuccLimit o with rfl | ⟨w, rfl⟩ | hlim
  · exact absurd hpos (by simp)
  · have hex : ∃ o', succ w = o' + 1 := ⟨w, succ_eq_add_one w⟩
    rw [predOrd, dite_eq_left hex]
    exact hex.choose_spec.symm
  · exact absurd hlim hnlim

/-! ### §7.1 Equivalence 3 ↔ 4 -/

/-- Constructive `3 → 4` transformation (§7.1, `main.tex:2127–2135`, repairing the omitted
initial interval `1 ≤ z < f 1` via `ψ (f 1) z` and the typo `F(f(x+y)`). -/
noncomputable def prob3ToProb4 (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (f : Ordinal.{0} → Ordinal.{0}) (z : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if z = 0 then 0
    else if z < f 1 then ψ (f 1) z
    else
      let x := sSup {a : Ordinal.{0} | 1 ≤ a ∧ a < ω₁ ∧ f a ≤ z}
      if z = f x then f x
      else f x + ψ (f (x + 1)) (z - f x)

/-- Definitional unfolding of `prob3ToProb4`. -/
lemma prob3ToProb4_def (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (f : Ordinal.{0} → Ordinal.{0}) (z : Ordinal.{0}) :
    prob3ToProb4 ψ f z =
      let _ := Classical.propDecidable
      if z = 0 then 0
      else if z < f 1 then ψ (f 1) z
      else
        let x := sSup {a : Ordinal.{0} | 1 ≤ a ∧ a < ω₁ ∧ f a ≤ z}
        if z = f x then f x
        else f x + ψ (f (x + 1)) (z - f x) := by
  classical
  dsimp only
  rw [prob3ToProb4]
  congr!

/-- Evaluation of `prob3ToProb4` at `0`. -/
@[simp]
lemma prob3ToProb4_zero (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (f : Ordinal.{0} → Ordinal.{0}) : prob3ToProb4 ψ f 0 = 0 := by
  classical
  rw [prob3ToProb4]
  dsimp only
  rw [ite_eq_left rfl]

section Prob3ToProb4Helpers

private noncomputable def intervalBase (f : Ordinal.{0} → Ordinal.{0}) (z : Ordinal.{0}) :
    Ordinal.{0} :=
  sSup {a : Ordinal.{0} | 1 ≤ a ∧ a < ω₁ ∧ f a ≤ z}

private lemma intervalBase_spec {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass 1 f)
    {z : Ordinal.{0}} (hz1 : f 1 ≤ z) (hzω : z < ω₁) :
    let x := intervalBase f z
    1 ≤ x ∧ x < ω₁ ∧ f x ≤ z ∧ z < f (x + 1) := by
  set S : Set Ordinal.{0} := {a : Ordinal.{0} | 1 ≤ a ∧ a < ω₁ ∧ f a ≤ z}
  have h1S : (1 : Ordinal.{0}) ∈ S := ⟨le_rfl, one_lt_omega1, hz1⟩
  have hne : S.Nonempty := ⟨1, h1S⟩
  have hbdd : BddAbove S := ⟨z, fun a ha ↦ (hf.le_apply ha.1 ha.2.1).trans ha.2.2⟩
  set x := sSup S
  have hx1 : 1 ≤ x := le_csSup hbdd h1S
  have hxω : x < ω₁ :=
    (csSup_le hne fun a ha ↦ (hf.le_apply ha.1 ha.2.1).trans ha.2.2).trans_lt hzω
  have hfx_le : f x ≤ z := by
    by_contra! hlt
    rcases zero_or_succ_or_isSuccLimit x with hx0 | ⟨w, hxw⟩ | hxlim
    · exact (zero_lt_one.trans_le hx1).ne' hx0
    · have hle_w : ∀ a ∈ S, a ≤ w := fun a ha ↦ by
        have haw : a ≤ succ w := hxw ▸ le_csSup hbdd ha
        rcases haw.eq_or_lt with rfl | hlt_succ
        · exact absurd ha.2.2 (hxw ▸ hlt).not_ge
        · exact lt_succ_iff.1 hlt_succ
      exact (lt_succ w).not_ge (hxw ▸ csSup_le hne hle_w)
    · rw [hf.limit_eq hx1 hxω hxlim] at hlt
      obtain ⟨t, ht⟩ := Ordinal.lt_iSup_iff.1 hlt
      obtain ⟨a, haS, hta⟩ := (lt_csSup_iff hbdd hne).1 t.2.2
      exact ht.not_ge ((hf.strictMonoOn t.2.1 hta haS.2.1).le.trans haS.2.2)
  have hlt_succ : z < f (x + 1) := by
    by_contra! hle
    have hsucc_mem : x + 1 ∈ S := ⟨hx1.trans le_self_add, isSuccLimit_omega1.add_one_lt hxω, hle⟩
    exact (lt_add_one x).not_ge (le_csSup hbdd hsucc_mem)
  exact ⟨hx1, hxω, hfx_le, hlt_succ⟩

private lemma intervalBase_eq_of_mem {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass 1 f)
    {a z : Ordinal.{0}} (ha1 : 1 ≤ a) (haω : a < ω₁) (hlo : f a ≤ z) (hhi : z < f (a + 1)) :
    intervalBase f z = a := by
  set S : Set Ordinal.{0} := {b : Ordinal.{0} | 1 ≤ b ∧ b < ω₁ ∧ f b ≤ z}
  have haS : a ∈ S := ⟨ha1, haω, hlo⟩
  have hbdd : BddAbove S := ⟨z, fun b hb ↦ (hf.le_apply hb.1 hb.2.1).trans hb.2.2⟩
  refine le_antisymm (csSup_le ⟨a, haS⟩ fun b hb ↦ ?_) (le_csSup hbdd haS)
  by_contra! hab
  exact hhi.not_ge ((hf.monotoneOn (ha1.trans le_self_add) (add_one_le_of_lt hab) hb.2.1).trans
    hb.2.2)

private lemma intervalBase_mono {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass 1 f)
    {a b : Ordinal.{0}} (ha : f 1 ≤ a) (hab : a ≤ b) :
    intervalBase f a ≤ intervalBase f b := by
  refine csSup_le_csSup ⟨b, fun c hc ↦ (hf.le_apply hc.1 hc.2.1).trans hc.2.2⟩
    ⟨1, le_rfl, one_lt_omega1, ha⟩ fun c hc ↦ ⟨hc.1, hc.2.1, hc.2.2.trans hab⟩

private lemma prob3ToProb4_lt_first (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    {f : Ordinal.{0} → Ordinal.{0}} {z : Ordinal.{0}} (hz1 : 1 ≤ z) (hzf1 : z < f 1) :
    prob3ToProb4 ψ f z = ψ (f 1) z := by
  classical
  have hzne : z ≠ 0 := (zero_lt_one.trans_le hz1).ne'
  rw [prob3ToProb4]
  dsimp only
  rw [ite_eq_right hzne, ite_eq_left hzf1]

private lemma prob3ToProb4_at (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass 1 f) {x : Ordinal.{0}}
    (hx1 : 1 ≤ x) (hxω : x < ω₁) :
    prob3ToProb4 ψ f (f x) = f x := by
  classical
  have hfx1 : 1 ≤ f x := hf.one_le hx1 hxω
  have hne0 : f x ≠ 0 := (zero_lt_one.trans_le hfx1).ne'
  have hnot_lt : ¬ f x < f 1 := (hf.monotoneOn le_rfl hx1 hxω).not_gt
  have hbase : intervalBase f (f x) = x := intervalBase_eq_of_mem hf hx1 hxω le_rfl
    (hf.strictMonoOn hx1 (lt_add_one x) (isSuccLimit_omega1.add_one_lt hxω))
  rw [prob3ToProb4]
  dsimp only
  change (if f x = 0 then 0 else if f x < f 1 then ψ (f 1) (f x)
    else let a := intervalBase f (f x)
      if f x = f a then f a else f a + ψ (f (a + 1)) (f x - f a)) = f x
  rw [ite_eq_right hne0, ite_eq_right hnot_lt]
  dsimp only
  rw [hbase, ite_eq_left rfl]

private lemma prob3ToProb4_between (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass 1 f) {x z : Ordinal.{0}}
    (hx1 : 1 ≤ x) (hxω : x < ω₁) (hlo : f x < z) (hhi : z < f (x + 1)) :
    prob3ToProb4 ψ f z = f x + ψ (f (x + 1)) (z - f x) := by
  classical
  have hz1 : 1 ≤ z := (hf.one_le hx1 hxω).trans hlo.le
  have hne0 : z ≠ 0 := (zero_lt_one.trans_le hz1).ne'
  have hnot_lt : ¬ z < f 1 := ((hf.monotoneOn le_rfl hx1 hxω).trans_lt hlo).not_gt
  have hbase : intervalBase f z = x := intervalBase_eq_of_mem hf hx1 hxω hlo.le hhi
  rw [prob3ToProb4]
  dsimp only
  change (if z = 0 then 0 else if z < f 1 then ψ (f 1) z
    else let a := intervalBase f z
      if z = f a then f a else f a + ψ (f (a + 1)) (z - f a)) = _
  rw [ite_eq_right hne0, ite_eq_right hnot_lt]
  dsimp only
  rw [hbase, ite_eq_right hlo.ne']

end Prob3ToProb4Helpers

/-- Correctness of `prob3ToProb4`: any solution to `Problem3` transforms into a solution to
`Problem4` (§7.1). -/
theorem prob3ToProb4_spec {ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}} (h3 : Problem3 ψ) :
    Problem4 (prob3ToProb4 ψ) := by
  rw [problem4_def]
  intro f hf hsub
  have hψ_prop : ∀ {a : Ordinal.{0}}, 1 ≤ a → a < ω₁ →
      IsNormalClass 1 (ψ (f a)) ∧ segDeriv ω₁ (ψ (f a)) 1 = f a ∧
        ω ≤ f a ∧ f a < ω₁ ∧ IsSuccLimit (f a) ∧ IsPrincipal (· + ·) (f a) ∧
        ψ (f a) (f a) = f a := by
    intro a ha1 haω
    have hmem : f a ∈ segVal ω₁ (veblenPhi 0) := hsub ⟨a, ⟨ha1, haω⟩, rfl⟩
    obtain ⟨hnorm, hderiv⟩ := (problem3_def ψ).1 h3 (f a) hmem
    obtain ⟨hωfa, hfaω, hlim, hprin⟩ := prop_of_mem_segVal_veblenPhi_zero hmem
    have hfp : ψ (f a) (f a) = f a := by
      have h := ((mem_segVal_segDeriv_omega1_iff hnorm).1 ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩).2.2
      rwa [hderiv] at h
    exact ⟨hnorm, hderiv, hωfa, hfaω, hlim, hprin, hfp⟩
  have hψ_bounds : ∀ {a t : Ordinal.{0}}, 1 ≤ a → a < ω₁ → 1 ≤ t → t < f a →
      t < ψ (f a) t ∧ ψ (f a) t < f a := by
    intro a t ha1 haω ht1 htfa
    obtain ⟨hnorm, hderiv, _, hfaω, _, _, hfp⟩ := hψ_prop ha1 haω
    have hlt_fa : ψ (f a) t < f a := by
      conv_rhs => rw [← hfp]
      exact hnorm.strictMonoOn ht1 htfa hfaω
    have hle_t : t ≤ ψ (f a) t := hnorm.le_apply ht1 (htfa.trans hfaω)
    have hgt_t : t < ψ (f a) t := by
      refine hle_t.lt_of_ne fun heq ↦ ?_
      have hmem : t ∈ segVal ω₁ (segDeriv ω₁ (ψ (f a))) :=
        (mem_segVal_segDeriv_omega1_iff hnorm).2 ⟨ht1, htfa.trans hfaω, heq.symm⟩
      obtain ⟨u, hu1, huω, hu_eq⟩ := mem_segVal_iff.1 hmem
      have hderiv_norm := sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hnorm
      have hle_fa : f a ≤ t := by
        rw [← hderiv, ← hu_eq]
        exact hderiv_norm.monotoneOn le_rfl hu1 huω
      exact htfa.not_ge hle_fa
    exact ⟨hgt_t, hlt_fa⟩
  have hsum_succ : ∀ {x : Ordinal.{0}}, 1 ≤ x → x < ω₁ → f x + f (x + 1) = f (x + 1) := by
    intro x hx1 hxω
    have hx1ω : x + 1 < ω₁ := isSuccLimit_omega1.add_one_lt hxω
    obtain ⟨_, _, _, _, _, hprin, _⟩ := hψ_prop (hx1.trans le_self_add) hx1ω
    exact hprin.add_eq_right (hf.strictMonoOn hx1 (lt_add_one x) hx1ω)
  have hblock : ∀ {x z : Ordinal.{0}}, 1 ≤ x → x < ω₁ → f x ≤ z → z < f (x + 1) →
      1 ≤ prob3ToProb4 ψ f z ∧ prob3ToProb4 ψ f z < f (x + 1) ∧
        f x ≤ prob3ToProb4 ψ f z ∧ (f x < z → z < prob3ToProb4 ψ f z) := by
    intro x z hx1 hxω hlo hhi
    have hx1ω : x + 1 < ω₁ := isSuccLimit_omega1.add_one_lt hxω
    rcases hlo.eq_or_lt with rfl | hlt
    · rw [prob3ToProb4_at ψ hf hx1 hxω]
      exact ⟨hf.one_le hx1 hxω, hhi, le_rfl, fun h ↦ absurd h (lt_irrefl _)⟩
    · rw [prob3ToProb4_between ψ hf hx1 hxω hlt hhi]
      have ht1 : 1 ≤ z - f x := one_le_iff_pos.2 (Ordinal.lt_sub.2 (by simpa using hlt))
      have ht_lt : z - f x < f (x + 1) := by
        rw [← add_lt_add_iff_left (f x), Ordinal.add_sub_cancel_of_le hlt.le, hsum_succ hx1 hxω]
        exact hhi
      obtain ⟨hgt_t, hlt_fa⟩ := hψ_bounds (hx1.trans le_self_add) hx1ω ht1 ht_lt
      have hfx_lt : f x < f x + ψ (f (x + 1)) (z - f x) :=
        lt_add_of_pos_right _ (zero_lt_one.trans_le (ht1.trans hgt_t.le))
      have hlt_next : f x + ψ (f (x + 1)) (z - f x) < f (x + 1) := by
        conv_rhs => rw [← hsum_succ hx1 hxω]
        exact (add_lt_add_iff_left _).2 hlt_fa
      have hgt_z : z < f x + ψ (f (x + 1)) (z - f x) := by
        conv_lhs => rw [← Ordinal.add_sub_cancel_of_le hlt.le]
        exact (add_lt_add_iff_left _).2 hgt_t
      exact ⟨(hf.one_le hx1 hxω).trans hfx_lt.le, hlt_next, hfx_lt.le, fun _ ↦ hgt_z⟩
  have hmaps : ∀ ⦃z⦄, 1 ≤ z → z < ω₁ →
      1 ≤ prob3ToProb4 ψ f z ∧ prob3ToProb4 ψ f z < ω₁ := fun z hz1 hzω ↦ by
    rcases lt_or_ge z (f 1) with hzf1 | hf1z
    · rw [prob3ToProb4_lt_first ψ hz1 hzf1]
      obtain ⟨hnorm1, _, _, hfaω, _, _, _⟩ := hψ_prop le_rfl one_lt_omega1
      exact ⟨hnorm1.one_le hz1 (hzf1.trans hfaω),
        (hψ_bounds le_rfl one_lt_omega1 hz1 hzf1).2.trans hfaω⟩
    · obtain ⟨hx1, hxω, hlo, hhi⟩ := intervalBase_spec hf hf1z hzω
      obtain ⟨h1F, hFlt, _, _⟩ := hblock hx1 hxω hlo hhi
      exact ⟨h1F, hFlt.trans (hf.lt (hx1.trans le_self_add) (isSuccLimit_omega1.add_one_lt hxω))⟩
  have hsm : ∀ ⦃a b⦄, 1 ≤ a → a < b → b < ω₁ →
      prob3ToProb4 ψ f a < prob3ToProb4 ψ f b := fun a b ha1 hab hbω ↦ by
    rcases lt_or_ge a (f 1) with haf1 | hf1a
    · rcases lt_or_ge b (f 1) with hbf1 | hf1b
      · rw [prob3ToProb4_lt_first ψ ha1 haf1, prob3ToProb4_lt_first ψ (ha1.trans hab.le) hbf1]
        obtain ⟨hnorm1, _, _, hfaω, _, _, _⟩ := hψ_prop le_rfl one_lt_omega1
        exact hnorm1.strictMonoOn ha1 hab (hbf1.trans hfaω)
      · rw [prob3ToProb4_lt_first ψ ha1 haf1]
        obtain ⟨hx1, hxω, hlo, hhi⟩ := intervalBase_spec hf hf1b hbω
        have hlt_f1 : ψ (f 1) a < f 1 := (hψ_bounds le_rfl one_lt_omega1 ha1 haf1).2
        have hf1_le_x : f 1 ≤ f (intervalBase f b) := hf.monotoneOn le_rfl hx1 hxω
        exact (hlt_f1.trans_le hf1_le_x).trans_le (hblock hx1 hxω hlo hhi).2.2.1
    · obtain ⟨hxa1, hxaω, hloa, hhia⟩ := intervalBase_spec hf hf1a (hab.trans hbω)
      obtain ⟨hxb1, hxbω, _, hhib⟩ := intervalBase_spec hf (hf1a.trans hab.le) hbω
      set xa := intervalBase f a
      set xb := intervalBase f b
      have hxab : xa ≤ xb := intervalBase_mono hf hf1a hab.le
      rcases hxab.lt_or_eq with hlt_x | heq_x
      · have hle_succ : xa + 1 ≤ xb := add_one_le_of_lt hlt_x
        have hfa1_le : f (xa + 1) ≤ f xb := hf.monotoneOn (hxa1.trans le_self_add) hle_succ hxbω
        exact ((hblock hxa1 hxaω hloa hhia).2.1.trans_le hfa1_le).trans_le
          (hblock hxb1 hxbω (by assumption) hhib).2.2.1
      · have hlob' : f xa < b := hloa.trans_lt hab
        have hhib' : b < f (xa + 1) := heq_x ▸ hhib
        have hxa1_ω : xa + 1 < ω₁ := isSuccLimit_omega1.add_one_lt hxaω
        rw [prob3ToProb4_between ψ hf hxa1 hxaω hlob' hhib']
        rcases hloa.eq_or_lt with heqa | hlta
        · rw [← heqa, prob3ToProb4_at ψ hf hxa1 hxaω]
          have htb1 : 1 ≤ b - f xa := one_le_iff_pos.2 (Ordinal.lt_sub.2 (by simpa using hlob'))
          have htb_lt : b - f xa < f (xa + 1) := by
            rw [← add_lt_add_iff_left (f xa), Ordinal.add_sub_cancel_of_le hlob'.le,
              hsum_succ hxa1 hxaω]
            exact hhib'
          obtain ⟨hnorm, _, _, hfaω, _, _, _⟩ := hψ_prop (hxa1.trans le_self_add) hxa1_ω
          exact lt_add_of_pos_right _ (zero_lt_one.trans_le
            (hnorm.one_le htb1 (htb_lt.trans hfaω)))
        · rw [prob3ToProb4_between ψ hf hxa1 hxaω hlta hhia]
          refine (add_lt_add_iff_left (f xa)).2 ?_
          have hta1 : 1 ≤ a - f xa := one_le_iff_pos.2 (Ordinal.lt_sub.2 (by simpa using hlta))
          have htab : a - f xa < b - f xa := by
            rw [← add_lt_add_iff_left (f xa), Ordinal.add_sub_cancel_of_le hlta.le,
              Ordinal.add_sub_cancel_of_le hlob'.le]
            exact hab
          have htb_lt : b - f xa < f (xa + 1) := by
            rw [← add_lt_add_iff_left (f xa), Ordinal.add_sub_cancel_of_le hlob'.le,
              hsum_succ hxa1 hxaω]
            exact hhib'
          obtain ⟨hnorm, _, _, hfaω, _, _, _⟩ := hψ_prop (hxa1.trans le_self_add) hxa1_ω
          exact hnorm.strictMonoOn hta1 htab (htb_lt.trans hfaω)
  have hmono : ∀ ⦃u v⦄, 1 ≤ u → u ≤ v → v < ω₁ →
      prob3ToProb4 ψ f u ≤ prob3ToProb4 ψ f v := fun u v hu1 huv hvω ↦
    huv.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hsm hu1 hlt hvω).le
  have hlim : ∀ ⦃z⦄, 1 ≤ z → z < ω₁ → IsSuccLimit z →
      prob3ToProb4 ψ f z = ⨆ u : Set.Ico 1 z, prob3ToProb4 ψ f u.1 := by
    intro z hz1 hzω hzlim
    rcases lt_trichotomy z (f 1) with hzf1 | rfl | hf1z
    · rw [prob3ToProb4_lt_first ψ hz1 hzf1]
      have hcongr : (⨆ u : Set.Ico 1 z, prob3ToProb4 ψ f u.1) =
          ⨆ u : Set.Ico 1 z, ψ (f 1) u.1 :=
        iSup_congr fun u ↦ prob3ToProb4_lt_first ψ u.2.1 (u.2.2.trans hzf1)
      rw [hcongr]
      obtain ⟨hnorm1, _, _, hfa1ω, _, _, _⟩ := hψ_prop le_rfl one_lt_omega1
      exact hnorm1.limit_eq hz1 (hzf1.trans hfa1ω) hzlim
    · rw [prob3ToProb4_at ψ hf le_rfl one_lt_omega1]
      have hcongr : (⨆ u : Set.Ico 1 (f 1), prob3ToProb4 ψ f u.1) =
          ⨆ u : Set.Ico 1 (f 1), ψ (f 1) u.1 :=
        iSup_congr fun u ↦ prob3ToProb4_lt_first ψ u.2.1 u.2.2
      obtain ⟨hnorm1, _, _, hfa1ω, hfa1lim, _, hfp1⟩ := hψ_prop le_rfl one_lt_omega1
      rw [hcongr, ← hnorm1.limit_eq (hf.one_le le_rfl one_lt_omega1) hfa1ω hfa1lim, hfp1]
    · obtain ⟨hx1, hxω, hlo, hhi⟩ := intervalBase_spec hf hf1z.le hzω
      set x := intervalBase f z
      rcases hlo.eq_or_lt with hzeq | hfx_lt
      · rcases zero_or_succ_or_isSuccLimit x with hx0 | ⟨w, hxw⟩ | hxlim
        · exact absurd hx0 (zero_lt_one.trans_le hx1).ne'
        · have hx_ne1 : x ≠ 1 := fun h1 ↦ hf1z.ne (h1 ▸ hzeq)
          have hw0 : w ≠ 0 := fun hw0 ↦ hx_ne1 (by rw [← hxw, hw0, succ_eq_add_one, zero_add])
          have hw1 : 1 ≤ w := one_le_iff_ne_zero.2 hw0
          have hxw' : x = w + 1 := hxw.symm.trans (succ_eq_add_one w)
          have hwω : w < ω₁ := (hxw' ▸ lt_add_one w).trans hxω
          have hfw_lt : f w < z := by
            rw [← hzeq, hxw']
            exact hf.strictMonoOn hw1 (lt_add_one w) (hxw' ▸ hxω)
          rw [iSup_Ico_one_shift hzlim hfw_lt (fun _ _ hu1 huv hvz ↦
            hmono hu1 huv (hvz.trans hzω))]
          have hd_eq : z - f w = f (w + 1) := by
            apply (isNormal_add_right (f w)).strictMono.injective
            dsimp only
            rw [Ordinal.add_sub_cancel_of_le hfw_lt.le, ← hzeq, hxw', hsum_succ hw1 hwω]
          rw [iSup_Ico_eq_of_eq (g := fun t ↦ prob3ToProb4 ψ f (f w + t)) hd_eq]
          have hcongr : (⨆ t : Set.Ico 1 (f (w + 1)), prob3ToProb4 ψ f (f w + t.1)) =
              ⨆ t : Set.Ico 1 (f (w + 1)), (f w + ψ (f (w + 1)) t.1) := by
            refine iSup_congr fun t ↦ ?_
            have hlo_t : f w < f w + t.1 := lt_add_of_pos_right _ (zero_lt_one.trans_le t.2.1)
            have hhi_t : f w + t.1 < f (w + 1) :=
              lt_of_lt_of_eq ((add_lt_add_iff_left _).2 t.2.2) (hsum_succ hw1 hwω)
            rw [prob3ToProb4_between ψ hf hw1 hwω hlo_t hhi_t, Ordinal.add_sub_cancel]
          obtain ⟨hnorm, _, _, hfaω, hfalim, _, hfp⟩ :=
            hψ_prop (hw1.trans le_self_add) (isSuccLimit_omega1.add_one_lt hwω)
          have h1fa : 1 < f (w + 1) := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hfalim)
          have : Nonempty (Set.Ico 1 (f (w + 1))) := ⟨⟨1, le_rfl, h1fa⟩⟩
          have hfa1_ico := hf.mapsTo (hw1.trans le_self_add) (isSuccLimit_omega1.add_one_lt hwω)
          rw [hcongr, ← Ordinal.add_iSup, ← hnorm.limit_eq hfa1_ico.1 hfaω hfalim,
            hfp, hsum_succ hw1 hwω, ← hxw', hzeq, ← hzeq, prob3ToProb4_at ψ hf hx1 hxω]
        · rw [← hzeq, prob3ToProb4_at ψ hf hx1 hxω]
          refine le_antisymm ?_ (Ordinal.iSup_le fun u ↦ ?_)
          · conv_lhs => rw [hf.limit_eq hx1 hxω hxlim]
            refine Ordinal.iSup_le fun a ↦ ?_
            have hfa_lt : f a.1 < f x := hf.strictMonoOn a.2.1 a.2.2 hxω
            have hfa1 : 1 ≤ f a.1 := hf.one_le a.2.1 (a.2.2.trans hxω)
            have hle : prob3ToProb4 ψ f (f a.1) ≤
                ⨆ u : Set.Ico 1 (f x), prob3ToProb4 ψ f u.1 :=
              Ordinal.le_iSup (fun u : Set.Ico 1 (f x) ↦ prob3ToProb4 ψ f u.1)
                ⟨f a.1, hfa1, hfa_lt⟩
            exact (prob3ToProb4_at ψ hf a.2.1 (a.2.2.trans hxω)).symm.trans_le hle
          · have huω : u.1 < ω₁ := u.2.2.trans (hf.lt hx1 hxω)
            rcases lt_or_ge u.1 (f 1) with huf1 | hf1u
            · rw [prob3ToProb4_lt_first ψ u.2.1 huf1]
              exact (hψ_bounds le_rfl one_lt_omega1 u.2.1 huf1).2.le.trans (hzeq ▸ hf1z.le)
            · obtain ⟨hxu1, hxuω, hlou, hhiu⟩ := intervalBase_spec hf hf1u huω
              have hxu_lt : intervalBase f u.1 < x :=
                (hf.lt_iff hxu1 hxuω hx1 hxω).1 (hlou.trans_lt u.2.2)
              have hxu1_lt : intervalBase f u.1 + 1 < x := hxlim.add_one_lt hxu_lt
              exact (hblock hxu1 hxuω hlou hhiu).2.1.le.trans
                (hf.strictMonoOn (hxu1.trans le_self_add) hxu1_lt hxω).le
      · rw [prob3ToProb4_between ψ hf hx1 hxω hfx_lt hhi,
          iSup_Ico_one_shift hzlim hfx_lt (fun _ _ hu1 huv hvz ↦ hmono hu1 huv (hvz.trans hzω))]
        set d := z - f x
        have hsum_d : f x + d = z := Ordinal.add_sub_cancel_of_le hfx_lt.le
        have hd_pos : 0 < d := Ordinal.lt_sub.2 (by simpa using hfx_lt)
        have hd_lim : IsSuccLimit d := isSuccLimit_of_add_eq hd_pos.ne' (hsum_d ▸ hzlim)
        have h1d : 1 < d := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hd_lim)
        have hd_lt : d < f (x + 1) := by
          rw [← add_lt_add_iff_left (f x), hsum_d, hsum_succ hx1 hxω]
          exact hhi
        have : Nonempty (Set.Ico 1 d) := ⟨⟨1, le_rfl, h1d⟩⟩
        have hcongr : (⨆ t : Set.Ico 1 d, prob3ToProb4 ψ f (f x + t.1)) =
            ⨆ t : Set.Ico 1 d, (f x + ψ (f (x + 1)) t.1) := by
          refine iSup_congr fun t ↦ ?_
          have hlo_t : f x < f x + t.1 := lt_add_of_pos_right _ (zero_lt_one.trans_le t.2.1)
          have hhi_t : f x + t.1 < f (x + 1) := by
            rw [← hsum_d] at hhi
            exact ((add_lt_add_iff_left _).2 t.2.2).trans hhi
          rw [prob3ToProb4_between ψ hf hx1 hxω hlo_t hhi_t, Ordinal.add_sub_cancel]
        obtain ⟨hnorm, _, _, hfaω, _, _, _⟩ :=
          hψ_prop (hx1.trans le_self_add) (isSuccLimit_omega1.add_one_lt hxω)
        rw [hcongr, ← Ordinal.add_iSup,
          ← hnorm.limit_eq h1d.le (hd_lt.trans hfaω) hd_lim]
  have hF_norm : IsNormalClass 1 (prob3ToProb4 ψ f) := ⟨hmaps, hsm, hlim⟩
  refine ⟨hF_norm, fun x hx1 hxω ↦ ?_⟩
  have hderiv_norm := sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hF_norm
  have heq_val : segVal ω₁ (segDeriv ω₁ (prob3ToProb4 ψ f)) =
      segVal ω₁ f := by
    ext z
    rw [mem_segVal_segDeriv_omega1_iff hF_norm, mem_segVal_iff]
    constructor
    · rintro ⟨hz1, hzω, hfp⟩
      rcases lt_or_ge z (f 1) with hzf1 | hf1z
      · rw [prob3ToProb4_lt_first ψ hz1 hzf1] at hfp
        exact absurd hfp (hψ_bounds le_rfl one_lt_omega1 hz1 hzf1).1.ne'
      · obtain ⟨hx1', hxω', hlo, hhi⟩ := intervalBase_spec hf hf1z hzω
        rcases hlo.eq_or_lt with heq | hlt
        · exact ⟨intervalBase f z, hx1', hxω', heq⟩
        · exact absurd hfp ((hblock hx1' hxω' hlo hhi).2.2.2 hlt).ne'
    · rintro ⟨a, ha1, haω, rfl⟩
      exact ⟨hf.one_le ha1 haω, hf.lt ha1 haω, prob3ToProb4_at ψ hf ha1 haω⟩
  exact hderiv_norm.ext_of_segVal_eq hf heq_val hx1 hxω

/-- Constructive `4 → 3` transformation (§7.1, `main.tex:2137–2145`): evaluate `opF` on the
enumerating normal function of `{z ∈ Vφ₀ | y ≤ z}`. -/
noncomputable def prob4ToProb3
    (opF : (Ordinal.{0} → Ordinal.{0}) → (Ordinal.{0} → Ordinal.{0})) (y : Ordinal.{0}) :
    Ordinal.{0} → Ordinal.{0} :=
  opF (segEnum ω₁ {z ∈ segVal ω₁ (veblenPhi 0) | y ≤ z})

/-- Definitional unfolding of `prob4ToProb3`. -/
lemma prob4ToProb3_def (opF : (Ordinal.{0} → Ordinal.{0}) → (Ordinal.{0} → Ordinal.{0}))
    (y : Ordinal.{0}) :
    prob4ToProb3 opF y =
      opF (segEnum ω₁ {z ∈ segVal ω₁ (veblenPhi 0) | y ≤ z}) := by
  rw [prob4ToProb3]

/-- Correctness of `prob4ToProb3`: any solution to `Problem4` transforms into a solution to
`Problem3` (§7.1). -/
theorem prob4ToProb3_spec
    {opF : (Ordinal.{0} → Ordinal.{0}) → (Ordinal.{0} → Ordinal.{0})} (h4 : Problem4 opF) :
    Problem3 (prob4ToProb3 opF) := by
  rw [problem3_def]
  intro y hy
  obtain ⟨_, hyω, _, _⟩ := prop_of_mem_segVal_veblenPhi_zero hy
  set S : Set Ordinal.{0} := {z ∈ segVal ω₁ (veblenPhi 0) | y ≤ z}
  have hnorm0 : IsNormalClass 1 (veblenPhi 0) := veblenPhi_normal bot_le
  have hS_sub : S ⊆ Set.Ico 1 ω₁ := fun _ hz ↦ hnorm0.segVal_subset_Ico hz.1
  have hS_cof : ∀ b < ω₁, ∃ z ∈ S, b ≤ z := by
    intro b hb
    set c := max (1 : Ordinal.{0}) (max b y)
    have hc1 : 1 ≤ c := le_max_left 1 _
    have hcω : c < ω₁ := max_lt one_lt_omega1 (max_lt hb hyω)
    refine ⟨veblenPhi 0 c, ⟨⟨c, ⟨hc1, hcω⟩, rfl⟩, ?_⟩, ?_⟩
    · exact ((le_max_right b y).trans (le_max_right 1 _)).trans (hnorm0.le_apply hc1 hcω)
    · exact ((le_max_left b y).trans (le_max_right 1 _)).trans (hnorm0.le_apply hc1 hcω)
  have hS_closed : ∀ t ⊆ S, t.Nonempty → (∃ b < ω₁, ∀ z ∈ t, z ≤ b) → sSup t ∈ S := by
    intro t htS ht_ne ⟨b, hbω, hb⟩
    refine ⟨segVal_omega1_dirSupClosed hnorm0 (fun _ hz ↦ (htS hz).1) ht_ne hbω hb, ?_⟩
    have ⟨z₀, hz₀⟩ := ht_ne
    exact (htS hz₀).2.trans (le_csSup ⟨b, hb⟩ hz₀)
  have henum := isNormalOn_segEnum isRegular_aleph1 S
    (by simpa only [ord_aleph] using hS_sub)
    (by simpa only [ord_aleph] using hS_cof)
    (by simpa only [ord_aleph] using hS_closed)
  simp only [ord_aleph] at henum
  obtain ⟨hf_norm, hf_val⟩ := henum
  have hf_sub : segVal ω₁ (segEnum ω₁ S) ⊆ segVal ω₁ (veblenPhi 0) := by
    rw [hf_val]
    exact fun _ hz ↦ hz.1
  obtain ⟨hF_norm, hF_deriv⟩ := (problem4_def opF).1 h4 _ hf_norm hf_sub
  have hf1_eq : segEnum ω₁ S 1 = y := by
    have h1_mem : segEnum ω₁ S 1 ∈ segVal ω₁ (segEnum ω₁ S) :=
      ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩
    rw [hf_val] at h1_mem
    have hy_mem : y ∈ segVal ω₁ (segEnum ω₁ S) := by
      rw [hf_val]; exact ⟨hy, le_rfl⟩
    obtain ⟨x, hx1, hxω, hx_eq⟩ := mem_segVal_iff.1 hy_mem
    exact le_antisymm ((hf_norm.monotoneOn le_rfl hx1 hxω).trans_eq hx_eq) h1_mem.2
  rw [prob4ToProb3_def]
  exact ⟨hF_norm, (hF_deriv 1 le_rfl one_lt_omega1).trans hf1_eq⟩

/-- Equivalence of Problem 3 and Problem 4 (§7.1). -/
theorem sec7_equiv_3_4 : (∃ ψ, Problem3 ψ) ↔ (∃ opF, Problem4 opF) :=
  ⟨fun ⟨ψ, hψ⟩ ↦ ⟨prob3ToProb4 ψ, prob3ToProb4_spec hψ⟩,
    fun ⟨opF, h4⟩ ↦ ⟨prob4ToProb3 opF, prob4ToProb3_spec h4⟩⟩

/-! ### §7.2 Comments 1 and 2, Non-vacuity, and Joint TFAE -/

private lemma sub_lt_omega0_of_ge_epsilon {a b : Ordinal.{0}} (ha : Ordinal.epsilon 0 ≤ a)
    (hab : a ≤ b) (hb : b < Ordinal.epsilon 0 + ω) : b - a < ω := by
  by_contra! hω
  have h1 : Ordinal.epsilon 0 + ω ≤ a + (b - a) := add_le_add ha hω
  rw [Ordinal.add_sub_cancel_of_le hab] at h1
  exact hb.not_ge h1

/-- Strong form of §7.2 Comment 1 (`main.tex:2153–2163`): no ascending `ω`-sequence converging to
`Ordinal.epsilon 0 + ω` can satisfy both `(2a)` and `(2b)`, even without requiring `0 < s 0`. -/
theorem sec7_comment1_counterexample_strong :
    ¬ ∃ s : ℕ → Ordinal.{0},
      IsAscendingSeq (Ordinal.epsilon 0 + ω) s ∧
        s 0 < diffSeq s 1 ∧ ∀ n : ℕ, 1 ≤ n → diffSeq s n ≤ diffSeq s (n + 1) := by
  classical
  rintro ⟨s, hasc, h2a, h2b⟩
  have hex : ∃ m : ℕ, Ordinal.epsilon 0 ≤ s m := by
    have hlt : Ordinal.epsilon 0 < ⨆ m : ℕ, s m := by
      rw [hasc.2]; exact lt_add_of_pos_right _ omega0_pos
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hlt
    exact ⟨m, hm.le⟩
  set n₀ := Nat.find hex
  have hn₀_ge : Ordinal.epsilon 0 ≤ s n₀ := Nat.find_spec hex
  cases hn₀ : n₀ with
  | zero =>
    have hs0_ge : Ordinal.epsilon 0 ≤ s 0 := hn₀ ▸ hn₀_ge
    have hdiff1 : diffSeq s 1 < ω := by
      rw [diffSeq_apply, Nat.sub_self]
      exact sub_lt_omega0_of_ge_epsilon hs0_ge (hasc.1 Nat.zero_lt_one).le (hasc.lt 1)
    exact (hdiff1.trans (omega0_lt_epsilon 0)).not_ge (hs0_ge.trans h2a.le)
  | succ k =>
    have hsk_lt : s k < Ordinal.epsilon 0 := lt_of_not_ge fun hle ↦ by
      have hle' : n₀ ≤ k := Nat.find_le hle
      omega
    have hsk1_ge : Ordinal.epsilon 0 ≤ s (k + 1) := by
      simpa [← hn₀] using hn₀_ge
    have hprin : IsPrincipal (· + ·) (Ordinal.epsilon 0) := by
      rw [← omega0_opow_epsilon 0]
      exact isPrincipal_add_omega0_opow _
    have hadd_le : s k + Ordinal.epsilon 0 ≤ s (k + 1) := by
      rwa [hprin.add_eq_right hsk_lt]
    have hdiff_ge : Ordinal.epsilon 0 ≤ diffSeq s (k + 1) := by
      rw [diffSeq_apply, Nat.add_sub_cancel]
      exact Ordinal.le_sub_of_add_le hadd_le
    have hdiff_lt : diffSeq s (k + 2) < ω := by
      rw [diffSeq_apply, show k + 2 - 1 = k + 1 from rfl]
      exact sub_lt_omega0_of_ge_epsilon hsk1_ge (hasc.1 (Nat.lt_succ_self (k + 1))).le
        (hasc.lt (k + 2))
    have hmono := h2b (k + 1) (Nat.succ_pos k)
    exact (hdiff_lt.trans (omega0_lt_epsilon 0)).not_ge (hdiff_ge.trans hmono)

/-- §7.2 Comment 1 (`main.tex:2153–2163`): the full constrained problem (`Problem2` constraints
`(2a) ∧ (2b)`) has no solution at `Ordinal.epsilon 0 + ω`. -/
theorem sec7_comment1_counterexample :
    ¬ ∃ s : ℕ → Ordinal.{0},
      0 < s 0 ∧ IsAscendingSeq (Ordinal.epsilon 0 + ω) s ∧
        s 0 < diffSeq s 1 ∧ ∀ n : ℕ, 1 ≤ n → diffSeq s n ≤ diffSeq s (n + 1) :=
  fun ⟨s, _, hasc, h2a, h2b⟩ ↦ sec7_comment1_counterexample_strong ⟨s, hasc, h2a, h2b⟩

/-- The full constrained global problem requiring both `(2a)` and `(2b)` across all countable
limit ordinals `< ω₁` admits no solution (§7.2 Comment 1). -/
theorem not_exists_fullDiffDistSeqProblem : ¬ ∃ seq, FullDiffDistSeqProblem seq := by
  rintro ⟨seq, hfull⟩
  have hfull' := (fullDiffDistSeqProblem_def seq).1 hfull
  have h1 := (fullDistSeqProblem_def seq).1 hfull'.1
  have hε0 : Ordinal.epsilon 0 < ω₁ :=
    epsilon_lt_omega_of_lt_omega one_ne_zero (omega0_pos.trans omega_lt_omega1)
  have hlt : Ordinal.epsilon 0 + ω < ω₁ := isPrincipal_add_omega 1 hε0 omega_lt_omega1
  have hlim : IsSuccLimit (Ordinal.epsilon 0 + ω) :=
    isSuccLimit_add (Ordinal.epsilon 0) isSuccLimit_omega0
  exact sec7_comment1_counterexample ⟨seq (Ordinal.epsilon 0 + ω),
    (h1 _ hlt hlim).1, (h1 _ hlt hlim).2, (hfull'.2 _ hlt hlim).1, (hfull'.2 _ hlt hlim).2⟩

/-- Cantor-normal-form extension (§7.2 Comments 1 and 2, `main.tex:2182–2216`): given sequences
`baseSeq` on `Vφ₀`, recursively assign distinguished sequences to all limit ordinals `< ω₁`. -/
noncomputable def cnfExtend (baseSeq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    Ordinal.{0} → ℕ → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun y rec ↦
    if y ∈ segVal ω₁ (veblenPhi 0) then baseSeq y
    else if ¬ (IsSuccLimit y ∧ y < ω₁) then fun _ ↦ 0
    else
      let e := log ω y
      let q := y / ω ^ e
      let r := y % ω ^ e
      if r ≠ 0 then
        if hry : r < y then fun n ↦ ω ^ e * q + rec r hry n else fun _ ↦ 0
      else
        let q' := predOrd q
        if hωe : ω ^ e < y then fun n ↦ ω ^ e * q' + rec (ω ^ e) hωe n else fun _ ↦ 0

/-- On `Vφ₀`, `cnfExtend baseSeq` agrees with `baseSeq`. -/
@[simp]
lemma cnfExtend_mem_veblenPhi_zero (baseSeq : Ordinal.{0} → ℕ → Ordinal.{0}) {y : Ordinal.{0}}
    (hy : y ∈ segVal ω₁ (veblenPhi 0)) :
    cnfExtend baseSeq y = baseSeq y := by
  classical
  rw [cnfExtend, WellFoundedLT.fix_eq, ite_eq_left hy]

private lemma cnfExtend_decomp_props {y : Ordinal.{0}} (hyω : y < ω₁) (hy_lim : IsSuccLimit y)
    (hy0 : y ∉ segVal ω₁ (veblenPhi 0)) :
    1 ≤ log ω y ∧ log ω y < ω₁ ∧ 1 ≤ y / ω ^ log ω y ∧ y / ω ^ log ω y < ω ∧
      ω ^ log ω y * (y / ω ^ log ω y) + y % ω ^ log ω y = y ∧
      (y % ω ^ log ω y ≠ 0 →
        y % ω ^ log ω y < y ∧ IsSuccLimit (y % ω ^ log ω y) ∧ y % ω ^ log ω y < ω₁) ∧
      (y % ω ^ log ω y = 0 →
        1 < y / ω ^ log ω y ∧ ¬ IsSuccLimit (y / ω ^ log ω y) ∧
          ω ^ log ω y * predOrd (y / ω ^ log ω y) + ω ^ log ω y = y ∧
          (ω : Ordinal.{0}) ^ log ω y < y ∧
          IsSuccLimit ((ω : Ordinal.{0}) ^ log ω y) ∧
          (ω : Ordinal.{0}) ^ log ω y < ω₁) := by
  have hωy : ω ≤ y := omega0_le_of_isSuccLimit hy_lim
  have hy_ne : y ≠ 0 := hy_lim.ne_zero
  have he1 : 1 ≤ log ω y := one_le_iff_pos.2 (log_pos one_lt_omega0 hy_ne hωy)
  have heω : log ω y < ω₁ :=
    ((right_le_opow _ one_lt_omega0).trans (opow_log_le_self ω hy_ne)).trans_lt hyω
  have hq1 : 1 ≤ y / ω ^ log ω y := one_le_iff_pos.2 (div_opow_log_pos ω hy_ne)
  have hqω : y / ω ^ log ω y < ω := div_opow_log_lt y one_lt_omega0
  have hdecomp : ω ^ log ω y * (y / ω ^ log ω y) + y % ω ^ log ω y = y := div_add_mod y _
  refine ⟨he1, heω, hq1, hqω, hdecomp, ?_, ?_⟩
  · intro hr0
    have hr_lt : y % ω ^ log ω y < y := mod_opow_log_lt_self ω hy_ne
    exact ⟨hr_lt, isSuccLimit_of_add_eq hr0 (hdecomp ▸ hy_lim), hr_lt.trans hyω⟩
  · intro hr0
    have hy_eq : ω ^ log ω y * (y / ω ^ log ω y) = y := by simpa [hr0] using hdecomp
    have hq_gt1 : 1 < y / ω ^ log ω y := by
      refine hq1.lt_of_ne fun heq ↦ hy0 ?_
      rw [← hy_eq, ← heq, mul_one]
      exact mem_segVal_veblenPhi_zero_iff.2 ⟨log ω y, he1, heω, rfl⟩
    have hq_nlim : ¬ IsSuccLimit (y / ω ^ log ω y) := fun hlim ↦
      hqω.not_ge (omega0_le_of_isSuccLimit hlim)
    have hq'_eq : predOrd (y / ω ^ log ω y) + 1 = y / ω ^ log ω y :=
      predOrd_add_one hq1 hq_nlim
    have hsum_y : ω ^ log ω y * predOrd (y / ω ^ log ω y) + ω ^ log ω y = y := by
      conv_lhs => rhs; rw [← mul_one ((ω : Ordinal.{0}) ^ log ω y)]
      rw [← mul_add, hq'_eq, hy_eq]
    have hωe_lt : (ω : Ordinal.{0}) ^ log ω y < y := by
      conv_rhs => rw [← hy_eq]
      conv_lhs => rw [← mul_one ((ω : Ordinal.{0}) ^ log ω y)]
      exact (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono hq_gt1
    have hωe_lim : IsSuccLimit ((ω : Ordinal.{0}) ^ log ω y) :=
      Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans_le he1).ne'
    exact ⟨hq_gt1, hq_nlim, hsum_y, hωe_lt, hωe_lim, hωe_lt.trans hyω⟩

private lemma cnfExtend_valid {baseSeq : Ordinal.{0} → ℕ → Ordinal.{0}} (h1 : Problem1 baseSeq) :
    FullDistSeqProblem (cnfExtend baseSeq) := by
  classical
  rw [fullDistSeqProblem_def]
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro hyω hy_lim
    by_cases hy0 : y ∈ segVal ω₁ (veblenPhi 0)
    · rw [cnfExtend_mem_veblenPhi_zero baseSeq hy0]
      exact (problem1_def baseSeq).1 h1 y hy0
    · obtain ⟨_, _, _, _, hdecomp, hrem_ne, hrem_eq⟩ := cnfExtend_decomp_props hyω hy_lim hy0
      have hcond : IsSuccLimit y ∧ y < ω₁ := ⟨hy_lim, hyω⟩
      rw [cnfExtend, WellFoundedLT.fix_eq, ite_eq_right hy0, ite_eq_right (not_not.2 hcond)]
      dsimp only
      by_cases hr0 : y % ω ^ log ω y ≠ 0
      · obtain ⟨hr_lt, hr_lim, hr_ω1⟩ := hrem_ne hr0
        rw [ite_eq_left hr0, dite_eq_left hr_lt]
        obtain ⟨ih0, ih_sm, ih_sup⟩ := ih (y % ω ^ log ω y) hr_lt hr_ω1 hr_lim
        refine ⟨ih0.trans_le le_add_self, fun a b hab ↦ (add_lt_add_iff_left _).2 (ih_sm hab), ?_⟩
        change (⨆ n : ℕ, ω ^ log ω y * (y / ω ^ log ω y) +
          cnfExtend baseSeq (y % ω ^ log ω y) n) = y
        rw [← Ordinal.add_iSup, ih_sup, hdecomp]
      · push Not at hr0
        obtain ⟨_, _, hsum_y, hωe_lt, hωe_lim, hωe_ω1⟩ := hrem_eq hr0
        rw [ite_eq_right (not_not.2 hr0), dite_eq_left hωe_lt]
        obtain ⟨ih0, ih_sm, ih_sup⟩ := ih (ω ^ log ω y) hωe_lt hωe_ω1 hωe_lim
        refine ⟨ih0.trans_le le_add_self, fun a b hab ↦ (add_lt_add_iff_left _).2 (ih_sm hab), ?_⟩
        change (⨆ n : ℕ, ω ^ log ω y * predOrd (y / ω ^ log ω y) +
          cnfExtend baseSeq (ω ^ log ω y) n) = y
        rw [← Ordinal.add_iSup, ih_sup, hsum_y]

private lemma cnfExtend_diff {baseSeq : Ordinal.{0} → ℕ → Ordinal.{0}} (h2 : Problem2 baseSeq) :
    ∀ y < ω₁, IsSuccLimit y → ∀ n : ℕ, 1 ≤ n →
      diffSeq (cnfExtend baseSeq y) n ≤ diffSeq (cnfExtend baseSeq y) (n + 1) := by
  classical
  have h2' := (problem2_def baseSeq).1 h2
  have hvalid := (fullDistSeqProblem_def _).1 (cnfExtend_valid h2'.1)
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro hyω hy_lim n hn
    by_cases hy0 : y ∈ segVal ω₁ (veblenPhi 0)
    · rw [cnfExtend_mem_veblenPhi_zero baseSeq hy0]
      exact (h2'.2 y hy0).2 n hn
    · obtain ⟨_, _, _, _, _, hrem_ne, hrem_eq⟩ := cnfExtend_decomp_props hyω hy_lim hy0
      have hcond : IsSuccLimit y ∧ y < ω₁ := ⟨hy_lim, hyω⟩
      have hfix : cnfExtend baseSeq y =
          if y % ω ^ log ω y ≠ 0 then
            if hry : y % ω ^ log ω y < y then
              fun k ↦ ω ^ log ω y * (y / ω ^ log ω y) + cnfExtend baseSeq (y % ω ^ log ω y) k
            else fun _ ↦ 0
          else
            if hωe : ω ^ log ω y < y then
              fun k ↦ ω ^ log ω y * predOrd (y / ω ^ log ω y) + cnfExtend baseSeq (ω ^ log ω y) k
            else fun _ ↦ 0 := by
        rw [cnfExtend, WellFoundedLT.fix_eq, ite_eq_right hy0, ite_eq_right (not_not.2 hcond)]
      rw [hfix]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
      rw [Nat.succ_eq_add_one]
      by_cases hr0 : y % ω ^ log ω y ≠ 0
      · obtain ⟨hr_lt, hr_lim, hr_ω1⟩ := hrem_ne hr0
        rw [ite_eq_left hr0, dite_eq_left hr_lt]
        have hsm := (hvalid _ hr_ω1 hr_lim).2.1
        have hih := ih _ hr_lt hr_ω1 hr_lim (m + 1) (Nat.succ_pos m)
        rw [diffSeq_apply, diffSeq_apply, Nat.add_sub_cancel, Nat.add_sub_cancel] at hih ⊢
        rw [ord_add_sub_add_cancel (hsm (Nat.lt_succ_self m)).le,
          ord_add_sub_add_cancel (hsm (Nat.lt_succ_self (m + 1))).le]
        exact hih
      · push Not at hr0
        obtain ⟨_, _, _, hωe_lt, hωe_lim, hωe_ω1⟩ := hrem_eq hr0
        rw [ite_eq_right (not_not.2 hr0), dite_eq_left hωe_lt]
        have hsm := (hvalid _ hωe_ω1 hωe_lim).2.1
        have hih := ih _ hωe_lt hωe_ω1 hωe_lim (m + 1) (Nat.succ_pos m)
        rw [diffSeq_apply, diffSeq_apply, Nat.add_sub_cancel, Nat.add_sub_cancel] at hih ⊢
        rw [ord_add_sub_add_cancel (hsm (Nat.lt_succ_self m)).le,
          ord_add_sub_add_cancel (hsm (Nat.lt_succ_self (m + 1))).le]
        exact hih

/-- Constructive extension of a `Problem1` solution on `Vφ₀` to all countable limit ordinals
`< ω₁` (§7.2 Comment 2, `main.tex:2199–2217`). -/
noncomputable def prob1ToFullDistSeq (seq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    Ordinal.{0} → ℕ → Ordinal.{0} :=
  cnfExtend seq

/-- Definitional unfolding of `prob1ToFullDistSeq`. -/
lemma prob1ToFullDistSeq_def (seq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    prob1ToFullDistSeq seq = cnfExtend seq := by
  rw [prob1ToFullDistSeq]

/-- Correctness of `prob1ToFullDistSeq` (§7.2 Comment 2). -/
theorem prob1ToFullDistSeq_spec {seq : Ordinal.{0} → ℕ → Ordinal.{0}} (h1 : Problem1 seq) :
    FullDistSeqProblem (prob1ToFullDistSeq seq) := by
  rw [prob1ToFullDistSeq_def]
  exact cnfExtend_valid h1

/-- Restriction of a `FullDistSeqProblem` solution to `Vφ₀` solves `Problem1` (§7.2 Comment 2). -/
lemma fullDistSeq_to_prob1 {seq : Ordinal.{0} → ℕ → Ordinal.{0}} (hf : FullDistSeqProblem seq) :
    Problem1 seq := by
  rw [problem1_def]
  intro y hy
  obtain ⟨_, hyω, hy_lim, _⟩ := prop_of_mem_segVal_veblenPhi_zero hy
  exact (fullDistSeqProblem_def seq).1 hf y hyω hy_lim

/-- §7.2 Comment 2 (`main.tex:2199–2217`): `Problem1` on `Vφ₀` is equivalent to
`FullDistSeqProblem` on all countable limit ordinals `< ω₁`. -/
theorem sec7_comment2_equiv : (∃ seq, Problem1 seq) ↔ (∃ seq, FullDistSeqProblem seq) :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨prob1ToFullDistSeq s, prob1ToFullDistSeq_spec hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨s, fullDistSeq_to_prob1 hs⟩⟩

/-- Constructive §7.2 Comment 1 transformation (`main.tex:2165–2198`): extend `prob1ToProb2 seq`
on `Vφ₀` to a `WeakDiffDistSeqProblem` solution satisfying `(2b)` for all limit ordinals `< ω₁`.
-/
noncomputable def distSeqToProb2bOnly (seq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    Ordinal.{0} → ℕ → Ordinal.{0} :=
  cnfExtend (prob1ToProb2 seq)

/-- Definitional unfolding of `distSeqToProb2bOnly`. -/
lemma distSeqToProb2bOnly_def (seq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    distSeqToProb2bOnly seq = cnfExtend (prob1ToProb2 seq) := by
  rw [distSeqToProb2bOnly]

/-- Correctness of `distSeqToProb2bOnly` (§7.2 Comment 1). -/
theorem distSeqToProb2bOnly_spec {seq : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hf : FullDistSeqProblem seq) : WeakDiffDistSeqProblem (distSeqToProb2bOnly seq) := by
  have h2 := prob1ToProb2_spec (fullDistSeq_to_prob1 hf)
  rw [distSeqToProb2bOnly_def, weakDiffDistSeqProblem_def]
  exact ⟨cnfExtend_valid ((problem2_def _).1 h2).1, cnfExtend_diff h2⟩

/-- §7.2 Comment 1 (`main.tex:2165–2198`): dropping `(2a)` yields a problem equivalent to
`FullDistSeqProblem`. -/
theorem sec7_comment1_equiv_2b :
    (∃ seq, FullDistSeqProblem seq) ↔ (∃ seq, WeakDiffDistSeqProblem seq) :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨distSeqToProb2bOnly s, distSeqToProb2bOnly_spec hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨s, ((weakDiffDistSeqProblem_def s).1 hs).1⟩⟩

/-- Non-vacuity of the §7 problem formulations: every countable limit ordinal `< ω₁` has
cofinality `ℵ₀`, so `FullDistSeqProblem` admits a solution in ZFC. -/
theorem exists_fullDistSeqProblem : ∃ seq, FullDistSeqProblem seq := by
  classical
  have hex : ∀ y : Ordinal.{0}, y < ω₁ → IsSuccLimit y →
      ∃ s : ℕ → Ordinal.{0}, 0 < s 0 ∧ IsAscendingSeq y s := by
    intro y hyω hy_lim
    have h2nd : IsSecondKind y := ⟨hy_lim, cof_eq_aleph0_of_isSuccLimit hy_lim hyω⟩
    obtain ⟨f, hf_sm, hf_sup⟩ := (isSecondKind_iff_exists_seq_nat y).1 h2nd
    refine ⟨fun n ↦ f (n + 1), bot_le.trans_lt (hf_sm Nat.zero_lt_one),
      fun a b hab ↦ hf_sm (Nat.add_lt_add_right hab 1), ?_⟩
    rw [hf_sup]
    refine le_antisymm (Ordinal.iSup_le fun n ↦ Ordinal.le_iSup f (n + 1))
      (Ordinal.iSup_le fun n ↦ ?_)
    exact (hf_sm (Nat.lt_succ_self n)).le.trans (Ordinal.le_iSup (fun k : ℕ ↦ f (k + 1)) n)
  refine ⟨fun y ↦ if h : y < ω₁ ∧ IsSuccLimit y then (hex y h.1 h.2).choose else fun _ ↦ 0, ?_⟩
  rw [fullDistSeqProblem_def]
  intro y hyω hy_lim
  have hcond : y < ω₁ ∧ IsSuccLimit y := ⟨hyω, hy_lim⟩
  simpa only [dite_eq_left hcond] using (hex y hyω hy_lim).choose_spec

/-- Full joint equivalence of the §7.1 and §7.2 problems (`Problem1`, `Problem2`, `Problem3`,
`Problem4`, `FullDistSeqProblem`, `WeakDiffDistSeqProblem`). -/
theorem sec7_problems_tfae :
    List.TFAE
      [∃ s, Problem1 s,
       ∃ s, Problem2 s,
       ∃ ψ, Problem3 ψ,
       ∃ F, Problem4 F,
       ∃ s, FullDistSeqProblem s,
       ∃ s, WeakDiffDistSeqProblem s] := by
  refine List.tfae_of_forall (b := ∃ s, Problem1 s) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact sec7_equiv_1_2.symm
  · exact (sec7_equiv_1_2.trans sec7_equiv_2_3).symm
  · exact ((sec7_equiv_1_2.trans sec7_equiv_2_3).trans sec7_equiv_3_4).symm
  · exact sec7_comment2_equiv.symm
  · exact (sec7_comment2_equiv.trans sec7_comment1_equiv_2b).symm

end Papers.arxiv_1903_04609
