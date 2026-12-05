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

public import Papers.arxiv_1903_04609.VeblenDistSeq

/-!
# Equivalences Between Distinguished Sequences and Normal-Function Problems (§7.1)

This module formalizes the §7.1 problem formulations of Heinz Bachmann (1950), `arXiv:1903.04609`,
together with the constructive equivalences `1 ↔ 2` and `2 ↔ 3` (and the literal counterexamples
and repairs in `1 → 2` and `3 → 2`; `3 ↔ 4`, Comments 1–2, and the joint equivalence theorem
appear in `EquivalenceComments.lean`).

## Main declarations

- `diffSeq`: difference sequence `Δ s n = s n - s (n - 1)`.
- `Problem1`, `Problem2`, `Problem3`, `Problem4`: the four §7.1 problems on `Vφ₀`.
- `FullDistSeqProblem`, `WeakDiffDistSeqProblem`, `FullDiffDistSeqProblem`: global countable-limit
  formulations for §7.2.
- `erratum_sec7_1to2_literal`, `prob1ToProb2`, `prob1ToProb2_spec`, `prob2ToProb1`,
  `sec7_equiv_1_2`: constructive equivalence `1 ↔ 2` and literal `1 → 2` counterexample.
- `prob2ToProb3`, `prob2ToProb3_spec`, `erratum_sec7_3to2_literal`, `prob3ToProb2`,
  `prob3ToProb2_spec`, `sec7_equiv_2_3`: constructive equivalence `2 ↔ 3` and literal `3 → 2`
  counterexample.

## Source correspondence

Corresponds to `main.tex`, §7.1 (lines 1987–2120).

## Formalization notes

- §7.1 (`main.tex:2040`): sets `y_n = ω^{x'} * (1 + n)`, which yields `Δ y₁ = ω^{x'} = y₀` and
  violates `y₀ < Δ y₁` (`erratum_sec7_1to2_literal`); repaired via `ω^{x'} * (1 + 2 * n)`.
- §7.1 (`main.tex:2072`): prints `1 ≤ x < Δ y₀` instead of `1 ≤ x < Δ y_{n+1}` (and `ψ_n` for
  `ψ_y`).
- §7.1 (`main.tex:2113–2118`): sets `y_n = ψ_y^n(1)`, which yields `1 ≤ ψ_y(1) - 1` rather than
  `1 < ψ_y(1) - 1` (`erratum_sec7_3to2_literal`); repaired via `(ψ y ∘ ψ y)^[n] 1`.
-/

public section

namespace Papers.arxiv_1903_04609

open Cardinal Order Ordinal Set
open scoped Ordinal

/-! ### Private ordinal and normal-function helpers -/

private lemma one_lt_omega1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1

private lemma isSuccLimit_of_add_eq {a r : Ordinal.{0}} (hr : r ≠ 0)
    (h : IsSuccLimit (a + r)) : IsSuccLimit r := by
  rcases zero_or_succ_or_isSuccLimit r with rfl | ⟨w, rfl⟩ | hw
  · exact absurd rfl hr
  · rw [succ_eq_add_one, ← add_assoc, ← succ_eq_add_one] at h
    exact absurd h (not_isSuccLimit_succ _)
  · exact hw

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

private lemma ord_mul_two (a : Ordinal.{0}) : a * 2 = a + a := by
  rw [← one_add_one_eq_two, mul_add, mul_one]

private lemma iSup_Ico_one_eq_self {d : Ordinal.{0}} (hd : IsSuccLimit d) :
    (⨆ t : Set.Ico 1 d, t.1) = d := by
  have h1d : 1 < d := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hd)
  refine le_antisymm (Ordinal.iSup_le fun t ↦ t.2.2.le) (le_of_forall_lt fun u hu ↦ ?_)
  have hu1 : max (1 : Ordinal.{0}) (u + 1) < d := max_lt h1d (hd.add_one_lt hu)
  exact lt_of_lt_of_le (lt_add_one u) (le_trans (le_max_right (1 : Ordinal.{0}) (u + 1))
    (Ordinal.le_iSup (fun t : Set.Ico 1 d ↦ t.1) ⟨max 1 (u + 1), le_max_left 1 _, hu1⟩))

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

private lemma segDeriv_one_eq_iSup_of_one_lt {f : Ordinal.{0} → Ordinal.{0}}
    (hf : IsNormalClass 1 f) (hf1 : 1 < f 1) :
    segDeriv ω₁ f 1 = ⨆ n : ℕ, f^[n] 1 ∧ StrictMono (fun n : ℕ ↦ f^[n] 1) := by
  have hico : ∀ n : ℕ, 1 ≤ f^[n] 1 ∧ f^[n] 1 < ω₁ := fun n ↦ by
    induction n with
    | zero => exact ⟨le_rfl, one_lt_omega1⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact hf.mapsTo ih.1 ih.2
  have hsm : StrictMono (fun n : ℕ ↦ f^[n] 1) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    induction n with
    | zero => simpa using hf1
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hf.strictMonoOn (hico _).1 ih (hico _).2
  have hext : ∀ n : ℕ, (segExtend ω₁ f)^[n] 1 = f^[n] 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact segExtend_of_Ico (hico n).1 (hico n).2
  refine ⟨?_, hsm⟩
  rw [segDeriv_def, show (1 : Ordinal.{0}) = 0 + 1 from (zero_add 1).symm,
    Ordinal.deriv_add_one, Ordinal.deriv_zero_right,
    Ordinal.nfp_eq_self segExtend_zero, zero_add, ← Ordinal.iSup_iterate_eq_nfp]
  simp_rw [hext]

/-! ### §7.1 Differences, value-set characterization, and the four problems -/

/-- Difference sequence `Δ s n = s n - s (n - 1)` for a sequence of ordinals (§7.1). -/
noncomputable def diffSeq (s : ℕ → Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  s n - s (n - 1)

/-- Definitional unfolding of `diffSeq`. -/
lemma diffSeq_def (s : ℕ → Ordinal.{0}) :
    diffSeq s = fun n ↦ s n - s (n - 1) := by
  ext n; rw [diffSeq]

/-- Evaluation of `diffSeq` at index `n`. -/
@[simp]
lemma diffSeq_apply (s : ℕ → Ordinal.{0}) (n : ℕ) :
    diffSeq s n = s n - s (n - 1) := by
  rw [diffSeq]

/-- Characterization of `segVal ω₁ (veblenPhi 0)`: ordinals `ω ^ x` with `1 ≤ x < ω₁`. -/
lemma mem_segVal_veblenPhi_zero_iff {y : Ordinal.{0}} :
    y ∈ segVal ω₁ (veblenPhi 0) ↔ ∃ x, 1 ≤ x ∧ x < ω₁ ∧ (ω : Ordinal.{0}) ^ x = y := by
  simp only [mem_segVal_iff, veblenPhi_zero]

/-- Every member of `segVal ω₁ (veblenPhi 0)` is a countable limit ordinal at least `ω`. -/
lemma prop_of_mem_segVal_veblenPhi_zero {y : Ordinal.{0}}
    (hy : y ∈ segVal ω₁ (veblenPhi 0)) :
    ω ≤ y ∧ y < ω₁ ∧ IsSuccLimit y ∧ IsPrincipal (· + ·) y := by
  obtain ⟨x, hx1, hxω, rfl⟩ := mem_segVal_veblenPhi_zero_iff.1 hy
  have hnorm0 := veblenPhi_normal (bot_le : (0 : Ordinal.{0}) ≤ ω₁ ^ ω₁ + 1)
  have hy_lt : (ω : Ordinal.{0}) ^ x < ω₁ := by
    simpa [veblenPhi_zero] using hnorm0.lt hx1 hxω
  refine ⟨?_, hy_lt, veblenPhi_isSuccLimit bot_le hy, isPrincipal_add_omega0_opow x⟩
  simpa using (isNormal_opow one_lt_omega0).monotone hx1

/-- Problem 1 (§7.1): assign an ascending `ω`-sequence starting above `0` to every `y ∈ Vφ₀`. -/
def Problem1 (seq : Ordinal.{0} → ℕ → Ordinal.{0}) : Prop :=
  ∀ y ∈ segVal ω₁ (veblenPhi 0), 0 < seq y 0 ∧ IsAscendingSeq y (seq y)

/-- Definitional unfolding of `Problem1`. -/
lemma problem1_def (seq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    Problem1 seq ↔
      ∀ y ∈ segVal ω₁ (veblenPhi 0), 0 < seq y 0 ∧ IsAscendingSeq y (seq y) :=
  Iff.rfl

/-- Problem 2 (§7.1): Problem 1 together with `y₀ < Δ y₁` (2a) and `Δ y_n ≤ Δ y_{n+1}` (2b). -/
def Problem2 (seq : Ordinal.{0} → ℕ → Ordinal.{0}) : Prop :=
  Problem1 seq ∧
    ∀ y ∈ segVal ω₁ (veblenPhi 0),
      seq y 0 < diffSeq (seq y) 1 ∧
        ∀ n : ℕ, 1 ≤ n → diffSeq (seq y) n ≤ diffSeq (seq y) (n + 1)

/-- Definitional unfolding of `Problem2`. -/
lemma problem2_def (seq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    Problem2 seq ↔
      Problem1 seq ∧
        ∀ y ∈ segVal ω₁ (veblenPhi 0),
          seq y 0 < diffSeq (seq y) 1 ∧
            ∀ n : ℕ, 1 ≤ n → diffSeq (seq y) n ≤ diffSeq (seq y) (n + 1) :=
  Iff.rfl

/-- Problem 3 (§7.1): assign to every `y ∈ Vφ₀` a class-1 normal function `ψ y` with first
critical point `y`. -/
def Problem3 (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) : Prop :=
  ∀ y ∈ segVal ω₁ (veblenPhi 0),
    IsNormalClass 1 (ψ y) ∧ segDeriv ω₁ (ψ y) 1 = y

/-- Definitional unfolding of `Problem3`. -/
lemma problem3_def (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) :
    Problem3 ψ ↔
      ∀ y ∈ segVal ω₁ (veblenPhi 0),
        IsNormalClass 1 (ψ y) ∧ segDeriv ω₁ (ψ y) 1 = y :=
  Iff.rfl

/-- Problem 4 (§7.1): assign to every class-1 normal function `f` whose values lie in `Vφ₀` an
antiderivative `F` normal of class `1` with `segDeriv ω₁ F x = f x` on `[1, ω₁)`. -/
def Problem4 (opF : (Ordinal.{0} → Ordinal.{0}) → (Ordinal.{0} → Ordinal.{0})) : Prop :=
  ∀ f, IsNormalClass 1 f → segVal ω₁ f ⊆ segVal ω₁ (veblenPhi 0) →
    IsNormalClass 1 (opF f) ∧
      ∀ x, 1 ≤ x → x < ω₁ → segDeriv ω₁ (opF f) x = f x

/-- Definitional unfolding of `Problem4`. -/
lemma problem4_def (opF : (Ordinal.{0} → Ordinal.{0}) → (Ordinal.{0} → Ordinal.{0})) :
    Problem4 opF ↔
      ∀ f, IsNormalClass 1 f → segVal ω₁ f ⊆ segVal ω₁ (veblenPhi 0) →
        IsNormalClass 1 (opF f) ∧
          ∀ x, 1 ≤ x → x < ω₁ → segDeriv ω₁ (opF f) x = f x :=
  Iff.rfl

/-- Global distinguished-sequence problem across all countable limit ordinals `< ω₁` (§7.2). -/
def FullDistSeqProblem (seq : Ordinal.{0} → ℕ → Ordinal.{0}) : Prop :=
  ∀ y < ω₁, IsSuccLimit y → 0 < seq y 0 ∧ IsAscendingSeq y (seq y)

/-- Definitional unfolding of `FullDistSeqProblem`. -/
lemma fullDistSeqProblem_def (seq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    FullDistSeqProblem seq ↔
      ∀ y < ω₁, IsSuccLimit y → 0 < seq y 0 ∧ IsAscendingSeq y (seq y) :=
  Iff.rfl

/-- Weakly constrained global distinguished-sequence problem retaining only condition (2b) across
all limit ordinals `< ω₁` (§7.2 Comment 1). -/
def WeakDiffDistSeqProblem (seq : Ordinal.{0} → ℕ → Ordinal.{0}) : Prop :=
  FullDistSeqProblem seq ∧
    ∀ y < ω₁, IsSuccLimit y → ∀ n : ℕ, 1 ≤ n → diffSeq (seq y) n ≤ diffSeq (seq y) (n + 1)

/-- Definitional unfolding of `WeakDiffDistSeqProblem`. -/
lemma weakDiffDistSeqProblem_def (seq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    WeakDiffDistSeqProblem seq ↔
      FullDistSeqProblem seq ∧
        ∀ y < ω₁, IsSuccLimit y → ∀ n : ℕ, 1 ≤ n → diffSeq (seq y) n ≤ diffSeq (seq y) (n + 1) :=
  Iff.rfl

/-- Full constrained distinguished-sequence problem requiring both (2a) and (2b) across all limit
ordinals `< ω₁` (§7.2 Comment 1). -/
def FullDiffDistSeqProblem (seq : Ordinal.{0} → ℕ → Ordinal.{0}) : Prop :=
  FullDistSeqProblem seq ∧
    ∀ y < ω₁, IsSuccLimit y →
      seq y 0 < diffSeq (seq y) 1 ∧
        ∀ n : ℕ, 1 ≤ n → diffSeq (seq y) n ≤ diffSeq (seq y) (n + 1)

/-- Definitional unfolding of `FullDiffDistSeqProblem`. -/
lemma fullDiffDistSeqProblem_def (seq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    FullDiffDistSeqProblem seq ↔
      FullDistSeqProblem seq ∧
        ∀ y < ω₁, IsSuccLimit y →
          seq y 0 < diffSeq (seq y) 1 ∧
            ∀ n : ℕ, 1 ≤ n → diffSeq (seq y) n ≤ diffSeq (seq y) (n + 1) :=
  Iff.rfl

/-! ### §7.1 Equivalence 1 ↔ 2 and literal `1 → 2` counterexample -/

/-- Counterexample to the literal formula `y_n = ω^{x'} * (1 + n)` in §7.1 (`main.tex:2040`):
at `y = ω = ω ^ (0 + 1)`, `s n = ω ^ 0 * (1 + n)` is ascending with `0 < s 0`, yet
`s 0 = 1 = diffSeq s 1`, failing `s 0 < diffSeq s 1`. -/
theorem erratum_sec7_1to2_literal :
    let s : ℕ → Ordinal.{0} := fun n ↦ ω ^ (0 : Ordinal.{0}) * (1 + (n : Ordinal.{0}))
    (ω : Ordinal.{0}) ∈ segVal ω₁ (veblenPhi 0) ∧
      0 < s 0 ∧ IsAscendingSeq ω s ∧ ¬ (s 0 < diffSeq s 1) := by
  intro s
  have hω_mem : (ω : Ordinal.{0}) ∈ segVal ω₁ (veblenPhi 0) :=
    mem_segVal_veblenPhi_zero_iff.2 ⟨1, le_rfl, one_lt_omega1, opow_one _⟩
  have hs_eq : ∀ n : ℕ, s n = 1 + (n : Ordinal.{0}) := fun n ↦ by
    dsimp only [s]; rw [opow_zero, one_mul]
  have hsup : (⨆ n : ℕ, s n) = ω := by
    simp_rw [hs_eq]
    refine le_antisymm (Ordinal.iSup_le fun n ↦ ?_) (le_of_forall_lt fun z hz ↦ ?_)
    · exact (isPrincipal_add_omega0 one_lt_omega0 (natCast_lt_omega0 n)).le
    · obtain ⟨m, rfl⟩ := lt_omega0.1 hz
      have hlt : (m : Ordinal.{0}) < ((m + 1 : ℕ) : Ordinal.{0}) :=
        Nat.cast_lt.2 (Nat.lt_succ_self m)
      exact hlt.trans_le ((le_add_self : ((m + 1 : ℕ) : Ordinal.{0}) ≤ 1 + (m + 1 : ℕ)).trans
        (Ordinal.le_iSup (fun n : ℕ ↦ (1 : Ordinal.{0}) + n) (m + 1)))
  have hasc : IsAscendingSeq ω s := by
    rw [isAscendingSeq_def]
    refine ⟨fun a b hab ↦ ?_, hsup⟩
    rw [hs_eq, hs_eq]
    exact (add_lt_add_iff_left 1).2 (Nat.cast_lt.2 hab)
  have hs0 : s 0 = 1 := by rw [hs_eq]; simp
  have hs1 : s 1 = 1 + 1 := by rw [hs_eq]; simp
  have hnot : ¬ (s 0 < diffSeq s 1) := by
    simp only [diffSeq_apply, Nat.sub_self, hs0, hs1, Ordinal.add_sub_cancel]
    exact lt_irrefl 1
  exact ⟨hω_mem, by rw [hs0]; exact zero_lt_one, hasc, hnot⟩

private noncomputable def minExp (s : ℕ → Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  sInf {e : Ordinal.{0} | 1 ≤ e ∧ s n ≤ ω ^ e}

private lemma minExp_nonempty (s : ℕ → Ordinal.{0}) (n : ℕ) :
    ({e : Ordinal.{0} | 1 ≤ e ∧ s n ≤ ω ^ e}).Nonempty :=
  ⟨max 1 (s n), le_max_left 1 (s n),
    (Ordinal.right_le_opow (s n) one_lt_omega0).trans
      ((isNormal_opow one_lt_omega0).monotone (le_max_right 1 (s n)))⟩

private lemma minExp_spec (s : ℕ → Ordinal.{0}) (n : ℕ) :
    1 ≤ minExp s n ∧ s n ≤ ω ^ minExp s n :=
  csInf_mem (minExp_nonempty s n)

private lemma minExp_le {s : ℕ → Ordinal.{0}} {n : ℕ} {e : Ordinal.{0}} (he1 : 1 ≤ e)
    (hle : s n ≤ ω ^ e) : minExp s n ≤ e :=
  csInf_le' ⟨he1, hle⟩

private lemma minExp_mono {s : ℕ → Ordinal.{0}} (hs : StrictMono s) {m n : ℕ} (hmn : m ≤ n) :
    minExp s m ≤ minExp s n :=
  minExp_le (minExp_spec s n).1 ((hs.monotone hmn).trans (minExp_spec s n).2)

private noncomputable def compressIdx (s : ℕ → Ordinal.{0}) : ℕ → ℕ
  | 0 => 0
  | k + 1 => by
    classical
    exact let i := compressIdx s k
      if h : ∃ m : ℕ, minExp s i < minExp s m then Nat.find h else i + 1

private lemma compressIdx_succ_spec {s : ℕ → Ordinal.{0}} {k : ℕ}
    (h : ∃ m : ℕ, minExp s (compressIdx s k) < minExp s m) :
    minExp s (compressIdx s k) < minExp s (compressIdx s (k + 1)) := by
  classical
  change minExp s (compressIdx s k) < minExp s
    (let i := compressIdx s k
      if h' : ∃ m : ℕ, minExp s i < minExp s m then Nat.find h' else i + 1)
  dsimp only
  rw [dite_eq_left h]
  exact Nat.find_spec h

/-- Constructive `1 → 2` transformation (§7.1, repairing `main.tex:2040`): for successor
exponents `y = ω ^ (x' + 1)` it uses `ω ^ x' * (1 + 2 * n)`, and for limit exponents `y = ω ^ x`
it extracts the strictly ascending sequence of minimal bounding powers `ω ^ e_n`. -/
noncomputable def prob1ToProb2 (seq : Ordinal.{0} → ℕ → Ordinal.{0})
    (y : Ordinal.{0}) (n : ℕ) : Ordinal.{0} := by
  classical
  exact let x := log ω y
    if IsSuccLimit x then ω ^ minExp (seq y) (compressIdx (seq y) n)
    else ω ^ predOrd x * (1 + 2 * (n : Ordinal.{0}))

/-- Evaluation of `prob1ToProb2` at a successor-exponent power `ω ^ (x' + 1)`. -/
lemma prob1ToProb2_opow_add_one (seq : Ordinal.{0} → ℕ → Ordinal.{0}) (x' : Ordinal.{0})
    (n : ℕ) :
    prob1ToProb2 seq (ω ^ (x' + 1)) n = ω ^ x' * (1 + 2 * (n : Ordinal.{0})) := by
  classical
  have hlog : log ω ((ω : Ordinal.{0}) ^ (x' + 1)) = x' + 1 := log_opow one_lt_omega0 _
  have hnlim : ¬ IsSuccLimit (x' + 1) := succ_eq_add_one x' ▸ not_isSuccLimit_succ x'
  have hpred : predOrd (x' + 1) = x' := by
    have h := predOrd_add_one le_add_self hnlim
    rw [← succ_eq_add_one, ← succ_eq_add_one] at h
    exact Order.succ_eq_succ_iff.1 h
  simp only [prob1ToProb2, hlog, ite_eq_right hnlim, hpred]

/-- Correctness of `prob1ToProb2`: any solution to `Problem1` transforms into a solution to
`Problem2` (§7.1). -/
theorem prob1ToProb2_spec {seq : Ordinal.{0} → ℕ → Ordinal.{0}} (h1 : Problem1 seq) :
    Problem2 (prob1ToProb2 seq) := by
  classical
  have h1_body : ∀ y ∈ segVal ω₁ (veblenPhi 0),
      (0 < prob1ToProb2 seq y 0 ∧ IsAscendingSeq y (prob1ToProb2 seq y)) ∧
        prob1ToProb2 seq y 0 < diffSeq (prob1ToProb2 seq y) 1 ∧
        ∀ n : ℕ, 1 ≤ n →
          diffSeq (prob1ToProb2 seq y) n ≤ diffSeq (prob1ToProb2 seq y) (n + 1) := by
    intro y hy
    obtain ⟨x, hx1, _, hxy⟩ := mem_segVal_veblenPhi_zero_iff.1 hy
    have hpow : y = ω ^ x := hxy.symm
    have hlog : log ω y = x := by rw [hpow, log_opow one_lt_omega0]
    by_cases hxlim : IsSuccLimit x
    · have hfun : ∀ k : ℕ, prob1ToProb2 seq y k = ω ^ minExp (seq y) (compressIdx (seq y) k) :=
        fun k ↦ by simp only [prob1ToProb2, hlog, ite_eq_left hxlim]
      obtain ⟨_, hasc⟩ := h1 y hy
      have hmin_lt : ∀ n : ℕ, minExp (seq y) n < x := fun n ↦ by
        have hlt_y : seq y n < ω ^ x := hpow ▸ hasc.lt n
        rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hxlim] at hlt_y
        obtain ⟨e, he⟩ := Ordinal.lt_iSup_iff.1 hlt_y
        have h1x : 1 < x := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hxlim)
        exact (minExp_le (le_max_left 1 e.1)
          (he.le.trans ((isNormal_opow one_lt_omega0).monotone (le_max_right 1 e.1)))).trans_lt
          (max_lt h1x e.2)
      have hjump : ∀ i : ℕ, ∃ m : ℕ, minExp (seq y) i < minExp (seq y) m := fun i ↦ by
        have hlt : ω ^ minExp (seq y) i < ⨆ m : ℕ, seq y m := by
          conv_rhs => rw [hasc.2, hpow]
          exact (opow_lt_opow_iff_right one_lt_omega0).2 (hmin_lt i)
        obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hlt
        exact ⟨m, (opow_lt_opow_iff_right one_lt_omega0).1
          (hm.trans_le (minExp_spec (seq y) m).2)⟩
      have hcomp_step : ∀ k : ℕ,
          minExp (seq y) (compressIdx (seq y) k) < minExp (seq y) (compressIdx (seq y) (k + 1)) ∧
            compressIdx (seq y) k < compressIdx (seq y) (k + 1) := fun k ↦ by
        have hlt_min := compressIdx_succ_spec (hjump (compressIdx (seq y) k))
        have hlt_idx : compressIdx (seq y) k < compressIdx (seq y) (k + 1) := by
          by_contra! hle
          exact hlt_min.not_ge (minExp_mono hasc.1 hle)
        exact ⟨hlt_min, hlt_idx⟩
      have hle_comp : ∀ k : ℕ, k ≤ compressIdx (seq y) k := fun k ↦ by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact ih.trans_lt (hcomp_step k).2
      have hmin_sm : StrictMono fun k : ℕ ↦ minExp (seq y) (compressIdx (seq y) k) :=
        strictMono_nat_of_lt_succ fun k ↦ (hcomp_step k).1
      have hsm : StrictMono (prob1ToProb2 seq y) := fun a b hab ↦ by
        rw [hfun a, hfun b]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (hmin_sm hab)
      have hsup : (⨆ k : ℕ, prob1ToProb2 seq y k) = y := by
        refine le_antisymm (Ordinal.iSup_le fun k ↦ ?_) ?_
        · rw [hfun k]
          conv_rhs => rw [hpow]
          exact ((opow_lt_opow_iff_right one_lt_omega0).2 (hmin_lt _)).le
        · conv_lhs => rw [← hasc.2]
          refine Ordinal.iSup_le fun n ↦ ?_
          have h1n : seq y n ≤ prob1ToProb2 seq y n := by
            rw [hfun n]
            exact (minExp_spec (seq y) n).2.trans
              ((isNormal_opow one_lt_omega0).monotone (minExp_mono hasc.1 (hle_comp n)))
          exact h1n.trans (Ordinal.le_iSup (prob1ToProb2 seq y) n)
      have hdiff_eq : ∀ k : ℕ,
          diffSeq (prob1ToProb2 seq y) (k + 1) = prob1ToProb2 seq y (k + 1) :=
        fun k ↦ by
          rw [diffSeq_apply, Nat.add_sub_cancel, hfun k, hfun (k + 1)]
          have hprin : IsPrincipal (· + ·) (ω ^ minExp (seq y) (compressIdx (seq y) (k + 1))) :=
            isPrincipal_add_omega0_opow _
          have hadd := hprin.add_eq_right
            ((opow_lt_opow_iff_right one_lt_omega0).2 (hcomp_step k).1)
          conv_lhs => rw [← hadd]
          exact Ordinal.add_sub_cancel _ _
      refine ⟨⟨by rw [hfun 0]; exact opow_pos _ omega0_pos, hsm, hsup⟩, ?_, fun n hn ↦ ?_⟩
      · rw [hdiff_eq 0]; exact hsm Nat.zero_lt_one
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
        rw [hdiff_eq m, hdiff_eq (m + 1)]
        exact (hsm (Nat.lt_succ_self (m + 1))).le
    · set x' := predOrd x
      have hx'_eq : x' + 1 = x := predOrd_add_one hx1 hxlim
      have hfun : ∀ n : ℕ, prob1ToProb2 seq y n = ω ^ x' * (1 + 2 * (n : Ordinal.{0})) :=
        fun n ↦ by
          have hy_eq : y = ω ^ (x' + 1) := by rw [hx'_eq, hpow]
          rw [hy_eq, prob1ToProb2_opow_add_one]
      have hωx'_pos : 0 < (ω : Ordinal.{0}) ^ x' := opow_pos x' omega0_pos
      have hs0 : prob1ToProb2 seq y 0 = ω ^ x' := by rw [hfun 0]; simp
      have hstep : ∀ n : ℕ, prob1ToProb2 seq y (n + 1) = prob1ToProb2 seq y n + ω ^ x' * 2 :=
        fun n ↦ by
          rw [hfun (n + 1), hfun n]
          have hcast : (1 : Ordinal.{0}) + 2 * ((n + 1 : ℕ) : Ordinal.{0}) =
              (1 + 2 * (n : Ordinal.{0})) + 2 := by
            norm_cast
          rw [hcast, mul_add]
      have hdiff_eq : ∀ n : ℕ, diffSeq (prob1ToProb2 seq y) (n + 1) = ω ^ x' * 2 := fun n ↦ by
        rw [diffSeq_apply, Nat.add_sub_cancel, hstep n, Ordinal.add_sub_cancel]
      have hsm : StrictMono (prob1ToProb2 seq y) := fun a b hab ↦ by
        rw [hfun a, hfun b]
        refine (isNormal_mul_right hωx'_pos).strictMono ?_
        have hlt : (1 + 2 * a : ℕ) < (1 + 2 * b : ℕ) := by omega
        exact_mod_cast hlt
      have hsup : (⨆ n : ℕ, prob1ToProb2 seq y n) = y := by
        have hfun' : prob1ToProb2 seq y = fun n : ℕ ↦ ω ^ x' * (1 + 2 * (n : Ordinal.{0})) :=
          funext hfun
        rw [hfun', ← mul_iSup]
        have hsup_nat : (⨆ n : ℕ, (1 : Ordinal.{0}) + 2 * (n : Ordinal.{0})) = ω := by
          refine le_antisymm (Ordinal.iSup_le fun n ↦ ?_) (le_of_forall_lt fun z hz ↦ ?_)
          · exact_mod_cast (natCast_lt_omega0 (1 + 2 * n)).le
          · obtain ⟨m, rfl⟩ := lt_omega0.1 hz
            have hm : (m : Ordinal.{0}) < ((1 + 2 * m : ℕ) : Ordinal.{0}) := by
              exact_mod_cast (by omega : m < 1 + 2 * m)
            exact hm.trans_le (by
              simpa using Ordinal.le_iSup
                (fun n : ℕ ↦ (1 : Ordinal.{0}) + 2 * (n : Ordinal.{0})) m)
        rw [hsup_nat, ← opow_add_one, hx'_eq, hpow]
      refine ⟨⟨by rw [hs0]; exact hωx'_pos, hsm, hsup⟩, ?_, fun n hn ↦ ?_⟩
      · rw [hs0, hdiff_eq 0]
        simpa using (isNormal_mul_right hωx'_pos).strictMono one_lt_two
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
        rw [hdiff_eq m, hdiff_eq (m + 1)]
  exact ⟨fun y hy ↦ (h1_body y hy).1, fun y hy ↦ (h1_body y hy).2⟩

/-- Trivial direction `2 → 1` (§7.1). -/
lemma prob2ToProb1 {seq : Ordinal.{0} → ℕ → Ordinal.{0}} (h2 : Problem2 seq) :
    Problem1 seq :=
  h2.1

/-- Equivalence of Problem 1 and Problem 2 (§7.1). -/
theorem sec7_equiv_1_2 : (∃ seq, Problem1 seq) ↔ (∃ seq, Problem2 seq) :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨prob1ToProb2 s, prob1ToProb2_spec hs⟩, fun ⟨s, hs⟩ ↦ ⟨s, prob2ToProb1 hs⟩⟩

/-! ### §7.1 Equivalence 2 ↔ 3 and literal `3 → 2` counterexample -/

/-- Constructive `2 → 3` transformation (§7.1, `main.tex:2065–2076`, fixing `Δ y₀` at line 2072
to `Δ y_{n+1}`). -/
noncomputable def prob2ToProb3 (seq : Ordinal.{0} → ℕ → Ordinal.{0})
    (y x : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if x = 0 then 0
    else if x < seq y 0 then seq y 0 + x
    else if x = seq y 0 then seq y 0 * 2
    else if h : ∃ n : ℕ, seq y n < x ∧ x ≤ seq y (n + 1) then
      let n := Nat.find h
      if x = seq y (n + 1) then seq y (n + 1) + diffSeq (seq y) (n + 1)
      else seq y (n + 1) + (x - seq y n)
    else x

/-- Definitional unfolding of `prob2ToProb3`. -/
lemma prob2ToProb3_def (seq : Ordinal.{0} → ℕ → Ordinal.{0}) (y x : Ordinal.{0}) :
    prob2ToProb3 seq y x =
      let _ := Classical.propDecidable
      if x = 0 then 0
      else if x < seq y 0 then seq y 0 + x
      else if x = seq y 0 then seq y 0 * 2
      else if h : ∃ n : ℕ, seq y n < x ∧ x ≤ seq y (n + 1) then
        let n := Nat.find h
        if x = seq y (n + 1) then seq y (n + 1) + diffSeq (seq y) (n + 1)
        else seq y (n + 1) + (x - seq y n)
      else x := by
  classical
  dsimp only
  rw [prob2ToProb3]
  congr!

section Prob2ToProb3Helpers

private lemma prob2ToProb3_lt_first (seq : Ordinal.{0} → ℕ → Ordinal.{0}) {y x : Ordinal.{0}}
    (hx1 : 1 ≤ x) (hx0 : x < seq y 0) :
    prob2ToProb3 seq y x = seq y 0 + x := by
  classical
  have hxne : x ≠ 0 := (zero_lt_one.trans_le hx1).ne'
  rw [prob2ToProb3]
  dsimp only
  rw [ite_eq_right hxne, ite_eq_left hx0]

private lemma prob2ToProb3_first (seq : Ordinal.{0} → ℕ → Ordinal.{0}) {y : Ordinal.{0}}
    (hs0 : 0 < seq y 0) :
    prob2ToProb3 seq y (seq y 0) = seq y 0 * 2 := by
  classical
  rw [prob2ToProb3]
  dsimp only
  rw [ite_eq_right hs0.ne', ite_eq_right (lt_irrefl _), ite_eq_left rfl]

private lemma prob2ToProb3_interval (seq : Ordinal.{0} → ℕ → Ordinal.{0}) {y x : Ordinal.{0}}
    (hs0 : 0 < seq y 0) (hsm : StrictMono (seq y)) {n : ℕ}
    (hlo : seq y n < x) (hhi : x ≤ seq y (n + 1)) :
    prob2ToProb3 seq y x =
      if x = seq y (n + 1) then seq y (n + 1) + diffSeq (seq y) (n + 1)
      else seq y (n + 1) + (x - seq y n) := by
  classical
  have hxne : x ≠ 0 := (hs0.trans_le ((hsm.monotone (Nat.zero_le n)).trans hlo.le)).ne'
  have hgt0 : ¬ x < seq y 0 := ((hsm.monotone (Nat.zero_le n)).trans_lt hlo).not_gt
  have hne0 : x ≠ seq y 0 := ((hsm.monotone (Nat.zero_le n)).trans_lt hlo).ne'
  have hex : ∃ m : ℕ, seq y m < x ∧ x ≤ seq y (m + 1) := ⟨n, hlo, hhi⟩
  have hfind : Nat.find hex = n := by
    refine le_antisymm (Nat.find_le ⟨hlo, hhi⟩) ?_
    by_contra! hlt
    exact (Nat.find_spec hex).2.not_gt ((hsm.monotone (Nat.succ_le_of_lt hlt)).trans_lt hlo)
  rw [prob2ToProb3]
  dsimp only
  rw [ite_eq_right hxne, ite_eq_right hgt0, ite_eq_right hne0, dite_eq_left hex, hfind]

private lemma prob2ToProb3_ge (seq : Ordinal.{0} → ℕ → Ordinal.{0}) {y x : Ordinal.{0}}
    (hy0 : 0 < y) (hasc : IsAscendingSeq y (seq y)) (hyx : y ≤ x) :
    prob2ToProb3 seq y x = x := by
  classical
  have hxne : x ≠ 0 := (hy0.trans_le hyx).ne'
  have hgt0 : ¬ x < seq y 0 := ((hasc.lt 0).trans_le hyx).not_gt
  have hne0 : x ≠ seq y 0 := ((hasc.lt 0).trans_le hyx).ne'
  have hno : ¬ ∃ n : ℕ, seq y n < x ∧ x ≤ seq y (n + 1) := by
    rintro ⟨n, _, hhi⟩
    exact ((hasc.lt (n + 1)).trans_le hyx).not_ge hhi
  rw [prob2ToProb3]
  dsimp only
  rw [ite_eq_right hxne, ite_eq_right hgt0, ite_eq_right hne0, dite_eq_right hno]

private lemma diffSeq_mono_of_one_le {s : ℕ → Ordinal.{0}}
    (h2b : ∀ n : ℕ, 1 ≤ n → diffSeq s n ≤ diffSeq s (n + 1)) :
    ∀ {m n : ℕ}, m ≤ n → diffSeq s (m + 1) ≤ diffSeq s (n + 1) := by
  intro m n hmn
  induction n with
  | zero => rw [Nat.le_zero.1 hmn]
  | succ n ih =>
    rcases hmn.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.1 hlt)).trans (h2b (n + 1) (Nat.succ_pos n))

private lemma exists_interval_of_between {s : ℕ → Ordinal.{0}} {y x : Ordinal.{0}}
    (hsup : (⨆ n : ℕ, s n) = y) (hx0 : s 0 < x) (hxy : x < y) :
    ∃ n : ℕ, s n < x ∧ x ≤ s (n + 1) := by
  classical
  have hex : ∃ m : ℕ, x ≤ s m := by
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 (hsup.symm ▸ hxy)
    exact ⟨m, hm.le⟩
  set m := Nat.find hex
  have hm_spec : x ≤ s m := Nat.find_spec hex
  have hm0 : m ≠ 0 := fun h0 ↦ hx0.not_ge (h0 ▸ hm_spec)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  rw [hn] at hm_spec
  have hlt : s n < x := lt_of_not_ge fun hle ↦ by
    have hle_m : m ≤ n := Nat.find_le hle
    omega
  exact ⟨n, hlt, hm_spec⟩

end Prob2ToProb3Helpers

/-- Correctness of `prob2ToProb3`: any solution to `Problem2` transforms into a solution to
`Problem3` (§7.1). -/
theorem prob2ToProb3_spec {seq : Ordinal.{0} → ℕ → Ordinal.{0}} (h2 : Problem2 seq) :
    Problem3 (prob2ToProb3 seq) := by
  intro y hy
  obtain ⟨h1_y, h2_y⟩ := h2
  obtain ⟨hs0, hasc⟩ := h1_y y hy
  obtain ⟨h2a, h2b⟩ := h2_y y hy
  obtain ⟨_, hyω, _, _⟩ := prop_of_mem_segVal_veblenPhi_zero hy
  have hy_pos : 0 < y := hs0.trans (hasc.lt 0)
  have hdiff_eq : ∀ n : ℕ, seq y n + diffSeq (seq y) (n + 1) = seq y (n + 1) := fun n ↦ by
    rw [diffSeq_apply, Nat.add_sub_cancel]
    exact Ordinal.add_sub_cancel_of_le (hasc.1 (Nat.lt_succ_self n)).le
  have hdiff_pos : ∀ n : ℕ, 0 < diffSeq (seq y) (n + 1) := fun n ↦
    Ordinal.lt_sub.2 (by simpa [Nat.add_sub_cancel] using hasc.1 (Nat.lt_succ_self n))
  have hdiff_mono : ∀ {m n : ℕ}, m ≤ n → diffSeq (seq y) (m + 1) ≤ diffSeq (seq y) (n + 1) :=
    diffSeq_mono_of_one_le h2b
  have hblock0 : ∀ x, 1 ≤ x → x ≤ seq y 0 →
      seq y 0 + 1 ≤ prob2ToProb3 seq y x ∧ prob2ToProb3 seq y x < seq y 1 := fun x hx1 hx0 ↦ by
    rcases hx0.lt_or_eq with hlt | rfl
    · rw [prob2ToProb3_lt_first seq hx1 hlt]
      refine ⟨(add_le_add_iff_left (seq y 0)).2 hx1, ?_⟩
      calc seq y 0 + x < seq y 0 + seq y 0 := (add_lt_add_iff_left _).2 hlt
        _ < seq y 0 + diffSeq (seq y) 1 := (add_lt_add_iff_left _).2 h2a
        _ = seq y 1 := hdiff_eq 0
    · rw [prob2ToProb3_first seq hs0, ord_mul_two]
      refine ⟨(add_le_add_iff_left (seq y 0)).2 (one_le_iff_pos.2 hs0), ?_⟩
      rw [← hdiff_eq 0]; exact (add_lt_add_iff_left _).2 h2a
  have hblockn : ∀ {n : ℕ} {x : Ordinal.{0}}, seq y n < x → x ≤ seq y (n + 1) →
      seq y (n + 1) + 1 ≤ prob2ToProb3 seq y x ∧ prob2ToProb3 seq y x ≤ seq y (n + 2) :=
    fun {n x} hlo hhi ↦ by
      rw [prob2ToProb3_interval seq hs0 hasc.1 hlo hhi]
      split_ifs with heq
      · refine ⟨(add_le_add_iff_left _).2 (one_le_iff_pos.2 (hdiff_pos n)), ?_⟩
        calc seq y (n + 1) + diffSeq (seq y) (n + 1)
            ≤ seq y (n + 1) + diffSeq (seq y) (n + 2) :=
              (add_le_add_iff_left _).2 (hdiff_mono (Nat.le_succ n))
          _ = seq y (n + 2) := hdiff_eq (n + 1)
      · have ht1 : 1 ≤ x - seq y n := one_le_iff_pos.2 (Ordinal.lt_sub.2 (by simpa using hlo))
        have ht_lt : x - seq y n < diffSeq (seq y) (n + 1) := by
          rw [← add_lt_add_iff_left (seq y n), Ordinal.add_sub_cancel_of_le hlo.le, hdiff_eq n]
          exact hhi.lt_of_ne heq
        refine ⟨(add_le_add_iff_left _).2 ht1, ?_⟩
        calc seq y (n + 1) + (x - seq y n)
            ≤ seq y (n + 1) + diffSeq (seq y) (n + 1) := (add_le_add_iff_left _).2 ht_lt.le
          _ ≤ seq y (n + 1) + diffSeq (seq y) (n + 2) :=
              (add_le_add_iff_left _).2 (hdiff_mono (Nat.le_succ n))
          _ = seq y (n + 2) := hdiff_eq (n + 1)
  have hlt_y : ∀ x, 1 ≤ x → x < y → prob2ToProb3 seq y x < y := fun x hx1 hxy ↦ by
    rcases le_or_gt x (seq y 0) with hx0 | hs0x
    · exact (hblock0 x hx1 hx0).2.trans (hasc.lt 1)
    · obtain ⟨n, hlo, hhi⟩ := exists_interval_of_between hasc.2 hs0x hxy
      exact (hblockn hlo hhi).2.trans_lt (hasc.lt (n + 2))
  have hsm_lt_y : ∀ ⦃a b⦄, 1 ≤ a → a < b → b < y →
      prob2ToProb3 seq y a < prob2ToProb3 seq y b := fun a b ha1 hab hby ↦ by
    rcases le_or_gt a (seq y 0) with ha0 | hs0a
    · rcases le_or_gt b (seq y 0) with hb0 | hs0b
      · rcases hb0.lt_or_eq with hblt | rfl
        · rw [prob2ToProb3_lt_first seq ha1 (hab.trans hblt),
            prob2ToProb3_lt_first seq (ha1.trans hab.le) hblt]
          exact (add_lt_add_iff_left _).2 hab
        · rw [prob2ToProb3_lt_first seq ha1 hab, prob2ToProb3_first seq hs0, ord_mul_two]
          exact (add_lt_add_iff_left _).2 hab
      · obtain ⟨n, hlo, hhi⟩ := exists_interval_of_between hasc.2 hs0b hby
        have hlt_s : seq y 1 < seq y (n + 1) + 1 :=
          (hasc.1.monotone (Nat.succ_le_succ (Nat.zero_le n))).trans_lt (lt_add_one _)
        exact ((hblock0 a ha1 ha0).2.trans hlt_s).trans_le (hblockn hlo hhi).1
    · obtain ⟨m, hm_lo, hm_hi⟩ := exists_interval_of_between hasc.2 hs0a (hab.trans hby)
      obtain ⟨n, hn_lo, hn_hi⟩ := exists_interval_of_between hasc.2 (hs0a.trans hab) hby
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · have hlt_s : seq y (m + 2) < seq y (n + 1) + 1 :=
          (hasc.1.monotone (by omega : m + 2 ≤ n + 1)).trans_lt (lt_add_one _)
        exact ((hblockn hm_lo hm_hi).2.trans_lt hlt_s).trans_le (hblockn hn_lo hn_hi).1
      · rw [prob2ToProb3_interval seq hs0 hasc.1 hm_lo hm_hi,
          prob2ToProb3_interval seq hs0 hasc.1 hn_lo hn_hi]
        have hma : a ≠ seq y (m + 1) := (hab.trans_le hn_hi).ne
        rw [ite_eq_right hma]
        split_ifs with heq
        · refine (add_lt_add_iff_left _).2 ?_
          rw [← add_lt_add_iff_left (seq y m), Ordinal.add_sub_cancel_of_le hm_lo.le, hdiff_eq m]
          exact hab.trans_eq heq
        · refine (add_lt_add_iff_left _).2 ?_
          rw [← add_lt_add_iff_left (seq y m), Ordinal.add_sub_cancel_of_le hm_lo.le,
            Ordinal.add_sub_cancel_of_le hn_lo.le]
          exact hab
      · have hbad : seq y (n + 1) < b :=
          ((hasc.1.monotone (by omega : n + 1 ≤ m)).trans_lt hm_lo).trans hab
        exact absurd (hbad.trans_le hn_hi) (lt_irrefl _)
  have hmaps : ∀ ⦃x⦄, 1 ≤ x → x < ω₁ →
      1 ≤ prob2ToProb3 seq y x ∧ prob2ToProb3 seq y x < ω₁ := fun x hx1 hxω ↦ by
    rcases lt_or_ge x y with hxy | hyx
    · refine ⟨?_, (hlt_y x hx1 hxy).trans hyω⟩
      rcases le_or_gt x (seq y 0) with hx0 | hs0x
      · exact (one_le_iff_pos.2 hs0).trans (le_self_add.trans (hblock0 x hx1 hx0).1)
      · obtain ⟨n, hlo, hhi⟩ := exists_interval_of_between hasc.2 hs0x hxy
        exact (le_add_self : (1 : Ordinal.{0}) ≤ seq y (n + 1) + 1).trans (hblockn hlo hhi).1
    · rw [prob2ToProb3_ge seq hy_pos hasc hyx]; exact ⟨hx1, hxω⟩
  have hsm : ∀ ⦃a b⦄, 1 ≤ a → a < b → b < ω₁ →
      prob2ToProb3 seq y a < prob2ToProb3 seq y b := fun a b ha1 hab hbω ↦ by
    rcases lt_or_ge b y with hby | hyb
    · exact hsm_lt_y ha1 hab hby
    · rcases lt_or_ge a y with hay | hya
      · exact (hlt_y a ha1 hay).trans_le
          (hyb.trans_eq (prob2ToProb3_ge seq hy_pos hasc hyb).symm)
      · rw [prob2ToProb3_ge seq hy_pos hasc hya, prob2ToProb3_ge seq hy_pos hasc hyb]
        exact hab
  have hle_self : ∀ x, 1 ≤ x → x < y → x < prob2ToProb3 seq y x := fun x hx1 hxy ↦ by
    rcases le_or_gt x (seq y 0) with hx0 | hs0x
    · rcases hx0.lt_or_eq with hlt | rfl
      · rw [prob2ToProb3_lt_first seq hx1 hlt]
        exact lt_of_lt_of_le hlt le_self_add
      · rw [prob2ToProb3_first seq hs0, ord_mul_two]
        exact lt_add_of_pos_right _ hs0
    · obtain ⟨n, hlo, hhi⟩ := exists_interval_of_between hasc.2 hs0x hxy
      rw [prob2ToProb3_interval seq hs0 hasc.1 hlo hhi]
      split_ifs with heq
      · rw [heq]; exact lt_add_of_pos_right _ (hdiff_pos n)
      · have hle : x ≤ seq y (n + 1) + (x - seq y n) := by
          conv_lhs => rw [← Ordinal.add_sub_cancel_of_le hlo.le]
          exact add_le_add (hasc.1 (Nat.lt_succ_self n)).le le_rfl
        refine hle.lt_of_ne fun hadd_eq ↦ ?_
        have hsub_eq : x - seq y n = diffSeq (seq y) (n + 1) + (x - seq y n) := by
          apply (isNormal_add_right (seq y n)).strictMono.injective
          dsimp only
          rw [Ordinal.add_sub_cancel_of_le hlo.le, ← add_assoc, hdiff_eq n]
          exact hadd_eq
        have ht_lt : x - seq y n < diffSeq (seq y) (n + 1) := by
          rw [← add_lt_add_iff_left (seq y n), Ordinal.add_sub_cancel_of_le hlo.le, hdiff_eq n]
          exact hhi.lt_of_ne heq
        exact ht_lt.not_ge (le_self_add.trans_eq hsub_eq.symm)
  have hmono : ∀ ⦃u v⦄, 1 ≤ u → u ≤ v → v < ω₁ →
      prob2ToProb3 seq y u ≤ prob2ToProb3 seq y v := fun u v hu1 huv hvω ↦
    huv.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hsm hu1 hlt hvω).le
  have hlim : ∀ ⦃x⦄, 1 ≤ x → x < ω₁ → IsSuccLimit x →
      prob2ToProb3 seq y x = ⨆ z : Set.Ico 1 x, prob2ToProb3 seq y z.1 := by
    intro x hx1 hxω hxlim
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rcases lt_trichotomy x (seq y 0) with hx0 | rfl | hs0x
      · rw [prob2ToProb3_lt_first seq hx1 hx0]
        have hcongr : (⨆ z : Set.Ico 1 x, prob2ToProb3 seq y z.1) =
            ⨆ z : Set.Ico 1 x, (seq y 0 + z.1) :=
          iSup_congr fun z ↦ prob2ToProb3_lt_first seq z.2.1 (z.2.2.trans hx0)
        rw [hcongr]
        exact (isNormalOn_add_left fun _ _ hzω ↦
          isPrincipal_add_omega 1 ((hasc.lt 0).trans hyω) hzω).limit_eq hx1 hxω hxlim
      · rw [prob2ToProb3_first seq hs0, ord_mul_two]
        have hcongr : (⨆ z : Set.Ico 1 (seq y 0), prob2ToProb3 seq y z.1) =
            ⨆ z : Set.Ico 1 (seq y 0), (seq y 0 + z.1) :=
          iSup_congr fun z ↦ prob2ToProb3_lt_first seq z.2.1 z.2.2
        have h1s0 : 1 < seq y 0 := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hxlim)
        have : Nonempty (Set.Ico 1 (seq y 0)) := ⟨⟨1, le_rfl, h1s0⟩⟩
        rw [hcongr, ← Ordinal.add_iSup, iSup_Ico_one_eq_self hxlim]
      · obtain ⟨n, hlo, hhi⟩ := exists_interval_of_between hasc.2 hs0x hxy
        rw [iSup_Ico_one_shift hxlim hlo (fun _ _ hu1 huv hvx ↦
          hmono hu1 huv (hvx.trans hxω))]
        set d := x - seq y n
        have hsum_d : seq y n + d = x := Ordinal.add_sub_cancel_of_le hlo.le
        have hd_pos : 0 < d := Ordinal.lt_sub.2 (by simpa using hlo)
        have hd_lim : IsSuccLimit d := isSuccLimit_of_add_eq hd_pos.ne' (hsum_d ▸ hxlim)
        have h1d : 1 < d := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hd_lim)
        have : Nonempty (Set.Ico 1 d) := ⟨⟨1, le_rfl, h1d⟩⟩
        have hcongr : (⨆ t : Set.Ico 1 d, prob2ToProb3 seq y (seq y n + t.1)) =
            ⨆ t : Set.Ico 1 d, (seq y (n + 1) + t.1) := by
          refine iSup_congr fun t ↦ ?_
          have hlt_x : seq y n + t.1 < x := by
            rw [← hsum_d]; exact (add_lt_add_iff_left _).2 t.2.2
          have hlo_t : seq y n < seq y n + t.1 :=
            lt_add_of_pos_right _ (zero_lt_one.trans_le t.2.1)
          have hhi_t : seq y n + t.1 < seq y (n + 1) := hlt_x.trans_le hhi
          rw [prob2ToProb3_interval seq hs0 hasc.1 hlo_t hhi_t.le, ite_eq_right hhi_t.ne,
            Ordinal.add_sub_cancel]
        rw [hcongr, ← Ordinal.add_iSup, iSup_Ico_one_eq_self hd_lim,
          prob2ToProb3_interval seq hs0 hasc.1 hlo hhi]
        split_ifs with heq
        · have hd_eq : d = diffSeq (seq y) (n + 1) := by
            apply (isNormal_add_right (seq y n)).strictMono.injective
            dsimp only
            rw [hsum_d, heq, hdiff_eq n]
          rw [hd_eq]
        · rfl
    · rw [prob2ToProb3_ge seq hy_pos hasc le_rfl]
      refine le_antisymm ?_ (Ordinal.iSup_le fun z ↦ (hlt_y z.1 z.2.1 z.2.2).le)
      conv_lhs => rw [← hasc.2]
      refine Ordinal.iSup_le fun n ↦ ?_
      have hn1 : 1 ≤ seq x n :=
        one_le_iff_pos.2 (hs0.trans_le (hasc.1.monotone (Nat.zero_le n)))
      exact (hle_self (seq x n) hn1 (hasc.lt n)).le.trans
        (Ordinal.le_iSup (fun z : Set.Ico 1 x ↦ prob2ToProb3 seq x z.1) ⟨seq x n, hn1, hasc.lt n⟩)
    · rw [prob2ToProb3_ge seq hy_pos hasc hyx.le]
      refine le_antisymm ?_ (Ordinal.iSup_le fun z ↦
        (hmono z.2.1 z.2.2.le hxω).trans_eq (prob2ToProb3_ge seq hy_pos hasc hyx.le))
      refine le_of_forall_lt fun u hu ↦ ?_
      have hu1 : max y (u + 1) < x := max_lt hyx (hxlim.add_one_lt hu)
      have h1_max : 1 ≤ max y (u + 1) := (one_le_iff_pos.2 hy_pos).trans (le_max_left y (u + 1))
      have hge_y : prob2ToProb3 seq y (max y (u + 1)) = max y (u + 1) :=
        prob2ToProb3_ge seq hy_pos hasc (le_max_left y (u + 1))
      exact (lt_add_one u).trans_le ((le_max_right y (u + 1)).trans
        (hge_y.symm.trans_le (Ordinal.le_iSup (fun z : Set.Ico 1 x ↦ prob2ToProb3 seq y z.1)
          ⟨max y (u + 1), h1_max, hu1⟩)))
  have hnorm : IsNormalClass 1 (prob2ToProb3 seq y) := ⟨hmaps, hsm, hlim⟩
  refine ⟨hnorm, ?_⟩
  have hderiv_norm := sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hnorm
  have hy_mem_d : y ∈ segVal ω₁ (segDeriv ω₁ (prob2ToProb3 seq y)) :=
    (mem_segVal_segDeriv_omega1_iff hnorm).2
      ⟨one_le_iff_pos.2 hy_pos, hyω, prob2ToProb3_ge seq hy_pos hasc le_rfl⟩
  obtain ⟨z, hz1, hzω, hz_eq⟩ := mem_segVal_iff.1 hy_mem_d
  have hle_y : segDeriv ω₁ (prob2ToProb3 seq y) 1 ≤ y := by
    conv_rhs => rw [← hz_eq]
    exact hderiv_norm.monotoneOn le_rfl hz1 hzω
  have h1_ico := hderiv_norm.mapsTo le_rfl one_lt_omega1
  have hfp : prob2ToProb3 seq y (segDeriv ω₁ (prob2ToProb3 seq y) 1) =
      segDeriv ω₁ (prob2ToProb3 seq y) 1 :=
    ((mem_segVal_segDeriv_omega1_iff hnorm).1 ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩).2.2
  have hge_y : y ≤ segDeriv ω₁ (prob2ToProb3 seq y) 1 := by
    by_contra! hlt
    exact (hle_self _ h1_ico.1 hlt).ne hfp.symm
  exact le_antisymm hle_y hge_y

/-- Counterexample to the literal `3 → 2` map `n ↦ (ψ y)^[n] 1` in §7.1 (`main.tex:2113–2118`):
for `y = ω`, the class-1 normal function `ψ x = x + 1` on `[1, ω)` and `ψ x = x` on `[ω, ω₁)`
has first critical point `ω`, yet `ψ^[0] 1 = 1 = diffSeq (fun n ↦ ψ^[n] 1) 1`, violating (2a). -/
theorem erratum_sec7_3to2_literal :
    ∃ ψ : Ordinal.{0} → Ordinal.{0},
      IsNormalClass 1 ψ ∧ segDeriv ω₁ ψ 1 = ω ∧
        ¬ (ψ^[0] 1 < diffSeq (fun n ↦ ψ^[n] 1) 1) := by
  let ψ : Ordinal.{0} → Ordinal.{0} := fun x ↦
    if x = 0 then 0 else if x < ω then x + 1 else x
  have hψ_lt_omega0 : ∀ {x : Ordinal.{0}}, 1 ≤ x → x < ω → ψ x = x + 1 := fun {x} hx1 hxω ↦ by
    change (if x = 0 then 0 else if x < ω then x + 1 else x) = x + 1
    rw [ite_eq_right (zero_lt_one.trans_le hx1).ne', ite_eq_left hxω]
  have hψ_ge_omega0 : ∀ {x : Ordinal.{0}}, ω ≤ x → ψ x = x := fun {x} hωx ↦ by
    change (if x = 0 then 0 else if x < ω then x + 1 else x) = x
    rw [ite_eq_right (omega0_pos.trans_le hωx).ne', ite_eq_right hωx.not_gt]
  have hψ_norm : IsNormalClass 1 ψ := by
    refine ⟨fun x hx1 hxω ↦ ?_, fun a b ha1 hab hbω ↦ ?_, fun x hx1 hxω hxlim ↦ ?_⟩
    · rcases lt_or_ge x ω with hx0 | hωx
      · rw [hψ_lt_omega0 hx1 hx0]
        exact ⟨hx1.trans le_self_add, (isSuccLimit_omega0.add_one_lt hx0).trans omega_lt_omega1⟩
      · rw [hψ_ge_omega0 hωx]; exact ⟨hx1, hxω⟩
    · rcases lt_or_ge b ω with hb0 | hωb
      · rw [hψ_lt_omega0 ha1 (hab.trans hb0), hψ_lt_omega0 (ha1.trans hab.le) hb0]
        rw [← succ_eq_add_one, ← succ_eq_add_one, succ_lt_succ_iff]
        exact hab
      · rcases lt_or_ge a ω with ha0 | hωa
        · rw [hψ_lt_omega0 ha1 ha0, hψ_ge_omega0 hωb]
          exact (isSuccLimit_omega0.add_one_lt ha0).trans_le hωb
        · rw [hψ_ge_omega0 hωa, hψ_ge_omega0 hωb]; exact hab
    · have hωx : ω ≤ x := omega0_le_of_isSuccLimit hxlim
      rw [hψ_ge_omega0 hωx]
      rcases hωx.eq_or_lt with rfl | hlt
      · refine le_antisymm ?_ (Ordinal.iSup_le fun z ↦ ?_)
        · refine le_of_forall_lt fun u hu ↦ ?_
          have h1u : 1 ≤ max (1 : Ordinal.{0}) u := le_max_left 1 u
          have huω : max (1 : Ordinal.{0}) u < ω := max_lt one_lt_omega0 hu
          have hlt1 : u < ψ (max 1 u) := by
            rw [hψ_lt_omega0 h1u huω]
            exact (le_max_right (1 : Ordinal.{0}) u).trans_lt (lt_add_one _)
          exact hlt1.trans_le (Ordinal.le_iSup (fun z : Set.Ico 1 ω ↦ ψ z.1) ⟨max 1 u, h1u, huω⟩)
        · rw [hψ_lt_omega0 z.2.1 z.2.2]
          exact (isSuccLimit_omega0.add_one_lt z.2.2).le
      · refine le_antisymm ?_ (Ordinal.iSup_le fun z ↦ ?_)
        · refine le_of_forall_lt fun u hu ↦ ?_
          have hωu : ω ≤ max (ω : Ordinal.{0}) (u + 1) := le_max_left ω (u + 1)
          have hu_lt : max (ω : Ordinal.{0}) (u + 1) < x := max_lt hlt (hxlim.add_one_lt hu)
          have hlt1 : u < ψ (max ω (u + 1)) := by
            rw [hψ_ge_omega0 hωu]
            exact (lt_add_one u).trans_le (le_max_right (ω : Ordinal.{0}) (u + 1))
          exact hlt1.trans_le (Ordinal.le_iSup (fun z : Set.Ico 1 x ↦ ψ z.1)
            ⟨max ω (u + 1), one_lt_omega0.le.trans hωu, hu_lt⟩)
        · rcases lt_or_ge z.1 ω with hz0 | hωz
          · rw [hψ_lt_omega0 z.2.1 hz0]
            exact ((isSuccLimit_omega0.add_one_lt hz0).trans hlt).le
          · rw [hψ_ge_omega0 hωz]; exact z.2.2.le
  have hderiv : segDeriv ω₁ ψ 1 = ω := by
    have hderiv_norm := sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hψ_norm
    have hω_mem : (ω : Ordinal.{0}) ∈ segVal ω₁ (segDeriv ω₁ ψ) :=
      (mem_segVal_segDeriv_omega1_iff hψ_norm).2
        ⟨one_lt_omega0.le, omega_lt_omega1, hψ_ge_omega0 le_rfl⟩
    obtain ⟨z, hz1, hzω, hz_eq⟩ := mem_segVal_iff.1 hω_mem
    have hle : segDeriv ω₁ ψ 1 ≤ ω := by
      conv_rhs => rw [← hz_eq]
      exact hderiv_norm.monotoneOn le_rfl hz1 hzω
    have h1_ico := hderiv_norm.mapsTo le_rfl one_lt_omega1
    have hfp : ψ (segDeriv ω₁ ψ 1) = segDeriv ω₁ ψ 1 :=
      ((mem_segVal_segDeriv_omega1_iff hψ_norm).1 ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩).2.2
    have hge : ω ≤ segDeriv ω₁ ψ 1 := by
      by_contra! hlt
      rw [hψ_lt_omega0 h1_ico.1 hlt] at hfp
      exact (lt_add_one _).ne' hfp
    exact le_antisymm hle hge
  have hψ1 : ψ 1 = 1 + 1 := hψ_lt_omega0 le_rfl one_lt_omega0
  refine ⟨ψ, hψ_norm, hderiv, ?_⟩
  simp only [Function.iterate_zero, id_eq, diffSeq_apply, Nat.sub_self, Function.iterate_one,
    hψ1, Ordinal.add_sub_cancel]
  exact lt_irrefl 1

/-- Constructive sharp repair of `3 → 2` (§7.1, `main.tex:2113–2118`): iterate the double
composition `ψ y ∘ ψ y` from `1`. -/
noncomputable def prob3ToProb2 (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (y : Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  (ψ y ∘ ψ y)^[n] 1

/-- Definitional unfolding of `prob3ToProb2`. -/
lemma prob3ToProb2_def (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (y : Ordinal.{0}) :
    prob3ToProb2 ψ y = fun n ↦ (ψ y ∘ ψ y)^[n] 1 := by
  ext n; rw [prob3ToProb2]

/-- Evaluation of `prob3ToProb2` at index `n`. -/
@[simp]
lemma prob3ToProb2_apply (ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}) (y : Ordinal.{0}) (n : ℕ) :
    prob3ToProb2 ψ y n = (ψ y ∘ ψ y)^[n] 1 := by
  rw [prob3ToProb2]

/-- Correctness of `prob3ToProb2`: any solution to `Problem3` transforms into a solution to
`Problem2` (§7.1). -/
theorem prob3ToProb2_spec {ψ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}} (h3 : Problem3 ψ) :
    Problem2 (prob3ToProb2 ψ) := by
  have hmain : ∀ y ∈ segVal ω₁ (veblenPhi 0),
      (0 < prob3ToProb2 ψ y 0 ∧ IsAscendingSeq y (prob3ToProb2 ψ y)) ∧
        prob3ToProb2 ψ y 0 < diffSeq (prob3ToProb2 ψ y) 1 ∧
        ∀ n : ℕ, 1 ≤ n → diffSeq (prob3ToProb2 ψ y) n ≤ diffSeq (prob3ToProb2 ψ y) (n + 1) := by
    intro y hy
    obtain ⟨hnorm, hderiv⟩ := h3 y hy
    obtain ⟨hωy, hyω, _, _⟩ := prop_of_mem_segVal_veblenPhi_zero hy
    set f := ψ y
    set g := f ∘ f
    have hg_norm : IsNormalClass 1 g := hnorm.comp hnorm
    have hf1_gt : 1 < f 1 := by
      have h1le : 1 ≤ f 1 := hnorm.one_le le_rfl one_lt_omega1
      refine h1le.lt_of_ne fun heq ↦ ?_
      have hmem : (1 : Ordinal.{0}) ∈ segVal ω₁ (segDeriv ω₁ f) :=
        (mem_segVal_segDeriv_omega1_iff hnorm).2 ⟨le_rfl, one_lt_omega1, heq.symm⟩
      obtain ⟨z, hz1, hzω, hz_eq⟩ := mem_segVal_iff.1 hmem
      have hle : segDeriv ω₁ f 1 ≤ 1 := by
        conv_rhs => rw [← hz_eq]
        exact (sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hnorm).monotoneOn
          le_rfl hz1 hzω
      rw [hderiv] at hle
      exact (one_lt_omega0.trans_le hωy).not_ge hle
    have hf1_lt_g1 : f 1 < g 1 := by
      dsimp only [g, Function.comp_apply]
      exact hnorm.strictMonoOn le_rfl hf1_gt (hnorm.lt le_rfl one_lt_omega1)
    have hg1_gt : 1 < g 1 := hf1_gt.trans hf1_lt_g1
    obtain ⟨hsup_g, hsm_g⟩ := segDeriv_one_eq_iSup_of_one_lt hg_norm hg1_gt
    have hg_deriv : segDeriv ω₁ g 1 = y := by
      have hderiv_g := sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hg_norm
      have hy_fp : f y = y := by
        have hfp := ((mem_segVal_segDeriv_omega1_iff hnorm).1
          ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩).2.2
        rwa [hderiv] at hfp
      have hy_gfp : g y = y := by simp only [g, Function.comp_apply, hy_fp]
      have hy_mem : y ∈ segVal ω₁ (segDeriv ω₁ g) :=
        (mem_segVal_segDeriv_omega1_iff hg_norm).2 ⟨one_lt_omega0.le.trans hωy, hyω, hy_gfp⟩
      obtain ⟨z, hz1, hzω, hz_eq⟩ := mem_segVal_iff.1 hy_mem
      have hle : segDeriv ω₁ g 1 ≤ y := by
        conv_rhs => rw [← hz_eq]
        exact hderiv_g.monotoneOn le_rfl hz1 hzω
      have h1_ico := hderiv_g.mapsTo le_rfl one_lt_omega1
      have hfp_g : g (segDeriv ω₁ g 1) = segDeriv ω₁ g 1 :=
        ((mem_segVal_segDeriv_omega1_iff hg_norm).1 ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩).2.2
      have hfp_f : f (segDeriv ω₁ g 1) = segDeriv ω₁ g 1 := by
        have hle1 : segDeriv ω₁ g 1 ≤ f (segDeriv ω₁ g 1) :=
          hnorm.le_apply h1_ico.1 h1_ico.2
        have hle2 : f (segDeriv ω₁ g 1) ≤ g (segDeriv ω₁ g 1) :=
          hnorm.le_apply (hnorm.one_le h1_ico.1 h1_ico.2) (hnorm.lt h1_ico.1 h1_ico.2)
        exact le_antisymm (hle2.trans_eq hfp_g) hle1
      have hmem_f : segDeriv ω₁ g 1 ∈ segVal ω₁ (segDeriv ω₁ f) :=
        (mem_segVal_segDeriv_omega1_iff hnorm).2 ⟨h1_ico.1, h1_ico.2, hfp_f⟩
      obtain ⟨w, hw1, hwω, hw_eq⟩ := mem_segVal_iff.1 hmem_f
      have hge : y ≤ segDeriv ω₁ g 1 := by
        rw [← hderiv]
        conv_rhs => rw [← hw_eq]
        exact (sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hnorm).monotoneOn
          le_rfl hw1 hwω
      exact le_antisymm hle hge
    have hsup_y : (⨆ n : ℕ, prob3ToProb2 ψ y n) = y := by
      simp_rw [prob3ToProb2_apply]
      exact hsup_g.symm.trans hg_deriv
    have hico : ∀ n : ℕ, 1 ≤ g^[n] 1 ∧ g^[n] 1 < ω₁ := fun n ↦ by
      induction n with
      | zero => exact ⟨le_rfl, one_lt_omega1⟩
      | succ n ih => rw [Function.iterate_succ_apply']; exact hg_norm.mapsTo ih.1 ih.2
    have h2a : prob3ToProb2 ψ y 0 < diffSeq (prob3ToProb2 ψ y) 1 := by
      simp only [prob3ToProb2_apply, Function.iterate_zero, id_eq, diffSeq_apply, Nat.sub_self,
        Function.iterate_one]
      have h3_le : (1 : Ordinal.{0}) + 2 ≤ g 1 := by
        have h2_le : (1 : Ordinal.{0}) + 1 ≤ f 1 := add_one_le_of_lt hf1_gt
        have h3' : (1 : Ordinal.{0}) + 1 + 1 ≤ g 1 :=
          add_one_le_of_lt (h2_le.trans_lt hf1_lt_g1)
        rwa [add_assoc, one_add_one_eq_two] at h3'
      exact one_lt_two.trans_le (Ordinal.le_sub_of_add_le h3_le)
    have h2b : ∀ n : ℕ, 1 ≤ n →
        diffSeq (prob3ToProb2 ψ y) n ≤ diffSeq (prob3ToProb2 ψ y) (n + 1) := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
      simp only [prob3ToProb2_apply, diffSeq_apply, Nat.add_sub_cancel]
      have hsub : g^[m + 1] 1 - g^[m] 1 ≤ g (g^[m + 1] 1) - g (g^[m] 1) :=
        sec1_sub_le_sub hg_norm (hico m).1 (hsm_g (Nat.lt_succ_self m)) (hico (m + 1)).2
      rw [← Function.iterate_succ_apply' g (m + 1) 1,
        ← Function.iterate_succ_apply' g m 1] at hsub
      change prob3ToProb2 ψ y (m + 1) - prob3ToProb2 ψ y m ≤
        prob3ToProb2 ψ y (m + 2) - prob3ToProb2 ψ y (m + 1)
      simpa only [prob3ToProb2_apply] using hsub
    refine ⟨⟨?_, hsm_g, hsup_y⟩, h2a, h2b⟩
    simp only [prob3ToProb2_apply, Function.iterate_zero, id_eq, zero_lt_one]
  exact ⟨fun y hy ↦ (hmain y hy).1, fun y hy ↦ (hmain y hy).2⟩

/-- Equivalence of Problem 2 and Problem 3 (§7.1). -/
theorem sec7_equiv_2_3 : (∃ seq, Problem2 seq) ↔ (∃ ψ, Problem3 ψ) :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨prob2ToProb3 s, prob2ToProb3_spec hs⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨prob3ToProb2 ψ, prob3ToProb2_spec hψ⟩⟩

end Papers.arxiv_1903_04609
