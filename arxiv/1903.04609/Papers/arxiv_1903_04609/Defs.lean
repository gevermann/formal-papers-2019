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

public import PaperLib.SetTheory.Ordinal.NormalSegment
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.CantorNormalForm
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Definitions, Basic Properties, and General Theorems (§1–§2)

This module formalizes §1 (ordinal arithmetic conventions, number classes, limit ordinals of the
second and third kind, distinguished sequences and Hardy functions, normal functions of class `k`,
and basic consequences) and §2 (Theorems 1–3 on limit continuity, derivatives, and common-value
intersections, plus diagonalization and non-normality of higher slices) of Heinz Bachmann (1950),
`arXiv:1903.04609`. It also includes the counterexample at `k = ω` (`ℵ_ ω` is singular) and the
sharp regularity hypothesis `(ℵ_ k).IsRegular` (`0 < k`).

## Main declarations

- `IsSecondKind`, `IsThirdKind`: limit ordinals of cofinality `ℵ₀` and `ℵ₁`, with sequence
  characterizations and the disjoint exhaustive classification of third-class limits.
- `IsAscendingSeq`, `hardySeqFn`: distinguished `ω`-sequences and Hardy-style transfinite
  function sequence on ordinals `< ω₁`.
- `IsNormalClass`, `IsNormalClassZero`: normal functions of class `k > 0` on `[1, ω_ k)` and
  monotone increasing number-theoretic functions (`k = 0`) on `[1, ω)`.
- `arrowRel`: Bachmann's thinning relation `α → β` (`Vφ_η ⊆ Vφ_α` for `α < η ≤ β`).
- `erratum_k_omega_normal_no_fixed_point`: counterexample at `k = ω` showing a normal function on
  `[1, ω_ ω)` need not have critical points when `ℵ_ ω` is singular.
- `sec2_theorem1`, `sec2_theorem2`, `sec2_theorem3`, `sec2_diag_normal`, `sec2_slice_not_normal`:
  §2 theorems on normal functions of regular class `k > 0`.

## Source correspondence

Corresponds to `main.tex`, §1 (lines 52–224) and §2 (lines 225–374).

## Formalization notes

- §1.3 (lines 178, 206) / §2 (lines 260, 315): asserting critical points for arbitrary `k > 0`
  fails when `k = ω` (`erratum_k_omega_normal_no_fixed_point`); repaired by `(ℵ_ k).IsRegular`.
  Line 177 writes `1 < x < ω_ k` instead of `1 ≤ x < ω_ k`, line 202 omits `ϕ` in
  `Lim_{x < ω_ k} ϕ(1 + x)`, and line 313 writes `ψ_{λ_ν}` for `ϕ_{λ_ν}`.
-/

public section

open Cardinal Order Ordinal Set
open scoped Ordinal

namespace Papers.arxiv_1903_04609

/-! ### Cardinal and initial-ordinal conveniences -/

/-- `ℵ₁` is regular. -/
lemma isRegular_aleph1 : (ℵ_ (1 : Ordinal.{0})).IsRegular :=
  isRegular_aleph_one

/-- `ℵ_ 2` is regular. -/
lemma isRegular_aleph2 : (ℵ_ (2 : Ordinal.{0})).IsRegular := by
  rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, ← succ_aleph]
  exact isRegular_succ (aleph0_le_aleph 1)

/-- `ℵ₁ ≠ ℵ₀`. -/
lemma aleph1_ne_aleph0 : (ℵ_ (1 : Ordinal.{0})) ≠ ℵ₀ :=
  aleph0_lt_aleph_one.ne'

/-- `ℵ_ 2 ≠ ℵ₀`. -/
lemma aleph2_ne_aleph0 : (ℵ_ (2 : Ordinal.{0})) ≠ ℵ₀ :=
  (aleph0_lt_aleph.2 (by simp)).ne'

/-- `ω < ω₁`. -/
lemma omega_lt_omega1 : (ω : Ordinal.{0}) < ω₁ := by
  rw [← omega_zero]
  exact omega_strictMono zero_lt_one

/-- `ω₁ < ω_ 2`. -/
lemma omega1_lt_omega2 : (ω₁ : Ordinal.{0}) < ω_ 2 :=
  omega_strictMono (by rw [← one_add_one_eq_two]; exact lt_add_one 1)

/-- Any ordinal `k > 0` satisfies `ℵ_ k ≠ ℵ₀`. -/
lemma aleph_ne_aleph0_of_pos {k : Ordinal.{0}} (hk : 0 < k) : ℵ_ k ≠ ℵ₀ :=
  (aleph0_lt_aleph.2 hk).ne'

/-- `ω_ k` exceeds `1`. -/
lemma one_lt_omega_of_ord (k : Ordinal.{0}) : (1 : Ordinal.{0}) < ω_ k :=
  one_lt_omega0.trans_le (omega0_le_omega k)

/-- `IsNormalOn κ f` is invariant under changing `f` off `[1, κ)`. -/
lemma isNormalOn_congr {κ : Ordinal.{0}} {f g : Ordinal.{0} → Ordinal.{0}}
    (hf : IsNormalOn κ f) (hfg : ∀ x, 1 ≤ x → x < κ → f x = g x) :
    IsNormalOn κ g where
  mapsTo _ hx1 hxκ := by
    rw [← hfg _ hx1 hxκ]
    exact hf.mapsTo hx1 hxκ
  strictMonoOn _ _ hx1 hxy hyκ := by
    rw [← hfg _ hx1 (hxy.trans hyκ), ← hfg _ (hx1.trans hxy.le) hyκ]
    exact hf.strictMonoOn hx1 hxy hyκ
  limit_eq x hx1 hxκ hlim := by
    rw [← hfg _ hx1 hxκ, hf.limit_eq hx1 hxκ hlim]
    refine iSup_congr fun y ↦ hfg y.1 y.2.1 (y.2.2.trans hxκ)

/-! ### §1.1 Limit ordinals, second kind, and third kind -/

/-- A limit ordinal `x` is of the second kind if it has cofinality `ℵ₀` (§1.1(5)(b)). -/
@[expose] def IsSecondKind (x : Ordinal.{0}) : Prop :=
  IsSuccLimit x ∧ x.cof = ℵ₀

/-- Unfolding lemma for `IsSecondKind`. -/
lemma isSecondKind_def (x : Ordinal.{0}) :
    IsSecondKind x ↔ IsSuccLimit x ∧ x.cof = ℵ₀ :=
  Iff.rfl

/-- A limit ordinal `x` is of the third kind if it has cofinality `ℵ₁` (§1.1(5)(c)). -/
@[expose] def IsThirdKind (x : Ordinal.{0}) : Prop :=
  IsSuccLimit x ∧ x.cof = ℵ₁

/-- Unfolding lemma for `IsThirdKind`. -/
lemma isThirdKind_def (x : Ordinal.{0}) :
    IsThirdKind x ↔ IsSuccLimit x ∧ x.cof = ℵ₁ :=
  Iff.rfl

/-- Any limit expression `x = ⨆ ν < lam, f ν` along a strictly ascending sequence of limit length
`lam` satisfies `ω ≤ lam` and `lam ≤ x` (§1.1(5)(a)). -/
lemma sec1_limit_length_bounds {x lam : Ordinal.{0}} (hlam : IsSuccLimit lam)
    {f : Ordinal.{0} → Ordinal.{0}} (hf : ∀ ⦃a b⦄, a < b → b < lam → f a < f b)
    (hx : x = ⨆ ν : Set.Iio lam, f ν.1) :
    ω ≤ lam ∧ lam ≤ x := by
  refine ⟨omega0_le_of_isSuccLimit hlam, ?_⟩
  have hle : ∀ a < lam, a ≤ f a := by
    intro a ha
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rcases zero_or_succ_or_isSuccLimit a with rfl | ⟨w, rfl⟩ | _
      · exact bot_le
      · have hw : w < lam := (lt_succ w).trans ha
        rw [succ_eq_add_one, add_one_le_iff]
        exact (ih w (lt_succ w) hw).trans_lt (hf (lt_succ w) ha)
      · refine le_of_forall_lt fun z hz ↦ ?_
        exact (ih z hz (hz.trans ha)).trans_lt (hf hz ha)
  rw [hx]
  refine le_of_forall_lt fun a ha ↦ ?_
  have ha1 : a + 1 < lam := hlam.add_one_lt ha
  exact (lt_add_one a).trans_le ((hle (a + 1) ha1).trans (Ordinal.le_iSup
    (fun ν : Set.Iio lam ↦ f ν.1) ⟨a + 1, ha1⟩))

private lemma iSup_Iio_omega0_nat {f : ℕ → Ordinal.{0}} :
    (⨆ n : ℕ, f n) = ⨆ i : Set.Iio (ω : Ordinal.{0}), f (lt_omega0.1 i.2).choose := by
  refine le_antisymm (Ordinal.iSup_le fun n ↦ ?_) (Ordinal.iSup_le fun i ↦ ?_)
  · have hn : (n : Ordinal.{0}) < ω := natCast_lt_omega0 n
    have hch : (lt_omega0.1 hn).choose = n :=
      Nat.cast_inj.1 (lt_omega0.1 hn).choose_spec.symm
    have hle := Ordinal.le_iSup (fun i : Set.Iio (ω : Ordinal.{0}) ↦
      f (lt_omega0.1 i.2).choose) ⟨n, hn⟩
    simpa [hch] using hle
  · exact Ordinal.le_iSup f (lt_omega0.1 i.2).choose

/-- Characterization of second-kind limit ordinals by strictly ascending `ω`-sequences. -/
lemma isSecondKind_iff_exists_seq_nat (x : Ordinal.{0}) :
    IsSecondKind x ↔ ∃ f : ℕ → Ordinal.{0}, StrictMono f ∧ x = ⨆ n : ℕ, f n := by
  constructor
  · rintro ⟨_, hxcof⟩
    have hord : x.cof.ord = ω := by rw [hxcof, ord_aleph0]
    obtain ⟨g, hg⟩ := Ordinal.exists_isFundamentalSeq hord
    let f : ℕ → Ordinal.{0} := fun n ↦ (g ⟨(n : Ordinal.{0}), natCast_lt_omega0 n⟩).1
    have hsm : StrictMono f := fun _ _ hmn ↦
      hg.strictMono (Subtype.mk_lt_mk.2 (Nat.cast_lt.2 hmn))
    refine ⟨f, hsm, ?_⟩
    rw [← hg.iSup_eq one_lt_omega0]
    refine le_antisymm (Ordinal.iSup_le fun i ↦ ?_) (Ordinal.iSup_le fun n ↦ ?_)
    · obtain ⟨n, hn⟩ := lt_omega0.1 i.2
      have hieq : i = ⟨n, natCast_lt_omega0 n⟩ := Subtype.ext hn
      rw [hieq]
      exact Ordinal.le_iSup f n
    · exact Ordinal.le_iSup (fun i : Set.Iio ω ↦ (g i).1) ⟨n, natCast_lt_omega0 n⟩
  · rintro ⟨f, hf, rfl⟩
    let g : Set.Iio (ω : Ordinal.{0}) → Ordinal.{0} := fun i ↦ f (lt_omega0.1 i.2).choose
    have hg : StrictMono g := by
      intro a b hab
      refine hf ?_
      rw [← Nat.cast_lt (α := Ordinal.{0}), ← (lt_omega0.1 a.2).choose_spec,
        ← (lt_omega0.1 b.2).choose_spec]
      exact hab
    have hsup : (⨆ n : ℕ, f n) = ⨆ i : Set.Iio (ω : Ordinal.{0}), g i := iSup_Iio_omega0_nat
    have hcof : (⨆ n : ℕ, f n).cof = ℵ₀ := by
      rw [hsup, cof_iSup_Iio hg isSuccLimit_omega0.isSuccPrelimit, cof_omega0]
    exact ⟨Ordinal.one_lt_cof_iff.1 (hcof ▸ one_lt_aleph0), hcof⟩

/-- Equivalence of second kind with admitting a strictly ascending sequence of limit length
`< ω₁` (§1.1(5)(b)). -/
lemma isSecondKind_iff_exists_seq_lt_omega1 (x : Ordinal.{0}) :
    IsSecondKind x ↔
      ∃ lam < ω₁, IsSuccLimit lam ∧ ∃ f : Ordinal.{0} → Ordinal.{0},
        (∀ ⦃a b⦄, a < b → b < lam → f a < f b) ∧ x = ⨆ ν : Set.Iio lam, f ν.1 := by
  classical
  constructor
  · intro hx
    obtain ⟨f, hf, hx_eq⟩ := (isSecondKind_iff_exists_seq_nat x).1 hx
    refine ⟨ω, omega_lt_omega1, isSuccLimit_omega0,
      fun ν ↦ if h : ν < ω then f (lt_omega0.1 h).choose else 0, ?_, ?_⟩
    · intro a b hab hb
      have ha : a < ω := hab.trans hb
      dsimp only
      rw [dite_eq_left ha, dite_eq_left hb]
      refine hf ?_
      rw [← Nat.cast_lt (α := Ordinal.{0}), ← (lt_omega0.1 ha).choose_spec,
        ← (lt_omega0.1 hb).choose_spec]
      exact hab
    · rw [hx_eq, iSup_Iio_omega0_nat]
      exact iSup_congr fun i ↦ by dsimp only; rw [dite_eq_left (mem_Iio.1 i.2)]
  · rintro ⟨lam, hlam_lt, hlam_lim, f, hf, rfl⟩
    have hsm : StrictMono (fun ν : Set.Iio lam ↦ f ν.1) := fun a b hab ↦ hf hab b.2
    have hcof : (⨆ ν : Set.Iio lam, f ν.1).cof = ℵ₀ := by
      rw [cof_iSup_Iio hsm hlam_lim.isSuccPrelimit,
        cof_eq_aleph0_of_isSuccLimit hlam_lim hlam_lt]
    exact ⟨Ordinal.one_lt_cof_iff.1 (hcof ▸ one_lt_aleph0), hcof⟩

/-- Characterization of third-kind limit ordinals by strictly ascending `ω₁`-sequences
(§1.1(5)(c)). -/
lemma isThirdKind_iff_exists_seq_omega1 (x : Ordinal.{0}) :
    IsThirdKind x ↔ ∃ f : Ordinal.{0} → Ordinal.{0},
      (∀ ⦃a b⦄, a < b → b < ω₁ → f a < f b) ∧ x = ⨆ ν : Set.Iio ω₁, f ν.1 := by
  classical
  constructor
  · rintro ⟨_, hxcof⟩
    have hord : x.cof.ord = ω₁ := by rw [hxcof, ord_aleph]
    obtain ⟨g, hg⟩ := Ordinal.exists_isFundamentalSeq hord
    refine ⟨fun ν ↦ if h : ν < ω₁ then (g ⟨ν, h⟩).1 else 0, ?_, ?_⟩
    · intro a b hab hb
      dsimp only
      rw [dite_eq_left (hab.trans hb), dite_eq_left hb]
      exact hg.strictMono (Subtype.mk_lt_mk.2 hab)
    · have hfun : (fun ν : Set.Iio ω₁ ↦ if h : ν.1 < ω₁ then (g ⟨ν.1, h⟩).1 else 0) =
          fun ν ↦ (g ν).1 := funext fun ν ↦ dite_eq_left ν.2
      dsimp only
      rw [hfun]
      exact (hg.iSup_eq (one_lt_omega_of_ord 1)).symm
  · rintro ⟨f, hf, rfl⟩
    have hsm : StrictMono (fun ν : Set.Iio ω₁ ↦ f ν.1) := fun a b hab ↦ hf hab b.2
    have hcof : (⨆ ν : Set.Iio ω₁, f ν.1).cof = ℵ₁ := by
      rw [cof_iSup_Iio hsm (isSuccLimit_omega 1).isSuccPrelimit, ← ord_aleph,
        isRegular_aleph1.cof_ord]
    exact ⟨Ordinal.one_lt_cof_iff.1 (hcof ▸ one_lt_aleph0.trans aleph0_lt_aleph_one), hcof⟩

/-- Exhaustive and disjoint classification of limit ordinals of the third number class into second
and third kinds (§1.1(5)). -/
lemma sec1_thirdClass_limit_classification {x : Ordinal.{0}} (hx_lim : IsSuccLimit x)
    (hx_lt : x < ω_ 2) :
    (IsSecondKind x ∨ IsThirdKind x) ∧ ¬ (IsSecondKind x ∧ IsThirdKind x) := by
  refine ⟨?_, fun ⟨h2, h3⟩ ↦ aleph1_ne_aleph0 (h3.2.symm.trans h2.2)⟩
  have hle : x.cof ≤ ℵ₁ := by
    refine (cof_le_card x).trans ?_
    rw [card_le_aleph_iff, show (1 : Ordinal.{0}) + 1 = 2 from one_add_one_eq_two]
    exact hx_lt
  have hge : ℵ₀ ≤ x.cof := aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 hx_lim)
  rcases hle.eq_or_lt with heq | hlt
  · exact Or.inr ⟨hx_lim, heq⟩
  · rw [lt_aleph_one_iff] at hlt
    exact Or.inl ⟨hx_lim, le_antisymm hlt hge⟩

/-! ### §1.2 Distinguished sequences and Hardy hierarchy -/

/-- A strictly ascending `ω`-sequence converging to `y` (§1.2). -/
@[expose] def IsAscendingSeq (y : Ordinal.{0}) (s : ℕ → Ordinal.{0}) : Prop :=
  StrictMono s ∧ ⨆ n : ℕ, s n = y

/-- Unfolding lemma for `IsAscendingSeq`. -/
lemma isAscendingSeq_def (y : Ordinal.{0}) (s : ℕ → Ordinal.{0}) :
    IsAscendingSeq y s ↔ StrictMono s ∧ ⨆ n : ℕ, s n = y :=
  Iff.rfl

/-- Every term of a strictly ascending sequence converging to `y` lies strictly below `y`. -/
lemma IsAscendingSeq.lt {y : Ordinal.{0}} {s : ℕ → Ordinal.{0}} (hs : IsAscendingSeq y s)
    (n : ℕ) : s n < y :=
  (hs.1 (Nat.lt_succ_self n)).trans_le (hs.2 ▸ Ordinal.le_iSup s (n + 1))

/-- Given distinguished sequences `seq` on countable limit ordinals, `hardySeqFn seq y x` defines
Bachmann's §1.2 Hardy-style sequence `f_y(x)` (`f_0(x) = 0`, `f_{y'+1}(x) = f_{y'}(x) + 1`,
`f_y(x) = f_{y_x}(x)` at limit `y`). -/
noncomputable def hardySeqFn (seq : Ordinal.{0} → ℕ → Ordinal.{0}) :
    Ordinal.{0} → ℕ → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun y rec x ↦
    if y = 0 then 0
    else if hsucc : ∃ y', y = y' + 1 then
      rec hsucc.choose ((lt_add_one hsucc.choose).trans_eq hsucc.choose_spec.symm) x + 1
    else if hlt : seq y x < y then rec (seq y x) hlt x else 0

/-- Evaluation of `hardySeqFn` at `0`. -/
@[simp]
lemma hardySeqFn_zero (seq : Ordinal.{0} → ℕ → Ordinal.{0}) (x : ℕ) :
    hardySeqFn seq 0 x = 0 := by
  rw [hardySeqFn, WellFoundedLT.fix_eq]
  simp

/-- Evaluation of `hardySeqFn` at successor ordinals. -/
lemma hardySeqFn_add_one (seq : Ordinal.{0} → ℕ → Ordinal.{0}) (y : Ordinal.{0}) (x : ℕ) :
    hardySeqFn seq (y + 1) x = hardySeqFn seq y x + 1 := by
  have hne : y + 1 ≠ 0 := (zero_lt_one.trans_le le_add_self).ne'
  have hex : ∃ y', y + 1 = y' + 1 := ⟨y, rfl⟩
  rw [hardySeqFn, WellFoundedLT.fix_eq]
  simp only [hne, ite_false, dite_eq_left hex]
  have hy : hex.choose = y := add_one_inj.1 hex.choose_spec.symm
  simp_rw [hy]

/-- Evaluation of `hardySeqFn` at limit ordinals given an ascending distinguished sequence. -/
lemma hardySeqFn_limit {seq : Ordinal.{0} → ℕ → Ordinal.{0}} {y : Ordinal.{0}}
    (hy : IsSuccLimit y) (hseq : IsAscendingSeq y (seq y)) (x : ℕ) :
    hardySeqFn seq y x = hardySeqFn seq (seq y x) x := by
  have hnot_succ : ¬ ∃ y', y = y' + 1 := fun ⟨y', hy'⟩ ↦
    not_isSuccLimit_succ y' (succ_eq_add_one y' ▸ hy' ▸ hy)
  rw [hardySeqFn, WellFoundedLT.fix_eq]
  simp only [hy.ne_zero, ite_false, dite_eq_right hnot_succ, dite_eq_left (hseq.lt x)]

/-! ### §1.3 Normal functions of class `k`, arrow relation, and `k = ω` counterexample -/

/-- A function `f` is normal of class `k` (`k > 0`) if it is `IsNormalOn (ω_ k) f`
(§1.3, repairing `1 < x` at `main.tex:177` to `1 ≤ x < ω_ k`). -/
abbrev IsNormalClass (k : Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) : Prop :=
  IsNormalOn (ω_ k) f

/-- A number-theoretic function (normal function of class `0`, §1.3 / §6.1) preserves `[1, ω)` and
is strictly ascending on `[1, ω)`. -/
structure IsNormalClassZero (f : Ordinal.{0} → Ordinal.{0}) : Prop where
  /-- Values on `[1, ω)` remain in `[1, ω)`. -/
  mapsTo : ∀ ⦃x⦄, 1 ≤ x → x < ω → 1 ≤ f x ∧ f x < ω
  /-- Strict monotonicity on `[1, ω)`. -/
  strictMonoOn : ∀ ⦃x y⦄, 1 ≤ x → x < y → y < ω → f x < f y

/-- Every normal function of class `k` satisfies `x ≤ f x` on `[1, ω_ k)` (§1.3). -/
lemma sec1_le_apply {k : Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass k f)
    {x : Ordinal.{0}} (hx1 : 1 ≤ x) (hxk : x < ω_ k) : x ≤ f x :=
  hf.le_apply hx1 hxk

/-- Every normal function of class `k` satisfies `x₂ - x₁ ≤ f x₂ - f x₁` on `[1, ω_ k)` (§1.3). -/
lemma sec1_sub_le_sub {k : Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass k f)
    {x₁ x₂ : Ordinal.{0}} (hx1 : 1 ≤ x₁) (hx12 : x₁ < x₂) (hx2k : x₂ < ω_ k) :
    x₂ - x₁ ≤ f x₂ - f x₁ :=
  hf.sub_le_sub hx1 hx12 hx2k

/-- `⨆ x < ω_ k, (1 + x) = ω_ k` (§1.3). -/
lemma sec1_iSup_one_add (k : Ordinal.{0}) :
    (⨆ x : Set.Iio (ω_ k), 1 + x.1) = ω_ k := by
  refine le_antisymm (Ordinal.iSup_le fun x ↦ ?_) (le_of_forall_lt fun y hy ↦ ?_)
  · exact (isPrincipal_add_omega k (one_lt_omega_of_ord k) x.2).le
  · exact (lt_add_one y).trans_le ((le_add_self : y + 1 ≤ 1 + (y + 1)).trans (Ordinal.le_iSup
      (fun x : Set.Iio (ω_ k) ↦ 1 + x.1) ⟨y + 1, (isSuccLimit_omega k).add_one_lt hy⟩))

/-- `⨆ x < ω_ k, f (1 + x) = ω_ k` for any normal function `f` of class `k` (§1.3, repairing
the omitted `ϕ` at `main.tex:202`). -/
lemma sec1_iSup_apply_one_add {k : Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}}
    (hf : IsNormalClass k f) :
    (⨆ x : Set.Iio (ω_ k), f (1 + x.1)) = ω_ k := by
  refine le_antisymm (Ordinal.iSup_le fun x ↦ ?_) ?_
  · have h1x : 1 ≤ 1 + x.1 := le_self_add
    have hlt : 1 + x.1 < ω_ k := (isPrincipal_add_omega k) (one_lt_omega_of_ord k) x.2
    exact (hf.lt h1x hlt).le
  · conv_lhs => rw [← sec1_iSup_one_add k]
    refine Ordinal.iSup_le fun x ↦ ?_
    have hlt : 1 + x.1 < ω_ k := (isPrincipal_add_omega k) (one_lt_omega_of_ord k) x.2
    exact (hf.le_apply le_self_add hlt).trans (Ordinal.le_iSup
      (fun y : Set.Iio (ω_ k) ↦ f (1 + y.1)) x)

/-- Bachmann's arrow relation `α → β`: for all `η` with `α < η ≤ β`, `Vφ_η ⊆ Vφ_α` (§3.2). -/
@[expose] def arrowRel (κ : Ordinal.{0}) (φ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (α β : Ordinal.{0}) : Prop :=
  ∀ η, α < η → η ≤ β → segVal κ (φ η) ⊆ segVal κ (φ α)

/-- Transitivity of the arrow relation `α → β → γ`. -/
lemma arrowRel_trans {κ : Ordinal.{0}} {φ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}}
    {α β γ : Ordinal.{0}} (hαβ : α < β) (h1 : arrowRel κ φ α β) (h2 : arrowRel κ φ β γ) :
    arrowRel κ φ α γ := by
  intro η hαη hηγ
  rcases le_or_gt η β with hηβ | hβη
  · exact h1 η hαη hηβ
  · exact (h2 η hβη hηγ).trans (h1 β hαβ le_rfl)

/-- Step arrow `α → α + 1` reduces to `Vφ_{α+1} ⊆ Vφ_α`. -/
lemma arrowRel_add_one_iff {κ : Ordinal.{0}} {φ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}}
    {α : Ordinal.{0}} :
    arrowRel κ φ α (α + 1) ↔ segVal κ (φ (α + 1)) ⊆ segVal κ (φ α) := by
  refine ⟨fun h ↦ h (α + 1) (lt_add_one α) le_rfl, fun h η hαη hηα1 ↦ ?_⟩
  have heq : η = α + 1 := le_antisymm hηα1 (add_one_le_of_lt hαη)
  simpa [heq] using h

/-- Monotonicity of `arrowRel` in the right endpoint. -/
lemma arrowRel_of_le_right {κ : Ordinal.{0}} {φ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}}
    {α β β' : Ordinal.{0}} (h : arrowRel κ φ α β') (hβ : β ≤ β') : arrowRel κ φ α β :=
  fun η hαη hηβ ↦ h η hαη (hηβ.trans hβ)

/-- Value-set inclusion derived from `arrowRel κ φ α β` when `α < β`. -/
lemma arrowRel.subset {κ : Ordinal.{0}} {φ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}}
    {α β : Ordinal.{0}} (h : arrowRel κ φ α β) (hαβ : α < β) :
    segVal κ (φ β) ⊆ segVal κ (φ α) :=
  h β hαβ le_rfl

/-- Reflexivity of `arrowRel κ φ α α`. -/
lemma arrowRel_self {κ : Ordinal.{0}} {φ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}}
    (α : Ordinal.{0}) : arrowRel κ φ α α :=
  fun _ h1 h2 ↦ absurd (h1.trans_le h2) (lt_irrefl _)

/-- Extending `arrowRel` along `α ≤ α'` when both `arrowRel κ φ α α'` and `arrowRel κ φ α' β`. -/
lemma arrowRel_trans_le {κ : Ordinal.{0}} {φ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}}
    {α α' β : Ordinal.{0}} (h1 : arrowRel κ φ α α') (h2 : arrowRel κ φ α' β)
    (hα : α ≤ α') : arrowRel κ φ α β := by
  rcases hα.eq_or_lt with rfl | hlt
  · exact h2
  · exact arrowRel_trans hlt h1 h2

/-- Counterexample to §1.3 (`main.tex:178, 206`) at `k = ω`: `ℵ_ ω` is singular, and there exists
a normal function of class `ω` on `[1, ω_ ω)` with NO critical points. -/
theorem erratum_k_omega_normal_no_fixed_point :
    ∃ f : Ordinal.{0} → Ordinal.{0},
      IsNormalClass ω f ∧ ∀ x, 1 ≤ x → x < ω_ ω → x < f x := by
  classical
  have hnonempty : ∀ x < ω_ ω, ∃ n : ℕ, x ≤ ω_ (n : Ordinal.{0}) := by
    intro x hx
    rw [isNormal_omega.apply_of_isSuccLimit isSuccLimit_omega0] at hx
    obtain ⟨a, ha⟩ := Ordinal.lt_iSup_iff.1 hx
    obtain ⟨n, hn⟩ := lt_omega0.1 a.2
    exact ⟨n, hn ▸ ha.le⟩
  let idx : Ordinal.{0} → ℕ := fun x ↦ if hx : x < ω_ ω then Nat.find (hnonempty x hx) else 0
  let f : Ordinal.{0} → Ordinal.{0} := fun x ↦ ω_ (idx x + 1 : ℕ) + x
  have hle_idx : ∀ x < ω_ ω, x ≤ ω_ (idx x : Ordinal.{0}) := fun x hx ↦ by
    simpa [idx, dite_eq_left hx] using Nat.find_spec (hnonempty x hx)
  have idx_le : ∀ {x} {n : ℕ}, x < ω_ ω → x ≤ ω_ (n : Ordinal.{0}) → idx x ≤ n :=
    fun hx hle ↦ by
      have hdef : idx _ = Nat.find (hnonempty _ hx) := dite_eq_left hx
      rw [hdef]
      exact Nat.find_le hle
  have idx_mono : ∀ {x y}, x ≤ y → y < ω_ ω → idx x ≤ idx y := fun {x y} hxy hy ↦
    idx_le (hxy.trans_lt hy) (hxy.trans (hle_idx y hy))
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx1 hxω
    refine ⟨?_, ?_⟩
    · exact (one_lt_omega_of_ord _).le.trans le_self_add
    · have hlt_om : ω_ ((idx x + 1 : ℕ) : Ordinal.{0}) < ω_ ω :=
        omega_strictMono (natCast_lt_omega0 (idx x + 1))
      exact (isPrincipal_add_omega ω) hlt_om hxω
  · intro x y _ hxy hyω
    have hix : idx x ≤ idx y := idx_mono hxy.le hyω
    rcases hix.eq_or_lt with heq | hlt
    · simp only [f, heq]
      exact (add_lt_add_iff_left _).2 hxy
    · have hx_lt : x < ω_ (idx x + 1 : ℕ) :=
        (hle_idx x (hxy.trans hyω)).trans_lt (omega_strictMono (Nat.cast_lt.2 (Nat.lt_succ_self _)))
      have hsub1 : (ω_ ((idx x + 1 : ℕ) : Ordinal.{0})) < ω_ ((idx y + 1 : ℕ) : Ordinal.{0}) :=
        omega_strictMono (Nat.cast_lt.2 (Nat.add_lt_add_right hlt 1))
      have hsub2 : x < ω_ ((idx y + 1 : ℕ) : Ordinal.{0}) :=
        hx_lt.trans hsub1
      have hsum : f x < ω_ ((idx y + 1 : ℕ) : Ordinal.{0}) :=
        (isPrincipal_add_omega _) hsub1 hsub2
      exact hsum.trans_le le_self_add
  · intro x _ hxω hx_lim
    refine le_antisymm ?_ ?_
    · cases hidx : idx x with
      | zero =>
        have hx_le0 : x ≤ ω := by simpa [hidx] using hle_idx x hxω
        have hx_eq : x = ω := le_antisymm hx_le0 (omega0_le_of_isSuccLimit hx_lim)
        subst hx_eq
        have hy_idx : ∀ y < ω, idx y = 0 := fun y hy ↦
          Nat.le_zero.1 (idx_le (hy.trans (by conv_lhs => rw [← omega_zero]
                                              exact omega_strictMono omega0_pos))
            (by simpa using hy.le))
        simp only [f, hidx, Nat.zero_add, Nat.cast_one]
        rw [(isNormal_add_right (ω_ (1 : Ordinal.{0}))).apply_of_isSuccLimit isSuccLimit_omega0]
        refine Ordinal.iSup_le fun y ↦ ?_
        rcases lt_or_ge y.1 1 with hy1 | hy1
        · have hle1 : ω_ (1 : Ordinal.{0}) + y.1 ≤ f 1 := by
            simp only [f, hy_idx 1 one_lt_omega0, Nat.zero_add, Nat.cast_one]
            exact (isNormal_add_right _).monotone hy1.le
          exact hle1.trans
            (Ordinal.le_iSup (fun z : Set.Ico 1 ω ↦ f z.1) ⟨1, le_rfl, one_lt_omega0⟩)
        · have heq_y : ω_ (1 : Ordinal.{0}) + y.1 = f y.1 := by
            simp [f, hy_idx y.1 y.2]
          rw [heq_y]
          exact Ordinal.le_iSup (fun z : Set.Ico 1 ω ↦ f z.1) ⟨y.1, hy1, y.2⟩
      | succ m =>
        have hlt_m : ω_ (m : Ordinal.{0}) < x := by
          by_contra! hle_m
          have hsm : idx x ≤ m := idx_le hxω hle_m
          omega
        have hx_le_succ : x ≤ ω_ ((m + 1 : ℕ) : Ordinal.{0}) := by
          simpa [hidx] using hle_idx x hxω
        have hy_idx : ∀ y, ω_ (m : Ordinal.{0}) < y → y < x → idx y = m + 1 := by
          intro y hmy hyx
          refine Nat.le_antisymm ?_ ?_
          · exact idx_le (hyx.trans hxω) (hyx.le.trans hx_le_succ)
          · by_contra! hlt_n
            have hle_y : y ≤ ω_ (idx y : Ordinal.{0}) := hle_idx y (hyx.trans hxω)
            have hle_m' : ω_ (idx y : Ordinal.{0}) ≤ ω_ (m : Ordinal.{0}) :=
              omega_strictMono.monotone (Nat.cast_le.2 (Nat.lt_succ_iff.1 hlt_n))
            exact hmy.not_ge (hle_y.trans hle_m')
        simp only [f, hidx]
        rw [(isNormal_add_right (ω_ ((m + 1 + 1 : ℕ) : Ordinal.{0}))).apply_of_isSuccLimit
          hx_lim]
        refine Ordinal.iSup_le fun y ↦ ?_
        set z := max (ω_ (m : Ordinal.{0}) + 1) y.1
        have hz_gt : ω_ (m : Ordinal.{0}) < z := (lt_add_one _).trans_le (le_max_left _ _)
        have hz_lt : z < x := max_lt (hx_lim.add_one_lt hlt_m) y.2
        have hz_1 : 1 ≤ z := (one_lt_omega_of_ord m).le.trans hz_gt.le
        have hle_fz : ω_ ((m + 1 + 1 : ℕ) : Ordinal.{0}) + y.1 ≤ f z := by
          simp only [f, hy_idx z hz_gt hz_lt]
          exact add_le_add_right (le_max_right _ _) _
        exact hle_fz.trans (Ordinal.le_iSup (fun w : Set.Ico 1 x ↦ f w.1) ⟨z, hz_1, hz_lt⟩)
    · refine Ordinal.iSup_le fun y ↦ ?_
      have hix : idx y.1 ≤ idx x := idx_mono y.2.2.le hxω
      rcases hix.eq_or_lt with heq | hlt
      · simp only [f, heq]
        exact (add_le_add_iff_left _).2 y.2.2.le
      · have hy_lt : y.1 < ω_ ((idx y.1 + 1 : ℕ) : Ordinal.{0}) :=
          (hle_idx y.1 (y.2.2.trans hxω)).trans_lt
            (omega_strictMono (Nat.cast_lt.2 (Nat.lt_succ_self _)))
        have hsub1 : ω_ ((idx y.1 + 1 : ℕ) : Ordinal.{0}) < ω_ ((idx x + 1 : ℕ) : Ordinal.{0}) :=
          omega_strictMono (Nat.cast_lt.2 (Nat.add_lt_add_right hlt 1))
        exact ((isPrincipal_add_omega _) hsub1 (hy_lt.trans hsub1)).le.trans le_self_add
  · intro x _ hxω
    have hx_lt : x < ω_ ((idx x + 1 : ℕ) : Ordinal.{0}) :=
      (hle_idx x hxω).trans_lt (omega_strictMono (Nat.cast_lt.2 (Nat.lt_succ_self _)))
    exact hx_lt.trans_le le_self_add

/-- Sharp repair of §1.3 (`main.tex:206`): when `(ℵ_ k).IsRegular` (`0 < k`), the critical-point
derivative `segDeriv (ω_ k) ϕ` is again a normal function of class `k`. -/
lemma sec1_deriv_normal_of_regular {k : Ordinal.{0}} (hk : 0 < k) (hreg : (ℵ_ k).IsRegular)
    {φ : Ordinal.{0} → Ordinal.{0}} (hφ : IsNormalClass k φ) :
    IsNormalClass k (segDeriv (ω_ k) φ) := by
  simp only [IsNormalClass, ← ord_aleph] at hφ ⊢
  exact hφ.isNormalOn_segDeriv hreg (aleph_ne_aleph0_of_pos hk)

/-! ### §2 Three theorems about normal functions (regular class `k > 0`) -/

/-- §2 Theorem 1 (`main.tex:235`): continuity along any ascending sequence of limit length `λ`
strictly below `ω_ k` starting above `0`. -/
theorem sec2_theorem1 {k : Ordinal.{0}} {φ : Ordinal.{0} → Ordinal.{0}} (hφ : IsNormalClass k φ)
    {x lam : Ordinal.{0}} (hxk : x < ω_ k) (hlam : IsSuccLimit lam)
    {g : Ordinal.{0} → Ordinal.{0}} (hg0 : 0 < g 0)
    (hg : ∀ ⦃a b⦄, a < b → b < lam → g a < g b)
    (hx : x = ⨆ ν : Set.Iio lam, g ν.1) :
    φ x = ⨆ ν : Set.Iio lam, φ (g ν.1) ∧
      ∀ ⦃a b⦄, a < b → b < lam → φ (g a) < φ (g b) := by
  let g' : Set.Iio lam → Ordinal.{0} := fun ν ↦ g ν.1
  have hg'_sm : StrictMono g' := fun _ b hab ↦ hg hab b.2
  have hg'_1 : ∀ ν : Set.Iio lam, 1 ≤ g' ν := fun ν ↦ by
    rcases eq_or_ne ν.1 0 with h0 | hne
    · simpa [g', h0] using one_le_iff_pos.2 hg0
    · exact one_le_iff_pos.2 (hg0.trans (hg (pos_iff_ne_zero.2 hne) ν.2))
  have hnoMax : NoMaxOrder (Set.Iio lam) :=
    ⟨fun a ↦ ⟨⟨a.1 + 1, hlam.add_one_lt a.2⟩, lt_add_one a.1⟩⟩
  have hne : Nonempty (Set.Iio lam) := ⟨⟨0, hlam.bot_lt⟩⟩
  have hx_lt : ⨆ ν : Set.Iio lam, g' ν < ω_ k := hx ▸ hxk
  have hres := hφ.apply_iSup_of_isSuccLimit hg'_sm hg'_1 hx_lt
  rw [← hx] at hres
  refine ⟨hres.1, fun a b hab hb ↦
    hres.2 (show (⟨a, hab.trans hb⟩ : Set.Iio lam) < ⟨b, hb⟩ from hab)⟩

/-- §2 Theorem 2 (`main.tex:256`, repaired `1 ≤ x < ω_ k`): limit iteration formulas for the
first-point derivative `segDeriv (ω_ k) φ` when `(ℵ_ k).IsRegular` (`0 < k`). -/
theorem sec2_theorem2 {k : Ordinal.{0}} (hk : 0 < k) (hreg : (ℵ_ k).IsRegular)
    {φ : Ordinal.{0} → Ordinal.{0}} (hφ : IsNormalClass k φ)
    (hlim : ∀ z ∈ segVal (ω_ k) φ, IsSuccLimit z) :
    segDeriv (ω_ k) φ 1 = ⨆ n : ℕ, φ^[n] 1 ∧ StrictMono (fun n : ℕ ↦ φ^[n] 1) ∧
      ∀ x, 1 ≤ x → x + 1 < ω_ k →
        segDeriv (ω_ k) φ (x + 1) =
          ⨆ n : ℕ, φ^[n] (segDeriv (ω_ k) φ x + 1) ∧
          StrictMono (fun n : ℕ ↦ φ^[n] (segDeriv (ω_ k) φ x + 1)) := by
  simp only [IsNormalClass, ← ord_aleph] at hφ hlim ⊢
  have h1 := hφ.segDeriv_one_eq_iSup hreg hlim
  refine ⟨h1.1, h1.2, fun x hx1 hx_lt ↦
    hφ.segDeriv_add_one_eq_iSup hreg (aleph_ne_aleph0_of_pos hk) hlim hx1 hx_lt⟩

/-- §2 Theorem 3 (`main.tex:309`, repaired `ϕ_{λ_ν}` and `1 ≤ x < ω_ k`): limit formulas for the
common-value enumerator `segInter` under condition I). -/
theorem sec2_theorem3 {k : Ordinal.{0}} (hk : 0 < k) (hreg : (ℵ_ k).IsRegular)
    {lam pi : Ordinal.{0}} (hlam : IsSuccLimit lam) (hlamk : lam < ω_ k)
    (hpi : IsSuccLimit pi)
    {σ : Ordinal.{0} → Ordinal.{0}} (hσ_mono : ∀ ⦃a b⦄, a < b → b < pi → σ a < σ b)
    (hσ_lt : ∀ ν < pi, σ ν < lam) (hσ_sup : ⨆ ν : Set.Iio pi, σ ν.1 = lam)
    {φ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}}
    (hφ : ∀ μ < lam, IsNormalClass k (φ μ))
    (hlim : ∀ μ < lam, ∀ z ∈ segVal (ω_ k) (φ μ), IsSuccLimit z)
    (hcond : ∀ μ, 1 ≤ μ → μ < lam → segVal (ω_ k) (φ μ) ⊆
      ⋂ ν < μ, segVal (ω_ k) (segDeriv (ω_ k) (φ ν))) :
    let ψ := segInter (ω_ k) fun μ : Set.Iio lam ↦ φ μ.1
    IsNormalClass k ψ ∧
      segVal (ω_ k) ψ = ⋂ μ : Set.Iio lam, segVal (ω_ k) (φ μ.1) ∧
      ψ 1 = ⨆ ν : Set.Iio pi, φ (σ ν.1) 1 ∧
      StrictMono (fun ν : Set.Iio pi ↦ φ (σ ν.1) 1) ∧
      ∀ x, 1 ≤ x → x + 1 < ω_ k →
        ψ (x + 1) = ⨆ ν : Set.Iio pi, φ (σ ν.1) (ψ x + 1) ∧
        StrictMono (fun ν : Set.Iio pi ↦ φ (σ ν.1) (ψ x + 1)) := by
  simp only [IsNormalClass, ← ord_aleph] at hlamk hφ hlim hcond ⊢
  have hne0 := aleph_ne_aleph0_of_pos hk
  obtain ⟨hn, hv⟩ := isNormalOn_segInter_Iio hreg hne0 hlam hlamk hφ
  obtain ⟨h1, hsm1⟩ := segInter_one_eq_iSup hreg hne0 hlam hlamk hpi hσ_mono hσ_lt
    hσ_sup hφ hlim hcond
  refine ⟨hn, hv, h1, hsm1, fun x hx1 hx_lt ↦
    segInter_add_one_eq_iSup hreg hne0 hlam hlamk hpi hσ_mono hσ_lt hσ_sup
      hφ hlim hcond hx1 hx_lt⟩

/-- §2.4 Diagonalization (`main.tex:352`): under condition II), `x ↦ φ x 1` is normal of class
`k`. -/
theorem sec2_diag_normal {k : Ordinal.{0}} (hk : 0 < k) (hreg : (ℵ_ k).IsRegular)
    {φ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}}
    (hφ : ∀ μ < ω_ k, IsNormalClass k (φ μ))
    (hsub : ∀ μ, 1 ≤ μ → μ < ω_ k →
      segVal (ω_ k) (φ μ) ⊆ ⋂ ν < μ, segVal (ω_ k) (segDeriv (ω_ k) (φ ν)))
    (hlim : ∀ μ < ω_ k, IsSuccLimit μ →
      segVal (ω_ k) (φ μ) = ⋂ ν : Set.Iio μ, segVal (ω_ k) (φ ν.1))
    (hlim_val : ∀ μ < ω_ k, ∀ z ∈ segVal (ω_ k) (φ μ), IsSuccLimit z) :
    IsNormalClass k (fun x ↦ φ x 1) := by
  simp only [IsNormalClass, ← ord_aleph] at hφ hsub hlim hlim_val ⊢
  exact isNormalOn_diag_one hreg (aleph_ne_aleph0_of_pos hk) hφ hsub hlim hlim_val

/-- §2.4 Non-normality of higher slices (`main.tex:369`): for fixed `a` with `1 < a < ω_ k`,
`μ ↦ φ μ a` is not normal of class `k`. -/
theorem sec2_slice_not_normal {k : Ordinal.{0}} (hk : 0 < k) (hreg : (ℵ_ k).IsRegular)
    {φ : Ordinal.{0} → Ordinal.{0} → Ordinal.{0}}
    (hdiag : IsNormalClass k (fun x ↦ φ x 1))
    (hφ : ∀ μ < ω_ k, IsNormalClass k (φ μ))
    {a : Ordinal.{0}} (ha1 : 1 < a) (hak : a < ω_ k) :
    ¬ IsNormalClass k (fun μ ↦ φ μ a) := by
  simp only [IsNormalClass, ← ord_aleph] at hdiag hφ hak ⊢
  exact not_isNormalOn_diag_of_one_lt hreg (aleph_ne_aleph0_of_pos hk) hdiag hφ ha1 hak

end Papers.arxiv_1903_04609
