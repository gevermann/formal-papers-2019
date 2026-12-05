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

public import Papers.arxiv_1903_04609.VeblenHierarchy
public import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Veblen Distinguished Sequences and Comparison with Cantor's ε-Numbers (§3.3–§3.4)

This module formalizes §3.3 and §3.4 of Heinz Bachmann (1950), `arXiv:1903.04609`:

- Existence and uniqueness of the maximal Veblen index `maxVeblenIdx y ≤ ω₁ ^ ω₁` for
  `y ∈ segVal ω₁ (veblenPhi 0)` strictly below `E(1) := veblenPhi (ω₁ ^ ω₁ + 1) 1` (§3.3).
- Construction of Bachmann's distinguished `ω`-sequences `veblenDistSeq y : ℕ → Ordinal.{0}` for
  every limit ordinal `y < veblenPhi (ω₁ ^ ω₁ + 1) 1`, proved strictly ascending with positive
  initial term `0 < veblenDistSeq y 0` and limit `y` (`sec3_distSeq_valid`).
- Comparison with Cantor's `ε`-numbers (§3.4): derivative formula `sec3_opow_deriv_eq` for
  `(α ^ ·)` (`ω ≤ α < ω₁`), identification `veblenPhi 1 (1 + ν) = Ordinal.epsilon ν`, and the
  `ω`-sequence `cantorEps`, `cantorEta`, `cantorZeta`, `cantorTower`, and `cantorLambda = φ₂(ω)`.

## Main declarations

- `maxVeblenIdx`, `exists_maxVeblenIdx`: maximal Veblen hierarchy level for values `< E(1)`.
- `veblenDistSeq`, `sec3_distSeq_valid`: distinguished `ω`-sequences up to `E(1)`.
- `veblenPhi_one_eq_epsilon`, `sec3_opow_deriv_eq`: derivative of `(α ^ ·)` via `veblenPhi 1`.
- `cantorEps`, `cantorEta`, `cantorZeta`, `cantorTower`, `cantorLambda`, and their §3.4 identities.

## Source correspondence

Corresponds to `main.tex`, §3.3 (lines 607–704) and §3.4
(lines 705–802).

## Formalization notes

- §3.3 (`main.tex:614, 632, 658, 662, 690, 698`): minor typographical slips (`$1+\eta$` for `$1+n$`,
  `$x_1$` for `$x_1'$`, `$\tau_n$` for `$\tau_\eta$`, `$y' > y$` for `$\eta' > \eta$`,
  `$\tau_{\eta_n}$` for `$\tau_{\zeta_n}$`, and `$\omega^\omega+1$` for `$\Omega^\Omega+1$`); line
  672 writes `$\eta_{x'+1}$ is again third kind`, whereas the finite descent `ζ₀ > … > ζₙ ≥ 1`
  simply terminates at the first `ζₙ` not of the third kind.
- §3.4 (`main.tex:782, 789, 793`): typographical slips (`$\phi(1+\nu)$` for `$\phi_1(1+\nu)$`,
  `$\eta_\nu = \phi_1(\eta+1)$` for `$\phi_1(\eta+\nu)$`, and `$\psi_2(2)$` for `$\phi_2(2)$`).
-/

public section

namespace Papers.arxiv_1903_04609

open Cardinal Order Ordinal Set
open scoped Ordinal

/-! ### Private ordinal and supremum conveniences -/

private lemma one_lt_omega1 : (1 : Ordinal.{0}) < ω₁ := one_lt_omega_of_ord 1
private lemma isSuccLimit_omega1 : IsSuccLimit (ω₁ : Ordinal.{0}) := isSuccLimit_omega 1
private lemma isPrincipal_add_omega1 : IsPrincipal (· + ·) (ω₁ : Ordinal.{0}) :=
  isPrincipal_add_omega 1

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

private lemma one_add_sub_one (z : Ordinal.{0}) : (1 + z) - 1 = z :=
  (isNormal_add_right (1 : Ordinal.{0})).strictMono.injective
    (Ordinal.add_sub_cancel_of_le le_self_add)

private lemma sub_one_of_isSuccLimit {x : Ordinal.{0}} (hx : IsSuccLimit x) : x - 1 = x := by
  have h1x : (1 : Ordinal.{0}) + x = x :=
    add_of_omega0_le one_lt_omega0 (omega0_le_of_isSuccLimit hx)
  exact (isNormal_add_right (1 : Ordinal.{0})).strictMono.injective
    ((Ordinal.add_sub_cancel_of_le (one_lt_omega0.le.trans (omega0_le_of_isSuccLimit hx))).trans
      h1x.symm)

private lemma add_one_sub_one_of_one_le {x : Ordinal.{0}} (hx : 1 ≤ x) :
    (x + 1) - 1 = (x - 1) + 1 := by
  apply (isNormal_add_right (1 : Ordinal.{0})).strictMono.injective
  calc (1 : Ordinal.{0}) + ((x + 1) - 1) = x + 1 :=
        Ordinal.add_sub_cancel_of_le (hx.trans le_self_add)
    _ = (1 + (x - 1)) + 1 := by rw [Ordinal.add_sub_cancel_of_le hx]
    _ = 1 + ((x - 1) + 1) := add_assoc _ _ _

private lemma iSup_Iio_one_add {η : Ordinal.{0}} (hη : IsSuccLimit η) :
    (⨆ x : Set.Iio η, (1 : Ordinal.{0}) + x.1) = η := by
  refine le_antisymm (Ordinal.iSup_le fun x ↦ (one_add_lt_of_isSuccLimit hη x.2).le)
    (le_of_forall_lt fun y hy ↦ (lt_add_one y).trans_le ((le_add_self : y + 1 ≤ 1 + (y + 1)).trans
      (Ordinal.le_iSup (fun x : Set.Iio η ↦ 1 + x.1) ⟨y + 1, hη.add_one_lt hy⟩)))

private lemma iSup_one_add_nat : (⨆ n : ℕ, (1 : Ordinal.{0}) + n) = ω := by
  refine le_antisymm (Ordinal.iSup_le fun n ↦ ?_) (le_of_forall_lt fun y hy ↦ ?_)
  · exact (isPrincipal_add_omega0 one_lt_omega0 (natCast_lt_omega0 n)).le
  · obtain ⟨m, rfl⟩ := lt_omega0.1 hy
    have hlt : (m : Ordinal.{0}) < ((m + 1 : ℕ) : Ordinal.{0}) :=
      Nat.cast_lt.2 (Nat.lt_succ_self m)
    exact hlt.trans_le (le_add_self.trans (Ordinal.le_iSup (fun n : ℕ ↦ (1 : Ordinal.{0}) + n)
      (m + 1)))

private lemma iSup_comp_of_iSup_eq {y lam : Ordinal.{0}} {f : Ordinal.{0} → Ordinal.{0}}
    {σ : ℕ → Ordinal.{0}} (hf : StrictMono (fun x : Set.Iio lam ↦ f x.1))
    (hy : y = ⨆ x : Set.Iio lam, f x.1) (hσ : IsAscendingSeq lam σ) :
    StrictMono (fun n : ℕ ↦ f (σ n)) ∧ (⨆ n : ℕ, f (σ n)) = y := by
  have hsm : StrictMono (fun n : ℕ ↦ f (σ n)) := fun m n hmn ↦
    @hf ⟨σ m, hσ.lt m⟩ ⟨σ n, hσ.lt n⟩ (Subtype.mk_lt_mk.2 (hσ.1 hmn))
  refine ⟨hsm, le_antisymm ?_ ?_⟩
  · rw [hy]
    exact Ordinal.iSup_le fun n ↦ Ordinal.le_iSup (fun x : Set.Iio lam ↦ f x.1) ⟨σ n, hσ.lt n⟩
  · rw [hy]
    refine Ordinal.iSup_le fun x ↦ ?_
    have hx : x.1 < ⨆ n : ℕ, σ n := hσ.2.symm ▸ x.2
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
    exact (@hf x ⟨σ n, hσ.lt n⟩ (Subtype.mk_lt_mk.2 hn)).le.trans
      (Ordinal.le_iSup (fun m : ℕ ↦ f (σ m)) n)

private lemma not_isSuccLimit_of_add_one {a b : Ordinal.{0}} (h : a = b + 1) :
    ¬ IsSuccLimit a := h ▸ succ_eq_add_one b ▸ not_isSuccLimit_succ b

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

private lemma segVal_veblenPhi_secondKind {η : Ordinal.{0}} (hη_lim : IsSuccLimit η)
    (hη_le : η ≤ ω₁ ^ ω₁) (hlen : veblenLen η < ω₁) :
    segVal ω₁ (veblenPhi η) =
      ⋂ μ : Set.Iio (veblenLen η), segVal ω₁ (veblenPhi (veblenSeq η μ.1)) := by
  rw [veblenPhi_secondKind hη_lim hη_le hlen]
  exact (isNormalOn_segInter_omega1 (isSuccLimit_veblenLen hη_lim hη_le) hlen
    fun μ ↦ veblenPhi_normal ((veblenSeq_lt hη_lim hη_le μ.2).le.trans
      (hη_le.trans le_self_add))).2

/-! ### §3.3 Maximal Veblen index and distinguished sequences up to `E(1)` -/

/-- Maximal index `η ≤ ω₁ ^ ω₁` such that `y ∈ segVal ω₁ (veblenPhi η)` (§3.3). -/
noncomputable def maxVeblenIdx (y : Ordinal.{0}) : Ordinal.{0} :=
  sSup {η : Ordinal.{0} | η ≤ ω₁ ^ ω₁ ∧ y ∈ segVal ω₁ (veblenPhi η)}

/-- Definitional unfolding of `maxVeblenIdx`. -/
lemma maxVeblenIdx_def (y : Ordinal.{0}) :
    maxVeblenIdx y = sSup {η : Ordinal.{0} | η ≤ ω₁ ^ ω₁ ∧ y ∈ segVal ω₁ (veblenPhi η)} := by
  rw [maxVeblenIdx]

/-- Every `y ∈ segVal ω₁ (veblenPhi 0)` with `y < veblenPhi (ω₁ ^ ω₁ + 1) 1` admits a largest
Veblen level `η = maxVeblenIdx y ≤ ω₁ ^ ω₁` containing `y` in its value set (§3.3). -/
theorem maxVeblenIdx_spec {y : Ordinal.{0}} (hy0 : y ∈ segVal ω₁ (veblenPhi 0))
    (hyE : y < veblenPhi (ω₁ ^ ω₁ + 1) 1) :
    maxVeblenIdx y ≤ ω₁ ^ ω₁ ∧ y ∈ segVal ω₁ (veblenPhi (maxVeblenIdx y)) ∧
      ∀ η', maxVeblenIdx y < η' → η' ≤ ω₁ ^ ω₁ + 1 → y ∉ segVal ω₁ (veblenPhi η') := by
  let S : Set Ordinal.{0} := {η : Ordinal.{0} | η ≤ ω₁ ^ ω₁ ∧ y ∈ segVal ω₁ (veblenPhi η)}
  have hS_ne : S.Nonempty := ⟨0, bot_le, hy0⟩
  have hS_bdd : BddAbove S := ⟨ω₁ ^ ω₁, fun _ h ↦ h.1⟩
  have hη_le : maxVeblenIdx y ≤ ω₁ ^ ω₁ := csSup_le hS_ne fun _ h ↦ h.1
  have hy_top : y ∉ segVal ω₁ (veblenPhi (ω₁ ^ ω₁ + 1)) := by
    rintro ⟨x, ⟨hx1, hxω⟩, rfl⟩
    exact hyE.not_ge ((veblenPhi_normal le_rfl).monotoneOn le_rfl hx1 hxω)
  have hmem : maxVeblenIdx y ∈ S := by
    by_contra hnot
    have hne0 : maxVeblenIdx y ≠ 0 := fun h0 ↦ hnot (h0 ▸ ⟨bot_le, hy0⟩)
    have hcof : ∀ a < maxVeblenIdx y, ∃ η' ∈ S, a < η' ∧ η' < maxVeblenIdx y := by
      intro a ha
      obtain ⟨η', hη'S, haη'⟩ := (lt_csSup_iff hS_bdd hS_ne).1 ha
      have hη'_le : η' ≤ maxVeblenIdx y := le_csSup hS_bdd hη'S
      exact ⟨η', hη'S, haη', hη'_le.lt_of_ne fun heq ↦ hnot (heq ▸ hη'S)⟩
    rcases zero_or_succ_or_isSuccLimit (maxVeblenIdx y) with h0 | ⟨ν, hν⟩ | hlim
    · exact hne0 h0
    · obtain ⟨η', _, hlo, hhi⟩ := hcof ν (hν ▸ lt_succ ν)
      rw [← hν, lt_succ_iff] at hhi
      exact (hlo.trans_le hhi).false
    · rcases (veblenLen_le_omega1 hlim hη_le).lt_or_eq with hlen | hlen
      · have hy_inter : y ∈ segVal ω₁ (veblenPhi (maxVeblenIdx y)) := by
          rw [segVal_veblenPhi_secondKind hlim hη_le hlen, Set.mem_iInter]
          intro ⟨x, hx⟩
          obtain ⟨η', hη'S, hlo, hhi⟩ := hcof (veblenSeq (maxVeblenIdx y) x)
            (veblenSeq_lt hlim hη_le hx)
          have hsub := veblenPhi_arrow_above hlim hη_le hx hlo hhi hη'S.2
          rw [veblenPhi_add_one] at hsub
          exact segVal_segDeriv_subset_omega1
            (veblenPhi_normal ((veblenSeq_lt hlim hη_le hx).le.trans (hη_le.trans le_self_add)))
            hsub
        exact hnot ⟨hη_le, hy_inter⟩
      · have hyω : y < ω₁ := (veblenPhi_normal bot_le).segVal_subset_Ico hy0 |>.2
        have hy1_ω : y + 1 < ω₁ := isSuccLimit_omega1.add_one_lt hyω
        obtain ⟨η', hη'S, hlo, hhi⟩ := hcof (veblenSeq (maxVeblenIdx y) (y + 1))
          (veblenSeq_lt hlim hη_le (hlen ▸ hy1_ω))
        have hsub := veblenPhi_arrow_above hlim hη_le (hlen ▸ hy1_ω) hlo hhi hη'S.2
        rw [veblenPhi_add_one] at hsub
        have hs_le : veblenSeq (maxVeblenIdx y) (y + 1) ≤ ω₁ ^ ω₁ + 1 :=
          (veblenSeq_lt hlim hη_le (hlen ▸ hy1_ω)).le.trans (hη_le.trans le_self_add)
        have hnorm_s := veblenPhi_normal hs_le
        have hmem_d := (mem_segVal_segDeriv_omega1_iff hnorm_s).1 hsub
        have hs1_lim := veblenPhi_isSuccLimit hs_le ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩
        have hs1_lt : veblenPhi (veblenSeq (maxVeblenIdx y) (y + 1)) 1 < y :=
          hnorm_s.one_apply_lt_of_fp (one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hs1_lim))
            hmem_d.1 hmem_d.2.1 hmem_d.2.2
        have hthird := veblenPhi_thirdKind hlim hη_le hlen hy1_ω
        have hle_app := (veblenPhi_normal (hη_le.trans le_self_add)).le_apply
          (le_add_self : 1 ≤ y + 1) hy1_ω
        rw [hthird] at hle_app
        exact (lt_add_one y).not_ge (hs1_lt.le.trans' hle_app)
  refine ⟨hη_le, hmem.2, fun η' hgt hη'_le ↦ ?_⟩
  rcases lt_or_eq_of_le hη'_le with hlt | rfl
  · rw [lt_add_one_iff] at hlt
    exact fun hyη' ↦ hgt.not_ge (le_csSup hS_bdd ⟨hlt, hyη'⟩)
  · exact hy_top

/-- Existence of a unique maximal Veblen index `η ≤ ω₁ ^ ω₁` for `y ∈ segVal ω₁ (veblenPhi 0)`
below `E(1) = veblenPhi (ω₁ ^ ω₁ + 1) 1` (§3.3). -/
theorem exists_maxVeblenIdx {y : Ordinal.{0}} (hy0 : y ∈ segVal ω₁ (veblenPhi 0))
    (hyE : y < veblenPhi (ω₁ ^ ω₁ + 1) 1) :
    ∃ η ≤ ω₁ ^ ω₁, y ∈ segVal ω₁ (veblenPhi η) ∧
      ∀ η', η < η' → η' ≤ ω₁ ^ ω₁ + 1 → y ∉ segVal ω₁ (veblenPhi η') :=
  ⟨maxVeblenIdx y, maxVeblenIdx_spec hy0 hyE⟩

private noncomputable def veblenArg (y : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : ∃ x, 1 ≤ x ∧ x < ω₁ ∧ veblenPhi (maxVeblenIdx y) x = y then h.choose else 0

private lemma veblenArg_spec {y : Ordinal.{0}} (hy0 : y ∈ segVal ω₁ (veblenPhi 0))
    (hyE : y < veblenPhi (ω₁ ^ ω₁ + 1) 1) :
    1 ≤ veblenArg y ∧ veblenArg y < ω₁ ∧ veblenPhi (maxVeblenIdx y) (veblenArg y) = y ∧
      veblenArg y < y := by
  classical
  obtain ⟨hη_le, hmem, hmax⟩ := maxVeblenIdx_spec hy0 hyE
  have hex : ∃ x, 1 ≤ x ∧ x < ω₁ ∧ veblenPhi (maxVeblenIdx y) x = y :=
    mem_segVal_iff.1 hmem
  have hspec : 1 ≤ veblenArg y ∧ veblenArg y < ω₁ ∧
      veblenPhi (maxVeblenIdx y) (veblenArg y) = y := by
    simpa [veblenArg, dite_eq_left hex] using hex.choose_spec
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  have hle : veblenArg y ≤ y := by
    calc veblenArg y ≤ veblenPhi (maxVeblenIdx y) (veblenArg y) :=
          (veblenPhi_normal (hη_le.trans le_self_add)).le_apply hspec.1 hspec.2.1
      _ = y := hspec.2.2
  refine hle.lt_of_ne fun heq ↦ ?_
  have hfp : veblenPhi (maxVeblenIdx y) y = y :=
    (congrArg (veblenPhi (maxVeblenIdx y)) heq.symm).trans hspec.2.2
  have hmem_next : y ∈ segVal ω₁ (veblenPhi (maxVeblenIdx y + 1)) := by
    rw [veblenPhi_add_one]
    exact (mem_segVal_segDeriv_omega1_iff (veblenPhi_normal (hη_le.trans le_self_add))).2
      ⟨heq ▸ hspec.1, heq ▸ hspec.2.1, hfp⟩
  exact hmax (maxVeblenIdx y + 1) (lt_add_one (maxVeblenIdx y)) (add_le_add hη_le le_rfl)
    hmem_next

private lemma not_mem_segVal_between_arrow {y ζ a : Ordinal.{0}} (hζ_lim : IsSuccLimit ζ)
    (hζ_le : ζ ≤ ω₁ ^ ω₁) (ha : a < veblenLen ζ) (hveb : y = veblenPhi (veblenSeq ζ a) 1) :
    ∀ η', veblenSeq ζ a < η' → η' < ζ → y ∉ segVal ω₁ (veblenPhi η') := by
  intro η' hlo hhi hyη'
  have hsub := veblenPhi_arrow_above hζ_lim hζ_le ha hlo hhi hyη'
  rw [veblenPhi_add_one] at hsub
  have hs_le : veblenSeq ζ a ≤ ω₁ ^ ω₁ + 1 :=
    (veblenSeq_lt hζ_lim hζ_le ha).le.trans (hζ_le.trans le_self_add)
  have hnorm := veblenPhi_normal hs_le
  have hmem_d := (mem_segVal_segDeriv_omega1_iff hnorm).1 hsub
  have h1_lt : 1 < veblenPhi (veblenSeq ζ a) 1 := one_lt_omega0.trans_le
    (omega0_le_of_isSuccLimit (veblenPhi_isSuccLimit hs_le ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩))
  have hlt := hnorm.one_apply_lt_of_fp h1_lt hmem_d.1 hmem_d.2.1 hmem_d.2.2
  rw [← hveb] at hlt
  exact hlt.false

private noncomputable def thirdKindEnd : Ordinal.{0} → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun ζ rec ↦
    if h : IsSuccLimit ζ ∧ veblenLen ζ = ω₁ ∧ veblenSeq ζ 1 < ζ then
      rec (veblenSeq ζ 1) h.2.2
    else ζ

private lemma thirdKindEnd_spec {y : Ordinal.{0}} :
    ∀ ζ : Ordinal.{0}, 1 ≤ ζ → ζ ≤ ω₁ ^ ω₁ → y = veblenPhi ζ 1 →
      (∀ η', ζ < η' → η' ≤ ω₁ ^ ω₁ + 1 → ¬ IsSuccLimit η' → y ∉ segVal ω₁ (veblenPhi η')) →
      1 ≤ thirdKindEnd ζ ∧ thirdKindEnd ζ ≤ ω₁ ^ ω₁ ∧ y = veblenPhi (thirdKindEnd ζ) 1 ∧
        ¬ (IsSuccLimit (thirdKindEnd ζ) ∧ veblenLen (thirdKindEnd ζ) = ω₁) ∧
        ∀ η', thirdKindEnd ζ < η' → η' ≤ ω₁ ^ ω₁ + 1 → ¬ IsSuccLimit η' →
          y ∉ segVal ω₁ (veblenPhi η') := by
  classical
  intro ζ
  induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    intro hζ1 hζ_le hy hno
    by_cases h3 : IsSuccLimit ζ ∧ veblenLen ζ = ω₁
    · have h1len : (1 : Ordinal.{0}) < veblenLen ζ := h3.2 ▸ one_lt_omega1
      have hseq_lt : veblenSeq ζ 1 < ζ := veblenSeq_lt h3.1 hζ_le h1len
      have hcond : IsSuccLimit ζ ∧ veblenLen ζ = ω₁ ∧ veblenSeq ζ 1 < ζ :=
        ⟨h3.1, h3.2, hseq_lt⟩
      have heq : thirdKindEnd ζ = thirdKindEnd (veblenSeq ζ 1) := by
        rw [thirdKindEnd, WellFoundedLT.fix_eq, dite_eq_left hcond]
      rw [heq]
      have hy1 : y = veblenPhi (veblenSeq ζ 1) 1 := by
        rwa [veblenPhi_thirdKind h3.1 hζ_le h3.2 one_lt_omega1] at hy
      have hno1 : ∀ η', veblenSeq ζ 1 < η' → η' ≤ ω₁ ^ ω₁ + 1 → ¬ IsSuccLimit η' →
          y ∉ segVal ω₁ (veblenPhi η') := by
        intro η' hlo hhi hnlim
        rcases lt_trichotomy η' ζ with hηζ | rfl | hζη
        · exact not_mem_segVal_between_arrow h3.1 hζ_le h1len hy1 η' hlo hηζ
        · exact absurd h3.1 hnlim
        · exact hno η' hζη hhi hnlim
      exact ih (veblenSeq ζ 1) hseq_lt (one_le_veblenSeq h3.1 hζ_le h1len)
        (hseq_lt.le.trans hζ_le) hy1 hno1
    · have heq : thirdKindEnd ζ = ζ := by
        rw [thirdKindEnd, WellFoundedLT.fix_eq, dite_eq_right (fun h ↦ h3 ⟨h.1, h.2.1⟩)]
      rw [heq]
      exact ⟨hζ1, hζ_le, hy, h3, hno⟩

/-- Bachmann's §3.3 distinguished `ω`-sequence `veblenDistSeq y : ℕ → Ordinal.{0}` for every limit
ordinal `y < E(1) = veblenPhi (ω₁ ^ ω₁ + 1) 1`. -/
noncomputable def veblenDistSeq : Ordinal.{0} → ℕ → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun y rec ↦
    if y = ω then fun n ↦ 1 + (n : Ordinal.{0})
    else if ¬ (ω < y ∧ IsSuccLimit y ∧ y < veblenPhi (ω₁ ^ ω₁ + 1) 1) then fun _ ↦ 0
    else if y ∈ segVal ω₁ (veblenPhi 0) then
      let η := maxVeblenIdx y
      let x := veblenArg y
      if IsSuccLimit x then
        if hxy : x < y then fun n ↦ veblenPhi η (rec x hxy n) else fun _ ↦ 0
      else
        let x' := predOrd x
        if η = 0 then fun n ↦ veblenPhi 0 x' * (1 + (n : Ordinal.{0}))
        else if ¬ IsSuccLimit η then
          let η' := predOrd η
          if x' = 0 then fun n ↦ (veblenPhi η')^[n] 1
          else fun n ↦ (veblenPhi η')^[n] (veblenPhi η x' + 1)
        else if veblenLen η < ω₁ then
          if hlen : veblenLen η < y then
            if x' = 0 then fun n ↦ veblenPhi (veblenSeq η (rec (veblenLen η) hlen n)) 1
            else fun n ↦
              veblenPhi (veblenSeq η (rec (veblenLen η) hlen n)) (veblenPhi η x' + 1)
          else fun _ ↦ 0
        else
          let ζ := thirdKindEnd (veblenSeq η (x' + 1))
          if ¬ IsSuccLimit ζ then fun n ↦ (veblenPhi (predOrd ζ))^[n] 1
          else if hlen : veblenLen ζ < y then
            fun n ↦ veblenPhi (veblenSeq ζ (rec (veblenLen ζ) hlen n)) 1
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

/-- Evaluation of `veblenDistSeq` at `ω` (`main.tex:614`). -/
@[simp]
lemma veblenDistSeq_omega0 (n : ℕ) : veblenDistSeq ω n = 1 + (n : Ordinal.{0}) := by
  classical
  rw [veblenDistSeq, WellFoundedLT.fix_eq, ite_eq_left rfl]

/-- Main theorem of §3.3 (`main.tex:607–704`): for every limit ordinal
`y < veblenPhi (ω₁ ^ ω₁ + 1) 1`, `veblenDistSeq y` starts above `0` and is a strictly ascending
`ω`-sequence converging to `y`. -/
theorem sec3_distSeq_valid :
    ∀ y : Ordinal.{0}, IsSuccLimit y → y < veblenPhi (ω₁ ^ ω₁ + 1) 1 →
      0 < veblenDistSeq y 0 ∧ IsAscendingSeq y (veblenDistSeq y) := by
  classical
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro hy_lim hyE
    rcases eq_or_ne y ω with rfl | hneω
    · rw [isAscendingSeq_def]
      refine ⟨?_, ?_, ?_⟩
      · simp only [veblenDistSeq_omega0]; simp
      · intro m n hmn
        simp only [veblenDistSeq_omega0]
        exact (add_lt_add_iff_left (1 : Ordinal.{0})).2 (Nat.cast_lt.2 hmn)
      · simp_rw [veblenDistSeq_omega0]
        exact iSup_one_add_nat
    · have hωy : ω < y := (omega0_le_of_isSuccLimit hy_lim).lt_of_ne (Ne.symm hneω)
      have hcond : ω < y ∧ IsSuccLimit y ∧ y < veblenPhi (ω₁ ^ ω₁ + 1) 1 :=
        ⟨hωy, hy_lim, hyE⟩
      have hfix : veblenDistSeq y =
          if y ∈ segVal ω₁ (veblenPhi 0) then
            let η := maxVeblenIdx y; let x := veblenArg y
            if IsSuccLimit x then
              if hxy : x < y then fun n ↦ veblenPhi η (veblenDistSeq x n) else fun _ ↦ 0
            else
              let x' := predOrd x
              if η = 0 then fun n ↦ veblenPhi 0 x' * (1 + (n : Ordinal.{0}))
              else if ¬ IsSuccLimit η then
                let η' := predOrd η
                if x' = 0 then fun n ↦ (veblenPhi η')^[n] 1
                else fun n ↦ (veblenPhi η')^[n] (veblenPhi η x' + 1)
              else if veblenLen η < ω₁ then
                if hlen : veblenLen η < y then
                  if x' = 0 then fun n ↦
                    veblenPhi (veblenSeq η (veblenDistSeq (veblenLen η) n)) 1
                  else fun n ↦
                    veblenPhi (veblenSeq η (veblenDistSeq (veblenLen η) n)) (veblenPhi η x' + 1)
                else fun _ ↦ 0
              else
                let ζ := thirdKindEnd (veblenSeq η (x' + 1))
                if ¬ IsSuccLimit ζ then fun n ↦ (veblenPhi (predOrd ζ))^[n] 1
                else if hlen : veblenLen ζ < y then
                  fun n ↦ veblenPhi (veblenSeq ζ (veblenDistSeq (veblenLen ζ) n)) 1
                else fun _ ↦ 0
          else
            let e := log ω y; let q := y / ω ^ e; let r := y % ω ^ e
            if r ≠ 0 then
              if hry : r < y then fun n ↦ ω ^ e * q + veblenDistSeq r n else fun _ ↦ 0
            else
              let q' := predOrd q
              if hωe : ω ^ e < y then fun n ↦ ω ^ e * q' + veblenDistSeq (ω ^ e) n
              else fun _ ↦ 0 := by
        rw [veblenDistSeq, WellFoundedLT.fix_eq, ite_eq_right hneω,
          ite_eq_right (not_not.2 hcond)]
      rw [hfix]
      by_cases hy0 : y ∈ segVal ω₁ (veblenPhi 0)
      · rw [ite_eq_left hy0]; dsimp only
        set η := maxVeblenIdx y; set x := veblenArg y
        obtain ⟨hη_le, _, hmax⟩ := maxVeblenIdx_spec hy0 hyE
        change η ≤ ω₁ ^ ω₁ at hη_le
        change ∀ η', η < η' → η' ≤ ω₁ ^ ω₁ + 1 → y ∉ segVal ω₁ (veblenPhi η') at hmax
        have hη_le1 : η ≤ ω₁ ^ ω₁ + 1 := hη_le.trans le_self_add
        obtain ⟨hx1, hxω, hphi_eq, hxy⟩ := veblenArg_spec hy0 hyE
        change 1 ≤ x at hx1; change x < ω₁ at hxω
        change veblenPhi η x = y at hphi_eq; change x < y at hxy
        by_cases hxlim : IsSuccLimit x
        · rw [ite_eq_left hxlim, dite_eq_left hxy]
          obtain ⟨ih0, ih_asc⟩ := ih x hxy hxlim (hxy.trans hyE)
          have hg1 : ∀ n : ℕ, 1 ≤ veblenDistSeq x n := fun n ↦
            one_le_iff_pos.2 (ih0.trans_le (ih_asc.1.monotone (Nat.zero_le n)))
          have hnorm := veblenPhi_normal hη_le1
          obtain ⟨hsup, hsm⟩ := hnorm.apply_iSup_of_isSuccLimit ih_asc.1 hg1 (ih_asc.2.symm ▸ hxω)
          refine ⟨zero_lt_one.trans_le (hnorm.one_le (hg1 0) ((ih_asc.lt 0).trans hxω)), ?_⟩
          rw [isAscendingSeq_def]
          exact ⟨hsm, hsup.symm.trans (by rw [ih_asc.2, hphi_eq])⟩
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
              rw [hη0, ← hx'_eq, h0, zero_add, veblenPhi_zero, opow_one] at hphi_eq
              exact hωy.ne hphi_eq
            have h0_pos : 0 < veblenPhi 0 x' := by
              rw [veblenPhi_zero]; exact opow_pos x' omega0_pos
            refine ⟨by rw [Nat.cast_zero, add_zero, mul_one]; exact h0_pos, ?_⟩
            rw [isAscendingSeq_def]
            refine ⟨fun m n hmn ↦ (isNormal_mul_right h0_pos).strictMono
              ((add_lt_add_iff_left (1 : Ordinal.{0})).2 (Nat.cast_lt.2 hmn)), ?_⟩
            rw [← mul_iSup, iSup_one_add_nat, veblenPhi_zero, ← opow_add_one, hx'_eq]
            rw [hη0, veblenPhi_zero] at hphi_eq
            exact hphi_eq
          · rw [ite_eq_right hη0]
            have hη1 : 1 ≤ η := one_le_iff_ne_zero.2 hη0
            by_cases hηlim : IsSuccLimit η
            · rw [ite_eq_right (not_not.2 hηlim)]
              have hlen_le := veblenLen_le_omega1 hηlim hη_le
              have hlen_lim := isSuccLimit_veblenLen hηlim hη_le
              by_cases hlen : veblenLen η < ω₁
              · rw [ite_eq_left hlen]
                have hlen_lt_y : veblenLen η < y := by
                  have hle_phi : veblenLen η ≤ veblenPhi η 1 :=
                    veblen_tau_le_phi_one hηlim hη_le hlen
                  rcases eq_or_ne x' 0 with hx'0 | hx'0
                  · have hphi1_eq : veblenPhi η 1 = y := by
                      rwa [← hx'_eq, hx'0, zero_add] at hphi_eq
                    refine (hle_phi.trans_eq hphi1_eq).lt_of_ne fun heq ↦ ?_
                    have hη_lt_pow : η < ω₁ ^ ω₁ := hη_le.lt_of_ne fun hpow ↦ by
                      have hpow' : η = ω₁ ^ ω₁ := hpow
                      rw [hpow'] at hlen
                      exact hlen.ne veblen_of_opow_gamma_len
                    obtain ⟨ηt, _, _, hgt, hηt_le, _, _, hmem_t⟩ := veblen_prop_tilde hη_lt_pow
                      hηlim hlen (hphi1_eq.trans heq.symm)
                    exact hmax (ηt + 1) (hgt.trans (lt_add_one ηt)) (add_le_add hηt_le le_rfl)
                      (heq ▸ hmem_t)
                  · have hx'1 : 1 ≤ x' := one_le_iff_ne_zero.2 hx'0
                    have h1_lt_x : 1 < x := by
                      rw [← hx'_eq]; exact hx'1.trans_lt (lt_add_one x')
                    exact hle_phi.trans_lt ((veblenPhi_normal hη_le1).strictMonoOn le_rfl h1_lt_x
                      hxω |>.trans_eq hphi_eq)
                rw [dite_eq_left hlen_lt_y]
                obtain ⟨_, ih_asc⟩ := ih (veblenLen η) hlen_lt_y hlen_lim (hlen_lt_y.trans hyE)
                obtain ⟨hsup1, hsm1, hsup_succ⟩ := veblenPhi_secondKind_eq_iSup hηlim hη_le hlen
                by_cases hx'0 : x' = 0
                · rw [ite_eq_left hx'0]
                  have hphi1_eq : veblenPhi η 1 = y := by
                    rwa [← hx'_eq, hx'0, zero_add] at hphi_eq
                  have hf1 : StrictMono (fun μ : Set.Iio (veblenLen η) ↦
                      veblenPhi (veblenSeq η μ.1) 1) := hsm1
                  obtain ⟨hsm_out, hsup_out⟩ := iSup_comp_of_iSup_eq
                    (f := fun μ ↦ veblenPhi (veblenSeq η μ) 1) hf1 hsup1 ih_asc
                  have hs0_le : veblenSeq η (veblenDistSeq (veblenLen η) 0) ≤ ω₁ ^ ω₁ + 1 :=
                    (veblenSeq_lt hηlim hη_le (ih_asc.lt 0)).le.trans hη_le1
                  refine ⟨zero_lt_one.trans_le ((veblenPhi_normal hs0_le).one_le le_rfl
                    one_lt_omega1), ?_⟩
                  rw [isAscendingSeq_def]
                  exact ⟨hsm_out, hsup_out.trans hphi1_eq⟩
                · rw [ite_eq_right hx'0]
                  have hx'1 : 1 ≤ x' := one_le_iff_ne_zero.2 hx'0
                  obtain ⟨hsup_x', hsm_x'⟩ := hsup_succ x' hx'1 (hx'_eq ▸ hxω)
                  have hcomp := iSup_comp_of_iSup_eq
                    (f := fun μ ↦ veblenPhi (veblenSeq η μ) (veblenPhi η x' + 1))
                    hsm_x' hsup_x' ih_asc
                  have ha_ico : 1 ≤ veblenPhi η x' + 1 ∧ veblenPhi η x' + 1 < ω₁ :=
                    ⟨le_add_self, isSuccLimit_omega1.add_one_lt
                      ((veblenPhi_normal hη_le1).lt hx'1 hx'_ω)⟩
                  have hs0_le : veblenSeq η (veblenDistSeq (veblenLen η) 0) ≤ ω₁ ^ ω₁ + 1 :=
                    (veblenSeq_lt hηlim hη_le (ih_asc.lt 0)).le.trans hη_le1
                  refine ⟨zero_lt_one.trans_le ((veblenPhi_normal hs0_le).one_le ha_ico.1
                    ha_ico.2), ?_⟩
                  rw [isAscendingSeq_def]
                  exact ⟨hcomp.1, hcomp.2.trans (hx'_eq ▸ hphi_eq)⟩
              · rw [ite_eq_right hlen]
                have hlen_eq : veblenLen η = ω₁ := le_antisymm hlen_le (not_lt.1 hlen)
                set ζ₁ := veblenSeq η (x' + 1)
                have hζ₁_1 : 1 ≤ ζ₁ :=
                  one_le_veblenSeq hηlim hη_le (hlen_eq ▸ (hx'_eq ▸ hxω))
                have hζ₁_lt : ζ₁ < η := veblenSeq_lt hηlim hη_le (hlen_eq ▸ (hx'_eq ▸ hxω))
                have hy_ζ₁ : y = veblenPhi ζ₁ 1 := by
                  rw [← hphi_eq, ← hx'_eq]
                  exact veblenPhi_thirdKind hηlim hη_le hlen_eq (hx'_eq ▸ hxω)
                have hno_ζ₁ : ∀ η', ζ₁ < η' → η' ≤ ω₁ ^ ω₁ + 1 → ¬ IsSuccLimit η' →
                    y ∉ segVal ω₁ (veblenPhi η') := by
                  intro η' hlo hhi hnlim
                  rcases lt_trichotomy η' η with hlt | rfl | hgt
                  · exact not_mem_segVal_between_arrow hηlim hη_le
                      (hlen_eq ▸ (hx'_eq ▸ hxω)) hy_ζ₁ η' hlo hlt
                  · exact absurd hηlim hnlim
                  · exact hmax η' hgt hhi
                obtain ⟨hζ1, hζ_le, hy_ζ, hζ_not3, hno_ζ⟩ := thirdKindEnd_spec ζ₁ hζ₁_1
                  (hζ₁_lt.le.trans hη_le) hy_ζ₁ hno_ζ₁
                set ζ := thirdKindEnd ζ₁
                by_cases hζlim : IsSuccLimit ζ
                · rw [ite_eq_right (not_not.2 hζlim)]
                  have hζ_len : veblenLen ζ < ω₁ :=
                    (veblenLen_le_omega1 hζlim hζ_le).lt_of_ne fun h ↦ hζ_not3 ⟨hζlim, h⟩
                  have hlen_lt_y : veblenLen ζ < y := by
                    have hle := veblen_tau_le_phi_one hζlim hζ_le hζ_len
                    refine (hle.trans hy_ζ.symm.le).lt_of_ne fun heq ↦ ?_
                    have hζ_lt_pow : ζ < ω₁ ^ ω₁ := hζ_le.lt_of_ne fun hpow ↦ by
                      have hpow' : ζ = ω₁ ^ ω₁ := hpow
                      rw [hpow'] at hζ_len
                      exact hζ_len.ne veblen_of_opow_gamma_len
                    obtain ⟨μ, _, _, hgt, hμ_le, _, _, hmem_μ⟩ := veblen_prop_tilde hζ_lt_pow
                      hζlim hζ_len (hy_ζ.symm.trans heq.symm)
                    exact hno_ζ (μ + 1) (hgt.trans (lt_add_one μ)) (add_le_add hμ_le le_rfl)
                      (not_isSuccLimit_of_add_one rfl) (heq ▸ hmem_μ)
                  rw [dite_eq_left hlen_lt_y]
                  obtain ⟨_, ih_asc⟩ := ih (veblenLen ζ) hlen_lt_y
                    (isSuccLimit_veblenLen hζlim hζ_le) (hlen_lt_y.trans hyE)
                  obtain ⟨hsup1, hsm1⟩ := veblenPhi_secondKind_one_eq_iSup hζlim hζ_le hζ_len
                  obtain ⟨hsm_out, hsup_out⟩ := iSup_comp_of_iSup_eq
                    (f := fun μ ↦ veblenPhi (veblenSeq ζ μ) 1) hsm1 hsup1 ih_asc
                  have hs0_le : veblenSeq ζ (veblenDistSeq (veblenLen ζ) 0) ≤ ω₁ ^ ω₁ + 1 :=
                    (veblenSeq_lt hζlim hζ_le (ih_asc.lt 0)).le.trans (hζ_le.trans le_self_add)
                  refine ⟨zero_lt_one.trans_le ((veblenPhi_normal hs0_le).one_le le_rfl
                    one_lt_omega1), ?_⟩
                  rw [isAscendingSeq_def]
                  exact ⟨hsm_out, hsup_out.trans hy_ζ.symm⟩
                · rw [ite_eq_left hζlim]
                  set ζ' := predOrd ζ
                  have hζ'_eq : ζ' + 1 = ζ := predOrd_add_one hζ1 hζlim
                  have hζ'_le : ζ' ≤ ω₁ ^ ω₁ + 1 := (predOrd_lt hζ1 hζlim).le.trans
                    (hζ_le.trans le_self_add)
                  obtain ⟨hsup, hsm, _⟩ := sec2_theorem2 zero_lt_one isRegular_aleph1
                    (veblenPhi_normal hζ'_le) (fun z hz ↦ veblenPhi_isSuccLimit hζ'_le hz)
                  have hderiv_eq : segDeriv ω₁ (veblenPhi ζ') 1 = y := by
                    rw [← veblenPhi_add_one, hζ'_eq, ← hy_ζ]
                  refine ⟨by simp, ?_⟩
                  rw [isAscendingSeq_def]
                  exact ⟨hsm, hsup.symm.trans hderiv_eq⟩
            · rw [ite_eq_left hηlim]
              set η' := predOrd η
              have hη'_eq : η' + 1 = η := predOrd_add_one hη1 hηlim
              have hη'_le : η' ≤ ω₁ ^ ω₁ + 1 := (predOrd_lt hη1 hηlim).le.trans hη_le1
              obtain ⟨hsup1, hsm1, hsup_succ⟩ := sec2_theorem2 zero_lt_one isRegular_aleph1
                (veblenPhi_normal hη'_le) (fun z hz ↦ veblenPhi_isSuccLimit hη'_le hz)
              by_cases hx'0 : x' = 0
              · rw [ite_eq_left hx'0]
                have hderiv_eq : segDeriv ω₁ (veblenPhi η') 1 = y := by
                  rw [← veblenPhi_add_one, hη'_eq]; rwa [← hx'_eq, hx'0, zero_add] at hphi_eq
                refine ⟨by simp, ?_⟩
                rw [isAscendingSeq_def]
                exact ⟨hsm1, hsup1.symm.trans hderiv_eq⟩
              · rw [ite_eq_right hx'0]
                have hx'1 : 1 ≤ x' := one_le_iff_ne_zero.2 hx'0
                obtain ⟨hsup_s, hsm_s⟩ := hsup_succ x' hx'1 (hx'_eq ▸ hxω)
                have hderiv_eq : segDeriv ω₁ (veblenPhi η') (x' + 1) = y := by
                  rw [← veblenPhi_add_one, hη'_eq, hx'_eq, hphi_eq]
                have hseq_eq : (fun n : ℕ ↦ (veblenPhi η')^[n] (veblenPhi η x' + 1)) =
                    fun n : ℕ ↦ (veblenPhi η')^[n]
                      (segDeriv ω₁ (veblenPhi η') x' + 1) := by
                  rw [← veblenPhi_add_one, hη'_eq]
                refine ⟨by simp, ?_⟩
                rw [isAscendingSeq_def, hseq_eq]
                exact ⟨hsm_s, hsup_s.symm.trans hderiv_eq⟩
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
          obtain ⟨ih0, ih_asc⟩ := ih r hry hr_lim (hry.trans hyE)
          refine ⟨ih0.trans_le le_add_self, ?_⟩
          rw [isAscendingSeq_def]
          exact ⟨fun _ _ hmn ↦ (isNormal_add_right _).strictMono (ih_asc.1 hmn),
            by rw [← add_iSup, ih_asc.2, hsum]⟩
        · have hr_zero : r = 0 := not_not.1 hr0
          have hy_eq : y = ω ^ e * q := by simpa [hr_zero] using hsum.symm
          have hq_gt : 1 < q := by
            refine hq1.lt_of_ne fun hq_eq ↦ hy0 ?_
            have hy_pow : y = ω ^ e := by rw [hy_eq, ← hq_eq, mul_one]
            have hyω1 : y < ω₁ := hyE.trans ((veblenPhi_normal le_rfl).lt le_rfl one_lt_omega1)
            have heω1 : e < ω₁ := (log_le_self ω y).trans_lt hyω1
            exact ⟨e, ⟨he1, heω1⟩, by rw [veblenPhi_zero, hy_pow]⟩
          have hq_nlim : ¬ IsSuccLimit q := fun hlim ↦ (omega0_le_of_isSuccLimit hlim).not_gt hqω
          have hωe_lt : ω ^ e < y := by
            rw [hy_eq]
            simpa using (isNormal_mul_right (opow_pos e omega0_pos)).strictMono hq_gt
          rw [ite_eq_right hr0, dite_eq_left hωe_lt]
          have hωe_lim : IsSuccLimit (ω ^ e) :=
            isSuccLimit_opow_left isSuccLimit_omega0 (one_le_iff_pos.1 he1).ne'
          obtain ⟨ih0, ih_asc⟩ := ih (ω ^ e) hωe_lt hωe_lim (hωe_lt.trans hyE)
          refine ⟨ih0.trans_le le_add_self, ?_⟩
          rw [isAscendingSeq_def]
          refine ⟨fun _ _ hmn ↦ (isNormal_add_right _).strictMono (ih_asc.1 hmn), ?_⟩
          rw [← add_iSup, ih_asc.2, ← mul_add_one, predOrd_add_one hq1 hq_nlim, ← hy_eq]
where
  veblen_of_opow_gamma_len : veblenLen ((ω₁ : Ordinal.{0}) ^ ω₁) = ω₁ := by
    have hlt := left_lt_opow one_lt_omega1 one_lt_omega1
    have hr : ((ω₁ : Ordinal.{0}) ^ ω₁) % ω₁ ^ log ω₁ ((ω₁ : Ordinal.{0}) ^ ω₁) = 0 := by
      simp [log_opow one_lt_omega1]
    have hq : ((ω₁ : Ordinal.{0}) ^ ω₁) / ω₁ ^ log ω₁ ((ω₁ : Ordinal.{0}) ^ ω₁) = 0 + 1 := by
      simp [log_opow one_lt_omega1]
    have he : IsSuccLimit (log ω₁ ((ω₁ : Ordinal.{0}) ^ ω₁)) := by
      rw [log_opow one_lt_omega1]; exact isSuccLimit_omega1
    simpa [log_opow one_lt_omega1] using veblenLen_gamma hlt hr hq he

/-! ### §3.4 Comparison with Cantor's `ε`-numbers -/

private lemma isNormalClass_epsilon_sub :
    IsNormalClass 1 (fun x : Ordinal.{0} ↦ Ordinal.epsilon (x - 1)) where
  mapsTo x _ hxω := by
    refine ⟨(one_lt_omega0.trans (omega0_lt_epsilon (x - 1))).le, ?_⟩
    exact epsilon_lt_omega_of_lt_omega one_ne_zero ((sub_le_self x 1).trans_lt hxω)
  strictMonoOn x y hx1 hxy hyω := by
    have hlt : x - 1 < y - 1 := by
      rw [← add_lt_add_iff_left (1 : Ordinal.{0}), Ordinal.add_sub_cancel_of_le hx1,
        Ordinal.add_sub_cancel_of_le (hx1.trans hxy.le)]
      exact hxy
    exact (isNormal_veblen 1).strictMono hlt
  limit_eq x _ hxω hxlim := by
    rw [sub_one_of_isSuccLimit hxlim]
    dsimp only [epsilon]
    rw [(isNormal_veblen 1).apply_of_isSuccLimit hxlim]
    refine le_antisymm (Ordinal.iSup_le fun z ↦ ?_) (Ordinal.iSup_le fun y ↦ ?_)
    · have hz1 : 1 ≤ 1 + z.1 := le_self_add
      have hz_lt : 1 + z.1 < x := one_add_lt_of_isSuccLimit hxlim z.2
      have heq : veblen 1 z.1 = veblen 1 ((1 + z.1) - 1) := by rw [one_add_sub_one]
      rw [heq]
      exact Ordinal.le_iSup (fun y : Set.Ico 1 x ↦ veblen 1 (y.1 - 1)) ⟨1 + z.1, hz1, hz_lt⟩
    · exact Ordinal.le_iSup (fun z : Set.Iio x ↦ veblen 1 z.1)
        ⟨y.1 - 1, (sub_le_self y.1 1).trans_lt y.2.2⟩

private lemma veblenPhi_one : veblenPhi 1 = segDeriv ω₁ (veblenPhi 0) := by
  have h := veblenPhi_add_one (0 : Ordinal.{0})
  rwa [zero_add] at h

/-- On `[1, ω₁)`, `veblenPhi 1 x = Ordinal.epsilon (x - 1)` (§3.4). -/
theorem veblenPhi_one_eq_epsilon_sub {x : Ordinal.{0}} (hx1 : 1 ≤ x) (hxω : x < ω₁) :
    veblenPhi 1 x = Ordinal.epsilon (x - 1) := by
  have hnorm1 : IsNormalClass 1 (veblenPhi 1) :=
    veblenPhi_normal (one_lt_omega1.le.trans (left_lt_opow one_lt_omega1 one_lt_omega1).le |>.trans
      le_self_add)
  have heq_val : segVal ω₁ (veblenPhi 1) = segVal ω₁ (fun x ↦ Ordinal.epsilon (x - 1)) := by
    ext y; constructor
    · intro hy
      have hy' := hy
      rw [veblenPhi_one] at hy'
      obtain ⟨hy1, hyω, hfp⟩ := (mem_segVal_segDeriv_omega1_iff (veblenPhi_normal zero_le)).1 hy'
      simp only [veblenPhi_zero] at hfp
      obtain ⟨ν, hν⟩ := mem_range_epsilon.2 hfp
      have hν' : veblen 1 ν = y := hν
      have hνω : ν < ω₁ := (right_le_veblen 1 ν).trans_lt (hν' ▸ hyω)
      refine ⟨1 + ν, ⟨le_self_add, isPrincipal_add_omega1 one_lt_omega1 hνω⟩, ?_⟩
      dsimp only; rwa [one_add_sub_one]
    · rintro ⟨z, ⟨_, hzω⟩, rfl⟩
      rw [veblenPhi_one]
      refine (mem_segVal_segDeriv_omega1_iff (veblenPhi_normal zero_le)).2 ⟨?_, ?_, ?_⟩
      · exact (one_lt_omega0.trans (omega0_lt_epsilon (z - 1))).le
      · exact epsilon_lt_omega_of_lt_omega one_ne_zero ((sub_le_self z 1).trans_lt hzω)
      · rw [veblenPhi_zero, omega0_opow_epsilon]
  exact hnorm1.ext_of_segVal_eq isNormalClass_epsilon_sub heq_val hx1 hxω

/-- For every `ν < ω₁`, `veblenPhi 1 (1 + ν) = Ordinal.epsilon ν` (§3.4). -/
theorem veblenPhi_one_eq_epsilon {ν : Ordinal.{0}} (hν : ν < ω₁) :
    veblenPhi 1 (1 + ν) = Ordinal.epsilon ν := by
  rw [veblenPhi_one_eq_epsilon_sub le_self_add (isPrincipal_add_omega1 one_lt_omega1 hν),
    one_add_sub_one]

/-- §3.4 (`main.tex:774`): for `ω ≤ α < ω₁`, if `1 ≤ β < ω₁` is minimal with `α < veblenPhi 1 β`,
then the derivative of `α ^ ·` on `[1, ω₁)` is `veblenPhi 1 (β + (x - 1))`. -/
theorem sec3_opow_deriv_eq {α β x : Ordinal.{0}} (hωα : ω ≤ α) (hαω : α < ω₁)
    (hβ1 : 1 ≤ β) (hβω : β < ω₁) (hαβ : α < veblenPhi 1 β)
    (hβ_min : ∀ γ, 1 ≤ γ → γ < β → veblenPhi 1 γ ≤ α) (hx1 : 1 ≤ x) (hxω : x < ω₁) :
    segDeriv ω₁ (α ^ ·) x = veblenPhi 1 (β + (x - 1)) := by
  have h1_le : (1 : Ordinal.{0}) ≤ ω₁ ^ ω₁ + 1 :=
    (one_lt_omega1.le.trans (left_lt_opow one_lt_omega1 one_lt_omega1).le).trans le_self_add
  have hnorm1 : IsNormalClass 1 (veblenPhi 1) := veblenPhi_normal h1_le
  have hnorm_α : IsNormalClass 1 (α ^ ·) := by
    have hop := isNormalOn_opow_of_ord (aleph0_le_aleph 1) (one_lt_omega0.trans_le hωα)
      (by rwa [ord_aleph])
    rwa [ord_aleph] at hop
  have hnorm_d := sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hnorm_α
  let shift : Ordinal.{0} → Ordinal.{0} := fun z ↦ β + (z - 1)
  have hshift : IsNormalClass 1 shift := by
    refine ⟨fun z _ hzω ↦ ⟨hβ1.trans le_self_add,
      isPrincipal_add_omega1 hβω ((sub_le_self z 1).trans_lt hzω)⟩, ?_, ?_⟩
    · intro a b ha1 hab hbω
      have hlt : a - 1 < b - 1 := by
        rw [← add_lt_add_iff_left (1 : Ordinal.{0}), Ordinal.add_sub_cancel_of_le ha1,
          Ordinal.add_sub_cancel_of_le (ha1.trans hab.le)]
        exact hab
      exact (add_lt_add_iff_left β).2 hlt
    · intro z _ _ hzlim
      dsimp only [shift]
      rw [sub_one_of_isSuccLimit hzlim, (isNormal_add_right β).apply_of_isSuccLimit hzlim]
      refine le_antisymm (Ordinal.iSup_le fun w ↦ ?_) (Ordinal.iSup_le fun y ↦ ?_)
      · have hw1 : 1 ≤ 1 + w.1 := le_self_add
        have hw_lt : 1 + w.1 < z := one_add_lt_of_isSuccLimit hzlim w.2
        have heq : β + w.1 = β + ((1 + w.1) - 1) := by rw [one_add_sub_one]
        rw [heq]
        exact Ordinal.le_iSup (fun y : Set.Ico 1 z ↦ β + (y.1 - 1)) ⟨1 + w.1, hw1, hw_lt⟩
      · exact Ordinal.le_iSup (fun w : Set.Iio z ↦ β + w.1)
          ⟨y.1 - 1, (sub_le_self y.1 1).trans_lt y.2.2⟩
  have hnorm_rhs : IsNormalClass 1 (fun z ↦ veblenPhi 1 (β + (z - 1))) := hnorm1.comp hshift
  have heq_val : segVal ω₁ (segDeriv ω₁ (α ^ ·)) =
      segVal ω₁ (fun z ↦ veblenPhi 1 (β + (z - 1))) := by
    ext y; constructor
    · intro hy
      obtain ⟨hy1, hyω, hfp⟩ := (mem_segVal_segDeriv_omega1_iff hnorm_α).1 hy
      have h1α : 1 < α := one_lt_omega0.trans_le hωα
      have hy_gt1 : 1 < y := hy1.lt_of_ne fun heq ↦ by
        rw [← heq, opow_one] at hfp; exact h1α.ne' hfp
      have hα_lt_y : α < y := by
        rw [← hfp]; conv_lhs => rw [← opow_one α]
        exact (opow_lt_opow_iff_right h1α).2 hy_gt1
      have hω_pow_y : ω ^ y = y := by
        refine le_antisymm ?_ (right_le_opow y one_lt_omega0)
        calc ω ^ y ≤ α ^ y := opow_le_opow_left y hωα
          _ = y := hfp
      have hy_phi1 : y ∈ segVal ω₁ (veblenPhi 1) := by
        rw [veblenPhi_one]
        exact (mem_segVal_segDeriv_omega1_iff (veblenPhi_normal zero_le)).2
          ⟨hy1, hyω, by simpa only [veblenPhi_zero] using hω_pow_y⟩
      obtain ⟨γ, hγ1, hγω, hγ_eq⟩ := mem_segVal_iff.1 hy_phi1
      have hβγ : β ≤ γ := by
        by_contra! hlt
        exact (hβ_min γ hγ1 hlt).not_gt (hγ_eq ▸ hα_lt_y)
      set δ := γ - β
      have hδω : δ < ω₁ := (sub_le_self γ β).trans_lt hγω
      refine ⟨1 + δ, ⟨le_self_add, isPrincipal_add_omega1 one_lt_omega1 hδω⟩, ?_⟩
      dsimp only
      rw [one_add_sub_one, Ordinal.add_sub_cancel_of_le hβγ, hγ_eq]
    · rintro ⟨z, ⟨hz1, hzω⟩, rfl⟩
      have h1_arg : 1 ≤ β + (z - 1) := hβ1.trans le_self_add
      have hω_arg : β + (z - 1) < ω₁ := isPrincipal_add_omega1 hβω ((sub_le_self z 1).trans_lt hzω)
      have hy_ico := hnorm1.mapsTo h1_arg hω_arg
      have hα_lt_y : α < veblenPhi 1 (β + (z - 1)) :=
        hαβ.trans_le (hnorm1.monotoneOn hβ1 le_self_add hω_arg)
      have heps : veblenPhi 1 (β + (z - 1)) = ε_ ((β + (z - 1)) - 1) :=
        veblenPhi_one_eq_epsilon_sub h1_arg hω_arg
      have hprin : IsPrincipal (· ^ ·) (veblenPhi 1 (β + (z - 1))) := by
        rw [heps]; exact isPrincipal_opow_epsilon _
      have hlim_y : IsSuccLimit (veblenPhi 1 (β + (z - 1))) :=
        veblenPhi_isSuccLimit h1_le ⟨β + (z - 1), ⟨h1_arg, hω_arg⟩, rfl⟩
      refine (mem_segVal_segDeriv_omega1_iff hnorm_α).2 ⟨hy_ico.1, hy_ico.2, le_antisymm ?_ ?_⟩
      · rw [(isNormal_opow (one_lt_omega0.trans_le hωα)).apply_of_isSuccLimit hlim_y]
        exact Ordinal.iSup_le fun b ↦ (hprin hα_lt_y b.2).le
      · exact right_le_opow _ (one_lt_omega0.trans_le hωα)
  exact hnorm_d.ext_of_segVal_eq hnorm_rhs heq_val hx1 hxω

/-- Transfinite sequence of `ε`-type ordinals generated from `a₀` by iterating critical points of
`a ^ ·` at successors and taking `⨆ ν' < ν, f (1 + ν')` at limits (§3.4). -/
noncomputable def cantorSeqFrom (a₀ : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} := by
  classical
  exact WellFoundedLT.fix fun ν rec ↦
    if ν = 0 then a₀
    else if hsucc : ∃ ν', ν = ν' + 1 then
      segDeriv ω₁
        ((rec hsucc.choose ((lt_add_one hsucc.choose).trans_eq hsucc.choose_spec.symm)) ^ ·) 1
    else if hlim : IsSuccLimit ν then
      ⨆ ν' : Set.Iio ν, rec (1 + ν'.1) (one_add_lt_of_isSuccLimit hlim ν'.2)
    else 0

/-- Evaluation of `cantorSeqFrom` at `0`. -/
@[simp]
lemma cantorSeqFrom_zero (a₀ : Ordinal.{0}) : cantorSeqFrom a₀ 0 = a₀ := by
  classical
  rw [cantorSeqFrom, WellFoundedLT.fix_eq, ite_eq_left rfl]

/-- Evaluation of `cantorSeqFrom` at successor ordinals. -/
lemma cantorSeqFrom_add_one (a₀ ν : Ordinal.{0}) :
    cantorSeqFrom a₀ (ν + 1) = segDeriv ω₁ ((cantorSeqFrom a₀ ν) ^ ·) 1 := by
  classical
  have hne : ν + 1 ≠ 0 := (zero_lt_one.trans_le le_add_self).ne'
  have hex : ∃ ν', ν + 1 = ν' + 1 := ⟨ν, rfl⟩
  have hch : hex.choose = ν := add_one_inj.1 hex.choose_spec.symm
  rw [cantorSeqFrom, WellFoundedLT.fix_eq, ite_eq_right hne, dite_eq_left hex]
  dsimp only; rw [hch]

/-- Evaluation of `cantorSeqFrom` at limit ordinals. -/
lemma cantorSeqFrom_limit (a₀ : Ordinal.{0}) {ν : Ordinal.{0}} (hν : IsSuccLimit ν) :
    cantorSeqFrom a₀ ν = ⨆ ν' : Set.Iio ν, cantorSeqFrom a₀ (1 + ν'.1) := by
  classical
  have hnot : ¬ ∃ ν', ν = ν' + 1 := fun ⟨_, hw⟩ ↦ not_isSuccLimit_of_add_one hw hν
  rw [cantorSeqFrom, WellFoundedLT.fix_eq, ite_eq_right hν.ne_zero, dite_eq_right hnot,
    dite_eq_left hν]

private lemma cantorSeqFrom_eq_of_ge {a₀ β₀ : Ordinal.{0}} (hβ1 : 1 ≤ β₀) (hβω : β₀ < ω₁)
    (ha₀ : a₀ = veblenPhi 1 β₀) :
    ∀ ν < ω₁, cantorSeqFrom a₀ ν = veblenPhi 1 (β₀ + ν) := by
  have h1_le : (1 : Ordinal.{0}) ≤ ω₁ ^ ω₁ + 1 :=
    (one_lt_omega1.le.trans (left_lt_opow one_lt_omega1 one_lt_omega1).le).trans le_self_add
  have hnorm1 : IsNormalClass 1 (veblenPhi 1) := veblenPhi_normal h1_le
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    intro hνω
    rcases zero_or_succ_or_isSuccLimit ν with rfl | ⟨ν', rfl⟩ | hνlim
    · rw [cantorSeqFrom_zero, add_zero, ha₀]
    · rw [succ_eq_add_one] at hνω ⊢
      have hν'ω : ν' < ω₁ := (lt_add_one ν').trans hνω
      have ih_ν' := ih ν' (lt_add_one ν') hν'ω
      rw [cantorSeqFrom_add_one, ih_ν']
      have hβν'1 : 1 ≤ β₀ + ν' := hβ1.trans le_self_add
      have hβν'ω : β₀ + ν' < ω₁ := isPrincipal_add_omega1 hβω hν'ω
      have hω_le_11 : ω ≤ veblenPhi 1 1 := by
        rw [veblenPhi_one_eq_epsilon_sub le_rfl one_lt_omega1, sub_self]
        exact (omega0_lt_epsilon 0).le
      have hω_le_val : ω ≤ veblenPhi 1 (β₀ + ν') :=
        hω_le_11.trans (hnorm1.monotoneOn le_rfl hβν'1 hβν'ω)
      have hval_lt : veblenPhi 1 (β₀ + ν') < ω₁ := hnorm1.lt hβν'1 hβν'ω
      have hnext1 : 1 ≤ β₀ + ν' + 1 := hβν'1.trans le_self_add
      have hnextω : β₀ + ν' + 1 < ω₁ := isSuccLimit_omega1.add_one_lt hβν'ω
      have hlt_next : veblenPhi 1 (β₀ + ν') < veblenPhi 1 (β₀ + ν' + 1) :=
        hnorm1.strictMonoOn hβν'1 (lt_add_one _) hnextω
      have hmin : ∀ γ, 1 ≤ γ → γ < β₀ + ν' + 1 → veblenPhi 1 γ ≤ veblenPhi 1 (β₀ + ν') :=
        fun γ hγ1 hγ ↦ hnorm1.monotoneOn hγ1 (lt_add_one_iff.1 hγ) hβν'ω
      rw [sec3_opow_deriv_eq hω_le_val hval_lt hnext1 hnextω hlt_next hmin le_rfl one_lt_omega1,
        sub_self (1 : Ordinal.{0}), add_zero, add_assoc]
    · rw [cantorSeqFrom_limit a₀ hνlim]
      have hcongr : (⨆ ν' : Set.Iio ν, cantorSeqFrom a₀ (1 + ν'.1)) =
          ⨆ ν' : Set.Iio ν, veblenPhi 1 (β₀ + (1 + ν'.1)) :=
        iSup_congr fun ν' ↦ ih (1 + ν'.1) (one_add_lt_of_isSuccLimit hνlim ν'.2)
          ((one_add_lt_of_isSuccLimit hνlim ν'.2).trans hνω)
      rw [hcongr]
      have : Nonempty (Set.Iio ν) := ⟨⟨0, hνlim.bot_lt⟩⟩
      let g : Set.Iio ν → Ordinal.{0} := fun ν' ↦ β₀ + (1 + ν'.1)
      have hg_sm : StrictMono g := fun a b hab ↦
        (add_lt_add_iff_left β₀).2 ((add_lt_add_iff_left (1 : Ordinal.{0})).2 hab)
      have hg1 : ∀ ν' : Set.Iio ν, 1 ≤ g ν' := fun _ ↦ hβ1.trans le_self_add
      have hnoMax : NoMaxOrder (Set.Iio ν) :=
        ⟨fun a ↦ ⟨⟨a.1 + 1, hνlim.add_one_lt a.2⟩, lt_add_one a.1⟩⟩
      have hg_sup : (⨆ ν' : Set.Iio ν, g ν') = β₀ + ν := by
        dsimp only [g]; rw [← add_iSup, iSup_Iio_one_add hνlim]
      have hsup_lt : (⨆ ν' : Set.Iio ν, g ν') < ω₁ :=
        hg_sup ▸ isPrincipal_add_omega1 hβω hνω
      have hres := (hnorm1.apply_iSup_of_isSuccLimit hg_sm hg1 hsup_lt).1
      rw [hg_sup] at hres
      exact hres.symm

/-- Cantor's epsilon sequence `ε_ν` (`ε_0 = ε = φ₁(1)`, §3.4). -/
noncomputable def cantorEps : Ordinal.{0} → Ordinal.{0} :=
  cantorSeqFrom (veblenPhi 1 1)

/-- Recursive tower of Cantor normal functions `λ_k(ν)` (`λ_0 = ε`, `λ_1 = η`, `λ_2 = ζ`, …,
§3.4). -/
noncomputable def cantorTowerFn : ℕ → Ordinal.{0} → Ordinal.{0}
  | 0 => cantorEps
  | k + 1 => cantorSeqFrom (segDeriv ω₁ (cantorTowerFn k) 1)

/-- Cantor's eta sequence `η_ν` (`η = η_0 = φ₂(1)`, §3.4). -/
noncomputable def cantorEta : Ordinal.{0} → Ordinal.{0} :=
  cantorTowerFn 1

/-- Cantor's zeta sequence `ζ_ν` (`ζ = ζ_0 = φ₂(2)`, §3.4). -/
noncomputable def cantorZeta : Ordinal.{0} → Ordinal.{0} :=
  cantorTowerFn 2

/-- The `ω`-sequence of critical-point symbols `λ_k = λ_k(0)` (`λ_0 = ε`, `λ_1 = η`, `λ_2 = ζ`, …,
§3.4). -/
noncomputable def cantorTower (k : ℕ) : Ordinal.{0} :=
  cantorTowerFn k 0

/-- Limit `λ = ⨆ k : ℕ, cantorTower k` of the Cantor critical-point hierarchy (§3.4). -/
noncomputable def cantorLambda : Ordinal.{0} :=
  ⨆ k : ℕ, cantorTower k

private lemma isNormalClass_veblenPhi_one_add {β₀ : Ordinal.{0}} (hβω : β₀ < ω₁) :
    IsNormalClass 1 (fun ν ↦ veblenPhi 1 (β₀ + ν)) := by
  have h1_le : (1 : Ordinal.{0}) ≤ ω₁ ^ ω₁ + 1 :=
    (one_lt_omega1.le.trans (left_lt_opow one_lt_omega1 one_lt_omega1).le).trans le_self_add
  have hshift : IsNormalClass 1 (fun ν ↦ β₀ + ν) :=
    isNormalOn_add_left fun _ _ hxω ↦ isPrincipal_add_omega1 hβω hxω
  exact (veblenPhi_normal h1_le).comp hshift

private lemma cantorTowerFn_spec :
    ∀ k : ℕ, IsNormalClass 1 (cantorTowerFn k) ∧
      (0 < k → cantorTowerFn k 0 = veblenPhi 2 (k : Ordinal.{0})) ∧
      (k = 0 → ∀ ν < ω₁, cantorTowerFn k ν = veblenPhi 1 (1 + ν)) ∧
      (0 < k → ∀ ν < ω₁, cantorTowerFn k ν = veblenPhi 1 (veblenPhi 2 (k : Ordinal.{0}) + ν)) ∧
      segDeriv ω₁ (cantorTowerFn k) 1 = veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) := by
  have h1_le : (1 : Ordinal.{0}) ≤ ω₁ ^ ω₁ + 1 :=
    (one_lt_omega1.le.trans (left_lt_opow one_lt_omega1 one_lt_omega1).le).trans le_self_add
  have h2_le : (2 : Ordinal.{0}) ≤ ω₁ ^ ω₁ + 1 :=
    ((natCast_lt_omega0 2).trans omega_lt_omega1).le.trans
      ((left_lt_opow one_lt_omega1 one_lt_omega1).le.trans le_self_add)
  have hnorm1 := veblenPhi_normal h1_le
  have hnorm2 := veblenPhi_normal h2_le
  have hphi2_fp : ∀ ν, 1 ≤ ν → ν < ω₁ → veblenPhi 1 (veblenPhi 2 ν) = veblenPhi 2 ν := by
    intro ν hν1 hνω
    have hmem : veblenPhi 2 ν ∈ segVal ω₁ (veblenPhi 2) := ⟨ν, ⟨hν1, hνω⟩, rfl⟩
    have h2 : veblenPhi 2 = segDeriv ω₁ (veblenPhi 1) := by
      rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, veblenPhi_add_one]
    rw [h2] at hmem ⊢
    exact ((mem_segVal_segDeriv_omega1_iff hnorm1).1 hmem).2.2
  have hderiv_step : ∀ {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormalClass 1 f)
      (k : ℕ) (hfp : ∀ ν, 1 ≤ ν → ν < ω₁ →
        (f ν = ν ↔ (∃ m : ℕ, ν = veblenPhi 2 (m + 1 : ℕ) ∧ k < m + 1) ∨
          (∃ γ, 1 ≤ γ ∧ γ < ω₁ ∧ ν = veblenPhi 2 γ ∧ (k : Ordinal.{0}) < γ))),
      segDeriv ω₁ f 1 = veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) := by
    intro f hf k hfp
    have hdk1 : (1 : Ordinal.{0}) ≤ ((k + 1 : ℕ) : Ordinal.{0}) := by
      rw [Nat.cast_add, Nat.cast_one]; exact le_add_self
    have hdkω : ((k + 1 : ℕ) : Ordinal.{0}) < ω₁ :=
      (natCast_lt_omega0 (k + 1)).trans omega_lt_omega1
    have ht_ico := hnorm2.mapsTo hdk1 hdkω
    have ht_fp : f (veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0})) =
        veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) := by
      refine (hfp _ ht_ico.1 ht_ico.2).2 (Or.inr ⟨_, hdk1, hdkω, rfl, ?_⟩)
      exact Nat.cast_lt.2 (Nat.lt_succ_self k)
    have hderiv_norm := sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hf
    have ht_mem : veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) ∈ segVal ω₁ (segDeriv ω₁ f) :=
      (mem_segVal_segDeriv_omega1_iff hf).2 ⟨ht_ico.1, ht_ico.2, ht_fp⟩
    obtain ⟨z, hz1, hzω, hz_eq⟩ := mem_segVal_iff.1 ht_mem
    have hle : segDeriv ω₁ f 1 ≤ veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) := by
      rw [← hz_eq]; exact hderiv_norm.monotoneOn le_rfl hz1 hzω
    have hd_ico := hderiv_norm.mapsTo le_rfl one_lt_omega1
    have hd_fp : f (segDeriv ω₁ f 1) = segDeriv ω₁ f 1 :=
      ((mem_segVal_segDeriv_omega1_iff hf).1 ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩).2.2
    have hge : veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) ≤ segDeriv ω₁ f 1 := by
      rcases (hfp _ hd_ico.1 hd_ico.2).1 hd_fp with
        ⟨m, hm_eq, hm_gt⟩ | ⟨γ, hγ1, hγω, hγ_eq, hγ_gt⟩
      · rw [hm_eq]; refine hnorm2.monotoneOn hdk1 ?_ ((natCast_lt_omega0 _).trans omega_lt_omega1)
        exact Nat.cast_le.2 hm_gt
      · rw [hγ_eq]; refine hnorm2.monotoneOn hdk1 ?_ hγω
        rcases lt_or_ge γ ω with hγω0 | hωγ
        · obtain ⟨m, rfl⟩ := lt_omega0.1 hγω0
          exact Nat.cast_le.2 (Nat.succ_le_of_lt (Nat.cast_lt.1 hγ_gt))
        · exact ((natCast_lt_omega0 (k + 1)).le).trans hωγ
    exact le_antisymm hle hge
  intro k
  induction k with
  | zero =>
    have heq : ∀ ν < ω₁, cantorTowerFn 0 ν = veblenPhi 1 (1 + ν) :=
      cantorSeqFrom_eq_of_ge le_rfl one_lt_omega1 rfl
    have hnorm : IsNormalClass 1 (cantorTowerFn 0) :=
      isNormalOn_congr (isNormalClass_veblenPhi_one_add one_lt_omega1)
        fun ν _ hνω ↦ (heq ν hνω).symm
    refine ⟨hnorm, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), fun _ ↦ heq,
      fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), ?_⟩
    refine hderiv_step hnorm 0 fun ν hν1 hνω ↦ ⟨fun hfp ↦ ?_, ?_⟩
    · rw [heq ν hνω] at hfp
      have h1ν_lt : 1 + ν < ω₁ := isPrincipal_add_omega1 one_lt_omega1 hνω
      have hle1 : 1 + ν ≤ ν := (hnorm1.le_apply le_self_add h1ν_lt).trans_eq hfp
      have h1ν_eq : 1 + ν = ν := le_antisymm hle1 le_add_self
      rw [h1ν_eq] at hfp
      have hmem2 : ν ∈ segVal ω₁ (veblenPhi 2) := by
        rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, veblenPhi_add_one]
        exact (mem_segVal_segDeriv_omega1_iff hnorm1).2 ⟨hν1, hνω, hfp⟩
      obtain ⟨γ, hγ1, hγω, hγ_eq⟩ := mem_segVal_iff.1 hmem2
      exact Or.inr ⟨γ, hγ1, hγω, hγ_eq.symm, by simpa using zero_lt_one.trans_le hγ1⟩
    · rintro (⟨m, rfl, _⟩ | ⟨γ, hγ1, hγω, rfl, _⟩)
      · have hm1 : (1 : Ordinal.{0}) ≤ ((m + 1 : ℕ) : Ordinal.{0}) := by
          rw [Nat.cast_add, Nat.cast_one]; exact le_add_self
        have hmω : ((m + 1 : ℕ) : Ordinal.{0}) < ω₁ :=
          (natCast_lt_omega0 _).trans omega_lt_omega1
        have hω_le : ω ≤ veblenPhi 2 ((m + 1 : ℕ) : Ordinal.{0}) := omega0_le_of_isSuccLimit
          (veblenPhi_isSuccLimit h2_le ⟨_, ⟨hm1, hmω⟩, rfl⟩)
        rw [heq _ (hnorm2.lt hm1 hmω), add_of_omega0_le one_lt_omega0 hω_le]
        exact hphi2_fp _ hm1 hmω
      · have hω_le : ω ≤ veblenPhi 2 γ := omega0_le_of_isSuccLimit
          (veblenPhi_isSuccLimit h2_le ⟨γ, ⟨hγ1, hγω⟩, rfl⟩)
        rw [heq _ (hnorm2.lt hγ1 hγω), add_of_omega0_le one_lt_omega0 hω_le]
        exact hphi2_fp γ hγ1 hγω
  | succ k ih =>
    obtain ⟨_, _, _, _, ih_deriv⟩ := ih
    have hk1 : (1 : Ordinal.{0}) ≤ ((k + 1 : ℕ) : Ordinal.{0}) := by
      rw [Nat.cast_add, Nat.cast_one]; exact le_add_self
    have hkω : ((k + 1 : ℕ) : Ordinal.{0}) < ω₁ :=
      (natCast_lt_omega0 (k + 1)).trans omega_lt_omega1
    have ha_ico := hnorm2.mapsTo hk1 hkω
    have hzero : cantorTowerFn (k + 1) 0 = veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) := by
      dsimp only [cantorTowerFn]; rw [cantorSeqFrom_zero, ih_deriv]
    have ha_fp : veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) =
        veblenPhi 1 (veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0})) :=
      (hphi2_fp _ hk1 hkω).symm
    have heq : ∀ ν < ω₁, cantorTowerFn (k + 1) ν =
        veblenPhi 1 (veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) + ν) := by
      intro ν hνω
      dsimp only [cantorTowerFn]
      rw [ih_deriv]
      exact cantorSeqFrom_eq_of_ge ha_ico.1 ha_ico.2 ha_fp ν hνω
    have hnorm : IsNormalClass 1 (cantorTowerFn (k + 1)) :=
      isNormalOn_congr (isNormalClass_veblenPhi_one_add ha_ico.2)
        fun ν _ hνω ↦ (heq ν hνω).symm
    refine ⟨hnorm, fun _ ↦ hzero, fun h ↦ absurd h (Nat.succ_ne_zero k), fun _ ↦ heq, ?_⟩
    refine hderiv_step hnorm (k + 1) fun ν hν1 hνω ↦ ⟨fun hfp ↦ ?_, ?_⟩
    · rw [heq ν hνω] at hfp
      have harg1 : 1 ≤ veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) + ν := ha_ico.1.trans le_self_add
      have hargω : veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) + ν < ω₁ :=
        isPrincipal_add_omega1 ha_ico.2 hνω
      have hle_sum : veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) + ν ≤ ν :=
        (hnorm1.le_apply harg1 hargω).trans_eq hfp
      have hlt_aν : veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) < ν := by
        have hlt_self : veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) <
            veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) + ν :=
          lt_add_of_pos_right _ (zero_lt_one.trans_le hν1)
        exact hlt_self.trans_le hle_sum
      have hω_pow_ν : ω ^ ν = ν := by
        have hy_eps : ν = ε_ ((veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) + ν) - 1) := by
          conv_lhs => rw [← hfp]
          exact veblenPhi_one_eq_epsilon_sub harg1 hargω
        rw [hy_eps, omega0_opow_epsilon]
      have hprin_ν : IsPrincipal (· + ·) ν := by
        rw [← hω_pow_ν]; exact isPrincipal_add_omega0_opow ν
      have hadd_eq : veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) + ν = ν :=
        hprin_ν.add_eq_right hlt_aν
      rw [hadd_eq] at hfp
      have hmem2 : ν ∈ segVal ω₁ (veblenPhi 2) := by
        rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, veblenPhi_add_one]
        exact (mem_segVal_segDeriv_omega1_iff hnorm1).2 ⟨hν1, hνω, hfp⟩
      obtain ⟨γ, hγ1, hγω, hγ_eq⟩ := mem_segVal_iff.1 hmem2
      have hgt_k1 : ((k + 1 : ℕ) : Ordinal.{0}) < γ :=
        (hnorm2.lt_iff hk1 hkω hγ1 hγω).1 (hγ_eq ▸ hlt_aν)
      exact Or.inr ⟨γ, hγ1, hγω, hγ_eq.symm, hgt_k1⟩
    · rintro (⟨m, rfl, hm⟩ | ⟨γ, hγ1, hγω, rfl, hγ_gt⟩)
      · have hmk1 : ((k + 1 : ℕ) : Ordinal.{0}) < ((m + 1 : ℕ) : Ordinal.{0}) :=
          Nat.cast_lt.2 hm
        have hlt_aν : veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) <
            veblenPhi 2 ((m + 1 : ℕ) : Ordinal.{0}) :=
          hnorm2.strictMonoOn hk1 hmk1 ((natCast_lt_omega0 _).trans omega_lt_omega1)
        have hν1 : (1 : Ordinal.{0}) ≤ ((m + 1 : ℕ) : Ordinal.{0}) := by
          rw [Nat.cast_add, Nat.cast_one]; exact le_add_self
        have hνω : ((m + 1 : ℕ) : Ordinal.{0}) < ω₁ :=
          (natCast_lt_omega0 _).trans omega_lt_omega1
        have hfp2 := hphi2_fp _ hν1 hνω
        have hω_pow : ω ^ veblenPhi 2 ((m + 1 : ℕ) : Ordinal.{0}) =
            veblenPhi 2 ((m + 1 : ℕ) : Ordinal.{0}) := by
          rw [← hfp2, veblenPhi_one_eq_epsilon_sub (hnorm2.one_le hν1 hνω) (hnorm2.lt hν1 hνω),
            omega0_opow_epsilon]
        have hprin : IsPrincipal (· + ·) (veblenPhi 2 ((m + 1 : ℕ) : Ordinal.{0})) := by
          rw [← hω_pow]; exact isPrincipal_add_omega0_opow _
        rw [heq _ (hnorm2.lt hν1 hνω), hprin.add_eq_right hlt_aν, hfp2]
      · have hlt_aν : veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) < veblenPhi 2 γ :=
          hnorm2.strictMonoOn hk1 hγ_gt hγω
        have hfp2 := hphi2_fp γ hγ1 hγω
        have hω_pow : ω ^ veblenPhi 2 γ = veblenPhi 2 γ := by
          rw [← hfp2, veblenPhi_one_eq_epsilon_sub (hnorm2.one_le hγ1 hγω) (hnorm2.lt hγ1 hγω),
            omega0_opow_epsilon]
        have hprin : IsPrincipal (· + ·) (veblenPhi 2 γ) := by
          rw [← hω_pow]; exact isPrincipal_add_omega0_opow _
        rw [heq _ (hnorm2.lt hγ1 hγω), hprin.add_eq_right hlt_aν, hfp2]

/-- Each function `cantorTowerFn k` is normal of class `1` on `[1, ω₁)` (§3.4). -/
theorem cantorTowerFn_isNormalClass (k : ℕ) : IsNormalClass 1 (cantorTowerFn k) :=
  (cantorTowerFn_spec k).1

/-- Cantor's epsilon sequence `cantorEps` is a normal function of class `1` on `[1, ω₁)` (§3.4). -/
theorem cantorEps_isNormalClass : IsNormalClass 1 cantorEps := by
  change IsNormalClass 1 (cantorTowerFn 0)
  exact (cantorTowerFn_spec 0).1

/-- Cantor's eta sequence `cantorEta` is a normal function of class `1` on `[1, ω₁)` (§3.4). -/
theorem cantorEta_isNormalClass : IsNormalClass 1 cantorEta := by
  unfold cantorEta
  exact (cantorTowerFn_spec 1).1

/-- Cantor's zeta sequence `cantorZeta` is a normal function of class `1` on `[1, ω₁)` (§3.4). -/
theorem cantorZeta_isNormalClass : IsNormalClass 1 cantorZeta := by
  unfold cantorZeta
  exact (cantorTowerFn_spec 2).1

/-- §3.4 (`main.tex:709`): `cantorEps 0 = veblenPhi 1 1`. -/
@[simp]
theorem cantorEps_zero_eq : cantorEps 0 = veblenPhi 1 1 := by
  unfold cantorEps
  exact cantorSeqFrom_zero _

/-- §3.4 (`main.tex:782`): `cantorEps ν = veblenPhi 1 (1 + ν)` for `ν < ω₁`. -/
theorem cantorEps_eq {ν : Ordinal.{0}} (hνω : ν < ω₁) :
    cantorEps ν = veblenPhi 1 (1 + ν) :=
  (cantorTowerFn_spec 0).2.2.1 rfl ν hνω

/-- §3.4: `cantorTower 0 = veblenPhi 1 1`. -/
theorem cantorTower_zero : cantorTower 0 = veblenPhi 1 1 := by
  unfold cantorTower cantorTowerFn
  exact cantorEps_zero_eq

/-- §3.4: `cantorTower (k + 1) = veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0})`. -/
theorem cantorTower_succ (k : ℕ) :
    cantorTower (k + 1) = veblenPhi 2 ((k + 1 : ℕ) : Ordinal.{0}) := by
  unfold cantorTower
  exact (cantorTowerFn_spec (k + 1)).2.1 (Nat.succ_pos k)

/-- §3.4 (`main.tex:785`): `cantorEta 0 = veblenPhi 2 1`. -/
theorem cantorEta_zero_eq : cantorEta 0 = veblenPhi 2 1 := by
  unfold cantorEta
  simpa using (cantorTowerFn_spec 1).2.1 zero_lt_one

/-- §3.4 (`main.tex:789`): `cantorEta ν = veblenPhi 1 (cantorEta 0 + ν)` for `ν < ω₁`. -/
theorem cantorEta_eq {ν : Ordinal.{0}} (hνω : ν < ω₁) :
    cantorEta ν = veblenPhi 1 (cantorEta 0 + ν) := by
  rw [cantorEta_zero_eq]
  unfold cantorEta
  simpa using (cantorTowerFn_spec 1).2.2.2.1 zero_lt_one ν hνω

/-- §3.4 (`main.tex:793`): `cantorZeta 0 = veblenPhi 2 2`. -/
theorem cantorZeta_zero_eq : cantorZeta 0 = veblenPhi 2 2 := by
  unfold cantorZeta
  simpa using (cantorTowerFn_spec 2).2.1 two_pos

/-- §3.4 (`main.tex:794`): `cantorZeta ν = veblenPhi 1 (cantorZeta 0 + ν)` for `ν < ω₁`. -/
theorem cantorZeta_eq {ν : Ordinal.{0}} (hνω : ν < ω₁) :
    cantorZeta ν = veblenPhi 1 (cantorZeta 0 + ν) := by
  rw [cantorZeta_zero_eq]
  unfold cantorZeta
  simpa using (cantorTowerFn_spec 2).2.2.2.1 two_pos ν hνω

/-- §3.4 (`main.tex:796`): `cantorLambda = veblenPhi 2 ω`. -/
theorem cantorLambda_eq : cantorLambda = veblenPhi 2 ω := by
  have h2_le : (2 : Ordinal.{0}) ≤ ω₁ ^ ω₁ + 1 :=
    ((natCast_lt_omega0 2).trans omega_lt_omega1).le.trans
      ((left_lt_opow one_lt_omega1 one_lt_omega1).le.trans le_self_add)
  have hnorm2 := veblenPhi_normal h2_le
  have hnat_sup : (⨆ m : ℕ, ((m + 1 : ℕ) : Ordinal.{0})) = ω := by
    refine le_antisymm (Ordinal.iSup_le fun m ↦ (natCast_lt_omega0 _).le)
      (le_of_forall_lt fun y hy ↦ ?_)
    obtain ⟨m, rfl⟩ := lt_omega0.1 hy
    exact (Nat.cast_lt.2 (Nat.lt_succ_self m)).trans_le
      (Ordinal.le_iSup (fun n : ℕ ↦ ((n + 1 : ℕ) : Ordinal.{0})) m)
  have hsm_nat : StrictMono (fun m : ℕ ↦ ((m + 1 : ℕ) : Ordinal.{0})) :=
    fun _ _ h ↦ Nat.cast_lt.2 (Nat.add_lt_add_right h 1)
  have h1_nat : ∀ m : ℕ, (1 : Ordinal.{0}) ≤ ((m + 1 : ℕ) : Ordinal.{0}) := fun m ↦ by
    rw [Nat.cast_add, Nat.cast_one]; exact le_add_self
  have hsup_lt : (⨆ m : ℕ, ((m + 1 : ℕ) : Ordinal.{0})) < ω₁ :=
    hnat_sup ▸ omega_lt_omega1
  have hphi2_ω : veblenPhi 2 ω = ⨆ m : ℕ, veblenPhi 2 ((m + 1 : ℕ) : Ordinal.{0}) := by
    have h := (hnorm2.apply_iSup_of_isSuccLimit hsm_nat h1_nat hsup_lt).1
    rwa [hnat_sup] at h
  rw [cantorLambda, hphi2_ω]
  refine le_antisymm (Ordinal.iSup_le fun k ↦ ?_) (Ordinal.iSup_le fun m ↦ ?_)
  · rcases k with _ | k
    · have h0 : cantorTower 0 = veblenPhi 1 1 := by
        dsimp only [cantorTower, cantorTowerFn, cantorEps]; exact cantorSeqFrom_zero _
      have h0_lt : veblenPhi 1 1 < veblenPhi 2 1 := by
        rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, veblenPhi_add_one]
        have h1_le : (1 : Ordinal.{0}) ≤ ω₁ ^ ω₁ + 1 :=
          (one_lt_omega1.le.trans (left_lt_opow one_lt_omega1 one_lt_omega1).le).trans le_self_add
        have hnorm1 := veblenPhi_normal h1_le
        have h1_lt : 1 < veblenPhi 1 1 := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit
          (veblenPhi_isSuccLimit h1_le ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩))
        have hseg_ico := (sec1_deriv_normal_of_regular zero_lt_one isRegular_aleph1 hnorm1).mapsTo
          le_rfl one_lt_omega1
        have hfp : veblenPhi 1 (segDeriv ω₁ (veblenPhi 1) 1) =
            segDeriv ω₁ (veblenPhi 1) 1 :=
          ((mem_segVal_segDeriv_omega1_iff hnorm1).1
            ⟨1, ⟨le_rfl, one_lt_omega1⟩, rfl⟩).2.2
        exact hnorm1.one_apply_lt_of_fp h1_lt hseg_ico.1 hseg_ico.2 hfp
      rw [h0]
      exact h0_lt.le.trans (by
        simpa using Ordinal.le_iSup (fun m : ℕ ↦ veblenPhi 2 ((m + 1 : ℕ) : Ordinal.{0})) 0)
    · have heq := (cantorTowerFn_spec (k + 1)).2.1 (Nat.succ_pos k)
      change cantorTowerFn (k + 1) 0 ≤ _
      rw [heq]
      exact Ordinal.le_iSup (fun m : ℕ ↦ veblenPhi 2 ((m + 1 : ℕ) : Ordinal.{0})) k
  · have heq := (cantorTowerFn_spec (m + 1)).2.1 (Nat.succ_pos m)
    rw [← heq]
    exact Ordinal.le_iSup cantorTower (m + 1)

end Papers.arxiv_1903_04609
