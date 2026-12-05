module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Carboni Oliveira, Rahul Santhanam,
   Srikanth Srinivasan, "Parity Helps to Compute Majority", lipics-ccc-2019-23, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2019.23. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.lipics_ccc_2019_23.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.Computability.ProbabilisticPolynomial.SymmInterpolation
import Papers.lipics_ccc_2019_23.CircuitCombinators

/-!
# Symmetric Polynomial Interpolation and Algebraic $D_{i,j}$ Circuits

Formalizes the algebraic part of Section 2.1 of Oliveira–Santhanam–Srinivasan (CCC 2019) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Lemma 5** (`lemma5`): Symmetric integer polynomial interpolation on consecutive Hamming weight
  slices via `Computability.weightIntervalPoly`.
* **ABP divide-and-conquer** (`abp_esymm_circuit`): Even-depth `2 * r` $\mathrm{AC}^0[\oplus]$
  circuits with `HasParityOutput` computing elementary symmetric polynomials over $\mathbb{F}_2$
  in size $(n + 2)^{O_r((t + 1)^{1/r})}$.
* **Algebraic construction** (`algebraic_D_ij`): Depth-`d'` (`d' ≥ 3`) $\mathrm{AC}^0[\oplus]$
  circuits separating weights `i` and `j` in size
  $(n + 2)^{C_{\mathrm{alg}} (|i - j|^{2/(d'-1)} + 1)}$.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset PaperLib.BooleanCube
open Cslib (BitString BooleanFunction)
open Cslib.BitString (weight)

/-! ### Lemma 5: Symmetric polynomial interpolation on consecutive weights -/

private lemma evalCube_eq_evalBitString {R : Type*} [CommRing R] {ι : Type*}
    (p : MvPolynomial ι R) (x : ι → Bool) :
    Computability.evalCube p x = evalBitString p x := by
  rw [Computability.evalCube_def]
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalBitString_C]
  | add p q hp hq => simp [map_add, evalBitString_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, evalBitString_mul, evalBitString_X, hp]
    congr 1
    rw [Computability.boolPoint_apply]
    cases x i <;> simp [Computability.boolBit_def, Cslib.BitString.bitVal]

/-- **Lemma 5** (Section 2.1, Alman–Williams). For any `n k ℓ : ℕ` and any values `c : Fin ℓ → ℤ`,
there exists a multivariate polynomial `Q : MvPolynomial (Fin n) ℤ` of total degree at most `ℓ - 1`
which is a `ℤ`-linear combination of elementary symmetric polynomials `esymm (Fin n) ℤ t` (`t < ℓ`)
and satisfies `Q(x) = c t` whenever `weight x = k + t`. -/
theorem lemma5 (n k ℓ : ℕ) (c : Fin ℓ → ℤ) :
    ∃ (Q : MvPolynomial (Fin n) ℤ) (a : Fin ℓ → ℤ),
      Q.totalDegree ≤ ℓ - 1 ∧
      Q = ∑ t : Fin ℓ, MvPolynomial.C (a t) * MvPolynomial.esymm (Fin n) ℤ t.val ∧
      ∀ (x : BitString n) (t : Fin ℓ), weight x = k + t.val →
        evalBitString Q x = c t := by
  let cExt : ℤ → ℤ := fun z ↦
    if h : 0 ≤ z - (k : ℤ) ∧ (z - (k : ℤ)).toNat < ℓ then c ⟨(z - (k : ℤ)).toNat, h.2⟩
    else 0
  let Q := Computability.weightIntervalPoly ℤ (Fin n) ((k : ℤ) - 1) ℓ cExt
  let a := Computability.weightIntervalCoeffs ((k : ℤ) - 1) ℓ cExt
  refine ⟨Q, a, Computability.totalDegree_weightIntervalPoly_le ℤ (Fin n) _ ℓ cExt,
    Computability.weightIntervalPoly_def ℤ (Fin n) _ ℓ cExt, ?_⟩
  intro x t hx
  rw [← evalCube_eq_evalBitString]
  have hw_eq : BooleanCircuit.hammingWeight x = weight x := by
    rw [BooleanCircuit.hammingWeight_def, weight]
  have hlo : ((k : ℤ) - 1) + 1 ≤ (BooleanCircuit.hammingWeight x : ℤ) := by
    rw [hw_eq, hx]; omega
  have hhi : (BooleanCircuit.hammingWeight x : ℤ) ≤ ((k : ℤ) - 1) + (ℓ : ℤ) := by
    rw [hw_eq, hx]; have := t.isLt; omega
  rw [Computability.evalCube_weightIntervalPoly ℤ _ _ _ hlo hhi, hw_eq, hx]
  dsimp only [cExt]
  have h0 : 0 ≤ ((k + t.val : ℕ) : ℤ) - (k : ℤ) := by omega
  have hlt : (((k + t.val : ℕ) : ℤ) - (k : ℤ)).toNat < ℓ := by
    have hsub : ((k + t.val : ℕ) : ℤ) - (k : ℤ) = (t.val : ℤ) := by omega
    rw [hsub, Int.toNat_natCast]
    exact t.isLt
  split_ifs with h'
  · congr 1; ext; dsimp only
    have hsub : ((k + t.val : ℕ) : ℤ) - (k : ℤ) = (t.val : ℤ) := by omega
    rw [hsub, Int.toNat_natCast]
  · exact absurd ⟨h0, hlt⟩ h'

/-! ### Subset splitting identity for elementary symmetric polynomials -/

private def goodSubsets {n : ℕ} (y : BitString n) (a b s : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico a b).powersetCard s |>.filter fun S ↦ ∀ i ∈ S, ∃ h : i < n, y ⟨i, h⟩ = true

private lemma goodSubsets_card_eq_choose {n : ℕ} {y : BitString n} {a b s : ℕ} :
    (goodSubsets y a b s).card =
      ((Finset.Ico a b).filter fun i ↦ ∃ h : i < n, y ⟨i, h⟩ = true).card.choose s := by
  classical
  unfold goodSubsets
  have heq : ((Finset.Ico a b).powersetCard s |>.filter fun S ↦
        ∀ i ∈ S, ∃ h : i < n, y ⟨i, h⟩ = true) =
      ((Finset.Ico a b).filter fun i ↦ ∃ h : i < n, y ⟨i, h⟩ = true).powersetCard s := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hS1, hS2⟩, hS3⟩
      exact ⟨fun i hi ↦ mem_filter.mpr ⟨hS1 hi, hS3 i hi⟩, hS2⟩
    · rintro ⟨hS1, hS2⟩
      exact ⟨⟨fun i hi ↦ (mem_filter.mp (hS1 hi)).1, hS2⟩,
        fun i hi ↦ (mem_filter.mp (hS1 hi)).2⟩
  rw [heq, Finset.card_powersetCard]

private lemma goodSubsets_zero_n_card {n : ℕ} (y : BitString n) (s : ℕ) :
    (goodSubsets y 0 n s).card = (weight y).choose s := by
  rw [goodSubsets_card_eq_choose]
  congr 1
  rw [Cslib.BitString.weight]
  refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_Ico.mp (mem_filter.mp hi).1).2⟩) ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, h, hy⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, hy⟩
  · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
  · intro i hi
    refine ⟨i.val, mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩,
      ⟨i.isLt, (mem_filter.mp hi).2⟩⟩, by simp⟩

private lemma goodSubsets_card_eq_zero_of_lt {n : ℕ} (y : BitString n) {a b s : ℕ}
    (hlt : b - a < s) : (goodSubsets y a b s).card = 0 := by
  rw [goodSubsets_card_eq_choose]
  apply Nat.choose_eq_zero_of_lt
  have hle := Finset.card_filter_le (Finset.Ico a b) fun i ↦ ∃ h : i < n, y ⟨i, h⟩ = true
  rw [Nat.card_Ico] at hle
  omega

private def splitPts {n m : ℕ} (a b : ℕ) (p : Fin (m - 1) → Fin n) : Fin (m + 1) → ℕ :=
  fun q ↦
    if q.val = 0 then a
    else if h : q.val - 1 < m - 1 then (p ⟨q.val - 1, h⟩).val
    else b

private lemma splitPts_zero {n m : ℕ} (a b : ℕ) (p : Fin (m - 1) → Fin n) :
    splitPts a b p ⟨0, Nat.zero_lt_succ m⟩ = a := by
  simp [splitPts]

private lemma splitPts_succ {n m : ℕ} (a b : ℕ) (p : Fin (m - 1) → Fin n) (q : Fin (m - 1)) :
    splitPts a b p ⟨q.val + 1, by omega⟩ = (p q).val := by
  simp [splitPts, q.isLt]

private lemma splitPts_last {n m : ℕ} (hm : 1 ≤ m) (a b : ℕ) (p : Fin (m - 1) → Fin n) :
    splitPts a b p ⟨m, Nat.lt_succ_self m⟩ = b := by
  have hm0 : m ≠ 0 := by omega
  simp [splitPts, hm0]

private def splitPtsOK {n m : ℕ} (a b : ℕ) (p : Fin (m - 1) → Fin n) : Bool :=
  decide (∀ q : Fin m, splitPts a b p q.castSucc < splitPts a b p q.succ)

private lemma splitPtsOK_iff {n m : ℕ} (a b : ℕ) (p : Fin (m - 1) → Fin n) :
    splitPtsOK a b p = true ↔ StrictMono (splitPts a b p) := by
  rw [splitPtsOK, decide_eq_true_eq, ← Fin.strictMono_iff_lt_succ]

private lemma splitPts_lt_b {n m : ℕ} (hm : 2 ≤ m) {a b : ℕ}
    {p : Fin (m - 1) → Fin n} (hp : StrictMono (splitPts a b p)) (q : Fin (m - 1)) :
    a < (p q).val ∧ (p q).val < b ∧ 1 ≤ (p q).val := by
  have h1 : splitPts a b p ⟨0, Nat.zero_lt_succ m⟩ < splitPts a b p ⟨q.val + 1, by omega⟩ :=
    hp (by simp [Fin.lt_def])
  have h2 : splitPts a b p ⟨q.val + 1, by omega⟩ < splitPts a b p ⟨m, Nat.lt_succ_self m⟩ :=
    hp (by simp [Fin.lt_def]; omega)
  rw [splitPts_zero, splitPts_succ] at h1
  rw [splitPts_succ, splitPts_last (by omega)] at h2
  exact ⟨h1, h2, by omega⟩

private lemma split_threshold_unique (S : Finset ℕ) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hmem_u : u - 1 ∈ S) (hmem_v : v - 1 ∈ S)
    (hcard : (S.filter (· < u)).card = (S.filter (· < v)).card) : u = v := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : S.filter (· < u) ⊂ S.filter (· < v) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨v - 1, mem_filter.mpr ⟨hmem_v, by omega⟩, ?_⟩
        simp only [mem_filter, not_and, not_lt]; intro _; omega
      · intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hlt⟩
    have := Finset.card_lt_card hsub
    omega
  · have hsub : S.filter (· < v) ⊂ S.filter (· < u) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u - 1, mem_filter.mpr ⟨hmem_u, by omega⟩, ?_⟩
        simp only [mem_filter, not_and, not_lt]; intro _; omega
      · intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hgt⟩
    have := Finset.card_lt_card hsub
    omega

private lemma sum_fin_split (m : ℕ) (hm : 1 ≤ m) (g : Fin m → ℕ) :
    ∑ q : Fin m, g q = (∑ q : Fin (m - 1), g ⟨q.val, by omega⟩) + g ⟨m - 1, by omega⟩ := by
  have hsplit : (univ : Finset (Fin m)) =
      insert ⟨m - 1, by omega⟩ (univ.filter fun q : Fin m ↦ q.val < m - 1) := by
    ext q; simp only [mem_univ, mem_insert, mem_filter, true_and, Fin.ext_iff, true_iff]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]
  congr 1
  refine Eq.symm (Finset.sum_bij (fun q _ ↦ (⟨q.val, by omega⟩ : Fin m))
    (fun q _ ↦ mem_filter.mpr ⟨mem_univ _, q.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun q hq ↦ ⟨⟨q.val, (mem_filter.mp hq).2⟩, mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl))

private lemma split_goodSubsets_card {n m : ℕ} (hm : 2 ≤ m) {a b s : ℕ} (hb : b ≤ n)
    (sPart : Fin m → ℕ) (hs_pos : ∀ q : Fin m, 1 ≤ sPart q)
    (hs_sum : ∑ q : Fin m, sPart q = s) (y : BitString n) :
    (goodSubsets y a b s).card =
      ∑ p ∈ univ.filter (fun p : Fin (m - 1) → Fin n ↦ splitPtsOK a b p = true),
        (if ∀ q : Fin (m - 1), y ⟨(p q).val - 1, (p q).isLt.trans_le' (Nat.sub_le _ _)⟩ = true
         then (∏ q : Fin (m - 1),
            (goodSubsets y (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
              (sPart ⟨q.val, by omega⟩ - 1)).card) *
            (goodSubsets y ((p ⟨m - 2, by omega⟩).val) b
              (sPart ⟨m - 1, by omega⟩)).card
         else 0) := by
  classical
  let splits := univ.filter (fun p : Fin (m - 1) → Fin n ↦ splitPtsOK a b p = true)
  let pieceProd (p : Fin (m - 1) → Fin n) :
      Finset ((∀ _q : Fin (m - 1), Finset ℕ) × Finset ℕ) :=
    (Fintype.piFinset fun q : Fin (m - 1) ↦
      goodSubsets y (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
        (sPart ⟨q.val, by omega⟩ - 1)) ×ˢ
    (goodSubsets y ((p ⟨m - 2, by omega⟩).val) b (sPart ⟨m - 1, by omega⟩))
  let goodSplits := splits.filter fun p ↦
    ∀ q : Fin (m - 1), y ⟨(p q).val - 1, (p q).isLt.trans_le' (Nat.sub_le _ _)⟩ = true
  have hsum_eq :
      (∑ p ∈ splits,
        if ∀ q : Fin (m - 1), y ⟨(p q).val - 1, (p q).isLt.trans_le' (Nat.sub_le _ _)⟩ = true
        then (∏ q : Fin (m - 1),
            (goodSubsets y (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
              (sPart ⟨q.val, by omega⟩ - 1)).card) *
            (goodSubsets y ((p ⟨m - 2, by omega⟩).val) b (sPart ⟨m - 1, by omega⟩)).card
        else 0) =
      ∑ p ∈ goodSplits, (pieceProd p).card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [pieceProd, Finset.card_product, Fintype.card_piFinset]
  rw [hsum_eq, ← Finset.card_sigma]
  let assemble : (Σ p : Fin (m - 1) → Fin n, (∀ _q : Fin (m - 1), Finset ℕ) × Finset ℕ) →
      Finset ℕ := fun x ↦
    (univ.biUnion fun q : Fin (m - 1) ↦ insert ((x.1 q).val - 1) (x.2.1 q)) ∪ x.2.2
  have hpts_mono : ∀ {p : Fin (m - 1) → Fin n}, StrictMono (splitPts a b p) →
      ∀ {q₁ q₂ : Fin (m - 1)}, q₁.val < q₂.val →
        (p q₁).val ≤ splitPts a b p ⟨q₂.val, by omega⟩ := by
    intro p hp q₁ q₂ hlt
    rw [← splitPts_succ a b p q₁]
    exact hp.monotone (by simp [Fin.le_def]; omega)
  have hpts_last : ∀ {p : Fin (m - 1) → Fin n}, StrictMono (splitPts a b p) →
      ∀ q : Fin (m - 1), (p q).val ≤ (p ⟨m - 2, by omega⟩).val := by
    intro p hp q
    rw [← splitPts_succ a b p q, ← splitPts_succ a b p ⟨m - 2, by omega⟩]
    exact hp.monotone (by simp [Fin.le_def]; omega)
  have hdisj_pieces : ∀ (p : Fin (m - 1) → Fin n) (hp : StrictMono (splitPts a b p))
      (S1 : ∀ _q : Fin (m - 1), Finset ℕ) (S2 : Finset ℕ)
      (hS1 : ∀ q : Fin (m - 1), S1 q ⊆ Finset.Ico (splitPts a b p ⟨q.val, by omega⟩)
        ((p q).val - 1))
      (hS2 : S2 ⊆ Finset.Ico ((p ⟨m - 2, by omega⟩).val) b),
      (∀ q₁ q₂ : Fin (m - 1), q₁ ≠ q₂ →
        Disjoint (insert ((p q₁).val - 1) (S1 q₁)) (insert ((p q₂).val - 1) (S1 q₂))) ∧
      (∀ q : Fin (m - 1), Disjoint (insert ((p q).val - 1) (S1 q)) S2) ∧
      (∀ q : Fin (m - 1), ((p q).val - 1) ∉ S1 q) := by
    intro p hp S1 S2 hS1 hS2
    have hlt_q : ∀ q : Fin (m - 1), splitPts a b p ⟨q.val, by omega⟩ < (p q).val := by
      intro q
      have := hp (show (⟨q.val, by omega⟩ : Fin (m + 1)) < ⟨q.val + 1, by omega⟩ by
        simp [Fin.lt_def])
      rwa [splitPts_succ] at this
    refine ⟨fun q₁ q₂ hne ↦ ?_, fun q ↦ ?_, fun q hmem ↦ ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hsub1 : insert ((p q₁).val - 1) (S1 q₁) ⊆
          Finset.Ico (splitPts a b p ⟨q₁.val, by omega⟩) (p q₁).val := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_Ico.mpr ⟨by have := hlt_q q₁; omega, by
            have := (splitPts_lt_b hm hp q₁).2.2; omega⟩
        · obtain ⟨ha1, hb1⟩ := Finset.mem_Ico.mp (hS1 q₁ hw')
          exact Finset.mem_Ico.mpr ⟨ha1, by omega⟩
      have hsub2 : insert ((p q₂).val - 1) (S1 q₂) ⊆
          Finset.Ico (splitPts a b p ⟨q₂.val, by omega⟩) (p q₂).val := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_Ico.mpr ⟨by have := hlt_q q₂; omega, by
            have := (splitPts_lt_b hm hp q₂).2.2; omega⟩
        · obtain ⟨ha2, hb2⟩ := Finset.mem_Ico.mp (hS1 q₂ hw')
          exact Finset.mem_Ico.mpr ⟨ha2, by omega⟩
      obtain ⟨h1a, h1b⟩ := Finset.mem_Ico.mp (hsub1 hz1)
      obtain ⟨h2a, h2b⟩ := Finset.mem_Ico.mp (hsub2 hz2)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hpts_mono hp hlt; omega
      · have := hpts_mono hp hgt; omega
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨hz2_lo, _⟩ := Finset.mem_Ico.mp (hS2 hz2)
      have hle := hpts_last hp q
      have hpos_q := (splitPts_lt_b hm hp q).2.2
      rcases mem_insert.mp hz1 with rfl | hz1'
      · omega
      · obtain ⟨_, hz1_hi⟩ := Finset.mem_Ico.mp (hS1 q hz1')
        omega
    · obtain ⟨_, hhi⟩ := Finset.mem_Ico.mp (hS1 q hmem); omega
  refine Eq.symm (Finset.card_bij (fun x _ ↦ assemble x) ?_ ?_ ?_)
  · rintro ⟨p, S1, S2⟩ hx
    simp only [mem_sigma, goodSplits, mem_filter, pieceProd,
      mem_product, Fintype.mem_piFinset] at hx
    rcases hx with ⟨⟨hp_ok, hy_ok⟩, hS1, hS2⟩
    have hp := (splitPtsOK_iff a b p).mp (mem_filter.mp hp_ok).2
    have hdisj := hdisj_pieces p hp S1 S2
      (fun q ↦ (mem_powersetCard.mp (mem_filter.mp (hS1 q)).1).1)
      (fun z hz ↦ (mem_powersetCard.mp (mem_filter.mp hS2).1).1 hz)
    unfold goodSubsets
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro z hz
      simp only [assemble, mem_union, mem_biUnion, mem_univ, true_and, mem_insert] at hz
      rcases hz with ⟨q, rfl | hz1⟩ | hz2
      · obtain ⟨ha_lt, hb_lt, _⟩ := splitPts_lt_b hm hp q
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · obtain ⟨hlo, hhi⟩ :=
          Finset.mem_Ico.mp ((mem_powersetCard.mp (mem_filter.mp (hS1 q)).1).1 hz1)
        have ha_le : a ≤ splitPts a b p ⟨q.val, by omega⟩ := by
          rw [← splitPts_zero a b p]; exact hp.monotone (by simp)
        have hb_lt := (splitPts_lt_b hm hp q).2.1
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ((mem_powersetCard.mp (mem_filter.mp hS2).1).1 hz2)
        have ha_lt := (splitPts_lt_b hm hp ⟨m - 2, by omega⟩).1
        exact Finset.mem_Ico.mpr ⟨by omega, hhi⟩
    · dsimp only [assemble]
      have hdisj_all : Disjoint (univ.biUnion fun q : Fin (m - 1) ↦ insert ((p q).val - 1) (S1 q))
          S2 := by
        rw [Finset.disjoint_biUnion_left]; exact fun q _ ↦ hdisj.2.1 q
      rw [Finset.card_union_of_disjoint hdisj_all,
        Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦ hdisj.1 q₁ q₂ hne)]
      have hq_card : ∀ q : Fin (m - 1), (insert ((p q).val - 1) (S1 q)).card =
          sPart ⟨q.val, by omega⟩ := by
        intro q
        rw [Finset.card_insert_of_notMem (hdisj.2.2 q),
          (mem_powersetCard.mp (mem_filter.mp (hS1 q)).1).2]
        have := hs_pos ⟨q.val, by omega⟩; omega
      have h2_card : S2.card = sPart ⟨m - 1, by omega⟩ :=
        (mem_powersetCard.mp (mem_filter.mp hS2).1).2
      rw [Finset.sum_congr rfl (fun q _ ↦ hq_card q), h2_card, ← hs_sum,
        sum_fin_split m (by omega)]
    · intro z hz
      simp only [assemble, mem_union, mem_biUnion, mem_univ, true_and, mem_insert] at hz
      rcases hz with ⟨q, rfl | hz1⟩ | hz2
      · exact ⟨(p q).isLt.trans_le' (Nat.sub_le _ _), hy_ok q⟩
      · exact (mem_filter.mp (hS1 q)).2 z hz1
      · exact (mem_filter.mp hS2).2 z hz2
  · rintro ⟨p₁, S1, S2⟩ hx1 ⟨p₂, T1, T2⟩ hx2 heq
    simp only [mem_sigma, goodSplits, mem_filter, pieceProd,
      mem_product, Fintype.mem_piFinset] at hx1 hx2
    have hp1 := (splitPtsOK_iff a b p₁).mp (mem_filter.mp hx1.1.1).2
    have hp2 := (splitPtsOK_iff a b p₂).mp (mem_filter.mp hx2.1.1).2
    have hinfo : ∀ (p : Fin (m - 1) → Fin n) (hp : StrictMono (splitPts a b p))
        (U1 : ∀ _q : Fin (m - 1), Finset ℕ) (U2 : Finset ℕ)
        (hU1 : ∀ q, U1 q ∈ goodSubsets y (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
          (sPart ⟨q.val, by omega⟩ - 1))
        (hU2 : U2 ∈ goodSubsets y ((p ⟨m - 2, by omega⟩).val) b (sPart ⟨m - 1, by omega⟩)),
        ∀ q : Fin (m - 1),
          ((assemble ⟨p, U1, U2⟩).filter (· < (p q).val)).card =
            (∑ j : Fin (m - 1) with j.val ≤ q.val, sPart ⟨j.val, by omega⟩) ∧
          ((p q).val - 1) ∈ assemble ⟨p, U1, U2⟩ ∧
          U1 q = (assemble ⟨p, U1, U2⟩).filter (fun z ↦
            splitPts a b p ⟨q.val, by omega⟩ ≤ z ∧ z < (p q).val - 1) ∧
          U2 = (assemble ⟨p, U1, U2⟩).filter (fun z ↦ (p ⟨m - 2, by omega⟩).val ≤ z) := by
      intro p hp U1 U2 hU1 hU2 q
      have hdisj := hdisj_pieces p hp U1 U2
        (fun j ↦ (mem_powersetCard.mp (mem_filter.mp (hU1 j)).1).1)
        (fun z hz ↦ (mem_powersetCard.mp (mem_filter.mp hU2).1).1 hz)
      have hfilt : (assemble ⟨p, U1, U2⟩).filter (· < (p q).val) =
          (univ.filter fun j : Fin (m - 1) ↦ j.val ≤ q.val).biUnion
            (fun j ↦ insert ((p j).val - 1) (U1 j)) := by
        ext z
        simp only [assemble, mem_filter, mem_union, mem_biUnion, mem_univ, true_and, mem_insert]
        constructor
        · rintro ⟨⟨j, hj⟩ | hz2, hlt⟩
          · refine ⟨j, ?_, hj⟩
            by_contra hnot; push Not at hnot
            have hle := hpts_mono hp (q₁ := q) (q₂ := j) (by omega)
            rcases hj with rfl | hz1
            · have := hp (show (⟨j.val, by omega⟩ : Fin (m + 1)) < ⟨j.val + 1, by omega⟩ by
                simp [Fin.lt_def])
              rw [splitPts_succ] at this; omega
            · obtain ⟨hlo, _⟩ := Finset.mem_Ico.mp
                ((mem_powersetCard.mp (mem_filter.mp (hU1 j)).1).1 hz1)
              omega
          · obtain ⟨hlo, _⟩ := Finset.mem_Ico.mp
              ((mem_powersetCard.mp (mem_filter.mp hU2).1).1 hz2)
            have := hpts_last hp q; omega
        · rintro ⟨j, hj_le, hj⟩
          have hlt_q_eq : (p j).val ≤ (p q).val := by
            rw [← splitPts_succ a b p j, ← splitPts_succ a b p q]
            exact hp.monotone (Fin.mk_le_mk.mpr (by omega))
          have hb1 := (splitPts_lt_b hm hp j).2.2
          refine ⟨Or.inl ⟨j, hj⟩, ?_⟩
          rcases hj with rfl | hz1
          · omega
          · obtain ⟨_, hhi⟩ := Finset.mem_Ico.mp
              ((mem_powersetCard.mp (mem_filter.mp (hU1 j)).1).1 hz1)
            omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hfilt, Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hdisj.1 j₁ j₂ hne)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_insert_of_notMem (hdisj.2.2 j),
          (mem_powersetCard.mp (mem_filter.mp (hU1 j)).1).2]
        have := hs_pos ⟨j.val, by omega⟩; omega
      · simp only [assemble, mem_union, mem_biUnion, mem_univ, true_and, mem_insert]
        exact Or.inl ⟨q, Or.inl rfl⟩
      · ext z
        simp only [assemble, mem_filter, mem_union, mem_biUnion, mem_univ, true_and, mem_insert]
        constructor
        · intro hz
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp
            ((mem_powersetCard.mp (mem_filter.mp (hU1 q)).1).1 hz)
          exact ⟨Or.inl ⟨q, Or.inr hz⟩, hlo, hhi⟩
        · rintro ⟨⟨j, rfl | hz1⟩ | hz2, hlo, hhi⟩
          · by_cases heq : j = q
            · subst heq; omega
            · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
              · have := hpts_mono hp hlt; have := (splitPts_lt_b hm hp j).2.2; omega
              · have := hpts_mono hp (q₁ := q) (q₂ := j) hgt
                have hltj := hp (show (⟨j.val, by omega⟩ : Fin (m + 1)) < ⟨j.val + 1, by omega⟩ by
                  simp [Fin.lt_def])
                rw [splitPts_succ] at hltj; omega
          · by_cases heq : j = q
            · subst heq; exact hz1
            · obtain ⟨h1a, h1b⟩ := Finset.mem_Ico.mp
                ((mem_powersetCard.mp (mem_filter.mp (hU1 j)).1).1 hz1)
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
              · have := hpts_mono hp hlt; omega
              · have := hpts_mono hp hgt; omega
          · obtain ⟨hlo2, _⟩ := Finset.mem_Ico.mp
              ((mem_powersetCard.mp (mem_filter.mp hU2).1).1 hz2)
            have := hpts_last hp q; omega
      · ext z
        simp only [assemble, mem_filter, mem_union, mem_biUnion, mem_univ, true_and, mem_insert]
        constructor
        · intro hz
          obtain ⟨hlo, _⟩ := Finset.mem_Ico.mp ((mem_powersetCard.mp (mem_filter.mp hU2).1).1 hz)
          exact ⟨Or.inr hz, hlo⟩
        · rintro ⟨⟨j, rfl | hz1⟩ | hz2, hlo⟩
          · have := hpts_last hp j; have := (splitPts_lt_b hm hp j).2.2; omega
          · obtain ⟨_, hhi⟩ := Finset.mem_Ico.mp
              ((mem_powersetCard.mp (mem_filter.mp (hU1 j)).1).1 hz1)
            have := hpts_last hp j; omega
          · exact hz2
    have h1 := hinfo p₁ hp1 S1 S2 hx1.2.1 hx1.2.2
    have h2 := hinfo p₂ hp2 T1 T2 hx2.2.1 hx2.2.2
    have hp_eq : p₁ = p₂ := by
      funext q
      apply Fin.ext
      apply split_threshold_unique (assemble ⟨p₁, S1, S2⟩)
        (splitPts_lt_b hm hp1 q).2.2 (splitPts_lt_b hm hp2 q).2.2
        (h1 q).2.1 (by rw [heq]; exact (h2 q).2.1)
      rw [(h1 q).1, heq, (h2 q).1]
    subst hp_eq
    have hS1_eq : S1 = T1 := by
      funext q; rw [(h1 q).2.2.1, heq, (h2 q).2.2.1]
    have hS2_eq : S2 = T2 := by
      have hq0 : Fin (m - 1) := ⟨0, by omega⟩
      rw [(h1 hq0).2.2.2, heq]
      exact ((h2 hq0).2.2.2).symm
    subst hS1_eq; subst hS2_eq; rfl
  · intro S hS
    have hS' := hS
    unfold goodSubsets at hS'
    rw [mem_filter, mem_powersetCard] at hS'
    rcases hS' with ⟨⟨hS_ico, hS_card⟩, hS_y⟩
    let f : Fin s ↪o ℕ := S.orderEmbOfFin hS_card
    have himg : univ.image f = S := Finset.eq_of_subset_of_card_le
      (fun _ hz ↦ by
        obtain ⟨k, _, rfl⟩ := mem_image.mp hz
        exact Finset.orderEmbOfFin_mem S hS_card k)
      (by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin,
          hS_card])
    let prefSum : ℕ → ℕ := fun k ↦ ∑ j : Fin m with j.val ≤ k, sPart j
    let startSum : ℕ → ℕ := fun k ↦ ∑ j : Fin m with j.val < k, sPart j
    have hpref_add : ∀ q : Fin (m - 1),
        startSum q.val + sPart ⟨q.val, by omega⟩ = prefSum q.val := by
      intro q
      dsimp only [startSum, prefSum]
      have hsplit : (univ.filter fun j : Fin m ↦ j.val ≤ q.val) =
          insert ⟨q.val, by omega⟩ (univ.filter fun j : Fin m ↦ j.val < q.val) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      omega
    have hpref_last : prefSum (m - 2) + sPart ⟨m - 1, by omega⟩ = s := by
      dsimp only [prefSum]
      have hsplit : (univ : Finset (Fin m)) =
          insert ⟨m - 1, by omega⟩ (univ.filter fun j : Fin m ↦ j.val ≤ m - 2) := by
        ext j; simp only [mem_univ, mem_insert, mem_filter, true_and, Fin.ext_iff, true_iff]; omega
      rw [← hs_sum, add_comm]
      conv_rhs => rw [hsplit]
      rw [Finset.sum_insert (by simp only [mem_filter, mem_univ, true_and]; omega)]
    have hpref_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → prefSum k₁ ≤ prefSum k₂ := fun h ↦
      Finset.sum_le_sum_of_subset fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢; omega
    have hpref_lt_s : ∀ q : Fin (m - 1), 1 ≤ prefSum q.val ∧ prefSum q.val < s := by
      intro q
      have h1 : sPart ⟨q.val, by omega⟩ ≤ prefSum q.val := by
        rw [← hpref_add q]; omega
      have h2 := hpref_mono (show q.val ≤ m - 2 by omega)
      have hpos_last := hs_pos ⟨m - 1, by omega⟩
      have hpos_q := hs_pos ⟨q.val, by omega⟩
      omega
    let idx (q : Fin (m - 1)) : Fin s := ⟨prefSum q.val - 1, by
      have := hpref_lt_s q; omega⟩
    have hf_lt_b : ∀ q : Fin (m - 1), f (idx q) + 1 < b := by
      intro q
      have hlt_idx : idx q < ⟨s - 1, by have := hpref_lt_s q; omega⟩ := by
        simp only [Fin.lt_def, idx]
        have := hpref_lt_s q; omega
      have h1 : f (idx q) < f ⟨s - 1, by have := hpref_lt_s q; omega⟩ := f.strictMono hlt_idx
      have hmem : f ⟨s - 1, by have := hpref_lt_s q; omega⟩ ∈ S :=
        Finset.orderEmbOfFin_mem S hS_card _
      have hb_lt := (Finset.mem_Ico.mp (hS_ico hmem)).2
      omega
    let p : Fin (m - 1) → Fin n := fun q ↦ ⟨f (idx q) + 1, by
      have := hf_lt_b q; omega⟩
    have hp_mono : StrictMono (splitPts a b p) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro q
      rcases eq_or_ne q.val 0 with h0 | hpos
      · have hq0 : q = ⟨0, by omega⟩ := Fin.ext h0
        rw [hq0]
        change splitPts a b p ⟨0, Nat.zero_lt_succ m⟩ <
          splitPts a b p ⟨(⟨0, by omega⟩ : Fin (m - 1)).val + 1, by omega⟩
        rw [splitPts_zero, splitPts_succ]
        have hmem : f (idx ⟨0, by omega⟩) ∈ S := Finset.orderEmbOfFin_mem S hS_card _
        have ha_le := (Finset.mem_Ico.mp (hS_ico hmem)).1
        dsimp [p]; omega
      · by_cases hlast : q.val = m - 1
        · have hqm1 : q.castSucc = ⟨(⟨m - 2, by omega⟩ : Fin (m - 1)).val + 1, by omega⟩ :=
            Fin.ext (by simp [hlast]; omega)
          have hqsucc : q.succ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp [hlast]; omega)
          rw [hqm1, hqsucc, splitPts_succ, splitPts_last (by omega)]
          exact hf_lt_b ⟨m - 2, by omega⟩
        · have hqm1 : q.castSucc = ⟨(⟨q.val - 1, by omega⟩ : Fin (m - 1)).val + 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          have hqsucc : q.succ = ⟨(⟨q.val, by omega⟩ : Fin (m - 1)).val + 1, by omega⟩ :=
            Fin.ext (by simp)
          rw [hqm1, hqsucc, splitPts_succ, splitPts_succ]
          dsimp [p]
          have hlt_idx : idx ⟨q.val - 1, by omega⟩ < idx ⟨q.val, by omega⟩ := by
            simp only [Fin.lt_def, idx]
            have hq_pos : 0 < q.val := Nat.pos_of_ne_zero hpos
            have hadd : prefSum (q.val - 1) + sPart ⟨q.val, by omega⟩ = prefSum q.val := by
              have hsp : (univ.filter fun j : Fin m ↦ j.val ≤ q.val) =
                  insert ⟨q.val, by omega⟩ (univ.filter fun j : Fin m ↦ j.val ≤ q.val - 1) := by
                ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
              dsimp only [prefSum]
              rw [hsp, Finset.sum_insert (by
                simp only [mem_filter, mem_univ, true_and, not_le]; omega), add_comm]
            have h1 := hs_pos ⟨q.val, by omega⟩
            have hlt_prev := hpref_lt_s ⟨q.val - 1, by omega⟩
            dsimp only at hlt_prev
            omega
          have := f.strictMono hlt_idx
          omega
    let S1 : ∀ _q : Fin (m - 1), Finset ℕ := fun q ↦
      S.filter fun z ↦ splitPts a b p ⟨q.val, by omega⟩ ≤ z ∧ z < (p q).val - 1
    let S2 : Finset ℕ := S.filter fun z ↦ (p ⟨m - 2, by omega⟩).val ≤ z
    have hp_mem : ∀ q : Fin (m - 1), ((p q).val - 1) ∈ S := fun q ↦ by
      change f (idx q) + 1 - 1 ∈ S
      rw [Nat.add_sub_cancel]
      exact Finset.orderEmbOfFin_mem S hS_card (idx q)
    have hS1_mem : ∀ q : Fin (m - 1),
        S1 q ∈ goodSubsets y (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
          (sPart ⟨q.val, by omega⟩ - 1) := by
      intro q
      unfold goodSubsets
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨fun z hz ↦ Finset.mem_Ico.mpr (mem_filter.mp hz).2, ?_⟩,
        fun z hz ↦ hS_y z (mem_filter.mp hz).1⟩
      have hlt_s : startSum q.val + (sPart ⟨q.val, by omega⟩ - 1) ≤ s := by
        have := hpref_add q; have := hpref_lt_s q; omega
      rw [← Fintype.card_fin (sPart ⟨q.val, by omega⟩ - 1), ← Finset.card_univ]
      refine Eq.symm (Finset.card_bij
        (fun (i : Fin (sPart ⟨q.val, by omega⟩ - 1)) _ ↦ f ⟨startSum q.val + i.val, by
          have := hpref_add q; have := hpref_lt_s q; omega⟩)
        ?_ ?_ ?_)
      · intro i _
        have hk_lt : (⟨startSum q.val + i.val, by
            have := hpref_add q; have := hpref_lt_s q; omega⟩ : Fin s) < idx q := by
          simp only [Fin.lt_def, idx]
          have := hpref_add q; have := hs_pos ⟨q.val, by omega⟩; omega
        have hmem : f ⟨startSum q.val + i.val, by
            have := hpref_add q; have := hpref_lt_s q; omega⟩ ∈ S :=
          Finset.orderEmbOfFin_mem S hS_card _
        refine mem_filter.mpr ⟨hmem, ?_, ?_⟩
        · by_cases hq0 : q.val = 0
          · have hlo := (Finset.mem_Ico.mp (hS_ico hmem)).1
            simpa only [splitPts, hq0, ↓reduceIte] using hlo
          · have hqm1 : splitPts a b p ⟨q.val, by omega⟩ =
                (p ⟨q.val - 1, by omega⟩).val := by
              have := splitPts_succ a b p ⟨q.val - 1, by omega⟩
              simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)] using this
            rw [hqm1]
            dsimp [p]
            have hstart_eq : startSum q.val = prefSum (q.val - 1) := by
              dsimp only [startSum, prefSum]
              congr 1; ext j; simp only [mem_filter, mem_univ, true_and]; omega
            have hlt_prev : idx ⟨q.val - 1, by omega⟩ <
                ⟨startSum q.val + i.val, by
                  have := hpref_add q; have := hpref_lt_s q; omega⟩ := by
              simp only [Fin.lt_def, idx]
              have := hpref_lt_s ⟨q.val - 1, by omega⟩
              dsimp only at this
              omega
            have := f.strictMono hlt_prev
            omega
        · have hlt := f.strictMono hk_lt
          dsimp [p]; omega
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by have hval := congrArg Fin.val (f.injective h); dsimp only at hval; omega)
      · intro z hz
        obtain ⟨hzS, hz_lo, hz_hi⟩ := mem_filter.mp hz
        rw [← himg] at hzS
        obtain ⟨k, _, rfl⟩ := mem_image.mp hzS
        have hk_hi : k.val < (idx q).val := by
          have hlt_f : f k < f (idx q) := by dsimp [p] at hz_hi; omega
          exact f.strictMono.lt_iff_lt.mp hlt_f
        have hk_lo : startSum q.val ≤ k.val := by
          by_cases hq0 : q.val = 0
          · have : startSum 0 = 0 := by simp [startSum]
            rw [hq0, this]; exact Nat.zero_le _
          · have hqm1 : splitPts a b p ⟨q.val, by omega⟩ =
                (p ⟨q.val - 1, by omega⟩).val := by
              have := splitPts_succ a b p ⟨q.val - 1, by omega⟩
              simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)] using this
            rw [hqm1] at hz_lo
            have hlt_f : f (idx ⟨q.val - 1, by omega⟩) < f k := by dsimp [p] at hz_lo; omega
            have hlt_k := f.strictMono.lt_iff_lt.mp hlt_f
            have hstart_eq : startSum q.val = prefSum (q.val - 1) := by
              dsimp only [startSum, prefSum]
              congr 1; ext j; simp only [mem_filter, mem_univ, true_and]; omega
            have := hpref_lt_s ⟨q.val - 1, by omega⟩
            dsimp only at this
            simp only [Fin.lt_def, idx] at hlt_k
            omega
        refine ⟨⟨k.val - startSum q.val, by
          have := hpref_add q; have := hpref_lt_s q
          simp only [idx] at hk_hi; omega⟩, mem_univ _, ?_⟩
        congr 1; ext; dsimp only; omega
    have hS2_mem : S2 ∈ goodSubsets y ((p ⟨m - 2, by omega⟩).val) b
        (sPart ⟨m - 1, by omega⟩) := by
      unfold goodSubsets
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨fun z hz ↦ Finset.mem_Ico.mpr ⟨(mem_filter.mp hz).2,
          (Finset.mem_Ico.mp (hS_ico (mem_filter.mp hz).1)).2⟩, ?_⟩,
        fun z hz ↦ hS_y z (mem_filter.mp hz).1⟩
      rw [← Fintype.card_fin (sPart ⟨m - 1, by omega⟩), ← Finset.card_univ]
      refine Eq.symm (Finset.card_bij
        (fun (i : Fin (sPart ⟨m - 1, by omega⟩)) _ ↦ f ⟨prefSum (m - 2) + i.val, by omega⟩)
        ?_ ?_ ?_)
      · intro i _
        have hmem := Finset.orderEmbOfFin_mem S hS_card ⟨prefSum (m - 2) + i.val, by omega⟩
        refine mem_filter.mpr ⟨hmem, ?_⟩
        have hlt_k : idx ⟨m - 2, by omega⟩ < ⟨prefSum (m - 2) + i.val, by omega⟩ := by
          simp only [Fin.lt_def, idx]
          have := hpref_lt_s ⟨m - 2, by omega⟩
          dsimp only at this
          omega
        have := f.strictMono hlt_k
        dsimp [p]; omega
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by have hval := congrArg Fin.val (f.injective h); dsimp only at hval; omega)
      · intro z hz
        obtain ⟨hzS, hz_lo⟩ := mem_filter.mp hz
        rw [← himg] at hzS
        obtain ⟨k, _, rfl⟩ := mem_image.mp hzS
        have hlt_k : idx ⟨m - 2, by omega⟩ < k := by
          apply f.strictMono.lt_iff_lt.mp
          dsimp [p] at hz_lo; omega
        have := hpref_lt_s ⟨m - 2, by omega⟩
        dsimp only at this
        simp only [Fin.lt_def, idx] at hlt_k
        refine ⟨⟨k.val - prefSum (m - 2), by omega⟩, mem_univ _, ?_⟩
        congr 1; ext; dsimp only; omega
    have hmem_sigma : (⟨p, (S1, S2)⟩ :
        Σ p : Fin (m - 1) → Fin n, (∀ _q : Fin (m - 1), Finset ℕ) × Finset ℕ) ∈
        goodSplits.sigma pieceProd := by
      simp only [mem_sigma, goodSplits, splits, mem_filter, mem_univ, true_and, pieceProd,
        mem_product, Fintype.mem_piFinset]
      refine ⟨⟨(splitPtsOK_iff a b p).mpr hp_mono, fun q ↦ ?_⟩, hS1_mem, hS2_mem⟩
      obtain ⟨_h, hy⟩ := hS_y ((p q).val - 1) (hp_mem q)
      exact hy
    have hsub_ass : assemble ⟨p, (S1, S2)⟩ ⊆ S := by
      intro z hz
      simp only [assemble, mem_union, mem_biUnion, mem_univ, true_and, mem_insert] at hz
      rcases hz with ⟨q, rfl | hz1⟩ | hz2
      · exact hp_mem q
      · exact (mem_filter.mp hz1).1
      · exact (mem_filter.mp hz2).1
    have hcard_ass : (assemble ⟨p, (S1, S2)⟩).card = S.card := by
      have hdisj := hdisj_pieces p hp_mono S1 S2
        (fun q ↦ (mem_powersetCard.mp (mem_filter.mp (hS1_mem q)).1).1)
        (fun z hz ↦ (mem_powersetCard.mp (mem_filter.mp hS2_mem).1).1 hz)
      dsimp only [assemble]
      have hdisj_all : Disjoint (univ.biUnion fun q : Fin (m - 1) ↦ insert ((p q).val - 1) (S1 q))
          S2 := by
        rw [Finset.disjoint_biUnion_left]; exact fun q _ ↦ hdisj.2.1 q
      rw [Finset.card_union_of_disjoint hdisj_all,
        Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦ hdisj.1 q₁ q₂ hne)]
      have hq_card : ∀ q : Fin (m - 1), (insert ((p q).val - 1) (S1 q)).card =
          sPart ⟨q.val, by omega⟩ := by
        intro q
        rw [Finset.card_insert_of_notMem (hdisj.2.2 q),
          (mem_powersetCard.mp (mem_filter.mp (hS1_mem q)).1).2]
        have := hs_pos ⟨q.val, by omega⟩; omega
      have h2_card : S2.card = sPart ⟨m - 1, by omega⟩ :=
        (mem_powersetCard.mp (mem_filter.mp hS2_mem).1).2
      rw [Finset.sum_congr rfl (fun q _ ↦ hq_card q), h2_card, hS_card, ← hs_sum,
        sum_fin_split m (by omega)]
    exact ⟨⟨p, (S1, S2)⟩, hmem_sigma,
      Finset.eq_of_subset_of_card_le hsub_ass hcard_ass.ge⟩

/-! ### Recursive ABP circuit for elementary symmetric polynomials -/

private noncomputable def esymmBlockAux (n L : ℕ) : ℕ → ℕ → ℕ → ℕ → AC0ParityCircuit n
  | 0, a, b, s =>
    if _h : L < 2 ∨ n < b ∨ b - a < s ∨ L < s then
      bigXorCircuit (Fin.elim0 : Fin 0 → AC0ParityCircuit n)
    else
      let P := (Finset.Ico a b).powersetCard s
      bigXorCircuit fun idx : Fin P.card ↦
        let S := ((P.equivFin).symm idx).1
        bigAndCircuit fun i : Fin S.card ↦
          let v := ((S.equivFin).symm i).1
          if hv : v < n then varCircuit ⟨v, hv⟩ else constCircuit n false
  | r' + 1, a, b, s =>
    if _h : L < 2 ∨ n < b ∨ b - a < s ∨ L ^ (r' + 2) < s then
      bigXorCircuit (Fin.elim0 : Fin 0 → AC0ParityCircuit n)
    else if h2 : s ≤ L ^ (r' + 1) then
      esymmBlockAux n L r' a b s
    else
      let B := L ^ (r' + 1)
      let m := (s - 1) / B + 1
      have hm2 : 2 ≤ m := by
        have : 1 ≤ (s - 1) / B := Nat.div_pos (by omega) (Nat.pow_pos (by omega))
        omega
      let sPart : Fin m → ℕ := fun q ↦ if q.val + 1 < m then B else s - (m - 1) * B
      let splits := univ.filter fun p : Fin (m - 1) → Fin n ↦ splitPtsOK a b p = true
      bigXorCircuit fun idx : Fin splits.card ↦
        let p := ((splits.equivFin).symm idx).1
        bigAndCircuit fun k : Fin ((m - 1) + m) ↦
          if hk1 : k.val < m - 1 then
            let q : Fin (m - 1) := ⟨k.val, hk1⟩
            varCircuit ⟨(p q).val - 1, (p q).isLt.trans_le' (Nat.sub_le _ _)⟩
          else if hk2 : k.val < (m - 1) + (m - 1) then
            let q : Fin (m - 1) := ⟨k.val - (m - 1), by omega⟩
            esymmBlockAux n L r' (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
              (sPart ⟨q.val, by omega⟩ - 1)
          else
            esymmBlockAux n L r' ((p ⟨m - 2, by omega⟩).val) b
              (sPart ⟨m - 1, by omega⟩)

private lemma esymmBlockAux_hasParityOutput (n L : ℕ) :
    ∀ (r' a b s : ℕ), HasParityOutput (esymmBlockAux n L r' a b s)
  | 0, a, b, s => by
    dsimp only [esymmBlockAux]
    split_ifs <;> exact bigXorCircuit_hasParityOutput _
  | r' + 1, a, b, s => by
    dsimp only [esymmBlockAux]
    split_ifs
    · exact bigXorCircuit_hasParityOutput _
    · exact esymmBlockAux_hasParityOutput n L r' a b s
    · exact bigXorCircuit_hasParityOutput _

private lemma esymmBlockAux_altDepth_le (n L : ℕ) :
    ∀ (r' a b s : ℕ), (esymmBlockAux n L r' a b s).altDepth ≤ 2 * (r' + 1)
  | 0, a, b, s => by
    dsimp only [esymmBlockAux]
    split_ifs
    · refine (bigXorCircuit_altDepth_le _).trans ?_
      have hsup : (univ.sup fun i : Fin 0 ↦ (Fin.elim0 i : AC0ParityCircuit n).altDepth) = 0 :=
        Finset.sup_empty
      omega
    · refine (bigXorCircuit_altDepth_le _).trans ?_
      have hsup : (univ.sup fun idx : Fin ((Finset.Ico a b).powersetCard s).card ↦
          (bigAndCircuit fun i : Fin (((Finset.Ico a b).powersetCard s).equivFin.symm idx).1.card ↦
            if hv : (((((Finset.Ico a b).powersetCard s).equivFin.symm idx).1).equivFin.symm i).1
                < n
            then varCircuit ⟨_, hv⟩ else constCircuit n false).altDepth) ≤ 1 := by
        refine Finset.sup_le fun idx _ ↦ (bigAndCircuit_altDepth_le _).trans ?_
        have hsup2 : (univ.sup fun i :
            Fin (((Finset.Ico a b).powersetCard s).equivFin.symm idx).1.card ↦
            (if hv : (((((Finset.Ico a b).powersetCard s).equivFin.symm idx).1).equivFin.symm i).1
                < n
            then varCircuit ⟨_, hv⟩ else constCircuit n false).altDepth) ≤ 0 := by
          refine Finset.sup_le fun i _ ↦ ?_
          split_ifs <;> simp
        omega
      omega
  | r' + 1, a, b, s => by
    dsimp only [esymmBlockAux]
    split_ifs with h1 h2
    · refine (bigXorCircuit_altDepth_le _).trans ?_
      have hsup : (univ.sup fun i : Fin 0 ↦ (Fin.elim0 i : AC0ParityCircuit n).altDepth) = 0 :=
        Finset.sup_empty
      omega
    · exact (esymmBlockAux_altDepth_le n L r' a b s).trans (by omega)
    · refine (bigXorCircuit_altDepth_le _).trans ?_
      refine (Nat.add_le_add_right (Finset.sup_le (a := 2 * (r' + 1) + 1) fun idx _ ↦ ?_) 1).trans
        (by omega)
      refine (bigAndCircuit_altDepth_le _).trans ?_
      refine (Nat.add_le_add_right (Finset.sup_le (a := 2 * (r' + 1)) fun k _ ↦ ?_) 1).trans
        (by omega)
      split_ifs <;> first | (simp; done) | exact esymmBlockAux_altDepth_le n L r' _ _ _

private lemma choose_le_pow_self (k s : ℕ) : k.choose s ≤ k ^ s := by
  calc k.choose s ≤ k.descFactorial s := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact Nat.div_le_self _ _
      _ ≤ k ^ s := Nat.descFactorial_le_pow k s

private lemma esymmBlockAux_size_le (n L : ℕ) :
    ∀ (r' a b s : ℕ), (esymmBlockAux n L r' a b s).size ≤ (n + 2) ^ (3 * (r' + 1) * L)
  | 0, a, b, s => by
    dsimp only [esymmBlockAux]
    split_ifs with h
    · rw [bigXorCircuit_size]
      simpa using Nat.one_le_pow (3 * (0 + 1) * L) (n + 2) (by omega)
    · push Not at h
      rcases h with ⟨hL, hb, _hsba, hsL⟩
      rw [bigXorCircuit_size]
      let P := (Finset.Ico a b).powersetCard s
      have hterm : ∀ idx : Fin P.card,
          (bigAndCircuit fun i : Fin ((P.equivFin).symm idx).1.card ↦
            if hv : (((((P.equivFin).symm idx).1).equivFin).symm i).1 < n then
              varCircuit ⟨(((((P.equivFin).symm idx).1).equivFin).symm i).1, hv⟩
            else constCircuit n false).size ≤ n + 1 := by
        intro idx
        rw [bigAndCircuit_size]
        have h0 : (∑ i : Fin ((P.equivFin).symm idx).1.card,
            (if hv : (((((P.equivFin).symm idx).1).equivFin).symm i).1 < n then
              varCircuit ⟨(((((P.equivFin).symm idx).1).equivFin).symm i).1, hv⟩
            else constCircuit n false).size) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp
        rw [h0, zero_add]
        have _hscard : ((P.equivFin).symm idx).1.card = s :=
          (mem_powersetCard.mp ((P.equivFin).symm idx).2).2
        omega
      have hsum : (∑ idx : Fin P.card, _) ≤ P.card * (n + 1) :=
        (Finset.sum_le_sum fun idx _ ↦ hterm idx).trans_eq (by simp)
      have hP : P.card ≤ (n + 2) ^ L := by
        have h1 : P.card = (b - a).choose s := by
          dsimp only [P]; rw [Finset.card_powersetCard, Nat.card_Ico]
        calc P.card = (b - a).choose s := h1
          _ ≤ (b - a) ^ s := choose_le_pow_self _ _
          _ ≤ n ^ s := Nat.pow_le_pow_left (by omega) s
          _ ≤ (n + 2) ^ s := Nat.pow_le_pow_left (by omega) s
          _ ≤ (n + 2) ^ L := Nat.pow_le_pow_right (by omega) hsL
      have hpow2 : (n + 2) ^ L * (n + 1) + 1 ≤ (n + 2) ^ (3 * (0 + 1) * L) := by
        have h1 : (n + 2) ^ L * (n + 1) + 1 ≤ (n + 2) ^ L * (n + 2) := by
          have : 1 ≤ (n + 2) ^ L := Nat.one_le_pow _ _ (by omega)
          nlinarith
        have h2 : (n + 2) ^ L * (n + 2) = (n + 2) ^ (L + 1) := (pow_succ _ _).symm
        have h3 : (n + 2) ^ (L + 1) ≤ (n + 2) ^ (3 * (0 + 1) * L) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hmul : P.card * (n + 1) ≤ (n + 2) ^ L * (n + 1) := Nat.mul_le_mul_right _ hP
      dsimp only [P] at hsum hmul
      omega
  | r' + 1, a, b, s => by
    dsimp only [esymmBlockAux]
    split_ifs with h1 h2
    · rw [bigXorCircuit_size]
      simpa using Nat.one_le_pow (3 * (r' + 1 + 1) * L) (n + 2) (by omega)
    · exact (esymmBlockAux_size_le n L r' a b s).trans
        (Nat.pow_le_pow_right (by omega) (by nlinarith))
    · push Not at h1 h2
      rcases h1 with ⟨hL, _hb, _hsba, _hs_hi⟩
      set B := L ^ (r' + 1)
      set m := (s - 1) / B + 1
      have hB_ge_L : L ≤ B := Nat.le_self_pow (Nat.succ_ne_zero r') L
      have hm_le_L : m ≤ L := by
        have hpow : L ^ (r' + 2) = B * L := by rw [pow_succ]
        have hlt : s - 1 < B * L := by omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      have hm_lt_n : m < n := by omega
      rw [bigXorCircuit_size]
      let splits := univ.filter fun p : Fin (m - 1) → Fin n ↦ splitPtsOK a b p = true
      refine (Nat.add_le_add_right (Finset.sum_le_sum
        (g := fun _ : Fin splits.card ↦ (n + 2) * (n + 2) ^ (3 * (r' + 1) * L))
        fun idx _ ↦ ?_) 1).trans ?_
      · rw [bigAndCircuit_size]
        refine (Nat.add_le_add_right (Finset.sum_le_sum
          (g := fun k : Fin ((m - 1) + m) ↦
            if k.val < m - 1 then 0 else (n + 2) ^ (3 * (r' + 1) * L))
          fun k _ ↦ ?_) 1).trans ?_
        · split_ifs <;> first | (simp; done) | exact esymmBlockAux_size_le n L r' _ _ _
        · have hsum_const : (∑ k : Fin ((m - 1) + m),
              if k.val < m - 1 then 0 else (n + 2) ^ (3 * (r' + 1) * L)) =
              m * (n + 2) ^ (3 * (r' + 1) * L) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
            congr 1
            conv_rhs => rw [← Fintype.card_fin m, ← Finset.card_univ]
            refine Eq.symm (Finset.card_bij (fun i _ ↦ (⟨(m - 1) + i.val, by omega⟩ :
                Fin ((m - 1) + m)))
              (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, by simp⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by
                have := congrArg (Fin.val : Fin ((m - 1) + m) → ℕ) h
                dsimp only at this; omega))
              (fun k hk ↦ ⟨⟨k.val - (m - 1), by
                have := (mem_filter.mp hk).2; omega⟩, mem_univ _,
                Fin.ext (by have := (mem_filter.mp hk).2; simp; omega)⟩))
          have h1_le : 1 ≤ (n + 2) ^ (3 * (r' + 1) * L) := Nat.one_le_pow _ _ (by omega)
          rw [hsum_const]
          calc m * (n + 2) ^ (3 * (r' + 1) * L) + 1
              ≤ m * (n + 2) ^ (3 * (r' + 1) * L) + (n + 2) ^ (3 * (r' + 1) * L) := by omega
            _ = (m + 1) * (n + 2) ^ (3 * (r' + 1) * L) := by ring
            _ ≤ (n + 2) * (n + 2) ^ (3 * (r' + 1) * L) :=
                Nat.mul_le_mul_right _ (by omega)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hsplits_card : splits.card ≤ (n + 2) ^ (L - 1) := by
          calc splits.card ≤ Fintype.card (Fin (m - 1) → Fin n) :=
                (Finset.card_filter_le _ _).trans_eq (by simp)
            _ = n ^ (m - 1) := by simp
            _ ≤ (n + 2) ^ (m - 1) := Nat.pow_le_pow_left (by omega) _
            _ ≤ (n + 2) ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul_splits : splits.card * ((n + 2) * (n + 2) ^ (3 * (r' + 1) * L)) ≤
            (n + 2) ^ (L - 1) * ((n + 2) * (n + 2) ^ (3 * (r' + 1) * L)) :=
          Nat.mul_le_mul_right _ hsplits_card
        have hpow_simp : (n + 2) ^ (L - 1) * ((n + 2) * (n + 2) ^ (3 * (r' + 1) * L)) =
            (n + 2) ^ (3 * (r' + 1) * L + L) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hfinal : (n + 2) ^ (3 * (r' + 1) * L + L) + 1 ≤
            (n + 2) ^ (3 * (r' + 1 + 1) * L) := by
          have h1 : (n + 2) ^ (3 * (r' + 1) * L + L) + 1 ≤
              (n + 2) ^ (3 * (r' + 1) * L + L) * (n + 2) := by
            have : 1 ≤ (n + 2) ^ (3 * (r' + 1) * L + L) := Nat.one_le_pow _ _ (by omega)
            nlinarith
          have h2 : (n + 2) ^ (3 * (r' + 1) * L + L) * (n + 2) =
              (n + 2) ^ (3 * (r' + 1) * L + L + 1) := (pow_succ _ _).symm
          have h3 : (n + 2) ^ (3 * (r' + 1) * L + L + 1) ≤
              (n + 2) ^ (3 * (r' + 1 + 1) * L) :=
            Nat.pow_le_pow_right (by omega) (by nlinarith)
          omega
        omega

private lemma prod_mod_two_ne_zero_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, f i) % 2 ≠ 0 ↔ ∀ i ∈ s, f i % 2 ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod]
    have _ha2 := Nat.mod_lt (f a) (by decide : 0 < 2)
    have _hs2 := Nat.mod_lt (∏ i ∈ s, f i) (by decide : 0 < 2)
    rcases Nat.mod_two_eq_zero_or_one (f a) with h0 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (∏ i ∈ s, f i) with g0 | g1 <;>
      simp_all

private lemma esymmBlockAux_eval {n L : ℕ} (hL : 2 ≤ L) :
    ∀ (r' a b s : ℕ) (_hb : b ≤ n) (_hs : s ≤ L ^ (r' + 1)) (y : BitString n),
      (esymmBlockAux n L r' a b s).eval y = decide ((goodSubsets y a b s).card % 2 ≠ 0)
  | 0, a, b, s, hb, hs, y => by
    dsimp only [esymmBlockAux]
    have _hnotL : ¬ L < 2 := by omega
    have _hnotb : ¬ n < b := by omega
    have hnots : ¬ L < s := by simpa using hs
    split_ifs with h
    · have hlt : b - a < s := by omega
      rw [bigXorCircuit_eval, goodSubsets_card_eq_zero_of_lt y hlt]
      simp
    · push Not at h
      rw [bigXorCircuit_eval]
      congr 1
      have heval : ∀ (S : (Finset.Ico a b).powersetCard s),
          (bigAndCircuit fun i : Fin S.1.card ↦
            if hv : ((S.1.equivFin).symm i).1 < n then varCircuit ⟨_, hv⟩
            else constCircuit n false).eval y = true ↔
          ∀ v ∈ S.1, ∃ h : v < n, y ⟨v, h⟩ = true := by
        intro S
        rw [bigAndCircuit_eval, decide_eq_true_eq]
        constructor
        · intro hall v hv
          have hi := hall (S.1.equivFin ⟨v, hv⟩)
          rw [Equiv.symm_apply_apply] at hi
          dsimp only at hi
          split_ifs at hi with hvn
          · exact ⟨hvn, by simpa [varCircuit_eval] using hi⟩
          · simp [constCircuit_eval] at hi
        · intro hall i
          obtain ⟨hvn, hy⟩ := hall ((S.1.equivFin).symm i).1 ((S.1.equivFin).symm i).2
          split_ifs
          rw [varCircuit_eval]
          exact hy
      congr 2
      refine Finset.card_bij
        (fun idx _ ↦ (((Finset.Ico a b).powersetCard s).equivFin.symm idx).1) ?_ ?_ ?_
      · intro idx hidx
        rw [mem_filter] at hidx
        exact mem_filter.mpr ⟨(((Finset.Ico a b).powersetCard s).equivFin.symm idx).2,
          (heval _).mp hidx.2⟩
      · intro i₁ _ i₂ _ h
        exact (((Finset.Ico a b).powersetCard s).equivFin.symm).injective (Subtype.ext h)
      · intro S hS
        unfold goodSubsets at hS
        rw [mem_filter] at hS
        let P := (Finset.Ico a b).powersetCard s
        refine ⟨P.equivFin ⟨S, hS.1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [P]⟩
        exact (heval (P.equivFin.symm (P.equivFin ⟨S, hS.1⟩))).mpr (by simpa [P] using hS.2)
  | r' + 1, a, b, s, hb, hs, y => by
    dsimp only [esymmBlockAux]
    have _hnotL : ¬ L < 2 := by omega
    have _hnotb : ¬ n < b := by omega
    have hnots : ¬ L ^ (r' + 2) < s := by
      have : L ^ (r' + 2) = L ^ (r' + 1 + 1) := rfl
      omega
    split_ifs with h1 h2
    · have hlt : b - a < s := by omega
      rw [bigXorCircuit_eval, goodSubsets_card_eq_zero_of_lt y hlt]
      simp
    · exact esymmBlockAux_eval hL r' a b s hb h2 y
    · push Not at h1 h2
      set B := L ^ (r' + 1)
      set m := (s - 1) / B + 1
      let sPart : Fin m → ℕ := fun q ↦ if q.val + 1 < m then B else s - (m - 1) * B
      have hm2 : 2 ≤ m := by
        have : 1 ≤ (s - 1) / B := Nat.div_pos (by omega) (Nat.pow_pos (by omega))
        omega
      have hs_pos : ∀ q : Fin m, 1 ≤ sPart q := by
        intro q; dsimp only [sPart]; split_ifs
        · exact Nat.one_le_pow _ _ (by omega)
        · have hdiv : (m - 1) * B ≤ s - 1 := by
            have := Nat.mul_div_le (s - 1) B
            have hm1 : m - 1 = (s - 1) / B := by dsimp [m]
            rw [hm1, Nat.mul_comm]
            exact this
          omega
      have hs_le_B : ∀ q : Fin m, sPart q ≤ B := by
        intro q; dsimp only [sPart]; split_ifs
        · exact le_rfl
        · have hlt : s - 1 < B * m := Nat.lt_mul_div_succ (s - 1) (Nat.pow_pos (by omega))
          have hm_mul : m * B = (m - 1) * B + B := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          rw [Nat.mul_comm B m] at hlt
          omega
      have hs_sum : ∑ q : Fin m, sPart q = s := by
        rw [sum_fin_split m (by omega)]
        have hleft : (∑ q : Fin (m - 1), sPart ⟨q.val, by omega⟩) = (m - 1) * B := by
          have hall : ∀ q : Fin (m - 1), sPart ⟨q.val, by omega⟩ = B := fun q ↦ by
            dsimp only [sPart]; split_ifs with h <;> first | rfl | omega
          rw [Finset.sum_congr rfl (fun q _ ↦ hall q), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        have hright : sPart ⟨m - 1, by omega⟩ = s - (m - 1) * B := by
          dsimp only [sPart]; split_ifs <;> omega
        have hdiv : (m - 1) * B ≤ s := by
          have := Nat.mul_div_le (s - 1) B
          have hm1 : m - 1 = (s - 1) / B := by dsimp [m]
          rw [hm1, Nat.mul_comm]
          omega
        rw [hleft, hright]; omega
      let splits := univ.filter fun p : Fin (m - 1) → Fin n ↦ splitPtsOK a b p = true
      have heval_term : ∀ p ∈ splits,
          (bigAndCircuit fun k : Fin ((m - 1) + m) ↦
            if hk1 : k.val < m - 1 then
              let q : Fin (m - 1) := ⟨k.val, hk1⟩
              varCircuit ⟨(p q).val - 1, (p q).isLt.trans_le' (Nat.sub_le _ _)⟩
            else if hk2 : k.val < (m - 1) + (m - 1) then
              let q : Fin (m - 1) := ⟨k.val - (m - 1), by omega⟩
              esymmBlockAux n L r' (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
                (sPart ⟨q.val, by omega⟩ - 1)
            else
              esymmBlockAux n L r' ((p ⟨m - 2, by omega⟩).val) b
                (sPart ⟨m - 1, by omega⟩)).eval y = true ↔
          (∀ q : Fin (m - 1),
            y ⟨(p q).val - 1, (p q).isLt.trans_le' (Nat.sub_le _ _)⟩ = true) ∧
          (∀ q : Fin (m - 1), (goodSubsets y (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
            (sPart ⟨q.val, by omega⟩ - 1)).card % 2 ≠ 0) ∧
          (goodSubsets y ((p ⟨m - 2, by omega⟩).val) b (sPart ⟨m - 1, by omega⟩)).card % 2 ≠ 0 := by
        intro p hp
        have _hp_mono := (splitPtsOK_iff a b p).mp (mem_filter.mp hp).2
        rw [bigAndCircuit_eval, decide_eq_true_eq]
        constructor
        · intro hall
          refine ⟨fun q ↦ ?_, fun q ↦ ?_, ?_⟩
          · have hk := hall ⟨q.val, by omega⟩
            simp only [q.isLt, ↓reduceDIte, varCircuit_eval] at hk
            exact hk
          · have hk := hall ⟨(m - 1) + q.val, by omega⟩
            have hnot1 : ¬ (m - 1) + q.val < m - 1 := by omega
            have hlt2 : (m - 1) + q.val < (m - 1) + (m - 1) := by omega
            simp only [hnot1, ↓reduceDIte, hlt2] at hk
            have hb_q : (p ⟨(m - 1) + q.val - (m - 1), by omega⟩).val - 1 ≤ n :=
              (p _).isLt.le.trans' (Nat.sub_le _ _)
            have hs_q : sPart ⟨(m - 1) + q.val - (m - 1), by omega⟩ - 1 ≤ B :=
              (Nat.sub_le _ _).trans (hs_le_B _)
            rw [esymmBlockAux_eval hL r' _ _ _ hb_q hs_q y, decide_eq_true_eq] at hk
            simpa only [Nat.add_sub_cancel_left] using hk
          · have hk := hall ⟨(m - 1) + (m - 1), by omega⟩
            have hnot1 : ¬ (m - 1) + (m - 1) < m - 1 := by omega
            have hnot2 : ¬ (m - 1) + (m - 1) < (m - 1) + (m - 1) := by omega
            simp only [hnot1, ↓reduceDIte, hnot2] at hk
            rw [esymmBlockAux_eval hL r' _ _ _ hb (hs_le_B _) y, decide_eq_true_eq] at hk
            exact hk
        · rintro ⟨hy_ok, hleft_ok, hright_ok⟩ k
          split_ifs with hk1 hk2
          · simpa [varCircuit_eval] using hy_ok ⟨k.val, hk1⟩
          · let q : Fin (m - 1) := ⟨k.val - (m - 1), by omega⟩
            have hb_q : (p q).val - 1 ≤ n := (p q).isLt.le.trans' (Nat.sub_le _ _)
            have hs_q : sPart ⟨q.val, by omega⟩ - 1 ≤ B :=
              (Nat.sub_le _ _).trans (hs_le_B ⟨q.val, by omega⟩)
            rw [esymmBlockAux_eval hL r' _ _ _ hb_q hs_q y, decide_eq_true_eq]
            exact hleft_ok q
          · rw [esymmBlockAux_eval hL r' _ _ _ hb (hs_le_B _) y, decide_eq_true_eq]
            exact hright_ok
      rw [bigXorCircuit_eval, split_goodSubsets_card hm2 hb sPart hs_pos hs_sum y]
      congr 1
      rw [Finset.sum_nat_mod]
      have hterm_mod : ∀ p ∈ splits,
          (if ∀ q : Fin (m - 1), y ⟨(p q).val - 1, (p q).isLt.trans_le' (Nat.sub_le _ _)⟩ = true
           then (∏ q : Fin (m - 1),
              (goodSubsets y (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
                (sPart ⟨q.val, by omega⟩ - 1)).card) *
              (goodSubsets y ((p ⟨m - 2, by omega⟩).val) b
                (sPart ⟨m - 1, by omega⟩)).card
           else 0) % 2 =
          if (∀ q : Fin (m - 1), y ⟨(p q).val - 1, (p q).isLt.trans_le' (Nat.sub_le _ _)⟩ = true) ∧
             (∀ q : Fin (m - 1), (goodSubsets y (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
                (sPart ⟨q.val, by omega⟩ - 1)).card % 2 ≠ 0) ∧
             (goodSubsets y ((p ⟨m - 2, by omega⟩).val) b
                (sPart ⟨m - 1, by omega⟩)).card % 2 ≠ 0
          then 1 else 0 := by
        intro p _
        by_cases hy_ok : ∀ q : Fin (m - 1),
            y ⟨(p q).val - 1, (p q).isLt.trans_le' (Nat.sub_le _ _)⟩ = true
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy_ok h), Nat.mul_mod]
          set Pprod := ∏ q : Fin (m - 1), (goodSubsets y (splitPts a b p ⟨q.val, by omega⟩)
            ((p q).val - 1) (sPart ⟨q.val, by omega⟩ - 1)).card
          have hprod : Pprod % 2 ≠ 0 ↔ ∀ q ∈ (univ : Finset (Fin (m - 1))),
              (goodSubsets y (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
                (sPart ⟨q.val, by omega⟩ - 1)).card % 2 ≠ 0 :=
            prod_mod_two_ne_zero_iff univ _
          have h1 := Nat.mod_lt Pprod (by decide : 0 < 2)
          have h2 := Nat.mod_lt (goodSubsets y ((p ⟨m - 2, by omega⟩).val) b
            (sPart ⟨m - 1, by omega⟩)).card (by decide : 0 < 2)
          by_cases hL_ok : ∀ q : Fin (m - 1),
              (goodSubsets y (splitPts a b p ⟨q.val, by omega⟩) ((p q).val - 1)
                (sPart ⟨q.val, by omega⟩ - 1)).card % 2 ≠ 0
          · have hpm1 : Pprod % 2 = 1 := by
              have := hprod.mpr (fun q _ ↦ hL_ok q); omega
            by_cases hR_ok : (goodSubsets y ((p ⟨m - 2, by omega⟩).val) b
                (sPart ⟨m - 1, by omega⟩)).card % 2 ≠ 0
            · have hrm1 : (goodSubsets y ((p ⟨m - 2, by omega⟩).val) b
                  (sPart ⟨m - 1, by omega⟩)).card % 2 = 1 := by omega
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy_ok, hL_ok, hR_ok⟩ h), hpm1, hrm1]
            · have hrm0 : (goodSubsets y ((p ⟨m - 2, by omega⟩).val) b
                  (sPart ⟨m - 1, by omega⟩)).card % 2 = 0 := by omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2 hR_ok), hpm1, hrm0]
          · have hpm0 : Pprod % 2 = 0 := by
              have : ¬ Pprod % 2 ≠ 0 := by
                rw [hprod]; push Not at hL_ok ⊢
                obtain ⟨q, hq⟩ := hL_ok
                exact ⟨q, mem_univ _, hq⟩
              omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hL_ok), hpm0]
            simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy_ok),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hy_ok)]
      rw [Finset.sum_congr rfl hterm_mod, Finset.sum_boole, Nat.cast_id]
      congr 2
      refine Finset.card_bij (fun idx _ ↦ ((splits.equivFin).symm idx).1) ?_ ?_ ?_
      · intro idx hidx
        rw [mem_filter] at hidx ⊢
        exact ⟨((splits.equivFin).symm idx).2,
          (heval_term _ ((splits.equivFin).symm idx).2).mp (by convert hidx.2)⟩
      · intro i₁ _ i₂ _ h; exact (splits.equivFin).symm.injective (Subtype.ext h)
      · intro p hp
        rw [mem_filter] at hp
        refine ⟨splits.equivFin ⟨p, hp.1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        have h1 := (heval_term p hp.1).mpr hp.2
        dsimp only [splits, sPart, m, B] at h1 ⊢
        simpa only [Equiv.symm_apply_apply] using h1

/-- **ABP divide-and-conquer for elementary symmetric polynomials** (Section 2.1):
for every `r ≥ 1` and `t, n : ℕ`, the `t`-th elementary symmetric polynomial over $\mathbb{F}_2$
is computed by an `AC⁰[⊕]` circuit of even depth `≤ 2 * r`, with a Parity output gate, and of
size `≤ (n + 2) ^ (9 * r * (t + 1) ^ (1 / r))`. -/
theorem abp_esymm_circuit (n r t : ℕ) (hr : 1 ≤ r) :
    ∃ circ : AC0ParityCircuit n,
      HasParityOutput circ ∧
      circ.altDepth ≤ 2 * r ∧
      (circ.size : ℝ) ≤ ((n : ℝ) + 2) ^ (9 * (r : ℝ) * ((t : ℝ) + 1) ^ ((1 : ℝ) / (r : ℝ))) ∧
      ∀ x : BitString n,
        circ.eval x = decide (evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2) t) x ≠ 0) := by
  set r' := r - 1
  have hr_eq : r = r' + 1 := by omega
  set α : ℝ := ((t : ℝ) + 1) ^ ((1 : ℝ) / (r : ℝ))
  have hα_ge1 : 1 ≤ α := Real.one_le_rpow (by linarith) (by positivity)
  set L : ℕ := max 2 (Nat.ceil α)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_ge_α : α ≤ (L : ℝ) :=
    (Nat.le_ceil α).trans (by exact_mod_cast le_max_right 2 (Nat.ceil α))
  have ht_le_Lr : t ≤ L ^ r := by
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hpow := Real.rpow_le_rpow (by linarith) hL_ge_α hrpos.le
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hrpos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    have : (t : ℝ) ≤ (L ^ r : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hL_le_3α : (L : ℝ) ≤ 3 * α := by
    have hceil : (Nat.ceil α : ℝ) ≤ α + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (2 : ℝ) ≤ 3 * α := by linarith
    have h3 : (Nat.ceil α : ℝ) ≤ 3 * α := by linarith
    have hcast : (L : ℝ) = max (2 : ℝ) (Nat.ceil α : ℝ) := by dsimp [L]; push_cast; rfl
    rw [hcast]; exact max_le h2 h3
  refine ⟨esymmBlockAux n L r' 0 n t, esymmBlockAux_hasParityOutput n L r' 0 n t, ?_, ?_, ?_⟩
  · simpa [← hr_eq] using esymmBlockAux_altDepth_le n L r' 0 n t
  · have hsz := esymmBlockAux_size_le n L r' 0 n t
    have hszR : ((esymmBlockAux n L r' 0 n t).size : ℝ) ≤ ((n : ℝ) + 2) ^ (3 * r * L) := by
      rw [← hr_eq] at hsz
      exact_mod_cast hsz
    rw [← Real.rpow_natCast] at hszR
    refine hszR.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    have _hmul : (3 * r * L : ℕ) = 3 * (r : ℝ) * (L : ℝ) := by push_cast; ring
    have hcast : ((3 * r * L : ℕ) : ℝ) = 3 * (r : ℝ) * (L : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith
  · intro x
    rw [esymmBlockAux_eval hL2 r' 0 n t le_rfl (by simpa [← hr_eq] using ht_le_Lr) x,
      goodSubsets_zero_n_card]
    congr 1
    rw [← evalCube_eq_evalBitString, Computability.evalCube_esymm,
      BooleanCircuit.hammingWeight_def, ← Cslib.BitString.weight]
    have h2 : ((weight x).choose t : ZMod 2) = (((weight x).choose t % 2 : ℕ) : ZMod 2) := by
      rw [ZMod.natCast_eq_natCast_iff]; exact (Nat.mod_modEq _ 2).symm
    rw [h2]
    rcases Nat.mod_two_eq_zero_or_one ((weight x).choose t) with h | h <;> simp [h]

/-! ### Algebraic construction for $D_{i,j}$ -/

/-- **Algebraic construction for $D_{i,j}$** (Section 2.1): for every `d' ≥ 3`, there exists a
constant `C_alg > 0` such that for all `n` and `0 ≤ i, j ≤ n` with `i ≠ j`, there is an
`AC⁰[⊕]` circuit of depth at most `d'` separating weights `i` and `j` of size
`≤ (n + 2) ^ (C_alg * (|i - j| ^ (2 / (d' - 1)) + 1))`. -/
theorem algebraic_D_ij (d' : ℕ) (hd' : 3 ≤ d') :
    ∃ C_alg : ℝ, 0 < C_alg ∧ ∀ (n i j : ℕ),
      i ≤ n → j ≤ n → i ≠ j →
      ∃ circ : AC0ParityCircuit n,
        circ.altDepth ≤ d' ∧
        SeparatesWeights n i j circ.eval ∧
        (circ.size : ℝ) ≤ ((n : ℝ) + 2) ^ (C_alg *
          ((Int.natAbs ((i : ℤ) - j) : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1)) + 1)) := by
  set r : ℕ := d' / 2
  have hr1 : 1 ≤ r := by omega
  have _h2r_le : 2 * r ≤ d' := by omega
  have hd'_sub : (d' : ℝ) - 1 ≤ 2 * (r : ℝ) := by
    have hnat : d' ≤ 2 * r + 1 := by omega
    have hr_real : (d' : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hd'1_pos : (0 : ℝ) < (d' : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d' := by exact_mod_cast hd'
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hinv_le : (1 : ℝ) / (r : ℝ) ≤ (2 : ℝ) / ((d' : ℝ) - 1) := by
    rw [div_le_div_iff₀ hr_pos hd'1_pos]
    linarith
  refine ⟨18 * (r : ℝ) + 2, by positivity, ?_⟩
  intro n i j hi hn_j hne
  set k : ℕ := min i j
  set d : ℕ := Int.natAbs ((i : ℤ) - j)
  have hd1 : 1 ≤ d := by omega
  have hkd_le : k + d ≤ n := by omega
  set ℓ : ℕ := d + 1
  have _hℓ2 : 2 ≤ ℓ := by omega
  have hn1 : 1 ≤ n := by omega
  let c : Fin ℓ → ℤ := fun t ↦
    if j < i then (if t.val = d then 1 else 0)
    else (if t.val = 0 then 1 else 0)
  obtain ⟨Q, a, _, hQ_eq, hQ_eval⟩ := lemma5 n k ℓ c
  let ts : Finset (Fin ℓ) := univ.filter fun t : Fin ℓ ↦ (a t : ZMod 2) = 1
  have hcirc_t : ∀ t : Fin ts.card, ∃ C : AC0ParityCircuit n,
      HasParityOutput C ∧ C.altDepth ≤ 2 * r ∧
      (C.size : ℝ) ≤ ((n : ℝ) + 2) ^ (9 * (r : ℝ) *
        ((((ts.equivFin).symm t).1.val : ℝ) + 1) ^ ((1 : ℝ) / (r : ℝ))) ∧
      ∀ x : BitString n,
        C.eval x = decide (evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2)
          ((ts.equivFin).symm t).1.val) x ≠ 0) :=
    fun t ↦ abp_esymm_circuit n r ((ts.equivFin).symm t).1.val hr1
  let Cs : Fin ts.card → AC0ParityCircuit n := fun t ↦ (hcirc_t t).choose
  have hCs_xor : ∀ t : Fin ts.card, HasParityOutput (Cs t) := fun t ↦ (hcirc_t t).choose_spec.1
  let circ : AC0ParityCircuit n := bigXorCollapse Cs hCs_xor
  refine ⟨circ, ?_, ?_, ?_⟩
  · refine (bigXorCollapse_altDepth_le Cs hCs_xor).trans ?_
    have hsup : (univ.sup fun t ↦ (Cs t).altDepth) ≤ 2 * r :=
      Finset.sup_le fun t _ ↦ (hcirc_t t).choose_spec.2.1
    omega
  · have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    have heval_Q : ∀ x : BitString n,
        ((evalBitString Q x : ℤ) : ZMod 2) =
          ((univ.filter fun t : Fin ts.card ↦ (Cs t).eval x = true).card : ZMod 2) := by
      intro x
      have h1 : ((evalBitString Q x : ℤ) : ZMod 2) =
          ∑ t : Fin ℓ, (a t : ZMod 2) *
            evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2) t.val) x := by
        rw [hQ_eq, evalBitString_sum]
        push_cast
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [evalBitString_mul, evalBitString_C]
        push_cast
        congr 1
        rw [← evalCube_eq_evalBitString, ← evalCube_eq_evalBitString,
          Computability.evalCube_esymm, Computability.evalCube_esymm]
        push_cast; rfl
      have h2 : ∑ t : Fin ℓ, (a t : ZMod 2) *
            evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2) t.val) x =
          ∑ t ∈ ts, evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2) t.val) x := by
        dsimp only [ts]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rcases hz2 (a t : ZMod 2) with h | h <;> simp [h]
      have h3 : (∑ t ∈ ts, evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2) t.val) x) =
          ((ts.filter fun t : Fin ℓ ↦
            evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2) t.val) x ≠ 0).card : ZMod 2) := by
        have hterm : ∀ t ∈ ts,
            evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2) t.val) x =
              if evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2) t.val) x ≠ 0 then 1 else 0 := by
          intro t _
          rcases hz2 (evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2) t.val) x) with h | h <;>
            simp [h]
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      have hcard_eq : (ts.filter fun t : Fin ℓ ↦
            evalBitString (MvPolynomial.esymm (Fin n) (ZMod 2) t.val) x ≠ 0).card =
          (univ.filter fun t : Fin ts.card ↦ (Cs t).eval x = true).card := by
        refine Eq.symm (Finset.card_bij (fun idx _ ↦ ((ts.equivFin).symm idx).1) ?_ ?_ ?_)
        · intro idx hidx
          rw [mem_filter] at hidx ⊢
          have hev := (hcirc_t idx).choose_spec.2.2.2 x
          change (Cs idx).eval x = _ at hev
          rw [hev, decide_eq_true_eq] at hidx
          exact ⟨((ts.equivFin).symm idx).2, hidx.2⟩
        · intro i₁ _ i₂ _ h; exact (ts.equivFin).symm.injective (Subtype.ext h)
        · intro t ht
          rw [mem_filter] at ht
          refine ⟨ts.equivFin ⟨t, ht.1⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
          have hev := (hcirc_t (ts.equivFin ⟨t, ht.1⟩)).choose_spec.2.2.2 x
          change (Cs _).eval x = _ at hev
          rw [hev, decide_eq_true_eq]
          simpa using ht.2
      rw [h1, h2, h3, hcard_eq]
    have hcirc_eval : ∀ x : BitString n,
        circ.eval x = decide (((evalBitString Q x : ℤ) : ZMod 2) = 1) := by
      intro x
      dsimp only [circ]
      rw [bigXorCollapse_eval, heval_Q x]
      set m := (univ.filter fun t : Fin ts.card ↦ (Cs t).eval x = true).card
      have hm2 : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
        rw [ZMod.natCast_eq_natCast_iff]; exact (Nat.mod_modEq m 2).symm
      rw [hm2]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    constructor
    · intro x hx
      rw [hcirc_eval x, decide_eq_true_eq]
      by_cases hij : j < i
      · have hwi : weight x = k + d := by omega
        have hq := hQ_eval x ⟨d, by omega⟩ hwi
        simp only [c, hij, ↓reduceIte] at hq
        rw [hq]; decide
      · have hwi : weight x = k + 0 := by omega
        have hq := hQ_eval x ⟨0, by omega⟩ hwi
        simp only [c, hij, ↓reduceIte] at hq
        rw [hq]; decide
    · intro x hx
      rw [hcirc_eval x, decide_eq_false_iff_not]
      by_cases hij : j < i
      · have hwj : weight x = k + 0 := by omega
        have hq := hQ_eval x ⟨0, by omega⟩ hwj
        have hd0 : (0 : ℕ) ≠ d := by omega
        simp only [c, hij, ↓reduceIte, hd0] at hq
        rw [hq]; decide
      · have hwj : weight x = k + d := by omega
        have hq := hQ_eval x ⟨d, by omega⟩ hwj
        have hd0 : d ≠ 0 := by omega
        simp only [c, hij, ↓reduceIte, hd0] at hq
        rw [hq]; decide
  · dsimp only [circ]
    rw [bigXorCollapse_size]
    have _hn2_ge2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hpow_d : ((d : ℝ) + 1) ^ ((1 : ℝ) / (r : ℝ)) ≤
        (2 : ℝ) * (d : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1)) := by
      have hd1_le : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
      have h1 : ((d : ℝ) + 1) ^ ((1 : ℝ) / (r : ℝ)) ≤ (2 * (d : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hd1_le (by positivity)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
      have h2_le : (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ 2 := by
        have hexp : (1 : ℝ) / (r : ℝ) ≤ 1 := by
          rw [div_le_one hr_pos]; exact_mod_cast hr1
        calc (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 2 := Real.rpow_one 2
      have hd_le : (d : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (d : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1)) :=
        Real.rpow_le_rpow_of_exponent_le hd_ge1 hinv_le
      calc ((d : ℝ) + 1) ^ ((1 : ℝ) / (r : ℝ))
          ≤ (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := h1
        _ ≤ 2 * (d : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1)) :=
            mul_le_mul h2_le hd_le (by positivity) (by positivity)
    have hterm : ∀ t : Fin ts.card, ((Cs t).size : ℝ) ≤
        ((n : ℝ) + 2) ^ (18 * (r : ℝ) * (d : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1))) := by
      intro t
      have hsz := (hcirc_t t).choose_spec.2.2.1
      change ((Cs t).size : ℝ) ≤ _ at hsz
      refine hsz.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
      have hidx_le : (((ts.equivFin).symm t).1.val : ℝ) + 1 ≤ (d : ℝ) + 1 := by
        have := ((ts.equivFin).symm t).1.isLt
        have : (((ts.equivFin).symm t).1.val : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ this
        linarith
      have hpow_idx : ((((ts.equivFin).symm t).1.val : ℝ) + 1) ^ ((1 : ℝ) / (r : ℝ)) ≤
          ((d : ℝ) + 1) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hidx_le (by positivity)
      have _h2 := hpow_idx.trans hpow_d
      nlinarith
    have hts_card : (ts.card : ℝ) ≤ (n : ℝ) + 2 := by
      have : ts.card ≤ ℓ := (Finset.card_filter_le _ _).trans_eq (by simp)
      have : (ts.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast this
      have hdn : (d : ℝ) ≤ n := by exact_mod_cast (by omega : d ≤ n)
      have hℓ_eq : (ℓ : ℝ) = (d : ℝ) + 1 := by dsimp [ℓ]; push_cast; ring
      linarith
    set M : ℝ := ((n : ℝ) + 2) ^ (18 * (r : ℝ) * (d : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1)))
    have hM_ge1 : 1 ≤ M := Real.one_le_rpow (by linarith) (by positivity)
    have hsumR : (∑ t : Fin ts.card, ((Cs t).size : ℝ)) + 1 ≤ ((n : ℝ) + 2) ^ (2 : ℕ) * M := by
      have h1 : (∑ t : Fin ts.card, ((Cs t).size : ℝ)) ≤ (ts.card : ℝ) * M :=
        (Finset.sum_le_sum fun t _ ↦ hterm t).trans_eq (by simp)
      have h2 : (ts.card : ℝ) * M ≤ ((n : ℝ) + 2) * M :=
        mul_le_mul_of_nonneg_right hts_card (by positivity)
      have h3 : ((n : ℝ) + 2) * M + 1 ≤ 2 * (((n : ℝ) + 2) * M) := by nlinarith
      have h4 : 2 * (((n : ℝ) + 2) * M) ≤ ((n : ℝ) + 2) ^ (2 : ℕ) * M := by nlinarith
      linarith
    have hcast_sz : (((∑ t : Fin ts.card, (Cs t).size) + 1 : ℕ) : ℝ) =
        (∑ t : Fin ts.card, ((Cs t).size : ℝ)) + 1 := by push_cast; ring
    rw [hcast_sz]
    refine hsumR.trans ?_
    have hpow2 : ((n : ℝ) + 2) ^ (2 : ℕ) * M =
        ((n : ℝ) + 2) ^ (2 + 18 * (r : ℝ) * (d : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
      norm_num
    rw [hpow2]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hdpow_nn : 0 ≤ (d : ℝ) ^ ((2 : ℝ) / ((d' : ℝ) - 1)) := by positivity
    nlinarith

end Papers.lipics_ccc_2019_23
