module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Glass, Joshua Wagner, "Arithmetical
   Structures on Paths With a Doubled Edge", arXiv:1903.01398 (v1),
   https://arxiv.org/abs/1903.01398.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_1903_01398.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Finiteness and Arm-Smoothing Operations on Doubled-Edge Paths

Formalization of multigraph arithmetical-structure finiteness (via
`Matrix.finite_isArithmeticalStructure`) and the arm-smoothing operations, ancestor relation,
smoothness characterization, and Figure 3 verification from Section 2 of Darren Glass and
Joshua Wagner, "Arithmetical Structures on Paths With a Doubled Edge"
(`wagner-glass-2-20-19.tex`, `arXiv:1903.01398v1`,
lines 209–272).

## Main declarations

- **Finiteness (via `Matrix.finite_isArithmeticalStructure`)**:
  `finite_arithStruct_of_connected`, `instFiniteArithCP`, `instFiniteSArithCP`.
- **Arm smoothing and validity**: `armNeighborSumList`, `armNeighborSum_eq_list`,
  `IsValidArm`, `isValidArm_left`, `isValidArm_right`, `ArmSmoothStep`, `HasSmoothableArm`,
  `hasSmoothableArm_iff_exists`.
- **Pair smoothing, ancestor relation & Figure 3**: `SmoothStepCP`, `IsAncestorArm`,
  `IsAncestorCP`, `isAncestorCP_iff_arm`, `HasSmoothableVertex`,
  `not_hasSmoothableVertex_iff_isSmoothCP`, `exists_smoothStepCP_left`,
  `exists_smoothStepCP_right`, `exists_smoothStepCP_of_hasSmoothableVertex`, `fig3MiddleCP14`,
  `fig3SmoothCP13`, `fig3SmoothCP13_isSmooth`, `fig3_step_one`, `fig3_step_two`,
  `fig3_isAncestor`.

## Source correspondence

- Introduction & Section 2 (`wagner-glass-2-20-19.tex`):
  - Lorenzini finiteness (`line 100`): `finite_arithStruct_of_connected`, `instFiniteArithCP`,
    `instFiniteSArithCP`.
  - Definition 2.1 (`lines 213–220`): `ArmSmoothStep`, `SmoothStepCP`, `IsAncestorCP`,
    `HasSmoothableVertex`, `not_hasSmoothableVertex_iff_isSmoothCP`, `exists_smoothStepCP_left`,
    `exists_smoothStepCP_right`, `exists_smoothStepCP_of_hasSmoothableVertex`.
  - Figure 3 (`lines 222–271`): `fig3MiddleCP14`, `fig3SmoothCP13`, `fig3SmoothCP13_isSmooth`,
    `fig3_step_one`, `fig3_step_two`, `fig3_isAncestor`.
-/

public section

open scoped Graph

namespace Papers.arxiv_1903_01398

/-! ### Finiteness of arithmetical structures on connected finite multigraphs -/

section Finiteness

private lemma finite_arithStruct_of_two_le_card {V E : Type*} {G : Graph V E}
    [Fintype V(G)] [Fintype E(G)] [G.Loopless] (hG : G.Connected)
    (hCard : 2 ≤ Fintype.card V(G)) : Finite (ArithStruct G) := by
  classical
  have hConnA := (Graph.connected_supportGraph_adjMatrixInt_iff G).mpr hG
  have hfin := Matrix.finite_isArithmeticalStructure G.isSymm_adjMatrixInt
    G.adjMatrixInt_nonneg hConnA
  let φ : ArithStruct G →
      {p : (V(G) → ℤ) × (V(G) → ℤ) // Matrix.IsArithmeticalStructure G.adjMatrixInt p.1 p.2} :=
    fun s ↦ ⟨(fun v ↦ (dVector s v : ℤ), fun v ↦ (s.1 v : ℤ)),
      isArithStruct_to_matrix G hG hCard s⟩
  have hinj : Function.Injective φ := fun s₁ s₂ h ↦ by
    have h2 : (fun v ↦ (s₁.1 v : ℤ)) = (fun v ↦ (s₂.1 v : ℤ)) :=
      congrArg (fun x ↦ x.1.2) h
    ext v; exact Int.ofNat.inj (congrFun h2 v)
  have _ : Finite
      {p : (V(G) → ℤ) × (V(G) → ℤ) // Matrix.IsArithmeticalStructure G.adjMatrixInt p.1 p.2} :=
    hfin.to_subtype
  exact Finite.of_injective φ hinj

private lemma subsingleton_arithStruct_of_card_le_one {V E : Type*} {G : Graph V E}
    [Fintype V(G)] [Fintype E(G)] (hCard : Fintype.card V(G) ≤ 1) :
    Subsingleton (ArithStruct G) := by
  by_cases hne : Nonempty V(G)
  · have hsub : Subsingleton V(G) := Fintype.card_le_one_iff_subsingleton.mp hCard
    refine ⟨fun s₁ s₂ ↦ ?_⟩
    obtain ⟨v₀⟩ := hne
    have hv (s : ArithStruct G) : s.1 v₀ = 1 := by
      have hg := ((isArithStruct_def G s.1).mp s.2).2.1
      have huniq : Finset.univ = ({v₀} : Finset V(G)) := by
        ext w; simp [Subsingleton.elim w v₀]
      simpa [huniq] using hg
    ext v; rw [Subsingleton.elim v v₀, hv s₁, hv s₂]
  · refine ⟨fun s₁ s₂ ↦ ?_⟩
    ext v; exact absurd ⟨v⟩ hne

/-- A connected finite loopless multigraph admits only finitely many arithmetical structures
(proved via `Matrix.finite_isArithmeticalStructure` on `G.adjMatrixInt`). -/
theorem finite_arithStruct_of_connected {V E : Type*} {G : Graph V E}
    [Fintype V(G)] [Fintype E(G)] [G.Loopless] (hG : G.Connected) :
    Finite (ArithStruct G) := by
  rcases le_or_gt 2 (Fintype.card V(G)) with h2 | h1
  · exact finite_arithStruct_of_two_le_card hG h2
  · have _ : Subsingleton (ArithStruct G) :=
      subsingleton_arithStruct_of_card_le_one (by omega)
    infer_instance

/-- Finiteness of `ArithCP m n` for all `m, n : ℕ`. -/
instance instFiniteArithCP (m n : ℕ) : Finite (ArithCP m n) := by
  by_cases hmn : 1 ≤ m ∧ 1 ≤ n
  · have _ := finite_arithStruct_of_connected (doubledPathGraph_connected hmn.1 hmn.2)
    exact Finite.of_equiv _ (arithStructDoubledPathEquiv hmn.1 hmn.2)
  · have _ : IsEmpty (ArithCP m n) := ⟨fun p ↦ by
      obtain ⟨hm, hn, _⟩ := (isArithCP_def _ _ _ _).mp p.2
      exact hmn ⟨hm, hn⟩⟩
    infer_instance

/-- Finiteness of `SArithCP m n` for all `m, n : ℕ`. -/
instance instFiniteSArithCP (m n : ℕ) : Finite (SArithCP m n) := by
  rw [sArithCP_def]; infer_instance

end Finiteness

/-! ### Arm smoothing, `IsAncestorCP`, smoothness equivalence, and Figure 3 -/

section ArmSmoothing

/-- Zero-default list indexing helper used across arm-smoothing proofs. -/
theorem getD_zero_eq (xs : List ℕ) (k : ℕ) :
    xs.getD k 0 = if h : k < xs.length then xs[k] else 0 := by
  by_cases h : k < xs.length
  · simp [List.getD, h]
  · simp [List.getD, h]

theorem list_ofFn_getElem_eq (xs : List ℕ) :
    List.ofFn (fun i : Fin xs.length ↦ xs[i]) = xs := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ by simp

theorem dvd_list_foldr_gcd (d : ℕ) :
    ∀ xs : List ℕ, d ∣ xs.foldr Nat.gcd 0 ↔ ∀ x ∈ xs, d ∣ x
  | [] => by simp
  | a :: xs => by simp [Nat.dvd_gcd_iff, dvd_list_foldr_gcd d xs]

theorem finset_gcd_eq_list_foldr {k : ℕ} (f : Fin k → ℕ) :
    Finset.univ.gcd f = (List.ofFn f).foldr Nat.gcd 0 := by
  apply Nat.dvd_antisymm
  · rw [dvd_list_foldr_gcd]
    rintro x hx; obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx
    exact Finset.gcd_dvd (Finset.mem_univ i)
  · rw [Finset.dvd_gcd_iff]
    exact fun i _ ↦ (dvd_list_foldr_gcd _ _).mp dvd_rfl _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Neighbor sum along a list-encoded arm with opposite-arm root contribution `front`. -/
def armNeighborSumList (front : ℕ) (xs : List ℕ) (i : ℕ) : ℕ :=
  (if i = 0 then front else xs.getD (i - 1) 0) + xs.getD (i + 1) 0

theorem armNeighborSumList_def (front : ℕ) (xs : List ℕ) (i : ℕ) :
    armNeighborSumList front xs i =
      (if i = 0 then front else xs.getD (i - 1) 0) + xs.getD (i + 1) 0 := by rfl

theorem armNeighborSum_eq_list (front : ℕ) {k : ℕ} (x : Fin k → ℕ) (i : Fin k) :
    armNeighborSum front x i = armNeighborSumList front (List.ofFn x) i.1 := by
  rw [armNeighborSum_def, armNeighborSumList_def, getD_zero_eq, getD_zero_eq]
  simp only [List.length_ofFn, List.getElem_ofFn]
  congr 1
  have hi := i.2
  split_ifs with h0 hlt <;> [rfl; rfl; omega]

/-- Validity of a single arm `xs : List ℕ` against incoming doubled-edge root weight `front`:
nonempty, positive entries, and divisibility of each entry into its neighbor sum. -/
def IsValidArm (front : ℕ) (xs : List ℕ) : Prop :=
  1 ≤ xs.length ∧ (∀ x ∈ xs, 0 < x) ∧
    ∀ i (hi : i < xs.length), xs[i] ∣ armNeighborSumList front xs i

theorem isValidArm_def (front : ℕ) (xs : List ℕ) :
    IsValidArm front xs ↔ 1 ≤ xs.length ∧ (∀ x ∈ xs, 0 < x) ∧
      ∀ i (hi : i < xs.length), xs[i] ∣ armNeighborSumList front xs i := by rfl

theorem isValidArm_left {m n : ℕ} (p : ArithCP m n) :
    IsValidArm (2 * (List.ofFn p.1.2).getD 0 0) (List.ofFn p.1.1) := by
  obtain ⟨hm, hn, ha, _, _, hdvdA, _⟩ := (isArithCP_def m n p.1.1 p.1.2).mp p.2
  rw [isValidArm_def, getD_zero_eq, dite_eq_left (by simp; omega)]
  refine ⟨by simpa using hm, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hx; exact ha k
  · simp only [List.length_ofFn] at hi
    simpa [armNeighborSum_eq_list, getD_zero_eq, hn] using hdvdA ⟨i, hi⟩

theorem isValidArm_right {m n : ℕ} (p : ArithCP m n) :
    IsValidArm (2 * (List.ofFn p.1.1).getD 0 0) (List.ofFn p.1.2) := by
  simpa using isValidArm_left ((arithCP_symm_equiv m n) p)

/-- Single-step arm smoothing: deleting index `1 ≤ i < xs.length` when
`xs[i] = xs[i - 1] + xs.getD (i + 1) 0` (covering both leaf smoothing `xs[i] = xs[i - 1]` and
interior smoothing `xs[i] = xs[i - 1] + xs[i + 1]`). -/
def ArmSmoothStep (xs ys : List ℕ) : Prop :=
  ∃ (i : ℕ) (_ : 1 ≤ i) (hi : i < xs.length),
    xs[i] = xs[i - 1] + xs.getD (i + 1) 0 ∧ ys = xs.eraseIdx i

theorem armSmoothStep_def (xs ys : List ℕ) :
    ArmSmoothStep xs ys ↔ ∃ (i : ℕ) (_ : 1 ≤ i) (hi : i < xs.length),
      xs[i] = xs[i - 1] + xs.getD (i + 1) 0 ∧ ys = xs.eraseIdx i := by rfl

/-- Predicate asserting that `xs` admits at least one smoothable non-root entry. -/
def HasSmoothableArm (xs : List ℕ) : Prop :=
  ∃ (i : ℕ) (_ : 1 ≤ i) (hi : i < xs.length), xs[i] = xs[i - 1] + xs.getD (i + 1) 0

theorem hasSmoothableArm_def (xs : List ℕ) :
    HasSmoothableArm xs ↔
      ∃ (i : ℕ) (_ : 1 ≤ i) (hi : i < xs.length), xs[i] = xs[i - 1] + xs.getD (i + 1) 0 := by
  rfl

theorem hasSmoothableArm_iff_exists (xs : List ℕ) :
    HasSmoothableArm xs ↔ ∃ ys, ArmSmoothStep xs ys :=
  ⟨fun ⟨i, hi1, hi, hsum⟩ ↦ ⟨xs.eraseIdx i, i, hi1, hi, hsum, rfl⟩,
    fun ⟨_, i, hi1, hi, hsum, _⟩ ↦ ⟨i, hi1, hi, hsum⟩⟩

theorem ArmSmoothStep.length {xs ys : List ℕ} (h : ArmSmoothStep xs ys) :
    ys.length + 1 = xs.length := by
  obtain ⟨i, hi1, hi, _, rfl⟩ := h
  rw [List.length_eraseIdx_of_lt hi]; omega

theorem ArmSmoothStep.head_eq {xs ys : List ℕ} (h : ArmSmoothStep xs ys) :
    ys.getD 0 0 = xs.getD 0 0 := by
  obtain ⟨i, hi1, hi, _, rfl⟩ := h
  have hlen : 0 < (xs.eraseIdx i).length := by rw [List.length_eraseIdx_of_lt hi]; omega
  rw [getD_zero_eq, getD_zero_eq, dite_eq_left hlen, dite_eq_left (by omega),
    List.getElem_eraseIdx_of_lt hlen (by omega)]

theorem ArmSmoothStep.pos {xs ys : List ℕ} (h : ArmSmoothStep xs ys) (hpos : ∀ x ∈ xs, 0 < x) :
    ∀ y ∈ ys, 0 < y := by
  obtain ⟨i, _, _, _, rfl⟩ := h
  exact fun y hy ↦ hpos y (List.eraseIdx_subset hy)

theorem ArmSmoothStep.gcd {xs ys : List ℕ} (h : ArmSmoothStep xs ys) :
    ys.foldr Nat.gcd 0 = xs.foldr Nat.gcd 0 := by
  obtain ⟨i, hi1, hi, hsum, rfl⟩ := h
  apply Nat.dvd_antisymm
  · rw [dvd_list_foldr_gcd]; intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hji : j = i
    · subst hji; rw [hsum, getD_zero_eq]
      have h1 : (xs.eraseIdx j).foldr Nat.gcd 0 ∣ xs[j - 1] := by
        have hlj : j - 1 < (xs.eraseIdx j).length := by
          rw [List.length_eraseIdx_of_lt hi]; omega
        have hm : xs[j - 1] ∈ xs.eraseIdx j := List.mem_iff_getElem.mpr
          ⟨j - 1, hlj, List.getElem_eraseIdx_of_lt hlj (by omega)⟩
        exact (dvd_list_foldr_gcd _ _).mp dvd_rfl _ hm
      split_ifs with hlt
      · have h2 : (xs.eraseIdx j).foldr Nat.gcd 0 ∣ xs[j + 1] := by
          have hlj : j < (xs.eraseIdx j).length := by
            rw [List.length_eraseIdx_of_lt hi]; omega
          have hm : xs[j + 1] ∈ xs.eraseIdx j := List.mem_iff_getElem.mpr
            ⟨j, hlj, List.getElem_eraseIdx_of_ge hlj (le_refl j)⟩
          exact (dvd_list_foldr_gcd _ _).mp dvd_rfl _ hm
        exact Nat.dvd_add h1 h2
      · simpa using h1
    · have hm : xs[j] ∈ xs.eraseIdx i := by
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hli : j < (xs.eraseIdx i).length := by
            rw [List.length_eraseIdx_of_lt hi]; omega
          exact List.mem_iff_getElem.mpr ⟨j, hli, List.getElem_eraseIdx_of_lt hli hlt⟩
        · have hli : j - 1 < (xs.eraseIdx i).length := by
            rw [List.length_eraseIdx_of_lt hi]; omega
          exact List.mem_iff_getElem.mpr ⟨j - 1, hli,
            by simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using
              List.getElem_eraseIdx_of_ge hli (by omega : i ≤ j - 1)⟩
      exact (dvd_list_foldr_gcd _ _).mp dvd_rfl _ hm
  · rw [dvd_list_foldr_gcd]; intro y hy
    exact (dvd_list_foldr_gcd _ _).mp dvd_rfl _ (List.eraseIdx_subset hy)

private lemma dvd_eraseIdx_neighborSum {front : ℕ} {xs : List ℕ}
    (hvalid : IsValidArm front xs) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < xs.length)
    (hsum : xs[i] = xs[i - 1] + xs.getD (i + 1) 0) :
    IsValidArm front (xs.eraseIdx i) := by
  set ys := xs.eraseIdx i
  have hylen : ys.length = xs.length - 1 := List.length_eraseIdx_of_lt hi
  refine ⟨by omega, fun y hy ↦ hvalid.2.1 y (List.eraseIdx_subset hy), fun j hj ↦ ?_⟩
  have hjx : j < xs.length - 1 := by omega
  rw [armNeighborSumList_def, getD_zero_eq, getD_zero_eq]
  rcases Nat.lt_trichotomy (j + 1) i with hlt | heq | hgt
  · have hstep := hvalid.2.2 j (by omega)
    rw [armNeighborSumList_def, getD_zero_eq, getD_zero_eq] at hstep
    have h0 : ys[j] = xs[j] := List.getElem_eraseIdx_of_lt hj (by omega : j < i)
    have hl : (if j = 0 then front else if h : j - 1 < ys.length then ys[j - 1] else 0) =
        (if j = 0 then front else if h : j - 1 < xs.length then xs[j - 1] else 0) := by
      split_ifs with hz h1 h2
      · rfl
      · exact List.getElem_eraseIdx_of_lt h1 (by omega : j - 1 < i)
      · omega
      · omega
      · rfl
    have hr : (if h : j + 1 < ys.length then ys[j + 1] else 0) =
        (if h : j + 1 < xs.length then xs[j + 1] else 0) := by
      split_ifs with h1 h2 <;> [exact List.getElem_eraseIdx_of_lt h1 hlt; omega; omega; rfl]
    rwa [h0, hl, hr]
  · have hj0 : j = i - 1 := by omega
    have hstep := hvalid.2.2 j (by omega)
    rw [armNeighborSumList_def, getD_zero_eq, getD_zero_eq] at hstep
    have h0 : ys[j] = xs[j] := List.getElem_eraseIdx_of_lt hj (by omega : j < i)
    have hl : (if j = 0 then front else if h : j - 1 < ys.length then ys[j - 1] else 0) =
        (if j = 0 then front else if h : j - 1 < xs.length then xs[j - 1] else 0) := by
      split_ifs with hz h1 h2
      · rfl
      · exact List.getElem_eraseIdx_of_lt h1 (by omega : j - 1 < i)
      · omega
      · omega
      · rfl
    have hr_old : (if h : j + 1 < xs.length then xs[j + 1] else 0) = xs[i] := by
      rw [dite_eq_left (by omega)]; congr 1
    have hr_new : (if h : j + 1 < ys.length then ys[j + 1] else 0) = xs.getD (i + 1) 0 := by
      rw [getD_zero_eq]
      split_ifs with h1 h2
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega : i ≤ j + 1)]; congr 1; omega
      · omega
      · omega
      · rfl
    rw [h0, hl, hr_new]
    rw [hr_old, hsum, show xs[i - 1] = xs[j] by congr 1; omega] at hstep
    exact (Nat.dvd_add_right (dvd_refl xs[j])).mp (by
      rwa [show (if j = 0 then front else if h : j - 1 < xs.length then xs[j - 1] else 0) +
        (xs[j] + xs.getD (i + 1) 0) = xs[j] + ((if j = 0 then front else
          if h : j - 1 < xs.length then xs[j - 1] else 0) + xs.getD (i + 1) 0) by omega] at hstep)
  · have hij : i ≤ j := by omega
    have h0 : ys[j] = xs[j + 1] := List.getElem_eraseIdx_of_ge hj hij
    have hstep := hvalid.2.2 (j + 1) (by omega)
    rw [armNeighborSumList_def, getD_zero_eq, getD_zero_eq] at hstep
    have hr : (if h : j + 1 < ys.length then ys[j + 1] else 0) =
        (if h : j + 1 + 1 < xs.length then xs[j + 1 + 1] else 0) := by
      split_ifs with h1 h2
      · exact List.getElem_eraseIdx_of_ge h1 (by omega : i ≤ j + 1)
      · omega
      · omega
      · rfl
    have hjne : j ≠ 0 := by omega
    have hj1ne : j + 1 ≠ 0 := by omega
    rw [h0, hr, ite_eq_right hjne, dite_eq_left (by omega : j - 1 < ys.length)]
    rw [ite_eq_right hj1ne, dite_eq_left (by omega : j + 1 - 1 < xs.length)] at hstep
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_eraseIdx_of_lt (by omega : j - 1 < ys.length) (by omega : j - 1 < j)]
      simp only [Nat.add_sub_cancel] at hstep
      rw [hsum, getD_zero_eq, dite_eq_left (by omega : j + 1 < xs.length)] at hstep
      exact (Nat.dvd_add_right (dvd_refl xs[j + 1])).mp (by
        rwa [show (xs[j - 1] + xs[j + 1]) +
          (if h : j + 1 + 1 < xs.length then xs[j + 1 + 1] else 0) =
          xs[j + 1] + (xs[j - 1] +
            if h : j + 1 + 1 < xs.length then xs[j + 1 + 1] else 0) by omega] at hstep)
    · have hl : ys[j - 1] = xs[j] := by
        rw [List.getElem_eraseIdx_of_ge (by omega : j - 1 < ys.length) (by omega : i ≤ j - 1)]
        congr 1; omega
      rw [hl]
      simpa [Nat.add_sub_cancel] using hstep

theorem ArmSmoothStep.valid {front : ℕ} {xs ys : List ℕ} (h : ArmSmoothStep xs ys)
    (hv : IsValidArm front xs) : IsValidArm front ys := by
  obtain ⟨i, hi1, hi, hsum, rfl⟩ := h
  exact dvd_eraseIdx_neighborSum hv hi1 hi hsum

theorem ArmSmoothStep.valid_rev {front : ℕ} {xs ys : List ℕ} (h : ArmSmoothStep xs ys)
    (hv : IsValidArm front ys) : IsValidArm front xs := by
  obtain ⟨i, hi1, hi, hsum, rfl⟩ := h
  set zs := xs.eraseIdx i
  have hzlen : zs.length = xs.length - 1 := List.length_eraseIdx_of_lt hi
  have hpos : ∀ x ∈ xs, 0 < x := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [← List.getElem_eraseIdx_of_lt (by omega : j < zs.length) hlt]
      exact hv.2.1 _ (List.getElem_mem _)
    · rw [hsum]
      have hp1 : 0 < zs[j - 1]'(by omega) := hv.2.1 _ (List.getElem_mem _)
      rw [List.getElem_eraseIdx_of_lt (by omega : j - 1 < zs.length)
        (by omega : j - 1 < j)] at hp1
      omega
    · have hj1 : j - 1 < zs.length := by omega
      have heq : zs[j - 1] = xs[j] := by
        rw [List.getElem_eraseIdx_of_ge hj1 (by omega : i ≤ j - 1)]
        congr 1; omega
      rw [← heq]; exact hv.2.1 _ (List.getElem_mem _)
  refine ⟨by omega, hpos, fun j hj ↦ ?_⟩
  rw [armNeighborSumList_def, getD_zero_eq, getD_zero_eq]
  rcases lt_trichotomy (j + 1) i with hlt | heq | hgt
  · have hstep := hv.2.2 j (by omega)
    rw [armNeighborSumList_def, getD_zero_eq, getD_zero_eq] at hstep
    have h0 : zs[j] = xs[j] :=
      List.getElem_eraseIdx_of_lt (by omega : j < zs.length) (by omega : j < i)
    have hl : (if j = 0 then front else if h : j - 1 < zs.length then zs[j - 1] else 0) =
        (if j = 0 then front else if h : j - 1 < xs.length then xs[j - 1] else 0) := by
      split_ifs with hz h1 h2
      · rfl
      · exact List.getElem_eraseIdx_of_lt h1 (by omega : j - 1 < i)
      · omega
      · omega
      · rfl
    have hr : (if h : j + 1 < zs.length then zs[j + 1] else 0) =
        (if h : j + 1 < xs.length then xs[j + 1] else 0) := by
      split_ifs with h1 h2 <;> [exact List.getElem_eraseIdx_of_lt h1 hlt; omega; omega; rfl]
    rwa [← h0, ← hl, ← hr]
  · have hj0 : j = i - 1 := by omega
    have hstep := hv.2.2 j (by omega)
    rw [armNeighborSumList_def, getD_zero_eq, getD_zero_eq] at hstep
    have h0 : zs[j] = xs[j] :=
      List.getElem_eraseIdx_of_lt (by omega : j < zs.length) (by omega : j < i)
    have hl : (if j = 0 then front else if h : j - 1 < zs.length then zs[j - 1] else 0) =
        (if j = 0 then front else if h : j - 1 < xs.length then xs[j - 1] else 0) := by
      split_ifs with hz h1 h2
      · rfl
      · exact List.getElem_eraseIdx_of_lt h1 (by omega : j - 1 < i)
      · omega
      · omega
      · rfl
    have hr_old : (if h : j + 1 < zs.length then zs[j + 1] else 0) = xs.getD (i + 1) 0 := by
      rw [getD_zero_eq]
      split_ifs with h1 h2
      · rw [List.getElem_eraseIdx_of_ge h1 (by omega : i ≤ j + 1)]; congr 1; omega
      · omega
      · omega
      · rfl
    have hr_new : (if h : j + 1 < xs.length then xs[j + 1] else 0) = xs[i] := by
      rw [dite_eq_left (by omega)]; congr 1
    rw [hr_new, hsum, show xs[i - 1] = xs[j] by congr 1; omega, ← hl, ← h0]
    rw [hr_old] at hstep
    rw [show (if j = 0 then front else if h : j - 1 < zs.length then zs[j - 1] else 0) +
      (zs[j] + xs.getD (i + 1) 0) = zs[j] + ((if j = 0 then front else
        if h : j - 1 < zs.length then zs[j - 1] else 0) + xs.getD (i + 1) 0) by omega]
    exact dvd_add (dvd_refl _) hstep
  · by_cases hji : j = i
    · subst hji
      rw [ite_eq_right (by omega), dite_eq_left (by omega : j - 1 < xs.length),
        ← getD_zero_eq, ← hsum]
    · by_cases hji1 : j = i + 1
      · subst hji1
        have hstep := hv.2.2 i (by omega)
        rw [armNeighborSumList_def, getD_zero_eq, getD_zero_eq] at hstep
        have h0 : zs[i] = xs[i + 1] :=
          List.getElem_eraseIdx_of_ge (by omega : i < zs.length) (le_refl i)
        have hl_old : (if i = 0 then front else if h : i - 1 < zs.length then zs[i - 1] else 0) =
            xs[i - 1] := by
          rw [ite_eq_right (by omega), dite_eq_left (by omega)]
          exact List.getElem_eraseIdx_of_lt (by omega : i - 1 < zs.length) (by omega : i - 1 < i)
        have hr : (if h : i + 1 < zs.length then zs[i + 1] else 0) =
            (if h : i + 1 + 1 < xs.length then xs[i + 1 + 1] else 0) := by
          split_ifs with h1 h2
          · exact List.getElem_eraseIdx_of_ge h1 (by omega : i ≤ i + 1)
          · omega
          · omega
          · rfl
        rw [h0, hl_old, hr] at hstep
        rw [ite_eq_right (by omega), show i + 1 - 1 = i by omega,
          dite_eq_left (by omega : i < xs.length), hsum, getD_zero_eq, dite_eq_left hj,
          show xs[i - 1] + xs[i + 1] +
            (if h : i + 1 + 1 < xs.length then xs[i + 1 + 1] else 0) =
            xs[i + 1] + (xs[i - 1] +
              if h : i + 1 + 1 < xs.length then xs[i + 1 + 1] else 0) by omega]
        exact dvd_add (dvd_refl _) hstep
      · have hstep := hv.2.2 (j - 1) (by omega)
        rw [armNeighborSumList_def, getD_zero_eq, getD_zero_eq] at hstep
        have h0 : zs[j - 1] = xs[j] := by
          rw [List.getElem_eraseIdx_of_ge (by omega : j - 1 < zs.length) (by omega : i ≤ j - 1)]
          congr 1; omega
        have hl : (if j - 1 = 0 then front else
            if h : j - 1 - 1 < zs.length then zs[j - 1 - 1] else 0) = xs[j - 1] := by
          rw [ite_eq_right (by omega), dite_eq_left (by omega),
            List.getElem_eraseIdx_of_ge (by omega : j - 1 - 1 < zs.length)
              (by omega : i ≤ j - 1 - 1)]
          congr 1; omega
        have hr : (if h : j - 1 + 1 < zs.length then zs[j - 1 + 1] else 0) =
            (if h : j + 1 < xs.length then xs[j + 1] else 0) := by
          split_ifs with h1 h2
          · rw [List.getElem_eraseIdx_of_ge h1 (by omega : i ≤ j - 1 + 1)]; congr 1; omega
          · omega
          · omega
          · rfl
        rw [h0, hl, hr] at hstep
        rwa [ite_eq_right (by omega), dite_eq_left (by omega : j - 1 < xs.length)]

/-- Single smoothing step on `Σ k : ℕ × ℕ, ArithCP k.1 k.2`, removing one smoothable vertex
from either the `a`-arm or the `b`-arm. -/
def SmoothStepCP (p q : Σ k : ℕ × ℕ, ArithCP k.1 k.2) : Prop :=
  (ArmSmoothStep (List.ofFn p.2.1.1) (List.ofFn q.2.1.1) ∧
    List.ofFn p.2.1.2 = List.ofFn q.2.1.2) ∨
  (List.ofFn p.2.1.1 = List.ofFn q.2.1.1 ∧
    ArmSmoothStep (List.ofFn p.2.1.2) (List.ofFn q.2.1.2))

theorem smoothStepCP_def (p q : Σ k : ℕ × ℕ, ArithCP k.1 k.2) :
    SmoothStepCP p q ↔
      (ArmSmoothStep (List.ofFn p.2.1.1) (List.ofFn q.2.1.1) ∧
        List.ofFn p.2.1.2 = List.ofFn q.2.1.2) ∨
      (List.ofFn p.2.1.1 = List.ofFn q.2.1.1 ∧
        ArmSmoothStep (List.ofFn p.2.1.2) (List.ofFn q.2.1.2)) := by rfl

/-- Ancestor relation on single arms: `anc` is obtained from `desc` by zero or more arm smoothing
steps. -/
def IsAncestorArm (anc desc : List ℕ) : Prop :=
  Relation.ReflTransGen ArmSmoothStep desc anc

theorem isAncestorArm_def (anc desc : List ℕ) :
    IsAncestorArm anc desc ↔ Relation.ReflTransGen ArmSmoothStep desc anc := by rfl

/-- Ancestor relation on `ArithCP`: `anc` is obtained from `desc` by zero or more smoothing
steps on its arms. -/
def IsAncestorCP {m' n' m n : ℕ} (anc : ArithCP m' n') (desc : ArithCP m n) : Prop :=
  Relation.ReflTransGen SmoothStepCP ⟨(m, n), desc⟩ ⟨(m', n'), anc⟩

theorem isAncestorCP_def {m' n' m n : ℕ} (anc : ArithCP m' n') (desc : ArithCP m n) :
    IsAncestorCP anc desc ↔ Relation.ReflTransGen SmoothStepCP ⟨(m, n), desc⟩ ⟨(m', n'), anc⟩ := by
  rfl

/-- Constructs an `ArithCP` structure from two valid arm lists with compatible root weights
and unit total greatest common divisor. -/
def arithCPOfValidLists {xs ys : List ℕ} {frontA frontB : ℕ}
    (hx : IsValidArm frontA xs) (hy : IsValidArm frontB ys)
    (hfA : frontA = 2 * ys.getD 0 0) (hfB : frontB = 2 * xs.getD 0 0)
    (hgcd : Nat.gcd (xs.foldr Nat.gcd 0) (ys.foldr Nat.gcd 0) = 1) :
    ArithCP xs.length ys.length :=
  ⟨(fun i ↦ xs[i], fun j ↦ ys[j]), by
    obtain ⟨hx1, hxpos, hxdvd⟩ := (isValidArm_def _ _).mp hx
    obtain ⟨hy1, hypos, hydvd⟩ := (isValidArm_def _ _).mp hy
    rw [isArithCP_iff hx1 hy1]
    refine ⟨fun i ↦ hxpos _ (List.getElem_mem _), fun j ↦ hypos _ (List.getElem_mem _),
      ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [finset_gcd_eq_list_foldr, list_ofFn_getElem_eq] using hgcd
    · rw [armNeighborSum_eq_list, list_ofFn_getElem_eq]
      dsimp only
      have hhd : ys.getD 0 0 = ys[0] := by
        rw [getD_zero_eq, dite_eq_left (by omega : 0 < ys.length)]
      change xs[i.1] ∣ armNeighborSumList (2 * ys[0]) xs i.1
      rw [← hhd, ← hfA]; exact hxdvd i.1 i.2
    · rw [armNeighborSum_eq_list, list_ofFn_getElem_eq]
      dsimp only
      have hhd : xs.getD 0 0 = xs[0] := by
        rw [getD_zero_eq, dite_eq_left (by omega : 0 < xs.length)]
      change ys[j.1] ∣ armNeighborSumList (2 * xs[0]) ys j.1
      rw [← hhd, ← hfB]; exact hydvd j.1 j.2⟩

private lemma arithCP_of_eq_length {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (p : ArithCP m₁ n₁) :
    ∃ q : ArithCP m₂ n₂,
      List.ofFn q.1.1 = List.ofFn p.1.1 ∧ List.ofFn q.1.2 = List.ofFn p.1.2 := by
  subst hm hn; exact ⟨p, rfl, rfl⟩

private lemma isAncestorArm_step_left {m' m n : ℕ} (ancA : List ℕ) (hanc : ancA.length = m')
    (p : ArithCP m n) (h : IsAncestorArm ancA (List.ofFn p.1.1)) :
    ∃ anc : ArithCP m' n, List.ofFn anc.1.1 = ancA ∧ List.ofFn anc.1.2 = List.ofFn p.1.2 ∧
      Relation.ReflTransGen SmoothStepCP ⟨(m, n), p⟩ ⟨(m', n), anc⟩ := by
  rw [isAncestorArm_def] at h
  generalize hxs : List.ofFn p.1.1 = xs at h
  induction h generalizing m' m p with
  | refl =>
    have hm : m = m' := by simpa [← hxs] using hanc
    subst hm
    exact ⟨p, hxs, rfl, Relation.ReflTransGen.refl⟩
  | @tail mid anc _ hstep ih =>
    obtain ⟨q, hq1, hq2, hrt⟩ := ih rfl p hxs
    have hq_validA : IsValidArm (2 * (List.ofFn q.1.2).getD 0 0) (List.ofFn q.1.1) :=
      isValidArm_left q
    have hq_validB : IsValidArm (2 * (List.ofFn q.1.1).getD 0 0) (List.ofFn q.1.2) :=
      isValidArm_right q
    have hstep' : ArmSmoothStep (List.ofFn q.1.1) anc := by rwa [hq1]
    have hanc_validA : IsValidArm (2 * (List.ofFn q.1.2).getD 0 0) anc := hstep'.valid hq_validA
    have hhead : anc.getD 0 0 = (List.ofFn q.1.1).getD 0 0 := hstep'.head_eq
    have hgcd : Nat.gcd (anc.foldr Nat.gcd 0) ((List.ofFn q.1.2).foldr Nat.gcd 0) = 1 := by
      rw [hstep'.gcd]
      obtain ⟨_, _, _, _, hg, _, _⟩ := (isArithCP_def _ _ _ _).mp q.2
      simpa [finset_gcd_eq_list_foldr] using hg
    let r0 := arithCPOfValidLists hanc_validA hq_validB rfl (by rw [hhead]) hgcd
    obtain ⟨r, hr1', hr2'⟩ := arithCP_of_eq_length hanc (List.length_ofFn (f := q.1.2)) r0
    have hr1 : List.ofFn r.1.1 = anc := by
      simpa [r0, arithCPOfValidLists, list_ofFn_getElem_eq] using hr1'
    have hr2 : List.ofFn r.1.2 = List.ofFn p.1.2 := by
      simpa [r0, arithCPOfValidLists, list_ofFn_getElem_eq, hq2] using hr2'
    have hs : SmoothStepCP ⟨(mid.length, n), q⟩ ⟨(m', n), r⟩ :=
      Or.inl ⟨by simpa [hr1] using hstep', by rw [hr2, hq2]⟩
    exact ⟨r, hr1, hr2, Relation.ReflTransGen.tail hrt hs⟩

private lemma smoothStepCP_symm {P Q : Σ k : ℕ × ℕ, ArithCP k.1 k.2} (h : SmoothStepCP P Q) :
    SmoothStepCP ⟨(P.1.2, P.1.1), arithCP_symm_equiv P.1.1 P.1.2 P.2⟩
      ⟨(Q.1.2, Q.1.1), arithCP_symm_equiv Q.1.1 Q.1.2 Q.2⟩ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨by simpa using h2, by simpa using h1⟩
  · exact Or.inl ⟨by simpa using h2, by simpa using h1⟩

private lemma reflTransGen_smoothStepCP_symm {P Q : Σ k : ℕ × ℕ, ArithCP k.1 k.2}
    (h : Relation.ReflTransGen SmoothStepCP P Q) :
    Relation.ReflTransGen SmoothStepCP
      ⟨(P.1.2, P.1.1), arithCP_symm_equiv P.1.1 P.1.2 P.2⟩
      ⟨(Q.1.2, Q.1.1), arithCP_symm_equiv Q.1.1 Q.1.2 Q.2⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (smoothStepCP_symm hstep)

/-- Arm-pair ancestry splits cleanly into independent arm ancestry on each arm. -/
theorem isAncestorCP_iff_arm {m' n' m n : ℕ} (anc : ArithCP m' n') (desc : ArithCP m n) :
    IsAncestorCP anc desc ↔
      IsAncestorArm (List.ofFn anc.1.1) (List.ofFn desc.1.1) ∧
      IsAncestorArm (List.ofFn anc.1.2) (List.ofFn desc.1.2) := by
  constructor
  · intro h
    rw [isAncestorCP_def] at h
    generalize hQ : (⟨(m', n'), anc⟩ : Σ k : ℕ × ℕ, ArithCP k.1 k.2) = Q at h
    induction h generalizing m' n' anc with
    | refl =>
      cases hQ; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | @tail R Q hrt hstep ih =>
      obtain ⟨ha, hb⟩ := ih R.2 rfl
      subst hQ
      rcases hstep with ⟨hs, he⟩ | ⟨he, hs⟩
      · exact ⟨Relation.ReflTransGen.tail ha hs, by simpa [IsAncestorArm, he] using hb⟩
      · exact ⟨by simpa [IsAncestorArm, he] using ha, Relation.ReflTransGen.tail hb hs⟩
  · rintro ⟨hA, hB⟩
    obtain ⟨mid, hm1, hm2, hrt1⟩ := isAncestorArm_step_left (List.ofFn anc.1.1)
      (show (List.ofFn anc.1.1).length = m' by simp) desc hA
    have hB' : IsAncestorArm (List.ofFn anc.1.2)
        (List.ofFn ((arithCP_symm_equiv m' n) mid).1.1) := by
      simpa [hm2] using hB
    obtain ⟨endP, he1, he2, hrt2⟩ := isAncestorArm_step_left (List.ofFn anc.1.2)
      (show (List.ofFn anc.1.2).length = n' by simp) ((arithCP_symm_equiv m' n) mid) hB'
    have hrt2' := reflTransGen_smoothStepCP_symm hrt2
    have hleft_val : arithCP_symm_equiv n m' ((arithCP_symm_equiv m' n) mid) = mid := by
      ext <;> simp
    have hleft : (⟨((n, m').2, (n, m').1),
        arithCP_symm_equiv n m' ((arithCP_symm_equiv m' n) mid)⟩ :
        Σ k : ℕ × ℕ, ArithCP k.1 k.2) = ⟨(m', n), mid⟩ :=
      congrArg (Sigma.mk (m', n)) hleft_val
    have hEqA : List.ofFn endP.1.2 = List.ofFn anc.1.1 := by
      simpa [arithCP_symm_equiv_apply, hm1] using he2
    have hEqB : List.ofFn endP.1.1 = List.ofFn anc.1.2 := he1
    have hright_val : arithCP_symm_equiv n' m' endP = anc := by
      refine ArithCP.ext (fun i ↦ ?_) (fun j ↦ ?_)
      · have := congrArg (fun l ↦ l.getD i.1 0) hEqA
        simpa [arithCP_symm_equiv_apply, getD_zero_eq, i.2] using this
      · have := congrArg (fun l ↦ l.getD j.1 0) hEqB
        simpa [arithCP_symm_equiv_apply, getD_zero_eq, j.2] using this
    have hright : (⟨((n', m').2, (n', m').1), arithCP_symm_equiv n' m' endP⟩ :
        Σ k : ℕ × ℕ, ArithCP k.1 k.2) = ⟨(m', n'), anc⟩ :=
      congrArg (Sigma.mk (m', n')) hright_val
    rw [hleft, hright] at hrt2'
    exact hrt1.trans hrt2'

/-- Predicate asserting that an arithmetical structure on $\mathcal{P}_{m,n}$ has at least one
smoothable vertex on either arm. -/
def HasSmoothableVertex {m n : ℕ} (p : ArithCP m n) : Prop :=
  HasSmoothableArm (List.ofFn p.1.1) ∨ HasSmoothableArm (List.ofFn p.1.2)

theorem hasSmoothableVertex_def {m n : ℕ} (p : ArithCP m n) :
    HasSmoothableVertex p ↔
      HasSmoothableArm (List.ofFn p.1.1) ∨ HasSmoothableArm (List.ofFn p.1.2) := by rfl

private lemma not_hasSmoothableArm_iff_strictAnti {front : ℕ} {k : ℕ} (x : Fin k → ℕ)
    (hv : IsValidArm front (List.ofFn x)) :
    ¬ HasSmoothableArm (List.ofFn x) ↔ StrictAnti x := by
  constructor
  · intro hno i j hij
    by_contra hnot
    have hnotanti : ¬ StrictAnti x := fun h ↦ hnot (h hij)
    have hex : ∃ t : ℕ, 1 ≤ t ∧ ∃ ht : t < k, x ⟨t - 1, by omega⟩ ≤ x ⟨t, ht⟩ := by
      by_contra hnone; push Not at hnone
      have hind : ∀ d (a b : Fin k), b.1 - a.1 = d → a < b → x b < x a := by
        intro d; induction d with
        | zero => intro a b hd hab; exfalso; have hab' := Fin.lt_def.mp hab; omega
        | succ d ih =>
          intro a b hd hab
          have hab' := Fin.lt_def.mp hab
          have hb1 : 1 ≤ b.1 := by omega
          have hstep := hnone b.1 hb1 b.2
          by_cases heq : a.1 = b.1 - 1
          · exact lt_of_lt_of_le hstep (le_of_eq (congrArg x (Fin.ext heq.symm)))
          · exact lt_trans hstep (ih a ⟨b.1 - 1, by omega⟩
              (show (b.1 - 1) - a.1 = d by omega) (Fin.lt_def.mpr (show a.1 < b.1 - 1 by omega)))
      exact hnotanti fun a b hab ↦ hind (b.1 - a.1) a b rfl hab
    let S := (Finset.range k).filter fun t ↦ ∃ (ht : 1 ≤ t ∧ t < k),
      x ⟨t - 1, by omega⟩ ≤ x ⟨t, ht.2⟩
    have hS : S.Nonempty := by
      obtain ⟨t, ht1, htk, hle⟩ := hex
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htk, ⟨ht1, htk⟩, hle⟩⟩
    let M := S.sup' hS fun t ↦ (List.ofFn x).getD t 0
    obtain ⟨t₁, ht₁S, ht₁M⟩ := Finset.exists_mem_eq_sup' hS fun t ↦ (List.ofFn x).getD t 0
    let T := S.filter fun t ↦ (List.ofFn x).getD t 0 = M
    have hT : T.Nonempty := ⟨t₁, Finset.mem_filter.mpr ⟨ht₁S, ht₁M.symm⟩⟩
    let i₀ := T.max' hT
    have hi₀T : i₀ ∈ T := Finset.max'_mem T hT
    have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀T).1
    have hi₀M : (List.ofFn x).getD i₀ 0 = M := (Finset.mem_filter.mp hi₀T).2
    obtain ⟨⟨hi₀1, hi₀k⟩, hi₀le⟩ := (Finset.mem_filter.mp hi₀S).2
    have hxi₀ : (List.ofFn x).getD i₀ 0 = x ⟨i₀, hi₀k⟩ := by
      rw [getD_zero_eq, dite_eq_left (by rw [List.length_ofFn]; exact hi₀k)]; simp
    rw [hxi₀] at hi₀M
    have hdvd := hv.2.2 i₀ (by rw [List.length_ofFn]; exact hi₀k)
    rw [armNeighborSumList_def, ite_eq_right (by omega), getD_zero_eq, getD_zero_eq,
      dite_eq_left (by rw [List.length_ofFn]; omega)] at hdvd
    simp only [List.length_ofFn, List.getElem_ofFn] at hdvd
    by_cases hlast : i₀ + 1 < k
    · have hlt : x ⟨i₀ + 1, hlast⟩ < x ⟨i₀, hi₀k⟩ := by
        by_contra hle'
        have hi1S : i₀ + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hlast, ⟨by omega, hlast⟩, by simpa using not_lt.mp hle'⟩
        have hleM : x ⟨i₀ + 1, hlast⟩ ≤ M := by
          have := Finset.le_sup' (fun t ↦ (List.ofFn x).getD t 0) hi1S
          rwa [getD_zero_eq, dite_eq_left (by rw [List.length_ofFn]; exact hlast),
            List.getElem_ofFn] at this
        have hi1T : i₀ + 1 ∈ T := Finset.mem_filter.mpr ⟨hi1S, by
          rw [getD_zero_eq, dite_eq_left (by rw [List.length_ofFn]; exact hlast),
            List.getElem_ofFn]
          have : M ≤ x ⟨i₀ + 1, hlast⟩ := by rw [← hi₀M]; exact not_lt.mp hle'
          omega⟩
        have hmax := Finset.le_max' T _ hi1T
        exact absurd hmax (by change ¬ i₀ + 1 ≤ i₀; omega)
      rw [dite_eq_left hlast] at hdvd
      have hpos : 0 < x ⟨i₀ - 1, by omega⟩ + x ⟨i₀ + 1, hlast⟩ := by
        have := hv.2.1 (x ⟨i₀ - 1, by omega⟩) (List.mem_ofFn.mpr ⟨_, rfl⟩); omega
      obtain ⟨c, hc⟩ := hdvd
      have hc1 : c = 1 := by nlinarith
      rw [hc1, mul_one] at hc
      exact hno ⟨i₀, hi₀1, by simpa, by
        rw [getD_zero_eq, dite_eq_left (by rw [List.length_ofFn]; exact hlast)]; simp [hc]⟩
    · rw [dite_eq_right hlast, add_zero] at hdvd
      have hpos : 0 < x ⟨i₀ - 1, by omega⟩ :=
        hv.2.1 (x ⟨i₀ - 1, by omega⟩) (List.mem_ofFn.mpr ⟨_, rfl⟩)
      have heq : x ⟨i₀, hi₀k⟩ = x ⟨i₀ - 1, by omega⟩ :=
        Nat.le_antisymm (Nat.le_of_dvd hpos hdvd) hi₀le
      exact hno ⟨i₀, hi₀1, by simpa, by
        rw [getD_zero_eq, dite_eq_right (by rw [List.length_ofFn]; exact hlast)]; simp [heq]⟩
  · intro hanti ⟨i, hi1, hi, hsum⟩
    simp only [List.length_ofFn, List.getElem_ofFn] at hi hsum
    have hlt := hanti (Fin.lt_def.mpr (show i - 1 < i by omega) : ⟨i - 1, by omega⟩ < ⟨i, hi⟩)
    omega

/-- An arithmetical structure on $\mathcal{P}_{m,n}$ has no smoothable vertices if and only if
it is smooth. -/
theorem not_hasSmoothableVertex_iff_isSmoothCP {m n : ℕ} (p : ArithCP m n) :
    ¬ HasSmoothableVertex p ↔ IsSmoothCP p := by
  rw [hasSmoothableVertex_def, not_or, isSmoothCP_def,
    not_hasSmoothableArm_iff_strictAnti p.1.1 (isValidArm_left p),
    not_hasSmoothableArm_iff_strictAnti p.1.2 (isValidArm_right p)]

/-- One-step smoothing on the $a$-arm (Definition 2.1): if `HasSmoothableArm (List.ofFn p.1.1)`,
then `2 ≤ m` and there exists `q : ArithCP (m - 1) n` with
`SmoothStepCP ⟨(m, n), p⟩ ⟨(m - 1, n), q⟩`. -/
theorem exists_smoothStepCP_left {m n : ℕ} (p : ArithCP m n)
    (h : HasSmoothableArm (List.ofFn p.1.1)) :
    2 ≤ m ∧ ∃ q : ArithCP (m - 1) n, SmoothStepCP ⟨(m, n), p⟩ ⟨(m - 1, n), q⟩ := by
  obtain ⟨ys, hstep⟩ := (hasSmoothableArm_iff_exists _).mp h
  have hlen : ys.length = m - 1 := by
    have := hstep.length
    simp only [List.length_ofFn] at this
    omega
  have hvalidA : IsValidArm (2 * (List.ofFn p.1.2).getD 0 0) ys :=
    hstep.valid (isValidArm_left p)
  have hm2 : 2 ≤ m := by
    have := hvalidA.1
    omega
  have hgcd : Nat.gcd (ys.foldr Nat.gcd 0) ((List.ofFn p.1.2).foldr Nat.gcd 0) = 1 := by
    rw [hstep.gcd]
    obtain ⟨_, _, _, _, hg, _, _⟩ := (isArithCP_def _ _ _ _).mp p.2
    simpa [finset_gcd_eq_list_foldr] using hg
  let q0 := arithCPOfValidLists hvalidA (isValidArm_right p) rfl (by rw [hstep.head_eq]) hgcd
  obtain ⟨q, hq1', hq2'⟩ := arithCP_of_eq_length hlen (List.length_ofFn (f := p.1.2)) q0
  have hq1 : List.ofFn q.1.1 = ys := by
    simpa [q0, arithCPOfValidLists, list_ofFn_getElem_eq] using hq1'
  have hq2 : List.ofFn q.1.2 = List.ofFn p.1.2 := by
    simpa [q0, arithCPOfValidLists, list_ofFn_getElem_eq] using hq2'
  exact ⟨hm2, q, Or.inl ⟨by simpa [hq1] using hstep, hq2.symm⟩⟩

/-- One-step smoothing on the $b$-arm (Definition 2.1): if `HasSmoothableArm (List.ofFn p.1.2)`,
then `2 ≤ n` and there exists `q : ArithCP m (n - 1)` with
`SmoothStepCP ⟨(m, n), p⟩ ⟨(m, n - 1), q⟩`. -/
theorem exists_smoothStepCP_right {m n : ℕ} (p : ArithCP m n)
    (h : HasSmoothableArm (List.ofFn p.1.2)) :
    2 ≤ n ∧ ∃ q : ArithCP m (n - 1), SmoothStepCP ⟨(m, n), p⟩ ⟨(m, n - 1), q⟩ := by
  obtain ⟨hn2, q', hstep'⟩ :=
    exists_smoothStepCP_left ((arithCP_symm_equiv m n) p) (by simpa using h)
  have hp : arithCP_symm_equiv n m ((arithCP_symm_equiv m n) p) = p := by ext <;> simp
  exact ⟨hn2, (arithCP_symm_equiv (n - 1) m) q', by simpa [hp] using smoothStepCP_symm hstep'⟩

/-- Constructive Definition 2.1 smoothing step: any `p : ArithCP m n` with a smoothable vertex
admits a single smoothing step to either `ArithCP (m - 1) n` or `ArithCP m (n - 1)`. -/
theorem exists_smoothStepCP_of_hasSmoothableVertex {m n : ℕ} (p : ArithCP m n)
    (h : HasSmoothableVertex p) :
    (2 ≤ m ∧ ∃ q : ArithCP (m - 1) n, SmoothStepCP ⟨(m, n), p⟩ ⟨(m - 1, n), q⟩) ∨
      (2 ≤ n ∧ ∃ q : ArithCP m (n - 1), SmoothStepCP ⟨(m, n), p⟩ ⟨(m, n - 1), q⟩) := by
  rcases (hasSmoothableVertex_def p).mp h with hL | hR
  · exact Or.inl (exists_smoothStepCP_left p hL)
  · exact Or.inr (exists_smoothStepCP_right p hR)

private lemma fig3MiddleCP14_valid : IsArithCP 1 4 ![1] ![5, 8, 3, 1] := by
  rw [isArithCP_iff (by decide : 1 ≤ 1) (by decide : 1 ≤ 4)]
  refine ⟨fun i ↦ by fin_cases i; decide, fun j ↦ by fin_cases j <;> decide,
    by decide, fun i ↦ by fin_cases i; simp [armNeighborSum_def],
    fun j ↦ by fin_cases j <;> simp [armNeighborSum_def]⟩

/-- Intermediate $\mathcal{P}_{1,4}$ structure `(![1], ![5, 8, 3, 1])` in Figure 3 after leaf
smoothing `b_5 = 1`. -/
def fig3MiddleCP14 : ArithCP 1 4 := ⟨(![1], ![5, 8, 3, 1]), fig3MiddleCP14_valid⟩

private lemma fig3SmoothCP13_valid : IsArithCP 1 3 ![1] ![5, 3, 1] := by
  rw [isArithCP_iff (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)]
  refine ⟨fun i ↦ by fin_cases i; decide, fun j ↦ by fin_cases j <;> decide,
    by decide, fun i ↦ by fin_cases i; simp [armNeighborSum_def],
    fun j ↦ by fin_cases j <;> simp [armNeighborSum_def]⟩

/-- Smooth $\mathcal{P}_{1,3}$ ancestor `(![1], ![5, 3, 1])` of `fig2NonSmoothCP15` in
Figure 3. -/
def fig3SmoothCP13 : ArithCP 1 3 := ⟨(![1], ![5, 3, 1]), fig3SmoothCP13_valid⟩

theorem fig3SmoothCP13_isSmooth : IsSmoothCP fig3SmoothCP13 := by
  rw [isSmoothCP_def]
  exact ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [fig3SmoothCP13]⟩

theorem fig3_step_one :
    SmoothStepCP ⟨(1, 5), arithStructDoubledPathEquiv (by decide) (by decide) fig2NonSmoothCP15⟩
      ⟨(1, 4), fig3MiddleCP14⟩ := by
  have hfig : (arithStructDoubledPathEquiv (by decide) (by decide) fig2NonSmoothCP15).1 =
      (![1], ![5, 8, 3, 1, 1]) := fig2NonSmoothCP15_def
  refine Or.inr ⟨?_, 4, by decide, ?_, ?_, ?_⟩
  · simp [hfig, fig3MiddleCP14]
  · simp [hfig]
  · simp [hfig]
  · simp [hfig, fig3MiddleCP14]

theorem fig3_step_two :
    SmoothStepCP ⟨(1, 4), fig3MiddleCP14⟩ ⟨(1, 3), fig3SmoothCP13⟩ := by
  refine Or.inr ⟨rfl, 1, by decide, by simp [fig3MiddleCP14], ?_, ?_⟩
  · simp [fig3MiddleCP14]
  · simp [fig3MiddleCP14, fig3SmoothCP13]

theorem fig3_isAncestor :
    IsAncestorCP fig3SmoothCP13
      (arithStructDoubledPathEquiv (by decide) (by decide) fig2NonSmoothCP15) :=
  Relation.ReflTransGen.tail (Relation.ReflTransGen.single fig3_step_one) fig3_step_two

end ArmSmoothing

end Papers.arxiv_1903_01398

