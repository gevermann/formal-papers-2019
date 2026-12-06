module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bournez and Arnaud Durand, "Recursion
   Schemes, Discrete Differential Equations and Characterization of Polynomial Time Computations",
   lipics-mfcs-2019-23, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.23. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.Polynomial.Monotone
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.lipics_mfcs_2019_23.DiscreteCalculus
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restricted Recursion, L-ODEs, and Linear Length-ODEs (Section 5)

Formalizes Section 5 of Bournez & Durand (MFCS 2019):
- `lodeSol`, `IsLODE`, `jumpList`, `jumpCount`, `jumpEnum` (Definitions 21 & 23).
- `lode_eq_add_jumpIntegral`: jump-integral representation (Lemma 24).
- `not_alternativeView_literal` and `alternativeView_jumpIndex`: counterexample to the literal
  `F(L(x, y), y)` phrasing of Lemma 26 and repaired jump-count reindexing.
- `not_polyTime_of_linearODE_selfLength` and `computableInPolyTime_linearODE`: counterexample to
  the literal `ℓ(‖f‖)` term in Condition 2 of Lemma 28 and repaired polynomial-time theorem.
- `SgPoly`, `SgPoly.degInFin`, `EssentiallyLinearODEData`, `IsLinearLODE` (Defs 29, 30, 32).
- `computableInPolyTime_linearLODE`: polynomial-time computability of linear `L`-ODEs (Lemma 33).
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing.MultiTapeTM ComputableInPolyTime Cslib

/-! ### L-ODEs and Jumps (Definitions 21 & 23, Lemmas 24 & 26) -/

/-- One step of the discrete `L`-ODE `Δ f / Δ L = h(f, x, y)` (Definition 21). -/
@[expose] def lodeStep {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ))
    (acc : Fin d → ℤ) (t : ℕ) (y : Fin p → ℕ) : Fin d → ℤ :=
  fun i => acc i + (L (t + 1) y - L t y) * h acc t y i

theorem lodeStep_eq {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ))
    (acc : Fin d → ℤ) (t : ℕ) (y : Fin p → ℕ) :
    lodeStep L h acc t y = fun i => acc i + (L (t + 1) y - L t y) * h acc t y i := rfl

/-- Solution `f : ℕ → (Fin p → ℕ) → (Fin d → ℤ)` to the `L`-ODE IVP (Definition 21). -/
@[expose] def lodeSol {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (g : (Fin p → ℕ) → (Fin d → ℤ))
    (h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ)) :
    ℕ → (Fin p → ℕ) → (Fin d → ℤ)
  | 0, y => g y
  | x + 1, y => lodeStep L h (lodeSol L g h x y) x y

@[simp]
theorem lodeSol_zero {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (g : (Fin p → ℕ) → (Fin d → ℤ))
    (h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ)) (y : Fin p → ℕ) :
    lodeSol L g h 0 y = g y := rfl

@[simp]
theorem lodeSol_succ {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (g : (Fin p → ℕ) → (Fin d → ℤ))
    (h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ)) (x : ℕ) (y : Fin p → ℕ) :
    lodeSol L g h (x + 1) y = lodeStep L h (lodeSol L g h x y) x y := rfl

/-- Predicate stating that `f` solves `Δ f(x, y) = Δ L(x, y) · h(f(x, y), x, y)`
(Definition 21). -/
@[expose] def IsLODE {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ))
    (f : ℕ → (Fin p → ℕ) → (Fin d → ℤ)) : Prop :=
  ∀ x y, f (x + 1) y = lodeStep L h (f x y) x y

theorem isLODE_lodeSol {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (g : (Fin p → ℕ) → (Fin d → ℤ))
    (h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ)) :
    IsLODE L h (lodeSol L g h) :=
  fun _ _ => rfl

/-- Uniqueness for `L`-ODE initial value problems. -/
theorem isLODE_eq_lodeSol {p d : ℕ} {L : ℕ → (Fin p → ℕ) → ℤ}
    {h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ)}
    {f : ℕ → (Fin p → ℕ) → (Fin d → ℤ)} (hf : IsLODE L h f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = lodeSol L (fun y' => f 0 y') h x y := by
  induction x with
  | zero => rfl
  | succ x ih => rw [hf x y, lodeSol_succ, ih]

/-- Sorted list of jump indices `{i < x | L(i + 1, y) ≠ L(i, y)}` (Definition 23). -/
@[expose] def jumpList {p : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ) (x : ℕ) (y : Fin p → ℕ) : List ℕ :=
  (List.range x).filter (fun i => decide (L (i + 1) y ≠ L i y))

theorem jumpList_eq {p : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    jumpList L x y = (List.range x).filter (fun i => decide (L (i + 1) y ≠ L i y)) := rfl

/-- Number of jumps `J_L(x, y)` before `x` (Definition 23). -/
@[expose] def jumpCount {p : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ) (x : ℕ) (y : Fin p → ℕ) : ℕ :=
  (jumpList L x y).length

/-- Increasing enumeration `α(u)` of `Jump_L(x, y)` (Definition 23). -/
@[expose] def jumpEnum {p : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ) (x : ℕ) (y : Fin p → ℕ) (u : ℕ) : ℕ :=
  (jumpList L x y).getD u 0

@[simp]
theorem jumpList_zero {p : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) :
    jumpList L 0 y = [] := rfl

theorem mem_jumpList {p : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ) (x : ℕ) (y : Fin p → ℕ) (i : ℕ) :
    i ∈ jumpList L x y ↔ i < x ∧ L (i + 1) y ≠ L i y := by
  simp [jumpList, List.mem_filter, List.mem_range]

theorem jumpList_succ_eq {p : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    jumpList L (x + 1) y =
      if L (x + 1) y = L x y then jumpList L x y else jumpList L x y ++ [x] := by
  simp only [jumpList, List.range_succ, List.filter_append]
  by_cases h : L (x + 1) y = L x y <;> simp [h]

theorem jumpList_pairwise_lt {p : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    (jumpList L x y).Pairwise (· < ·) := by
  refine List.Pairwise.filter _ ?_
  exact List.pairwise_lt_range

theorem jumpEnum_lt_of_lt {p : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ) (x : ℕ) (y : Fin p → ℕ)
    {u v : ℕ} (hu : u < v) (hv : v < jumpCount L x y) :
    jumpEnum L x y u < jumpEnum L x y v := by
  have hu' : u < (jumpList L x y).length := hu.trans hv
  have hv' : v < (jumpList L x y).length := hv
  simp only [jumpEnum, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu',
    List.getElem?_eq_getElem hv', Option.getD_some]
  exact (jumpList_pairwise_lt L x y).rel_get_of_lt hu

theorem jumpEnum_succ_prefix {p : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ) (x : ℕ) (y : Fin p → ℕ)
    (hjump : L (x + 1) y ≠ L x y) :
    (∀ u < jumpCount L x y, jumpEnum L (x + 1) y u = jumpEnum L x y u) ∧
      jumpEnum L (x + 1) y (jumpCount L x y) = x := by
  have hlist : jumpList L (x + 1) y = jumpList L x y ++ [x] := by
    simp [jumpList_succ_eq, hjump]
  constructor
  · intro u hu
    simp only [jumpEnum, hlist, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hu]
  · simp only [jumpEnum, jumpCount, hlist, List.getD_eq_getElem?_getD,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some]

/-- Folding `lodeStep` along `jumpList L x y` computes `f x y`. -/
theorem isLODE_eq_foldl {p d : ℕ} {L : ℕ → (Fin p → ℕ) → ℤ}
    {h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ)}
    {f : ℕ → (Fin p → ℕ) → (Fin d → ℤ)} (hf : IsLODE L h f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = (jumpList L x y).foldl (fun acc t => lodeStep L h acc t y) (f 0 y) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [hf x y, jumpList_succ_eq]
    by_cases heq : L (x + 1) y = L x y
    · simp only [heq, ↓reduceIte, ← ih]
      funext i
      simp [lodeStep, heq]
    · simp only [heq, ↓reduceIte, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]

/-- Jump-integral representation (Lemma 24):
`f(x, y) = f(0, y) + ∑_{u < J_L(x, y)} ΔL(α(u), y) · h(f(α(u), y), α(u), y)`. -/
theorem lode_eq_add_jumpIntegral {p d : ℕ} {L : ℕ → (Fin p → ℕ) → ℤ}
    {h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ)}
    {f : ℕ → (Fin p → ℕ) → (Fin d → ℤ)} (hf : IsLODE L h f) (x : ℕ) (y : Fin p → ℕ) :
    f x y = f 0 y + discreteIntegralNat
      (fun u => fun i =>
        (L (jumpEnum L x y u + 1) y - L (jumpEnum L x y u) y) *
          h (f (jumpEnum L x y u) y) (jumpEnum L x y u) y i)
      0 (jumpCount L x y) := by
  induction x with
  | zero => simp [jumpCount]
  | succ x ih =>
    by_cases heq : L (x + 1) y = L x y
    · have hlist : jumpList L (x + 1) y = jumpList L x y := by
        simp [jumpList_succ_eq, heq]
      have hcnt : jumpCount L (x + 1) y = jumpCount L x y := by simp [jumpCount, hlist]
      have henum : ∀ u, jumpEnum L (x + 1) y u = jumpEnum L x y u := fun u => by
        simp [jumpEnum, hlist]
      rw [hf x y, ih]
      funext i
      simp only [lodeStep, heq, sub_self, zero_mul, add_zero, hcnt, henum, Pi.add_apply]
    · have hlist : jumpList L (x + 1) y = jumpList L x y ++ [x] := by
        simp [jumpList_succ_eq, heq]
      have hcnt : jumpCount L (x + 1) y = jumpCount L x y + 1 := by
        simp [jumpCount, hlist]
      obtain ⟨hpref, hlast⟩ := jumpEnum_succ_prefix L x y heq
      rw [hf x y]
      funext i
      have hsum :
          discreteIntegralNat
            (fun u => fun i =>
              (L (jumpEnum L (x + 1) y u + 1) y - L (jumpEnum L (x + 1) y u) y) *
                h (f (jumpEnum L (x + 1) y u) y) (jumpEnum L (x + 1) y u) y i)
            0 (jumpCount L (x + 1) y) i =
          discreteIntegralNat
            (fun u => fun i =>
              (L (jumpEnum L x y u + 1) y - L (jumpEnum L x y u) y) *
                h (f (jumpEnum L x y u) y) (jumpEnum L x y u) y i)
            0 (jumpCount L x y) i +
          (L (x + 1) y - L x y) * h (f x y) x y i := by
        rw [hcnt]
        simp only [discreteIntegralNat_eq, Nat.zero_le, ↓reduceIte, Finset.sum_apply]
        rw [Finset.sum_Ico_succ_top (Nat.zero_le _)]
        have hcongr :
            ∑ u ∈ Finset.Ico 0 (jumpCount L x y),
              (L (jumpEnum L (x + 1) y u + 1) y - L (jumpEnum L (x + 1) y u) y) *
                h (f (jumpEnum L (x + 1) y u) y) (jumpEnum L (x + 1) y u) y i =
            ∑ u ∈ Finset.Ico 0 (jumpCount L x y),
              (L (jumpEnum L x y u + 1) y - L (jumpEnum L x y u) y) *
                h (f (jumpEnum L x y u) y) (jumpEnum L x y u) y i := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.mem_Ico] at hu
          rw [hpref u hu.2]
        rw [hcongr, hlast]
      have hfx := congrFun ih i
      simp only [Pi.add_apply] at hfx ⊢
      rw [hsum, ← add_assoc, ← hfx]
      rfl

/-- Literal Lemma 26 counterexample: with `L(x) = x.size`, `h(v, x, y) = x`, and `f(0) = 0`,
indexing `F` by value `L(x, y)` fails at `x = 4` (`f 4 = 4 ≠ 1 = F (L 4)`). -/
theorem not_alternativeView_literal :
    let L : ℕ → (Fin 1 → ℕ) → ℤ := fun x _ => (x.size : ℤ)
    let g : (Fin 1 → ℕ) → (Fin 1 → ℤ) := fun _ _ => 0
    let h : (Fin 1 → ℤ) → ℕ → (Fin 1 → ℕ) → (Fin 1 → ℤ) := fun _ x _ _ => (x : ℤ)
    let f := lodeSol L g h
    let F := lodeSol L (fun y => f (L 0 y).toNat y) h
    f 4 (fun _ => 0) 0 ≠ F (L 4 (fun _ => 0)).toNat (fun _ => 0) 0 := by
  decide

/-- Repaired Lemma 26: `f(x, y)` equals the jump-indexed fold `F(J_L(x, y), y)`, obtained by
stepping along the sorted jump list `jumpList L x y`. -/
theorem alternativeView_jumpIndex {p d : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (g : (Fin p → ℕ) → (Fin d → ℤ))
    (h : (Fin d → ℤ) → ℕ → (Fin p → ℕ) → (Fin d → ℤ)) (x : ℕ) (y : Fin p → ℕ) :
    let F : ℕ → Fin d → ℤ :=
      Nat.rec (g y) (fun u acc => lodeStep L h acc (jumpEnum L x y u) y)
    lodeSol L g h x y = F (jumpCount L x y) := by
  intro F
  have hfold :
      ∀ (l : List ℕ) (init : Fin d → ℤ),
        l.foldl (fun acc t => lodeStep L h acc t y) init =
          Nat.rec init (fun u acc => lodeStep L h acc (l.getD u 0) y) l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro init; simp
    | append_singleton l a ih =>
      intro init
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
        List.length_singleton]
      have hrec :
          Nat.rec (motive := fun _ => Fin d → ℤ) init
            (fun u acc => lodeStep L h acc ((l ++ [a]).getD u 0) y) l.length =
          Nat.rec (motive := fun _ => Fin d → ℤ) init
            (fun u acc => lodeStep L h acc (l.getD u 0) y) l.length := by
        clear ih
        have step_eq : ∀ k ≤ l.length,
            Nat.rec (motive := fun _ => Fin d → ℤ) init
              (fun u acc => lodeStep L h acc ((l ++ [a]).getD u 0) y) k =
            Nat.rec (motive := fun _ => Fin d → ℤ) init
              (fun u acc => lodeStep L h acc (l.getD u 0) y) k := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk =>
            have hk_lt : k < l.length := hk
            have hget : (l ++ [a]).getD k 0 = l.getD k 0 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk_lt]
            simp only [ihk (Nat.le_of_lt hk_lt), hget]
        exact step_eq l.length le_rfl
      have hlast : (l ++ [a]).getD l.length 0 = a := by
        simp [List.getD_eq_getElem?_getD]
      change lodeStep L h
          (Nat.rec init (fun u acc => lodeStep L h acc (l.getD u 0) y) l.length) a y =
        lodeStep L h
          (Nat.rec init (fun u acc => lodeStep L h acc ((l ++ [a]).getD u 0) y) l.length)
          ((l ++ [a]).getD l.length 0) y
      rw [hrec, hlast]
  rw [isLODE_eq_foldl (isLODE_lodeSol L g h) x y]
  exact hfold (jumpList L x y) (g y)

/-! ### Linear Discrete ODEs: Literal Counterexample & Polynomial-Time Theorem (Lemma 28) -/

private theorem two_mul_lt_two_pow {n : ℕ} (hn : 3 ≤ n) : 2 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk4 : 2 < 2 ^ k := (by omega : 2 < 2 * k).trans ih
    rw [Nat.pow_succ, Nat.mul_two]
    omega

private theorem exists_lt_two_pow_mul_pow (c d : ℕ) :
    ∃ x : ℕ, c * (x + 1) ^ d < 2 ^ x := by
  let a := max 3 (max c (d + 1))
  let k := 2 * a
  have ha3 : 3 ≤ a := le_max_left _ _
  have hca : c ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have hda : d + 1 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have h2a : 2 * a < 2 ^ a := two_mul_lt_two_pow ha3
  have hk2 : k * k < 2 ^ k := by
    have hpow : 2 ^ k = 2 ^ a * 2 ^ a := by
      dsimp only [k]
      rw [Nat.two_mul, Nat.pow_add]
    rw [hpow]
    exact Nat.mul_lt_mul'' h2a h2a
  have hc_lt : c < 2 ^ k := by
    have ha_pow : 2 ^ a < 2 ^ k :=
      Nat.pow_lt_pow_right (by decide) (by dsimp only [k]; omega)
    omega
  have hx1_lt : k * (d + 1) + 1 ≤ 2 ^ k := by
    have hkd : k * (d + 1) + 1 ≤ k * k := by
      have hk_pos : 1 ≤ k := by dsimp only [k]; omega
      have hle : k * (d + 1) + 1 ≤ k * a + a := by
        nlinarith
      have ha_k : a ≤ k := by dsimp only [k]; omega
      have hk_split : k * k = k * a + k * a := by
        dsimp only [k]
        ring
      nlinarith
    exact hkd.trans hk2.le
  refine ⟨k * (d + 1), ?_⟩
  have hpow_pos : 0 < (2 ^ k) ^ d := Nat.pow_pos Nat.one_le_two_pow
  calc c * (k * (d + 1) + 1) ^ d
      ≤ c * (2 ^ k) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hx1_lt d)
    _ < 2 ^ k * (2 ^ k) ^ d := Nat.mul_lt_mul_of_pos_right hc_lt hpow_pos
    _ = (2 ^ k) ^ (d + 1) := by rw [pow_succ']
    _ = 2 ^ (k * (d + 1)) := by rw [← pow_mul]

/-- Counterexample to the literal Condition 2 of Lemma 28 containing `+ ℓ(‖f‖)`:
the system `f(0) = 2`, `f'(x) = f(x) · f(x)` has `A(v) = v` (`ℓ(‖A(v)‖) ≤ ℓ(‖v‖)` and `B = 0`),
with `G, A, B` polynomial-time computable, yet `f(x) ≥ 2 ^ (2 ^ x)` is not computable in
polynomial time in `x`. -/
theorem not_polyTime_of_linearODE_selfLength :
    let G : (Fin 0 → ℕ) → (Fin 1 → ℤ) := fun _ _ => 2
    let A : (Fin 1 → ℤ) × ℕ × (Fin 0 → ℕ) → Matrix (Fin 1) (Fin 1) ℤ :=
      fun ⟨v, _, _⟩ _ _ => v 0
    let B : (Fin 1 → ℤ) × ℕ × (Fin 0 → ℕ) → (Fin 1 → ℤ) := fun _ _ => 0
    let f : ℕ → (Fin 1 → ℤ) :=
      Nat.rec (G Fin.elim0) (fun _ v => v + (A (v, 0, Fin.elim0)).mulVec v + B (v, 0, Fin.elim0))
    ComputableInPolyTime G (encPi encNat) (encPi encIntBin) ∧
      ComputableInPolyTime (fun q => Function.uncurry (A q))
        (encPair (encPi encIntBin) (encPair encUnary (encPi encNat))) (encPi encIntBin) ∧
      ComputableInPolyTime B
        (encPair (encPi encIntBin) (encPair encUnary (encPi encNat))) (encPi encIntBin) ∧
      (∀ v t y, (matSupNorm (A (v, t, y))).size ≤ (vecSupNorm v).size ∧
        max 1 (matSupNorm (A (v, t, y))).size ≤ max 1 (vecSupNorm v).size) ∧
      (∀ v t y, (vecSupNorm (B (v, t, y))).size ≤ (vecSupNorm v).size ∧
        max 1 (vecSupNorm (B (v, t, y))).size ≤ max 1 (vecSupNorm v).size) ∧
      (∀ x : ℕ, 2 ^ (2 ^ x) ≤ (f x 0).natAbs ∧ (0 : ℤ) ≤ f x 0) ∧
      ¬ ComputableInPolyTime (fun x : ℕ => f x 0) encUnary encIntBin := by
  dsimp only
  let G : (Fin 0 → ℕ) → (Fin 1 → ℤ) := fun _ _ => 2
  let A : (Fin 1 → ℤ) × ℕ × (Fin 0 → ℕ) → Matrix (Fin 1) (Fin 1) ℤ :=
    fun ⟨v, _, _⟩ _ _ => v 0
  let B : (Fin 1 → ℤ) × ℕ × (Fin 0 → ℕ) → (Fin 1 → ℤ) := fun _ _ => 0
  let f : ℕ → (Fin 1 → ℤ) :=
    Nat.rec (G Fin.elim0) (fun _ v => v + (A (v, 0, Fin.elim0)).mulVec v + B (v, 0, Fin.elim0))
  have hgrowth : ∀ x : ℕ, 2 ^ (2 ^ x) ≤ (f x 0).natAbs ∧ (0 : ℤ) ≤ f x 0 := by
    intro x
    induction x with
    | zero => decide
    | succ x ih =>
      obtain ⟨ihpow, _⟩ := ih
      have hstep : f (x + 1) 0 = f x 0 + f x 0 * f x 0 := by
        change (f x + (A (f x, 0, Fin.elim0)).mulVec (f x) + B (f x, 0, Fin.elim0)) 0 =
          f x 0 + f x 0 * f x 0
        simp [A, B, Matrix.mulVec, dotProduct]
      have hpos : 0 ≤ f (x + 1) 0 := by rw [hstep]; positivity
      have hsq : f x 0 * f x 0 ≤ f (x + 1) 0 := by rw [hstep]; linarith
      have hpow : 2 ^ (2 ^ x) * 2 ^ (2 ^ x) ≤ (f (x + 1) 0).natAbs := by
        have hcast : ((f x 0 * f x 0).natAbs : ℤ) ≤ (f (x + 1) 0).natAbs := by
          rw [Int.natAbs_of_nonneg (mul_self_nonneg _), Int.natAbs_of_nonneg hpos]
          exact hsq
        have hnat : (f x 0 * f x 0).natAbs ≤ (f (x + 1) 0).natAbs := Int.ofNat_le.mp hcast
        rw [Int.natAbs_mul] at hnat
        exact (Nat.mul_le_mul ihpow ihpow).trans hnat
      rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
      exact ⟨hpow, hpos⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hgrowth, ?_⟩
  · exact ComputableInPolyTime.pi fun _ => const (2 : ℤ)
  · exact ComputableInPolyTime.pi fun _ =>
      (pi_apply encIntBin (0 : Fin 1)).comp
        (fst (encPi encIntBin) (encPair encUnary (encPi encNat)))
  · exact ComputableInPolyTime.pi fun _ => const (0 : ℤ)
  · intro v t y
    have hnorm : matSupNorm (A (v, t, y)) = (v 0).natAbs := by
      rw [matSupNorm_eq]
      simp [A, Finset.sup_const]
    rw [hnorm]
    have hsz : (v 0).natAbs.size ≤ (vecSupNorm v).size :=
      Nat.size_le_size (natAbs_le_vecSupNorm v 0)
    exact ⟨hsz, by omega⟩
  · intro v t y
    have hnorm : vecSupNorm (B (v, t, y)) = 0 := by simp [vecSupNorm_eq, B]
    rw [hnorm]
    simp
  · intro hpoly
    obtain ⟨c, d, hbound⟩ := hpoly.polyBounded_length.exists_le
    obtain ⟨x, hx_lt⟩ := exists_lt_two_pow_mul_pow c d
    have hx : (encIntBin (f x 0)).length ≤ c * ((encUnary x).length + 1) ^ d := hbound x
    simp only [encUnary_apply, List.length_replicate, length_encIntBin] at hx
    have hsz : 2 ^ x < (f x 0).natAbs.size := Nat.lt_size.mpr (hgrowth x).1
    omega

/-- Additive bit-length step bound for `(1 + M) v + b`. -/
private theorem size_vecSupNorm_linearStep_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (v b : Fin d → ℤ) {sM sB : ℕ}
    (hsM : (matSupNorm M).size ≤ sM)
    (hsB : (vecSupNorm b).size ≤ (vecSupNorm v).size + sB) :
    (vecSupNorm (v + M.mulVec v + b)).size ≤
      (vecSupNorm v).size + (d.size + sM + sB + 3) := by
  have heq : v + M.mulVec v + b = (1 + M).mulVec v + b := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
  have hnorm := heq ▸ vecSupNorm_one_add_mulVec_add_le M v b
  have hsz := (Nat.size_le_size hnorm).trans (Nat.size_add_le_max _ _)
  have hcoef : (1 + d * matSupNorm M).size ≤ d.size + sM + 2 := by
    have h1 := Nat.size_add_le 1 (d * matSupNorm M)
    have h2 := Nat.size_mul_le d (matSupNorm M)
    have h1sz : Nat.size 1 = 1 := by decide
    omega
  have hmul : ((1 + d * matSupNorm M) * vecSupNorm v).size ≤
      (vecSupNorm v).size + (d.size + sM + 2) := by
    have h1 := Nat.size_mul_le (1 + d * matSupNorm M) (vecSupNorm v)
    omega
  omega

/-- Finite sum of uniformly polynomial-time `ℤ`-valued functions is polynomial-time. -/
private theorem intBin_finset_sum {α : Type} {ι : Type*} {enc : α ↪ List Bool} (s : Finset ι)
    {f : ι → α → ℤ} (hf : ∀ i ∈ s, ComputableInPolyTime (f i) enc encIntBin) :
    ComputableInPolyTime (fun a => ∑ i ∈ s, f i a) enc encIntBin := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (ComputableInPolyTime.const 0).of_enc_eq fun _ => congrArg encIntBin (by simp)
  | insert i s hi ih =>
    have hadd := (hf i (Finset.mem_insert_self i s)).intBin_add'
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact hadd.of_enc_eq fun a => congrArg encIntBin (Finset.sum_insert hi)

private theorem polyBounded_polynomial_eval {α : Type*} {size u : α → ℕ}
    (hu : PolyBounded size u) (p : Polynomial ℕ) :
    PolyBounded size (fun a => p.eval (u a)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa only [Polynomial.eval_add] using ihp.add ihq
  | monomial d c =>
    simpa only [Polynomial.eval_monomial] using (PolyBounded.const c).mul (hu.pow d)

/-- Repaired Lemma 28: if `f(0, y) = G(y)` and `Δ_x f(x, y) = A(f(x, y), x, y) f + B(f(x, y), x, y)`
where `G, A, B` are polynomial-time computable, `ℓ(‖A(v, x, y)‖) ≤ p_A(x + ℓ(y))`, and
`ℓ(‖B(v, x, y)‖) ≤ ℓ(‖v‖) + p_B(x + ℓ(y))`, then `f(x, y)` is polynomial-time computable in `x`
and the binary lengths of `y`. -/
theorem computableInPolyTime_linearODE {p d : ℕ}
    (G : (Fin p → ℕ) → (Fin d → ℤ))
    (A : (Fin d → ℤ) × ℕ × (Fin p → ℕ) → Matrix (Fin d) (Fin d) ℤ)
    (B : (Fin d → ℤ) × ℕ × (Fin p → ℕ) → (Fin d → ℤ))
    (f : ℕ → (Fin p → ℕ) → (Fin d → ℤ))
    (hf0 : ∀ y, f 0 y = G y)
    (hfstep : ∀ x y, f (x + 1) y = f x y + (A (f x y, x, y)).mulVec (f x y) + B (f x y, x, y))
    (hG : ComputableInPolyTime G (encPi encNat) (encPi encIntBin))
    (hA : ComputableInPolyTime (fun q => Function.uncurry (A q))
      (encPair (encPi encIntBin) (encPair encUnary (encPi encNat))) (encPi encIntBin))
    (hB : ComputableInPolyTime B
      (encPair (encPi encIntBin) (encPair encUnary (encPi encNat))) (encPi encIntBin))
    (pA pB : Polynomial ℕ)
    (hpA : ∀ v t y, (matSupNorm (A (v, t, y))).size ≤
      pA.eval (t + ∑ j : Fin p, (y j).size))
    (hpB : ∀ v t y, (vecSupNorm (B (v, t, y))).size ≤
      (vecSupNorm v).size + pB.eval (t + ∑ j : Fin p, (y j).size)) :
    ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => f q.1 q.2)
      (encPair encUnary (encPi encNat)) (encPi encIntBin) := by
  let State := ℕ × (Fin d → ℤ)
  let step : (Fin p → ℕ) → State → State := fun y st =>
    (st.1 + 1, st.2 + (A (st.2, st.1, y)).mulVec st.2 + B (st.2, st.1, y))
  have hstep_poly : ComputableInPolyTime (fun q : (Fin p → ℕ) × State => step q.1 q.2)
      (encPair (encPi (Index := Fin p) encNat) (encPair encUnary (encPi (Index :=
        Fin d) encIntBin)))
      (encPair encUnary (encPi (Index := Fin d) encIntBin)) := by
    let envFn : (Fin p → ℕ) × State → (Fin d → ℤ) × ℕ × (Fin p → ℕ) :=
      fun q => (q.2.2, q.2.1, q.1)
    have henv : ComputableInPolyTime envFn
        (encPair (encPi (Index := Fin p) encNat)
          (encPair encUnary (encPi (Index := Fin d) encIntBin)))
        (encPair (encPi (Index := Fin d) encIntBin)
          (encPair encUnary (encPi (Index := Fin p) encNat))) := by
      have hy : ComputableInPolyTime (fun q : (Fin p → ℕ) × State => q.1)
          (encPair (encPi (Index := Fin p) encNat)
            (encPair encUnary (encPi (Index := Fin d) encIntBin)))
          (encPi (Index := Fin p) encNat) :=
        fst (encPi (Index := Fin p) encNat)
          (encPair encUnary (encPi (Index := Fin d) encIntBin))
      have hst : ComputableInPolyTime (fun q : (Fin p → ℕ) × State => q.2)
          (encPair (encPi (Index := Fin p) encNat)
            (encPair encUnary (encPi (Index := Fin d) encIntBin)))
          (encPair encUnary (encPi (Index := Fin d) encIntBin)) :=
        snd (encPi (Index := Fin p) encNat)
          (encPair encUnary (encPi (Index := Fin d) encIntBin))
      exact hst.snd'.prod (hst.fst'.prod hy)
    have hA' := hA.comp henv
    have hB' := hB.comp henv
    have hv := (snd (encPi (Index := Fin p) encNat)
      (encPair encUnary (encPi (Index := Fin d) encIntBin))).snd'
    have ht1 : ComputableInPolyTime (fun q : (Fin p → ℕ) × State => q.2.1 + 1)
        (encPair (encPi (Index := Fin p) encNat)
          (encPair encUnary (encPi (Index := Fin d) encIntBin))) encUnary :=
      unary_add.comp ((snd (encPi (Index := Fin p) encNat)
        (encPair encUnary (encPi (Index := Fin d) encIntBin))).fst'.prod (const 1))
    have hvec : ComputableInPolyTime
        (fun q : (Fin p → ℕ) × State =>
          q.2.2 + (A (q.2.2, q.2.1, q.1)).mulVec q.2.2 + B (q.2.2, q.2.1, q.1))
        (encPair (encPi (Index := Fin p) encNat)
          (encPair encUnary (encPi (Index := Fin d) encIntBin)))
        (encPi (Index := Fin d) encIntBin) := by
      refine ComputableInPolyTime.pi fun i => ?_
      have hvi := (pi_apply encIntBin i).comp hv
      have hBi := (pi_apply encIntBin i).comp hB'
      have hsum : ComputableInPolyTime
          (fun q : (Fin p → ℕ) × State =>
            ∑ j : Fin d, A (q.2.2, q.2.1, q.1) i j * q.2.2 j)
          (encPair (encPi (Index := Fin p) encNat)
            (encPair encUnary (encPi (Index := Fin d) encIntBin))) encIntBin := by
        refine intBin_finset_sum Finset.univ fun j _ => ?_
        have hAij := (pi_apply encIntBin (i, j)).comp hA'
        have hvj := (pi_apply encIntBin j).comp hv
        exact hAij.intBin_mul' hvj
      have hall := (hvi.intBin_add' hsum).intBin_add' hBi
      exact hall.of_enc_eq fun q => congrArg encIntBin (by
        simp [envFn, Matrix.mulVec, dotProduct])
    exact ht1.prod hvec
  have hstep_iter : ∀ (y : Fin p → ℕ) (i : ℕ),
      (step y)^[i] (0, G y) = (i, f i y) := by
    intro y i
    induction i with
    | zero => simp [hf0 y]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [step, hfstep i y]
  have hnorm_iter : ∀ (x : ℕ) (y : Fin p → ℕ) (i : ℕ), i ≤ x →
      (vecSupNorm (f i y)).size ≤
        (vecSupNorm (G y)).size +
          i * (d.size + pA.eval (x + ∑ j : Fin p, (y j).size) +
            pB.eval (x + ∑ j : Fin p, (y j).size) + 3) := by
    intro x y i hi
    induction i with
    | zero => simp [hf0 y]
    | succ i ih =>
      have hi_le : i ≤ x := Nat.le_of_lt hi
      have hmono : i + ∑ j : Fin p, (y j).size ≤ x + ∑ j : Fin p, (y j).size := by omega
      have hsA : (matSupNorm (A (f i y, i, y))).size ≤
          pA.eval (x + ∑ j : Fin p, (y j).size) :=
        (hpA (f i y) i y).trans (pA.eval_mono hmono)
      have hsB : (vecSupNorm (B (f i y, i, y))).size ≤
          (vecSupNorm (f i y)).size + pB.eval (x + ∑ j : Fin p, (y j).size) :=
        (hpB (f i y) i y).trans (Nat.add_le_add_left (pB.eval_mono hmono) _)
      have h1 := size_vecSupNorm_linearStep_le (A (f i y, i, y)) (f i y) (B (f i y, i, y))
        hsA hsB
      rw [← hfstep i y] at h1
      have ih' := ih hi_le
      have hmul : (i + 1) * (d.size + pA.eval (x + ∑ j : Fin p, (y j).size) +
            pB.eval (x + ∑ j : Fin p, (y j).size) + 3) =
          i * (d.size + pA.eval (x + ∑ j : Fin p, (y j).size) +
            pB.eval (x + ∑ j : Fin p, (y j).size) + 3) +
          (d.size + pA.eval (x + ∑ j : Fin p, (y j).size) +
            pB.eval (x + ∑ j : Fin p, (y j).size) + 3) :=
        Nat.succ_mul _ _
      omega
  have hlen_y_sum : PolyBounded (fun q : ℕ × (Fin p →
    ℕ) => (encPair encUnary (encPi encNat) q).length)
      (fun q => q.1 + ∑ j : Fin p, (q.2 j).size) := by
    have hq1 : PolyBounded (fun q : ℕ × (Fin p → ℕ) => (encPair encUnary (encPi encNat) q).length)
        (fun q => q.1) := by
      refine PolyBounded.self.mono fun q => ?_
      have := length_le_encPair_left encUnary (encPi encNat) q
      simpa [encUnary_apply] using this
    have hq2 : PolyBounded (fun q : ℕ × (Fin p → ℕ) => (encPair encUnary (encPi encNat) q).length)
        (fun q => ∑ j : Fin p, (q.2 j).size) := by
      refine PolyBounded.sum Finset.univ fun j _ => ?_
      refine PolyBounded.self.mono fun q => ?_
      have h1 := length_le_encPi encNat q.2 j
      have h2 := length_le_encPair_right encUnary (encPi encNat) q
      simp only [encNat_apply, Nat.size_eq_bits_len] at h1
      exact h1.trans h2
    exact hq1.add hq2
  have hpA_bound : PolyBounded (fun q : ℕ × (Fin p →
    ℕ) => (encPair encUnary (encPi encNat) q).length)
      (fun q => pA.eval (q.1 + ∑ j : Fin p, (q.2 j).size)) :=
    polyBounded_polynomial_eval hlen_y_sum pA
  have hpB_bound : PolyBounded (fun q : ℕ × (Fin p →
    ℕ) => (encPair encUnary (encPi encNat) q).length)
      (fun q => pB.eval (q.1 + ∑ j : Fin p, (q.2 j).size)) :=
    polyBounded_polynomial_eval hlen_y_sum pB
  have hG_norm : PolyBounded (fun q : ℕ × (Fin p → ℕ) => (encPair encUnary (encPi encNat) q).length)
      (fun q => vecSupNorm (G q.2) |>.size) := by
    have hG' : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => G q.2)
        (encPair encUnary (encPi encNat)) (encPi encIntBin) :=
      hG.comp (snd encUnary (encPi encNat))
    refine hG'.polyBounded_length.mono fun q => ?_
    refine Nat.size_le.mpr ?_
    have hsup : vecSupNorm (G q.2) ≤ 2 ^ ((encPi encIntBin (G q.2)).length) - 1 := by
      refine Finset.sup_le fun i _ => ?_
      have hlen_i := length_le_encPi encIntBin (G q.2) i
      simp only [length_encIntBin] at hlen_i
      have hlt := (Nat.lt_size_self (G q.2 i).natAbs).trans_le
        (Nat.pow_le_pow_right (by decide)
          (show (G q.2 i).natAbs.size ≤ (encPi encIntBin (G q.2)).length by omega))
      omega
    have hpos : 1 ≤ 2 ^ ((encPi encIntBin (G q.2)).length) := Nat.one_le_two_pow
    omega
  let stepBound : ℕ × (Fin p → ℕ) → ℕ := fun q =>
    (vecSupNorm (G q.2)).size +
      q.1 * (d.size + pA.eval (q.1 + ∑ j : Fin p, (q.2 j).size) +
        pB.eval (q.1 + ∑ j : Fin p, (q.2 j).size) + 3)
  have hstepBound : PolyBounded
      (fun q : ℕ × (Fin p → ℕ) => (encPair encUnary (encPi encNat) q).length) stepBound := by
    have hq1 : PolyBounded
        (fun q : ℕ × (Fin p → ℕ) => (encPair encUnary (encPi encNat) q).length) Prod.fst := by
      refine PolyBounded.self.mono fun q => ?_
      have := length_le_encPair_left encUnary (encPi encNat) q
      simpa [encUnary_apply] using this
    exact hG_norm.add (hq1.mul ((((PolyBounded.const d.size).add hpA_bound).add hpB_bound).add
      (.const 3)))
  let stateBound : ℕ × (Fin p → ℕ) → ℕ := fun q =>
    2 * q.1 + 1 + d * (2 * (stepBound q + 1) + 1)
  have hstateBound : PolyBounded
      (fun q : ℕ × (Fin p → ℕ) => (encPair encUnary (encPi encNat) q).length) stateBound := by
    have hq1 : PolyBounded
        (fun q : ℕ × (Fin p → ℕ) => (encPair encUnary (encPi encNat) q).length) Prod.fst := by
      refine PolyBounded.self.mono fun q => ?_
      have := length_le_encPair_left encUnary (encPi encNat) q
      simpa [encUnary_apply] using this
    exact (((PolyBounded.const 2).mul hq1).add (.const 1)).add
      ((PolyBounded.const d).mul (((PolyBounded.const 2).mul (hstepBound.add (.const 1))).add
        (.const 1)))
  have hcount : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => q.1)
      (encPair encUnary (encPi encNat)) encUnary :=
    fst encUnary (encPi encNat)
  have hinit : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => (0, G q.2))
      (encPair encUnary (encPi encNat)) (encPair encUnary (encPi encIntBin)) :=
    (const 0).prod (hG.comp (snd encUnary (encPi encNat)))
  have hiter := iterateWith (par := Prod.snd) (count := Prod.fst)
    (init := fun q => (0, G q.2)) (step := step)
    (snd encUnary (encPi encNat)) hcount hinit hstep_poly hstateBound (fun q i hi => by
      rw [hstep_iter q.2 i]
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      have hvec_len : (encPi encIntBin (f i q.2)).length ≤ d * (2 * (stepBound q + 1) + 1) := by
        simpa using length_encPi_le encIntBin (f i q.2) (bound := stepBound q + 1) fun j => by
          rw [length_encIntBin]
          have h1 : (f i q.2 j).natAbs.size ≤ (vecSupNorm (f i q.2)).size :=
            Nat.size_le_size (natAbs_le_vecSupNorm (f i q.2) j)
          have h2 := hnorm_iter q.1 q.2 i hi
          have hmul : i * (d.size + pA.eval (q.1 + ∑ j : Fin p, (q.2 j).size) +
              pB.eval (q.1 + ∑ j : Fin p, (q.2 j).size) + 3) ≤
            q.1 * (d.size + pA.eval (q.1 + ∑ j : Fin p, (q.2 j).size) +
              pB.eval (q.1 + ∑ j : Fin p, (q.2 j).size) + 3) :=
            Nat.mul_le_mul_right _ hi
          dsimp only [stepBound]
          omega
      have h2i : i ≤ q.1 := hi
      dsimp only [stateBound]
      omega)
  have hout := (snd encUnary (encPi encIntBin)).comp hiter
  refine hout.of_enc_eq fun q => congrArg (encPi encIntBin) ?_
  simp [hstep_iter q.2 q.1]

/-! ### `sg`-Polynomial Expressions and Linear `L`-ODEs (Definitions 29, 30, 32, Lemma 33) -/

/-- A `sg`-polynomial expression over variables `V` (Definition 29). -/
inductive SgPoly (V : Type*) : Type _
  | var (v : V) : SgPoly V
  | const (c : ℤ) : SgPoly V
  | add (P Q : SgPoly V) : SgPoly V
  | sub (P Q : SgPoly V) : SgPoly V
  | mul (P Q : SgPoly V) : SgPoly V
  | sg (P : SgPoly V) : SgPoly V

namespace SgPoly

/-- Evaluate a `sg`-polynomial expression at an environment `env : V → ℤ`. -/
@[expose] def eval {V : Type*} (env : V → ℤ) : SgPoly V → ℤ
  | var v => env v
  | const c => c
  | add P Q => P.eval env + Q.eval env
  | sub P Q => P.eval env - Q.eval env
  | mul P Q => P.eval env * Q.eval env
  | sg P => sgInt (P.eval env)

theorem eval_var {V : Type*} (env : V → ℤ) (v : V) : (var v).eval env = env v := rfl
theorem eval_const {V : Type*} (env : V → ℤ) (c : ℤ) :
    (const (V := V) c).eval env = c := rfl
theorem eval_add {V : Type*} (env : V → ℤ) (P Q : SgPoly V) :
    (add P Q).eval env = P.eval env + Q.eval env := rfl
theorem eval_sub {V : Type*} (env : V → ℤ) (P Q : SgPoly V) :
    (sub P Q).eval env = P.eval env - Q.eval env := rfl
theorem eval_mul {V : Type*} (env : V → ℤ) (P Q : SgPoly V) :
    (mul P Q).eval env = P.eval env * Q.eval env := rfl
theorem eval_sg {V : Type*} (env : V → ℤ) (P : SgPoly V) :
    (sg P).eval env = sgInt (P.eval env) := rfl

/-- Degree in the distinguished `Fin d` variables `Sum.inl i` (Definition 29):
subterms inside `sg` contribute degree `0`. -/
@[expose] def degInFin {d : ℕ} {ι : Type*} : SgPoly (Fin d ⊕ ι) → ℕ
  | var (.inl _) => 1
  | var (.inr _) => 0
  | const _ => 0
  | add P Q => max P.degInFin Q.degInFin
  | sub P Q => max P.degInFin Q.degInFin
  | mul P Q => P.degInFin + Q.degInFin
  | sg _ => 0

theorem degInFin_var_inl {d : ℕ} {ι : Type*} (i : Fin d) :
    (var (V := Fin d ⊕ ι) (.inl i)).degInFin = 1 := rfl
theorem degInFin_var_inr {d : ℕ} {ι : Type*} (j : ι) :
    (var (V := Fin d ⊕ ι) (.inr j)).degInFin = 0 := rfl
theorem degInFin_const {d : ℕ} {ι : Type*} (c : ℤ) :
    (const (V := Fin d ⊕ ι) c).degInFin = 0 := rfl
theorem degInFin_add {d : ℕ} {ι : Type*} (P Q : SgPoly (Fin d ⊕ ι)) :
    (add P Q).degInFin = max P.degInFin Q.degInFin := rfl
theorem degInFin_sub {d : ℕ} {ι : Type*} (P Q : SgPoly (Fin d ⊕ ι)) :
    (sub P Q).degInFin = max P.degInFin Q.degInFin := rfl
theorem degInFin_mul {d : ℕ} {ι : Type*} (P Q : SgPoly (Fin d ⊕ ι)) :
    (mul P Q).degInFin = P.degInFin + Q.degInFin := rfl
theorem degInFin_sg {d : ℕ} {ι : Type*} (P : SgPoly (Fin d ⊕ ι)) :
    (sg P).degInFin = 0 := rfl

/-- Essential constancy in the `Fin d` variables (Definition 29). -/
@[expose] def isEssentiallyConstant {d : ℕ} {ι : Type*} (P : SgPoly (Fin d ⊕ ι)) : Prop :=
  P.degInFin = 0

end SgPoly

/-- `sgInt` on `encIntBin` is polynomial-time computable. -/
theorem intBin_sgInt : ComputableInPolyTime sgInt encIntBin encIntBin := by
  refine (intBin_isPos.ite' (const 1) (const 0)).of_enc_eq fun z => congrArg encIntBin ?_
  by_cases hz : 0 < z
  · simp [sgInt_eq, hz]
  · simp [sgInt_eq, hz]

/-- Evaluating any fixed `SgPoly V` on polynomial-time variable assignments is polynomial-time. -/
theorem sgPoly_computableInPolyTime {α : Type} {V : Type*} {encIn : α ↪ List Bool}
    {env : α → V → ℤ} (P : SgPoly V)
    (henv : ∀ v : V, ComputableInPolyTime (fun a => env a v) encIn encIntBin) :
    ComputableInPolyTime (fun a => P.eval (env a)) encIn encIntBin := by
  induction P with
  | var v => exact henv v
  | const c => exact const c
  | add P Q ihP ihQ => exact ihP.intBin_add' ihQ
  | sub P Q ihP ihQ => exact ihP.intBin_sub' ihQ
  | mul P Q ihP ihQ => exact ihP.intBin_mul' ihQ
  | sg P ih => exact intBin_sgInt.comp ih

/-- Size of a `degInFin = 0` `SgPoly` is linearly bounded in the input variable sizes,
independently of `v : Fin d → ℤ`. -/
theorem sgPoly_degZero_size_le {d : ℕ} {ι : Type*} (P : SgPoly (Fin d ⊕ ι))
    (hdeg : P.degInFin = 0) :
    ∃ c : ℕ, ∀ (v : Fin d → ℤ) (w : ι → ℤ) (B : ℕ),
      (∀ k : ι, (w k).natAbs.size ≤ B) →
      (P.eval (Sum.elim v w)).natAbs.size ≤ c * (B + 1) := by
  induction P with
  | var x =>
    cases x with
    | inl i => simp [SgPoly.degInFin] at hdeg
    | inr k =>
      refine ⟨1, fun v w B hB => ?_⟩
      simpa [SgPoly.eval] using (hB k).trans (Nat.le_add_right B 1)
  | const a =>
    refine ⟨a.natAbs.size, fun v w B _ => ?_⟩
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos B)
  | add P Q ihP ihQ =>
    simp only [SgPoly.degInFin, Nat.max_eq_zero_iff] at hdeg
    obtain ⟨cP, hP⟩ := ihP hdeg.1
    obtain ⟨cQ, hQ⟩ := ihQ hdeg.2
    refine ⟨max cP cQ + 1, fun v w B hB => ?_⟩
    have h1 := Int.size_natAbs_add_le (P.eval (Sum.elim v w)) (Q.eval (Sum.elim v w))
    have hp := hP v w B hB
    have hq := hQ v w B hB
    have hmax : max (P.eval (Sum.elim v w)).natAbs.size
        (Q.eval (Sum.elim v w)).natAbs.size ≤ (max cP cQ) * (B + 1) := by
      exact max_le (hp.trans (Nat.mul_le_mul_right _ (le_max_left cP cQ)))
        (hq.trans (Nat.mul_le_mul_right _ (le_max_right cP cQ)))
    calc (P.eval (Sum.elim v w) + Q.eval (Sum.elim v w)).natAbs.size
        ≤ max cP cQ * (B + 1) + 1 := by omega
      _ ≤ max cP cQ * (B + 1) + (B + 1) := by omega
      _ = (max cP cQ + 1) * (B + 1) := by ring
  | sub P Q ihP ihQ =>
    simp only [SgPoly.degInFin, Nat.max_eq_zero_iff] at hdeg
    obtain ⟨cP, hP⟩ := ihP hdeg.1
    obtain ⟨cQ, hQ⟩ := ihQ hdeg.2
    refine ⟨max cP cQ + 1, fun v w B hB => ?_⟩
    have h1 := Int.size_natAbs_sub_le (P.eval (Sum.elim v w)) (Q.eval (Sum.elim v w))
    have hp := hP v w B hB
    have hq := hQ v w B hB
    have hmax : max (P.eval (Sum.elim v w)).natAbs.size
        (Q.eval (Sum.elim v w)).natAbs.size ≤ (max cP cQ) * (B + 1) := by
      exact max_le (hp.trans (Nat.mul_le_mul_right _ (le_max_left cP cQ)))
        (hq.trans (Nat.mul_le_mul_right _ (le_max_right cP cQ)))
    calc (P.eval (Sum.elim v w) - Q.eval (Sum.elim v w)).natAbs.size
        ≤ max cP cQ * (B + 1) + 1 := by omega
      _ ≤ max cP cQ * (B + 1) + (B + 1) := by omega
      _ = (max cP cQ + 1) * (B + 1) := by ring
  | mul P Q ihP ihQ =>
    simp only [SgPoly.degInFin, Nat.add_eq_zero_iff] at hdeg
    obtain ⟨cP, hP⟩ := ihP hdeg.1
    obtain ⟨cQ, hQ⟩ := ihQ hdeg.2
    refine ⟨cP + cQ, fun v w B hB => ?_⟩
    have h1 := Int.size_natAbs_mul_le (P.eval (Sum.elim v w)) (Q.eval (Sum.elim v w))
    have hp := hP v w B hB
    have hq := hQ v w B hB
    calc (P.eval (Sum.elim v w) * Q.eval (Sum.elim v w)).natAbs.size
        ≤ cP * (B + 1) + cQ * (B + 1) := by omega
      _ = (cP + cQ) * (B + 1) := by ring
  | sg P _ =>
    refine ⟨1, fun v w B _ => ?_⟩
    have hle1 : (sgInt (P.eval (Sum.elim v w))).natAbs ≤ 1 := by
      by_cases h : 0 < P.eval (Sum.elim v w) <;> simp [sgInt_eq, h]
    have hsz1 : (sgInt (P.eval (Sum.elim v w))).natAbs.size ≤ 1 :=
      (Nat.size_le_size hle1).trans (by decide)
    exact hsz1.trans (by simp)

/-- Decomposition of any `SgPoly` of degree `≤ 1` in `Fin d` into an essentially linear form
`∑ j, A_j · v_j + B` with `degInFin = 0` coefficients (connecting Definitions 29 and 30). -/
theorem exists_essentiallyLinear_of_degInFin_le_one {d : ℕ} {ι : Type*}
    (P : SgPoly (Fin d ⊕ ι)) (hdeg : P.degInFin ≤ 1) :
    ∃ (A : Fin d → SgPoly (Fin d ⊕ ι)) (B : SgPoly (Fin d ⊕ ι)),
      (∀ j, (A j).degInFin = 0) ∧ B.degInFin = 0 ∧
      ∀ (v : Fin d → ℤ) (w : ι → ℤ),
        P.eval (Sum.elim v w) = ∑ j : Fin d, (A j).eval (Sum.elim v w) * v j +
          B.eval (Sum.elim v w) := by
  induction P with
  | var x =>
    cases x with
    | inl i =>
      refine ⟨fun j => if j = i then .const 1 else .const 0, .const 0,
        fun j => by by_cases hj : j = i <;> simp [hj, SgPoly.degInFin], rfl, fun v w => ?_⟩
      have hite (x : Fin d) :
          (if x = i then SgPoly.const (V := Fin d ⊕ ι) 1 else .const 0).eval (Sum.elim v w) =
            if x = i then 1 else 0 := by
        by_cases hx : x = i <;> simp [hx, SgPoly.eval]
      simp only [SgPoly.eval]
      simp_rw [hite]
      simp
    | inr k =>
      refine ⟨fun _ => .const 0, .var (.inr k), fun _ => rfl, rfl, fun v w => ?_⟩
      simp [SgPoly.eval]
  | const c =>
    refine ⟨fun _ => .const 0, .const c, fun _ => rfl, rfl, fun v w => ?_⟩
    simp [SgPoly.eval]
  | add P Q ihP ihQ =>
    simp only [SgPoly.degInFin, Nat.max_le] at hdeg
    obtain ⟨AP, BP, hAP, hBP, hevP⟩ := ihP hdeg.1
    obtain ⟨AQ, BQ, hAQ, hBQ, hevQ⟩ := ihQ hdeg.2
    refine ⟨fun j => .add (AP j) (AQ j), .add BP BQ,
      fun j => by simp [SgPoly.degInFin, hAP j, hAQ j],
      by simp [SgPoly.degInFin, hBP, hBQ], fun v w => ?_⟩
    simp only [SgPoly.eval, hevP, hevQ, add_mul, Finset.sum_add_distrib]
    ring
  | sub P Q ihP ihQ =>
    simp only [SgPoly.degInFin, Nat.max_le] at hdeg
    obtain ⟨AP, BP, hAP, hBP, hevP⟩ := ihP hdeg.1
    obtain ⟨AQ, BQ, hAQ, hBQ, hevQ⟩ := ihQ hdeg.2
    refine ⟨fun j => .sub (AP j) (AQ j), .sub BP BQ,
      fun j => by simp [SgPoly.degInFin, hAP j, hAQ j],
      by simp [SgPoly.degInFin, hBP, hBQ], fun v w => ?_⟩
    simp only [SgPoly.eval, hevP, hevQ, sub_mul, Finset.sum_sub_distrib]
    ring
  | mul P Q ihP ihQ =>
    simp only [SgPoly.degInFin] at hdeg
    rcases Nat.eq_zero_or_pos P.degInFin with hP0 | hPpos
    · have hQ1 : Q.degInFin ≤ 1 := by omega
      obtain ⟨AQ, BQ, hAQ, hBQ, hevQ⟩ := ihQ hQ1
      refine ⟨fun j => .mul P (AQ j), .mul P BQ,
        fun j => by simp [SgPoly.degInFin, hP0, hAQ j],
        by simp [SgPoly.degInFin, hP0, hBQ], fun v w => ?_⟩
      simp only [SgPoly.eval, hevQ, mul_add, Finset.mul_sum, mul_assoc]
    · have hQ0 : Q.degInFin = 0 := by omega
      have hP1 : P.degInFin ≤ 1 := by omega
      obtain ⟨AP, BP, hAP, hBP, hevP⟩ := ihP hP1
      refine ⟨fun j => .mul (AP j) Q, .mul BP Q,
        fun j => by simp [SgPoly.degInFin, hAP j, hQ0],
        by simp [SgPoly.degInFin, hBP, hQ0], fun v w => ?_⟩
      simp only [SgPoly.eval, hevP, add_mul, Finset.sum_mul]
      refine congrArg (· + BP.eval (Sum.elim v w) * Q.eval (Sum.elim v w)) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  | sg P _ =>
    refine ⟨fun _ => .const 0, .sg P, fun _ => rfl, rfl, fun v w => ?_⟩
    simp [SgPoly.eval]

/-- Auxiliary parameter variables for a linear `L`-ODE with state dim `d`, aux `h` dim `m`,
step variable `x`, and input parameters `Fin p`. -/
abbrev LinearODEAuxVar (m p : ℕ) : Type := Fin m ⊕ (Unit ⊕ Fin p)

/-- All variables of an essentially linear `L`-ODE RHS. -/
abbrev LinearODEVar (d m p : ℕ) : Type := Fin d ⊕ LinearODEAuxVar m p

/-- Build the auxiliary assignment from `(hv, x, y)`. -/
@[expose] def mkLinearAuxEnv {m p : ℕ} (hv : Fin m → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    LinearODEAuxVar m p → ℤ
  | .inl j => hv j
  | .inr (.inl ()) => (x : ℤ)
  | .inr (.inr k) => (y k : ℤ)

theorem mkLinearAuxEnv_inl {m p : ℕ} (hv : Fin m → ℤ) (x : ℕ) (y : Fin p → ℕ) (j : Fin m) :
    mkLinearAuxEnv hv x y (.inl j) = hv j := rfl

theorem mkLinearAuxEnv_inr_inl {m p : ℕ} (hv : Fin m → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    mkLinearAuxEnv hv x y (.inr (.inl ())) = (x : ℤ) := rfl

theorem mkLinearAuxEnv_inr_inr {m p : ℕ} (hv : Fin m → ℤ) (x : ℕ) (y : Fin p → ℕ) (k : Fin p) :
    mkLinearAuxEnv hv x y (.inr (.inr k)) = (y k : ℤ) := rfl

/-- An essentially linear expression `u(v, hv, x, y) = A[v, hv, x, y] · v + B[v, hv, x, y]`
where every entry of `A` and `B` has degree `0` in `v` (Definition 30). -/
structure EssentiallyLinearODEData (d m p : ℕ) where
  /-- Matrix of essentially constant `sg`-polynomial coefficients. -/
  A : Matrix (Fin d) (Fin d) (SgPoly (LinearODEVar d m p))
  /-- Vector of essentially constant `sg`-polynomial additive terms. -/
  B : Fin d → SgPoly (LinearODEVar d m p)
  /-- Every entry of `A` has degree `0` in `v`. -/
  hA_deg : ∀ i j, (A i j).degInFin = 0
  /-- Every entry of `B` has degree `0` in `v`. -/
  hB_deg : ∀ i, (B i).degInFin = 0

namespace EssentiallyLinearODEData

/-- Evaluate the essentially constant coefficient matrix `A`. -/
@[expose] def evalA {d m p : ℕ} (u : EssentiallyLinearODEData d m p)
    (v : Fin d → ℤ) (hv : Fin m → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    Matrix (Fin d) (Fin d) ℤ :=
  fun i j => (u.A i j).eval (Sum.elim v (mkLinearAuxEnv hv x y))

/-- Evaluate the essentially constant additive vector `B`. -/
@[expose] def evalB {d m p : ℕ} (u : EssentiallyLinearODEData d m p)
    (v : Fin d → ℤ) (hv : Fin m → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    Fin d → ℤ :=
  fun i => (u.B i).eval (Sum.elim v (mkLinearAuxEnv hv x y))

/-- Evaluate the essentially linear right-hand side `A · v + B`. -/
@[expose] def evalRhs {d m p : ℕ} (u : EssentiallyLinearODEData d m p)
    (v : Fin d → ℤ) (hv : Fin m → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    Fin d → ℤ :=
  (u.evalA v hv x y).mulVec v + u.evalB v hv x y

theorem evalA_eq {d m p : ℕ} (u : EssentiallyLinearODEData d m p)
    (v : Fin d → ℤ) (hv : Fin m → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    u.evalA v hv x y = fun i j => (u.A i j).eval (Sum.elim v (mkLinearAuxEnv hv x y)) := rfl

theorem evalB_eq {d m p : ℕ} (u : EssentiallyLinearODEData d m p)
    (v : Fin d → ℤ) (hv : Fin m → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    u.evalB v hv x y = fun i => (u.B i).eval (Sum.elim v (mkLinearAuxEnv hv x y)) := rfl

theorem evalRhs_eq {d m p : ℕ} (u : EssentiallyLinearODEData d m p)
    (v : Fin d → ℤ) (hv : Fin m → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    u.evalRhs v hv x y = (u.evalA v hv x y).mulVec v + u.evalB v hv x y := rfl

end EssentiallyLinearODEData

/-- Predicate that `f` is definable by a linear `L`-ODE from `(u, g, h)` (Definition 32). -/
@[expose] def IsLinearLODE {p d m : ℕ} (L : ℕ → (Fin p → ℕ) → ℤ)
    (u : EssentiallyLinearODEData d m p) (g : (Fin p → ℕ) → (Fin d → ℤ))
    (h : ℕ → (Fin p → ℕ) → (Fin m → ℤ)) (f : ℕ → (Fin p → ℕ) → (Fin d → ℤ)) : Prop :=
  (∀ y, f 0 y = g y) ∧ IsLODE L (fun v x y => u.evalRhs v (h x y) x y) f

/-- Polynomial-time computability of linear `L`-ODEs (Lemma 33):
if `f` solves a linear `L`-ODE from `(u, g, h)` and `g, h, L, jumpList L` are polynomial-time
computable (in binary on `ℕ`), then `f` is polynomial-time computable. -/
theorem computableInPolyTime_linearLODE {p d m : ℕ}
    (L : ℕ → (Fin p → ℕ) → ℤ) (u : EssentiallyLinearODEData d m p)
    (g : (Fin p → ℕ) → (Fin d → ℤ)) (h : ℕ → (Fin p → ℕ) → (Fin m → ℤ))
    (f : ℕ → (Fin p → ℕ) → (Fin d → ℤ)) (hf : IsLinearLODE L u g h f)
    (hg : ComputableInPolyTime g (encPi encNat) (encPi encIntBin))
    (hh : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => h q.1 q.2)
      (encPair encNat (encPi encNat)) (encPi encIntBin))
    (hL : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => L q.1 q.2)
      (encPair encNat (encPi encNat)) encIntBin)
    (hJ : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => jumpList L q.1 q.2)
      (encPair encNat (encPi encNat)) (encList encNat)) :
    ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => f q.1 q.2)
      (encPair encNat (encPi encNat)) (encPi encIntBin) := by
  let encXY : (ℕ × (Fin p → ℕ)) ↪ List Bool := encPair encNat (encPi encNat)
  let step : (Fin p → ℕ) → (Fin d → ℤ) → ℕ → (Fin d → ℤ) :=
    fun y acc t => lodeStep L (fun v x y' => u.evalRhs v (h x y') x y') acc t y
  let encArg : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ ↪ List Bool :=
    encPair (encPair (encPi encNat) (encPi encIntBin)) encNat
  have hstep_poly :
      ComputableInPolyTime (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ => step q.1.1 q.1.2 q.2)
        encArg (encPi encIntBin) := by
    have hy : ComputableInPolyTime (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ => q.1.1)
        encArg (encPi encNat) :=
      (fst (encPi encNat) (encPi encIntBin)).comp (fst _ _)
    have hv : ComputableInPolyTime (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ => q.1.2)
        encArg (encPi encIntBin) :=
      (snd (encPi encNat) (encPi encIntBin)).comp (fst _ _)
    have ht : ComputableInPolyTime (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ => q.2)
        encArg encNat :=
      snd _ _
    have hL0 : ComputableInPolyTime (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ => L q.2 q.1.1)
        encArg encIntBin :=
      hL.comp (ht.prod hy)
    have ht1 : ComputableInPolyTime (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ => q.2 + 1)
        encArg encNat :=
      binary_add' ht (const 1)
    have hL1 :
        ComputableInPolyTime (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ => L (q.2 + 1) q.1.1)
          encArg encIntBin :=
      hL.comp (ht1.prod hy)
    have hΔL : ComputableInPolyTime
        (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ => L (q.2 + 1) q.1.1 - L q.2 q.1.1)
        encArg encIntBin :=
      hL1.intBin_sub' hL0
    have hhv : ComputableInPolyTime (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ => h q.2 q.1.1)
        encArg (encPi encIntBin) :=
      hh.comp (ht.prod hy)
    have henv : ∀ var : LinearODEVar d m p, ComputableInPolyTime
        (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ =>
          Sum.elim q.1.2 (mkLinearAuxEnv (h q.2 q.1.1) q.2 q.1.1) var)
        encArg encIntBin := by
      intro var
      rcases var with i | j | ⟨⟨⟩⟩ | k
      · exact ((pi_apply encIntBin i).comp hv).of_enc_eq fun _ => rfl
      · exact ((pi_apply encIntBin j).comp hhv).of_enc_eq fun _ => rfl
      · exact (intBin_natCast.comp ht).of_enc_eq fun _ => rfl
      · exact (intBin_natCast.comp ((pi_apply encNat k).comp hy)).of_enc_eq fun _ => rfl
    refine ComputableInPolyTime.pi fun i => ?_
    have hvi := (pi_apply encIntBin i).comp hv
    have hBi : ComputableInPolyTime
        (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ => u.evalB q.1.2 (h q.2 q.1.1) q.2 q.1.1 i)
        encArg encIntBin :=
      sgPoly_computableInPolyTime (u.B i) henv
    have hAx : ComputableInPolyTime
        (fun q : ((Fin p → ℕ) × (Fin d → ℤ)) × ℕ =>
          ∑ j : Fin d, u.evalA q.1.2 (h q.2 q.1.1) q.2 q.1.1 i j * q.1.2 j)
        encArg encIntBin := by
      refine intBin_finset_sum Finset.univ fun j _ => ?_
      have hAij := sgPoly_computableInPolyTime (u.A i j) henv
      have hvj := (pi_apply encIntBin j).comp hv
      exact hAij.intBin_mul' hvj
    have hrhs := hAx.intBin_add' hBi
    have hfull := hvi.intBin_add' (hΔL.intBin_mul' hrhs)
    exact hfull.of_enc_eq fun q => congrArg encIntBin (by
      simp [step, lodeStep, EssentiallyLinearODEData.evalRhs, Matrix.mulVec, dotProduct])
  -- Uniform size bounds for `u.A` and `u.B` coefficients independent of state `v`.
  have hA_coeff : ∃ cA : ℕ, ∀ (i j : Fin d) (v : Fin d → ℤ) (w : LinearODEAuxVar m p → ℤ)
      (B : ℕ), (∀ k, (w k).natAbs.size ≤ B) →
      ((u.A i j).eval (Sum.elim v w)).natAbs.size ≤ cA * (B + 1) := by
    choose cMat hcMat using fun i j => sgPoly_degZero_size_le (u.A i j) (u.hA_deg i j)
    refine ⟨Finset.univ.sup (fun ij : Fin d × Fin d => cMat ij.1 ij.2),
      fun i j v w B hB => ?_⟩
    have h1 := hcMat i j v w B hB
    have hle : cMat i j ≤ Finset.univ.sup (fun ij : Fin d × Fin d => cMat ij.1 ij.2) :=
      Finset.le_sup (f := fun ij : Fin d × Fin d => cMat ij.1 ij.2) (Finset.mem_univ (i, j))
    exact h1.trans (Nat.mul_le_mul_right _ hle)
  have hB_coeff : ∃ cB : ℕ, ∀ (i : Fin d) (v : Fin d → ℤ) (w : LinearODEAuxVar m p → ℤ)
      (B : ℕ), (∀ k, (w k).natAbs.size ≤ B) →
      ((u.B i).eval (Sum.elim v w)).natAbs.size ≤ cB * (B + 1) := by
    choose cVec hcVec using fun i => sgPoly_degZero_size_le (u.B i) (u.hB_deg i)
    refine ⟨Finset.univ.sup cVec, fun i v w B hB => ?_⟩
    exact (hcVec i v w B hB).trans
      (Nat.mul_le_mul_right _ (Finset.le_sup (f := cVec) (Finset.mem_univ i)))
  obtain ⟨cA, hcA⟩ := hA_coeff
  obtain ⟨cB, hcB⟩ := hB_coeff
  -- Polynomial bounds on jump list length, auxiliary values, and `ΔL` across all `t ∈ jumpList L x
  -- y`.
  obtain ⟨cL, dL, hL_poly⟩ := hL.polyBounded_length.exists_le
  obtain ⟨ch, dh, hh_poly⟩ := hh.polyBounded_length.exists_le
  let lenJ : ℕ × (Fin p → ℕ) → ℕ := fun q => (encList encNat (jumpList L q.1 q.2)).length
  have hlenJ_poly : PolyBounded (fun q => (encXY q).length) lenJ := hJ.polyBounded_length
  let Baux : ℕ × (Fin p → ℕ) → ℕ := fun q =>
    2 * (lenJ q + 2) + 1 + (encXY q).length +
      ch * (2 * (lenJ q + 2) + 1 + (encXY q).length + 1) ^ dh
  have hBaux_poly : PolyBounded (fun q => (encXY q).length) Baux := by
    dsimp only [Baux]
    exact ((((PolyBounded.const 2).mul (hlenJ_poly.add (.const 2))).add (.const 1)).add
      PolyBounded.self).add
      ((PolyBounded.const ch).mul
        ((((((PolyBounded.const 2).mul (hlenJ_poly.add (.const 2))).add (.const 1)).add
          PolyBounded.self).add (.const 1)).pow dh))
  let S_ΔL : ℕ × (Fin p → ℕ) → ℕ := fun q =>
    cL * (2 * (lenJ q + 2) + 1 + (encXY q).length + 1) ^ dL +
      cL * (2 * (lenJ q + 2) + 1 + (encXY q).length + 1) ^ dL + 1
  have hΔL_poly : PolyBounded (fun q => (encXY q).length) S_ΔL := by
    dsimp only [S_ΔL]
    have hterm : PolyBounded (fun q => (encXY q).length)
        (fun q => cL * (2 * (lenJ q + 2) + 1 + (encXY q).length + 1) ^ dL) :=
      (PolyBounded.const cL).mul
        ((((((PolyBounded.const 2).mul (hlenJ_poly.add (.const 2))).add (.const 1)).add
          PolyBounded.self).add (.const 1)).pow dL)
    exact (hterm.add hterm).add (.const 1)
  have haux_bound : ∀ (q : ℕ × (Fin p → ℕ)) (t : ℕ), t ∈ jumpList L q.1 q.2 →
      (∀ k : LinearODEAuxVar m p, (mkLinearAuxEnv (h t q.2) t q.2 k).natAbs.size ≤ Baux q) ∧
        (L (t + 1) q.2 - L t q.2).natAbs.size ≤ S_ΔL q := by
    intro q t ht
    have ht_len : (encNat t).length ≤ lenJ q :=
      SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
        (jumpList L q.1 q.2) t ht
    have ht1_len : (encNat (t + 1)).length ≤ lenJ q + 2 := by
      simp only [encNat_apply, Nat.size_eq_bits_len] at ht_len ⊢
      exact (Nat.size_add_le t 1).trans (by have := Nat.size_le.mpr (by decide : 1 < 2 ^ 1); omega)
    have hy_len : (encPi encNat q.2).length ≤ (encXY q).length :=
      length_le_encPair_right encNat (encPi encNat) q
    have hty_len : (encPair encNat (encPi encNat) (t, q.2)).length ≤
        2 * (lenJ q + 2) + 1 + (encXY q).length := by
      rw [length_encPair]; dsimp only; omega
    have ht1y_len : (encPair encNat (encPi encNat) (t + 1, q.2)).length ≤
        2 * (lenJ q + 2) + 1 + (encXY q).length := by
      rw [length_encPair]; dsimp only; omega
    constructor
    · intro k
      rcases k with j | ⟨⟨⟩⟩ | k
      · have hj := length_le_encPi encIntBin (h t q.2) j
        have hh_b : ((encPi encIntBin) (h t q.2)).length ≤
            ch * ((encPair encNat (encPi encNat) (t, q.2)).length + 1) ^ dh := hh_poly (t, q.2)
        have hh_pow :
            (encPair encNat (encPi encNat) (t, q.2)).length + 1 ≤
              2 * (lenJ q + 2) + 1 + (encXY q).length + 1 := by omega
        have hj2 : (h t q.2 j).natAbs.size ≤
            ch * (2 * (lenJ q + 2) + 1 + (encXY q).length + 1) ^ dh := by
          simp only [length_encIntBin] at hj
          have hp := Nat.mul_le_mul_left ch (Nat.pow_le_pow_left hh_pow dh)
          omega
        dsimp only [mkLinearAuxEnv, Baux]
        omega
      · simp only [mkLinearAuxEnv, Int.natAbs_natCast, encNat_apply,
        Nat.size_eq_bits_len] at ht_len ⊢
        dsimp only [Baux]
        omega
      · have hk := length_le_encPi encNat q.2 k
        simp only [encNat_apply, Nat.size_eq_bits_len] at hk
        simp only [mkLinearAuxEnv, Int.natAbs_natCast]
        have hk2 : (q.2 k).size ≤ (encXY q).length := hk.trans hy_len
        dsimp only [Baux]
        omega
    · have hLt0 : (L t q.2).natAbs.size ≤
          cL * (2 * (lenJ q + 2) + 1 + (encXY q).length + 1) ^ dL := by
        have hb : (encIntBin (L t q.2)).length ≤
            cL * ((encPair encNat (encPi encNat) (t, q.2)).length + 1) ^ dL := hL_poly (t, q.2)
        have hp : (encPair encNat (encPi encNat) (t, q.2)).length + 1 ≤
            2 * (lenJ q + 2) + 1 + (encXY q).length + 1 := by omega
        simp only [length_encIntBin] at hb
        have hpow := Nat.mul_le_mul_left cL (Nat.pow_le_pow_left hp dL)
        omega
      have hLt1 : (L (t + 1) q.2).natAbs.size ≤
          cL * (2 * (lenJ q + 2) + 1 + (encXY q).length + 1) ^ dL := by
        have hb : (encIntBin (L (t + 1) q.2)).length ≤
            cL * ((encPair encNat (encPi encNat) (t + 1, q.2)).length + 1) ^ dL :=
          hL_poly (t + 1, q.2)
        have hp : (encPair encNat (encPi encNat) (t + 1, q.2)).length + 1 ≤
            2 * (lenJ q + 2) + 1 + (encXY q).length + 1 := by omega
        simp only [length_encIntBin] at hb
        have hpow := Nat.mul_le_mul_left cL (Nat.pow_le_pow_left hp dL)
        omega
      have hsub := Int.size_natAbs_sub_le (L (t + 1) q.2) (L t q.2)
      dsimp only [S_ΔL]
      omega
  let growth : ℕ × (Fin p → ℕ) → ℕ := fun q =>
    d.size + (S_ΔL q + cA * (Baux q + 1)) + (S_ΔL q + cB * (Baux q + 1)) + 3
  have hgrowth_poly : PolyBounded (fun q => (encXY q).length) growth :=
    (((PolyBounded.const d.size).add (hΔL_poly.add ((PolyBounded.const cA).mul
      (hBaux_poly.add (.const 1))))).add (hΔL_poly.add ((PolyBounded.const cB).mul
      (hBaux_poly.add (.const 1))))).add (.const 3)
  have hstep_norm : ∀ (q : ℕ × (Fin p → ℕ)) (v : Fin d → ℤ) (t : ℕ),
      t ∈ jumpList L q.1 q.2 →
      (vecSupNorm (step q.2 v t)).size ≤ (vecSupNorm v).size + growth q := by
    intro q v t ht
    obtain ⟨hw_b, hΔ_b⟩ := haux_bound q t ht
    let M : Matrix (Fin d) (Fin d) ℤ := fun i j =>
      (L (t + 1) q.2 - L t q.2) * u.evalA v (h t q.2) t q.2 i j
    let bvec : Fin d → ℤ := fun i =>
      (L (t + 1) q.2 - L t q.2) * u.evalB v (h t q.2) t q.2 i
    have hsM : (matSupNorm M).size ≤ S_ΔL q + cA * (Baux q + 1) := by
      have hsup : matSupNorm M ≤ 2 ^ (S_ΔL q + cA * (Baux q + 1)) - 1 := by
        refine Finset.sup_le ?_
        rintro ⟨i, j⟩ _
        have h1 : (M i j).natAbs =
            (L (t + 1) q.2 - L t q.2).natAbs * (u.evalA v (h t q.2) t q.2 i j).natAbs := by
          simp [M, Int.natAbs_mul]
        have hsz : (M i j).natAbs.size ≤ S_ΔL q + cA * (Baux q + 1) := by
          rw [h1]
          have hm := Nat.size_mul_le (L (t + 1) q.2 - L t q.2).natAbs
            (u.evalA v (h t q.2) t q.2 i j).natAbs
          have hA := hcA i j v (mkLinearAuxEnv (h t q.2) t q.2) (Baux q) hw_b
          exact hm.trans (Nat.add_le_add hΔ_b hA)
        have hlt := Nat.lt_size_self (M i j).natAbs |>.trans_le
          (Nat.pow_le_pow_right (by decide) hsz)
        dsimp only
        omega
      exact Nat.size_le.mpr (by
        have hpos : 1 ≤ 2 ^ (S_ΔL q + cA * (Baux q + 1)) := Nat.one_le_two_pow
        omega)
    have hsB : (vecSupNorm bvec).size ≤ (vecSupNorm v).size + (S_ΔL q + cB * (Baux q + 1)) := by
      have hsup : vecSupNorm bvec ≤ 2 ^ (S_ΔL q + cB * (Baux q + 1)) - 1 := by
        refine vecSupNorm_le fun i => ?_
        have h1 : (bvec i).natAbs =
            (L (t + 1) q.2 - L t q.2).natAbs * (u.evalB v (h t q.2) t q.2 i).natAbs := by
          simp [bvec, Int.natAbs_mul]
        have hsz : (bvec i).natAbs.size ≤ S_ΔL q + cB * (Baux q + 1) := by
          rw [h1]
          have hm := Nat.size_mul_le (L (t + 1) q.2 - L t q.2).natAbs
            (u.evalB v (h t q.2) t q.2 i).natAbs
          have hB := hcB i v (mkLinearAuxEnv (h t q.2) t q.2) (Baux q) hw_b
          exact hm.trans (Nat.add_le_add hΔ_b hB)
        have hlt := Nat.lt_size_self (bvec i).natAbs |>.trans_le
          (Nat.pow_le_pow_right (by decide) hsz)
        omega
      have hsz0 : (vecSupNorm bvec).size ≤ S_ΔL q + cB * (Baux q + 1) :=
        Nat.size_le.mpr (by
          have hpos : 1 ≤ 2 ^ (S_ΔL q + cB * (Baux q + 1)) := Nat.one_le_two_pow
          omega)
      omega
    have heq_step : step q.2 v t = v + M.mulVec v + bvec := by
      funext i
      simp only [step, lodeStep, EssentiallyLinearODEData.evalRhs, M, bvec,
        Pi.add_apply, Matrix.mulVec, dotProduct]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    rw [heq_step]
    exact size_vecSupNorm_linearStep_le M v bvec hsM hsB
  have hg_norm : PolyBounded (fun q => (encXY q).length)
      (fun q => (vecSupNorm (g q.2)).size) := by
    have hg' : ComputableInPolyTime (fun q : ℕ × (Fin p → ℕ) => g q.2)
        encXY (encPi encIntBin) :=
      hg.comp (snd encNat (encPi encNat))
    refine hg'.polyBounded_length.mono fun q => ?_
    refine Nat.size_le.mpr ?_
    have hsup : vecSupNorm (g q.2) ≤ 2 ^ ((encPi encIntBin (g q.2)).length) - 1 := by
      refine Finset.sup_le fun i _ => ?_
      have hlen_i := length_le_encPi encIntBin (g q.2) i
      simp only [length_encIntBin] at hlen_i
      have hlt := (Nat.lt_size_self (g q.2 i).natAbs).trans_le
        (Nat.pow_le_pow_right (by decide)
          (show (g q.2 i).natAbs.size ≤ (encPi encIntBin (g q.2)).length by omega))
      omega
    have hpos : 1 ≤ 2 ^ ((encPi encIntBin (g q.2)).length) := Nat.one_le_two_pow
    omega
  have hprefix_norm : ∀ (q : ℕ × (Fin p → ℕ)) (l : List ℕ),
      (∀ t ∈ l, t ∈ jumpList L q.1 q.2) →
      (vecSupNorm (l.foldl (step q.2) (g q.2))).size ≤
        (vecSupNorm (g q.2)).size + l.length * growth q := by
    intro q l hl
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      have ha : a ∈ jumpList L q.1 q.2 := hl a (by simp)
      have hl' : ∀ t ∈ l, t ∈ jumpList L q.1 q.2 := fun t ht => hl t (by simp [ht])
      have h1 := hstep_norm q (l.foldl (step q.2) (g q.2)) a ha
      have h2 := ih hl'
      rw [Nat.add_mul, Nat.one_mul]
      omega
  let Bstate : ℕ × (Fin p → ℕ) → ℕ := fun q =>
    d * (2 * ((vecSupNorm (g q.2)).size + lenJ q * growth q + 1) + 1)
  have hBstate_poly : PolyBounded (fun q => (encXY q).length) Bstate :=
    (PolyBounded.const d).mul
      (((PolyBounded.const 2).mul ((hg_norm.add (hlenJ_poly.mul hgrowth_poly)).add (.const 1))).add
        (.const 1))
  have hfold := foldlWith (par := Prod.snd) (list := fun q => jumpList L q.1 q.2)
    (init := fun q => g q.2) (step := step)
    (snd encNat (encPi encNat)) hJ (hg.comp (snd encNat (encPi encNat))) hstep_poly
    hBstate_poly (fun q i _ => by
      have hlen_take : ((jumpList L q.1 q.2).take i).length ≤ lenJ q :=
        (List.length_take_le' i (jumpList L q.1 q.2)).trans
          (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
            (jumpList L q.1 q.2))
      have hsub : ∀ t ∈ (jumpList L q.1 q.2).take i, t ∈ jumpList L q.1 q.2 :=
        fun t ht => List.mem_of_mem_take ht
      have hsn := hprefix_norm q ((jumpList L q.1 q.2).take i) hsub
      have hpi := length_encPi_le encIntBin
        (((jumpList L q.1 q.2).take i).foldl (step q.2) (g q.2))
        (bound := (vecSupNorm (g q.2)).size + lenJ q * growth q + 1) fun j => by
          rw [length_encIntBin]
          have hj := Nat.size_le_size (natAbs_le_vecSupNorm
            (((jumpList L q.1 q.2).take i).foldl (step q.2) (g q.2)) j)
          have hmul : ((jumpList L q.1 q.2).take i).length * growth q ≤ lenJ q * growth q :=
            Nat.mul_le_mul_right _ hlen_take
          omega
      simpa only [Fintype.card_fin] using hpi)
  refine hfold.of_enc_eq fun q => congrArg (encPi encIntBin) ?_
  rw [isLODE_eq_foldl hf.2 q.1 q.2, hf.1 q.2]

end Papers.lipics_mfcs_2019_23

