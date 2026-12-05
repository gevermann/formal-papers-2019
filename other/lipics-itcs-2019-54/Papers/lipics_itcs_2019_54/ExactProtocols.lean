module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Toniann Pitassi, and Adi
   Shraibman, "On the Communication Complexity of High-Dimensional Permutations",
   lipics-itcs-2019-54, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.54. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_54.Basic
public import CslibFrontier.Computability.Communication.NOF.ExactlyN
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 4.1–4.2: Explicit NOF Protocols for Exact-`T` over `ℤ^d`, Exactly-`N`, and `ℤ_m^n`

This module formalizes Sections 4.1 and 4.2 of *On the Communication Complexity of
High-Dimensional Permutations*:

- **Section 4.1 (Lemma 20 & positive-definite remark)**: An explicit deterministic 3-party NOF
  protocol (`exactTZProtocol`) deciding `x + y + z = T` over `[m]^d` in `O(log(m d))` bits using
  the Euclidean squared-norm identity `‖v_x‖² + ‖v_z‖² - 2‖v_y‖² = 2‖T - x - y - z‖²`, plus the
  general remark for positive-definite quadratic forms `v D vᵀ`.
- **Section 4.2 (Lemma 21, `O(√(log N))` optimization, `ℤ_m^n` remark, and boundary witness)**:
  An explicit base-`m` carry-vector reduction from `Cslib.Communication.NOF.exactlyN N` to
  `exactTZProtocol`, yielding an unconditional concrete upper bound
  `NOF.Protocol.ecomplexityFun (NOF.exactlyN N) ≤ 6 * Nat.sqrt (Nat.clog 2 (N + 1)) + 20`,
  together with the `ℤ_m^n` protocol and a compiling witness showing why checking the top carry
  `C_{n-1} = 0` is needed for `[0, N]` when `m = 2, N = 4`.
-/

namespace Papers.lipics_itcs_2019_54

open Cslib.Communication

/-! ### Section 4.1: Exact-`T` over `ℤ^d` (Lemma 20) -/

/-- The 3-party Exact-`T` function on `([m]^d)^3`: `true` iff `x + y + z = T` in `ℤ^d`. -/
@[expose] public def exactTZ (d m : ℕ) (T : Fin d → ℤ)
    (v : Fin 3 → (Fin d → Fin m)) : Bool :=
  decide (∀ i : Fin d, (v 0 i : ℤ) + (v 1 i : ℤ) + (v 2 i : ℤ) = T i)

/-- Player 0's estimate `v_x = (T - y - z) + 2y + 3z = T + y + 2z` of `x + 2y + 3z`. -/
@[expose] public def estVx {d m : ℕ} (T : Fin d → ℤ) (y z : Fin d → Fin m) : Fin d → ℤ :=
  fun i => T i + (y i : ℤ) + 2 * (z i : ℤ)

/-- Player 1's estimate `v_y = x + 2(T - x - z) + 3z = 2T - x + z` of `x + 2y + 3z`. -/
@[expose] public def estVy {d m : ℕ} (T : Fin d → ℤ) (x z : Fin d → Fin m) : Fin d → ℤ :=
  fun i => 2 * T i - (x i : ℤ) + (z i : ℤ)

/-- Player 2's estimate `v_z = x + 2y + 3(T - x - y) = 3T - 2x - y` of `x + 2y + 3z`. -/
@[expose] public def estVz {d m : ℕ} (T : Fin d → ℤ) (x y : Fin d → Fin m) : Fin d → ℤ :=
  fun i => 3 * T i - 2 * (x i : ℤ) - (y i : ℤ)

/-- Squared Euclidean norm `‖u‖₂²` of an integer vector `u : Fin d → ℤ` as a natural number. -/
@[expose] public def sqNormNat {d : ℕ} (u : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (u i).natAbs ^ 2

lemma sqNormNat_cast_int {d : ℕ} (u : Fin d → ℤ) :
    (sqNormNat u : ℤ) = ∑ i : Fin d, (u i) ^ 2 := by
  simp only [sqNormNat, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]

/-- Core geometric identity for Lemma 20:
`‖v_x‖₂² = ‖v_y‖₂² = ‖v_z‖₂²` if and only if `x + y + z = T`. -/
public theorem lemma20_sqNorm_iff {d m : ℕ} (T : Fin d → ℤ) (x y z : Fin d → Fin m) :
    (sqNormNat (estVx T y z) = sqNormNat (estVy T x z) ∧
      sqNormNat (estVx T y z) = sqNormNat (estVz T x y)) ↔
      ∀ i : Fin d, (x i : ℤ) + (y i : ℤ) + (z i : ℤ) = T i := by
  constructor
  · rintro ⟨hxy, hxz⟩
    have hZ : (sqNormNat (estVx T y z) : ℤ) + (sqNormNat (estVz T x y) : ℤ) -
        2 * (sqNormNat (estVy T x z) : ℤ) = 0 := by
      have h1 : (sqNormNat (estVx T y z) : ℤ) = (sqNormNat (estVy T x z) : ℤ) :=
        congrArg Nat.cast hxy
      have h2 : (sqNormNat (estVx T y z) : ℤ) = (sqNormNat (estVz T x y) : ℤ) :=
        congrArg Nat.cast hxz
      linarith
    rw [sqNormNat_cast_int, sqNormNat_cast_int, sqNormNat_cast_int] at hZ
    have hsum : ∑ i : Fin d, (T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ)) ^ 2 = 0 := by
      have hid : (∑ i : Fin d, (estVx T y z i) ^ 2) + (∑ i : Fin d, (estVz T x y i) ^ 2) -
          2 * (∑ i : Fin d, (estVy T x z i) ^ 2) =
          2 * ∑ i : Fin d, (T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [estVx, estVy, estVz]
        ring
      linarith
    intro i
    have hterm : (T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ)) ^ 2 = 0 := by
      have hle : (T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ)) ^ 2 ≤
          ∑ j : Fin d, (T j - (x j : ℤ) - (y j : ℤ) - (z j : ℤ)) ^ 2 :=
        Finset.single_le_sum
          (f := fun j => (T j - (x j : ℤ) - (y j : ℤ) - (z j : ℤ)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hge : 0 ≤ (T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ)) ^ 2 := sq_nonneg _
      linarith
    have hzero : T i - (x i : ℤ) - (y i : ℤ) - (z i : ℤ) = 0 := sq_eq_zero_iff.mp hterm
    linarith
  · intro h
    have hvxy : estVx T y z = estVy T x z := by
      funext i; have hi := h i; simp only [estVx, estVy]; linarith
    have hvxz : estVx T y z = estVz T x y := by
      funext i; have hi := h i; simp only [estVx, estVz]; linarith
    exact ⟨congrArg sqNormNat hvxy, congrArg sqNormNat hvxz⟩

/-- Bound on `sqNormNat (estVx T y z)` when `|T i| ≤ B` for all `i`. -/
public lemma sqNormNat_estVx_lt {d m B : ℕ} {T : Fin d → ℤ} (hT : ∀ i, (T i).natAbs ≤ B)
    (y z : Fin d → Fin m) :
    sqNormNat (estVx T y z) < d * (B + 3 * m) ^ 2 + 1 := by
  have hterm : ∀ i : Fin d, (estVx T y z i).natAbs ≤ B + 3 * m := by
    intro i
    have hTi : (T i).natAbs ≤ B := hT i
    have hyi : (y i).val < m := (y i).isLt
    have hzi : (z i).val < m := (z i).isLt
    have habs : ((estVx T y z i).natAbs : ℤ) ≤ (B + 3 * m : ℕ) := by
      rw [← Int.abs_eq_natAbs]
      have hTiZ : |T i| ≤ (B : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hTi
      have h1 := abs_le.mp hTiZ
      rw [abs_le]
      simp only [estVx, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> linarith
    exact_mod_cast habs
  have hsum : sqNormNat (estVx T y z) ≤ d * (B + 3 * m) ^ 2 := by
    calc sqNormNat (estVx T y z)
        ≤ ∑ _i : Fin d, (B + 3 * m) ^ 2 :=
          Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hterm i) 2
      _ = d * (B + 3 * m) ^ 2 := by simp
  omega

/-- Explicit 3-party NOF protocol for Exact-`T` over `([m]^d)^3` from Section 4.1 (given a bound
`B` with `|T i| ≤ B` for all `i`). -/
@[expose] public def exactTZProtocol {d m B : ℕ} (T : Fin d → ℤ) (hT : ∀ i, (T i).natAbs ≤ B) :
    NOF.Protocol (fun _ : Fin 3 => Fin d → Fin m) Bool :=
  let M : ℕ := d * (B + 3 * m) ^ 2 + 1
  NOF.Protocol.sendBits (0 : Fin 3) (Nat.clog 2 M)
    (fun a =>
      let y := a ⟨1, by decide⟩
      let z := a ⟨2, by decide⟩
      finToBitString M ⟨sqNormNat (estVx T y z), sqNormNat_estVx_lt hT y z⟩)
    (fun msg =>
      let s := bitStringToNat msg
      NOF.Protocol.speak (1 : Fin 3)
        (fun a => decide (sqNormNat (estVy T (a ⟨0, by decide⟩) (a ⟨2, by decide⟩)) = s))
        (NOF.Protocol.output false)
        (NOF.Protocol.speak (2 : Fin 3)
          (fun a => decide (sqNormNat (estVz T (a ⟨0, by decide⟩) (a ⟨1, by decide⟩)) = s))
          (NOF.Protocol.output false)
          (NOF.Protocol.output true)))

/-- Lemma 20: The explicit Section 4.1 protocol `exactTZProtocol` correctly computes `exactTZ`. -/
public theorem lemma20_correct {d m B : ℕ} (T : Fin d → ℤ) (hT : ∀ i, (T i).natAbs ≤ B)
    (v : Fin 3 → (Fin d → Fin m)) :
    (exactTZProtocol (m := m) T hT).run v = exactTZ d m T v := by
  simp only [exactTZProtocol, NOF.Protocol.run_sendBits, NOF.Protocol.run_speak,
    NOF.Protocol.run_output, bitStringToNat_finToBitString, NOF.view]
  apply Bool.eq_iff_iff.mpr
  rw [exactTZ, decide_eq_true_eq, ← lemma20_sqNorm_iff T (v 0) (v 1) (v 2)]
  cases h1 : decide (sqNormNat (estVy T (v 0) (v 2)) = sqNormNat (estVx T (v 1) (v 2))) <;>
    cases h2 : decide (sqNormNat (estVz T (v 0) (v 1)) = sqNormNat (estVx T (v 1) (v 2))) <;>
    simp_all [eq_comm]

/-- Depth bound for `exactTZProtocol`: at most `⌈log₂(d * (B + 3m)² + 1)⌉ + 2` bits. -/
public theorem exactTZProtocol_depth_le {d m B : ℕ} (T : Fin d → ℤ) (hT : ∀ i, (T i).natAbs ≤ B) :
    (exactTZProtocol (m := m) T hT).depth ≤ Nat.clog 2 (d * (B + 3 * m) ^ 2 + 1) + 2 := by
  unfold exactTZProtocol
  refine NOF.Protocol.depth_sendBits_le fun _ => ?_
  simp [NOF.Protocol.depth]

/-- Section 4.1 Remark (More general protocols): for any integers `a, b, c` with `a + c = 2b`,
`b ≠ a`, and any positive-definite symmetric integer matrix `D`, comparing the quadratic forms
`v_x D v_xᵀ = v_y D v_yᵀ = v_z D v_zᵀ` decides `x + y + z = T`. -/
public theorem section4_1_posDef_remark {d : ℕ} (a b c : ℤ) (hmid : a + c = 2 * b) (hne : b ≠ a)
    (D : Matrix (Fin d) (Fin d) ℤ) (_hSymm : ∀ i j, D i j = D j i)
    (hPos : ∀ u : Fin d → ℤ, u ≠ 0 → 0 < ∑ i : Fin d, ∑ j : Fin d, u i * D i j * u j)
    (T x y z : Fin d → ℤ) :
    let vx : Fin d → ℤ := fun i => a * (T i - y i - z i) + b * y i + c * z i
    let vy : Fin d → ℤ := fun i => a * x i + b * (T i - x i - z i) + c * z i
    let vz : Fin d → ℤ := fun i => a * x i + b * y i + c * (T i - x i - y i)
    let Q (u : Fin d → ℤ) : ℤ := ∑ i : Fin d, ∑ j : Fin d, u i * D i j * u j
    (Q vx = Q vy ∧ Q vx = Q vz) ↔ ∀ i : Fin d, x i + y i + z i = T i := by
  intro vx vy vz Q
  let δ : Fin d → ℤ := fun i => (b - a) * (T i - x i - y i - z i)
  have hvy_vx : ∀ i, vy i = vx i + δ i := by
    intro i; simp only [vx, vy, δ]; ring
  have hvz_vx : ∀ i, vz i = vx i + 2 * δ i := by
    intro i; simp only [vx, vz, δ]
    have hc : c = 2 * b - a := by linarith
    rw [hc]; ring
  have hQ_id : Q vx + Q vz - 2 * Q vy = 2 * Q δ := by
    simp only [Q, hvy_vx, hvz_vx]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  constructor
  · rintro ⟨h1, h2⟩
    have hQ0 : Q δ = 0 := by linarith
    have hδ0 : δ = 0 := by
      by_contra hneδ
      have := hPos δ hneδ
      linarith
    intro i
    have hi : (b - a) * (T i - x i - y i - z i) = 0 := congrFun hδ0 i
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hne
    have hdiff : T i - x i - y i - z i = 0 := (mul_eq_zero.mp hi).resolve_left hba
    linarith
  · intro h
    have hδ0 : ∀ i, δ i = 0 := fun i => by
      simp only [δ]
      rw [show T i - x i - y i - z i = 0 by linarith [h i]]
      ring
    have hv1 : vy = vx := funext fun i => by rw [hvy_vx, hδ0, add_zero]
    have hv2 : vz = vx := funext fun i => by rw [hvz_vx, hδ0, mul_zero, add_zero]
    rw [hv1, hv2]
    exact ⟨rfl, rfl⟩

/-! ### Section 4.2: Algorithmic Protocol for `Exactly-N` (Lemma 21 & `O(√(log N))`) -/

/-- The `i`-th base-`m` digit of `a : ℕ` (least significant digit at `i = 0`). -/
@[expose] public def baseDigit (m : ℕ) (a : ℕ) (i : ℕ) : ℕ :=
  (a / m ^ i) % m

public lemma baseDigit_lt {m : ℕ} (hm : 0 < m) (a i : ℕ) : baseDigit m a i < m :=
  Nat.mod_lt _ hm

lemma baseDigit_sum_eq_mod {m : ℕ} (hm : 0 < m) (a : ℕ) :
    ∀ n : ℕ, ∑ i : Fin n, baseDigit m a i.val * m ^ i.val = a % m ^ n := by
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [baseDigit]
    have hdiv : a % m ^ (n + 1) = a % m ^ n + m ^ n * ((a / m ^ n) % m) := by
      have h1 : a = m ^ n * (a / m ^ n) + a % m ^ n := (Nat.div_add_mod a (m ^ n)).symm
      have h2 : a / m ^ n = m * ((a / m ^ n) / m) + (a / m ^ n) % m :=
        (Nat.div_add_mod (a / m ^ n) m).symm
      have h3 : a = m ^ (n + 1) * ((a / m ^ n) / m) +
          (a % m ^ n + m ^ n * ((a / m ^ n) % m)) := by
        calc a = m ^ n * (m * ((a / m ^ n) / m) + (a / m ^ n) % m) + a % m ^ n := by
              conv_lhs => rw [h1, h2]
          _ = m ^ (n + 1) * ((a / m ^ n) / m) + (a % m ^ n + m ^ n * ((a / m ^ n) % m)) := by
              rw [pow_succ]; ring
      have hlt : a % m ^ n + m ^ n * ((a / m ^ n) % m) < m ^ (n + 1) := by
        have hlt1 : a % m ^ n < m ^ n := Nat.mod_lt _ (pow_pos hm n)
        have hlt2 : (a / m ^ n) % m + 1 ≤ m := Nat.mod_lt _ hm
        calc a % m ^ n + m ^ n * ((a / m ^ n) % m)
            < m ^ n + m ^ n * ((a / m ^ n) % m) := by omega
          _ = m ^ n * ((a / m ^ n) % m + 1) := by ring
          _ ≤ m ^ n * m := Nat.mul_le_mul_left _ hlt2
          _ = m ^ (n + 1) := (pow_succ m n).symm
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdiv, mul_comm (m ^ n)]

lemma baseDigit_sum_eq {m n a : ℕ} (hm : 0 < m) (ha : a < m ^ n) :
    ∑ i : Fin n, baseDigit m a i.val * m ^ i.val = a := by
  rw [baseDigit_sum_eq_mod hm a n, Nat.mod_eq_of_lt ha]

/-- Single-digit carry step: returns the unique `k ∈ {0, 1, 2}` such that
`t + (k - 1) * m < u + v + c_prev ≤ t + k * m`. -/
@[expose] public def carryStep (m t uv cprev : ℕ) : Fin 3 :=
  if uv + cprev ≤ t then 0
  else if uv + cprev ≤ t + m then 1
  else 2

/-- Recursive carry vector `C_x ∈ {0, 1, 2}^n` computed by a player seeing two numbers `u, v`
and target `N` in base `m` (with `C_{-1} = 0`). -/
@[expose] public def carryVecAux (m N u v : ℕ) : (i : ℕ) → Fin 3
  | 0 => carryStep m (baseDigit m N 0) (baseDigit m u 0 + baseDigit m v 0) 0
  | i + 1 =>
    carryStep m (baseDigit m N (i + 1)) (baseDigit m u (i + 1) + baseDigit m v (i + 1))
      (carryVecAux m N u v i).val

/-- The `i`-th previous carry (`0` for `i = 0`, `C (i - 1)` for `i > 0`). -/
@[expose] public def prevCarry {n : ℕ} (C : Fin n → Fin 3) (i : Fin n) : ℕ :=
  if h : i.val = 0 then 0 else (C ⟨i.val - 1, by omega⟩).val

/-- The last carry (`0` when `n = 0`, `C (n - 1)` when `n ≥ 1`). -/
@[expose] public def lastCarry {n : ℕ} (C : Fin n → Fin 3) : ℕ :=
  if h : 0 < n then (C ⟨n - 1, by omega⟩).val else 0

/-- Adjusted target vector `T'_i = T_i + m * C_i - C_{i-1}` in `ℤ^n`. -/
@[expose] public def adjustedTarget (m n N : ℕ) (C : Fin n → Fin 3) : Fin n → ℤ :=
  fun i => (baseDigit m N i.val : ℤ) + (m : ℤ) * (C i).val - (prevCarry C i : ℤ)

public lemma adjustedTarget_abs_le {m n N : ℕ} (hm : 2 ≤ m) (C : Fin n → Fin 3) (i : Fin n) :
    (adjustedTarget m n N C i).natAbs ≤ 3 * m := by
  have hT : baseDigit m N i.val < m := baseDigit_lt (by omega) N i.val
  have hCi : (C i).val ≤ 2 := by omega
  have hCp : prevCarry C i ≤ 2 := by
    unfold prevCarry; split_ifs
    · omega
    · have := (C ⟨i.val - 1, by omega⟩).isLt; omega
  have habs : ((adjustedTarget m n N C i).natAbs : ℤ) ≤ (3 * m : ℕ) := by
    rw [← Int.abs_eq_natAbs, abs_le]
    simp only [adjustedTarget, Nat.cast_mul, Nat.cast_ofNat]
    have hCiZ : ((C i).val : ℤ) ≤ 2 := by exact_mod_cast hCi
    have hCpZ : (prevCarry C i : ℤ) ≤ 2 := by exact_mod_cast hCp
    have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
    have hTZ : (baseDigit m N i.val : ℤ) < m := by exact_mod_cast hT
    constructor <;> nlinarith
  exact_mod_cast habs

/-- True carry sequence of `x + y + z` in base `m` (`trueCarry 0 = 0`,
`trueCarry (i + 1) = (x_i + y_i + z_i + trueCarry i) / m`). -/
def trueCarry (m x y z : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (baseDigit m x i + baseDigit m y i + baseDigit m z i + trueCarry m x y z i) / m

lemma trueCarry_eq_div (m x y z : ℕ) (hm : 0 < m) :
    ∀ i : ℕ, trueCarry m x y z i = (x % m ^ i + y % m ^ i + z % m ^ i) / m ^ i := by
  intro i
  induction i with
  | zero => simp [trueCarry, Nat.mod_one]
  | succ i ih =>
    simp only [trueCarry, ih]
    have hsplit : ∀ a : ℕ, a % m ^ (i + 1) = a % m ^ i + m ^ i * baseDigit m a i := by
      intro a
      have h := baseDigit_sum_eq_mod hm a (i + 1)
      rw [Fin.sum_univ_castSucc] at h
      simp only [Fin.val_castSucc, Fin.val_last] at h
      rw [baseDigit_sum_eq_mod hm a i] at h
      linarith
    rw [hsplit x, hsplit y, hsplit z]
    set S := x % m ^ i + y % m ^ i + z % m ^ i
    set D := baseDigit m x i + baseDigit m y i + baseDigit m z i
    have hrew : (x % m ^ i + m ^ i * baseDigit m x i) + (y % m ^ i + m ^ i * baseDigit m y i) +
        (z % m ^ i + m ^ i * baseDigit m z i) = m ^ i * D + S := by ring
    rw [hrew, pow_succ, ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (pow_pos hm i), Nat.add_comm]

lemma trueCarry_le_two {m x y z : ℕ} (hm : 0 < m) (i : ℕ) :
    trueCarry m x y z i ≤ 2 := by
  rw [trueCarry_eq_div m x y z hm i]
  have h1 : x % m ^ i < m ^ i := Nat.mod_lt _ (pow_pos hm i)
  have h2 : y % m ^ i < m ^ i := Nat.mod_lt _ (pow_pos hm i)
  have h3 : z % m ^ i < m ^ i := Nat.mod_lt _ (pow_pos hm i)
  have hlt : x % m ^ i + y % m ^ i + z % m ^ i < 3 * m ^ i := by omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))

lemma trueCarry_step_eq {m x y z N : ℕ} (hm : 0 < m) (hsum : x + y + z = N) (i : ℕ) :
    baseDigit m x i + baseDigit m y i + baseDigit m z i + trueCarry m x y z i =
      baseDigit m N i + m * trueCarry m x y z (i + 1) := by
  have hmod : (baseDigit m x i + baseDigit m y i + baseDigit m z i + trueCarry m x y z i) % m =
      baseDigit m N i := by
    have h1 := trueCarry_eq_div m x y z hm i
    have hN : N / m ^ i = (x / m ^ i) + (y / m ^ i) + (z / m ^ i) + trueCarry m x y z i := by
      have hx := (Nat.div_add_mod x (m ^ i)).symm
      have hy := (Nat.div_add_mod y (m ^ i)).symm
      have hz := (Nat.div_add_mod z (m ^ i)).symm
      have htot : N = m ^ i * (x / m ^ i + y / m ^ i + z / m ^ i) +
          (x % m ^ i + y % m ^ i + z % m ^ i) := by
        linarith
      rw [htot, Nat.mul_add_div (pow_pos hm i), h1]
    simp only [baseDigit, hN]
    have hcong : (x / m ^ i + y / m ^ i + z / m ^ i + trueCarry m x y z i) % m =
        ((x / m ^ i) % m + (y / m ^ i) % m + (z / m ^ i) % m + trueCarry m x y z i) % m := by
      simp [Nat.add_mod]
    exact hcong.symm
  have hdiv : (baseDigit m x i + baseDigit m y i + baseDigit m z i + trueCarry m x y z i) / m =
      trueCarry m x y z (i + 1) := rfl
  have hdm := Nat.div_add_mod
    (baseDigit m x i + baseDigit m y i + baseDigit m z i + trueCarry m x y z i) m
  rw [hdiv, hmod] at hdm
  omega

/-- Key carry-equality lemma (Lemma 21 completeness): if `x + y + z = N`, then every player's
carry vector agrees with `trueCarry m x y z (i + 1)`. -/
lemma carryVecAux_eq_trueCarry {m x y z N : ℕ} (hm : 0 < m) (hsum : x + y + z = N) :
    ∀ i : ℕ, (carryVecAux m N y z i).val = trueCarry m x y z (i + 1) := by
  intro i
  induction i with
  | zero =>
    have hstep := trueCarry_step_eq hm hsum 0
    have htc0 : trueCarry m x y z 0 = 0 := rfl
    rw [htc0, add_zero] at hstep
    have hx : baseDigit m x 0 < m := baseDigit_lt hm x 0
    have hc : trueCarry m x y z 1 ≤ 2 := trueCarry_le_two hm 1
    simp only [carryVecAux, carryStep]
    rcases (by omega : trueCarry m x y z 1 = 0 ∨ trueCarry m x y z 1 = 1 ∨
        trueCarry m x y z 1 = 2) with h | h | h
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega
  | succ i ih =>
    have hstep := trueCarry_step_eq hm hsum (i + 1)
    have hx : baseDigit m x (i + 1) < m := baseDigit_lt hm x (i + 1)
    have hc : trueCarry m x y z (i + 2) ≤ 2 := trueCarry_le_two hm (i + 2)
    simp only [carryVecAux, ih, carryStep]
    rcases (by omega : trueCarry m x y z (i + 2) = 0 ∨ trueCarry m x y z (i + 2) = 1 ∨
        trueCarry m x y z (i + 2) = 2) with h | h | h
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega
    · rw [h] at hstep ⊢; split_ifs <;> simp <;> omega

/-- Telescoping soundness lemma (Lemma 21 soundness): if `x, y, z, N < m^n`, `lastCarry C = 0`,
and `x_i + y_i + z_i = T_i + m * C_i - C_{i-1}` for all `i < n`, then `x + y + z = N`. -/
lemma sum_eq_of_adjustedTarget {m n N x y z : ℕ} (hm : 0 < m)
    (hN : N < m ^ n) (hx : x < m ^ n) (hy : y < m ^ n) (hz : z < m ^ n)
    (C : Fin n → Fin 3) (hlast : lastCarry C = 0)
    (hdig : ∀ i : Fin n,
      (baseDigit m x i.val : ℤ) + (baseDigit m y i.val : ℤ) + (baseDigit m z i.val : ℤ) =
        adjustedTarget m n N C i) :
    x + y + z = N := by
  have htel : ∀ k : ℕ, (hk : k ≤ n) →
      ∑ i : Fin k, ((m : ℤ) * (C ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val -
          (prevCarry C ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : ℤ)) * (m : ℤ) ^ i.val =
        if h0 : k = 0 then 0 else ((C ⟨k - 1, by omega⟩).val : ℤ) * (m : ℤ) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases hk0 : k = 0
      · subst hk0
        simp [prevCarry]; ring
      · simp only [hk0, ↓reduceDIte]
        have hp : prevCarry C ⟨k, hk⟩ = (C ⟨k - 1, by omega⟩).val := by
          simp [prevCarry, hk0]
        rw [hp, pow_succ]
        ring
  have hsumZ : (x : ℤ) + (y : ℤ) + (z : ℤ) = (N : ℤ) := by
    have hxZ : (x : ℤ) = ∑ i : Fin n, (baseDigit m x i.val : ℤ) * (m : ℤ) ^ i.val := by
      exact_mod_cast (baseDigit_sum_eq hm hx).symm
    have hyZ : (y : ℤ) = ∑ i : Fin n, (baseDigit m y i.val : ℤ) * (m : ℤ) ^ i.val := by
      exact_mod_cast (baseDigit_sum_eq hm hy).symm
    have hzZ : (z : ℤ) = ∑ i : Fin n, (baseDigit m z i.val : ℤ) * (m : ℤ) ^ i.val := by
      exact_mod_cast (baseDigit_sum_eq hm hz).symm
    have hNZ : (N : ℤ) = ∑ i : Fin n, (baseDigit m N i.val : ℤ) * (m : ℤ) ^ i.val := by
      exact_mod_cast (baseDigit_sum_eq hm hN).symm
    rw [hxZ, hyZ, hzZ, hNZ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcomb :
        ∑ i : Fin n, ((baseDigit m x i.val : ℤ) * (m : ℤ) ^ i.val +
            (baseDigit m y i.val : ℤ) * (m : ℤ) ^ i.val +
            (baseDigit m z i.val : ℤ) * (m : ℤ) ^ i.val) =
        (∑ i : Fin n, (baseDigit m N i.val : ℤ) * (m : ℤ) ^ i.val) +
          ∑ i : Fin n, ((m : ℤ) * (C i).val - (prevCarry C i : ℤ)) * (m : ℤ) ^ i.val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hdig i
      simp only [adjustedTarget] at hi
      linear_combination hi * (m : ℤ) ^ i.val
    rw [hcomb]
    have ht := htel n le_rfl
    have ht' : ∑ i : Fin n, ((m : ℤ) * (C i).val - (prevCarry C i : ℤ)) * (m : ℤ) ^ i.val = 0 := by
      rw [ht]
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceDIte]
        have hpos : 0 < n := Nat.pos_of_ne_zero hn0
        have hl : (C ⟨n - 1, by omega⟩).val = 0 := by simpa [lastCarry, hpos] using hlast
        simp [hl]
    rw [ht', add_zero]
  exact_mod_cast hsumZ

/-- Encode a carry vector `C : Fin n → Fin 3` into a bitstring of length `2 * n`. -/
@[expose] public def encodeCarryVec {n : ℕ} (C : Fin n → Fin 3) : Cslib.BitString (2 * n) :=
  fun k =>
    let idx : Fin n := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then (C idx).val.testBit 0 else (C idx).val.testBit 1

/-- Decode a bitstring of length `2 * n` back to a carry vector `Fin n → Fin 3`. -/
@[expose] public def decodeCarryVec {n : ℕ} (b : Cslib.BitString (2 * n)) : Fin n → Fin 3 :=
  fun i =>
    let b0 : ℕ := if b ⟨2 * i.val, by omega⟩ then 1 else 0
    let b1 : ℕ := if b ⟨2 * i.val + 1, by omega⟩ then 2 else 0
    if h : b0 + b1 < 3 then ⟨b0 + b1, h⟩ else 0

lemma decodeCarryVec_encodeCarryVec {n : ℕ} (C : Fin n → Fin 3) :
    decodeCarryVec (encodeCarryVec C) = C := by
  funext i
  ext
  simp only [decodeCarryVec, encodeCarryVec]
  have h0 : (2 * i.val) / 2 = i.val := by omega
  have h1 : (2 * i.val + 1) / 2 = i.val := by omega
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
  have hidx0 : (⟨(2 * i.val) / 2, by omega⟩ : Fin n) = i := Fin.ext h0
  have hidx1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext h1
  simp only [hm0, ↓reduceIte, hm1, hidx0, hidx1]
  have h3 : ∀ c : Fin 3,
      ((if h : ((if c.val.testBit 0 then 1 else 0) +
          (if c.val.testBit 1 then 2 else 0)) < 3
        then (⟨(if c.val.testBit 0 then 1 else 0) +
          (if c.val.testBit 1 then 2 else 0), h⟩ : Fin 3)
        else 0) : Fin 3).val = c.val := by
    intro c; fin_cases c <;> decide
  exact h3 (C i)

/-- Map an `Exact-T` protocol on `Fin n → Fin m` back along the base-`m` digit map to
`Fin (N + 1)` inputs. -/
@[expose] public def liftDigitProtocol {m n N : ℕ} (hm : 0 < m) :
    NOF.Protocol (fun _ : Fin 3 => Fin n → Fin m) Bool →
      NOF.Protocol (fun _ : Fin 3 => Fin (N + 1)) Bool
  | .output z => .output z
  | .speak i bit p₀ p₁ =>
    .speak i
      (fun v => bit (fun j k => ⟨baseDigit m (v j).val k.val, baseDigit_lt hm _ _⟩))
      (liftDigitProtocol hm p₀) (liftDigitProtocol hm p₁)

lemma run_liftDigitProtocol {m n N : ℕ} (hm : 0 < m)
    (p : NOF.Protocol (fun _ : Fin 3 => Fin n → Fin m) Bool)
    (v : Fin 3 → Fin (N + 1)) :
    (liftDigitProtocol (N := N) hm p).run v =
      p.run (fun i k => ⟨baseDigit m (v i).val k.val, baseDigit_lt hm _ _⟩) := by
  induction p with
  | output z => rfl
  | speak i bit p₀ p₁ ih₀ ih₁ =>
    simp only [liftDigitProtocol, NOF.Protocol.run_speak]
    have hview : (fun j : {j : Fin 3 // j ≠ i} =>
        fun k : Fin n => (⟨baseDigit m (NOF.view i v j).val k.val, baseDigit_lt hm _ _⟩ : Fin m)) =
        NOF.view i (fun r k => ⟨baseDigit m (v r).val k.val, baseDigit_lt hm _ _⟩) := rfl
    rw [hview]
    cases bit (NOF.view i (fun r k => ⟨baseDigit m (v r).val k.val, baseDigit_lt hm _ _⟩))
    · exact ih₀
    · exact ih₁

lemma depth_liftDigitProtocol {m n N : ℕ} (hm : 0 < m)
    (p : NOF.Protocol (fun _ : Fin 3 => Fin n → Fin m) Bool) :
    (liftDigitProtocol (N := N) hm p).depth = p.depth := by
  induction p with
  | output z => rfl
  | speak i bit p₀ p₁ ih₀ ih₁ =>
    simp only [liftDigitProtocol, NOF.Protocol.depth_speak, ih₀, ih₁]

/-- Explicit Section 4.2 deterministic 3-party NOF protocol for `NOF.exactlyN N` using base
`m ≥ 2` and `n` digits (`N < m ^ n`). Includes the zero-cost check `lastCarry C = 0` to rule out
wrap-around overflow `x + y + z = N + m ^ n`. -/
@[expose] public def exactlyNProtocol {m n N : ℕ} (hm : 2 ≤ m) :
    NOF.Protocol (fun _ : Fin 3 => Fin (N + 1)) Bool :=
  NOF.Protocol.sendBits (0 : Fin 3) (2 * n)
    (fun a =>
      let y := (a ⟨1, by decide⟩).val
      let z := (a ⟨2, by decide⟩).val
      encodeCarryVec (fun i : Fin n => carryVecAux m N y z i.val))
    (fun msg =>
      let C := decodeCarryVec msg
      NOF.Protocol.speak (1 : Fin 3)
        (fun a =>
          let x := (a ⟨0, by decide⟩).val
          let z := (a ⟨2, by decide⟩).val
          decide ((fun i : Fin n => carryVecAux m N x z i.val) = C ∧ lastCarry C = 0))
        (NOF.Protocol.output false)
        (NOF.Protocol.speak (2 : Fin 3)
          (fun a =>
            let x := (a ⟨0, by decide⟩).val
            let y := (a ⟨1, by decide⟩).val
            decide ((fun i : Fin n => carryVecAux m N x y i.val) = C))
          (NOF.Protocol.output false)
          (liftDigitProtocol (by omega : 0 < m)
            (exactTZProtocol (m := m) (B := 3 * m) (adjustedTarget m n N C)
              (adjustedTarget_abs_le hm C)))))

/-- Lemma 21: For every base `m ≥ 2` and digit count `n` with `N < m ^ n`, `exactlyNProtocol`
correctly computes `Cslib.Communication.NOF.exactlyN N`. -/
public theorem lemma21_correct {m n N : ℕ} (hm : 2 ≤ m) (hN : N < m ^ n)
    (v : Fin 3 → Fin (N + 1)) :
    (exactlyNProtocol (N := N) (n := n) hm).run v = NOF.exactlyN N v := by
  have hmpos : 0 < m := by omega
  have hv0 : (v 0).val < m ^ n := lt_of_le_of_lt (Nat.le_of_lt_succ (v 0).isLt) hN
  have hv1 : (v 1).val < m ^ n := lt_of_le_of_lt (Nat.le_of_lt_succ (v 1).isLt) hN
  have hv2 : (v 2).val < m ^ n := lt_of_le_of_lt (Nat.le_of_lt_succ (v 2).isLt) hN
  let Cx : Fin n → Fin 3 := fun i => carryVecAux m N (v 1).val (v 2).val i.val
  let Cy : Fin n → Fin 3 := fun i => carryVecAux m N (v 0).val (v 2).val i.val
  let Cz : Fin n → Fin 3 := fun i => carryVecAux m N (v 0).val (v 1).val i.val
  simp only [exactlyNProtocol, NOF.Protocol.run_sendBits, NOF.Protocol.run_speak,
    NOF.Protocol.run_output, decodeCarryVec_encodeCarryVec, NOF.view]
  apply Bool.eq_iff_iff.mpr
  rw [NOF.exactlyN_eq_true_iff]
  change (bif decide (Cy = Cx ∧ lastCarry Cx = 0) then
      bif decide (Cz = Cx) then
        (liftDigitProtocol (N := N) hmpos
          (exactTZProtocol (m := m) (B := 3 * m) (adjustedTarget m n N Cx)
            (adjustedTarget_abs_le hm Cx))).run v
      else false
    else false) = true ↔ (v 0).val + (v 1).val + (v 2).val = N
  rw [run_liftDigitProtocol, lemma20_correct, exactTZ]
  constructor
  · intro hrun
    by_cases h1 : Cy = Cx ∧ lastCarry Cx = 0
    · simp only [h1.1, h1.2, and_self, decide_true, Bool.cond_true] at hrun
      by_cases h2 : Cz = Cx
      · simp only [h2, decide_true, Bool.cond_true, decide_eq_true_eq] at hrun
        exact sum_eq_of_adjustedTarget hmpos hN hv0 hv1 hv2 Cx h1.2 hrun
      · simp [h2] at hrun
    · simp [h1] at hrun
  · intro hsum
    have hCx : ∀ i : Fin n, (Cx i).val = trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) :=
      fun i => carryVecAux_eq_trueCarry hmpos hsum i.val
    have hCy : ∀ i : Fin n, (Cy i).val = trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) := by
      intro i
      have hsum' : (v 1).val + (v 0).val + (v 2).val = N := by omega
      have h := carryVecAux_eq_trueCarry hmpos hsum' i.val
      have htc : trueCarry m (v 1).val (v 0).val (v 2).val (i.val + 1) =
          trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) := by
        rw [trueCarry_eq_div _ _ _ _ hmpos, trueCarry_eq_div _ _ _ _ hmpos]
        congr 1; omega
      exact h.trans htc
    have hCz : ∀ i : Fin n, (Cz i).val = trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) := by
      intro i
      have hsum' : (v 2).val + (v 0).val + (v 1).val = N := by omega
      have h := carryVecAux_eq_trueCarry hmpos hsum' i.val
      have htc : trueCarry m (v 2).val (v 0).val (v 1).val (i.val + 1) =
          trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) := by
        rw [trueCarry_eq_div _ _ _ _ hmpos, trueCarry_eq_div _ _ _ _ hmpos]
        congr 1; omega
      exact h.trans htc
    have hCyCx : Cy = Cx := funext fun i => Fin.ext ((hCy i).trans (hCx i).symm)
    have hCzCx : Cz = Cx := funext fun i => Fin.ext ((hCz i).trans (hCx i).symm)
    have hlast : lastCarry Cx = 0 := by
      unfold lastCarry
      split_ifs with hn0
      · rw [hCx ⟨n - 1, by omega⟩]
        have hidx : n - 1 + 1 = n := by omega
        rw [hidx, trueCarry_eq_div _ _ _ _ hmpos, Nat.mod_eq_of_lt hv0, Nat.mod_eq_of_lt hv1,
          Nat.mod_eq_of_lt hv2, hsum]
        exact Nat.div_eq_of_lt hN
      · rfl
    simp only [hCyCx, hCzCx, hlast, and_self, decide_true, Bool.cond_true, decide_eq_true_eq]
    intro i
    have hstep := trueCarry_step_eq hmpos hsum i.val
    have hprev : prevCarry Cx i = trueCarry m (v 0).val (v 1).val (v 2).val i.val := by
      unfold prevCarry
      split_ifs with hi0
      · rw [hi0]; rfl
      · rw [hCx ⟨i.val - 1, by omega⟩]
        have : i.val - 1 + 1 = i.val := by omega
        rw [this]
    have hcur : (Cx i).val = trueCarry m (v 0).val (v 1).val (v 2).val (i.val + 1) := hCx i
    simp only [adjustedTarget]
    have hstepZ : (baseDigit m (v 0).val i.val : ℤ) + (baseDigit m (v 1).val i.val : ℤ) +
        (baseDigit m (v 2).val i.val : ℤ) + (prevCarry Cx i : ℤ) =
        (baseDigit m N i.val : ℤ) + (m : ℤ) * ((Cx i).val : ℤ) := by
      rw [hprev, hcur]
      exact_mod_cast hstep
    linarith

/-- Depth bound for `exactlyNProtocol`: at most `2 * n + ⌈log₂(36 * n * m² + 1)⌉ + 4` bits. -/
public theorem exactlyNProtocol_depth_le {m n N : ℕ} (hm : 2 ≤ m) :
    (exactlyNProtocol (N := N) (n := n) hm).depth ≤
      2 * n + Nat.clog 2 (36 * n * m ^ 2 + 1) + 4 := by
  unfold exactlyNProtocol
  rw [Nat.add_assoc]
  refine NOF.Protocol.depth_sendBits_le fun msg => ?_
  simp only [NOF.Protocol.depth_speak, NOF.Protocol.depth_output, max_eq_right (Nat.zero_le _),
    depth_liftDigitProtocol]
  have htz := exactTZProtocol_depth_le (m := m) (B := 3 * m)
    (adjustedTarget m n N (decodeCarryVec msg)) (adjustedTarget_abs_le hm (decodeCarryVec msg))
  have hmul : n * (3 * m + 3 * m) ^ 2 + 1 = 36 * n * m ^ 2 + 1 := by ring
  rw [hmul] at htz
  omega

/-- Section 4.2 headline upper bound: optimizing the base `m = 2^(⌊√⌈log₂(N+1)⌉⌋ + 1)` yields an
explicit deterministic 3-party NOF protocol for `NOF.exactlyN N` of depth
`≤ 6 * Nat.sqrt (Nat.clog 2 (N + 1)) + 20 = O(√(log N))`. -/
public theorem ecomplexityFun_exactlyN_le_sqrt_log (N : ℕ) :
    NOF.Protocol.ecomplexityFun (NOF.exactlyN N) ≤
      (6 * Nat.sqrt (Nat.clog 2 (N + 1)) + 20 : ℕ) := by
  set L : ℕ := Nat.clog 2 (N + 1)
  set r : ℕ := Nat.sqrt L
  set s : ℕ := r + 1
  set m : ℕ := 2 ^ s
  set n : ℕ := L / s + 1
  have hm : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [m] using this
  have hN : N < m ^ n := by
    have hL : N + 1 ≤ 2 ^ L := Nat.le_pow_clog (by decide) (N + 1)
    have hLs : L ≤ s * n := by
      have hdm := Nat.div_add_mod L s
      have hlt : L % s < s := Nat.mod_lt L (by omega)
      have hsn : s * n = s * (L / s) + s := by dsimp only [n]; ring
      omega
    have hpow : 2 ^ L ≤ m ^ n := by
      calc 2 ^ L ≤ 2 ^ (s * n) := Nat.pow_le_pow_right (by decide) hLs
        _ = (2 ^ s) ^ n := Nat.pow_mul 2 s n
    omega
  have hn_le : n ≤ s + 1 := by
    have hsq : L < s * s := Nat.lt_succ_sqrt L
    have hdiv : L / s ≤ s := by
      have := Nat.div_lt_of_lt_mul hsq
      omega
    omega
  have hclog_le : Nat.clog 2 (36 * n * m ^ 2 + 1) ≤ 2 * s + 2 * r + 10 := by
    refine Nat.clog_le_of_le_pow ?_
    have h36 : 36 * n + 1 ≤ 2 ^ (2 * r + 10) := by
      have h2r : r + 2 ≤ 2 ^ (2 * r + 2) := by
        have h1 : r + 2 ≤ 2 * r + 2 := by omega
        exact h1.trans (Nat.lt_two_pow_self.le)
      have hn2 : n ≤ r + 2 := by omega
      calc 36 * n + 1 ≤ 36 * (r + 2) + 1 := by omega
        _ ≤ 64 * (r + 2) := by omega
        _ ≤ 64 * 2 ^ (2 * r + 2) := Nat.mul_le_mul_left 64 h2r
        _ = 2 ^ (2 * r + 8) := by rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add]; ring_nf
        _ ≤ 2 ^ (2 * r + 10) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm2 : m ^ 2 = 2 ^ (2 * s) := by
      calc m ^ 2 = (2 ^ s) ^ 2 := rfl
        _ = 2 ^ (s * 2) := (Nat.pow_mul 2 s 2).symm
        _ = 2 ^ (2 * s) := by ring_nf
    calc 36 * n * m ^ 2 + 1
        ≤ (36 * n + 1) * m ^ 2 := by
          have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
          nlinarith
      _ ≤ 2 ^ (2 * r + 10) * 2 ^ (2 * s) := by rw [hm2]; exact Nat.mul_le_mul_right _ h36
      _ = 2 ^ (2 * s + 2 * r + 10) := by rw [← pow_add]; ring_nf
  have hdepth : (exactlyNProtocol (N := N) (n := n) hm).depth ≤ 6 * r + 20 := by
    have hd := exactlyNProtocol_depth_le (N := N) (n := n) hm
    omega
  rw [NOF.Protocol.ecomplexityFun_le_iff]
  exact ⟨exactlyNProtocol (N := N) (n := n) hm, funext (lemma21_correct hm hN), hdepth⟩

/-- Boundary witness for Section 4.2 (Lemma 21): when `m = 2`, `N = 4`, `n = 3` (`m^n = 8 > N`),
the input `x = y = z = 4` satisfies `C_x = C_y = C_z = (0, 0, 1)` and
`x_i + y_i + z_i = T'_i` for all `i ∈ {0, 1, 2}`, yet `x + y + z = 12 ≠ 4` (showing why checking
`lastCarry C = 0` is essential on `[0, N]` when `m = 2`). -/
public theorem lemma21_m2_N4_carry_overflow_witness :
    let m := 2
    let n := 3
    let N := 4
    let C : Fin n → Fin 3 := fun i => carryVecAux m N 4 4 i.val
    (∀ i : Fin n,
      (baseDigit m 4 i.val : ℤ) + (baseDigit m 4 i.val : ℤ) + (baseDigit m 4 i.val : ℤ) =
        adjustedTarget m n N C i) ∧
      lastCarry C = 1 ∧ 4 + 4 + 4 ≠ N := by
  refine ⟨fun i => ?_, by decide, by decide⟩
  fin_cases i <;> decide

/-! ### Section 4.2 Remark: Algorithmic Protocol for `f_{3, T}^{ℤ_m^n}` -/

/-- Overflow indicator `I_x i ∈ {0, 1, 2}` for `ℤ_m^n` (Section 4.2 Remark): the unique
`k ∈ {0, 1, 2}` with `T_i + (k - 1) * m < y_i + z_i ≤ T_i + k * m`. -/
@[expose] public def modCarry (m : ℕ) (t u v : Fin m) : Fin 3 :=
  carryStep m t.val (u.val + v.val) 0

/-- Section 4.2 Remark correctness lemma: over `ℤ_m^n` (`m ≥ 2`), for any
`x, y, z, T : Fin n → Fin m`, `x_i + y_i + z_i ≡ T_i (mod m)` for all `i` if and only if the three
players compute identical overflow vectors `I_x = I_y = I_z = I` and
`x_i + y_i + z_i = T_i + m * I_i` in `ℤ^n`. -/
public theorem section4_2_zmod_remark {m n : ℕ} (_hm : 2 ≤ m) (T x y z : Fin n → Fin m) :
    (∀ i : Fin n, ((x i).val + (y i).val + (z i).val) % m = (T i).val) ↔
      let Ix : Fin n → Fin 3 := fun i => modCarry m (T i) (y i) (z i)
      let Iy : Fin n → Fin 3 := fun i => modCarry m (T i) (x i) (z i)
      let Iz : Fin n → Fin 3 := fun i => modCarry m (T i) (x i) (y i)
      Ix = Iy ∧ Ix = Iz ∧
        ∀ i : Fin n, (x i : ℤ) + (y i : ℤ) + (z i : ℤ) = (T i : ℤ) + (m : ℤ) * (Ix i).val := by
  dsimp only
  have hsingle : ∀ (t a b c : Fin m),
      (a.val + b.val + c.val) % m = t.val →
        (modCarry m t b c).val = (a.val + b.val + c.val) / m ∧
        (a.val : ℤ) + (b.val : ℤ) + (c.val : ℤ) =
          (t.val : ℤ) + (m : ℤ) * ((modCarry m t b c).val : ℤ) := by
    intro t a b c hmod
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have ht := t.isLt
    have hdm := Nat.div_add_mod (a.val + b.val + c.val) m
    rw [hmod] at hdm
    set q := (a.val + b.val + c.val) / m
    have hq : q ≤ 2 := by
      have : a.val + b.val + c.val < 3 * m := by omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
    have hstep : (modCarry m t b c).val = q := by
      simp only [modCarry, carryStep, add_zero]
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
        rcases Nat.eq_zero_or_pos q with h0 | hpos
        · exact Or.inl h0
        · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt
          · exact Or.inr (Or.inl h1.symm)
          · exact Or.inr (Or.inr (le_antisymm hq (Nat.succ_le_of_lt hgt)))
      rcases hq_cases with hq0 | hq1 | hq2
      · rw [hq0] at hdm ⊢; split_ifs <;> simp <;> omega
      · rw [hq1] at hdm ⊢; split_ifs <;> simp <;> omega
      · rw [hq2] at hdm ⊢; split_ifs <;> simp <;> omega
    refine ⟨hstep, ?_⟩
    rw [hstep]
    have hdmZ : (m : ℤ) * (q : ℤ) + (t.val : ℤ) = (a.val : ℤ) + (b.val : ℤ) + (c.val : ℤ) := by
      exact_mod_cast hdm
    linarith
  constructor
  · intro h
    have hx := fun i => hsingle (T i) (x i) (y i) (z i) (h i)
    have hy := fun i => hsingle (T i) (y i) (x i) (z i) (by rw [← h i]; congr 1; omega)
    have hz := fun i => hsingle (T i) (z i) (x i) (y i) (by rw [← h i]; congr 1; omega)
    refine ⟨funext fun i => Fin.ext ?_, funext fun i => Fin.ext ?_, fun i => (hx i).2⟩
    · rw [(hx i).1, (hy i).1]; congr 1; omega
    · rw [(hx i).1, (hz i).1]; congr 1; omega
  · rintro ⟨_, _, hdig⟩ i
    have hN : (x i).val + (y i).val + (z i).val =
        (T i).val + m * (modCarry m (T i) (y i) (z i)).val := by
      exact_mod_cast hdig i
    rw [hN, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (T i).isLt]

end Papers.lipics_itcs_2019_54
