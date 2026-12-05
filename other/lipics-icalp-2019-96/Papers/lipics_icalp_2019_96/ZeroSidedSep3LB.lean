module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_96.ZeroSidedSep3DT

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Zero-Sided Separation `k = 3` Decision-Tree Lower Bound (Theorem 2(iii))

Coupled triple distribution and decision-tree lower bound showing
`ZPP_{1/3 + δ}^{NP[1]dt}(zpp3Fn N) ≥ (δ / 2) * 2^(⌊log₂ N⌋/4 - 2)` for `12 ≤ ⌊log₂ N⌋`
(the `k = 3` decision-tree separation for Theorem 2(iii) of Watson, ICALP 2019).

## Main results

* `Papers.«lipics-icalp-2019-96».zpp3_lb`: quantitative `ZPP_{1/3 + δ}^{NP[1]dt}` lower bound on
  `zpp3Fn N`.
* `Papers.«lipics-icalp-2019-96».theorem2_iii_k3_dt`: decision-tree separation for `k = 3`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Logic.PL
open scoped BigOperators

public section

/-! ### Coupled Triple `(z3Trip0, z3Trip1, z3Trip2)` -/

private def z3PayOffset (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N) (idx : Fin N)
    (h : idx.val < 2 ^ Nat.log 2 N) : Fin (z3S (Nat.log 2 N)) :=
  ⟨(idx.val / 4) / z3M (Nat.log 2 N), by
    let ℓ := Nat.log 2 N; let m := z3M ℓ; let s := z3S ℓ
    have ⟨_, hprod, _, _, _, _, _, _⟩ :
        2 + z3B ℓ + z3A ℓ = ℓ ∧ 4 * m * s = 2 ^ ℓ ∧ 2 ≤ z3R ℓ ∧
        16 * z3R ℓ * z3R ℓ ≤ m ∧ z3R ℓ ≤ s ∧ m ≤ 3 * z3C ℓ ∧
        3 * z3C ℓ ≤ m + 2 ∧ 10 * z3R ℓ < z3C ℓ := z3_param_facts hℓ
    have h4ms : 4 * (m * s) = 2 ^ ℓ := by rw [← mul_assoc]; exact hprod
    dsimp only [m, s, ℓ] at h4ms
    exact Nat.div_lt_of_lt_mul (by omega)⟩

private def z3Trip0 (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N))))
    (p : Fin (z3M (Nat.log 2 N)) → Fin (z3S (Nat.log 2 N))) : Fin N → Bool :=
  let ℓ := Nat.log 2 N; let m := z3M ℓ; let c := z3C ℓ; let r := z3R ℓ
  fun idx =>
    if h0 : idx.val % 4 = 0 ∧ idx.val / 4 < m then
      let k := (σ ⟨idx.val / 4, h0.2⟩).val
      decide ((c - 2 * r ≤ k ∧ k < 2 * c - 4 * r) ∨ (3 * c - 4 * r ≤ k ∧ k < m - 2 * r))
    else if h1 : idx.val % 4 = 1 ∧ idx.val / 4 < m then
      let k := (σ ⟨idx.val / 4, h1.2⟩).val
      decide (2 * c - 4 * r ≤ k ∧ k < 3 * c - 5 * r)
    else if h2 : idx.val % 4 = 2 ∧ idx.val < 2 ^ ℓ then
      let i : Fin m := ⟨(idx.val / 4) % m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      let j := z3PayOffset N hℓ idx h2.2
      let k := (σ i).val
      decide (((c - 2 * r ≤ k ∧ k < 2 * c - 4 * r) ∨ (3 * c - 5 * r ≤ k ∧ k < m - 2 * r)) ∧
        j = p i)
    else false

private def z3Trip1 (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N))))
    (p : Fin (z3M (Nat.log 2 N)) → Fin (z3S (Nat.log 2 N))) : Fin N → Bool :=
  let ℓ := Nat.log 2 N; let m := z3M ℓ; let c := z3C ℓ; let r := z3R ℓ
  fun idx =>
    if h0 : idx.val % 4 = 0 ∧ idx.val / 4 < m then
      let k := (σ ⟨idx.val / 4, h0.2⟩).val
      decide ((c - 2 * r ≤ k ∧ k < 2 * c - 4 * r) ∨
        (3 * c - 4 * r ≤ k ∧ k < 3 * c - 3 * r) ∨ m - 2 * r ≤ k)
    else if h1 : idx.val % 4 = 1 ∧ idx.val / 4 < m then
      let k := (σ ⟨idx.val / 4, h1.2⟩).val
      decide (2 * c - 4 * r ≤ k ∧ k < 3 * c - 5 * r)
    else if h2 : idx.val % 4 = 2 ∧ idx.val < 2 ^ ℓ then
      let i : Fin m := ⟨(idx.val / 4) % m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      let j := z3PayOffset N hℓ idx h2.2
      let k := (σ i).val
      decide ((k < c - 2 * r ∨ (3 * c - 5 * r ≤ k ∧ k < m - 2 * r)) ∧ j = p i)
    else false

private def z3Trip2 (N : ℕ) (hℓ : 12 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N))))
    (p : Fin (z3M (Nat.log 2 N)) → Fin (z3S (Nat.log 2 N))) : Fin N → Bool :=
  let ℓ := Nat.log 2 N; let m := z3M ℓ; let c := z3C ℓ; let r := z3R ℓ
  fun idx =>
    if h0 : idx.val % 4 = 0 ∧ idx.val / 4 < m then
      let k := (σ ⟨idx.val / 4, h0.2⟩).val
      decide ((c - 2 * r ≤ k ∧ k < 2 * c - 4 * r) ∨ (3 * c - 4 * r ≤ k ∧ k < 3 * c - 3 * r))
    else if h1 : idx.val % 4 = 1 ∧ idx.val / 4 < m then
      let k := (σ ⟨idx.val / 4, h1.2⟩).val
      decide ((2 * c - 4 * r ≤ k ∧ k < 3 * c - 5 * r) ∨ 3 * c - 3 * r ≤ k)
    else if h2 : idx.val % 4 = 2 ∧ idx.val < 2 ^ ℓ then
      let i : Fin m := ⟨(idx.val / 4) % m, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      let j := z3PayOffset N hℓ idx h2.2
      let k := (σ i).val
      decide ((k < 3 * c - 3 * r ∨ m - r ≤ k) ∧ j = p i)
    else false

private def z3Ref (N : ℕ) (_hℓ : 12 ≤ Nat.log 2 N)
    (v : Fin (z3M (Nat.log 2 N)) → Fin 3) : Fin N → Bool :=
  let m := z3M (Nat.log 2 N)
  fun idx =>
    if h0 : idx.val % 4 = 0 ∧ idx.val / 4 < m then decide (v ⟨idx.val / 4, h0.2⟩ = 1)
    else if h1 : idx.val % 4 = 1 ∧ idx.val / 4 < m then decide (v ⟨idx.val / 4, h1.2⟩ = 2)
    else false

private def z3VOf (N : ℕ) (_hℓ : 12 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N)))) (i : Fin (z3M (Nat.log 2 N))) : Fin 3 :=
  let ℓ := Nat.log 2 N
  let m := z3M ℓ
  let c := z3C ℓ
  let r := z3R ℓ
  let k := (σ i).val
  if 2 * c - 4 * r ≤ k ∧ k < 3 * c - 5 * r then 2
  else if (c - 2 * r ≤ k ∧ k < 2 * c - 4 * r) ∨
      (3 * c - 4 * r ≤ k ∧ k < 3 * c - 3 * r) ∨ m - 2 * r ≤ k then 1
  else 0

private theorem fin3_if_eq {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : ¬ (P ∧ Q)) :
    ((if Q then (2 : Fin 3) else if P then 1 else 0) = 0 ↔ ¬ P ∧ ¬ Q) ∧
    ((if Q then (2 : Fin 3) else if P then 1 else 0) = 1 ↔ P) ∧
    ((if Q then (2 : Fin 3) else if P then 1 else 0) = 2 ↔ Q) := by
  by_cases hQ : Q
  · have hP : ¬ P := fun hp => hPQ ⟨hp, hQ⟩
    simp [hQ, hP]
  · by_cases hP : P <;> simp [hQ, hP]

private theorem z3VOf_eq {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N)))) (i : Fin (z3M (Nat.log 2 N))) :
    (z3VOf N hℓ σ i = 0 ↔
      (σ i).val < z3C (Nat.log 2 N) - 2 * z3R (Nat.log 2 N) ∨
      (3 * z3C (Nat.log 2 N) - 5 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
        (σ i).val < 3 * z3C (Nat.log 2 N) - 4 * z3R (Nat.log 2 N)) ∨
      (3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
        (σ i).val < z3M (Nat.log 2 N) - 2 * z3R (Nat.log 2 N))) ∧
    (z3VOf N hℓ σ i = 1 ↔
      (z3C (Nat.log 2 N) - 2 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
        (σ i).val < 2 * z3C (Nat.log 2 N) - 4 * z3R (Nat.log 2 N)) ∨
      (3 * z3C (Nat.log 2 N) - 4 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
        (σ i).val < 3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N)) ∨
      z3M (Nat.log 2 N) - 2 * z3R (Nat.log 2 N) ≤ (σ i).val) ∧
    (z3VOf N hℓ σ i = 2 ↔
      2 * z3C (Nat.log 2 N) - 4 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
        (σ i).val < 3 * z3C (Nat.log 2 N) - 5 * z3R (Nat.log 2 N)) := by
  have ⟨_, _, hr2, _, _, h3c_ge, h3c_le, h10r⟩ := z3_param_facts hℓ
  have hfe := fin3_if_eq
    (P := (z3C (Nat.log 2 N) - 2 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
        (σ i).val < 2 * z3C (Nat.log 2 N) - 4 * z3R (Nat.log 2 N)) ∨
      (3 * z3C (Nat.log 2 N) - 4 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
        (σ i).val < 3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N)) ∨
      z3M (Nat.log 2 N) - 2 * z3R (Nat.log 2 N) ≤ (σ i).val)
    (Q := 2 * z3C (Nat.log 2 N) - 4 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
      (σ i).val < 3 * z3C (Nat.log 2 N) - 5 * z3R (Nat.log 2 N)) (by omega)
  exact ⟨hfe.1.trans ⟨fun _ => by omega, fun _ => by omega⟩, hfe.2.1, hfe.2.2⟩

private theorem z3VOf_swap_eq {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N)))) (a₁ a₂ : Fin (z3M (Nat.log 2 N)))
    (h1 : (z3VOf N hℓ (Equiv.refl _) a₁ = 1 ↔ z3VOf N hℓ (Equiv.refl _) a₂ = 1))
    (h2 : (z3VOf N hℓ (Equiv.refl _) a₁ = 2 ↔ z3VOf N hℓ (Equiv.refl _) a₂ = 2)) :
    z3VOf N hℓ (Equiv.swap a₁ a₂ * σ) = z3VOf N hℓ σ := by
  funext j
  have hval : ∀ k : Fin (z3M (Nat.log 2 N)),
      z3VOf N hℓ (Equiv.swap a₁ a₂ * σ) j = z3VOf N hℓ (Equiv.refl _) ((Equiv.swap a₁ a₂) (σ j)) ∧
      z3VOf N hℓ σ j = z3VOf N hℓ (Equiv.refl _) (σ j) := fun _ => ⟨rfl, rfl⟩
  rw [(hval a₁).1, (hval a₁).2]
  by_cases ha1 : σ j = a₁
  · rw [ha1, Equiv.swap_apply_left]
    generalize hx : z3VOf N hℓ (Equiv.refl _) a₂ = x at h1 h2 ⊢
    generalize hy : z3VOf N hℓ (Equiv.refl _) a₁ = y at h1 h2 ⊢
    fin_cases x <;> fin_cases y <;> simp_all
  · by_cases ha2 : σ j = a₂
    · rw [ha2, Equiv.swap_apply_right]
      generalize hx : z3VOf N hℓ (Equiv.refl _) a₁ = x at h1 h2 ⊢
      generalize hy : z3VOf N hℓ (Equiv.refl _) a₂ = y at h1 h2 ⊢
      fin_cases x <;> fin_cases y <;> simp_all
    · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]

private theorem z3Trip1_tag_eq {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N))))
    (p : Fin (z3M (Nat.log 2 N)) → Fin (z3S (Nat.log 2 N)))
    (i : Fin (z3M (Nat.log 2 N))) :
    z3Tag N hℓ (z3Trip1 N hℓ σ p) i = z3VOf N hℓ σ i := by
  have hilt : i.val < z3M (Nat.log 2 N) := i.isLt
  have hm1 : (1 + 4 * i.val) % 4 = 1 := by omega
  have hd4 : (1 + 4 * i.val) / 4 = i.val := by omega
  rw [z3Tag_eq]; dsimp only [z3Trip1, z3VOf]
  simp only [z3Tag0Idx_val, z3Tag1Idx_val, Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ (by decide : 0 < 4), hm1, hd4, Nat.one_ne_zero, false_and, hilt,
    and_self, ↓reduceDIte, Fin.eta, decide_eq_true_eq]

private theorem z3Trip1_pay_eq {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N))))
    (p : Fin (z3M (Nat.log 2 N)) → Fin (z3S (Nat.log 2 N)))
    (i : Fin (z3M (Nat.log 2 N))) (j : Fin (z3S (Nat.log 2 N))) :
    z3Trip1 N hℓ σ p (z3PayIdx N hℓ i j) =
      decide (((σ i).val < z3C (Nat.log 2 N) - 2 * z3R (Nat.log 2 N) ∨
        (3 * z3C (Nat.log 2 N) - 5 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
          (σ i).val < z3M (Nat.log 2 N) - 2 * z3R (Nat.log 2 N))) ∧ j = p i) := by
  let ℓ := Nat.log 2 N; let m := z3M ℓ; let s := z3S ℓ; let c := z3C ℓ; let r := z3R ℓ
  have ⟨_, hprod, _, _, _, _, _, _⟩ :
      2 + z3B ℓ + z3A ℓ = ℓ ∧ 4 * m * s = 2 ^ ℓ ∧ 2 ≤ r ∧
      16 * r * r ≤ m ∧ r ≤ s ∧ m ≤ 3 * c ∧ 3 * c ≤ m + 2 ∧ 10 * r < c := z3_param_facts hℓ
  have hm_pos : 0 < m := Nat.two_pow_pos _
  have hm2 : (2 + 4 * (i.val + m * j.val)) % 4 = 2 := by omega
  have hlt2 : 2 + 4 * (i.val + m * j.val) < 2 ^ ℓ := by
    have hi := i.isLt; have hj := j.isLt
    have : m * (j.val + 1) ≤ m * s := Nat.mul_le_mul_left m hj
    nlinarith
  have hd4 : (2 + 4 * (i.val + m * j.val)) / 4 = i.val + m * j.val := by omega
  have hmodm : (i.val + m * j.val) % m = i.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hdivm : (i.val + m * j.val) / m = j.val := by
    rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt i.isLt, zero_add]
  dsimp only [z3Trip1, z3PayOffset, m, s, c, r, ℓ] at hm2 hlt2 hd4 hmodm hdivm ⊢
  simp only [z3PayIdx_val, hm2, hlt2, hd4, hmodm, hdivm, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, false_and, and_self, ↓reduceDIte, Fin.eta]

private theorem z3Trip1_swap_eq {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N))))
    (p : Fin (z3M (Nat.log 2 N)) → Fin (z3S (Nat.log 2 N)))
    (a₁ a₂ : Fin (z3M (Nat.log 2 N)))
    (h0 : let ℓ := Nat.log 2 N; let m := z3M ℓ; let c := z3C ℓ; let r := z3R ℓ
      ((c - 2 * r ≤ a₁.val ∧ a₁.val < 2 * c - 4 * r) ∨
        (3 * c - 4 * r ≤ a₁.val ∧ a₁.val < 3 * c - 3 * r) ∨ m - 2 * r ≤ a₁.val) ↔
      ((c - 2 * r ≤ a₂.val ∧ a₂.val < 2 * c - 4 * r) ∨
        (3 * c - 4 * r ≤ a₂.val ∧ a₂.val < 3 * c - 3 * r) ∨ m - 2 * r ≤ a₂.val))
    (h1 : let ℓ := Nat.log 2 N; let c := z3C ℓ; let r := z3R ℓ
      (2 * c - 4 * r ≤ a₁.val ∧ a₁.val < 3 * c - 5 * r) ↔
      (2 * c - 4 * r ≤ a₂.val ∧ a₂.val < 3 * c - 5 * r))
    (h2 : let ℓ := Nat.log 2 N; let m := z3M ℓ; let c := z3C ℓ; let r := z3R ℓ
      (a₁.val < c - 2 * r ∨ (3 * c - 5 * r ≤ a₁.val ∧ a₁.val < m - 2 * r)) ↔
      (a₂.val < c - 2 * r ∨ (3 * c - 5 * r ≤ a₂.val ∧ a₂.val < m - 2 * r))) :
    z3Trip1 N hℓ (Equiv.swap a₁ a₂ * σ) p = z3Trip1 N hℓ σ p := by
  let ℓ := Nat.log 2 N; let m := z3M ℓ
  have hm_pos : 0 < m := Nat.two_pow_pos _
  have hswap : ∀ (P : Fin m → Prop), (P a₁ ↔ P a₂) → ∀ j : Fin m,
      P ((Equiv.swap a₁ a₂) (σ j)) ↔ P (σ j) := by
    intro P hP j
    by_cases ha1 : σ j = a₁
    · rw [ha1, Equiv.swap_apply_left]; exact hP.symm
    · by_cases ha2 : σ j = a₂
      · rw [ha2, Equiv.swap_apply_right]; exact hP
      · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
  funext coord; dsimp only [z3Trip1]
  dsimp only at h0 h1 h2
  split_ifs with hc0 hc1 hc2
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; simp only [Equiv.Perm.mul_apply]
    exact hswap (fun k => (z3C (Nat.log 2 N) - 2 * z3R (Nat.log 2 N) ≤ k.val ∧
      k.val < 2 * z3C (Nat.log 2 N) - 4 * z3R (Nat.log 2 N)) ∨
      (3 * z3C (Nat.log 2 N) - 4 * z3R (Nat.log 2 N) ≤ k.val ∧
      k.val < 3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N)) ∨
      z3M (Nat.log 2 N) - 2 * z3R (Nat.log 2 N) ≤ k.val) h0 ⟨coord.val / 4, hc0.2⟩
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; simp only [Equiv.Perm.mul_apply]
    exact hswap (fun k => 2 * z3C (Nat.log 2 N) - 4 * z3R (Nat.log 2 N) ≤ k.val ∧
      k.val < 3 * z3C (Nat.log 2 N) - 5 * z3R (Nat.log 2 N)) h1 ⟨coord.val / 4, hc1.2⟩
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; simp only [Equiv.Perm.mul_apply]
    exact and_congr_left' (hswap (fun k =>
      k.val < z3C (Nat.log 2 N) - 2 * z3R (Nat.log 2 N) ∨
      (3 * z3C (Nat.log 2 N) - 5 * z3R (Nat.log 2 N) ≤ k.val ∧
      k.val < z3M (Nat.log 2 N) - 2 * z3R (Nat.log 2 N))) h2
      ⟨(coord.val / 4) % m, Nat.mod_lt _ hm_pos⟩)
  · rfl

private theorem z3_card_range {m : ℕ} (σ : Equiv.Perm (Fin m)) (a b : ℕ) (hab : a ≤ b)
    (hbm : b ≤ m) :
    (Finset.univ.filter fun i : Fin m => a ≤ (σ i).val ∧ (σ i).val < b).card = b - a := by
  have hbij : (Finset.univ.filter fun i : Fin m => a ≤ (σ i).val ∧ (σ i).val < b).card =
      (Finset.univ : Finset (Fin (b - a))).card :=
    Finset.card_bij (fun i hi => ⟨(σ i).val - a, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h; dsimp only at hv
        exact σ.injective (Fin.ext (by omega)))
      (fun k _ => ⟨σ.symm ⟨a + k.val, by have := k.isLt; omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        have := k.isLt; omega, Fin.ext (by simp)⟩)
  simpa using hbij

private theorem z3_card_union2 {m : ℕ} (σ : Equiv.Perm (Fin m)) (a₁ b₁ a₂ b₂ : ℕ)
    (h1 : a₁ ≤ b₁) (hb : b₁ ≤ a₂) (h2 : a₂ ≤ b₂) (hm2 : b₂ ≤ m) :
    (Finset.univ.filter fun i : Fin m =>
      (a₁ ≤ (σ i).val ∧ (σ i).val < b₁) ∨ (a₂ ≤ (σ i).val ∧ (σ i).val < b₂)).card =
      (b₁ - a₁) + (b₂ - a₂) := by
  have hset : (Finset.univ.filter fun i : Fin m =>
      (a₁ ≤ (σ i).val ∧ (σ i).val < b₁) ∨ (a₂ ≤ (σ i).val ∧ (σ i).val < b₂)) =
      (Finset.univ.filter fun i : Fin m => a₁ ≤ (σ i).val ∧ (σ i).val < b₁) ∪
      (Finset.univ.filter fun i : Fin m => a₂ ≤ (σ i).val ∧ (σ i).val < b₂) := by ext i; simp
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin m => a₁ ≤ (σ i).val ∧ (σ i).val < b₁)
      (Finset.univ.filter fun i : Fin m => a₂ ≤ (σ i).val ∧ (σ i).val < b₂) := by
    rw [Finset.disjoint_left]; intro i ha hb'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'; omega
  rw [hset, Finset.card_union_of_disjoint hdisj,
    z3_card_range σ a₁ b₁ h1 (by omega), z3_card_range σ a₂ b₂ h2 hm2]

private theorem z3_card_union3 {m : ℕ} (σ : Equiv.Perm (Fin m)) (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (h1 : a₁ ≤ b₁) (h12 : b₁ ≤ a₂) (h2 : a₂ ≤ b₂) (h23 : b₂ ≤ a₃) (h3 : a₃ ≤ b₃) (hm3 : b₃ ≤ m) :
    (Finset.univ.filter fun i : Fin m =>
      (a₁ ≤ (σ i).val ∧ (σ i).val < b₁) ∨ (a₂ ≤ (σ i).val ∧ (σ i).val < b₂) ∨
      (a₃ ≤ (σ i).val ∧ (σ i).val < b₃)).card = (b₁ - a₁) + (b₂ - a₂) + (b₃ - a₃) := by
  have hset : (Finset.univ.filter fun i : Fin m =>
      (a₁ ≤ (σ i).val ∧ (σ i).val < b₁) ∨ (a₂ ≤ (σ i).val ∧ (σ i).val < b₂) ∨
      (a₃ ≤ (σ i).val ∧ (σ i).val < b₃)) =
      (Finset.univ.filter fun i : Fin m =>
        (a₁ ≤ (σ i).val ∧ (σ i).val < b₁) ∨ (a₂ ≤ (σ i).val ∧ (σ i).val < b₂)) ∪
      (Finset.univ.filter fun i : Fin m => a₃ ≤ (σ i).val ∧ (σ i).val < b₃) := by
    ext i; simp [or_assoc]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin m =>
        (a₁ ≤ (σ i).val ∧ (σ i).val < b₁) ∨ (a₂ ≤ (σ i).val ∧ (σ i).val < b₂))
      (Finset.univ.filter fun i : Fin m => a₃ ≤ (σ i).val ∧ (σ i).val < b₃) := by
    rw [Finset.disjoint_left]; intro i ha hb'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'; omega
  rw [hset, Finset.card_union_of_disjoint hdisj,
    z3_card_union2 σ a₁ b₁ a₂ b₂ h1 h12 h2 (by omega), z3_card_range σ a₃ b₃ h3 hm3]

private theorem z3Trip_isTypes {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N))))
    (p : Fin (z3M (Nat.log 2 N)) → Fin (z3S (Nat.log 2 N))) :
    z3IsType0 N hℓ (z3Trip0 N hℓ σ p) ∧
    z3IsType1 N hℓ (z3Trip1 N hℓ σ p) ∧
    z3IsType2 N hℓ (z3Trip2 N hℓ σ p) := by
  let ℓ := Nat.log 2 N
  let m := z3M ℓ
  let s := z3S ℓ
  let c := z3C ℓ
  let r := z3R ℓ
  have ⟨_, hprod, hr2, h16rr, hrs, h3c_ge, h3c_le, h10r⟩ :
      2 + z3B ℓ + z3A ℓ = ℓ ∧ 4 * m * s = 2 ^ ℓ ∧ 2 ≤ r ∧
      16 * r * r ≤ m ∧ r ≤ s ∧ m ≤ 3 * c ∧ 3 * c ≤ m + 2 ∧ 10 * r < c := z3_param_facts hℓ
  have hm_pos : 0 < m := Nat.two_pow_pos _
  have hpay_wt : ∀ (Q : Fin m → Prop) [DecidablePred Q] (α : Fin N → Bool),
      (∀ i j, α (z3PayIdx N hℓ i j) = decide (Q i ∧ j = p i)) →
      ∀ i, z3PayWt N hℓ α i = if Q i then 1 else 0 := by
    intro Q _ α hα i
    simp only [z3PayWt_eq_card, hα]
    by_cases hq : Q i
    · have : (Finset.univ.filter fun j : Fin s => decide (Q i ∧ j = p i) = true) = {p i} := by
        ext j; simp [hq]
      rw [this, Finset.card_singleton, ite_eq_left_iff.mpr fun h => absurd hq h]
    · have : (Finset.univ.filter fun j : Fin s => decide (Q i ∧ j = p i) = true) = ∅ := by
        ext j; simp [hq]
      rw [this, Finset.card_empty, ite_eq_right_iff.mpr fun h => absurd h hq]
  have hpay_idx_eval : ∀ (i : Fin m) (j : Fin s),
      (2 + 4 * (i.val + m * j.val)) % 4 = 2 ∧
      (2 + 4 * (i.val + m * j.val)) < 2 ^ ℓ ∧
      (2 + 4 * (i.val + m * j.val)) / 4 = i.val + m * j.val ∧
      (i.val + m * j.val) % m = i.val ∧
      (i.val + m * j.val) / m = j.val := by
    intro i j
    refine ⟨by omega, ?_, by omega, ?_, ?_⟩
    · have hi := i.isLt; have hj := j.isLt
      have : m * (j.val + 1) ≤ m * s := Nat.mul_le_mul_left m hj
      nlinarith
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    · rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt i.isLt, zero_add]
  have hm1_hd4 : ∀ i : Fin m, (1 + 4 * i.val) % 4 = 1 ∧ (1 + 4 * i.val) / 4 = i.val :=
    fun _ => ⟨by omega, by omega⟩
  have ht0_0 : ∀ i : Fin m, z3Trip0 N hℓ σ p (z3Tag0Idx N hℓ i) =
      decide ((c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
        (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < m - 2 * r)) := fun i => by
    have hilt : i.val < z3M (Nat.log 2 N) := i.isLt
    dsimp only [z3Trip0, m, c, r, ℓ]
    simp only [z3Tag0Idx_val, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 4),
      hilt, and_self, ↓reduceDIte, Fin.eta]
  have ht1_0 : ∀ i : Fin m, z3Trip0 N hℓ σ p (z3Tag1Idx N hℓ i) =
      decide (2 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 5 * r) := fun i => by
    have hilt : i.val < z3M (Nat.log 2 N) := i.isLt
    dsimp only [z3Trip0, m, c, r, ℓ]
    simp only [z3Tag1Idx_val, (hm1_hd4 i).1, (hm1_hd4 i).2, Nat.one_ne_zero, false_and, hilt,
      and_self, ↓reduceDIte, Fin.eta]
  have hpay_0 : ∀ i j, z3Trip0 N hℓ σ p (z3PayIdx N hℓ i j) =
      decide (((c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
        (3 * c - 5 * r ≤ (σ i).val ∧ (σ i).val < m - 2 * r)) ∧ j = p i) := fun i j => by
    obtain ⟨hm2, hlt, hd4, hmodm, hdivm⟩ := hpay_idx_eval i j
    dsimp only [z3Trip0, z3PayOffset, m, s, c, r, ℓ] at hm2 hlt hd4 hmodm hdivm ⊢
    simp only [z3PayIdx_val, hm2, hlt, hd4, hmodm, hdivm, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, false_and, and_self, ↓reduceDIte, Fin.eta]
  have hwt_0 := hpay_wt (fun i => (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
    (3 * c - 5 * r ≤ (σ i).val ∧ (σ i).val < m - 2 * r)) (z3Trip0 N hℓ σ p) hpay_0
  have ht0_1 : ∀ i : Fin m, z3Trip1 N hℓ σ p (z3Tag0Idx N hℓ i) =
      decide ((c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
        (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 3 * r) ∨ m - 2 * r ≤ (σ i).val) :=
    fun i => by
      have hilt : i.val < z3M (Nat.log 2 N) := i.isLt
      dsimp only [z3Trip1, m, c, r, ℓ]
      simp only [z3Tag0Idx_val, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 4),
        hilt, and_self, ↓reduceDIte, Fin.eta]
  have ht1_1 : ∀ i : Fin m, z3Trip1 N hℓ σ p (z3Tag1Idx N hℓ i) =
      decide (2 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 5 * r) := fun i => by
    have hilt : i.val < z3M (Nat.log 2 N) := i.isLt
    dsimp only [z3Trip1, m, c, r, ℓ]
    simp only [z3Tag1Idx_val, (hm1_hd4 i).1, (hm1_hd4 i).2, Nat.one_ne_zero, false_and, hilt,
      and_self, ↓reduceDIte, Fin.eta]
  have hwt_1 := hpay_wt (fun i => (σ i).val < c - 2 * r ∨
    (3 * c - 5 * r ≤ (σ i).val ∧ (σ i).val < m - 2 * r)) (z3Trip1 N hℓ σ p) (z3Trip1_pay_eq hℓ σ p)
  have ht0_2 : ∀ i : Fin m, z3Trip2 N hℓ σ p (z3Tag0Idx N hℓ i) =
      decide ((c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
        (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 3 * r)) := fun i => by
    have hilt : i.val < z3M (Nat.log 2 N) := i.isLt
    dsimp only [z3Trip2, m, c, r, ℓ]
    simp only [z3Tag0Idx_val, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 4),
      hilt, and_self, ↓reduceDIte, Fin.eta]
  have ht1_2 : ∀ i : Fin m, z3Trip2 N hℓ σ p (z3Tag1Idx N hℓ i) =
      decide ((2 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 5 * r) ∨
        3 * c - 3 * r ≤ (σ i).val) := fun i => by
    have hilt : i.val < z3M (Nat.log 2 N) := i.isLt
    dsimp only [z3Trip2, m, c, r, ℓ]
    simp only [z3Tag1Idx_val, (hm1_hd4 i).1, (hm1_hd4 i).2, Nat.one_ne_zero, false_and, hilt,
      and_self, ↓reduceDIte, Fin.eta]
  have hpay_2 : ∀ i j, z3Trip2 N hℓ σ p (z3PayIdx N hℓ i j) =
      decide (((σ i).val < 3 * c - 3 * r ∨ m - r ≤ (σ i).val) ∧ j = p i) := fun i j => by
    obtain ⟨hm2, hlt, hd4, hmodm, hdivm⟩ := hpay_idx_eval i j
    dsimp only [z3Trip2, z3PayOffset, m, s, c, r, ℓ] at hm2 hlt hd4 hmodm hdivm ⊢
    simp only [z3PayIdx_val, hm2, hlt, hd4, hmodm, hdivm, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, false_and, and_self, ↓reduceDIte, Fin.eta]
  have hwt_2 := hpay_wt (fun i => (σ i).val < 3 * c - 3 * r ∨ m - r ≤ (σ i).val)
    (z3Trip2 N hℓ σ p) hpay_2
  have htag0_eq : ∀ i : Fin m,
      (z3Tag N hℓ (z3Trip0 N hℓ σ p) i = 0 ↔
        (0 ≤ (σ i).val ∧ (σ i).val < c - 2 * r) ∨
        (3 * c - 5 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 4 * r) ∨
        (m - 2 * r ≤ (σ i).val ∧ (σ i).val < m)) ∧
      (z3Tag N hℓ (z3Trip0 N hℓ σ p) i = 1 ↔
        (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
        (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < m - 2 * r)) ∧
      (z3Tag N hℓ (z3Trip0 N hℓ σ p) i = 2 ↔
        2 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 5 * r) := by
    intro i; have hi : (σ i).val < m := (σ i).isLt
    simp only [z3Tag_eq, ht0_0, ht1_0, decide_eq_true_eq]
    have hfe := fin3_if_eq (P := (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
      (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < m - 2 * r))
      (Q := 2 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 5 * r) (by omega)
    exact ⟨hfe.1.trans ⟨fun _ => by omega, fun _ => by omega⟩, hfe.2.1, hfe.2.2⟩
  have htag1_eq : ∀ i : Fin m,
      (z3Tag N hℓ (z3Trip1 N hℓ σ p) i = 0 ↔
        (0 ≤ (σ i).val ∧ (σ i).val < c - 2 * r) ∨
        (3 * c - 5 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 4 * r) ∨
        (3 * c - 3 * r ≤ (σ i).val ∧ (σ i).val < m - 2 * r)) ∧
      (z3Tag N hℓ (z3Trip1 N hℓ σ p) i = 1 ↔
        (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
        (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 3 * r) ∨
        (m - 2 * r ≤ (σ i).val ∧ (σ i).val < m)) ∧
      (z3Tag N hℓ (z3Trip1 N hℓ σ p) i = 2 ↔
        2 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 5 * r) := by
    intro i; have hi : (σ i).val < m := (σ i).isLt
    simp only [z3Tag_eq, ht0_1, ht1_1, decide_eq_true_eq]
    have hfe := fin3_if_eq (P := (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
      (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 3 * r) ∨ m - 2 * r ≤ (σ i).val)
      (Q := 2 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 5 * r) (by omega)
    exact ⟨hfe.1.trans ⟨fun _ => by omega, fun _ => by omega⟩,
      hfe.2.1.trans ⟨fun _ => by omega, fun _ => by omega⟩, hfe.2.2⟩
  have htag2_eq : ∀ i : Fin m,
      (z3Tag N hℓ (z3Trip2 N hℓ σ p) i = 0 ↔
        (0 ≤ (σ i).val ∧ (σ i).val < c - 2 * r) ∨
        (3 * c - 5 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 4 * r)) ∧
      (z3Tag N hℓ (z3Trip2 N hℓ σ p) i = 1 ↔
        (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
        (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 3 * r)) ∧
      (z3Tag N hℓ (z3Trip2 N hℓ σ p) i = 2 ↔
        (2 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 5 * r) ∨
        3 * c - 3 * r ≤ (σ i).val) := by
    intro i; have hi : (σ i).val < m := (σ i).isLt
    simp only [z3Tag_eq, ht0_2, ht1_2, decide_eq_true_eq]
    have hfe := fin3_if_eq (P := (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
      (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 3 * r))
      (Q := (2 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 5 * r) ∨
        3 * c - 3 * r ≤ (σ i).val) (by omega)
    exact ⟨hfe.1.trans ⟨fun _ => by omega, fun _ => by omega⟩, hfe.2.1, hfe.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Type 0
    refine ⟨⟨fun i => by rw [hwt_0]; split_ifs <;> omega, fun i ⟨h0, h1⟩ => by
      rw [ht0_0, decide_eq_true_eq] at h0; rw [ht1_0, decide_eq_true_eq] at h1; omega⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (z3Trip0 N hℓ σ p) i = 0) =
          Finset.univ.filter fun i : Fin m =>
            (0 ≤ (σ i).val ∧ (σ i).val < c - 2 * r) ∨
            (3 * c - 5 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 4 * r) ∨
            (m - 2 * r ≤ (σ i).val ∧ (σ i).val < m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (htag0_eq i).1]
      rw [hfilt, z3_card_union3 σ 0 (c - 2 * r) (3 * c - 5 * r) (3 * c - 4 * r) (m - 2 * r) m
        (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega) le_rfl]
      change (c - 2 * r - 0) + (3 * c - 4 * r - (3 * c - 5 * r)) + (m - (m - 2 * r)) = c + r
      omega
    · have hfilt : (Finset.univ.filter fun i : Fin m =>
          z3Tag N hℓ (z3Trip0 N hℓ σ p) i = 0 ∧ z3PayWt N hℓ (z3Trip0 N hℓ σ p) i = 0) =
          Finset.univ.filter fun i : Fin m =>
            (0 ≤ (σ i).val ∧ (σ i).val < c - 2 * r) ∨
            (m - 2 * r ≤ (σ i).val ∧ (σ i).val < m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (htag0_eq i).1, hwt_0]
        split_ifs
        · simp only [and_false, false_iff]; omega
        · simp only [and_true]; constructor <;> intro <;> omega
      rw [hfilt, z3_card_union2 σ 0 (c - 2 * r) (m - 2 * r) m
        (Nat.zero_le _) (by omega) (by omega) le_rfl]
      change (c - 2 * r - 0) + (m - (m - 2 * r)) = c; omega
    · have hfilt : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (z3Trip0 N hℓ σ p) i = 1) =
          Finset.univ.filter fun i : Fin m =>
            (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
            (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < m - 2 * r) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (htag0_eq i).2.1]
      rw [hfilt, z3_card_union2 σ (c - 2 * r) (2 * c - 4 * r) (3 * c - 4 * r) (m - 2 * r)
        (by omega) (by omega) (by omega) (by dsimp only [m, r, ℓ]; omega)]
      change (2 * c - 4 * r - (c - 2 * r)) + (m - 2 * r - (3 * c - 4 * r)) = m - 2 * c; omega
    · intro i hi; rw [(htag0_eq i).2.1] at hi; rw [hwt_0]; split_ifs <;> omega
    · intro i hi; rw [(htag0_eq i).2.2] at hi; rw [hwt_0]; split_ifs <;> omega
  · -- Type 1
    refine ⟨⟨fun i => by rw [hwt_1]; split_ifs <;> omega, fun i ⟨h0, h1⟩ => by
      rw [ht0_1, decide_eq_true_eq] at h0; rw [ht1_1, decide_eq_true_eq] at h1; omega⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (z3Trip1 N hℓ σ p) i = 0) =
          Finset.univ.filter fun i : Fin m =>
            (0 ≤ (σ i).val ∧ (σ i).val < c - 2 * r) ∨
            (3 * c - 5 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 4 * r) ∨
            (3 * c - 3 * r ≤ (σ i).val ∧ (σ i).val < m - 2 * r) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (htag1_eq i).1]
      rw [hfilt, z3_card_union3 σ 0 (c - 2 * r) (3 * c - 5 * r) (3 * c - 4 * r)
        (3 * c - 3 * r) (m - 2 * r)
        (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega) (Nat.sub_le _ _)]
      change (c - 2 * r - 0) + (3 * c - 4 * r - (3 * c - 5 * r)) +
        (m - 2 * r - (3 * c - 3 * r)) = m - 2 * c
      omega
    · have hfilt : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (z3Trip1 N hℓ σ p) i = 1) =
          Finset.univ.filter fun i : Fin m =>
            (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
            (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 3 * r) ∨
            (m - 2 * r ≤ (σ i).val ∧ (σ i).val < m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (htag1_eq i).2.1]
      rw [hfilt, z3_card_union3 σ (c - 2 * r) (2 * c - 4 * r) (3 * c - 4 * r) (3 * c - 3 * r)
        (m - 2 * r) m (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl]
      change (2 * c - 4 * r - (c - 2 * r)) + (3 * c - 3 * r - (3 * c - 4 * r)) +
        (m - (m - 2 * r)) = c + r
      omega
    · have hfilt : (Finset.univ.filter fun i : Fin m =>
          z3Tag N hℓ (z3Trip1 N hℓ σ p) i = 1 ∧ z3PayWt N hℓ (z3Trip1 N hℓ σ p) i = 0) =
          Finset.univ.filter fun i : Fin m =>
            (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
            (m - 2 * r ≤ (σ i).val ∧ (σ i).val < m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (htag1_eq i).2.1, hwt_1]
        split_ifs
        · simp only [and_false, false_iff]; omega
        · simp only [and_true]; constructor <;> intro <;> omega
      rw [hfilt, z3_card_union2 σ (c - 2 * r) (2 * c - 4 * r) (m - 2 * r) m
        (by omega) (by omega) (by omega) le_rfl]
      change (2 * c - 4 * r - (c - 2 * r)) + (m - (m - 2 * r)) = c; omega
    · intro i hi; rw [(htag1_eq i).1] at hi; rw [hwt_1]; split_ifs <;> omega
    · intro i hi; rw [(htag1_eq i).2.2] at hi; rw [hwt_1]; split_ifs <;> omega
  · -- Type 2
    refine ⟨⟨fun i => by rw [hwt_2]; split_ifs <;> omega, fun i ⟨h0, h1⟩ => by
      rw [ht0_2, decide_eq_true_eq] at h0; rw [ht1_2, decide_eq_true_eq] at h1; omega⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (z3Trip2 N hℓ σ p) i = 0) =
          Finset.univ.filter fun i : Fin m =>
            (0 ≤ (σ i).val ∧ (σ i).val < c - 2 * r) ∨
            (3 * c - 5 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 4 * r) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (htag2_eq i).1]
      rw [hfilt, z3_card_union2 σ 0 (c - 2 * r) (3 * c - 5 * r) (3 * c - 4 * r)
        (Nat.zero_le _) (by omega) (by omega)
        (by dsimp only [m, c, r, ℓ] at hr2 h3c_le h10r ⊢; omega)]
      change (c - 2 * r - 0) + (3 * c - 4 * r - (3 * c - 5 * r)) = c - r; omega
    · have hfilt : (Finset.univ.filter fun i : Fin m => z3Tag N hℓ (z3Trip2 N hℓ σ p) i = 1) =
          Finset.univ.filter fun i : Fin m =>
            (c - 2 * r ≤ (σ i).val ∧ (σ i).val < 2 * c - 4 * r) ∨
            (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 3 * r) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (htag2_eq i).2.1]
      rw [hfilt, z3_card_union2 σ (c - 2 * r) (2 * c - 4 * r) (3 * c - 4 * r) (3 * c - 3 * r)
        (by omega) (by omega) (by omega)
        (by dsimp only [m, c, r, ℓ] at hr2 h3c_le h10r ⊢; omega)]
      change (2 * c - 4 * r - (c - 2 * r)) + (3 * c - 3 * r - (3 * c - 4 * r)) = c - r; omega
    · have hfilt : (Finset.univ.filter fun i : Fin m =>
          z3Tag N hℓ (z3Trip2 N hℓ σ p) i = 2 ∧ z3PayWt N hℓ (z3Trip2 N hℓ σ p) i = 1) =
          Finset.univ.filter fun i : Fin m =>
            (2 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 5 * r) ∨
            (m - r ≤ (σ i).val ∧ (σ i).val < m) := by
        ext i; have hi : (σ i).val < m := (σ i).isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, (htag2_eq i).2.2, hwt_2]
        split_ifs
        · simp only [and_true]; constructor <;> intro <;> omega
        · simp only [and_false, false_iff]; omega
      rw [hfilt, z3_card_union2 σ (2 * c - 4 * r) (3 * c - 5 * r) (m - r) m
        (by omega) (by omega) (by omega) le_rfl]
      change (3 * c - 5 * r - (2 * c - 4 * r)) + (m - (m - r)) = c; omega
    · intro i hi; rw [(htag2_eq i).1] at hi; rw [hwt_2]; split_ifs <;> omega
    · intro i hi; rw [(htag2_eq i).2.1] at hi; rw [hwt_2]; split_ifs <;> omega

/-! ### Decision-Tree Lower Bound for `zpp3Fn` (`k = 3`) -/

/-- Deterministic choice of accepting DNF term variables at leaf `t.eval x` on input `x`
(empty if `(t.eval x).dnfs 0` evaluates to `false`). -/
private noncomputable def pickTermVars {N : ℕ} (t : NPOracleDTree (Fin N) 1 (Option Bool))
    (x : Fin N → Bool) : Finset (Fin N) :=
  if h : ∃ term ∈ (t.eval x).dnfs 0, term.eval x = true then
    termVars h.choose
  else ∅

private theorem card_pickTermVars_le {N : ℕ} (t : NPOracleDTree (Fin N) 1 (Option Bool))
    (x : Fin N → Bool) : (pickTermVars t x).card ≤ npOracleDTreeMaxWidth t := by
  classical
  simp only [pickTermVars]
  split_ifs with h
  · have hmem : h.choose ∈ (t.eval x).dnfs 0 := h.choose_spec.1
    calc (termVars h.choose).card ≤ h.choose.length := card_termVars_le _
      _ ≤ dnfWidth ((t.eval x).dnfs 0) := length_le_dnfWidth hmem
      _ ≤ (t.eval x).maxWidth := (t.eval x).dnfWidth_le_maxWidth 0
      _ ≤ npOracleDTreeMaxWidth t := eval_maxWidth_le t x
  · exact Nat.zero_le _

private theorem dnf_eval_of_agree_pickTermVars {N : ℕ} (t : NPOracleDTree (Fin N) 1 (Option Bool))
    {x y : Fin N → Bool} (hx : ((t.eval x).dnfs 0).eval x = true)
    (hagree : ∀ coord ∈ pickTermVars t x, y coord = x coord) :
    ((t.eval x).dnfs 0).eval y = true := by
  classical
  have hex : ∃ term ∈ (t.eval x).dnfs 0, term.eval x = true :=
    (DNF.eval_eq_true_iff _ _).mp hx
  have hpick : pickTermVars t x = termVars hex.choose := by simp [pickTermVars, hex]
  rw [hpick] at hagree
  exact dnf_eval_eq_true_of_mem_term hex.choose_spec.1 hex.choose_spec.2
    (fun i hi => (hagree i hi).symm)

private theorem z3_good_score {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (t : NPOracleDTree (Fin N) 1 (Option Bool))
    (hzero : ∀ α ∈ (zpp3Fn N).dom, ∀ b : Bool,
      npOracleDTreeEval t α = some b → b = (zpp3Fn N).val α)
    (hsmall : t.depth + npOracleDTreeMaxWidth t < z3R (Nat.log 2 N))
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N))))
    (p : Fin (z3M (Nat.log 2 N)) → Fin (z3S (Nat.log 2 N)))
    (hb1 : ¬ ∃ i : Fin (z3M (Nat.log 2 N)),
      (z3Tag0Idx N hℓ i ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ)) ∨
        z3Tag1Idx N hℓ i ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ))) ∧
      3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N) ≤ (σ i).val)
    (hb2 : ¬ ∃ i : Fin (z3M (Nat.log 2 N)),
      z3PayIdx N hℓ i (p i) ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ)))
    (hb3 : ¬ ∃ i : Fin (z3M (Nat.log 2 N)),
      3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
        ∃ coord ∈ pickTermVars t (z3Trip1 N hℓ σ p), z3BlockOf N hℓ coord = some i)
    (hb4 : ¬ ∃ i : Fin (z3M (Nat.log 2 N)),
      z3PayWt N hℓ (z3Trip1 N hℓ σ p) i = 0 ∧
        z3PayIdx N hℓ i (p i) ∈ pickTermVars t (z3Trip1 N hℓ σ p)) :
    (if (npOracleDTreeEval t (z3Trip0 N hℓ σ p)).isSome then (1 : ℕ) else 0) +
    (if (npOracleDTreeEval t (z3Trip1 N hℓ σ p)).isSome then 1 else 0) +
    (if (npOracleDTreeEval t (z3Trip2 N hℓ σ p)).isSome then 1 else 0) ≤ 1 := by
  classical
  have ⟨_, _, _, _, _, h3c_ge, h3c_le, h10r⟩ := z3_param_facts hℓ
  have hm_pos : 0 < z3M (Nat.log 2 N) := Nat.two_pow_pos _
  have hlt_tag : ∀ i : Fin (z3M (Nat.log 2 N)),
      (z3Tag0Idx N hℓ i ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ)) ∨
        z3Tag1Idx N hℓ i ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ))) →
      (σ i).val < 3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N) := fun i hi => by
    by_contra hge; exact hb1 ⟨i, hi, by omega⟩
  have hpay_ne : ∀ (coord : Fin N) (hc2 : coord.val % 4 = 2 ∧ coord.val < 2 ^ Nat.log 2 N),
      coord ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ)) →
      z3PayOffset N hℓ coord hc2.2 ≠
        p ⟨(coord.val / 4) % z3M (Nat.log 2 N), Nat.mod_lt _ hm_pos⟩ := by
    intro coord hc2 hcoord heq
    let i : Fin (z3M (Nat.log 2 N)) := ⟨(coord.val / 4) % z3M (Nat.log 2 N), Nat.mod_lt _ hm_pos⟩
    have hceq : coord = z3PayIdx N hℓ i (z3PayOffset N hℓ coord hc2.2) := by
      apply Fin.ext; rw [z3PayIdx_val]; dsimp only [z3PayOffset, i]
      have := Nat.mod_add_div (coord.val / 4) (z3M (Nat.log 2 N)); omega
    exact hb2 ⟨i, heq ▸ hceq ▸ hcoord⟩
  have h0_ref : t.eval (z3Trip0 N hℓ σ p) = t.eval (z3Ref N hℓ (z3VOf N hℓ σ)) := by
    refine eval_eq_of_eq_on_treePath t fun coord hcoord => ?_
    dsimp only [z3Trip0, z3Ref]
    by_cases hc0 : coord.val % 4 = 0 ∧ coord.val / 4 < z3M (Nat.log 2 N)
    · rw [dite_eq_left_of_eq_true (eq_true hc0), dite_eq_left_of_eq_true (eq_true hc0)]
      let i : Fin (z3M (Nat.log 2 N)) := ⟨coord.val / 4, hc0.2⟩
      have hceq : coord = z3Tag0Idx N hℓ i := Fin.ext (by rw [z3Tag0Idx_val]; dsimp [i]; omega)
      have hlt := hlt_tag i (Or.inl (hceq ▸ hcoord))
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, (z3VOf_eq hℓ σ ⟨coord.val / 4, hc0.2⟩).2.1]
      dsimp only [i] at hlt; omega
    · rw [dite_eq_right_of_eq_false (eq_false hc0), dite_eq_right_of_eq_false (eq_false hc0)]
      by_cases hc1 : coord.val % 4 = 1 ∧ coord.val / 4 < z3M (Nat.log 2 N)
      · rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc1)]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, (z3VOf_eq hℓ σ ⟨coord.val / 4, hc1.2⟩).2.2]
      · rw [dite_eq_right_of_eq_false (eq_false hc1), dite_eq_right_of_eq_false (eq_false hc1)]
        by_cases hc2 : coord.val % 4 = 2 ∧ coord.val < 2 ^ Nat.log 2 N
        · rw [dite_eq_left_of_eq_true (eq_true hc2), decide_eq_false_iff_not]
          rintro ⟨_, hj⟩; exact hpay_ne coord hc2 hcoord hj
        · rw [dite_eq_right_of_eq_false (eq_false hc2)]
  have h1_ref : t.eval (z3Trip1 N hℓ σ p) = t.eval (z3Ref N hℓ (z3VOf N hℓ σ)) := by
    refine eval_eq_of_eq_on_treePath t fun coord hcoord => ?_
    dsimp only [z3Trip1, z3Ref]
    by_cases hc0 : coord.val % 4 = 0 ∧ coord.val / 4 < z3M (Nat.log 2 N)
    · rw [dite_eq_left_of_eq_true (eq_true hc0), dite_eq_left_of_eq_true (eq_true hc0)]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, (z3VOf_eq hℓ σ ⟨coord.val / 4, hc0.2⟩).2.1]
    · rw [dite_eq_right_of_eq_false (eq_false hc0), dite_eq_right_of_eq_false (eq_false hc0)]
      by_cases hc1 : coord.val % 4 = 1 ∧ coord.val / 4 < z3M (Nat.log 2 N)
      · rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc1)]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, (z3VOf_eq hℓ σ ⟨coord.val / 4, hc1.2⟩).2.2]
      · rw [dite_eq_right_of_eq_false (eq_false hc1), dite_eq_right_of_eq_false (eq_false hc1)]
        by_cases hc2 : coord.val % 4 = 2 ∧ coord.val < 2 ^ Nat.log 2 N
        · rw [dite_eq_left_of_eq_true (eq_true hc2), decide_eq_false_iff_not]
          rintro ⟨_, hj⟩; exact hpay_ne coord hc2 hcoord hj
        · rw [dite_eq_right_of_eq_false (eq_false hc2)]
  have h2_ref : t.eval (z3Trip2 N hℓ σ p) = t.eval (z3Ref N hℓ (z3VOf N hℓ σ)) := by
    refine eval_eq_of_eq_on_treePath t fun coord hcoord => ?_
    dsimp only [z3Trip2, z3Ref]
    by_cases hc0 : coord.val % 4 = 0 ∧ coord.val / 4 < z3M (Nat.log 2 N)
    · rw [dite_eq_left_of_eq_true (eq_true hc0), dite_eq_left_of_eq_true (eq_true hc0)]
      let i : Fin (z3M (Nat.log 2 N)) := ⟨coord.val / 4, hc0.2⟩
      have hceq : coord = z3Tag0Idx N hℓ i := Fin.ext (by rw [z3Tag0Idx_val]; dsimp [i]; omega)
      have hlt := hlt_tag i (Or.inl (hceq ▸ hcoord))
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, (z3VOf_eq hℓ σ ⟨coord.val / 4, hc0.2⟩).2.1]
      dsimp only [i] at hlt; omega
    · rw [dite_eq_right_of_eq_false (eq_false hc0), dite_eq_right_of_eq_false (eq_false hc0)]
      by_cases hc1 : coord.val % 4 = 1 ∧ coord.val / 4 < z3M (Nat.log 2 N)
      · rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc1)]
        let i : Fin (z3M (Nat.log 2 N)) := ⟨coord.val / 4, hc1.2⟩
        have hceq : coord = z3Tag1Idx N hℓ i := Fin.ext (by rw [z3Tag1Idx_val]; dsimp [i]; omega)
        have hlt := hlt_tag i (Or.inr (hceq ▸ hcoord))
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, (z3VOf_eq hℓ σ ⟨coord.val / 4, hc1.2⟩).2.2]
        dsimp only [i] at hlt; omega
      · rw [dite_eq_right_of_eq_false (eq_false hc1), dite_eq_right_of_eq_false (eq_false hc1)]
        by_cases hc2 : coord.val % 4 = 2 ∧ coord.val < 2 ^ Nat.log 2 N
        · rw [dite_eq_left_of_eq_true (eq_true hc2), decide_eq_false_iff_not]
          rintro ⟨_, hj⟩; exact hpay_ne coord hc2 hcoord hj
        · rw [dite_eq_right_of_eq_false (eq_false hc2)]
  have h12 : ((t.eval (z3Trip1 N hℓ σ p)).dnfs 0).eval (z3Trip1 N hℓ σ p) = true →
      ((t.eval (z3Trip1 N hℓ σ p)).dnfs 0).eval (z3Trip2 N hℓ σ p) = true := by
    intro hdnf
    refine dnf_eval_of_agree_pickTermVars t hdnf fun coord hcoord => ?_
    dsimp only [z3Trip2, z3Trip1]
    by_cases hc0 : coord.val % 4 = 0 ∧ coord.val / 4 < z3M (Nat.log 2 N)
    · rw [dite_eq_left_of_eq_true (eq_true hc0), dite_eq_left_of_eq_true (eq_true hc0)]
      let i : Fin (z3M (Nat.log 2 N)) := ⟨coord.val / 4, hc0.2⟩
      have hblk : z3BlockOf N hℓ coord = some i := z3BlockOf_of_mod0 hℓ hc0.1 hc0.2
      have hlt : (σ i).val < 3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N) := by
        by_contra hge; exact hb3 ⟨i, by omega, coord, hcoord, hblk⟩
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; dsimp only [i] at hlt ⊢; omega
    · rw [dite_eq_right_of_eq_false (eq_false hc0), dite_eq_right_of_eq_false (eq_false hc0)]
      by_cases hc1 : coord.val % 4 = 1 ∧ coord.val / 4 < z3M (Nat.log 2 N)
      · rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc1)]
        let i : Fin (z3M (Nat.log 2 N)) := ⟨coord.val / 4, hc1.2⟩
        have hblk : z3BlockOf N hℓ coord = some i := z3BlockOf_of_mod1 hℓ hc1.1 hc1.2
        have hlt : (σ i).val < 3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N) := by
          by_contra hge; exact hb3 ⟨i, by omega, coord, hcoord, hblk⟩
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; dsimp only [i] at hlt ⊢; omega
      · rw [dite_eq_right_of_eq_false (eq_false hc1), dite_eq_right_of_eq_false (eq_false hc1)]
        by_cases hc2 : coord.val % 4 = 2 ∧ coord.val < 2 ^ Nat.log 2 N
        · rw [dite_eq_left_of_eq_true (eq_true hc2), dite_eq_left_of_eq_true (eq_true hc2)]
          let i : Fin (z3M (Nat.log 2 N)) :=
            ⟨(coord.val / 4) % z3M (Nat.log 2 N), Nat.mod_lt _ hm_pos⟩
          let j : Fin (z3S (Nat.log 2 N)) := z3PayOffset N hℓ coord hc2.2
          have hceq : coord = z3PayIdx N hℓ i j := by
            apply Fin.ext; rw [z3PayIdx_val]; dsimp only [z3PayOffset, i, j]
            have := Nat.mod_add_div (coord.val / 4) (z3M (Nat.log 2 N)); omega
          have hblk : z3BlockOf N hℓ coord = some i := z3BlockOf_of_mod2 hℓ hc2.1 hc2.2
          have hlt : (σ i).val < 3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N) := by
            by_contra hge; exact hb3 ⟨i, by omega, coord, hcoord, hblk⟩
          by_cases h1in : (σ i).val < z3C (Nat.log 2 N) - 2 * z3R (Nat.log 2 N) ∨
              (3 * z3C (Nat.log 2 N) - 5 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
                (σ i).val < z3M (Nat.log 2 N) - 2 * z3R (Nat.log 2 N))
          · rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
            dsimp only [i, j] at hlt h1in ⊢
            constructor <;> rintro ⟨_, hj⟩ <;> exact ⟨by omega, hj⟩
          · have hwt0 : z3PayWt N hℓ (z3Trip1 N hℓ σ p) i = 0 := by
              rw [z3PayWt_eq_card, Finset.card_eq_zero]; ext j'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, z3Trip1_pay_eq, decide_eq_true_eq, not_and]
              intro h1'; exact absurd h1' h1in
            have hne : j ≠ p i := fun heq => hb4 ⟨i, hwt0, heq ▸ hceq ▸ hcoord⟩
            rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
            constructor <;> rintro ⟨_, hj⟩ <;> exact absurd hj hne
        · rw [dite_eq_right_of_eq_false (eq_false hc2), dite_eq_right_of_eq_false (eq_false hc2)]
  obtain ⟨ht0, ht1, ht2⟩ := z3Trip_isTypes hℓ σ p
  exact z3_same_leaf_score_le_one hℓ t hzero hsmall ht0 ht1 ht2
    (h0_ref.trans h1_ref.symm) (h1_ref.trans h2_ref.symm) h12

private theorem card_filter_mul_le_of_fiberwise {α β : Type*} [Fintype α] [Finite β]
    [DecidableEq β] (f : α → β) (P : α → Prop) [DecidablePred P] (a b : ℕ)
    (h : ∀ y : β, a * (Finset.univ.filter fun x : α => f x = y ∧ P x).card ≤
      b * (Finset.univ.filter fun x : α => f x = y).card) :
    a * (Finset.univ.filter P).card ≤ b * Fintype.card α := by
  have := Fintype.ofFinite β
  have hp1 : (Finset.univ.filter P).card =
      ∑ y : β, (Finset.univ.filter fun x : α => f x = y ∧ P x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun y _ => by congr 1; ext x; simp [and_comm]
  have hp2 : Fintype.card α = ∑ y : β, (Finset.univ.filter fun x : α => f x = y).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  rw [hp1, Finset.mul_sum, hp2, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => h y

private def z3SetA0 (ℓ : ℕ) : Finset (Fin (z3M ℓ)) :=
  let m := z3M ℓ; let c := z3C ℓ; let r := z3R ℓ
  Finset.univ.filter fun k : Fin m =>
    (0 ≤ k.val ∧ k.val < c - 2 * r) ∨ (3 * c - 5 * r ≤ k.val ∧ k.val < 3 * c - 4 * r) ∨
    (3 * c - 3 * r ≤ k.val ∧ k.val < m - 2 * r)

private def z3SetDa (ℓ : ℕ) : Finset (Fin (z3M ℓ)) :=
  Finset.univ.filter fun k : Fin (z3M ℓ) =>
    3 * z3C ℓ - 3 * z3R ℓ ≤ k.val ∧ k.val < z3M ℓ - 2 * z3R ℓ

private def z3SetDbc (ℓ : ℕ) : Finset (Fin (z3M ℓ)) :=
  Finset.univ.filter fun k : Fin (z3M ℓ) => z3M ℓ - 2 * z3R ℓ ≤ k.val ∧ k.val < z3M ℓ

private theorem z3Sets_facts {ℓ : ℕ} (hℓ : 12 ≤ ℓ) :
    (z3SetA0 ℓ).card = z3M ℓ - 2 * z3C ℓ ∧ (z3SetDa ℓ).card ≤ 2 * z3R ℓ ∧
    (z3SetDbc ℓ).card = 2 * z3R ℓ ∧ z3SetDa ℓ ⊆ z3SetA0 ℓ := by
  have ⟨_, _, _, _, _, h3c_ge, h3c_le, h10r⟩ := z3_param_facts hℓ
  refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
  · have := z3_card_union3 (Equiv.refl (Fin (z3M ℓ))) 0 (z3C ℓ - 2 * z3R ℓ)
      (3 * z3C ℓ - 5 * z3R ℓ) (3 * z3C ℓ - 4 * z3R ℓ) (3 * z3C ℓ - 3 * z3R ℓ)
      (z3M ℓ - 2 * z3R ℓ) (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only [Equiv.refl_apply] at this; rw [show (z3SetA0 ℓ).card = _ from this]; omega
  · have := z3_card_range (Equiv.refl (Fin (z3M ℓ))) (3 * z3C ℓ - 3 * z3R ℓ) (z3M ℓ - 2 * z3R ℓ)
      (by omega) (by omega)
    dsimp only [Equiv.refl_apply] at this; rw [show (z3SetDa ℓ).card = _ from this]; omega
  · have := z3_card_range (Equiv.refl (Fin (z3M ℓ))) (z3M ℓ - 2 * z3R ℓ) (z3M ℓ) (by omega) le_rfl
    dsimp only [Equiv.refl_apply] at this; rw [show (z3SetDbc ℓ).card = _ from this]; omega
  · simp only [z3SetDa, z3SetA0, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact Or.inr (Or.inr hk)

private theorem z3_bad1_card {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (t : NPOracleDTree (Fin N) 1 (Option Bool)) :
    (z3M (Nat.log 2 N) - 2 * z3C (Nat.log 2 N)) *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (z3M (Nat.log 2 N))) =>
        ∃ i : Fin (z3M (Nat.log 2 N)),
          (z3Tag0Idx N hℓ i ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ)) ∨
           z3Tag1Idx N hℓ i ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ))) ∧
          3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N) ≤ (σ i).val).card ≤
      t.depth * (2 * z3R (Nat.log 2 N)) * Fintype.card (Equiv.Perm (Fin (z3M (Nat.log 2 N)))) := by
  classical
  have ⟨_, _, _, _, _, h3c_ge, h3c_le, h10r⟩ := z3_param_facts hℓ
  have ⟨hA0_card, hDa_card, hDbc_card, hDa_sub⟩ := z3Sets_facts hℓ
  let m := z3M (Nat.log 2 N); let c := z3C (Nat.log 2 N); let r := z3R (Nat.log 2 N)
  let Da := z3SetDa (Nat.log 2 N)
  let Dbc := z3SetDbc (Nat.log 2 N)
  let A1 : Finset (Fin m) := Finset.univ.filter fun k : Fin m =>
    (c - 2 * r ≤ k.val ∧ k.val < 2 * c - 4 * r) ∨
    (3 * c - 4 * r ≤ k.val ∧ k.val < 3 * c - 3 * r) ∨ (m - 2 * r ≤ k.val ∧ k.val < m)
  have hA1_card : A1.card = c + r := by
    have := z3_card_union3 (Equiv.refl (Fin m)) (c - 2 * r) (2 * c - 4 * r) (3 * c - 4 * r)
      (3 * c - 3 * r) (m - 2 * r) m (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
    dsimp only [Equiv.refl_apply] at this; rw [show A1.card = _ from this]; omega
  have hDbc_sub1 : Dbc ⊆ A1 := fun k hk => by
    simp only [Dbc, z3SetDbc, A1, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact Or.inr (Or.inr hk)
  let bad1 (σ : Equiv.Perm (Fin m)) : Prop :=
    ∃ i : Fin m, (z3Tag0Idx N hℓ i ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ)) ∨
      z3Tag1Idx N hℓ i ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ))) ∧ 3 * c - 3 * r ≤ (σ i).val
  have hfiber : ∀ v : Fin m → Fin 3,
      (m - 2 * c) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        z3VOf N hℓ σ = v ∧ bad1 σ).card ≤
        t.depth * (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          z3VOf N hℓ σ = v).card := by
    intro v
    let Qv : Finset (Fin m) := Finset.univ.filter fun i : Fin m =>
      (z3Tag0Idx N hℓ i ∈ treePath t (z3Ref N hℓ v) ∨
       z3Tag1Idx N hℓ i ∈ treePath t (z3Ref N hℓ v)) ∧ v i ≠ 2
    have hQv_card : Qv.card ≤ t.depth := by
      let f : Fin N → Finset (Fin m) := fun coord => (z3BlockOf N hℓ coord).toFinset
      have hsub : Qv ⊆ (treePath t (z3Ref N hℓ v)).biUnion f := by
        intro i hi
        simp only [Qv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          f, Option.mem_toFinset] at hi ⊢
        rcases hi.1 with h0 | h1
        · exact ⟨z3Tag0Idx N hℓ i, h0, z3BlockOf_tag0 hℓ i⟩
        · exact ⟨z3Tag1Idx N hℓ i, h1, z3BlockOf_tag1 hℓ i⟩
      calc Qv.card ≤ ((treePath t (z3Ref N hℓ v)).biUnion f).card := Finset.card_le_card hsub
        _ ≤ ∑ coord ∈ treePath t (z3Ref N hℓ v), (f coord).card := Finset.card_biUnion_le
        _ ≤ ∑ _coord ∈ treePath t (z3Ref N hℓ v), 1 :=
            Finset.sum_le_sum fun coord _ => by dsimp only [f]; cases z3BlockOf N hℓ coord <;> simp
        _ = (treePath t (z3Ref N hℓ v)).card := by simp
        _ ≤ t.depth := card_treePath_le t _
    have hsub_bad : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        z3VOf N hℓ σ = v ∧ bad1 σ) ⊆
        Qv.biUnion fun i => Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          z3VOf N hℓ σ = v ∧ 3 * c - 3 * r ≤ (σ i).val := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Qv] at hσ ⊢
      obtain ⟨hv, i, hmem, hge⟩ := hσ
      have hne2 : v i ≠ 2 := fun h2 => by
        have := (z3VOf_eq hℓ σ i).2.2.mp (hv ▸ h2); dsimp only [c, r] at hge; omega
      exact ⟨i, ⟨hv ▸ hmem, hne2⟩, hv, hge⟩
    have hper_i : ∀ i ∈ Qv,
        (m - 2 * c) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          z3VOf N hℓ σ = v ∧ 3 * c - 3 * r ≤ (σ i).val).card ≤
          (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3VOf N hℓ σ = v).card := by
      intro i hi
      have hne2 : v i ≠ 2 := (Finset.mem_filter.mp hi).2.2
      have hv01 : v i = 0 ∨ v i = 1 := by
        generalize h : v i = tg at hne2 ⊢; fin_cases tg <;> simp_all
      rcases hv01 with hv0 | hv1
      · have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3VOf N hℓ σ = v ∧ 3 * c - 3 * r ≤ (σ i).val) =
            Finset.univ.filter fun σ : Equiv.Perm (Fin m) => z3VOf N hℓ σ = v ∧ σ i ∈ Da := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Da, z3SetDa]
          refine ⟨fun ⟨hv, hge⟩ => ⟨hv, hge, ?_⟩, fun ⟨hv, hge, _⟩ => ⟨hv, hge⟩⟩
          have := (z3VOf_eq hℓ σ i).1.mp (hv ▸ hv0); dsimp only [m, c, r] at hge ⊢; omega
        rw [hfilt, ← hA0_card]
        have heq := perm_fiber_uniform (fun σ => z3VOf N hℓ σ = v) i hDa_sub
          (fun σ hσ => by
            have := (z3VOf_eq hℓ σ i).1.mp (hσ ▸ hv0)
            simp only [z3SetA0, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun σ a₁ ha₁ a₂ ha₂ => by
            simp only [z3SetA0, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
            rw [z3VOf_swap_eq hℓ σ a₁ a₂
              (by rw [(z3VOf_eq hℓ _ a₁).2.1, (z3VOf_eq hℓ _ a₂).2.1]
                  dsimp only [Equiv.refl_apply] at ha₁ ha₂ ⊢; omega)
              (by rw [(z3VOf_eq hℓ _ a₁).2.2, (z3VOf_eq hℓ _ a₂).2.2]
                  dsimp only [Equiv.refl_apply] at ha₁ ha₂ ⊢; omega)])
        rw [heq]; exact Nat.mul_le_mul_right _ hDa_card
      · have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3VOf N hℓ σ = v ∧ 3 * c - 3 * r ≤ (σ i).val) =
            Finset.univ.filter fun σ : Equiv.Perm (Fin m) => z3VOf N hℓ σ = v ∧ σ i ∈ Dbc := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Dbc, z3SetDbc]
          refine ⟨fun ⟨hv, hge⟩ => ⟨hv, ?_, (σ i).isLt⟩, fun ⟨hv, hge, _⟩ => ⟨hv, ?_⟩⟩
          · have := (z3VOf_eq hℓ σ i).2.1.mp (hv ▸ hv1); dsimp only [m, c, r] at hge ⊢; omega
          · dsimp only [m, c, r] at hge ⊢; omega
        rw [hfilt]
        have heq := perm_fiber_uniform (fun σ => z3VOf N hℓ σ = v) i hDbc_sub1
          (fun σ hσ => by
            have := (z3VOf_eq hℓ σ i).2.1.mp (hσ ▸ hv1)
            have hilt := (σ i).isLt
            simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [m, c, r] at hilt ⊢; omega)
          (fun σ a₁ ha₁ a₂ ha₂ => by
            simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
            rw [z3VOf_swap_eq hℓ σ a₁ a₂
              (by rw [(z3VOf_eq hℓ _ a₁).2.1, (z3VOf_eq hℓ _ a₂).2.1]
                  dsimp only [Equiv.refl_apply, m, c, r] at ha₁ ha₂ ⊢; omega)
              (by rw [(z3VOf_eq hℓ _ a₁).2.2, (z3VOf_eq hℓ _ a₂).2.2]
                  dsimp only [Equiv.refl_apply, m, c, r] at ha₁ ha₂ ⊢; omega)])
        rw [hA1_card, hDbc_card] at heq
        calc (m - 2 * c) * _ ≤ (c + r) * _ :=
              Nat.mul_le_mul_right _ (by dsimp only [m, c, r]; omega)
          _ = (2 * r) * _ := heq
    calc (m - 2 * c) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3VOf N hℓ σ = v ∧ bad1 σ).card
        ≤ (m - 2 * c) * (Qv.biUnion fun i => Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3VOf N hℓ σ = v ∧ 3 * c - 3 * r ≤ (σ i).val).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub_bad)
      _ ≤ (m - 2 * c) * ∑ i ∈ Qv, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3VOf N hℓ σ = v ∧ 3 * c - 3 * r ≤ (σ i).val).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i ∈ Qv, (m - 2 * c) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3VOf N hℓ σ = v ∧ 3 * c - 3 * r ≤ (σ i).val).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ Qv, (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3VOf N hℓ σ = v).card := Finset.sum_le_sum hper_i
      _ = Qv.card * (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3VOf N hℓ σ = v).card := by rw [Finset.sum_const, smul_eq_mul, ← mul_assoc]
      _ ≤ t.depth * (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3VOf N hℓ σ = v).card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQv_card)
  exact card_filter_mul_le_of_fiberwise (z3VOf N hℓ) bad1 (m - 2 * c) (t.depth * (2 * r)) hfiber

private theorem z3_bad3_card {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (t : NPOracleDTree (Fin N) 1 (Option Bool))
    (p : Fin (z3M (Nat.log 2 N)) → Fin (z3S (Nat.log 2 N))) :
    (z3M (Nat.log 2 N) - 2 * z3C (Nat.log 2 N)) *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (z3M (Nat.log 2 N))) =>
        ∃ i : Fin (z3M (Nat.log 2 N)),
          3 * z3C (Nat.log 2 N) - 3 * z3R (Nat.log 2 N) ≤ (σ i).val ∧
            ∃ coord ∈ pickTermVars t (z3Trip1 N hℓ σ p), z3BlockOf N hℓ coord = some i).card ≤
      npOracleDTreeMaxWidth t * (2 * z3R (Nat.log 2 N)) *
        Fintype.card (Equiv.Perm (Fin (z3M (Nat.log 2 N)))) := by
  classical
  have ⟨_, _, _, _, _, h3c_ge, h3c_le, h10r⟩ := z3_param_facts hℓ
  have ⟨hA0_card, hDa_card, hDbc_card, hDa_sub⟩ := z3Sets_facts hℓ
  let m := z3M (Nat.log 2 N); let c := z3C (Nat.log 2 N); let r := z3R (Nat.log 2 N)
  let Da := z3SetDa (Nat.log 2 N)
  let Dbc := z3SetDbc (Nat.log 2 N)
  let A10 : Finset (Fin m) := Finset.univ.filter fun k : Fin m =>
    (c - 2 * r ≤ k.val ∧ k.val < 2 * c - 4 * r) ∨ (m - 2 * r ≤ k.val ∧ k.val < m)
  have hA10_card : A10.card = c := by
    have := z3_card_union2 (Equiv.refl (Fin m)) (c - 2 * r) (2 * c - 4 * r) (m - 2 * r) m
      (by omega) (by omega) (by omega) le_rfl
    dsimp only [Equiv.refl_apply] at this; rw [show A10.card = _ from this]; omega
  have hDbc_sub10 : Dbc ⊆ A10 := fun k hk => by
    simp only [Dbc, z3SetDbc, A10, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact Or.inr hk
  let bad3 (σ : Equiv.Perm (Fin m)) : Prop :=
    ∃ i : Fin m, 3 * c - 3 * r ≤ (σ i).val ∧
      ∃ coord ∈ pickTermVars t (z3Trip1 N hℓ σ p), z3BlockOf N hℓ coord = some i
  have hfiber : ∀ x : Fin N → Bool,
      (m - 2 * c) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        z3Trip1 N hℓ σ p = x ∧ bad3 σ).card ≤
        npOracleDTreeMaxWidth t * (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          z3Trip1 N hℓ σ p = x).card := by
    intro x
    let Qx : Finset (Fin m) :=
      (pickTermVars t x).biUnion fun coord => (z3BlockOf N hℓ coord).toFinset
    have hQx_card : Qx.card ≤ npOracleDTreeMaxWidth t := by
      calc Qx.card ≤ ∑ coord ∈ pickTermVars t x, ((z3BlockOf N hℓ coord).toFinset).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _coord ∈ pickTermVars t x, 1 :=
            Finset.sum_le_sum fun coord _ => by cases z3BlockOf N hℓ coord <;> simp
        _ = (pickTermVars t x).card := by simp
        _ ≤ npOracleDTreeMaxWidth t := card_pickTermVars_le t x
    have hsub_bad : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        z3Trip1 N hℓ σ p = x ∧ bad3 σ) ⊆
        Qx.biUnion fun i => Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          z3Trip1 N hℓ σ p = x ∧ 3 * c - 3 * r ≤ (σ i).val := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Qx,
        Option.mem_toFinset] at hσ ⊢
      obtain ⟨hx, i, hge, coord, hcoord, hblk⟩ := hσ
      exact ⟨i, ⟨coord, hx ▸ hcoord, hblk⟩, hx, hge⟩
    have hper_i : ∀ i ∈ Qx,
        (m - 2 * c) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          z3Trip1 N hℓ σ p = x ∧ 3 * c - 3 * r ≤ (σ i).val).card ≤
          (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3Trip1 N hℓ σ p = x).card := by
      intro i _
      by_cases htag0 : z3Tag N hℓ x i = 0
      · have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3Trip1 N hℓ σ p = x ∧ 3 * c - 3 * r ≤ (σ i).val) =
            Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              z3Trip1 N hℓ σ p = x ∧ σ i ∈ Da := by
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Da, z3SetDa]
          refine ⟨fun ⟨hx, hge⟩ => ⟨hx, hge, ?_⟩, fun ⟨hx, hge, _⟩ => ⟨hx, hge⟩⟩
          have := (z3VOf_eq hℓ σ i).1.mp (by rw [← z3Trip1_tag_eq hℓ σ p i, hx, htag0])
          dsimp only [m, c, r] at hge ⊢; omega
        rw [hfilt, ← hA0_card]
        have heq := perm_fiber_uniform (fun σ => z3Trip1 N hℓ σ p = x) i hDa_sub
          (fun σ hσ => by
            have := (z3VOf_eq hℓ σ i).1.mp (by rw [← z3Trip1_tag_eq hℓ σ p i, hσ, htag0])
            simp only [z3SetA0, Finset.mem_filter, Finset.mem_univ, true_and]
            omega)
          (fun σ a₁ ha₁ a₂ ha₂ => by
            simp only [z3SetA0, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
            rw [z3Trip1_swap_eq hℓ σ p a₁ a₂ (by dsimp only; omega)
              (by dsimp only; omega) (by dsimp only; omega)])
        rw [heq]; exact Nat.mul_le_mul_right _ hDa_card
      · by_cases htag10 : z3Tag N hℓ x i = 1 ∧ z3PayWt N hℓ x i = 0
        · have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              z3Trip1 N hℓ σ p = x ∧ 3 * c - 3 * r ≤ (σ i).val) =
              Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
                z3Trip1 N hℓ σ p = x ∧ σ i ∈ Dbc := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Dbc, z3SetDbc]
            refine ⟨fun ⟨hx, hge⟩ => ⟨hx, ?_, (σ i).isLt⟩, fun ⟨hx, hge, _⟩ => ⟨hx, ?_⟩⟩
            · have h0 : z3PayWt N hℓ (z3Trip1 N hℓ σ p) i = 0 := hx ▸ htag10.2
              by_contra hlt
              have hmem : z3Trip1 N hℓ σ p (z3PayIdx N hℓ i (p i)) = true := by
                rw [z3Trip1_pay_eq, decide_eq_true_eq]
                dsimp only [m, c, r] at hge hlt; exact ⟨Or.inr ⟨by omega, by omega⟩, rfl⟩
              have hpos : 0 < z3PayWt N hℓ (z3Trip1 N hℓ σ p) i :=
                Finset.card_pos.mpr ⟨p i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
              omega
            · dsimp only [m, c, r] at hge ⊢; omega
          rw [hfilt]
          have heq := perm_fiber_uniform (fun σ => z3Trip1 N hℓ σ p = x) i hDbc_sub10
            (fun σ hσ => by
              have h1 := (z3VOf_eq hℓ σ i).2.1.mp (by rw [← z3Trip1_tag_eq hℓ σ p i, hσ, htag10.1])
              have h0 : z3PayWt N hℓ (z3Trip1 N hℓ σ p) i = 0 := hσ ▸ htag10.2
              have hnot_r1 : ¬ (3 * c - 4 * r ≤ (σ i).val ∧ (σ i).val < 3 * c - 3 * r) := by
                intro hr1
                have hmem : z3Trip1 N hℓ σ p (z3PayIdx N hℓ i (p i)) = true := by
                  rw [z3Trip1_pay_eq, decide_eq_true_eq]
                  dsimp only [m, c, r] at hr1; exact ⟨Or.inr ⟨by omega, by omega⟩, rfl⟩
                have hpos : 0 < z3PayWt N hℓ (z3Trip1 N hℓ σ p) i :=
                  Finset.card_pos.mpr ⟨p i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
                omega
              have hilt := (σ i).isLt
              simp only [A10, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [m, c, r] at hnot_r1 hilt ⊢; omega)
            (fun σ a₁ ha₁ a₂ ha₂ => by
              simp only [A10, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
              dsimp only [m, c, r] at ha₁ ha₂
              rw [z3Trip1_swap_eq hℓ σ p a₁ a₂ (by dsimp only; omega)
                (by dsimp only; omega) (by dsimp only; omega)])
          rw [hA10_card, hDbc_card] at heq
          calc (m - 2 * c) * _ ≤ c * _ := Nat.mul_le_mul_right _ (by dsimp only [m, c, r]; omega)
            _ = (2 * r) * _ := heq
        · have hempty : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              z3Trip1 N hℓ σ p = x ∧ 3 * c - 3 * r ≤ (σ i).val) = ∅ := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro hx hge
            by_cases hge2 : m - 2 * r ≤ (σ i).val
            · have h1 : z3Tag N hℓ (z3Trip1 N hℓ σ p) i = 1 := by
                rw [z3Trip1_tag_eq, (z3VOf_eq hℓ σ i).2.1]; dsimp only [m, c, r] at hge2; omega
              have h0 : z3PayWt N hℓ (z3Trip1 N hℓ σ p) i = 0 := by
                rw [z3PayWt_eq_card, Finset.card_eq_zero]; ext j'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false, z3Trip1_pay_eq, decide_eq_true_eq]
                dsimp only [m, c, r] at hge2; omega
              exact htag10 ⟨hx ▸ h1, hx ▸ h0⟩
            · have h0 : z3Tag N hℓ (z3Trip1 N hℓ σ p) i = 0 := by
                rw [z3Trip1_tag_eq, (z3VOf_eq hℓ σ i).1]; dsimp only [m, c, r] at hge hge2; omega
              exact htag0 (hx ▸ h0)
          rw [hempty, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    calc (m - 2 * c) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3Trip1 N hℓ σ p = x ∧ bad3 σ).card
        ≤ (m - 2 * c) * (Qx.biUnion fun i => Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3Trip1 N hℓ σ p = x ∧ 3 * c - 3 * r ≤ (σ i).val).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub_bad)
      _ ≤ (m - 2 * c) * ∑ i ∈ Qx, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3Trip1 N hℓ σ p = x ∧ 3 * c - 3 * r ≤ (σ i).val).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i ∈ Qx, (m - 2 * c) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3Trip1 N hℓ σ p = x ∧ 3 * c - 3 * r ≤ (σ i).val).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ Qx, (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3Trip1 N hℓ σ p = x).card := Finset.sum_le_sum hper_i
      _ = Qx.card * (2 * r) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            z3Trip1 N hℓ σ p = x).card := by rw [Finset.sum_const, smul_eq_mul, ← mul_assoc]
      _ ≤ npOracleDTreeMaxWidth t * (2 * r) *
            (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => z3Trip1 N hℓ σ p = x).card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQx_card)
  exact card_filter_mul_le_of_fiberwise (fun σ => z3Trip1 N hℓ σ p) bad3
    (m - 2 * c) (npOracleDTreeMaxWidth t * (2 * r)) hfiber

private theorem z3_bad4_card {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N)
    (t : NPOracleDTree (Fin N) 1 (Option Bool))
    (σ : Equiv.Perm (Fin (z3M (Nat.log 2 N)))) :
    z3S (Nat.log 2 N) * (Finset.univ.filter fun p : Fin (z3M (Nat.log 2 N)) →
        Fin (z3S (Nat.log 2 N)) =>
      ∃ i : Fin (z3M (Nat.log 2 N)), z3PayWt N hℓ (z3Trip1 N hℓ σ p) i = 0 ∧
        z3PayIdx N hℓ i (p i) ∈ pickTermVars t (z3Trip1 N hℓ σ p)).card ≤
      npOracleDTreeMaxWidth t * (z3S (Nat.log 2 N)) ^ (z3M (Nat.log 2 N)) := by
  classical
  let m := z3M (Nat.log 2 N); let s := z3S (Nat.log 2 N)
  let c := z3C (Nat.log 2 N); let r := z3R (Nat.log 2 N)
  have hm_pos : 0 < m := Nat.two_pow_pos _
  let bad4 (p : Fin m → Fin s) : Prop :=
    ∃ i : Fin m, z3PayWt N hℓ (z3Trip1 N hℓ σ p) i = 0 ∧
      z3PayIdx N hℓ i (p i) ∈ pickTermVars t (z3Trip1 N hℓ σ p)
  let I0 : Finset (Fin m) := Finset.univ.filter fun i : Fin m =>
    ¬ ((σ i).val < c - 2 * r ∨ (3 * c - 5 * r ≤ (σ i).val ∧ (σ i).val < m - 2 * r))
  have hinv_I0 : ∀ (p : Fin m → Fin s) (i : Fin m), i ∈ I0 → ∀ j' : Fin s,
      z3Trip1 N hℓ σ (Function.update p i j') = z3Trip1 N hℓ σ p := by
    intro p i hi j'
    simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    funext coord; dsimp only [z3Trip1]
    split_ifs with hc0 hc1 hc2
    · rfl
    · rfl
    · by_cases heq : (⟨(coord.val / 4) % z3M (Nat.log 2 N), Nat.mod_lt _ hm_pos⟩ : Fin m) = i
      · let j0 : Fin m := ⟨(coord.val / 4) % z3M (Nat.log 2 N), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
        have hnot : ¬ ((σ j0).val < c - 2 * r ∨
            (3 * c - 5 * r ≤ (σ j0).val ∧ (σ j0).val < m - 2 * r)) := by
          rw [show j0 = i from heq]; exact hi
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        dsimp only [j0, m, c, r] at hnot
        constructor <;> rintro ⟨h1, _⟩ <;> exact absurd h1 hnot
      · rw [Function.update_of_ne heq]
    · rfl
  have hfiber : ∀ x : Fin N → Bool,
      s * (Finset.univ.filter fun p : Fin m → Fin s => z3Trip1 N hℓ σ p = x ∧ bad4 p).card ≤
        npOracleDTreeMaxWidth t *
          (Finset.univ.filter fun p : Fin m → Fin s => z3Trip1 N hℓ σ p = x).card := by
    intro x
    let Qx : Finset (Fin m × Fin s) := Finset.univ.filter fun q : Fin m × Fin s =>
      q.1 ∈ I0 ∧ z3PayIdx N hℓ q.1 q.2 ∈ pickTermVars t x
    have hQx_card : Qx.card ≤ npOracleDTreeMaxWidth t := by
      have hsub : Qx.image (fun q : Fin m × Fin s => z3PayIdx N hℓ q.1 q.2) ⊆
          pickTermVars t x := by
        intro coord hcoord; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hcoord
        exact (Finset.mem_filter.mp hq).2.2
      rw [← Finset.card_image_of_injective Qx (z3PayIdx_injective hℓ)]
      exact (Finset.card_le_card hsub).trans (card_pickTermVars_le t x)
    have hsub : (Finset.univ.filter fun p : Fin m → Fin s =>
        z3Trip1 N hℓ σ p = x ∧ bad4 p) ⊆
        Finset.univ.filter fun p : Fin m → Fin s =>
          z3Trip1 N hℓ σ p = x ∧ ∃ q ∈ Qx, p q.1 = q.2 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad4, Qx, Prod.exists] at hp ⊢
      obtain ⟨hx, i, hwt0, hmem⟩ := hp
      have hiI0 : i ∈ I0 := by
        simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and]; intro h1in
        have htrue : z3Trip1 N hℓ σ p (z3PayIdx N hℓ i (p i)) = true := by
          rw [z3Trip1_pay_eq, decide_eq_true_eq]; exact ⟨h1in, rfl⟩
        have hpos : 0 < z3PayWt N hℓ (z3Trip1 N hℓ σ p) i :=
          Finset.card_pos.mpr ⟨p i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩⟩
        omega
      exact ⟨hx, i, p i, ⟨hiI0, hx ▸ hmem⟩, rfl⟩
    have hle := coord_fiber_hits_le (fun p => z3Trip1 N hℓ σ p = x) I0 Qx
      (fun q hq => (Finset.mem_filter.mp hq).2.1)
      (fun p i hi j' => by rw [hinv_I0 p i hi j'])
    exact (Nat.mul_le_mul_left s (Finset.card_le_card hsub)).trans
      (hle.trans (Nat.mul_le_mul_right _ hQx_card))
  have hle := card_filter_mul_le_of_fiberwise (fun p => z3Trip1 N hℓ σ p) bad4 s
    (npOracleDTreeMaxWidth t) hfiber
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

/-- **Decision-Tree Lower Bound for `zpp3Fn`**: every `ZPP_{1/3 + δ}^{NP[1]dt}` randomized
decision tree computing `zpp3Fn N` (`12 ≤ Nat.log 2 N`, `0 < δ`) satisfies
`δ * 2 ^ (Nat.log 2 N / 4 - 2) ≤ 2 * T.cost`. -/
theorem zpp3_lb {N : ℕ} (hℓ : 12 ≤ Nat.log 2 N) {δ : ℝ} (hδ : 0 < δ)
    (T : RandNPOracleDTree (Fin N) 1 (Option Bool))
    (hT : T.ComputesZPP (1 / 3 + δ) (zpp3Fn N)) :
    δ * (2 : ℝ) ^ (Nat.log 2 N / 4 - 2) ≤ 2 * (T.cost : ℝ) := by
  classical
  let ℓ := Nat.log 2 N
  let m := z3M ℓ
  let s := z3S ℓ
  let c := z3C ℓ
  let r := z3R ℓ
  have ⟨_, hprod, hr2, h16rr, hrs, h3c_ge, h3c_le, h10r⟩ :
      2 + z3B ℓ + z3A ℓ = ℓ ∧ 4 * m * s = 2 ^ ℓ ∧ 2 ≤ r ∧
      16 * r * r ≤ m ∧ r ≤ s ∧ m ≤ 3 * c ∧ 3 * c ≤ m + 2 ∧ 10 * r < c := z3_param_facts hℓ
  have hm_pos : 0 < m := Nat.two_pow_pos _
  have hs_pos : 0 < s := Nat.two_pow_pos _
  have hdepth_le : ∀ idx : Fin T.size, (T.tree idx).depth ≤ T.cost := fun idx =>
    (RandNPOracleDTree.height_le_iff.mp le_rfl idx).trans (Nat.le_add_right _ _)
  have hwidth_le : ∀ idx : Fin T.size, npOracleDTreeMaxWidth (T.tree idx) ≤ T.cost := fun idx =>
    (RandNPOracleDTree.maxWidth_le_iff.mp le_rfl idx).trans (Nat.le_add_left _ _)
  have hδ_le : δ ≤ 1 := by
    have hdef := (hT (z3Default N) (z3Default_mem_dom N)).2
    have hle : ((Finset.univ.filter fun idx : Fin T.size =>
        (npOracleDTreeEval (T.tree idx) (z3Default N)).isSome = true).card : ℝ) ≤
        (T.size : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hsz_pos : (0 : ℝ) < (T.size : ℝ) := Nat.cast_pos.mpr T.size_pos
    nlinarith
  by_cases hbig : r ≤ 2 * T.cost
  · have hbigR : (r : ℝ) ≤ 2 * (T.cost : ℝ) := by exact_mod_cast hbig
    have hr_eq : (r : ℝ) = (2 : ℝ) ^ (ℓ / 4 - 2) := by
      rw [show r = z3R ℓ from rfl, z3R_eq_pow]; push_cast; rfl
    nlinarith
  · push Not at hbig
    have hm_le_4 : m ≤ 4 * (m - 2 * c) := by omega
    let D : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((s : ℝ) ^ m)
    let score (idx : Fin T.size) (σ : Equiv.Perm (Fin m)) (p : Fin m → Fin s) : ℕ :=
      (if (npOracleDTreeEval (T.tree idx) (z3Trip0 N hℓ σ p)).isSome then 1 else 0) +
      (if (npOracleDTreeEval (T.tree idx) (z3Trip1 N hℓ σ p)).isSome then 1 else 0) +
      (if (npOracleDTreeEval (T.tree idx) (z3Trip2 N hℓ σ p)).isSome then 1 else 0)
    -- Per-tree score upper bound.
    have hper_tree : ∀ idx : Fin T.size,
        (∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s, (score idx σ p : ℝ)) ≤
          (1 + 2 * (16 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) + 2 * (T.cost : ℝ) / (s : ℝ))) * D := by
      intro idx
      let t := T.tree idx
      have hsmall : t.depth + npOracleDTreeMaxWidth t < r := by
        have hc : npOracleDTreeCost t ≤ T.cost := T.tree_cost_le idx
        rw [npOracleDTreeCost_eq] at hc; omega
      have hzero : ∀ α ∈ (zpp3Fn N).dom, ∀ b : Bool,
          npOracleDTreeEval t α = some b → b = (zpp3Fn N).val α :=
        fun α hα b hb => (hT α hα).1 idx b hb
      let bad1 (σ : Equiv.Perm (Fin m)) : Prop :=
        ∃ i : Fin m, (z3Tag0Idx N hℓ i ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ)) ∨
          z3Tag1Idx N hℓ i ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ))) ∧ 3 * c - 3 * r ≤ (σ i).val
      let bad2 (σ : Equiv.Perm (Fin m)) (p : Fin m → Fin s) : Prop :=
        ∃ i : Fin m, z3PayIdx N hℓ i (p i) ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ))
      let bad3 (σ : Equiv.Perm (Fin m)) (p : Fin m → Fin s) : Prop :=
        ∃ i : Fin m, 3 * c - 3 * r ≤ (σ i).val ∧
          ∃ coord ∈ pickTermVars t (z3Trip1 N hℓ σ p), z3BlockOf N hℓ coord = some i
      let bad4 (σ : Equiv.Perm (Fin m)) (p : Fin m → Fin s) : Prop :=
        ∃ i : Fin m, z3PayWt N hℓ (z3Trip1 N hℓ σ p) i = 0 ∧
          z3PayIdx N hℓ i (p i) ∈ pickTermVars t (z3Trip1 N hℓ σ p)
      have hbad1_card :
          (m - 2 * c) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => bad1 σ).card ≤
            t.depth * (2 * r) * Fintype.card (Equiv.Perm (Fin m)) := z3_bad1_card hℓ t
      have hbad2_card : ∀ σ : Equiv.Perm (Fin m),
          s * (Finset.univ.filter fun p : Fin m → Fin s => bad2 σ p).card ≤ t.depth * s ^ m := by
        intro σ
        let Qp : Finset (Fin m × Fin s) := Finset.univ.filter fun q : Fin m × Fin s =>
          z3PayIdx N hℓ q.1 q.2 ∈ treePath t (z3Ref N hℓ (z3VOf N hℓ σ))
        have hQp_card : Qp.card ≤ t.depth := by
          have hsub : Qp.image (fun q : Fin m × Fin s => z3PayIdx N hℓ q.1 q.2) ⊆
              treePath t (z3Ref N hℓ (z3VOf N hℓ σ)) := by
            intro coord hcoord; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hcoord
            exact (Finset.mem_filter.mp hq).2
          rw [← Finset.card_image_of_injective Qp (z3PayIdx_injective hℓ)]
          exact (Finset.card_le_card hsub).trans (card_treePath_le t _)
        have hfilt : (Finset.univ.filter fun p : Fin m → Fin s => bad2 σ p) =
            Finset.univ.filter fun p : Fin m → Fin s => True ∧ ∃ q ∈ Qp, p q.1 = q.2 := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad2, Qp, Prod.exists]
          exact ⟨fun ⟨i, hi⟩ => ⟨i, p i, hi, rfl⟩, fun ⟨i, j, hi, hj⟩ => ⟨i, hj ▸ hi⟩⟩
        rw [hfilt]
        have hle := coord_fiber_hits_le (fun _ : Fin m → Fin s => True) Finset.univ Qp
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ => Iff.rfl)
        have hall : (Finset.univ.filter fun _ : Fin m → Fin s => True).card = s ^ m := by
          simp [Fintype.card_fin]
        rw [hall] at hle; exact hle.trans (Nat.mul_le_mul_right _ hQp_card)
      have hbad3_card : ∀ p : Fin m → Fin s,
          (m - 2 * c) * (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => bad3 σ p).card ≤
            npOracleDTreeMaxWidth t * (2 * r) * Fintype.card (Equiv.Perm (Fin m)) :=
        fun p => z3_bad3_card hℓ t p
      have hbad4_card : ∀ σ : Equiv.Perm (Fin m),
          s * (Finset.univ.filter fun p : Fin m → Fin s => bad4 σ p).card ≤
            npOracleDTreeMaxWidth t * s ^ m := fun σ => z3_bad4_card hℓ t σ
      let B1 : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => bad1 σ).card * s ^ m
      let B2 : ℕ := ∑ σ : Equiv.Perm (Fin m),
        (Finset.univ.filter fun p : Fin m → Fin s => bad2 σ p).card
      let B3 : ℕ := ∑ p : Fin m → Fin s,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => bad3 σ p).card
      let B4 : ℕ := ∑ σ : Equiv.Perm (Fin m),
        (Finset.univ.filter fun p : Fin m → Fin s => bad4 σ p).card
      have hnat_sum : (∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s, score idx σ p) ≤
          Fintype.card (Equiv.Perm (Fin m)) * s ^ m + 2 * (B1 + B2 + B3 + B4) := by
        have hpt : ∀ (σ : Equiv.Perm (Fin m)) (p : Fin m → Fin s), score idx σ p ≤
            1 + 2 * ((if bad1 σ then 1 else 0) + (if bad2 σ p then 1 else 0) +
              (if bad3 σ p then 1 else 0) + (if bad4 σ p then 1 else 0)) := by
          intro σ p
          have h3 : score idx σ p ≤ 3 := by dsimp only [score]; split_ifs <;> omega
          by_cases h1 : bad1 σ
          · simp only [h1, ↓reduceIte]; omega
          · by_cases h2 : bad2 σ p
            · simp only [h1, h2, ↓reduceIte]; omega
            · by_cases h3' : bad3 σ p
              · simp only [h1, h2, h3', ↓reduceIte]; omega
              · by_cases h4 : bad4 σ p
                · simp only [h1, h2, h3', h4, ↓reduceIte]; omega
                · simp only [h1, h2, h3', h4, ↓reduceIte, add_zero, mul_zero]
                  exact z3_good_score hℓ t hzero hsmall σ p h1 h2 h3' h4
        have hsum_eq :
            (∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s,
              (1 + 2 * ((if bad1 σ then (1 : ℕ) else 0) + (if bad2 σ p then 1 else 0) +
                (if bad3 σ p then 1 else 0) + (if bad4 σ p then 1 else 0)))) =
              Fintype.card (Equiv.Perm (Fin m)) * s ^ m + 2 * (B1 + B2 + B3 + B4) := by
          have hb2 : (∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s,
              if bad2 σ p then (1 : ℕ) else 0) = B2 := by simp only [B2, Finset.card_filter]
          have hb3 : (∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s,
              if bad3 σ p then (1 : ℕ) else 0) = B3 := by
            rw [Finset.sum_comm]; simp only [B3, Finset.card_filter]
          have hb4 : (∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s,
              if bad4 σ p then (1 : ℕ) else 0) = B4 := by simp only [B4, Finset.card_filter]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_one]
          rw [hb2, hb3, hb4]; simp only [B1, Finset.card_filter]; ring
        exact (Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
          Finset.sum_le_sum (s := Finset.univ) fun p _ => hpt σ p).trans_eq hsum_eq
      have hB1_nat : m * B1 ≤ 8 * T.cost * r * (Fintype.card (Equiv.Perm (Fin m)) * s ^ m) := by
        have hd : t.depth ≤ T.cost := hdepth_le idx
        calc m * B1 = (m * (Finset.univ.filter fun σ => bad1 σ).card) * s ^ m :=
              by dsimp only [B1]; ring
          _ ≤ (4 * ((m - 2 * c) *
              (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => bad1 σ).card)) * s ^ m := by
              have h1 := Nat.mul_le_mul_right
                (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => bad1 σ).card hm_le_4
              rw [mul_assoc] at h1; exact Nat.mul_le_mul_right _ h1
          _ ≤ (4 * (t.depth * (2 * r) * Fintype.card (Equiv.Perm (Fin m)))) * s ^ m :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hbad1_card)
          _ ≤ (4 * (T.cost * (2 * r) * Fintype.card (Equiv.Perm (Fin m)))) * s ^ m :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ hd)))
          _ = 8 * T.cost * r * (Fintype.card (Equiv.Perm (Fin m)) * s ^ m) := by ring
      have hB3_nat : m * B3 ≤ 8 * T.cost * r * (Fintype.card (Equiv.Perm (Fin m)) * s ^ m) := by
        have hw : npOracleDTreeMaxWidth t ≤ T.cost := hwidth_le idx
        calc m * B3 = ∑ p : Fin m → Fin s, m *
              (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => bad3 σ p).card :=
                Finset.mul_sum _ _ _
          _ ≤ ∑ p : Fin m → Fin s, 4 * ((m - 2 * c) *
              (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => bad3 σ p).card) :=
              Finset.sum_le_sum fun p _ => by
                have h1 := Nat.mul_le_mul_right
                  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => bad3 σ p).card hm_le_4
                rwa [mul_assoc] at h1
          _ ≤ ∑ _p : Fin m → Fin s,
              4 * (npOracleDTreeMaxWidth t * (2 * r) * Fintype.card (Equiv.Perm (Fin m))) :=
              Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left 4 (hbad3_card p)
          _ = s ^ m * (4 * (npOracleDTreeMaxWidth t * (2 * r) *
              Fintype.card (Equiv.Perm (Fin m)))) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                smul_eq_mul]
          _ ≤ s ^ m * (4 * (T.cost * (2 * r) * Fintype.card (Equiv.Perm (Fin m)))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ hw)))
          _ = 8 * T.cost * r * (Fintype.card (Equiv.Perm (Fin m)) * s ^ m) := by ring
      have hB2_nat : s * B2 ≤ T.cost * (Fintype.card (Equiv.Perm (Fin m)) * s ^ m) := by
        have hd : t.depth ≤ T.cost := hdepth_le idx
        calc s * B2 = ∑ σ, s * (Finset.univ.filter fun p => bad2 σ p).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _σ, t.depth * s ^ m := Finset.sum_le_sum fun σ _ => hbad2_card σ
          _ = Fintype.card (Equiv.Perm (Fin m)) * (t.depth * s ^ m) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ Fintype.card (Equiv.Perm (Fin m)) * (T.cost * s ^ m) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
          _ = T.cost * (Fintype.card (Equiv.Perm (Fin m)) * s ^ m) := by ring
      have hB4_nat : s * B4 ≤ T.cost * (Fintype.card (Equiv.Perm (Fin m)) * s ^ m) := by
        have hw : npOracleDTreeMaxWidth t ≤ T.cost := hwidth_le idx
        calc s * B4 = ∑ σ, s * (Finset.univ.filter fun p => bad4 σ p).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _σ : Equiv.Perm (Fin m), npOracleDTreeMaxWidth t * s ^ m :=
              Finset.sum_le_sum fun σ _ => hbad4_card σ
          _ = Fintype.card (Equiv.Perm (Fin m)) * (npOracleDTreeMaxWidth t * s ^ m) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ Fintype.card (Equiv.Perm (Fin m)) * (T.cost * s ^ m) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw)
          _ = T.cost * (Fintype.card (Equiv.Perm (Fin m)) * s ^ m) := by ring
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      have hB1R : (B1 : ℝ) ≤ 8 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) * D := by
        have h : (m : ℝ) * (B1 : ℝ) ≤ 8 * (T.cost : ℝ) * (r : ℝ) * D := by
          dsimp only [D]; exact_mod_cast hB1_nat
        rw [div_mul_eq_mul_div, le_div_iff₀ hmR]; linarith
      have hB3R : (B3 : ℝ) ≤ 8 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) * D := by
        have h : (m : ℝ) * (B3 : ℝ) ≤ 8 * (T.cost : ℝ) * (r : ℝ) * D := by
          dsimp only [D]; exact_mod_cast hB3_nat
        rw [div_mul_eq_mul_div, le_div_iff₀ hmR]; linarith
      have hB2R : (B2 : ℝ) ≤ (T.cost : ℝ) / (s : ℝ) * D := by
        have h : (s : ℝ) * (B2 : ℝ) ≤ (T.cost : ℝ) * D := by dsimp only [D]; exact_mod_cast hB2_nat
        rw [div_mul_eq_mul_div, le_div_iff₀ hsR]; linarith
      have hB4R : (B4 : ℝ) ≤ (T.cost : ℝ) / (s : ℝ) * D := by
        have h : (s : ℝ) * (B4 : ℝ) ≤ (T.cost : ℝ) * D := by dsimp only [D]; exact_mod_cast hB4_nat
        rw [div_mul_eq_mul_div, le_div_iff₀ hsR]; linarith
      have hnatR : (∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s, (score idx σ p : ℝ)) ≤
          D + 2 * ((B1 : ℝ) + (B2 : ℝ) + (B3 : ℝ) + (B4 : ℝ)) := by
        dsimp only [D]; exact_mod_cast hnat_sum
      have hrhs : (1 + 2 * (16 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) + 2 * (T.cost : ℝ) / (s : ℝ))) *
          D = D + 2 * (8 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) * D + (T.cost : ℝ) / (s : ℝ) * D +
          8 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) * D + (T.cost : ℝ) / (s : ℝ) * D) := by ring
      linarith
    let Total : ℝ := ∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s, ∑ idx : Fin T.size,
      (score idx σ p : ℝ)
    have hTotal_lb : (1 + 3 * δ) * (T.size : ℝ) * D ≤ Total := by
      have hpt : ∀ (σ : Equiv.Perm (Fin m)) (p : Fin m → Fin s),
          (1 + 3 * δ) * (T.size : ℝ) ≤ ∑ idx : Fin T.size, (score idx σ p : ℝ) := by
        intro σ p
        obtain ⟨ht0, ht1, ht2⟩ := z3Trip_isTypes hℓ σ p
        have hc0 := (hT (z3Trip0 N hℓ σ p) ((mem_zpp3Fn_dom_iff hℓ _).mpr (Or.inl ht0))).2
        have hc1 := (hT (z3Trip1 N hℓ σ p)
          ((mem_zpp3Fn_dom_iff hℓ _).mpr (Or.inr (Or.inl ht1)))).2
        have hc2 := (hT (z3Trip2 N hℓ σ p)
          ((mem_zpp3Fn_dom_iff hℓ _).mpr (Or.inr (Or.inr ht2)))).2
        have hsum_eq : (∑ idx : Fin T.size, (score idx σ p : ℝ)) =
            ((Finset.univ.filter fun idx : Fin T.size =>
              (npOracleDTreeEval (T.tree idx) (z3Trip0 N hℓ σ p)).isSome = true).card : ℝ) +
            ((Finset.univ.filter fun idx : Fin T.size =>
              (npOracleDTreeEval (T.tree idx) (z3Trip1 N hℓ σ p)).isSome = true).card : ℝ) +
            ((Finset.univ.filter fun idx : Fin T.size =>
              (npOracleDTreeEval (T.tree idx) (z3Trip2 N hℓ σ p)).isSome = true).card : ℝ) := by
          dsimp only [score]
          simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.card_filter]; push_cast; rfl
        rw [hsum_eq]; linarith
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin m)))) fun σ _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Fin s))) fun p _ => hpt σ p
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow] at hsum
      dsimp only [Total, D]; linarith
    have hTotal_ub :
        Total ≤ (1 + 2 * (16 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) + 2 * (T.cost : ℝ) / (s : ℝ))) *
          (T.size : ℝ) * D := by
      have hcomm : Total = ∑ idx : Fin T.size, ∑ σ : Equiv.Perm (Fin m), ∑ p : Fin m → Fin s,
          (score idx σ p : ℝ) := by
        dsimp only [Total]
        calc ∑ σ, ∑ p, ∑ idx, _
            = ∑ σ, ∑ idx, ∑ p, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ idx, ∑ σ, ∑ p, _ := Finset.sum_comm
      rw [hcomm]
      have hsum := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hper_tree idx
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    have hden_pos : (0 : ℝ) < (T.size : ℝ) * D := by
      have h1 : (0 : ℝ) < (T.size : ℝ) := Nat.cast_pos.mpr T.size_pos
      have h2 : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have h3 : (0 : ℝ) < (s : ℝ) ^ m := by positivity
      dsimp only [D]; positivity
    have hineq : 3 * δ ≤
        2 * (16 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) + 2 * (T.cost : ℝ) / (s : ℝ)) := by nlinarith
    have h16rrR : 16 * (r : ℝ) * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast h16rr
    have hrsR : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
    have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hterm1 : 16 * (T.cost : ℝ) * (r : ℝ) / (m : ℝ) ≤ (T.cost : ℝ) / (r : ℝ) := by
      rw [div_le_div_iff₀ hm_posR hr_posR]
      have : 0 ≤ (T.cost : ℝ) := Nat.cast_nonneg _; nlinarith
    have hterm2 : 2 * (T.cost : ℝ) / (s : ℝ) ≤ 2 * (T.cost : ℝ) / (r : ℝ) := by
      rw [div_le_div_iff₀ hs_posR hr_posR]
      have : 0 ≤ (T.cost : ℝ) := Nat.cast_nonneg _; nlinarith
    have hmul : 3 * δ * (r : ℝ) ≤ 6 * (T.cost : ℝ) := by
      have hrw : 2 * (T.cost : ℝ) / (r : ℝ) = 2 * ((T.cost : ℝ) / (r : ℝ)) := by ring
      have hsum3 : 3 * δ ≤ 6 * ((T.cost : ℝ) / (r : ℝ)) := by linarith
      have h1 := mul_le_mul_of_nonneg_right hsum3 (le_of_lt hr_posR)
      have h2 : 6 * ((T.cost : ℝ) / (r : ℝ)) * (r : ℝ) = 6 * (T.cost : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hr_posR)]
      linarith
    have hr_eq : (r : ℝ) = (2 : ℝ) ^ (ℓ / 4 - 2) := by
      rw [show r = z3R ℓ from rfl, z3R_eq_pow]; push_cast; rfl
    rw [← hr_eq]; linarith

/-- **Theorem 2(iii) (`k = 3`, Decision-Tree Separation)**: `zpp3Fn N` has
`ZPP_{1/3}^{NP[1]dt}` cost at most `3`, while every `ZPP_{1/3 + δ}^{NP[1]dt}` tree satisfies
`δ * 2 ^ (Nat.log 2 N / 4 - 2) ≤ 2 * T.cost`. -/
theorem theorem2_iii_k3_dt :
    ∀ (N : ℕ), 12 ≤ Nat.log 2 N →
      (∃ T : RandNPOracleDTree (Fin N) 1 (Option Bool),
        T.cost ≤ 3 ∧ T.ComputesZPP (1 / 3) (zpp3Fn N)) ∧
      (∀ (δ : ℝ), 0 < δ → ∀ T : RandNPOracleDTree (Fin N) 1 (Option Bool),
        T.ComputesZPP (1 / 3 + δ) (zpp3Fn N) →
          δ * (2 : ℝ) ^ (Nat.log 2 N / 4 - 2) ≤ 2 * (T.cost : ℝ)) :=
  fun N hℓ => ⟨zpp3_ub N, fun _ hδ T hT => zpp3_lb hℓ hδ T hT⟩

end

end Papers.lipics_icalp_2019_96
