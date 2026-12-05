module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Daniel Valenzuela,
   Gonzalo Navarro, Simon J. Puglisi, "Lempel-Ziv-like Parsing in Small Space",
   arXiv:1903.01909, https://arxiv.org/abs/1903.01909. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Equiv.Defs

/-!
# Tillson's Hamiltonian Cycle Decomposition of `K*_{6q + 2}` (`q ≥ 1`)

This module defines directed Hamiltonian cycle decompositions of the complete symmetric digraph
`K*_n` and constructs an explicit, axiom-free decomposition of `K*_{6q + 2}` for all `q ≥ 1`
(covering all odd powers `2^b` with `b ≥ 3`), used as the base case for `hamCycleDecomp_two_pow`
in `TillsonLift.lean` and Example 1 of Kosolobov, Valenzuela, Navarro, and Puglisi,
"Lempel--Ziv-like Parsing in Small Space" (`arXiv:1903.01909`, Section 4):

- `HamCycleDecomp n`: `n - 1` permutations `cycles : Fin (n - 1) → (Fin n ≃ Fin n)` whose
  directed arcs `(cycles h k, cycles h (nextFin n k))` are pairwise distinct.
- `HamCycleDecomp.rotateToZero`: rotates every cycle so `cycles h 0 = 0`, preserving
  arc-disjointness.
- `hamCycleDecomp_six_mul_add_two`: explicit decomposition of `K*_{6q + 2}` (`q ≥ 1`) via shifted
  Gordon zigzag cycles, three rewired cycles `H1, H2, H3`, and an explicit linear arc-coloring
  left inverse `colorOf6q2`.
-/

public section

namespace Papers.arxiv_1903_01909

/-! ## Hamiltonian cycle decompositions and cycle rotation -/

section Core

/-- Directed cyclic successor on `Fin n`: `k ↦ (k + 1) % n`. -/
@[expose] def nextFin (n : ℕ) [NeZero n] (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- Numeric value of the cyclic successor `nextFin n k`. -/
theorem nextFin_val (n : ℕ) [NeZero n] (k : Fin n) :
    (nextFin n k).val = (k.val + 1) % n := rfl

/-- A decomposition of the complete symmetric digraph `K*_n` into `n - 1` arc-disjoint directed
Hamiltonian cycles, represented by permutations `cycles h : Fin n ≃ Fin n` with directed arcs
`(cycles h k, cycles h (nextFin n k))`. -/
@[ext]
structure HamCycleDecomp (n : ℕ) [NeZero n] where
  /-- The `n - 1` Hamiltonian cycles, each given as a bijection `Fin n ≃ Fin n`. -/
  cycles : Fin (n - 1) → (Fin n ≃ Fin n)
  /-- Distinct `(cycle, step)` pairs produce distinct directed arcs. -/
  arc_inj : Function.Injective fun p : Fin (n - 1) × Fin n =>
    (cycles p.1 p.2, cycles p.1 (nextFin n p.2))

/-- A decomposition equipped with an explicit arc-coloring left inverse `colorOf` yields
`HamCycleDecomp n` automatically. -/
def HamCycleDecomp.ofColoring {n : ℕ} [NeZero n]
    (cycles : Fin (n - 1) → (Fin n ≃ Fin n))
    (colorOf : Fin n → Fin n → Fin (n - 1))
    (hcolor : ∀ h k, colorOf (cycles h k) (cycles h (nextFin n k)) = h) :
    HamCycleDecomp n where
  cycles := cycles
  arc_inj := by
    rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
    have h12 : h₁ = h₂ := by
      have hc := congrArg (fun p => colorOf p.1 p.2) heq
      rw [hcolor h₁ k₁, hcolor h₂ k₂] at hc
      exact hc
    subst h12
    have hk : k₁ = k₂ := (cycles h₁).injective (Prod.mk.inj heq).1
    subst hk
    rfl

/-- Package two inverse natural-number maps bounded by `M` into a bijection `Fin M ≃ Fin M`. -/
@[expose] def finEquivOfNat (M : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ x < M, f x < M) (hg : ∀ x < M, g x < M)
    (hfg : ∀ x < M, g (f x) = x) (hgf : ∀ x < M, f (g x) = x) : Fin M ≃ Fin M where
  toFun k := ⟨f k.val, hf k.val k.isLt⟩
  invFun v := ⟨g v.val, hg v.val v.isLt⟩
  left_inv k := Fin.ext (hfg k.val k.isLt)
  right_inv v := Fin.ext (hgf v.val v.isLt)

private def shiftEquiv (n : ℕ) [NeZero n] (s : Fin n) : Fin n ≃ Fin n where
  toFun k := ⟨(k.val + s.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
  invFun k := ⟨(k.val + (n - s.val)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
  left_inv k := Fin.ext (by
    dsimp only
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hk := k.isLt; have hs := s.isLt
    have h1 : ((k.val + s.val) % n + (n - s.val)) % n = (k.val + s.val + (n - s.val)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show k.val + s.val + (n - s.val) = k.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk])
  right_inv k := Fin.ext (by
    dsimp only
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hk := k.isLt; have hs := s.isLt
    have h1 : ((k.val + (n - s.val)) % n + s.val) % n = (k.val + (n - s.val) + s.val) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show k.val + (n - s.val) + s.val = k.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk])

private theorem shiftEquiv_nextFin (n : ℕ) [NeZero n] (s k : Fin n) :
    shiftEquiv n s (nextFin n k) = nextFin n (shiftEquiv n s k) := by
  apply Fin.ext
  simp only [shiftEquiv, nextFin, Equiv.coe_fn_mk]
  have h1 : ((k.val + 1) % n + s.val) % n = (k.val + 1 + s.val) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : ((k.val + s.val) % n + 1) % n = (k.val + s.val + 1) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, h2]; congr 1; omega

/-- Rotate every cycle of `D : HamCycleDecomp n` so that every cycle starts at vertex `0`
(`cycles h 0 = 0`), preserving arc-disjointness (`arXiv:1903.01909`, Example 1). -/
def HamCycleDecomp.rotateToZero {n : ℕ} [NeZero n] (D : HamCycleDecomp n) :
    HamCycleDecomp n where
  cycles h := (shiftEquiv n ((D.cycles h).symm ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)).trans
    (D.cycles h)
  arc_inj := by
    rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
    dsimp only [Equiv.trans_apply] at heq
    rw [shiftEquiv_nextFin, shiftEquiv_nextFin] at heq
    rcases Prod.mk.inj (D.arc_inj heq) with ⟨rfl, hk⟩
    exact Prod.ext rfl ((shiftEquiv n _).injective hk)

/-- Every cycle in `D.rotateToZero` starts at vertex `0`. -/
theorem HamCycleDecomp.rotateToZero_zero {n : ℕ} [NeZero n] (D : HamCycleDecomp n)
    (h : Fin (n - 1)) :
    (D.rotateToZero.cycles h) ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ =
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := by
  simp only [HamCycleDecomp.rotateToZero, Equiv.trans_apply, shiftEquiv, Equiv.coe_fn_mk,
    Nat.zero_add]
  have hfin : (⟨((D.cycles h).symm ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).val % n,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n) =
      (D.cycles h).symm ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ :=
    Fin.ext (Nat.mod_eq_of_lt ((D.cycles h).symm _).isLt)
  rw [hfin, Equiv.apply_symm_apply]

end Core

/-! ## Explicit decomposition of `K*_{6q + 2}` (`q ≥ 1`) -/

section ModSixTwo

/-- Linear reduction modulo `N` for values `< 2 * N`. -/
@[expose] def modSub (N x : ℕ) : ℕ :=
  if x < N then x else x - N

private def gordonQ0Fun (q j : ℕ) : ℕ :=
  if j = 0 then 0 else if j % 2 = 1 then (j + 1) / 2 else 6 * q - j / 2

private def gordonQ0Inv (q y : ℕ) : ℕ :=
  if y = 0 then 0 else if y ≤ 3 * q then 2 * y - 1 else 2 * (6 * q - y)

private def cycleCFun (q i k : ℕ) : ℕ :=
  if k = 0 then 6 * q + 1
  else if k = 1 then i
  else if k = 2 then 6 * q
  else modSub (6 * q) (gordonQ0Fun q (k - 2) + i)

private def cycleCInv (q i v : ℕ) : ℕ :=
  if v = 6 * q + 1 then 0
  else if v = i then 1
  else if v = 6 * q then 2
  else gordonQ0Inv q (modSub (6 * q) (v + (6 * q - i))) + 2

private def cycleC (q : ℕ) (hq : 1 ≤ q) (i : ℕ) (hi : i < 6 * q) :
    Fin (6 * q + 2) ≃ Fin (6 * q + 2) :=
  finEquivOfNat (6 * q + 2) (cycleCFun q i) (cycleCInv q i)
    (fun k hk => by unfold cycleCFun gordonQ0Fun modSub; grind (splits := 20))
    (fun v hv => by unfold cycleCInv gordonQ0Inv modSub; grind (splits := 20))
    (fun k hk => by unfold cycleCFun cycleCInv gordonQ0Fun gordonQ0Inv modSub; grind (splits := 25))
    (fun v hv => by unfold cycleCFun cycleCInv gordonQ0Fun gordonQ0Inv modSub; grind (splits := 25))

private def cycleH1Fun (q k : ℕ) : ℕ :=
  if k = 0 then 6 * q + 1 else if k ≤ 3 * q then k - 1 else if k = 3 * q + 1 then 6 * q else k - 2

private def cycleH1Inv (q v : ℕ) : ℕ :=
  if v = 6 * q + 1 then 0 else if v < 3 * q then v + 1 else if v = 6 * q then 3 * q + 1 else v + 2

private def cycleH1 (q : ℕ) (hq : 1 ≤ q) : Fin (6 * q + 2) ≃ Fin (6 * q + 2) :=
  finEquivOfNat (6 * q + 2) (cycleH1Fun q) (cycleH1Inv q)
    (fun k hk => by unfold cycleH1Fun; grind (splits := 15))
    (fun v hv => by unfold cycleH1Inv; grind (splits := 15))
    (fun k hk => by unfold cycleH1Fun cycleH1Inv; grind (splits := 20))
    (fun v hv => by unfold cycleH1Fun cycleH1Inv; grind (splits := 20))

private def cycleH2Fun (q j : ℕ) : ℕ :=
  if j = 0 then 6 * q + 1
  else if j = 1 then 6 * q
  else if j = 2 then 1
  else if j = 3 then 6 * q - 2
  else if j = 4 then 0
  else if j = 5 then 6 * q - 1
  else if j = 6 * q then 3 * q - 1
  else if j = 6 * q + 1 then 3 * q
  else if (j - 6) % 6 = 0 then 3 * ((j - 6) / 6) + 2
  else if (j - 6) % 6 = 1 then 6 * q - (3 * ((j - 6) / 6) + 2) - 1
  else if (j - 6) % 6 = 2 then 3 * ((j - 6) / 6) + 4
  else if (j - 6) % 6 = 3 then 6 * q - (3 * ((j - 6) / 6) + 2) - 3
  else if (j - 6) % 6 = 4 then 3 * ((j - 6) / 6) + 3
  else 6 * q - (3 * ((j - 6) / 6) + 2) - 2

private def cycleH2Inv (q v : ℕ) : ℕ :=
  if v = 6 * q + 1 then 0
  else if v = 6 * q then 1
  else if v = 1 then 2
  else if v = 6 * q - 2 then 3
  else if v = 0 then 4
  else if v = 6 * q - 1 then 5
  else if v = 3 * q - 1 then 6 * q
  else if v = 3 * q then 6 * q + 1
  else if v < 3 * q - 1 then
    if (v - 2) % 3 = 0 then 6 + 6 * ((v - 2) / 3)
    else if (v - 2) % 3 = 1 then 6 + 6 * ((v - 2) / 3) + 4
    else 6 + 6 * ((v - 2) / 3) + 2
  else
    if (6 * q - 3 - v) % 3 = 0 then 6 + 6 * ((6 * q - 3 - v) / 3) + 1
    else if (6 * q - 3 - v) % 3 = 1 then 6 + 6 * ((6 * q - 3 - v) / 3) + 5
    else 6 + 6 * ((6 * q - 3 - v) / 3) + 3

private def cycleH2 (q : ℕ) (hq : 1 ≤ q) : Fin (6 * q + 2) ≃ Fin (6 * q + 2) :=
  finEquivOfNat (6 * q + 2) (cycleH2Fun q) (cycleH2Inv q)
    (fun j hj => by unfold cycleH2Fun; grind (splits := 25))
    (fun v hv => by unfold cycleH2Inv; grind (splits := 25))
    (fun j hj => by unfold cycleH2Fun cycleH2Inv; grind (splits := 35))
    (fun v hv => by unfold cycleH2Fun cycleH2Inv; grind (splits := 35))

private def cycleH3Fun (q j : ℕ) : ℕ :=
  if j = 0 then 6 * q + 1
  else if j = 1 then 3 * q - 1
  else if j = 2 then 3 * q + 1
  else if j = 3 then 3 * q
  else if j = 6 * q - 2 then 1
  else if j = 6 * q - 1 then 6 * q - 1
  else if j = 6 * q then 0
  else if j = 6 * q + 1 then 6 * q
  else if (j - 4) % 6 = 0 then 3 * (q - 2 - (j - 4) / 6) + 4
  else if (j - 4) % 6 = 1 then 6 * q - (3 * (q - 2 - (j - 4) / 6) + 2) - 2
  else if (j - 4) % 6 = 2 then 3 * (q - 2 - (j - 4) / 6) + 2
  else if (j - 4) % 6 = 3 then 6 * q - (3 * (q - 2 - (j - 4) / 6) + 2)
  else if (j - 4) % 6 = 4 then 3 * (q - 2 - (j - 4) / 6) + 3
  else 6 * q - (3 * (q - 2 - (j - 4) / 6) + 2) - 1

private def cycleH3Inv (q v : ℕ) : ℕ :=
  if v = 6 * q + 1 then 0
  else if v = 3 * q - 1 then 1
  else if v = 3 * q + 1 then 2
  else if v = 3 * q then 3
  else if v = 1 then 6 * q - 2
  else if v = 6 * q - 1 then 6 * q - 1
  else if v = 0 then 6 * q
  else if v = 6 * q then 6 * q + 1
  else if v < 3 * q - 1 then
    if (v - 2) % 3 = 0 then 4 + 6 * (q - 2 - (v - 2) / 3) + 2
    else if (v - 2) % 3 = 1 then 4 + 6 * (q - 2 - (v - 2) / 3) + 4
    else 4 + 6 * (q - 2 - (v - 2) / 3)
  else
    if (6 * q - 2 - v) % 3 = 0 then 4 + 6 * (q - 2 - (6 * q - 2 - v) / 3) + 3
    else if (6 * q - 2 - v) % 3 = 1 then 4 + 6 * (q - 2 - (6 * q - 2 - v) / 3) + 5
    else 4 + 6 * (q - 2 - (6 * q - 2 - v) / 3) + 1

private def cycleH3 (q : ℕ) (hq : 1 ≤ q) : Fin (6 * q + 2) ≃ Fin (6 * q + 2) :=
  finEquivOfNat (6 * q + 2) (cycleH3Fun q) (cycleH3Inv q)
    (fun j hj => by unfold cycleH3Fun; grind (splits := 25))
    (fun v hv => by unfold cycleH3Inv; grind (splits := 25))
    (fun j hj => by unfold cycleH3Fun cycleH3Inv; grind (splits := 35))
    (fun v hv => by unfold cycleH3Fun cycleH3Inv; grind (splits := 35))

/-- Interior arc-coloring helper for `K*_{6q + 2}`. -/
@[expose] def colorVal6q2Int (q u d : ℕ) : ℕ :=
  if d = 1 then
    if u = 3 * q - 1 then 6 * q else if u = 6 * q - 1 then 3 * q - 1 else 0
  else
    let i := if d % 2 = 0 then modSub (6 * q) (u + 3 * q + d / 2)
      else modSub (6 * q) (u + (d - 1) / 2)
    if i = 3 * q - 1 then (if u < 3 * q - 1 ∨ u % 3 = 1 then 6 * q else 3 * q - 1)
    else if i = 0 then (if u ≤ 3 * q - 1 ∨ u % 3 = 1 then 3 * q - 1 else 6 * q)
    else i

/-- Linear closed-form arc-coloring value for `K*_{6q + 2}` (`0` for `H1`, `3q - 1` for `H3`,
`6q` for `H2`, and `i` for `C_i`). -/
@[expose] def colorVal6q2 (q u v : ℕ) : ℕ :=
  if u = 6 * q + 1 then
    if v = 6 * q then 6 * q else if v = 0 then 0 else if v = 3 * q - 1 then 3 * q - 1
    else if v < 6 * q then v else 0
  else if v = 6 * q then
    if u = 3 * q - 1 then 0 else if u = 0 then 3 * q - 1 else if u < 6 * q then u else 0
  else if u = 6 * q then
    if v = 6 * q + 1 then 3 * q - 1 else if v = 3 * q then 0 else if v = 1 then 6 * q
    else if v = 0 then 6 * q - 1 else v - 1
  else if v = 6 * q + 1 then
    if u = 6 * q - 1 then 0 else if u = 3 * q then 6 * q
    else if 3 * q ≤ u then u - 3 * q else u + 3 * q
  else
    colorVal6q2Int q u (if u ≤ v then v - u else v + 6 * q - u)

/-- `colorVal6q2 q u v < 6 * q + 1` for all `u, v < 6 * q + 2` (`q ≥ 1`). -/
theorem colorVal6q2_lt (q : ℕ) (hq : 1 ≤ q) (u v : ℕ)
    (hu : u < 6 * q + 2) (hv : v < 6 * q + 2) : colorVal6q2 q u v < 6 * q + 1 := by
  unfold colorVal6q2 colorVal6q2Int modSub; grind (splits := 30)

/-- Arc-coloring map `Fin (6q + 2) → Fin (6q + 2) → Fin (6q + 1)` for `K*_{6q + 2}`. -/
@[expose] def colorOf6q2 (q : ℕ) (hq : 1 ≤ q) (u v : Fin (6 * q + 2)) : Fin (6 * q + 1) :=
  ⟨colorVal6q2 q u.val v.val, colorVal6q2_lt q hq u.val v.val u.isLt v.isLt⟩

/-- The `6q + 1` Hamiltonian cycles decomposing `K*_{6q + 2}`. -/
def cycles6q2 (q : ℕ) (hq : 1 ≤ q) (h : Fin (6 * q + 1)) :
    Fin (6 * q + 2) ≃ Fin (6 * q + 2) :=
  if h0 : h.val = 0 then cycleH1 q hq
  else if hb : h.val = 3 * q - 1 then cycleH3 q hq
  else if hN : h.val = 6 * q then cycleH2 q hq
  else cycleC q hq h.val (by omega)

private theorem nextFin_val_6q2 (q : ℕ) (k : Fin (6 * q + 2)) :
    (nextFin (6 * q + 2) k).val = if k.val + 1 = 6 * q + 2 then 0 else k.val + 1 := by
  have hk := k.isLt
  simp only [nextFin]
  by_cases hl : k.val + 1 = 6 * q + 2
  · rw [ite_eq_left hl, hl, Nat.mod_self]
  · rw [ite_eq_right hl]; exact Nat.mod_eq_of_lt (by omega)

private theorem colorOf6q2_cycleC (q : ℕ) (hq : 1 ≤ q) (i : ℕ) (hi : i < 6 * q)
    (hi0 : i ≠ 0) (hib : i ≠ 3 * q - 1) (k : Fin (6 * q + 2)) :
    colorOf6q2 q hq (cycleC q hq i hi k) (cycleC q hq i hi (nextFin (6 * q + 2) k)) =
      ⟨i, by omega⟩ := by
  apply Fin.ext
  change colorVal6q2 q (cycleCFun q i k.val) (cycleCFun q i (nextFin (6 * q + 2) k).val) = i
  have hk := k.isLt
  rw [nextFin_val_6q2]
  unfold cycleCFun gordonQ0Fun colorVal6q2 colorVal6q2Int modSub
  grind (splits := 35)

private theorem colorOf6q2_cycleH1 (q : ℕ) (hq : 1 ≤ q) (k : Fin (6 * q + 2)) :
    colorOf6q2 q hq (cycleH1 q hq k) (cycleH1 q hq (nextFin (6 * q + 2) k)) =
      ⟨0, by omega⟩ := by
  apply Fin.ext
  change colorVal6q2 q (cycleH1Fun q k.val) (cycleH1Fun q (nextFin (6 * q + 2) k).val) = 0
  have hk := k.isLt
  rw [nextFin_val_6q2]
  unfold cycleH1Fun colorVal6q2 colorVal6q2Int modSub
  grind (splits := 35)

private theorem colorOf6q2_cycleH2 (q : ℕ) (hq : 1 ≤ q) (k : Fin (6 * q + 2)) :
    colorOf6q2 q hq (cycleH2 q hq k) (cycleH2 q hq (nextFin (6 * q + 2) k)) =
      ⟨6 * q, by omega⟩ := by
  apply Fin.ext
  change colorVal6q2 q (cycleH2Fun q k.val) (cycleH2Fun q (nextFin (6 * q + 2) k).val) = 6 * q
  have hk := k.isLt
  rw [nextFin_val_6q2]
  unfold cycleH2Fun colorVal6q2 colorVal6q2Int modSub
  grind (splits := 45)

private theorem colorOf6q2_cycleH3 (q : ℕ) (hq : 1 ≤ q) (k : Fin (6 * q + 2)) :
    colorOf6q2 q hq (cycleH3 q hq k) (cycleH3 q hq (nextFin (6 * q + 2) k)) =
      ⟨3 * q - 1, by omega⟩ := by
  apply Fin.ext
  change colorVal6q2 q (cycleH3Fun q k.val) (cycleH3Fun q (nextFin (6 * q + 2) k).val) = 3 * q - 1
  have hk := k.isLt
  rw [nextFin_val_6q2]
  unfold cycleH3Fun colorVal6q2 colorVal6q2Int modSub
  grind (splits := 45)

/-- Every arc of `cycles6q2 q hq h` receives color `h` under `colorOf6q2 q hq`. -/
theorem colorOf6q2_cycles6q2 (q : ℕ) (hq : 1 ≤ q)
    (h : Fin (6 * q + 1)) (k : Fin (6 * q + 2)) :
    colorOf6q2 q hq (cycles6q2 q hq h k) (cycles6q2 q hq h (nextFin (6 * q + 2) k)) = h := by
  unfold cycles6q2
  by_cases h0 : h.val = 0
  · rw [dite_eq_left h0, colorOf6q2_cycleH1]; exact Fin.ext h0.symm
  rw [dite_eq_right h0]
  by_cases hb : h.val = 3 * q - 1
  · rw [dite_eq_left hb, colorOf6q2_cycleH3]; exact Fin.ext hb.symm
  rw [dite_eq_right hb]
  by_cases hN : h.val = 6 * q
  · rw [dite_eq_left hN, colorOf6q2_cycleH2]; exact Fin.ext hN.symm
  rw [dite_eq_right hN, colorOf6q2_cycleC q hq h.val (by omega) h0 hb]

/-- **Tillson decomposition for `K*_{6q + 2}` (`q ≥ 1`)** (covers all odd powers `2^b`, `b ≥ 3`). -/
def hamCycleDecomp_six_mul_add_two (q : ℕ) (hq : 1 ≤ q) : HamCycleDecomp (6 * q + 2) :=
  HamCycleDecomp.ofColoring (cycles6q2 q hq) (colorOf6q2 q hq) (colorOf6q2_cycles6q2 q hq)

/-! ### Explicit rainbow Hamiltonian paths `Q₁, Q₂` on `K*_{6(2r) + 2}` (`r ≥ 1`) -/

private def rainbowQ1Fun (r k : ℕ) : ℕ :=
  if k < 6 * r - 1 then 12 * r - 3 - 2 * k
  else if k = 6 * r - 1 then 12 * r - 1
  else if k = 6 * r then 12 * r
  else if k ≤ 9 * r then 2 * k - 6 * r - 2
  else if k ≤ 12 * r then 2 * k - 18 * r - 2
  else 12 * r + 1

private def rainbowQ1Inv (r v : ℕ) : ℕ :=
  if v = 12 * r + 1 then 12 * r + 1
  else if v = 12 * r then 6 * r
  else if v = 12 * r - 1 then 6 * r - 1
  else if v % 2 = 1 then (12 * r - 3 - v) / 2
  else if 6 * r ≤ v then (v + 6 * r + 2) / 2
  else (v + 18 * r + 2) / 2

private def rainbowQ2Fun (r k : ℕ) : ℕ :=
  if k < 3 * r then 6 * r - 2 - 2 * k
  else if k < 6 * r then 18 * r - 2 - 2 * k
  else if k = 6 * r then 12 * r
  else if k ≤ 12 * r then 2 * k - 12 * r - 1
  else 12 * r + 1

private def rainbowQ2Inv (r v : ℕ) : ℕ :=
  if v = 12 * r + 1 then 12 * r + 1
  else if v = 12 * r then 6 * r
  else if v % 2 = 1 then (v + 12 * r + 1) / 2
  else if v < 6 * r then (6 * r - 2 - v) / 2
  else (18 * r - 2 - v) / 2

/-- First explicit rainbow Hamiltonian path `Q₁` on `K*_{6(2r) + 2}` (`r ≥ 1`) for lifting to
`K*_{12r + 4}`. -/
def rainbowQ1 (r : ℕ) (hr : 1 ≤ r) : Fin (6 * (2 * r) + 2) ≃ Fin (6 * (2 * r) + 2) :=
  finEquivOfNat (6 * (2 * r) + 2) (rainbowQ1Fun r) (rainbowQ1Inv r)
    (fun k hk => by unfold rainbowQ1Fun; grind (splits := 20))
    (fun v hv => by unfold rainbowQ1Inv; grind (splits := 20))
    (fun k hk => by unfold rainbowQ1Fun rainbowQ1Inv; grind (splits := 30))
    (fun v hv => by unfold rainbowQ1Fun rainbowQ1Inv; grind (splits := 30))

/-- Second explicit rainbow Hamiltonian path `Q₂` on `K*_{6(2r) + 2}` (`r ≥ 1`), arc-disjoint
from `rainbowQ1` and sharing its terminal vertex. -/
def rainbowQ2 (r : ℕ) (hr : 1 ≤ r) : Fin (6 * (2 * r) + 2) ≃ Fin (6 * (2 * r) + 2) :=
  finEquivOfNat (6 * (2 * r) + 2) (rainbowQ2Fun r) (rainbowQ2Inv r)
    (fun k hk => by unfold rainbowQ2Fun; grind (splits := 20))
    (fun v hv => by unfold rainbowQ2Inv; grind (splits := 20))
    (fun k hk => by unfold rainbowQ2Fun rainbowQ2Inv; grind (splits := 30))
    (fun v hv => by unfold rainbowQ2Fun rainbowQ2Inv; grind (splits := 30))

private theorem colorOf_rainbowQ1 (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : k < 12 * r + 1) :
    colorVal6q2 (2 * r) (rainbowQ1Fun r k) (rainbowQ1Fun r (k + 1)) =
    if k < 6 * r - 2 then 12 * r - 4 - 2 * k
    else if k = 6 * r - 2 then 6 * r - 1
    else if k = 6 * r - 1 then 12 * r - 1
    else if k = 6 * r then 0
    else if k < 9 * r then 2 * k - 12 * r - 1
    else if k = 9 * r then 12 * r
    else if k < 12 * r then 2 * k - 12 * r - 1
    else 12 * r - 2 := by
  unfold rainbowQ1Fun colorVal6q2 colorVal6q2Int modSub
  grind (splits := 45)

private theorem colorOf_rainbowQ2 (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : k < 12 * r + 1) :
    colorVal6q2 (2 * r) (rainbowQ2Fun r k) (rainbowQ2Fun r (k + 1)) =
    if k < 3 * r - 1 then 6 * r - 3 - 2 * k
    else if k = 3 * r - 1 then 12 * r - 1
    else if k < 6 * r - 1 then 18 * r - 3 - 2 * k
    else if k = 6 * r - 1 then 6 * r
    else if k = 6 * r then 12 * r
    else if k < 9 * r then 2 * k - 6 * r
    else if k = 9 * r then 6 * r - 1
    else if k < 12 * r then 2 * k - 18 * r
    else 0 := by
  unfold rainbowQ2Fun colorVal6q2 colorVal6q2Int modSub
  grind (splits := 45)

private theorem rainbowQ1_color_inj (r : ℕ) (hr : 1 ≤ r) (k₁ k₂ : ℕ)
    (hk₁ : k₁ < 12 * r + 1) (hk₂ : k₂ < 12 * r + 1)
    (heq : colorVal6q2 (2 * r) (rainbowQ1Fun r k₁) (rainbowQ1Fun r (k₁ + 1)) =
      colorVal6q2 (2 * r) (rainbowQ1Fun r k₂) (rainbowQ1Fun r (k₂ + 1))) : k₁ = k₂ := by
  rw [colorOf_rainbowQ1 r hr k₁ hk₁, colorOf_rainbowQ1 r hr k₂ hk₂] at heq
  grind (splits := 30)

private theorem rainbowQ2_color_inj (r : ℕ) (hr : 1 ≤ r) (k₁ k₂ : ℕ)
    (hk₁ : k₁ < 12 * r + 1) (hk₂ : k₂ < 12 * r + 1)
    (heq : colorVal6q2 (2 * r) (rainbowQ2Fun r k₁) (rainbowQ2Fun r (k₁ + 1)) =
      colorVal6q2 (2 * r) (rainbowQ2Fun r k₂) (rainbowQ2Fun r (k₂ + 1))) : k₁ = k₂ := by
  rw [colorOf_rainbowQ2 r hr k₁ hk₁, colorOf_rainbowQ2 r hr k₂ hk₂] at heq
  grind (splits := 30)

private theorem rainbowQ1_rainbowQ2_disj_aux (r : ℕ) (hr : 1 ≤ r) (k₁ k₂ : ℕ)
    (hk₁ : k₁ < 12 * r + 1) (hk₂ : k₂ < 12 * r + 1)
    (h1 : rainbowQ1Fun r k₁ = rainbowQ2Fun r k₂)
    (h2 : rainbowQ1Fun r (k₁ + 1) = rainbowQ2Fun r (k₂ + 1)) : False := by
  unfold rainbowQ1Fun rainbowQ2Fun at h1 h2
  grind (splits := 45)

/-- `rainbowQ1 r hr` and `rainbowQ2 r hr` share their final vertex `12r + 1`. -/
theorem rainbowQ1_end_eq_rainbowQ2 (r : ℕ) (hr : 1 ≤ r) :
    rainbowQ1 r hr ⟨6 * (2 * r) + 2 - 1, by omega⟩ =
      rainbowQ2 r hr ⟨6 * (2 * r) + 2 - 1, by omega⟩ := by
  apply Fin.ext
  change rainbowQ1Fun r (6 * (2 * r) + 2 - 1) = rainbowQ2Fun r (6 * (2 * r) + 2 - 1)
  unfold rainbowQ1Fun rainbowQ2Fun
  grind (splits := 20)

/-- The directed arcs along `rainbowQ1 r hr` receive pairwise distinct `colorOf6q2` colors. -/
theorem rainbowQ1_colorOf6q2_inj (r : ℕ) (hr : 1 ≤ r) :
    Function.Injective fun k : Fin (6 * (2 * r) + 2 - 1) =>
      colorOf6q2 (2 * r) (by omega)
        (rainbowQ1 r hr ⟨k.val, by omega⟩) (rainbowQ1 r hr ⟨k.val + 1, by omega⟩) := by
  intro k₁ k₂ heq
  have hv := congrArg Fin.val heq
  change colorVal6q2 (2 * r) (rainbowQ1Fun r k₁.val) (rainbowQ1Fun r (k₁.val + 1)) =
      colorVal6q2 (2 * r) (rainbowQ1Fun r k₂.val) (rainbowQ1Fun r (k₂.val + 1)) at hv
  exact Fin.ext (rainbowQ1_color_inj r hr k₁.val k₂.val (by omega) (by omega) hv)

/-- The directed arcs along `rainbowQ2 r hr` receive pairwise distinct `colorOf6q2` colors. -/
theorem rainbowQ2_colorOf6q2_inj (r : ℕ) (hr : 1 ≤ r) :
    Function.Injective fun k : Fin (6 * (2 * r) + 2 - 1) =>
      colorOf6q2 (2 * r) (by omega)
        (rainbowQ2 r hr ⟨k.val, by omega⟩) (rainbowQ2 r hr ⟨k.val + 1, by omega⟩) := by
  intro k₁ k₂ heq
  have hv := congrArg Fin.val heq
  change colorVal6q2 (2 * r) (rainbowQ2Fun r k₁.val) (rainbowQ2Fun r (k₁.val + 1)) =
      colorVal6q2 (2 * r) (rainbowQ2Fun r k₂.val) (rainbowQ2Fun r (k₂.val + 1)) at hv
  exact Fin.ext (rainbowQ2_color_inj r hr k₁.val k₂.val (by omega) (by omega) hv)

/-- `rainbowQ1 r hr` and `rainbowQ2 r hr` share no directed arc. -/
theorem rainbowQ1_rainbowQ2_arc_disj (r : ℕ) (hr : 1 ≤ r)
    (k₁ k₂ : Fin (6 * (2 * r) + 2 - 1)) :
    (rainbowQ1 r hr ⟨k₁.val, by omega⟩, rainbowQ1 r hr ⟨k₁.val + 1, by omega⟩) ≠
      (rainbowQ2 r hr ⟨k₂.val, by omega⟩, rainbowQ2 r hr ⟨k₂.val + 1, by omega⟩) := by
  intro heq
  have ha : rainbowQ1Fun r k₁.val = rainbowQ2Fun r k₂.val :=
    congrArg (fun p => p.1.val) heq
  have hb : rainbowQ1Fun r (k₁.val + 1) = rainbowQ2Fun r (k₂.val + 1) :=
    congrArg (fun p => p.2.val) heq
  exact rainbowQ1_rainbowQ2_disj_aux r hr k₁.val k₂.val (by omega) (by omega) ha hb

end ModSixTwo

end Papers.arxiv_1903_01909
