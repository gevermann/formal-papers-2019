module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne-Laure Ehresmann, Manuel Lafond, Lata
   Narayanan, Jaroslav Opatrny, "Distributed Pattern Formation in a Ring", arXiv:1905.08856,
   https://arxiv.org/abs/1905.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Ring Network Model, Problems P1–P3, and Window Permutation Primitives

Core model definitions for *Distributed Pattern Formation in a Ring* (`arXiv:1905.08856`,
Section 1.1): the $n$-node ring partitioned into $k$ contiguous blocks of length $p$ ($n = kp$),
collision-free mobile agent movements with limited movement range, colour counts, problem
specifications P1, P2, and P3, and the order-preserving block-sorting, window-swap, and parallel
window-composition permutation primitives used by Algorithms 1–4.

## Main definitions

- `TwoColour`: the two agent colours `blue` ($c_1$) and `red` ($c_2$).
- `Block`, `Config`: length-`p` blocks and `k`-block ring configurations.
- `shiftBlock`, `nextBlock`, `prevBlock`, `relOffset`, `AdjacentOrSame`: ring block geometry.
- `applyPerm`, `IsLocalMove`: collision-free agent movement steps and limited movement range.
- `blockCount`, `totalCount`, `blueCount`, `redCount`, `totalBlue`, `totalRed`: colour counts.
- `IsValidP1`, `SatisfiesP1`, `IsValidP2`, `SatisfiesP2`, `IsValidP3`, `SatisfiesP3`:
  problem specifications P1, P2, and P3.
- `sortBlockPerm`, `swapWindowInvolution`, `blockPairPerm`, `roundPerm`:
  order-preserving single-step permutation primitives on blocks, windows, and the full ring.
-/

public section

namespace Papers.arxiv_1905_08856

/-! ### Colours, blocks, and configurations -/

/-- The two agent colours used in Section 2: `blue` ($c_1$) and `red` ($c_2$). -/
inductive TwoColour : Type
  | blue
  | red
  deriving DecidableEq, Repr

instance : Fintype TwoColour where
  elems := {TwoColour.blue, TwoColour.red}
  complete := by
    intro c
    cases c <;> simp

/-- A block (or pattern) of length `p` assigning a colour in `α` to each slot. -/
public abbrev Block (p : ℕ) (α : Type*) := Fin p → α

/-- A ring configuration partitioned into `k` contiguous blocks of length `p`. -/
public abbrev Config (k p : ℕ) (α : Type*) := Fin k → Block p α

/-! ### Cyclic block geometry on the `k`-block ring -/

/-- Block at cyclic clockwise offset `d` from `i` in the `k`-block ring. -/
def shiftBlock {k : ℕ} (i : Fin k) (d : ℕ) : Fin k :=
  ⟨(i.val + d) % k, Nat.mod_lt _ (Fin.pos i)⟩

/-- Next block clockwise from `i` in the `k`-block ring. -/
def nextBlock {k : ℕ} (i : Fin k) : Fin k :=
  shiftBlock i 1

/-- Previous block (counterclockwise) from `i` in the `k`-block ring. -/
def prevBlock {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Fin.pos i)⟩

/-- Cyclic clockwise distance from round offset `r` to block `j` (in `0, …, k - 1`). -/
def relOffset {k : ℕ} (r : ℕ) (j : Fin k) : ℕ :=
  (j.val + k - r % k) % k

/-- Two blocks are the same or adjacent in the `k`-block ring. -/
def AdjacentOrSame {k : ℕ} (i j : Fin k) : Prop :=
  j = i ∨ j = nextBlock i ∨ j = prevBlock i

theorem adjacentOrSame_iff {k : ℕ} {i j : Fin k} :
    AdjacentOrSame i j ↔ j = i ∨ j = nextBlock i ∨ j = prevBlock i :=
  Iff.rfl

@[simp]
theorem shiftBlock_zero {k : ℕ} (i : Fin k) : shiftBlock i 0 = i := by
  ext
  simp [shiftBlock, Nat.mod_eq_of_lt i.isLt]

theorem shiftBlock_add {k : ℕ} (i : Fin k) (a b : ℕ) :
    shiftBlock (shiftBlock i a) b = shiftBlock i (a + b) := by
  ext
  simp [shiftBlock, Nat.add_assoc]

theorem shiftBlock_val {k : ℕ} (i : Fin k) (d : ℕ) :
    (shiftBlock i d).val = (i.val + d) % k := by rfl

theorem nextBlock_val {k : ℕ} (i : Fin k) : (nextBlock i).val = (i.val + 1) % k := by rfl

theorem prevBlock_val {k : ℕ} (i : Fin k) : (prevBlock i).val = (i.val + k - 1) % k := by rfl

theorem shiftBlock_mod {k : ℕ} (i : Fin k) (d : ℕ) :
    shiftBlock i (d % k) = shiftBlock i d := by
  ext
  simp [shiftBlock_val]

theorem shiftBlock_self_eq {k : ℕ} (i : Fin k) : shiftBlock i k = i := by
  ext
  simp [shiftBlock_val, Nat.mod_eq_of_lt i.isLt]

theorem shiftBlock_injective {k : ℕ} (d : ℕ) :
    Function.Injective (fun i : Fin k ↦ shiftBlock i d) := by
  intro i₁ i₂ h
  have h1 := congrArg (fun j ↦ shiftBlock j (k - d % k)) h
  simp only [shiftBlock_add] at h1
  have hcancel : ∀ i : Fin k, shiftBlock i (d + (k - d % k)) = i := by
    intro i
    have hk : 0 < k := Fin.pos i
    have hd : d % k < k := Nat.mod_lt d hk
    ext
    simp only [shiftBlock_val]
    have hstep : (i.val + (d + (k - d % k))) % k = (i.val + (d % k + (k - d % k))) % k := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hstep]
    have hsum : d % k + (k - d % k) = k := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rw [hcancel i₁, hcancel i₂] at h1
  exact h1

theorem shiftBlock_bijective {k : ℕ} (d : ℕ) :
    Function.Bijective (fun i : Fin k ↦ shiftBlock i d) :=
  Finite.injective_iff_bijective.mp (shiftBlock_injective d)

@[simp]
theorem prevBlock_nextBlock {k : ℕ} (i : Fin k) : prevBlock (nextBlock i) = i := by
  ext
  have hk : 0 < k := Fin.pos i
  have hi : i.val < k := i.isLt
  simp only [prevBlock_val, nextBlock_val]
  by_cases h : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt h]
    have : i.val + 1 + k - 1 = i.val + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hi' : i.val + 1 = k := by omega
    rw [hi', Nat.mod_self]
    have : 0 + k - 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt hi]

@[simp]
theorem nextBlock_prevBlock {k : ℕ} (i : Fin k) : nextBlock (prevBlock i) = i := by
  ext
  have hk : 0 < k := Fin.pos i
  have hi : i.val < k := i.isLt
  simp only [nextBlock_val, prevBlock_val]
  by_cases h : i.val = 0
  · rw [h]
    have h1 : 0 + k - 1 < k := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : 0 + k - 1 + 1 = k := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.val + k - 1 = (i.val - 1) + k := by omega
    have hlt : i.val - 1 < k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

theorem nextBlock_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : nextBlock i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [nextBlock_val] at hval
  have hi : i.val < k := i.isLt
  by_cases hlt : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have : i.val + 1 = k := by omega
    rw [this, Nat.mod_self] at hval; omega

theorem adjacentOrSame_refl {k : ℕ} (i : Fin k) : AdjacentOrSame i i := Or.inl rfl

theorem adjacentOrSame_next {k : ℕ} (i : Fin k) : AdjacentOrSame i (nextBlock i) :=
  Or.inr (Or.inl rfl)

theorem adjacentOrSame_prev {k : ℕ} (i : Fin k) : AdjacentOrSame i (prevBlock i) :=
  Or.inr (Or.inr rfl)

theorem adjacentOrSame_symm {k : ℕ} {i j : Fin k} (h : AdjacentOrSame i j) :
    AdjacentOrSame j i := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (prevBlock_nextBlock i).symm)
  · exact Or.inr (Or.inl (nextBlock_prevBlock i).symm)

theorem relOffset_eq_mod {k : ℕ} (r : ℕ) (j : Fin k) :
    relOffset r j = (j.val + k - r % k) % k := by rfl

theorem relOffset_lt {k : ℕ} (r : ℕ) (j : Fin k) : relOffset r j < k :=
  Nat.mod_lt _ (Fin.pos j)

theorem shiftBlock_relOffset {k : ℕ} (r : ℕ) (j : Fin k) :
    shiftBlock ⟨r % k, Nat.mod_lt r (Fin.pos j)⟩ (relOffset r j) = j := by
  ext
  have hk : 0 < k := Fin.pos j
  have hr : r % k < k := Nat.mod_lt r hk
  have hj : j.val < k := j.isLt
  simp only [shiftBlock_val, relOffset]
  rw [Nat.add_mod_mod]
  have hsum : r % k + (j.val + k - r % k) = j.val + k := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem relOffset_shiftBlock {k : ℕ} (r : ℕ) (hk : 0 < k) {d : ℕ} (hd : d < k) :
    relOffset r (shiftBlock ⟨r % k, Nat.mod_lt r hk⟩ d) = d := by
  have hr : r % k < k := Nat.mod_lt r hk
  simp only [relOffset, shiftBlock_val]
  by_cases h : r % k + d < k
  · rw [Nat.mod_eq_of_lt h]
    have : r % k + d + k - r % k = d + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have h1 : (r % k + d) % k = r % k + d - k := by
      have h2 : r % k + d = (r % k + d - k) + k := by omega
      have hlt : r % k + d - k < k := by omega
      conv_lhs => rw [h2]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [h1]
    have : r % k + d - k + k - r % k = d := by omega
    rw [this, Nat.mod_eq_of_lt hd]

theorem relOffset_nextBlock {k : ℕ} (r : ℕ) (j : Fin k) :
    relOffset r (nextBlock j) = (relOffset r j + 1) % k := by
  have hk : 0 < k := Fin.pos j
  have h1 := shiftBlock_relOffset r j
  have h2 : nextBlock j = shiftBlock ⟨r % k, Nat.mod_lt r hk⟩ ((relOffset r j + 1) % k) := by
    calc nextBlock j = nextBlock (shiftBlock ⟨r % k, Nat.mod_lt r hk⟩ (relOffset r j)) := by
            rw [h1]
      _ = shiftBlock ⟨r % k, Nat.mod_lt r hk⟩ (relOffset r j + 1) := shiftBlock_add _ _ 1
      _ = shiftBlock ⟨r % k, Nat.mod_lt r hk⟩ ((relOffset r j + 1) % k) := by
            ext; simp [shiftBlock_val, Nat.add_mod]
  rw [h2, relOffset_shiftBlock r hk (Nat.mod_lt _ hk)]

theorem relOffset_succ_round {k : ℕ} (r : ℕ) (j : Fin k) :
    relOffset (r + 1) j = (relOffset r j + k - 1) % k := by
  have hk : 0 < k := Fin.pos j
  have h1 := shiftBlock_relOffset r j
  have hlt : (relOffset r j + k - 1) % k < k := Nat.mod_lt _ hk
  have h2 : j = shiftBlock ⟨(r + 1) % k, Nat.mod_lt _ hk⟩ ((relOffset r j + k - 1) % k) := by
    ext
    have hval := congrArg Fin.val h1
    simp only [shiftBlock_val] at hval ⊢
    rw [← hval]
    have hd : relOffset r j < k := relOffset_lt r j
    have hlhs : (r % k + relOffset r j) % k = (r + relOffset r j) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hrhs : ((r + 1) % k + (relOffset r j + k - 1) % k) % k =
        (r + 1 + (relOffset r j + k - 1)) % k := by
      rw [Nat.add_mod (r + 1)]
    rw [hlhs, hrhs]
    have hsum : r + 1 + (relOffset r j + k - 1) = r + relOffset r j + k := by omega
    rw [hsum, Nat.add_mod_right]
  conv_lhs => rw [h2]
  exact relOffset_shiftBlock (r + 1) hk hlt

theorem relOffset_rotate {k : ℕ} (r s : ℕ) (j : Fin k) :
    relOffset (r + (k - s % k)) j = relOffset r (shiftBlock j s) := by
  have hk : 0 < k := Fin.pos j
  have hs : s % k < k := Nat.mod_lt s hk
  have h1 : shiftBlock j s =
      shiftBlock ⟨r % k, Nat.mod_lt r hk⟩ (relOffset (r + (k - s % k)) j) := by
    ext
    have h2 := congrArg Fin.val (shiftBlock_relOffset (r + (k - s % k)) j)
    simp only [shiftBlock_val] at h2 ⊢
    rw [← h2]
    set off := relOffset (r + (k - s % k)) j
    have hstep : (((r + (k - s % k)) % k + off) % k + s) % k =
        (r + (k - s % k + s % k) + off) % k := by
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod]
      have h3 : (r + (k - s % k) + (off + s)) % k =
          (r + (k - s % k) + off + s % k) % k := by
        rw [← Nat.add_assoc, ← Nat.add_mod_mod]
      rw [h3]
      congr 1
      omega
    have hleft : (r % k + off) % k = (r + off) % k := Nat.mod_add_mod _ _ _
    rw [hstep, hleft]
    have hk_eq : k - s % k + s % k = k := by omega
    rw [hk_eq]
    have hre : r + k + off = r + off + k := by omega
    rw [hre, Nat.add_mod_right]
  rw [h1, relOffset_shiftBlock r hk (relOffset_lt _ j)]

/-! ### Collision-free agent movement model -/

/-- Apply a collision-free agent movement permutation `π` to configuration `C`:
the agent at `pos` moves to `π pos`, so the colour at `pos'` becomes `C (π.symm pos')`. -/
def applyPerm {k p : ℕ} {α : Type*} (π : Equiv.Perm (Fin k × Fin p))
    (C : Config k p α) : Config k p α :=
  fun j r ↦ C (π.symm (j, r)).1 (π.symm (j, r)).2

/-- An agent-movement step respects the limited movement range if every agent moves only
within its current block or to an adjacent block. -/
def IsLocalMove {k p : ℕ} (π : Equiv.Perm (Fin k × Fin p)) : Prop :=
  ∀ pos : Fin k × Fin p, AdjacentOrSame pos.1 (π pos).1

theorem isLocalMove_iff {k p : ℕ} {π : Equiv.Perm (Fin k × Fin p)} :
    IsLocalMove π ↔ ∀ pos : Fin k × Fin p, AdjacentOrSame pos.1 (π pos).1 :=
  Iff.rfl

/-- Cyclically relabel (rotate) the blocks of a configuration `C` by offset `s`. -/
def rotateConfig {k p : ℕ} {α : Type*} (s : ℕ) (C : Config k p α) : Config k p α :=
  fun j ↦ C (shiftBlock j s)

/-- Cyclically relabel (rotate) per-block requirements `req` by offset `s`. -/
def rotateReq {k : ℕ} {α : Type*} (s : ℕ) (req : Fin k → α) : Fin k → α :=
  fun j ↦ req (shiftBlock j s)

@[simp]
theorem applyPerm_one {k p : ℕ} {α : Type*} (C : Config k p α) :
    applyPerm (1 : Equiv.Perm (Fin k × Fin p)) C = C := by rfl

theorem applyPerm_mul {k p : ℕ} {α : Type*} (π₂ π₁ : Equiv.Perm (Fin k × Fin p))
    (C : Config k p α) :
    applyPerm (π₂ * π₁) C = applyPerm π₂ (applyPerm π₁ C) := by rfl

theorem applyPerm_apply {k p : ℕ} {α : Type*} (π : Equiv.Perm (Fin k × Fin p))
    (C : Config k p α) (j : Fin k) (r : Fin p) :
    applyPerm π C j r = C (π.symm (j, r)).1 (π.symm (j, r)).2 := by rfl

theorem applyPerm_at_image {k p : ℕ} {α : Type*} (π : Equiv.Perm (Fin k × Fin p))
    (C : Config k p α) (pos : Fin k × Fin p) :
    applyPerm π C (π pos).1 (π pos).2 = C pos.1 pos.2 := by
  simp [applyPerm]

theorem rotateConfig_apply {k p : ℕ} {α : Type*} (s : ℕ) (C : Config k p α) (j : Fin k) :
    rotateConfig s C j = C (shiftBlock j s) := by rfl

theorem rotateReq_apply {k : ℕ} {α : Type*} (s : ℕ) (req : Fin k → α) (j : Fin k) :
    rotateReq s req j = req (shiftBlock j s) := by rfl

theorem rotateReq_le {k p : ℕ} (s : ℕ) {req : Fin k → ℕ} (h : ∀ j, req j ≤ p) :
    ∀ j, rotateReq s req j ≤ p :=
  fun j ↦ h (shiftBlock j s)

theorem isLocalMove_one {k p : ℕ} : IsLocalMove (1 : Equiv.Perm (Fin k × Fin p)) :=
  fun pos ↦ adjacentOrSame_refl pos.1

theorem isLocalMove_symm {k p : ℕ} {π : Equiv.Perm (Fin k × Fin p)} (h : IsLocalMove π) :
    IsLocalMove π.symm := by
  intro pos
  have h1 := h (π.symm pos)
  simp only [Equiv.apply_symm_apply] at h1
  exact adjacentOrSame_symm h1

/-! ### Colour counts and Problems P1, P2, P3 -/

/-- Number of agents of colour `c` in block `S` ($n_c(S)$). -/
def blockCount {p : ℕ} {α : Type*} [DecidableEq α] (c : α) (S : Block p α) : ℕ :=
  (Finset.univ.filter fun r : Fin p ↦ S r = c).card

/-- Total number of agents of colour `c` in configuration `C` ($n_c(\mathcal{C})$). -/
def totalCount {k p : ℕ} {α : Type*} [DecidableEq α] (c : α) (C : Config k p α) : ℕ :=
  ∑ j : Fin k, blockCount c (C j)

/-- Number of blue agents in block `S` ($n_b(S)$). -/
def blueCount {p : ℕ} (S : Block p TwoColour) : ℕ :=
  blockCount TwoColour.blue S

/-- Number of red agents in block `S` ($n_r(S)$). -/
def redCount {p : ℕ} (S : Block p TwoColour) : ℕ :=
  blockCount TwoColour.red S

/-- Total number of blue agents in configuration `C` ($N_b$). -/
def totalBlue {k p : ℕ} (C : Config k p TwoColour) : ℕ :=
  totalCount TwoColour.blue C

/-- Total number of red agents in configuration `C` ($N_r$). -/
def totalRed {k p : ℕ} (C : Config k p TwoColour) : ℕ :=
  totalCount TwoColour.red C

theorem blockCount_le {p : ℕ} {α : Type*} [DecidableEq α] (c : α) (S : Block p α) :
    blockCount c S ≤ p := by
  calc blockCount c S ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_filter_le _ _
    _ = p := by simp

theorem sum_blockCount_eq {p : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (S : Block p α) :
    ∑ c : α, blockCount c S = p := by
  unfold blockCount
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ.biUnion fun c : α ↦ Finset.univ.filter fun r : Fin p ↦ S r = c) =
        Finset.univ := by
      ext r
      simp
    rw [huniv]
    simp
  · intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    exact hne (hr₁.symm.trans hr₂)

theorem blueCount_add_redCount {p : ℕ} (S : Block p TwoColour) :
    blueCount S + redCount S = p := by
  have h := sum_blockCount_eq S
  have hpair : ∑ c : TwoColour, blockCount c S = blueCount S + redCount S := by
    change Finset.sum {TwoColour.blue, TwoColour.red} (fun c ↦ blockCount c S) = _
    rw [Finset.sum_pair (by decide)]
    rfl
  linarith

theorem blockCount_eq_card {p : ℕ} {α : Type*} [DecidableEq α] (c : α) (S : Block p α) :
    blockCount c S = (Finset.univ.filter fun r : Fin p ↦ S r = c).card := by rfl

theorem totalCount_eq_sum {k p : ℕ} {α : Type*} [DecidableEq α] (c : α) (C : Config k p α) :
    totalCount c C = ∑ j : Fin k, blockCount c (C j) := by rfl

theorem blueCount_eq_card {p : ℕ} (S : Block p TwoColour) :
    blueCount S = (Finset.univ.filter fun r : Fin p ↦ S r = TwoColour.blue).card := by rfl

theorem totalBlue_eq_sum {k p : ℕ} (C : Config k p TwoColour) :
    totalBlue C = ∑ j : Fin k, blueCount (C j) := by rfl

theorem totalCount_eq_card_prod {k p : ℕ} {α : Type*} [DecidableEq α]
    (c : α) (C : Config k p α) :
    totalCount c C = (Finset.univ.filter fun pos : Fin k × Fin p ↦ C pos.1 pos.2 = c).card := by
  unfold totalCount blockCount
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_
  · intro ⟨j, r⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
    exact hx
  · intro ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · intro ⟨j, r⟩ hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨⟨j, r⟩, by simp [hy], rfl⟩

theorem totalCount_applyPerm {k p : ℕ} {α : Type*} [DecidableEq α]
    (π : Equiv.Perm (Fin k × Fin p)) (c : α) (C : Config k p α) :
    totalCount c (applyPerm π C) = totalCount c C := by
  rw [totalCount_eq_card_prod, totalCount_eq_card_prod]
  refine Finset.card_bij (fun pos _ ↦ π.symm pos) ?_ ?_ ?_
  · intro ⟨j, r⟩ hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpos ⊢
    exact hpos
  · intro p₁ _ p₂ _ h
    exact π.symm.injective h
  · intro pos hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpos
    refine ⟨π pos, ?_, by simp⟩
    simp [applyPerm, hpos]

theorem totalCount_rotateConfig {k p : ℕ} {α : Type*} [DecidableEq α]
    (s : ℕ) (c : α) (C : Config k p α) :
    totalCount c (rotateConfig s C) = totalCount c C := by
  unfold totalCount rotateConfig
  exact Fintype.sum_bijective (fun j : Fin k ↦ shiftBlock j s) (shiftBlock_bijective s)
    _ _ fun _ ↦ rfl

theorem totalBlue_applyPerm {k p : ℕ} (π : Equiv.Perm (Fin k × Fin p))
    (C : Config k p TwoColour) :
    totalBlue (applyPerm π C) = totalBlue C :=
  totalCount_applyPerm π TwoColour.blue C

theorem totalBlue_rotateConfig {k p : ℕ} (s : ℕ) (C : Config k p TwoColour) :
    totalBlue (rotateConfig s C) = totalBlue C :=
  totalCount_rotateConfig s TwoColour.blue C

theorem totalCount_le {k p : ℕ} {α : Type*} [DecidableEq α] (c : α) (C : Config k p α) :
    totalCount c C ≤ k * p := by
  calc totalCount c C = ∑ j : Fin k, blockCount c (C j) := rfl
    _ ≤ ∑ _ : Fin k, p := Finset.sum_le_sum fun j _ ↦ blockCount_le c (C j)
    _ = k * p := by simp

theorem totalBlue_le {k p : ℕ} (C : Config k p TwoColour) : totalBlue C ≤ k * p :=
  totalCount_le TwoColour.blue C

theorem totalBlue_eq_card_prod {k p : ℕ} (C : Config k p TwoColour) :
    totalBlue C =
      (Finset.univ.filter fun pos : Fin k × Fin p ↦ C pos.1 pos.2 = TwoColour.blue).card :=
  totalCount_eq_card_prod TwoColour.blue C

theorem sum_totalCount_eq {k p : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Config k p α) :
    ∑ c : α, totalCount c C = k * p := by
  unfold totalCount
  rw [Finset.sum_comm]
  simp [sum_blockCount_eq]

/-- Validity of an initial configuration `C` for Problem P1 with requirements `req i j` ($n_i(j)$).
Requires block capacities `∑ i, req i j = p` and global count matching `n_i(C) = ∑ j, n_i(j)`. -/
def IsValidP1 {k p q : ℕ} (req : Fin q → Fin k → ℕ) (C : Config k p (Fin q)) : Prop :=
  (∀ j : Fin k, ∑ i : Fin q, req i j = p) ∧
    ∀ i : Fin q, totalCount i C = ∑ j : Fin k, req i j

/-- Goal predicate of Problem P1: every block `j` has `n_i(S_j) = n_i(j)` for every colour `i`. -/
def SatisfiesP1 {k p q : ℕ} (req : Fin q → Fin k → ℕ) (C : Config k p (Fin q)) : Prop :=
  ∀ i : Fin q, ∀ j : Fin k, blockCount i (C j) = req i j

/-- Validity of an initial configuration `C` for Problem P2 with lower-bound requirements
`req i j` ($n_i(j)$). -/
def IsValidP2 {k p q : ℕ} (req : Fin q → Fin k → ℕ) (C : Config k p (Fin q)) : Prop :=
  (∀ j : Fin k, ∑ i : Fin q, req i j ≤ p) ∧
    ∀ i : Fin q, ∑ j : Fin k, req i j ≤ totalCount i C

/-- Goal predicate of Problem P2: every block `j` has `n_i(S_j) ≥ n_i(j)` for every colour `i`. -/
def SatisfiesP2 {k p q : ℕ} (req : Fin q → Fin k → ℕ) (C : Config k p (Fin q)) : Prop :=
  ∀ i : Fin q, ∀ j : Fin k, req i j ≤ blockCount i (C j)

/-- Validity of an initial configuration `C` for Problem P3 with target patterns `P`. -/
def IsValidP3 {k p q : ℕ} (P C : Config k p (Fin q)) : Prop :=
  ∀ i : Fin q, totalCount i C = totalCount i P

/-- Goal predicate of Problem P3: the configuration equals the target pattern `P`. -/
def SatisfiesP3 {k p q : ℕ} (P C : Config k p (Fin q)) : Prop :=
  C = P

theorem isValidP1_iff {k p q : ℕ} {req : Fin q → Fin k → ℕ} {C : Config k p (Fin q)} :
    IsValidP1 req C ↔
      (∀ j : Fin k, ∑ i : Fin q, req i j = p) ∧
        ∀ i : Fin q, totalCount i C = ∑ j : Fin k, req i j :=
  Iff.rfl

theorem satisfiesP1_iff {k p q : ℕ} {req : Fin q → Fin k → ℕ} {C : Config k p (Fin q)} :
    SatisfiesP1 req C ↔ ∀ i : Fin q, ∀ j : Fin k, blockCount i (C j) = req i j :=
  Iff.rfl

theorem isValidP2_iff {k p q : ℕ} {req : Fin q → Fin k → ℕ} {C : Config k p (Fin q)} :
    IsValidP2 req C ↔
      (∀ j : Fin k, ∑ i : Fin q, req i j ≤ p) ∧
        ∀ i : Fin q, ∑ j : Fin k, req i j ≤ totalCount i C :=
  Iff.rfl

theorem satisfiesP2_iff {k p q : ℕ} {req : Fin q → Fin k → ℕ} {C : Config k p (Fin q)} :
    SatisfiesP2 req C ↔ ∀ i : Fin q, ∀ j : Fin k, req i j ≤ blockCount i (C j) :=
  Iff.rfl

theorem isValidP3_iff {k p q : ℕ} {P C : Config k p (Fin q)} :
    IsValidP3 P C ↔ ∀ i : Fin q, totalCount i C = totalCount i P :=
  Iff.rfl

theorem satisfiesP3_iff {k p q : ℕ} {P C : Config k p (Fin q)} :
    SatisfiesP3 P C ↔ C = P :=
  Iff.rfl

/-! ### Order-preserving block sorting and window swap permutations -/

/-- Number of indices strictly before `r` satisfying `pred`. -/
def rankBefore {p : ℕ} (pred : Fin p → Bool) (r : Fin p) : ℕ :=
  (Finset.univ.filter fun s : Fin p ↦ pred s = true ∧ s < r).card

/-- Total number of indices in `Fin p` satisfying `pred`. -/
def countPred {p : ℕ} (pred : Fin p → Bool) : ℕ :=
  (Finset.univ.filter fun s : Fin p ↦ pred s = true).card

theorem rankBefore_eq_card {p : ℕ} (pred : Fin p → Bool) (r : Fin p) :
    rankBefore pred r = (Finset.univ.filter fun s : Fin p ↦ pred s = true ∧ s < r).card := by
  rfl

theorem countPred_eq_card {p : ℕ} (pred : Fin p → Bool) :
    countPred pred = (Finset.univ.filter fun s : Fin p ↦ pred s = true).card := by
  rfl

theorem rankBefore_lt_countPred {p : ℕ} (pred : Fin p → Bool) {r : Fin p}
    (hr : pred r = true) : rankBefore pred r < countPred pred := by
  unfold rankBefore countPred
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs.1
  · intro heq
    have hmem : r ∈ Finset.univ.filter (fun s : Fin p ↦ pred s = true) := by
      simp [hr]
    rw [← heq] at hmem
    simp at hmem

theorem rankBefore_strictMono_on_true {p : ℕ} (pred : Fin p → Bool)
    {r₁ r₂ : Fin p} (h₁ : pred r₁ = true) (hlt : r₁ < r₂) :
    rankBefore pred r₁ < rankBefore pred r₂ := by
  unfold rankBefore
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨hs.1, lt_trans hs.2 hlt⟩
  · intro heq
    have hmem : r₁ ∈ Finset.univ.filter (fun s : Fin p ↦ pred s = true ∧ s < r₂) := by
      simp [h₁, hlt]
    rw [← heq] at hmem
    simp at hmem

theorem countPred_add_countPred_not {p : ℕ} (pred : Fin p → Bool) :
    countPred pred + countPred (fun s ↦ !pred s) = p := by
  unfold countPred
  rw [← Finset.card_union_of_disjoint]
  · have huniv : (Finset.univ.filter fun s : Fin p ↦ pred s = true) ∪
        (Finset.univ.filter fun s : Fin p ↦ (!pred s) = true) = Finset.univ := by
      ext s
      cases h : pred s <;> simp [h]
    rw [huniv]
    simp
  · rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    rw [hs₁] at hs₂
    simp at hs₂

theorem countPred_le {p : ℕ} (pred : Fin p → Bool) : countPred pred ≤ p := by
  have := countPred_add_countPred_not pred
  omega

private def sortBlockFun {p : ℕ} (pred : Fin p → Bool) (r : Fin p) : Fin p :=
  if h : pred r = true then
    ⟨rankBefore pred r, lt_of_lt_of_le (rankBefore_lt_countPred pred h) (countPred_le pred)⟩
  else
    ⟨countPred pred + rankBefore (fun s ↦ !pred s) r, by
      have hnot : (!pred r) = true := by cases hp : pred r <;> simp_all
      have hlt := rankBefore_lt_countPred (fun s ↦ !pred s) hnot
      have hsum := countPred_add_countPred_not pred
      omega⟩

private theorem sortBlockFun_val_of_true {p : ℕ} (pred : Fin p → Bool) {r : Fin p}
    (hr : pred r = true) : (sortBlockFun pred r).val = rankBefore pred r := by
  simp [sortBlockFun, hr]

private theorem sortBlockFun_val_of_false {p : ℕ} (pred : Fin p → Bool) {r : Fin p}
    (hr : pred r ≠ true) :
    (sortBlockFun pred r).val = countPred pred + rankBefore (fun s ↦ !pred s) r := by
  simp [sortBlockFun, hr]

private theorem sortBlockFun_injective {p : ℕ} (pred : Fin p → Bool) :
    Function.Injective (sortBlockFun pred) := by
  intro r₁ r₂ heq
  have hval := congrArg Fin.val heq
  by_cases h₁ : pred r₁ = true <;> by_cases h₂ : pred r₂ = true
  · rw [sortBlockFun_val_of_true pred h₁, sortBlockFun_val_of_true pred h₂] at hval
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hval (ne_of_lt (rankBefore_strictMono_on_true pred h₁ hlt))
    · exact absurd hval (ne_of_gt (rankBefore_strictMono_on_true pred h₂ hgt))
  · rw [sortBlockFun_val_of_true pred h₁, sortBlockFun_val_of_false pred h₂] at hval
    have hlt := rankBefore_lt_countPred pred h₁
    omega
  · rw [sortBlockFun_val_of_false pred h₁, sortBlockFun_val_of_true pred h₂] at hval
    have hlt := rankBefore_lt_countPred pred h₂
    omega
  · rw [sortBlockFun_val_of_false pred h₁, sortBlockFun_val_of_false pred h₂] at hval
    have h1' : (!pred r₁) = true := by cases hp : pred r₁ <;> simp_all
    have h2' : (!pred r₂) = true := by cases hp : pred r₂ <;> simp_all
    have hrank : rankBefore (fun s ↦ !pred s) r₁ = rankBefore (fun s ↦ !pred s) r₂ := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hrank (ne_of_lt (rankBefore_strictMono_on_true (fun s ↦ !pred s) h1' hlt))
    · exact absurd hrank (ne_of_gt (rankBefore_strictMono_on_true (fun s ↦ !pred s) h2' hgt))

/-- Permutation of `Fin p` moving all `pred`-true elements before all `pred`-false elements
while preserving the relative order within each group. -/
noncomputable def sortBlockPerm {p : ℕ} (pred : Fin p → Bool) : Equiv.Perm (Fin p) :=
  Equiv.ofBijective (sortBlockFun pred)
    (Finite.injective_iff_bijective.mp (sortBlockFun_injective pred))

theorem sortBlockPerm_val_of_true {p : ℕ} (pred : Fin p → Bool) {r : Fin p}
    (hr : pred r = true) :
    (sortBlockPerm pred r).val = rankBefore pred r :=
  sortBlockFun_val_of_true pred hr

theorem sortBlockPerm_lt_of_true {p : ℕ} (pred : Fin p → Bool) {r : Fin p}
    (hr : pred r = true) :
    (sortBlockPerm pred r).val < countPred pred := by
  rw [sortBlockPerm_val_of_true pred hr]
  exact rankBefore_lt_countPred pred hr

theorem countPred_le_sortBlockPerm_of_false {p : ℕ} (pred : Fin p → Bool) {r : Fin p}
    (hr : pred r = false) :
    countPred pred ≤ (sortBlockPerm pred r).val := by
  have hne : pred r ≠ true := by simp [hr]
  change countPred pred ≤ (sortBlockFun pred r).val
  rw [sortBlockFun_val_of_false pred hne]
  omega

theorem sortBlockPerm_lt_iff {p : ℕ} (pred : Fin p → Bool) (r : Fin p) :
    (sortBlockPerm pred r).val < countPred pred ↔ pred r = true := by
  constructor
  · intro hlt
    by_contra hne
    have hf : pred r = false := by cases hp : pred r <;> simp_all
    have hge := countPred_le_sortBlockPerm_of_false pred hf
    omega
  · exact sortBlockPerm_lt_of_true pred

theorem sortBlockPerm_strictMono_on_true {p : ℕ} (pred : Fin p → Bool)
    {r₁ r₂ : Fin p} (h₁ : pred r₁ = true) (h₂ : pred r₂ = true) (hlt : r₁ < r₂) :
    sortBlockPerm pred r₁ < sortBlockPerm pred r₂ := by
  rw [Fin.lt_def, sortBlockPerm_val_of_true pred h₁, sortBlockPerm_val_of_true pred h₂]
  exact rankBefore_strictMono_on_true pred h₁ hlt

theorem countPred_eq_blueCount {p : ℕ} (S : Block p TwoColour) :
    countPred (fun r ↦ S r == TwoColour.blue) = blueCount S := by
  unfold countPred blueCount blockCount
  congr 1

private def swapWindowFun {p : ℕ} (b₀ t : ℕ) (hb : b₀ + t ≤ p) :
    Bool × Fin p → Bool × Fin p
  | (false, r) =>
      if h : b₀ ≤ r.val ∧ r.val < b₀ + t then
        (true, ⟨r.val - b₀, by omega⟩)
      else
        (false, r)
  | (true, r) =>
      if h : r.val < t then
        (false, ⟨b₀ + r.val, by omega⟩)
      else
        (true, r)

private theorem swapWindowFun_involutive {p : ℕ} (b₀ t : ℕ) (hb : b₀ + t ≤ p) :
    Function.Involutive (swapWindowFun b₀ t hb) := by
  intro ⟨side, r⟩
  cases side
  · by_cases h₁ : b₀ ≤ r.val ∧ r.val < b₀ + t
    · have hs1 : swapWindowFun b₀ t hb (false, r) = (true, ⟨r.val - b₀, by omega⟩) := by
        simp [swapWindowFun, h₁]
      rw [hs1]
      have h₂ : r.val - b₀ < t := by omega
      simp only [swapWindowFun, h₂, ↓reduceDIte, Prod.mk.injEq, true_and]
      ext
      dsimp only
      omega
    · have hs1 : swapWindowFun b₀ t hb (false, r) = (false, r) := by
        simp [swapWindowFun, h₁]
      rw [hs1, hs1]
  · by_cases h₁ : r.val < t
    · have hs1 : swapWindowFun b₀ t hb (true, r) = (false, ⟨b₀ + r.val, by omega⟩) := by
        simp [swapWindowFun, h₁]
      rw [hs1]
      have h₂ : b₀ ≤ b₀ + r.val ∧ b₀ + r.val < b₀ + t := ⟨by omega, by omega⟩
      simp only [swapWindowFun, h₂, ↓reduceDIte, Prod.mk.injEq, true_and]
      ext
      dsimp only
      omega
    · have hs1 : swapWindowFun b₀ t hb (true, r) = (true, r) := by
        simp [swapWindowFun, h₁]
      rw [hs1, hs1]

/-- Involution on a two-block window `Bool × Fin p` swapping `(false, b₀ + s)` with `(true, s)`
for `0 ≤ s < t` and fixing all other slots. -/
def swapWindowInvolution {p : ℕ} (b₀ t : ℕ) (hb : b₀ + t ≤ p) :
    Equiv.Perm (Bool × Fin p) :=
  (swapWindowFun_involutive b₀ t hb).toPerm _

@[simp]
theorem swapWindowInvolution_zero {p : ℕ} (b₀ : ℕ) (hb : b₀ + 0 ≤ p) :
    swapWindowInvolution b₀ 0 hb = 1 := by
  refine Equiv.ext fun ⟨side, r⟩ ↦ ?_
  cases side
  · simp [swapWindowInvolution, Function.Involutive.toPerm, swapWindowFun]
  · simp [swapWindowInvolution, Function.Involutive.toPerm, swapWindowFun]

theorem swapWindowInvolution_false_lt {p : ℕ} {b₀ t : ℕ} (hb : b₀ + t ≤ p)
    {r : Fin p} (hr : r.val < b₀) :
    swapWindowInvolution b₀ t hb (false, r) = (false, r) := by
  have hnot : ¬ (b₀ ≤ r.val ∧ r.val < b₀ + t) := by omega
  simp [swapWindowInvolution, Function.Involutive.toPerm, swapWindowFun, hnot]

theorem swapWindowInvolution_false_mem {p : ℕ} {b₀ t : ℕ} (hb : b₀ + t ≤ p)
    {r : Fin p} (h1 : b₀ ≤ r.val) (h2 : r.val < b₀ + t) :
    swapWindowInvolution b₀ t hb (false, r) = (true, ⟨r.val - b₀, by omega⟩) := by
  have hcond : b₀ ≤ r.val ∧ r.val < b₀ + t := ⟨h1, h2⟩
  simp [swapWindowInvolution, Function.Involutive.toPerm, swapWindowFun, hcond]

theorem swapWindowInvolution_false_ge {p : ℕ} {b₀ t : ℕ} (hb : b₀ + t ≤ p)
    {r : Fin p} (hr : b₀ + t ≤ r.val) :
    swapWindowInvolution b₀ t hb (false, r) = (false, r) := by
  have hnot : ¬ (b₀ ≤ r.val ∧ r.val < b₀ + t) := by omega
  simp [swapWindowInvolution, Function.Involutive.toPerm, swapWindowFun, hnot]

theorem swapWindowInvolution_true_lt {p : ℕ} {b₀ t : ℕ} (hb : b₀ + t ≤ p)
    {r : Fin p} (hr : r.val < t) :
    swapWindowInvolution b₀ t hb (true, r) = (false, ⟨b₀ + r.val, by omega⟩) := by
  simp [swapWindowInvolution, Function.Involutive.toPerm, swapWindowFun, hr]

theorem swapWindowInvolution_true_ge {p : ℕ} {b₀ t : ℕ} (hb : b₀ + t ≤ p)
    {r : Fin p} (hr : t ≤ r.val) :
    swapWindowInvolution b₀ t hb (true, r) = (true, r) := by
  have hnot : ¬ r.val < t := by omega
  simp [swapWindowInvolution, Function.Involutive.toPerm, swapWindowFun, hnot]

/-- Combine separate permutations on the left (`false`) and right (`true`) halves of a window. -/
def blockPairPerm {p : ℕ} (σL σR : Equiv.Perm (Fin p)) : Equiv.Perm (Bool × Fin p) where
  toFun
    | (false, r) => (false, σL r)
    | (true, r) => (true, σR r)
  invFun
    | (false, r) => (false, σL.symm r)
    | (true, r) => (true, σR.symm r)
  left_inv := by
    intro ⟨side, r⟩
    cases side <;> simp
  right_inv := by
    intro ⟨side, r⟩
    cases side <;> simp

@[simp]
theorem blockPairPerm_false {p : ℕ} (σL σR : Equiv.Perm (Fin p)) (r : Fin p) :
    blockPairPerm σL σR (false, r) = (false, σL r) := by rfl

@[simp]
theorem blockPairPerm_true {p : ℕ} (σL σR : Equiv.Perm (Fin p)) (r : Fin p) :
    blockPairPerm σL σR (true, r) = (true, σR r) := by rfl

@[simp]
theorem blockPairPerm_symm {p : ℕ} (σL σR : Equiv.Perm (Fin p)) :
    (blockPairPerm σL σR).symm = blockPairPerm σL.symm σR.symm := by rfl

@[simp]
theorem blockPairPerm_one {p : ℕ} :
    blockPairPerm (1 : Equiv.Perm (Fin p)) (1 : Equiv.Perm (Fin p)) = 1 := by
  refine Equiv.ext fun ⟨side, r⟩ ↦ ?_
  cases side <;> rfl

/-! ### Parallel disjoint window composition on the ring -/

/-- Whether block `j` is the left block of an active window `[S_j | S_{j+1}]` in round `r`. -/
def IsActiveLeft (k r : ℕ) (j : Fin k) : Prop :=
  relOffset r j < 2 * (k / 2) ∧ relOffset r j % 2 = 0

instance instDecidableIsActiveLeft (k r : ℕ) (j : Fin k) : Decidable (IsActiveLeft k r j) :=
  inferInstanceAs (Decidable (relOffset r j < 2 * (k / 2) ∧ relOffset r j % 2 = 0))

/-- Left block of the `m`-th active window in round `r` (for `m < k / 2`). -/
def windowLeft {k : ℕ} (r : ℕ) (m : Fin (k / 2)) : Fin k :=
  have hk : 0 < k := by have := m.isLt; omega
  shiftBlock ⟨r % k, Nat.mod_lt r hk⟩ (2 * m.val)

/-- Right block of the `m`-th active window in round `r` (for `m < k / 2`). -/
def windowRight {k : ℕ} (r : ℕ) (m : Fin (k / 2)) : Fin k :=
  nextBlock (windowLeft r m)

theorem isActiveLeft_iff {k r : ℕ} (j : Fin k) :
    IsActiveLeft k r j ↔ relOffset r j < 2 * (k / 2) ∧ relOffset r j % 2 = 0 := by rfl

theorem windowRight_eq_nextBlock {k : ℕ} (r : ℕ) (m : Fin (k / 2)) :
    windowRight r m = nextBlock (windowLeft r m) := by rfl

theorem prevBlock_windowRight {k : ℕ} (r : ℕ) (m : Fin (k / 2)) :
    prevBlock (windowRight r m) = windowLeft r m := by
  rw [windowRight_eq_nextBlock, prevBlock_nextBlock]

theorem relOffset_windowLeft {k : ℕ} (r : ℕ) (m : Fin (k / 2)) :
    relOffset r (windowLeft r m) = 2 * m.val := by
  have hk : 0 < k := by have := m.isLt; omega
  exact relOffset_shiftBlock r hk (by omega)

theorem relOffset_windowRight {k : ℕ} (r : ℕ) (m : Fin (k / 2)) :
    relOffset r (windowRight r m) = 2 * m.val + 1 := by
  have hk : 0 < k := by have := m.isLt; omega
  rw [windowRight, relOffset_nextBlock, relOffset_windowLeft]
  exact Nat.mod_eq_of_lt (by omega)

theorem isActiveLeft_windowLeft {k : ℕ} (r : ℕ) (m : Fin (k / 2)) :
    IsActiveLeft k r (windowLeft r m) := by
  refine ⟨?_, ?_⟩
  · rw [relOffset_windowLeft]; omega
  · rw [relOffset_windowLeft]; omega

theorem windowLeft_eq_of_relOffset {k : ℕ} (r : ℕ) {j : Fin k}
    (h : relOffset r j < 2 * (k / 2)) (heven : relOffset r j % 2 = 0) :
    windowLeft r ⟨relOffset r j / 2, by omega⟩ = j := by
  unfold windowLeft
  have hmul : 2 * (relOffset r j / 2) = relOffset r j := by omega
  rw [hmul]
  exact shiftBlock_relOffset r j

theorem windowRight_eq_of_relOffset {k : ℕ} (r : ℕ) {j : Fin k}
    (h : relOffset r j < 2 * (k / 2)) (hodd : relOffset r j % 2 = 1) :
    windowRight r ⟨relOffset r j / 2, by omega⟩ = j := by
  unfold windowRight windowLeft
  rw [nextBlock, shiftBlock_add]
  have hmul : 2 * (relOffset r j / 2) + 1 = relOffset r j := by omega
  rw [hmul]
  exact shiftBlock_relOffset r j

theorem windowLeft_prevBlock_eq_of_relOffset {k : ℕ} (r : ℕ) {j : Fin k}
    (h : relOffset r j < 2 * (k / 2)) (hodd : relOffset r j % 2 = 1) :
    windowLeft r ⟨relOffset r j / 2, by omega⟩ = prevBlock j := by
  have hR := windowRight_eq_of_relOffset r h hodd
  have hprev := congrArg prevBlock hR
  rw [windowRight, prevBlock_nextBlock] at hprev
  exact hprev

theorem windowLeft_rotate {k : ℕ} (r s : ℕ) (m : Fin (k / 2)) :
    shiftBlock (windowLeft (r + (k - s % k)) m) s = windowLeft r m := by
  have hk : 0 < k := by have := m.isLt; omega
  have hs : s % k < k := Nat.mod_lt s hk
  ext
  simp only [windowLeft, shiftBlock_add, shiftBlock_val]
  have h1 : ((r + (k - s % k)) % k + (2 * m.val + s)) % k =
      (r + (k - s % k) + (2 * m.val + s % k)) % k := by
    rw [Nat.mod_add_mod, ← Nat.add_assoc, ← Nat.add_assoc,
      ← Nat.add_mod_mod (r + (k - s % k) + 2 * m.val) s, Nat.add_assoc]
  have h2 : (r % k + 2 * m.val) % k = (r + 2 * m.val) % k := Nat.mod_add_mod _ _ _
  rw [h1, h2]
  have hsum : r + (k - s % k) + (2 * m.val + s % k) = r + 2 * m.val + k := by omega
  rw [hsum, Nat.add_mod_right]

theorem windowRight_rotate {k : ℕ} (r s : ℕ) (m : Fin (k / 2)) :
    shiftBlock (windowRight (r + (k - s % k)) m) s = windowRight r m := by
  rw [windowRight, windowRight, nextBlock, nextBlock, shiftBlock_add,
    Nat.add_comm 1 s, ← shiftBlock_add, windowLeft_rotate]

theorem isActiveLeft_iff_even_of_even {k : ℕ} (heven : Even k) (r : ℕ) (j : Fin k) :
    IsActiveLeft k r j ↔ relOffset r j % 2 = 0 := by
  obtain ⟨m, rfl⟩ := heven
  have hlt : relOffset r j < 2 * ((m + m) / 2) := by
    have := relOffset_lt r j; omega
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlt, h⟩⟩

theorem isActiveLeft_succ_iff_not_of_even {k : ℕ} (heven : Even k) (r : ℕ) (j : Fin k) :
    IsActiveLeft k (r + 1) j ↔ ¬ IsActiveLeft k r j := by
  rw [isActiveLeft_iff_even_of_even heven, isActiveLeft_iff_even_of_even heven,
    relOffset_succ_round]
  obtain ⟨m, rfl⟩ := heven
  have hlt := relOffset_lt r j
  by_cases h0 : relOffset r j = 0
  · rw [h0]
    have hlt' : 0 + (m + m) - 1 < m + m := by omega
    rw [Nat.mod_eq_of_lt hlt']
    omega
  · have h1 : relOffset r j + (m + m) - 1 = (relOffset r j - 1) + (m + m) := by omega
    have hlt' : relOffset r j - 1 < m + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
    omega

theorem isActiveLeft_prev_iff_not_of_even {k : ℕ} (heven : Even k) (r : ℕ) (j : Fin k) :
    IsActiveLeft k r (prevBlock j) ↔ ¬ IsActiveLeft k r j := by
  rw [isActiveLeft_iff_even_of_even heven, isActiveLeft_iff_even_of_even heven]
  have hnext := relOffset_nextBlock r (prevBlock j)
  rw [nextBlock_prevBlock] at hnext
  obtain ⟨m, rfl⟩ := heven
  have hlt := relOffset_lt r (prevBlock j)
  rw [hnext]
  by_cases hlast : relOffset r (prevBlock j) + 1 < m + m
  · rw [Nat.mod_eq_of_lt hlast]; omega
  · have heq : relOffset r (prevBlock j) + 1 = m + m := by omega
    rw [heq, Nat.mod_self]; omega

theorem exists_isActiveLeft_within_three {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (j : Fin k) :
    IsActiveLeft k r j ∨ IsActiveLeft k (r + 1) j ∨ IsActiveLeft k (r + 2) j := by
  unfold IsActiveLeft
  have hlt := relOffset_lt r j
  by_cases h1 : relOffset r j < 2 * (k / 2) ∧ relOffset r j % 2 = 0
  · exact Or.inl h1
  · by_cases hodd : relOffset r j % 2 = 1
    · right; left
      rw [relOffset_succ_round]
      have hsub : relOffset r j + k - 1 = (relOffset r j - 1) + k := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · right; right
      have hlast : relOffset r j = k - 1 ∧ k % 2 = 1 := by omega
      have hr1 : relOffset (r + 1) j = k - 2 := by
        rw [relOffset_succ_round, hlast.1]
        have : k - 1 + k - 1 = (k - 2) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hr2 : relOffset (r + 2) j = k - 3 := by
        rw [show r + 2 = (r + 1) + 1 from rfl, relOffset_succ_round, hr1]
        have : k - 2 + k - 1 = (k - 3) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hr2]
      omega

private def roundPermFun {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (pos : Fin k × Fin p) :
    Fin k × Fin p :=
  let off := relOffset r pos.1
  if h : off < 2 * (k / 2) then
    let m : Fin (k / 2) := ⟨off / 2, by omega⟩
    let side : Bool := off % 2 == 1
    let res := wPerm m (side, pos.2)
    (if res.1 then windowRight r m else windowLeft r m, res.2)
  else
    pos

private theorem roundPermFun_windowLeft {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (m : Fin (k / 2)) (s : Fin p) :
    roundPermFun r wPerm (windowLeft r m, s) =
      let res := wPerm m (false, s)
      (if res.1 then windowRight r m else windowLeft r m, res.2) := by
  unfold roundPermFun
  have hoff : relOffset r (windowLeft r m) = 2 * m.val := relOffset_windowLeft r m
  have hlt : relOffset r (windowLeft r m) < 2 * (k / 2) := by rw [hoff]; omega
  have hdiv : (⟨relOffset r (windowLeft r m) / 2, by omega⟩ : Fin (k / 2)) = m := by
    apply Fin.ext
    dsimp only
    rw [hoff]
    omega
  have hmod : (relOffset r (windowLeft r m) % 2 == 1) = false := by rw [hoff]; simp
  simp only [hlt, ↓reduceDIte, hdiv, hmod]

private theorem roundPermFun_windowRight {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (m : Fin (k / 2)) (s : Fin p) :
    roundPermFun r wPerm (windowRight r m, s) =
      let res := wPerm m (true, s)
      (if res.1 then windowRight r m else windowLeft r m, res.2) := by
  unfold roundPermFun
  have hoff : relOffset r (windowRight r m) = 2 * m.val + 1 := relOffset_windowRight r m
  have hlt : relOffset r (windowRight r m) < 2 * (k / 2) := by rw [hoff]; omega
  have hdiv : (⟨relOffset r (windowRight r m) / 2, by omega⟩ : Fin (k / 2)) = m := by
    apply Fin.ext
    dsimp only
    rw [hoff]
    omega
  have hmod : (relOffset r (windowRight r m) % 2 == 1) = true := by rw [hoff]; simp
  simp only [hlt, ↓reduceDIte, hdiv, hmod]

private theorem roundPermFun_left_inv {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (pos : Fin k × Fin p) :
    roundPermFun r (fun m ↦ (wPerm m).symm) (roundPermFun r wPerm pos) = pos := by
  by_cases h : relOffset r pos.1 < 2 * (k / 2)
  · set m : Fin (k / 2) := ⟨relOffset r pos.1 / 2, by omega⟩
    by_cases heven : relOffset r pos.1 % 2 = 0
    · have hpos : pos = (windowLeft r m, pos.2) :=
        Prod.ext (windowLeft_eq_of_relOffset r h heven).symm rfl
      rw [hpos, roundPermFun_windowLeft]
      rcases hres : wPerm m (false, pos.2) with ⟨b, s'⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, roundPermFun_windowLeft]
        have hback : (wPerm m).symm (false, s') = (false, pos.2) := by
          rw [← hres, Equiv.symm_apply_apply]
        simp [hback]
      · simp only [↓reduceIte, roundPermFun_windowRight]
        have hback : (wPerm m).symm (true, s') = (false, pos.2) := by
          rw [← hres, Equiv.symm_apply_apply]
        simp [hback]
    · have hodd : relOffset r pos.1 % 2 = 1 := by omega
      have hpos : pos = (windowRight r m, pos.2) :=
        Prod.ext (windowRight_eq_of_relOffset r h hodd).symm rfl
      rw [hpos, roundPermFun_windowRight]
      rcases hres : wPerm m (true, pos.2) with ⟨b, s'⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, roundPermFun_windowLeft]
        have hback : (wPerm m).symm (false, s') = (true, pos.2) := by
          rw [← hres, Equiv.symm_apply_apply]
        simp [hback]
      · simp only [↓reduceIte, roundPermFun_windowRight]
        have hback : (wPerm m).symm (true, s') = (true, pos.2) := by
          rw [← hres, Equiv.symm_apply_apply]
        simp [hback]
  · simp [roundPermFun, h]

/-- Compose `k / 2` disjoint window permutations in parallel for round `r` into a single
collision-free ring permutation `Equiv.Perm (Fin k × Fin p)`. -/
def roundPerm {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) : Equiv.Perm (Fin k × Fin p) where
  toFun := roundPermFun r wPerm
  invFun := roundPermFun r (fun m ↦ (wPerm m).symm)
  left_inv := roundPermFun_left_inv r wPerm
  right_inv := by
    intro pos
    have h := roundPermFun_left_inv r (fun m ↦ (wPerm m).symm) pos
    simpa only [Equiv.symm_symm] using h

theorem roundPerm_isLocalMove {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) :
    IsLocalMove (roundPerm r wPerm) := by
  intro pos
  change AdjacentOrSame pos.1 (roundPermFun r wPerm pos).1
  unfold roundPermFun
  dsimp only
  split_ifs with h hside
  · by_cases heven : relOffset r pos.1 % 2 = 0
    · have hL := windowLeft_eq_of_relOffset r h heven
      rw [windowRight, hL]
      exact adjacentOrSame_next pos.1
    · have hodd : relOffset r pos.1 % 2 = 1 := by omega
      rw [windowRight_eq_of_relOffset r h hodd]
      exact adjacentOrSame_refl pos.1
  · by_cases heven : relOffset r pos.1 % 2 = 0
    · rw [windowLeft_eq_of_relOffset r h heven]
      exact adjacentOrSame_refl pos.1
    · have hodd : relOffset r pos.1 % 2 = 1 := by omega
      rw [windowLeft_prevBlock_eq_of_relOffset r h hodd]
      exact adjacentOrSame_prev pos.1
  · exact adjacentOrSame_refl pos.1

theorem roundPerm_windowLeft {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (m : Fin (k / 2)) (s : Fin p) :
    roundPerm r wPerm (windowLeft r m, s) =
      let res := wPerm m (false, s)
      (if res.1 then windowRight r m else windowLeft r m, res.2) :=
  roundPermFun_windowLeft r wPerm m s

theorem roundPerm_windowRight {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (m : Fin (k / 2)) (s : Fin p) :
    roundPerm r wPerm (windowRight r m, s) =
      let res := wPerm m (true, s)
      (if res.1 then windowRight r m else windowLeft r m, res.2) :=
  roundPermFun_windowRight r wPerm m s

theorem roundPerm_symm_windowLeft {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (m : Fin (k / 2)) (s : Fin p) :
    (roundPerm r wPerm).symm (windowLeft r m, s) =
      let res := (wPerm m).symm (false, s)
      (if res.1 then windowRight r m else windowLeft r m, res.2) :=
  roundPermFun_windowLeft r (fun m ↦ (wPerm m).symm) m s

theorem roundPerm_symm_windowRight {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (m : Fin (k / 2)) (s : Fin p) :
    (roundPerm r wPerm).symm (windowRight r m, s) =
      let res := (wPerm m).symm (true, s)
      (if res.1 then windowRight r m else windowLeft r m, res.2) :=
  roundPermFun_windowRight r (fun m ↦ (wPerm m).symm) m s

theorem roundPerm_outside {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) {j : Fin k}
    (hj : ¬ relOffset r j < 2 * (k / 2)) (s : Fin p) :
    roundPerm r wPerm (j, s) = (j, s) := by
  change roundPermFun r wPerm (j, s) = _
  simp [roundPermFun, hj]

theorem roundPerm_symm_outside {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) {j : Fin k}
    (hj : ¬ relOffset r j < 2 * (k / 2)) (s : Fin p) :
    (roundPerm r wPerm).symm (j, s) = (j, s) := by
  change roundPermFun r (fun m ↦ (wPerm m).symm) (j, s) = _
  simp [roundPermFun, hj]

theorem roundPerm_eq_one_of_all_one {k p : ℕ} (r : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p))
    (h : ∀ m, wPerm m = 1) :
    roundPerm r wPerm = 1 := by
  refine Equiv.ext fun ⟨j, s⟩ ↦ ?_
  change roundPermFun r wPerm (j, s) = (j, s)
  by_cases hlt : relOffset r j < 2 * (k / 2)
  · set m : Fin (k / 2) := ⟨relOffset r j / 2, by omega⟩
    by_cases heven : relOffset r j % 2 = 0
    · have hj : j = windowLeft r m := (windowLeft_eq_of_relOffset r hlt heven).symm
      rw [hj, roundPermFun_windowLeft, h]
      rfl
    · have hodd : relOffset r j % 2 = 1 := by omega
      have hj : j = windowRight r m := (windowRight_eq_of_relOffset r hlt hodd).symm
      rw [hj, roundPermFun_windowRight, h]
      rfl
  · simp [roundPermFun, hlt]

theorem applyPerm_roundPerm_rotate {k p : ℕ} {α : Type*} (r s : ℕ)
    (wPerm : Fin (k / 2) → Equiv.Perm (Bool × Fin p)) (C : Config k p α) :
    rotateConfig s (applyPerm (roundPerm r wPerm) C) =
      applyPerm (roundPerm (r + (k - s % k)) wPerm) (rotateConfig s C) := by
  funext j pos
  rw [rotateConfig_apply, applyPerm_apply, applyPerm_apply]
  have hoff : relOffset (r + (k - s % k)) j = relOffset r (shiftBlock j s) :=
    relOffset_rotate r s j
  by_cases hlt : relOffset (r + (k - s % k)) j < 2 * (k / 2)
  · set m : Fin (k / 2) := ⟨relOffset (r + (k - s % k)) j / 2, by omega⟩
    by_cases heven : relOffset (r + (k - s % k)) j % 2 = 0
    · have hj : j = windowLeft (r + (k - s % k)) m :=
        (windowLeft_eq_of_relOffset _ hlt heven).symm
      have hj' : shiftBlock j s = windowLeft r m := by
        rw [hj, windowLeft_rotate]
      rw [hj', roundPerm_symm_windowLeft, hj, roundPerm_symm_windowLeft]
      rcases (wPerm m).symm (false, pos) with ⟨b, pos'⟩
      cases b
      · simp [rotateConfig_apply, windowLeft_rotate]
      · simp [rotateConfig_apply, windowRight_rotate]
    · have hodd : relOffset (r + (k - s % k)) j % 2 = 1 := by omega
      have hj : j = windowRight (r + (k - s % k)) m :=
        (windowRight_eq_of_relOffset _ hlt hodd).symm
      have hj' : shiftBlock j s = windowRight r m := by
        rw [hj, windowRight_rotate]
      rw [hj', roundPerm_symm_windowRight, hj, roundPerm_symm_windowRight]
      rcases (wPerm m).symm (true, pos) with ⟨b, pos'⟩
      cases b
      · simp [rotateConfig_apply, windowLeft_rotate]
      · simp [rotateConfig_apply, windowRight_rotate]
  · have hlt' : ¬ relOffset r (shiftBlock j s) < 2 * (k / 2) := by rwa [← hoff]
    rw [roundPerm_symm_outside r wPerm hlt', roundPerm_symm_outside _ wPerm hlt]
    rfl

end Papers.arxiv_1905_08856
