module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Christophe Picouleau, "On
   graceful difference labelings of disjoint unions of circuits", arXiv:1908.11300,
   https://arxiv.org/abs/1908.11300v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_11300.Defs

/-!
# Triangle Flipping and Paired-Triangle Conflict Resolution

This module formalizes the triangle-flip operation and the paired-triangle conflict-resolution
argument from Lemma 7 of Hertz and Picouleau (2019) (`Gracefull2019.tex`, lines 448–535):
1. Flipping a directed 3-cycle `(x, y, z)` exchanges the labels of `y` and `z`, negating the
   multiset of its three arc difference labels while preserving all vertex labels and arc
   magnitudes (`flipTriangle`, `applyTriangleFlips`).
2. Given pairs `\pi_i` (`2 ≤ i ≤ N`) of directed triangles whose small, medium, and big
   difference labels satisfy the linear progression of Tables 2, 4, 6, and 8 of
   `Gracefull2019.tex`, there is a boolean selection `pairFlip : ℕ → Bool` of pairs to flip
   such that no big difference label in `\pi_i` (`2 ≤ i ≤ N`) collides with any medium
   difference label in `\pi_j` (`2 ≤ j ≤ N`) (`exists_pairFlip_no_conflict`).

## Main declarations

- `Papers.arxiv_1908_11300.flipTriangle`, `Papers.arxiv_1908_11300.applyTriangleFlips`
- `Papers.arxiv_1908_11300.applyTriangleFlips_bijOn`
- `Papers.arxiv_1908_11300.applyTriangleFlips_diffLabel`
- `Papers.arxiv_1908_11300.pairSmall`, `Papers.arxiv_1908_11300.pairMed`,
  `Papers.arxiv_1908_11300.pairBig`
- `Papers.arxiv_1908_11300.exists_pairFlip_no_conflict`

## Source correspondence

- `Gracefull2019.tex`:
  - Triangle flip operation (lines 464–466): `flipTriangle`, `applyTriangleFlips`,
    `applyTriangleFlips_bijOn`, `applyTriangleFlips_diffLabel`.
  - Paired-triangle properties (a)–(g), conflict sets `J` and `J'`, and threshold `2θ/9`
    conflict resolution (lines 448–531): `exists_pairFlip_no_conflict`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1908_11300

open Function

section TriangleFlip

/-- Flip a vertex labeling on a single directed 3-cycle by exchanging vertices `1` and `2`. -/
def flipTriangle (g : Fin 3 → ℤ) (a : Fin 3) : ℤ :=
  match a with
  | 0 => g 0
  | 1 => g 2
  | 2 => g 1

/-- Definitional unfolding of `flipTriangle`. -/
lemma flipTriangle_def (g : Fin 3 → ℤ) (a : Fin 3) :
    flipTriangle g a = match a with | 0 => g 0 | 1 => g 2 | 2 => g 1 := rfl

/-- Outgoing arc difference label on a directed 3-cycle `0 → 1 → 2 → 0`. -/
def triArcDiff (g : Fin 3 → ℤ) (a : Fin 3) : ℤ :=
  match a with
  | 0 => g 1 - g 0
  | 1 => g 2 - g 1
  | 2 => g 0 - g 2

/-- Definitional unfolding of `triArcDiff`. -/
lemma triArcDiff_def (g : Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff g a = match a with | 0 => g 1 - g 0 | 1 => g 2 - g 1 | 2 => g 0 - g 2 := rfl

/-- Bound on `|triArcDiff g a|` from an arc-magnitude bound on `Digraph.directedCycle 3`. -/
theorem fin3_outgoing_triArcDiff_abs_le {g : Fin 3 → ℤ} {M : ℤ}
    (hmax : ∀ a b : Fin 3, (Digraph.directedCycle 3).Adj a b → arcMagnitude g a b ≤ M)
    (a : Fin 3) : |triArcDiff g a| ≤ M := by
  let c : Fin 3 := match a with | 0 => 1 | 1 => 2 | 2 => 0
  have hadj : (Digraph.directedCycle 3).Adj a c := by
    fin_cases a <;> rw [Digraph.directedCycle_adj] <;> decide
  have hm := hmax a c hadj
  rw [arcMagnitude_apply] at hm
  fin_cases a <;> dsimp [triArcDiff, c] at hm ⊢ <;> exact hm

/-- Flipping a triangle negates and permutes its three arc difference labels (`0 ↔ 2`, `1 ↔ 1`). -/
theorem triArcDiff_flipTriangle (g : Fin 3 → ℤ) (a : Fin 3) :
    triArcDiff (flipTriangle g) a =
      -triArcDiff g (match a with | 0 => 2 | 1 => 1 | 2 => 0) := by
  fin_cases a <;> dsimp [triArcDiff, flipTriangle] <;> omega

/-- Apply a boolean flip mask `flip : ι → Bool` to a vertex labeling `f : ι × Fin 3 → ℤ` on
`Digraph.disjointCopies ι (Digraph.directedCycle 3)`. -/
def applyTriangleFlips {ι : Type*} (flip : ι → Bool) (f : ι × Fin 3 → ℤ)
    (p : ι × Fin 3) : ℤ :=
  if flip p.1 then flipTriangle (fun a ↦ f (p.1, a)) p.2 else f p

/-- Definitional unfolding of `applyTriangleFlips`. -/
lemma applyTriangleFlips_def {ι : Type*} (flip : ι → Bool) (f : ι × Fin 3 → ℤ)
    (p : ι × Fin 3) :
    applyTriangleFlips flip f p =
      if flip p.1 then flipTriangle (fun a ↦ f (p.1, a)) p.2 else f p := rfl

private def flipVertexPerm {ι : Type*} (flip : ι → Bool) : (ι × Fin 3) ≃ (ι × Fin 3) where
  toFun p := (p.1, if flip p.1 then (match p.2 with | 0 => 0 | 1 => 2 | 2 => 1) else p.2)
  invFun p := (p.1, if flip p.1 then (match p.2 with | 0 => 0 | 1 => 2 | 2 => 1) else p.2)
  left_inv p := by
    rcases p with ⟨i, a⟩
    dsimp only
    split_ifs <;> fin_cases a <;> rfl
  right_inv p := by
    rcases p with ⟨i, a⟩
    dsimp only
    split_ifs <;> fin_cases a <;> rfl

private theorem applyTriangleFlips_eq_comp {ι : Type*} (flip : ι → Bool) (f : ι × Fin 3 → ℤ) :
    applyTriangleFlips flip f = f ∘ flipVertexPerm flip := by
  ext ⟨i, a⟩
  dsimp [applyTriangleFlips, flipVertexPerm, flipTriangle]
  split_ifs <;> fin_cases a <;> rfl

/-- Applying any triangle flip mask preserves bijectivity onto `[1, |V|]`. -/
theorem applyTriangleFlips_bijOn {ι : Type*} [Fintype ι] (flip : ι → Bool)
    {f : ι × Fin 3 → ℤ}
    (hbij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (ι × Fin 3) : ℤ))) :
    Set.BijOn (applyTriangleFlips flip f) Set.univ
      (Set.Icc 1 (Fintype.card (ι × Fin 3) : ℤ)) := by
  rw [applyTriangleFlips_eq_comp]
  exact hbij.comp (flipVertexPerm flip).bijective.bijOn_univ

private theorem fin3_cycle_adj_cases {a b : Fin 3} (h : (Digraph.directedCycle 3).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  rw [Digraph.directedCycle_adj] at h
  fin_cases a <;> fin_cases b <;> simp at h ⊢

/-- Difference label on an arc `(i, a) → (j, b)` of `Digraph.disjointCopies ι (directedCycle 3)`
under `applyTriangleFlips flip f`. -/
theorem applyTriangleFlips_diffLabel {ι : Type*} (flip : ι → Bool) (f : ι × Fin 3 → ℤ)
    {p q : ι × Fin 3}
    (hadj : (Digraph.disjointCopies ι (Digraph.directedCycle 3)).Adj p q) :
    diffLabel (applyTriangleFlips flip f) p q =
      if flip p.1 then
        -triArcDiff (fun c ↦ f (p.1, c)) (match p.2 with | 0 => 2 | 1 => 1 | 2 => 0)
      else
        triArcDiff (fun c ↦ f (p.1, c)) p.2 := by
  rw [Digraph.disjointCopies_adj] at hadj
  rcases hadj with ⟨hi, hcyc⟩
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  dsimp only at hi
  subst hi
  rcases fin3_cycle_adj_cases hcyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [diffLabel_apply, applyTriangleFlips_def, flipTriangle_def, triArcDiff_def] <;>
    split_ifs <;> omega

/-- Every arc under `applyTriangleFlips flip f` has the same magnitude as some arc of `f` in the
same triangle. -/
theorem applyTriangleFlips_arcMagnitude_eq {ι : Type*} (flip : ι → Bool) (f : ι × Fin 3 → ℤ)
    {p q : ι × Fin 3}
    (hadj : (Digraph.disjointCopies ι (Digraph.directedCycle 3)).Adj p q) :
    ∃ a' b' : Fin 3, (Digraph.directedCycle 3).Adj a' b' ∧
      arcMagnitude (applyTriangleFlips flip f) p q =
        arcMagnitude f (p.1, a') (p.1, b') := by
  rw [arcMagnitude_apply, ← diffLabel_apply, applyTriangleFlips_diffLabel flip f hadj]
  rw [Digraph.disjointCopies_adj] at hadj
  rcases hadj with ⟨hi, hcyc⟩
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  dsimp only at hi
  subst hi
  rcases fin3_cycle_adj_cases hcyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · split_ifs
    · refine ⟨2, 0, by rw [Digraph.directedCycle_adj]; decide, ?_⟩
      simp only [triArcDiff_def, arcMagnitude_apply, abs_neg]
    · refine ⟨0, 1, by rw [Digraph.directedCycle_adj]; decide, ?_⟩
      simp only [triArcDiff_def, arcMagnitude_apply]
  · split_ifs
    · refine ⟨1, 2, by rw [Digraph.directedCycle_adj]; decide, ?_⟩
      simp only [triArcDiff_def, arcMagnitude_apply, abs_neg]
    · refine ⟨1, 2, by rw [Digraph.directedCycle_adj]; decide, ?_⟩
      simp only [triArcDiff_def, arcMagnitude_apply]
  · split_ifs
    · refine ⟨0, 1, by rw [Digraph.directedCycle_adj]; decide, ?_⟩
      simp only [triArcDiff_def, arcMagnitude_apply, abs_neg]
    · refine ⟨2, 0, by rw [Digraph.directedCycle_adj]; decide, ?_⟩
      simp only [triArcDiff_def, arcMagnitude_apply]

end TriangleFlip

section PairedConflictResolution

/-- Small difference label `s_i^side` (`side = false` for triangle 1, `true` for triangle 2) of
pair `\pi_i` (`2 ≤ i ≤ N`) parameterized by `(S₀, B₀)`. -/
def pairSmall (S₀ : ℕ) (i : ℕ) (side : Bool) : ℤ :=
  if side then (S₀ : ℤ) - (i : ℤ) else -((S₀ : ℤ) - (i : ℤ))

/-- Definitional unfolding of `pairSmall`. -/
lemma pairSmall_def (S₀ : ℕ) (i : ℕ) (side : Bool) :
    pairSmall S₀ i side = if side then (S₀ : ℤ) - (i : ℤ) else -((S₀ : ℤ) - (i : ℤ)) := rfl

/-- Medium difference label `m_i^side` of pair `\pi_i` (`2 ≤ i ≤ N`). -/
def pairMed (S₀ B₀ : ℕ) (i : ℕ) (side : Bool) : ℤ :=
  if side then (B₀ : ℤ) - (S₀ : ℤ) - 3 * (i : ℤ) - 2
  else -((B₀ : ℤ) - (S₀ : ℤ) - 3 * (i : ℤ))

/-- Definitional unfolding of `pairMed`. -/
lemma pairMed_def (S₀ B₀ : ℕ) (i : ℕ) (side : Bool) :
    pairMed S₀ B₀ i side =
      if side then (B₀ : ℤ) - (S₀ : ℤ) - 3 * (i : ℤ) - 2
      else -((B₀ : ℤ) - (S₀ : ℤ) - 3 * (i : ℤ)) := rfl

/-- Big difference label `b_i^side` of pair `\pi_i` (`2 ≤ i ≤ N`). -/
def pairBig (B₀ : ℕ) (i : ℕ) (side : Bool) : ℤ :=
  if side then -((B₀ : ℤ) - 4 * (i : ℤ) - 2) else (B₀ : ℤ) - 4 * (i : ℤ)

/-- Definitional unfolding of `pairBig`. -/
lemma pairBig_def (B₀ : ℕ) (i : ℕ) (side : Bool) :
    pairBig B₀ i side =
      if side then -((B₀ : ℤ) - 4 * (i : ℤ) - 2) else (B₀ : ℤ) - 4 * (i : ℤ) := rfl

/-- Signed small difference label after flipping `\pi_i` iff `flipped = true`. -/
def signedPairSmall (S₀ : ℕ) (i : ℕ) (side flipped : Bool) : ℤ :=
  if flipped then -pairSmall S₀ i side else pairSmall S₀ i side

/-- Definitional unfolding of `signedPairSmall`. -/
lemma signedPairSmall_def (S₀ : ℕ) (i : ℕ) (side flipped : Bool) :
    signedPairSmall S₀ i side flipped =
      if flipped then -pairSmall S₀ i side else pairSmall S₀ i side := rfl

/-- Signed medium difference label after flipping `\pi_i` iff `flipped = true`. -/
def signedPairMed (S₀ B₀ : ℕ) (i : ℕ) (side flipped : Bool) : ℤ :=
  if flipped then -pairMed S₀ B₀ i side else pairMed S₀ B₀ i side

/-- Definitional unfolding of `signedPairMed`. -/
lemma signedPairMed_def (S₀ B₀ : ℕ) (i : ℕ) (side flipped : Bool) :
    signedPairMed S₀ B₀ i side flipped =
      if flipped then -pairMed S₀ B₀ i side else pairMed S₀ B₀ i side := rfl

/-- Signed big difference label after flipping `\pi_i` iff `flipped = true`. -/
def signedPairBig (B₀ : ℕ) (i : ℕ) (side flipped : Bool) : ℤ :=
  if flipped then -pairBig B₀ i side else pairBig B₀ i side

/-- Definitional unfolding of `signedPairBig`. -/
lemma signedPairBig_def (B₀ : ℕ) (i : ℕ) (side flipped : Bool) :
    signedPairBig B₀ i side flipped =
      if flipped then -pairBig B₀ i side else pairBig B₀ i side := rfl

/-- Conflict relation between triangle pair `\pi_i` and `\pi_j`: returns `some true` for an
opposite-sign collision, `some false` for a same-sign collision, and `none` otherwise. -/
def pairEdgeRel (S₀ i j : ℕ) : Option Bool :=
  if 4 * i = S₀ + 3 * j + 2 ∨ 4 * i + 2 = S₀ + 3 * j then some true
  else if 4 * i = S₀ + 3 * j then some false
  else none

/-- Definitional unfolding of `pairEdgeRel`. -/
lemma pairEdgeRel_def (S₀ i j : ℕ) :
    pairEdgeRel S₀ i j =
      if 4 * i = S₀ + 3 * j + 2 ∨ 4 * i + 2 = S₀ + 3 * j then some true
      else if 4 * i = S₀ + 3 * j then some false
      else none := rfl

private theorem pairEdgeRel_unique {S₀ i j₁ j₂ : ℕ} {r₁ r₂ : Bool}
    (h₁ : pairEdgeRel S₀ i j₁ = some r₁) (h₂ : pairEdgeRel S₀ i j₂ = some r₂) :
    j₁ = j₂ := by
  dsimp [pairEdgeRel] at h₁ h₂
  split_ifs at h₁ h₂ <;> omega

/-- Bounded recursive search for the unique parent pair `\pi_j` (`2 ≤ j ≤ bound`) conflicting with
pair `\pi_i`. -/
def findPairParentAux (S₀ i : ℕ) : ℕ → Option (ℕ × Bool)
  | 0 => none
  | m + 1 =>
    if 2 ≤ m + 1 then
      match pairEdgeRel S₀ i (m + 1) with
      | some rel => some (m + 1, rel)
      | none => findPairParentAux S₀ i m
    else
      none

/-- Base equation `findPairParentAux S₀ i 0 = none`. -/
@[simp] lemma findPairParentAux_zero (S₀ i : ℕ) : findPairParentAux S₀ i 0 = none := rfl

/-- Step equation for `findPairParentAux` at `m + 1`. -/
lemma findPairParentAux_succ (S₀ i m : ℕ) :
    findPairParentAux S₀ i (m + 1) =
      if 2 ≤ m + 1 then
        match pairEdgeRel S₀ i (m + 1) with
        | some rel => some (m + 1, rel)
        | none => findPairParentAux S₀ i m
      else
        none := rfl

private theorem findPairParentAux_eq_some_of_rel {S₀ i j : ℕ} {rel : Bool}
    (hj2 : 2 ≤ j) (hrel : pairEdgeRel S₀ i j = some rel) :
    ∀ m, j ≤ m → findPairParentAux S₀ i m = some (j, rel)
  | 0, hjm => by omega
  | m + 1, hjm => by
    dsimp [findPairParentAux]
    split_ifs with hm2
    · by_cases hjeq : j = m + 1
      · subst hjeq; rw [hrel]
      · have hnone : pairEdgeRel S₀ i (m + 1) = none := by
          cases hopt : pairEdgeRel S₀ i (m + 1) with
          | none => rfl
          | some r' => exact absurd (pairEdgeRel_unique hrel hopt) hjeq
        rw [hnone]
        exact findPairParentAux_eq_some_of_rel hj2 hrel m (by omega)
    · omega

/-- Forest 2-coloring `pairFlip S₀ i` on `{2, …, N}`: since each `i ≥ 2` has at most one
lower neighbor `2 ≤ j < i` with `4 * i - 3 * j ∈ {S₀ - 2, S₀, S₀ + 2}`, walking down the unique
parent edge assigns flip bits `pairFlip S₀ i = xor (pairFlip S₀ j) true` on same-sign conflicts
(`4 * i = S₀ + 3 * j ± 2`) and `pairFlip S₀ i = pairFlip S₀ j` on opposite-sign potential
collisions (`4 * i = S₀ + 3 * j`). -/
def pairFlip (S₀ : ℕ) : ℕ → Bool
  | 0 => false
  | 1 => false
  | i + 2 =>
    match findPairParentAux S₀ (i + 2) (i + 1) with
    | none => false
    | some (j, rel) =>
      if _hj : j < i + 2 then
        Bool.xor (pairFlip S₀ j) rel
      else
        false

/-- Unfolding equation for `pairFlip` on indices `i + 2`. -/
lemma pairFlip_add_two (S₀ i : ℕ) :
    pairFlip S₀ (i + 2) =
      match findPairParentAux S₀ (i + 2) (i + 1) with
      | none => false
      | some (j, rel) => if _hj : j < i + 2 then Bool.xor (pairFlip S₀ j) rel else false := by
  rw [pairFlip]

private theorem findPairParentAux_some_imp {S₀ k b j : ℕ} {rel : Bool}
    (h : findPairParentAux S₀ k b = some (j, rel)) :
    2 ≤ j ∧ pairEdgeRel S₀ k j = some rel := by
  induction b with
  | zero => simp [findPairParentAux] at h
  | succ b ih =>
    dsimp [findPairParentAux] at h
    split_ifs at h with hb2
    cases hrel : pairEdgeRel S₀ k (b + 1) with
    | some r =>
      rw [hrel] at h; injection h with hp; injection hp with hj hr
      subst hj; subst hr; exact ⟨hb2, hrel⟩
    | none => rw [hrel] at h; exact ih h

private theorem findPairParentAux_eq_some_of_le {S₀ k j b : ℕ} {rel : Bool}
    (hj2 : 2 ≤ j) (hjb : j ≤ b) (hrel : pairEdgeRel S₀ k j = some rel)
    (huniq : ∀ j', 2 ≤ j' → j' ≤ b → pairEdgeRel S₀ k j' ≠ none → j' = j) :
    findPairParentAux S₀ k b = some (j, rel) := by
  induction b with
  | zero => omega
  | succ b ih =>
    dsimp [findPairParentAux]
    split_ifs with hb2
    · by_cases hjb1 : b + 1 = j
      · subst hjb1; rw [hrel]
      · have hnone : pairEdgeRel S₀ k (b + 1) = none := by
          by_contra hne
          exact hjb1 (huniq (b + 1) hb2 le_rfl hne)
        rw [hnone]
        exact ih (by omega) (fun j' hj'2 hj'b hne' ↦ huniq j' hj'2 (by omega) hne')
    · omega

/-- Exact value of `pairFlip (2 * θ) i` when `4 * i ∈ {2θ + 2, 2θ + 4, 2θ + 6}`. -/
theorem pairFlip_two_mul_theta_small {θ i : ℕ} (hθ : 4 ≤ θ)
    (hi : 4 * i = 2 * θ + 2 ∨ 4 * i = 2 * θ + 4 ∨ 4 * i = 2 * θ + 6) :
    pairFlip (2 * θ) i = decide (4 * i = 2 * θ + 4) := by
  rcases i with _ | _ | m
  · omega
  · omega
  · have hm3 : 3 ≤ m + 2 := by omega
    rw [pairFlip]
    rcases hi with h2 | h4 | h6
    · cases hopt : findPairParentAux (2 * θ) (m + 2) (m + 1) with
      | none => simp [h2]
      | some p =>
        rcases p with ⟨j, rel⟩
        obtain ⟨hj2, hrel⟩ := findPairParentAux_some_imp hopt
        dsimp [pairEdgeRel] at hrel
        split_ifs at hrel with ha hb <;> omega
    · have hrel2 : pairEdgeRel (2 * θ) (m + 2) 2 = some true := by
        dsimp [pairEdgeRel]; rw [ite_eq_left (Or.inr (by omega))]
      have hopt : findPairParentAux (2 * θ) (m + 2) (m + 1) = some (2, true) := by
        refine findPairParentAux_eq_some_of_le le_rfl (by omega) hrel2 ?_
        intro j' hj'2 _ hne
        dsimp [pairEdgeRel] at hne
        split_ifs at hne with ha hb
        · rcases ha with ha | ha <;> omega
        · omega
        · exact absurd rfl hne
      rw [hopt]
      dsimp only
      rw [dite_eq_left (by omega : 2 < m + 2)]
      simp [pairFlip, findPairParentAux, h4]
    · have hrel2 : pairEdgeRel (2 * θ) (m + 2) 2 = some false := by
        dsimp [pairEdgeRel]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      have hopt : findPairParentAux (2 * θ) (m + 2) (m + 1) = some (2, false) := by
        refine findPairParentAux_eq_some_of_le le_rfl (by omega) hrel2 ?_
        intro j' hj'2 _ hne
        dsimp [pairEdgeRel] at hne
        split_ifs at hne with ha hb
        · rcases ha with ha | ha <;> omega
        · omega
        · exact absurd rfl hne
      rw [hopt]
      dsimp only
      rw [dite_eq_left (by omega : 2 < m + 2)]
      simp [pairFlip, findPairParentAux, h6]

private theorem pairFlip_of_rel {S₀ i j : ℕ} {rel : Bool}
    (hj2 : 2 ≤ j) (hji : j < i) (hrel : pairEdgeRel S₀ i j = some rel) :
    pairFlip S₀ i = Bool.xor (pairFlip S₀ j) rel := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  rw [pairFlip, findPairParentAux_eq_some_of_rel hj2 hrel (k + 1) (by omega)]
  simp [hji]

/-- Main paired-triangle conflict-resolution theorem (`Gracefull2019.tex`, lines 468–535):
after applying `pairFlip S₀`, no big difference label in `\pi_i` (`2 ≤ i ≤ N`) equals any
medium difference label in `\pi_j` (`2 ≤ j ≤ N`). -/
theorem exists_pairFlip_no_conflict {S₀ B₀ N : ℕ}
    (hN : 4 ≤ N) (hS_lo : 2 * N - 1 ≤ S₀) (hB_lo : S₀ + 3 * N + 2 ≤ B₀)
    {i j : ℕ} (hi2 : 2 ≤ i) (hiN : i ≤ N) (hj2 : 2 ≤ j) (hjN : j ≤ N) (x y : Bool) :
    signedPairBig B₀ i x (pairFlip S₀ i) ≠ signedPairMed S₀ B₀ j y (pairFlip S₀ j) := by
  intro heq
  have hi_pos : 0 < i := Nat.lt_of_lt_of_le (by decide) hi2
  have hgt_of_le : i ≤ j →
      |signedPairMed S₀ B₀ j y (pairFlip S₀ j)| < |signedPairBig B₀ i x (pairFlip S₀ i)| := by
    intro hij_le
    have hm : |signedPairMed S₀ B₀ j y (pairFlip S₀ j)| ≤ (B₀ : ℤ) - (S₀ : ℤ) - 3 * j := by
      dsimp [signedPairMed, pairMed]; split_ifs <;> rw [abs_le] <;> omega
    have hb : (B₀ : ℤ) - 4 * i - 2 ≤ |signedPairBig B₀ i x (pairFlip S₀ i)| := by
      dsimp [signedPairBig, pairBig]; split_ifs <;> rw [le_abs] <;> omega
    omega
  have hji : j < i := by
    by_contra hle
    have hlt := hgt_of_le (by omega)
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have habs : |pairBig B₀ i x| = |pairMed S₀ B₀ j y| := by
    have h1 : |signedPairBig B₀ i x (pairFlip S₀ i)| = |pairBig B₀ i x| := by
      dsimp [signedPairBig]; split_ifs <;> simp
    have h2 : |signedPairMed S₀ B₀ j y (pairFlip S₀ j)| = |pairMed S₀ B₀ j y| := by
      dsimp [signedPairMed]; split_ifs <;> simp
    rw [← h1, ← h2, heq]
  rw [abs_eq_abs] at habs
  rcases habs with hsame | hopp
  · have hconf : 4 * i = S₀ + 3 * j + 2 ∨ 4 * i + 2 = S₀ + 3 * j := by
      cases x <;> cases y <;> dsimp [pairBig, pairMed] at hsame <;> omega
    have hrel : pairEdgeRel S₀ i j = some true := by
      dsimp [pairEdgeRel]; simp [hconf]
    have hflip : pairFlip S₀ i = !(pairFlip S₀ j) := by
      rw [pairFlip_of_rel hj2 hji hrel, Bool.xor_true]
    have hneg_false : pairBig B₀ i x ≠ -pairMed S₀ B₀ j y := by
      cases x <;> cases y <;> dsimp [pairBig, pairMed] <;>
        rcases hconf with hconf | hconf <;> omega
    dsimp [signedPairBig, signedPairMed] at heq
    rw [hflip] at heq
    cases hfj : pairFlip S₀ j <;> rw [hfj] at heq <;>
      simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at heq
    · exact hneg_false (neg_eq_iff_eq_neg.mp heq)
    · exact hneg_false heq
  · have heq_rel : 4 * i = S₀ + 3 * j := by
      cases x <;> cases y <;> dsimp [pairBig, pairMed] at hopp <;> omega
    have hrel : pairEdgeRel S₀ i j = some false := by
      dsimp [pairEdgeRel]; simp [heq_rel]
    have hflip : pairFlip S₀ i = pairFlip S₀ j := by
      rw [pairFlip_of_rel hj2 hji hrel, Bool.xor_false]
    have hpos_false : pairBig B₀ i x ≠ pairMed S₀ B₀ j y := by
      cases x <;> cases y <;> dsimp [pairBig, pairMed] <;> omega
    dsimp [signedPairBig, signedPairMed] at heq
    rw [hflip] at heq
    cases hfj : pairFlip S₀ j <;> rw [hfj] at heq <;>
      simp only [↓reduceIte, Bool.false_eq_true] at heq
    · exact hpos_false heq
    · exact hpos_false (neg_inj.mp heq)

end PairedConflictResolution

end Papers.arxiv_1908_11300
