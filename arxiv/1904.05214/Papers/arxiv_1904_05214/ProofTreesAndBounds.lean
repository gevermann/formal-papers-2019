module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Gadgil, "Homogeneous length
   functions on Groups: Intertwined computer & human proofs", arXiv:1904.05214 (v1),
   https://arxiv.org/abs/1904.05214. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_05214.Basic
public import Papers.arxiv_1904_05214.MaximalLengths
public import Papers.arxiv_1904_05214.RecursiveAlgorithm
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Proof Trees, Sharp Commutator Conjugacy Length, and Section 3.7 Bounds

Formalization of the proof-tree ADT (Figure 2), the sharp conjugacy-invariant bound
`l_c(\alpha\beta\alpha^{-1}\beta^{-1}) = 2`, the bridge between `MaximalLengths` and
`RecursiveAlgorithm`, and the verified rational upper bounds (`9/10`, `328/405`, and
`59777/76500`) from Section 3.7 of Siddhartha Gadgil, *"Homogeneous length functions on Groups:
Intertwined computer & human proofs"* (`arXiv:1904.05214v1`).

## Main declarations

- `Papers.arxiv_1904_05214.maxConjLength_le_algoConjBound`,
  `Papers.arxiv_1904_05214.maxElemBoundLength_le_algoBound`,
  `Papers.arxiv_1904_05214.maxHomogLength_le_homogSeqBound`,
  `Papers.arxiv_1904_05214.maxHomogLength_le_homogSeqBoundConj`,
  `Papers.arxiv_1904_05214.maxHomogLength_le_pairAlgoBoundConj`,
  `Papers.arxiv_1904_05214.maxHomogLength_commAB_le_min_pow`: bridges from maximal
  pseudo-lengths to algorithmic bounds.
- `Papers.arxiv_1904_05214.ProofTree`, `Papers.arxiv_1904_05214.ProofTree.eval`,
  `Papers.arxiv_1904_05214.ProofTree.usesHomog`, `Papers.arxiv_1904_05214.ProofTree.sound`,
  `Papers.arxiv_1904_05214.ProofTree.sound_of_conj`,
  `Papers.arxiv_1904_05214.figTreeCommAB`: inductive proof-tree evaluator and Figure 2 witness.
- `Papers.arxiv_1904_05214.perm4Hom`, `Papers.arxiv_1904_05214.perm4ConjSeminorm`,
  `Papers.arxiv_1904_05214.maxConjLength_commAB`: `S_4` representation proving `l_c([a, b]) = 2`
  and refuting the `l([a, b]) ≤ 1` bound in Figure 2.
- `Papers.arxiv_1904_05214.gammaWord`, `Papers.arxiv_1904_05214.resultsSeq`,
  `Papers.arxiv_1904_05214.maxHomogLength_commAB_le_nine_tenths`,
  `Papers.arxiv_1904_05214.maxHomogLength_commAB_le_328_div_405`,
  `Papers.arxiv_1904_05214.maxHomogLength_commAB_le_59777_div_76500`: verified Section 3.7
  bounds.

## Source correspondence

- `main.tex:233` (minimum over commutator powers): `maxHomogLength_commAB_le_min_pow`.
- `main.tex:251, 261, 266, 343, 411-415`: algorithmic upper-bound bridges.
- `main.tex:371-405` (Figure 2): `ProofTree`, `figTreeCommAB`.
- `main.tex:421-446` (Section 3.7, Remark 3.7.1): `gammaWord`, `resultsSeq`,
  `maxHomogLength_commAB_le_nine_tenths`, `maxHomogLength_commAB_le_328_div_405`,
  `maxHomogLength_commAB_le_59777_div_76500`.

## Formalization notes

- Figure 2 (`main.tex:374, 378`): the figure labels the root inequality as
  `l(\alpha\beta\alpha^{-1}\beta^{-1}) \le 1` when summing `l(\alpha) \le 1` and
  `l(\beta\alpha^{-1}\beta^{-1}) \le 1`, which gives `2`. Moreover `l_c([a, b]) = 2`,
  witnessed by `perm4ConjSeminorm` via `Perm (Fin 4)`.
-/

public section

namespace Papers.arxiv_1904_05214

section AlgorithmBridge

private theorem maxHomogSeminorm_homog_le_div {p : FreeGroup (Fin 2) × ℕ} (hp : 0 < p.2) :
    maxHomogSeminorm p.1 ≤ maxHomogSeminorm (p.1 ^ p.2) / (p.2 : ℝ) := by
  have heq : maxHomogSeminorm (p.1 ^ p.2) = (p.2 : ℝ) * maxHomogSeminorm p.1 :=
    isHomogeneous_maxHomogSeminorm.map_pow p.1 p.2
  rw [heq, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne')]

/-- The maximal normalized, conjugacy-invariant pseudo-length `l_c` is bounded by
`algoConjBound`. -/
theorem maxConjLength_le_algoConjBound (g : FreeGroup (Fin 2)) :
    maxConjLength g ≤ (algoConjBound g : ℝ) := by
  rw [maxConjLength_def]
  exact algoConjBound_sound isNormalized_maxConjSeminorm isConjInvariant_maxConjSeminorm g

/-- The maximal normalized, conjugacy-invariant pseudo-length `l_b` with nonnegative elementary
bounds `B` is bounded by `algoBound B`. -/
theorem maxElemBoundLength_le_algoBound (B : List (FreeGroup (Fin 2) × ℚ))
    (hB : ∀ p ∈ B, 0 ≤ p.2) (g : FreeGroup (Fin 2)) :
    maxElemBoundLength (B.map fun p ↦ (p.1, (p.2 : ℝ))) g ≤ (algoBound B g : ℝ) := by
  let B' : List (FreeGroup (Fin 2) × ℝ) := B.map fun p ↦ (p.1, (p.2 : ℝ))
  have hB' : ∀ q ∈ B', 0 ≤ q.2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact Rat.cast_nonneg.mpr (hB p hp)
  rw [maxElemBoundLength_def]
  refine algoBound_sound (isNormalized_maxElemBoundSeminorm B')
    (isConjInvariant_maxElemBoundSeminorm B') (fun p hp ↦ ?_) g
  have hp' : (p.1, (p.2 : ℝ)) ∈ B' := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [← maxElemBoundLength_def]
  exact maxElemBoundLength_le_of_mem hB' hp'

/-- The maximal normalized, conjugacy-invariant, homogeneous pseudo-length `l_h` is bounded by
`homogSeqBound`. -/
theorem maxHomogLength_le_homogSeqBound (seq : List (FreeGroup (Fin 2) × ℕ))
    (g : FreeGroup (Fin 2)) :
    maxHomogLength g ≤ (homogSeqBound seq g : ℝ) := by
  rw [maxHomogLength_def]
  exact homogSeqBound_sound isNormalized_maxHomogSeminorm isConjInvariant_maxHomogSeminorm
    (fun _ _ hp ↦ maxHomogSeminorm_homog_le_div hp) g

/-- The maximal normalized, conjugacy-invariant, homogeneous pseudo-length `l_h` is bounded by
`homogSeqBoundConj`. -/
theorem maxHomogLength_le_homogSeqBoundConj (seq : List (FreeGroup (Fin 2) × ℕ))
    (g : FreeGroup (Fin 2)) :
    maxHomogLength g ≤ (homogSeqBoundConj seq g : ℝ) := by
  rw [maxHomogLength_def]
  exact homogSeqBoundConj_sound isNormalized_maxHomogSeminorm isConjInvariant_maxHomogSeminorm
    (fun _ _ hp ↦ maxHomogSeminorm_homog_le_div hp) g

/-- The maximal normalized, conjugacy-invariant, homogeneous pseudo-length `l_h` is bounded by
`pairAlgoBoundConj`. -/
theorem maxHomogLength_le_pairAlgoBoundConj (seq : List (FreeGroup (Fin 2) × ℕ))
    (g : FreeGroup (Fin 2)) :
    maxHomogLength g ≤ (pairAlgoBoundConj seq g : ℝ) := by
  rw [maxHomogLength_def]
  exact pairAlgoBoundConj_sound isNormalized_maxHomogSeminorm isConjInvariant_maxHomogSeminorm
    (fun _ _ hp ↦ maxHomogSeminorm_homog_le_div hp) g

private theorem le_foldl_min {c : ℝ} :
    ∀ (xs : List ℝ) (a : ℝ), c ≤ a → (∀ x ∈ xs, c ≤ x) → c ≤ xs.foldl min a
  | [], _, ha, _ => ha
  | x :: xs, a, ha, hxs =>
    le_foldl_min xs (min a x) (le_min ha (hxs x List.mem_cons_self))
      fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)

/-- Minimum-over-powers commutator bound (`main.tex:233`): any global upper bound `L` on
`maxHomogLength` yields `maxHomogLength commAB ≤ min_{1 ≤ n ≤ N} L (commAB ^ n) / n`. -/
theorem maxHomogLength_commAB_le_min_pow (L : FreeGroup (Fin 2) → ℝ)
    (hL : ∀ g, maxHomogLength g ≤ L g) (N : ℕ) :
    maxHomogLength commAB ≤
      ((List.range' 1 N).map fun n : ℕ ↦ L (commAB ^ n) / (n : ℝ)).foldl min (L commAB) := by
  refine le_foldl_min _ (L commAB) (hL commAB) fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨n, hn, rfl⟩
  obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hn
  have hn1 : 0 < 1 + 1 * i := by omega
  rw [maxHomogLength_eq_div_pow hn1]
  exact div_le_div_of_nonneg_right (hL _) (Nat.cast_nonneg _)

end AlgorithmBridge

section ProofTreesAndSharpBound

/-- Algebraic data type representing human-readable inequality proof trees (Figure 2)
built from normalization, the triangle inequality, conjugacy invariance, inversion symmetry,
and homogeneity. -/
inductive ProofTree where
  | empty : ProofTree
  | normalized (a : Fin 2 × Bool) : ProofTree
  | tri (left right : ProofTree) : ProofTree
  | conj (c : List (Fin 2 × Bool)) (inner : ProofTree) : ProofTree
  | inv (inner : ProofTree) : ProofTree
  | homog (n : ℕ) (g : FreeGroup (Fin 2)) (inner : ProofTree) : ProofTree
  deriving DecidableEq

/-- Evaluate a `ProofTree` to the group element and rational upper bound it certifies, or `none`
if any sub-derivation or side condition is invalid. -/
def ProofTree.eval : ProofTree → Option (FreeGroup (Fin 2) × ℚ)
  | .empty => some (1, 0)
  | .normalized a => some (FreeGroup.mk [a], 1)
  | .tri left right =>
    match left.eval, right.eval with
    | some (g₁, q₁), some (g₂, q₂) => some (g₁ * g₂, q₁ + q₂)
    | _, _ => none
  | .conj c inner =>
    match inner.eval with
    | some (g, q) => some (FreeGroup.mk c * g * (FreeGroup.mk c)⁻¹, q)
    | none => none
  | .inv inner =>
    match inner.eval with
    | some (g, q) => some (g⁻¹, q)
    | none => none
  | .homog n g inner =>
    if 0 < n then
      match inner.eval with
      | some (g', q) => if g' = g ^ n then some (g, q / (n : ℚ)) else none
      | none => none
    else none

/-- Definitional unfolding of `ProofTree.eval` on `empty`. -/
@[simp] theorem ProofTree.eval_empty : ProofTree.empty.eval = some (1, 0) := by rfl

/-- Definitional unfolding of `ProofTree.eval` on `normalized`. -/
@[simp] theorem ProofTree.eval_normalized (a : Fin 2 × Bool) :
    (ProofTree.normalized a).eval = some (FreeGroup.mk [a], 1) := by rfl

/-- Definitional unfolding of `ProofTree.eval` on `tri`. -/
@[simp] theorem ProofTree.eval_tri (left right : ProofTree) :
    (ProofTree.tri left right).eval =
      match left.eval, right.eval with
      | some (g₁, q₁), some (g₂, q₂) => some (g₁ * g₂, q₁ + q₂)
      | _, _ => none := by rfl

/-- Definitional unfolding of `ProofTree.eval` on `conj`. -/
@[simp] theorem ProofTree.eval_conj (c : List (Fin 2 × Bool)) (inner : ProofTree) :
    (ProofTree.conj c inner).eval =
      match inner.eval with
      | some (g, q) => some (FreeGroup.mk c * g * (FreeGroup.mk c)⁻¹, q)
      | none => none := by rfl

/-- Definitional unfolding of `ProofTree.eval` on `inv`. -/
@[simp] theorem ProofTree.eval_inv (inner : ProofTree) :
    (ProofTree.inv inner).eval =
      match inner.eval with
      | some (g, q) => some (g⁻¹, q)
      | none => none := by rfl

/-- Definitional unfolding of `ProofTree.eval` on `homog`. -/
@[simp] theorem ProofTree.eval_homog (n : ℕ) (g : FreeGroup (Fin 2)) (inner : ProofTree) :
    (ProofTree.homog n g inner).eval =
      if 0 < n then
        match inner.eval with
        | some (g', q) => if g' = g ^ n then some (g, q / (n : ℚ)) else none
        | none => none
      else none := by rfl

/-- Whether a `ProofTree` uses any `homog` inference node. -/
def ProofTree.usesHomog : ProofTree → Bool
  | .empty => false
  | .normalized _ => false
  | .tri left right => left.usesHomog || right.usesHomog
  | .conj _ inner => inner.usesHomog
  | .inv inner => inner.usesHomog
  | .homog _ _ _ => true

/-- `usesHomog` equation for `empty`. -/
@[simp] theorem ProofTree.usesHomog_empty : ProofTree.empty.usesHomog = false := by rfl

/-- `usesHomog` equation for `normalized`. -/
@[simp] theorem ProofTree.usesHomog_normalized (a : Fin 2 × Bool) :
    (ProofTree.normalized a).usesHomog = false := by rfl

/-- `usesHomog` equation for `tri`. -/
@[simp] theorem ProofTree.usesHomog_tri (left right : ProofTree) :
    (ProofTree.tri left right).usesHomog = (left.usesHomog || right.usesHomog) := by rfl

/-- `usesHomog` equation for `conj`. -/
@[simp] theorem ProofTree.usesHomog_conj (c : List (Fin 2 × Bool)) (inner : ProofTree) :
    (ProofTree.conj c inner).usesHomog = inner.usesHomog := by rfl

/-- `usesHomog` equation for `inv`. -/
@[simp] theorem ProofTree.usesHomog_inv (inner : ProofTree) :
    (ProofTree.inv inner).usesHomog = inner.usesHomog := by rfl

/-- `usesHomog` equation for `homog`. -/
@[simp] theorem ProofTree.usesHomog_homog (n : ℕ) (g : FreeGroup (Fin 2)) (inner : ProofTree) :
    (ProofTree.homog n g inner).usesHomog = true := by rfl

private theorem ProofTree.sound_aux {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hnorm : IsNormalized ℓ) (hconj : ℓ.IsConjInvariant) :
    ∀ {t : ProofTree}, (t.usesHomog = true → IsHomogeneous ℓ) →
      ∀ {g : FreeGroup (Fin 2)} {q : ℚ}, t.eval = some (g, q) → ℓ g ≤ (q : ℝ)
  | .empty, _, g, q, h => by
    simp only [ProofTree.eval_empty, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [map_one_eq_zero]
  | .normalized a, _, g, q, h => by
    simp only [ProofTree.eval_normalized, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simpa using hnorm.apply_mk_singleton_le a.1 a.2
  | .tri left right, hhom, g, q, h => by
    simp only [ProofTree.eval_tri] at h
    cases hl : left.eval with
    | none => simp [hl] at h
    | some p₁ =>
      cases hr : right.eval with
      | none => simp [hl, hr] at h
      | some p₂ =>
        simp only [hl, hr, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ih1 := ProofTree.sound_aux hnorm hconj
          (fun h1 ↦ hhom (by simp [h1])) hl
        have ih2 := ProofTree.sound_aux hnorm hconj
          (fun h2 ↦ hhom (by simp [h2])) hr
        push_cast
        exact (map_mul_le_add ℓ p₁.1 p₂.1).trans (add_le_add ih1 ih2)
  | .conj c inner, hhom, g, q, h => by
    simp only [ProofTree.eval_conj] at h
    cases hi : inner.eval with
    | none => simp [hi] at h
    | some p =>
      simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [hconj.map_conj]
      exact ProofTree.sound_aux hnorm hconj (fun h1 ↦ hhom (by simp [h1])) hi
  | .inv inner, hhom, g, q, h => by
    simp only [ProofTree.eval_inv] at h
    cases hi : inner.eval with
    | none => simp [hi] at h
    | some p =>
      simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [map_inv_eq_map]
      exact ProofTree.sound_aux hnorm hconj (fun h1 ↦ hhom (by simp [h1])) hi
  | .homog n g' inner, hhom, g, q, h => by
    have hℓ : IsHomogeneous ℓ := hhom rfl
    simp only [ProofTree.eval_homog] at h
    split_ifs at h with hn
    cases hi : inner.eval with
    | none => simp [hi] at h
    | some p =>
      simp only [hi] at h
      split_ifs at h with hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := ProofTree.sound_aux hnorm hconj (fun _ ↦ hℓ) hi
      rw [hp, hℓ.map_pow] at ih
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [Rat.cast_div, Rat.cast_natCast]
      exact (le_div_iff₀ hn0).mpr (by linarith)

/-- Soundness of `ProofTree`: any valid proof tree certifies `ℓ g ≤ q` for every normalized,
conjugacy-invariant, homogeneous pseudo-length `ℓ`. -/
theorem ProofTree.sound {t : ProofTree} {g : FreeGroup (Fin 2)} {q : ℚ}
    (heval : t.eval = some (g, q)) {ℓ : GroupSeminorm (FreeGroup (Fin 2))}
    (hnorm : IsNormalized ℓ) (hconj : ℓ.IsConjInvariant) (hhom : IsHomogeneous ℓ) :
    ℓ g ≤ (q : ℝ) :=
  ProofTree.sound_aux hnorm hconj (fun _ ↦ hhom) heval

/-- Soundness of homogeneity-free `ProofTree`s: if `t.usesHomog = false`, `t.eval = some (g, q)`
certifies `ℓ g ≤ q` for every normalized, conjugacy-invariant pseudo-length `ℓ`. -/
theorem ProofTree.sound_of_conj {t : ProofTree} {g : FreeGroup (Fin 2)} {q : ℚ}
    (heval : t.eval = some (g, q)) (huses : t.usesHomog = false)
    {ℓ : GroupSeminorm (FreeGroup (Fin 2))} (hnorm : IsNormalized ℓ)
    (hconj : ℓ.IsConjInvariant) : ℓ g ≤ (q : ℝ) :=
  ProofTree.sound_aux hnorm hconj (fun h ↦ by simp [huses] at h) heval

/-- Any homogeneity-free proof tree certifies an upper bound on `maxConjLength`. -/
theorem maxConjLength_le_of_proofTree_eval {t : ProofTree} {g : FreeGroup (Fin 2)} {q : ℚ}
    (heval : t.eval = some (g, q)) (huses : t.usesHomog = false) :
    maxConjLength g ≤ (q : ℝ) := by
  rw [maxConjLength_def]
  exact ProofTree.sound_of_conj heval huses isNormalized_maxConjSeminorm
    isConjInvariant_maxConjSeminorm

/-- The proof tree depicted in Figure 2 (`main.tex:373-402`): combining
`l(\alpha) \le 1` with `l(\beta\alpha^{-1}\beta^{-1}) \le 1` gives bound `2` (not `1`). -/
def figTreeCommAB : ProofTree :=
  .tri (.normalized (0, true)) (.conj [(1, true)] (.normalized (0, false)))

/-- Definitional unfolding of `figTreeCommAB`. -/
theorem figTreeCommAB_def :
    figTreeCommAB =
      .tri (.normalized (0, true)) (.conj [(1, true)] (.normalized (0, false))) := by
  rfl

/-- `figTreeCommAB` evaluates to `(commAB, 2)` (Figure 2 at `main.tex:374, 378` prints `1`
instead of `1 + 1 = 2`). -/
theorem figTreeCommAB_eval : figTreeCommAB.eval = some (commAB, 2) := by
  have ha : FreeGroup.mk [((0 : Fin 2), true)] = genA := by rw [genA_def, FreeGroup.of]
  have hb : FreeGroup.mk [((1 : Fin 2), true)] = genB := by rw [genB_def, FreeGroup.of]
  have ha_inv : FreeGroup.mk [((0 : Fin 2), false)] = genA⁻¹ := by
    rw [show ([((0 : Fin 2), false)] : List _) = FreeGroup.invRev [(0, true)] from rfl,
      ← FreeGroup.inv_mk, ha]
  simp only [figTreeCommAB, ProofTree.eval_tri, ProofTree.eval_normalized, ProofTree.eval_conj,
    ha, hb, ha_inv, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, by norm_num⟩
  rw [commAB_eq_mul]
  group

/-- `figTreeCommAB` uses no homogeneity steps. -/
theorem figTreeCommAB_usesHomog : figTreeCommAB.usesHomog = false := by
  rfl

/-- Homomorphism from `FreeGroup (Fin 2)` to `Equiv.Perm (Fin 4)` sending `genA ↦ c[0, 1, 2]`
and `genB ↦ c[1, 2, 3]`, witnessing `maxConjLength commAB = 2` (Figure 2 note). -/
def perm4Hom : FreeGroup (Fin 2) →* Equiv.Perm (Fin 4) :=
  FreeGroup.lift fun i ↦ if i = 0 then c[0, 1, 2] else c[1, 2, 3]

/-- Definitional unfolding of `perm4Hom`. -/
theorem perm4Hom_def :
    perm4Hom = FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then c[0, 1, 2] else c[1, 2, 3] := by
  rfl

/-- Image of `genA` under `perm4Hom`. -/
@[simp] theorem perm4Hom_genA : perm4Hom genA = c[0, 1, 2] := by
  simp [perm4Hom, genA_def]

/-- Image of `genB` under `perm4Hom`. -/
@[simp] theorem perm4Hom_genB : perm4Hom genB = c[1, 2, 3] := by
  simp [perm4Hom, genB_def]

private theorem isConj_perm4_inv_iff (σ τ : Equiv.Perm (Fin 4)) :
    IsConj σ⁻¹ τ ↔ IsConj σ τ⁻¹ := by
  simp only [isConj_iff]
  constructor <;> rintro ⟨u, hu⟩ <;> refine ⟨u, ?_⟩
  · have := congrArg (·⁻¹) hu
    simpa [mul_assoc] using this
  · have := congrArg (·⁻¹) hu
    simpa [mul_assoc] using this

private theorem isConj_perm4_cycle3_iff (σ : Equiv.Perm (Fin 4)) :
    (IsConj σ c[0, 1, 2] ∨ IsConj σ (c[0, 1, 2] : Equiv.Perm (Fin 4))⁻¹ ∨
      IsConj σ c[1, 2, 3] ∨ IsConj σ (c[1, 2, 3] : Equiv.Perm (Fin 4))⁻¹) ↔
      IsConj σ (c[0, 1, 2] : Equiv.Perm (Fin 4)) := by
  have h1 : IsConj (c[0, 1, 2] : Equiv.Perm (Fin 4))⁻¹ c[0, 1, 2] :=
    isConj_iff.mpr ⟨c[1, 2], by decide⟩
  have h2 : IsConj (c[1, 2, 3] : Equiv.Perm (Fin 4)) c[0, 1, 2] :=
    isConj_iff.mpr ⟨(c[0, 1, 2, 3] : Equiv.Perm (Fin 4))⁻¹, by decide⟩
  have h3 : IsConj (c[1, 2, 3] : Equiv.Perm (Fin 4))⁻¹ c[0, 1, 2] :=
    isConj_iff.mpr ⟨c[0, 3, 1], by decide⟩
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl h⟩
  rcases h with h | h | h | h
  · exact h
  · exact h.trans h1
  · exact h.trans h2
  · exact h.trans h3

private noncomputable def perm4ConjAux : GroupSeminorm (Equiv.Perm (Fin 4)) where
  toFun σ := by
    classical
    exact if σ = 1 then 0 else if IsConj σ (c[0, 1, 2] : Equiv.Perm (Fin 4)) then 1 else 2
  map_one' := by classical simp
  mul_le' σ τ := by
    classical
    by_cases hσ : σ = 1
    · subst hσ; simp
    · by_cases hτ : τ = 1
      · subst hτ; simp
      · have h1 : 1 ≤ if σ = 1 then (0 : ℝ) else
            if IsConj σ (c[0, 1, 2] : Equiv.Perm (Fin 4)) then 1 else 2 := by
          simp only [hσ, ite_false]; split_ifs <;> norm_num
        have h2 : 1 ≤ if τ = 1 then (0 : ℝ) else
            if IsConj τ (c[0, 1, 2] : Equiv.Perm (Fin 4)) then 1 else 2 := by
          simp only [hτ, ite_false]; split_ifs <;> norm_num
        have h3 : (if σ * τ = 1 then (0 : ℝ) else
            if IsConj (σ * τ) (c[0, 1, 2] : Equiv.Perm (Fin 4)) then 1 else 2) ≤ 2 := by
          split_ifs <;> norm_num
        linarith
  inv' σ := by
    classical
    have hinv_c : IsConj (c[0, 1, 2] : Equiv.Perm (Fin 4))⁻¹ c[0, 1, 2] :=
      isConj_iff.mpr ⟨c[1, 2], by decide⟩
    have hinv_iff : IsConj σ⁻¹ (c[0, 1, 2] : Equiv.Perm (Fin 4)) ↔
        IsConj σ (c[0, 1, 2] : Equiv.Perm (Fin 4)) := by
      rw [isConj_perm4_inv_iff]
      exact ⟨fun h ↦ h.trans hinv_c, fun h ↦ h.trans hinv_c.symm⟩
    simp only [inv_eq_one, hinv_iff]

private theorem isConjInvariant_perm4ConjAux : perm4ConjAux.IsConjInvariant := by
  classical
  rw [GroupSeminorm.isConjInvariant_iff]
  intro σ ρ
  have hc_conj : ρ * σ * ρ⁻¹ = 1 ↔ σ = 1 := by
    constructor
    · intro h
      have := congrArg (fun x ↦ ρ⁻¹ * x * ρ) h
      simpa [mul_assoc] using this
    · intro h; simp [h]
  have his : IsConj (ρ * σ * ρ⁻¹) c[0, 1, 2] ↔ IsConj σ c[0, 1, 2] := by
    have hρ : IsConj (ρ * σ * ρ⁻¹) σ := isConj_iff.mpr ⟨ρ⁻¹, by group⟩
    exact ⟨fun h ↦ hρ.symm.trans h, fun h ↦ hρ.trans h⟩
  change (if ρ * σ * ρ⁻¹ = 1 then (0 : ℝ) else
      if IsConj (ρ * σ * ρ⁻¹) c[0, 1, 2] then 1 else 2) =
    (if σ = 1 then 0 else if IsConj σ c[0, 1, 2] then 1 else 2)
  simp only [hc_conj, his]

/-- Conjugacy-invariant pseudo-length on `FreeGroup (Fin 2)` pulled back from `Equiv.Perm (Fin 4)`
via `perm4Hom`, assigning `0` to `1`, `1` to elements sent to a conjugate of `(perm4Hom genA)±¹`
or `(perm4Hom genB)±¹`, and `2` otherwise. -/
noncomputable def perm4ConjSeminorm : GroupSeminorm (FreeGroup (Fin 2)) :=
  perm4ConjAux.comp perm4Hom

/-- Characterization of when `perm4ConjSeminorm g = 0`. -/
theorem perm4ConjSeminorm_eq_zero_iff (g : FreeGroup (Fin 2)) :
    perm4ConjSeminorm g = 0 ↔ perm4Hom g = 1 := by
  classical
  change (if perm4Hom g = 1 then (0 : ℝ) else
    if IsConj (perm4Hom g) c[0, 1, 2] then 1 else 2) = 0 ↔ perm4Hom g = 1
  split_ifs with h1 h2 <;> simp [h1]

/-- Characterization of when `perm4ConjSeminorm g = 1`. -/
theorem perm4ConjSeminorm_eq_one_iff (g : FreeGroup (Fin 2)) :
    perm4ConjSeminorm g = 1 ↔
      IsConj (perm4Hom g) (perm4Hom genA) ∨ IsConj (perm4Hom g) (perm4Hom genA)⁻¹ ∨
        IsConj (perm4Hom g) (perm4Hom genB) ∨ IsConj (perm4Hom g) (perm4Hom genB)⁻¹ := by
  classical
  change (if perm4Hom g = 1 then (0 : ℝ) else
    if IsConj (perm4Hom g) c[0, 1, 2] then 1 else 2) = 1 ↔ _
  rw [perm4Hom_genA, perm4Hom_genB, isConj_perm4_cycle3_iff]
  by_cases h1 : perm4Hom g = 1
  · simp only [h1, ite_true]
    have hnot : ¬ IsConj (1 : Equiv.Perm (Fin 4)) c[0, 1, 2] := by
      intro hc
      obtain ⟨u, hu⟩ := isConj_iff.mp hc
      simp only [mul_one, mul_inv_cancel] at hu
      exact absurd hu (by decide)
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hnot⟩
  · simp only [h1, ite_false]
    split_ifs with h2
    · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h2⟩

/-- Characterization of when `perm4ConjSeminorm g = 2`. -/
theorem perm4ConjSeminorm_eq_two_iff (g : FreeGroup (Fin 2)) :
    perm4ConjSeminorm g = 2 ↔
      perm4Hom g ≠ 1 ∧ ¬ IsConj (perm4Hom g) (perm4Hom genA) ∧
        ¬ IsConj (perm4Hom g) (perm4Hom genA)⁻¹ ∧ ¬ IsConj (perm4Hom g) (perm4Hom genB) ∧
        ¬ IsConj (perm4Hom g) (perm4Hom genB)⁻¹ := by
  classical
  change (if perm4Hom g = 1 then (0 : ℝ) else
    if IsConj (perm4Hom g) c[0, 1, 2] then 1 else 2) = 2 ↔ _
  have hcyc : (¬ IsConj (perm4Hom g) (perm4Hom genA) ∧ ¬ IsConj (perm4Hom g) (perm4Hom genA)⁻¹ ∧
      ¬ IsConj (perm4Hom g) (perm4Hom genB) ∧ ¬ IsConj (perm4Hom g) (perm4Hom genB)⁻¹) ↔
      ¬ IsConj (perm4Hom g) c[0, 1, 2] := by
    rw [perm4Hom_genA, perm4Hom_genB, ← not_or, ← not_or, ← not_or, isConj_perm4_cycle3_iff]
  rw [hcyc]
  by_cases h1 : perm4Hom g = 1
  · simp [h1]
  · simp only [h1, ite_false, ne_eq, not_false_eq_true, true_and]
    split_ifs with h2
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h2 h⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩

/-- `perm4ConjSeminorm` is normalized. -/
theorem isNormalized_perm4ConjSeminorm : IsNormalized perm4ConjSeminorm := by
  rw [isNormalized_iff]
  refine ⟨?_, ?_⟩
  · have hA : perm4ConjSeminorm genA = 1 :=
      (perm4ConjSeminorm_eq_one_iff genA).mpr (Or.inl (IsConj.refl _))
    linarith
  · have hB : perm4ConjSeminorm genB = 1 :=
      (perm4ConjSeminorm_eq_one_iff genB).mpr (Or.inr (Or.inr (Or.inl (IsConj.refl _))))
    linarith

/-- `perm4ConjSeminorm` is conjugacy invariant. -/
theorem isConjInvariant_perm4ConjSeminorm : perm4ConjSeminorm.IsConjInvariant :=
  isConjInvariant_perm4ConjAux.comp perm4Hom

/-- `perm4ConjSeminorm commAB = 2` since `perm4Hom commAB` is a product of two disjoint
transpositions (order `2`), so it is neither `1` nor conjugate to a `3`-cycle. -/
theorem perm4ConjSeminorm_commAB : perm4ConjSeminorm commAB = 2 := by
  have hcomm : perm4Hom commAB = c[0, 1, 2] * c[1, 2, 3] * c[0, 1, 2]⁻¹ * c[1, 2, 3]⁻¹ := by
    rw [commAB_eq_mul, map_mul, map_mul, map_mul, map_inv, map_inv, perm4Hom_genA,
      perm4Hom_genB]
  have hne : perm4Hom commAB ≠ 1 := by rw [hcomm]; decide
  have hsq : (perm4Hom commAB) ^ 2 = 1 := by rw [hcomm]; decide
  have hc_sq : (c[0, 1, 2] : Equiv.Perm (Fin 4)) ^ 2 ≠ 1 := by decide
  have hnot : ¬ IsConj (perm4Hom commAB) c[0, 1, 2] := by
    intro hc
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    have h2 : (c[0, 1, 2] : Equiv.Perm (Fin 4)) ^ 2 = 1 := by
      calc
        (c[0, 1, 2] : Equiv.Perm (Fin 4)) ^ 2
          = (u * perm4Hom commAB * u⁻¹) ^ 2 := by rw [hu]
        _ = u * (perm4Hom commAB) ^ 2 * u⁻¹ := by simp [sq, mul_assoc]
        _ = 1 := by rw [hsq]; simp
    exact hc_sq h2
  have hnot4 : ¬ (IsConj (perm4Hom commAB) (perm4Hom genA) ∨
      IsConj (perm4Hom commAB) (perm4Hom genA)⁻¹ ∨
      IsConj (perm4Hom commAB) (perm4Hom genB) ∨
      IsConj (perm4Hom commAB) (perm4Hom genB)⁻¹) := by
    rw [perm4Hom_genA, perm4Hom_genB]
    exact mt (isConj_perm4_cycle3_iff _).mp hnot
  simp only [not_or] at hnot4
  exact (perm4ConjSeminorm_eq_two_iff commAB).mpr
    ⟨hne, hnot4.1, hnot4.2.1, hnot4.2.2.1, hnot4.2.2.2⟩

/-- Exact value `maxConjLength commAB = 2`. -/
theorem maxConjLength_commAB : maxConjLength commAB = 2 := by
  refine le_antisymm ?_ ?_
  · simpa using maxConjLength_le_of_proofTree_eval figTreeCommAB_eval figTreeCommAB_usesHomog
  · rw [← perm4ConjSeminorm_commAB]
    exact le_maxConjLength isNormalized_perm4ConjSeminorm isConjInvariant_perm4ConjSeminorm commAB

/-- Figure 2 note (`main.tex:374, 378`): `maxConjLength commAB ≤ 1` is false. -/
theorem not_maxConjLength_commAB_le_one : ¬ maxConjLength commAB ≤ 1 := by
  rw [maxConjLength_commAB]; norm_num

/-- Figure 2 note (`main.tex:374, 378`): it is false that every normalized, conjugacy-invariant
pseudo-length satisfies `ℓ commAB ≤ 1`. -/
theorem not_forall_conjInv_commAB_le_one :
    ¬ ∀ ℓ : GroupSeminorm (FreeGroup (Fin 2)),
      IsNormalized ℓ → ℓ.IsConjInvariant → ℓ commAB ≤ 1 := by
  intro h
  have hle := h perm4ConjSeminorm isNormalized_perm4ConjSeminorm
    isConjInvariant_perm4ConjSeminorm
  linarith [perm4ConjSeminorm_commAB]

end ProofTreesAndSharpBound

section SectionResults

/-- The family $\gamma_k = \alpha (\alpha \beta \alpha^{-1} \beta^{-1})^k$ from Section 3.7
(`main.tex:423`). -/
def gammaWord (k : ℕ) : FreeGroup (Fin 2) :=
  genA * commAB ^ k

/-- Definitional unfolding of `gammaWord`. -/
theorem gammaWord_def (k : ℕ) : gammaWord k = genA * commAB ^ k := by rfl

/-- Reduced word of `gammaWord k` for `k ≥ 1`. -/
theorem toWord_gammaWord {k : ℕ} (hk : 1 ≤ k) :
    (gammaWord k).toWord = (0, true) :: (List.replicate k commAB.toWord).flatten := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hpow : (commAB ^ (m + 1)).toWord =
      (0, true) :: (1, true) :: (0, false) :: (1, false) ::
        (List.replicate m commAB.toWord).flatten := by
    rw [toWord_commAB_pow, List.replicate_succ, List.flatten_cons, toWord_commAB]; rfl
  have hmul : (genA * commAB ^ (m + 1)).toWord = (0, true) :: (commAB ^ (m + 1)).toWord := by
    rw [genA_def, show FreeGroup.of (0 : Fin 2) = FreeGroup.mk [(0, true)] from rfl,
      FreeGroup.toWord_mk_mul_eq, hpow]
    simp
  rw [gammaWord_def, hmul, toWord_commAB_pow]

/-- Length of the reduced word of `gammaWord k` for `k ≥ 1`. -/
theorem toWord_gammaWord_length {k : ℕ} (hk : 1 ≤ k) :
    (gammaWord k).toWord.length = 1 + 4 * k := by
  rw [toWord_gammaWord hk, List.length_cons, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul, toWord_commAB]
  simp [Nat.add_comm, Nat.mul_comm]

/-- For every `k ≥ 1`, `(gammaWord k).toWord` is cyclically reduced. -/
theorem isCyclicallyReduced_gammaWord {k : ℕ} (hk : 1 ≤ k) :
    FreeGroup.IsCyclicallyReduced (gammaWord k).toWord := by
  rw [FreeGroup.isCyclicallyReduced_iff]
  refine ⟨FreeGroup.isReduced_toWord, fun a ha b hb ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hhead : (gammaWord (m + 1)).toWord.head? = some ((0 : Fin 2), true) := by
    rw [toWord_gammaWord (by omega), List.head?_cons]
  have hrep_ne : (List.replicate (m + 1) commAB.toWord).flatten ≠ [] := by
    simp [toWord_commAB]
  have hlast_rep : (List.replicate (m + 1) commAB.toWord).flatten.getLast? =
      some ((1 : Fin 2), false) := by
    rw [List.getLast?_flatten_replicate (h := by simp)]
    rw [toWord_commAB]
    rfl
  have hlast : (gammaWord (m + 1)).toWord.getLast? = some ((1 : Fin 2), false) := by
    rw [toWord_gammaWord (by omega), List.getLast?_cons_of_ne_nil hrep_ne, hlast_rep]
  rw [hlast, Option.mem_def, Option.some.injEq] at ha
  rw [hhead, Option.mem_def, Option.some.injEq] at hb
  subst ha hb
  decide

/-- Reduced word of `(gammaWord k) ^ n` for `k ≥ 1`: concatenation of `n` copies of
`(gammaWord k).toWord`. -/
theorem toWord_gammaWord_pow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (gammaWord k ^ n).toWord = (List.replicate n (gammaWord k).toWord).flatten := by
  rw [FreeGroup.toWord_pow]
  exact ((isCyclicallyReduced_gammaWord hk).flatten_replicate n).isReduced.reduce_eq

/-- Homogeneity pair sequence from Section 3.7 (`main.tex:426-432`): for each `k ∈ ks`, pairs
`(gammaWord k, n)` for `1 ≤ n ≤ N`, followed by `(commAB, n)` for `1 ≤ n ≤ N`. -/
def resultsSeq (N : ℕ) (ks : List ℕ) : List (FreeGroup (Fin 2) × ℕ) :=
  (ks.flatMap fun k ↦ (List.range' 1 N).map fun n ↦ (gammaWord k, n)) ++
    (List.range' 1 N).map fun n ↦ (commAB, n)

/-- Definitional unfolding of `resultsSeq`. -/
theorem resultsSeq_def (N : ℕ) (ks : List ℕ) :
    resultsSeq N ks =
      (ks.flatMap fun k ↦ (List.range' 1 N).map fun n ↦ (gammaWord k, n)) ++
        (List.range' 1 N).map fun n ↦ (commAB, n) := by rfl

private theorem reduceCyclically_of_isCyclicallyReduced {w : List (Fin 2 × Bool)}
    (h : FreeGroup.IsCyclicallyReduced w) : FreeGroup.reduceCyclically w = w := by
  induction w using List.bidirectionalRec with
  | nil => simp
  | singleton x => simp
  | cons_append a l b _ =>
    rw [FreeGroup.reduceCyclically.cons_append]
    have hcb := (FreeGroup.isCyclicallyReduced_cons_append_iff.mp h).2
    split_ifs with heq
    · exfalso
      have hb2 := hcb heq.1
      rw [← heq.2] at hb2
      exact Bool.not_ne_self b.2 hb2.symm
    · rfl

private def cycRotations (w : List (Fin 2 × Bool)) : List (List (Fin 2 × Bool)) :=
  (List.range w.length).map w.rotate

private theorem cycShifts_eq_cycRotations {w : List (Fin 2 × Bool)}
    (h : FreeGroup.IsCyclicallyReduced w) : cycShifts w = cycRotations w := by
  change (List.range (FreeGroup.reduceCyclically w).length).map
    (FreeGroup.reduceCyclically w).rotate = cycRotations w
  rw [reduceCyclically_of_isCyclicallyReduced h]
  rfl

private theorem cycShifts_length_of_isCyclicallyReduced {w : List (Fin 2 × Bool)}
    (h : FreeGroup.IsCyclicallyReduced w) {w' : List (Fin 2 × Bool)} (hw' : w' ∈ cycShifts w) :
    w'.length = w.length := by
  change w' ∈ (List.range (FreeGroup.reduceCyclically w).length).map
    (FreeGroup.reduceCyclically w).rotate at hw'
  rw [reduceCyclically_of_isCyclicallyReduced h, List.mem_map] at hw'
  rcases hw' with ⟨i, _, rfl⟩
  simp

private def TableBoundMatch (D sub : MemoTable) : Prop :=
  (∀ k v, 1 < k.length → lookupMemo D k = some v →
    ∃ q, lookupMemo sub k = some q ∧ v ≤ q) ∧
  (∀ k q, 1 < k.length → lookupMemo sub k = some q →
    ∃ v, lookupMemo D k = some v ∧ v ≤ q)

private theorem tableBoundMatch_nil : TableBoundMatch [] [] :=
  ⟨fun _ _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩

private theorem lookupMemo_append_of_some {A B : MemoTable} {k : List (Fin 2 × Bool)} {v : ℚ}
    (h : lookupMemo A k = some v) : lookupMemo (A ++ B) k = some v := by
  induction A with
  | nil => simp at h
  | cons p A ih =>
    rcases p with ⟨w, x⟩
    rcases eq_or_ne k w with rfl | hne
    · simp only [List.cons_append, lookupMemo_cons_self] at h ⊢
      exact h
    · simp only [List.cons_append, lookupMemo_cons_ne _ hne] at h ⊢
      exact ih h

private theorem lookupMemo_append_of_none {A B : MemoTable} {k : List (Fin 2 × Bool)}
    (h : lookupMemo A k = none) : lookupMemo (A ++ B) k = lookupMemo B k := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    rcases p with ⟨w, x⟩
    rcases eq_or_ne k w with rfl | hne
    · simp only [lookupMemo_cons_self] at h
      cases h
    · simp only [List.cons_append, lookupMemo_cons_ne _ hne] at h ⊢
      exact ih h

private theorem lookupMemo_map_const_some {ws : List (List (Fin 2 × Bool))} {x : ℚ}
    {k : List (Fin 2 × Bool)} (hk : k ∈ ws) :
    lookupMemo (ws.map fun w ↦ (w, x)) k = some x := by
  induction ws with
  | nil => cases hk
  | cons w ws ih =>
    rcases eq_or_ne k w with rfl | hne
    · simp only [List.map_cons, lookupMemo_cons_self]
    · simp only [List.map_cons, lookupMemo_cons_ne _ hne]
      exact ih ((List.mem_cons.mp hk).resolve_left hne)

private theorem mem_of_lookupMemo_map_const {ws : List (List (Fin 2 × Bool))} {x : ℚ}
    {k : List (Fin 2 × Bool)} {q : ℚ} (h : lookupMemo (ws.map fun w ↦ (w, x)) k = some q) :
    k ∈ ws ∧ q = x := by
  induction ws with
  | nil =>
    simp only [List.map_nil, lookupMemo_nil] at h
    cases h
  | cons w ws ih =>
    rcases eq_or_ne k w with rfl | hne
    · simp only [List.map_cons, lookupMemo_cons_self, Option.some.injEq] at h
      exact ⟨List.mem_cons_self, h.symm⟩
    · simp only [List.map_cons, lookupMemo_cons_ne _ hne] at h
      obtain ⟨hm, hq⟩ := ih h
      exact ⟨List.mem_cons_of_mem w hm, hq⟩

private theorem homogStep_of_wordSplitTree {pre : List (FreeGroup (Fin 2) × ℕ)}
    {D₀ sub : MemoTable} (hmatch : TableBoundMatch D₀ sub)
    {g : FreeGroup (Fin 2)} {n : ℕ} (hn : 0 < n)
    {t : WordSplitTree} {q : ℚ} (ht : evalWordSplitTree sub (g ^ n).toWord t = some q) :
    ∀ w' ∈ cycShifts g.toWord,
      ∃ v, lookupMemo (homogMemoStepConj (pre.foldl homogMemoStepConj D₀) (g, n)) w' =
        some v ∧ v ≤ q / (n : ℚ) := by
  intro w' hw'
  obtain ⟨v, hv, hvle⟩ :=
    lookupMemo_homogMemoStepConj_mem_le (p := (g, n)) (pre.foldl homogMemoStepConj D₀) hn hw'
  have h1 : (algoMemo (pre.foldl homogMemoStepConj D₀) (g ^ n).toWord).1 ≤
      (algoMemo D₀ (g ^ n).toWord).1 :=
    algoMemo_foldl_homogMemoStepConj_le pre D₀ (g ^ n).toWord
  have h2 : (algoMemo D₀ (g ^ n).toWord).1 ≤ q :=
    algoMemo_fst_le_of_evalWordSplitTree hmatch.1 hmatch.2 ht
  exact ⟨v, hv, hvle.trans (div_le_div_of_nonneg_right (h1.trans h2) (Nat.cast_nonneg n))⟩

private theorem range'_split {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    List.range' 1 N = List.range' 1 (n - 1) ++ [n] ++ List.range' (n + 1) (N - n) := by
  have hsplit : N = (n - 1) + (1 + (N - n)) := by omega
  conv_lhs => rw [hsplit, ← List.range'_append, ← List.range'_append]
  simp only [one_mul, Nat.add_sub_of_le hn1, List.range'_one, List.append_assoc]

private theorem homogBlock_of_wordSplitTree {D₀ sub : MemoTable}
    (hmatch : TableBoundMatch D₀ sub) (g : FreeGroup (Fin 2)) (N n : ℕ)
    (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {t : WordSplitTree} {q : ℚ} (ht : evalWordSplitTree sub (g ^ n).toWord t = some q) :
    ∀ w' ∈ cycShifts g.toWord,
      ∃ v, lookupMemo
        (((List.range' 1 N).map fun m ↦ (g, m)).foldl homogMemoStepConj D₀) w' =
        some v ∧ v ≤ q / (n : ℚ) := by
  rw [range'_split hn1 hnN, List.map_append, List.map_append, List.map_singleton,
    List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  intro w' hw'
  obtain ⟨v₁, hv₁, hv1le⟩ := homogStep_of_wordSplitTree hmatch hn1 ht w' hw'
  obtain ⟨v₂, hv₂, hv2le⟩ :=
    lookupMemo_foldl_homogMemoStepConj_mono_val
      ((List.range' (n + 1) (N - n)).map fun m ↦ (g, m)) _ hv₁
  exact ⟨v₂, hv₂, hv2le.trans hv1le⟩

private theorem tableBoundMatch_block_of_wordSplitTree {D₀ sub : MemoTable}
    (hmatch : TableBoundMatch D₀ sub) (g : FreeGroup (Fin 2)) (N n : ℕ)
    (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hdisj : ∀ w' ∈ cycShifts g.toWord, lookupMemo sub w' = none)
    {t : WordSplitTree} {q x : ℚ} (ht : evalWordSplitTree sub (g ^ n).toWord t = some q)
    (hx : q / (n : ℚ) ≤ x) :
    TableBoundMatch
      (((List.range' 1 N).map fun m ↦ (g, m)).foldl homogMemoStepConj D₀)
      (sub ++ (cycShifts g.toWord).map fun w' ↦ (w', x)) := by
  set blk := (List.range' 1 N).map fun m ↦ (g, m)
  set D₁ := blk.foldl homogMemoStepConj D₀
  have hblk := homogBlock_of_wordSplitTree hmatch g N n hn1 hnN ht
  refine ⟨fun k v hk1 hDv ↦ ?_, fun k q₀ hk1 hsub ↦ ?_⟩
  · rcases lookupMemo_foldl_homogMemoStepConj_keys blk D₀ k v hDv with ⟨v₀, hv₀⟩ | ⟨p, hp, hkp⟩
    · obtain ⟨q₀, hq₀, hvq⟩ := hmatch.1 k v₀ hk1 hv₀
      obtain ⟨v₁, hv₁, hv10⟩ := lookupMemo_foldl_homogMemoStepConj_mono_val blk D₀ hv₀
      rw [hv₁] at hDv
      obtain rfl := Option.some.inj hDv
      exact ⟨q₀, lookupMemo_append_of_some hq₀, hv10.trans hvq⟩
    · rcases List.mem_map.mp hp with ⟨m, _, rfl⟩
      obtain ⟨v₁, hv₁, hv1le⟩ := hblk k hkp
      rw [hv₁] at hDv
      obtain rfl := Option.some.inj hDv
      rw [lookupMemo_append_of_none (hdisj k hkp), lookupMemo_map_const_some hkp]
      exact ⟨x, rfl, hv1le.trans hx⟩
  · cases hsk : lookupMemo sub k with
    | some q₁ =>
      rw [lookupMemo_append_of_some hsk] at hsub
      obtain rfl := Option.some.inj hsub
      obtain ⟨v₀, hv₀, hvq⟩ := hmatch.2 k q₁ hk1 hsk
      obtain ⟨v₁, hv₁, hv10⟩ := lookupMemo_foldl_homogMemoStepConj_mono_val blk D₀ hv₀
      exact ⟨v₁, hv₁, hv10.trans hvq⟩
    | none =>
      rw [lookupMemo_append_of_none hsk] at hsub
      obtain ⟨hmem, rfl⟩ := mem_of_lookupMemo_map_const hsub
      obtain ⟨v, hv, hvle⟩ := hblk k hmem
      exact ⟨v, hv, hvle.trans hx⟩

private theorem homogSeqBoundConj_le_of_commAB {seq : List (FreeGroup (Fin 2) × ℕ)} {x : ℚ}
    (h : ∃ v, lookupMemo (seq.foldl homogMemoStepConj []) commAB.toWord = some v ∧ v ≤ x) :
    homogSeqBoundConj seq commAB ≤ x := by
  obtain ⟨v, hv, hvx⟩ := h
  rw [homogSeqBoundConj_def, toWord_commAB]
  rw [toWord_commAB] at hv
  rw [algoMemo_cons_cons_some _ (0, true) (1, true) [(0, false), (1, false)] hv]
  exact hvx

private def addCounts (a b : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

private def drop4N {α : Type*} : ℕ → List α → List α
  | 0, xs => xs
  | k + 1, _ :: _ :: _ :: _ :: xs => drop4N k xs
  | _ + 1, _ => []

private theorem drop4N_eq {α : Type*} :
    ∀ (k : ℕ) (xs : List α), drop4N k xs = xs.drop (4 * k)
  | 0, xs => by simp [drop4N]
  | k + 1, xs => by
    rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, rest⟩⟩⟩⟩ <;>
      simp [drop4N, drop4N_eq, show 4 * (k + 1) = 4 * k + 4 from by omega]

private def dropFast {α : Type*} (n : ℕ) (xs : List α) : List α :=
  (drop4N (n / 4) xs).drop (n % 4)

private theorem dropFast_eq {α : Type*} (n : ℕ) (xs : List α) :
    dropFast n xs = xs.drop n := by
  rw [dropFast, drop4N_eq, List.drop_drop]
  congr 1; omega

private theorem head?_drop_eq {α : Type*} :
    ∀ (k : ℕ) (xs : List α), (xs.drop k).head? = xs[k]?
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => by simp
  | k + 1, _ :: xs => head?_drop_eq k xs

private def take4Rem {α : Type*} (r : ℕ) : ℕ → List α → List α
  | 0, xs => xs.take r
  | k + 1, a :: b :: c :: d :: xs => a :: b :: c :: d :: take4Rem r k xs
  | _ + 1, xs => xs

private theorem take4Rem_eq {α : Type*} (r : ℕ) :
    ∀ (k : ℕ) (xs : List α), take4Rem r k xs = xs.take (4 * k + r)
  | 0, xs => by simp [take4Rem]
  | k + 1, xs => by
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp [take4Rem]
    · simpa [take4Rem] using
        (List.take_of_length_le (l := [a]) (i := 4 * (k + 1) + r) (by simp; omega)).symm
    · simpa [take4Rem] using
        (List.take_of_length_le (l := [a, b]) (i := 4 * (k + 1) + r) (by simp; omega)).symm
    · simpa [take4Rem] using
        (List.take_of_length_le (l := [a, b, c]) (i := 4 * (k + 1) + r) (by simp; omega)).symm
    · simp only [take4Rem, take4Rem_eq r k rest]
      rw [show 4 * (k + 1) + r = (4 * k + r) + 4 from by omega]
      rfl

private def takeFast {α : Type*} (n : ℕ) (xs : List α) : List α :=
  take4Rem (n % 4) (n / 4) xs

private theorem takeFast_eq {α : Type*} (n : ℕ) (xs : List α) :
    takeFast n xs = xs.take n := by
  rw [takeFast, take4Rem_eq, Nat.div_add_mod]

private def evalTreeCounts (keyIdx : List (List (Fin 2 × Bool) × ℕ)) :
    List (Fin 2 × Bool) → WordSplitTree → Option (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [], .empty => some (0, 0, 0, 0, 0)
  | [_], .one => some (1, 0, 0, 0, 0)
  | w@(_ :: _ :: _), .lookup =>
    match keyIdx.lookup w with
    | some 0 => some (0, 1, 0, 0, 0)
    | some 1 => some (0, 0, 1, 0, 0)
    | some 2 => some (0, 0, 0, 1, 0)
    | some 3 => some (0, 0, 0, 0, 1)
    | _ => none
  | w@(_ :: b :: rest), .plus1 t =>
    match keyIdx.lookup w with
    | some _ => none
    | none => (evalTreeCounts keyIdx (b :: rest) t).map fun c ↦
        (c.1 + 1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2)
  | w@(a :: b :: rest), .pair k t₁ t₂ =>
    match keyIdx.lookup w with
    | some _ => none
    | none =>
      match (dropFast k (b :: rest)).head? with
      | some c =>
        if c == (a.1, !a.2) then
          match evalTreeCounts keyIdx (takeFast k (b :: rest)) t₁,
                evalTreeCounts keyIdx (dropFast k rest) t₂ with
          | some c₁, some c₂ => some (addCounts c₁ c₂)
          | _, _ => none
        else none
      | none => none
  | _, _ => none

private theorem lookup_map_snd (keyIdx : List (List (Fin 2 × Bool) × ℕ)) (vals : ℕ → ℚ)
    (w : List (Fin 2 × Bool)) :
    (keyIdx.map fun p ↦ (p.1, vals p.2)).lookup w = (keyIdx.lookup w).map vals := by
  induction keyIdx with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.lookup]
    split <;> simp_all

private theorem evalWordSplitTree_eq_of_counts (keyIdx : List (List (Fin 2 × Bool) × ℕ))
    (vals : ℕ → ℚ) :
    ∀ (t : WordSplitTree) (w : List (Fin 2 × Bool)) (c : ℕ × ℕ × ℕ × ℕ × ℕ),
      evalTreeCounts keyIdx w t = some c →
      evalWordSplitTree (keyIdx.map fun p ↦ (p.1, vals p.2)) w t =
        some ((c.1 : ℚ) + c.2.1 * vals 0 + c.2.2.1 * vals 1 +
          c.2.2.2.1 * vals 2 + c.2.2.2.2 * vals 3)
  | .empty, [], c, h => by
    simp only [evalTreeCounts, Option.some.injEq] at h
    subst h
    change some (0 : ℚ) = _
    simp
  | .one, [a], c, h => by
    simp only [evalTreeCounts, Option.some.injEq] at h
    subst h
    change some (1 : ℚ) = _
    simp
  | .lookup, a :: b :: rest, c, h => by
    simp only [evalTreeCounts] at h
    cases hk : keyIdx.lookup (a :: b :: rest) with
    | none => simp [hk] at h
    | some idx =>
      simp only [hk] at h
      let sub := keyIdx.map fun p ↦ (p.1, vals p.2)
      change sub.lookup (a :: b :: rest) = _
      rcases idx with _ | _ | _ | _ | _
      · simp only [Option.some.injEq] at h; subst h
        simp [sub, lookup_map_snd, hk]
      · simp only [Option.some.injEq] at h; subst h
        simp [sub, lookup_map_snd, hk]
      · simp only [Option.some.injEq] at h; subst h
        simp [sub, lookup_map_snd, hk]
      · simp only [Option.some.injEq] at h; subst h
        simp [sub, lookup_map_snd, hk]
      · simp at h
  | .plus1 t, a :: b :: rest, c, h => by
    simp only [evalTreeCounts] at h
    cases hk : keyIdx.lookup (a :: b :: rest) with
    | some _ => simp [hk] at h
    | none =>
      simp only [hk, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      have ih := evalWordSplitTree_eq_of_counts keyIdx vals t (b :: rest) c' hc'
      let sub := keyIdx.map fun p ↦ (p.1, vals p.2)
      change (match sub.lookup (a :: b :: rest) with
        | some _ => none
        | none => (evalWordSplitTree sub (b :: rest) t).map (1 + ·)) = _
      simp only [sub, lookup_map_snd, hk, Option.map_none, ih, Option.map_some, Option.some.injEq]
      push_cast; ring
  | .pair k t₁ t₂, a :: b :: rest, c, h => by
    simp only [evalTreeCounts, dropFast_eq, takeFast_eq, head?_drop_eq] at h
    cases hk : keyIdx.lookup (a :: b :: rest) with
    | some _ => simp [hk] at h
    | none =>
      simp only [hk] at h
      cases hget : (b :: rest)[k]? with
      | none => simp [hget] at h
      | some ch =>
        simp only [hget] at h
        split_ifs at h with hceq
        cases h1 : evalTreeCounts keyIdx ((b :: rest).take k) t₁ with
        | none => simp [h1] at h
        | some c₁ =>
          cases h2 : evalTreeCounts keyIdx (rest.drop k) t₂ with
          | none => simp [h1, h2] at h
          | some c₂ =>
            simp only [h1, h2, Option.some.injEq] at h
            subst h
            have ih1 := evalWordSplitTree_eq_of_counts keyIdx vals t₁ _ c₁ h1
            have ih2 := evalWordSplitTree_eq_of_counts keyIdx vals t₂ _ c₂ h2
            let sub := keyIdx.map fun p ↦ (p.1, vals p.2)
            change (match sub.lookup (a :: b :: rest) with
              | some _ => none
              | none => match (b :: rest)[k]? with
                | some c => if c == (a.1, !a.2) then
                    match evalWordSplitTree sub ((b :: rest).take k) t₁,
                          evalWordSplitTree sub (rest.drop k) t₂ with
                    | some v₁, some v₂ => some (v₁ + v₂)
                    | _, _ => none
                  else none
                | none => none) = _
            simp only [sub, lookup_map_snd, hk, Option.map_none, hget, hceq, ite_true, ih1, ih2,
              Option.some.injEq, addCounts]
            push_cast; ring
  | .empty, _ :: _, _, h => by simp [evalTreeCounts] at h
  | .one, [], _, h | .one, _ :: _ :: _, _, h => by simp [evalTreeCounts] at h
  | .lookup, [], _, h | .lookup, [_], _, h => by simp [evalTreeCounts] at h
  | .plus1 _, [], _, h | .plus1 _, [_], _, h => by simp [evalTreeCounts] at h
  | .pair _ _ _, [], _, h | .pair _ _ _, [_], _, h => by simp [evalTreeCounts] at h

private def gammaWordPat (k : ℕ) : List (Fin 2 × Bool) :=
  (0, true) :: (List.replicate k [(0, true), (1, true), (0, false), (1, false)]).flatten

private theorem gammaWord_toWord_eq_pat {k : ℕ} (hk : 1 ≤ k) :
    (gammaWord k).toWord = gammaWordPat k := by
  rw [toWord_gammaWord hk, toWord_commAB, gammaWordPat]

private theorem cycShifts_gammaWordPat_eq (k : ℕ) (hk : 1 ≤ k) :
    cycShifts (gammaWordPat k) = cycRotations (gammaWordPat k) := by
  rw [← gammaWord_toWord_eq_pat hk]
  exact cycShifts_eq_cycRotations (isCyclicallyReduced_gammaWord hk)

private theorem eval_gamma_by_counts {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (keyIdx : List (List (Fin 2 × Bool) × ℕ)) (vals : ℕ → ℚ)
    (t : WordSplitTree) (c : ℕ × ℕ × ℕ × ℕ × ℕ) (q : ℚ)
    (hc : evalTreeCounts keyIdx (List.replicate n (gammaWordPat k)).flatten t = some c)
    (hq : (c.1 : ℚ) + c.2.1 * vals 0 + c.2.2.1 * vals 1 +
      c.2.2.2.1 * vals 2 + c.2.2.2.2 * vals 3 = q) :
    evalWordSplitTree (keyIdx.map fun p ↦ (p.1, vals p.2)) (gammaWord k ^ n).toWord t =
      some q := by
  rw [toWord_gammaWord_pow hk, gammaWord_toWord_eq_pat hk, ← hq]
  exact evalWordSplitTree_eq_of_counts keyIdx vals t _ c hc

private theorem eval_comm_by_counts (n : ℕ)
    (keyIdx : List (List (Fin 2 × Bool) × ℕ)) (vals : ℕ → ℚ)
    (t : WordSplitTree) (c : ℕ × ℕ × ℕ × ℕ × ℕ) (q : ℚ)
    (hc : evalTreeCounts keyIdx
      (List.replicate n [(0, true), (1, true), (0, false), (1, false)]).flatten t = some c)
    (hq : (c.1 : ℚ) + c.2.1 * vals 0 + c.2.2.1 * vals 1 +
      c.2.2.2.1 * vals 2 + c.2.2.2.2 * vals 3 = q) :
    evalWordSplitTree (keyIdx.map fun p ↦ (p.1, vals p.2)) (commAB ^ n).toWord t =
      some q := by
  rw [toWord_commAB_pow, toWord_commAB, ← hq]
  exact evalWordSplitTree_eq_of_counts keyIdx vals t _ c hc

/-! ### Shared `WordSplitTree` Certificates for Section 3.7 -/

private def treeG2Leaf : WordSplitTree :=
  .pair 6 (.pair 1 .one (.pair 1 .one .empty)) .empty

private def treeG2Head (t : WordSplitTree) : WordSplitTree :=
  .pair 6 (.pair 1 .one (.pair 1 .one .empty)) t

private def treeG2Tail14 : WordSplitTree :=
  .pair 14 (.pair 1 .one (.pair 1 .one treeG2Leaf)) treeG2Leaf

private def treeG2Fold (ks : List ℕ) (base : WordSplitTree) : WordSplitTree :=
  ks.foldl (fun acc k ↦ .pair k (treeG2Head acc) treeG2Leaf) base

private def treeN10_g1_10 : WordSplitTree :=
  .plus1 (.plus1 (.pair 46 (.pair 1 .one (.pair 41
    (.pair 6 (.pair 1 .one (.pair 1 .one .empty))
      (.pair 7 (.pair 1 .one (.pair 2 (.plus1 .one) .empty))
        (.pair 22 (.pair 7 (.pair 1 .one (.pair 2 (.plus1 .one) .empty))
          (.pair 2 (.plus1 .one)
            (.pair 7 (.pair 2 (.plus1 .one) (.pair 1 .one .empty)) .empty)))
          .empty)))
    .empty)) .empty))

private def treeN10_g2_10 : WordSplitTree :=
  .plus1 (.plus1 (.pair 86 (treeG2Head (treeG2Fold [32, 50, 68] treeG2Tail14)) .empty))

private def treeG6_t9Head : WordSplitTree :=
  .pair 9 .lookup (.pair 1 .one .empty)

private def treeG6_t10_5_9 : WordSplitTree :=
  .pair 10 (.pair 1 .one (.pair 5 .lookup .empty)) (.pair 9 .lookup .empty)

private def treeG6_t26_5 (t : WordSplitTree) : WordSplitTree :=
  .pair 26 (.pair 5 .lookup (.pair 14 treeG6_t9Head (.pair 1 .one .empty))) t

private def treeG6_t17_9 (t : WordSplitTree) : WordSplitTree :=
  .pair 17 (.pair 9 .lookup (.pair 1 .one (.pair 1 .one .empty))) t

private def treeG6_b4 : WordSplitTree :=
  let b0 := .pair 17 (.pair 1 .one (.pair 1 .one (.pair 9 .lookup .empty))) .empty
  let b1 := .pair 63 (.pair 38 (.pair 14 treeG6_t9Head (.pair 1 .one b0)) treeG6_t10_5_9) .empty
  let b2 := .pair 121 (.pair 96 (treeG6_t26_5 (.pair 1 .one b1)) treeG6_t10_5_9) .empty
  let b3 := .pair 167 (.pair 142 (treeG6_t17_9 b2) treeG6_t10_5_9) .empty
  .pair 213 (.pair 188 (.pair 14 treeG6_t9Head (.pair 1 .one b3)) treeG6_t10_5_9) .empty

private def treeN10_g6_10 : WordSplitTree :=
  .pair 6 (.pair 1 .one (.pair 1 .one .empty))
    (.pair 1 .one (.pair 14 treeG6_t9Head
      (.pair 221 (.pair 1 .one (.pair 1 .one treeG6_b4)) .empty)))

private def treeN10_comm9 : WordSplitTree :=
  .pair 1 .one (.pair 25 .lookup (.pair 1 .one (.pair 1 .one .empty)))

private def treeN20_g1_18 : WordSplitTree :=
  let t21 := .pair 21 (.pair 6 (.pair 1 .one (.pair 1 .one .empty))
    (.pair 7 (.pair 1 .one (.pair 2 (.plus1 .one) .empty)) (.pair 2 (.plus1 .one) .empty))) .empty
  let t26 := .pair 26 (.pair 1 .one t21) .empty
  let t62 := .pair 62 (.pair 7 (.pair 1 .one (.pair 2 (.plus1 .one) .empty))
    (.pair 2 (.plus1 .one) (.pair 47 (.pair 2 (.plus1 .one) (.pair 41 (.pair 2 (.plus1 .one)
      (.pair 7 (.pair 2 (.plus1 .one) (.pair 1 .one .empty)) t26)) .empty)) .empty))) .empty
  .plus1 (.plus1 (.pair 86 (.pair 1 .one (.pair 81
    (.pair 6 (.pair 1 .one (.pair 1 .one .empty))
      (.pair 7 (.pair 1 .one (.pair 2 (.plus1 .one) .empty)) t62))
    .empty)) .empty))

private def treeN20_g2_20 : WordSplitTree :=
  .plus1 (.plus1 (.pair 176
    (treeG2Head (treeG2Fold [32, 50, 68, 86, 104, 122, 140, 158] treeG2Tail14)) .empty))

private def treeN20_g6_18 : WordSplitTree :=
  let b5 := .pair 271 (.pair 246 (treeG6_t26_5 (.pair 1 .one treeG6_b4)) treeG6_t10_5_9) .empty
  let b6 := .pair 317 (.pair 292 (treeG6_t17_9 b5) treeG6_t10_5_9) .empty
  let b7 := .pair 363 (.pair 338 (.pair 14 treeG6_t9Head (.pair 1 .one b6)) treeG6_t10_5_9) .empty
  let b8 := .pair 421 (.pair 396 (treeG6_t26_5 (.pair 1 .one b7)) treeG6_t10_5_9) .empty
  .pair 6 (.pair 1 .one (.pair 1 .one .empty))
    (.pair 9 .lookup (.pair 1 .one (.pair 426 (.pair 1 .one b8) .empty)))

private def treeN20_comm17 : WordSplitTree :=
  .pair 1 .one (.pair 25 .lookup
    (.pair 33 (.pair 25 .lookup (.pair 1 .one (.pair 1 .one .empty))) (.pair 1 .one .empty)))

private def treeN20_1236_g3_20 : WordSplitTree :=
  let step (t : WordSplitTree) : WordSplitTree :=
    .pair 10 (.pair 5 .lookup (.pair 1 .one .empty)) t
  let leaf : WordSplitTree := .pair 10 (.pair 1 .one (.pair 5 .lookup .empty)) .empty
  let tail : WordSplitTree :=
    .pair 35 (.pair 1 .one (.pair 18 (.pair 1 .one (.pair 1 .one leaf)) leaf)) leaf
  let folded := [61, 87, 113, 139, 165, 191].foldl (fun acc k ↦ .pair k (step acc) leaf) tail
  .pair 10 (.pair 1 .one (.pair 5 .lookup .empty))
    (.pair 10 (.plus1 .lookup)
      (.pair 15 (.pair 10 (.plus1 .lookup) (.pair 1 .one .empty))
        (.pair 217 (step folded) .empty)))

private def treeN20_1236_g6_20 : WordSplitTree :=
  let head (t : WordSplitTree) : WordSplitTree :=
    .pair 21 (.pair 13 .lookup (.pair 1 .one (.pair 1 .one .empty))) t
  let leaf : WordSplitTree :=
    .pair 31 (.pair 1 .one (.pair 13 .lookup .lookup)) (.pair 13 .lookup .empty)
  let base : WordSplitTree := .pair 96 (.pair 46 (head
    (.pair 21 (.pair 1 .one (.pair 1 .one (.pair 13 .lookup .empty))) .empty)) leaf) .empty
  let folded := [(171, 121), (246, 196), (321, 271), (396, 346)].foldl
    (fun acc p ↦ .pair p.1 (.pair p.2 (head acc) leaf) .empty) base
  let outer421 : WordSplitTree :=
    .pair 27 (.pair 1 .one (.pair 9 .lookup .lookup)) (.pair 13 .lookup .lookup)
  .pair 497 (.pair 480 (.pair 421 (head folded) outer421) (.pair 13 .lookup .empty)) .one

private theorem lookupMemo_sub_none_of_len_ne {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (sub : MemoTable) (hsub : ∀ p ∈ sub, p.1.length ≠ 1 + 4 * k₀) :
    ∀ w' ∈ cycShifts (gammaWord k₀).toWord, lookupMemo sub w' = none := by
  intro w' hw'
  have hwlen : w'.length = 1 + 4 * k₀ := by
    rw [cycShifts_length_of_isCyclicallyReduced (isCyclicallyReduced_gammaWord hk₀) hw',
      toWord_gammaWord_length hk₀]
  induction sub with
  | nil => exact lookupMemo_nil w'
  | cons p sub ih =>
    have hne : w' ≠ p.1 := fun h ↦ by
      have hp := hsub p List.mem_cons_self
      rw [← h, hwlen] at hp
      exact hp rfl
    rw [lookupMemo_cons_ne _ hne]
    exact ih fun q hq ↦ hsub q (List.mem_cons_of_mem p hq)

private theorem mem_sub_cycShifts_length {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (x : ℚ) :
    ∀ p ∈ (cycShifts (gammaWord k₀).toWord).map (fun w' ↦ (w', x)), p.1.length = 1 + 4 * k₀ := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨w', hw', rfl⟩
  rw [cycShifts_length_of_isCyclicallyReduced (isCyclicallyReduced_gammaWord hk₀) hw',
    toWord_gammaWord_length hk₀]

private theorem mem_commAB_cycShifts : commAB.toWord ∈ cycShifts commAB.toWord := by
  have hcyc : FreeGroup.IsCyclicallyReduced commAB.toWord := by
    rw [toWord_commAB, FreeGroup.isCyclicallyReduced_iff]
    refine ⟨by rw [FreeGroup.isReduced_iff_reduce_eq]; decide, fun a ha b hb ↦ ?_⟩
    simp only [List.getLast?_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
    subst ha hb; decide
  change commAB.toWord ∈ (List.range (FreeGroup.reduceCyclically commAB.toWord).length).map
    (FreeGroup.reduceCyclically commAB.toWord).rotate
  rw [reduceCyclically_of_isCyclicallyReduced hcyc, List.mem_map]
  refine ⟨0, List.mem_range.mpr (by rw [toWord_commAB]; decide), by simp⟩

/-- Concrete Section 3.7 bound (`N = 10`, `ks = [1, 2, 6]`):
`homogSeqBoundConj (resultsSeq 10 [1, 2, 6]) commAB ≤ 9 / 10`. -/
theorem homogSeqBoundConj_resultsSeq_10_le :
    homogSeqBoundConj (resultsSeq 10 [1, 2, 6]) commAB ≤ 9 / 10 := by
  rw [resultsSeq_def]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  let vals : ℕ → ℚ := fun i ↦ match i with | 0 => 8 / 5 | 1 => 11 / 5 | 2 => 51 / 10 | _ => 0
  let k1 : List (List (Fin 2 × Bool) × ℕ) := (cycRotations (gammaWordPat 1)).map (·, 0)
  let k2 : List (List (Fin 2 × Bool) × ℕ) := k1 ++ (cycRotations (gammaWordPat 2)).map (·, 1)
  let k3 : List (List (Fin 2 × Bool) × ℕ) := k2 ++ (cycRotations (gammaWordPat 6)).map (·, 2)
  have hg1 : (gammaWord 1).toWord = gammaWordPat 1 := gammaWord_toWord_eq_pat (by omega)
  have hg2 : (gammaWord 2).toWord = gammaWordPat 2 := gammaWord_toWord_eq_pat (by omega)
  have hg6 : (gammaWord 6).toWord = gammaWordPat 6 := gammaWord_toWord_eq_pat (by omega)
  have h1 : evalWordSplitTree [] (gammaWord 1 ^ 10).toWord treeN10_g1_10 = some 16 :=
    eval_gamma_by_counts (by omega) 10 [] vals treeN10_g1_10 (16, 0, 0, 0, 0) 16 rfl (by norm_num)
  have m1 := tableBoundMatch_block_of_wordSplitTree tableBoundMatch_nil (gammaWord 1) 10 10
    (by omega) (by omega) (fun _ _ ↦ lookupMemo_nil _) h1 (x := 8 / 5) (by norm_num)
  have hs1 : [] ++ (cycShifts (gammaWord 1).toWord).map (fun w' ↦ (w', (8 : ℚ) / 5)) =
      k1.map fun p ↦ (p.1, vals p.2) := by
    simp [k1, vals, hg1, cycShifts_gammaWordPat_eq 1 (by omega)]
  rw [hs1] at m1
  have h2 : evalWordSplitTree (k1.map fun p ↦ (p.1, vals p.2))
      (gammaWord 2 ^ 10).toWord treeN10_g2_10 = some 22 :=
    eval_gamma_by_counts (by omega) 10 k1 vals treeN10_g2_10 (22, 0, 0, 0, 0) 22 rfl (by norm_num)
  have hs1_len : ∀ p ∈ k1.map (fun p ↦ (p.1, vals p.2)), p.1.length = 5 := by
    simpa [← hs1] using mem_sub_cycShifts_length (k₀ := 1) (by omega) ((8 : ℚ) / 5)
  have m2 := tableBoundMatch_block_of_wordSplitTree m1 (gammaWord 2) 10 10
    (by omega) (by omega)
    (lookupMemo_sub_none_of_len_ne (by omega) _ (fun p hp ↦ by rw [hs1_len p hp]; decide))
    h2 (x := 11 / 5) (by norm_num)
  have hs2 : (k1.map fun p ↦ (p.1, vals p.2)) ++
      (cycShifts (gammaWord 2).toWord).map (fun w' ↦ (w', (11 : ℚ) / 5)) =
      k2.map fun p ↦ (p.1, vals p.2) := by
    simp [k2, vals, hg2, cycShifts_gammaWordPat_eq 2 (by omega)]
  rw [hs2] at m2
  have h6 : evalWordSplitTree (k2.map fun p ↦ (p.1, vals p.2))
      (gammaWord 6 ^ 10).toWord treeN10_g6_10 = some 51 :=
    eval_gamma_by_counts (by omega) 10 k2 vals treeN10_g6_10 (21, 5, 10, 0, 0) 51 rfl
      (by simp [vals]; norm_num)
  have hs2_len : ∀ p ∈ k2.map (fun p ↦ (p.1, vals p.2)), p.1.length ≠ 25 := by
    intro p hp
    rw [← hs2] at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · rw [hs1_len p hp1]; decide
    · rw [mem_sub_cycShifts_length (k₀ := 2) (by omega) (11 / 5) p hp2]; decide
  have m3 := tableBoundMatch_block_of_wordSplitTree m2 (gammaWord 6) 10 10
    (by omega) (by omega) (lookupMemo_sub_none_of_len_ne (by omega) _ hs2_len)
    h6 (x := 51 / 10) (by norm_num)
  have hs3 : (k2.map fun p ↦ (p.1, vals p.2)) ++
      (cycShifts (gammaWord 6).toWord).map (fun w' ↦ (w', (51 : ℚ) / 10)) =
      k3.map fun p ↦ (p.1, vals p.2) := by
    simp [k3, vals, hg6, cycShifts_gammaWordPat_eq 6 (by omega)]
  rw [hs3] at m3
  have hc : evalWordSplitTree (k3.map fun p ↦ (p.1, vals p.2))
      (commAB ^ 9).toWord treeN10_comm9 = some (81 / 10) :=
    eval_comm_by_counts 9 k3 vals treeN10_comm9 (3, 0, 0, 1, 0) (81 / 10) rfl
      (by simp [vals]; norm_num)
  have m4 := homogBlock_of_wordSplitTree m3 commAB 10 9 (by omega) (by omega) hc
  refine homogSeqBoundConj_le_of_commAB ?_
  simp only [List.foldl_append]
  obtain ⟨v, hv, hvle⟩ := m4 commAB.toWord mem_commAB_cycShifts
  exact ⟨v, hv, hvle.trans (by norm_num)⟩

/-- Section 3.7 (`N = 10`, `ks = [1, 2, 6]`): `maxHomogLength commAB ≤ 9 / 10`
(`main.tex:445`). -/
theorem maxHomogLength_commAB_le_nine_tenths : maxHomogLength commAB ≤ (9 : ℝ) / 10 := by
  have h := maxHomogLength_le_homogSeqBoundConj (resultsSeq 10 [1, 2, 6]) commAB
  have hq : (homogSeqBoundConj (resultsSeq 10 [1, 2, 6]) commAB : ℝ) ≤ (9 : ℝ) / 10 := by
    simpa using Rat.cast_le (K := ℝ).mpr homogSeqBoundConj_resultsSeq_10_le
  exact h.trans hq

/-- Concrete Section 3.7 bound (`N = 20`, `ks = [1, 2, 6]`):
`homogSeqBoundConj (resultsSeq 20 [1, 2, 6]) commAB ≤ 328 / 405`. -/
theorem homogSeqBoundConj_resultsSeq_20_le :
    homogSeqBoundConj (resultsSeq 20 [1, 2, 6]) commAB ≤ 328 / 405 := by
  rw [resultsSeq_def]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  let vals : ℕ → ℚ := fun i ↦
    match i with | 0 => 14 / 9 | 1 => 21 / 10 | 2 => 1978 / 405 | _ => 0
  let k1 : List (List (Fin 2 × Bool) × ℕ) := (cycRotations (gammaWordPat 1)).map (·, 0)
  let k2 : List (List (Fin 2 × Bool) × ℕ) := k1 ++ (cycRotations (gammaWordPat 2)).map (·, 1)
  let k3 : List (List (Fin 2 × Bool) × ℕ) := k2 ++ (cycRotations (gammaWordPat 6)).map (·, 2)
  have hg1 : (gammaWord 1).toWord = gammaWordPat 1 := gammaWord_toWord_eq_pat (by omega)
  have hg2 : (gammaWord 2).toWord = gammaWordPat 2 := gammaWord_toWord_eq_pat (by omega)
  have hg6 : (gammaWord 6).toWord = gammaWordPat 6 := gammaWord_toWord_eq_pat (by omega)
  have h1 : evalWordSplitTree [] (gammaWord 1 ^ 18).toWord treeN20_g1_18 = some 28 :=
    eval_gamma_by_counts (by omega) 18 [] vals treeN20_g1_18 (28, 0, 0, 0, 0) 28 rfl (by norm_num)
  have m1 := tableBoundMatch_block_of_wordSplitTree tableBoundMatch_nil (gammaWord 1) 20 18
    (by omega) (by omega) (fun _ _ ↦ lookupMemo_nil _) h1 (x := 14 / 9) (by norm_num)
  have hs1 : [] ++ (cycShifts (gammaWord 1).toWord).map (fun w' ↦ (w', (14 : ℚ) / 9)) =
      k1.map fun p ↦ (p.1, vals p.2) := by
    simp [k1, vals, hg1, cycShifts_gammaWordPat_eq 1 (by omega)]
  rw [hs1] at m1
  have h2 : evalWordSplitTree (k1.map fun p ↦ (p.1, vals p.2))
      (gammaWord 2 ^ 20).toWord treeN20_g2_20 = some 42 :=
    eval_gamma_by_counts (by omega) 20 k1 vals treeN20_g2_20 (42, 0, 0, 0, 0) 42 rfl (by norm_num)
  have hs1_len : ∀ p ∈ k1.map (fun p ↦ (p.1, vals p.2)), p.1.length = 5 := by
    simpa [← hs1] using mem_sub_cycShifts_length (k₀ := 1) (by omega) ((14 : ℚ) / 9)
  have m2 := tableBoundMatch_block_of_wordSplitTree m1 (gammaWord 2) 20 20
    (by omega) (by omega)
    (lookupMemo_sub_none_of_len_ne (by omega) _ (fun p hp ↦ by rw [hs1_len p hp]; decide))
    h2 (x := 21 / 10) (by norm_num)
  have hs2 : (k1.map fun p ↦ (p.1, vals p.2)) ++
      (cycShifts (gammaWord 2).toWord).map (fun w' ↦ (w', (21 : ℚ) / 10)) =
      k2.map fun p ↦ (p.1, vals p.2) := by
    simp [k2, vals, hg2, cycShifts_gammaWordPat_eq 2 (by omega)]
  rw [hs2] at m2
  have h6 : evalWordSplitTree (k2.map fun p ↦ (p.1, vals p.2))
      (gammaWord 6 ^ 18).toWord treeN20_g6_18 = some (3956 / 45) :=
    eval_gamma_by_counts (by omega) 18 k2 vals treeN20_g6_18 (33, 11, 18, 0, 0) (3956 / 45)
      rfl (by simp [vals]; norm_num)
  have hs2_len : ∀ p ∈ k2.map (fun p ↦ (p.1, vals p.2)), p.1.length ≠ 25 := by
    intro p hp
    rw [← hs2] at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · rw [hs1_len p hp1]; decide
    · rw [mem_sub_cycShifts_length (k₀ := 2) (by omega) (21 / 10) p hp2]; decide
  have m3 := tableBoundMatch_block_of_wordSplitTree m2 (gammaWord 6) 20 18
    (by omega) (by omega) (lookupMemo_sub_none_of_len_ne (by omega) _ hs2_len)
    h6 (x := 1978 / 405) (by norm_num)
  have hs3 : (k2.map fun p ↦ (p.1, vals p.2)) ++
      (cycShifts (gammaWord 6).toWord).map (fun w' ↦ (w', (1978 : ℚ) / 405)) =
      k3.map fun p ↦ (p.1, vals p.2) := by
    simp [k3, vals, hg6, cycShifts_gammaWordPat_eq 6 (by omega)]
  rw [hs3] at m3
  have hc : evalWordSplitTree (k3.map fun p ↦ (p.1, vals p.2))
      (commAB ^ 17).toWord treeN20_comm17 = some (5576 / 405) :=
    eval_comm_by_counts 17 k3 vals treeN20_comm17 (4, 0, 0, 2, 0) (5576 / 405) rfl
      (by simp [vals]; norm_num)
  have m4 := homogBlock_of_wordSplitTree m3 commAB 20 17 (by omega) (by omega) hc
  refine homogSeqBoundConj_le_of_commAB ?_
  simp only [List.foldl_append]
  obtain ⟨v, hv, hvle⟩ := m4 commAB.toWord mem_commAB_cycShifts
  exact ⟨v, hv, hvle.trans (by norm_num)⟩

/-- Section 3.7 (`N = 20`, `ks = [1, 2, 6]`): `maxHomogLength commAB ≤ 328 / 405`
(`main.tex:434, 438`). -/
theorem maxHomogLength_commAB_le_328_div_405 : maxHomogLength commAB ≤ (328 : ℝ) / 405 := by
  have h := maxHomogLength_le_homogSeqBoundConj (resultsSeq 20 [1, 2, 6]) commAB
  have hq : (homogSeqBoundConj (resultsSeq 20 [1, 2, 6]) commAB : ℝ) ≤ (328 : ℝ) / 405 := by
    simpa using Rat.cast_le (K := ℝ).mpr homogSeqBoundConj_resultsSeq_20_le
  exact h.trans hq

/-- Concrete Section 3.7 bound (`N = 20`, `ks = [1, 2, 3, 6]`):
`homogSeqBoundConj (resultsSeq 20 [1, 2, 3, 6]) commAB ≤ 59777 / 76500`. -/
theorem homogSeqBoundConj_resultsSeq_20_1236_le :
    homogSeqBoundConj (resultsSeq 20 [1, 2, 3, 6]) commAB ≤ 59777 / 76500 := by
  rw [resultsSeq_def]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  let vals : ℕ → ℚ := fun i ↦
    match i with | 0 => 14 / 9 | 1 => 21 / 10 | 2 => 1207 / 450 | _ => 41777 / 9000
  let k1 : List (List (Fin 2 × Bool) × ℕ) := (cycRotations (gammaWordPat 1)).map (·, 0)
  let k2 : List (List (Fin 2 × Bool) × ℕ) := k1 ++ (cycRotations (gammaWordPat 2)).map (·, 1)
  let k3 : List (List (Fin 2 × Bool) × ℕ) := k2 ++ (cycRotations (gammaWordPat 3)).map (·, 2)
  let k4 : List (List (Fin 2 × Bool) × ℕ) := k3 ++ (cycRotations (gammaWordPat 6)).map (·, 3)
  have hg1 : (gammaWord 1).toWord = gammaWordPat 1 := gammaWord_toWord_eq_pat (by omega)
  have hg2 : (gammaWord 2).toWord = gammaWordPat 2 := gammaWord_toWord_eq_pat (by omega)
  have hg3 : (gammaWord 3).toWord = gammaWordPat 3 := gammaWord_toWord_eq_pat (by omega)
  have hg6 : (gammaWord 6).toWord = gammaWordPat 6 := gammaWord_toWord_eq_pat (by omega)
  have h1 : evalWordSplitTree [] (gammaWord 1 ^ 18).toWord treeN20_g1_18 = some 28 :=
    eval_gamma_by_counts (by omega) 18 [] vals treeN20_g1_18 (28, 0, 0, 0, 0) 28 rfl (by norm_num)
  have m1 := tableBoundMatch_block_of_wordSplitTree tableBoundMatch_nil (gammaWord 1) 20 18
    (by omega) (by omega) (fun _ _ ↦ lookupMemo_nil _) h1 (x := 14 / 9) (by norm_num)
  have hs1 : [] ++ (cycShifts (gammaWord 1).toWord).map (fun w' ↦ (w', (14 : ℚ) / 9)) =
      k1.map fun p ↦ (p.1, vals p.2) := by
    simp [k1, vals, hg1, cycShifts_gammaWordPat_eq 1 (by omega)]
  rw [hs1] at m1
  have h2 : evalWordSplitTree (k1.map fun p ↦ (p.1, vals p.2))
      (gammaWord 2 ^ 20).toWord treeN20_g2_20 = some 42 :=
    eval_gamma_by_counts (by omega) 20 k1 vals treeN20_g2_20 (42, 0, 0, 0, 0) 42 rfl (by norm_num)
  have hs1_len : ∀ p ∈ k1.map (fun p ↦ (p.1, vals p.2)), p.1.length = 5 := by
    simpa [← hs1] using mem_sub_cycShifts_length (k₀ := 1) (by omega) ((14 : ℚ) / 9)
  have m2 := tableBoundMatch_block_of_wordSplitTree m1 (gammaWord 2) 20 20
    (by omega) (by omega)
    (lookupMemo_sub_none_of_len_ne (by omega) _ (fun p hp ↦ by rw [hs1_len p hp]; decide))
    h2 (x := 21 / 10) (by norm_num)
  have hs2 : (k1.map fun p ↦ (p.1, vals p.2)) ++
      (cycShifts (gammaWord 2).toWord).map (fun w' ↦ (w', (21 : ℚ) / 10)) =
      k2.map fun p ↦ (p.1, vals p.2) := by
    simp [k2, vals, hg2, cycShifts_gammaWordPat_eq 2 (by omega)]
  rw [hs2] at m2
  have h3 : evalWordSplitTree (k2.map fun p ↦ (p.1, vals p.2))
      (gammaWord 3 ^ 20).toWord treeN20_1236_g3_20 = some (2414 / 45) :=
    eval_gamma_by_counts (by omega) 20 k2 vals treeN20_1236_g3_20 (23, 17, 2, 0, 0) (2414 / 45)
      rfl (by simp [vals]; norm_num)
  have hs2_len : ∀ p ∈ k2.map (fun p ↦ (p.1, vals p.2)), p.1.length ≠ 13 := by
    intro p hp
    rw [← hs2] at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · rw [hs1_len p hp1]; decide
    · rw [mem_sub_cycShifts_length (k₀ := 2) (by omega) (21 / 10) p hp2]; decide
  have m3 := tableBoundMatch_block_of_wordSplitTree m2 (gammaWord 3) 20 20
    (by omega) (by omega) (lookupMemo_sub_none_of_len_ne (by omega) _ hs2_len)
    h3 (x := 1207 / 450) (by norm_num)
  have hs3 : (k2.map fun p ↦ (p.1, vals p.2)) ++
      (cycShifts (gammaWord 3).toWord).map (fun w' ↦ (w', (1207 : ℚ) / 450)) =
      k3.map fun p ↦ (p.1, vals p.2) := by
    simp [k3, vals, hg3, cycShifts_gammaWordPat_eq 3 (by omega)]
  rw [hs3] at m3
  have h6 : evalWordSplitTree (k3.map fun p ↦ (p.1, vals p.2))
      (gammaWord 6 ^ 20).toWord treeN20_1236_g6_20 = some (41777 / 450) :=
    eval_gamma_by_counts (by omega) 20 k3 vals treeN20_1236_g6_20 (21, 0, 1, 26, 0) (41777 / 450)
      rfl (by simp [vals]; norm_num)
  have hs3_len : ∀ p ∈ k3.map (fun p ↦ (p.1, vals p.2)), p.1.length ≠ 25 := by
    intro p hp
    rw [← hs3, ← hs2] at hp
    rcases List.mem_append.mp hp with hp12 | hp3
    · rcases List.mem_append.mp hp12 with hp1 | hp2
      · rw [hs1_len p hp1]; decide
      · rw [mem_sub_cycShifts_length (k₀ := 2) (by omega) (21 / 10) p hp2]; decide
    · rw [mem_sub_cycShifts_length (k₀ := 3) (by omega) (1207 / 450) p hp3]; decide
  have m4 := tableBoundMatch_block_of_wordSplitTree m3 (gammaWord 6) 20 20
    (by omega) (by omega) (lookupMemo_sub_none_of_len_ne (by omega) _ hs3_len)
    h6 (x := 41777 / 9000) (by norm_num)
  have hs4 : (k3.map fun p ↦ (p.1, vals p.2)) ++
      (cycShifts (gammaWord 6).toWord).map (fun w' ↦ (w', (41777 : ℚ) / 9000)) =
      k4.map fun p ↦ (p.1, vals p.2) := by
    simp [k4, vals, hg6, cycShifts_gammaWordPat_eq 6 (by omega)]
  rw [hs4] at m4
  have hc : evalWordSplitTree (k4.map fun p ↦ (p.1, vals p.2))
      (commAB ^ 17).toWord treeN20_comm17 = some (59777 / 4500) :=
    eval_comm_by_counts 17 k4 vals treeN20_comm17 (4, 0, 0, 0, 2) (59777 / 4500) rfl
      (by simp [vals]; norm_num)
  have m5 := homogBlock_of_wordSplitTree m4 commAB 20 17 (by omega) (by omega) hc
  refine homogSeqBoundConj_le_of_commAB ?_
  simp only [List.foldl_append]
  obtain ⟨v, hv, hvle⟩ := m5 commAB.toWord mem_commAB_cycShifts
  exact ⟨v, hv, hvle.trans (by norm_num)⟩

/-- Section 3.7 (`N = 20`, `ks = [1, 2, 3, 6]`): `maxHomogLength commAB ≤ 59777 / 76500`
(`main.tex:445`). -/
theorem maxHomogLength_commAB_le_59777_div_76500 :
    maxHomogLength commAB ≤ (59777 : ℝ) / 76500 := by
  have h := maxHomogLength_le_homogSeqBoundConj (resultsSeq 20 [1, 2, 3, 6]) commAB
  have hq : (homogSeqBoundConj (resultsSeq 20 [1, 2, 3, 6]) commAB : ℝ) ≤
      (59777 : ℝ) / 76500 := by
    simpa using Rat.cast_le (K := ℝ).mpr homogSeqBoundConj_resultsSeq_20_1236_le
  exact h.trans hq

end SectionResults

end Papers.arxiv_1904_05214
