module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzaneh Ramezani, "Some non-sign-symmetric
   signed graphs with symmetric spectrum", arXiv:1909.06821, https://arxiv.org/abs/1909.06821v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Farzaneh Ramezani,
"Some non-sign-symmetric signed graphs with symmetric spectrum", arXiv:1909.06821 (v1),
https://arxiv.org/abs/1909.06821v1. Original paper copyright (c) 2019 Farzaneh Ramezani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral

/-!
# Cospectral Simple-Graph Pairs for Signed Graph Constructions

Concrete cospectral simple-graph pairs used as ground graphs and rooted factors in
Farzaneh Ramezani, *Some non-sign-symmetric signed graphs with symmetric spectrum*,
`arXiv:1909.06821v1` (`main.tex`).

We construct and establish the structural and spectral properties of three pairs of finite simple
graphs:
1. **Figure 2**: the `7`-vertex cospectrally rooted non-isomorphic pair consisting of
   `fig2G` ($C_6 \oplus K_1$, rooted at cycle vertex `fig2RootU = 0`) and `fig2H` (the subdivided
   star tree $S(2, 2, 2)$, rooted at internal arm vertex `fig2RootV = 1`), both having integer
   characteristic polynomial $X^7 - 6X^5 + 9X^3 - 4X$ and isomorphic `6`-vertex root-deleted
   induced subgraphs ($P_5 \oplus K_1$).
2. **Connected non-bipartite cospectral `6`-vertex pair**: `connCospGraph1` and `connCospGraph2`,
   which are connected, non-bipartite, non-isomorphic simple graphs on `Fin 6` sharing the integer
   characteristic polynomial $X^6 - 7X^4 - 4X^3 + 7X^2 + 4X - 1$.
3. **Disconnected non-bipartite cospectral `8`-vertex pair**: `disconnCospGraph1`
   ($K_3 \oplus K_{1,4}$) and `disconnCospGraph2` ($K_3 \oplus (C_4 \oplus K_1)$), which are
   disconnected, non-bipartite, non-isomorphic, cospectral graphs illustrating why connectivity of
   the factors is needed in the introductory disjoint-union construction of Section 3.

## Main declarations

- **Figure 2 cospectrally rooted pair on `Fin 7`**:
  `fig2G`, `fig2RootU`, `fig2H`, `fig2RootV`, `fig2H_connected`, `not_connected_fig2G`,
  `isEmpty_iso_fig2G_fig2H`, `charpoly_adjMatrix_fig2G_int`, `charpoly_adjMatrix_fig2H_int`,
  `areCospectral_fig2G_fig2H`, `fig2DeletedPerm`, `fig2DeletedIso`,
  `areCospectral_fig2G_delete_fig2H_delete`.
- **Connected non-bipartite cospectral pair on `Fin 6`**:
  `connCospGraph1`, `connCospGraph2`, `connCospGraph1_connected`, `connCospGraph2_connected`,
  `not_isBipartite_connCospGraph1`, `not_isBipartite_connCospGraph2`,
  `isEmpty_iso_connCospGraph1_connCospGraph2`, `charpoly_adjMatrix_connCospGraph1_int`,
  `charpoly_adjMatrix_connCospGraph2_int`, `areCospectral_connCospGraph1_connCospGraph2`.
- **Disconnected non-bipartite cospectral pair on `8` vertices**:
  `disconnCospGraph1`, `disconnCospGraph2`, `not_isBipartite_disconnCospGraph1`,
  `not_isBipartite_disconnCospGraph2`, `isEmpty_iso_disconnCospGraph1_disconnCospGraph2`,
  `areCospectral_disconnCospGraph1_disconnCospGraph2`.

## Source correspondence

`main.tex` (`arXiv:1909.06821v1`):
- Section 3 introductory disjoint-union construction (`main.tex` line 259): `connCospGraph1`,
  `connCospGraph2`, `disconnCospGraph1`, `disconnCospGraph2`.
- Section 3.1 NEPS Cartesian product example (`main.tex` lines 284–285): `connCospGraph1`,
  `connCospGraph2`.
- Section 3.3 Figure 2 (, `main.tex` lines 340–369): `fig2G`, `fig2RootU`, `fig2H`,
  `fig2RootV`, `isEmpty_iso_fig2G_fig2H`, `areCospectral_fig2G_fig2H`, `fig2DeletedIso`,
  `areCospectral_fig2G_delete_fig2H_delete`.

## Formalization Notes

In Section 3 (`main.tex` line 259), the introductory paragraph states that for any two
non-isomorphic, non-bipartite, cospectral graphs $\Gamma_1$ and $\Gamma_2$, the disjoint union
$\Gamma_1^+ \cup \Gamma_2^-$ is not sign-symmetric. When $\Gamma_1$ and $\Gamma_2$ are allowed to
be disconnected and share a common non-bipartite component while differing only on cospectral
bipartite components — as witnessed here by `disconnCospGraph1` ($K_3 \oplus K_{1,4}$) and
`disconnCospGraph2` ($K_3 \oplus (C_4 \oplus K_1)$) — the disjoint union
$\Gamma_1^+ \cup \Gamma_2^-$ can be switching-isomorphic to its negation because bipartite signed
components are sign-symmetric and negation exchanges $K_3^+$ with $K_3^-$. Assuming $\Gamma_1$ and
$\Gamma_2$ are connected (witnessed here by `connCospGraph1` and `connCospGraph2`) prevents
componentwise swapping.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1909_06821

open SimpleGraph

/-! ### Private Linear-Algebraic and Graph Helpers -/

private lemma charpoly_int_eq_of_orthogonal_intertwine {m : Type*} [Fintype m] [DecidableEq m]
    (A S B : Matrix m m ℤ) (d : m → ℤ) (hd : ∀ i, d i ≠ 0)
    (horth : S.transpose * S = Matrix.diagonal d) (hinter : A * S = S * B) :
    A.charpoly = B.charpoly := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let AQ : Matrix m m ℚ := A.map f
  let SQ : Matrix m m ℚ := S.map f
  let BQ : Matrix m m ℚ := B.map f
  let Dinv : Matrix m m ℚ := Matrix.diagonal fun i ↦ (d i : ℚ)⁻¹
  let Sinv : Matrix m m ℚ := Dinv * SQ.transpose
  have hSQ_orth : SQ.transpose * SQ = Matrix.diagonal fun i ↦ (d i : ℚ) := by
    have hmap := congrArg (Matrix.map · f) horth
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply] at hmap
    simpa [SQ, f, Matrix.transpose_map, Matrix.diagonal_map (map_zero f)] using hmap
  have hleft : Sinv * SQ = 1 := by
    rw [show Sinv * SQ = Dinv * (SQ.transpose * SQ) from Matrix.mul_assoc .., hSQ_orth]
    dsimp [Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i
    exact inv_mul_cancel₀ (Int.cast_ne_zero.mpr (hd i))
  have hright : SQ * Sinv = 1 := mul_eq_one_comm.mp hleft
  have hinterQ : AQ * SQ = SQ * BQ := by
    have hmap := congrArg (Matrix.map · f) hinter
    rw [← RingHom.mapMatrix_apply, map_mul, ← RingHom.mapMatrix_apply, map_mul] at hmap
    simpa [AQ, SQ, BQ] using hmap
  have hAQ : AQ = (SQ * BQ) * Sinv := by
    calc AQ = AQ * 1 := (Matrix.mul_one AQ).symm
      _ = AQ * (SQ * Sinv) := by rw [hright]
      _ = (AQ * SQ) * Sinv := (Matrix.mul_assoc AQ SQ Sinv).symm
      _ = (SQ * BQ) * Sinv := by rw [hinterQ]
  change AQ.charpoly = BQ.charpoly
  rw [hAQ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hleft, Matrix.one_mul]

private lemma not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) : ¬ G.IsBipartite := by
  rintro ⟨c⟩
  have h1 : c u ≠ c v := c.valid huv
  have h2 : c v ≠ c w := c.valid hvw
  have h3 : c u ≠ c w := c.valid huw
  generalize c u = cu at h1 h3
  generalize c v = cv at h1 h2
  generalize c w = cw at h2 h3
  fin_cases cu <;> fin_cases cv <;> fin_cases cw <;> simp_all

private lemma connected_of_reachable_center {V : Type*} {G : SimpleGraph V} (c : V)
    (h : ∀ v : V, G.Reachable c v) : G.Connected :=
  { preconnected := fun u v ↦ (h u).symm.trans (h v), nonempty := ⟨c⟩ }

/-! ### 1. Figure 2: Non-Isomorphic Cospectrally Rooted Pair on `Fin 7` -/

/-- The `7`-vertex graph $G \cong C_6 \oplus K_1$ from Figure 2 of `arXiv:1909.06821v1`, where
vertices `0, 1, 2, 3, 4, 5` form a `6`-cycle and `6` is an isolated vertex. -/
def fig2G : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
    (u = 5 ∧ v = 0) ∨ (u = 0 ∧ v = 5)
  symm := ⟨by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
  loopless := ⟨by
    rintro _ (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩

theorem fig2G_adj_iff (u v : Fin 7) :
    fig2G.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
      (u = 5 ∧ v = 0) ∨ (u = 0 ∧ v = 5) := Iff.rfl

/-- Decidable adjacency instance for `fig2G`. -/
instance instDecidableRelFig2GAdj : DecidableRel fig2G.Adj := fun u v ↦ by
  dsimp [fig2G]; infer_instance

@[simp] theorem not_adj_fig2G_six_left (v : Fin 7) : ¬ fig2G.Adj 6 v := by
  fin_cases v <;> decide

@[simp] theorem not_adj_fig2G_six_right (u : Fin 7) : ¬ fig2G.Adj u 6 := by
  fin_cases u <;> decide

/-- The distinguished root vertex `u = 0` of `fig2G` on the `6`-cycle component. -/
def fig2RootU : Fin 7 := 0

theorem fig2RootU_def : fig2RootU = (0 : Fin 7) := rfl

/-- The `7`-vertex subdivided star tree $H = S(2, 2, 2)$ from Figure 2 of `arXiv:1909.06821v1`,
with center `2` and three arms `2-1-0`, `2-3-5`, and `2-4-6`. -/
def fig2H : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4)
  symm := ⟨by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
  loopless := ⟨by
    rintro _ (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩

theorem fig2H_adj_iff (u v : Fin 7) :
    fig2H.Adj u v ↔
      (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
      (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
      (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) := Iff.rfl

/-- Decidable adjacency instance for `fig2H`. -/
instance instDecidableRelFig2HAdj : DecidableRel fig2H.Adj := fun u v ↦ by
  dsimp [fig2H]; infer_instance

/-- The distinguished root vertex `v = 1` of `fig2H`
(internal vertex of arm `2-1-0`). -/
def fig2RootV : Fin 7 := 1

theorem fig2RootV_def : fig2RootV = (1 : Fin 7) := rfl

/-- The subdivided star `fig2H` is connected. -/
theorem fig2H_connected : fig2H.Connected := by
  refine connected_of_reachable_center (2 : Fin 7) fun v ↦ ?_
  have h21 : fig2H.Adj 2 1 := by decide
  have h10 : fig2H.Adj 1 0 := by decide
  have h23 : fig2H.Adj 2 3 := by decide
  have h35 : fig2H.Adj 3 5 := by decide
  have h24 : fig2H.Adj 2 4 := by decide
  have h46 : fig2H.Adj 4 6 := by decide
  fin_cases v
  · exact h21.reachable.trans h10.reachable
  · exact h21.reachable
  · exact Reachable.refl _
  · exact h23.reachable
  · exact h24.reachable
  · exact h23.reachable.trans h35.reachable
  · exact h24.reachable.trans h46.reachable

/-- The graph `fig2G` ($C_6 \oplus K_1$) is disconnected because vertex `6` is isolated. -/
theorem not_connected_fig2G : ¬ fig2G.Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn.preconnected 6 0
  cases p with
  | cons hadj _ => exact not_adj_fig2G_six_left _ hadj

/-- The graphs `fig2G` and `fig2H` from Figure 2 are non-isomorphic. -/
theorem isEmpty_iso_fig2G_fig2H : IsEmpty (fig2G ≃g fig2H) :=
  ⟨fun e ↦ not_connected_fig2G (e.connected_iff.mpr fig2H_connected)⟩

private def fig2Diag : Fin 7 → ℤ
  | 0 => 2
  | 1 => -2
  | 2 => 1
  | 3 => 1
  | 4 => -1
  | 5 => -1
  | 6 => 0

private lemma charpoly_diagonal_fig2Diag :
    (Matrix.diagonal fig2Diag).charpoly =
      Polynomial.X ^ 7 - 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 3 - 4 * Polynomial.X := by
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_seven]
  simp only [fig2Diag, map_ofNat, map_neg, map_one, map_zero, sub_neg_eq_add, sub_zero]
  ring

private def fig2GEigBasis : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![
    ![1,  1,  1,  1,  1,  1, 0],
    ![1, -1,  0,  2,  0, -2, 0],
    ![1,  1, -1,  1, -1,  1, 0],
    ![1, -1, -1, -1,  1,  1, 0],
    ![1,  1,  0, -2,  0, -2, 0],
    ![1, -1,  1, -1, -1,  1, 0],
    ![0,  0,  0,  0,  0,  0, 1]
  ]

private def fig2GNormSq : Fin 7 → ℤ
  | 0 => 6
  | 1 => 6
  | 2 => 4
  | 3 => 12
  | 4 => 4
  | 5 => 12
  | 6 => 1

/-- The integer adjacency characteristic polynomial of `fig2G` is $X^7 - 6X^5 + 9X^3 - 4X$. -/
theorem charpoly_adjMatrix_fig2G_int :
    (fig2G.adjMatrix ℤ).charpoly =
      Polynomial.X ^ 7 - 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 3 - 4 * Polynomial.X := by
  have h := charpoly_int_eq_of_orthogonal_intertwine (fig2G.adjMatrix ℤ) fig2GEigBasis
    (Matrix.diagonal fig2Diag) fig2GNormSq
    (fun i ↦ by fin_cases i <;> decide) (by decide) (by decide)
  exact h.trans charpoly_diagonal_fig2Diag

private def fig2HEigBasis : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![
    ![1,  1,  1,  1,  1,  1, -1],
    ![2, -2,  1,  1, -1, -1,  0],
    ![3,  3,  0,  0,  0,  0,  1],
    ![2, -2, -1,  1,  1, -1,  0],
    ![2, -2,  0, -2,  0,  2,  0],
    ![1,  1, -1,  1, -1,  1, -1],
    ![1,  1,  0, -2,  0, -2, -1]
  ]

private def fig2HNormSq : Fin 7 → ℤ
  | 0 => 24
  | 1 => 24
  | 2 => 4
  | 3 => 12
  | 4 => 4
  | 5 => 12
  | 6 => 4

/-- The integer adjacency characteristic polynomial of `fig2H` is $X^7 - 6X^5 + 9X^3 - 4X$. -/
theorem charpoly_adjMatrix_fig2H_int :
    (fig2H.adjMatrix ℤ).charpoly =
      Polynomial.X ^ 7 - 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 3 - 4 * Polynomial.X := by
  have h := charpoly_int_eq_of_orthogonal_intertwine (fig2H.adjMatrix ℤ) fig2HEigBasis
    (Matrix.diagonal fig2Diag) fig2HNormSq
    (fun i ↦ by fin_cases i <;> decide) (by decide) (by decide)
  exact h.trans charpoly_diagonal_fig2Diag

/-- The `7`-vertex graphs `fig2G` and `fig2H` from Figure 2 are cospectral. -/
theorem areCospectral_fig2G_fig2H : fig2G.AreCospectral fig2H := by
  rw [areCospectral_iff_charpoly_int, charpoly_adjMatrix_fig2G_int, charpoly_adjMatrix_fig2H_int]

/-- Permutation of `Fin 7` sending root `fig2RootU = 0` to `fig2RootV = 1`, path `1-2-3-4-5` to
`5-3-2-4-6`, and isolated vertex `6` to `0`. -/
def fig2DeletedPerm : Equiv.Perm (Fin 7) where
  toFun
    | 0 => 1 | 1 => 5 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 6 | 6 => 0
  invFun
    | 0 => 6 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 1 | 6 => 5
  left_inv w := by fin_cases w <;> rfl
  right_inv w := by fin_cases w <;> rfl

@[simp, grind =] theorem fig2DeletedPerm_zero : fig2DeletedPerm 0 = 1 := rfl
@[simp, grind =] theorem fig2DeletedPerm_one : fig2DeletedPerm 1 = 5 := rfl
@[simp, grind =] theorem fig2DeletedPerm_two : fig2DeletedPerm 2 = 3 := rfl
@[simp, grind =] theorem fig2DeletedPerm_three : fig2DeletedPerm 3 = 2 := rfl
@[simp, grind =] theorem fig2DeletedPerm_four : fig2DeletedPerm 4 = 4 := rfl
@[simp, grind =] theorem fig2DeletedPerm_five : fig2DeletedPerm 5 = 6 := rfl
@[simp, grind =] theorem fig2DeletedPerm_six : fig2DeletedPerm 6 = 0 := rfl

@[simp, grind =] theorem fig2DeletedPerm_symm_zero : fig2DeletedPerm.symm 0 = 6 := rfl
@[simp, grind =] theorem fig2DeletedPerm_symm_one : fig2DeletedPerm.symm 1 = 0 := rfl
@[simp, grind =] theorem fig2DeletedPerm_symm_two : fig2DeletedPerm.symm 2 = 3 := rfl
@[simp, grind =] theorem fig2DeletedPerm_symm_three : fig2DeletedPerm.symm 3 = 2 := rfl
@[simp, grind =] theorem fig2DeletedPerm_symm_four : fig2DeletedPerm.symm 4 = 4 := rfl
@[simp, grind =] theorem fig2DeletedPerm_symm_five : fig2DeletedPerm.symm 5 = 1 := rfl
@[simp, grind =] theorem fig2DeletedPerm_symm_six : fig2DeletedPerm.symm 6 = 5 := rfl

/-- `fig2DeletedPerm` maps every non-root vertex of `fig2G` to a non-root vertex of `fig2H`. -/
theorem fig2DeletedPerm_ne_rootV {w : Fin 7} (hw : w ≠ fig2RootU) :
    fig2DeletedPerm w ≠ fig2RootV := by
  fin_cases w <;> first | exact absurd rfl hw | decide

/-- `fig2DeletedPerm.symm` maps every non-root vertex of `fig2H` to a non-root vertex of `fig2G`. -/
theorem fig2DeletedPerm_symm_ne_rootU {w : Fin 7} (hw : w ≠ fig2RootV) :
    fig2DeletedPerm.symm w ≠ fig2RootU := by
  fin_cases w <;> first | exact absurd rfl hw | decide

/-- Explicit graph isomorphism between the root-deleted induced subgraphs `fig2G - fig2RootU` and
`fig2H - fig2RootV` (both isomorphic to $P_5 \oplus K_1$, mapping path `1-2-3-4-5` to `5-3-2-4-6`
and isolated vertex `6` to `0`). -/
def fig2DeletedIso :
    (fig2G.induce {w : Fin 7 | w ≠ fig2RootU}) ≃g
      (fig2H.induce {w : Fin 7 | w ≠ fig2RootV}) where
  toEquiv :=
    { toFun := fun x ↦ ⟨fig2DeletedPerm x.1, fig2DeletedPerm_ne_rootV x.2⟩
      invFun := fun x ↦ ⟨fig2DeletedPerm.symm x.1, fig2DeletedPerm_symm_ne_rootU x.2⟩
      left_inv := fun x ↦ Subtype.ext (fig2DeletedPerm.left_inv x.1)
      right_inv := fun x ↦ Subtype.ext (fig2DeletedPerm.right_inv x.1) }
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    change fig2H.Adj (fig2DeletedPerm a) (fig2DeletedPerm b) ↔ fig2G.Adj a b
    fin_cases a
    · exact absurd rfl ha
    all_goals
      fin_cases b
      · exact absurd rfl hb
      all_goals decide

@[simp, grind =] theorem coe_fig2DeletedIso_apply (x : {w : Fin 7 | w ≠ fig2RootU}) :
    (fig2DeletedIso x : Fin 7) = fig2DeletedPerm x.1 := rfl

@[simp, grind =] theorem coe_fig2DeletedIso_symm_apply (x : {w : Fin 7 | w ≠ fig2RootV}) :
    (fig2DeletedIso.symm x : Fin 7) = fig2DeletedPerm.symm x.1 := rfl

/-- The root-deleted induced subgraphs `fig2G - fig2RootU` and `fig2H - fig2RootV` are
cospectral, completing the proof that `(fig2G, fig2RootU)` and `(fig2H, fig2RootV)` are
cospectrally rooted. -/
theorem areCospectral_fig2G_delete_fig2H_delete :
    (fig2G.induce {w : Fin 7 | w ≠ fig2RootU}).AreCospectral
      (fig2H.induce {w : Fin 7 | w ≠ fig2RootV}) :=
  fig2DeletedIso.areCospectral

/-! ### 2. Connected Non-Isomorphic Non-Bipartite Cospectral Pair on `Fin 6` -/

/-- First graph of the connected, non-isomorphic, non-bipartite, cospectral `6`-vertex pair:
vertex `0` is adjacent to `1, 2, 3, 4, 5`, together with edges `1-4` and `2-3`. -/
def connCospGraph1 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
    (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
  loopless := ⟨by
    rintro _ (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩

theorem connCospGraph1_adj_iff (u v : Fin 6) :
    connCospGraph1.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
      (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

/-- Decidable adjacency instance for `connCospGraph1`. -/
instance instDecidableRelConnCospGraph1Adj : DecidableRel connCospGraph1.Adj := fun u v ↦ by
  dsimp [connCospGraph1]; infer_instance

/-- Second graph of the connected, non-isomorphic, non-bipartite, cospectral `6`-vertex pair, with
edge set `{(0,2), (0,3), (0,5), (1,2), (1,3), (1,4), (2,3)}`. -/
def connCospGraph2 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
  loopless := ⟨by
    rintro _ (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩

theorem connCospGraph2_adj_iff (u v : Fin 6) :
    connCospGraph2.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

/-- Decidable adjacency instance for `connCospGraph2`. -/
instance instDecidableRelConnCospGraph2Adj : DecidableRel connCospGraph2.Adj := fun u v ↦ by
  dsimp [connCospGraph2]; infer_instance

/-- The `6`-vertex graph `connCospGraph1` is connected. -/
theorem connCospGraph1_connected : connCospGraph1.Connected := by
  refine connected_of_reachable_center (0 : Fin 6) fun v ↦ ?_
  fin_cases v
  · exact Reachable.refl _
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)

/-- The `6`-vertex graph `connCospGraph2` is connected. -/
theorem connCospGraph2_connected : connCospGraph2.Connected := by
  refine connected_of_reachable_center (2 : Fin 6) fun v ↦ ?_
  have h20 : connCospGraph2.Adj 2 0 := by decide
  have h21 : connCospGraph2.Adj 2 1 := by decide
  have h23 : connCospGraph2.Adj 2 3 := by decide
  have h14 : connCospGraph2.Adj 1 4 := by decide
  have h05 : connCospGraph2.Adj 0 5 := by decide
  fin_cases v
  · exact h20.reachable
  · exact h21.reachable
  · exact Reachable.refl _
  · exact h23.reachable
  · exact h21.reachable.trans h14.reachable
  · exact h20.reachable.trans h05.reachable

/-- The graph `connCospGraph1` is not bipartite (vertices `0, 1, 4` form a triangle). -/
theorem not_isBipartite_connCospGraph1 : ¬ connCospGraph1.IsBipartite :=
  not_isBipartite_of_triangle (u := 0) (v := 1) (w := 4) (by decide) (by decide) (by decide)

/-- The graph `connCospGraph2` is not bipartite (vertices `0, 2, 3` form a triangle). -/
theorem not_isBipartite_connCospGraph2 : ¬ connCospGraph2.IsBipartite :=
  not_isBipartite_of_triangle (u := 0) (v := 2) (w := 3) (by decide) (by decide) (by decide)

@[simp, grind =] theorem degree_connCospGraph1_zero : connCospGraph1.degree 0 = 5 := by decide

/-- Every vertex of `connCospGraph2` has degree at most `3`. -/
theorem degree_connCospGraph2_le_three (v : Fin 6) : connCospGraph2.degree v ≤ 3 := by
  fin_cases v <;> decide

/-- The graphs `connCospGraph1` and `connCospGraph2` are non-isomorphic (`degree 0 = 5` in
`connCospGraph1`, whereas every vertex in `connCospGraph2` has degree at most `3`). -/
theorem isEmpty_iso_connCospGraph1_connCospGraph2 : IsEmpty (connCospGraph1 ≃g connCospGraph2) := by
  refine ⟨fun e ↦ ?_⟩
  have hdeg : connCospGraph2.degree (e 0) = 5 := by
    rw [e.degree_eq 0, degree_connCospGraph1_zero]
  have hle := degree_connCospGraph2_le_three (e 0)
  omega

private def connDiag : Fin 3 → ℤ
  | 0 => -1
  | 1 => -1
  | 2 => 1

private lemma charpoly_blockDiag_conn (C : Matrix (Fin 3) (Fin 3) ℤ)
    (hC : C.charpoly = Polynomial.X ^ 3 - Polynomial.X ^ 2 - 5 * Polynomial.X + 1) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.diagonal connDiag) 0 0 C)).charpoly =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 +
        7 * Polynomial.X ^ 2 + 4 * Polynomial.X - 1 := by
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal,
    Fin.prod_univ_three, hC]
  simp only [connDiag, map_neg, map_one, sub_neg_eq_add]
  ring

private def conn1QuotBlock : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![
    ![0, 4, 1],
    ![1, 1, 0],
    ![1, 0, 0]
  ]

private lemma charpoly_conn1QuotBlock :
    conn1QuotBlock.charpoly = Polynomial.X ^ 3 - Polynomial.X ^ 2 - 5 * Polynomial.X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [conn1QuotBlock, Matrix.charmatrix]
  ring

private def conn1Basis : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![0,  0,  0, 1, 0, 0],
    ![1,  0,  1, 0, 1, 0],
    ![0,  1, -1, 0, 1, 0],
    ![0, -1, -1, 0, 1, 0],
    ![-1, 0,  1, 0, 1, 0],
    ![0,  0,  0, 0, 0, 1]
  ]

private def conn1NormSq : Fin 6 → ℤ
  | 0 => 2
  | 1 => 2
  | 2 => 4
  | 3 => 1
  | 4 => 4
  | 5 => 1

/-- The integer adjacency characteristic polynomial of `connCospGraph1` is
$X^6 - 7X^4 - 4X^3 + 7X^2 + 4X - 1$. -/
theorem charpoly_adjMatrix_connCospGraph1_int :
    (connCospGraph1.adjMatrix ℤ).charpoly =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 +
        7 * Polynomial.X ^ 2 + 4 * Polynomial.X - 1 := by
  let B : Matrix (Fin 6) (Fin 6) ℤ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.diagonal connDiag) 0 0 conn1QuotBlock)
  have h := charpoly_int_eq_of_orthogonal_intertwine (connCospGraph1.adjMatrix ℤ) conn1Basis B
    conn1NormSq (fun i ↦ by fin_cases i <;> decide) (by decide) (by decide)
  exact h.trans (charpoly_blockDiag_conn conn1QuotBlock charpoly_conn1QuotBlock)

private def conn2QuotBlock : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![
    ![0, 2, 1],
    ![2, 1, 0],
    ![1, 0, 0]
  ]

private lemma charpoly_conn2QuotBlock :
    conn2QuotBlock.charpoly = Polynomial.X ^ 3 - Polynomial.X ^ 2 - 5 * Polynomial.X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [conn2QuotBlock, Matrix.charmatrix]
  ring

private def conn2Basis : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![0,  1,  1, 1, 0, 0],
    ![0, -1, -1, 1, 0, 0],
    ![1,  0,  0, 0, 1, 0],
    ![-1, 0,  0, 0, 1, 0],
    ![0,  1, -1, 0, 0, 1],
    ![0, -1,  1, 0, 0, 1]
  ]

private def conn2NormSq : Fin 6 → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 4
  | 3 => 2
  | 4 => 2
  | 5 => 2

/-- The integer adjacency characteristic polynomial of `connCospGraph2` is
$X^6 - 7X^4 - 4X^3 + 7X^2 + 4X - 1$. -/
theorem charpoly_adjMatrix_connCospGraph2_int :
    (connCospGraph2.adjMatrix ℤ).charpoly =
      Polynomial.X ^ 6 - 7 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 +
        7 * Polynomial.X ^ 2 + 4 * Polynomial.X - 1 := by
  let B : Matrix (Fin 6) (Fin 6) ℤ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.diagonal connDiag) 0 0 conn2QuotBlock)
  have h := charpoly_int_eq_of_orthogonal_intertwine (connCospGraph2.adjMatrix ℤ) conn2Basis B
    conn2NormSq (fun i ↦ by fin_cases i <;> decide) (by decide) (by decide)
  exact h.trans (charpoly_blockDiag_conn conn2QuotBlock charpoly_conn2QuotBlock)

/-- The connected non-bipartite `6`-vertex graphs `connCospGraph1` and `connCospGraph2` are
cospectral. -/
theorem areCospectral_connCospGraph1_connCospGraph2 :
    connCospGraph1.AreCospectral connCospGraph2 := by
  rw [areCospectral_iff_charpoly_int, charpoly_adjMatrix_connCospGraph1_int,
    charpoly_adjMatrix_connCospGraph2_int]

/-! ### 3. Disconnected Non-Isomorphic Non-Bipartite Cospectral Pair on `8` Vertices -/

/-- Disconnected `8`-vertex graph $K_3 \oplus K_{1,4}$ on `Fin 3 ⊕ (Fin 1 ⊕ Fin 4)`. -/
def disconnCospGraph1 : SimpleGraph (Fin 3 ⊕ (Fin 1 ⊕ Fin 4)) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g completeBipartiteGraph (Fin 1) (Fin 4)

theorem disconnCospGraph1_def :
    disconnCospGraph1 = (⊤ : SimpleGraph (Fin 3)) ⊕g completeBipartiteGraph (Fin 1) (Fin 4) := rfl

/-- Decidable adjacency instance for `disconnCospGraph1`. -/
instance instDecidableRelDisconnCospGraph1Adj : DecidableRel disconnCospGraph1.Adj :=
  inferInstanceAs
    (DecidableRel ((⊤ : SimpleGraph (Fin 3)) ⊕g completeBipartiteGraph (Fin 1) (Fin 4)).Adj)

/-- Disconnected `8`-vertex graph $K_3 \oplus (C_4 \oplus K_1)$ on `Fin 3 ⊕ (Fin 4 ⊕ Fin 1)`. -/
def disconnCospGraph2 : SimpleGraph (Fin 3 ⊕ (Fin 4 ⊕ Fin 1)) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))

theorem disconnCospGraph2_def :
    disconnCospGraph2 = (⊤ : SimpleGraph (Fin 3)) ⊕g (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))) :=
  rfl

/-- Decidable adjacency instance for `disconnCospGraph2`. -/
instance instDecidableRelDisconnCospGraph2Adj : DecidableRel disconnCospGraph2.Adj :=
  inferInstanceAs
    (DecidableRel ((⊤ : SimpleGraph (Fin 3)) ⊕g (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1)))).Adj)

@[simp, grind =] theorem disconnCospGraph1_adj_inl_inl (u v : Fin 3) :
    disconnCospGraph1.Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp [disconnCospGraph1_def]

@[simp, grind =] theorem disconnCospGraph1_adj_inr_inr (u v : Fin 1 ⊕ Fin 4) :
    disconnCospGraph1.Adj (.inr u) (.inr v) ↔ (completeBipartiteGraph (Fin 1) (Fin 4)).Adj u v := by
  simp [disconnCospGraph1_def]

@[simp] theorem not_disconnCospGraph1_adj_inl_inr (u : Fin 3) (v : Fin 1 ⊕ Fin 4) :
    ¬ disconnCospGraph1.Adj (.inl u) (.inr v) := by
  simp [disconnCospGraph1_def]

@[simp] theorem not_disconnCospGraph1_adj_inr_inl (u : Fin 1 ⊕ Fin 4) (v : Fin 3) :
    ¬ disconnCospGraph1.Adj (.inr u) (.inl v) := by
  simp [disconnCospGraph1_def]

@[simp, grind =] theorem disconnCospGraph2_adj_inl_inl (u v : Fin 3) :
    disconnCospGraph2.Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp [disconnCospGraph2_def]

@[simp, grind =] theorem disconnCospGraph2_adj_inr_inr (u v : Fin 4 ⊕ Fin 1) :
    disconnCospGraph2.Adj (.inr u) (.inr v) ↔
      (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).Adj u v := by
  simp [disconnCospGraph2_def]

@[simp] theorem not_disconnCospGraph2_adj_inl_inr (u : Fin 3) (v : Fin 4 ⊕ Fin 1) :
    ¬ disconnCospGraph2.Adj (.inl u) (.inr v) := by
  simp [disconnCospGraph2_def]

@[simp] theorem not_disconnCospGraph2_adj_inr_inl (u : Fin 4 ⊕ Fin 1) (v : Fin 3) :
    ¬ disconnCospGraph2.Adj (.inr u) (.inl v) := by
  simp [disconnCospGraph2_def]

/-- The graph `disconnCospGraph1` is not bipartite because its left summand is $K_3$. -/
theorem not_isBipartite_disconnCospGraph1 : ¬ disconnCospGraph1.IsBipartite :=
  not_isBipartite_of_triangle (u := .inl 0) (v := .inl 1) (w := .inl 2)
    (by decide) (by decide) (by decide)

/-- The graph `disconnCospGraph2` is not bipartite because its left summand is $K_3$. -/
theorem not_isBipartite_disconnCospGraph2 : ¬ disconnCospGraph2.IsBipartite :=
  not_isBipartite_of_triangle (u := .inl 0) (v := .inl 1) (w := .inl 2)
    (by decide) (by decide) (by decide)

@[simp, grind =] theorem degree_disconnCospGraph1_inr_inl_zero :
    disconnCospGraph1.degree (.inr (.inl 0)) = 4 := by decide

/-- Every vertex of `disconnCospGraph2` has degree at most `2`. -/
theorem degree_disconnCospGraph2_le_two (v : Fin 3 ⊕ (Fin 4 ⊕ Fin 1)) :
    disconnCospGraph2.degree v ≤ 2 := by
  rcases v with i | (j | k)
  · fin_cases i <;> decide
  · fin_cases j <;> decide
  · fin_cases k; decide

/-- The disconnected `8`-vertex graphs `disconnCospGraph1` and `disconnCospGraph2` are
non-isomorphic (the center `.inr (.inl 0)` of $K_{1,4}$ in `disconnCospGraph1` has degree `4`,
whereas every vertex of `disconnCospGraph2` has degree at most `2`). -/
theorem isEmpty_iso_disconnCospGraph1_disconnCospGraph2 :
    IsEmpty (disconnCospGraph1 ≃g disconnCospGraph2) := by
  refine ⟨fun e ↦ ?_⟩
  have hdeg : disconnCospGraph2.degree (e (.inr (.inl 0))) = 4 := by
    rw [e.degree_eq (.inr (.inl 0)), degree_disconnCospGraph1_inr_inl_zero]
  have hle := degree_disconnCospGraph2_le_two (e (.inr (.inl 0)))
  omega

/-- The disconnected `8`-vertex graphs `disconnCospGraph1` and `disconnCospGraph2` are cospectral,
combining reflexivity on $K_3$ with the cospectrality of $K_{1,4}$ and $C_4 \oplus K_1$. -/
theorem areCospectral_disconnCospGraph1_disconnCospGraph2 :
    disconnCospGraph1.AreCospectral disconnCospGraph2 :=
  AreCospectral.sum (.refl _) areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot

end Papers.arxiv_1909_06821
