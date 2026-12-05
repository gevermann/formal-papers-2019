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

public import Papers.arxiv_1903_01398.Defs

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Critical Group Order and Endpoint Dichotomy on $\mathcal{P}_{m,n}$

Formalization of the Section 1 critical-group remark for arithmetical structures on
$\mathcal{P}_{m,n}$ (`wagner-glass-2-20-19.tex`,
`arXiv:1903.01398v1`, line 205), proved under standard Lean axioms. Reindexing vertices in path
order $a_m, \dots, a_1, b_1, \dots, b_n$ makes the $(b_n, a_m)$-minor of the Lorenzini Laplacian
upper triangular with diagonal entries $-1$ and one $-2$ at $(b_1, a_1)$, giving
`L.adjugate b_n a_m = 2` and hence `|K| * (a_m * b_n) = 2` via Lorenzini's adjugate formula.

## Main declarations
- Endpoint cofactor: `adjugate_lorenziniLaplacian_endpoints`,
  `adjugate_lorenziniLaplacian_endpoints_symm`.
- Order & dichotomy: `adjugate_lorenziniLaplacian_apply`, `natCard_intCriticalGroup_mul_endpoints`,
  `endpoints_mul_eq_one_or_two`, `natCard_intCriticalGroup_eq_two_of_endpoints_one`,
  `intCriticalGroup_equiv_zmod_two_of_endpoints_one`,
  `natCard_intCriticalGroup_eq_one_of_endpoint_two`,
  `subsingleton_intCriticalGroup_of_endpoint_two`, `isAddCyclic_intCriticalGroup_doubledPath`,
  `intCokernel_doubledPath_equiv_prod_int`, `arithCP_endpoints_dichotomy`.
- Figure 2 witnesses: `fig2SmoothCP32_intCriticalGroup_trivial`,
  `fig2NonSmoothCP15_intCriticalGroup_zmod_two`.

## Source correspondence
- Section 1 (`wagner-glass-2-20-19.tex`, line 205).
-/

public section

namespace Papers.arxiv_1903_01398

open scoped Graph Matrix

/-! ### Path-order reindexing and cofactor evaluation at `(b_n, a_m)` -/

section EndpointCofactor

private def pathOrderEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    V(doubledPathGraph hm hn) ≃ Fin (m + n - 1 + 1) where
  toFun v := match v.1 with
    | Sum.inl i => ⟨m - 1 - i.1, by omega⟩
    | Sum.inr j => ⟨m + j.1, by omega⟩
  invFun k := if h : k.1 < m
    then ⟨Sum.inl ⟨m - 1 - k.1, by omega⟩, trivial⟩
    else ⟨Sum.inr ⟨k.1 - m, by omega⟩, trivial⟩
  left_inv v := by
    rcases v with ⟨i | j, _⟩ <;> apply Subtype.ext <;> dsimp only <;> split_ifs with h
    · exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · exfalso; omega
    · exfalso; omega
    · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv k := by
    by_cases hk : k.1 < m <;> simp only [hk, ↓reduceDIte, Fin.ext_iff] <;> omega

private lemma pathOrderEquiv_symm_of_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {k : Fin (m + n - 1 + 1)} (hk : k.1 < m) :
    (pathOrderEquiv hm hn).symm k = ⟨Sum.inl ⟨m - 1 - k.1, by omega⟩, trivial⟩ := by
  change (if h : k.1 < m then _ else _) = _; split_ifs; rfl

private lemma pathOrderEquiv_symm_of_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {k : Fin (m + n - 1 + 1)} (hk : m ≤ k.1) :
    (pathOrderEquiv hm hn).symm k = ⟨Sum.inr ⟨k.1 - m, by omega⟩, trivial⟩ := by
  change (if h : k.1 < m then _ else _) = _; split_ifs with h <;> [omega; rfl]

private lemma adjMult_pathOrderEquiv_of_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {x y : Fin (m + n - 1 + 1)} (hyx : y.1 + 1 < x.1) :
    adjMult (doubledPathGraph hm hn)
      ((pathOrderEquiv hm hn).symm x).1 ((pathOrderEquiv hm hn).symm y).1 = 0 := by
  by_cases hx : x.1 < m <;> by_cases hy : y.1 < m
  · rw [pathOrderEquiv_symm_of_lt hm hn hx, pathOrderEquiv_symm_of_lt hm hn hy,
      adjMult_doubledPath_inl_inl]; split_ifs with h <;> [ (dsimp only at h; omega) ; rfl ]
  · omega
  · rw [pathOrderEquiv_symm_of_le hm hn (by omega), pathOrderEquiv_symm_of_lt hm hn hy,
      adjMult_doubledPath_inr_inl]; split_ifs with h <;> [ (dsimp only at h; omega) ; rfl ]
  · rw [pathOrderEquiv_symm_of_le hm hn (by omega), pathOrderEquiv_symm_of_le hm hn (by omega),
      adjMult_doubledPath_inr_inr]; split_ifs with h <;> [ (dsimp only at h; omega) ; rfl ]

private lemma adjMult_pathOrderEquiv_succ_castSucc {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r : Fin (m + n - 1)) :
    adjMult (doubledPathGraph hm hn) ((pathOrderEquiv hm hn).symm r.succ).1
      ((pathOrderEquiv hm hn).symm r.castSucc).1 = if r.1 + 1 = m then 2 else 1 := by
  have hsuc : r.succ.1 = r.1 + 1 := Fin.val_succ r
  have hcast : r.castSucc.1 = r.1 := Fin.val_castSucc r
  by_cases h1 : r.1 + 1 < m
  · rw [pathOrderEquiv_symm_of_lt hm hn (by omega), pathOrderEquiv_symm_of_lt hm hn (by omega),
      adjMult_doubledPath_inl_inl]
    dsimp only; simp only [hsuc, hcast]; split_ifs <;> first | rfl | omega
  · by_cases h2 : r.1 + 1 = m
    · rw [pathOrderEquiv_symm_of_le hm hn (by omega), pathOrderEquiv_symm_of_lt hm hn (by omega),
        adjMult_doubledPath_inr_inl]
      dsimp only; simp only [hsuc, hcast]; split_ifs <;> first | rfl | omega
    · rw [pathOrderEquiv_symm_of_le hm hn (by omega), pathOrderEquiv_symm_of_le hm hn (by omega),
        adjMult_doubledPath_inr_inr]
      dsimp only; simp only [hsuc, hcast]; split_ifs <;> first | rfl | omega

/-- In the Lorenzini Laplacian `L` of an arithmetical structure on $\mathcal{P}_{m,n}$, the
`(b_n, a_m)` cofactor equals `2`. -/
theorem adjugate_lorenziniLaplacian_endpoints {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn)) :
    (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)).adjugate
      ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ = 2 := by
  let N := m + n - 1; let e := pathOrderEquiv hm hn
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
    (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)).submatrix e.symm e.symm
  have h0 : e.symm 0 = ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ := by
    rw [pathOrderEquiv_symm_of_lt hm hn (by simp; omega)]; rfl
  have hlast : e.symm (Fin.last N) = ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ := by
    rw [pathOrderEquiv_symm_of_le hm hn (by simp [N]; omega)]
    exact Subtype.ext (congrArg Sum.inr (Fin.ext (by simp [N]; omega)))
  have hMentry : (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)).adjugate
      ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ =
      M.adjugate (Fin.last N) 0 := by
    rw [show M.adjugate =
          (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)).adjugate.submatrix
            e.symm e.symm from Matrix.adjugate_submatrix_equiv_self e.symm _,
      Matrix.submatrix_apply, hlast, h0]
  rw [hMentry, Matrix.adjugate_fin_succ_eq_det_submatrix M (Fin.last N) 0,
    Fin.succAbove_zero, Fin.succAbove_last]
  let S : Matrix (Fin N) (Fin N) ℤ := M.submatrix Fin.succ Fin.castSucc
  have hS_upper : S.IsUpperTriangular := by
    intro r c hcr; have hc : c.1 < r.1 := hcr
    have hlt : c.castSucc.1 + 1 < r.succ.1 := by simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have hvne : e.symm r.succ ≠ e.symm c.castSucc :=
      e.symm.injective.ne fun h ↦ by have := congrArg Fin.val h; omega
    dsimp only [S, M]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply,
      lorenziniLaplacian_apply_ne (doubledPathGraph hm hn) (dVector s) hvne,
      ← adjMult_eq_adjMatrixInt, adjMult_pathOrderEquiv_of_lt hm hn hlt]; simp
  have hS_diag (r : Fin N) : S r r = if r.1 + 1 = m then (-2 : ℤ) else -1 := by
    have hvne : e.symm r.succ ≠ e.symm r.castSucc :=
      e.symm.injective.ne fun h ↦ by have hv := congrArg Fin.val h; simp at hv
    dsimp only [S, M]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply,
      lorenziniLaplacian_apply_ne (doubledPathGraph hm hn) (dVector s) hvne,
      ← adjMult_eq_adjMatrixInt, adjMult_pathOrderEquiv_succ_castSucc hm hn r]
    split_ifs <;> simp
  have hdet : S.det = (-1 : ℤ) ^ N * 2 := by
    rw [Matrix.det_of_isUpperTriangular hS_upper]
    have hcongr : (∏ r : Fin N, S r r) =
        ∏ r : Fin N, ((-1 : ℤ) * if r = ⟨m - 1, by omega⟩ then (2 : ℤ) else 1) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [hS_diag r]
      by_cases h1 : r.1 + 1 = m
      · have h2 : r = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        ring
      · have h2 : r ≠ ⟨m - 1, by omega⟩ :=
          fun h ↦ h1 (by have hval := congrArg Fin.val h; simp at hval; omega)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite_eq']; simp
  have hsign : ((-1 : ℤ) ^ ((0 : Fin (N + 1)) + Fin.last N : ℕ)) = (-1 : ℤ) ^ N := by simp
  change (-1 : ℤ) ^ ((0 : Fin (N + 1)) + Fin.last N : ℕ) * S.det = 2
  rw [hsign, hdet, ← mul_assoc, ← mul_pow]; norm_num

/-- Symmetric companion to `adjugate_lorenziniLaplacian_endpoints`: the `(a_m, b_n)` cofactor of
the Lorenzini Laplacian also equals `2`. -/
theorem adjugate_lorenziniLaplacian_endpoints_symm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn)) :
    (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)).adjugate
      ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ = 2 := by
  have hsymm : (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)).adjugate.IsSymm :=
    (Matrix.isSymm_genLaplacian (doubledPathGraph hm hn).isSymm_adjMatrixInt _).adjugate
  rw [← hsymm.apply]; exact adjugate_lorenziniLaplacian_endpoints hm hn s

end EndpointCofactor

/-! ### Critical group order and endpoint dichotomy -/

section CriticalGroupOrder

/-- Lorenzini's adjugate formula specialized to `lorenziniLaplacian (doubledPathGraph hm hn)
(dVector s)`: every `(v, u)` cofactor equals `|K| * s v * s u`. -/
theorem adjugate_lorenziniLaplacian_apply {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn)) (v u : V(doubledPathGraph hm hn)) :
    (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)).adjugate v u =
      (Nat.card (Matrix.intCriticalGroup
        (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s))) : ℤ) *
        (s.1 v : ℤ) * (s.1 u : ℤ) := by
  let G := doubledPathGraph hm hn
  have hConnG : G.Connected := doubledPathGraph_connected hm hn
  have hConnA : G.adjMatrixInt.adjSupportGraph.Connected :=
    (G.connected_supportGraph_adjMatrixInt_iff).mpr hConnG
  have hCard : 2 ≤ Fintype.card V(G) := by
    rw [Fintype.card_congr (pathOrderEquiv hm hn), Fintype.card_fin]; omega
  have hadj := (isArithStruct_to_matrix G hConnG hCard s).adjugate_eq_natCard_intCriticalGroup_smul
    G.isSymm_adjMatrixInt G.adjMatrixInt_nonneg hConnA
  simpa [lorenziniLaplacian_eq_genLaplacian, Matrix.smul_apply, Matrix.vecMulVec_apply,
    mul_assoc] using congrArg (fun M : Matrix V(G) V(G) ℤ ↦ M v u) hadj

/-- Product identity `|K| * (a_m * b_n) = 2` for any arithmetical structure on
$\mathcal{P}_{m,n}$. -/
theorem natCard_intCriticalGroup_mul_endpoints {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn)) :
    Nat.card (Matrix.intCriticalGroup
      (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s))) *
      (s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ *
        s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩) = 2 := by
  have h1 := adjugate_lorenziniLaplacian_endpoints hm hn s
  have h2 := adjugate_lorenziniLaplacian_apply hm hn s
    ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩
  have hz : ((Nat.card (Matrix.intCriticalGroup
      (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s))) *
      (s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ *
        s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩) : ℕ) : ℤ) = 2 := by
    push_cast; linarith [h1, h2]
  exact Int.ofNat.inj hz

/-- Endpoint and critical-group-order trichotomy on $\mathcal{P}_{m,n}$: either `a_m = b_n = 1`
and `|K| = 2`, or `(a_m, b_n) ∈ {(2, 1), (1, 2)}` and `|K| = 1`. -/
theorem endpoints_mul_eq_one_or_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn)) :
    (s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ = 1 ∧
      s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ = 1 ∧
      Nat.card (Matrix.intCriticalGroup
        (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s))) = 2) ∨
    ((s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ = 2 ∧
        s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ = 1 ∨
      s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ = 1 ∧
        s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ = 2) ∧
      Nat.card (Matrix.intCriticalGroup
        (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s))) = 1) := by
  set K := Nat.card (Matrix.intCriticalGroup
    (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)))
  set a_m := s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩
  set b_n := s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩
  have hprod : K * (a_m * b_n) = 2 := natCard_intCriticalGroup_mul_endpoints hm hn s
  have hs := (isArithStruct_def (doubledPathGraph hm hn) s.1).mp s.2
  have ha : 1 ≤ a_m := hs.1 _; have hb : 1 ≤ b_n := hs.1 _
  have hKle : K ≤ 2 := Nat.le_of_dvd (by decide) ⟨a_m * b_n, hprod.symm⟩
  have hKpos : 1 ≤ K := Nat.pos_of_ne_zero fun hK0 ↦ by rw [hK0, zero_mul] at hprod; omega
  have hmul : a_m * b_n ∣ 2 := ⟨K, by rw [mul_comm]; exact hprod.symm⟩
  have hale : a_m ≤ 2 := Nat.le_of_dvd (by decide) (dvd_trans ⟨b_n, rfl⟩ hmul)
  have hble : b_n ≤ 2 := Nat.le_of_dvd (by decide) (dvd_trans ⟨a_m, mul_comm a_m b_n⟩ hmul)
  rcases (by omega : K = 1 ∨ K = 2) with hK | hK <;>
    rcases (by omega : a_m = 1 ∨ a_m = 2) with ha' | ha' <;>
    rcases (by omega : b_n = 1 ∨ b_n = 2) with hb' | hb' <;> simp_all

/-- When `a_m = 1` and `b_n = 1`, the critical group has order `2`. -/
theorem natCard_intCriticalGroup_eq_two_of_endpoints_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn))
    (ha : s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ = 1)
    (hb : s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ = 1) :
    Nat.card (Matrix.intCriticalGroup
      (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s))) = 2 := by
  simpa [ha, hb] using natCard_intCriticalGroup_mul_endpoints hm hn s

/-- When `a_m = 1` and `b_n = 1`, the critical group is isomorphic to `ZMod 2`. -/
theorem intCriticalGroup_equiv_zmod_two_of_endpoints_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn))
    (ha : s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ = 1)
    (hb : s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ = 1) :
    Nonempty (Matrix.intCriticalGroup
      (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)) ≃+ ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨addEquivOfPrimeCardEq (p := 2)
    (natCard_intCriticalGroup_eq_two_of_endpoints_one hm hn s ha hb) (Nat.card_zmod 2)⟩

/-- When `a_m = 2` or `b_n = 2`, the critical group has order `1`. -/
theorem natCard_intCriticalGroup_eq_one_of_endpoint_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn))
    (h : s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ = 2 ∨
      s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ = 2) :
    Nat.card (Matrix.intCriticalGroup
      (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s))) = 1 := by
  rcases endpoints_mul_eq_one_or_two hm hn s with ⟨ha1, hb1, _⟩ | ⟨_, hcard⟩
  · rcases h with ha2 | hb2 <;> omega
  · exact hcard

/-- When `a_m = 2` or `b_n = 2`, the critical group is trivial (`Subsingleton`). -/
theorem subsingleton_intCriticalGroup_of_endpoint_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn))
    (h : s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ = 2 ∨
      s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ = 2) :
    Subsingleton (Matrix.intCriticalGroup
      (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s))) :=
  (Nat.card_eq_one_iff_unique.mp (natCard_intCriticalGroup_eq_one_of_endpoint_two hm hn s h)).1

/-- Every arithmetical structure on $\mathcal{P}_{m,n}$ has an additive cyclic critical group
(either `ZMod 2` or trivial). -/
theorem isAddCyclic_intCriticalGroup_doubledPath {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn)) :
    IsAddCyclic (Matrix.intCriticalGroup
      (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s))) := by
  rcases endpoints_mul_eq_one_or_two hm hn s with ⟨ha, hb, _⟩ | ⟨hpair, _⟩
  · obtain ⟨e⟩ := intCriticalGroup_equiv_zmod_two_of_endpoints_one hm hn s ha hb
    exact e.isAddCyclic.mpr inferInstance
  · have htwo : s.1 ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩ = 2 ∨
        s.1 ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩ = 2 := by
      rcases hpair with ⟨ha2, _⟩ | ⟨_, hb2⟩ <;> [exact Or.inl ha2; exact Or.inr hb2]
    have _ := subsingleton_intCriticalGroup_of_endpoint_two hm hn s htwo
    exact isAddCyclic_of_subsingleton

/-- Arm-pair corollary: for every `p : ArithCP m n`, either `a_m = b_n = 1` or
`(a_m, b_n) ∈ {(2, 1), (1, 2)}`. -/
theorem arithCP_endpoints_dichotomy {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (p : ArithCP m n) :
    (p.1.1 ⟨m - 1, by omega⟩ = 1 ∧ p.1.2 ⟨n - 1, by omega⟩ = 1) ∨
      (p.1.1 ⟨m - 1, by omega⟩ = 2 ∧ p.1.2 ⟨n - 1, by omega⟩ = 1) ∨
      (p.1.1 ⟨m - 1, by omega⟩ = 1 ∧ p.1.2 ⟨n - 1, by omega⟩ = 2) := by
  let s := (arithStructDoubledPathEquiv hm hn).symm p
  have hs := endpoints_mul_eq_one_or_two hm hn s
  have hsymm := congrFun (arithStructDoubledPathEquiv_symm_apply hm hn p)
  rw [hsymm ⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩,
    hsymm ⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩] at hs
  rcases hs with ⟨h1, h2, _⟩ | ⟨hpair, _⟩ <;> [exact Or.inl ⟨h1, h2⟩; exact Or.inr hpair]

/-- For every arithmetical structure on $\mathcal{P}_{m,n}$, the full integer cokernel
$\mathbb{Z}^{m+n} / \mathrm{im}\, L(G, \mathbf{d})$ (`Matrix.intCokernel`) splits
non-canonically as `Matrix.intCriticalGroup L × ℤ`. -/
theorem intCokernel_doubledPath_equiv_prod_int {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (s : ArithStruct (doubledPathGraph hm hn)) :
    Nonempty (Matrix.intCokernel (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)) ≃+
      Matrix.intCriticalGroup (lorenziniLaplacian (doubledPathGraph hm hn) (dVector s)) × ℤ) := by
  let G := doubledPathGraph hm hn
  let M := lorenziniLaplacian G (dVector s)
  let R : V(G) → ℤ := fun v ↦ (s.1 v : ℤ)
  have hM : M.IsSymm := Matrix.isSymm_genLaplacian G.isSymm_adjMatrixInt _
  have hker : M *ᵥ R = 0 := lorenziniLaplacian_dVector_mulVec G s
  have hConnG : G.Connected := doubledPathGraph_connected hm hn
  have hConnA : G.adjMatrixInt.adjSupportGraph.Connected :=
    (G.connected_supportGraph_adjMatrixInt_iff).mpr hConnG
  have hCard : 2 ≤ Fintype.card V(G) := by
    rw [Fintype.card_congr (pathOrderEquiv hm hn), Fintype.card_fin]; omega
  have : Nonempty V(G) := ⟨⟨Sum.inl ⟨0, by omega⟩, trivial⟩⟩
  have hs_mat := isArithStruct_to_matrix G hConnG hCard s
  have hdet : M.det = 0 := hs_mat.det_eq_zero
  have hadj : M.adjugate ≠ 0 :=
    hs_mat.adjugate_ne_zero G.isSymm_adjMatrixInt G.adjMatrixInt_nonneg hConnA
  have hex : ∃ i : V(G), (R i).natAbs = 1 := by
    rcases endpoints_mul_eq_one_or_two hm hn s with ⟨ha, _, _⟩ | ⟨⟨_, hb⟩ | ⟨ha, _⟩, _⟩
    · exact ⟨⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩, by simp [R, ha]⟩
    · exact ⟨⟨Sum.inr ⟨n - 1, by omega⟩, trivial⟩, by simp [R, hb]⟩
    · exact ⟨⟨Sum.inl ⟨m - 1, by omega⟩, trivial⟩, by simp [R, ha]⟩
  obtain ⟨i, hi⟩ := hex
  exact ⟨(Matrix.intCokernelEquivSubmatrixNeProdInt hM hker hi).trans
    ((Matrix.intCriticalGroupEquivCokernelSubmatrixNeCorankOne hM hdet hadj hker hi).symm.prodCongr
      (AddEquiv.refl ℤ))⟩

end CriticalGroupOrder

/-! ### Critical group witnesses on Figure 2 examples -/

section Figure2Witnesses

/-- `fig2SmoothCP32` on $\mathcal{P}_{3,2}$ (`a₃ = 2`, `b₂ = 1`) has trivial critical group of
order `1`. -/
theorem fig2SmoothCP32_intCriticalGroup_trivial :
    Nat.card (Matrix.intCriticalGroup (lorenziniLaplacian
      (doubledPathGraph (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)) (dVector fig2SmoothCP32))) = 1 ∧
    Subsingleton (Matrix.intCriticalGroup (lorenziniLaplacian
      (doubledPathGraph (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)) (dVector fig2SmoothCP32))) := by
  have ha : fig2SmoothCP32.1 ⟨Sum.inl ⟨3 - 1, by decide⟩, trivial⟩ = 2 := by
    have h := congrArg Prod.fst
      ((arithStructDoubledPathEquiv_apply _ _ fig2SmoothCP32).symm.trans fig2SmoothCP32_def)
    simpa using congrFun h ⟨2, by decide⟩
  exact ⟨natCard_intCriticalGroup_eq_one_of_endpoint_two (by decide) (by decide) fig2SmoothCP32
      (Or.inl ha),
    subsingleton_intCriticalGroup_of_endpoint_two (by decide) (by decide) fig2SmoothCP32
      (Or.inl ha)⟩

/-- `fig2NonSmoothCP15` on $\mathcal{P}_{1,5}$ (`a₁ = 1`, `b₅ = 1`) has critical group of order
`2` isomorphic to `ZMod 2`. -/
theorem fig2NonSmoothCP15_intCriticalGroup_zmod_two :
    Nat.card (Matrix.intCriticalGroup (lorenziniLaplacian
      (doubledPathGraph (by decide : 1 ≤ 1) (by decide : 1 ≤ 5))
      (dVector fig2NonSmoothCP15))) = 2 ∧
    Nonempty (Matrix.intCriticalGroup (lorenziniLaplacian
      (doubledPathGraph (by decide : 1 ≤ 1) (by decide : 1 ≤ 5))
      (dVector fig2NonSmoothCP15)) ≃+ ZMod 2) := by
  have heq := (arithStructDoubledPathEquiv_apply _ _ fig2NonSmoothCP15).symm.trans
    fig2NonSmoothCP15_def
  have ha : fig2NonSmoothCP15.1 ⟨Sum.inl ⟨1 - 1, by decide⟩, trivial⟩ = 1 := by
    simpa using congrFun (congrArg Prod.fst heq) ⟨0, by decide⟩
  have hb : fig2NonSmoothCP15.1 ⟨Sum.inr ⟨5 - 1, by decide⟩, trivial⟩ = 1 := by
    simpa using congrFun (congrArg Prod.snd heq) ⟨4, by decide⟩
  exact ⟨natCard_intCriticalGroup_eq_two_of_endpoints_one (by decide) (by decide) fig2NonSmoothCP15
      ha hb,
    intCriticalGroup_equiv_zmod_two_of_endpoints_one (by decide) (by decide) fig2NonSmoothCP15
      ha hb⟩

end Figure2Witnesses

end Papers.arxiv_1903_01398
