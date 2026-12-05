module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.Defs
public import TauCeti.Combinatorics.RibbonGraph.Genus
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# `𝔽₂` Homology and Kasteleyn Signings on Bipartite Ribbon Graphs

Internal homology, first-return permutation, and Kasteleyn signing infrastructure
for bounded-genus bipartite graphs.
-/

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial TauCeti

public section

namespace Papers.lipics_ipec_2019_3

universe u

/-! ### Bounded-genus bipartite graphs and their permanent family -/

/-- A simple connected bipartite graph on `n + n` vertices embedded on an orientable surface
of genus at most `k`, represented combinatorially as a `TauCeti.BipartiteRibbonGraph`. -/
structure BoundedGenusBipartite (n k : ℕ) where
  /-- The underlying bipartite ribbon graph. -/
  graph : BipartiteRibbonGraph.{0}
  /-- Labelling of black vertices by `Fin n`. -/
  blackEquiv : graph.B ≃ Fin n
  /-- Labelling of white vertices by `Fin n`. -/
  whiteEquiv : graph.W ≃ Fin n
  /-- Connectedness of the ribbon graph (so `graph.genus` is the surface genus). -/
  connected : graph.IsConnected
  /-- Simplicity: at most one edge between any black-white pair. -/
  simple : Function.Injective fun e => (graph.blackEnd e, graph.whiteEnd e)
  /-- The surface genus is at most `k`. -/
  genus_le : graph.genus ≤ k

/-- The bipartite adjacency matrix of a ribbon graph `Γ` with vertex labellings `eB`, `eW`:
entry `(i, j)` is the variable `X_{i, j}` if an edge joins `eB.symm i` to `eW.symm j`,
and `0` otherwise. -/
@[expose] noncomputable def ribbonAdjMatrix (K : Type u) [CommSemiring K] {n : ℕ}
    (Γ : BipartiteRibbonGraph.{0}) (eB : Γ.B ≃ Fin n) (eW : Γ.W ≃ Fin n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) K) :=
  Matrix.of fun i j => by
    classical
    exact if ∃ e : Γ.E, eB (Γ.blackEnd e) = i ∧ eW (Γ.whiteEnd e) = j then
      X (finProdFinEquiv (i, j))
    else 0

theorem ribbonAdjMatrix_apply (K : Type u) [CommSemiring K] {n : ℕ}
    (Γ : BipartiteRibbonGraph.{0}) (eB : Γ.B ≃ Fin n) (eW : Γ.W ≃ Fin n) (i j : Fin n) :
    ribbonAdjMatrix K Γ eB eW i j = by
      classical
      exact if ∃ e : Γ.E, eB (Γ.blackEnd e) = i ∧ eW (Γ.whiteEnd e) = j then
        X (finProdFinEquiv (i, j))
      else 0 := rfl

/-- The signed bipartite adjacency matrix of `Γ` under an edge signing `s : Γ.E → ZMod 2`,
where each edge `e` carries sign `(-1)^{s(e)}`. -/
@[expose] noncomputable def signedRibbonAdjMatrix (K : Type u) [CommRing K] {n : ℕ}
    (Γ : BipartiteRibbonGraph.{0}) (eB : Γ.B ≃ Fin n) (eW : Γ.W ≃ Fin n)
    (s : Γ.E → ZMod 2) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) K) :=
  Matrix.of fun i j => by
    classical
    exact if h : ∃ e : Γ.E, eB (Γ.blackEnd e) = i ∧ eW (Γ.whiteEnd e) = j then
      C (if s (Classical.choose h) = 0 then (1 : K) else -1) * X (finProdFinEquiv (i, j))
    else 0

theorem signedRibbonAdjMatrix_apply (K : Type u) [CommRing K] {n : ℕ}
    (Γ : BipartiteRibbonGraph.{0}) (eB : Γ.B ≃ Fin n) (eW : Γ.W ≃ Fin n)
    (s : Γ.E → ZMod 2) (i j : Fin n) :
    signedRibbonAdjMatrix K Γ eB eW s i j = by
      classical
      exact if h : ∃ e : Γ.E, eB (Γ.blackEnd e) = i ∧ eW (Γ.whiteEnd e) = j then
        C (if s (Classical.choose h) = 0 then (1 : K) else -1) * X (finProdFinEquiv (i, j))
      else 0 := rfl

/-- The permanent polynomial of a bounded-genus bipartite graph `G`. -/
@[expose] noncomputable def genusPermPoly (K : Type u) [CommSemiring K] {n k : ℕ}
    (G : BoundedGenusBipartite n k) : MvPolynomial (Fin (n * n)) K :=
  (ribbonAdjMatrix K G.graph G.blackEquiv G.whiteEquiv).permanent

theorem genusPermPoly_eq (K : Type u) [CommSemiring K] {n k : ℕ}
    (G : BoundedGenusBipartite n k) :
    genusPermPoly K G = (ribbonAdjMatrix K G.graph G.blackEquiv G.whiteEquiv).permanent := rfl

/-- **Example 4.5**: The parameterized family `per^𝒢` of permanents of a family `𝒢` of
bipartite graphs on `n + n` vertices of genus at most `k` (with `per = 1` for `n = 0` and
`0` if no graph is given). -/
@[expose] noncomputable def genusPermFamily (K : Type u) [CommSemiring K]
    (𝒢 : (n k : ℕ) → Option (BoundedGenusBipartite n k)) : ParamPolynomialFamily K where
  vars n := n * n
  poly n k := match 𝒢 n k with
    | some G => genusPermPoly K G
    | none => if n = 0 then 1 else 0

@[simp]
theorem genusPermFamily_vars (K : Type u) [CommSemiring K]
    (𝒢 : (n k : ℕ) → Option (BoundedGenusBipartite n k)) (n : ℕ) :
    (genusPermFamily K 𝒢).vars n = n * n := rfl

theorem genusPermFamily_poly (K : Type u) [CommSemiring K]
    (𝒢 : (n k : ℕ) → Option (BoundedGenusBipartite n k)) (n k : ℕ) :
    (genusPermFamily K 𝒢).poly n k =
      match 𝒢 n k with
      | some G => genusPermPoly K G
      | none => if n = 0 then 1 else 0 := rfl

theorem genusPermFamily_poly_some (K : Type u) [CommSemiring K]
    (𝒢 : (n k : ℕ) → Option (BoundedGenusBipartite n k)) {n k : ℕ}
    {G : BoundedGenusBipartite n k} (h : 𝒢 n k = some G) :
    (genusPermFamily K 𝒢).poly n k = genusPermPoly K G := by
  dsimp only [genusPermFamily]; rw [h]

theorem genusPermFamily_poly_none (K : Type u) [CommSemiring K]
    (𝒢 : (n k : ℕ) → Option (BoundedGenusBipartite n k)) {n k : ℕ}
    (h : 𝒢 n k = none) :
    (genusPermFamily K 𝒢).poly n k = if n = 0 then 1 else 0 := by
  dsimp only [genusPermFamily]; rw [h]; rfl

/-! ### Private combinatorial helpers: first-return permutations -/

section FirstReturn

variable {E : Type*} [Finite E]

private lemma exists_pos_pow_mem (π : Equiv.Perm E) (S : Finset E) (x : S) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) x.1 ∈ S := by
  refine ⟨orderOf π, orderOf_pos π, ?_⟩
  rw [pow_orderOf_eq_one]
  exact x.2

/-- The least positive return time of `x ∈ S` under `π` into `S`. -/
private noncomputable def leastRetTime (π : Equiv.Perm E) (S : Finset E) (x : S) : ℕ := by
  classical
  exact Nat.find (exists_pos_pow_mem π S x)

private lemma leastRetTime_pos (π : Equiv.Perm E) (S : Finset E) (x : S) :
    0 < leastRetTime π S x := by
  classical
  exact (Nat.find_spec (exists_pos_pow_mem π S x)).1

private lemma pow_leastRetTime_mem (π : Equiv.Perm E) (S : Finset E) (x : S) :
    (π ^ leastRetTime π S x) x.1 ∈ S := by
  classical
  exact (Nat.find_spec (exists_pos_pow_mem π S x)).2

private lemma leastRetTime_min (π : Equiv.Perm E) (S : Finset E) (x : S) {k : ℕ}
    (hk0 : 0 < k) (hk : (π ^ k) x.1 ∈ S) : leastRetTime π S x ≤ k := by
  classical
  exact Nat.find_min' (exists_pos_pow_mem π S x) ⟨hk0, hk⟩

private lemma notMem_of_lt_leastRetTime (π : Equiv.Perm E) (S : Finset E) (x : S) {k : ℕ}
    (hk0 : 0 < k) (hkl : k < leastRetTime π S x) : (π ^ k) x.1 ∉ S := fun h =>
  (Nat.not_le_of_gt hkl) (leastRetTime_min π S x hk0 h)

private noncomputable def firstReturnFun (π : Equiv.Perm E) (S : Finset E) (x : S) : S :=
  ⟨(π ^ leastRetTime π S x) x.1, pow_leastRetTime_mem π S x⟩

private lemma firstReturnFun_injective (π : Equiv.Perm E) (S : Finset E) :
    Function.Injective (firstReturnFun π S) := by
  intro x y hxy
  have hval : (π ^ leastRetTime π S x) x.1 = (π ^ leastRetTime π S y) y.1 :=
    congrArg Subtype.val hxy
  set a := leastRetTime π S x
  set b := leastRetTime π S y
  have ha : 0 < a := leastRetTime_pos π S x
  have hb : 0 < b := leastRetTime_pos π S y
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (π ^ (b - a)) y.1 ∈ S := by
        have hstep : (π ^ a) ((π ^ (b - a)) y.1) = (π ^ b) y.1 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        have : (π ^ (b - a)) y.1 = x.1 := (π ^ a).injective (hstep.trans hval.symm)
        rw [this]; exact x.2
      exact absurd (leastRetTime_min π S y (Nat.sub_pos_of_lt hlt) hmem) (by omega)
    · have hmem : (π ^ (a - b)) x.1 ∈ S := by
        have hstep : (π ^ b) ((π ^ (a - b)) x.1) = (π ^ a) x.1 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        have : (π ^ (a - b)) x.1 = y.1 := (π ^ b).injective (hstep.trans hval)
        rw [this]; exact y.2
      exact absurd (leastRetTime_min π S x (Nat.sub_pos_of_lt hgt) hmem) (by omega)
  rw [hab] at hval
  exact Subtype.ext ((π ^ b).injective hval)

/-- The first-return permutation of `π` on a subset `S`. -/
noncomputable def firstReturn (π : Equiv.Perm E) (S : Finset E) : Equiv.Perm S :=
  Equiv.ofBijective (firstReturnFun π S)
    (Finite.injective_iff_bijective.mp (firstReturnFun_injective π S))

private lemma firstReturn_apply_val (π : Equiv.Perm E) (S : Finset E) (x : S) :
    (firstReturn π S x).1 = (π ^ leastRetTime π S x) x.1 := by
  simp only [firstReturn, Equiv.ofBijective_apply, firstReturnFun]

theorem firstReturn_eq_of_mem (π : Equiv.Perm E) (S : Finset E) (x : S)
    (hx : π x.1 ∈ S) : (firstReturn π S x).1 = π x.1 := by
  have h1 : leastRetTime π S x = 1 :=
    le_antisymm (leastRetTime_min π S x Nat.one_pos (by simpa using hx))
      (leastRetTime_pos π S x)
  rw [firstReturn_apply_val, h1, pow_one]

private lemma firstReturn_eq_of_run (π : Equiv.Perm E) (S : Finset E) (x : S) (m : ℕ)
    (hm : 0 < m) (hmem : (π ^ m) x.1 ∈ S)
    (hmiss : ∀ k, 0 < k → k < m → (π ^ k) x.1 ∉ S) :
    (firstReturn π S x).1 = (π ^ m) x.1 := by
  have hle : leastRetTime π S x ≤ m := leastRetTime_min π S x hm hmem
  have hge : m ≤ leastRetTime π S x := by
    by_contra hlt
    exact hmiss _ (leastRetTime_pos π S x) (Nat.lt_of_not_ge hlt) (pow_leastRetTime_mem π S x)
  rw [firstReturn_apply_val, le_antisymm hle hge]

theorem firstReturn_inv (π : Equiv.Perm E) (S : Finset E) :
    (firstReturn π S)⁻¹ = firstReturn π⁻¹ S := by
  have hmul : firstReturn π S * firstReturn π⁻¹ S = 1 := by
    ext y
    change (firstReturn π S (firstReturn π⁻¹ S y)).1 = y.1
    set a := leastRetTime π⁻¹ S y
    have ha : 0 < a := leastRetTime_pos π⁻¹ S y
    set x : S := firstReturn π⁻¹ S y
    have hxa : (π ^ a) x.1 = y.1 := by
      rw [show x.1 = (π⁻¹ ^ a) y.1 from firstReturn_apply_val π⁻¹ S y]
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [firstReturn_eq_of_run π S x a ha (hxa.symm ▸ y.2)]
    · exact hxa
    · intro k hk0 hka hmem
      have hstep : (π⁻¹ ^ (a - k)) y.1 = (π ^ k) x.1 := by
        have h1 : (π ^ (a - k)) ((π ^ k) x.1) = y.1 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hka), hxa]
        rw [← h1, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]
      have hmem' : (π⁻¹ ^ (a - k)) y.1 ∈ S := hstep.symm ▸ hmem
      exact notMem_of_lt_leastRetTime π⁻¹ S y (Nat.sub_pos_of_lt hka) (by omega) hmem'
  exact (eq_inv_of_mul_eq_one_right hmul).symm

theorem firstReturn_isCycleOn (π : Equiv.Perm E) (S : Finset E) {F : Set E}
    (hF : π.IsCycleOn F) :
    (firstReturn π S).IsCycleOn {x : S | x.1 ∈ F} := by
  have hmem_pow : ∀ (m : ℕ) (z : E), z ∈ F → (π ^ m) z ∈ F := by
    intro m
    induction m with
    | zero => intro z hz; simpa using hz
    | succ m ih =>
      intro z hz
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hF.apply_mem_iff.mpr (ih z hz)
  have hmaps : Set.MapsTo (firstReturn π S) {x : S | x.1 ∈ F} {x : S | x.1 ∈ F} := by
    intro x hx
    change (firstReturn π S x).1 ∈ F
    rw [firstReturn_apply_val]
    exact hmem_pow _ _ hx
  refine ⟨⟨hmaps, (firstReturn π S).injective.injOn, ?_⟩, ?_⟩
  · intro y hy
    have hinv_pow : ∀ (m : ℕ) (z : E), z ∈ F → (π⁻¹ ^ m) z ∈ F := by
      intro m
      induction m with
      | zero => intro z hz; simpa using hz
      | succ m ih =>
        intro z hz
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hprev := ih z hz
        rw [← hF.apply_mem_iff]
        simpa using hprev
    refine ⟨(firstReturn π S)⁻¹ y, ?_, by simp⟩
    change ((firstReturn π S)⁻¹ y).1 ∈ F
    rw [firstReturn_inv, firstReturn_apply_val]
    exact hinv_pow _ _ hy
  · intro x hx y hy
    have hsc : π.SameCycle x.1 y.1 := hF.2 hx hy
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
    clear hsc
    revert x hx hm
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro x hx hm
      by_cases hm0 : m = 0
      · subst hm0
        simp only [pow_zero, Equiv.Perm.one_apply] at hm
        have : x = y := Subtype.ext hm
        subst this
        exact Equiv.Perm.SameCycle.refl _ _
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        have ha_le : leastRetTime π S x ≤ m :=
          leastRetTime_min π S x hmpos (hm.symm ▸ y.2)
        have ha_pos : 0 < leastRetTime π S x := leastRetTime_pos π S x
        set x' := firstReturn π S x
        have hx' : x'.1 ∈ F := by
          rw [firstReturn_apply_val]; exact hmem_pow _ _ hx
        have hstep : (π ^ (m - leastRetTime π S x)) x'.1 = y.1 := by
          rw [show x'.1 = (π ^ leastRetTime π S x) x.1 from firstReturn_apply_val π S x]
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel ha_le, hm]
        have h1 : (firstReturn π S).SameCycle x x' :=
          ⟨1, by simp [x']⟩
        have h2 : (firstReturn π S).SameCycle x' y :=
          ih (m - leastRetTime π S x) (by omega) hx' hstep
        exact h1.trans h2

end FirstReturn

/-! ### `𝔽₂` chain complex and homology of a connected bipartite ribbon graph -/

section Homology

variable (Γ : BipartiteRibbonGraph.{0})

/-- The face to the right (white-rotation side) of an edge `e`. -/
@[expose] def facePlus (e : Γ.E) : Γ.Face := Quotient.mk _ e

theorem facePlus_eq (e : Γ.E) : facePlus Γ e = Quotient.mk _ e := rfl

/-- The face to the left (white-rotation image) of an edge `e`. -/
@[expose] def faceMinus (e : Γ.E) : Γ.Face := Quotient.mk _ (Γ.rotW e)

theorem faceMinus_eq_rotB_inv (e : Γ.E) :
    faceMinus Γ e = facePlus Γ (Γ.rotB⁻¹ e) := by
  apply Quotient.sound
  refine ⟨1, ?_⟩
  simp only [zpow_one]
  rw [BipartiteRibbonGraph.facePerm_def, mul_inv_rev, Equiv.Perm.mul_apply]
  simp

theorem faceMinus_rotB (e : Γ.E) :
    faceMinus Γ (Γ.rotB e) = facePlus Γ e := by
  rw [faceMinus_eq_rotB_inv]
  simp

theorem faceMinus_rotW_inv (e : Γ.E) :
    faceMinus Γ (Γ.rotW⁻¹ e) = facePlus Γ e := by
  simp [faceMinus, facePlus]

theorem facePlus_facePerm (e : Γ.E) :
    facePlus Γ (Γ.facePerm e) = facePlus Γ e := by
  symm
  exact Quotient.sound ⟨1, by simp⟩

/-- The `𝔽₂`-boundary map `∂₂ : C₂ →ₗ[ZMod 2] C₁` on faces. -/
@[expose] def d2 : (Γ.Face → ZMod 2) →ₗ[ZMod 2] (Γ.E → ZMod 2) where
  toFun c e := c (facePlus Γ e) + c (faceMinus Γ e)
  map_add' c₁ c₂ := by ext e; simp only [Pi.add_apply]; ring
  map_smul' a c := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem d2_apply (c : Γ.Face → ZMod 2) (e : Γ.E) :
    d2 Γ c e = c (facePlus Γ e) + c (faceMinus Γ e) := rfl

/-- The `𝔽₂`-boundary map `∂₁ : C₁ →ₗ[ZMod 2] C₀` on edges. -/
@[expose] def d1 : (Γ.E → ZMod 2) →ₗ[ZMod 2] (Γ.B ⊕ Γ.W → ZMod 2) where
  toFun z v := match v with
    | Sum.inl b => ∑ e ∈ Finset.univ.filter (fun e => Γ.blackEnd e = b), z e
    | Sum.inr w => ∑ e ∈ Finset.univ.filter (fun e => Γ.whiteEnd e = w), z e
  map_add' z₁ z₂ := by
    ext v
    cases v <;> simp [Finset.sum_add_distrib]
  map_smul' a z := by
    ext v
    cases v <;> simp [Finset.mul_sum]

@[simp]
theorem d1_apply_inl (z : Γ.E → ZMod 2) (b : Γ.B) :
    d1 Γ z (Sum.inl b) = ∑ e ∈ Finset.univ.filter (fun e => Γ.blackEnd e = b), z e := rfl

@[simp]
theorem d1_apply_inr (z : Γ.E → ZMod 2) (w : Γ.W) :
    d1 Γ z (Sum.inr w) = ∑ e ∈ Finset.univ.filter (fun e => Γ.whiteEnd e = w), z e := rfl

/-- The coboundary map `∂₁ᵀ : C₀ →ₗ[ZMod 2] C₁`. -/
private def d1Dual : (Γ.B ⊕ Γ.W → ZMod 2) →ₗ[ZMod 2] (Γ.E → ZMod 2) where
  toFun v e := v (Sum.inl (Γ.blackEnd e)) + v (Sum.inr (Γ.whiteEnd e))
  map_add' v₁ v₂ := by ext e; simp only [Pi.add_apply]; ring
  map_smul' a v := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma d1_comp_d2 : (d1 Γ).comp (d2 Γ) = 0 := by
  ext c v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, d1, d2,
    LinearMap.coe_mk, AddHom.coe_mk]
  cases v with
  | inl b =>
    dsimp only
    rw [Finset.sum_add_distrib]
    have hbij : ∑ e ∈ Finset.univ.filter (fun e => Γ.blackEnd e = b), c (faceMinus Γ e) =
        ∑ e ∈ Finset.univ.filter (fun e => Γ.blackEnd e = b), c (facePlus Γ e) := by
      refine Finset.sum_bij (fun e _ => Γ.rotB⁻¹ e) ?_ ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have := Γ.blackEnd_rotB (Γ.rotB⁻¹ e)
        simp at this
        exact this.symm.trans he.2
      · intro e₁ _ e₂ _ h; exact Γ.rotB⁻¹.injective h
      · intro e he
        rw [Finset.mem_filter] at he
        refine ⟨Γ.rotB e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he.2]⟩, by simp⟩
      · intro e _; rw [faceMinus_eq_rotB_inv]
    rw [hbij]
    exact zmod2_add_self _
  | inr w =>
    dsimp only
    rw [Finset.sum_add_distrib]
    have hbij : ∑ e ∈ Finset.univ.filter (fun e => Γ.whiteEnd e = w), c (faceMinus Γ e) =
        ∑ e ∈ Finset.univ.filter (fun e => Γ.whiteEnd e = w), c (facePlus Γ e) := by
      refine Finset.sum_bij (fun e _ => Γ.rotW e) ?_ ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨Finset.mem_univ _, by simp [he.2]⟩
      · intro e₁ _ e₂ _ h; exact Γ.rotW.injective h
      · intro e he
        rw [Finset.mem_filter] at he
        have hrot : Γ.whiteEnd (Γ.rotW⁻¹ e) = w := by
          have := Γ.whiteEnd_rotW (Γ.rotW⁻¹ e)
          simp at this
          exact this.symm.trans he.2
        exact ⟨Γ.rotW⁻¹ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrot⟩, by simp⟩
      · intro e _; rfl
    rw [hbij]
    exact zmod2_add_self _

theorem d2_range_le_d1_ker : LinearMap.range (d2 Γ) ≤ LinearMap.ker (d1 Γ) := by
  rintro _ ⟨c, rfl⟩
  rw [LinearMap.mem_ker]
  exact congrFun (congrArg DFunLike.coe (d1_comp_d2 Γ)) c

private lemma const_of_rot_invariant (hΓ : Γ.IsConnected) {α : Type*} (φ : Γ.E → α)
    (hB : ∀ e, φ (Γ.rotB e) = φ e) (hW : ∀ e, φ (Γ.rotW e) = φ e) :
    ∀ e₁ e₂ : Γ.E, φ e₁ = φ e₂ := by
  rw [BipartiteRibbonGraph.isConnected_def] at hΓ
  have hInv : ∀ g : Γ.rotationGroup, ∀ e : Γ.E, φ (g.1 e) = φ e := by
    intro g
    have hg : g.1 ∈ Subgroup.closure ({Γ.rotB, Γ.rotW} : Set (Equiv.Perm Γ.E)) := by
      rw [Γ.closure_pair_eq_rotationGroup]
      exact g.2
    refine Subgroup.closure_induction
      (p := fun x _ => ∀ e : Γ.E, φ (x e) = φ e) ?_ ?_ ?_ ?_ hg
    · intro x hx e
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hB e
      · rcases Set.mem_singleton_iff.mp hx with rfl
        exact hW e
    · intro e; rfl
    · intro x y _ _ ihx ihy e
      change φ (x (y e)) = φ e
      rw [ihx, ihy]
    · intro x _ ihx e
      have := ihx (x⁻¹ e)
      simp at this
      exact this.symm
  intro e₁ e₂
  obtain ⟨g, hg⟩ := hΓ.2.exists_smul_eq e₁ e₂
  have hge : g.1 e₁ = e₂ := hg
  rw [← hge, hInv g e₁]

private lemma ker_d2_eq_consts (hΓ : Γ.IsConnected) :
    LinearMap.ker (d2 Γ) = Submodule.span (ZMod 2) {fun _ : Γ.Face => (1 : ZMod 2)} := by
  ext c
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hc
    have hstep : ∀ e : Γ.E, c (facePlus Γ e) = c (faceMinus Γ e) := fun e => by
      have he := congrFun hc e
      simp only [d2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at he
      have : c (facePlus Γ e) + c (faceMinus Γ e) + c (faceMinus Γ e) = c (faceMinus Γ e) := by
        rw [he, zero_add]
      rwa [add_assoc, zmod2_add_self, add_zero] at this
    have hW : ∀ e, c (facePlus Γ (Γ.rotW e)) = c (facePlus Γ e) := fun e => (hstep e).symm
    have hB : ∀ e, c (facePlus Γ (Γ.rotB e)) = c (facePlus Γ e) := fun e => by
      have h1 := hstep (Γ.rotB e)
      rw [faceMinus_rotB] at h1
      exact h1
    obtain ⟨e₀⟩ := (BipartiteRibbonGraph.isConnected_def Γ).mp hΓ |>.1
    refine ⟨c (facePlus Γ e₀), ?_⟩
    ext f
    induction f using Quotient.ind with
    | _ e =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact const_of_rot_invariant Γ hΓ (fun x => c (facePlus Γ x)) hB hW e₀ e
  · rintro ⟨a, rfl⟩
    ext e
    simp only [d2, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, mul_one,
      Pi.zero_apply]
    exact zmod2_add_self a

private lemma finrank_range_d2 (hΓ : Γ.IsConnected) :
    Module.finrank (ZMod 2) (LinearMap.range (d2 Γ)) + 1 = Γ.faceCount := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (d2 Γ)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one] at hrn
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (d2 Γ)) = 1 := by
    rw [ker_d2_eq_consts Γ hΓ]
    have hne : (fun _ : Γ.Face => (1 : ZMod 2)) ≠ 0 := by
      obtain ⟨e₀⟩ := (BipartiteRibbonGraph.isConnected_def Γ).mp hΓ |>.1
      intro h
      exact one_ne_zero (congrFun h (facePlus Γ e₀))
    exact finrank_span_singleton hne
  rw [hker] at hrn
  exact hrn

private lemma dot_d1_eq_dot_d1Dual (v : Γ.B ⊕ Γ.W → ZMod 2) (z : Γ.E → ZMod 2) :
    ∑ x : Γ.B ⊕ Γ.W, v x * d1 Γ z x = ∑ e : Γ.E, d1Dual Γ v e * z e := by
  rw [Fintype.sum_sum_type]
  have hB : ∑ b : Γ.B, v (Sum.inl b) * d1 Γ z (Sum.inl b) =
      ∑ e : Γ.E, v (Sum.inl (Γ.blackEnd e)) * z e := by
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Γ.blackEnd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  have hW : ∑ w : Γ.W, v (Sum.inr w) * d1 Γ z (Sum.inr w) =
      ∑ e : Γ.E, v (Sum.inr (Γ.whiteEnd e)) * z e := by
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Γ.whiteEnd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [hB, hW, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [d1Dual, LinearMap.coe_mk, AddHom.coe_mk, add_mul]

private lemma ker_d1Dual_eq_consts (hΓ : Γ.IsConnected) :
    LinearMap.ker (d1Dual Γ) = Submodule.span (ZMod 2) {fun _ : Γ.B ⊕ Γ.W => (1 : ZMod 2)} := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have heq : ∀ e : Γ.E, v (Sum.inl (Γ.blackEnd e)) = v (Sum.inr (Γ.whiteEnd e)) := fun e => by
      have h := congrFun hv e
      simp only [d1Dual, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
      have h2 : v (Sum.inl (Γ.blackEnd e)) + v (Sum.inr (Γ.whiteEnd e)) +
          v (Sum.inr (Γ.whiteEnd e)) = v (Sum.inr (Γ.whiteEnd e)) := by rw [h, zero_add]
      rwa [add_assoc, zmod2_add_self, add_zero] at h2
    have hB : ∀ e, v (Sum.inl (Γ.blackEnd (Γ.rotB e))) = v (Sum.inl (Γ.blackEnd e)) := fun e => by
      simp
    have hW : ∀ e, v (Sum.inl (Γ.blackEnd (Γ.rotW e))) = v (Sum.inl (Γ.blackEnd e)) := fun e => by
      rw [heq (Γ.rotW e), Γ.whiteEnd_rotW, ← heq e]
    obtain ⟨e₀⟩ := (BipartiteRibbonGraph.isConnected_def Γ).mp hΓ |>.1
    refine ⟨v (Sum.inl (Γ.blackEnd e₀)), ?_⟩
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    cases x with
    | inl b =>
      obtain ⟨e, rfl⟩ := Γ.blackEnd_surjective b
      exact const_of_rot_invariant Γ hΓ (fun x => v (Sum.inl (Γ.blackEnd x))) hB hW e₀ e
    | inr w =>
      obtain ⟨e, rfl⟩ := Γ.whiteEnd_surjective w
      rw [← heq e]
      exact const_of_rot_invariant Γ hΓ (fun x => v (Sum.inl (Γ.blackEnd x))) hB hW e₀ e
  · rintro ⟨a, rfl⟩
    ext e
    simp only [d1Dual, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, mul_one,
      Pi.zero_apply]
    exact zmod2_add_self a

private noncomputable def zmod2DotEquiv (ι : Type) [Fintype ι] :
    (ι → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (ι → ZMod 2) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let toDual : (ι → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (ι → ZMod 2) :=
    { toFun := fun v =>
        { toFun := fun z => ∑ i : ι, v i * z i
          map_add' := fun z₁ z₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a z => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun v₁ v₂ => by
        apply LinearMap.ext; intro z
        change ∑ i : ι, (v₁ i + v₂ i) * z i = (∑ i : ι, v₁ i * z i) + ∑ i : ι, v₂ i * z i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        apply LinearMap.ext; intro z
        change ∑ i : ι, (a * v i) * z i = a * ∑ i : ι, v i * z i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hinj : Function.Injective toDual := by
    intro v₁ v₂ h
    ext i
    have hi := congrArg (fun φ : Module.Dual (ZMod 2) (ι → ZMod 2) => φ (Pi.single i 1)) h
    simpa [toDual, Pi.single_apply] using hi
  exact LinearEquiv.ofBijective toDual
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ZMod 2) (V := ι → ZMod 2)).symm).mp hinj⟩

private lemma finrank_range_eq_of_dot_adjoint {α β : Type} [Fintype α] [Fintype β]
    (f : (α → ZMod 2) →ₗ[ZMod 2] (β → ZMod 2))
    (g : (β → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2))
    (hadj : ∀ v z, ∑ x : β, v x * f z x = ∑ y : α, g v y * z y) :
    Module.finrank (ZMod 2) (LinearMap.range f) = Module.finrank (ZMod 2) (LinearMap.range g) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Restrict `zmod2DotEquiv β` to `LinearMap.range f`
  let ev : (β → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (LinearMap.range f) :=
    (LinearMap.range f).subtype.dualMap.comp (zmod2DotEquiv β).toLinearMap
  have hker : LinearMap.ker ev = LinearMap.ker g := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hv
      ext y
      have h0 : ev v ⟨f (Pi.single y 1), ⟨Pi.single y 1, rfl⟩⟩ = 0 := by rw [hv]; rfl
      have hdot : ∑ x : β, v x * f (Pi.single y 1) x = 0 := h0
      rw [hadj] at hdot
      simpa [Pi.single_apply] using hdot
    · intro hv
      apply LinearMap.ext; rintro ⟨w, ⟨z, rfl⟩⟩
      change ∑ x : β, v x * f z x = 0
      rw [hadj, hv]
      simp
  have hsurj : Function.Surjective ev := by
    intro φ
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
    let proj : (β → ZMod 2) →ₗ[ZMod 2] LinearMap.range f :=
      LinearMap.linearProjOfIsCompl Q (LinearMap.range f).subtype (Submodule.subtype_injective _)
        (by simpa using hQ)
    let ψ : Module.Dual (ZMod 2) (β → ZMod 2) := φ.comp proj
    refine ⟨(zmod2DotEquiv β).symm ψ, ?_⟩
    apply LinearMap.ext; intro w
    simp only [ev, ψ, proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.dualMap_apply, LinearEquiv.apply_symm_apply]
    exact congrArg φ (LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ w)
  have hrn_ev := LinearMap.finrank_range_add_finrank_ker ev
  have hrn_g := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn_ev
  omega

private lemma finrank_ker_d1 (hΓ : Γ.IsConnected) :
    Module.finrank (ZMod 2) (LinearMap.ker (d1 Γ)) +
      (Fintype.card Γ.B + Fintype.card Γ.W) = Fintype.card Γ.E + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (d1 Γ)
  have hrnD := LinearMap.finrank_range_add_finrank_ker (d1Dual Γ)
  have hdimE : Module.finrank (ZMod 2) (Γ.E → ZMod 2) = Fintype.card Γ.E := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one]
  have hdimV : Module.finrank (ZMod 2) (Γ.B ⊕ Γ.W → ZMod 2) =
      Fintype.card Γ.B + Fintype.card Γ.W := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one, Fintype.card_sum]
  have hkerD : Module.finrank (ZMod 2) (LinearMap.ker (d1Dual Γ)) = 1 := by
    rw [ker_d1Dual_eq_consts Γ hΓ]
    have hne : (fun _ : Γ.B ⊕ Γ.W => (1 : ZMod 2)) ≠ 0 := by
      obtain ⟨e₀⟩ := (BipartiteRibbonGraph.isConnected_def Γ).mp hΓ |>.1
      intro h
      exact one_ne_zero (congrFun h (Sum.inl (Γ.blackEnd e₀)))
    exact finrank_span_singleton hne
  have hreq := finrank_range_eq_of_dot_adjoint (d1 Γ) (d1Dual Γ) (dot_d1_eq_dot_d1Dual Γ)
  omega

/-- The first homology space `H₁(Γ; 𝔽₂) = ker ∂₁ / im ∂₂`. -/
abbrev H1 : Type :=
  (LinearMap.ker (d1 Γ)) ⧸ (LinearMap.range (d2 Γ)).comap (LinearMap.ker (d1 Γ)).subtype

theorem finrank_H1 (hΓ : Γ.IsConnected) :
    Module.finrank (ZMod 2) (H1 Γ) = 2 * Γ.genus := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq : Module.finrank (ZMod 2) (H1 Γ) +
      Module.finrank (ZMod 2) ((LinearMap.range (d2 Γ)).comap (LinearMap.ker (d1 Γ)).subtype) =
      Module.finrank (ZMod 2) (LinearMap.ker (d1 Γ)) :=
    Submodule.finrank_quotient_add_finrank
      ((LinearMap.range (d2 Γ)).comap (LinearMap.ker (d1 Γ)).subtype)
  have hcomap : Module.finrank (ZMod 2)
      ((LinearMap.range (d2 Γ)).comap (LinearMap.ker (d1 Γ)).subtype) =
      Module.finrank (ZMod 2) (LinearMap.range (d2 Γ)) := by
    have hle := d2_range_le_d1_ker Γ
    have heq : Submodule.map (LinearMap.ker (d1 Γ)).subtype
        ((LinearMap.range (d2 Γ)).comap (LinearMap.ker (d1 Γ)).subtype) =
        LinearMap.range (d2 Γ) :=
      Submodule.map_comap_eq_of_le (by simpa using hle)
    exact (Submodule.finrank_map_subtype_eq (LinearMap.ker (d1 Γ)) _).symm.trans (by rw [heq])
  rw [hcomap] at hq
  have hd2 := finrank_range_d2 Γ hΓ
  have hd1 := finrank_ker_d1 Γ hΓ
  have hgenus := hΓ.two_sub_two_mul_genus
  rw [BipartiteRibbonGraph.eulerChar_def, BipartiteRibbonGraph.faceCount_def] at hgenus
  rw [BipartiteRibbonGraph.faceCount_def] at hd2
  omega

/-! ### Existence of a Kasteleyn signing `ε : Γ.E → ZMod 2` -/

/-- The half-degree `d(f) = |{e : Γ.E | facePlus e = f}|` of a face `f`. -/
@[expose] noncomputable def faceHalfDeg (f : Γ.Face) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Γ.E => facePlus Γ e = f).card

theorem faceHalfDeg_eq (f : Γ.Face) :
    faceHalfDeg Γ f = by
      classical
      exact (Finset.univ.filter fun e : Γ.E => facePlus Γ e = f).card := rfl

/-- The target face parity `ρ(f) = d(f) + 1 (mod 2)` for a Kasteleyn signing. -/
@[expose] noncomputable def kasteleynTarget (f : Γ.Face) : ZMod 2 :=
  (faceHalfDeg Γ f : ZMod 2) + 1

theorem kasteleynTarget_apply (f : Γ.Face) :
    kasteleynTarget Γ f = (faceHalfDeg Γ f : ZMod 2) + 1 := rfl

private lemma sum_faceHalfDeg : ∑ f : Γ.Face, faceHalfDeg Γ f = Fintype.card Γ.E := by
  classical
  simp only [faceHalfDeg]
  rw [← Finset.card_biUnion]
  · refine congrArg Finset.card ?_
    ext e
    simp
  · intro f₁ _ f₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma sum_kasteleynTarget_eq_zero (hB : Fintype.card Γ.B = Fintype.card Γ.W) :
    ∑ f : Γ.Face, kasteleynTarget Γ f = 0 := by
  simp only [kasteleynTarget, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Nat.cast_sum, sum_faceHalfDeg]
  have hev := Γ.even_eulerChar
  rw [BipartiteRibbonGraph.eulerChar_def, BipartiteRibbonGraph.faceCount_def, hB] at hev
  obtain ⟨m, hm⟩ := hev
  have hcast : ((Fintype.card Γ.E + Fintype.card Γ.Face : ℕ) : ℤ) =
      2 * (Fintype.card Γ.W + Fintype.card Γ.Face - m) := by omega
  have hmod : (Fintype.card Γ.E + Fintype.card Γ.Face : ℤ) % 2 = 0 := by omega
  have hnat : (Fintype.card Γ.E + Fintype.card Γ.Face) % 2 = 0 := by omega
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero hnat

/-- The coboundary adjoint `d2Dual : (Γ.E → ZMod 2) →ₗ[ZMod 2] (Γ.Face → ZMod 2)`. -/
@[expose] noncomputable def d2Dual : (Γ.E → ZMod 2) →ₗ[ZMod 2] (Γ.Face → ZMod 2) where
  toFun ε f := by
    classical
    exact ∑ e ∈ Finset.univ.filter (fun e => facePlus Γ e = f), ε e +
      ∑ e ∈ Finset.univ.filter (fun e => faceMinus Γ e = f), ε e
  map_add' ε₁ ε₂ := by ext f; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' a ε := by
    ext f
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

theorem dot_d2_eq_dot_d2Dual (ε : Γ.E → ZMod 2) (c : Γ.Face → ZMod 2) :
    ∑ e : Γ.E, ε e * d2 Γ c e = ∑ f : Γ.Face, d2Dual Γ ε f * c f := by
  classical
  simp only [d2, d2Dual, LinearMap.coe_mk, AddHom.coe_mk, mul_add, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_fiberwise_of_maps_to (g := facePlus Γ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr (by ext e; simp) fun e he => by rw [(Finset.mem_filter.mp he).2]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := faceMinus Γ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr (by ext e; simp) fun e he => by rw [(Finset.mem_filter.mp he).2]

theorem exists_kasteleyn_signing (hΓ : Γ.IsConnected)
    (hB : Fintype.card Γ.B = Fintype.card Γ.W) :
    ∃ ε : Γ.E → ZMod 2, d2Dual Γ ε = kasteleynTarget Γ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let sumMap : (Γ.Face → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y => ∑ f : Γ.Face, y f
      map_add' := fun y₁ y₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun a y => by simp [Finset.mul_sum] }
  let zeroSum : Submodule (ZMod 2) (Γ.Face → ZMod 2) := LinearMap.ker sumMap
  have hle : LinearMap.range (d2Dual Γ) ≤ zeroSum := by
    rintro _ ⟨ε, rfl⟩
    change ∑ f : Γ.Face, d2Dual Γ ε f = 0
    have h1 := dot_d2_eq_dot_d2Dual Γ ε (fun _ => 1)
    simp only [mul_one] at h1
    rw [← h1]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [d2, zmod2_add_self]
  have hdim_zs : Module.finrank (ZMod 2) zeroSum + 1 = Γ.faceCount := by
    have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one] at hrn
    have hsurj : Function.Surjective sumMap := by
      obtain ⟨e₀⟩ := (BipartiteRibbonGraph.isConnected_def Γ).mp hΓ |>.1
      intro a
      refine ⟨Pi.single (facePlus Γ e₀) a, ?_⟩
      simp [sumMap]
    have hrg : Module.finrank (ZMod 2) (LinearMap.range sumMap) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    rw [hrg] at hrn
    change Module.finrank (ZMod 2) (LinearMap.ker sumMap) + 1 = Fintype.card Γ.Face
    omega
  have hdim_rg : Module.finrank (ZMod 2) (LinearMap.range (d2Dual Γ)) =
      Module.finrank (ZMod 2) zeroSum := by
    have h1 := finrank_range_eq_of_dot_adjoint (d2Dual Γ) (d2 Γ) (fun c ε => by
      have h := dot_d2_eq_dot_d2Dual Γ ε c
      simpa [mul_comm] using h.symm)
    have h2 := finrank_range_d2 Γ hΓ
    omega
  have heq : LinearMap.range (d2Dual Γ) = zeroSum :=
    Submodule.eq_of_le_of_finrank_eq hle hdim_rg
  change kasteleynTarget Γ ∈ LinearMap.range (d2Dual Γ)
  rw [heq]
  exact sum_kasteleynTarget_eq_zero Γ hB

end Homology

end Papers.lipics_ipec_2019_3
