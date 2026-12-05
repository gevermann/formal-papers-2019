module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Barak, Pravesh K. Kothari, and David
   Steurer, "Small-Set Expansion in Shortcode Graph and the 2-to-2 Conjecture",
   lipics-itcs-2019-9, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_9.Homomorphism
import Papers.lipics_itcs_2019_9.Completeness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Projection Density and `GL_n(𝔽₂)` Transitivity (Section 3.2)

This module proves:
1. The Euler-product lower bound `∏_{i=1}^k (1 - 2^{-i}) ≥ 288 / 1000` for all `k : ℕ`.
2. Transitivity of `GL_n(𝔽₂)` (`BasisEquiv n`) on vertices and directed edges of `𝒢(ℓ, n)`,
   together with complement/equiv helpers for subspaces over `𝔽₂`.
3. The unified subspace-projection density theorem: for any `Q, W ≤ 𝔽₂ⁿ` and basis `B` such that
   `grassmannNiceSet ℓ n Q W ∩ fullProjSet hℓn B` is nonempty, at least a `288 / 1000` fraction
   of `grassmannNiceSet ℓ n Q W` lies in `fullProjSet hℓn B`.
4. **Lemma 19 (Part 1)**: specializing to `(Q, W) = (⊥, ⊤)`, at least a `288 / 1000` fraction of
   all vertices of `𝒢(ℓ, n)` lie in `𝒱_ℓ(B)` for every `ℓ ≤ n` and every basis `B`.
-/

namespace Papers.lipics_itcs_2019_9

open scoped BigOperators Matrix

/-! ### 1. Finite `𝔽₂`-Vector Space Cardinality & Euler Product Bound -/

/-- A finite-dimensional `𝔽₂`-vector space of dimension `d` has cardinality `2 ^ d`. -/
public theorem card_eq_two_pow_finrank (M : Type*) [AddCommGroup M] [Module (ZMod 2) M]
    [Fintype M] : Fintype.card M = 2 ^ Module.finrank (ZMod 2) M := by
  let b := Module.finBasis (ZMod 2) M
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Partition of a finite type by a predicate. -/
public theorem card_filter_not_add_card_filter {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] [DecidablePred fun x ↦ ¬p x] :
    (Finset.univ.filter fun x : α ↦ ¬p x).card + (Finset.univ.filter p).card =
      Fintype.card α := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x : α, (if ¬p x then 1 else 0) + (if p x then 1 else 0) = 1 := fun x ↦ by
    by_cases hx : p x <;> simp [hx]
  simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- Weierstrass / union-bound product inequality: if `0 ≤ f i ≤ 1`, then
`1 - ∑ f i ≤ ∏ (1 - f i)`. -/
private lemma one_sub_sum_le_prod_one_sub (m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i < m, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ Finset.range m, f i ≤ ∏ i ∈ Finset.range m, (1 - f i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hfk := hf k (Nat.lt_succ_self k)
    have hih := ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
    have h1 : 0 ≤ 1 - f k := by linarith
    have h2 : (1 - ∑ i ∈ Finset.range k, f i) * (1 - f k) ≤
        (∏ i ∈ Finset.range k, (1 - f i)) * (1 - f k) :=
      mul_le_mul_of_nonneg_right hih h1
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, f i :=
      Finset.sum_nonneg fun i hi ↦ (hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).1
    have hmul_nn : 0 ≤ (∑ i ∈ Finset.range k, f i) * f k := mul_nonneg hsum_nn hfk.1
    linarith

/-- Geometric sum bound: `∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 5) ≤ 1 / 16`. -/
private lemma geom_tail_sum_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 5) ≤ 1 / 16 := by
  have hpow : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (j + 5) = (1 / 16 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [hpow m]
  have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
  linarith

/-- **Euler product lower bound**: for every `k : ℕ`,
`∏_{i=1}^k (1 - 2^{-i}) ≥ 288 / 1000`. -/
public theorem euler_prod_ge (k : ℕ) :
    (288 / 1000 : ℝ) ≤ ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (i + 1)) := by
  by_cases hk : k < 4
  · interval_cases k <;> norm_num [Finset.prod_range_succ]
  · push Not at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Finset.prod_range_add]
    have hhead : ∏ i ∈ Finset.range 4, (1 - (2 : ℝ)⁻¹ ^ (i + 1)) = 315 / 1024 := by
      norm_num [Finset.prod_range_succ]
    have htail_ge : (15 / 16 : ℝ) ≤
        ∏ j ∈ Finset.range m, (1 - (2 : ℝ)⁻¹ ^ (4 + j + 1)) := by
      have hrew : ∏ j ∈ Finset.range m, (1 - (2 : ℝ)⁻¹ ^ (4 + j + 1)) =
          ∏ j ∈ Finset.range m, (1 - (2 : ℝ)⁻¹ ^ (j + 5)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        ring_nf
      rw [hrew]
      have hweier := one_sub_sum_le_prod_one_sub m (fun j ↦ (2 : ℝ)⁻¹ ^ (j + 5)) fun j _ ↦ by
        refine ⟨by positivity, ?_⟩
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hsum := geom_tail_sum_le m
      linarith
    rw [hhead]
    linarith

/-! ### 2. Subspace Complements and `GL_n(𝔽₂)` Transitivity -/

/-- Every submodule `A ≤ B` admits a complement `C` inside `B`: `A ⊓ C = ⊥` and `A ⊔ C = B`. -/
public theorem exists_compl_within {n : ℕ}
    {A B : Submodule (ZMod 2) (Fin n → ZMod 2)} (hAB : A ≤ B) :
    ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2), A ⊓ C = ⊥ ∧ A ⊔ C = B := by
  classical
  let A' : Submodule (ZMod 2) B := A.comap B.subtype
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl A'
  refine ⟨C'.map B.subtype, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro v hv
    rcases hv with ⟨hvA, hvC⟩
    rcases Submodule.mem_map.mp hvC with ⟨⟨w, hwB⟩, hwC', rfl⟩
    have hbot : (⟨w, hwB⟩ : B) ∈ A' ⊓ C' := ⟨hvA, hwC'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hbot
    exact congrArg Subtype.val hbot
  · apply le_antisymm
    · exact sup_le hAB (Submodule.map_subtype_le B C')
    · intro v hvB
      have htop : (⟨v, hvB⟩ : B) ∈ A' ⊔ C' := by rw [hC'.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨a, ha, c, hc, hac⟩
      have hv_eq : v = a.1 + c.1 := by
        simpa using (congrArg Subtype.val hac).symm
      rw [hv_eq]
      exact Submodule.add_mem_sup ha (Submodule.mem_map_of_mem hc)

/-- Given `Q ≤ V₁` and `Q ≤ V₂` of the same dimension, there exists a linear equivalence
`V₁ ≃ₗ[𝔽₂] V₂` fixing `Q` pointwise. -/
public theorem exists_linearEquiv_fixing {n : ℕ}
    {Q V₁ V₂ : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hQ₁ : Q ≤ V₁) (hQ₂ : Q ≤ V₂)
    (hdim : Module.finrank (ZMod 2) V₁ = Module.finrank (ZMod 2) V₂) :
    ∃ e : V₁ ≃ₗ[ZMod 2] V₂, ∀ q : Q, e ⟨q.1, hQ₁ q.2⟩ = ⟨q.1, hQ₂ q.2⟩ := by
  classical
  let Q₁ : Submodule (ZMod 2) V₁ := Q.comap V₁.subtype
  let Q₂ : Submodule (ZMod 2) V₂ := Q.comap V₂.subtype
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl Q₁
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl Q₂
  have hQ₁_fin : Module.finrank (ZMod 2) Q₁ = Module.finrank (ZMod 2) Q := by
    let eQ₁ : Q ≃ₗ[ZMod 2] Q₁ :=
      { toFun := fun q ↦ ⟨⟨q.1, hQ₁ q.2⟩, q.2⟩
        invFun := fun q ↦ ⟨q.1.1, q.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact eQ₁.finrank_eq.symm
  have hQ₂_fin : Module.finrank (ZMod 2) Q₂ = Module.finrank (ZMod 2) Q := by
    let eQ₂ : Q ≃ₗ[ZMod 2] Q₂ :=
      { toFun := fun q ↦ ⟨⟨q.1, hQ₂ q.2⟩, q.2⟩
        invFun := fun q ↦ ⟨q.1.1, q.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact eQ₂.finrank_eq.symm
  have hsum₁ : Module.finrank (ZMod 2) Q₁ + Module.finrank (ZMod 2) C₁ =
      Module.finrank (ZMod 2) V₁ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Q₁ C₁
    rw [hC₁.sup_eq_top, hC₁.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  have hsum₂ : Module.finrank (ZMod 2) Q₂ + Module.finrank (ZMod 2) C₂ =
      Module.finrank (ZMod 2) V₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Q₂ C₂
    rw [hC₂.sup_eq_top, hC₂.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  have hC_fin : Module.finrank (ZMod 2) C₁ = Module.finrank (ZMod 2) C₂ := by omega
  let eQ : Q₁ ≃ₗ[ZMod 2] Q₂ :=
    { toFun := fun q ↦ ⟨⟨q.1.1, hQ₂ q.2⟩, q.2⟩
      invFun := fun q ↦ ⟨⟨q.1.1, hQ₁ q.2⟩, q.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eC : C₁ ≃ₗ[ZMod 2] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ hC_fin
  let p₁ : (Q₁ × C₁) ≃ₗ[ZMod 2] V₁ := Submodule.prodEquivOfIsCompl Q₁ C₁ hC₁
  let p₂ : (Q₂ × C₂) ≃ₗ[ZMod 2] V₂ := Submodule.prodEquivOfIsCompl Q₂ C₂ hC₂
  let e : V₁ ≃ₗ[ZMod 2] V₂ := p₁.symm.trans ((eQ.prodCongr eC).trans p₂)
  refine ⟨e, fun q ↦ ?_⟩
  let q₁ : Q₁ := ⟨⟨q.1, hQ₁ q.2⟩, q.2⟩
  have hp₁ : p₁ (q₁, 0) = ⟨q.1, hQ₁ q.2⟩ := by
    apply Subtype.ext
    simp [p₁, q₁]
  have hsymm : p₁.symm ⟨q.1, hQ₁ q.2⟩ = (q₁, 0) := by
    apply p₁.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hp₁.symm
  change p₂ ((eQ.prodCongr eC) (p₁.symm ⟨q.1, hQ₁ q.2⟩)) = ⟨q.1, hQ₂ q.2⟩
  rw [hsymm]
  apply Subtype.ext
  simp [p₂, eQ, q₁]

/-- The action of `g : BasisEquiv n` on `GrassmannVertex ℓ n` via `V ↦ g(V)`. -/
public def basisEquivAct {ℓ n : ℕ} (g : BasisEquiv n) (V : GrassmannVertex ℓ n) :
    GrassmannVertex ℓ n :=
  ⟨V.1.map g.toLinearMap, by rw [LinearEquiv.finrank_map_eq, V.2]⟩

/-- Underlying submodule of `basisEquivAct`. -/
@[simp]
public theorem basisEquivAct_val {ℓ n : ℕ} (g : BasisEquiv n) (V : GrassmannVertex ℓ n) :
    (basisEquivAct g V).1 = V.1.map g.toLinearMap := by
  rfl

/-- `basisEquivAct` cancels with `g.symm`. -/
@[simp]
public theorem basisEquivAct_symm_self {ℓ n : ℕ} (g : BasisEquiv n) (V : GrassmannVertex ℓ n) :
    basisEquivAct g.symm (basisEquivAct g V) = V := by
  apply Subtype.ext
  rw [basisEquivAct_val, basisEquivAct_val, ← Submodule.map_comp]
  have hcomp : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id := by ext x; simp
  rw [hcomp, Submodule.map_id]

/-- `basisEquivAct` preserves adjacency in `grassmannGraph ℓ n`. -/
public theorem basisEquivAct_adj_iff {ℓ n : ℕ} (g : BasisEquiv n)
    (V₁ V₂ : GrassmannVertex ℓ n) :
    (grassmannGraph ℓ n).Adj (basisEquivAct g V₁) (basisEquivAct g V₂) ↔
      (grassmannGraph ℓ n).Adj V₁ V₂ := by
  rw [grassmannGraph_adj, grassmannGraph_adj, basisEquivAct_val, basisEquivAct_val]
  have hinf : V₁.1.map g.toLinearMap ⊓ V₂.1.map g.toLinearMap =
      (V₁.1 ⊓ V₂.1).map g.toLinearMap := by
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩
      exact ⟨x₁, ⟨hx₁, g.injective (hy₁.trans hy₂.symm) ▸ hx₂⟩, hy₁⟩
    · rintro ⟨x, ⟨hx₁, hx₂⟩, hy⟩
      exact ⟨⟨x, hx₁, hy⟩, ⟨x, hx₂, hy⟩⟩
  rw [hinf, LinearEquiv.finrank_map_eq]

/-- Key equivariance of `fullProjSet`: `V ∈ 𝒱_ℓ(B ∘ g)` iff `g⁻¹(V) ∈ 𝒱_ℓ(B)`. -/
public theorem mem_fullProjSet_trans {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B g : BasisEquiv n)
    (V : GrassmannVertex ℓ n) :
    V ∈ fullProjSet hℓn (B.trans g) ↔ basisEquivAct g.symm V ∈ fullProjSet hℓn B := by
  have hcomp : (B.trans g).symm.toLinearMap = B.symm.toLinearMap.comp g.symm.toLinearMap := by
    ext x; rfl
  rw [mem_fullProjSet, mem_fullProjSet, basisEquivAct_val, hcomp, Submodule.map_comp]

/-- `GL_n(𝔽₂)` acts transitively on `GrassmannVertex ℓ n`. -/
public theorem exists_basisEquiv_map_vertex {ℓ n : ℕ}
    (V₁ V₂ : GrassmannVertex ℓ n) :
    ∃ g : BasisEquiv n, basisEquivAct g V₁ = V₂ := by
  classical
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl V₁.1
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl V₂.1
  have hV_fin : Module.finrank (ZMod 2) V₁.1 = Module.finrank (ZMod 2) V₂.1 := by
    rw [V₁.2, V₂.2]
  have hC₁_fin : Module.finrank (ZMod 2) V₁.1 + Module.finrank (ZMod 2) C₁ = n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V₁.1 C₁
    rw [hC₁.sup_eq_top, hC₁.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h.symm
  have hC₂_fin : Module.finrank (ZMod 2) V₂.1 + Module.finrank (ZMod 2) C₂ = n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V₂.1 C₂
    rw [hC₂.sup_eq_top, hC₂.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h.symm
  let eV : V₁.1 ≃ₗ[ZMod 2] V₂.1 := LinearEquiv.ofFinrankEq V₁.1 V₂.1 hV_fin
  let eC : C₁ ≃ₗ[ZMod 2] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ (by omega)
  let p₁ := Submodule.prodEquivOfIsCompl V₁.1 C₁ hC₁
  let p₂ := Submodule.prodEquivOfIsCompl V₂.1 C₂ hC₂
  let g : BasisEquiv n := p₁.symm.trans ((eV.prodCongr eC).trans p₂)
  refine ⟨g, Subtype.ext ?_⟩
  rw [basisEquivAct_val]
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hp₁ : p₁ (⟨x, hx⟩, 0) = x := by simp [p₁]
    have hsymm : p₁.symm x = (⟨x, hx⟩, 0) := by
      apply p₁.injective
      rw [LinearEquiv.apply_symm_apply]
      exact hp₁.symm
    change p₂ ((eV.prodCongr eC) (p₁.symm x)) ∈ V₂.1
    rw [hsymm]
    simp [p₂]
  · intro hy
    let x : V₁.1 := eV.symm ⟨y, hy⟩
    refine ⟨x.1, x.2, ?_⟩
    have hp₁ : p₁ (x, 0) = x.1 := by simp [p₁]
    have hsymm : p₁.symm x.1 = (x, 0) := by
      apply p₁.injective
      rw [LinearEquiv.apply_symm_apply]
      exact hp₁.symm
    change p₂ ((eV.prodCongr eC) (p₁.symm x.1)) = y
    rw [hsymm]
    simp [p₂, x]

/-- `GL_n(𝔽₂)` acts transitively on directed edges of `grassmannGraph ℓ n`. -/
public theorem exists_basisEquiv_map_edge {ℓ n : ℕ}
    (e₁ e₂ : DirectedEdge (grassmannGraph ℓ n)) :
    ∃ g : BasisEquiv n,
      basisEquivAct g e₁.1.1 = e₂.1.1 ∧ basisEquivAct g e₁.1.2 = e₂.1.2 := by
  classical
  have hadj₁ := (grassmannGraph_adj e₁.1.1 e₁.1.2).mp e₁.2
  have hadj₂ := (grassmannGraph_adj e₂.1.1 e₂.1.2).mp e₂.2
  let H₁ := e₁.1.1.1 ⊓ e₁.1.2.1
  let H₂ := e₂.1.1.1 ⊓ e₂.1.2.1
  let U₁ := e₁.1.1.1 ⊔ e₁.1.2.1
  let U₂ := e₂.1.1.1 ⊔ e₂.1.2.1
  obtain ⟨L₁, hL₁_inf, hL₁_sup⟩ := exists_compl_within (inf_le_left : H₁ ≤ e₁.1.1.1)
  obtain ⟨R₁, hR₁_inf, hR₁_sup⟩ := exists_compl_within (inf_le_right : H₁ ≤ e₁.1.2.1)
  obtain ⟨L₂, hL₂_inf, hL₂_sup⟩ := exists_compl_within (inf_le_left : H₂ ≤ e₂.1.1.1)
  obtain ⟨R₂, hR₂_inf, hR₂_sup⟩ := exists_compl_within (inf_le_right : H₂ ≤ e₂.1.2.1)
  obtain ⟨D₁, hD₁⟩ := Submodule.exists_isCompl U₁
  obtain ⟨D₂, hD₂⟩ := Submodule.exists_isCompl U₂
  have hdimH : Module.finrank (ZMod 2) H₁ = Module.finrank (ZMod 2) H₂ := by
    dsimp only [H₁, H₂]; omega
  have hdimL₁ : Module.finrank (ZMod 2) L₁ = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq H₁ L₁
    rw [hL₁_sup, hL₁_inf, e₁.1.1.2, finrank_bot, add_zero] at h
    dsimp only [H₁] at h; omega
  have hdimR₁ : Module.finrank (ZMod 2) R₁ = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq H₁ R₁
    rw [hR₁_sup, hR₁_inf, e₁.1.2.2, finrank_bot, add_zero] at h
    dsimp only [H₁] at h; omega
  have hdimL₂ : Module.finrank (ZMod 2) L₂ = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq H₂ L₂
    rw [hL₂_sup, hL₂_inf, e₂.1.1.2, finrank_bot, add_zero] at h
    dsimp only [H₂] at h; omega
  have hdimR₂ : Module.finrank (ZMod 2) R₂ = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq H₂ R₂
    rw [hR₂_sup, hR₂_inf, e₂.1.2.2, finrank_bot, add_zero] at h
    dsimp only [H₂] at h; omega
  have hU₁_dim : Module.finrank (ZMod 2) U₁ = ℓ + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq e₁.1.1.1 e₁.1.2.1
    rw [e₁.1.1.2, e₁.1.2.2] at h
    dsimp only [U₁]; omega
  have hU₂_dim : Module.finrank (ZMod 2) U₂ = ℓ + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq e₂.1.1.1 e₂.1.2.1
    rw [e₂.1.1.2, e₂.1.2.2] at h
    dsimp only [U₂]; omega
  have hdimD : Module.finrank (ZMod 2) D₁ = Module.finrank (ZMod 2) D₂ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U₁ D₁
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U₂ D₂
    rw [hD₁.sup_eq_top, hD₁.inf_eq_bot, finrank_top, finrank_bot, add_zero, hU₁_dim] at h1
    rw [hD₂.sup_eq_top, hD₂.inf_eq_bot, finrank_top, finrank_bot, add_zero, hU₂_dim] at h2
    omega
  have hV₁R₁_inf : e₁.1.1.1 ⊓ R₁ = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hv1, hvR⟩
    have hv2 : v ∈ e₁.1.2.1 := by rw [← hR₁_sup]; exact Submodule.mem_sup_right hvR
    have hmem : v ∈ H₁ ⊓ R₁ := ⟨⟨hv1, hv2⟩, hvR⟩
    rwa [hR₁_inf] at hmem
  have hV₁R₁_sup : e₁.1.1.1 ⊔ R₁ = U₁ := by
    calc e₁.1.1.1 ⊔ R₁ = (e₁.1.1.1 ⊔ H₁) ⊔ R₁ := by
            rw [sup_eq_left.mpr (inf_le_left : H₁ ≤ e₁.1.1.1)]
      _ = e₁.1.1.1 ⊔ (H₁ ⊔ R₁) := sup_assoc _ _ _
      _ = e₁.1.1.1 ⊔ e₁.1.2.1 := by rw [hR₁_sup]
  have hV₂R₂_inf : e₂.1.1.1 ⊓ R₂ = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hv1, hvR⟩
    have hv2 : v ∈ e₂.1.2.1 := by rw [← hR₂_sup]; exact Submodule.mem_sup_right hvR
    have hmem : v ∈ H₂ ⊓ R₂ := ⟨⟨hv1, hv2⟩, hvR⟩
    rwa [hR₂_inf] at hmem
  have hV₂R₂_sup : e₂.1.1.1 ⊔ R₂ = U₂ := by
    calc e₂.1.1.1 ⊔ R₂ = (e₂.1.1.1 ⊔ H₂) ⊔ R₂ := by
            rw [sup_eq_left.mpr (inf_le_left : H₂ ≤ e₂.1.1.1)]
      _ = e₂.1.1.1 ⊔ (H₂ ⊔ R₂) := sup_assoc _ _ _
      _ = e₂.1.1.1 ⊔ e₂.1.2.1 := by rw [hR₂_sup]
  let mkEquiv :
      ∀ {H L R V U D : Submodule (ZMod 2) (Fin n → ZMod 2)},
        H ⊓ L = ⊥ → H ⊔ L = V → V ⊓ R = ⊥ → V ⊔ R = U → IsCompl U D →
        (((H × L) × R) × D) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := by
    intro H L R V U D hHL_i hHL_s hVR_i hVR_s hUD
    have hHL' : IsCompl (H.comap V.subtype) (L.comap V.subtype) := by
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        intro ⟨v, hv⟩ ⟨hvH, hvL⟩
        have hmem : v ∈ H ⊓ L := ⟨hvH, hvL⟩
        rw [hHL_i, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      · rw [codisjoint_iff, eq_top_iff]
        intro ⟨v, hv⟩ _
        rw [← hHL_s] at hv
        rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
        have haV : a ∈ V := by rw [← hHL_s]; exact Submodule.mem_sup_left ha
        have hbV : b ∈ V := by rw [← hHL_s]; exact Submodule.mem_sup_right hb
        have hsum : (⟨a + b, hHL_s ▸ Submodule.add_mem_sup ha hb⟩ : V) = ⟨a, haV⟩ + ⟨b, hbV⟩ := rfl
        exact hsum ▸ Submodule.add_mem_sup (s := (⟨a, haV⟩ : V)) (t := (⟨b, hbV⟩ : V)) ha hb
    have hVR' : IsCompl (V.comap U.subtype) (R.comap U.subtype) := by
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        intro ⟨v, hv⟩ ⟨hvV, hvR⟩
        have hmem : v ∈ V ⊓ R := ⟨hvV, hvR⟩
        rw [hVR_i, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      · rw [codisjoint_iff, eq_top_iff]
        intro ⟨v, hv⟩ _
        rw [← hVR_s] at hv
        rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
        have haU : a ∈ U := by rw [← hVR_s]; exact Submodule.mem_sup_left ha
        have hbU : b ∈ U := by rw [← hVR_s]; exact Submodule.mem_sup_right hb
        have hsum : (⟨a + b, hVR_s ▸ Submodule.add_mem_sup ha hb⟩ : U) = ⟨a, haU⟩ + ⟨b, hbU⟩ := rfl
        exact hsum ▸ Submodule.add_mem_sup (s := (⟨a, haU⟩ : U)) (t := (⟨b, hbU⟩ : U)) ha hb
    let eH : H ≃ₗ[ZMod 2] H.comap V.subtype :=
      { toFun := fun x ↦ ⟨⟨x.1, hHL_s ▸ Submodule.mem_sup_left x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eL : L ≃ₗ[ZMod 2] L.comap V.subtype :=
      { toFun := fun x ↦ ⟨⟨x.1, hHL_s ▸ Submodule.mem_sup_right x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eV' : V ≃ₗ[ZMod 2] V.comap U.subtype :=
      { toFun := fun x ↦ ⟨⟨x.1, hVR_s ▸ Submodule.mem_sup_left x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eR' : R ≃ₗ[ZMod 2] R.comap U.subtype :=
      { toFun := fun x ↦ ⟨⟨x.1, hVR_s ▸ Submodule.mem_sup_right x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let pHL : (H × L) ≃ₗ[ZMod 2] V :=
      (eH.prodCongr eL).trans (Submodule.prodEquivOfIsCompl _ _ hHL')
    let pVR : ((H × L) × R) ≃ₗ[ZMod 2] U :=
      ((pHL.trans eV').prodCongr eR').trans (Submodule.prodEquivOfIsCompl _ _ hVR')
    exact (pVR.prodCongr (LinearEquiv.refl (ZMod 2) D)).trans
      (Submodule.prodEquivOfIsCompl U D hUD)
  let Φ₁ := mkEquiv hL₁_inf hL₁_sup hV₁R₁_inf hV₁R₁_sup hD₁
  let Φ₂ := mkEquiv hL₂_inf hL₂_sup hV₂R₂_inf hV₂R₂_sup hD₂
  have hΦ₁_apply : ∀ (h : H₁) (l : L₁) (r : R₁) (d : D₁),
      Φ₁ (((h, l), r), d) = h.1 + l.1 + r.1 + d.1 := fun _ _ _ _ ↦ rfl
  have hΦ₂_apply : ∀ (h : H₂) (l : L₂) (r : R₂) (d : D₂),
      Φ₂ (((h, l), r), d) = h.1 + l.1 + r.1 + d.1 := fun _ _ _ _ ↦ rfl
  let eH : H₁ ≃ₗ[ZMod 2] H₂ := LinearEquiv.ofFinrankEq H₁ H₂ hdimH
  let eL : L₁ ≃ₗ[ZMod 2] L₂ := LinearEquiv.ofFinrankEq L₁ L₂ (by omega)
  let eR : R₁ ≃ₗ[ZMod 2] R₂ := LinearEquiv.ofFinrankEq R₁ R₂ (by omega)
  let eD : D₁ ≃ₗ[ZMod 2] D₂ := LinearEquiv.ofFinrankEq D₁ D₂ hdimD
  let E := (((eH.prodCongr eL).prodCongr eR).prodCongr eD)
  let g : BasisEquiv n := Φ₁.symm.trans (E.trans Φ₂)
  have hg_apply : ∀ (h : H₁) (l : L₁) (r : R₁) (d : D₁),
      g (h.1 + l.1 + r.1 + d.1) = (eH h).1 + (eL l).1 + (eR r).1 + (eD d).1 := by
    intro h l r d
    have h1 : Φ₁ (((h, l), r), d) = h.1 + l.1 + r.1 + d.1 := hΦ₁_apply h l r d
    change Φ₂ (E (Φ₁.symm (h.1 + l.1 + r.1 + d.1))) = _
    rw [← h1, LinearEquiv.symm_apply_apply]
    exact hΦ₂_apply (eH h) (eL l) (eR r) (eD d)
  refine ⟨g, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [basisEquivAct_val]
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, hv, rfl⟩
      rw [← hL₁_sup] at hv
      rcases Submodule.mem_sup.mp hv with ⟨h, hh, l, hl, rfl⟩
      have hval := hg_apply ⟨h, hh⟩ ⟨l, hl⟩ 0 0
      simp only [ZeroMemClass.coe_zero, add_zero, map_zero] at hval
      change g (h + l) ∈ e₂.1.1.1
      rw [hval, ← hL₂_sup]
      exact Submodule.add_mem_sup (eH ⟨h, hh⟩).2 (eL ⟨l, hl⟩).2
    · rw [LinearEquiv.finrank_map_eq, e₁.1.1.2, e₂.1.1.2]
  · rw [basisEquivAct_val]
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, hv, rfl⟩
      rw [← hR₁_sup] at hv
      rcases Submodule.mem_sup.mp hv with ⟨h, hh, r, hr, rfl⟩
      have hval := hg_apply ⟨h, hh⟩ 0 ⟨r, hr⟩ 0
      simp only [ZeroMemClass.coe_zero, add_zero, map_zero] at hval
      change g (h + r) ∈ e₂.1.2.1
      rw [hval, ← hR₂_sup]
      exact Submodule.add_mem_sup (eH ⟨h, hh⟩).2 (eR ⟨r, hr⟩).2
    · rw [LinearEquiv.finrank_map_eq, e₁.1.2.2, e₂.1.2.2]

/-! ### 3. Unified Projection Density Theorem & Lemma 19 (Part 1) -/

/-- Exact count of `m`-tuples in `W` whose projections under a surjection `πW : W →ₗ 𝔽₂^ℓ`
span a complement to a subspace `U ≤ 𝔽₂^ℓ` of codimension `m`. -/
private lemma card_tuple_span_top {ℓ : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W]
    (πW : W →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (hsurj : Function.Surjective πW) :
    ∀ (m : ℕ) (U : Submodule (ZMod 2) (Fin ℓ → ZMod 2)),
      Module.finrank (ZMod 2) U + m = ℓ →
      ((Finset.univ.filter fun x : Fin m → W ↦
        U ⊔ Submodule.span (ZMod 2) (Set.range (πW ∘ x)) = ⊤).card : ℝ) =
      (Fintype.card W : ℝ) ^ m * ∏ i ∈ Finset.range m, (1 - (2 : ℝ)⁻¹ ^ (i + 1)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro U hU
    have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
    have hfilt : (Finset.univ.filter fun x : Fin 0 → W ↦
        U ⊔ Submodule.span (ZMod 2) (Set.range (πW ∘ x)) = ⊤) = Finset.univ := by
      ext x
      simp [hUtop]
    rw [hfilt, Finset.card_univ, Fintype.card_unique]
    simp
  | succ k ih =>
    intro U hU
    let eCons : W × (Fin k → W) ≃ (Fin (k + 1) → W) := Fin.consEquiv (fun _ ↦ W)
    let P : (Fin (k + 1) → W) → Prop := fun x ↦
      U ⊔ Submodule.span (ZMod 2) (Set.range (πW ∘ x)) = ⊤
    let Qp : W × (Fin k → W) → Prop := fun p ↦
      πW p.1 ∉ U ∧
      (U ⊔ Submodule.span (ZMod 2) ({πW p.1} : Set (Fin ℓ → ZMod 2))) ⊔
        Submodule.span (ZMod 2) (Set.range (πW ∘ p.2)) = ⊤
    have hiff : ∀ p : W × (Fin k → W), P (eCons p) ↔ Qp p := by
      intro ⟨w, t⟩
      have hrange : Set.range (πW ∘ eCons (w, t)) =
          insert (πW w) (Set.range (πW ∘ t)) := by
        ext y
        simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.cases ?_ ?_ i
          · left; rfl
          · intro j; right; exact ⟨j, rfl⟩
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨j.succ, rfl⟩
      have hspan :
          U ⊔ Submodule.span (ZMod 2) (Set.range (πW ∘ eCons (w, t))) =
          (U ⊔ Submodule.span (ZMod 2) ({πW w} : Set (Fin ℓ → ZMod 2))) ⊔
            Submodule.span (ZMod 2) (Set.range (πW ∘ t)) := by
        rw [hrange, Submodule.span_insert, sup_assoc]
      constructor
      · intro hP
        have hsup : (U ⊔ Submodule.span (ZMod 2) ({πW w} : Set (Fin ℓ → ZMod 2))) ⊔
            Submodule.span (ZMod 2) (Set.range (πW ∘ t)) = ⊤ := by
          rw [← hspan]; exact hP
        refine ⟨?_, hsup⟩
        intro hmem
        have hUeq : U ⊔ Submodule.span (ZMod 2) ({πW w} : Set (Fin ℓ → ZMod 2)) = U :=
          sup_eq_left.mpr (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hmem)
        rw [hUeq] at hsup
        have hle1 := Submodule.finrank_sup_add_finrank_inf_eq U
          (Submodule.span (ZMod 2) (Set.range (πW ∘ t)))
        rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle1
        have hsp_le : Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2) (Set.range (πW ∘ t))) ≤ k := by
          refine (finrank_span_le_card _).trans ?_
          rw [Set.toFinset_card]
          exact (Fintype.card_range_le (πW ∘ t)).trans (by rw [Fintype.card_fin])
        omega
      · rintro ⟨_, hsup⟩
        change U ⊔ Submodule.span (ZMod 2) (Set.range (πW ∘ eCons (w, t))) = ⊤
        rw [hspan]
        exact hsup
    have hcard_eq :
        (Finset.univ.filter P).card = (Finset.univ.filter Qp).card := by
      refine Finset.card_bij (fun x _ ↦ eCons.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact (hiff (eCons.symm x)).mp (by simpa using hx)
      · intro x₁ _ x₂ _ h
        exact eCons.symm.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨eCons p, ?_, eCons.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hiff p).mpr hp
    have hsum :
        ((Finset.univ.filter Qp).card : ℝ) =
        ∑ w ∈ Finset.univ.filter (fun w : W ↦ πW w ∉ U),
          ((Finset.univ.filter fun t : Fin k → W ↦
            (U ⊔ Submodule.span (ZMod 2) ({πW w} : Set (Fin ℓ → ZMod 2))) ⊔
              Submodule.span (ZMod 2) (Set.range (πW ∘ t)) = ⊤).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : πW w ∉ U <;> simp [hw]
    rw [hcard_eq, hsum]
    have hinner : ∀ w ∈ Finset.univ.filter (fun w : W ↦ πW w ∉ U),
        ((Finset.univ.filter fun t : Fin k → W ↦
          (U ⊔ Submodule.span (ZMod 2) ({πW w} : Set (Fin ℓ → ZMod 2))) ⊔
            Submodule.span (ZMod 2) (Set.range (πW ∘ t)) = ⊤).card : ℝ) =
        (Fintype.card W : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (i + 1)) := by
      intro w hw
      have hw' : πW w ∉ U := (Finset.mem_filter.mp hw).2
      have hw0 : πW w ≠ 0 := fun h0 ↦ hw' (h0 ▸ U.zero_mem)
      have hdim_sup : Module.finrank (ZMod 2)
          ↥(U ⊔ Submodule.span (ZMod 2) ({πW w} : Set (Fin ℓ → ZMod 2))) + k = ℓ := by
        have hinf : U ⊓ Submodule.span (ZMod 2) ({πW w} : Set (Fin ℓ → ZMod 2)) = ⊥ := by
          rw [eq_bot_iff]
          intro v ⟨hvU, hvS⟩
          change v ∈ Submodule.span (ZMod 2) ({πW w} : Set (Fin ℓ → ZMod 2)) at hvS
          rw [Submodule.mem_span_singleton] at hvS
          rcases hvS with ⟨c, rfl⟩
          rcases zmod_two_eq_zero_or_one c with rfl | rfl
          · simp
          · simp only [one_smul] at hvU
            exact absurd hvU hw'
        have h := Submodule.finrank_sup_add_finrank_inf_eq U
          (Submodule.span (ZMod 2) ({πW w} : Set (Fin ℓ → ZMod 2)))
        rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw0] at h
        omega
      exact ih (U ⊔ Submodule.span (ZMod 2) ({πW w} : Set (Fin ℓ → ZMod 2))) hdim_sup
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    let K : Submodule (ZMod 2) W := U.comap πW
    have hK_card : Fintype.card K * 2 ^ (k + 1) = Fintype.card W := by
      have hfinW : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := card_eq_two_pow_finrank W
      have hfinK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := card_eq_two_pow_finrank K
      let πK : K →ₗ[ZMod 2] U :=
        { toFun := fun x ↦ ⟨πW x.1, x.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add πW x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul πW c x.1) }
      have hπK_surj : Function.Surjective πK := by
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := hsurj y
        exact ⟨⟨x, hy⟩, rfl⟩
      have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker πK) =
          Module.finrank (ZMod 2) (LinearMap.ker πW) := by
        let eKer : LinearMap.ker πK ≃ₗ[ZMod 2] LinearMap.ker πW :=
          { toFun := fun x ↦ ⟨x.1.1, by
              have h0 : πK x.1 = 0 := x.2
              exact congrArg Subtype.val h0⟩
            invFun := fun x ↦ ⟨⟨x.1, by
              change πW x.1 ∈ U
              rw [LinearMap.mem_ker.mp x.2]
              exact U.zero_mem⟩, Subtype.ext (LinearMap.mem_ker.mp x.2)⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact eKer.finrank_eq
      have hrnW := LinearMap.finrank_range_add_finrank_ker πW
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] at hrnW
      have hrnK := LinearMap.finrank_range_add_finrank_ker πK
      rw [LinearMap.range_eq_top.mpr hπK_surj, finrank_top, hker_eq] at hrnK
      have hdim_rel : Module.finrank (ZMod 2) K + (k + 1) = Module.finrank (ZMod 2) W := by omega
      rw [hfinW, hfinK, ← pow_add, hdim_rel]
    have hcompl_card :
        ((Finset.univ.filter fun w : W ↦ πW w ∉ U).card : ℝ) =
        (Fintype.card W : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (k + 1)) := by
      have hpart := card_filter_not_add_card_filter (fun w : W ↦ πW w ∈ U)
      have hin_eq : (Finset.univ.filter fun w : W ↦ πW w ∈ U).card = Fintype.card K := by
        rw [Fintype.card_subtype]
        rfl
      have hK_real : (Fintype.card K : ℝ) = (Fintype.card W : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
        have hcast : (Fintype.card K : ℝ) * (2 : ℝ) ^ (k + 1) = (Fintype.card W : ℝ) := by
          exact_mod_cast hK_card
        rw [inv_pow, ← div_eq_mul_inv]
        have h2ne : ((2 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
        field_simp [h2ne]
        exact hcast
      have hpart_real : ((Finset.univ.filter fun w : W ↦ πW w ∉ U).card : ℝ) +
          (Fintype.card K : ℝ) = (Fintype.card W : ℝ) := by
        rw [← hin_eq]
        exact_mod_cast hpart
      linarith
    rw [hcompl_card, Finset.prod_range_succ, pow_succ]
    ring

/-- **Unified subspace-projection density theorem**: for any subspaces `Q, W ≤ 𝔽₂ⁿ` and any basis
`B : BasisEquiv n`, if `grassmannNiceSet ℓ n Q W ∩ fullProjSet hℓn B` is nonempty, then at least a
`288 / 1000` fraction of the vertices in `grassmannNiceSet ℓ n Q W` lie in `fullProjSet hℓn B`. -/
public theorem card_fullProj_inter_niceSet_ge {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    (Q W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hne : (grassmannNiceSet ℓ n Q W ∩ fullProjSet hℓn B).Nonempty) :
    (288 / 1000 : ℝ) *
        (Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W} : ℝ) ≤
      (Nat.card {V : GrassmannVertex ℓ n //
        V ∈ grassmannNiceSet ℓ n Q W ∧ V ∈ fullProjSet hℓn B} : ℝ) := by
  classical
  obtain ⟨V₀, hV₀_nice, hV₀_proj⟩ := hne
  obtain ⟨hQV₀, hV₀W⟩ := mem_grassmannNiceSet.mp hV₀_nice
  have hQW : Q ≤ W := hQV₀.trans hV₀W
  have hQ_le_ℓ : Module.finrank (ZMod 2) Q ≤ ℓ := by
    rw [← V₀.2]
    exact Submodule.finrank_mono hQV₀
  let k : ℕ := ℓ - Module.finrank (ZMod 2) Q
  let π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) :=
    (firstProj hℓn).comp B.symm.toLinearMap
  have hproj_iff : ∀ V : GrassmannVertex ℓ n, V ∈ fullProjSet hℓn B ↔ V.1.map π = ⊤ := by
    intro V
    rw [mem_fullProjSet, Submodule.map_comp]
  have hV₀_top : V₀.1.map π = ⊤ := (hproj_iff V₀).mp hV₀_proj
  let πW : W →ₗ[ZMod 2] (Fin ℓ → ZMod 2) := π.comp W.subtype
  have hπW_surj : Function.Surjective πW := by
    intro y
    have hy : y ∈ V₀.1.map π := by rw [hV₀_top]; trivial
    rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact ⟨⟨v, hV₀W hv⟩, rfl⟩
  have hπV₀_inj : Function.Injective (π.comp V₀.1.subtype) := by
    have hsurj : Function.Surjective (π.comp V₀.1.subtype) := by
      intro y
      have hy : y ∈ V₀.1.map π := by rw [hV₀_top]; trivial
      rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    have hfin : Module.finrank (ZMod 2) V₀.1 = Module.finrank (ZMod 2) (Fin ℓ → ZMod 2) := by
      rw [V₀.2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  have hdimQπ : Module.finrank (ZMod 2) (Q.map π) + k = ℓ := by
    have hinjQ : Function.Injective (π.comp Q.subtype) := by
      intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
      have h1 := hπV₀_inj (a₁ := ⟨q₁, hQV₀ hq₁⟩) (a₂ := ⟨q₂, hQV₀ hq₂⟩) h
      have hval : q₁ = q₂ := congrArg Subtype.val h1
      exact Subtype.ext hval
    have hmap : Q.map π = LinearMap.range (π.comp Q.subtype) := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists]
      constructor <;> (rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)
    rw [hmap, LinearMap.finrank_range_of_inj hinjQ]
    dsimp only [k]
    omega
  let spanQ : (Fin k → W) → Submodule (ZMod 2) (Fin n → ZMod 2) := fun x ↦
    Q ⊔ Submodule.span (ZMod 2) (Set.range fun i ↦ (x i).1)
  have hQ_le_spanQ : ∀ x, Q ≤ spanQ x := fun _ ↦ le_sup_left
  have hspanQ_le_W : ∀ x, spanQ x ≤ W := fun x ↦
    sup_le hQW (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (x i).2))
  have hspanQ_map : ∀ x, (spanQ x).map π =
      Q.map π ⊔ Submodule.span (ZMod 2) (Set.range (πW ∘ x)) := by
    intro x
    simp only [spanQ, Submodule.map_sup, Submodule.map_span]
    congr 2
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Function.comp_apply, πW,
      LinearMap.comp_apply, Submodule.coe_subtype]
  let E₁ : Finset (Fin k → W) := Finset.univ.filter fun x ↦
    Module.finrank (ZMod 2) (spanQ x) = ℓ
  let E₂ : Finset (Fin k → W) := Finset.univ.filter fun x ↦
    (spanQ x).map π = ⊤
  have hE₂_sub : E₂ ⊆ E₁ := by
    intro x hx
    simp only [E₂, E₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hle : Module.finrank (ZMod 2) (spanQ x) ≤ ℓ := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq Q
        (Submodule.span (ZMod 2) (Set.range fun i ↦ (x i).1))
      have hsp : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun i ↦ (x i).1)) ≤ k := by
        refine (finrank_span_le_card _).trans ?_
        rw [Set.toFinset_card]
        exact (Fintype.card_range_le _).trans (by rw [Fintype.card_fin])
      dsimp only [spanQ, k] at h1 hsp ⊢
      omega
    have hge : ℓ ≤ Module.finrank (ZMod 2) (spanQ x) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (π.comp (spanQ x).subtype)
      have hrng : LinearMap.range (π.comp (spanQ x).subtype) = (spanQ x).map π := by
        ext y
        simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mem_map, Subtype.exists]
        constructor <;> (rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)
      rw [hrng, hx, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      omega
    omega
  let fiber : GrassmannVertex ℓ n → Finset (Fin k → W) := fun V ↦
    Finset.univ.filter fun x ↦ spanQ x = V.1
  let c : ℕ := (fiber V₀).card
  have hfiber_eq : ∀ V : GrassmannVertex ℓ n, V ∈ grassmannNiceSet ℓ n Q W →
      (fiber V).card = c := by
    intro V hV
    obtain ⟨hQV, hVW⟩ := mem_grassmannNiceSet.mp hV
    obtain ⟨e, heQ⟩ := exists_linearEquiv_fixing hQV hQV₀ (by rw [V.2, V₀.2])
    have hmemV : ∀ x ∈ fiber V, ∀ i : Fin k, (x i).1 ∈ V.1 := by
      intro x hx i
      rw [← (Finset.mem_filter.mp hx).2]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
    have hmemV₀ : ∀ x ∈ fiber V₀, ∀ i : Fin k, (x i).1 ∈ V₀.1 := by
      intro x hx i
      rw [← (Finset.mem_filter.mp hx).2]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
    have himg : ∀ (x : Fin k → W) (hx : x ∈ fiber V),
        (fun i ↦ (⟨(e ⟨(x i).1, hmemV x hx i⟩).1,
          hV₀W (e ⟨(x i).1, hmemV x hx i⟩).2⟩ : W)) ∈ fiber V₀ := by
      intro x hx
      have hx_eq : spanQ x = V.1 := (Finset.mem_filter.mp hx).2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      apply le_antisymm
      · refine sup_le hQV₀ (Submodule.span_le.mpr ?_)
        rintro _ ⟨i, rfl⟩
        exact (e ⟨(x i).1, hmemV x hx i⟩).2
      · intro v hv
        let u : V.1 := e.symm ⟨v, hv⟩
        have hu_mem : u.1 ∈ spanQ x := hx_eq.symm ▸ u.2
        rcases Submodule.mem_sup.mp hu_mem with ⟨q, hq, s, hs, hqs⟩
        have hsV : s ∈ V.1 := by
          have := Submodule.sub_mem V.1 u.2 (hQV hq)
          have hs_eq : s = u.1 - q := by rw [← hqs, add_sub_cancel_left]
          exact hs_eq ▸ this
        have hv_eq : (⟨v, hv⟩ : V₀.1) = e ⟨q, hQV hq⟩ + e ⟨s, hsV⟩ := by
          have hu_eq : u = ⟨q, hQV hq⟩ + ⟨s, hsV⟩ := Subtype.ext hqs.symm
          rw [← map_add, ← hu_eq]
          simp [u]
        have hv_val : v = q + (e ⟨s, hsV⟩).1 := by
          have h1 := congrArg Subtype.val hv_eq
          have h2 : (e ⟨q, hQV hq⟩).1 = q := congrArg Subtype.val (heQ ⟨q, hq⟩)
          simpa [h2] using h1
        rw [hv_val]
        refine Submodule.add_mem_sup hq ?_
        rcases (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hs with ⟨c', hc'⟩
        have hs_sub : (⟨s, hsV⟩ : V.1) =
            ∑ i : Fin k, c' i • (⟨(x i).1, hmemV x hx i⟩ : V.1) := by
          apply Subtype.ext
          simpa only [Submodule.coe_sum, SetLike.val_smul] using hc'.symm
        have he_sub : (e ⟨s, hsV⟩).1 =
            ∑ i : Fin k, c' i • (e ⟨(x i).1, hmemV x hx i⟩).1 := by
          have hmap := congrArg e hs_sub
          rw [map_sum] at hmap
          have hval := congrArg Subtype.val hmap
          simpa only [map_smul, Submodule.coe_sum, SetLike.val_smul] using hval
        rw [he_sub]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine Finset.card_bij
      (fun x hx ↦ fun i ↦ ⟨(e ⟨(x i).1, hmemV x hx i⟩).1,
        hV₀W (e ⟨(x i).1, hmemV x hx i⟩).2⟩)
      himg ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      funext i
      apply Subtype.ext
      have hi := congrArg Subtype.val (congrFun heq i)
      have he_eq : e ⟨(x₁ i).1, hmemV x₁ hx₁ i⟩ = e ⟨(x₂ i).1, hmemV x₂ hx₂ i⟩ :=
        Subtype.ext hi
      exact congrArg (Subtype.val : V.1 → Fin n → ZMod 2) (e.injective he_eq)
    · intro y hy
      have hy_eq : spanQ y = V₀.1 := (Finset.mem_filter.mp hy).2
      let x : Fin k → W := fun i ↦
        ⟨(e.symm ⟨(y i).1, hmemV₀ y hy i⟩).1, hVW (e.symm ⟨(y i).1, hmemV₀ y hy i⟩).2⟩
      have hx : x ∈ fiber V := by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        apply le_antisymm
        · refine sup_le hQV (Submodule.span_le.mpr ?_)
          rintro _ ⟨i, rfl⟩
          exact (e.symm ⟨(y i).1, hmemV₀ y hy i⟩).2
        · intro v hv
          let u : V₀.1 := e ⟨v, hv⟩
          have hu_mem : u.1 ∈ spanQ y := hy_eq.symm ▸ u.2
          rcases Submodule.mem_sup.mp hu_mem with ⟨q, hq, s, hs, hqs⟩
          have hsV₀ : s ∈ V₀.1 := by
            have := Submodule.sub_mem V₀.1 u.2 (hQV₀ hq)
            have hs_eq : s = u.1 - q := by rw [← hqs, add_sub_cancel_left]
            exact hs_eq ▸ this
          have hv_eq : (⟨v, hv⟩ : V.1) = e.symm ⟨q, hQV₀ hq⟩ + e.symm ⟨s, hsV₀⟩ := by
            have hu_eq : u = ⟨q, hQV₀ hq⟩ + ⟨s, hsV₀⟩ := Subtype.ext hqs.symm
            rw [← map_add, ← hu_eq]
            simp [u]
          have hq_fix : (e.symm ⟨q, hQV₀ hq⟩).1 = q := by
            have := congrArg e.symm (heQ ⟨q, hq⟩)
            rw [LinearEquiv.symm_apply_apply] at this
            exact congrArg Subtype.val this.symm
          have hv_val : v = q + (e.symm ⟨s, hsV₀⟩).1 := by
            have h1 := congrArg Subtype.val hv_eq
            simpa [hq_fix] using h1
          rw [hv_val]
          refine Submodule.add_mem_sup hq ?_
          rcases (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hs with ⟨c', hc'⟩
          have hs_sub : (⟨s, hsV₀⟩ : V₀.1) =
              ∑ i : Fin k, c' i • (⟨(y i).1, hmemV₀ y hy i⟩ : V₀.1) := by
            apply Subtype.ext
            simpa only [Submodule.coe_sum, SetLike.val_smul] using hc'.symm
          have he_sub : (e.symm ⟨s, hsV₀⟩).1 =
              ∑ i : Fin k, c' i • (x i).1 := by
            have hmap := congrArg e.symm hs_sub
            rw [map_sum] at hmap
            have hval := congrArg Subtype.val hmap
            simpa only [x, map_smul, Submodule.coe_sum, SetLike.val_smul] using hval
          rw [he_sub]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      refine ⟨x, hx, ?_⟩
      funext i
      apply Subtype.ext
      simp [x]
  have hc_pos : 0 < c := by
    obtain ⟨C₀, hC₀_inf, hC₀_sup⟩ := exists_compl_within hQV₀
    have hdimC₀ : Module.finrank (ZMod 2) C₀ = k := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq Q C₀
      rw [hC₀_sup, hC₀_inf, V₀.2, finrank_bot, add_zero] at h
      dsimp only [k]
      omega
    let bC := (Module.finBasis (ZMod 2) C₀).reindex (finCongr hdimC₀)
    have hC₀_le_V₀ : C₀ ≤ V₀.1 := by rw [← hC₀_sup]; exact le_sup_right
    let x₀ : Fin k → W := fun i ↦ ⟨(bC i).1, hV₀W (hC₀_le_V₀ (bC i).2)⟩
    have hx₀ : x₀ ∈ fiber V₀ := by
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, spanQ]
      have hsp : Submodule.span (ZMod 2) (Set.range fun i ↦ (x₀ i).1) = C₀ := by
        apply le_antisymm
        · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bC i).2)
        · intro v hv
          have hrepr := bC.sum_repr ⟨v, hv⟩
          have hv_eq : v = ∑ i, bC.repr ⟨v, hv⟩ i • (x₀ i).1 := by
            have := congrArg Subtype.val hrepr
            simpa only [Submodule.coe_sum, SetLike.val_smul] using this.symm
          rw [hv_eq]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hsp, hC₀_sup]
    exact Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hE₁_card :
      E₁.card = c * Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W} := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hsum :
        E₁.card = ∑ V : {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W},
          (fiber V.1).card := by
      rw [Finset.card_filter]
      simp only [fiber, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : Module.finrank (ZMod 2) (spanQ x) = ℓ
      · simp only [hx, ↓reduceIte]
        let Vx : {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W} :=
          ⟨⟨spanQ x, hx⟩, mem_grassmannNiceSet.mpr ⟨hQ_le_spanQ x, hspanQ_le_W x⟩⟩
        rw [Finset.sum_eq_single Vx]
        · simp [Vx]
        · intro V _ hneV
          have hne_val : spanQ x ≠ V.1.1 := fun heq ↦
            hneV (Subtype.ext (Subtype.ext heq.symm))
          simp [hne_val]
        · intro habs; exact absurd (Finset.mem_univ Vx) habs
      · simp only [hx, ↓reduceIte]
        refine (Finset.sum_eq_zero fun V _ ↦ ?_).symm
        have hne_val : spanQ x ≠ V.1.1 := fun heq ↦ hx (heq ▸ V.1.2)
        simp [hne_val]
    rw [hsum]
    have hconst : ∑ V : {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W},
        (fiber V.1).card =
        ∑ _V : {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W}, c :=
      Finset.sum_congr rfl fun V _ ↦ hfiber_eq V.1 V.2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hE₂_card :
      E₂.card = c * Nat.card {V : GrassmannVertex ℓ n //
        V ∈ grassmannNiceSet ℓ n Q W ∧ V ∈ fullProjSet hℓn B} := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hsum :
        E₂.card = ∑ V : {V : GrassmannVertex ℓ n //
            V ∈ grassmannNiceSet ℓ n Q W ∧ V ∈ fullProjSet hℓn B},
          (fiber V.1).card := by
      rw [Finset.card_filter]
      simp only [fiber, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : (spanQ x).map π = ⊤
      · simp only [hx, ↓reduceIte]
        have hxE₁ : Module.finrank (ZMod 2) (spanQ x) = ℓ :=
          (Finset.mem_filter.mp (hE₂_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))).2
        let Vx : {V : GrassmannVertex ℓ n //
            V ∈ grassmannNiceSet ℓ n Q W ∧ V ∈ fullProjSet hℓn B} :=
          ⟨⟨spanQ x, hxE₁⟩,
            ⟨mem_grassmannNiceSet.mpr ⟨hQ_le_spanQ x, hspanQ_le_W x⟩,
             (hproj_iff ⟨spanQ x, hxE₁⟩).mpr hx⟩⟩
        rw [Finset.sum_eq_single Vx]
        · simp [Vx]
        · intro V _ hneV
          have hne_val : spanQ x ≠ V.1.1 := fun heq ↦
            hneV (Subtype.ext (Subtype.ext heq.symm))
          simp [hne_val]
        · intro habs; exact absurd (Finset.mem_univ Vx) habs
      · simp only [hx, ↓reduceIte]
        refine (Finset.sum_eq_zero fun V _ ↦ ?_).symm
        have hne_val : spanQ x ≠ V.1.1 := fun heq ↦
          hx (heq ▸ (hproj_iff V.1).mp V.2.2)
        simp [hne_val]
    rw [hsum]
    have hconst : ∑ V : {V : GrassmannVertex ℓ n //
          V ∈ grassmannNiceSet ℓ n Q W ∧ V ∈ fullProjSet hℓn B}, (fiber V.1).card =
        ∑ _V : {V : GrassmannVertex ℓ n //
          V ∈ grassmannNiceSet ℓ n Q W ∧ V ∈ fullProjSet hℓn B}, c :=
      Finset.sum_congr rfl fun V _ ↦ hfiber_eq V.1 V.2.1
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hE₂_exact :
      (E₂.card : ℝ) = (Fintype.card W : ℝ) ^ k *
        ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (i + 1)) := by
    have hfilt : E₂ = Finset.univ.filter fun x : Fin k → W ↦
        Q.map π ⊔ Submodule.span (ZMod 2) (Set.range (πW ∘ x)) = ⊤ := by
      ext x
      simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and, hspanQ_map]
    rw [hfilt]
    exact card_tuple_span_top πW hπW_surj k (Q.map π) hdimQπ
  have hE₁_le : (E₁.card : ℝ) ≤ (Fintype.card W : ℝ) ^ k := by
    have hle : E₁.card ≤ Fintype.card (Fin k → W) := Finset.card_le_univ E₁
    rw [Fintype.card_fun, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hprod_ge := euler_prod_ge k
  have hE₂_ge : (288 / 1000 : ℝ) * (E₁.card : ℝ) ≤ (E₂.card : ℝ) := by
    rw [hE₂_exact]
    calc (288 / 1000 : ℝ) * (E₁.card : ℝ)
        ≤ (288 / 1000 : ℝ) * (Fintype.card W : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hE₁_le (by norm_num)
      _ ≤ (Fintype.card W : ℝ) ^ k *
            ∏ i ∈ Finset.range k, (1 - (2 : ℝ)⁻¹ ^ (i + 1)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)
  have hE₁_real : (E₁.card : ℝ) = (c : ℝ) *
      (Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n Q W} : ℝ) := by
    exact_mod_cast hE₁_card
  have hE₂_real : (E₂.card : ℝ) = (c : ℝ) *
      (Nat.card {V : GrassmannVertex ℓ n //
        V ∈ grassmannNiceSet ℓ n Q W ∧ V ∈ fullProjSet hℓn B} : ℝ) := by
    exact_mod_cast hE₂_card
  rw [hE₁_real, hE₂_real] at hE₂_ge
  have hc_pos_real : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  nlinarith

/-- **Lemma 19 (Part 1)**: for every `ℓ ≤ n` and every basis `B`, at least a `288 / 1000` fraction
of vertices in `𝒢(ℓ, n)` lie in `𝒱_ℓ(B)`. -/
public theorem card_fullProj_ge {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n) :
    (288 / 1000 : ℝ) * (Nat.card (GrassmannVertex ℓ n) : ℝ) ≤
      (Nat.card {V : GrassmannVertex ℓ n // V ∈ fullProjSet hℓn B} : ℝ) := by
  have hne : (grassmannNiceSet ℓ n ⊥ ⊤ ∩ fullProjSet hℓn B).Nonempty :=
    ⟨shortcodeToGrassmann hℓn B 0,
      mem_grassmannNiceSet.mpr ⟨bot_le, le_top⟩,
      shortcodeToGrassmann_mem_fullProjSet hℓn B 0⟩
  have h := card_fullProj_inter_niceSet_ge hℓn B ⊥ ⊤ hne
  have hnice_all : Nat.card {V : GrassmannVertex ℓ n // V ∈ grassmannNiceSet ℓ n ⊥ ⊤} =
      Nat.card (GrassmannVertex ℓ n) := by
    refine Nat.card_congr
      { toFun := Subtype.val
        invFun := fun V ↦ ⟨V, mem_grassmannNiceSet.mpr ⟨bot_le, le_top⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hinter_all :
      Nat.card {V : GrassmannVertex ℓ n //
        V ∈ grassmannNiceSet ℓ n ⊥ ⊤ ∧ V ∈ fullProjSet hℓn B} =
      Nat.card {V : GrassmannVertex ℓ n // V ∈ fullProjSet hℓn B} := by
    refine Nat.card_congr
      { toFun := fun V ↦ ⟨V.1, V.2.2⟩
        invFun := fun V ↦ ⟨V.1, mem_grassmannNiceSet.mpr ⟨bot_le, le_top⟩, V.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rwa [hnice_all, hinter_all] at h

/-- **Lemma 19 (Part 1, probability form)**: `Pr_{V ∈ 𝒢(ℓ, n)}[V ∈ 𝒱_ℓ(B)] ≥ 288 / 1000`. -/
public theorem prob_fullProj_ge {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n) :
    (288 / 1000 : ℝ) ≤
      (Nat.card {V : GrassmannVertex ℓ n // V ∈ fullProjSet hℓn B} : ℝ) /
        (Nat.card (GrassmannVertex ℓ n) : ℝ) := by
  have hpos : (0 : ℝ) < (Nat.card (GrassmannVertex ℓ n) : ℝ) := by
    have : Nonempty (GrassmannVertex ℓ n) := ⟨shortcodeToGrassmann hℓn B 0⟩
    exact_mod_cast Nat.card_pos (α := GrassmannVertex ℓ n)
  rw [le_div_iff₀ hpos]
  exact card_fullProj_ge hℓn B

end Papers.lipics_itcs_2019_9
