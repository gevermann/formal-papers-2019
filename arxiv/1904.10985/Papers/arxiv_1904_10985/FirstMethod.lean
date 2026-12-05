module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debbie Leung, Andreas Winter, Nengkun Yu,
   "LOCC protocols with bounded width per round optimize convex functions", arXiv:1904.10985,
   https://arxiv.org/abs/1904.10985, DOI: https://doi.org/10.1142/S0129055X21500136. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_10985.LOCC
import Papers.arxiv_1904_10985.MatrixSum
import Papers.arxiv_1904_10985.Convexity
import Papers.arxiv_1904_10985.POVMExtremal
import Papers.arxiv_1904_10985.DimensionCompress
import Papers.arxiv_1904_10985.TreeSurgery
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Normed

/-!
# First compression method (Theorem 1, finite-depth case)

This module formalizes Section 3.1 ("The first method and resulting bounds") of Leung, Winter,
and Yu (`arXiv:1904.10985`):

- **Carathéodory POVM sparsification** (`exists_caratheodory_povm_subset`): any countable POVM on
  `ℂ^{d_loc}` admits a positive rescaling of at most `d_loc^2` elements summing to `1`
  (via Lemma 3, `caratheodory_affineSubspace`, on `traceOneHermitianAffine`).
- **Two-stage root equalization and compression** (`compressRoot_firstMethod`): pairing outcomes
  above and below the target success probability `t` via product coupling, factoring each pair
  into a two-stage measurement using Lemma 2 (`matrix_sum_support_factorization`), sparsifying
  the equalized first stage to `≤ d_loc^2` outcomes, and composing the two local stages yields a
  single-round measurement with `≤ 2 d_loc^2` outcomes preserving exact success probability `t`.
- **Theorem 1 (`thm_main_finite_depth`)**: initial local dimension compression
  (`exists_dimensionCompressed`) followed by recursive compression over `ℓ` rounds yields a
  terminating LOCC protocol with exact success probability `t`, depth `≤ ℓ`, width `≤ 2 d_loc^2`
  per measurement, local dimensions `≤ d₀ j`, and total width `≤ 2^ℓ d^{2ℓ}` where
  `d = max_j d₀ j`.
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix Finset

section FirstMethod

/-! ### 1. Transport helpers for dimension casts and `Sum.elim` sums -/

private def castInitDim {m : ℕ} {d₁ d₂ : Fin m → ℕ} {O : Type*} (h : d₁ = d₂)
    (Q : FineGrainedLOCC m d₁ O) : FineGrainedLOCC m d₂ O :=
  h ▸ Q

private theorem castInitDim_hasDepthAtMost {m : ℕ} {d₁ d₂ : Fin m → ℕ} {O : Type*} (h : d₁ = d₂)
    (Q : FineGrainedLOCC m d₁ O) {ℓ : ℕ} (hQ : Q.HasDepthAtMost ℓ) :
    (castInitDim h Q).HasDepthAtMost ℓ := by
  subst h; exact hQ

private theorem castInitDim_dims {m : ℕ} {d₁ d₂ : Fin m → ℕ} {O : Type*} (h : d₁ = d₂)
    (Q : FineGrainedLOCC m d₁ O) (u : List ℕ) (j : Fin m) :
    (castInitDim h Q).dims u j = Q.dims u j := by
  subst h; rfl

private theorem submatrix_cast_conjTranspose_mul_self {r₁ r₂ d : ℕ} (h : r₁ = r₂)
    (A : Matrix (Fin r₂) (Fin d) ℂ) :
    (A.submatrix (Fin.cast h) id)ᴴ * A.submatrix (Fin.cast h) id = Aᴴ * A := by
  subst h; rfl

private theorem castInitDim_branch {m n : ℕ} {d₀ : Fin m → ℕ} (p₀ : Fin m)
    {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (A : Matrix (Fin r₂) (Fin (d₀ p₀)) ℂ)
    (Q : FineGrainedLOCC m (Function.update d₀ p₀ r₂) (Fin n))
    (S : StateEnsemble m d₀ n) :
    (∑' u : {u : List ℕ // (castInitDim (congrArg (Function.update d₀ p₀) h.symm) Q).IsLeafNode u},
      S.prob ((castInitDim (congrArg (Function.update d₀ p₀) h.symm) Q).outcome u.1) *
        ((castInitDim (congrArg (Function.update d₀ p₀) h.symm) Q).cumCP u.1
          (localOp p₀ (A.submatrix (Fin.cast h) id) *
            S.state ((castInitDim (congrArg (Function.update d₀ p₀) h.symm) Q).outcome u.1) *
            (localOp p₀ (A.submatrix (Fin.cast h) id))ᴴ)).trace.re) =
    (∑' u : {u : List ℕ // Q.IsLeafNode u},
      S.prob (Q.outcome u.1) *
        (Q.cumCP u.1 (localOp p₀ A * S.state (Q.outcome u.1) * (localOp p₀ A)ᴴ)).trace.re) := by
  subst h; rfl

private theorem hasSum_sum_elim {α β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : α → E} {g : β → E} {a b : E}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (Sum.elim f g) (a + b) := by
  have h1 : HasSum (fun x : α ⊕ β => Sum.elim f (fun _ => (0 : E)) x) a := by
    refine (hasSum_subtype_iff_of_support_subset (f := Sum.elim f (fun _ => (0 : E)))
      (s := Set.range Sum.inl) ?_).mp ?_
    · rintro (x | y) hy
      · exact ⟨x, rfl⟩
      · simp at hy
    · let e : α ≃ Set.range (Sum.inl : α → α ⊕ β) := Equiv.ofInjective Sum.inl Sum.inl_injective
      exact e.hasSum_iff.mp (hf.congr_fun fun _ => rfl)
  have h2 : HasSum (fun x : α ⊕ β => Sum.elim (fun _ => (0 : E)) g x) b := by
    refine (hasSum_subtype_iff_of_support_subset (f := Sum.elim (fun _ => (0 : E)) g)
      (s := Set.range Sum.inr) ?_).mp ?_
    · rintro (x | y) hy
      · simp at hy
      · exact ⟨y, rfl⟩
    · let e : β ≃ Set.range (Sum.inr : β → α ⊕ β) := Equiv.ofInjective Sum.inr Sum.inr_injective
      exact e.hasSum_iff.mp (hg.congr_fun fun _ => rfl)
  exact (h1.add h2).congr_fun fun x => by cases x <;> simp

/-! ### 2. Carathéodory POVM sparsification (via Lemma 3) -/

/-- **Carathéodory POVM sparsification** (Section 3.1, using Lemma 3 `caratheodory_affineSubspace`
on `traceOneHermitianAffine`): for any positive dimension `d > 0` and any family of positive
semidefinite `d × d` matrices `F : α → Matrix (Fin d) (Fin d) ℂ` with `HasSum F 1`, there exist
a finite subset `s : Finset α` with `s.card ≤ d ^ 2` and positive weights `c : α → ℝ` such that
`∑ x ∈ s, c x • F x = 1`. -/
theorem exists_caratheodory_povm_subset {α : Type*} {d : ℕ} (hd : 0 < d)
    (F : α → Matrix (Fin d) (Fin d) ℂ) (hF_psd : ∀ x, (F x).PosSemidef)
    (hF_sum : HasSum F 1) :
    ∃ (s : Finset α) (c : α → ℝ),
      s.card ≤ d ^ 2 ∧
      (∀ x ∈ s, 0 < c x ∧ F x ≠ 0) ∧
      ∑ x ∈ s, c x • F x = 1 := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let ρ0 : Matrix (Fin d) (Fin d) ℂ := (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hρ0_aff : ρ0 ∈ traceOneHermitianAffine (Fin d) := mem_traceOneHermitianAffine_iff.mpr ⟨by
    change ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian
    rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one], by
    rw [Matrix.trace_smul, Complex.real_smul, Matrix.trace_one, Fintype.card_fin,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hd_pos.ne',
      Complex.ofReal_one]⟩
  let v : α → Matrix (Fin d) (Fin d) ℂ := fun x =>
    if F x = 0 then ρ0 else ((F x).trace.re)⁻¹ • F x
  let p : α → ℝ := fun x => (F x).trace.re / (d : ℝ)
  have hv_aff : ∀ x, v x ∈ traceOneHermitianAffine (Fin d) := fun x => by
    dsimp only [v]
    split_ifs with h0
    · exact hρ0_aff
    · have ht_pos : 0 < (F x).trace.re := posSemidef_re_trace_pos (hF_psd x) h0
      refine mem_traceOneHermitianAffine_iff.mpr ⟨?_, ?_⟩
      · rw [IsHermitian, conjTranspose_smul, star_trivial, (hF_psd x).isHermitian.eq]
      · rw [Matrix.trace_smul, Complex.real_smul,
          ← IsHermitian.ofReal_re_trace (hF_psd x).isHermitian,
          Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one]
  have hp0 : ∀ x, 0 ≤ p x := fun x =>
    div_nonneg (Complex.nonneg_iff.mp (hF_psd x).trace_nonneg).1 hd_pos.le
  have hp1 : HasSum p 1 := by
    let trL : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M.trace.re
        map_add' := fun X Y => by simp [Matrix.trace_add]
        map_smul' := fun c X => by simp [Matrix.trace_smul] }
    have htr := hF_sum.map trL trL.continuous_of_finiteDimensional
    have hdiv := htr.mul_right (d : ℝ)⁻¹
    simp only [trL, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_one,
      Fintype.card_fin, Complex.natCast_re, mul_inv_cancel₀ hd_pos.ne'] at hdiv
    exact hdiv.congr_fun fun x => by simp [p, div_eq_mul_inv]
  have hpx : HasSum (fun x => p x • v x) ρ0 := by
    have h1 := hF_sum.const_smul (d : ℝ)⁻¹
    refine h1.congr_fun fun x => ?_
    dsimp only [p, v]
    split_ifs with h0
    · rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div, zero_smul, smul_zero]
    · have ht_pos : 0 < (F x).trace.re := posSemidef_re_trace_pos (hF_psd x) h0
      rw [smul_smul, div_eq_mul_inv, mul_comm _ (d : ℝ)⁻¹, mul_assoc,
        mul_inv_cancel₀ ht_pos.ne', mul_one]
  have hmem := mem_convexHull_of_hasSum hp0 hp1 hpx
  have hH_aff : {y : Matrix (Fin d) (Fin d) ℂ | ∃ x, p x ≠ 0 ∧ v x = y} ⊆
      (traceOneHermitianAffine (Fin d) : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    rintro y ⟨x, _, rfl⟩; exact hv_aff x
  obtain ⟨t, w, htH, ht_card, hw_pos, _, hwx⟩ := caratheodory_affineSubspace hH_aff hmem
  have hpick : ∀ y ∈ t, ∃ x : α, p x ≠ 0 ∧ v x = y := fun y hy => htH hy
  let s : Finset α := t.attach.image fun y => (hpick y.1 y.2).choose
  have hs_card : s.card ≤ d ^ 2 := by
    have h1 : s.card ≤ t.card := by
      calc s.card ≤ t.attach.card := Finset.card_image_le
        _ = t.card := Finset.card_attach
    rw [finrank_direction_traceOneHermitianAffine, Fintype.card_fin] at ht_card
    have hd_sq : 1 ≤ d ^ 2 := by nlinarith
    omega
  have hinj : ∀ y₁ : {y // y ∈ t}, ∀ y₂ : {y // y ∈ t},
      (hpick y₁.1 y₁.2).choose = (hpick y₂.1 y₂.2).choose → y₁ = y₂ := fun y₁ y₂ heq => by
    apply Subtype.ext
    rw [← (hpick y₁.1 y₁.2).choose_spec.2, ← (hpick y₂.1 y₂.2).choose_spec.2, heq]
  let c : α → ℝ := fun x =>
    if hx : ∃ y : {y // y ∈ t}, (hpick y.1 y.2).choose = x then
      (d : ℝ) * w hx.choose.1 / (F x).trace.re
    else 0
  have hF_ne_of_pick : ∀ y : {y // y ∈ t}, F (hpick y.1 y.2).choose ≠ 0 := fun y h0 => by
    have hpne := (hpick y.1 y.2).choose_spec.1
    apply hpne
    dsimp only [p]
    rw [h0, Matrix.trace_zero, Complex.zero_re, zero_div]
  refine ⟨s, c, hs_card, fun x hx => ?_, ?_⟩
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    have hne : F (hpick y.1 y.2).choose ≠ 0 := hF_ne_of_pick y
    have hex : ∃ y' : {y // y ∈ t}, (hpick y'.1 y'.2).choose = (hpick y.1 y.2).choose := ⟨y, rfl⟩
    refine ⟨?_, hne⟩
    dsimp only [c]
    simp only [hex, ↓reduceDIte]
    have htr_pos : 0 < (F (hpick y.1 y.2).choose).trace.re :=
      posSemidef_re_trace_pos (hF_psd _) hne
    exact div_pos (mul_pos hd_pos (hw_pos hex.choose.1 hex.choose.2)) htr_pos
  · have hsum_s : ∑ x ∈ s, c x • F x = ∑ y ∈ t, ((d : ℝ) * w y) • y := by
      rw [Finset.sum_image (f := fun x => c x • F x) (fun a _ b _ h => hinj a b h)]
      rw [← Finset.sum_attach (s := t) (f := fun y => ((d : ℝ) * w y) • y)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hne : F (hpick y.1 y.2).choose ≠ 0 := hF_ne_of_pick y
      have hex : ∃ y' : {y // y ∈ t}, (hpick y'.1 y'.2).choose = (hpick y.1 y.2).choose := ⟨y, rfl⟩
      have hch : hex.choose = y := hinj hex.choose y hex.choose_spec
      have hvy : ((F (hpick y.1 y.2).choose).trace.re)⁻¹ • F (hpick y.1 y.2).choose = y.1 := by
        have h1 := (hpick y.1 y.2).choose_spec.2
        simpa [v, hne] using h1
      dsimp only [c]
      simp only [hex, ↓reduceDIte]
      have hw_eq : w hex.choose.1 = w y.1 := congrArg (fun z : {y // y ∈ t} => w z.1) hch
      calc ((d : ℝ) * w hex.choose.1 / (F (hpick y.1 y.2).choose).trace.re) •
              F (hpick y.1 y.2).choose
          = ((d : ℝ) * w y.1) • (((F (hpick y.1 y.2).choose).trace.re)⁻¹ •
              F (hpick y.1 y.2).choose) := by
            rw [hw_eq, smul_smul, div_eq_mul_inv, mul_assoc]
        _ = ((d : ℝ) * w y.1) • y.1 := by rw [hvy]
    rw [hsum_s]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hwx]
    dsimp only [ρ0]
    rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]

/-! ### 3. Two-stage root equalization and compression (Section 3.1) -/

private theorem sum_range_eq_sum_fin {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ∑ k' ∈ Finset.range n, f k' = ∑ i : Fin n, f i.1 := by
  rw [Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun k' hk' => by simp [Finset.mem_range.mp hk']

private theorem submatrix_cast_kraus_eq {r m : ℕ} {d₀ : Fin m → ℕ} {O : Type*}
    (P : FineGrainedLOCC m d₀ O) {v : List ℕ} {a b : ℕ} (hab : a = b) (s : ℝ)
    (ha : r = P.nextDim v a) (hb : r = P.nextDim v b) :
    (s • P.kraus v a).submatrix (Fin.cast ha) id =
      (s • P.kraus v b).submatrix (Fin.cast hb) id := by
  subst hab; rfl

private theorem equalized_povm_hasSum {dloc : ℕ}
    (E : ℕ → Matrix (Fin dloc) (Fin dloc) ℂ) (hE_psd : ∀ k, (E k).PosSemidef)
    (hE_sum : HasSum E 1) (diff : ℕ → ℝ)
    (a b : ℕ → ℝ) (ha_def : ∀ k, a k = max (diff k) 0) (hb_def : ∀ k, b k = max (-diff k) 0)
    (ha_summable : Summable a) (hb_summable : Summable b)
    (M : ℝ) (hM_eq_a : ∑' k, a k = M) (hM_eq_b : ∑' k, b k = M) (hM_pos : 0 < M) :
    HasSum
      (Sum.elim
        (fun p : ℕ × ℕ =>
          if 0 < a p.1 ∧ 0 < b p.2 then (b p.2 / M) • E p.1 + (a p.1 / M) • E p.2 else 0)
        (fun k : ℕ => if diff k = 0 then E k else 0)) 1 := by
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => by rw [ha_def]; exact le_max_right _ _
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k => by rw [hb_def]; exact le_max_right _ _
  have hE_norm_sum : Summable (fun k => ‖E k‖) := by
    let trL : Matrix (Fin dloc) (Fin dloc) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun X => X.trace.re
        map_add' := fun X Y => by simp [Matrix.trace_add]
        map_smul' := fun c X => by simp [Matrix.trace_smul] }
    have htr : Summable (fun k => (E k).trace.re) :=
      (hE_sum.summable.map trL trL.continuous_of_finiteDimensional).congr fun _ => rfl
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => FineGrainedLOCC.norm_le_of_posSemidef_trace (hE_psd k)) htr
  have hE_pos_sum : Summable (fun i => if 0 < a i then E i else 0) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => by split_ifs <;> simp [norm_nonneg]) hE_norm_sum)
  have hE_neg_sum : Summable (fun j => if 0 < b j then E j else 0) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by split_ifs <;> simp [norm_nonneg]) hE_norm_sum)
  have hE_zero_sum : Summable (fun k => if diff k = 0 then E k else 0) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by split_ifs <;> simp [norm_nonneg]) hE_norm_sum)
  have htri : ∀ k, E k = (if 0 < a k then E k else 0) + (if 0 < b k then E k else 0) +
      (if diff k = 0 then E k else 0) := fun k => by
    rcases lt_trichotomy (diff k) 0 with hlt | heq | hgt
    · have ha0 : ¬ 0 < a k := by rw [ha_def, max_eq_right hlt.le]; exact lt_irrefl 0
      have hb0 : 0 < b k := by
        rw [hb_def]; exact lt_of_lt_of_le (neg_pos.mpr hlt) (le_max_left _ _)
      simp [ha0, hb0, hlt.ne]
    · have ha0 : ¬ 0 < a k := by rw [ha_def, heq]; simp
      have hb0 : ¬ 0 < b k := by rw [hb_def, heq]; simp
      simp [ha0, hb0, heq]
    · have ha0 : 0 < a k := by
        rw [ha_def]; exact lt_of_lt_of_le hgt (le_max_left _ _)
      have hb0 : ¬ 0 < b k := by
        rw [hb_def, max_eq_right (neg_nonpos.mpr hgt.le)]; exact lt_irrefl 0
      simp [ha0, hb0, hgt.ne']
  have hsum_split : (∑' i, if 0 < a i then E i else 0) +
      (∑' j, if 0 < b j then E j else 0) +
      (∑' k, if diff k = 0 then E k else 0) = 1 := by
    have h1 := ((hE_pos_sum.hasSum.add hE_neg_sum.hasSum).add hE_zero_sum.hasSum).congr_fun htri
    exact h1.unique hE_sum
  have hba_sum1 : HasSum (fun j => if 0 < b j then b j / M else 0) 1 := by
    have h1 := hb_summable.hasSum.div_const M
    rw [hM_eq_b, div_self hM_pos.ne'] at h1
    refine h1.congr_fun fun j => ?_
    split_ifs with h
    · rfl
    · have hb0 : b j = 0 := le_antisymm (not_lt.mp h) (hb_nonneg j)
      simp [hb0]
  have hab_sum1 : HasSum (fun i => if 0 < a i then a i / M else 0) 1 := by
    have h1 := ha_summable.hasSum.div_const M
    rw [hM_eq_a, div_self hM_pos.ne'] at h1
    refine h1.congr_fun fun i => ?_
    split_ifs with h
    · rfl
    · have ha0 : a i = 0 := le_antisymm (not_lt.mp h) (ha_nonneg i)
      simp [ha0]
  have hprod1 : HasSum (fun p : ℕ × ℕ =>
      if 0 < a p.1 ∧ 0 < b p.2 then (b p.2 / M) • E p.1 else 0)
      (∑' i, if 0 < a i then E i else 0) := by
    have hsm : Summable (fun p : ℕ × ℕ =>
        if 0 < a p.1 ∧ 0 < b p.2 then (b p.2 / M) • E p.1 else 0) := by
      refine Summable.of_norm ?_
      have hbn : Summable (fun p : ℕ × ℕ => (b p.2 / M) * ‖E p.1‖) := by
        have hmul := hE_norm_sum.mul_of_nonneg (hb_summable.div_const M)
          (fun _ => norm_nonneg _) (fun _ => div_nonneg (hb_nonneg _) hM_pos.le)
        exact hmul.congr fun p => mul_comm _ _
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hbn
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hb_nonneg p.2) hM_pos.le)]
      · rw [norm_zero]; exact mul_nonneg (div_nonneg (hb_nonneg p.2) hM_pos.le) (norm_nonneg _)
    refine hsm.hasSum_iff.mpr ?_
    rw [hsm.tsum_prod' (fun i => hsm.comp_injective (Prod.mk_right_injective i))]
    refine tsum_congr fun i => ?_
    by_cases hi : 0 < a i
    · simp only [hi, true_and, ↓reduceIte]
      calc (∑' j, if 0 < b j then (b j / M) • E i else 0)
          = ∑' j, (if 0 < b j then b j / M else 0) • E i :=
            tsum_congr fun j => by split_ifs <;> simp
        _ = (1 : ℝ) • E i := (hba_sum1.smul_const (E i)).tsum_eq
        _ = E i := one_smul _ _
    · simp [hi]
  have hprod2 : HasSum (fun p : ℕ × ℕ =>
      if 0 < a p.1 ∧ 0 < b p.2 then (a p.1 / M) • E p.2 else 0)
      (∑' j, if 0 < b j then E j else 0) := by
    have hsm : Summable (fun p : ℕ × ℕ =>
        if 0 < a p.1 ∧ 0 < b p.2 then (a p.1 / M) • E p.2 else 0) := by
      refine Summable.of_norm ?_
      have han : Summable (fun p : ℕ × ℕ => (a p.1 / M) * ‖E p.2‖) :=
        (ha_summable.div_const M).mul_of_nonneg hE_norm_sum
          (fun _ => div_nonneg (ha_nonneg _) hM_pos.le) (fun _ => norm_nonneg _)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) han
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ha_nonneg p.1) hM_pos.le)]
      · rw [norm_zero]; exact mul_nonneg (div_nonneg (ha_nonneg p.1) hM_pos.le) (norm_nonneg _)
    refine hsm.hasSum_iff.mpr ?_
    have hswap : (∑' p : ℕ × ℕ, if 0 < a p.1 ∧ 0 < b p.2 then (a p.1 / M) • E p.2 else 0) =
        ∑' p : ℕ × ℕ, if 0 < a p.2 ∧ 0 < b p.1 then (a p.2 / M) • E p.1 else 0 :=
      ((Equiv.prodComm ℕ ℕ).tsum_eq fun p : ℕ × ℕ =>
        if 0 < a p.1 ∧ 0 < b p.2 then (a p.1 / M) • E p.2 else 0).symm
    rw [hswap]
    have hsm_sw : Summable (fun p : ℕ × ℕ =>
        if 0 < a p.2 ∧ 0 < b p.1 then (a p.2 / M) • E p.1 else 0) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hsm
    rw [hsm_sw.tsum_prod' (fun j => hsm_sw.comp_injective (Prod.mk_right_injective j))]
    refine tsum_congr fun j => ?_
    by_cases hj : 0 < b j
    · simp only [hj, and_true, ↓reduceIte]
      calc (∑' i, if 0 < a i then (a i / M) • E j else 0)
          = ∑' i, (if 0 < a i then a i / M else 0) • E j :=
            tsum_congr fun i => by split_ifs <;> simp
        _ = (1 : ℝ) • E j := (hab_sum1.smul_const (E j)).tsum_eq
        _ = E j := one_smul _ _
    · simp [hj]
  have hF_inl : HasSum (fun p : ℕ × ℕ =>
      if 0 < a p.1 ∧ 0 < b p.2 then (b p.2 / M) • E p.1 + (a p.1 / M) • E p.2 else 0)
      ((∑' i, if 0 < a i then E i else 0) + (∑' j, if 0 < b j then E j else 0)) :=
    (hprod1.add hprod2).congr_fun fun p => by split_ifs <;> simp
  rw [← hsum_split]
  exact hasSum_sum_elim hF_inl hE_zero_sum.hasSum

/-- **Two-stage root measurement compression (First Method, Section 3.1)**:
for any normalized ensemble `S` and any protocol `P` of depth `≤ ℓ + 1` with `P.isLeaf [] = false`,
there exists a finite root measurement with at most `2 * (d₀ (P.party []))^2` nonzero outcomes,
each followed by one of the original continuation subtrees of `P` (with depth `≤ ℓ`), achieving the
exact same success probability `P.successProb S` and preserving any upper bound `M` on local
dimensions. -/
private theorem compressRoot_firstMethod {m n : ℕ} {d₀ M : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (hS : S.IsNormalized)
    (P : FineGrainedLOCC m d₀ (Fin n)) (hroot : P.isLeaf [] = false)
    {ℓ : ℕ} (hℓ : P.HasDepthAtMost (ℓ + 1)) (hdims_le : ∀ v j, P.dims v j ≤ M j) :
    ∃ (nextD : ℕ → ℕ)
      (A : ∀ k, Matrix (Fin (nextD k)) (Fin (d₀ (P.party []))) ℂ)
      (hA : HasSum (fun k => (A k)ᴴ * A k) 1)
      (Q : ∀ k, FineGrainedLOCC m (Function.update d₀ (P.party []) (nextD k)) (Fin n)),
      (∀ k, (Q k).HasDepthAtMost ℓ) ∧
      (∀ k u j, (Q k).dims u j ≤ M j) ∧
      {k : ℕ | A k ≠ 0}.Finite ∧
      {k : ℕ | A k ≠ 0}.ncard ≤ 2 * (d₀ (P.party [])) ^ 2 ∧
      (glueRoot (P.party []) (P.outcome []) nextD A hA Q).successProb S = P.successProb S := by
  classical
  let p₀ := P.party []
  let dloc := d₀ p₀
  have hdloc : 0 < dloc := S.pos_dim_of_isNormalized hS p₀
  let E : ℕ → Matrix (Fin dloc) (Fin dloc) ℂ := fun k => (P.kraus [] k)ᴴ * P.kraus [] k
  have hE_psd : ∀ k, (E k).PosSemidef := fun k => posSemidef_conjTranspose_mul_self _
  have hE_sum : HasSum E 1 := P.completeness [] hroot
  let qLin : Matrix (Fin dloc) (Fin dloc) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X => (X * reducedState p₀ S.avgState).trace.re
      map_add' := fun X Y => by simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c X => by simp [Matrix.trace_smul] }
  have hqLin_one : qLin 1 = 1 := by
    simp only [qLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mul, trace_reducedState,
      S.trace_avgState, S.totalProb_eq_sum, (S.isNormalized_iff).mp hS, Complex.ofReal_one,
      Complex.one_re]
  let q : ℕ → ℝ := fun k => qLin (E k)
  have hq_eq : ∀ k, q k =
      (localOp p₀ (P.kraus [] k) * S.avgState * (localOp p₀ (P.kraus [] k))ᴴ).trace.re :=
    fun k => by
    change (((P.kraus [] k)ᴴ * P.kraus [] k) * reducedState p₀ S.avgState).trace.re = _
    rw [← trace_localOpSame_mul, ← localOp_conjTranspose_mul,
      Matrix.trace_mul_comm (localOp p₀ (P.kraus [] k) * S.avgState), ← Matrix.mul_assoc]
  have hq_nonneg : ∀ k, 0 ≤ q k := fun k => by
    rw [hq_eq k]
    exact (Complex.nonneg_iff.mp
      (S.avgState_posSemidef.mul_mul_conjTranspose_same _).trace_nonneg).1
  have hq_sum : HasSum q 1 := by
    have h1 := hE_sum.map qLin qLin.continuous_of_finiteDimensional
    rw [hqLin_one] at h1
    exact h1.congr_fun fun _ => rfl
  let w : ℕ → ℝ := fun k =>
    ∑' u : {u : List ℕ // (subtree P k).IsLeafNode u},
      S.prob ((subtree P k).outcome u.1) *
        ((subtree P k).cumCP u.1 (localOp p₀ (P.kraus [] k) *
          S.state ((subtree P k).outcome u.1) *
          (localOp p₀ (P.kraus [] k))ᴴ)).trace.re
  let t : ℝ := P.successProb S
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k => tsum_nonneg fun u => by
    refine mul_nonneg (S.prob_nonneg _) ?_
    rw [FineGrainedLOCC.cumCP_apply]
    have hpsd := ((S.isDensity ((subtree P k).outcome u.1)).posSemidef.mul_mul_conjTranspose_same
      (localOp p₀ (P.kraus [] k))).mul_mul_conjTranspose_same ((subtree P k).cumKraus u.1)
    exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  have hw_le_q : ∀ k, w k ≤ q k := fun k => by
    have hsub_term : (subtree P k).Terminates :=
      (subtree P k).terminates_of_hasDepthAtMost (subtree_hasDepthAtMost P hroot hℓ k)
    let σk := localOp p₀ (P.kraus [] k) * S.avgState * (localOp p₀ (P.kraus [] k))ᴴ
    let Lσ : Matrix (MultiIdx ((subtree P k).dims [])) (MultiIdx ((subtree P k).dims [])) ℂ →ₗ[ℝ]
        ℝ :=
      { toFun := fun X => (X * σk).trace.re
        map_add' := fun X Y => by simp [Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun c X => by simp [Matrix.trace_smul] }
    have hq_has : HasSum (fun u : {u : List ℕ // (subtree P k).IsLeafNode u} =>
        ((subtree P k).cumCP u.1 σk).trace.re) (q k) := by
      have h1 := (FineGrainedLOCC.terminates_iff _).mp hsub_term
      have h2 := h1.map Lσ Lσ.continuous_of_finiteDimensional
      simp only [Lσ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mul] at h2
      rw [hq_eq k]
      refine h2.congr_fun fun u => ?_
      change ((subtree P k).cumCP u.1 σk).trace.re =
        (((subtree P k).cumKraus u.1)ᴴ * (subtree P k).cumKraus u.1 * σk).trace.re
      rw [FineGrainedLOCC.cumCP_apply, Matrix.trace_mul_comm ((subtree P k).cumKraus u.1 * σk),
        ← Matrix.mul_assoc]
    have hle_u : ∀ u : {u : List ℕ // (subtree P k).IsLeafNode u},
        S.prob ((subtree P k).outcome u.1) *
          ((subtree P k).cumCP u.1 (localOp p₀ (P.kraus [] k) *
            S.state ((subtree P k).outcome u.1) *
            (localOp p₀ (P.kraus [] k))ᴴ)).trace.re ≤
        ((subtree P k).cumCP u.1 σk).trace.re := fun u => by
      have hσk : σk = ∑ i : Fin n, S.prob i •
          (localOp p₀ (P.kraus [] k) * S.state i * (localOp p₀ (P.kraus [] k))ᴴ) := by
        dsimp only [σk]
        rw [← Cslib.Quantum.densityConj_apply, S.avgState_eq_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.map_smul_of_tower, Cslib.Quantum.densityConj_apply]
      rw [hσk, map_sum, Matrix.trace_sum, Complex.re_sum]
      have hterm_eq : ∀ i : Fin n,
          ((subtree P k).cumCP u.1 (S.prob i • (localOp p₀ (P.kraus [] k) * S.state i *
            (localOp p₀ (P.kraus [] k))ᴴ))).trace.re =
          S.prob i * ((subtree P k).cumCP u.1 (localOp p₀ (P.kraus [] k) * S.state i *
            (localOp p₀ (P.kraus [] k))ᴴ)).trace.re := fun i => by
        rw [LinearMap.map_smul_of_tower, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      simp_rw [hterm_eq]
      exact Finset.single_le_sum
        (f := fun i => S.prob i * ((subtree P k).cumCP u.1 (localOp p₀ (P.kraus [] k) *
          S.state i * (localOp p₀ (P.kraus [] k))ᴴ)).trace.re)
        (fun i _ => mul_nonneg (S.prob_nonneg i) (by
          rw [FineGrainedLOCC.cumCP_apply]
          exact (Complex.nonneg_iff.mp (((S.isDensity i).posSemidef.mul_mul_conjTranspose_same
            _).mul_mul_conjTranspose_same _).trace_nonneg).1))
        (Finset.mem_univ ((subtree P k).outcome u.1))
    have hw_sum : Summable (fun u : {u : List ℕ // (subtree P k).IsLeafNode u} =>
        S.prob ((subtree P k).outcome u.1) *
          ((subtree P k).cumCP u.1 (localOp p₀ (P.kraus [] k) *
            S.state ((subtree P k).outcome u.1) *
            (localOp p₀ (P.kraus [] k))ᴴ)).trace.re) :=
      Summable.of_nonneg_of_le (fun u => mul_nonneg (S.prob_nonneg _) (by
        rw [FineGrainedLOCC.cumCP_apply]
        exact (Complex.nonneg_iff.mp (((S.isDensity _).posSemidef.mul_mul_conjTranspose_same
          _).mul_mul_conjTranspose_same _).trace_nonneg).1)) hle_u hq_has.summable
    rw [← hq_has.tsum_eq]
    exact hw_sum.tsum_le_tsum hle_u hq_has.summable
  have hw_sum : HasSum w t := by
    have hsm : Summable w := Summable.of_nonneg_of_le hw_nonneg hw_le_q hq_sum.summable
    have heq : t = ∑' k, w k := successProb_eq_tsum_subtree P hroot S
    exact heq ▸ hsm.hasSum
  have hscaled_branch : ∀ (idx : ℕ) (c : ℝ), 0 ≤ c →
      (∑' u : {u : List ℕ // (subtree P idx).IsLeafNode u},
        S.prob ((subtree P idx).outcome u.1) *
          ((subtree P idx).cumCP u.1 (localOp p₀ (Real.sqrt c • P.kraus [] idx) *
            S.state ((subtree P idx).outcome u.1) *
            (localOp p₀ (Real.sqrt c • P.kraus [] idx))ᴴ)).trace.re) = c * w idx :=
    fun idx c hc => by
      dsimp only [w]
      rw [← tsum_mul_left]
      refine tsum_congr fun u => ?_
      rw [localOp_smul_real, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hc, LinearMap.map_smul_of_tower,
        Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      ring
  have hscaled_gram : ∀ (idx : ℕ) (c : ℝ), 0 ≤ c →
      (Real.sqrt c • P.kraus [] idx)ᴴ * (Real.sqrt c • P.kraus [] idx) = c • E idx :=
    fun idx c hc => by
      rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Real.mul_self_sqrt hc]
  -- Define excess `a k = max (w k - t * q k) 0` and deficit `b k = max (t * q k - w k) 0`.
  let diff : ℕ → ℝ := fun k => w k - t * q k
  let a : ℕ → ℝ := fun k => max (diff k) 0
  let b : ℕ → ℝ := fun k => max (-diff k) 0
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => le_max_right _ _
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k => le_max_right _ _
  have hdiff_sum : HasSum diff 0 := by
    have h1 := hw_sum.sub (hq_sum.mul_left t)
    simpa only [mul_one, sub_self] using h1
  have ha_summable : Summable a := by
    refine Summable.of_nonneg_of_le ha_nonneg (fun k => ?_)
      (hw_sum.summable.add (hq_sum.summable.mul_left |t|))
    dsimp only [a, diff]
    refine max_le ?_ (add_nonneg (hw_nonneg k) (mul_nonneg (abs_nonneg t) (hq_nonneg k)))
    have : -(t * q k) ≤ |t| * q k := by nlinarith [neg_le_abs t, hq_nonneg k]
    linarith
  have hb_summable : Summable b := by
    refine Summable.of_nonneg_of_le hb_nonneg (fun k => ?_)
      (hw_sum.summable.add (hq_sum.summable.mul_left |t|))
    dsimp only [b, diff]
    refine max_le ?_ (add_nonneg (hw_nonneg k) (mul_nonneg (abs_nonneg t) (hq_nonneg k)))
    have : t * q k ≤ |t| * q k := mul_le_mul_of_nonneg_right (le_abs_self t) (hq_nonneg k)
    linarith [hw_nonneg k]
  let M : ℝ := ∑' k, a k
  have hM_eq_b : ∑' k, b k = M := by
    have hab : ∀ k, a k - b k = diff k := fun k => by
      dsimp only [a, b]
      rcases le_total (diff k) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    have hsub := (ha_summable.hasSum.sub hb_summable.hasSum).congr_fun fun k => (hab k).symm
    have h0 : M - ∑' k, b k = 0 := hsub.unique hdiff_sum
    linarith
  have hM_nonneg : 0 ≤ M := tsum_nonneg ha_nonneg
  by_cases hM0 : M = 0
  · -- Case A (`M = 0`): every outcome already satisfies `w k = t * q k`.
    have hdiff0 : ∀ k, w k = t * q k := fun k => by
      have ha0 : a k = 0 := by
        by_contra hne
        have hpos : 0 < a k := lt_of_le_of_ne (ha_nonneg k) (Ne.symm hne)
        have hle : a k ≤ M := ha_summable.le_tsum k fun j _ => ha_nonneg j
        linarith
      have hb0 : b k = 0 := by
        by_contra hne
        have hpos : 0 < b k := lt_of_le_of_ne (hb_nonneg k) (Ne.symm hne)
        have hle : b k ≤ ∑' j, b j := hb_summable.le_tsum k fun j _ => hb_nonneg j
        linarith
      have h1 : diff k ≤ 0 := le_trans (le_max_left _ _) ha0.le
      have h2 : -diff k ≤ 0 := le_trans (le_max_left _ _) hb0.le
      dsimp only [diff] at h1 h2
      linarith
    obtain ⟨s, c, hs_card, hc_pos, hsum_c⟩ := exists_caratheodory_povm_subset hdloc E hE_psd hE_sum
    let emb := s.equivFin.symm
    let nextD : ℕ → ℕ := fun k' =>
      if hk : k' < s.card then P.nextDim [] (emb ⟨k', hk⟩).1 else 0
    let A : ∀ k', Matrix (Fin (nextD k')) (Fin dloc) ℂ := fun k' =>
      if hk : k' < s.card then
        (Real.sqrt (c (emb ⟨k', hk⟩).1) • P.kraus [] (emb ⟨k', hk⟩).1).submatrix
          (Fin.cast (by simp only [nextD, hk, ↓reduceDIte])) id
      else 0
    have hA_gram : ∀ k', (A k')ᴴ * A k' =
        if hk : k' < s.card then c (emb ⟨k', hk⟩).1 • E (emb ⟨k', hk⟩).1 else 0 := fun k' => by
      dsimp only [A]
      split_ifs with hk
      · rw [submatrix_cast_conjTranspose_mul_self,
          hscaled_gram _ _ (hc_pos _ (emb ⟨k', hk⟩).2).1.le]
      · simp
    have hA_sum : HasSum (fun k' => (A k')ᴴ * A k') 1 := by
      have hs1 : ∑ k' ∈ Finset.range s.card, (A k')ᴴ * A k' = 1 := by
        rw [sum_range_eq_sum_fin]
        have heq : ∑ i : Fin s.card, (A i)ᴴ * A i =
            ∑ i : Fin s.card, c (emb i).1 • E (emb i).1 :=
          Finset.sum_congr rfl fun i _ => by simp only [hA_gram, i.2, ↓reduceDIte]
        rw [heq, Equiv.sum_comp emb (fun x : {x // x ∈ s} => c x.1 • E x.1),
          Finset.sum_coe_sort s (fun x => c x • E x), hsum_c]
      rw [← hs1]
      exact hasSum_sum_of_ne_finset_zero (s := Finset.range s.card) fun k' hk' => by
        rw [Finset.mem_range, not_lt] at hk'
        rw [hA_gram]
        simp only [not_lt.mpr hk', ↓reduceDIte]
    let Q : ∀ k', FineGrainedLOCC m (Function.update d₀ p₀ (nextD k')) (Fin n) := fun k' =>
      if hk : k' < s.card then
        castInitDim (congrArg (Function.update d₀ p₀)
          (show P.nextDim [] (emb ⟨k', hk⟩).1 = nextD k' by simp only [nextD, hk, ↓reduceDIte]))
          (subtree P (emb ⟨k', hk⟩).1)
      else trivialLeafProtocol _ p₀ (P.outcome [])
    refine ⟨nextD, A, hA_sum, Q, fun k' => ?_, fun k' u j => ?_, ?_, ?_, ?_⟩
    · dsimp only [Q]
      split_ifs with hk
      · exact castInitDim_hasDepthAtMost _ _ (subtree_hasDepthAtMost P hroot hℓ (emb ⟨k', hk⟩).1)
      · exact trivialLeafProtocol_hasDepthAtMost _ p₀ (P.outcome []) ℓ
    · dsimp only [Q]
      split_ifs with hk
      · rw [castInitDim_dims, subtree_dims]
        exact hdims_le (u ++ [(emb ⟨k', hk⟩).1]) j
      · refine trivialLeafProtocol_dims_le p₀ (P.outcome []) (fun i => ?_) u j
        by_cases h : i = p₀
        · subst h
          dsimp only [p₀]
          simp only [nextD, hk, ↓reduceDIte, Function.update_self]
          exact Nat.zero_le _
        · have h1 := hdims_le [] i
          rw [show P.dims [] i = d₀ i from rfl] at h1
          dsimp only [p₀] at h
          rw [Function.update_of_ne h]
          exact h1
    · exact (Finset.finite_toSet (Finset.range s.card)).subset fun k' hk' => by
        simp only [Set.mem_ofPred_eq, ne_eq, Finset.mem_coe, Finset.mem_range] at hk' ⊢
        by_contra hge
        exact hk' (by dsimp only [A]; simp only [hge, ↓reduceDIte])
    · have hsub : {k' : ℕ | A k' ≠ 0} ⊆ (Finset.range s.card : Set ℕ) := fun k' hk' => by
        simp only [Set.mem_ofPred_eq, ne_eq, Finset.mem_coe, Finset.mem_range] at hk' ⊢
        by_contra hge
        exact hk' (by dsimp only [A]; simp only [hge, ↓reduceDIte])
      calc {k' : ℕ | A k' ≠ 0}.ncard
          ≤ (Finset.range s.card : Set ℕ).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = s.card := by rw [Set.ncard_coe_finset, Finset.card_range]
        _ ≤ dloc ^ 2 := hs_card
        _ ≤ 2 * dloc ^ 2 := by omega
    · rw [glueRoot_successProb, tsum_eq_sum (s := Finset.range s.card)]
      · rw [sum_range_eq_sum_fin]
        have hsum_i : ∑ i : Fin s.card,
            (∑' u : {u : List ℕ // (Q i).IsLeafNode u},
              S.prob ((Q i).outcome u.1) *
                ((Q i).cumCP u.1 (localOp p₀ (A i) * S.state ((Q i).outcome u.1) *
                  (localOp p₀ (A i))ᴴ)).trace.re) =
            ∑ i : Fin s.card, c (emb i).1 * w (emb i).1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hQeq : Q i = castInitDim (congrArg (Function.update d₀ p₀)
              (show P.nextDim [] (emb i).1 = nextD i by simp only [nextD, i.2, ↓reduceDIte]))
              (subtree P (emb i).1) := by dsimp only [Q]; simp only [i.2, ↓reduceDIte]
          have hAeq : A i = (Real.sqrt (c (emb i).1) • P.kraus [] (emb i).1).submatrix
              (Fin.cast (by simp only [nextD, i.2, ↓reduceDIte])) id := by
            dsimp only [A]; simp only [i.2, ↓reduceDIte]
          rw [hQeq, hAeq, castInitDim_branch, hscaled_branch _ _ (hc_pos _ (emb i).2).1.le]
        rw [hsum_i, Equiv.sum_comp emb (fun x : {x // x ∈ s} => c x.1 * w x.1),
          Finset.sum_coe_sort s (fun x => c x * w x)]
        calc ∑ x ∈ s, c x * w x
            = ∑ x ∈ s, c x * (t * q x) := Finset.sum_congr rfl fun x _ => by rw [hdiff0 x]
          _ = t * ∑ x ∈ s, c x * qLin (E x) := by rw [Finset.mul_sum]; congr 1; ext x; ring
          _ = t * qLin (∑ x ∈ s, c x • E x) := by
              rw [map_sum]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
              rw [LinearMap.map_smul, smul_eq_mul]
          _ = t := by rw [hsum_c, hqLin_one, mul_one]
      · intro k' hk'
        rw [Finset.mem_range, not_lt] at hk'
        have hA0 : A k' = 0 := by dsimp only [A]; simp only [not_lt.mpr hk', ↓reduceDIte]
        have h0 : (∑' u : {u : List ℕ // (Q k').IsLeafNode u},
            S.prob ((Q k').outcome u.1) *
              ((Q k').cumCP u.1 (localOp p₀ (A k') * S.state ((Q k').outcome u.1) *
                (localOp p₀ (A k'))ᴴ)).trace.re) =
            ∑' _ : {u : List ℕ // (Q k').IsLeafNode u}, (0 : ℝ) :=
          tsum_congr fun u => by simp [hA0, localOp_zero]
        rw [h0, tsum_zero]
  · -- Case B (`M > 0`): product-coupling equalization + Lemma 2 + Carathéodory (Lemma 3).
    have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
    let F : (ℕ × ℕ) ⊕ ℕ → Matrix (Fin dloc) (Fin dloc) ℂ :=
      Sum.elim
        (fun p => if 0 < a p.1 ∧ 0 < b p.2 then (b p.2 / M) • E p.1 + (a p.1 / M) • E p.2 else 0)
        (fun k => if diff k = 0 then E k else 0)
    have hF_psd : ∀ x, (F x).PosSemidef := fun x => by
      cases x with
      | inl p =>
        rcases p with ⟨i, j⟩
        dsimp only [F, Sum.elim_inl]
        split_ifs
        · exact (posSemidef_real_smul (hE_psd i) (div_nonneg (hb_nonneg j) hM_pos.le)).add
            (posSemidef_real_smul (hE_psd j) (div_nonneg (ha_nonneg i) hM_pos.le))
        · exact Matrix.PosSemidef.zero
      | inr k =>
        dsimp only [F, Sum.elim_inr]
        split_ifs
        · exact hE_psd k
        · exact Matrix.PosSemidef.zero
    have hF_sum : HasSum F 1 :=
      equalized_povm_hasSum E hE_psd hE_sum diff a b (fun _ => rfl) (fun _ => rfl)
        ha_summable hb_summable M rfl hM_eq_b hM_pos
    -- Apply Carathéodory (Lemma 3) to `F` to get `≤ dloc^2` equalized first-stage terms.
    obtain ⟨s, c, hs_card, hc_pos, hsum_c⟩ := exists_caratheodory_povm_subset hdloc F hF_psd hF_sum
    let emb := s.equivFin.symm
    let slotIdx : ℕ → ℕ := fun k' =>
      if hk : k' / 2 < s.card then
        match (emb ⟨k' / 2, hk⟩).1 with
        | Sum.inl (i, j) => if k' % 2 = 0 then i else j
        | Sum.inr k => k
      else 0
    let slotWeight : ℕ → ℝ := fun k' =>
      if hk : k' / 2 < s.card then
        let x := (emb ⟨k' / 2, hk⟩).1
        match x with
        | Sum.inl (i, j) => if k' % 2 = 0 then c x * (b j / M) else c x * (a i / M)
        | Sum.inr _ => if k' % 2 = 0 then c x else 0
      else 0
    have hslotW_nonneg : ∀ k', 0 ≤ slotWeight k' := fun k' => by
      dsimp only [slotWeight]
      by_cases hk : k' / 2 < s.card
      · simp only [hk, ↓reduceDIte]
        have hcp : 0 ≤ c (emb ⟨k' / 2, hk⟩).1 := (hc_pos _ (emb ⟨k' / 2, hk⟩).2).1.le
        rcases hx : (emb ⟨k' / 2, hk⟩).1 with ⟨i, j⟩ | k
        · rw [hx] at hcp
          dsimp only
          split_ifs
          · exact mul_nonneg hcp (div_nonneg (hb_nonneg j) hM_pos.le)
          · exact mul_nonneg hcp (div_nonneg (ha_nonneg i) hM_pos.le)
        · rw [hx] at hcp
          dsimp only
          split_ifs
          · exact hcp
          · exact le_rfl
      · simp only [hk, ↓reduceDIte]; exact le_rfl
    let nextD : ℕ → ℕ := fun k' =>
      if k' < 2 * s.card then P.nextDim [] (slotIdx k') else 0
    -- Explicitly invoke Lemma 2 (`matrix_sum_support_factorization`) on each `Sum.inl (i, j)` pair
    -- to obtain the two-stage factorization `C * B = X`, `D * B = Y`, `Cᴴ C + Dᴴ D = 1`.
    let stagePair (idx : Fin s.card) (i j : ℕ) :
        Matrix (Fin (P.nextDim [] i)) (Fin dloc) ℂ ×
          Matrix (Fin (P.nextDim [] j)) (Fin dloc) ℂ :=
      let x := (emb idx).1
      let X := Real.sqrt (c x * (b j / M)) • P.kraus [] i
      let Y := Real.sqrt (c x * (a i / M)) • P.kraus [] j
      let hfac := matrix_sum_support_factorization X Y
      let B := hfac.choose_spec.choose
      let C := hfac.choose_spec.choose_spec.choose
      let D := hfac.choose_spec.choose_spec.choose_spec.choose
      (C * B, D * B)
    have hstagePair_eq : ∀ (idx : Fin s.card) (i j : ℕ),
        (stagePair idx i j).1 = Real.sqrt (c (emb idx).1 * (b j / M)) • P.kraus [] i ∧
        (stagePair idx i j).2 = Real.sqrt (c (emb idx).1 * (a i / M)) • P.kraus [] j :=
      fun idx i j => by
        dsimp only [stagePair]
        let X := Real.sqrt (c (emb idx).1 * (b j / M)) • P.kraus [] i
        let Y := Real.sqrt (c (emb idx).1 * (a i / M)) • P.kraus [] j
        let hfac := matrix_sum_support_factorization X Y
        exact ⟨hfac.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1,
          hfac.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1⟩
    let A : ∀ k', Matrix (Fin (nextD k')) (Fin dloc) ℂ := fun k' =>
      if hk : k' < 2 * s.card then
        have hk2 : k' / 2 < s.card := by omega
        match hx : (emb ⟨k' / 2, hk2⟩).1 with
        | Sum.inl (i, j) =>
          if hpar : k' % 2 = 0 then
            (stagePair ⟨k' / 2, hk2⟩ i j).1.submatrix
              (Fin.cast (by simp only [nextD, hk, ↓reduceIte, slotIdx, hk2, ↓reduceDIte, hx, hpar]))
              id
          else
            (stagePair ⟨k' / 2, hk2⟩ i j).2.submatrix
              (Fin.cast (by simp only [nextD, hk, ↓reduceIte, slotIdx, hk2, ↓reduceDIte, hx, hpar]))
              id
        | Sum.inr k =>
          if k' % 2 = 0 then
            (Real.sqrt (c (emb ⟨k' / 2, hk2⟩).1) • P.kraus [] k).submatrix
              (Fin.cast (by simp only [nextD, hk, ↓reduceIte, slotIdx, hk2, ↓reduceDIte, hx])) id
          else 0
      else 0
    have hA_eq_scaled : ∀ (k' : ℕ) (hk : k' < 2 * s.card),
        A k' = (Real.sqrt (slotWeight k') • P.kraus [] (slotIdx k')).submatrix
          (Fin.cast (by simp only [nextD, hk, ↓reduceIte])) id := fun k' hk => by
      have hk2 : k' / 2 < s.card := by omega
      dsimp only [A]
      simp only [hk, ↓reduceDIte]
      split
      · rename_i i j hx
        by_cases hpar : k' % 2 = 0
        · have hsi : slotIdx k' = i := by
            simp only [slotIdx, hk2, ↓reduceDIte, hx, hpar, ↓reduceIte]
          have hsw : slotWeight k' = c (emb ⟨k' / 2, hk2⟩).1 * (b j / M) := by
            simp only [slotWeight, hk2, ↓reduceDIte, hx, hpar, ↓reduceIte]
          simp only [hpar, ↓reduceDIte, (hstagePair_eq ⟨k' / 2, hk2⟩ i j).1, hsw]
          exact submatrix_cast_kraus_eq P hsi.symm _ _ _
        · have hsi : slotIdx k' = j := by
            simp only [slotIdx, hk2, ↓reduceDIte, hx, hpar, ↓reduceIte]
          have hsw : slotWeight k' = c (emb ⟨k' / 2, hk2⟩).1 * (a i / M) := by
            simp only [slotWeight, hk2, ↓reduceDIte, hx, hpar, ↓reduceIte]
          simp only [hpar, ↓reduceDIte, (hstagePair_eq ⟨k' / 2, hk2⟩ i j).2, hsw]
          exact submatrix_cast_kraus_eq P hsi.symm _ _ _
      · rename_i k hx
        have hsi : slotIdx k' = k := by
          simp only [slotIdx, hk2, ↓reduceDIte, hx]
        by_cases hpar : k' % 2 = 0
        · have hsw : slotWeight k' = c (emb ⟨k' / 2, hk2⟩).1 := by
            simp only [slotWeight, hk2, ↓reduceDIte, hx, hpar, ↓reduceIte]
          simp only [hpar, ↓reduceIte, hsw]
          exact submatrix_cast_kraus_eq P hsi.symm _ _ _
        · have hsw : slotWeight k' = 0 := by
            simp only [slotWeight, hk2, ↓reduceDIte, hx, hpar, ↓reduceIte]
          simp only [hpar, ↓reduceIte, hsw, Real.sqrt_zero, zero_smul]
          ext r col; rfl
    have hA_gram : ∀ k', (A k')ᴴ * A k' =
        if k' < 2 * s.card then slotWeight k' • E (slotIdx k') else 0 := fun k' => by
      by_cases hk : k' < 2 * s.card
      · simp only [hk, ↓reduceIte, hA_eq_scaled k' hk]
        rw [submatrix_cast_conjTranspose_mul_self, hscaled_gram _ _ (hslotW_nonneg k')]
      · have hA0 : A k' = 0 := by dsimp only [A]; simp only [hk, ↓reduceDIte]
        simp [hk, hA0]
    have hpair_gram : ∀ idx : Fin s.card,
        (A (2 * idx.1))ᴴ * A (2 * idx.1) + (A (2 * idx.1 + 1))ᴴ * A (2 * idx.1 + 1) =
          c (emb idx).1 • F (emb idx).1 := fun idx => by
      have h0 : 2 * idx.1 < 2 * s.card := by omega
      have h1 : 2 * idx.1 + 1 < 2 * s.card := by omega
      have hd0 : (2 * idx.1) / 2 = idx.1 := by omega
      have hd1 : (2 * idx.1 + 1) / 2 = idx.1 := by omega
      have hm0 : (2 * idx.1) % 2 = 0 := by omega
      have hm1 : (2 * idx.1 + 1) % 2 = 1 := by omega
      have hlt0 : (2 * idx.1) / 2 < s.card := by omega
      have hlt1 : (2 * idx.1 + 1) / 2 < s.card := by omega
      have hFne : F (emb idx).1 ≠ 0 := (hc_pos _ (emb idx).2).2
      rw [hA_gram, hA_gram]
      simp only [h0, h1, ↓reduceIte, slotWeight, slotIdx, hlt0, hlt1, ↓reduceDIte]
      have heq0 : (⟨(2 * idx.1) / 2, hlt0⟩ : Fin s.card) = idx := Fin.ext hd0
      have heq1 : (⟨(2 * idx.1 + 1) / 2, hlt1⟩ : Fin s.card) = idx := Fin.ext hd1
      rw [heq0, heq1]
      cases hx : (emb idx).1 with
      | inl p =>
        rcases p with ⟨i, j⟩
        have hab : 0 < a i ∧ 0 < b j := by
          by_contra hnot
          exact hFne (by simp [F, hx, hnot])
        simp only [F, Sum.elim_inl, hab, and_self, ↓reduceIte, hm0, hm1, one_ne_zero,
          smul_add, smul_smul]
      | inr k =>
        have hdk : diff k = 0 := by
          by_contra hnot
          exact hFne (by simp [F, hx, hnot])
        simp only [F, Sum.elim_inr, hdk, ↓reduceIte, hm0, hm1, one_ne_zero, zero_smul, add_zero]
    have hA_sum : HasSum (fun k' => (A k')ᴴ * A k') 1 := by
      have hsum_range : ∑ k' ∈ Finset.range (2 * s.card), (A k')ᴴ * A k' = 1 := by
        have hpair_sum : ∀ N : ℕ, ∀ f : ℕ → Matrix (Fin dloc) (Fin dloc) ℂ,
            ∑ k' ∈ Finset.range (2 * N), f k' =
              ∑ i ∈ Finset.range N, (f (2 * i) + f (2 * i + 1)) := fun N f => by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, ih, add_assoc]
        rw [hpair_sum, sum_range_eq_sum_fin]
        have h1 : ∑ i : Fin s.card,
            ((A (2 * i.1))ᴴ * A (2 * i.1) + (A (2 * i.1 + 1))ᴴ * A (2 * i.1 + 1)) =
            ∑ i : Fin s.card, c (emb i).1 • F (emb i).1 :=
          Finset.sum_congr rfl fun i _ => hpair_gram i
        rw [h1, Equiv.sum_comp emb (fun x : {x // x ∈ s} => c x.1 • F x.1),
          Finset.sum_coe_sort s (fun x => c x • F x), hsum_c]
      rw [← hsum_range]
      exact hasSum_sum_of_ne_finset_zero (s := Finset.range (2 * s.card)) fun k' hk' => by
        rw [Finset.mem_range, not_lt] at hk'
        rw [hA_gram]
        simp only [not_lt.mpr hk', ↓reduceIte]
    let Q : ∀ k', FineGrainedLOCC m (Function.update d₀ p₀ (nextD k')) (Fin n) := fun k' =>
      if hk : k' < 2 * s.card then
        castInitDim (congrArg (Function.update d₀ p₀)
          (show P.nextDim [] (slotIdx k') = nextD k' by simp only [nextD, hk, ↓reduceIte]))
          (subtree P (slotIdx k'))
      else trivialLeafProtocol _ p₀ (P.outcome [])
    refine ⟨nextD, A, hA_sum, Q, fun k' => ?_, fun k' u j => ?_, ?_, ?_, ?_⟩
    · dsimp only [Q]
      split_ifs with hk
      · exact castInitDim_hasDepthAtMost _ _ (subtree_hasDepthAtMost P hroot hℓ (slotIdx k'))
      · exact trivialLeafProtocol_hasDepthAtMost _ p₀ (P.outcome []) ℓ
    · dsimp only [Q]
      split_ifs with hk
      · rw [castInitDim_dims, subtree_dims]
        exact hdims_le (u ++ [slotIdx k']) j
      · refine trivialLeafProtocol_dims_le p₀ (P.outcome []) (fun i => ?_) u j
        by_cases h : i = p₀
        · subst h
          dsimp only [p₀]
          simp only [nextD, hk, ↓reduceIte, Function.update_self]
          exact Nat.zero_le _
        · have h1 := hdims_le [] i
          rw [show P.dims [] i = d₀ i from rfl] at h1
          dsimp only [p₀] at h
          rw [Function.update_of_ne h]
          exact h1
    · exact (Finset.finite_toSet (Finset.range (2 * s.card))).subset fun k' hk' => by
        simp only [Set.mem_ofPred_eq, ne_eq, Finset.mem_coe, Finset.mem_range] at hk' ⊢
        by_contra hge
        exact hk' (by dsimp only [A]; simp only [hge, ↓reduceDIte])
    · have hsub : {k' : ℕ | A k' ≠ 0} ⊆ (Finset.range (2 * s.card) : Set ℕ) := fun k' hk' => by
        simp only [Set.mem_ofPred_eq, ne_eq, Finset.mem_coe, Finset.mem_range] at hk' ⊢
        by_contra hge
        exact hk' (by dsimp only [A]; simp only [hge, ↓reduceDIte])
      calc {k' : ℕ | A k' ≠ 0}.ncard
          ≤ (Finset.range (2 * s.card) : Set ℕ).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = 2 * s.card := by rw [Set.ncard_coe_finset, Finset.card_range]
        _ ≤ 2 * dloc ^ 2 := Nat.mul_le_mul_left 2 hs_card
    · rw [glueRoot_successProb, tsum_eq_sum (s := Finset.range (2 * s.card))]
      · have hbranch_k' : ∀ k' ∈ Finset.range (2 * s.card),
            (∑' u : {u : List ℕ // (Q k').IsLeafNode u},
              S.prob ((Q k').outcome u.1) *
                ((Q k').cumCP u.1 (localOp p₀ (A k') * S.state ((Q k').outcome u.1) *
                  (localOp p₀ (A k'))ᴴ)).trace.re) = slotWeight k' * w (slotIdx k') := by
          intro k' hk'
          have hk : k' < 2 * s.card := Finset.mem_range.mp hk'
          have hQeq : Q k' = castInitDim (congrArg (Function.update d₀ p₀)
              (show P.nextDim [] (slotIdx k') = nextD k' by simp only [nextD, hk, ↓reduceIte]))
              (subtree P (slotIdx k')) := by dsimp only [Q]; simp only [hk, ↓reduceDIte]
          rw [hQeq, hA_eq_scaled k' hk, castInitDim_branch, hscaled_branch _ _ (hslotW_nonneg k')]
        rw [Finset.sum_congr rfl hbranch_k']
        have hpair_sum : ∀ N : ℕ, ∀ f : ℕ → ℝ,
            ∑ k' ∈ Finset.range (2 * N), f k' =
              ∑ i ∈ Finset.range N, (f (2 * i) + f (2 * i + 1)) := fun N f => by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, ih, add_assoc]
        rw [hpair_sum, sum_range_eq_sum_fin]
        have heq_pair : ∀ idx : Fin s.card,
            slotWeight (2 * idx.1) * w (slotIdx (2 * idx.1)) +
              slotWeight (2 * idx.1 + 1) * w (slotIdx (2 * idx.1 + 1)) =
            t * qLin (c (emb idx).1 • F (emb idx).1) := fun idx => by
          have hd0 : (2 * idx.1) / 2 = idx.1 := by omega
          have hd1 : (2 * idx.1 + 1) / 2 = idx.1 := by omega
          have hm0 : (2 * idx.1) % 2 = 0 := by omega
          have hm1 : (2 * idx.1 + 1) % 2 = 1 := by omega
          have hlt0 : (2 * idx.1) / 2 < s.card := by omega
          have hlt1 : (2 * idx.1 + 1) / 2 < s.card := by omega
          have hFne : F (emb idx).1 ≠ 0 := (hc_pos _ (emb idx).2).2
          dsimp only [slotWeight, slotIdx]
          simp only [hlt0, hlt1, ↓reduceDIte]
          have heq0 : (⟨(2 * idx.1) / 2, hlt0⟩ : Fin s.card) = idx := Fin.ext hd0
          have heq1 : (⟨(2 * idx.1 + 1) / 2, hlt1⟩ : Fin s.card) = idx := Fin.ext hd1
          rw [heq0, heq1]
          cases hx : (emb idx).1 with
          | inl p =>
            rcases p with ⟨i, j⟩
            have hab : 0 < a i ∧ 0 < b j := by
              by_contra hnot; exact hFne (by simp [F, hx, hnot])
            have ha_eq : a i = w i - t * q i := by
              dsimp only [a, diff] at hab ⊢
              rw [max_eq_left]; by_contra hle; push Not at hle
              rw [max_eq_right hle.le] at hab; exact lt_irrefl 0 hab.1
            have hb_eq : b j = t * q j - w j := by
              dsimp only [b, diff] at hab ⊢
              have hlt : 0 < -(w j - t * q j) := by
                by_contra hle; push Not at hle
                rw [max_eq_right hle] at hab; exact lt_irrefl 0 hab.2
              rw [max_eq_left hlt.le]; ring
            simp only [F, Sum.elim_inl, hab, and_self, ↓reduceIte, hm0, hm1, one_ne_zero,
              map_smul, map_add, smul_eq_mul]
            change c (Sum.inl (i, j)) * (b j / M) * w i + c (Sum.inl (i, j)) * (a i / M) * w j =
              t * (c (Sum.inl (i, j)) * (b j / M * q i + a i / M * q j))
            rw [ha_eq, hb_eq]
            field_simp [hM_pos.ne']
            ring
          | inr k =>
            have hdk : diff k = 0 := by
              by_contra hnot; exact hFne (by simp [F, hx, hnot])
            have hwk : w k = t * q k := sub_eq_zero.mp hdk
            simp only [F, Sum.elim_inr, hdk, ↓reduceIte, hm0, hm1, one_ne_zero, zero_mul,
              add_zero, map_smul, smul_eq_mul]
            change c (Sum.inr k) * w k = t * (c (Sum.inr k) * q k)
            rw [hwk]; ring
        have h1 : ∑ i : Fin s.card,
            (slotWeight (2 * i.1) * w (slotIdx (2 * i.1)) +
              slotWeight (2 * i.1 + 1) * w (slotIdx (2 * i.1 + 1))) =
            ∑ i : Fin s.card, t * qLin (c (emb i).1 • F (emb i).1) :=
          Finset.sum_congr rfl fun i _ => heq_pair i
        rw [h1, ← Finset.mul_sum, ← map_sum,
          Equiv.sum_comp emb (fun x : {x // x ∈ s} => c x.1 • F x.1),
          Finset.sum_coe_sort s (fun x => c x • F x), hsum_c, hqLin_one, mul_one]
      · intro k' hk'
        rw [Finset.mem_range, not_lt] at hk'
        have hA0 : A k' = 0 := by dsimp only [A]; simp only [not_lt.mpr hk', ↓reduceDIte]
        have h0 : (∑' u : {u : List ℕ // (Q k').IsLeafNode u},
            S.prob ((Q k').outcome u.1) *
              ((Q k').cumCP u.1 (localOp p₀ (A k') * S.state ((Q k').outcome u.1) *
                (localOp p₀ (A k'))ᴴ)).trace.re) =
            ∑' _ : {u : List ℕ // (Q k').IsLeafNode u}, (0 : ℝ) :=
          tsum_congr fun u => by simp [hA0, localOp_zero]
        rw [h0, tsum_zero]

/-! ### 4. Recursive compression and Theorem 1 (finite depth) -/

/-- Recursive induction on the depth `ℓ` of the first compression method: preserves exact success
probability `P.successProb S`, depth `≤ ℓ`, and any local dimension bound `M`, while bounding
every measurement's width by `2 * d_loc^2`. -/
private theorem compress_firstMethod_rec (ℓ : ℕ) :
    ∀ {m n : ℕ} {d₀ M : Fin m → ℕ}
      (S : StateEnsemble m d₀ n) (_hS : S.IsNormalized)
      (P : FineGrainedLOCC m d₀ (Fin n)) (_hℓ : P.HasDepthAtMost ℓ)
      (_hdims_le : ∀ v j, P.dims v j ≤ M j),
      ∃ P' : FineGrainedLOCC m d₀ (Fin n),
        P'.HasDepthAtMost ℓ ∧
        P'.HasWidthAtMost (fun d => 2 * d ^ 2) ∧
        (∀ v j, P'.dims v j ≤ M j) ∧
        P'.successProb S = P.successProb S := by
  induction ℓ with
  | zero =>
    intro m n d₀ M S _ P h0 hdims_le
    refine ⟨P, h0, (FineGrainedLOCC.hasWidthAtMost_iff _ _).mpr fun v hv hnl => ?_, hdims_le, rfl⟩
    cases v with
    | nil =>
      have ht := (FineGrainedLOCC.hasDepthAtMost_iff _ _).mp h0 [] rfl hv
      rw [ht] at hnl; exact Bool.noConfusion hnl
    | cons a rest =>
      have ht := (FineGrainedLOCC.hasDepthAtMost_iff _ _).mp h0 [] rfl (by trivial)
      have hf : P.isLeaf [] = false := by
        have hrec : ∀ w : List ℕ, P.IsActive (a :: w) → P.isLeaf [] = false := fun w hw => by
          induction w with
          | nil => exact hw.2
          | cons b t ihw => exact ihw hw.1
        exact hrec rest hv
      rw [ht] at hf; exact Bool.noConfusion hf
  | succ ℓ ih =>
    intro m n d₀ M S hS P hℓ hdims_le
    by_cases hroot : P.isLeaf [] = true
    · refine ⟨P, hℓ, (FineGrainedLOCC.hasWidthAtMost_iff _ _).mpr fun v hv hnl => ?_,
        hdims_le, rfl⟩
      cases v with
      | nil => rw [hroot] at hnl; exact Bool.noConfusion hnl
      | cons a rest =>
        have hf : P.isLeaf [] = false := by
          have hrec : ∀ w : List ℕ, P.IsActive (a :: w) → P.isLeaf [] = false := fun w hw => by
            induction w with
            | nil => exact hw.2
            | cons b t ihw => exact ihw hw.1
          exact hrec rest hv
        rw [hroot] at hf; exact Bool.noConfusion hf
    · have hrootF : P.isLeaf [] = false := Bool.eq_false_iff.mpr hroot
      obtain ⟨nextD, A, hA, Q, hQ_depth, hQ_dims, hA_fin, hA_card, hglue_eq⟩ :=
        compressRoot_firstMethod S hS P hrootF hℓ hdims_le
      let p₀ := P.party []
      have hQ' : ∀ k : ℕ, ∃ Q' : FineGrainedLOCC m (Function.update d₀ p₀ (nextD k)) (Fin n),
          Q'.HasDepthAtMost ℓ ∧
          Q'.HasWidthAtMost (fun d => 2 * d ^ 2) ∧
          (∀ u j, Q'.dims u j ≤ M j) ∧
          (∑' u : {u : List ℕ // Q'.IsLeafNode u},
            S.prob (Q'.outcome u.1) *
              (Q'.cumCP u.1 (localOp p₀ (A k) * S.state (Q'.outcome u.1) *
                (localOp p₀ (A k))ᴴ)).trace.re) =
          (∑' u : {u : List ℕ // (Q k).IsLeafNode u},
            S.prob ((Q k).outcome u.1) *
              ((Q k).cumCP u.1 (localOp p₀ (A k) * S.state ((Q k).outcome u.1) *
                (localOp p₀ (A k))ᴴ)).trace.re) := fun k => by
        let qk := (localOp p₀ (A k) * S.avgState * (localOp p₀ (A k))ᴴ).trace.re
        have hqk_nn : 0 ≤ qk := (Complex.nonneg_iff.mp
          (S.avgState_posSemidef.mul_mul_conjTranspose_same _).trace_nonneg).1
        by_cases hqpos : 0 < qk
        · let Sk := postEnsemble S p₀ (A k) hqpos
          obtain ⟨Q', hQ'd, hQ'w, hQ'dims, hQ's⟩ :=
            ih Sk (postEnsemble_isNormalized S p₀ (A k) hqpos) (Q k) (hQ_depth k) (hQ_dims k)
          refine ⟨Q', hQ'd, hQ'w, hQ'dims, ?_⟩
          rw [← mul_postEnsemble_successProb S p₀ (A k) hqpos Q',
            ← mul_postEnsemble_successProb S p₀ (A k) hqpos (Q k), hQ's]
        · have hqk0 : qk = 0 := le_antisymm (not_lt.mp hqpos) hqk_nn
          refine ⟨trivialLeafProtocol _ p₀ (P.outcome []),
            trivialLeafProtocol_hasDepthAtMost _ p₀ (P.outcome []) ℓ,
            trivialLeafProtocol_hasWidthAtMost _ p₀ (P.outcome []) _,
            trivialLeafProtocol_dims_le p₀ (P.outcome []) (fun j => hQ_dims k [] j), ?_⟩
          rw [postBranch_eq_zero_of_prob_zero S p₀ (A k) hqk0,
            postBranch_eq_zero_of_prob_zero S p₀ (A k) hqk0]
      choose Q' hQ'd hQ'w hQ'dims hQ's using hQ'
      refine ⟨glueRoot p₀ (P.outcome []) nextD A hA Q',
        glueRoot_hasDepthAtMost p₀ (P.outcome []) nextD A hA Q' hQ'd,
        glueRoot_hasWidthAtMost p₀ (P.outcome []) nextD A hA Q' _ hA_fin hA_card hQ'w,
        glueRoot_dims_le p₀ (P.outcome []) nextD A hA Q' (fun j => hdims_le [] j) hQ'dims, ?_⟩
      rw [← hglue_eq, glueRoot_successProb, glueRoot_successProb]
      exact tsum_congr hQ's

/-- **Theorem 1 (`thm:main`, finite-depth case, First Method)**:
for any normalized multipartite state ensemble `S` on `⨂_{j : Fin m} ℂ^{d₀ j}` and any `ℓ`-round
LOCC protocol `P` achieving success probability `t = P.successProb S`, there exists a terminating
`ℓ`-round LOCC protocol `P'` achieving the exact same success probability `t` in which every
measurement on a `d_loc`-dimensional local system has at most `2 * d_loc^2` nonzero outcomes,
all local dimensions stay bounded by `d₀ j`, and the total number of nonzero leaves is at most
`2^ℓ * d^(2*ℓ)` where `d = max_j d₀ j`. -/
theorem thm_main_finite_depth {m n : ℕ} {d₀ : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (hS : S.IsNormalized)
    (P : FineGrainedLOCC m d₀ (Fin n)) (ℓ : ℕ) (hℓ : P.HasDepthAtMost ℓ) :
    ∃ P' : FineGrainedLOCC m d₀ (Fin n),
      P'.Terminates ∧
      P'.HasDepthAtMost ℓ ∧
      P'.HasWidthAtMost (fun d => 2 * d ^ 2) ∧
      (∀ v j, P'.dims v j ≤ d₀ j) ∧
      P'.successProb S = P.successProb S ∧
      {v : List ℕ | P'.IsLeafNode v ∧ P'.cumKraus v ≠ 0}.Finite ∧
      {v : List ℕ | P'.IsLeafNode v ∧ P'.cumKraus v ≠ 0}.ncard ≤
        2 ^ ℓ * (Finset.univ.sup d₀) ^ (2 * ℓ) := by
  obtain ⟨P0, hisLeaf, hout, _, hdims_le, _, hgram⟩ := P.exists_dimensionCompressed
  have hact_iff : ∀ v, P0.IsActive v ↔ P.IsActive v := fun v => by
    induction v with
    | nil => exact Iff.rfl
    | cons k rest ih => exact and_congr ih (by rw [hisLeaf])
  have hleaf_iff : ∀ v, P0.IsLeafNode v ↔ P.IsLeafNode v := fun v =>
    and_congr (hact_iff v) (by rw [hisLeaf])
  have hP0_depth : P0.HasDepthAtMost ℓ :=
    (FineGrainedLOCC.hasDepthAtMost_iff _ _).mpr fun v hlen hv => by
      rw [hisLeaf]
      exact (FineGrainedLOCC.hasDepthAtMost_iff _ _).mp hℓ v hlen ((hact_iff v).mp hv)
  have hP0_succ : P0.successProb S = P.successProb S := by
    let e : {v : List ℕ // P0.IsLeafNode v} ≃ {v : List ℕ // P.IsLeafNode v} :=
      Equiv.subtypeEquivRight hleaf_iff
    rw [P0.successProb_eq_tsum S, P.successProb_eq_tsum S, ← e.tsum_eq]
    refine tsum_congr fun v => ?_
    have ho : P0.outcome v.1 = P.outcome v.1 := congrFun hout v.1
    rw [ho]
    congr 2
    simp only [FineGrainedLOCC.cumCP_apply, e]
    change (P0.cumKraus v.1 * S.state (P.outcome v.1) * (P0.cumKraus v.1)ᴴ).trace =
      (P.cumKraus v.1 * S.state (P.outcome v.1) * (P.cumKraus v.1)ᴴ).trace
    rw [Matrix.trace_mul_comm (P0.cumKraus v.1 * S.state (P.outcome v.1)),
      Matrix.trace_mul_comm (P.cumKraus v.1 * S.state (P.outcome v.1)),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgram v.1]
  obtain ⟨P', hP'_depth, hP'_width, hP'_dims, hP'_succ⟩ :=
    compress_firstMethod_rec ℓ S hS P0 hP0_depth hdims_le
  have hd_pos : 1 ≤ Finset.univ.sup d₀ := by
    have h1 : 0 < d₀ (P.party []) := S.pos_dim_of_isNormalized hS (P.party [])
    have h2 : d₀ (P.party []) ≤ Finset.univ.sup d₀ :=
      Finset.le_sup (f := d₀) (Finset.mem_univ (P.party []))
    omega
  obtain ⟨hfin, hcard⟩ := P'.totalWidth_le_of_hasDepthAtMost (c := 2) (d := Finset.univ.sup d₀)
    (by omega) hd_pos hP'_depth hP'_width fun v j _ =>
      (hP'_dims v j).trans (Finset.le_sup (f := d₀) (Finset.mem_univ j))
  exact ⟨P', P'.terminates_of_hasDepthAtMost hP'_depth, hP'_depth, hP'_width, hP'_dims,
    hP'_succ.trans hP0_succ, hfin, hcard⟩

end FirstMethod

end Papers.arxiv_1904_10985
