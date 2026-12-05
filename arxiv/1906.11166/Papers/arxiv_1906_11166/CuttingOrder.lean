module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_11166.Presentations

import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Order by Cutting on Terminal Coalgebras and Conservative Completions (Section 4.8–4.14)

Formalizes Definition 4.8, Remark 4.10, Theorem 4.12, Corollary 4.13, and Remark 4.14 of
`arXiv:1906.11166` ("On Free Completely Iterative Algebras" by Jiří Adámek).

## Main definitions

* `Papers.arxiv_1906_11166.termCoalgPartialOrder`, `initAlgPartialOrder`: the cutting partial
  orders on `ν F` and `μ F` pulled back from `F^ω 1`.
* `Papers.arxiv_1906_11166.mapInitAlgPartialOrder`, `mapTermCoalgPartialOrder`: the induced
  partial orders on `F(μ F)` and `F(ν F)` via the bijections `φ` and `τ⁻¹`.
* `Papers.arxiv_1906_11166.cuttingOrderLe`: the order by cutting on `ν F` via a presentation
  `ε : H_Σ ↠ F` (Definition 4.8).
* `Papers.arxiv_1906_11166.termCutToInit`: the restricted cutting map `∂_n : ν F ⟶ μ F`
  (Remarks 3.4 & 4.14).

## Main results

* `Papers.arxiv_1906_11166.cuttingOrderLe_iff_omegaLimitLe`: the order by cutting on `ν F`
  coincides with the restriction of the `F^ω 1` order of Theorem 3.2 (Theorem 4.12(1)).
* `Papers.arxiv_1906_11166.initAlg_isConservativeCompletion`,
  `Papers.arxiv_1906_11166.termCoalg_isConservativeCompletion`,
  `Papers.arxiv_1906_11166.termCoalg_hasSameConservativeCompletion_initAlg`: `F^ω 1` is the
  common conservative completion of `μ F` and `ν F` (Theorem 4.12(2)).
* `Papers.arxiv_1906_11166.terminalCoalgStr_unique_continuous_ext`,
  `Papers.arxiv_1906_11166.stepOmegaOmega_unique_continuous_ext`: `τ` (resp. `τ⁻¹`) is the
  unique Scott-continuous extension of `φ⁻¹` (resp. `φ`) (Theorem 4.12(3)).
* `Papers.arxiv_1906_11166.initToTerm_isConservativeCompletion`: for bicontinuous `F`, `ν F`
  is a cpo and the conservative completion of `μ F` (Corollary 4.13).
* `Papers.arxiv_1906_11166.kHat_comp_termCutToInit`: `∂_n ∘ k̂ = ε̃_ω ∘ ∂'_n` (Remark 4.14).
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ## Induced cutting partial orders on `μ F`, `ν F`, `F(μ F)`, and `F(ν F)` -/

/-- The partial order on `ν F` obtained by restricting the `F^ω 1` cutting order of Theorem 3.2
along the monomorphism `termEmbed F : ν F ↪ F^ω 1`. -/
@[expose, instance_reducible]
noncomputable def termCoalgPartialOrder (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) : PartialOrder (terminalCoalgCarrier F) :=
  @PartialOrder.lift (terminalCoalgCarrier F) (terminalOmegaLimit F)
    (omegaLimitCutSystem F p).partialOrder (termEmbed F) (termEmbed_injective F)

/-- The partial order on `μ F` obtained by restricting the `F^ω 1` cutting order along
`ū : μ F ↪ F^ω 1` (equivalently as a subposet of `ν F` via `m : μ F ↪ ν F`). -/
@[expose, instance_reducible]
noncomputable def initAlgPartialOrder (F : Type u ⥤ Type u) (p : F.obj PEmpty) :
    PartialOrder (initialOmegaColimit F) :=
  @PartialOrder.lift (initialOmegaColimit F) (terminalOmegaLimit F)
    (omegaLimitCutSystem F p).partialOrder (uBar F) (uBar_injective F)

/-- The order embedding `t_{ω+ω, ω} : ν F ↪o F^ω 1`. -/
@[expose]
noncomputable def termCoalgOrderEmbedding (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    @OrderEmbedding (terminalCoalgCarrier F) (terminalOmegaLimit F)
      (termCoalgPartialOrder F p).toLE (omegaLimitCutSystem F p).partialOrder.toLE where
  toFun := termEmbed F
  inj' := termEmbed_injective F
  map_rel_iff' := Iff.rfl

/-- The order embedding `ū : μ F ↪o F^ω 1`. -/
@[expose]
noncomputable def initAlgOrderEmbedding (F : Type u ⥤ Type u) (p : F.obj PEmpty) :
    @OrderEmbedding (initialOmegaColimit F) (terminalOmegaLimit F)
      (initAlgPartialOrder F p).toLE (omegaLimitCutSystem F p).partialOrder.toLE where
  toFun := uBar F
  inj' := uBar_injective F
  map_rel_iff' := Iff.rfl

/-- The order embedding `m : μ F ↪o ν F` (Remark 3.10 & Section 4, `main.tex:668`). -/
@[expose]
noncomputable def initToTermOrderEmbedding (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    @OrderEmbedding (initialOmegaColimit F) (terminalCoalgCarrier F)
      (initAlgPartialOrder F p).toLE (termCoalgPartialOrder F p).toLE where
  toFun := initToTerm F
  inj' := initToTerm_injective F
  map_rel_iff' {x y} := by
    change (omegaLimitCutSystem F p).le (termEmbed F (initToTerm F x))
        (termEmbed F (initToTerm F y)) ↔
      (omegaLimitCutSystem F p).le (uBar F x) (uBar F y)
    have hx := ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F) x
    have hy := ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F) y
    simp only [ConcreteCategory.comp_apply] at hx hy
    rw [hx, hy]

/-- Injectivity of `φ : F(μ F) ⟶ μ F`. -/
theorem initialOmegaStr_injective (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    Function.Injective (initialOmegaStr F) := by
  intro x y hxy
  have hx := ConcreteCategory.congr_hom (initialOmegaStr_comp_strInv F) x
  have hy := ConcreteCategory.congr_hom (initialOmegaStr_comp_strInv F) y
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hx hy
  exact hx.symm.trans ((congrArg (initialOmegaStrInv F) hxy).trans hy)

/-- The partial order on `F(μ F)` induced by the bijection `φ : F(μ F) ≃ μ F`
(`main.tex:669`). -/
@[expose, instance_reducible]
noncomputable def mapInitAlgPartialOrder (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) : PartialOrder (F.obj (initialOmegaColimit F)) :=
  @PartialOrder.lift (F.obj (initialOmegaColimit F)) (initialOmegaColimit F)
    (initAlgPartialOrder F p) (initialOmegaStr F) (initialOmegaStr_injective F)

/-- The partial order on `F(ν F)` induced by the bijection `τ⁻¹ : F(ν F) ≃ ν F`
(`main.tex:669`). -/
@[expose, instance_reducible]
noncomputable def mapTermCoalgPartialOrder (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) : PartialOrder (F.obj (terminalCoalgCarrier F)) :=
  @PartialOrder.lift (F.obj (terminalCoalgCarrier F)) (terminalCoalgCarrier F)
    (termCoalgPartialOrder F p) (stepOmegaOmega F) (stepOmegaOmega_injective F)

/-- Order isomorphism `φ : F(μ F) ≃o μ F`. -/
noncomputable def initialOmegaStrOrderIso (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    @OrderIso (F.obj (initialOmegaColimit F)) (initialOmegaColimit F)
      (mapInitAlgPartialOrder F p).toLE (initAlgPartialOrder F p).toLE where
  toFun := initialOmegaStr F
  invFun := initialOmegaStrInv F
  left_inv x := ConcreteCategory.congr_hom (initialOmegaStr_comp_strInv F) x
  right_inv y := ConcreteCategory.congr_hom (initialOmegaStrInv_comp_str F) y
  map_rel_iff' := Iff.rfl

/-- Order isomorphism `φ⁻¹ : μ F ≃o F(μ F)`. -/
noncomputable def initialOmegaStrInvOrderIso (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    @OrderIso (initialOmegaColimit F) (F.obj (initialOmegaColimit F))
      (initAlgPartialOrder F p).toLE (mapInitAlgPartialOrder F p).toLE :=
  @OrderIso.symm _ _ (mapInitAlgPartialOrder F p).toLE (initAlgPartialOrder F p).toLE
    (initialOmegaStrOrderIso F p)

/-- Order isomorphism `τ⁻¹ : F(ν F) ≃o ν F`. -/
noncomputable def stepOmegaOmegaOrderIso (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    @OrderIso (F.obj (terminalCoalgCarrier F)) (terminalCoalgCarrier F)
      (mapTermCoalgPartialOrder F p).toLE (termCoalgPartialOrder F p).toLE where
  toFun := stepOmegaOmega F
  invFun := terminalCoalgStr F
  left_inv x := ConcreteCategory.congr_hom (stepOmegaOmega_comp_terminalCoalgStr F) x
  right_inv y := ConcreteCategory.congr_hom (terminalCoalgStr_comp_stepOmegaOmega F) y
  map_rel_iff' := Iff.rfl

/-- Order isomorphism `τ : ν F ≃o F(ν F)`. -/
noncomputable def terminalCoalgStrOrderIso (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    @OrderIso (terminalCoalgCarrier F) (F.obj (terminalCoalgCarrier F))
      (termCoalgPartialOrder F p).toLE (mapTermCoalgPartialOrder F p).toLE :=
  @OrderIso.symm _ _ (mapTermCoalgPartialOrder F p).toLE (termCoalgPartialOrder F p).toLE
    (stepOmegaOmegaOrderIso F p)

theorem stepOmegaOmegaOrderIso_coe (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    (stepOmegaOmegaOrderIso F p : F.obj (terminalCoalgCarrier F) → terminalCoalgCarrier F) =
      stepOmegaOmega F := by
  rfl

theorem terminalCoalgStrOrderIso_coe (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    (terminalCoalgStrOrderIso F p : terminalCoalgCarrier F → F.obj (terminalCoalgCarrier F)) =
      terminalCoalgStr F := by
  rfl

/-- `F m : F(μ F) ↪o F(ν F)` is an order embedding with respect to the bijection-induced orders
on `F(μ F)` and `F(ν F)`. -/
@[expose]
noncomputable def mapInitToTermOrderEmbedding (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    @OrderEmbedding (F.obj (initialOmegaColimit F)) (F.obj (terminalCoalgCarrier F))
      (mapInitAlgPartialOrder F p).toLE (mapTermCoalgPartialOrder F p).toLE where
  toFun := F.map (initToTerm F)
  inj' x y hxy := by
    apply initialOmegaStr_injective F
    apply initToTerm_injective F
    have hx := ConcreteCategory.congr_hom (initToTerm_isAlgHom F) x
    have hy := ConcreteCategory.congr_hom (initToTerm_isAlgHom F) y
    simp only [ConcreteCategory.comp_apply] at hx hy
    exact hx.trans ((congrArg (stepOmegaOmega F) hxy).trans hy.symm)
  map_rel_iff' {x y} := by
    have hx := ConcreteCategory.congr_hom (initToTerm_isAlgHom F) x
    have hy := ConcreteCategory.congr_hom (initToTerm_isAlgHom F) y
    simp only [ConcreteCategory.comp_apply] at hx hy
    change (termCoalgPartialOrder F p).le (stepOmegaOmega F (F.map (initToTerm F) x))
        (stepOmegaOmega F (F.map (initToTerm F) y)) ↔
      (initAlgPartialOrder F p).le (initialOmegaStr F x) (initialOmegaStr F y)
    rw [← hx, ← hy]
    exact (initToTermOrderEmbedding F p).map_rel_iff'

/-! ## Least elements and Remark 4.10 -/

/-- The canonical least element `⊥ = i_1(p)` of `μ F` under `initAlgPartialOrder F p`. -/
@[expose]
noncomputable def initBot (F : Type u ⥤ Type u) (p : F.obj PEmpty) : initialOmegaColimit F :=
  initIn F 1 p

/-- The canonical least element `⊥ = m(i_1(p))` of `ν F` under `termCoalgPartialOrder F p`. -/
@[expose]
noncomputable def termBot (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) : terminalCoalgCarrier F :=
  initToTerm F (initBot F p)

theorem cutToInit_zero (F : Type u ⥤ Type u) (p : F.obj PEmpty) (x : terminalOmegaLimit F) :
    cutToInit F p 0 x = initBot F p :=
  rfl

theorem uBar_initBot (F : Type u ⥤ Type u) (p : F.obj PEmpty) :
    uBar F (initBot F p) = (omegaLimitCutSystem F p).bot := by
  have hx := (omegaLimitCutSystem F p).nonempty
  obtain ⟨x⟩ := hx
  have h0 : cutOp F p 0 x = (omegaLimitCutSystem F p).bot :=
    (omegaLimitCutSystem F p).cut_zero_eq_bot x
  have h1 := ConcreteCategory.congr_hom (cutOp_eq_cutToInit_comp_uBar F p 0) x
  exact h1.symm.trans h0

theorem termEmbed_termBot (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    termEmbed F (termBot F p) = (omegaLimitCutSystem F p).bot := by
  have h := ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F) (initBot F p)
  exact h.trans (uBar_initBot F p)

theorem initBot_le (F : Type u ⥤ Type u) (p : F.obj PEmpty) (x : initialOmegaColimit F) :
    (initAlgPartialOrder F p).le (initBot F p) x := by
  change (omegaLimitCutSystem F p).le (uBar F (initBot F p)) (uBar F x)
  rw [uBar_initBot]
  exact (omegaLimitCutSystem F p).bot_le (uBar F x)

theorem termBot_le (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (x : terminalCoalgCarrier F) :
    (termCoalgPartialOrder F p).le (termBot F p) x := by
  change (omegaLimitCutSystem F p).le (termEmbed F (termBot F p)) (termEmbed F x)
  rw [termEmbed_termBot]
  exact (omegaLimitCutSystem F p).bot_le (termEmbed F x)

/-- Monotonicity of `ε̂_ω : H^ω 1 ⟶ F^ω 1` under the cutting order when `p = ε_∅(p')`. -/
theorem natTransTermOmega_monotone {H F : Type u ⥤ Type u} (ε : H ⟶ F) (p' : H.obj PEmpty) :
    @Monotone (terminalOmegaLimit H) (terminalOmegaLimit F)
      (omegaLimitCutSystem H p').partialOrder.toPreorder
      (omegaLimitCutSystem F (ε.app PEmpty p')).partialOrder.toPreorder
      (natTransTermOmega ε) := by
  intro x y hxy
  rcases hxy with rfl | ⟨n, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨n, ?_⟩
    exact (ConcreteCategory.congr_hom (natTransTermOmega_comp_cutOp ε p' n) y).symm

/-- `ε̂_ω` preserves the least element `⊥`. -/
theorem natTransTermOmega_bot {H F : Type u ⥤ Type u} (ε : H ⟶ F) (p' : H.obj PEmpty) :
    natTransTermOmega ε (omegaLimitCutSystem H p').bot =
      (omegaLimitCutSystem F (ε.app PEmpty p')).bot := by
  obtain ⟨x⟩ := (omegaLimitCutSystem H p').nonempty
  have h1 := (omegaLimitCutSystem H p').cut_zero_eq_bot x
  have h2 := ConcreteCategory.congr_hom (natTransTermOmega_comp_cutOp ε p' 0) x
  have h3 := (omegaLimitCutSystem F (ε.app PEmpty p')).cut_zero_eq_bot (natTransTermOmega ε x)
  change natTransTermOmega ε (omegaLimitCutSystem H p').bot = _
  rw [← h1]
  exact h2.symm.trans h3

/-- Remark 4.10(1) (`\label{R:least}`, `main.tex:601–603`): `k̂ : ν H ⟶ ν F` is monotone. -/
theorem kHat_monotone {H F : Type u ⥤ Type u}
    [PreservesFilteredColimits H] [PreservesFilteredColimits F]
    (ε : H ⟶ F) (p' : H.obj PEmpty) :
    @Monotone (terminalCoalgCarrier H) (terminalCoalgCarrier F)
      (termCoalgPartialOrder H p').toPreorder
      (termCoalgPartialOrder F (ε.app PEmpty p')).toPreorder
      (kHat ε) := by
  intro x y hxy
  change (omegaLimitCutSystem F (ε.app PEmpty p')).le (termEmbed F (kHat ε x))
    (termEmbed F (kHat ε y))
  have hx := ConcreteCategory.congr_hom (kHat_comp_termEmbed ε) x
  have hy := ConcreteCategory.congr_hom (kHat_comp_termEmbed ε) y
  simp only [ConcreteCategory.comp_apply] at hx hy
  rw [hx, hy]
  exact natTransTermOmega_monotone ε p' hxy

/-- Remark 4.10(1) (`\label{R:least}`, `main.tex:601–603`): `k̂ : ν H ⟶ ν F` preserves the least
element. -/
theorem kHat_bot {H F : Type u ⥤ Type u}
    [PreservesFilteredColimits H] [PreservesFilteredColimits F]
    (ε : H ⟶ F) (p' : H.obj PEmpty) :
    kHat ε (termBot H p') = termBot F (ε.app PEmpty p') := by
  apply termEmbed_injective F
  have h1 := ConcreteCategory.congr_hom (kHat_comp_termEmbed ε) (termBot H p')
  simp only [ConcreteCategory.comp_apply] at h1
  rw [h1, termEmbed_termBot, termEmbed_termBot, natTransTermOmega_bot]

/-- Remark 4.10(2) (`\label{R:least}`, `main.tex:604–607`): `ε̃_ω : μ H ⟶ μ F` is monotone. -/
theorem natTransInitOmega_monotone {H F : Type u ⥤ Type u} (ε : H ⟶ F) (p' : H.obj PEmpty) :
    @Monotone (initialOmegaColimit H) (initialOmegaColimit F)
      (initAlgPartialOrder H p').toPreorder
      (initAlgPartialOrder F (ε.app PEmpty p')).toPreorder
      (natTransInitOmega ε) := by
  intro x y hxy
  change (omegaLimitCutSystem F (ε.app PEmpty p')).le (uBar F (natTransInitOmega ε x))
    (uBar F (natTransInitOmega ε y))
  have hx := ConcreteCategory.congr_hom (natTransInitOmega_comp_uBar ε) x
  have hy := ConcreteCategory.congr_hom (natTransInitOmega_comp_uBar ε) y
  simp only [ConcreteCategory.comp_apply] at hx hy
  rw [hx, hy]
  exact natTransTermOmega_monotone ε p' hxy

/-- Remark 4.10(2) (`\label{R:least}`, `main.tex:604–607`): `ε̃_ω : μ H ⟶ μ F` preserves the
least element. -/
theorem natTransInitOmega_bot {H F : Type u ⥤ Type u} (ε : H ⟶ F) (p' : H.obj PEmpty) :
    natTransInitOmega ε (initBot H p') = initBot F (ε.app PEmpty p') := by
  apply uBar_injective F
  have h1 := ConcreteCategory.congr_hom (natTransInitOmega_comp_uBar ε) (initBot H p')
  simp only [ConcreteCategory.comp_apply] at h1
  rw [h1, uBar_initBot, uBar_initBot, natTransTermOmega_bot]

/-- On a polynomial functor `H_Σ`, the canonical isomorphism `M_Σ ≅ ν H_Σ` maps the singleton
tree `p'` to `termBot H_Σ (Signature.nullaryPoint p')`. -/
theorem polyTermCoalgIso_leafM (S : Signature.{u}) (p' : S.ops 0) :
    (polyTermCoalgIso S).hom (embedW S (leafW p')) =
      termBot S.functor (Signature.nullaryPoint p') := by
  have := S.preservesFilteredColimits
  apply termEmbed_injective S.functor
  rw [termEmbed_termBot]
  have h1 := ConcreteCategory.congr_hom (polyTermCoalgIso_hom_comp_termEmbed S)
    (embedW S (leafW p'))
  simp only [ConcreteCategory.comp_apply] at h1
  rw [h1]
  have h2 := poly_cutOp_eq_cutM S p' 0 (embedW S (leafW p'))
  rw [cutM_zero] at h2
  exact h2.symm.trans
    ((omegaLimitCutSystem S.functor (Signature.nullaryPoint p')).cut_zero_eq_bot _)

/-- Remark 4.10(1) (`main.tex:602–603`): `polyToTermCoalg P` maps the singleton tree `p'` to the
least element `termBot F (ε_∅ p')` of `ν F`. -/
theorem polyToTermCoalg_leafM {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) :
    polyToTermCoalg P (embedW P.sig (leafW p')) =
      termBot F (P.eps.app PEmpty (Signature.nullaryPoint p')) := by
  have := P.sig.preservesFilteredColimits
  rw [polyToTermCoalg_eq P]
  change kHat P.eps ((polyTermCoalgIso P.sig).hom (embedW P.sig (leafW p'))) = _
  rw [polyTermCoalgIso_leafM, kHat_bot]

/-! ## Definition 4.8 & Theorem 4.12(1): equivalence with order by cutting -/

/-- Definition 4.8 (`\label{D:term}`, `main.tex:576–583`): the *order by cutting* relation on `ν F`
induced by a presentation `P : Presentation F` and a nullary symbol `p' ∈ Σ_0`. -/
@[expose]
def cuttingOrderLe {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) (x y : terminalCoalgCarrier F) : Prop :=
  x = y ∨
    ∃ (s t : PFunctor.M P.sig.toPFunctor) (n : ℕ),
      polyToTermCoalg P s = x ∧ polyToTermCoalg P t = y ∧ epsInfCong P p' s (cutM p' n t)

/-- Definition 4.8 formulated directly on the congruence-class quotient `Quot (epsInfCong P p')`. -/
@[expose]
def cuttingOrderQuotLe {F : Type u ⥤ Type u}
    (P : Presentation F) (p' : P.sig.ops 0) (q₁ q₂ : Quot (epsInfCong P p')) : Prop :=
  q₁ = q₂ ∨
    ∃ (s t : PFunctor.M P.sig.toPFunctor) (n : ℕ),
      Quot.mk (epsInfCong P p') s = q₁ ∧ Quot.mk (epsInfCong P p') t = q₂ ∧
        epsInfCong P p' s (cutM p' n t)

/-- Key bridge of Theorem 4.12(4) (`main.tex:718–729`):
`s ~* ∂_n t ↔ t_{ω+ω, ω}(q s) = r_n (t_{ω+ω, ω}(q t))`. -/
theorem epsInfCong_cutM_iff_cutOp {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) (n : ℕ)
    (s t : PFunctor.M P.sig.toPFunctor) :
    epsInfCong P p' s (cutM p' n t) ↔
      termEmbed F (polyToTermCoalg P s) =
        cutOp F (P.eps.app PEmpty (Signature.nullaryPoint p')) n
          (termEmbed F (polyToTermCoalg P t)) := by
  let pH := Signature.nullaryPoint p'
  let pF := P.eps.app PEmpty pH
  have hcut : termEmbed F (polyToTermCoalg P (cutM p' n t)) =
      cutOp F pF n (termEmbed F (polyToTermCoalg P t)) := by
    have h1 := ConcreteCategory.congr_hom (polyToTermCoalg_comp_termEmbed P) (cutM p' n t)
    have h2 := ConcreteCategory.congr_hom (polyToTermCoalg_comp_termEmbed P) t
    have h3 := poly_cutOp_eq_cutM P.sig p' n t
    have h4 := ConcreteCategory.congr_hom (natTransTermOmega_comp_cutOp P.eps pH n)
      ((polyTermIso P.sig).hom t)
    simp only [ConcreteCategory.comp_apply] at h1 h2 h4
    calc termEmbed F (polyToTermCoalg P (cutM p' n t))
        = natTransTermOmega P.eps ((polyTermIso P.sig).hom (cutM p' n t)) := h1
      _ = natTransTermOmega P.eps
            (cutOp P.sig.functor pH n ((polyTermIso P.sig).hom t)) := by rw [← h3]
      _ = cutOp F pF n (natTransTermOmega P.eps ((polyTermIso P.sig).hom t)) := h4.symm
      _ = cutOp F pF n (termEmbed F (polyToTermCoalg P t)) := by rw [← h2]
  rw [epsInfCong_iff_polyToTermCoalg_eq P p' s (cutM p' n t),
    ← (termEmbed_injective F).eq_iff, hcut]

/-- Theorem 4.12(1) (`\label{T:good}`, `main.tex:675, 717–729`): the order by cutting on `ν F`
coincides with the restriction of the `F^ω 1` order of Theorem 3.2. -/
theorem cuttingOrderLe_iff_omegaLimitLe {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) (x y : terminalCoalgCarrier F) :
    cuttingOrderLe P p' x y ↔
      (termCoalgPartialOrder F (P.eps.app PEmpty (Signature.nullaryPoint p'))).le x y := by
  let pF := P.eps.app PEmpty (Signature.nullaryPoint p')
  change cuttingOrderLe P p' x y ↔
    (omegaLimitCutSystem F pF).le (termEmbed F x) (termEmbed F y)
  constructor
  · rintro (rfl | ⟨s, t, n, rfl, rfl, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨n, (epsInfCong_cutM_iff_cutOp P p' n s t).mp h⟩
  · rintro (heq | ⟨n, hn⟩)
    · exact Or.inl (termEmbed_injective F heq)
    · obtain ⟨s, rfl⟩ := polyToTermCoalg_surjective P x
      obtain ⟨t, rfl⟩ := polyToTermCoalg_surjective P y
      exact Or.inr ⟨s, t, n, rfl, rfl, (epsInfCong_cutM_iff_cutOp P p' n s t).mpr hn⟩

/-- Congruence-class version of Theorem 4.12(1) on `Quot (epsInfCong P p')`: the quotient
bijection `termCoalgQuotEquiv P p'` identifies `cuttingOrderQuotLe` with `termCoalgPartialOrder`. -/
theorem cuttingOrderQuotLe_iff_omegaLimitLe {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) (q₁ q₂ : Quot (epsInfCong P p')) :
    cuttingOrderQuotLe P p' q₁ q₂ ↔
      (termCoalgPartialOrder F (P.eps.app PEmpty (Signature.nullaryPoint p'))).le
        (termCoalgQuotEquiv P p' q₁) (termCoalgQuotEquiv P p' q₂) := by
  rw [← cuttingOrderLe_iff_omegaLimitLe P p']
  constructor
  · rintro (rfl | ⟨s, t, n, rfl, rfl, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨s, t, n, (termCoalgQuotEquiv_mk P p' s).symm,
        (termCoalgQuotEquiv_mk P p' t).symm, h⟩
  · rintro (heq | ⟨s, t, n, hs, ht, h⟩)
    · exact Or.inl ((termCoalgQuotEquiv P p').injective heq)
    · refine Or.inr ⟨s, t, n, ?_, ?_, h⟩
      · exact (termCoalgQuotEquiv P p').injective ((termCoalgQuotEquiv_mk P p' s).trans hs)
      · exact (termCoalgQuotEquiv P p').injective ((termCoalgQuotEquiv_mk P p' t).trans ht)

/-! ## Theorem 4.12(2)–(3): conservative completion and unique continuous extension -/

/-- Theorem 4.12(6) (`main.tex:754–758`): every cut `r_n(x)` is a compact element of `F^ω 1`. -/
theorem omegaLimit_isCompactElement_cut (F : Type u ⥤ Type u) (p : F.obj PEmpty)
    (n : ℕ) (x : terminalOmegaLimit F) :
    @IsCompactElement (terminalOmegaLimit F) (omegaLimitCutSystem F p).partialOrder.toPreorder
      (cutOp F p n x) :=
  (omegaLimitCutSystem F p).isCompactElement_cut n x

/-- Theorem 4.12(7) (`main.tex:761–776`): `F^ω 1` is the conservative completion of `μ F`. -/
theorem initAlg_isConservativeCompletion (F : Type u ⥤ Type u) (p : F.obj PEmpty) :
    @IsConservativeCompletion.{u, v, u} (initialOmegaColimit F) (terminalOmegaLimit F)
      (initAlgPartialOrder F p) (omegaLimitCutSystem F p).partialOrder
      (initAlgOrderEmbedding F p) :=
  @CutSystem.isConservativeCompletion (terminalOmegaLimit F) (omegaLimitCutSystem F p)
    (initialOmegaColimit F) (initAlgPartialOrder F p) (initAlgOrderEmbedding F p)
    (fun n x ↦ ⟨cutToInit F p n x,
      (ConcreteCategory.congr_hom (cutOp_eq_cutToInit_comp_uBar F p n) x).symm⟩)

/-- Theorem 4.12(9) (`main.tex:789`): `F^ω 1` is the conservative completion of `ν F`. -/
theorem termCoalg_isConservativeCompletion (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) :
    @IsConservativeCompletion.{u, v, u} (terminalCoalgCarrier F) (terminalOmegaLimit F)
      (termCoalgPartialOrder F p) (omegaLimitCutSystem F p).partialOrder
      (termCoalgOrderEmbedding F p) :=
  @CutSystem.isConservativeCompletion (terminalOmegaLimit F) (omegaLimitCutSystem F p)
    (terminalCoalgCarrier F) (termCoalgPartialOrder F p) (termCoalgOrderEmbedding F p)
    (fun n x ↦ ⟨initToTerm F (cutToInit F p n x), by
      have h1 := ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F) (cutToInit F p n x)
      have h2 := ConcreteCategory.congr_hom (cutOp_eq_cutToInit_comp_uBar F p n) x
      exact h1.trans h2.symm⟩)

/-- Theorem 4.12(2) (`\label{T:good}`, `main.tex:677`): `ν F` and its subposet `μ F` have the
same conservative completion (namely `F^ω 1`). -/
theorem termCoalg_hasSameConservativeCompletion_initAlg (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] (p : F.obj PEmpty) :
    @HasSameConservativeCompletion.{u, v, u} (initialOmegaColimit F) (terminalCoalgCarrier F)
      (initAlgPartialOrder F p) (termCoalgPartialOrder F p) :=
  ⟨terminalOmegaLimit F, (omegaLimitCutSystem F p).partialOrder,
    initAlgOrderEmbedding F p, termCoalgOrderEmbedding F p,
    initAlg_isConservativeCompletion F p, termCoalg_isConservativeCompletion F p⟩

/-- Theorem 4.12(3) (`\label{T:good}`, `main.tex:678, 790–794`): the coalgebra structure
`τ : ν F → F(ν F)` is the unique Scott-continuous extension of `φ⁻¹ : μ F → F(μ F)` (along the
embeddings `m : μ F ↪o ν F` and `F m : F(μ F) ↪o F(ν F)`). -/
theorem terminalCoalgStr_unique_continuous_ext (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] (p : F.obj PEmpty) :
    ∃! g : terminalCoalgCarrier F → F.obj (terminalCoalgCarrier F),
      @ScottContinuous (terminalCoalgCarrier F) (F.obj (terminalCoalgCarrier F))
        (termCoalgPartialOrder F p).toPreorder (mapTermCoalgPartialOrder F p).toPreorder g ∧
        g ∘ initToTerm F = F.map (initToTerm F) ∘ initialOmegaStrInv F := by
  let _ : PartialOrder (terminalCoalgCarrier F) := termCoalgPartialOrder F p
  let _ : PartialOrder (F.obj (terminalCoalgCarrier F)) := mapTermCoalgPartialOrder F p
  have hτ_cont : ScottContinuous (terminalCoalgStr F) := by
    rw [← terminalCoalgStrOrderIso_coe F p]
    exact scottContinuous_orderIso (terminalCoalgStrOrderIso F p)
  have hτ_ext :
      terminalCoalgStr F ∘ initToTerm F = F.map (initToTerm F) ∘ initialOmegaStrInv F := by
    funext x
    exact (ConcreteCategory.congr_hom (initToTerm_isCoalgHom F) x).symm
  refine ⟨terminalCoalgStr F, ⟨hτ_cont, hτ_ext⟩, ?_⟩
  intro g ⟨hg_cont, hg_ext⟩
  exact @CutSystem.scottContinuous_ext_of_subposet (terminalOmegaLimit F)
    (omegaLimitCutSystem F p) (terminalCoalgCarrier F) (F.obj (terminalCoalgCarrier F))
    (termCoalgPartialOrder F p) (mapTermCoalgPartialOrder F p)
    (termCoalgOrderEmbedding F p)
    (fun n x ↦ ⟨initToTerm F (cutToInit F p n (termEmbed F x)), by
      have h1 := ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F)
        (cutToInit F p n (termEmbed F x))
      have h2 := ConcreteCategory.congr_hom (cutOp_eq_cutToInit_comp_uBar F p n) (termEmbed F x)
      exact h1.trans h2.symm⟩)
    (Set.range (initToTerm F))
    (fun n x y hy ↦ by
      refine ⟨cutToInit F p n (termEmbed F x), ?_⟩
      apply termEmbed_injective F
      have h1 := ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F)
        (cutToInit F p n (termEmbed F x))
      have h2 := ConcreteCategory.congr_hom (cutOp_eq_cutToInit_comp_uBar F p n) (termEmbed F x)
      exact (h1.trans h2.symm).trans hy.symm)
    g (terminalCoalgStr F) hg_cont hτ_cont
    (by
      rintro _ ⟨z, rfl⟩
      exact (congrFun hg_ext z).trans (congrFun hτ_ext z).symm)

/-- Dual algebra-structure form of Theorem 4.12(3) (used in Corollaries 5.12 & 5.14): the algebra
structure `τ⁻¹ : F(ν F) → ν F` is the unique Scott-continuous extension of `φ : F(μ F) → μ F`
(along `F m : F(μ F) ↪o F(ν F)` and `m : μ F ↪o ν F`). -/
theorem stepOmegaOmega_unique_continuous_ext (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] (p : F.obj PEmpty) :
    ∃! g : F.obj (terminalCoalgCarrier F) → terminalCoalgCarrier F,
      @ScottContinuous (F.obj (terminalCoalgCarrier F)) (terminalCoalgCarrier F)
        (mapTermCoalgPartialOrder F p).toPreorder (termCoalgPartialOrder F p).toPreorder g ∧
        g ∘ F.map (initToTerm F) = initToTerm F ∘ initialOmegaStr F := by
  let _ : PartialOrder (terminalCoalgCarrier F) := termCoalgPartialOrder F p
  let _ : PartialOrder (F.obj (terminalCoalgCarrier F)) := mapTermCoalgPartialOrder F p
  have halg_cont : ScottContinuous (stepOmegaOmega F) := by
    rw [← stepOmegaOmegaOrderIso_coe F p]
    exact scottContinuous_orderIso (stepOmegaOmegaOrderIso F p)
  have halg_ext :
      stepOmegaOmega F ∘ F.map (initToTerm F) = initToTerm F ∘ initialOmegaStr F := by
    funext x
    exact (ConcreteCategory.congr_hom (initToTerm_isAlgHom F) x).symm
  let emb : @OrderEmbedding (F.obj (terminalCoalgCarrier F)) (terminalOmegaLimit F)
      (mapTermCoalgPartialOrder F p).toLE (omegaLimitCutSystem F p).partialOrder.toLE :=
    (stepOmegaOmegaOrderIso F p).toOrderEmbedding.trans (termCoalgOrderEmbedding F p)
  refine ⟨stepOmegaOmega F, ⟨halg_cont, halg_ext⟩, ?_⟩
  intro g ⟨hg_cont, hg_ext⟩
  exact @CutSystem.scottContinuous_ext_of_subposet (terminalOmegaLimit F)
    (omegaLimitCutSystem F p) (F.obj (terminalCoalgCarrier F)) (terminalCoalgCarrier F)
    (mapTermCoalgPartialOrder F p) (termCoalgPartialOrder F p) emb
    (fun n x ↦
      ⟨F.map (initToTerm F) (initialOmegaStrInv F (cutToInit F p n (emb x))), by
        change termEmbed F (stepOmegaOmega F
            (F.map (initToTerm F) (initialOmegaStrInv F (cutToInit F p n (emb x))))) =
          cutOp F p n (emb x)
        have h1 := ConcreteCategory.congr_hom (initToTerm_isAlgHom F)
          (initialOmegaStrInv F (cutToInit F p n (emb x)))
        have h2 := ConcreteCategory.congr_hom (initialOmegaStrInv_comp_str F)
          (cutToInit F p n (emb x))
        have h3 := ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F)
          (cutToInit F p n (emb x))
        have h4 := ConcreteCategory.congr_hom (cutOp_eq_cutToInit_comp_uBar F p n) (emb x)
        simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h1 h2 h3 h4
        rw [← h1, h2, h3, ← h4]⟩)
    (Set.range (F.map (initToTerm F)))
    (fun n x y hy ↦ by
      refine ⟨initialOmegaStrInv F (cutToInit F p n (emb x)), ?_⟩
      apply stepOmegaOmega_injective F
      apply termEmbed_injective F
      have h1 := ConcreteCategory.congr_hom (initToTerm_isAlgHom F)
        (initialOmegaStrInv F (cutToInit F p n (emb x)))
      have h2 := ConcreteCategory.congr_hom (initialOmegaStrInv_comp_str F)
        (cutToInit F p n (emb x))
      have h3 := ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F)
        (cutToInit F p n (emb x))
      have h4 := ConcreteCategory.congr_hom (cutOp_eq_cutToInit_comp_uBar F p n) (emb x)
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h1 h2 h3 h4
      change termEmbed F (stepOmegaOmega F
          (F.map (initToTerm F) (initialOmegaStrInv F (cutToInit F p n (emb x))))) =
        emb y
      rw [← h1, h2, h3, ← h4]
      exact hy.symm)
    g (stepOmegaOmega F) hg_cont halg_cont
    (by
      rintro _ ⟨z, rfl⟩
      exact (congrFun hg_ext z).trans (congrFun halg_ext z).symm)

/-! ## Corollary 4.13: bicontinuous functors -/

/-- Order isomorphism `t_{ω+ω, ω} : ν F ≃o F^ω 1` for a bicontinuous functor `F`. -/
noncomputable def termEmbedOrderIso (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] [PreservesLimitsOfShape ℕᵒᵖ F] (p : F.obj PEmpty) :
    @OrderIso (terminalCoalgCarrier F) (terminalOmegaLimit F)
      (termCoalgPartialOrder F p).toLE (omegaLimitCutSystem F p).partialOrder.toLE :=
  have := isIso_termEmbed_of_bicontinuous F
  { toEquiv := (asIso (termEmbed F)).toEquiv
    map_rel_iff' := Iff.rfl }

/-- Transport `IsConservativeCompletion` along an order isomorphism of the completion. -/
theorem isConservativeCompletion_comp_orderIso {P : Type u} {C₁ C₂ : Type w}
    [PartialOrder P] [PartialOrder C₁] [PartialOrder C₂]
    {e : P ↪o C₁} (he : IsConservativeCompletion.{u, v, w} e) (iso : C₁ ≃o C₂) :
    IsConservativeCompletion.{u, v, w} (e.trans iso.toOrderEmbedding) := by
  obtain ⟨hC₁, he_cont, hU⟩ := he
  have hC₂ : HasDirectedSups C₂ := by
    intro d hne hd
    have hdir : DirectedOn (· ≤ ·) (iso.symm '' d) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hxz, hyz⟩ := hd x hx y hy
      exact ⟨iso.symm z, ⟨z, hz, rfl⟩, iso.symm.monotone hxz, iso.symm.monotone hyz⟩
    obtain ⟨s, hs⟩ := hC₁ (iso.symm '' d) (hne.image _) hdir
    refine ⟨iso s, ?_⟩
    have hcont := scottContinuous_orderIso iso (hne.image _) hdir hs
    have himg : iso '' (iso.symm '' d) = d := by
      ext z
      simp only [Set.mem_image, exists_exists_and_eq_and,
        OrderIso.apply_symm_apply, exists_eq_right]
    rwa [himg] at hcont
  refine ⟨hC₂, he_cont.comp (scottContinuous_orderIso iso), ?_⟩
  intro Q _ hQ f hf
  obtain ⟨g, ⟨hg_cont, hg_ext⟩, hg_uniq⟩ := hU hQ f hf
  refine ⟨g ∘ iso.symm, ⟨(scottContinuous_orderIso iso.symm).comp hg_cont, ?_⟩, ?_⟩
  · funext x
    change g (iso.symm (iso (e x))) = f x
    rw [iso.symm_apply_apply]
    exact congrFun hg_ext x
  · intro g' ⟨hg'_cont, hg'_ext⟩
    have hcomp : g' ∘ iso = g := hg_uniq (g' ∘ iso)
      ⟨(scottContinuous_orderIso iso).comp hg'_cont, hg'_ext⟩
    funext y
    change g' y = g (iso.symm y)
    have h := congrFun hcomp (iso.symm y)
    simpa only [Function.comp_apply, OrderIso.apply_symm_apply] using h

/-- Corollary 4.13 (`\label{C:good}`, `main.tex:797–803`): for a bicontinuous set functor `F`
with `p ∈ F 0`, `ν F` has all directed joins (is a cpo). -/
theorem termCoalg_hasDirectedSups (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] [PreservesLimitsOfShape ℕᵒᵖ F] (p : F.obj PEmpty) :
    @HasDirectedSups (terminalCoalgCarrier F) (termCoalgPartialOrder F p).toPreorder := by
  let _ : PartialOrder (terminalCoalgCarrier F) := termCoalgPartialOrder F p
  let _ : PartialOrder (terminalOmegaLimit F) := (omegaLimitCutSystem F p).partialOrder
  let iso := termEmbedOrderIso F p
  intro d hne hd
  have hdir : DirectedOn (· ≤ ·) (iso '' d) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hd x hx y hy
    exact ⟨iso z, ⟨z, hz, rfl⟩, iso.monotone hxz, iso.monotone hyz⟩
  obtain ⟨s, hs⟩ := omegaLimit_hasDirectedSups F p (iso '' d) (hne.image _) hdir
  refine ⟨iso.symm s, ?_⟩
  have hcont := scottContinuous_orderIso iso.symm (hne.image _) hdir hs
  have himg : iso.symm '' (iso '' d) = d := by
    ext z
    simp only [Set.mem_image, exists_exists_and_eq_and, OrderIso.symm_apply_apply, exists_eq_right]
  rwa [himg] at hcont

/-- Corollary 4.13 (`\label{C:good}`, `main.tex:797–803`): for a bicontinuous set functor `F`
with `p ∈ F 0`, `ν F` is the conservative completion of `μ F` via `m : μ F ↪o ν F`. -/
theorem initToTerm_isConservativeCompletion (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] [PreservesLimitsOfShape ℕᵒᵖ F] (p : F.obj PEmpty) :
    @IsConservativeCompletion.{u, v, u} (initialOmegaColimit F) (terminalCoalgCarrier F)
      (initAlgPartialOrder F p) (termCoalgPartialOrder F p)
      (initToTermOrderEmbedding F p) := by
  let _ : PartialOrder (initialOmegaColimit F) := initAlgPartialOrder F p
  let _ : PartialOrder (terminalCoalgCarrier F) := termCoalgPartialOrder F p
  let _ : PartialOrder (terminalOmegaLimit F) := (omegaLimitCutSystem F p).partialOrder
  have hcomp := isConservativeCompletion_comp_orderIso
    (initAlg_isConservativeCompletion F p) (termEmbedOrderIso F p).symm
  have heq :
      (initAlgOrderEmbedding F p).trans (termEmbedOrderIso F p).symm.toOrderEmbedding =
        initToTermOrderEmbedding F p := by
    apply RelEmbedding.ext
    intro x
    change (termEmbedOrderIso F p).symm (uBar F x) = initToTerm F x
    apply (termEmbedOrderIso F p).injective
    rw [(termEmbedOrderIso F p).apply_symm_apply]
    exact (ConcreteCategory.congr_hom (initToTerm_comp_termEmbed F) x).symm
  rwa [heq] at hcomp

/-! ## Remark 4.14: restricted cutting maps `∂_n : ν F ⟶ μ F` -/

/-- The restricted cutting map `∂_n : ν F ⟶ μ F` (`termEmbed F ≫ cutToInit F p n`,
Remarks 3.4 & 4.14, `main.tex:312, 807–810`). -/
@[expose]
noncomputable def termCutToInit (F : Type u ⥤ Type u)
    (p : F.obj PEmpty) (n : ℕ) :
    terminalCoalgCarrier F ⟶ initialOmegaColimit F :=
  termEmbed F ≫ cutToInit F p n

theorem termCutToInit_zero (F : Type u ⥤ Type u)
    (p : F.obj PEmpty) (x : terminalCoalgCarrier F) :
    termCutToInit F p 0 x = initBot F p :=
  rfl

/-- One-step recursion law for `∂_{k+1} : ν F ⟶ μ F`:
`∂_{k+1} = τ ≫ F(∂_k) ≫ φ`. -/
theorem termCutToInit_succ (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (k : ℕ) :
    termCutToInit F p (k + 1) =
      terminalCoalgStr F ≫ F.map (termCutToInit F p k) ≫ initialOmegaStr F := by
  have hproj1 : termEmbed F ≫ termProj F (k + 1) =
      terminalCoalgStr F ≫ F.map (termEmbed F) ≫ stepOmega F ≫ termProj F (k + 1) := by
    calc termEmbed F ≫ termProj F (k + 1)
        = (terminalCoalgStr F ≫ stepOmegaOmega F) ≫ termEmbed F ≫ termProj F (k + 1) := by
          rw [terminalCoalgStr_comp_stepOmegaOmega, Category.id_comp]
      _ = terminalCoalgStr F ≫ (stepOmegaOmega F ≫ termEmbed F) ≫ termProj F (k + 1) := by
          simp only [Category.assoc]
      _ = terminalCoalgStr F ≫ F.map (termEmbed F) ≫ stepOmega F ≫ termProj F (k + 1) := by
          rw [stepOmegaOmega_comp_termEmbed, Category.assoc]
  have hproj : termEmbed F ≫ termProj F (k + 1) =
      terminalCoalgStr F ≫ F.map (termEmbed F ≫ termProj F k) := by
    refine hproj1.trans ?_
    rw [map_comp_stepOmega_comp_termProj_succ]
    rfl
  have hinit : initIn F (k + 2) = F.map (initIn F (k + 1)) ≫ initialOmegaStr F :=
    (map_initIn_comp_initialOmegaStr F (k + 1)).symm
  apply ConcreteCategory.ext_apply
  intro x
  have hx1 : termProj F (k + 1) (termEmbed F x) =
      F.map (termEmbed F ≫ termProj F k) (terminalCoalgStr F x) :=
    ConcreteCategory.congr_hom hproj x
  have hx2 : F.map (iterStep F (pointHom p) k) (termProj F (k + 1) (termEmbed F x)) =
      F.map (termEmbed F ≫ termProj F k ≫ iterStep F (pointHom p) k) (terminalCoalgStr F x) := by
    rw [hx1]
    have hcomp := ConcreteCategory.congr_hom
      (F.map_comp (termEmbed F ≫ termProj F k) (iterStep F (pointHom p) k)) (terminalCoalgStr F x)
    rw [Category.assoc] at hcomp
    exact hcomp.symm
  have hx3 := ConcreteCategory.congr_hom hinit
    (F.map (iterStep F (pointHom p) k) (termProj F (k + 1) (termEmbed F x)))
  have hx4 : F.map (initIn F (k + 1))
        (F.map (termEmbed F ≫ termProj F k ≫ iterStep F (pointHom p) k) (terminalCoalgStr F x)) =
      F.map (termCutToInit F p k) (terminalCoalgStr F x) := by
    have hcomp := ConcreteCategory.congr_hom
      (F.map_comp (termEmbed F ≫ termProj F k ≫ iterStep F (pointHom p) k) (initIn F (k + 1)))
      (terminalCoalgStr F x)
    refine hcomp.symm.trans ?_
    change F.map ((termEmbed F ≫ termProj F k ≫ iterStep F (pointHom p) k) ≫ initIn F (k + 1)) _ =
      F.map (termEmbed F ≫ termProj F k ≫ iterStep F (pointHom p) k ≫ initIn F (k + 1)) _
    simp only [Category.assoc]
  change initIn F (k + 2)
      (F.map (iterStep F (pointHom p) k) (termProj F (k + 1) (termEmbed F x))) =
    initialOmegaStr F (F.map (termCutToInit F p k) (terminalCoalgStr F x))
  rw [hx3]
  exact congrArg (initialOmegaStr F) ((congrArg (F.map (initIn F (k + 1))) hx2).trans hx4)

theorem termCutToInit_comp_initToTerm_comp_termEmbed (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] (p : F.obj PEmpty) (n : ℕ) :
    termCutToInit F p n ≫ initToTerm F ≫ termEmbed F = termEmbed F ≫ cutOp F p n := by
  rw [initToTerm_comp_termEmbed, termCutToInit, Category.assoc, ← cutOp_eq_cutToInit_comp_uBar]

/-- Monotonicity of `n ↦ ∂_n(x)` in `μ F`. -/
theorem termCutToInit_monotone_index (F : Type u ⥤ Type u)
    (p : F.obj PEmpty) (x : terminalCoalgCarrier F) :
    @Monotone ℕ (initialOmegaColimit F) _ (initAlgPartialOrder F p).toPreorder
      (fun n ↦ termCutToInit F p n x) := by
  intro n m hnm
  change (omegaLimitCutSystem F p).le (uBar F (cutToInit F p n (termEmbed F x)))
    (uBar F (cutToInit F p m (termEmbed F x)))
  have hn := ConcreteCategory.congr_hom (cutOp_eq_cutToInit_comp_uBar F p n) (termEmbed F x)
  have hm := ConcreteCategory.congr_hom (cutOp_eq_cutToInit_comp_uBar F p m) (termEmbed F x)
  simp only [ConcreteCategory.comp_apply] at hn hm
  rw [← hn, ← hm]
  exact (omegaLimitCutSystem F p).cut_le_cut hnm (termEmbed F x)

/-- Every `x ∈ ν F` is the join in `ν F` of its cuts `m(∂_n(x))`. -/
theorem isLUB_initToTerm_comp_termCutToInit (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (p : F.obj PEmpty) (x : terminalCoalgCarrier F) :
    @IsLUB (terminalCoalgCarrier F) (termCoalgPartialOrder F p).toLE
      (Set.range (fun n ↦ initToTerm F (termCutToInit F p n x))) x := by
  let _ : PartialOrder (terminalCoalgCarrier F) := termCoalgPartialOrder F p
  let _ : PartialOrder (terminalOmegaLimit F) := (omegaLimitCutSystem F p).partialOrder
  apply isLUB_of_orderEmbedding_image (termCoalgOrderEmbedding F p)
  have hrange :
      termEmbed F '' Set.range (fun n ↦ initToTerm F (termCutToInit F p n x)) =
        Set.range (fun n ↦ cutOp F p n (termEmbed F x)) := by
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor <;> rintro ⟨n, rfl⟩ <;> refine ⟨n, ?_⟩
    · exact (ConcreteCategory.congr_hom
        (termCutToInit_comp_initToTerm_comp_termEmbed F p n) x).symm
    · exact ConcreteCategory.congr_hom
        (termCutToInit_comp_initToTerm_comp_termEmbed F p n) x
  change IsLUB (termEmbed F '' Set.range (fun n ↦ initToTerm F (termCutToInit F p n x)))
    (termEmbed F x)
  rw [hrange]
  exact (omegaLimitCutSystem F p).isLUB_cut (termEmbed F x)

/-- Remark 4.14 (`\label{R:good}`, `main.tex:804–811`): `∂_n ∘ k̂ = ε̃_ω ∘ ∂'_n : ν H ⟶ μ F`. -/
theorem kHat_comp_termCutToInit {H F : Type u ⥤ Type u}
    [PreservesFilteredColimits H] [PreservesFilteredColimits F]
    (ε : H ⟶ F) (p' : H.obj PEmpty) (n : ℕ) :
    kHat ε ≫ termCutToInit F (ε.app PEmpty p') n =
      termCutToInit H p' n ≫ natTransInitOmega ε := by
  calc kHat ε ≫ termCutToInit F (ε.app PEmpty p') n
      = (kHat ε ≫ termEmbed F) ≫ cutToInit F (ε.app PEmpty p') n := by
        rw [termCutToInit, Category.assoc]
    _ = termEmbed H ≫ natTransTermOmega ε ≫ cutToInit F (ε.app PEmpty p') n := by
        rw [kHat_comp_termEmbed, Category.assoc]
    _ = termEmbed H ≫ cutToInit H p' n ≫ natTransInitOmega ε := by
        rw [natTransTermOmega_comp_cutToInit]
    _ = termCutToInit H p' n ≫ natTransInitOmega ε := by
        rw [termCutToInit, Category.assoc]

/-- On a polynomial functor `H_Σ`, `∂'_n : ν H_Σ ⟶ μ H_Σ` corresponds under `polyTermCoalgIso`
and `polyInitIso` to finite tree cutting `cutW p n : M_Σ → W_Σ`. -/
theorem poly_termCutToInit_eq_cutW (S : Signature.{u}) (p : S.ops 0) (n : ℕ) :
    (polyTermCoalgIso S).hom ≫ termCutToInit S.functor (Signature.nullaryPoint p) n =
      (↾cutW p n) ≫ (polyInitIso S).inv := by
  have := S.preservesFilteredColimits
  apply ConcreteCategory.ext_apply
  intro t
  apply uBar_injective S.functor
  have h1 := ConcreteCategory.congr_hom
    (cutOp_eq_cutToInit_comp_uBar S.functor (Signature.nullaryPoint p) n)
    ((polyTermIso S).hom t)
  have h2 := poly_cutOp_eq_cutM S p n t
  have h3 := ConcreteCategory.congr_hom (polyInitIso_inv_comp_uBar S) (cutW p n t)
  have h4 := ConcreteCategory.congr_hom (polyTermCoalgIso_hom_comp_termEmbed S) t
  simp only [ConcreteCategory.comp_apply] at h1 h3 h4
  change uBar S.functor
      (cutToInit S.functor (Signature.nullaryPoint p) n
        (termEmbed S.functor ((polyTermCoalgIso S).hom t))) =
    uBar S.functor ((polyInitIso S).inv (cutW p n t))
  rw [h4, ← h1, h2]
  exact h3.symm

/-- Compatibility of `polyToTermCoalg P` and `polyToInitAlg P` with tree cutting `cutW`. -/
theorem polyToTermCoalg_comp_termCutToInit {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (p' : P.sig.ops 0) (n : ℕ) :
    polyToTermCoalg P ≫ termCutToInit F (P.eps.app PEmpty (Signature.nullaryPoint p')) n =
      (↾cutW p' n) ≫ polyToInitAlg P := by
  have := P.sig.preservesFilteredColimits
  rw [polyToTermCoalg_eq P, polyToInitAlg_eq P]
  calc ((polyTermCoalgIso P.sig).hom ≫ kHat P.eps) ≫
        termCutToInit F (P.eps.app PEmpty (Signature.nullaryPoint p')) n
      = (polyTermCoalgIso P.sig).hom ≫
          (kHat P.eps ≫ termCutToInit F (P.eps.app PEmpty (Signature.nullaryPoint p')) n) :=
        Category.assoc _ _ _
    _ = ((polyTermCoalgIso P.sig).hom ≫
          termCutToInit P.sig.functor (Signature.nullaryPoint p') n) ≫
          natTransInitOmega P.eps := by
        rw [kHat_comp_termCutToInit, Category.assoc]
    _ = (↾cutW p' n) ≫ (polyInitIso P.sig).inv ≫ natTransInitOmega P.eps := by
        rw [poly_termCutToInit_eq_cutW, Category.assoc]

end Papers.arxiv_1906_11166
