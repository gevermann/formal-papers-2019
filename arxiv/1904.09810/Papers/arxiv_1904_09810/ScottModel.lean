module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "The Scott model of PCF in
   univalent type theory", arXiv:1904.09810 (v4), https://arxiv.org/abs/1904.09810. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1904_09810.Lifting
public import Papers.arxiv_1904_09810.PCFSyntax

/-!
# The Scott Model of PCF, Soundness, Computational Adequacy, and Universe Tracking

This module constructs the Scott denotational model of combinatory PCF using `Part ℕ` and
continuous morphisms between pointed `0`-dcpos, proves soundness and computational adequacy via
logical relations, develops semantic totality to derive operational termination on numerals
(applied to recursive addition via combinatory bracket abstraction and `fix`), and formalizes the
universe-tracked predicative model `predDenoteType : SimpleType → PredicativeDCPOBot.{0, 1, 1}`
with an explicit order isomorphism to `denoteType` across all simple types.

## Main declarations

* `Papers.arxiv_1904_09810.denoteType`, `Papers.arxiv_1904_09810.ifzBranch`,
  `Papers.arxiv_1904_09810.ifzHom`, `Papers.arxiv_1904_09810.denote`,
  `Papers.arxiv_1904_09810.denote_numeral`: Scott model of PCF types and terms, continuous
  conditional combinator, and numeral evaluation.
* `Papers.arxiv_1904_09810.predDenoteType`, `Papers.arxiv_1904_09810.predDenoteTypeOrderIso`,
  `Papers.arxiv_1904_09810.predDenote`: predicative universe-tracked interpretation in
  `PredicativeDCPOBot.{0, 1, 1}` and its order isomorphism to `denoteType`.
* `Papers.arxiv_1904_09810.denote_eq_of_smallStep`, `Papers.arxiv_1904_09810.soundness`,
  `Papers.arxiv_1904_09810.denote_k_zero_ne_denote_k_succ_pred_zero`,
  `Papers.arxiv_1904_09810.denote_k_zero_eq_denote_k_pred_succ_zero`,
  `Papers.arxiv_1904_09810.non_converse_of_soundness`: soundness and non-converse of soundness.
* `Papers.arxiv_1904_09810.AdequacyRel`, `Papers.arxiv_1904_09810.adequacyRel_of_multiStep`,
  `Papers.arxiv_1904_09810.adequacyRel_bot`, `Papers.arxiv_1904_09810.adequacyRel_dirSup`,
  `Papers.arxiv_1904_09810.adequacyRel_fix`, `Papers.arxiv_1904_09810.adequacyRel_denote`,
  `Papers.arxiv_1904_09810.computational_adequacy`,
  `Papers.arxiv_1904_09810.computational_adequacy_numeral`,
  `Papers.arxiv_1904_09810.denote_eq_numeral_iff_multiStep`,
  `Papers.arxiv_1904_09810.denote_diverge`: logical relation, Fundamental Theorem, computational
  adequacy, and denotation of `diverge`.
* `Papers.arxiv_1904_09810.IsTotalFunctional`,
  `Papers.arxiv_1904_09810.existsUnique_numeral_multiStep_of_isTotalFunctional`,
  `Papers.arxiv_1904_09810.addStep`, `Papers.arxiv_1904_09810.addTerm`,
  `Papers.arxiv_1904_09810.isTotalFunctional_denote_addTerm`,
  `Papers.arxiv_1904_09810.multiStep_addTerm_numeral`,
  `Papers.arxiv_1904_09810.multiStep_addTerm_two_one`: semantic totality and operational
  correctness of recursive addition in combinatory PCF.

## Source correspondence

Corresponds to Sections 1.1.1, 1.1.2, 6, 7, and 9.3 of Tom de Jong, *The Scott model of PCF in
univalent type theory* (`arXiv:1904.09810v4`, `arxiv.tex`):

* Sections 1.1.1–1.1.2 (`arxiv.tex:143-148, 184-186`): `addStep`, `addTerm`, `denote_addTerm_some`,
  `multiStep_addTerm_numeral`, `multiStep_addTerm_two_one`, `denote_diverge`,
  `not_dom_denote_diverge`.
* Section 6, Definitions 37–38 and Proposition 40 (`arxiv.tex:1275-1353`): `denoteType`,
  `ifzBranch`, `preservesDirectedLub_ifz_left`, `preservesDirectedLub_ifz_right`, `ifzHom`,
  `denote`, `denote_numeral`.
* Section 7, Theorems 41–42, Definition 43, and Lemmas 44–49 (`arxiv.tex:1354-1578`):
  `denote_eq_of_smallStep`, `soundness`, `non_converse_of_soundness`, `AdequacyRel`,
  `adequacyRel_of_multiStep`, `adequacyRel_zero`, `adequacyRel_succ`, `adequacyRel_pred`,
  `adequacyRel_ifz`, `adequacyRel_k`, `adequacyRel_s`, `adequacyRel_bot`, `adequacyRel_dirSup`,
  `adequacyRel_fix`, `adequacyRel_denote`, `computational_adequacy`,
  `computational_adequacy_numeral`, `computational_adequacy_iff_forall_numeral`,
  `denote_eq_numeral_iff_multiStep`, `denote_eq_some_iff_multiStep`, `IsTotalFunctional`,
  `existsUnique_numeral_multiStep_of_isTotalFunctional`.
* Section 9.3, Theorem 80 (`arxiv.tex:2381-2420`): `predDenoteType`, `predDenoteTypeOrderIso`,
  `predDenote`, `predDenoteTypeOrderIso_predDenote`.

## Formalization notes

In Section 7 (`arxiv.tex:1385-1390`, immediately preceding Theorem 42), the prose example
illustrating that soundness has no converse writes `⟦k zero⟧ = ⟦k (succ (pred zero))⟧`. Because
`pred zero` reduces to `zero`, `succ (pred zero)` denotes `η(1)` rather than `η(0)`, so those two
denotations are distinct at every PCF type `τ`
(`Papers.arxiv_1904_09810.denote_k_zero_ne_denote_k_succ_pred_zero`). Transposing `succ` and
`pred` to `k (pred (succ zero))` yields equal denotations while remaining syntactically irreducible
in both directions (`Papers.arxiv_1904_09810.denote_k_zero_eq_denote_k_pred_succ_zero`,
`Papers.arxiv_1904_09810.non_converse_of_soundness`).
-/

public section

namespace Papers.arxiv_1904_09810

/-! ### Denotational semantics of PCF in the Scott model -/

section DenotationalSemantics

/-- Denotational interpretation of PCF types as pointed `0`-dcpos (`Part ℕ` at `base`, exponential
of continuous morphisms at `arrow σ τ`). -/
@[expose] noncomputable def denoteType : SimpleType → PointedDCPO.{0, 0}
  | .base => partPointedDCPO.{0, 0} ℕ
  | .arrow σ τ => PointedDCPO.exp (denoteType σ) (denoteType τ)

@[simp] theorem denoteType_base : denoteType .base = partPointedDCPO.{0, 0} ℕ := rfl

@[simp]
theorem denoteType_arrow (σ τ : SimpleType) :
    denoteType (.arrow σ τ) = PointedDCPO.exp (denoteType σ) (denoteType τ) := rfl

/-- Function-like coercion instance for continuous morphisms in `denoteType (.arrow σ τ)`. -/
noncomputable instance instFunLikeDenoteTypeArrow (σ τ : SimpleType) :
    FunLike (denoteType (.arrow σ τ)) (denoteType σ) (denoteType τ) :=
  DCPOHom.instFunLike

/-- Order-preserving morphism class instance for `denoteType (.arrow σ τ)`. -/
noncomputable instance instOrderHomClassDenoteTypeArrow (σ τ : SimpleType) :
    OrderHomClass (denoteType (.arrow σ τ)) (denoteType σ) (denoteType τ) :=
  DCPOHom.instOrderHomClass

/-- Conditional branch selector `χ_{x, y} : ℕ → Part ℕ` sending `0` to `x` and `n + 1` to `y`. -/
@[expose] def ifzBranch (x y : Part ℕ) : ℕ → Part ℕ
  | 0 => x
  | _ + 1 => y

@[simp] theorem ifzBranch_zero (x y : Part ℕ) : ifzBranch x y 0 = x := rfl

@[simp] theorem ifzBranch_succ (x y : Part ℕ) (n : ℕ) : ifzBranch x y (n + 1) = y := rfl

private lemma preservesDirectedLub_kleisliExt_param {f : Part ℕ → ℕ → Part ℕ}
    (hf : ∀ n : ℕ, PreservesDirectedLub.{0} (fun x : Part ℕ ↦ f x n)) (z : Part ℕ) :
    PreservesDirectedLub.{0} (fun x : Part ℕ ↦ kleisliExt (f x) z) := by
  rw [preservesDirectedLub_def]; intro I u hu x hx
  have hx' := (isLubFamily_def u x).mp hx
  refine (isLubFamily_def _ _).mpr ⟨fun i ↦ ?_, fun w hw ↦ ?_⟩
  · refine part_le_iff_dom_imp_eq.mpr fun hd ↦ ?_
    change (kleisliExt (f (u i)) z).Dom at hd
    change kleisliExt (f (u i)) z = kleisliExt (f x) z
    obtain ⟨p, hp⟩ := (kleisliExt_dom (f (u i)) z).mp hd
    have hz : z = Part.some (z.get p) := Part.eq_some_iff.mpr (Part.get_mem p)
    rw [hz, kleisliExt_apply_some, kleisliExt_apply_some]
    exact part_le_iff_dom_imp_eq.mp (monotone_of_preservesDirectedLub (hf (z.get p)) (hx'.1 i)) hp
  · refine part_le_iff_dom_imp_eq.mpr fun hd ↦ ?_
    obtain ⟨p, hp⟩ := (kleisliExt_dom (f x) z).mp hd
    have hz : z = Part.some (z.get p) := Part.eq_some_iff.mpr (Part.get_mem p)
    rw [hz, kleisliExt_apply_some]
    refine part_le_iff_dom_imp_eq.mp (((isLubFamily_def _ _).mp (hf (z.get p) u hu hx)).2 w
      fun i ↦ ?_) hp
    have hwi : kleisliExt (f (u i)) z ≤ w := hw i
    rwa [hz, kleisliExt_apply_some] at hwi

/-- Continuity of `x ↦ (χ_{x, y})^#` in the first branch argument `x : Part ℕ`. -/
theorem preservesDirectedLub_ifz_left (y : Part ℕ) :
    PreservesDirectedLub.{0} (fun x : Part ℕ ↦ kleisliExtHom.{0, 0, 0} (ifzBranch x y)) := by
  rw [preservesDirectedLub_def]; intro I u hu x hx
  refine DCPOHom.isLubFamily_of_pointwise fun z ↦
    preservesDirectedLub_kleisliExt_param (f := fun a ↦ ifzBranch a y) (fun n ↦ ?_) z u hu hx
  cases n with
  | zero => exact DCPOHom.id.preservesDirectedLub
  | succ _ => exact (DCPOHom.const y).preservesDirectedLub

/-- Continuity of `y ↦ (χ_{x, y})^#` in the second branch argument `y : Part ℕ`. -/
theorem preservesDirectedLub_ifz_right (x : Part ℕ) :
    PreservesDirectedLub.{0} (fun y : Part ℕ ↦ kleisliExtHom.{0, 0, 0} (ifzBranch x y)) := by
  rw [preservesDirectedLub_def]; intro I u hu y hy
  refine DCPOHom.isLubFamily_of_pointwise fun z ↦
    preservesDirectedLub_kleisliExt_param (f := fun b ↦ ifzBranch x b) (fun n ↦ ?_) z u hu hy
  cases n with
  | zero => exact (DCPOHom.const x).preservesDirectedLub
  | succ _ => exact DCPOHom.id.preservesDirectedLub

/-- The continuous zero-test morphism `⟦ifz⟧ : Part ℕ → Part ℕ → Part ℕ → Part ℕ` sending
`(x, y, z)` to `(χ_{x, y})^#(z)`. -/
@[expose] noncomputable def ifzHom :
    DCPOHom.{0} (Part ℕ) (DCPOHom.{0} (Part ℕ) (DCPOHom.{0} (Part ℕ) (Part ℕ))) :=
  DCPOHom.mk₂ (fun x y ↦ kleisliExtHom.{0, 0, 0} (ifzBranch x y))
    preservesDirectedLub_ifz_left preservesDirectedLub_ifz_right

theorem ifzHom_def :
    ifzHom = DCPOHom.mk₂ (fun x y ↦ kleisliExtHom.{0, 0, 0} (ifzBranch x y))
      preservesDirectedLub_ifz_left preservesDirectedLub_ifz_right := rfl

@[simp]
theorem ifzHom_apply (x y z : Part ℕ) : ifzHom x y z = kleisliExt (ifzBranch x y) z := rfl

/-- Evaluating `ifzHom x y` at `Part.some 0` selects the first branch `x`. -/
theorem ifzHom_some_zero (x y : Part ℕ) : ifzHom x y (Part.some 0) = x := by
  simp only [ifzHom_apply, kleisliExt_apply_some, ifzBranch_zero]

/-- Evaluating `ifzHom x y` at `Part.some (n + 1)` selects the second branch `y`. -/
theorem ifzHom_some_succ (x y : Part ℕ) (n : ℕ) : ifzHom x y (Part.some (n + 1)) = y := by
  simp only [ifzHom_apply, kleisliExt_apply_some, ifzBranch_succ]

/-- Denotational semantics `⟦t⟧ : denoteType σ` of combinatory PCF terms in the Scott model. -/
@[expose] noncomputable def denote : ∀ {σ : SimpleType}, Term σ → denoteType σ
  | _, .zero => Part.some 0
  | _, .succ => partMapHom.{0, 0, 0} Nat.succ
  | _, .pred => partMapHom.{0, 0, 0} Nat.pred
  | _, .ifz => ifzHom
  | _, .k _ _ => DCPOHom.kHom
  | _, .s _ _ _ => DCPOHom.sHom
  | _, .fix _ => leastFixedPointHom
  | _, .app f t => (denote f) (denote t)

@[simp] theorem denote_zero : denote .zero = (Part.some 0 : denoteType .base) := rfl
@[simp] theorem denote_succ :
    denote .succ = (partMapHom.{0, 0, 0} Nat.succ : denoteType (.arrow .base .base)) := rfl
@[simp] theorem denote_pred :
    denote .pred = (partMapHom.{0, 0, 0} Nat.pred : denoteType (.arrow .base .base)) := rfl
@[simp] theorem denote_ifz :
    denote .ifz = (ifzHom : denoteType (.arrow .base (.arrow .base (.arrow .base .base)))) := rfl
@[simp] theorem denote_k (σ τ : SimpleType) :
    denote (.k σ τ) = (DCPOHom.kHom : denoteType (.arrow σ (.arrow τ σ))) := rfl
@[simp] theorem denote_s (σ τ ρ : SimpleType) :
    denote (.s σ τ ρ) = (DCPOHom.sHom :
      denoteType (.arrow (.arrow σ (.arrow τ ρ)) (.arrow (.arrow σ τ) (.arrow σ ρ)))) := rfl
@[simp] theorem denote_fix (σ : SimpleType) :
    denote (.fix σ) = (leastFixedPointHom : denoteType (.arrow (.arrow σ σ) σ)) := rfl
@[simp] theorem denote_app {σ τ : SimpleType} (f : Term (.arrow σ τ)) (t : Term σ) :
    denote (.app f t) = (denote f) (denote t) := rfl

/-- Every PCF numeral `numeral n` denotes the total element `Part.some n` (`η(n)`) in the Scott
model. -/
@[simp]
theorem denote_numeral (n : ℕ) : denote (numeral n) = (Part.some n : denoteType .base) := by
  induction n with
  | zero => rw [numeral_zero, denote_zero]
  | succ n ih =>
    rw [numeral_succ, denote_app, ih, denote_succ]
    change partMapHom.{0, 0, 0} Nat.succ (Part.some n) = Part.some (n + 1)
    rw [partMapHom_apply, Part.map_some]

end DenotationalSemantics

/-! ### Predicative universe-tracked Scott model -/

section PredicativeUniverseModel

/-- Universe-tracked predicative denotational interpretation of PCF types in
`PredicativeDCPOBot.{0, 1, 1}`, realizing `⟦-⟧ : SimpleType → U_0-(DCPO_⊥)_{U_1, U_1}`. -/
@[expose] noncomputable def predDenoteType : SimpleType → PredicativeDCPOBot.{0, 1, 1}
  | .base => sizedLiftingNatPredDCPO
  | .arrow σ τ => PredicativeDCPOBot.expZeroOne (predDenoteType σ) (predDenoteType τ)

@[simp] theorem predDenoteType_base : predDenoteType .base = sizedLiftingNatPredDCPO := rfl

@[simp]
theorem predDenoteType_arrow (σ τ : SimpleType) :
    predDenoteType (.arrow σ τ) =
      PredicativeDCPOBot.expZeroOne (predDenoteType σ) (predDenoteType τ) := rfl

/-- Conditional branch selector on `SizedLifting.{0, 0} ℕ` sending `0` to `x` and `n + 1` to `y`. -/
@[expose] def predIfzBranch (x y : SizedLifting.{0, 0} ℕ) : ℕ → SizedLifting.{0, 0} ℕ
  | 0 => x
  | _ + 1 => y

@[simp]
theorem predIfzBranch_zero (x y : SizedLifting.{0, 0} ℕ) : predIfzBranch x y 0 = x := rfl

@[simp]
theorem predIfzBranch_succ (x y : SizedLifting.{0, 0} ℕ) (n : ℕ) :
    predIfzBranch x y (n + 1) = y := rfl

private lemma toPart_predIfzBranch (x y : SizedLifting.{0, 0} ℕ) (n : ℕ) :
    SizedLifting.toPart (predIfzBranch x y n) =
      ifzBranch (SizedLifting.toPart x) (SizedLifting.toPart y) n := by
  cases n <;> rfl

private lemma toPart_kleisliExt_predIfzBranch (x y z : SizedLifting.{0, 0} ℕ) :
    SizedLifting.toPart (SizedLifting.kleisliExt (predIfzBranch x y) z) =
      kleisliExt (ifzBranch (SizedLifting.toPart x) (SizedLifting.toPart y))
        (SizedLifting.toPart z) := by
  rw [SizedLifting.toPart_kleisliExt]
  exact congrArg (fun h ↦ kleisliExt h (SizedLifting.toPart z)) (funext (toPart_predIfzBranch x y))

private lemma orderIsoPart_sizedLiftingKleisliHom_predIfzBranch
    (x y z : SizedLifting.{0, 0} ℕ) :
    SizedLifting.orderIsoPart ((sizedLiftingKleisliHom.{0, 0, 0} (predIfzBranch x y)).toFun z) =
      kleisliExt (ifzBranch x.toPart y.toPart) z.toPart := by
  rw [sizedLiftingKleisliHom_apply, SizedLifting.orderIsoPart_apply,
    toPart_kleisliExt_predIfzBranch]

private noncomputable def predIfz_left_lub (y : SizedLifting.{0, 0} ℕ) (I : Type 0)
    (u : I → SizedLifting.{0, 0} ℕ) (hu : (PredDirected SizedLifting.predLe u).val) :
    (PredIsLub (sizedLiftingNatPredDCPO.exp sizedLiftingNatPredDCPO).le
      (fun i ↦ sizedLiftingKleisliHom.{0, 0, 0} (predIfzBranch (u i) y))
      (sizedLiftingKleisliHom.{0, 0, 0}
        (predIfzBranch (sizedLiftingNatPredDCPO.dirSup I u hu) y))).val := by
  have hdir : IsDirectedFamily (SizedLifting.toPart ∘ u) :=
    ⟨HProp.nonempty_trunc_iff.mp ⟨hu.1⟩, fun i j ↦
      let ⟨⟨k, hik, hjk⟩⟩ := HProp.nonempty_trunc_iff.mp ⟨hu.2 i j⟩
      ⟨k, SizedLifting.orderIsoPart.monotone (SizedLifting.le_of_predLe hik),
       SizedLifting.orderIsoPart.monotone (SizedLifting.le_of_predLe hjk)⟩⟩
  have hlub_u : IsLubFamily (SizedLifting.toPart ∘ u)
      (SizedLifting.toPart (sizedLiftingNatPredDCPO.dirSup I u hu)) := by
    have h := sizedLiftingNatPredDCPO.isLubDirSup I u hu
    exact ⟨fun i ↦ SizedLifting.orderIsoPart.monotone (SizedLifting.le_of_predLe (h.1 i)),
      fun w hw ↦ SizedLifting.orderIsoPart.le_iff_le.mpr (SizedLifting.le_of_predLe
        (h.2 (SizedLifting.ofPart w) fun i ↦ SizedLifting.predLe_of_le
          (SizedLifting.orderIsoPart.le_iff_le.mp (hw i))))⟩
  have hcont := preservesDirectedLub_ifz_left y.toPart (SizedLifting.toPart ∘ u) hdir hlub_u
  refine ⟨fun i (z : SizedLifting.{0, 0} ℕ) ↦
      SizedLifting.predLe_of_le (SizedLifting.orderIsoPart.le_iff_le.mp ?_),
    fun g hg (z : SizedLifting.{0, 0} ℕ) ↦
      SizedLifting.predLe_of_le (SizedLifting.orderIsoPart.le_iff_le.mp ?_)⟩
  · exact (orderIsoPart_sizedLiftingKleisliHom_predIfzBranch (u i) y z).trans_le
      ((hcont.1 i z.toPart).trans_eq
        (orderIsoPart_sizedLiftingKleisliHom_predIfzBranch _ y z).symm)
  · have hz := preservesDirectedLub_kleisliExt_param
      (f := fun a ↦ ifzBranch a y.toPart)
      (fun n ↦ by
        cases n with
        | zero => exact DCPOHom.id.preservesDirectedLub
        | succ _ => exact (DCPOHom.const y.toPart).preservesDirectedLub)
      z.toPart (SizedLifting.toPart ∘ u) hdir hlub_u
    let gz : SizedLifting.{0, 0} ℕ := g.toFun z
    have hgz := hz.2 gz.toPart fun i ↦
      (orderIsoPart_sizedLiftingKleisliHom_predIfzBranch (u i) y z).symm.trans_le
        ((SizedLifting.orderIsoPart.monotone (SizedLifting.le_of_predLe (hg i z))).trans_eq
          (SizedLifting.orderIsoPart_apply gz))
    exact (orderIsoPart_sizedLiftingKleisliHom_predIfzBranch _ y z).trans_le
      (hgz.trans_eq (SizedLifting.orderIsoPart_apply gz).symm)

private noncomputable def predIfz_right_lub (x : SizedLifting.{0, 0} ℕ) (I : Type 0)
    (u : I → SizedLifting.{0, 0} ℕ) (hu : (PredDirected SizedLifting.predLe u).val) :
    (PredIsLub (sizedLiftingNatPredDCPO.exp sizedLiftingNatPredDCPO).le
      (fun i ↦ sizedLiftingKleisliHom.{0, 0, 0} (predIfzBranch x (u i)))
      (sizedLiftingKleisliHom.{0, 0, 0}
        (predIfzBranch x (sizedLiftingNatPredDCPO.dirSup I u hu)))).val := by
  have hdir : IsDirectedFamily (SizedLifting.toPart ∘ u) :=
    ⟨HProp.nonempty_trunc_iff.mp ⟨hu.1⟩, fun i j ↦
      let ⟨⟨k, hik, hjk⟩⟩ := HProp.nonempty_trunc_iff.mp ⟨hu.2 i j⟩
      ⟨k, SizedLifting.orderIsoPart.monotone (SizedLifting.le_of_predLe hik),
       SizedLifting.orderIsoPart.monotone (SizedLifting.le_of_predLe hjk)⟩⟩
  have hlub_u : IsLubFamily (SizedLifting.toPart ∘ u)
      (SizedLifting.toPart (sizedLiftingNatPredDCPO.dirSup I u hu)) := by
    have h := sizedLiftingNatPredDCPO.isLubDirSup I u hu
    exact ⟨fun i ↦ SizedLifting.orderIsoPart.monotone (SizedLifting.le_of_predLe (h.1 i)),
      fun w hw ↦ SizedLifting.orderIsoPart.le_iff_le.mpr (SizedLifting.le_of_predLe
        (h.2 (SizedLifting.ofPart w) fun i ↦ SizedLifting.predLe_of_le
          (SizedLifting.orderIsoPart.le_iff_le.mp (hw i))))⟩
  have hcont := preservesDirectedLub_ifz_right x.toPart (SizedLifting.toPart ∘ u) hdir hlub_u
  refine ⟨fun i (z : SizedLifting.{0, 0} ℕ) ↦
      SizedLifting.predLe_of_le (SizedLifting.orderIsoPart.le_iff_le.mp ?_),
    fun g hg (z : SizedLifting.{0, 0} ℕ) ↦
      SizedLifting.predLe_of_le (SizedLifting.orderIsoPart.le_iff_le.mp ?_)⟩
  · exact (orderIsoPart_sizedLiftingKleisliHom_predIfzBranch x (u i) z).trans_le
      ((hcont.1 i z.toPart).trans_eq
        (orderIsoPart_sizedLiftingKleisliHom_predIfzBranch x _ z).symm)
  · have hz := preservesDirectedLub_kleisliExt_param
      (f := fun b ↦ ifzBranch x.toPart b)
      (fun n ↦ by
        cases n with
        | zero => exact (DCPOHom.const x.toPart).preservesDirectedLub
        | succ _ => exact DCPOHom.id.preservesDirectedLub)
      z.toPart (SizedLifting.toPart ∘ u) hdir hlub_u
    let gz : SizedLifting.{0, 0} ℕ := g.toFun z
    have hgz := hz.2 gz.toPart fun i ↦
      (orderIsoPart_sizedLiftingKleisliHom_predIfzBranch x (u i) z).symm.trans_le
        ((SizedLifting.orderIsoPart.monotone (SizedLifting.le_of_predLe (hg i z))).trans_eq
          (SizedLifting.orderIsoPart_apply gz))
    exact (orderIsoPart_sizedLiftingKleisliHom_predIfzBranch x _ z).trans_le
      (hgz.trans_eq (SizedLifting.orderIsoPart_apply gz).symm)

/-- Predicative continuous conditional combinator `predIfzHom` in `PredicativeDCPOBot.{0, 1, 1}`. -/
noncomputable def predIfzHom :
    (predDenoteType (.arrow .base (.arrow .base (.arrow .base .base)))).carrier :=
  PredicativeDCPOBot.mk₂
    (D := sizedLiftingNatPredDCPO)
    (E := sizedLiftingNatPredDCPO)
    (F := sizedLiftingNatPredDCPO.expZeroOne sizedLiftingNatPredDCPO)
    (fun x y ↦ sizedLiftingKleisliHom.{0, 0, 0} (predIfzBranch x y))
    predIfz_left_lub predIfz_right_lub

@[simp]
theorem predIfzHom_apply (x y z : SizedLifting.{0, 0} ℕ) :
    (((predIfzHom.toFun x).toFun y).toFun z) =
      SizedLifting.kleisliExt (predIfzBranch x y) z := by
  rfl

/-- Direct structural interpretation of PCF terms in the predicative universe-tracked Scott model
`predDenoteType σ : PredicativeDCPOBot.{0, 1, 1}`. -/
@[expose] noncomputable def predDenote :
    ∀ {σ : SimpleType}, Term σ → (predDenoteType σ).carrier
  | _, .zero => SizedLifting.eta.{0, 0} 0
  | _, .succ => sizedLiftingMapHom.{0, 0, 0} Nat.succ
  | _, .pred => sizedLiftingMapHom.{0, 0, 0} Nat.pred
  | _, .ifz => predIfzHom
  | _, .k σ τ => PredicativeDCPOBot.kHom (predDenoteType σ) (predDenoteType τ)
  | _, .s σ τ ρ =>
    PredicativeDCPOBot.sHom (predDenoteType σ) (predDenoteType τ) (predDenoteType ρ)
  | _, .fix σ => PredicativeDCPOBot.leastFixedPointHom (predDenoteType σ)
  | _, .app f t => (predDenote f).toFun (predDenote t)

@[simp] theorem predDenote_zero : predDenote .zero = SizedLifting.eta.{0, 0} 0 := rfl
@[simp] theorem predDenote_succ :
    predDenote .succ = sizedLiftingMapHom.{0, 0, 0} Nat.succ := rfl
@[simp] theorem predDenote_pred :
    predDenote .pred = sizedLiftingMapHom.{0, 0, 0} Nat.pred := rfl
@[simp] theorem predDenote_ifz : predDenote .ifz = predIfzHom := rfl
@[simp] theorem predDenote_k (σ τ : SimpleType) :
    predDenote (.k σ τ) = PredicativeDCPOBot.kHom (predDenoteType σ) (predDenoteType τ) := rfl
@[simp] theorem predDenote_s (σ τ ρ : SimpleType) :
    predDenote (.s σ τ ρ) =
      PredicativeDCPOBot.sHom (predDenoteType σ) (predDenoteType τ) (predDenoteType ρ) := rfl
@[simp] theorem predDenote_fix (σ : SimpleType) :
    predDenote (.fix σ) = PredicativeDCPOBot.leastFixedPointHom (predDenoteType σ) := rfl
@[simp] theorem predDenote_app {σ τ : SimpleType} (f : Term (.arrow σ τ)) (t : Term σ) :
    predDenote (.app f t) = (predDenote f).toFun (predDenote t) := rfl

/-- In the predicative universe-tracked Scott model, `numeral n` denotes `SizedLifting.eta n`. -/
@[simp]
theorem predDenote_numeral (n : ℕ) : predDenote (numeral n) = SizedLifting.eta.{0, 0} n := by
  induction n with
  | zero => rw [numeral_zero, predDenote_zero]
  | succ n ih =>
    rw [numeral_succ, predDenote_app, ih, predDenote_succ]
    exact sizedLiftingMapHom_eta.{0, 0, 0} Nat.succ n

private def orderIsoToDCPOHom {A B : Type*} [DirectedComplete.{0} A] [DirectedComplete.{0} B]
    (e : A ≃o B) : DCPOHom.{0} A B :=
  DCPOHom.mkOfPreservesLub e <| preservesDirectedLub_def.mpr fun _ u _ x hx ↦ by
    have hx' := (isLubFamily_def u x).mp hx
    refine (isLubFamily_def _ _).mpr ⟨fun i ↦ e.monotone (hx'.1 i), fun y hy ↦ ?_⟩
    rw [← e.apply_symm_apply y]
    exact e.monotone (hx'.2 (e.symm y) fun i ↦
      e.le_iff_le.mp ((hy i).trans_eq (e.apply_symm_apply y).symm))

private def dcpoHomOrderIsoCongr {A A' B B' : Type*}
    [DirectedComplete.{0} A] [DirectedComplete.{0} A']
    [DirectedComplete.{0} B] [DirectedComplete.{0} B']
    (eA : A ≃o A') (eB : B ≃o B') : DCPOHom.{0} A B ≃o DCPOHom.{0} A' B' where
  toFun f := ((orderIsoToDCPOHom eB).comp f).comp (orderIsoToDCPOHom eA.symm)
  invFun g := ((orderIsoToDCPOHom eB.symm).comp g).comp (orderIsoToDCPOHom eA)
  left_inv f := by
    ext x; exact (congrArg (fun a ↦ eB.symm (eB (f a))) (eA.symm_apply_apply x)).trans
      (eB.symm_apply_apply (f x))
  right_inv g := by
    ext x'; exact (congrArg (fun a ↦ eB (eB.symm (g a))) (eA.apply_symm_apply x')).trans
      (eB.apply_symm_apply (g x'))
  map_rel_iff' {f₁ f₂} :=
    ⟨fun h x ↦ by
      have hx : eB (f₁ (eA.symm (eA x))) ≤ eB (f₂ (eA.symm (eA x))) := h (eA x)
      rw [eA.symm_apply_apply] at hx; exact eB.le_iff_le.mp hx,
     fun h x' ↦ eB.monotone (h (eA.symm x'))⟩

private noncomputable def predExpZeroOneOrderIso (D E : PredicativeDCPOBot.{0, 1, 1}) :
    (D.expZeroOne E).toPointedDCPO ≃o DCPOHom.{0} D.toPointedDCPO E.toPointedDCPO where
  toFun (f : PredContinuousHom D E) :=
    DCPOHom.mkOfPreservesLub (D := D.toPointedDCPO) (E := E.toPointedDCPO) f.toFun <|
      preservesDirectedLub_def.mpr fun I u hu x hx ↦ by
        rw [(dirSup_eq_of_isLub hu hx).symm]
        let hdir : (PredDirected D.le u).val :=
          ⟨(HProp.nonempty_trunc_iff.mpr hu.nonempty).some, fun i j ↦
            (HProp.nonempty_trunc_iff.mpr
              (let ⟨k, ⟨hik⟩, ⟨hjk⟩⟩ := hu.directed i j; ⟨⟨k, hik, hjk⟩⟩)).some⟩
        have hsup : DirectedComplete.dirSup (D := D.toPointedDCPO) u hu = D.dirSup I u hdir :=
          congrArg (D.dirSup I u) (Subsingleton.elim _ _)
        rw [hsup]; have hflub := f.preservesDirSup I u hdir
        exact (isLubFamily_def _ _).mpr
          ⟨fun i ↦ ⟨hflub.1 i⟩, fun y hy ↦ ⟨hflub.2 y fun i ↦ (hy i).some⟩⟩
  invFun g :=
    { toFun := g
      preservesDirSup := fun I u hu ↦ by
        have hu' : @IsDirectedFamily D.toPointedDCPO _ I u :=
          ⟨HProp.nonempty_trunc_iff.mp ⟨hu.1⟩, fun i j ↦
            let ⟨⟨k, hik, hjk⟩⟩ := HProp.nonempty_trunc_iff.mp ⟨hu.2 i j⟩
            ⟨k, ⟨hik⟩, ⟨hjk⟩⟩⟩
        have hsup : D.dirSup I u hu = DirectedComplete.dirSup (D := D.toPointedDCPO) u hu' :=
          congrArg (D.dirSup I u) (Subsingleton.elim hu _)
        rw [hsup]
        have hglub := (isLubFamily_def _ _).mp (g.isLub_map_dirSup u hu')
        exact ⟨fun i ↦ (hglub.1 i).some, fun y hy ↦ (hglub.2 y fun i ↦ ⟨hy i⟩).some⟩ }
  left_inv _ := PredContinuousHom.ext fun _ ↦ rfl
  right_inv _ := DCPOHom.ext fun _ ↦ rfl
  map_rel_iff' := ⟨fun h ↦ ⟨fun x ↦ (h x).some⟩, fun ⟨h⟩ x ↦ ⟨h x⟩⟩

private noncomputable def predBaseOrderIso :
    (predDenoteType .base).toPointedDCPO ≃o denoteType .base where
  toFun (x : SizedLifting.{0, 0} ℕ) := SizedLifting.orderIsoPart.{0, 0} x
  invFun (y : Part ℕ) := SizedLifting.orderIsoPart.{0, 0}.symm y
  left_inv (x : SizedLifting.{0, 0} ℕ) := SizedLifting.orderIsoPart.{0, 0}.symm_apply_apply x
  right_inv (y : Part ℕ) := SizedLifting.orderIsoPart.{0, 0}.apply_symm_apply y
  map_rel_iff' {x y} :=
    let x' : SizedLifting.{0, 0} ℕ := x
    let y' : SizedLifting.{0, 0} ℕ := y
    (SizedLifting.orderIsoPart.{0, 0}.map_rel_iff' (a := x') (b := y')).trans
      SizedLifting.nonempty_predLe_iff.symm

/-- Explicit order isomorphism at every PCF type `σ` between the forgetful pointed `0`-dcpo of
the universe-tracked predicative interpretation `predDenoteType σ` and `denoteType σ`. -/
noncomputable def predDenoteTypeOrderIso :
    (σ : SimpleType) → (predDenoteType σ).toPointedDCPO ≃o denoteType σ
  | .base => predBaseOrderIso
  | .arrow σ τ =>
    (predExpZeroOneOrderIso (predDenoteType σ) (predDenoteType τ)).trans
      (dcpoHomOrderIsoCongr (predDenoteTypeOrderIso σ) (predDenoteTypeOrderIso τ))

/-- At the base type, `predDenoteTypeOrderIso .base` acts as `SizedLifting.orderIsoPart`. -/
theorem predDenoteTypeOrderIso_base_apply (x : (predDenoteType .base).carrier) :
    predDenoteTypeOrderIso .base x = (SizedLifting.orderIsoPart.{0, 0} x : denoteType .base) := by
  rfl

private lemma predDenoteTypeOrderIso_base_symm_apply (y : denoteType .base) :
    (predDenoteTypeOrderIso .base).symm y = SizedLifting.ofPart.{0, 0} y := by
  rfl

private lemma predDenoteTypeOrderIso_arrow_apply {σ τ : SimpleType}
    (f : (predDenoteType (.arrow σ τ)).carrier) (x : denoteType σ) :
    predDenoteTypeOrderIso (.arrow σ τ) f x =
      predDenoteTypeOrderIso τ (f.toFun ((predDenoteTypeOrderIso σ).symm x)) := by
  rfl

private lemma predDenoteTypeOrderIso_arrow_symm_apply {σ τ : SimpleType}
    (g : denoteType (.arrow σ τ)) (x : (predDenoteType σ).carrier) :
    ((predDenoteTypeOrderIso (.arrow σ τ)).symm g).toFun x =
      (predDenoteTypeOrderIso τ).symm (g (predDenoteTypeOrderIso σ x)) := by
  rfl

private lemma predDenoteTypeOrderIso_map_bot (σ : SimpleType) :
    predDenoteTypeOrderIso σ (predDenoteType σ).bot = (⊥ : denoteType σ) := by
  let e := predDenoteTypeOrderIso σ
  let b : ((predDenoteType σ).toPointedDCPO).carrier := (predDenoteType σ).bot
  refine le_antisymm ?_ bot_le
  have hbot : b ≤ e.symm ⊥ := ⟨(predDenoteType σ).botLe (e.symm ⊥)⟩
  exact (e.monotone hbot).trans_eq (e.apply_symm_apply ⊥)

/-- Coherence of the direct structural predicative term interpretation `predDenote` with `denote`
across all PCF terms `t : Term σ`. -/
@[simp]
theorem predDenoteTypeOrderIso_predDenote {σ : SimpleType} (t : Term σ) :
    predDenoteTypeOrderIso σ (predDenote t) = denote t := by
  induction t with
  | zero => rfl
  | succ =>
    refine DFunLike.ext _ _ fun x ↦
      (predDenoteTypeOrderIso_arrow_apply (predDenote .succ) x).trans ?_
    let x' : Part ℕ := x
    exact (SizedLifting.toPart_kleisliExt
      (fun n ↦ SizedLifting.eta.{0, 0} (Nat.succ n)) (SizedLifting.ofPart.{0, 0} x')).trans
      ((congrArg (kleisliExt (Part.some ∘ Nat.succ)) (SizedLifting.toPart_ofPart x')).trans
        ((kleisliExt_some_comp Nat.succ x').trans (partMapHom_apply.{0, 0, 0} Nat.succ x').symm))
  | pred =>
    refine DFunLike.ext _ _ fun x ↦
      (predDenoteTypeOrderIso_arrow_apply (predDenote .pred) x).trans ?_
    let x' : Part ℕ := x
    exact (SizedLifting.toPart_kleisliExt
      (fun n ↦ SizedLifting.eta.{0, 0} (Nat.pred n)) (SizedLifting.ofPart.{0, 0} x')).trans
      ((congrArg (kleisliExt (Part.some ∘ Nat.pred)) (SizedLifting.toPart_ofPart x')).trans
        ((kleisliExt_some_comp Nat.pred x').trans (partMapHom_apply.{0, 0, 0} Nat.pred x').symm))
  | ifz =>
    refine DFunLike.ext _ _ fun x ↦ DFunLike.ext _ _ fun y ↦ DFunLike.ext _ _ fun z ↦ ?_
    refine (DFunLike.congr_fun (DFunLike.congr_fun
      (predDenoteTypeOrderIso_arrow_apply (predDenote .ifz) x) y) z).trans ?_
    refine (DFunLike.congr_fun (predDenoteTypeOrderIso_arrow_apply _ y) z).trans ?_
    refine (predDenoteTypeOrderIso_arrow_apply _ z).trans ?_
    let x' : Part ℕ := x
    let y' : Part ℕ := y
    let z' : Part ℕ := z
    let lx : SizedLifting.{0, 0} ℕ := SizedLifting.ofPart.{0, 0} x'
    let ly : SizedLifting.{0, 0} ℕ := SizedLifting.ofPart.{0, 0} y'
    let lz : SizedLifting.{0, 0} ℕ := SizedLifting.ofPart.{0, 0} z'
    exact (congrArg SizedLifting.toPart (predIfzHom_apply lx ly lz)).trans
      ((toPart_kleisliExt_predIfzBranch lx ly lz).trans
        (by rw [SizedLifting.toPart_ofPart, SizedLifting.toPart_ofPart,
          SizedLifting.toPart_ofPart]; rfl))
  | k α β =>
    refine DFunLike.ext _ _ fun x ↦ DFunLike.ext _ _ fun y ↦ ?_
    refine (DFunLike.congr_fun
      (predDenoteTypeOrderIso_arrow_apply (predDenote (.k α β)) x) y).trans ?_
    refine (predDenoteTypeOrderIso_arrow_apply _ y).trans ?_
    refine (congrArg (predDenoteTypeOrderIso α) (PredicativeDCPOBot.kHom_apply
      (predDenoteType α) (predDenoteType β) ((predDenoteTypeOrderIso α).symm x)
      ((predDenoteTypeOrderIso β).symm y))).trans ?_
    exact ((predDenoteTypeOrderIso α).apply_symm_apply x).trans (DCPOHom.kHom_apply x y).symm
  | s α β γ =>
    refine DFunLike.ext _ _ fun f ↦ DFunLike.ext _ _ fun g ↦ DFunLike.ext _ _ fun x ↦ ?_
    refine (DFunLike.congr_fun (DFunLike.congr_fun
      (predDenoteTypeOrderIso_arrow_apply (predDenote (.s α β γ)) f) g) x).trans ?_
    refine (DFunLike.congr_fun (predDenoteTypeOrderIso_arrow_apply _ g) x).trans ?_
    refine (predDenoteTypeOrderIso_arrow_apply _ x).trans ?_
    let x' : (predDenoteType α).carrier := (predDenoteTypeOrderIso α).symm x
    refine (congrArg (predDenoteTypeOrderIso γ) (PredicativeDCPOBot.sHom_apply
      (predDenoteType α) (predDenoteType β) (predDenoteType γ)
      ((predDenoteTypeOrderIso (.arrow α (.arrow β γ))).symm f)
      ((predDenoteTypeOrderIso (.arrow α β)).symm g) x')).trans ?_
    have hx : predDenoteTypeOrderIso α x' = x := (predDenoteTypeOrderIso α).apply_symm_apply x
    have hg : ((predDenoteTypeOrderIso (.arrow α β)).symm g).toFun x' =
        (predDenoteTypeOrderIso β).symm (g x) :=
      (predDenoteTypeOrderIso_arrow_symm_apply g x').trans
        (congrArg (fun a ↦ (predDenoteTypeOrderIso β).symm (g a)) hx)
    have hf1 : ((predDenoteTypeOrderIso (.arrow α (.arrow β γ))).symm f).toFun x' =
        (predDenoteTypeOrderIso (.arrow β γ)).symm (f x) :=
      (predDenoteTypeOrderIso_arrow_symm_apply f x').trans
        (congrArg (fun a ↦ (predDenoteTypeOrderIso (.arrow β γ)).symm (f a)) hx)
    have hf1' : PredContinuousHom.toFun (D := predDenoteType β) (E := predDenoteType γ)
        (((predDenoteTypeOrderIso (.arrow α (.arrow β γ))).symm f).toFun x')
        (((predDenoteTypeOrderIso (.arrow α β)).symm g).toFun x') =
        PredContinuousHom.toFun (D := predDenoteType β) (E := predDenoteType γ)
        ((predDenoteTypeOrderIso (.arrow β γ)).symm (f x))
        ((predDenoteTypeOrderIso β).symm (g x)) :=
      (congrArg (fun h : PredContinuousHom (predDenoteType β) (predDenoteType γ) ↦
        h.toFun (((predDenoteTypeOrderIso (.arrow α β)).symm g).toFun x')) hf1).trans
        (congrArg (((predDenoteTypeOrderIso (.arrow β γ)).symm (f x)).toFun) hg)
    have hf2 : (((predDenoteTypeOrderIso (.arrow α (.arrow β γ))).symm f).toFun x').toFun
        (((predDenoteTypeOrderIso (.arrow α β)).symm g).toFun x') =
        (predDenoteTypeOrderIso γ).symm (f x (g x)) :=
      hf1'.trans ((predDenoteTypeOrderIso_arrow_symm_apply (f x) _).trans
        (congrArg (fun b ↦ (predDenoteTypeOrderIso γ).symm (f x b))
          ((predDenoteTypeOrderIso β).apply_symm_apply (g x))))
    exact (congrArg (predDenoteTypeOrderIso γ) hf2).trans
      (((predDenoteTypeOrderIso γ).apply_symm_apply (f x (g x))).trans
        (DCPOHom.sHom_apply f g x).symm)
  | fix α =>
    refine DFunLike.ext _ _ fun f ↦
      (predDenoteTypeOrderIso_arrow_apply (predDenote (.fix α)) f).trans ?_
    let e := predDenoteTypeOrderIso α
    let F : ((predDenoteType α).exp (predDenoteType α)).carrier :=
      (predDenoteTypeOrderIso (.arrow α α)).symm f
    change e ((PredicativeDCPOBot.leastFixedPointHom (predDenoteType α)).toFun F) =
      leastFixedPointHom f
    have hiter : ∀ n : ℕ,
        e ((PredicativeDCPOBot.iterPredHom (predDenoteType α) n).toFun F) = (⇑f)^[n] ⊥ := by
      intro n
      induction n with
      | zero => exact predDenoteTypeOrderIso_map_bot α
      | succ n ih =>
        have hstep : e (((predDenoteType α).iterPredHom (n + 1)).toFun F) =
            e (PredContinuousHom.toFun (D := predDenoteType α) (E := predDenoteType α) F
              (((predDenoteType α).iterPredHom n).toFun F)) :=
          congrArg e (PredicativeDCPOBot.iterPredHom_succ (predDenoteType α) n F)
        have hsymm : PredContinuousHom.toFun (D := predDenoteType α) (E := predDenoteType α) F
            (((predDenoteType α).iterPredHom n).toFun F) =
            e.symm (f (e (((predDenoteType α).iterPredHom n).toFun F))) :=
          predDenoteTypeOrderIso_arrow_symm_apply f (((predDenoteType α).iterPredHom n).toFun F)
        exact hstep.trans ((congrArg e hsymm).trans ((e.apply_symm_apply _).trans
          ((congrArg f ih).trans (Function.iterate_succ_apply' (⇑f) n ⊥).symm)))
    let famP : ULift.{0} ℕ → ((predDenoteType α).toPointedDCPO).carrier :=
      fun n ↦ (PredicativeDCPOBot.iterPredHom (predDenoteType α) n.down).toFun F
    let hdirP := PredicativeDCPOBot.evalDirected
      (PredicativeDCPOBot.iterPredDirected (predDenoteType α)) F
    have hlubP_pred := (predDenoteType α).isLubDirSup (ULift.{0} ℕ) famP hdirP
    have hlubP : IsLubFamily famP
        ((PredicativeDCPOBot.leastFixedPointHom (predDenoteType α)).toFun F) :=
      ⟨fun n ↦ ⟨hlubP_pred.1 n⟩, fun y hy ↦ ⟨hlubP_pred.2 y fun n ↦ (hy n).some⟩⟩
    have hdir_famP : IsDirectedFamily famP :=
      ⟨⟨⟨0⟩⟩, fun i j ↦
        let ⟨⟨k, hik, hjk⟩⟩ := HProp.nonempty_trunc_iff.mp ⟨hdirP.2 i j⟩
        ⟨k, ⟨hik⟩, ⟨hjk⟩⟩⟩
    have hlub_map := (orderIsoToDCPOHom e).preservesDirectedLub famP hdir_famP hlubP
    have hfam_eq : (orderIsoToDCPOHom e ∘ famP) = fun n : ULift.{0} ℕ ↦ (⇑f)^[n.down] ⊥ :=
      funext fun n ↦ hiter n.down
    rw [hfam_eq] at hlub_map
    exact (dirSup_eq_of_isLub (isDirectedFamily_iterate_bot f) hlub_map).symm.trans
      (leastFixedPoint_apply f).symm
  | @app α β f u ihf ihu =>
    have happ : predDenoteTypeOrderIso β (predDenote (.app f u)) =
        predDenoteTypeOrderIso β (PredContinuousHom.toFun (D := predDenoteType α)
          (E := predDenoteType β) (predDenote f)
          ((predDenoteTypeOrderIso α).symm (predDenoteTypeOrderIso α (predDenote u)))) :=
      congrArg (fun a ↦ predDenoteTypeOrderIso β
        (PredContinuousHom.toFun (D := predDenoteType α) (E := predDenoteType β) (predDenote f) a))
        ((predDenoteTypeOrderIso α).symm_apply_apply (predDenote u)).symm
    exact happ.trans ((predDenoteTypeOrderIso_arrow_apply (predDenote f)
      (predDenoteTypeOrderIso α (predDenote u))).symm.trans
      ((DFunLike.congr_fun ihf _).trans (congrArg (denote f) ihu)))

/-- Two PCF terms have equal predicative denotations iff they have equal denotations in
`denoteType σ`. -/
theorem predDenote_eq_iff {σ : SimpleType} {s t : Term σ} :
    predDenote s = predDenote t ↔ denote s = denote t := by
  rw [← predDenoteTypeOrderIso_predDenote s, ← predDenoteTypeOrderIso_predDenote t]
  exact ((predDenoteTypeOrderIso σ).injective.eq_iff).symm

end PredicativeUniverseModel

/-! ### Soundness, non-converse, logical relations, and computational adequacy -/

section Soundness

private lemma denote_eq_of_smallStepPre {σ : SimpleType} {s t : Term σ}
    (p : SmallStepPre s t) : denote s = denote t := by
  induction p with
  | predZero =>
    rw [denote_app, denote_pred, denote_zero]
    change partMapHom.{0, 0, 0} Nat.pred (Part.some 0) = Part.some 0
    rw [partMapHom_apply, Part.map_some]; rfl
  | predSucc n =>
    rw [denote_app, denote_pred, denote_numeral, denote_numeral]
    change partMapHom.{0, 0, 0} Nat.pred (Part.some (n + 1)) = Part.some n
    rw [partMapHom_apply, Part.map_some]; rfl
  | ifzZero s t =>
    rw [denote_app, denote_app, denote_app, denote_ifz, denote_zero]
    exact ifzHom_some_zero (denote s) (denote t)
  | ifzSucc s t n =>
    rw [denote_app, denote_app, denote_app, denote_ifz, denote_numeral]
    exact ifzHom_some_succ (denote s) (denote t) n
  | kStep s t => rw [denote_app, denote_app, denote_k]; exact DCPOHom.kHom_apply _ _
  | sStep f g t =>
    rw [denote_app, denote_app, denote_app, denote_s, denote_app, denote_app]
    exact DCPOHom.sHom_apply (denote f) (denote g) (denote t)
  | fixStep f => rw [denote_app, denote_app, denote_fix]; exact (leastFixedPoint_isFixed _).symm
  | appLeft _ _ ih | succStep _ ih | predStep _ ih => rw [denote_app, denote_app, ih]
  | ifzStep _ _ _ ih => simp only [denote_app, ih]

/-- Single-step operational reduction preserves Scott denotations: if `s ↝ t`, then
`denote s = denote t`. -/
theorem denote_eq_of_smallStep {σ : SimpleType} {s t : Term σ} (h : SmallStep s t) :
    denote s = denote t :=
  let ⟨p⟩ := smallStep_iff.mp h; denote_eq_of_smallStepPre p

/-- Soundness of the Scott model with respect to multi-step operational semantics: if `s ↝* t`,
then `denote s = denote t`. -/
theorem soundness {σ : SimpleType} {s t : Term σ} (h : MultiStep s t) : denote s = denote t := by
  have hrt : Relation.ReflTransGen SmallStep s t := multiStep_iff.mp h; clear h
  induction hrt with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (denote_eq_of_smallStep hbc)

/-- Soundness of multi-step operational reduction in the predicative universe-tracked model. -/
theorem predDenote_soundness {σ : SimpleType} {s t : Term σ} (h : MultiStep s t) :
    predDenote s = predDenote t :=
  predDenote_eq_iff.mpr (soundness h)

/-- Counterexample to the transposed display `⟦k zero⟧ = ⟦k (succ (pred zero))⟧`: at every PCF
type `τ`, evaluating both morphisms at `⊥ : denoteType τ` yields `Part.some 0 ≠ Part.some 1`. -/
theorem denote_k_zero_ne_denote_k_succ_pred_zero (τ : SimpleType) :
    denote (.app (.k .base τ) .zero) ≠
      denote (.app (.k .base τ) (.app .succ (.app .pred .zero))) := by
  intro h
  have heval := DFunLike.congr_fun h (⊥ : denoteType τ)
  have hrhs1 : denote (.app .succ (.app .pred .zero)) = (Part.some 1 : denoteType .base) := by
    rw [denote_eq_of_smallStep (smallStep_succStep smallStep_predZero)]; exact denote_numeral 1
  have hlhs' : denote (.app (.k .base τ) .zero) (⊥ : denoteType τ) =
      (Part.some 0 : denoteType .base) := by
    rw [denote_app, denote_k, denote_zero]
    exact DCPOHom.kHom_apply (Part.some 0 : denoteType .base) (⊥ : denoteType τ)
  have hrhs' : denote (.app (.k .base τ) (.app .succ (.app .pred .zero))) (⊥ : denoteType τ) =
      (Part.some 1 : denoteType .base) := by
    rw [denote_app, denote_k, hrhs1]
    exact DCPOHom.kHom_apply (Part.some 1 : denoteType .base) (⊥ : denoteType τ)
  exact Nat.zero_ne_one (Part.some_injective (hlhs'.symm.trans (heval.trans hrhs') :
    (Part.some 0 : Part ℕ) = Part.some 1))

/-- Repaired semantic equality for the non-converse of soundness: at every PCF type `τ`,
`k zero` and `k (pred (succ zero))` have equal denotations in the Scott model. -/
theorem denote_k_zero_eq_denote_k_pred_succ_zero (τ : SimpleType) :
    denote (.app (.k .base τ) .zero) =
      denote (.app (.k .base τ) (.app .pred (.app .succ .zero))) := by
  have h0 : denote .zero = denote (.app .pred (.app .succ .zero)) :=
    (denote_eq_of_smallStep (smallStep_predSucc 0)).symm
  rw [denote_app, denote_app, h0]

/-- Soundness does not admit a converse: at every PCF type `τ`, `k zero` and
`k (pred (succ zero))` have equal denotations, yet neither multi-step reduces to the other. -/
theorem non_converse_of_soundness (τ : SimpleType) :
    denote (.app (.k .base τ) .zero) =
      denote (.app (.k .base τ) (.app .pred (.app .succ .zero))) ∧
    ¬ MultiStep (.app (.k .base τ) .zero)
        (.app (.k .base τ) (.app .pred (.app .succ .zero))) ∧
    ¬ MultiStep (.app (.k .base τ) (.app .pred (.app .succ .zero)))
        (.app (.k .base τ) .zero) :=
  ⟨denote_k_zero_eq_denote_k_pred_succ_zero τ,
   not_multiStep_k_zero_k_pred_succ_zero τ,
   not_multiStep_k_pred_succ_zero_k_zero τ⟩

end Soundness

section LogicalRelationAndAdequacy

/-- Logical relation `R_σ : Term σ → denoteType σ → Prop` used to prove computational adequacy of
the Scott model. -/
@[expose] def AdequacyRel : ∀ {σ : SimpleType}, Term σ → denoteType σ → Prop
  | .base, t, d => ∀ p : d.Dom, MultiStep t (numeral (d.get p))
  | .arrow τ _, s, f =>
    ∀ (u : Term τ) (d : denoteType τ), AdequacyRel u d → AdequacyRel (.app s u) (f d)

theorem adequacyRel_base_def (t : Term .base) (d : denoteType .base) :
    AdequacyRel t d = ∀ p : d.Dom, MultiStep t (numeral (d.get p)) := rfl
@[simp] theorem adequacyRel_base_iff (t : Term .base) (d : denoteType .base) :
    AdequacyRel t d ↔ ∀ p : d.Dom, MultiStep t (numeral (d.get p)) := Iff.rfl
theorem adequacyRel_arrow_def {τ ρ : SimpleType} (s : Term (.arrow τ ρ))
    (f : denoteType (.arrow τ ρ)) :
    AdequacyRel s f =
      ∀ (u : Term τ) (d : denoteType τ), AdequacyRel u d → AdequacyRel (.app s u) (f d) := rfl
@[simp] theorem adequacyRel_arrow_iff {τ ρ : SimpleType} (s : Term (.arrow τ ρ))
    (f : denoteType (.arrow τ ρ)) :
    AdequacyRel s f ↔
      ∀ (u : Term τ) (d : denoteType τ), AdequacyRel u d → AdequacyRel (.app s u) (f d) := Iff.rfl

/-- Backward closure of `AdequacyRel` under multi-step operational reduction: if `s ↝* t` and
`AdequacyRel t d`, then `AdequacyRel s d`. -/
theorem adequacyRel_of_multiStep {σ : SimpleType} {s t : Term σ} {d : denoteType σ}
    (hst : MultiStep s t) (ht : AdequacyRel t d) : AdequacyRel s d := by
  induction σ with
  | base => rw [adequacyRel_base_iff] at ht ⊢; exact fun p ↦ multiStep_trans hst (ht p)
  | arrow τ ρ _ ihρ =>
    rw [adequacyRel_arrow_iff] at ht ⊢
    exact fun u e hue ↦ ihρ (multiStep_app_left u hst) (ht u e hue)

/-- Adequacy relation for the constant `zero`. -/
theorem adequacyRel_zero : AdequacyRel .zero (denote .zero) := by
  rw [adequacyRel_base_iff, denote_zero]; exact fun _ ↦ multiStep_refl .zero

/-- Adequacy relation for the successor combinator `succ`. -/
theorem adequacyRel_succ : AdequacyRel .succ (denote .succ) := by
  rw [adequacyRel_arrow_iff]; intro u d hud
  let d' : Part ℕ := d; let dm : denoteType .base := Part.map Nat.succ d'
  have hmap : (denote .succ) d = dm := by
    rw [denote_succ]; exact partMapHom_apply.{0, 0, 0} Nat.succ d'
  rw [hmap, adequacyRel_base_iff]; intro p
  have hget : dm.get p = d.get p + 1 := Part.map_get Nat.succ d' p
  rw [hget, numeral_succ]; exact multiStep_succ ((adequacyRel_base_iff u d).mp hud p)

/-- Adequacy relation for the predecessor combinator `pred`. -/
theorem adequacyRel_pred : AdequacyRel .pred (denote .pred) := by
  rw [adequacyRel_arrow_iff]; intro u d hud
  let d' : Part ℕ := d; let dm : denoteType .base := Part.map Nat.pred d'
  have hmap : (denote .pred) d = dm := by
    rw [denote_pred]; exact partMapHom_apply.{0, 0, 0} Nat.pred d'
  rw [hmap, adequacyRel_base_iff]; intro p
  have hget : dm.get p = (d.get p).pred := Part.map_get Nat.pred d' p
  have hstep := multiStep_pred ((adequacyRel_base_iff u d).mp hud p)
  rw [hget]
  cases hn : d.get p with
  | zero => rw [hn, numeral_zero] at hstep; exact multiStep_tail hstep smallStep_predZero
  | succ m => rw [hn] at hstep; exact multiStep_tail hstep (smallStep_predSucc m)

/-- Adequacy relation for the conditional combinator `ifz`. -/
theorem adequacyRel_ifz : AdequacyRel .ifz (denote .ifz) := by
  rw [adequacyRel_arrow_iff]; intro s x hs
  rw [adequacyRel_arrow_iff]; intro t y ht
  rw [adequacyRel_arrow_iff]; intro r z hr
  let x' : Part ℕ := x; let y' : Part ℕ := y; let z' : Part ℕ := z
  let dk : denoteType .base := kleisliExt (ifzBranch x' y') z'
  have heval : (denote .ifz) x y z = dk := by rw [denote_ifz]; exact ifzHom_apply x' y' z'
  rw [heval, adequacyRel_base_iff]; intro p
  obtain ⟨qz, _⟩ := (kleisliExt_dom (ifzBranch x' y') z').mp p
  let n₀ : ℕ := z'.get qz
  have hz : z' = Part.some n₀ := Part.eq_some_iff.mpr (Part.get_mem qz)
  let db : denoteType .base := ifzBranch x' y' n₀
  have hd : dk = db := by
    change kleisliExt (ifzBranch x' y') z' = ifzBranch x' y' n₀; rw [hz, kleisliExt_apply_some]
  have hr_step : MultiStep (.app (.app (.app .ifz s) t) r)
      (.app (.app (.app .ifz s) t) (numeral n₀)) :=
    multiStep_ifz s t ((adequacyRel_base_iff r z).mp hr qz)
  suffices h_adeq : AdequacyRel (.app (.app (.app .ifz s) t) r) dk from
    (adequacyRel_base_iff _ _).mp h_adeq p
  rw [hd]
  cases hn : n₀ with
  | zero =>
    rw [hn, numeral_zero] at hr_step
    have hdb : db = x := by simp only [db, hn, ifzBranch_zero]; rfl
    rw [hdb]; exact adequacyRel_of_multiStep (multiStep_tail hr_step (smallStep_ifzZero s t)) hs
  | succ m =>
    rw [hn] at hr_step
    have hdb : db = y := by simp only [db, hn, ifzBranch_succ]; rfl
    rw [hdb]; exact adequacyRel_of_multiStep (multiStep_tail hr_step (smallStep_ifzSucc s t m)) ht

/-- Adequacy relation for the constant combinator `k σ τ`. -/
theorem adequacyRel_k (σ τ : SimpleType) : AdequacyRel (.k σ τ) (denote (.k σ τ)) := by
  rw [adequacyRel_arrow_iff]; intro s d hs
  rw [adequacyRel_arrow_iff]; intro t e _
  have heval : (denote (.k σ τ)) d e = d := by rw [denote_k]; exact DCPOHom.kHom_apply d e
  rw [heval]; exact adequacyRel_of_multiStep (multiStep_single (smallStep_kStep s t)) hs

/-- Adequacy relation for the substitution combinator `s σ τ ρ`. -/
theorem adequacyRel_s (σ τ ρ : SimpleType) : AdequacyRel (.s σ τ ρ) (denote (.s σ τ ρ)) := by
  rw [adequacyRel_arrow_iff]; intro f df hf
  rw [adequacyRel_arrow_iff]; intro g dg hg
  rw [adequacyRel_arrow_iff]; intro t dt ht
  have heval : (denote (.s σ τ ρ)) df dg dt = df dt (dg dt) := by
    rw [denote_s]; exact DCPOHom.sHom_apply df dg dt
  rw [heval]
  have hft := (adequacyRel_arrow_iff f df).mp hf t dt ht
  have hgt := (adequacyRel_arrow_iff g dg).mp hg t dt ht
  exact adequacyRel_of_multiStep (multiStep_single (smallStep_sStep f g t))
    ((adequacyRel_arrow_iff (.app f t) (df dt)).mp hft (.app g t) (dg dt) hgt)

/-- Every PCF term `t : Term σ` is logically related to the least element `⊥ : denoteType σ`. -/
theorem adequacyRel_bot (σ : SimpleType) (t : Term σ) : AdequacyRel t (⊥ : denoteType σ) := by
  induction σ with
  | base => rw [adequacyRel_base_iff]; exact fun p ↦ False.elim p
  | arrow τ ρ _ ihρ =>
    rw [adequacyRel_arrow_iff]; intro u d _
    have hbot : (⊥ : denoteType (.arrow τ ρ)) d = (⊥ : denoteType ρ) := DCPOHom.bot_apply d
    rw [hbot]; exact ihρ (.app t u)

/-- Closure of `AdequacyRel` under `Type 0`-indexed directed suprema: if `AdequacyRel t (d i)`
holds for every `i : I` in a directed family `d`, then `AdequacyRel t (dirSup d hd)`. -/
theorem adequacyRel_dirSup {σ : SimpleType} (t : Term σ) {I : Type}
    (d : I → denoteType σ) (hd : IsDirectedFamily d) (h : ∀ i : I, AdequacyRel t (d i)) :
    AdequacyRel t (DirectedComplete.dirSup d hd) := by
  induction σ with
  | base =>
    let d' : I → Part ℕ := d; have hd' : IsDirectedFamily d' := hd
    let dsup : denoteType .base := partDirSup d' hd'
    have hsup : DirectedComplete.dirSup d hd = dsup :=
      dirSup_eq_of_isLub hd (isLubFamily_partDirSup d' hd')
    rw [hsup, adequacyRel_base_iff]; intro p
    obtain ⟨j, pj⟩ := (partDirSup_dom d' hd').mp p
    have hget : dsup.get p = (d j).get pj := partDirSup_get d' hd' j pj p
    rw [hget]; exact (adequacyRel_base_iff t (d j)).mp (h j) pj
  | arrow τ ρ _ ihρ =>
    rw [adequacyRel_arrow_iff]; intro u x hux
    let d' : I → DCPOHom.{0} (denoteType τ) (denoteType ρ) := d
    have hd' : IsDirectedFamily d' := hd
    have heval : (DirectedComplete.dirSup d hd) x =
        DirectedComplete.dirSup (fun i : I ↦ d i x) (DCPOHom.isDirectedFamily_eval hd' x) :=
      DCPOHom.dirSup_apply d' hd' x
    rw [heval]
    exact ihρ (.app t u) (fun i ↦ d i x) (DCPOHom.isDirectedFamily_eval hd' x)
      fun i ↦ (adequacyRel_arrow_iff t (d i)).mp (h i) u x hux

/-- Adequacy relation for the fixed-point combinator `fix σ`. -/
theorem adequacyRel_fix (σ : SimpleType) : AdequacyRel (.fix σ) (denote (.fix σ)) := by
  rw [adequacyRel_arrow_iff]; intro t f htf
  let f' : DCPOHom.{0} (denoteType σ) (denoteType σ) := f
  have hfix : (denote (.fix σ)) f =
      DirectedComplete.dirSup (fun n : ULift.{0} ℕ ↦ (⇑f')^[n.down] ⊥)
        (isDirectedFamily_iterate_bot f') := by
    rw [denote_fix]; exact leastFixedPoint_apply f'
  rw [hfix]
  refine adequacyRel_dirSup (.app (.fix σ) t) (fun n : ULift.{0} ℕ ↦ (⇑f')^[n.down] ⊥)
    (isDirectedFamily_iterate_bot f') fun n ↦ ?_
  induction n.down with
  | zero => exact adequacyRel_bot σ (.app (.fix σ) t)
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact adequacyRel_of_multiStep (multiStep_single (smallStep_fixStep t))
      ((adequacyRel_arrow_iff t f).mp htf (.app (.fix σ) t) ((⇑f')^[m] ⊥) ih)

/-- Main Lemma (Fundamental Lemma of the logical relation): every PCF term `t : Term σ` is
logically related to its Scott denotation `denote t`. -/
theorem adequacyRel_denote {σ : SimpleType} (t : Term σ) : AdequacyRel t (denote t) := by
  induction t with
  | zero => exact adequacyRel_zero
  | succ => exact adequacyRel_succ
  | pred => exact adequacyRel_pred
  | ifz => exact adequacyRel_ifz
  | k σ τ => exact adequacyRel_k σ τ
  | s σ τ ρ => exact adequacyRel_s σ τ ρ
  | fix σ => exact adequacyRel_fix σ
  | app f u ihf ihu => rw [denote_app]; exact (adequacyRel_arrow_iff f (denote f)).mp ihf u _ ihu

/-- Computational adequacy of the Scott model: for every ground PCF term `t : Term .base` and
every witness `p : (denote t).Dom` that `denote t` is defined, `t` multi-step reduces to the
numeral `numeral ((denote t).get p)`. -/
theorem computational_adequacy (t : Term .base) (p : (denote t).Dom) :
    MultiStep t (numeral ((denote t).get p)) :=
  (adequacyRel_base_iff t (denote t)).mp (adequacyRel_denote t) p

/-- Equivalence of the definedness formulation and the numeral-equation formulation of
computational adequacy for an arbitrary ground PCF term `t : Term .base`. -/
theorem computational_adequacy_iff_forall_numeral (t : Term .base) :
    (∀ p : (denote t).Dom, MultiStep t (numeral ((denote t).get p))) ↔
      ∀ n : ℕ, denote t = denote (numeral n) → MultiStep t (numeral n) := by
  refine ⟨fun h n hn ↦ ?_, fun h p ↦ ?_⟩
  · have hsome : (denote t : Part ℕ) = Part.some n := by
      have hn' := hn; rw [denote_numeral] at hn'; exact hn'
    have p : (denote t).Dom := hsome ▸ trivial
    have hget : (denote t).get p = n := by simp only [hsome, Part.get_some]
    exact hget ▸ h p
  · have hsome : denote t = (Part.some ((denote t).get p) : denoteType .base) :=
      Part.eq_some_iff.mpr (Part.get_mem p)
    exact h ((denote t).get p) (hsome.trans (denote_numeral ((denote t).get p)).symm)

/-- Numeral-equation form of computational adequacy: if `denote t = denote (numeral n)`, then
`t` multi-step reduces to `numeral n`. -/
theorem computational_adequacy_numeral {t : Term .base} {n : ℕ}
    (h : denote t = denote (numeral n)) : MultiStep t (numeral n) :=
  (computational_adequacy_iff_forall_numeral t).mp (computational_adequacy t) n h

/-- Soundness and computational adequacy combined: `denote t = denote (numeral n)` iff
`MultiStep t (numeral n)`. -/
theorem denote_eq_numeral_iff_multiStep {t : Term .base} {n : ℕ} :
    denote t = denote (numeral n) ↔ MultiStep t (numeral n) :=
  ⟨computational_adequacy_numeral, soundness⟩

/-- Soundness and computational adequacy in terms of `Part.some n`. -/
theorem denote_eq_some_iff_multiStep {t : Term .base} {n : ℕ} :
    denote t = (Part.some n : denoteType .base) ↔ MultiStep t (numeral n) := by
  rw [← denote_numeral n]; exact denote_eq_numeral_iff_multiStep

/-- Soundness and computational adequacy in the predicative universe-tracked Scott model:
`predDenote t = SizedLifting.eta n` iff `MultiStep t (numeral n)`. -/
theorem predDenote_eq_eta_iff_multiStep {t : Term .base} {n : ℕ} :
    predDenote t = SizedLifting.eta.{0, 0} n ↔ MultiStep t (numeral n) := by
  rw [← predDenote_numeral n, predDenote_eq_iff]; exact denote_eq_numeral_iff_multiStep

/-- The denotation of the diverging term `diverge` (`fix succ`) is never defined. -/
theorem not_dom_denote_diverge : ¬ (denote diverge).Dom := fun p ↦
  not_multiStep_diverge_numeral ((denote diverge).get p) (computational_adequacy diverge p)

/-- In the Scott model, the diverging term `diverge` (`fix succ`) denotes the least element `⊥`. -/
@[simp]
theorem denote_diverge : denote diverge = (⊥ : denoteType .base) :=
  Part.eq_none_iff'.mpr not_dom_denote_diverge

end LogicalRelationAndAdequacy

/-! ### Using computational adequacy to compute and recursive addition -/

section SemanticTotalityAndAddition

/-- Semantic totality predicate on elements of `denoteType σ`: at `base`, an element is total if
it equals `denote (numeral n)` for some `n : ℕ`; at `arrow σ τ`, a morphism is total if it maps
total elements of `denoteType σ` to total elements of `denoteType τ`. -/
@[expose] def IsTotalFunctional : ∀ {σ : SimpleType}, denoteType σ → Prop
  | .base, d => ∃ n : ℕ, d = denote (numeral n)
  | .arrow σ _, f => ∀ d : denoteType σ, IsTotalFunctional d → IsTotalFunctional (f d)

theorem isTotalFunctional_base_def (d : denoteType .base) :
    IsTotalFunctional d = ∃ n : ℕ, d = denote (numeral n) := rfl
@[simp] theorem isTotalFunctional_base_iff (d : denoteType .base) :
    IsTotalFunctional d ↔ ∃ n : ℕ, d = denote (numeral n) := Iff.rfl
theorem isTotalFunctional_arrow_def {σ τ : SimpleType} (f : denoteType (.arrow σ τ)) :
    IsTotalFunctional f = ∀ d : denoteType σ, IsTotalFunctional d → IsTotalFunctional (f d) := rfl
@[simp] theorem isTotalFunctional_arrow_iff {σ τ : SimpleType} (f : denoteType (.arrow σ τ)) :
    IsTotalFunctional f ↔ ∀ d : denoteType σ, IsTotalFunctional d → IsTotalFunctional (f d) :=
  Iff.rfl

/-- Every PCF numeral denotes a total functional of ground type. -/
theorem isTotalFunctional_numeral (n : ℕ) : IsTotalFunctional (denote (numeral n)) :=
  ⟨n, rfl⟩

/-- Iterated right-associated arrow type `σ₁ ⇒ σ₂ ⇒ ⋯ ⇒ σₙ ⇒ τ`. -/
@[expose] def arrowList : List SimpleType → SimpleType → SimpleType
  | [], τ => τ
  | σ :: σs, τ => .arrow σ (arrowList σs τ)

@[simp] theorem arrowList_nil (τ : SimpleType) : arrowList [] τ = τ := rfl
@[simp] theorem arrowList_cons (σ : SimpleType) (σs : List SimpleType) (τ : SimpleType) :
    arrowList (σ :: σs) τ = .arrow σ (arrowList σs τ) := rfl

/-- Heterogeneous list of PCF argument terms typed according to a list of PCF types. -/
inductive TermList : List SimpleType → Type
  /-- Empty list of argument terms. -/
  | nil : TermList []
  /-- Prepend a term of type `σ` to a list of terms for `σs`. -/
  | cons {σ : SimpleType} {σs : List SimpleType} : Term σ → TermList σs → TermList (σ :: σs)

/-- Sequential application `s t₁ ⋯ tₙ` of `s : Term (arrowList σs τ)` to `ts : TermList σs`. -/
@[expose] def applyTerms {σs : List SimpleType} {τ : SimpleType} :
    Term (arrowList σs τ) → TermList σs → Term τ
  | s, .nil => s
  | s, .cons t ts => applyTerms (.app s t) ts

@[simp] theorem applyTerms_nil {τ : SimpleType} (s : Term (arrowList [] τ)) :
    applyTerms s .nil = s := rfl
@[simp] theorem applyTerms_cons {σ : SimpleType} {σs : List SimpleType} {τ : SimpleType}
    (s : Term (arrowList (σ :: σs) τ)) (t : Term σ) (ts : TermList σs) :
    applyTerms s (.cons t ts) = applyTerms (.app s t) ts := rfl

/-- Sequential semantic application `f ⟦t₁⟧ ⋯ ⟦tₙ⟧` of `f : denoteType (arrowList σs τ)` to the
denotations of `ts : TermList σs`. -/
@[expose] noncomputable def applyDenote :
    ∀ {σs : List SimpleType} {τ : SimpleType},
      denoteType (arrowList σs τ) → TermList σs → denoteType τ
  | [], _, f, .nil => f
  | σ :: σs', τ, f, .cons t ts =>
    applyDenote ((instFunLikeDenoteTypeArrow σ (arrowList σs' τ)).coe f (denote t)) ts

@[simp] theorem applyDenote_nil {τ : SimpleType} (f : denoteType (arrowList [] τ)) :
    applyDenote f .nil = f := rfl
@[simp] theorem applyDenote_cons {σ : SimpleType} {σs : List SimpleType} {τ : SimpleType}
    (f : denoteType (arrowList (σ :: σs) τ)) (t : Term σ) (ts : TermList σs) :
    applyDenote f (.cons t ts) =
      applyDenote ((instFunLikeDenoteTypeArrow σ (arrowList σs τ)).coe f (denote t)) ts := rfl

/-- Denotation commutes with iterated term application `applyTerms`. -/
@[simp]
theorem denote_applyTerms {σs : List SimpleType} {τ : SimpleType}
    (s : Term (arrowList σs τ)) (ts : TermList σs) :
    denote (applyTerms s ts) = applyDenote (denote s) ts := by
  induction ts with
  | nil => rfl
  | @cons σ σs' t ts ih =>
    let s' : Term (.arrow σ (arrowList σs' τ)) := s
    exact (ih (.app s' t)).trans (congrArg (fun x ↦ applyDenote x ts) (denote_app s' t))

/-- Predicate asserting that every argument term in `ts : TermList σs` has a total denotation. -/
@[expose] def AllTotalTerms : ∀ {σs : List SimpleType}, TermList σs → Prop
  | [], .nil => True
  | _ :: _, .cons t ts => IsTotalFunctional (denote t) ∧ AllTotalTerms ts

@[simp] theorem allTotalTerms_nil : AllTotalTerms .nil := trivial

@[simp]
theorem allTotalTerms_cons {σ : SimpleType} {σs : List SimpleType}
    (t : Term σ) (ts : TermList σs) :
    AllTotalTerms (.cons t ts) ↔ IsTotalFunctional (denote t) ∧ AllTotalTerms ts := Iff.rfl

/-- Applying a total functional to arguments with total denotations produces a total functional. -/
theorem isTotalFunctional_applyDenote {σs : List SimpleType} {τ : SimpleType}
    {f : denoteType (arrowList σs τ)} (hf : IsTotalFunctional f)
    {ts : TermList σs} (hts : AllTotalTerms ts) :
    IsTotalFunctional (applyDenote f ts) := by
  induction ts with
  | nil => exact hf
  | @cons σ σs' t ts ih =>
    rw [allTotalTerms_cons] at hts
    let f' : denoteType (.arrow σ (arrowList σs' τ)) := f
    exact ih ((isTotalFunctional_arrow_iff f').mp hf (denote t) hts.1) hts.2

/-- Using computational adequacy to compute: if `s : Term (arrowList σs .base)` denotes a total
functional, then for every list `ts : TermList σs` of argument terms with total denotations, there
exists a unique `m : ℕ` such that `applyDenote (denote s) ts = denote (numeral m)` and
`applyTerms s ts` multi-step reduces to `numeral m`. -/
theorem existsUnique_numeral_multiStep_of_isTotalFunctional {σs : List SimpleType}
    {s : Term (arrowList σs .base)} (hs : IsTotalFunctional (denote s))
    {ts : TermList σs} (hts : AllTotalTerms ts) :
    ∃! m : ℕ,
      applyDenote (denote s) ts = denote (numeral m) ∧
        MultiStep (applyTerms s ts) (numeral m) := by
  obtain ⟨m, hm⟩ := (isTotalFunctional_base_iff _).mp (isTotalFunctional_applyDenote hs hts)
  refine ⟨m, ⟨hm, computational_adequacy_numeral ((denote_applyTerms s ts).trans hm)⟩,
    fun k ⟨hk, _⟩ ↦ ?_⟩
  have hkm : (Part.some k : Part ℕ) = Part.some m := by
    have hkm' := hk.symm.trans hm; rw [denote_numeral, denote_numeral] at hkm'; exact hkm'
  exact Part.some_injective hkm

/-- Combinatory identity `I_σ := s k k : Term (σ ⇒ σ)`. -/
@[expose] def idTerm (σ : SimpleType) : Term (.arrow σ σ) :=
  .app (.app (.s σ (.arrow σ σ) σ) (.k σ (.arrow σ σ))) (.k σ σ)

theorem idTerm_def (σ : SimpleType) :
    idTerm σ = .app (.app (.s σ (.arrow σ σ) σ) (.k σ (.arrow σ σ))) (.k σ σ) := rfl

@[simp]
theorem denote_idTerm_apply {σ : SimpleType} (x : denoteType σ) : (denote (idTerm σ)) x = x := by
  rw [idTerm_def, denote_app, denote_app, denote_s, denote_k, denote_k]
  exact (DCPOHom.sHom_apply
    (DCPOHom.kHom (D := denoteType σ) (E := denoteType (.arrow σ σ)))
    (DCPOHom.kHom (D := denoteType σ) (E := denoteType σ)) x).trans
    (DCPOHom.kHom_apply x _)

private inductive CtxMem : SimpleType → List SimpleType → Type
  | here {σ : SimpleType} {Γ : List SimpleType} : CtxMem σ (σ :: Γ)
  | there {σ τ : SimpleType} {Γ : List SimpleType} : CtxMem σ Γ → CtxMem σ (τ :: Γ)

private inductive OpenTerm (Γ : List SimpleType) : SimpleType → Type
  | var {σ : SimpleType} : CtxMem σ Γ → OpenTerm Γ σ
  | const {σ : SimpleType} : Term σ → OpenTerm Γ σ
  | app {σ τ : SimpleType} : OpenTerm Γ (.arrow σ τ) → OpenTerm Γ σ → OpenTerm Γ τ

private def abstractVar {σ : SimpleType} {Γ : List SimpleType} :
    ∀ {τ : SimpleType}, OpenTerm (σ :: Γ) τ → OpenTerm Γ (.arrow σ τ)
  | _, .var .here => .const (idTerm σ)
  | τ, .var (.there v) => .app (.const (.k τ σ)) (.var v)
  | τ, .const c => .app (.const (.k τ σ)) (.const c)
  | τ, @OpenTerm.app _ α _ f x => .app (.app (.const (.s σ α τ)) (abstractVar f)) (abstractVar x)

private def closeTerm : ∀ {τ : SimpleType}, OpenTerm [] τ → Term τ
  | _, .var v => nomatch v
  | _, .const c => c
  | _, .app f x => .app (closeTerm f) (closeTerm x)

private inductive Env : List SimpleType → Type
  | nil : Env []
  | cons {σ : SimpleType} {Γ : List SimpleType} : denoteType σ → Env Γ → Env (σ :: Γ)

private noncomputable def lookupEnv :
    ∀ {σ : SimpleType} {Γ : List SimpleType}, CtxMem σ Γ → Env Γ → denoteType σ
  | _, _, .here, .cons d _ => d
  | _, _, .there v, .cons _ env => lookupEnv v env

private noncomputable def evalOpen {Γ : List SimpleType} :
    ∀ {τ : SimpleType}, OpenTerm Γ τ → Env Γ → denoteType τ
  | _, .var v, env => lookupEnv v env
  | _, .const c, _ => denote c
  | _, .app f x, env => (evalOpen f env) (evalOpen x env)

private lemma evalOpen_abstractVar {σ τ : SimpleType} {Γ : List SimpleType}
    (e : OpenTerm (σ :: Γ) τ) (env : Env Γ) (d : denoteType σ) :
    (evalOpen (abstractVar e) env) d = evalOpen e (.cons d env) := by
  induction e with
  | var v =>
    cases v with
    | here => exact denote_idTerm_apply d
    | there v =>
      change (denote (.k _ σ)) (lookupEnv v env) d = lookupEnv v env
      rw [denote_k]; exact DCPOHom.kHom_apply (lookupEnv v env) d
  | const c =>
    change (denote (.k _ σ)) (denote c) d = denote c; rw [denote_k]; exact DCPOHom.kHom_apply _ d
  | @app α β f x ihf ihx =>
    have hlhs : (evalOpen (abstractVar (.app f x)) env) d =
        (evalOpen (abstractVar f) env d) (evalOpen (abstractVar x) env d) := by
      change (denote (.s σ α β)) (evalOpen (abstractVar f) env) (evalOpen (abstractVar x) env) d =
        (evalOpen (abstractVar f) env d) (evalOpen (abstractVar x) env d)
      rw [denote_s]; exact DCPOHom.sHom_apply _ _ d
    rw [hlhs, ihf, ihx]; rfl

private lemma denote_closeTerm {τ : SimpleType} (e : OpenTerm [] τ) :
    denote (closeTerm e) = evalOpen e .nil := by
  induction e with
  | var v => nomatch v
  | const _ => rfl
  | @app _ _ f x ihf ihx =>
    change (denote (closeTerm f)) (denote (closeTerm x)) = (evalOpen f .nil) (evalOpen x .nil)
    rw [ihf, ihx]

private def addBody : OpenTerm [.base, .base, .arrow .base (.arrow .base .base)] .base :=
  .app (.app (.app (.const .ifz) (.var (.there .here))) (.app (.const .succ)
    (.app (.app (.var (.there (.there .here))) (.var (.there .here)))
      (.app (.const .pred) (.var .here))))) (.var .here)

/-- Closed combinatory PCF functional `addStep : (ι ⇒ ι ⇒ ι) ⇒ ι ⇒ ι ⇒ ι` obtained via SKI
bracket abstraction of `λ f x y. ifz x (succ (f x (pred y))) y`. -/
def addStep :
    Term (.arrow (.arrow .base (.arrow .base .base)) (.arrow .base (.arrow .base .base))) :=
  closeTerm (abstractVar (abstractVar (abstractVar addBody)))

/-- Recursive addition combinator `addTerm := fix addStep : ι ⇒ ι ⇒ ι` in combinatory PCF. -/
@[expose] def addTerm : Term (.arrow .base (.arrow .base .base)) :=
  .app (.fix (.arrow .base (.arrow .base .base))) addStep

theorem addTerm_def :
    addTerm = .app (.fix (.arrow .base (.arrow .base .base))) addStep := rfl

/-- Pointwise action of `denote addStep` in the Scott model. -/
theorem denote_addStep_apply (f : denoteType (.arrow .base (.arrow .base .base)))
    (x y : denoteType .base) :
    denote addStep f x y =
      ifzHom x (partMapHom.{0, 0, 0} Nat.succ (f x (partMapHom.{0, 0, 0} Nat.pred y))) y := by
  have hstep : denote addStep = evalOpen (abstractVar (abstractVar (abstractVar addBody))) .nil :=
    denote_closeTerm (abstractVar (abstractVar (abstractVar addBody)))
  rw [hstep, evalOpen_abstractVar, evalOpen_abstractVar, evalOpen_abstractVar]; rfl

/-- On total natural number inputs `Part.some x` and `Part.some y`, `denote addTerm` computes
`Part.some (x + y)`. -/
theorem denote_addTerm_some (x y : ℕ) :
    denote addTerm (Part.some x : denoteType .base) (Part.some y : denoteType .base) =
      (Part.some (x + y) : denoteType .base) := by
  have hfix : denote addTerm = (denote addStep) (denote addTerm) := by
    rw [addTerm_def, denote_app, denote_fix]; exact (leastFixedPoint_isFixed (denote addStep)).symm
  let dx : denoteType .base := Part.some x
  change denote addTerm dx (Part.some y : denoteType .base) = (Part.some (x + y) : denoteType .base)
  induction y with
  | zero =>
    let d0 : denoteType .base := Part.some 0
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun hfix dx) d0
    change denote addTerm dx d0 = (Part.some (x + 0) : denoteType .base)
    rw [h0, denote_addStep_apply]
    change ifzHom (Part.some x) _ (Part.some 0) = Part.some (x + 0)
    rw [ifzHom_some_zero, Nat.add_zero]
  | succ k ih =>
    let dk1 : denoteType .base := Part.some (k + 1)
    have hk := DFunLike.congr_fun (DFunLike.congr_fun hfix dx) dk1
    change denote addTerm dx dk1 = (Part.some (x + (k + 1)) : denoteType .base)
    rw [hk, denote_addStep_apply]
    change ifzHom (Part.some x)
        (partMapHom.{0, 0, 0} Nat.succ (denote addTerm dx (partMapHom.{0, 0, 0} Nat.pred dk1)))
        (Part.some (k + 1)) = Part.some (x + (k + 1))
    rw [ifzHom_some_succ, partMapHom_apply, Part.map_some]
    have hpred : (Part.some (Nat.pred (k + 1)) : denoteType .base) =
        (Part.some k : denoteType .base) := rfl
    change partMapHom.{0, 0, 0} Nat.succ
        (denote addTerm dx (Part.some (Nat.pred (k + 1)) : denoteType .base)) =
      Part.some (x + (k + 1))
    rw [hpred, ih, partMapHom_apply, Part.map_some, Nat.add_succ]

/-- The Scott denotation of `addTerm` is a total binary functional. -/
theorem isTotalFunctional_denote_addTerm : IsTotalFunctional (denote addTerm) := by
  rw [isTotalFunctional_arrow_iff]; intro dx hdx
  rw [isTotalFunctional_arrow_iff]; intro dy hdy
  obtain ⟨x, rfl⟩ := (isTotalFunctional_base_iff dx).mp hdx
  obtain ⟨y, rfl⟩ := (isTotalFunctional_base_iff dy).mp hdy
  refine ⟨x + y, ?_⟩
  rw [denote_numeral, denote_numeral, denote_numeral]; exact denote_addTerm_some x y

/-- Operational correctness of `addTerm` on all PCF numerals, deduced semantically from
`isTotalFunctional_denote_addTerm` and computational adequacy without counting reduction steps. -/
theorem multiStep_addTerm_numeral (x y : ℕ) :
    MultiStep (.app (.app addTerm (numeral x)) (numeral y)) (numeral (x + y)) := by
  let ts : TermList [.base, .base] := .cons (numeral x) (.cons (numeral y) .nil)
  have hts : AllTotalTerms ts := ⟨isTotalFunctional_numeral x, isTotalFunctional_numeral y, trivial⟩
  obtain ⟨m, ⟨hm_den, hm_step⟩, _⟩ :=
    existsUnique_numeral_multiStep_of_isTotalFunctional (σs := [.base, .base]) (s := addTerm)
      isTotalFunctional_denote_addTerm hts
  have hcalc : applyDenote (σs := [.base, .base]) (τ := .base) (denote addTerm) ts =
      (Part.some (x + y) : denoteType .base) := by
    have hap : applyDenote (σs := [.base, .base]) (τ := .base) (denote addTerm) ts =
        denote addTerm (denote (numeral x)) (denote (numeral y)) := rfl
    rw [hap, denote_numeral, denote_numeral]; exact denote_addTerm_some x y
  have hm_eq : m = x + y := Part.some_injective <| by
    have h := hm_den.symm.trans hcalc; rw [denote_numeral] at h; exact h
  have hterms : applyTerms (σs := [.base, .base]) (τ := .base) addTerm ts =
      .app (.app addTerm (numeral x)) (numeral y) := rfl
  rwa [hterms, hm_eq] at hm_step

/-- Concrete operational calculation `add 2 1 ↝* 3` in combinatory PCF. -/
theorem multiStep_addTerm_two_one :
    MultiStep (.app (.app addTerm (numeral 2)) (numeral 1)) (numeral 3) :=
  multiStep_addTerm_numeral 2 1

end SemanticTotalityAndAddition

end Papers.arxiv_1904_09810
