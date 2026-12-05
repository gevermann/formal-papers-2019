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

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Pairing
public import Papers.arxiv_1904_09810.PCFDecidableEq
public import Papers.arxiv_1904_09810.ScottModel

/-!
# Semi-Decidability of Ground PCF Definedness Propositions and Restricted Lifting

This module characterizes the propositions `(denote t).Dom` arising from ground-type PCF terms
`t : Term .base` in the Scott model and shows that they are semi-decidable. Combining soundness,
computational adequacy, the decomposition of multi-step reduction into $k$-step reduction
`StepClos SmallStep k`, and constructive decidability of equality on PCF terms via indexed W-types,
we prove:

1. An explicit type equivalence `PLift (denote t).Dom ≃ Σ n : ℕ, PLift (MultiStep t (numeral n))`
   together with propositional equivalences `(denote t).Dom ↔ ∃ n : ℕ, MultiStep t (numeral n)`
   and `(denote t).Dom ↔ ∃! n : ℕ, MultiStep t (numeral n)`.
2. The bounded-step characterization
   `(denote t).Dom ↔ ∃ n k : ℕ, StepClos SmallStep k t (numeral n)` (and its predicative
   counterpart `(predDenote t).dom.down ↔ ...`), paired with the constructive decision procedure
   `decidableStepClosNumeral` to produce `pcfSemiDecision t : SemiDecision (denote t).Dom`.
3. The subuniverse `OmegaSD` of semi-decidable propositions, the factorization
   `pcfDefinedOmegaSD : Term .base → OmegaSD` of `t ↦ (denote t).Dom`, and the restricted lifting
   `RestrictedLifting X` (`∑ P : Ω_sd, P → X`) through which ground PCF denotations factor via
   `denoteRestricted : Term .base → RestrictedLifting ℕ`.

## Main declarations

* `Papers.arxiv_1904_09810.multiStep_numeral_unique`,
  `Papers.arxiv_1904_09810.instSubsingletonSigmaMultiStepNumeral`,
  `Papers.arxiv_1904_09810.denoteDomEquivSigmaMultiStep`,
  `Papers.arxiv_1904_09810.denote_dom_iff_nonempty_sigma_multiStep`,
  `Papers.arxiv_1904_09810.denote_dom_iff_exists_multiStep`,
  `Papers.arxiv_1904_09810.denote_dom_iff_existsUnique_multiStep`: equivalence between semantic
  definedness `(denote t).Dom` and multi-step reduction to a numeral, both as a type equivalence on
  the untruncated Sigma type and at the level of propositional truncation.
* `Papers.arxiv_1904_09810.denote_dom_iff_exists_stepClos`,
  `Papers.arxiv_1904_09810.predDenote_dom_iff_exists_stepClos`: characterization of semantic
  definedness via $k$-step operational reduction in both the standard and universe-tracked
  predicative Scott models.
* `Papers.arxiv_1904_09810.SemiDecision`, `Papers.arxiv_1904_09810.IsSemiDecidable`,
  `Papers.arxiv_1904_09810.pcfOperationalSemiDecidable`,
  `Papers.arxiv_1904_09810.pcfSemiDecision`,
  `Papers.arxiv_1904_09810.isSemiDecidable_denote_dom`: constructive semi-decision procedures
  (over both multi-arity predicates on `Fin m → ℕ` and unary `ℕ → Bool` search sequences) and
  semi-decidability of all ground PCF definedness propositions.
* `Papers.arxiv_1904_09810.OmegaSD`, `Papers.arxiv_1904_09810.pcfDefinedOmegaSD`,
  `Papers.arxiv_1904_09810.comp_val_pcfDefinedOmegaSD`,
  `Papers.arxiv_1904_09810.RestrictedLifting`,
  `Papers.arxiv_1904_09810.RestrictedLifting.orderEmbeddingPart`,
  `Papers.arxiv_1904_09810.denoteRestricted`: the subuniverse `Ω_sd` of semi-decidable
  propositions, factorization of `t ↦ (denote t).Dom` through `Ω_sd`, the restricted lifting
  `L_sd(X)`, and factorization of ground PCF denotations through `RestrictedLifting ℕ`.

## Source correspondence

Corresponds to Section 8 (`arxiv.tex:1580-1721`) of Tom de Jong, *The Scott model of PCF in
univalent type theory* (`arXiv:1904.09810v4`):

* Definition 50 (`arxiv.tex:1589`) and Lemma 51 (`arxiv.tex:1605`):
  `denoteDomEquivSigmaMultiStep`, `denote_dom_iff_nonempty_sigma_multiStep`,
  `denote_dom_iff_exists_multiStep`, `denote_dom_iff_existsUnique_multiStep`.
* Lemma 52 (`arxiv.tex:1641`) and Theorem 53 (`arxiv.tex:1682`):
  `denote_dom_iff_exists_stepClos`, `predDenote_dom_iff_exists_stepClos`,
  `pcfOperationalSemiDecidable`, `pcfSemiDecision`, `isSemiDecidable_denote_dom`.
* Restricted lifting discussion following Theorem 53 (`arxiv.tex:1693-1721`):
  `SemiDecision`, `IsSemiDecidable`, `OmegaSD`, `pcfDefinedOmegaSD`, `comp_val_pcfDefinedOmegaSD`,
  `RestrictedLifting`, `RestrictedLifting.orderEmbeddingPart`, `denoteRestricted`.
-/

@[expose] public section

namespace Papers.arxiv_1904_09810

/-! ### Characterizing propositions arising from PCF terms of base type -/

section CharacterizingPropositions

/-- A ground-type PCF term `t : Term .base` can multi-step reduce to at most one numeral: if
`t ↝* numeral m` and `t ↝* numeral n`, then `m = n`. -/
theorem multiStep_numeral_unique {t : Term .base} {m n : ℕ}
    (hm : MultiStep t (numeral m)) (hn : MultiStep t (numeral n)) : m = n := by
  have hpart : (Part.some m : Part ℕ) = Part.some n := by
    have hm' : (denote t : Part ℕ) = Part.some m := (soundness hm).trans (denote_numeral m)
    have hn' : (denote t : Part ℕ) = Part.some n := (soundness hn).trans (denote_numeral n)
    exact hm'.symm.trans hn'
  exact Part.some_injective hpart

/-- Because numeral values of `t` are unique and `MultiStep` is proposition-valued, the untruncated
Sigma type `Σ n : ℕ, PLift (MultiStep t (numeral n))` is itself a subsingleton (proposition). -/
instance instSubsingletonSigmaMultiStepNumeral (t : Term .base) :
    Subsingleton (Σ n : ℕ, PLift (MultiStep t (numeral n))) :=
  ⟨fun ⟨m, ⟨hm⟩⟩ ⟨n, ⟨hn⟩⟩ ↦ by
    cases multiStep_numeral_unique hm hn
    rfl⟩

/-- Helper extracting `(denote t).Dom` from a multi-step reduction `t ↝* numeral n`. -/
theorem denote_dom_of_multiStep_numeral {t : Term .base} {n : ℕ}
    (h : MultiStep t (numeral n)) : (denote t).Dom := by
  have hsome : (denote t : Part ℕ) = Part.some n := (soundness h).trans (denote_numeral n)
  exact hsome ▸ trivial

/-- When `t ↝* numeral n`, the value `(denote t).get p` at any definedness witness `p` equals `n`.
-/
theorem denote_get_eq_of_multiStep_numeral {t : Term .base} {n : ℕ}
    (h : MultiStep t (numeral n)) (p : (denote t).Dom) : (denote t).get p = n := by
  have hsome : (denote t : Part ℕ) = Part.some n := (soundness h).trans (denote_numeral n)
  exact Part.get_eq_of_mem (Part.eq_some_iff.mp hsome) p

/-- Constructive type equivalence between lifted semantic definedness `PLift (denote t).Dom` and
the untruncated Sigma type `Σ n : ℕ, PLift (MultiStep t (numeral n))` for any ground PCF term
`t : Term .base`. -/
noncomputable def denoteDomEquivSigmaMultiStep (t : Term .base) :
    PLift (denote t).Dom ≃ Σ n : ℕ, PLift (MultiStep t (numeral n)) where
  toFun p := ⟨(denote t).get p.down, ⟨computational_adequacy t p.down⟩⟩
  invFun q := ⟨denote_dom_of_multiStep_numeral q.2.down⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem denoteDomEquivSigmaMultiStep_apply_fst (t : Term .base) (p : PLift (denote t).Dom) :
    (denoteDomEquivSigmaMultiStep t p).1 = (denote t).get p.down :=
  rfl

/-- Logical equivalence between semantic definedness `(denote t).Dom` and the propositional
truncation `Nonempty (Σ n : ℕ, PLift (MultiStep t (numeral n)))` (`‖∑_{n : ℕ} t ↝* numeral n‖`). -/
theorem denote_dom_iff_nonempty_sigma_multiStep (t : Term .base) :
    (denote t).Dom ↔ Nonempty (Σ n : ℕ, PLift (MultiStep t (numeral n))) :=
  ⟨fun p ↦ ⟨denoteDomEquivSigmaMultiStep t ⟨p⟩⟩,
   fun ⟨q⟩ ↦ ((denoteDomEquivSigmaMultiStep t).symm q).down⟩

/-- Logical equivalence between semantic definedness `(denote t).Dom` and existence of a numeral to
which `t` multi-step reduces. -/
theorem denote_dom_iff_exists_multiStep (t : Term .base) :
    (denote t).Dom ↔ ∃ n : ℕ, MultiStep t (numeral n) :=
  (denote_dom_iff_nonempty_sigma_multiStep t).trans
    ⟨fun ⟨⟨n, ⟨h⟩⟩⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨⟨n, ⟨h⟩⟩⟩⟩

/-- Semantic definedness `(denote t).Dom` holds if and only if there exists a unique natural number
`n` such that `t` multi-step reduces to `numeral n`. -/
theorem denote_dom_iff_existsUnique_multiStep (t : Term .base) :
    (denote t).Dom ↔ ∃! n : ℕ, MultiStep t (numeral n) :=
  ⟨fun p ↦ by
    obtain ⟨n, hn⟩ := (denote_dom_iff_exists_multiStep t).mp p
    exact ⟨n, hn, fun m hm ↦ multiStep_numeral_unique hm hn⟩,
   fun ⟨n, hn, _⟩ ↦ (denote_dom_iff_exists_multiStep t).mpr ⟨n, hn⟩⟩

/-- Bounded-step characterization of PCF definedness propositions: `(denote t).Dom` holds if and
only if `t` reduces to `numeral n` in `k` small steps for some `n k : ℕ`. -/
theorem denote_dom_iff_exists_stepClos (t : Term .base) :
    (denote t).Dom ↔ ∃ n k : ℕ, StepClos SmallStep k t (numeral n) :=
  (denote_dom_iff_exists_multiStep t).trans
    (exists_congr fun _ ↦ multiStep_iff_exists_stepClos)

/-- Applying `SizedLifting.toPart` to the predicative ground denotation `predDenote t` recovers
`denote t`. -/
theorem toPart_predDenote (t : Term .base) :
    SizedLifting.toPart (predDenote t) = (denote t : Part ℕ) := by
  have h := predDenoteTypeOrderIso_predDenote t
  rw [predDenoteTypeOrderIso_base_apply] at h
  exact h

/-- Definedness in the universe-tracked predicative Scott model `predDenoteType .base` coincides
with `(denote t).Dom`. -/
theorem predDenote_dom_iff_denote_dom (t : Term .base) :
    (predDenote t : SizedLifting.{0, 0} ℕ).dom.down ↔ (denote t).Dom := by
  have hdom : (predDenote t : SizedLifting.{0, 0} ℕ).dom.down =
      (SizedLifting.toPart (predDenote t)).Dom := rfl
  rw [hdom, toPart_predDenote]

/-- Bounded-step characterization of definedness propositions in the predicative universe-tracked
Scott model `predDenoteType .base`. -/
theorem predDenote_dom_iff_exists_stepClos (t : Term .base) :
    (predDenote t : SizedLifting.{0, 0} ℕ).dom.down ↔
      ∃ n k : ℕ, StepClos SmallStep k t (numeral n) :=
  (predDenote_dom_iff_denote_dom t).trans (denote_dom_iff_exists_stepClos t)

end CharacterizingPropositions

/-! ### Semi-decidable propositions and ground PCF definedness -/

section SemiDecidablePropositions

/-- Constructive semi-decision datum for a proposition `Q`: an arity `arity : ℕ`, a predicate
`pred : (Fin arity → ℕ) → Prop` equipped with an explicit decision procedure `decidablePred`, and a
proof that `Q` holds if and only if `pred v` holds for some tuple `v : Fin arity → ℕ`. -/
structure SemiDecision (Q : Prop) : Type where
  /-- Number of existential natural-number quantifiers. -/
  arity : ℕ
  /-- Underlying decidable relation on `arity`-tuples of natural numbers. -/
  pred : (Fin arity → ℕ) → Prop
  /-- Constructive decision procedure for `pred`. -/
  decidablePred : DecidablePred pred
  /-- Logical equivalence between `Q` and `∃ v : Fin arity → ℕ, pred v`. -/
  iff_exists : Q ↔ ∃ v : Fin arity → ℕ, pred v

/-- Computable Boolean test `decideTuple v : Bool` associated to a `SemiDecision`. -/
def SemiDecision.decideTuple {Q : Prop} (w : SemiDecision Q)
    (v : Fin w.arity → ℕ) : Bool :=
  @decide (w.pred v) (w.decidablePred v)

@[simp]
theorem SemiDecision.decideTuple_eq_true_iff {Q : Prop} (w : SemiDecision Q)
    (v : Fin w.arity → ℕ) : w.decideTuple v = true ↔ w.pred v :=
  @decide_eq_true_iff (w.pred v) (w.decidablePred v)

/-- Reformulation of `w.iff_exists` in terms of the computable Boolean test `w.decideTuple`. -/
theorem SemiDecision.iff_exists_decideTuple {Q : Prop} (w : SemiDecision Q) :
    Q ↔ ∃ v : Fin w.arity → ℕ, w.decideTuple v = true :=
  w.iff_exists.trans (exists_congr fun v ↦ (w.decideTuple_eq_true_iff v).symm)

/-- Transport a `SemiDecision` across a logical equivalence `P ↔ Q`. -/
def SemiDecision.ofIff {P Q : Prop} (h : P ↔ Q)
    (w : SemiDecision P) : SemiDecision Q where
  arity := w.arity
  pred := w.pred
  decidablePred := w.decidablePred
  iff_exists := h.symm.trans w.iff_exists

/-- Every decidable proposition admits a `0`-ary `SemiDecision`. -/
def SemiDecision.ofDecidable (Q : Prop) [Decidable Q] : SemiDecision Q where
  arity := 0
  pred _ := Q
  decidablePred _ := inferInstance
  iff_exists := ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Surjective computable decoding of natural numbers into `m`-tuples `Fin m → ℕ`. -/
def natTupleDecode : ∀ m : ℕ, ℕ → (Fin m → ℕ)
  | 0, _ => Fin.elim0
  | m + 1, n => Fin.cons (Nat.unpair n).1 (natTupleDecode m (Nat.unpair n).2)

/-- Computable encoding of `m`-tuples `Fin m → ℕ` as natural numbers, right-inverse to
`natTupleDecode m`. -/
def natTupleEncode : ∀ m : ℕ, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, v => Nat.pair (v 0) (natTupleEncode m (Fin.tail v))

/-- `natTupleDecode m` is a left inverse to `natTupleEncode m` for every arity `m : ℕ`. -/
@[simp]
theorem natTupleDecode_natTupleEncode :
    ∀ (m : ℕ) (v : Fin m → ℕ), natTupleDecode m (natTupleEncode m v) = v
  | 0, _ => funext fun i ↦ Fin.elim0 i
  | m + 1, v => by
    change Fin.cons (Nat.unpair (Nat.pair (v 0) (natTupleEncode m (Fin.tail v)))).1
        (natTupleDecode m (Nat.unpair (Nat.pair (v 0) (natTupleEncode m (Fin.tail v)))).2) = v
    rw [Nat.unpair_pair, natTupleDecode_natTupleEncode m (Fin.tail v), Fin.cons_self_tail]

/-- Flatten a multi-arity `SemiDecision Q` into a computable unary search sequence
`ℕ → Bool`. -/
def SemiDecision.toBoolSeq {Q : Prop} (w : SemiDecision Q) (n : ℕ) : Bool :=
  w.decideTuple (natTupleDecode w.arity n)

/-- `Q` holds if and only if the flattened unary search sequence `w.toBoolSeq` hits `true`. -/
theorem SemiDecision.iff_exists_toBoolSeq {Q : Prop} (w : SemiDecision Q) :
    Q ↔ ∃ n : ℕ, w.toBoolSeq n = true := by
  refine w.iff_exists_decideTuple.trans ⟨fun ⟨v, hv⟩ ↦ ⟨natTupleEncode w.arity v, ?_⟩,
    fun ⟨n, hn⟩ ↦ ⟨natTupleDecode w.arity n, hn⟩⟩
  change w.decideTuple (natTupleDecode w.arity (natTupleEncode w.arity v)) = true
  rwa [natTupleDecode_natTupleEncode]

/-- Construct a `1`-ary `SemiDecision` from a unary Boolean search sequence `f : ℕ → Bool`. -/
def SemiDecision.ofBoolSeq {Q : Prop} (f : ℕ → Bool)
    (hf : Q ↔ ∃ n : ℕ, f n = true) : SemiDecision Q where
  arity := 1
  pred v := f (v 0) = true
  decidablePred _ := inferInstance
  iff_exists := hf.trans ⟨fun ⟨n, hn⟩ ↦ ⟨fun _ ↦ n, hn⟩, fun ⟨v, hv⟩ ↦ ⟨v 0, hv⟩⟩

/-- Purely constructive, choice-free `SemiDecision` for operational numeral convergence
`∃ n : ℕ, MultiStep t (numeral n)` of any ground PCF term `t : Term .base`, testing `(n, k)` via
`decidableStepClosNumeral k t n`. -/
def pcfOperationalSemiDecidable (t : Term .base) :
    SemiDecision (∃ n : ℕ, MultiStep t (numeral n)) where
  arity := 2
  pred v := StepClos SmallStep (v 1) t (numeral (v 0))
  decidablePred v := decidableStepClosNumeral (v 1) t (v 0)
  iff_exists :=
    (exists_congr fun _ ↦ multiStep_iff_exists_stepClos).trans
      ⟨fun ⟨n, k, h⟩ ↦ ⟨Fin.cons n (fun _ ↦ k), h⟩, fun ⟨v, h⟩ ↦ ⟨v 0, v 1, h⟩⟩

/-- Constructive semi-decision procedure for the Scott-model definedness proposition
`(denote t).Dom` of any ground PCF term `t : Term .base`, combining
`denote_dom_iff_exists_stepClos` with the computable decision procedure `decidableStepClosNumeral`.
-/
def pcfSemiDecision (t : Term .base) : SemiDecision (denote t).Dom :=
  SemiDecision.ofIff (denote_dom_iff_exists_multiStep t).symm
    (pcfOperationalSemiDecidable t)

@[simp]
theorem pcfSemiDecision_arity (t : Term .base) :
    (pcfSemiDecision t).arity = 2 :=
  rfl

@[simp]
theorem pcfSemiDecision_pred (t : Term .base) (v : Fin 2 → ℕ) :
    (pcfSemiDecision t).pred v ↔
      StepClos SmallStep (v 1) t (numeral (v 0)) :=
  Iff.rfl

/-- Propositional semi-decidability predicate: `Q : Prop` is semi-decidable if it admits a
`SemiDecision`, i.e., `Q ↔ ∃ v : Fin m → ℕ, P v` for some `m : ℕ` and decidable predicate `P` on
`Fin m → ℕ`. -/
def IsSemiDecidable (Q : Prop) : Prop :=
  Nonempty (SemiDecision Q)

theorem isSemiDecidable_def (Q : Prop) :
    IsSemiDecidable Q = Nonempty (SemiDecision Q) :=
  rfl

/-- Unfolding equivalence matching the multi-arity existential definition of semi-decidable
propositions. -/
theorem isSemiDecidable_iff (Q : Prop) :
    IsSemiDecidable Q ↔
      ∃ (m : ℕ) (P : (Fin m → ℕ) → Prop),
        Nonempty (DecidablePred P) ∧ (Q ↔ ∃ v : Fin m → ℕ, P v) :=
  ⟨fun ⟨w⟩ ↦ ⟨w.arity, w.pred, ⟨w.decidablePred⟩, w.iff_exists⟩,
   fun ⟨m, P, ⟨hdec⟩, hiff⟩ ↦ ⟨⟨m, P, hdec, hiff⟩⟩⟩

/-- Equivalence between `IsSemiDecidable Q` and existence of a unary Boolean search sequence
`f : ℕ → Bool` with `Q ↔ ∃ n : ℕ, f n = true`. -/
theorem isSemiDecidable_iff_exists_boolSeq (Q : Prop) :
    IsSemiDecidable Q ↔ ∃ f : ℕ → Bool, Q ↔ ∃ n : ℕ, f n = true :=
  ⟨fun ⟨w⟩ ↦ ⟨w.toBoolSeq, w.iff_exists_toBoolSeq⟩,
   fun ⟨f, hf⟩ ↦ ⟨SemiDecision.ofBoolSeq f hf⟩⟩

/-- `True` is constructively semi-decidable. -/
theorem isSemiDecidable_true : IsSemiDecidable True :=
  ⟨SemiDecision.ofDecidable True⟩

/-- `False` is constructively semi-decidable. -/
theorem isSemiDecidable_false : IsSemiDecidable False :=
  ⟨SemiDecision.ofDecidable False⟩

/-- All propositions `(denote t).Dom` arising from PCF terms `t : Term .base` of ground type are
semi-decidable, witnessed by `(denote t).Dom ↔ ∃ n k : ℕ, StepClos SmallStep k t (numeral n)` and
`decidableStepClosNumeral`. -/
theorem isSemiDecidable_denote_dom (t : Term .base) : IsSemiDecidable (denote t).Dom :=
  ⟨pcfSemiDecision t⟩

end SemiDecidablePropositions

/-! ### The subuniverse `Ω_sd` and the restricted lifting `L_sd(X)` -/

section RestrictedLifting

universe u

/-- The subuniverse `Ω_sd` of semi-decidable propositions `{ Q : Prop // IsSemiDecidable Q }`. -/
def OmegaSD : Type :=
  { Q : Prop // IsSemiDecidable Q }

/-- Extensionality for elements of `Ω_sd`. -/
@[ext]
theorem OmegaSD.ext {P Q : OmegaSD} (h : P.1 ↔ Q.1) : P = Q :=
  Subtype.ext (propext h)

/-- Truth `⊤` as an element of `Ω_sd`. -/
def OmegaSD.true : OmegaSD :=
  ⟨True, isSemiDecidable_true⟩

/-- Falsity `⊥` as an element of `Ω_sd`. -/
def OmegaSD.false : OmegaSD :=
  ⟨False, isSemiDecidable_false⟩

@[simp] theorem OmegaSD.true_val : OmegaSD.true.1 = True := rfl
@[simp] theorem OmegaSD.false_val : OmegaSD.false.1 = False := rfl

/-- Factorization of `t ↦ (denote t).Dom` through the subuniverse `Ω_sd` of semi-decidable
propositions. -/
def pcfDefinedOmegaSD (t : Term .base) : OmegaSD :=
  ⟨(denote t).Dom, isSemiDecidable_denote_dom t⟩

@[simp]
theorem pcfDefinedOmegaSD_val (t : Term .base) :
    (pcfDefinedOmegaSD t).1 = (denote t).Dom :=
  rfl

/-- Composing `pcfDefinedOmegaSD : Term .base → OmegaSD` with the forgetful inclusion
`Subtype.val : OmegaSD → Prop` recovers `fun t ↦ (denote t).Dom`. -/
theorem comp_val_pcfDefinedOmegaSD :
    Subtype.val ∘ pcfDefinedOmegaSD = fun t : Term .base ↦ (denote t).Dom :=
  rfl

/-- The restricted lifting `L_sd(X) := ∑ P : Ω_sd, (P → X)` whose definedness propositions lie in
`Ω_sd`. -/
structure RestrictedLifting (X : Type u) : Type u where
  /-- The semi-decidable definedness proposition in `Ω_sd`. -/
  dom : OmegaSD
  /-- Partial value map defined on proofs of `dom.1`. -/
  get : dom.1 → X

namespace RestrictedLifting

variable {X : Type u}

/-- Extensionality for `RestrictedLifting X` without transport: two restricted partial elements are
equal iff their domains are logically equivalent and their values agree whenever defined. -/
@[ext]
theorem ext {l m : RestrictedLifting X} (hdom : l.dom.1 ↔ m.dom.1)
    (hget : ∀ (hl : l.dom.1) (hm : m.dom.1), l.get hl = m.get hm) : l = m := by
  rcases l with ⟨P, f⟩
  rcases m with ⟨Q, g⟩
  have hPQ : P = Q := OmegaSD.ext hdom
  subst hPQ
  exact congrArg (RestrictedLifting.mk P) (funext fun p ↦ hget p p)

/-- Forgetful inclusion from `RestrictedLifting X` into the full lifting `Part X`. -/
def toPart (l : RestrictedLifting X) : Part X where
  Dom := l.dom.1
  get := l.get

@[simp]
theorem toPart_dom (l : RestrictedLifting X) : (toPart l).Dom = l.dom.1 :=
  rfl

@[simp]
theorem toPart_get (l : RestrictedLifting X) (h : l.dom.1) : (toPart l).get h = l.get h :=
  rfl

/-- The inclusion `toPart : RestrictedLifting X → Part X` is injective. -/
theorem toPart_injective : Function.Injective (toPart (X := X)) := by
  intro l m h
  refine ext ?_ fun hl hm ↦ ?_
  · change (toPart l).Dom ↔ (toPart m).Dom
    rw [h]
  · have hl' : (toPart l).Dom := hl
    have hm' : (toPart m).Dom := hm
    have hmem : (toPart l).get hl' ∈ toPart m := h ▸ Part.get_mem (o := toPart l) hl'
    exact (Part.get_eq_of_mem hmem hm').symm

/-- Unit embedding `η : X → RestrictedLifting X` with semi-decidable domain `OmegaSD.true`. -/
def eta (x : X) : RestrictedLifting X where
  dom := OmegaSD.true
  get _ := x

@[simp]
theorem eta_dom (x : X) : (eta x).dom = OmegaSD.true :=
  rfl

@[simp]
theorem toPart_eta (x : X) : toPart (eta x) = Part.some x :=
  rfl

/-- Undefined element `⊥ : RestrictedLifting X` with semi-decidable domain `OmegaSD.false`. -/
def bot : RestrictedLifting X where
  dom := OmegaSD.false
  get := False.elim

/-- Partial order on `RestrictedLifting X` (`l ≤ m ↔ (l.dom.1 → l = m)`). -/
instance instPartialOrder : PartialOrder (RestrictedLifting X) where
  le l m := l.dom.1 → l = m
  le_refl _ _ := rfl
  le_trans _ _ _ hlm hmn hl :=
    let heq := hlm hl
    heq.trans (hmn (heq ▸ hl))
  le_antisymm _ _ hlm hml :=
    ext ⟨fun hl ↦ hlm hl ▸ hl, fun hm ↦ hml hm ▸ hm⟩ fun hl _ ↦ by
      cases hlm hl
      rfl

theorem le_def {l m : RestrictedLifting X} : l ≤ m ↔ (l.dom.1 → l = m) :=
  Iff.rfl

/-- `RestrictedLifting.bot` is the least element of `RestrictedLifting X`. -/
instance instOrderBot : OrderBot (RestrictedLifting X) where
  bot := bot
  bot_le _ h := h.elim

@[simp] theorem bot_eq : (bot : RestrictedLifting X) = ⊥ := rfl
@[simp] theorem bot_dom : (⊥ : RestrictedLifting X).dom = OmegaSD.false := rfl
@[simp] theorem toPart_bot : toPart (⊥ : RestrictedLifting X) = Part.none := rfl

/-- `toPart` embeds `RestrictedLifting X` order-theoretically into `Part X`. -/
def orderEmbeddingPart : RestrictedLifting X ↪o Part X where
  toFun := toPart
  inj' := toPart_injective
  map_rel_iff' {l m} := by
    refine ⟨fun h hl ↦ toPart_injective (part_le_iff_dom_imp_eq.mp h hl),
      fun h ↦ part_le_iff_dom_imp_eq.mpr fun hl ↦ congrArg toPart (h hl)⟩

@[simp]
theorem orderEmbeddingPart_apply (l : RestrictedLifting X) :
    orderEmbeddingPart l = toPart l :=
  rfl

end RestrictedLifting

/-- Ground PCF denotations lifted into `RestrictedLifting ℕ` via `pcfDefinedOmegaSD`. -/
noncomputable def denoteRestricted (t : Term .base) : RestrictedLifting ℕ where
  dom := pcfDefinedOmegaSD t
  get := (denote t).get

@[simp]
theorem denoteRestricted_dom (t : Term .base) :
    (denoteRestricted t).dom = pcfDefinedOmegaSD t :=
  rfl

/-- Forgetting the semi-decidability witness on `denoteRestricted t` recovers `denote t`. -/
@[simp]
theorem toPart_denoteRestricted (t : Term .base) :
    (denoteRestricted t).toPart = (denote t : Part ℕ) :=
  rfl

/-- Every PCF numeral `numeral n` denotes `RestrictedLifting.eta n` in `RestrictedLifting ℕ`. -/
@[simp]
theorem denoteRestricted_numeral (n : ℕ) :
    denoteRestricted (numeral n) = RestrictedLifting.eta n :=
  RestrictedLifting.toPart_injective (by
    rw [toPart_denoteRestricted, RestrictedLifting.toPart_eta]
    exact denote_numeral n)

/-- The diverging term `diverge` (`fix succ`) denotes `⊥` in `RestrictedLifting ℕ`. -/
@[simp]
theorem denoteRestricted_diverge : denoteRestricted diverge = ⊥ :=
  RestrictedLifting.toPart_injective (by
    rw [toPart_denoteRestricted, RestrictedLifting.toPart_bot]
    exact denote_diverge)

end RestrictedLifting

/-! ### Concrete computable and semantic benchmarks -/

section Benchmarks

/-- Positive computable benchmark: the semi-decision procedure for `pred (succ zero)` evaluates
to `true` at `(0, 1)`, showing that `pred (succ zero)` reduces to `numeral 0` in `1` step. -/
theorem decideTuple_pred_succ_zero :
    (pcfSemiDecision (.app .pred (.app .succ .zero))).decideTuple
      (Fin.cons 0 (fun _ ↦ 1)) = true :=
  ((pcfSemiDecision (.app .pred (.app .succ .zero))).decideTuple_eq_true_iff
    (Fin.cons 0 (fun _ ↦ 1))).mpr stepClos_pred_succ_zero

/-- Negative computable benchmark: the semi-decision procedure for `diverge` (`fix succ`)
evaluates to `false` at `(n, k)` for all `n k : ℕ`. -/
theorem decideTuple_diverge_eq_false (n k : ℕ) :
    (pcfSemiDecision diverge).decideTuple (Fin.cons n (fun _ ↦ k)) = false := by
  refine Bool.eq_false_iff.mpr fun h ↦ ?_
  have hstep : StepClos SmallStep k diverge (numeral n) :=
    ((pcfSemiDecision diverge).decideTuple_eq_true_iff (Fin.cons n (fun _ ↦ k))).mp h
  exact not_multiStep_diverge_numeral n (multiStep_iff_exists_stepClos.mpr ⟨k, hstep⟩)

/-- Positive semantic benchmark: `addTerm 2 1` denotes `RestrictedLifting.eta 3` in
`RestrictedLifting ℕ`. -/
theorem denoteRestricted_addTerm_two_one :
    denoteRestricted (.app (.app addTerm (numeral 2)) (numeral 1)) = RestrictedLifting.eta 3 := by
  refine RestrictedLifting.toPart_injective ?_
  rw [toPart_denoteRestricted, RestrictedLifting.toPart_eta]
  exact (soundness multiStep_addTerm_two_one).trans (denote_numeral 3)

/-- Negative semantic benchmark: the `Ω_sd` proposition `pcfDefinedOmegaSD diverge` is false. -/
theorem not_pcfDefinedOmegaSD_diverge : ¬ (pcfDefinedOmegaSD diverge).1 :=
  not_dom_denote_diverge

end Benchmarks

end Papers.arxiv_1904_09810
