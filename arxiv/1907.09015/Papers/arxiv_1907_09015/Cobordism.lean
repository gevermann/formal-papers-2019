module

public import Mathlib.Basic.Finite.Sigma
public import Papers.arxiv_1907_09015.SignedSet
public import Papers.arxiv_1907_09015.Subtraction

/-!
# Cobordisms of Signed Sets and the Category $\mathbf{ZSet}$

Formalization of Subsection 4.2 (*Cobordisms*) of Peter G. Doyle, *"A category for bijective
combinatorics"*, `arXiv:1907.09015v1` (manuscript dated Version 16, 20 June 2019; CC0 1.0 public
domain dedication), from `zzz.tex` (lines 400–532). All declarations live in
`namespace Papers.arxiv_1907_09015`.

A cobordism $f : A \Rrightarrow B$ between signed sets $A, B$ is a bijection
$|f| : A^+ + B^- \simeq A^- + B^+$. Composition cancels $|B|$ from the combined matching
$|f| + |g| : A^+ + |B| + C^- \simeq A^- + |B| + C^+$ via simple subtraction (`cancel`),
forming the category $\mathbf{ZSet}$ (`CategoryTheory.Category SignedSet`) into which the
category of finite sets and bijections $\mathbf{NSet}$ embeds fully faithfully.

## Main declarations

- **Cobordisms and composition (`SignedSet`)**:
  `SignedSet.Cobordism`, `SignedSet.eulerChar_eq_of_cobordism`, `SignedSet.Cobordism.id`,
  `SignedSet.Cobordism.id_toEquiv`, `SignedSet.Cobordism.id_toEquiv_trans_sumComm`,
  `SignedSet.Cobordism.wireLeft`, `SignedSet.Cobordism.wireRight`,
  `SignedSet.Cobordism.combinedMatch`, `SignedSet.Cobordism.comp`,
  `SignedSet.Cobordism.id_comp`, `SignedSet.Cobordism.comp_id`.
- **Associativity and chain associativity (`SignedSet.Cobordism`)**:
  `SignedSet.Cobordism.combinedMatch3`, `SignedSet.Cobordism.comp_assoc_left`,
  `SignedSet.Cobordism.comp_assoc_right`, `SignedSet.Cobordism.comp_assoc`,
  `SignedSet.Cobordism.compChain`, `SignedSet.Cobordism.compChain_zero`,
  `SignedSet.Cobordism.compChain_succ`, `SignedSet.Cobordism.chainInterAbs`,
  `SignedSet.Cobordism.chainCombinedMatch`, `SignedSet.Cobordism.compChain_toEquiv`,
  `SignedSet.Cobordism.unsignedEquiv_compChain`,
  `SignedSet.Cobordism.unsignedEquiv_compChain_eq_cancel`.
- **Category $\mathbf{ZSet}$ and functoriality**:
  `SignedSet.instCategorySignedSet`, `ZSet`, `SignedSet.Cobordism.hom_ext`,
  `SignedSet.Cobordism.id_toEquiv'`, `SignedSet.Cobordism.comp_toEquiv'`,
  `SignedSet.Cobordism.unsignedEquiv`, `SignedSet.Cobordism.ofUnsignedEquiv`,
  `SignedSet.Cobordism.unsignedEquiv_id`, `SignedSet.Cobordism.unsignedEquiv_comp`,
  `nsetToZSet`.
- **Structural rewiring and non-groupoid witness**:
  `SignedSet.Cobordism.ofEquiv`, `SignedSet.Cobordism.ofEquiv_refl`,
  `SignedSet.Cobordism.ofEquiv_comp`, `SignedSet.Cobordism.comp_ofEquiv`,
  `SignedSet.Cobordism.ofEquiv_comp_ofEquiv`, `SignedSet.isoOfEquiv`,
  `SignedSet.exists_cobordism_not_isIso`.

## Source correspondence

Anchored to `arXiv:1907.09015v1` (`zzz.tex`, lines 400–532):

- Cobordisms $f : A \Rrightarrow B$ (`zzz.tex:402–415`): `SignedSet.Cobordism` and
  `SignedSet.eulerChar_eq_of_cobordism`.
- Composition $f \triangleleft g$ with $|f \triangleleft g| = \mathrm{cancel}(|B|, |f| + |g|)$
  (`zzz.tex:417–446`): `SignedSet.Cobordism.wireLeft`, `SignedSet.Cobordism.wireRight`,
  `SignedSet.Cobordism.combinedMatch`, and `SignedSet.Cobordism.comp`.
- Corollary 3 (*Associativity for composition of cobordisms*, `zzz.tex:451–468`):
  `SignedSet.Cobordism.combinedMatch3`, `SignedSet.Cobordism.comp_assoc_left`,
  `SignedSet.Cobordism.comp_assoc_right`, and `SignedSet.Cobordism.comp_assoc`.
- Corollary 4 (*Chain associativity*, `zzz.tex:470–491`):
  `SignedSet.Cobordism.compChain`, `SignedSet.Cobordism.chainInterAbs`,
  `SignedSet.Cobordism.chainCombinedMatch`, `SignedSet.Cobordism.compChain_toEquiv`,
  `SignedSet.Cobordism.unsignedEquiv_compChain`, and
  `SignedSet.Cobordism.unsignedEquiv_compChain_eq_cancel`.
- Identity cobordisms and category $\mathbf{ZSet}$ (`zzz.tex:498–508`):
  `SignedSet.Cobordism.id`, `SignedSet.Cobordism.id_toEquiv_trans_sumComm`,
  `SignedSet.instCategorySignedSet`, and `ZSet`.
- Unsigned correspondence and functoriality $|f \triangleleft g| = |f| \triangleleft |g|$
  (`zzz.tex:510–532`): `SignedSet.Cobordism.unsignedEquiv`,
  `SignedSet.Cobordism.ofUnsignedEquiv`, `SignedSet.Cobordism.unsignedEquiv_id`,
  `SignedSet.Cobordism.unsignedEquiv_comp`, and `nsetToZSet` (with `Functor.Full` and
  `Functor.Faithful`).
- Non-groupoid remark (`zzz.tex:397–398`): `SignedSet.exists_cobordism_not_isIso`.
-/

public section

universe u

namespace Papers.arxiv_1907_09015

namespace SignedSet

/-- A cobordism `f : A ⟶ B` between signed sets `A` and `B`, represented by a matching
`A.pos ⊕ B.neg ≃ A.neg ⊕ B.pos`. -/
@[ext]
structure Cobordism (A B : SignedSet.{u}) where
  /-- The underlying matching `A⁺ + B⁻ ≃ A⁻ + B⁺`. -/
  toEquiv : A.pos ⊕ B.neg ≃ A.neg ⊕ B.pos

/-- Cobordant signed sets have the same Euler characteristic. -/
theorem eulerChar_eq_of_cobordism {A B : SignedSet.{u}} (f : Cobordism A B) :
    A.eulerChar = B.eulerChar := by
  have hcard := Nat.card_congr f.toEquiv
  rw [Nat.card_sum, Nat.card_sum] at hcard
  rw [eulerChar_def, eulerChar_def]
  omega

namespace Cobordism

/-- The identity cobordism on a signed set `A`, given by swapping `A.pos` and `A.neg`. -/
@[expose] def id (A : SignedSet.{u}) : Cobordism A A :=
  ⟨Equiv.sumComm A.pos A.neg⟩

@[simp]
theorem id_toEquiv (A : SignedSet.{u}) :
    (Cobordism.id A).toEquiv = Equiv.sumComm A.pos A.neg :=
  by rfl

/-- Composing `|id(A)|` with the canonical swap recovers the identity matching on `|A|`. -/
theorem id_toEquiv_trans_sumComm (A : SignedSet.{u}) :
    (Cobordism.id A).toEquiv.trans (Equiv.sumComm A.neg A.pos) = Equiv.refl A.abs := by
  ext x
  cases x <;> rfl

/-- Left reindexing equivalence rearranging `(A⁺ + C⁻) + (B⁺ + B⁻)` into
`(A⁺ + B⁻) + (B⁺ + C⁻)` for cobordism composition. -/
@[expose] def wireLeft (A B C : SignedSet.{u}) :
    (A.pos ⊕ C.neg) ⊕ (B.pos ⊕ B.neg) ≃ (A.pos ⊕ B.neg) ⊕ (B.pos ⊕ C.neg) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr c) => Sum.inr (Sum.inr c)
    | Sum.inr (Sum.inl b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inr b) => Sum.inl (Sum.inr b)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr (Sum.inr b)
    | Sum.inr (Sum.inl b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inr c) => Sum.inl (Sum.inr c)
  left_inv x := by rcases x with (a | c) | (b | b) <;> rfl
  right_inv x := by rcases x with (a | b) | (b | c) <;> rfl

@[simp]
theorem wireLeft_inl_inl (A B C : SignedSet.{u}) (a : A.pos) :
    wireLeft A B C (Sum.inl (Sum.inl a)) = Sum.inl (Sum.inl a) :=
  by rfl

@[simp]
theorem wireLeft_inl_inr (A B C : SignedSet.{u}) (c : C.neg) :
    wireLeft A B C (Sum.inl (Sum.inr c)) = Sum.inr (Sum.inr c) :=
  by rfl

@[simp]
theorem wireLeft_inr_inl (A B C : SignedSet.{u}) (b : B.pos) :
    wireLeft A B C (Sum.inr (Sum.inl b)) = Sum.inr (Sum.inl b) :=
  by rfl

@[simp]
theorem wireLeft_inr_inr (A B C : SignedSet.{u}) (b : B.neg) :
    wireLeft A B C (Sum.inr (Sum.inr b)) = Sum.inl (Sum.inr b) :=
  by rfl

@[simp]
theorem wireLeft_symm_inl_inl (A B C : SignedSet.{u}) (a : A.pos) :
    (wireLeft A B C).symm (Sum.inl (Sum.inl a)) = Sum.inl (Sum.inl a) :=
  by rfl

@[simp]
theorem wireLeft_symm_inl_inr (A B C : SignedSet.{u}) (b : B.neg) :
    (wireLeft A B C).symm (Sum.inl (Sum.inr b)) = Sum.inr (Sum.inr b) :=
  by rfl

@[simp]
theorem wireLeft_symm_inr_inl (A B C : SignedSet.{u}) (b : B.pos) :
    (wireLeft A B C).symm (Sum.inr (Sum.inl b)) = Sum.inr (Sum.inl b) :=
  by rfl

@[simp]
theorem wireLeft_symm_inr_inr (A B C : SignedSet.{u}) (c : C.neg) :
    (wireLeft A B C).symm (Sum.inr (Sum.inr c)) = Sum.inl (Sum.inr c) :=
  by rfl

/-- Right reindexing equivalence rearranging `(A⁻ + B⁺) + (B⁻ + C⁺)` into
`(A⁻ + C⁺) + (B⁺ + B⁻)` for cobordism composition. -/
@[expose] def wireRight (A B C : SignedSet.{u}) :
    (A.neg ⊕ B.pos) ⊕ (B.neg ⊕ C.pos) ≃ (A.neg ⊕ C.pos) ⊕ (B.pos ⊕ B.neg) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inl b) => Sum.inr (Sum.inr b)
    | Sum.inr (Sum.inr c) => Sum.inl (Sum.inr c)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr c) => Sum.inr (Sum.inr c)
    | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr b)
    | Sum.inr (Sum.inr b) => Sum.inr (Sum.inl b)
  left_inv x := by rcases x with (a | b) | (b | c) <;> rfl
  right_inv x := by rcases x with (a | c) | (b | b) <;> rfl

@[simp]
theorem wireRight_inl_inl (A B C : SignedSet.{u}) (a : A.neg) :
    wireRight A B C (Sum.inl (Sum.inl a)) = Sum.inl (Sum.inl a) :=
  by rfl

@[simp]
theorem wireRight_inl_inr (A B C : SignedSet.{u}) (b : B.pos) :
    wireRight A B C (Sum.inl (Sum.inr b)) = Sum.inr (Sum.inl b) :=
  by rfl

@[simp]
theorem wireRight_inr_inl (A B C : SignedSet.{u}) (b : B.neg) :
    wireRight A B C (Sum.inr (Sum.inl b)) = Sum.inr (Sum.inr b) :=
  by rfl

@[simp]
theorem wireRight_inr_inr (A B C : SignedSet.{u}) (c : C.pos) :
    wireRight A B C (Sum.inr (Sum.inr c)) = Sum.inl (Sum.inr c) :=
  by rfl

@[simp]
theorem wireRight_symm_inl_inl (A B C : SignedSet.{u}) (a : A.neg) :
    (wireRight A B C).symm (Sum.inl (Sum.inl a)) = Sum.inl (Sum.inl a) :=
  by rfl

@[simp]
theorem wireRight_symm_inl_inr (A B C : SignedSet.{u}) (c : C.pos) :
    (wireRight A B C).symm (Sum.inl (Sum.inr c)) = Sum.inr (Sum.inr c) :=
  by rfl

@[simp]
theorem wireRight_symm_inr_inl (A B C : SignedSet.{u}) (b : B.pos) :
    (wireRight A B C).symm (Sum.inr (Sum.inl b)) = Sum.inl (Sum.inr b) :=
  by rfl

@[simp]
theorem wireRight_symm_inr_inr (A B C : SignedSet.{u}) (b : B.neg) :
    (wireRight A B C).symm (Sum.inr (Sum.inr b)) = Sum.inr (Sum.inl b) :=
  by rfl

/-- Combined matching `|f| + |g| : (A⁺ + C⁻) + |B| ≃ (A⁻ + C⁺) + |B|` used to compose
cobordisms `f : A ⟶ B` and `g : B ⟶ C`. -/
@[expose]
def combinedMatch {A B C : SignedSet.{u}} (f : Cobordism A B) (g : Cobordism B C) :
    (A.pos ⊕ C.neg) ⊕ (B.pos ⊕ B.neg) ≃ (A.neg ⊕ C.pos) ⊕ (B.pos ⊕ B.neg) :=
  (wireLeft A B C).trans ((f.toEquiv.sumCongr g.toEquiv).trans (wireRight A B C))

/-- Definitional expansion of `SignedSet.Cobordism.combinedMatch`. -/
theorem combinedMatch_def {A B C : SignedSet.{u}} (f : Cobordism A B) (g : Cobordism B C) :
    combinedMatch f g =
      (wireLeft A B C).trans ((f.toEquiv.sumCongr g.toEquiv).trans (wireRight A B C)) :=
  by rfl

@[simp]
theorem combinedMatch_inl_inl {A B C : SignedSet.{u}} (f : Cobordism A B) (g : Cobordism B C)
    (a : A.pos) :
    combinedMatch f g (Sum.inl (Sum.inl a)) = wireRight A B C (Sum.inl (f.toEquiv (Sum.inl a))) :=
  by rfl

@[simp]
theorem combinedMatch_inl_inr {A B C : SignedSet.{u}} (f : Cobordism A B) (g : Cobordism B C)
    (c : C.neg) :
    combinedMatch f g (Sum.inl (Sum.inr c)) = wireRight A B C (Sum.inr (g.toEquiv (Sum.inr c))) :=
  by rfl

@[simp]
theorem combinedMatch_inr_inl {A B C : SignedSet.{u}} (f : Cobordism A B) (g : Cobordism B C)
    (b : B.pos) :
    combinedMatch f g (Sum.inr (Sum.inl b)) = wireRight A B C (Sum.inr (g.toEquiv (Sum.inl b))) :=
  by rfl

@[simp]
theorem combinedMatch_inr_inr {A B C : SignedSet.{u}} (f : Cobordism A B) (g : Cobordism B C)
    (b : B.neg) :
    combinedMatch f g (Sum.inr (Sum.inr b)) = wireRight A B C (Sum.inl (f.toEquiv (Sum.inr b))) :=
  by rfl

/-- Composition of cobordisms `f : A ⟶ B` and `g : B ⟶ C`, obtained by cancelling `|B|` from
`combinedMatch f g`. -/
noncomputable def comp {A B C : SignedSet.{u}} (f : Cobordism A B) (g : Cobordism B C) :
    Cobordism A C :=
  ⟨cancel (combinedMatch f g)⟩

/-- Definitional expansion of `SignedSet.Cobordism.comp`. -/
theorem comp_def {A B C : SignedSet.{u}} (f : Cobordism A B) (g : Cobordism B C) :
    comp f g = ⟨cancel (combinedMatch f g)⟩ := by
  rfl

@[simp]
theorem comp_toEquiv {A B C : SignedSet.{u}} (f : Cobordism A B) (g : Cobordism B C) :
    (comp f g).toEquiv = cancel (combinedMatch f g) := by
  rfl

/-- Left identity law for cobordism composition. -/
theorem id_comp {A B : SignedSet.{u}} (f : Cobordism A B) :
    comp (Cobordism.id A) f = f := by
  ext x
  simp only [comp_toEquiv]
  rcases x with a | b
  · cases hfa : f.toEquiv (Sum.inl a) with
    | inl a' =>
      refine (cancel_apply_eq_iff _ (Sum.inl a)).mpr ⟨2, ?_, ?_⟩
      · simp [Function.iterate_succ_apply', hfa]
      · intro k hk
        cases k with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp [hfa]
          | succ _ => omega
    | inr b' =>
      refine (cancel_apply_eq_iff _ (Sum.inl a)).mpr ⟨1, ?_, ?_⟩
      · simp [hfa]
      · intro k hk
        cases k with
        | zero => simp
        | succ _ => omega
  · cases hfb : f.toEquiv (Sum.inr b) with
    | inl a' =>
      refine (cancel_apply_eq_iff _ (Sum.inr b)).mpr ⟨1, ?_, ?_⟩
      · simp [hfb]
      · intro k hk
        cases k with
        | zero => simp [hfb]
        | succ _ => omega
    | inr b' =>
      exact cancel_apply_of_inl (by simp [hfb])

/-- Right identity law for cobordism composition. -/
theorem comp_id {A B : SignedSet.{u}} (f : Cobordism A B) :
    comp f (Cobordism.id B) = f := by
  ext x
  simp only [comp_toEquiv]
  rcases x with a | b
  · cases hfa : f.toEquiv (Sum.inl a) with
    | inl a' =>
      exact cancel_apply_of_inl (by simp [hfa])
    | inr b' =>
      refine (cancel_apply_eq_iff _ (Sum.inl a)).mpr ⟨1, ?_, ?_⟩
      · simp [hfa]
      · intro k hk
        cases k with
        | zero => simp [hfa]
        | succ _ => omega
  · cases hfb : f.toEquiv (Sum.inr b) with
    | inl a' =>
      refine (cancel_apply_eq_iff _ (Sum.inr b)).mpr ⟨1, ?_, ?_⟩
      · simp [hfb]
      · intro k hk
        cases k with
        | zero => simp
        | succ _ => omega
    | inr b' =>
      refine (cancel_apply_eq_iff _ (Sum.inr b)).mpr ⟨2, ?_, ?_⟩
      · simp [Function.iterate_succ_apply', hfb]
      · intro k hk
        cases k with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp [hfb]
          | succ _ => omega

/-! ### Associativity and chain associativity -/

private def sumAssocSwap (α δ γ : Type*) : (α ⊕ δ) ⊕ γ ≃ (α ⊕ γ) ⊕ δ where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr d) => Sum.inr d
    | Sum.inr c => Sum.inl (Sum.inr c)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr c) => Sum.inr c
    | Sum.inr d => Sum.inl (Sum.inr d)
  left_inv x := by rcases x with (a | d) | c <;> rfl
  right_inv x := by rcases x with (a | c) | d <;> rfl

private lemma cancel_sumCongr_left {α β γ δ η : Type*} [Finite γ]
    (k : α ⊕ γ ≃ β ⊕ γ) (e : δ ≃ η) :
    (cancel k).sumCongr e =
      cancel
        ((sumAssocSwap α δ γ).trans ((k.sumCongr e).trans (sumAssocSwap β η γ).symm)) := by
  let p₁ := sumAssocSwap α δ γ
  let p₂ := (sumAssocSwap β η γ).symm
  let M : (α ⊕ δ) ⊕ γ ≃ (β ⊕ η) ⊕ γ := p₁.trans ((k.sumCongr e).trans p₂)
  ext x
  symm
  rcases x with a | d
  · obtain ⟨n, hn, hr⟩ := (cancel_apply_eq_iff k a).mp rfl
    have hiter : ∀ j ≤ n,
        (stepSum M)^[j] (M (Sum.inl (Sum.inl a))) =
          p₂ (Sum.inl ((stepSum k)^[j] (k (Sum.inl a)))) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        obtain ⟨c, hc⟩ := Sum.isRight_iff.mp (hr j (Nat.lt_of_succ_le hj))
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), hc,
          Function.iterate_succ_apply', hc]
        dsimp only [p₂]
        change (stepSum M) (Sum.inr c) =
          (sumAssocSwap β η γ).symm (Sum.inl (stepSum k (Sum.inr c)))
        rw [stepSum_inr, stepSum_inr]
        rfl
    refine (cancel_apply_eq_iff M (Sum.inl a)).mpr ⟨n, ?_, fun j hj ↦ ?_⟩
    · rw [hiter n le_rfl, hn]
      rfl
    · obtain ⟨c, hc⟩ := Sum.isRight_iff.mp (hr j hj)
      rw [hiter j (Nat.le_of_lt hj), hc]
      rfl
  · exact cancel_apply_of_inl rfl

private lemma cancel_sumCongr_right {α β γ δ η : Type*} [Finite γ]
    (e : α ≃ β) (k : δ ⊕ γ ≃ η ⊕ γ) :
    e.sumCongr (cancel k) =
      cancel
        ((Equiv.sumAssoc α δ γ).trans ((e.sumCongr k).trans (Equiv.sumAssoc β η γ).symm)) := by
  let q₁ := Equiv.sumAssoc α δ γ
  let q₂ := (Equiv.sumAssoc β η γ).symm
  let M : (α ⊕ δ) ⊕ γ ≃ (β ⊕ η) ⊕ γ := q₁.trans ((e.sumCongr k).trans q₂)
  ext x
  symm
  rcases x with a | d
  · exact cancel_apply_of_inl rfl
  · obtain ⟨n, hn, hr⟩ := (cancel_apply_eq_iff k d).mp rfl
    have hiter : ∀ j ≤ n,
        (stepSum M)^[j] (M (Sum.inl (Sum.inr d))) =
          q₂ (Sum.inr ((stepSum k)^[j] (k (Sum.inl d)))) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        obtain ⟨c, hc⟩ := Sum.isRight_iff.mp (hr j (Nat.lt_of_succ_le hj))
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), hc,
          Function.iterate_succ_apply', hc]
        dsimp only [q₂]
        change (stepSum M) (Sum.inr c) =
          (Equiv.sumAssoc β η γ).symm (Sum.inr (stepSum k (Sum.inr c)))
        rw [stepSum_inr, stepSum_inr]
        rfl
    refine (cancel_apply_eq_iff M (Sum.inr d)).mpr ⟨n, ?_, fun j hj ↦ ?_⟩
    · rw [hiter n le_rfl, hn]
      rfl
    · obtain ⟨c, hc⟩ := Sum.isRight_iff.mp (hr j hj)
      rw [hiter j (Nat.le_of_lt hj), hc]
      rfl

/-- Left three-fold reindexing equivalence rearranging `(A⁺ + D⁻) + (|B| + |C|)` into
`((A⁺ + B⁻) + (B⁺ + C⁻)) + (C⁺ + D⁻)`. -/
def wireLeft3 (A B C D : SignedSet.{u}) :
    (A.pos ⊕ D.neg) ⊕ ((B.pos ⊕ B.neg) ⊕ (C.pos ⊕ C.neg)) ≃
      ((A.pos ⊕ B.neg) ⊕ (B.pos ⊕ C.neg)) ⊕ (C.pos ⊕ D.neg) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl (Sum.inl a))
    | Sum.inl (Sum.inr d) => Sum.inr (Sum.inr d)
    | Sum.inr (Sum.inl (Sum.inl b)) => Sum.inl (Sum.inr (Sum.inl b))
    | Sum.inr (Sum.inl (Sum.inr b)) => Sum.inl (Sum.inl (Sum.inr b))
    | Sum.inr (Sum.inr (Sum.inl c)) => Sum.inr (Sum.inl c)
    | Sum.inr (Sum.inr (Sum.inr c)) => Sum.inl (Sum.inr (Sum.inr c))
  invFun
    | Sum.inl (Sum.inl (Sum.inl a)) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inl (Sum.inr b)) => Sum.inr (Sum.inl (Sum.inr b))
    | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inl (Sum.inl b))
    | Sum.inl (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inr (Sum.inr c))
    | Sum.inr (Sum.inl c) => Sum.inr (Sum.inr (Sum.inl c))
    | Sum.inr (Sum.inr d) => Sum.inl (Sum.inr d)
  left_inv x := by rcases x with (a | d) | ((b | b) | (c | c)) <;> rfl
  right_inv x := by rcases x with ((a | b) | (b | c)) | (c | d) <;> rfl

/-- Right three-fold reindexing equivalence rearranging `((A⁻ + B⁺) + (B⁻ + C⁺)) + (C⁻ + D⁺)`
into `(A⁻ + D⁺) + (|B| + |C|)`. -/
def wireRight3 (A B C D : SignedSet.{u}) :
    ((A.neg ⊕ B.pos) ⊕ (B.neg ⊕ C.pos)) ⊕ (C.neg ⊕ D.pos) ≃
      (A.neg ⊕ D.pos) ⊕ ((B.pos ⊕ B.neg) ⊕ (C.pos ⊕ C.neg)) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl a)) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inl (Sum.inr b)) => Sum.inr (Sum.inl (Sum.inl b))
    | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inl (Sum.inr b))
    | Sum.inl (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inr (Sum.inl c))
    | Sum.inr (Sum.inl c) => Sum.inr (Sum.inr (Sum.inr c))
    | Sum.inr (Sum.inr d) => Sum.inl (Sum.inr d)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl (Sum.inl a))
    | Sum.inl (Sum.inr d) => Sum.inr (Sum.inr d)
    | Sum.inr (Sum.inl (Sum.inl b)) => Sum.inl (Sum.inl (Sum.inr b))
    | Sum.inr (Sum.inl (Sum.inr b)) => Sum.inl (Sum.inr (Sum.inl b))
    | Sum.inr (Sum.inr (Sum.inl c)) => Sum.inl (Sum.inr (Sum.inr c))
    | Sum.inr (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inl c)
  left_inv x := by rcases x with ((a | b) | (b | c)) | (c | d) <;> rfl
  right_inv x := by rcases x with (a | d) | ((b | b) | (c | c)) <;> rfl

/-- Combined three-fold matching `|f| + |g| + |h|` on
`(A⁺ + D⁻) + (|B| + |C|) ≃ (A⁻ + D⁺) + (|B| + |C|)`. -/
def combinedMatch3 {A B C D : SignedSet.{u}}
    (f : Cobordism A B) (g : Cobordism B C) (h : Cobordism C D) :
    (A.pos ⊕ D.neg) ⊕ ((B.pos ⊕ B.neg) ⊕ (C.pos ⊕ C.neg)) ≃
      (A.neg ⊕ D.pos) ⊕ ((B.pos ⊕ B.neg) ⊕ (C.pos ⊕ C.neg)) :=
  (wireLeft3 A B C D).trans
    (((f.toEquiv.sumCongr g.toEquiv).sumCongr h.toEquiv).trans (wireRight3 A B C D))

/-- Definitional expansion of `SignedSet.Cobordism.combinedMatch3`. -/
theorem combinedMatch3_def {A B C D : SignedSet.{u}}
    (f : Cobordism A B) (g : Cobordism B C) (h : Cobordism C D) :
    combinedMatch3 f g h =
      (wireLeft3 A B C D).trans
        (((f.toEquiv.sumCongr g.toEquiv).sumCongr h.toEquiv).trans (wireRight3 A B C D)) :=
  by rfl

/-- Left-associated triple composition `(f.comp g).comp h` equals cancelling `|B| + |C|` from
`combinedMatch3 f g h`. -/
theorem comp_assoc_left {A B C D : SignedSet.{u}}
    (f : Cobordism A B) (g : Cobordism B C) (h : Cobordism C D) :
    ((f.comp g).comp h).toEquiv = cancel (combinedMatch3 f g h) := by
  rw [comp_toEquiv, combinedMatch_def, comp_toEquiv, cancel_sumCongr_left]
  rw [← cancel_conj_left (wireLeft A C D) _ (wireRight A C D)]
  rw [cancel_cancel]
  rw [← cancel_conj_right _ (Equiv.sumComm (C.pos ⊕ C.neg) (B.pos ⊕ B.neg))]
  congr 1
  have hcm : (combinedMatch f g).sumCongr h.toEquiv =
      ((wireLeft A B C).sumCongr (Equiv.refl _)).trans
        (((f.toEquiv.sumCongr g.toEquiv).sumCongr h.toEquiv).trans
          ((wireRight A B C).sumCongr (Equiv.refl _))) := by
    rw [combinedMatch_def]
    ext x
    rcases x with ((a | b) | (b | c)) | (c | d) <;> rfl
  have hL :
      ((Equiv.refl (A.pos ⊕ D.neg)).sumCongr
            (Equiv.sumComm (C.pos ⊕ C.neg) (B.pos ⊕ B.neg)).symm).trans
        ((Equiv.sumAssoc (A.pos ⊕ D.neg) (C.pos ⊕ C.neg) (B.pos ⊕ B.neg)).symm.trans
          ((((wireLeft A C D).sumCongr (Equiv.refl (B.pos ⊕ B.neg))).trans
            ((sumAssocSwap _ _ (B.pos ⊕ B.neg)).trans
              ((wireLeft A B C).sumCongr (Equiv.refl (C.pos ⊕ D.neg))))))) =
        wireLeft3 A B C D := by
    ext x
    rcases x with (a | d) | ((b | b) | (c | c)) <;> rfl
  have hR :
      (((wireRight A B C).sumCongr (Equiv.refl (C.neg ⊕ D.pos))).trans
        (((sumAssocSwap _ _ (B.pos ⊕ B.neg)).symm.trans
          ((wireRight A C D).sumCongr (Equiv.refl (B.pos ⊕ B.neg)))).trans
          ((Equiv.sumAssoc (A.neg ⊕ D.pos) (C.pos ⊕ C.neg) (B.pos ⊕ B.neg)).trans
            ((Equiv.refl (A.neg ⊕ D.pos)).sumCongr
              (Equiv.sumComm (C.pos ⊕ C.neg) (B.pos ⊕ B.neg)))))) =
        wireRight3 A B C D := by
    ext x
    rcases x with ((a | b) | (b | c)) | (c | d) <;> rfl
  rw [hcm, combinedMatch3_def, ← hL, ← hR]
  simp only [Equiv.trans_assoc]

/-- Right-associated triple composition `f.comp (g.comp h)` equals cancelling `|B| + |C|` from
`combinedMatch3 f g h`. -/
theorem comp_assoc_right {A B C D : SignedSet.{u}}
    (f : Cobordism A B) (g : Cobordism B C) (h : Cobordism C D) :
    (f.comp (g.comp h)).toEquiv = cancel (combinedMatch3 f g h) := by
  rw [comp_toEquiv, combinedMatch_def, comp_toEquiv, cancel_sumCongr_right]
  rw [← cancel_conj_left (wireLeft A B D) _ (wireRight A B D)]
  rw [cancel_cancel]
  congr 1
  have hcm : f.toEquiv.sumCongr (combinedMatch g h) =
      (((Equiv.refl _).sumCongr (wireLeft B C D)).trans (Equiv.sumAssoc _ _ _).symm).trans
        (((f.toEquiv.sumCongr g.toEquiv).sumCongr h.toEquiv).trans
          ((Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr (wireRight B C D)))) := by
    rw [combinedMatch_def]
    ext x
    rcases x with (a | b) | ((b | c) | (c | d)) <;> rfl
  have hL :
      (Equiv.sumAssoc (A.pos ⊕ D.neg) (B.pos ⊕ B.neg) (C.pos ⊕ C.neg)).symm.trans
        (((wireLeft A B D).sumCongr (Equiv.refl (C.pos ⊕ C.neg))).trans
          ((Equiv.sumAssoc _ _ (C.pos ⊕ C.neg)).trans
            (((Equiv.refl _).sumCongr (wireLeft B C D)).trans
              (Equiv.sumAssoc _ _ _).symm))) =
        wireLeft3 A B C D := by
    ext x
    rcases x with (a | d) | ((b | b) | (c | c)) <;> rfl
  have hR :
      ((Equiv.sumAssoc (A.neg ⊕ B.pos) (B.neg ⊕ C.pos) (C.neg ⊕ D.pos)).trans
        (((Equiv.refl _).sumCongr (wireRight B C D)).trans
          ((Equiv.sumAssoc _ _ (C.pos ⊕ C.neg)).symm.trans
            (((wireRight A B D).sumCongr (Equiv.refl (C.pos ⊕ C.neg))).trans
              (Equiv.sumAssoc (A.neg ⊕ D.pos) (B.pos ⊕ B.neg) (C.pos ⊕ C.neg)))))) =
        wireRight3 A B C D := by
    ext x
    rcases x with ((a | b) | (b | c)) | (c | d) <;> rfl
  rw [hcm, combinedMatch3_def, ← hL, ← hR]
  simp only [Equiv.trans_assoc]

/-- Associativity of cobordism composition. -/
theorem comp_assoc {A B C D : SignedSet.{u}}
    (f : Cobordism A B) (g : Cobordism B C) (h : Cobordism C D) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Cobordism.ext ((comp_assoc_left f g h).trans (comp_assoc_right f g h).symm)

/-- Iterated composition of a nonempty chain of cobordisms `f : ∀ i : Fin (m + 1), ...`. -/
noncomputable def compChain :
    ∀ {m : ℕ} (A : Fin (m + 2) → SignedSet.{u}),
      (∀ i : Fin (m + 1), Cobordism (A i.castSucc) (A i.succ)) →
      Cobordism (A 0) (A (Fin.last (m + 1)))
  | 0, _, f => f 0
  | m + 1, A, f =>
    (compChain (fun i ↦ A i.castSucc) (fun i ↦ f i.castSucc)).comp (f (Fin.last (m + 1)))

@[simp]
theorem compChain_zero (A : Fin 2 → SignedSet.{u})
    (f : ∀ i : Fin 1, Cobordism (A i.castSucc) (A i.succ)) :
    compChain A f = f 0 :=
  by rfl

/-- One-step recursive unfolding of `SignedSet.Cobordism.compChain`. -/
theorem compChain_succ {m : ℕ} (A : Fin (m + 3) → SignedSet.{u})
    (f : ∀ i : Fin (m + 2), Cobordism (A i.castSucc) (A i.succ)) :
    compChain A f =
      (compChain (fun i ↦ A i.castSucc) (fun i ↦ f i.castSucc)).comp (f (Fin.last (m + 1))) :=
  by rfl

/-- Total intermediate underlying set `|A₁| + ... + |A_m|` along a chain
`A : Fin (m + 2) → SignedSet`. -/
@[expose] def chainInterAbs {m : ℕ} (A : Fin (m + 2) → SignedSet.{u}) : Type u :=
  Σ j : Fin m, (A j.succ.castSucc).pos ⊕ (A j.succ.castSucc).neg

/-- Finiteness of the intermediate total set `|A₁| + ... + |A_m|` along a chain. -/
instance instFiniteChainInterAbs {m : ℕ} (A : Fin (m + 2) → SignedSet.{u}) :
    Finite (chainInterAbs A) :=
  inferInstanceAs (Finite (Σ j : Fin m, (A j.succ.castSucc).pos ⊕ (A j.succ.castSucc).neg))

/-- Left reindexing equivalence rearranging `((A₀⁺ + A_{m+1}⁻) + chainInterAbs A)` into the
sigma sum `Σ i : Fin (m + 1), (A_i⁺ + A_{i+1}⁻)`. -/
def chainWireLeft {m : ℕ} (A : Fin (m + 2) → SignedSet.{u}) :
    ((A 0).pos ⊕ (A (Fin.last (m + 1))).neg) ⊕ chainInterAbs A ≃
      Σ i : Fin (m + 1), (A i.castSucc).pos ⊕ (A i.succ).neg where
  toFun
    | Sum.inl (Sum.inl a) => ⟨0, Sum.inl a⟩
    | Sum.inl (Sum.inr c) => ⟨Fin.last m, Sum.inr c⟩
    | Sum.inr ⟨j, Sum.inl b⟩ => ⟨j.succ, Sum.inl b⟩
    | Sum.inr ⟨j, Sum.inr b⟩ => ⟨j.castSucc, Sum.inr b⟩
  invFun
    | ⟨i, Sum.inl a⟩ =>
      Fin.cases (motive := fun i ↦ (A i.castSucc).pos →
          ((A 0).pos ⊕ (A (Fin.last (m + 1))).neg) ⊕ chainInterAbs A)
        (fun a ↦ Sum.inl (Sum.inl a))
        (fun j b ↦ Sum.inr ⟨j, Sum.inl b⟩)
        i a
    | ⟨i, Sum.inr c⟩ =>
      Fin.lastCases (motive := fun i ↦ (A i.succ).neg →
          ((A 0).pos ⊕ (A (Fin.last (m + 1))).neg) ⊕ chainInterAbs A)
        (fun c ↦ Sum.inl (Sum.inr c))
        (fun j b ↦ Sum.inr ⟨j, Sum.inr b⟩)
        i c
  left_inv x := by
    rcases x with (a | c) | ⟨j, b | b⟩
    · rfl
    · simp
    · rfl
    · simp
  right_inv x := by
    rcases x with ⟨i, a | c⟩
    · refine Fin.cases ?_ ?_ i a
      · intro x; rfl
      · intro j x; rfl
    · refine Fin.lastCases ?_ ?_ i c <;> simp

/-- Right reindexing equivalence rearranging `Σ i : Fin (m + 1), (A_i⁻ + A_{i+1}⁺)` into
`((A₀⁻ + A_{m+1}⁺) + chainInterAbs A)`. -/
def chainWireRight {m : ℕ} (A : Fin (m + 2) → SignedSet.{u}) :
    (Σ i : Fin (m + 1), (A i.castSucc).neg ⊕ (A i.succ).pos) ≃
      ((A 0).neg ⊕ (A (Fin.last (m + 1))).pos) ⊕ chainInterAbs A where
  toFun
    | ⟨i, Sum.inl a⟩ =>
      Fin.cases (motive := fun i ↦ (A i.castSucc).neg →
          ((A 0).neg ⊕ (A (Fin.last (m + 1))).pos) ⊕ chainInterAbs A)
        (fun a ↦ Sum.inl (Sum.inl a))
        (fun j b ↦ Sum.inr ⟨j, Sum.inr b⟩)
        i a
    | ⟨i, Sum.inr c⟩ =>
      Fin.lastCases (motive := fun i ↦ (A i.succ).pos →
          ((A 0).neg ⊕ (A (Fin.last (m + 1))).pos) ⊕ chainInterAbs A)
        (fun c ↦ Sum.inl (Sum.inr c))
        (fun j b ↦ Sum.inr ⟨j, Sum.inl b⟩)
        i c
  invFun
    | Sum.inl (Sum.inl a) => ⟨0, Sum.inl a⟩
    | Sum.inl (Sum.inr c) => ⟨Fin.last m, Sum.inr c⟩
    | Sum.inr ⟨j, Sum.inl b⟩ => ⟨j.castSucc, Sum.inr b⟩
    | Sum.inr ⟨j, Sum.inr b⟩ => ⟨j.succ, Sum.inl b⟩
  left_inv x := by
    rcases x with ⟨i, a | c⟩
    · refine Fin.cases ?_ ?_ i a
      · intro x; rfl
      · intro j x; rfl
    · refine Fin.lastCases ?_ ?_ i c <;> simp
  right_inv x := by
    rcases x with (a | c) | ⟨j, b | b⟩
    · rfl
    · simp
    · simp
    · rfl

/-- Combined matching `|f₀,₁| + ... + |f_{m,m+1}|` for a chain of cobordisms. -/
def chainCombinedMatch {m : ℕ} (A : Fin (m + 2) → SignedSet.{u})
    (f : ∀ i : Fin (m + 1), Cobordism (A i.castSucc) (A i.succ)) :
    ((A 0).pos ⊕ (A (Fin.last (m + 1))).neg) ⊕ chainInterAbs A ≃
      ((A 0).neg ⊕ (A (Fin.last (m + 1))).pos) ⊕ chainInterAbs A :=
  (chainWireLeft A).trans ((Equiv.sigmaCongrRight fun i ↦ (f i).toEquiv).trans (chainWireRight A))

private def chainInterAbsSplit {m : ℕ} (A : Fin (m + 3) → SignedSet.{u}) :
    chainInterAbs A ≃
      ((A (Fin.last (m + 1)).castSucc).pos ⊕ (A (Fin.last (m + 1)).castSucc).neg) ⊕
        chainInterAbs (fun i ↦ A i.castSucc) where
  toFun x :=
    Fin.lastCases (motive := fun j ↦
        (A j.succ.castSucc).pos ⊕ (A j.succ.castSucc).neg →
        ((A (Fin.last (m + 1)).castSucc).pos ⊕ (A (Fin.last (m + 1)).castSucc).neg) ⊕
          chainInterAbs (fun i ↦ A i.castSucc))
      (fun y ↦ Sum.inl y)
      (fun k y ↦ Sum.inr ⟨k, y⟩)
      x.1 x.2
  invFun
    | Sum.inl x => ⟨Fin.last m, x⟩
    | Sum.inr ⟨k, x⟩ => ⟨k.castSucc, x⟩
  left_inv x := by
    rcases x with ⟨j, x⟩
    refine Fin.lastCases ?_ ?_ j x
    · intro y; simp only [Fin.lastCases_last]; rfl
    · intro k y; simp only [Fin.lastCases_castSucc]; rfl
  right_inv x := by
    rcases x with x | ⟨k, x⟩ <;> simp

private lemma chainInterAbsSplit_last {m : ℕ} (A : Fin (m + 3) → SignedSet.{u})
    (y : (A (Fin.last m).succ.castSucc).pos ⊕ (A (Fin.last m).succ.castSucc).neg) :
    chainInterAbsSplit A ⟨Fin.last m, y⟩ = Sum.inl y := by
  simp [chainInterAbsSplit]

private lemma chainInterAbsSplit_castSucc {m : ℕ} (A : Fin (m + 3) → SignedSet.{u})
    (k : Fin m) (y : (A k.castSucc.succ.castSucc).pos ⊕ (A k.castSucc.succ.castSucc).neg) :
    chainInterAbsSplit A ⟨k.castSucc, y⟩ = Sum.inr ⟨k, y⟩ := by
  simp [chainInterAbsSplit]

private def sigmaFinLastSplit {n : ℕ} (α : Fin (n + 1) → Type u) :
    (Σ i : Fin (n + 1), α i) ≃ (Σ i : Fin n, α i.castSucc) ⊕ α (Fin.last n) where
  toFun
    | ⟨i, x⟩ =>
      Fin.lastCases (motive := fun i ↦ α i → (Σ i : Fin n, α i.castSucc) ⊕ α (Fin.last n))
        (fun x ↦ Sum.inr x)
        (fun j x ↦ Sum.inl ⟨j, x⟩)
        i x
  invFun
    | Sum.inl ⟨j, x⟩ => ⟨j.castSucc, x⟩
    | Sum.inr x => ⟨Fin.last n, x⟩
  left_inv x := by
    rcases x with ⟨i, x⟩
    refine Fin.lastCases ?_ ?_ i x
    · intro x; simp
    · intro j x; simp
  right_inv x := by
    rcases x with ⟨j, x⟩ | x <;> simp

private lemma sigmaFinLastSplit_last {n : ℕ} (α : Fin (n + 1) → Type u) (x : α (Fin.last n)) :
    sigmaFinLastSplit α ⟨Fin.last n, x⟩ = Sum.inr x := by
  simp [sigmaFinLastSplit]

private lemma sigmaFinLastSplit_castSucc {n : ℕ} (α : Fin (n + 1) → Type u)
    (j : Fin n) (x : α j.castSucc) :
    sigmaFinLastSplit α ⟨j.castSucc, x⟩ = Sum.inl ⟨j, x⟩ := by
  simp [sigmaFinLastSplit]

private lemma chainWireRight_zero_inl {m : ℕ} (A : Fin (m + 2) → SignedSet.{u}) (a : (A 0).neg) :
    chainWireRight A ⟨0, Sum.inl a⟩ = Sum.inl (Sum.inl a) := rfl

private lemma chainWireRight_succ_inl {m : ℕ} (A : Fin (m + 2) → SignedSet.{u})
    (j : Fin m) (a : (A j.succ.castSucc).neg) :
    chainWireRight A ⟨j.succ, Sum.inl a⟩ = Sum.inr ⟨j, Sum.inr a⟩ := rfl

private lemma chainWireRight_last_inr {m : ℕ} (A : Fin (m + 2) → SignedSet.{u})
    (c : (A (Fin.last m).succ).pos) :
    chainWireRight A ⟨Fin.last m, Sum.inr c⟩ = Sum.inl (Sum.inr c) := by
  simp [chainWireRight]

private lemma chainWireRight_castSucc_inr {m : ℕ} (A : Fin (m + 2) → SignedSet.{u})
    (j : Fin m) (c : (A j.castSucc.succ).pos) :
    chainWireRight A ⟨j.castSucc, Sum.inr c⟩ = Sum.inr ⟨j, Sum.inl c⟩ := by
  simp [chainWireRight]

private lemma chainWireRight_zero_inr (A : Fin 2 → SignedSet.{u}) (b : (A (Fin.last 1)).pos) :
    chainWireRight A ⟨0, Sum.inr b⟩ = Sum.inl (Sum.inr b) :=
  chainWireRight_last_inr A b

/-- Chain associativity: iterated composition of cobordisms equals cancelling all intermediate
total sets `|A₁| + ... + |A_m|` from `chainCombinedMatch A f` in one subtraction. -/
theorem compChain_toEquiv :
    ∀ {m : ℕ} (A : Fin (m + 2) → SignedSet.{u})
      (f : ∀ i : Fin (m + 1), Cobordism (A i.castSucc) (A i.succ)),
      (compChain A f).toEquiv = cancel (chainCombinedMatch A f)
  | 0, A, f => by
    have hEmpty : IsEmpty (chainInterAbs A) := ⟨fun ⟨j, _⟩ ↦ Fin.elim0 j⟩
    rw [compChain_zero, cancel_of_isEmpty]
    ext x
    rcases x with a | b
    · cases hfa : (f 0).toEquiv (Sum.inl a) with
      | inl a' =>
        change Sum.inl a' =
          Equiv.sumEmpty _ (chainInterAbs A) (chainWireRight A ⟨0, (f 0).toEquiv (Sum.inl a)⟩)
        rw [hfa]
        rfl
      | inr b' =>
        change Sum.inr b' =
          Equiv.sumEmpty _ (chainInterAbs A) (chainWireRight A ⟨0, (f 0).toEquiv (Sum.inl a)⟩)
        rw [hfa, chainWireRight_zero_inr]
        rfl
    · have hfb_cases : ∀ y : (A 0).neg ⊕ (A (Fin.last 1)).pos,
          chainWireRight A ⟨0, y⟩ = Sum.inl y := by
        rintro (a' | b')
        · exact chainWireRight_zero_inl A a'
        · exact chainWireRight_zero_inr A b'
      simp only [Equiv.trans_apply, Equiv.sumEmpty_symm_apply, chainCombinedMatch]
      change (f 0).toEquiv (Sum.inr b) =
        Equiv.sumEmpty _ (chainInterAbs A)
          (chainWireRight A ⟨0, (f (Fin.last 0)).toEquiv (Sum.inr b)⟩)
      rw [hfb_cases]
      rfl
  | m + 1, A, f => by
    let A' : Fin (m + 2) → SignedSet.{u} := fun i ↦ A i.castSucc
    let f' : ∀ i : Fin (m + 1), Cobordism (A' i.castSucc) (A' i.succ) := fun i ↦ f i.castSucc
    rw [compChain_succ, comp_toEquiv, combinedMatch_def, compChain_toEquiv A' f']
    rw [cancel_sumCongr_left]
    rw [← cancel_conj_left (wireLeft _ _ _) _ (wireRight _ _ _)]
    rw [cancel_cancel]
    rw [← cancel_conj_right _ (chainInterAbsSplit A).symm]
    congr 1
    let σ₁ := sigmaFinLastSplit (fun i : Fin (m + 2) ↦ (A i.castSucc).pos ⊕ (A i.succ).neg)
    let σ₂ := sigmaFinLastSplit (fun i : Fin (m + 2) ↦ (A i.castSucc).neg ⊕ (A i.succ).pos)
    have hcm : (chainCombinedMatch A' f').sumCongr (f (Fin.last (m + 1))).toEquiv =
        ((chainWireLeft A').sumCongr (Equiv.refl _)).trans
          ((σ₁.symm.trans ((Equiv.sigmaCongrRight fun i ↦ (f i).toEquiv).trans σ₂)).trans
            ((chainWireRight A').sumCongr (Equiv.refl _))) := by
      rw [chainCombinedMatch]
      ext x
      rcases x with u | y
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply,
          Equiv.sigmaCongrRight_apply]
        cases hwu : chainWireLeft A' u with
        | mk i z =>
          change Sum.inl (chainWireRight A' ⟨i, (f' i).toEquiv z⟩) =
            ((chainWireRight A').sumCongr (Equiv.refl _))
              (σ₂ ⟨i.castSucc, (f i.castSucc).toEquiv z⟩)
          dsimp only [σ₂]
          rw [sigmaFinLastSplit_castSucc]
          rfl
      · dsimp only [σ₁, σ₂]
        change Sum.inr ((f (Fin.last (m + 1))).toEquiv y) =
          ((chainWireRight A').sumCongr (Equiv.refl _))
            (σ₂ ⟨Fin.last (m + 1), (f (Fin.last (m + 1))).toEquiv y⟩)
        rw [sigmaFinLastSplit_last]
        rfl
    have hL :
        ((Equiv.refl ((A 0).pos ⊕ (A (Fin.last (m + 2))).neg)).sumCongr
              (chainInterAbsSplit A)).trans
          ((Equiv.sumAssoc _ _ _).symm.trans
            ((((wireLeft (A 0) (A (Fin.last (m + 1)).castSucc)
                  (A (Fin.last (m + 2)))).sumCongr (Equiv.refl (chainInterAbs A'))).trans
              ((sumAssocSwap _ _ (chainInterAbs A')).trans
                (((chainWireLeft A').sumCongr (Equiv.refl _)).trans σ₁.symm))))) =
          chainWireLeft A := by
      let restL :
          (((A 0).pos ⊕ (A (Fin.last (m + 2))).neg) ⊕
            (((A (Fin.last (m + 1)).castSucc).pos ⊕ (A (Fin.last (m + 1)).castSucc).neg) ⊕
              chainInterAbs A')) ≃
            Σ i : Fin (m + 2), (A i.castSucc).pos ⊕ (A i.succ).neg :=
        (Equiv.sumAssoc _ _ _).symm.trans
          ((((wireLeft (A 0) (A (Fin.last (m + 1)).castSucc)
                (A (Fin.last (m + 2)))).sumCongr (Equiv.refl (chainInterAbs A'))).trans
            ((sumAssocSwap _ _ (chainInterAbs A')).trans
              (((chainWireLeft A').sumCongr (Equiv.refl _)).trans σ₁.symm))))
      apply Equiv.ext
      intro x
      rcases x with (a | c) | ⟨j, b | b⟩
      · rfl
      · rfl
      · refine Fin.lastCases ?_ ?_ j b
        · intro b'
          change restL (Sum.inr (chainInterAbsSplit A ⟨Fin.last m, Sum.inl b'⟩)) =
            ⟨(Fin.last m).succ, Sum.inl b'⟩
          rw [chainInterAbsSplit_last]
          rfl
        · intro k b'
          change restL (Sum.inr (chainInterAbsSplit A ⟨k.castSucc, Sum.inl b'⟩)) =
            ⟨k.castSucc.succ, Sum.inl b'⟩
          rw [chainInterAbsSplit_castSucc]
          rfl
      · refine Fin.lastCases ?_ ?_ j b
        · intro b'
          change restL (Sum.inr (chainInterAbsSplit A ⟨Fin.last m, Sum.inr b'⟩)) =
            ⟨(Fin.last m).castSucc, Sum.inr b'⟩
          rw [chainInterAbsSplit_last]
          rfl
        · intro k b'
          change restL (Sum.inr (chainInterAbsSplit A ⟨k.castSucc, Sum.inr b'⟩)) =
            ⟨k.castSucc.castSucc, Sum.inr b'⟩
          rw [chainInterAbsSplit_castSucc]
          rfl
    have hR :
        ((σ₂.trans ((chainWireRight A').sumCongr (Equiv.refl _))).trans
          (((sumAssocSwap _ _ (chainInterAbs A')).symm.trans
            ((wireRight (A 0) (A (Fin.last (m + 1)).castSucc)
                (A (Fin.last (m + 2)))).sumCongr (Equiv.refl (chainInterAbs A')))).trans
            ((Equiv.sumAssoc _ _ _).trans
              ((Equiv.refl ((A 0).neg ⊕ (A (Fin.last (m + 2))).pos)).sumCongr
                (chainInterAbsSplit A).symm)))) =
          chainWireRight A := by
      let rest :
          ((Σ i : Fin (m + 1), (A' i.castSucc).neg ⊕ (A' i.succ).pos) ⊕
            ((A (Fin.last (m + 1)).castSucc).neg ⊕ (A (Fin.last (m + 2))).pos)) ≃
            ((A 0).neg ⊕ (A (Fin.last (m + 2))).pos) ⊕ chainInterAbs A :=
        ((chainWireRight A').sumCongr (Equiv.refl _)).trans
          (((sumAssocSwap _ _ (chainInterAbs A')).symm.trans
            ((wireRight (A 0) (A (Fin.last (m + 1)).castSucc)
                (A (Fin.last (m + 2)))).sumCongr (Equiv.refl (chainInterAbs A')))).trans
            ((Equiv.sumAssoc _ _ _).trans
              ((Equiv.refl ((A 0).neg ⊕ (A (Fin.last (m + 2))).pos)).sumCongr
                (chainInterAbsSplit A).symm)))
      ext x
      rcases x with ⟨i, a | c⟩
      · refine Fin.lastCases ?_ ?_ i a
        · intro a'
          change rest (σ₂ ⟨Fin.last (m + 1), Sum.inl a'⟩) = _
          rw [sigmaFinLastSplit_last]
          exact (chainWireRight_succ_inl A (Fin.last m) a').symm
        · intro k a'
          refine Fin.cases ?_ ?_ k a'
          · intro a₀
            change rest (σ₂ ⟨(0 : Fin (m + 1)).castSucc, Sum.inl a₀⟩) = _
            rw [sigmaFinLastSplit_castSucc]
            rfl
          · intro j aⱼ
            change rest (σ₂ ⟨j.succ.castSucc, Sum.inl aⱼ⟩) = _
            rw [sigmaFinLastSplit_castSucc]
            exact (chainWireRight_succ_inl A j.castSucc aⱼ).symm
      · refine Fin.lastCases ?_ ?_ i c
        · intro c'
          change rest (σ₂ ⟨Fin.last (m + 1), Sum.inr c'⟩) = _
          rw [sigmaFinLastSplit_last]
          exact (chainWireRight_last_inr A c').symm
        · intro k c'
          refine Fin.lastCases ?_ ?_ k c'
          · intro c₁
            change rest (σ₂ ⟨(Fin.last m).castSucc, Sum.inr c₁⟩) = _
            rw [sigmaFinLastSplit_castSucc]
            change (((sumAssocSwap _ _ (chainInterAbs A')).symm.trans
              ((wireRight (A 0) (A (Fin.last (m + 1)).castSucc)
                  (A (Fin.last (m + 2)))).sumCongr (Equiv.refl (chainInterAbs A')))).trans
              ((Equiv.sumAssoc _ _ _).trans
                ((Equiv.refl _).sumCongr (chainInterAbsSplit A).symm)))
              (Sum.inl (chainWireRight A' ⟨Fin.last m, Sum.inr c₁⟩)) = _
            rw [chainWireRight_last_inr]
            exact (chainWireRight_castSucc_inr A (Fin.last m) c₁).symm
          · intro j cⱼ
            change rest (σ₂ ⟨j.castSucc.castSucc, Sum.inr cⱼ⟩) = _
            rw [sigmaFinLastSplit_castSucc]
            change (((sumAssocSwap _ _ (chainInterAbs A')).symm.trans
              ((wireRight (A 0) (A (Fin.last (m + 1)).castSucc)
                  (A (Fin.last (m + 2)))).sumCongr (Equiv.refl (chainInterAbs A')))).trans
              ((Equiv.sumAssoc _ _ _).trans
                ((Equiv.refl _).sumCongr (chainInterAbsSplit A).symm)))
              (Sum.inl (chainWireRight A' ⟨j.castSucc, Sum.inr cⱼ⟩)) = _
            rw [chainWireRight_castSucc_inr]
            exact (chainWireRight_castSucc_inr A j.castSucc cⱼ).symm
    dsimp only [A'] at hcm hL hR ⊢
    rw [hcm, chainCombinedMatch, ← hL, ← hR]
    ext x
    rfl

end Cobordism

/-! ### Category `ZSet` and unsigned correspondence -/

section Category

open CategoryTheory

/-- The category `ZSet` of signed sets and cobordisms (`CategoryTheory.Category SignedSet`). -/
noncomputable instance instCategorySignedSet :
    Category.{u, u + 1} SignedSet.{u} where
  Hom := Cobordism
  id := Cobordism.id
  comp := Cobordism.comp
  id_comp := @Cobordism.id_comp
  comp_id := @Cobordism.comp_id
  assoc := @Cobordism.comp_assoc

namespace Cobordism

@[ext]
theorem hom_ext {A B : SignedSet.{u}} {f g : A ⟶ B} (h : f.toEquiv = g.toEquiv) : f = g :=
  Cobordism.ext h

@[simp]
theorem id_toEquiv' (A : SignedSet.{u}) :
    (𝟙 A : A ⟶ A).toEquiv = Equiv.sumComm A.pos A.neg :=
  by rfl

@[simp]
theorem comp_toEquiv' {A B C : SignedSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toEquiv = cancel (combinedMatch f g) :=
  by rfl

/-- Canonical equivalence between cobordisms `A ⟶ B` and matchings `A⁺ ≃ B⁺` when both
`A` and `B` are unsigned signed sets. -/
@[expose]
noncomputable def unsignedEquiv {A B : SignedSet.{u}} (hA : A.IsUnsigned) (hB : B.IsUnsigned) :
    (A ⟶ B) ≃ (A.pos ≃ B.pos) where
  toFun f :=
    (@Equiv.sumEmpty A.pos B.neg ((isUnsigned_iff B).mp hB)).symm.trans
      (f.toEquiv.trans (@Equiv.emptySum A.neg B.pos ((isUnsigned_iff A).mp hA)))
  invFun e :=
    ⟨(@Equiv.sumEmpty A.pos B.neg ((isUnsigned_iff B).mp hB)).trans
      (e.trans (@Equiv.emptySum A.neg B.pos ((isUnsigned_iff A).mp hA)).symm)⟩
  left_inv f := by
    have : IsEmpty A.neg := (isUnsigned_iff A).mp hA
    have : IsEmpty B.neg := (isUnsigned_iff B).mp hB
    ext x
    rcases x with a | b
    · cases hfa : f.toEquiv (Sum.inl a) with
      | inl a' => exact isEmptyElim a'
      | inr b' => simp [hfa]
    · exact isEmptyElim b
  right_inv e := by
    ext a
    simp

/-- Definitional expansion of `SignedSet.Cobordism.unsignedEquiv`. -/
theorem unsignedEquiv_def {A B : SignedSet.{u}} (hA : A.IsUnsigned) (hB : B.IsUnsigned)
    (f : A ⟶ B) :
    unsignedEquiv hA hB f =
      (@Equiv.sumEmpty A.pos B.neg ((isUnsigned_iff B).mp hB)).symm.trans
        (f.toEquiv.trans (@Equiv.emptySum A.neg B.pos ((isUnsigned_iff A).mp hA))) :=
  by rfl

@[simp]
theorem unsignedEquiv_apply {A B : SignedSet.{u}} (hA : A.IsUnsigned) (hB : B.IsUnsigned)
    (f : A ⟶ B) (a : A.pos) :
    unsignedEquiv hA hB f a =
      (@Equiv.emptySum A.neg B.pos ((isUnsigned_iff A).mp hA)) (f.toEquiv (Sum.inl a)) :=
  by rfl

@[simp]
theorem unsignedEquiv_symm_apply {A B : SignedSet.{u}} (hA : A.IsUnsigned) (hB : B.IsUnsigned)
    (e : A.pos ≃ B.pos) :
    ((unsignedEquiv hA hB).symm e).toEquiv =
      (@Equiv.sumEmpty A.pos B.neg ((isUnsigned_iff B).mp hB)).trans
        (e.trans (@Equiv.emptySum A.neg B.pos ((isUnsigned_iff A).mp hA)).symm) :=
  by rfl

/-- Specialization of `unsignedEquiv` to `SignedSet.ofUnsigned` objects. -/
@[expose]
noncomputable def ofUnsignedEquiv (X Y : FintypeCat.{u}) :
    (ofUnsigned X ⟶ ofUnsigned Y) ≃ (X ≃ Y) :=
  unsignedEquiv (isUnsigned_ofUnsigned X) (isUnsigned_ofUnsigned Y)

@[simp]
theorem ofUnsignedEquiv_apply (X Y : FintypeCat.{u})
    (f : ofUnsigned X ⟶ ofUnsigned Y) (x : X) :
    ofUnsignedEquiv X Y f x =
      (@Equiv.emptySum (ofUnsigned X).neg (ofUnsigned Y).pos
        ((isUnsigned_iff (ofUnsigned X)).mp (isUnsigned_ofUnsigned X)))
        (f.toEquiv (Sum.inl x)) :=
  by rfl

@[simp]
theorem ofUnsignedEquiv_symm_apply (X Y : FintypeCat.{u}) (e : X ≃ Y) :
    ((ofUnsignedEquiv X Y).symm e).toEquiv =
      (@Equiv.sumEmpty (ofUnsigned X).pos (ofUnsigned Y).neg
        ((isUnsigned_iff (ofUnsigned Y)).mp (isUnsigned_ofUnsigned Y))).trans
        (e.trans (@Equiv.emptySum (ofUnsigned X).neg (ofUnsigned Y).pos
          ((isUnsigned_iff (ofUnsigned X)).mp (isUnsigned_ofUnsigned X))).symm) :=
  by rfl

/-- The unsigned matching of the identity cobordism on an unsigned signed set `A` is
`Equiv.refl`. -/
theorem unsignedEquiv_id {A : SignedSet.{u}} (hA : A.IsUnsigned) :
    unsignedEquiv hA hA (𝟙 A) = Equiv.refl A.pos := by
  ext a
  simp

/-- Specialization of `unsignedEquiv_id` to `SignedSet.ofUnsigned`. -/
theorem ofUnsignedEquiv_id (X : FintypeCat.{u}) :
    ofUnsignedEquiv X X (𝟙 (ofUnsigned X)) = Equiv.refl X :=
  unsignedEquiv_id (isUnsigned_ofUnsigned X)

/-- Functoriality on unsigned objects: `|f ≫ g| = |f| ≫ |g|` for cobordisms between unsigned
signed sets. -/
theorem unsignedEquiv_comp {A B C : SignedSet.{u}}
    (hA : A.IsUnsigned) (hB : B.IsUnsigned) (hC : C.IsUnsigned)
    (f : A ⟶ B) (g : B ⟶ C) :
    unsignedEquiv hA hC (f ≫ g) = (unsignedEquiv hA hB f).trans (unsignedEquiv hB hC g) := by
  have : IsEmpty A.neg := (isUnsigned_iff A).mp hA
  have : IsEmpty B.neg := (isUnsigned_iff B).mp hB
  have : IsEmpty C.neg := (isUnsigned_iff C).mp hC
  ext a
  rcases hfa : f.toEquiv (Sum.inl a) with a' | b
  · exact isEmptyElim a'
  · rcases hgb : g.toEquiv (Sum.inl b) with b' | c
    · exact isEmptyElim b'
    · have hcancel :
          cancel (combinedMatch f g) (Sum.inl a) = Sum.inr c := by
        refine (cancel_apply_eq_iff _ (Sum.inl a)).mpr ⟨1, ?_, ?_⟩
        · simp [hfa, hgb]
        · intro k hk
          cases k with
          | zero => simp [hfa]
          | succ _ => omega
      simp [hfa, hgb, hcancel]

/-- Specialization of `unsignedEquiv_comp` to `SignedSet.ofUnsigned`. -/
theorem ofUnsignedEquiv_comp (X Y Z : FintypeCat.{u})
    (f : ofUnsigned X ⟶ ofUnsigned Y) (g : ofUnsigned Y ⟶ ofUnsigned Z) :
    ofUnsignedEquiv X Z (f ≫ g) = (ofUnsignedEquiv X Y f).trans (ofUnsignedEquiv Y Z g) :=
  unsignedEquiv_comp (isUnsigned_ofUnsigned X) (isUnsigned_ofUnsigned Y)
    (isUnsigned_ofUnsigned Z) f g

/-- Unsigned-endpoints consequence of chain associativity: when `A 0` and `A (Fin.last (m + 1))`
are unsigned, extracting the unsigned matching from `cancel (chainCombinedMatch A f)` equals the
unsigned matching of `compChain A f`. -/
theorem unsignedEquiv_compChain {m : ℕ} (A : Fin (m + 2) → SignedSet.{u})
    (f : ∀ i : Fin (m + 1), Cobordism (A i.castSucc) (A i.succ))
    (h₀ : (A 0).IsUnsigned) (hₙ : (A (Fin.last (m + 1))).IsUnsigned) :
    unsignedEquiv h₀ hₙ (compChain A f) =
      (@Equiv.sumEmpty (A 0).pos (A (Fin.last (m + 1))).neg
          ((isUnsigned_iff _).mp hₙ)).symm.trans
        ((cancel (chainCombinedMatch A f)).trans
          (@Equiv.emptySum (A 0).neg (A (Fin.last (m + 1))).pos
            ((isUnsigned_iff _).mp h₀))) := by
  rw [unsignedEquiv_def, compChain_toEquiv]

/-- Unsigned-endpoints consequence expressed as a single `cancel` over `chainInterAbs A`. -/
theorem unsignedEquiv_compChain_eq_cancel {m : ℕ} (A : Fin (m + 2) → SignedSet.{u})
    (f : ∀ i : Fin (m + 1), Cobordism (A i.castSucc) (A i.succ))
    (h₀ : (A 0).IsUnsigned) (hₙ : (A (Fin.last (m + 1))).IsUnsigned) :
    unsignedEquiv h₀ hₙ (compChain A f) =
      cancel
        ((((@Equiv.sumEmpty (A 0).pos (A (Fin.last (m + 1))).neg
              ((isUnsigned_iff _).mp hₙ)).symm).sumCongr (Equiv.refl (chainInterAbs A))).trans
          ((chainCombinedMatch A f).trans
            ((@Equiv.emptySum (A 0).neg (A (Fin.last (m + 1))).pos
              ((isUnsigned_iff _).mp h₀)).sumCongr (Equiv.refl (chainInterAbs A))))) := by
  rw [unsignedEquiv_compChain A f h₀ hₙ, cancel_conj_left]

/-! ### Structural rewiring calculus (`ofEquiv` and `isoOfEquiv`) -/

/-- Structural cobordism induced by separate equivalences on the positive and negative parts. -/
@[expose]
def ofEquiv {A B : SignedSet.{u}} (ePos : A.pos ≃ B.pos) (eNeg : A.neg ≃ B.neg) : A ⟶ B :=
  ⟨(ePos.sumCongr eNeg.symm).trans (Equiv.sumComm B.pos A.neg)⟩

@[simp]
theorem ofEquiv_toEquiv {A B : SignedSet.{u}} (ePos : A.pos ≃ B.pos) (eNeg : A.neg ≃ B.neg) :
    (ofEquiv ePos eNeg).toEquiv = (ePos.sumCongr eNeg.symm).trans (Equiv.sumComm B.pos A.neg) :=
  by rfl

@[simp]
theorem ofEquiv_refl (A : SignedSet.{u}) :
    ofEquiv (Equiv.refl A.pos) (Equiv.refl A.neg) = 𝟙 A := by
  ext x
  cases x <;> rfl

/-- Left composition of a structural rewiring `ofEquiv` with a cobordism `f`. -/
theorem ofEquiv_comp {A B C : SignedSet.{u}}
    (ePos : A.pos ≃ B.pos) (eNeg : A.neg ≃ B.neg) (f : B ⟶ C) :
    ofEquiv ePos eNeg ≫ f =
      ⟨(ePos.sumCongr (Equiv.refl C.neg)).trans
        (f.toEquiv.trans (eNeg.symm.sumCongr (Equiv.refl C.pos)))⟩ := by
  ext x
  simp only [comp_toEquiv']
  rcases x with a | c
  · cases hfa : f.toEquiv (Sum.inl (ePos a)) with
    | inl b' =>
      refine (cancel_apply_eq_iff _ (Sum.inl a)).mpr ⟨2, ?_, ?_⟩
      · simp [Function.iterate_succ_apply', hfa]
      · intro k hk
        cases k with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp [hfa]
          | succ _ => omega
    | inr c' =>
      refine (cancel_apply_eq_iff _ (Sum.inl a)).mpr ⟨1, ?_, ?_⟩
      · simp [hfa]
      · intro k hk
        cases k with
        | zero => simp
        | succ _ => omega
  · cases hfc : f.toEquiv (Sum.inr c) with
    | inl b' =>
      refine (cancel_apply_eq_iff _ (Sum.inr c)).mpr ⟨1, ?_, ?_⟩
      · simp [hfc]
      · intro k hk
        cases k with
        | zero => simp [hfc]
        | succ _ => omega
    | inr c' =>
      exact cancel_apply_of_inl (by simp [hfc])

/-- Right composition of a cobordism `f` with a structural rewiring `ofEquiv`. -/
theorem comp_ofEquiv {A B C : SignedSet.{u}}
    (f : A ⟶ B) (ePos : B.pos ≃ C.pos) (eNeg : B.neg ≃ C.neg) :
    f ≫ ofEquiv ePos eNeg =
      ⟨((Equiv.refl A.pos).sumCongr eNeg.symm).trans
        (f.toEquiv.trans ((Equiv.refl A.neg).sumCongr ePos))⟩ := by
  ext x
  simp only [comp_toEquiv']
  rcases x with a | c
  · cases hfa : f.toEquiv (Sum.inl a) with
    | inl a' =>
      exact cancel_apply_of_inl (by simp [hfa])
    | inr b' =>
      refine (cancel_apply_eq_iff _ (Sum.inl a)).mpr ⟨1, ?_, ?_⟩
      · simp [hfa]
      · intro k hk
        cases k with
        | zero => simp [hfa]
        | succ _ => omega
  · cases hfc : f.toEquiv (Sum.inr (eNeg.symm c)) with
    | inl a' =>
      refine (cancel_apply_eq_iff _ (Sum.inr c)).mpr ⟨1, ?_, ?_⟩
      · simp [hfc]
      · intro k hk
        cases k with
        | zero => simp
        | succ _ => omega
    | inr b' =>
      refine (cancel_apply_eq_iff _ (Sum.inr c)).mpr ⟨2, ?_, ?_⟩
      · simp [Function.iterate_succ_apply', hfc]
      · intro k hk
        cases k with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp [hfc]
          | succ _ => omega

@[simp]
theorem ofEquiv_comp_ofEquiv {A B C : SignedSet.{u}}
    (ePos₁ : A.pos ≃ B.pos) (eNeg₁ : A.neg ≃ B.neg)
    (ePos₂ : B.pos ≃ C.pos) (eNeg₂ : B.neg ≃ C.neg) :
    ofEquiv ePos₁ eNeg₁ ≫ ofEquiv ePos₂ eNeg₂ =
      ofEquiv (ePos₁.trans ePos₂) (eNeg₁.trans eNeg₂) := by
  rw [ofEquiv_comp]
  ext x
  cases x <;> simp

end Cobordism

/-- Isomorphism in `ZSet` induced by separate equivalences on the positive and negative parts. -/
@[expose]
noncomputable def isoOfEquiv {A B : SignedSet.{u}} (ePos : A.pos ≃ B.pos) (eNeg : A.neg ≃ B.neg) :
    A ≅ B where
  hom := Cobordism.ofEquiv ePos eNeg
  inv := Cobordism.ofEquiv ePos.symm eNeg.symm
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
theorem isoOfEquiv_hom {A B : SignedSet.{u}} (ePos : A.pos ≃ B.pos) (eNeg : A.neg ≃ B.neg) :
    (isoOfEquiv ePos eNeg).hom = Cobordism.ofEquiv ePos eNeg :=
  by rfl

@[simp]
theorem isoOfEquiv_inv {A B : SignedSet.{u}} (ePos : A.pos ≃ B.pos) (eNeg : A.neg ≃ B.neg) :
    (isoOfEquiv ePos eNeg).inv = Cobordism.ofEquiv ePos.symm eNeg.symm :=
  by rfl

/-- Concrete witness that `SignedSet` (`ZSet`) is not a groupoid: the canonical cobordism
`0 ⟶ ⟨PUnit, PUnit⟩` has no left inverse, illustrating that `A - A` is not isomorphic to `0`. -/
theorem exists_cobordism_not_isIso :
    ∃ (A B : SignedSet.{u}) (f : A ⟶ B), ¬ CategoryTheory.IsIso f := by
  let B := mkOfType PUnit.{u + 1} PUnit.{u + 1}
  let f : (0 : SignedSet.{u}) ⟶ B := ⟨Equiv.refl _⟩
  refine ⟨0, B, f, ?_⟩
  intro hIso
  have hinv := CategoryTheory.IsIso.inv_hom_id f
  let g : B ⟶ 0 := CategoryTheory.inv f
  have hval := congrArg (fun k : B ⟶ B ↦ Cobordism.toEquiv k (Sum.inl PUnit.unit)) hinv
  change Cobordism.toEquiv (g ≫ f) (Sum.inl PUnit.unit) =
    Cobordism.toEquiv (𝟙 B) (Sum.inl PUnit.unit) at hval
  have hg : Cobordism.toEquiv g (Sum.inl PUnit.unit) = Sum.inl PUnit.unit := by
    cases h : Cobordism.toEquiv g (Sum.inl PUnit.unit) with
    | inl u => rfl
    | inr e => exact PEmpty.elim e
  have hcomp : Cobordism.toEquiv (g ≫ f) (Sum.inl PUnit.unit) = Sum.inl PUnit.unit := by
    rw [Cobordism.comp_toEquiv']
    apply cancel_apply_of_inl
    change Cobordism.wireRight B 0 B (Sum.inl (Cobordism.toEquiv g (Sum.inl PUnit.unit))) =
      Sum.inl (Sum.inl PUnit.unit)
    rw [hg]
    rfl
  rw [hcomp, Cobordism.id_toEquiv'] at hval
  cases hval

end Category

end SignedSet

section Embedding

open CategoryTheory

/-- The category $\mathbf{ZSet}$ of signed sets and cobordisms. -/
abbrev ZSet := SignedSet.{u}

/-- The canonical full and faithful embedding `NSet ⥤ ZSet` sending a finite set `X` to
`⟨X, ∅⟩` and a bijection to the corresponding cobordism. -/
noncomputable def nsetToZSet : NSet.{u} ⥤ SignedSet.{u} where
  obj X := SignedSet.ofUnsigned X.of
  map {X Y} f := (SignedSet.Cobordism.ofUnsignedEquiv X.of Y.of).symm (NSet.equivOfHom f)
  map_id X := by
    rw [NSet.equivOfHom_id]
    exact (SignedSet.Cobordism.ofUnsignedEquiv X.of X.of).symm_apply_eq.mpr
      (SignedSet.Cobordism.ofUnsignedEquiv_id X.of).symm
  map_comp {X Y Z} f g := by
    rw [NSet.equivOfHom_comp]
    apply (SignedSet.Cobordism.ofUnsignedEquiv X.of Z.of).injective
    rw [Equiv.apply_symm_apply, SignedSet.Cobordism.ofUnsignedEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Fullness of the canonical embedding `NSet ⥤ ZSet`. -/
instance instFullNsetToZSet : nsetToZSet.{u}.Full where
  map_surjective {X Y} f :=
    ⟨NSet.homOfEquiv (SignedSet.Cobordism.ofUnsignedEquiv X.of Y.of f), by
      dsimp only [nsetToZSet]
      rw [NSet.equivOfHom_homOfEquiv]
      exact Equiv.symm_apply_apply (SignedSet.Cobordism.ofUnsignedEquiv X.of Y.of) f⟩

/-- Faithfulness of the canonical embedding `NSet ⥤ ZSet`. -/
instance instFaithfulNsetToZSet : nsetToZSet.{u}.Faithful where
  map_injective {X Y} {f g} h := by
    dsimp only [nsetToZSet] at h
    have heq := (SignedSet.Cobordism.ofUnsignedEquiv X.of Y.of).symm.injective h
    exact (congrArg NSet.homOfEquiv heq).trans (by simp) |>.symm.trans (by simp) |>.symm

end Embedding

end Papers.arxiv_1907_09015
