module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cécilia Pradic, Chad E. Brown,
   "Cantor-Bernstein implies Excluded Middle", arXiv:1904.09193 (v3),
   https://arxiv.org/abs/1904.09193. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_09193.ConstructiveSet
import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Elementary Surjection Example and Banaschewski–Brümmer Cantor–Bernstein

Constructive formalization on `ZFSet.{u}` of Sections 1 and 2 of Pradic and Brown's
"Cantor-Bernstein implies Excluded Middle" (`arXiv:1904.09193v3`). All declarations in this
module are tagged `@[constructive_zf]` and avoid `Classical.choice` entirely (relying only on
`propext` and `Quot.sound`, within standard Lean axioms).

## Main declarations

* `surjFunc_of_injFunc_of_nonempty`, `injSurjPrinciple_of_excludedMiddle`: assuming internal
  excluded middle (`excludedMiddleZF`), every injection from a nonempty set `A` into `B`
  yields a surjection `B → A` (Proposition 1.1).
* `elemInjection`, `elemInjection_def`, `pair_mem_elemInjection_iff`,
  `isInjFunc_elemInjection`: canonical injection `A + 1 → 2` for `A ⊆ 1`.
* `excludedMiddleZF_of_injSurjPrinciple`, `injSurjPrinciple_iff_excludedMiddleZF`: converse
  derivation of `excludedMiddleZF` from `InjSurjPrinciple` (Proposition 1.2) and their
  equivalence.
* `natToSumOmega`, `natToSumOmega_def`, `pair_mem_natToSumOmega_iff`,
  `isInjFunc_natToSumOmega`: canonical injection `ℕ → A + ℕ` inside `ZFSet`.
* `sumOmegaToNat`, `sumOmegaToNat_def`, `pair_mem_sumOmegaToNat_iff`,
  `isInjFunc_sumOmegaToNat`: canonical map `A + ℕ → ℕ`, injective when `A ⊆ 1`.
* `excludedMiddleZF_of_cbbb`: proof that the Banaschewski–Brümmer strengthened
  Cantor–Bernstein principle (`CantorBernsteinBB`, Definition 2.1) implies `excludedMiddleZF`
  (Theorem 2.2).

## Source correspondence

Corresponds to Section 1 ("An elementary set-theoretic statement implying `EM`":
Proposition 1.1 and Proposition 1.2) and Section 2 ("Reversing
Cantor–Bernstein–Banaschewski–Brümmer": Definition 2.1 and Theorem 2.2) in
`arXiv:1904.09193v3` (`cbemf.tex`).
-/

@[expose] public section

namespace Papers.arxiv_1904_09193

universe u

/-! ### Section 1: An elementary set-theoretic statement implying `EM` -/

/-- Given internal ZF excluded middle (`excludedMiddleZF`), any injective ZF function from a
nonempty set `A` to `B` gives rise to a surjective ZF function `B → A`. -/
@[constructive_zf]
theorem surjFunc_of_injFunc_of_nonempty (hem : excludedMiddleZF.{u})
    {A B f : ZFSet.{u}} (hA : A.Nonempty) (hf : IsInjFunc A B f) :
    ∃ g, IsSurjFunc B A g := by
  rcases hA with ⟨d, hd⟩
  have hprop : ∀ P : Prop, P ∨ ¬ P := excludedMiddleZF_iff_forall_prop.mp hem
  let rel : ZFSet.{u} → ZFSet.{u} → Prop := fun y x =>
    ZFSet.pair x y ∈ f ∨ ((¬ ∃ x' ∈ A, ZFSet.pair x' y ∈ f) ∧ x = d)
  let g : ZFSet.{u} := ZFSet.pairSep rel B A
  have hg_func : ZFSet.IsFunc B A g := by
    refine isFunc_of_pairSep fun y _ => ?_
    rcases hprop (∃ x ∈ A, ZFSet.pair x y ∈ f) with ⟨x, hx, hxy⟩ | hnone
    · refine ⟨x, hx, Or.inl hxy, ?_⟩
      rintro x' _ (hx'y | ⟨hno, _⟩)
      · exact hf.inj hx'y hxy
      · exact False.elim (hno ⟨x, hx, hxy⟩)
    · refine ⟨d, hd, Or.inr ⟨hnone, rfl⟩, ?_⟩
      rintro x' hx' (hx'y | ⟨_, rfl⟩)
      · exact False.elim (hnone ⟨x', hx', hx'y⟩)
      · rfl
  refine ⟨g, isSurjFunc_def.mpr ⟨hg_func, fun x hx => ?_⟩⟩
  rcases exists_of_isFunc hf.isFunc hx with ⟨y, hy, hxy⟩
  exact ⟨y, hy, mem_pairSep_iff.mpr ⟨y, hy, x, hx, rfl, Or.inl hxy⟩⟩

/-- Internal ZF excluded middle implies the injection-to-surjection principle
(`InjSurjPrinciple`). -/
@[constructive_zf]
theorem injSurjPrinciple_of_excludedMiddle (hem : excludedMiddleZF.{u}) :
    InjSurjPrinciple.{u} :=
  fun _ _ hA ⟨_, hf⟩ => surjFunc_of_injFunc_of_nonempty hem hA hf

/-- Canonical injection `A + 1 → 2` for `A ⊆ 1`, sending `inl 0 ↦ 0` and `inr 0 ↦ 1`. -/
@[constructive_zf]
def elemInjection (A : ZFSet.{u}) (_hA : A ⊆ oneSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep
    (fun x y => (x = inlSet zeroSet.{u} ∧ y = zeroSet.{u}) ∨
      (x = inrSet zeroSet.{u} ∧ y = oneSet.{u}))
    (sumSet A oneSet.{u}) twoSet.{u}

/-- Unfolding lemma for `elemInjection`. -/
@[constructive_zf]
theorem elemInjection_def (A : ZFSet.{u}) (hA : A ⊆ oneSet.{u}) :
    elemInjection A hA =
      ZFSet.pairSep
        (fun x y => (x = inlSet zeroSet.{u} ∧ y = zeroSet.{u}) ∨
          (x = inrSet zeroSet.{u} ∧ y = oneSet.{u}))
        (sumSet A oneSet.{u}) twoSet.{u} :=
  rfl

/-- Pair membership characterization for `elemInjection A hA`. -/
@[constructive_zf]
theorem pair_mem_elemInjection_iff {A : ZFSet.{u}} (hA : A ⊆ oneSet.{u})
    {x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ elemInjection A hA ↔
      (zeroSet.{u} ∈ A ∧ x = inlSet zeroSet.{u} ∧ y = zeroSet.{u}) ∨
        (x = inrSet zeroSet.{u} ∧ y = oneSet.{u}) := by
  rw [elemInjection_def, mem_pairSep_iff]
  constructor
  · rintro ⟨x', hx', y', _, heq, hrel⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨inlSet_mem_sumSet.mp hx', rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨hzA, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨inlSet zeroSet.{u}, inlSet_mem_sumSet.mpr hzA, zeroSet.{u},
        zeroSet_mem_twoSet, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨inrSet zeroSet.{u}, inrSet_mem_sumSet.mpr zeroSet_mem_oneSet,
        oneSet.{u}, oneSet_mem_twoSet, rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- For `A ⊆ 1`, `elemInjection A hA` is an injective ZF function `A + 1 → 2`. -/
@[constructive_zf]
theorem isInjFunc_elemInjection (A : ZFSet.{u}) (hA : A ⊆ oneSet.{u}) :
    IsInjFunc (sumSet A oneSet.{u}) twoSet.{u} (elemInjection A hA) := by
  have hfunc : ZFSet.IsFunc (sumSet A oneSet.{u}) twoSet.{u} (elemInjection A hA) := by
    rw [elemInjection_def]
    refine isFunc_of_pairSep fun x hx => ?_
    rcases mem_sumSet_iff.mp hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · have ha0 : a = zeroSet.{u} := mem_oneSet_iff.mp (hA ha)
      subst ha0
      refine ⟨zeroSet.{u}, zeroSet_mem_twoSet, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro y _ (⟨_, rfl⟩ | ⟨hne, _⟩)
      · rfl
      · exact False.elim (inlSet_ne_inrSet zeroSet.{u} zeroSet.{u} hne)
    · have hb0 : b = zeroSet.{u} := mem_oneSet_iff.mp hb
      subst hb0
      refine ⟨oneSet.{u}, oneSet_mem_twoSet, Or.inr ⟨rfl, rfl⟩, ?_⟩
      rintro y _ (⟨hne, _⟩ | ⟨_, rfl⟩)
      · exact False.elim (inrSet_ne_inlSet zeroSet.{u} zeroSet.{u} hne)
      · rfl
  refine isInjFunc_def.mpr ⟨hfunc, fun x₁ _ x₂ _ y h₁ h₂ => ?_⟩
  rcases (pair_mem_elemInjection_iff hA).mp h₁ with ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases (pair_mem_elemInjection_iff hA).mp h₂ with ⟨_, rfl, _⟩ | ⟨rfl, hy⟩
    · rfl
    · exact False.elim (zeroSet_ne_oneSet hy)
  · rcases (pair_mem_elemInjection_iff hA).mp h₂ with ⟨_, rfl, hy⟩ | ⟨rfl, _⟩
    · exact False.elim (oneSet_ne_zeroSet hy)
    · rfl

/-- The injection-to-surjection principle implies internal ZF excluded middle. -/
@[constructive_zf]
theorem excludedMiddleZF_of_injSurjPrinciple :
    InjSurjPrinciple.{u} → excludedMiddleZF.{u} := by
  intro hinj p hp
  have hp_sub : p ⊆ oneSet.{u} := mem_omegaProp_iff.mp hp
  have hne : (sumSet p oneSet.{u}).Nonempty :=
    sumSet_nonempty_right ⟨zeroSet.{u}, zeroSet_mem_oneSet⟩
  rcases hinj (sumSet p oneSet.{u}) twoSet.{u} hne
      ⟨elemInjection p hp_sub, isInjFunc_elemInjection p hp_sub⟩ with
    ⟨g, hgsurj⟩
  rcases exists_of_isFunc hgsurj.isFunc zeroSet_mem_twoSet with ⟨y₀, hy₀, hpair₀⟩
  rcases exists_of_isFunc hgsurj.isFunc oneSet_mem_twoSet with ⟨y₁, hy₁, hpair₁⟩
  rcases mem_sumSet_iff.mp hy₀ with ⟨a₀, ha₀, rfl⟩ | ⟨b₀, _, rfl⟩
  · have ha0 : a₀ = zeroSet.{u} := mem_oneSet_iff.mp (hp_sub ha₀)
    refine Or.inl (ZFSet.ext fun x => ⟨fun hx => hp_sub hx, fun hx => ?_⟩)
    rw [mem_oneSet_iff.mp hx, ← ha0]
    exact ha₀
  · rcases mem_sumSet_iff.mp hy₁ with ⟨a₁, ha₁, rfl⟩ | ⟨b₁, _, rfl⟩
    · have ha1 : a₁ = zeroSet.{u} := mem_oneSet_iff.mp (hp_sub ha₁)
      refine Or.inl (ZFSet.ext fun x => ⟨fun hx => hp_sub hx, fun hx => ?_⟩)
      rw [mem_oneSet_iff.mp hx, ← ha1]
      exact ha₁
    · refine Or.inr fun hpeq => ?_
      have hz_p : zeroSet.{u} ∈ p := by
        rw [hpeq]
        exact zeroSet_mem_oneSet
      rcases hgsurj.surj (inlSet_mem_sumSet.mpr hz_p) with ⟨i, hi, hipair⟩
      rcases mem_twoSet_iff.mp hi with rfl | rfl
      · exact inlSet_ne_inrSet zeroSet.{u} b₀
          (eq_of_pair_mem_isFunc hgsurj.isFunc hipair hpair₀)
      · exact inlSet_ne_inrSet zeroSet.{u} b₁
          (eq_of_pair_mem_isFunc hgsurj.isFunc hipair hpair₁)

/-- The injection-to-surjection principle is constructively equivalent to internal ZF
excluded middle. -/
@[constructive_zf]
theorem injSurjPrinciple_iff_excludedMiddleZF :
    InjSurjPrinciple.{u} ↔ excludedMiddleZF.{u} :=
  ⟨excludedMiddleZF_of_injSurjPrinciple, injSurjPrinciple_of_excludedMiddle⟩

/-! ### Section 2: Reversing Cantor–Bernstein–Banaschewski–Brümmer -/

/-- Canonical injection `ℕ → A + ℕ` inside `ZFSet` sending `n ↦ inr n`. -/
@[constructive_zf]
def natToSumOmega (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun n y => y = inrSet n) ZFSet.omega.{u} (sumSet A ZFSet.omega.{u})

/-- Unfolding lemma for `natToSumOmega`. -/
@[constructive_zf]
theorem natToSumOmega_def (A : ZFSet.{u}) :
    natToSumOmega A =
      ZFSet.pairSep (fun n y => y = inrSet n) ZFSet.omega.{u} (sumSet A ZFSet.omega.{u}) :=
  rfl

/-- Pair membership characterization for `natToSumOmega A`. -/
@[constructive_zf]
theorem pair_mem_natToSumOmega_iff {A n y : ZFSet.{u}} :
    ZFSet.pair n y ∈ natToSumOmega A ↔ n ∈ ZFSet.omega.{u} ∧ y = inrSet n := by
  rw [natToSumOmega_def, mem_pairSep_iff]
  constructor
  · rintro ⟨n', hn', y', _, heq, rfl⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, hy⟩
    exact ⟨hn', hy⟩
  · rintro ⟨hn, rfl⟩
    exact ⟨n, hn, inrSet n, inrSet_mem_sumSet.mpr hn, rfl, rfl⟩

/-- `natToSumOmega A` is an injective ZF function `ℕ → A + ℕ`. -/
@[constructive_zf]
theorem isInjFunc_natToSumOmega (A : ZFSet.{u}) :
    IsInjFunc ZFSet.omega.{u} (sumSet A ZFSet.omega.{u}) (natToSumOmega A) := by
  have hfunc : ZFSet.IsFunc ZFSet.omega.{u} (sumSet A ZFSet.omega.{u}) (natToSumOmega A) := by
    rw [natToSumOmega_def]
    exact isFunc_of_pairSep fun n hn =>
      ⟨inrSet n, inrSet_mem_sumSet.mpr hn, rfl, fun _ _ hy => hy⟩
  refine isInjFunc_def.mpr ⟨hfunc, fun n₁ _ n₂ _ y h₁ h₂ => ?_⟩
  have hy₁ : y = inrSet n₁ := (pair_mem_natToSumOmega_iff.mp h₁).2
  have hy₂ : y = inrSet n₂ := (pair_mem_natToSumOmega_iff.mp h₂).2
  exact inrSet_inj.mp (hy₁.symm.trans hy₂)

/-- Canonical map `A + ℕ → ℕ` inside `ZFSet` sending `inl a ↦ ∅` for `a ∈ A` and
`inr n ↦ insert n n`. -/
@[constructive_zf]
def sumOmegaToNat (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep
    (fun y z => (∃ a ∈ A, y = inlSet a ∧ z = ∅) ∨
      (∃ n ∈ ZFSet.omega.{u}, y = inrSet n ∧ z = insert n n))
    (sumSet A ZFSet.omega.{u}) ZFSet.omega.{u}

/-- Unfolding lemma for `sumOmegaToNat`. -/
@[constructive_zf]
theorem sumOmegaToNat_def (A : ZFSet.{u}) :
    sumOmegaToNat A =
      ZFSet.pairSep
        (fun y z => (∃ a ∈ A, y = inlSet a ∧ z = ∅) ∨
          (∃ n ∈ ZFSet.omega.{u}, y = inrSet n ∧ z = insert n n))
        (sumSet A ZFSet.omega.{u}) ZFSet.omega.{u} :=
  rfl

/-- Pair membership characterization for `sumOmegaToNat A`. -/
@[constructive_zf]
theorem pair_mem_sumOmegaToNat_iff {A y z : ZFSet.{u}} :
    ZFSet.pair y z ∈ sumOmegaToNat A ↔
      (∃ a ∈ A, y = inlSet a ∧ z = ∅) ∨
        (∃ n ∈ ZFSet.omega.{u}, y = inrSet n ∧ z = insert n n) := by
  rw [sumOmegaToNat_def, mem_pairSep_iff]
  constructor
  · rintro ⟨y', _, z', _, heq, hrel⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact hrel
  · rintro (⟨a, ha, rfl, rfl⟩ | ⟨n, hn, rfl, rfl⟩)
    · exact ⟨inlSet a, inlSet_mem_sumSet.mpr ha, ∅, ZFSet.omega_zero, rfl,
        Or.inl ⟨a, ha, rfl, rfl⟩⟩
    · exact ⟨inrSet n, inrSet_mem_sumSet.mpr hn, insert n n, ZFSet.omega_succ hn, rfl,
        Or.inr ⟨n, hn, rfl, rfl⟩⟩

/-- For `A ⊆ 1`, `sumOmegaToNat A` is an injective ZF function `A + ℕ → ℕ`. -/
@[constructive_zf]
theorem isInjFunc_sumOmegaToNat (A : ZFSet.{u}) (hA : A ⊆ oneSet.{u}) :
    IsInjFunc (sumSet A ZFSet.omega.{u}) ZFSet.omega.{u} (sumOmegaToNat A) := by
  have hfunc : ZFSet.IsFunc (sumSet A ZFSet.omega.{u}) ZFSet.omega.{u} (sumOmegaToNat A) := by
    rw [sumOmegaToNat_def]
    refine isFunc_of_pairSep fun y hy => ?_
    rcases mem_sumSet_iff.mp hy with ⟨a, ha, rfl⟩ | ⟨n, hn, rfl⟩
    · refine ⟨∅, ZFSet.omega_zero, Or.inl ⟨a, ha, rfl, rfl⟩, ?_⟩
      rintro z _ (⟨_, _, _, rfl⟩ | ⟨n, _, hne, _⟩)
      · rfl
      · exact False.elim (inlSet_ne_inrSet a n hne)
    · refine ⟨insert n n, ZFSet.omega_succ hn, Or.inr ⟨n, hn, rfl, rfl⟩, ?_⟩
      rintro z _ (⟨a, _, hne, _⟩ | ⟨n', _, heq, rfl⟩)
      · exact False.elim (inrSet_ne_inlSet n a hne)
      · rw [inrSet_inj.mp heq]
  refine isInjFunc_def.mpr ⟨hfunc, fun y₁ _ y₂ _ z h₁ h₂ => ?_⟩
  rcases pair_mem_sumOmegaToNat_iff.mp h₁ with
      ⟨a₁, ha₁, rfl, rfl⟩ | ⟨n₁, _, rfl, rfl⟩ <;>
    rcases pair_mem_sumOmegaToNat_iff.mp h₂ with
      ⟨a₂, ha₂, rfl, hz⟩ | ⟨n₂, _, rfl, hz⟩
  · rw [mem_oneSet_iff.mp (hA ha₁), mem_oneSet_iff.mp (hA ha₂)]
  · exact False.elim (insert_self_ne_empty n₂ hz.symm)
  · exact False.elim (insert_self_ne_empty n₁ hz)
  · rw [insert_self_inj hz]

/-- The Banaschewski–Brümmer strengthened Cantor–Bernstein principle implies internal ZF
excluded middle. -/
@[constructive_zf]
theorem excludedMiddleZF_of_cbbb : CantorBernsteinBB.{u} → excludedMiddleZF.{u} := by
  intro hcbbb
  refine excludedMiddleZF_iff_forall_prop.mpr fun P => ?_
  let A : ZFSet.{u} := propSubsingleton.{u} P
  have hA : A ⊆ oneSet.{u} := propSubsingleton_subset_oneSet P
  rcases hcbbb ZFSet.omega.{u} (sumSet A ZFSet.omega.{u}) (natToSumOmega A)
      (sumOmegaToNat A) (isInjFunc_natToSumOmega A) (isInjFunc_sumOmegaToNat A hA) with
    ⟨h, hbij, hmatch⟩
  rcases exists_of_isFunc hbij.isFunc ZFSet.omega_zero with ⟨y₀, hy₀, h0y₀⟩
  rcases mem_sumSet_iff.mp hy₀ with ⟨a, ha, rfl⟩ | ⟨n, _, rfl⟩
  · exact Or.inl (mem_propSubsingleton_iff.mp ha).2
  · refine Or.inr fun hP => ?_
    have hzA : zeroSet.{u} ∈ A := (zeroSet_mem_propSubsingleton_iff P).mpr hP
    have hinl : inlSet zeroSet.{u} ∈ sumSet A ZFSet.omega.{u} :=
      inlSet_mem_sumSet.mpr hzA
    rcases hbij.isSurjFunc.surj hinl with ⟨m, hm, hmpair⟩
    rcases hmatch m hm (inlSet zeroSet.{u}) hinl hmpair with hf_mem | hg_mem
    · exact inlSet_ne_inrSet zeroSet.{u} m (pair_mem_natToSumOmega_iff.mp hf_mem).2
    · rcases pair_mem_sumOmegaToNat_iff.mp hg_mem with
          ⟨_, _, _, rfl⟩ | ⟨k, _, hne, _⟩
      · exact inlSet_ne_inrSet zeroSet.{u} n
          (eq_of_pair_mem_isFunc hbij.isFunc hmpair h0y₀)
      · exact False.elim (inlSet_ne_inrSet zeroSet.{u} k hne)

end Papers.arxiv_1904_09193

end
