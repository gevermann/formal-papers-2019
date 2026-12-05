module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Approximate encoded
   permutations and piecewise quantum adders", arXiv:1905.08488,
   https://arxiv.org/abs/1905.08488. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_08488.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Subadditivity of Deviation Under Composition and Concatenation

This module proves the subadditivity theorems of Section 2 from Craig Gidney,
*Approximate encoded permutations and piecewise quantum adders* (`arXiv:1905.08488`):

* `theorem:subadditive-compose-deviation`: `Dev(P₀ ∘ P₁) ≤ Dev(P₀) + Dev(P₁)`
  (`ApproxEncodedPerm.dev_comp_le`) and its finite list iteration
  (`ApproxEncodedPerm.dev_compList_le`).
* `theorem:subadditive-concat-deviation`: `Dev(P₀ * P₁) ≤ Dev(P₀) + Dev(P₁)`
  (`ApproxEncodedPerm.dev_concat_le`) and `Dev(P₀ *' P₁) ≤ Dev(P₀) + Dev(P₁)`
  (`ApproxEncodedPerm.dev_firstPieceConcat_le`).

It also provides concrete counterexample witnesses (`concat_naive_leakage_no_equiv`,
`naiveLiftFirstPiece_dev_eq_one`, and `firstPieceConcat_naive_fixed_rest_counterexample`)
documenting the exact leakage-set and product-action clarifications in
`definition:concatenation` and `definition:first-piece-concatenation`
(see `README.md`, Formalization Notes).
-/

public section

namespace Papers.arxiv_1905_08488

namespace ApproxEncodedPerm

section Composition

variable {G E C L : Type*}

/-- **Theorem 2.11** (`theorem:subadditive-compose-deviation`):
deviation is subadditive under composition of compatible approximate encoded permutations:
`Dev(P₀ ∘ P₁) ≤ Dev(P₀) + Dev(P₁)`. -/
theorem dev_comp_le [Fintype G] [Fintype C]
    (P₀ P₁ : ApproxEncodedPerm G E C L) (h : P₀.encoder = P₁.encoder) :
    (P₀.comp P₁ h).dev ≤ P₀.dev + P₁.dev := by
  classical
  refine (P₀.comp P₁ h).dev_le_of_forall (add_nonneg P₀.dev_nonneg P₁.dev_nonneg) fun g ↦ ?_
  let S₁ : Set C := P₁.deviated g
  let S₂ : Set C := (P₀.comp P₁ h).deviated g \ P₁.deviated g
  have hsub : (P₀.comp P₁ h).deviated g ⊆ S₁ ∪ S₂ := by
    intro c hc
    by_cases h1 : c ∈ P₁.deviated g
    · exact Or.inl h1
    · exact Or.inr ⟨hc, h1⟩
  have hS₂_card : S₂.ncard ≤ (P₀.deviated (P₁.unencodedPerm g)).ncard := by
    have hex : ∀ c : S₂, ∃ c₁ : C,
        P₁.encodedPerm (P₁.encoder (.inl (g, c.1))) =
          P₁.encoder (.inl (P₁.unencodedPerm g, c₁)) := fun c ↦
      (P₁.not_mem_deviated_iff).mp c.2.2
    let φ : S₂ → C := fun c ↦ Classical.choose (hex c)
    have hφ_spec : ∀ c : S₂,
        P₁.encodedPerm (P₁.encoder (.inl (g, c.1))) =
          P₁.encoder (.inl (P₁.unencodedPerm g, φ c)) := fun c ↦
      Classical.choose_spec (hex c)
    have hφ_mem : ∀ c : S₂, φ c ∈ P₀.deviated (P₁.unencodedPerm g) := by
      intro c
      by_contra hnot
      obtain ⟨c₀, hc₀⟩ := (P₀.not_mem_deviated_iff).mp hnot
      have hc2 := c.2.1
      rw [mem_deviated_iff] at hc2
      apply hc2
      rw [mem_encodings_iff]
      refine ⟨c₀, ?_⟩
      simp only [comp_unencodedPerm, comp_encodedPerm, comp_encoder, Equiv.Perm.mul_apply]
      rw [hφ_spec c, ← h, hc₀]
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have heq : P₁.encodedPerm (P₁.encoder (.inl (g, a.1))) =
          P₁.encodedPerm (P₁.encoder (.inl (g, b.1))) := by
        rw [hφ_spec a, hφ_spec b, hab]
      have hinl : (Sum.inl (g, a.1) : (G × C) ⊕ L) = .inl (g, b.1) :=
        P₁.encoder.injective (P₁.encodedPerm.injective heq)
      exact Subtype.ext (Prod.mk.inj (Sum.inl.inj hinl)).2
    let ψ : S₂ → P₀.deviated (P₁.unencodedPerm g) := fun c ↦ ⟨φ c, hφ_mem c⟩
    have hψ_inj : Function.Injective ψ := fun a b hab ↦ hφ_inj (congrArg Subtype.val hab)
    have hcard_le := Fintype.card_le_of_injective ψ hψ_inj
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hcard_le
  have hcard : ((P₀.comp P₁ h).deviated g).ncard ≤
      (P₁.deviated g).ncard + (P₀.deviated (P₁.unencodedPerm g)).ncard := by
    calc ((P₀.comp P₁ h).deviated g).ncard
        ≤ (S₁ ∪ S₂).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
      _ ≤ (P₁.deviated g).ncard + (P₀.deviated (P₁.unencodedPerm g)).ncard :=
          Nat.add_le_add_left hS₂_card _
  have hdiv : (((P₀.comp P₁ h).deviated g).ncard : ℝ) / (Fintype.card C : ℝ) ≤
      ((P₁.deviated g).ncard : ℝ) / (Fintype.card C : ℝ) +
      ((P₀.deviated (P₁.unencodedPerm g)).ncard : ℝ) / (Fintype.card C : ℝ) := by
    rw [← add_div]
    gcongr
    exact_mod_cast hcard
  have h0 := P₀.deviated_ncard_div_le_dev (P₁.unencodedPerm g)
  have h1 := P₁.deviated_ncard_div_le_dev g
  linarith

/-- Iterated subadditivity of deviation under composition of a list of compatible approximate
encoded permutations sharing a common encoder `f`. -/
theorem dev_compList_le [Fintype G] [Fintype C]
    (f : (G × C) ⊕ L ≃ E) (ps : List (ApproxEncodedPerm G E C L))
    (hps : ∀ P ∈ ps, P.encoder = f) :
    (compList f ps).dev ≤ (ps.map ApproxEncodedPerm.dev).sum := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
      have hP : P.encoder = f := hps P List.mem_cons_self
      rw [compList_cons f P ps hP, List.map_cons, List.sum_cons]
      have hcomp := dev_comp_le P (compList f ps) (hP.trans (compList_encoder f ps).symm)
      have hrest := ih fun Q hQ ↦ hps Q (List.mem_cons_of_mem P hQ)
      linarith

end Composition

section Concatenation

variable {G E₀ E₁ I₀ I_rest C₀ C₁ L₀ L₁ : Type*}

/-- **Theorem 2.12 (Part 1)** (`theorem:subadditive-concat-deviation`):
deviation is subadditive under concatenation: `Dev(P₀ * P₁) ≤ Dev(P₀) + Dev(P₁)`. -/
theorem dev_concat_le [Fintype G] [Fintype E₁] [Fintype C₀] [Fintype C₁]
    [Nonempty C₀] [Nonempty C₁]
    (P₀ : ApproxEncodedPerm E₁ E₀ C₀ L₀) (P₁ : ApproxEncodedPerm G E₁ C₁ L₁)
    (h : P₀.unencodedPerm = P₁.encodedPerm) :
    (P₀.concat P₁ h).dev ≤ P₀.dev + P₁.dev := by
  classical
  refine (P₀.concat P₁ h).dev_le_of_forall (add_nonneg P₀.dev_nonneg P₁.dev_nonneg) fun g ↦ ?_
  let A : Finset (C₀ × C₁) :=
    Finset.univ.filter fun p : C₀ × C₁ ↦ p.2 ∈ P₁.deviated g
  let B : Finset (C₀ × C₁) :=
    Finset.univ.filter fun p : C₀ × C₁ ↦ p.1 ∈ P₀.deviated (P₁.encoder (.inl (g, p.2)))
  let D : Finset (C₀ × C₁) :=
    Finset.univ.filter fun p : C₀ × C₁ ↦ p ∈ (P₀.concat P₁ h).deviated g
  have hsub : D ⊆ A ∪ B := by
    intro ⟨c₀, c₁⟩ hp
    simp only [D, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hneither
    push Not at hneither
    obtain ⟨hc₁, hc₀⟩ := hneither
    obtain ⟨c₁', hc₁'⟩ := (P₁.not_mem_deviated_iff).mp hc₁
    obtain ⟨c₀', hc₀'⟩ := (P₀.not_mem_deviated_iff).mp hc₀
    rw [mem_deviated_iff] at hp
    apply hp
    rw [mem_encodings_iff]
    refine ⟨(c₀', c₁'), ?_⟩
    simp only [concat_unencodedPerm, concat_encodedPerm, concat_encoder_inl]
    rw [hc₀', h, hc₁']
  have hD_ncard : ((P₀.concat P₁ h).deviated g).ncard = D.card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext p
    simp [D]
  have hA_card : A.card = Fintype.card C₀ * (P₁.deviated g).ncard := by
    have hA_eq : A = Finset.univ ×ˢ (P₁.deviated g).toFinset := by
      ext ⟨c₀, c₁⟩
      simp [A]
    rw [hA_eq, Finset.card_product, Finset.card_univ, Set.ncard_eq_toFinset_card']
  have hB_card : B.card =
      ∑ c₁ : C₁, (P₀.deviated (P₁.encoder (.inl (g, c₁)))).ncard := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [← Finset.card_filter, Set.ncard_eq_toFinset_card']
    congr 1
    ext c₀
    simp
  have hcard_le : D.card ≤ A.card + B.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  have hC₀pos : (0 : ℝ) < (Fintype.card C₀ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hC₁pos : (0 : ℝ) < (Fintype.card C₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_div : (A.card : ℝ) / ((Fintype.card C₀ : ℝ) * (Fintype.card C₁ : ℝ)) ≤ P₁.dev := by
    rw [hA_card, Nat.cast_mul, mul_div_mul_left _ _ hC₀pos.ne']
    exact P₁.deviated_ncard_div_le_dev g
  have hB_div : (B.card : ℝ) / ((Fintype.card C₀ : ℝ) * (Fintype.card C₁ : ℝ)) ≤ P₀.dev := by
    rw [hB_card, Nat.cast_sum]
    have hsum_le :
        (∑ c₁ : C₁, ((P₀.deviated (P₁.encoder (.inl (g, c₁)))).ncard : ℝ)) ≤
          (Fintype.card C₁ : ℝ) * (P₀.dev * (Fintype.card C₀ : ℝ)) := by
      calc (∑ c₁ : C₁, ((P₀.deviated (P₁.encoder (.inl (g, c₁)))).ncard : ℝ))
          ≤ ∑ _c₁ : C₁, (P₀.dev * (Fintype.card C₀ : ℝ)) := by
            refine Finset.sum_le_sum fun c₁ _ ↦ ?_
            exact (div_le_iff₀ hC₀pos).mp
              (P₀.deviated_ncard_div_le_dev (P₁.encoder (.inl (g, c₁))))
        _ = (Fintype.card C₁ : ℝ) * (P₀.dev * (Fintype.card C₀ : ℝ)) := by
            simp
    rw [div_le_iff₀ (mul_pos hC₀pos hC₁pos)]
    linarith
  rw [hD_ncard, Fintype.card_prod, Nat.cast_mul]
  have hsplit : (D.card : ℝ) / ((Fintype.card C₀ : ℝ) * (Fintype.card C₁ : ℝ)) ≤
      (A.card : ℝ) / ((Fintype.card C₀ : ℝ) * (Fintype.card C₁ : ℝ)) +
      (B.card : ℝ) / ((Fintype.card C₀ : ℝ) * (Fintype.card C₁ : ℝ)) := by
    rw [← add_div]
    gcongr
    exact_mod_cast hcard_le
  linarith

/-- Lifting `P₀` onto the first factor of `I₀ × I_rest` leaves deviated cosets unchanged on
every pair `(h₀, h_rest)`. -/
@[simp]
theorem deviated_liftFirstPiece (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀)
    (i_rest : Equiv.Perm I_rest) (h₀ : I₀) (h_rest : I_rest) :
    (liftFirstPiece P₀ i_rest).deviated (h₀, h_rest) = P₀.deviated h₀ := by
  ext c₀
  simp only [mem_deviated_iff, mem_encodings_iff, liftFirstPiece_unencodedPerm,
    liftFirstPiece_encodedPerm, liftFirstPiece_encoder_inl, Equiv.prodCongr_apply, Prod.map_apply]
  constructor <;> intro h ⟨c₀', hc₀'⟩
  · exact h ⟨c₀', Prod.ext hc₀' rfl⟩
  · exact h ⟨c₀', (Prod.mk.inj hc₀').1⟩

/-- Lifting `P₀` onto the first factor never increases deviation. -/
theorem dev_liftFirstPiece_le [Fintype I₀] [Fintype I_rest] [Fintype C₀]
    (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀) (i_rest : Equiv.Perm I_rest) :
    (liftFirstPiece P₀ i_rest).dev ≤ P₀.dev := by
  refine (liftFirstPiece P₀ i_rest).dev_le_of_forall P₀.dev_nonneg fun ⟨h₀, h_rest⟩ ↦ ?_
  rw [deviated_liftFirstPiece]
  exact P₀.deviated_ncard_div_le_dev h₀

/-- When `I_rest` is nonempty, lifting `P₀` onto the first factor preserves deviation exactly. -/
theorem dev_liftFirstPiece_eq [Fintype I₀] [Fintype I_rest] [Nonempty I_rest] [Fintype C₀]
    (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀) (i_rest : Equiv.Perm I_rest) :
    (liftFirstPiece P₀ i_rest).dev = P₀.dev := by
  apply le_antisymm (dev_liftFirstPiece_le P₀ i_rest)
  obtain ⟨r₀⟩ := ‹Nonempty I_rest›
  refine P₀.dev_le_of_forall (liftFirstPiece P₀ i_rest).dev_nonneg fun h₀ ↦ ?_
  have h := (liftFirstPiece P₀ i_rest).deviated_ncard_div_le_dev (h₀, r₀)
  rwa [deviated_liftFirstPiece] at h

/-- **Theorem 2.12 (Part 2)** (`theorem:subadditive-concat-deviation`):
deviation is subadditive under first-piece concatenation:
`Dev(P₀ *' P₁) ≤ Dev(P₀) + Dev(P₁)`. -/
theorem dev_firstPieceConcat_le [Fintype G] [Fintype I₀] [Finite I_rest]
    [Fintype C₀] [Fintype C₁] [Nonempty C₀] [Nonempty C₁]
    (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀) (P₁ : ApproxEncodedPerm G (I₀ × I_rest) C₁ L₁)
    (i_rest : Equiv.Perm I_rest)
    (h : P₁.encodedPerm = P₀.unencodedPerm.prodCongr i_rest) :
    (firstPieceConcat P₀ P₁ i_rest h).dev ≤ P₀.dev + P₁.dev := by
  have := Fintype.ofFinite I_rest
  rw [firstPieceConcat_eq_concat]
  exact (dev_concat_le (liftFirstPiece P₀ i_rest) P₁
    ((liftFirstPiece_unencodedPerm P₀ i_rest).trans h.symm)).trans
    (add_le_add_left (dev_liftFirstPiece_le P₀ i_rest) P₁.dev)

end Concatenation

section FormalizationNoteWitnesses

/-- Formalization-note witness for `definition:concatenation` (`main.tex:356`):
when `P₁` has `|G| = 3`, `|C₁| = 2`, `|L₁| = 2`, `|E₁| = 8` (matching `COM_{k,3,1}`) and
`P₀` has `|E₁| = 8`, `|C₀| = 2`, `|L₀| = 0`, `|E₀| = 16` (matching `RUN_{k,1,1,3}`),
no reversible bijection `(G × (C₀ × C₁)) ⊕ L₁ ≃ E₀` exists because `3 * (2 * 2) + 2 = 14 ≠ 16`.
Using the exact leakage set `(L₁ × C₀) ⊕ L₀` gives cardinality `3 * 4 + 2 * 2 + 0 = 16`. -/
theorem concat_naive_leakage_no_equiv :
    IsEmpty ((Fin 3 × (Fin 2 × Fin 2)) ⊕ Fin 2 ≃ Fin 16) := by
  constructor
  intro e
  have h := Fintype.card_congr e
  simp at h

/-- Naive lift of `P₀` onto `I₀ × I_rest` that leaves `I_rest` fixed in the encoded permutation
(`v₂(e₀, h_rest) = (v₀(e₀), h_rest)` as written literally in `main.tex:371`), used in
`naiveLiftFirstPiece_dev_eq_one` to witness why `v₂` must apply `i_rest` on `I_rest`. -/
def naiveLiftFirstPiece {I₀ E₀ I_rest C₀ L₀ : Type*}
    (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀) (i_rest : Equiv.Perm I_rest) :
    ApproxEncodedPerm (I₀ × I_rest) (E₀ × I_rest) C₀ (L₀ × I_rest) where
  unencodedPerm := P₀.unencodedPerm.prodCongr i_rest
  encodedPerm := P₀.encodedPerm.prodCongr (1 : Equiv.Perm I_rest)
  encoder := (liftFirstPiece P₀ i_rest).encoder

/-- Formalization-note witness for `definition:first-piece-concatenation` (`main.tex:371`):
if `P₂` leaves `I_rest` fixed (`v₂(e₀, h_rest) = (v₀(e₀), h_rest)`) whenever `i_rest` has a
non-fixed point `r₀`, then every coset value deviates on `(h₀, r₀)`, forcing `Dev(P₂) = 1`
even when `Dev(P₀) = 0`. -/
theorem naiveLiftFirstPiece_dev_eq_one {I₀ E₀ I_rest C₀ L₀ : Type*}
    [Fintype I₀] [Nonempty I₀] [Fintype I_rest] [Fintype C₀] [Nonempty C₀]
    (P₀ : ApproxEncodedPerm I₀ E₀ C₀ L₀) (i_rest : Equiv.Perm I_rest)
    {r₀ : I_rest} (hr₀ : i_rest r₀ ≠ r₀) :
    (naiveLiftFirstPiece P₀ i_rest).dev = 1 := by
  obtain ⟨h₀⟩ := ‹Nonempty I₀›
  apply le_antisymm (dev_le_one _)
  have hall : (naiveLiftFirstPiece P₀ i_rest).deviated (h₀, r₀) = Set.univ := by
    ext c₀
    simp only [Set.mem_univ, iff_true]
    rw [mem_deviated_iff, mem_encodings_iff]
    rintro ⟨c₀', hc₀'⟩
    have h2 := congrArg Prod.snd hc₀'
    simp only [naiveLiftFirstPiece, liftFirstPiece_encoder_inl, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.Perm.one_apply] at h2
    exact hr₀ h2
  have hge := (naiveLiftFirstPiece P₀ i_rest).deviated_ncard_div_le_dev (h₀, r₀)
  rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card] at hge
  have hCpos : (Fintype.card C₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rwa [div_self hCpos] at hge

/-- Concrete instantiation of `naiveLiftFirstPiece_dev_eq_one` with `Dev(P₀) = 0` and
`Dev(P₂_naive) = 1` on `I₀ = I_rest = Fin 2`, `C₀ = Fin 2`, `L₀ = PEmpty`. -/
theorem firstPieceConcat_naive_fixed_rest_counterexample :
    ∃ (P₀ : ApproxEncodedPerm (Fin 2) (Fin 2 × Fin 2) (Fin 2) PEmpty)
      (i_rest : Equiv.Perm (Fin 2)),
      P₀.dev = 0 ∧ (naiveLiftFirstPiece P₀ i_rest).dev = 1 := by
  refine ⟨ApproxEncodedPerm.id (Equiv.sumEmpty (Fin 2 × Fin 2) PEmpty), Equiv.swap 0 1,
    dev_id _, naiveLiftFirstPiece_dev_eq_one _ _ (r₀ := 0) (by decide)⟩

end FormalizationNoteWitnesses

end ApproxEncodedPerm

end Papers.arxiv_1905_08488
