module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Randazzo, "Arboretum for a
   generalization of Ramanujan polynomials", arXiv:1905.02083, https://arxiv.org/abs/1905.02083.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02083.GregInsertionRaw

/-!
# Quotient-Level Greg Tree Insertion and Partition Bijection

This module lifts the canonical raw insertion dispatcher `rawInsert` to the isomorphism quotient
`GregTree`, defining `GregInsertChoice n T` and `gregInsert T ch`, partitioning the insertion
choices into the eight operations $f_1, \dots, f_8$ (`gregInsertChoiceEquivSum`,
`gregOp1`..`gregOp8`, `gregOpUnion`), establishing the partition properties
`pairwiseDisjoint_gregOpUnion` and `biUnion_gregOpUnion_eq_univ`, proving the quotient-level
insertion bijection `gregInsertEquiv`, and recording the exact statistic shifts (`gregInsert_unl`,
`gregInsert_impp`, `gregInsert_degRoot`, `gregInsert_lead`).

## Main declarations

- `GregInsertChoice`, `GregInsertSum`, `gregInsert`, `gregInsert_def`
- `gregInsertChoiceEquivSum`, `gregOp1`..`gregOp8`, `gregOpUnion`, `pairwiseDisjoint_gregOpUnion`,
  `biUnion_gregOpUnion_eq_univ`
- `gregInsertEquiv`
- `gregInsert_unl`, `gregInsert_impp`, `gregInsert_degRoot`, `gregInsert_lead`

## Source correspondence

- `greg.tex` (Section 3, Proof of Theorem 3.1):
  - Eight insertion operations $f_1, \dots, f_8$ (`greg.tex:275-309`): `GregInsertChoice`,
    `gregInsertChoiceEquivSum`, `gregOp1`..`gregOp8`.
  - Exact statistic effects (`greg.tex:277-311`): `gregInsert_unl`, `gregInsert_impp`,
    `gregInsert_degRoot`, `gregInsert_lead`.
  - Partition of $\mathcal{G}_{n+2}$ by $\{f(T) : T \in \mathcal{G}_{n+1}\}$ (`greg.tex:313-317`):
    `gregOpUnion`, `pairwiseDisjoint_gregOpUnion`, `biUnion_gregOpUnion_eq_univ`,
    `gregInsertEquiv`.

## Formalization notes

None for the definitions and theorems formalized in this module.
-/

public section

namespace Papers.arxiv_1905_02083

/-! ### 1. Quotient-Level Insertion Choice and Map -/

section QuotientInsertion

/-- Insertion choice parameter for a quotient Greg tree `T : GregTree (n + 1)`, defined on the
canonical `(beta, dist)`-sorted representative `T.toCanonRaw.1`. -/
abbrev GregInsertChoice (n : ℕ) (T : GregTree (n + 1)) : Type :=
  RawChoice n T.toCanonRaw.1.unl

private theorem toCanonRaw_unl {n : ℕ} (T : GregTree n) : T.toCanonRaw.1.unl = T.unl := by
  conv_rhs => rw [← T.mk_toCanonRaw, GregTree.unl_mk]

private noncomputable def canonUnlEquiv {n : ℕ} (T : GregTree (n + 1)) :
    Fin T.toCanonRaw.1.unl ≃ Fin T.unl :=
  (Fin.castOrderIso (toCanonRaw_unl T)).toEquiv

/-- Equivalence unpacking `RawChoice n u` into a four-way sum type. -/
def rawChoiceEquivSigmaSum (n u : ℕ) :
    RawChoice n u ≃
      GregVert (n + 1) u ⊕ Fin u ⊕
        {v : GregVert (n + 1) u // v ≠ .inl (rootVert (Nat.le_add_left 1 n))} ⊕
        {v : GregVert (n + 1) u // v ≠ .inl (rootVert (Nat.le_add_left 1 n))} where
  toFun
    | .addLeaf t => .inl t
    | .relabelUnl k => .inr (.inl k)
    | .subdivideEdge w => .inr (.inr (.inl w))
    | .branchEdge w => .inr (.inr (.inr w))
  invFun
    | .inl t => .addLeaf t
    | .inr (.inl k) => .relabelUnl k
    | .inr (.inr (.inl w)) => .subdivideEdge w
    | .inr (.inr (.inr w)) => .branchEdge w
  left_inv ch := by cases ch <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ <;> rfl

noncomputable instance instDecidableEqRawChoice (n u : ℕ) : DecidableEq (RawChoice n u) := by
  classical exact (rawChoiceEquivSigmaSum n u).decidableEq

noncomputable instance instFintypeRawChoice (n u : ℕ) : Fintype (RawChoice n u) := by
  classical
  exact Fintype.ofEquiv _ (rawChoiceEquivSigmaSum n u).symm

/-- Insert label `n + 2` into `T : GregTree (n + 1)` according to `ch : GregInsertChoice n T`. -/
noncomputable def gregInsert {n : ℕ} (T : GregTree (n + 1)) (ch : GregInsertChoice n T) :
    GregTree (n + 2) :=
  GregTree.mk (rawInsert T.toCanonRaw.1 ch)

/-- Definitional characterization of `gregInsert`. -/
theorem gregInsert_def {n : ℕ} (T : GregTree (n + 1)) (ch : GregInsertChoice n T) :
    gregInsert T ch = GregTree.mk (rawInsert T.toCanonRaw.1 ch) := by rfl

end QuotientInsertion

/-! ### 2. Partition into Eight Operations `f_1 .. f_8` -/

section EightOperations

/-- Local classical decidable equality on `GregTree m` for finite-set operations. -/
noncomputable local instance instDecidableEqGregTree (m : ℕ) : DecidableEq (GregTree m) :=
  Classical.decEq _

/-- Eight-summand parameter type corresponding to the operations `f_1 .. f_8` on a Greg tree of
size `n + 1` with `u` unlabelled vertices. -/
abbrev GregInsertSum (n u : ℕ) : Type :=
  Unit ⊕ NonRootLab (n + 1) ⊕ Fin u ⊕ Fin u ⊕
    NonRootLab (n + 1) ⊕ Fin u ⊕ NonRootLab (n + 1) ⊕ Fin u

private def rawChoiceEquivInsertSum (n u : ℕ) :
    RawChoice n u ≃ GregInsertSum n u where
  toFun
    | .addLeaf (.inl i) =>
      if hi : i.1 = 1 then .inl () else .inr (.inl ⟨i, hi⟩)
    | .addLeaf (.inr k) => .inr (.inr (.inl k))
    | .relabelUnl k => .inr (.inr (.inr (.inl k)))
    | .subdivideEdge ⟨.inl i, hi⟩ =>
      .inr (.inr (.inr (.inr (.inl
        ⟨i, fun h ↦ hi (congrArg Sum.inl (Subtype.ext h))⟩))))
    | .subdivideEdge ⟨.inr k, _⟩ => .inr (.inr (.inr (.inr (.inr (.inl k)))))
    | .branchEdge ⟨.inl i, hi⟩ =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨i, fun h ↦ hi (congrArg Sum.inl (Subtype.ext h))⟩))))))
    | .branchEdge ⟨.inr k, _⟩ => .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
  invFun
    | .inl () => .addLeaf (.inl (rootVert (Nat.le_add_left 1 n)))
    | .inr (.inl j) => .addLeaf (.inl j.1)
    | .inr (.inr (.inl k)) => .addLeaf (.inr k)
    | .inr (.inr (.inr (.inl k))) => .relabelUnl k
    | .inr (.inr (.inr (.inr (.inl j)))) =>
      .subdivideEdge ⟨.inl j.1, fun h ↦
        j.2 (congrArg (fun z : LabVert (n + 1) ↦ z.1) (Sum.inl.inj h))⟩
    | .inr (.inr (.inr (.inr (.inr (.inl k))))) => .subdivideEdge ⟨.inr k, Sum.inr_ne_inl⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))) =>
      .branchEdge ⟨.inl j.1, fun h ↦
        j.2 (congrArg (fun z : LabVert (n + 1) ↦ z.1) (Sum.inl.inj h))⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) => .branchEdge ⟨.inr k, Sum.inr_ne_inl⟩
  left_inv ch := by
    rcases ch with (i | k) | k | ⟨i | k, hi⟩ | ⟨i | k, hi⟩
    · dsimp only
      by_cases h1 : i.1 = 1
      · simp only [h1, ↓reduceDIte]
        exact congrArg (RawChoice.addLeaf ∘ Sum.inl) (Subtype.ext h1.symm)
      · simp [h1]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv x := by
    have hrv : (rootVert (Nat.le_add_left 1 n)).1 = 1 := rfl
    rcases x with ⟨⟩ | j | k | k | j | k | j | k
    · dsimp only; rw [dite_eq_left hrv]
    · simp [j.2]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

private def insertSumCast {n u₁ u₂ : ℕ} (e : Fin u₁ ≃ Fin u₂) :
    GregInsertSum n u₁ ≃ GregInsertSum n u₂ :=
  Equiv.sumCongr (Equiv.refl _) <|
    Equiv.sumCongr (Equiv.refl _) <|
      Equiv.sumCongr e <|
        Equiv.sumCongr e <|
          Equiv.sumCongr (Equiv.refl _) <|
            Equiv.sumCongr e <|
              Equiv.sumCongr (Equiv.refl _) e

/-- Explicit equivalence partitioning `GregInsertChoice n T` into the eight insertion parameter sets
`f_1 .. f_8` from `greg.tex:275-308`. -/
noncomputable def gregInsertChoiceEquivSum (n : ℕ) (T : GregTree (n + 1)) :
    GregInsertChoice n T ≃ GregInsertSum n T.unl :=
  (rawChoiceEquivInsertSum n T.toCanonRaw.1.unl).trans (insertSumCast (canonUnlEquiv T))

private theorem gregInsertChoiceEquivSum_symm_op1 {n : ℕ} (T : GregTree (n + 1)) :
    (gregInsertChoiceEquivSum n T).symm (.inl ()) =
      .addLeaf (.inl (rootVert (Nat.le_add_left 1 n))) := by rfl

private theorem gregInsertChoiceEquivSum_symm_op2 {n : ℕ} (T : GregTree (n + 1))
    (j : NonRootLab (n + 1)) :
    (gregInsertChoiceEquivSum n T).symm (.inr (.inl j)) = .addLeaf (.inl j.1) := by rfl

private theorem gregInsertChoiceEquivSum_symm_op3 {n : ℕ} (T : GregTree (n + 1))
    (k : Fin T.unl) :
    (gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inl k))) =
      .addLeaf (.inr ((canonUnlEquiv T).symm k)) := by rfl

private theorem gregInsertChoiceEquivSum_symm_op4 {n : ℕ} (T : GregTree (n + 1))
    (k : Fin T.unl) :
    (gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inl k)))) =
      .relabelUnl ((canonUnlEquiv T).symm k) := by rfl

private theorem gregInsertChoiceEquivSum_symm_op5 {n : ℕ} (T : GregTree (n + 1))
    (j : NonRootLab (n + 1)) :
    (gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inl j))))) =
      .subdivideEdge ⟨.inl j.1, fun h ↦
        j.2 (congrArg (fun z : LabVert (n + 1) ↦ z.1) (Sum.inl.inj h))⟩ := by rfl

private theorem gregInsertChoiceEquivSum_symm_op6 {n : ℕ} (T : GregTree (n + 1))
    (k : Fin T.unl) :
    (gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inr (.inl k)))))) =
      .subdivideEdge ⟨.inr ((canonUnlEquiv T).symm k), Sum.inr_ne_inl⟩ := by rfl

private theorem gregInsertChoiceEquivSum_symm_op7 {n : ℕ} (T : GregTree (n + 1))
    (j : NonRootLab (n + 1)) :
    (gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))) =
      .branchEdge ⟨.inl j.1, fun h ↦
        j.2 (congrArg (fun z : LabVert (n + 1) ↦ z.1) (Sum.inl.inj h))⟩ := by rfl

private theorem gregInsertChoiceEquivSum_symm_op8 {n : ℕ} (T : GregTree (n + 1))
    (k : Fin T.unl) :
    (gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))) =
      .branchEdge ⟨.inr ((canonUnlEquiv T).symm k), Sum.inr_ne_inl⟩ := by rfl

/-- Image finset $f_1(T)$: attach `n + 2` as a leaf child of root `1`. -/
noncomputable def gregOp1 {n : ℕ} (T : GregTree (n + 1)) : Finset (GregTree (n + 2)) :=
  {(gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inl ())))}

/-- Image finset $f_2(T)$: attach `n + 2` as a leaf child of a non-root labelled vertex. -/
noncomputable def gregOp2 {n : ℕ} (T : GregTree (n + 1)) : Finset (GregTree (n + 2)) := by
  classical
  exact (Finset.univ : Finset (NonRootLab (n + 1))).image fun j ↦
    gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inl j)))

/-- Image finset $f_3(T)$: attach `n + 2` as a leaf child of an unlabelled vertex. -/
noncomputable def gregOp3 {n : ℕ} (T : GregTree (n + 1)) : Finset (GregTree (n + 2)) := by
  classical
  exact (Finset.univ : Finset (Fin T.unl)).image fun k ↦
    gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inl k))))

/-- Image finset $f_4(T)$: relabel an unlabelled vertex with `n + 2`. -/
noncomputable def gregOp4 {n : ℕ} (T : GregTree (n + 1)) : Finset (GregTree (n + 2)) := by
  classical
  exact (Finset.univ : Finset (Fin T.unl)).image fun k ↦
    gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inl k)))))

/-- Image finset $f_5(T)$: subdivide the parent edge of a non-root labelled vertex with `n + 2`. -/
noncomputable def gregOp5 {n : ℕ} (T : GregTree (n + 1)) : Finset (GregTree (n + 2)) := by
  classical
  exact (Finset.univ : Finset (NonRootLab (n + 1))).image fun j ↦
    gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inl j))))))

/-- Image finset $f_6(T)$: subdivide the parent edge of an unlabelled vertex with `n + 2`. -/
noncomputable def gregOp6 {n : ℕ} (T : GregTree (n + 1)) : Finset (GregTree (n + 2)) := by
  classical
  exact (Finset.univ : Finset (Fin T.unl)).image fun k ↦
    gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inr (.inl k)))))))

/-- Image finset $f_7(T)$: branch a new unlabelled vertex and `n + 2` on the parent edge of a
non-root labelled vertex. -/
noncomputable def gregOp7 {n : ℕ} (T : GregTree (n + 1)) : Finset (GregTree (n + 2)) := by
  classical
  exact (Finset.univ : Finset (NonRootLab (n + 1))).image fun j ↦
    gregInsert T
      ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))

/-- Image finset $f_8(T)$: branch a new unlabelled vertex and `n + 2` on the parent edge of an
unlabelled vertex. -/
noncomputable def gregOp8 {n : ℕ} (T : GregTree (n + 1)) : Finset (GregTree (n + 2)) := by
  classical
  exact (Finset.univ : Finset (Fin T.unl)).image fun k ↦
    gregInsert T
      ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))))

/-- Total insertion image $f(T) = \bigcup_{i=1}^8 f_i(T)$ inside `GregTree (n + 2)`. -/
noncomputable def gregOpUnion {n : ℕ} (T : GregTree (n + 1)) : Finset (GregTree (n + 2)) := by
  classical exact (Finset.univ : Finset (GregInsertChoice n T)).image (gregInsert T)

theorem gregOpUnion_eq_union {n : ℕ} (T : GregTree (n + 1)) :
    gregOpUnion T =
      gregOp1 T ∪ gregOp2 T ∪ gregOp3 T ∪ gregOp4 T ∪
        gregOp5 T ∪ gregOp6 T ∪ gregOp7 T ∪ gregOp8 T := by
  classical
  ext T'
  simp only [gregOpUnion, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
    gregOp1, gregOp2, gregOp3, gregOp4, gregOp5, gregOp6, gregOp7, gregOp8, Finset.mem_singleton]
  constructor
  · rintro ⟨ch, rfl⟩
    obtain ⟨x, rfl⟩ := (gregInsertChoiceEquivSum n T).symm.surjective ch
    rcases x with ⟨⟩ | j | k | k | j | k | j | k
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨k, rfl⟩
  · rintro (((((((h | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩) |
      ⟨k, rfl⟩)
    · exact ⟨_, h.symm⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

end EightOperations

/-! ### 3. Quotient Insertion Bijection, Partition, and Statistic Shifts -/

section InsertionBijectionAndStats

/-- Local classical decidable equality on `GregTree m` for statistic-shift lemmas. -/
noncomputable local instance instDecidableEqGregTreeStats (m : ℕ) : DecidableEq (GregTree m) :=
  Classical.decEq _

private theorem gregInsert_sigma_injective (n : ℕ) :
    Function.Injective
      (fun p : (Σ T : GregTree (n + 1), GregInsertChoice n T) ↦ gregInsert p.1 p.2) := by
  rintro ⟨T₁, ch₁⟩ ⟨T₂, ch₂⟩ heq
  have hiso : (rawInsert T₁.toCanonRaw.1 ch₁).Iso (rawInsert T₂.toCanonRaw.1 ch₂) :=
    GregTree.mk_eq_mk_iff.mp heq
  obtain ⟨hC, hch⟩ := rawInsert_eq_of_iso T₁.toCanonRaw.2 T₂.toCanonRaw.2 hiso
  have hT : T₁ = T₂ := by rw [← T₁.mk_toCanonRaw, ← T₂.mk_toCanonRaw, hC]
  subst hT
  have hch' : ch₁ = ch₂ := eq_of_heq hch
  subst hch'
  rfl

private theorem gregInsert_sigma_surjective (n : ℕ) :
    Function.Surjective
      (fun p : (Σ T : GregTree (n + 1), GregInsertChoice n T) ↦ gregInsert p.1 p.2) := by
  intro T'
  obtain ⟨C, ch, hiso⟩ := exists_rawInsert_iso T'.toCanonRaw.1
  let T : GregTree (n + 1) := GregTree.mk C.1
  have hC : T.toCanonRaw = C := by
    rw [GregTree.toCanonRaw_mk]
    exact Subtype.ext (RawGregTree.canonize_eq_self C.2)
  have hC1 : T.toCanonRaw.1 = C.1 := congrArg Subtype.val hC
  let ch' : GregInsertChoice n T := cast (congrArg (fun R ↦ RawChoice n R.unl) hC1.symm) ch
  have hraw : ∀ (C₁ C₂ : {R : RawGregTree (n + 1) // StrictMono R.unlKey}) (h : C₁ = C₂)
      (c : RawChoice n C₂.1.unl),
      rawInsert C₁.1 (cast (congrArg (fun X ↦ RawChoice n X.1.unl) h.symm) c) =
        rawInsert C₂.1 c := fun _ _ h _ ↦ by cases h; rfl
  refine ⟨⟨T, ch'⟩, ?_⟩
  change gregInsert T ch' = T'
  rw [gregInsert_def, hraw T.toCanonRaw C hC ch, ← T'.mk_toCanonRaw, GregTree.mk_eq_mk_iff]
  exact hiso

/-- Fundamental insertion bijection
`(Σ T : GregTree (n + 1), GregInsertChoice n T) ≃ GregTree (n + 2)`. -/
noncomputable def gregInsertEquiv (n : ℕ) :
    (Σ T : GregTree (n + 1), GregInsertChoice n T) ≃ GregTree (n + 2) :=
  Equiv.ofBijective _ ⟨gregInsert_sigma_injective n, gregInsert_sigma_surjective n⟩

@[simp] theorem gregInsertEquiv_apply {n : ℕ}
    (p : Σ T : GregTree (n + 1), GregInsertChoice n T) :
    gregInsertEquiv n p = gregInsert p.1 p.2 := by rfl

/-- The family `{gregOpUnion T | T : GregTree (n + 1)}` is pairwise disjoint in
`GregTree (n + 2)`. -/
theorem pairwiseDisjoint_gregOpUnion (n : ℕ) :
    (Set.univ : Set (GregTree (n + 1))).PairwiseDisjoint gregOpUnion := by
  intro T₁ _ T₂ _ hne
  change Disjoint (gregOpUnion T₁) (gregOpUnion T₂)
  rw [Finset.disjoint_left]
  intro T' h₁ h₂
  rw [gregOpUnion, Finset.mem_image] at h₁ h₂
  obtain ⟨ch₁, _, rfl⟩ := h₁
  obtain ⟨ch₂, _, heq⟩ := h₂
  have hsig := @gregInsert_sigma_injective n ⟨T₁, ch₁⟩ ⟨T₂, ch₂⟩ heq.symm
  exact hne (congrArg Sigma.fst hsig)

/-- The union of `gregOpUnion T` over all `T : GregTree (n + 1)` exhausts `GregTree (n + 2)`. -/
theorem biUnion_gregOpUnion_eq_univ (n : ℕ) :
    (Finset.univ : Finset (GregTree (n + 1))).biUnion gregOpUnion = Finset.univ := by
  ext T'
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, gregOpUnion, Finset.mem_image,
    iff_true]
  obtain ⟨⟨T, ch⟩, rfl⟩ := gregInsert_sigma_surjective n T'
  exact ⟨T, ch, rfl⟩

/-- Effect of `gregInsert` on `unl`. -/
theorem gregInsert_unl {n : ℕ} (T : GregTree (n + 1)) (ch : GregInsertChoice n T) :
    (gregInsert T ch).unl = match ch with
      | .addLeaf _ => T.unl
      | .relabelUnl _ => T.unl - 1
      | .subdivideEdge _ => T.unl
      | .branchEdge _ => T.unl + 1 := by
  rw [gregInsert_def, GregTree.unl_mk]
  have hprops := rawInsert_props T.toCanonRaw.1 ch
  cases ch with
  | addLeaf _ => exact hprops.1.trans (toCanonRaw_unl T)
  | relabelUnl _ => exact hprops.1.trans (congrArg (· - 1) (toCanonRaw_unl T))
  | subdivideEdge _ => exact hprops.1.trans (toCanonRaw_unl T)
  | branchEdge _ => exact hprops.1.trans (congrArg (· + 1) (toCanonRaw_unl T))

/-- Effect of `gregInsert` on `impp`. -/
theorem gregInsert_impp {n : ℕ} (T : GregTree (n + 1)) (ch : GregInsertChoice n T) :
    (gregInsert T ch).impp = match ch with
      | .addLeaf _ => T.impp
      | .relabelUnl _ => T.impp + 1
      | .subdivideEdge _ => T.impp + 1
      | .branchEdge _ => T.impp := by
  rw [gregInsert_def, GregTree.impp_mk]
  have hprops := rawInsert_props T.toCanonRaw.1 ch
  have himpp : T.toCanonRaw.1.impp = T.impp := by
    conv_rhs => rw [← T.mk_toCanonRaw, GregTree.impp_mk]
  cases ch with
  | addLeaf _ => exact hprops.2.1.trans himpp
  | relabelUnl _ => rw [hprops.2.1, himpp]
  | subdivideEdge _ => rw [hprops.2.1, himpp]
  | branchEdge _ => exact hprops.2.1.trans himpp

/-- Effect of `gregInsert` on `degRoot`. -/
theorem gregInsert_degRoot {n : ℕ} (T : GregTree (n + 1)) (ch : GregInsertChoice n T) :
    (gregInsert T ch).degRoot = match ch with
      | .addLeaf t =>
        T.degRoot + if t = .inl (rootVert (Nat.le_add_left 1 n)) then 1 else 0
      | .relabelUnl _ => T.degRoot
      | .subdivideEdge _ => T.degRoot
      | .branchEdge _ => T.degRoot := by
  rw [gregInsert_def, GregTree.degRoot_mk]
  have hprops := rawInsert_props T.toCanonRaw.1 ch
  have hdeg : T.toCanonRaw.1.degRoot = T.degRoot := by
    conv_rhs => rw [← T.mk_toCanonRaw, GregTree.degRoot_mk]
  cases ch with
  | addLeaf t =>
    rw [hprops.2.2.1, hdeg, T.toCanonRaw.1.root_eq_inl]
  | relabelUnl _ => exact hprops.2.2.1.trans hdeg
  | subdivideEdge _ => exact hprops.2.2.1.trans hdeg
  | branchEdge _ => exact hprops.2.2.1.trans hdeg

/-- Effect of `gregInsert` on `lead`. -/
theorem gregInsert_lead {n : ℕ} (T : GregTree (n + 1)) (ch : GregInsertChoice n T) :
    (gregInsert T ch).lead = match ch with
      | .addLeaf t => T.lead + if isLabelled t then 1 else 0
      | .relabelUnl _ => T.lead
      | .subdivideEdge _ => T.lead
      | .branchEdge _ => T.lead := by
  rw [gregInsert_def, GregTree.lead_mk]
  have hprops := rawInsert_props T.toCanonRaw.1 ch
  have hlead : T.toCanonRaw.1.lead = T.lead := by
    conv_rhs => rw [← T.mk_toCanonRaw, GregTree.lead_mk]
  cases ch with
  | addLeaf _ => rw [hprops.2.2.2, hlead]
  | relabelUnl _ => exact hprops.2.2.2.trans hlead
  | subdivideEdge _ => exact hprops.2.2.2.trans hlead
  | branchEdge _ => exact hprops.2.2.2.trans hlead

@[simp] theorem gregInsert_op1_stats {n : ℕ} (T : GregTree (n + 1)) :
    let T' := gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inl ()))
    T'.unl = T.unl ∧ T'.impp = T.impp ∧ T'.degRoot = T.degRoot + 1 ∧ T'.lead = T.lead + 1 := by
  rw [gregInsertChoiceEquivSum_symm_op1]
  refine ⟨gregInsert_unl _ _, gregInsert_impp _ _, ?_, ?_⟩
  · rw [gregInsert_degRoot]; simp
  · rw [gregInsert_lead]; simp

@[simp] theorem gregInsert_op2_stats {n : ℕ} (T : GregTree (n + 1))
    (j : NonRootLab (n + 1)) :
    let T' := gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inl j)))
    T'.unl = T.unl ∧ T'.impp = T.impp ∧ T'.degRoot = T.degRoot ∧ T'.lead = T.lead + 1 := by
  rw [gregInsertChoiceEquivSum_symm_op2]
  refine ⟨gregInsert_unl _ _, gregInsert_impp _ _, ?_, ?_⟩
  · rw [gregInsert_degRoot]
    have hj : (.inl j.1 : GregVert (n + 1) T.toCanonRaw.1.unl) ≠
        .inl (rootVert (Nat.le_add_left 1 n)) := fun h ↦
      j.2 (congrArg (fun z : LabVert (n + 1) ↦ z.1) (Sum.inl.inj h))
    simp [hj]
  · rw [gregInsert_lead]; simp

@[simp] theorem gregInsert_op3_stats {n : ℕ} (T : GregTree (n + 1)) (k : Fin T.unl) :
    let T' := gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inl k))))
    T'.unl = T.unl ∧ T'.impp = T.impp ∧ T'.degRoot = T.degRoot ∧ T'.lead = T.lead := by
  rw [gregInsertChoiceEquivSum_symm_op3]
  refine ⟨gregInsert_unl _ _, gregInsert_impp _ _, ?_, ?_⟩
  · rw [gregInsert_degRoot]; simp
  · rw [gregInsert_lead]; simp

@[simp] theorem gregInsert_op4_stats {n : ℕ} (T : GregTree (n + 1)) (k : Fin T.unl) :
    let T' := gregInsert T ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inl k)))))
    T'.unl = T.unl - 1 ∧ T'.impp = T.impp + 1 ∧ T'.degRoot = T.degRoot ∧ T'.lead = T.lead := by
  rw [gregInsertChoiceEquivSum_symm_op4]
  exact ⟨gregInsert_unl _ _, gregInsert_impp _ _, gregInsert_degRoot _ _, gregInsert_lead _ _⟩

@[simp] theorem gregInsert_op5_stats {n : ℕ} (T : GregTree (n + 1))
    (j : NonRootLab (n + 1)) :
    let T' := gregInsert T
      ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inl j))))))
    T'.unl = T.unl ∧ T'.impp = T.impp + 1 ∧ T'.degRoot = T.degRoot ∧ T'.lead = T.lead := by
  rw [gregInsertChoiceEquivSum_symm_op5]
  exact ⟨gregInsert_unl _ _, gregInsert_impp _ _, gregInsert_degRoot _ _, gregInsert_lead _ _⟩

@[simp] theorem gregInsert_op6_stats {n : ℕ} (T : GregTree (n + 1)) (k : Fin T.unl) :
    let T' := gregInsert T
      ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inr (.inl k)))))))
    T'.unl = T.unl ∧ T'.impp = T.impp + 1 ∧ T'.degRoot = T.degRoot ∧ T'.lead = T.lead := by
  rw [gregInsertChoiceEquivSum_symm_op6]
  exact ⟨gregInsert_unl _ _, gregInsert_impp _ _, gregInsert_degRoot _ _, gregInsert_lead _ _⟩

@[simp] theorem gregInsert_op7_stats {n : ℕ} (T : GregTree (n + 1))
    (j : NonRootLab (n + 1)) :
    let T' := gregInsert T
      ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))
    T'.unl = T.unl + 1 ∧ T'.impp = T.impp ∧ T'.degRoot = T.degRoot ∧ T'.lead = T.lead := by
  rw [gregInsertChoiceEquivSum_symm_op7]
  exact ⟨gregInsert_unl _ _, gregInsert_impp _ _, gregInsert_degRoot _ _, gregInsert_lead _ _⟩

@[simp] theorem gregInsert_op8_stats {n : ℕ} (T : GregTree (n + 1)) (k : Fin T.unl) :
    let T' := gregInsert T
      ((gregInsertChoiceEquivSum n T).symm (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))))
    T'.unl = T.unl + 1 ∧ T'.impp = T.impp ∧ T'.degRoot = T.degRoot ∧ T'.lead = T.lead := by
  rw [gregInsertChoiceEquivSum_symm_op8]
  exact ⟨gregInsert_unl _ _, gregInsert_impp _ _, gregInsert_degRoot _ _, gregInsert_lead _ _⟩

end InsertionBijectionAndStats

end Papers.arxiv_1905_02083

end
