module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Toniann Pitassi, and Adi
   Shraibman, "On the Communication Complexity of High-Dimensional Permutations",
   lipics-itcs-2019-54, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.54. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_54.GraphHypergraph
public import Papers.lipics_itcs_2019_54.Z2Characterization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Tensor Products, Small Values, and Group Covering Bounds

This module formalizes Section 4.3 of *On the Communication Complexity of High-Dimensional
Permutations*:

- **Lemma 22**: Star-freeness is preserved under tensor products, giving
  `α_k(f_k^{G₁}) * α_k(f_k^{G₂}) ≤ α_k(f_k^{G₁ × G₂})` and in particular
  `α_k(f_k^{ℤ₂ⁿ})² ≤ α_k(f_k^{ℤ₂^{2n}})`.
- **Lemma 23**: Exact values `α_3(f_3^{ℤ₂²}) = α_3(4, 4) = 8` and `ᾱ_3(4, 4) = 9`, proved via a
  short elementary Latin-square exclusion argument (no brute-force search over Latin squares).
- **Corollary 24**: `α_3(f_{3,T}^{ℤ₂ⁿ}) ≥ 2^{3n/2}` for **every** `n ≥ 2` (combining the
  8-element `ℤ₄²` witness, a 24-element `ℤ₄³` witness, and Lemma 22).
- **Theorem 25**: For **every** finite group `G` of order `n` (abelian or non-abelian),
  `χ_k(f_{k,T}^G) ≤ ⌊(k - 1) * n^{k - 1} * log n / α_k(f_{k,T}^G)⌋ + 1` via a telescoping
  translate action preserving cylinder intersections.
- **Corollary 26**: `χ_3(f_{3,T}^{ℤ₂ᵐ}) ≤ ⌊2 * m * log 2 * 2^{m/2}⌋ + 1 = O(m * 2^{m/2})` for
  all `m ≥ 2`.
-/

namespace Papers.lipics_itcs_2019_54

open Cslib.Communication

/-! ### Lemma 22: Tensor Product of Star-Free Sets -/

/-- Tensor (coordinatewise) product of `S₁ ⊆ (Fin k → G₁)` and `S₂ ⊆ (Fin k → G₂)` inside
`Fin k → G₁ × G₂`. -/
@[expose] public def tensorSet {k : ℕ} {G₁ G₂ : Type*}
    (S₁ : Set (Fin k → G₁)) (S₂ : Set (Fin k → G₂)) : Set (Fin k → G₁ × G₂) :=
  {z | (fun i => (z i).1) ∈ S₁ ∧ (fun i => (z i).2) ∈ S₂}

/-- Lemma 22 (general abelian groups): if `S₁ ⊆ (f_{k,T₁}^{G₁})⁻¹(true)` and
`S₂ ⊆ (f_{k,T₂}^{G₂})⁻¹(true)` are star-free, then `tensorSet S₁ S₂` is star-free. -/
public theorem lemma22_tensor_starFree {k : ℕ} (hk : 1 ≤ k)
    {G₁ G₂ : Type*} [AddCommGroup G₁] [DecidableEq G₁] [AddCommGroup G₂] [DecidableEq G₂]
    {T₁ : G₁} {T₂ : G₂} {S₁ : Set (Fin k → G₁)} {S₂ : Set (Fin k → G₂)}
    (hS₁_sub : S₁ ⊆ {x | groupSumFunc k T₁ x = true})
    (hS₂_sub : S₂ ⊆ {x | groupSumFunc k T₂ x = true})
    (hS₁ : IsStarFree S₁) (hS₂ : IsStarFree S₂) :
    IsStarFree (tensorSet S₁ S₂) := by
  rintro ⟨center, offset, hne, hmem⟩
  have hdiff : ∀ i : Fin k, offset i - center i = (T₁, T₂) - ∑ j : Fin k, center j := by
    intro i
    have hi := hmem i
    have h1 := (groupSumFunc_eq_true_iff k T₁ _).mp (hS₁_sub hi.1)
    have h2 := (groupSumFunc_eq_true_iff k T₂ _).mp (hS₂_sub hi.2)
    have hsum : ∑ j : Fin k, Function.update center i (offset i) j = (T₁, T₂) := by
      ext
      · simpa [Prod.fst_sum] using h1
      · simpa [Prod.snd_sum] using h2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self] at hsum
    have her : ∑ j ∈ Finset.univ.erase i, Function.update center i (offset i) j =
        ∑ j ∈ Finset.univ.erase i, center j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    rw [her] at hsum
    have htot : ∑ j : Fin k, center j = center i + ∑ j ∈ Finset.univ.erase i, center j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [htot]
    calc offset i - center i
        = (offset i + ∑ j ∈ Finset.univ.erase i, center j) -
            (center i + ∑ j ∈ Finset.univ.erase i, center j) := by abel
      _ = (T₁, T₂) - (center i + ∑ j ∈ Finset.univ.erase i, center j) := by rw [hsum]
  set d := (T₁, T₂) - ∑ j : Fin k, center j
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h0 := hdiff ⟨0, hk⟩
    rw [hd0] at h0
    exact hne ⟨0, hk⟩ (sub_eq_zero.mp h0).symm
  have hd12 : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hd_ne (Prod.ext h.1 h.2)
  rcases hd12 with hd1 | hd2
  · apply hS₁
    refine ⟨fun i => (center i).1, fun i => (offset i).1, fun i heq => hd1 ?_, fun i => ?_⟩
    · have hi := congrArg Prod.fst (hdiff i)
      simpa [heq] using hi.symm
    · have hupd : Function.update (fun j => (center j).1) i (offset i).1 =
          fun j => (Function.update center i (offset i) j).1 := by
        funext j; by_cases hj : j = i <;> simp [hj]
      rw [hupd]
      exact (hmem i).1
  · apply hS₂
    refine ⟨fun i => (center i).2, fun i => (offset i).2, fun i heq => hd2 ?_, fun i => ?_⟩
    · have hi := congrArg Prod.snd (hdiff i)
      simpa [heq] using hi.symm
    · have hupd : Function.update (fun j => (center j).2) i (offset i).2 =
          fun j => (Function.update center i (offset i) j).2 := by
        funext j; by_cases hj : j = i <;> simp [hj]
      rw [hupd]
      exact (hmem i).2

/-- Multiplicativity of `α_k` under direct products of finite abelian groups. -/
public theorem alpha_groupSumFunc_prod_ge {k : ℕ} (hk : 1 ≤ k)
    {G₁ G₂ : Type*} [AddCommGroup G₁] [Finite G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Finite G₂] [DecidableEq G₂] (T₁ : G₁) (T₂ : G₂) :
    alpha (groupSumFunc k T₁) * alpha (groupSumFunc k T₂) ≤
      alpha (groupSumFunc k (T₁, T₂)) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨C₁, ⟨hCyl₁, hSub₁⟩, hcard₁⟩ := exists_card_eq_alpha (groupSumFunc k T₁)
  obtain ⟨C₂, ⟨hCyl₂, hSub₂⟩, hcard₂⟩ := exists_card_eq_alpha (groupSumFunc k T₂)
  rw [← hcard₁, ← hcard₂]
  have hperm₁ := isPermutation_groupSumFunc (G := G₁) k T₁
  have hperm₂ := isPermutation_groupSumFunc (G := G₂) k T₂
  have hperm₁₂ := isPermutation_groupSumFunc (G := G₁ × G₂) k (T₁, T₂)
  have hsf₁ := (isCylinderIntersection_iff_isStarFree (hperm₁ ⟨0, hk⟩) hSub₁).mp hCyl₁
  have hsf₂ := (isCylinderIntersection_iff_isStarFree (hperm₂ ⟨0, hk⟩) hSub₂).mp hCyl₂
  let pairToFun : (Fin k → G₁) × (Fin k → G₂) → (Fin k → G₁ × G₂) :=
    fun p i => (p.1 i, p.2 i)
  have hinj : Function.Injective pairToFun := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    ext i
    · exact congrArg Prod.fst (congrFun h i)
    · exact congrArg Prod.snd (congrFun h i)
  let C : Finset (Fin k → G₁ × G₂) := (C₁ ×ˢ C₂).image pairToFun
  have hcardC : C.card = C₁.card * C₂.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product]
  rw [← hcardC]
  have hC_eq : (C : Set (Fin k → G₁ × G₂)) = tensorSet (C₁ : Set _) (C₂ : Set _) := by
    ext z
    simp only [C, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      tensorSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨ha, hb⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(fun i => (z i).1, fun i => (z i).2), ⟨h1, h2⟩, funext fun i => Prod.mk.eta⟩
  have hSub : (C : Set (Fin k → G₁ × G₂)) ⊆ {z | groupSumFunc k (T₁, T₂) z = true} := by
    intro z hz
    rw [hC_eq] at hz
    change groupSumFunc k (T₁, T₂) z = true
    rw [groupSumFunc_eq_true_iff]
    have h1 := (groupSumFunc_eq_true_iff k T₁ _).mp (hSub₁ hz.1)
    have h2 := (groupSumFunc_eq_true_iff k T₂ _).mp (hSub₂ hz.2)
    ext
    · simpa [Prod.fst_sum] using h1
    · simpa [Prod.snd_sum] using h2
  have hsf : IsStarFree (C : Set (Fin k → G₁ × G₂)) := by
    rw [hC_eq]
    exact lemma22_tensor_starFree hk hSub₁ hSub₂ hsf₁ hsf₂
  exact card_le_alpha ⟨(isCylinderIntersection_iff_isStarFree (hperm₁₂ ⟨0, hk⟩) hSub).mpr hsf, hSub⟩

private lemma alpha_groupSumFunc_le_of_addEquiv {k : ℕ} (hk : 1 ≤ k)
    {G₁ G₂ : Type*} [AddCommGroup G₁] [Finite G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Finite G₂] [DecidableEq G₂] (φ : G₁ ≃+ G₂) (S : G₁) :
    alpha (groupSumFunc k S) ≤ alpha (groupSumFunc k (φ S)) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨C, ⟨hCyl, hSub⟩, hcard⟩ := exists_card_eq_alpha (groupSumFunc k S)
  rw [← hcard]
  let f : (Fin k → G₁) → (Fin k → G₂) := fun x i => φ (x i)
  have hfinj : Function.Injective f := fun x y h =>
    funext fun i => φ.injective (congrFun h i)
  let C' : Finset (Fin k → G₂) := C.image f
  rw [← Finset.card_image_of_injective C hfinj]
  have hSub' : (C' : Set (Fin k → G₂)) ⊆ {y | groupSumFunc k (φ S) y = true} := by
    intro y hy
    rw [Finset.coe_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    change groupSumFunc k (φ S) (f x) = true
    rw [groupSumFunc_eq_true_iff]
    have hx' := (groupSumFunc_eq_true_iff k S x).mp (hSub hx)
    calc ∑ i : Fin k, φ (x i) = φ (∑ i : Fin k, x i) := (map_sum φ _ _).symm
      _ = φ S := by rw [hx']
  have hperm₁ := isPermutation_groupSumFunc (G := G₁) k S
  have hperm₂ := isPermutation_groupSumFunc (G := G₂) k (φ S)
  have hsf₁ := (isCylinderIntersection_iff_isStarFree (hperm₁ ⟨0, hk⟩) hSub).mp hCyl
  have hsf₂ : IsStarFree (C' : Set (Fin k → G₂)) := by
    rintro ⟨center, offset, hne, hmem⟩
    apply hsf₁
    refine ⟨fun i => φ.symm (center i), fun i => φ.symm (offset i),
      fun i heq => hne i (φ.symm.injective heq), fun i => ?_⟩
    obtain ⟨x, hx, hfx⟩ := (Finset.coe_image (f := f) (s := C) ▸ hmem i)
    have hx_eq : x = Function.update (fun j => φ.symm (center j)) i (φ.symm (offset i)) := by
      funext j
      have hj := congrFun hfx j
      by_cases hji : j = i
      · subst hji; simpa [f] using congrArg φ.symm hj
      · simpa [f, hji] using congrArg φ.symm hj
    exact hx_eq ▸ hx
  exact card_le_alpha ⟨(isCylinderIntersection_iff_isStarFree (hperm₂ ⟨0, hk⟩) hSub').mpr hsf₂,
    hSub'⟩

/-- Transporting `α_k` across a group isomorphism `e : G₁ ≃+ G₂`. -/
lemma alpha_groupSumFunc_congr {k : ℕ} (hk : 1 ≤ k)
    {G₁ G₂ : Type*} [AddCommGroup G₁] [Finite G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Finite G₂] [DecidableEq G₂] (e : G₁ ≃+ G₂) (T : G₁) :
    alpha (groupSumFunc k T) = alpha (groupSumFunc k (e T)) :=
  le_antisymm (alpha_groupSumFunc_le_of_addEquiv hk e T)
    (by simpa using alpha_groupSumFunc_le_of_addEquiv hk e.symm (e T))

/-- Lemma 22 for `ℤ₂ⁿ`:
`α_k(f_{k,0}^{ℤ₂^{n₁}}) * α_k(f_{k,0}^{ℤ₂^{n₂}}) ≤ α_k(f_{k,0}^{ℤ₂^{n₁+n₂}})`. -/
public theorem alpha_z2_add_ge {k : ℕ} (hk : 1 ≤ k) (n₁ n₂ : ℕ) :
    alpha (groupSumFunc k (0 : Fin n₁ → ZMod 2)) *
        alpha (groupSumFunc k (0 : Fin n₂ → ZMod 2)) ≤
      alpha (groupSumFunc k (0 : Fin (n₁ + n₂) → ZMod 2)) := by
  let e : ((Fin n₁ → ZMod 2) × (Fin n₂ → ZMod 2)) ≃+ (Fin (n₁ + n₂) → ZMod 2) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun f => (fun i => f (Fin.castAdd n₂ i), fun j => f (Fin.natAdd n₁ j))
      left_inv := by
        rintro ⟨a, b⟩
        ext i <;> simp
      right_inv := by
        intro f
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp
      map_add' := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp }
  have h0 : e (0, 0) = (0 : Fin (n₁ + n₂) → ZMod 2) := map_zero e
  calc alpha (groupSumFunc k (0 : Fin n₁ → ZMod 2)) *
        alpha (groupSumFunc k (0 : Fin n₂ → ZMod 2))
      ≤ alpha (groupSumFunc k ((0 : Fin n₁ → ZMod 2), (0 : Fin n₂ → ZMod 2))) :=
        alpha_groupSumFunc_prod_ge hk 0 0
    _ = alpha (groupSumFunc k (e (0, 0))) := alpha_groupSumFunc_congr hk e (0, 0)
    _ = alpha (groupSumFunc k (0 : Fin (n₁ + n₂) → ZMod 2)) := by rw [h0]

/-- Lemma 22 (exact statement for doubling `n → 2n`):
`α_k(f_{k,0}^{ℤ₂ⁿ})² ≤ α_k(f_{k,0}^{ℤ₂^{2n}})`. -/
public theorem lemma22_z2_double {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (alpha (groupSumFunc k (0 : Fin n → ZMod 2))) ^ 2 ≤
      alpha (groupSumFunc k (0 : Fin (2 * n) → ZMod 2)) := by
  have h := alpha_z2_add_ge hk n n
  have h2n : n + n = 2 * n := by ring
  rw [sq, ← h2n]
  exact h

/-! ### Fast Decidable `X`-Free Verification Helper -/

/-- Given `(a, b) ∈ ZMod 4 × ZMod 4`, returns the unique `c ∈ ZMod 4` with `(a, b, c) ∈ linialX3`
if one exists, and `none` otherwise. -/
def thirdX3 (a b : ZMod 4) : Option (ZMod 4) :=
  if a = b then some a
  else if a = 0 ∧ b = 1 then some 2
  else if a = 1 ∧ b = 0 then some 3
  else if a = 2 ∧ b = 3 then some 0
  else if a = 3 ∧ b = 2 then some 1
  else none

lemma mem_linialX3_iff_thirdX3 (t : Fin 3 → ZMod 4) :
    t ∈ linialX3 ↔ thirdX3 (t 0) (t 1) = some (t 2) := by
  rw [mem_linialX3_iff]
  have h64 : ∀ a b c : ZMod 4,
      ((a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2) ∨
       (a = 3 ∧ b = 3 ∧ c = 3) ∨ (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 0 ∧ c = 3) ∨
       (a = 2 ∧ b = 3 ∧ c = 0) ∨ (a = 3 ∧ b = 2 ∧ c = 1)) ↔ thirdX3 a b = some c := by decide
  exact h64 (t 0) (t 1) (t 2)

/-- Pairwise check that a list `L` of vectors in `Fin n → ZMod 4` is `linialX3`-free:
for every distinct pair `a, b ∈ L`, the unique coordinatewise third completion (if it exists)
does not lie in `L`. -/
def checkX3Free {n : ℕ} (L : List (Fin n → ZMod 4)) : Bool :=
  L.all fun a =>
    L.all fun b =>
      if a = b then true
      else
        if h : ∀ i : Fin n, (thirdX3 (a i) (b i)).isSome then
          let c : Fin n → ZMod 4 := fun i => (thirdX3 (a i) (b i)).get (h i)
          !L.contains c
        else true

lemma isPatternFree_of_checkX3Free {n : ℕ} (L : List (Fin n → ZMod 4))
    (hcheck : checkX3Free L = true) :
    IsPatternFree linialX3 ({x | x ∈ L} : Set (Fin n → ZMod 4)) := by
  intro w hw hinj
  by_contra hall
  push Not at hall
  have h1 : ∀ i : Fin n, thirdX3 (w 0 i) (w 1 i) = some (w 2 i) := fun i =>
    (mem_linialX3_iff_thirdX3 (fun j => w j i)).mp (hall i)
  have hne : w 0 ≠ w 1 := fun h => absurd (hinj h) (by decide)
  have ha : w 0 ∈ L := hw 0
  have hb : w 1 ∈ L := hw 1
  have hc : w 2 ∈ L := hw 2
  have hcond := (List.all_eq_true.mp ((List.all_eq_true.mp hcheck) (w 0) ha)) (w 1) hb
  have hsome : ∀ i : Fin n, (thirdX3 (w 0 i) (w 1 i)).isSome := fun i => by
    rw [h1 i]; rfl
  split_ifs at hcond with hne'
  · exact absurd hne' hne
  · have hceq : (fun i : Fin n => (thirdX3 (w 0 i) (w 1 i)).get (hsome i)) = w 2 := by
      funext i
      exact Option.some.inj ((Option.some_get (hsome i)).trans (h1 i))
    dsimp only at hcond
    rw [hceq] at hcond
    simp [hc] at hcond

/-! ### Lemma 23: `α_3(f_3^{ℤ₂²}) = α_3(4, 4) = 8` and `ᾱ_3(4, 4) = 9` -/

/-- The 8-element `linialX3`-free subset of `ℤ₄²` corresponding to the bold entries in Lemma 23. -/
def witnessZ4_2 : List (Fin 2 → ZMod 4) :=
  [![0, 0], ![0, 1], ![1, 2], ![1, 3], ![2, 0], ![2, 1], ![3, 2], ![3, 3]]

lemma alpha_z2_two_ge_eight : 8 ≤ alpha (groupSumFunc 3 (0 : Fin 2 → ZMod 2)) := by
  rw [theorem19 2 0]
  have hnd : witnessZ4_2.Nodup := by decide
  have hchk : checkX3Free witnessZ4_2 = true := by decide
  let W : Finset (Fin 2 → ZMod 4) := witnessZ4_2.toFinset
  have hW : IsPatternFree linialX3 (W : Set (Fin 2 → ZMod 4)) := by
    have hset : (W : Set (Fin 2 → ZMod 4)) = {x | x ∈ witnessZ4_2} := by
      ext x; simp [W]
    rw [hset]
    exact isPatternFree_of_checkX3Free witnessZ4_2 hchk
  have hcard : W.card = 8 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  exact hcard ▸ card_le_maxPatternFree hW

/-- Elementary upper bound: any `G`-star-free edge-disjoint triangle family in `K_{4,4,4}` has
size at most `9`, i.e., `ᾱ_3(4, 4) ≤ 9`. -/
lemma barAlpha3_four_four_le_nine : barAlpha3 4 4 ≤ 9 := by
  classical
  rw [barAlpha3_eq_sSup_triFamily]
  have hne : {c : ℕ | ∃ T : Finset (Fin 4 × Fin 4 × Fin 4),
      IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c}.Nonempty :=
    ⟨0, ∅, ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
      fun _ _ _ ⟨_, hw⟩ _ _ => False.elim (Finset.notMem_empty _ hw), rfl⟩
  refine csSup_le hne ?_
  rintro c ⟨T, hdisj, hstar, rfl⟩
  by_contra hgt
  push Not at hgt
  -- By pigeonhole over `w : Fin 4`, some symbol `w₀` appears at least 3 times in `T`.
  have hsum_w : ∑ w : Fin 4, (T.filter (fun t => t.2.2 = w)).card = T.card := by
    have hpart : T = Finset.univ.biUnion fun w : Fin 4 => T.filter (fun t => t.2.2 = w) := by
      ext t; simp
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro w₁ _ w₂ _ hne'
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    exact hne' ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
  have hex_w : ∃ w₀ : Fin 4, 3 ≤ (T.filter (fun t => t.2.2 = w₀)).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ w : Fin 4, (T.filter (fun t => t.2.2 = w)).card ≤ ∑ _w : Fin 4, 2 :=
      Finset.sum_le_sum fun w _ => Nat.le_of_lt_succ (hall w)
    simp at hle
    omega
  obtain ⟨w₀, hw₀⟩ := hex_w
  set Tw := T.filter (fun t => t.2.2 = w₀)
  -- Project `T` onto `Fin 4 × Fin 4`: injective by `hdisj.1`.
  let proj : Fin 4 × Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun t => (t.1, t.2.1)
  have hproj_inj : Set.InjOn proj (T : Set _) := fun t₁ ht₁ t₂ ht₂ h => by
    have h' := Prod.mk.inj h
    exact hdisj.1 t₁ ht₁ t₂ ht₂ h'.1 h'.2
  let S : Finset (Fin 4 × Fin 4) := T.image proj
  have hScard : S.card = T.card := Finset.card_image_of_injOn hproj_inj
  -- Any two distinct triples `(r₁, c₁, w₀), (r₂, c₂, w₀) ∈ Tw` forbid `(r₁, c₂) ∈ S`.
  have hforb : ∀ t₁ ∈ Tw, ∀ t₂ ∈ Tw, t₁ ≠ t₂ → (t₁.1, t₂.2.1) ∉ S := by
    intro t₁ ht₁ t₂ ht₂ hne' hmem
    obtain ⟨t₃, ht₃, hproj3⟩ := Finset.mem_image.mp hmem
    have h1 := Finset.mem_filter.mp ht₁
    have h2 := Finset.mem_filter.mp ht₂
    have h' := Prod.mk.inj hproj3
    have hr3 : t₃.1 = t₁.1 := h'.1
    have hc3 : t₃.2.1 = t₂.2.1 := h'.2
    have hstar_mem : (t₁.1, t₂.2.1, w₀) ∈ T :=
      hstar t₁.1 t₂.2.1 w₀
        ⟨t₃.2.2, by rcases t₃ with ⟨a, b, c⟩; dsimp at hr3 hc3; subst hr3; subst hc3; exact ht₃⟩
        ⟨t₂.1, by rcases t₂ with ⟨a, b, c⟩; dsimp at h2; rw [← h2.2]; exact h2.1⟩
        ⟨t₁.2.1, by rcases t₁ with ⟨a, b, c⟩; dsimp at h1; rw [← h1.2]; exact h1.1⟩
    have hc_eq : t₁.2.1 = t₂.2.1 :=
      congrArg (fun t => t.2.1) (hdisj.2.1 t₁ h1.1 (t₁.1, t₂.2.1, w₀) hstar_mem rfl h1.2)
    exact hne' (hdisj.2.2 t₁ h1.1 t₂ h2.1 hc_eq (h1.2.trans h2.2.symm))
  -- Count forbidden cells: if `|Tw| = 4`, 12 cells are forbidden so `|S| ≤ 4`; if `|Tw| = 3`,
  -- 6 cells are forbidden and `(r₄, c₄)` must have symbol `w₀`, yielding `|Tw| = 4`.
  let forbPairs : Finset (Fin 4 × Fin 4) :=
    (Tw.offDiag).image (fun p => (p.1.1, p.2.2.1))
  have hforb_sub : forbPairs ⊆ Finset.univ \ S := by
    intro x hx
    obtain ⟨⟨t₁, t₂⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    have ⟨ht₁, ht₂, hne'⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hforb t₁ ht₁ t₂ ht₂ hne'⟩
  have hforb_card : forbPairs.card = Tw.card * (Tw.card - 1) := by
    rw [Finset.card_image_of_injOn, Finset.offDiag_card, Nat.mul_sub_one]
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
    have ha₁ := Finset.mem_filter.mp (Finset.mem_offDiag.mp h1).1
    have hb₁ := Finset.mem_filter.mp (Finset.mem_offDiag.mp h1).2.1
    have ha₂ := Finset.mem_filter.mp (Finset.mem_offDiag.mp h2).1
    have hb₂ := Finset.mem_filter.mp (Finset.mem_offDiag.mp h2).2.1
    have h' := Prod.mk.inj hEq
    have ha : a₁ = a₂ := hdisj.2.1 a₁ ha₁.1 a₂ ha₂.1 h'.1 (ha₁.2.trans ha₂.2.symm)
    have hb : b₁ = b₂ := hdisj.2.2 b₁ hb₁.1 b₂ hb₂.1 h'.2 (hb₁.2.trans hb₂.2.symm)
    exact Prod.ext ha hb
  have hScard_le : S.card + forbPairs.card ≤ 16 := by
    have h1 := Finset.card_le_card hforb_sub
    have hS16 : S.card ≤ 16 := by
      simpa [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin] at h1
    omega
  have hTw_le4 : Tw.card ≤ 4 := by
    have hinj_r : Set.InjOn Prod.fst (Tw : Set _) := fun t₁ ht₁ t₂ ht₂ hr =>
      hdisj.2.1 t₁ (Finset.mem_filter.mp ht₁).1 t₂ (Finset.mem_filter.mp ht₂).1 hr
        ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm)
    calc Tw.card = (Tw.image Prod.fst).card := (Finset.card_image_of_injOn hinj_r).symm
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
      _ = 4 := by simp
  have hTw3 : Tw.card = 3 := by
    have hcases : Tw.card = 3 ∨ Tw.card = 4 := by omega
    rcases hcases with h3 | h4
    · exact h3
    · rw [hforb_card, h4] at hScard_le; omega
  have hS10 : S.card = 10 := by
    rw [hforb_card, hTw3] at hScard_le
    omega
  have hS_eq : S = Finset.univ \ forbPairs := by
    have hsub : S ⊆ Finset.univ \ forbPairs := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxf => ?_⟩
      exact (Finset.mem_sdiff.mp (hforb_sub hxf)).2 hx
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, hforb_card, hTw3, hS10]
  -- Let `r₄` be the unique row not in `Tw.image Prod.fst`.
  have hrows_card : (Tw.image Prod.fst).card = 3 := by
    rw [Finset.card_image_of_injOn, hTw3]
    intro t₁ ht₁ t₂ ht₂ hr
    exact hdisj.2.1 t₁ (Finset.mem_filter.mp ht₁).1 t₂ (Finset.mem_filter.mp ht₂).1 hr
      ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm)
  have hrows_lt : (Tw.image Prod.fst).card < (Finset.univ : Finset (Fin 4)).card := by
    simp [hrows_card]
  obtain ⟨r₄, _, hr₄⟩ := Finset.exists_mem_notMem_of_card_lt_card hrows_lt
  -- Every cell `(r₄, c)` (`c : Fin 4`) lies in `S` (not in `forbPairs`), so row `r₄` has 4
  -- distinct symbols in `Fin 4`, forcing some `(r₄, c₀, w₀) ∈ T`, contradiction.
  have hr₄_all : ∀ c : Fin 4, (r₄, c) ∈ S := by
    intro c
    rw [hS_eq, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hf => ?_⟩
    obtain ⟨⟨t₁, t₂⟩, hp, hEq⟩ := Finset.mem_image.mp hf
    have hr1 : t₁.1 = r₄ := congrArg Prod.fst hEq
    exact hr₄ (Finset.mem_image.mpr ⟨t₁, (Finset.mem_offDiag.mp hp).1, hr1⟩)
  let row4 : Finset (Fin 4 × Fin 4 × Fin 4) := T.filter (fun t => t.1 = r₄)
  have hrow4_card : row4.card = 4 := by
    have hbij : row4.card = (Finset.univ : Finset (Fin 4)).card := by
      refine Finset.card_bij (fun t _ => t.2.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro t₁ ht₁ t₂ ht₂ hc
        have h1 := Finset.mem_filter.mp ht₁
        have h2 := Finset.mem_filter.mp ht₂
        exact hdisj.1 t₁ h1.1 t₂ h2.1 (h1.2.trans h2.2.symm) hc
      · intro c _
        obtain ⟨t, ht, hproj⟩ := Finset.mem_image.mp (hr₄_all c)
        exact ⟨t, Finset.mem_filter.mpr ⟨ht, congrArg Prod.fst hproj⟩, congrArg Prod.snd hproj⟩
    simpa using hbij
  have hrow4_syms : (row4.image (fun t => t.2.2)).card = 4 := by
    rw [Finset.card_image_of_injOn, hrow4_card]
    intro t₁ ht₁ t₂ ht₂ hw
    have h1 := Finset.mem_filter.mp ht₁
    have h2 := Finset.mem_filter.mp ht₂
    exact hdisj.2.1 t₁ h1.1 t₂ h2.1 (h1.2.trans h2.2.symm) hw
  have hsyms_univ : row4.image (fun t => t.2.2) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hrow4_syms)
  have hw₀_mem : w₀ ∈ row4.image (fun t => t.2.2) := hsyms_univ ▸ Finset.mem_univ w₀
  obtain ⟨t, ht, htw⟩ := Finset.mem_image.mp hw₀_mem
  have htT := (Finset.mem_filter.mp ht).1
  have htr := (Finset.mem_filter.mp ht).2
  exact hr₄ (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htT, htw⟩, htr⟩)

private def checkTriList {n N : ℕ} (L : List (Fin n × Fin n × Fin N)) : Bool :=
  (L.all fun t₁ => L.all fun t₂ =>
    (!(t₁.1 == t₂.1 && t₁.2.1 == t₂.2.1) || t₁ == t₂) &&
    (!(t₁.1 == t₂.1 && t₁.2.2 == t₂.2.2) || t₁ == t₂) &&
    (!(t₁.2.1 == t₂.2.1 && t₁.2.2 == t₂.2.2) || t₁ == t₂)) &&
  (L.all fun t₁ => L.all fun t₂ => L.all fun t₃ =>
    (!(t₁.1 == t₃.1 && t₁.2.1 == t₂.2.1 && t₂.2.2 == t₃.2.2) || L.contains (t₁.1, t₁.2.1, t₂.2.2)))

private lemma triList_props {n N : ℕ} (L : List (Fin n × Fin n × Fin N))
    (h : checkTriList L = true) :
    IsEdgeDisjointTriFamily L.toFinset ∧ IsGStarFree L.toFinset := by
  have ⟨hd, hs⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t₁ h₁ t₂ h₂ hr hc
    have hcnd := List.all_eq_true.mp (List.all_eq_true.mp hd t₁ (List.mem_toFinset.mp h₁)) t₂
      (List.mem_toFinset.mp h₂)
    simp only [hr, hc, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at hcnd
    exact hcnd.1.1
  · intro t₁ h₁ t₂ h₂ hr hw
    have hcnd := List.all_eq_true.mp (List.all_eq_true.mp hd t₁ (List.mem_toFinset.mp h₁)) t₂
      (List.mem_toFinset.mp h₂)
    simp only [hr, hw, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at hcnd
    exact hcnd.1.2
  · intro t₁ h₁ t₂ h₂ hc hw
    have hcnd := List.all_eq_true.mp (List.all_eq_true.mp hd t₁ (List.mem_toFinset.mp h₁)) t₂
      (List.mem_toFinset.mp h₂)
    simp only [hc, hw, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at hcnd
    exact hcnd.2
  · rintro r c w ⟨w', h₁⟩ ⟨r', h₂⟩ ⟨c', h₃⟩
    have hcnd := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hs (r, c, w') (List.mem_toFinset.mp h₁))
        (r', c, w) (List.mem_toFinset.mp h₂)) (r, c', w) (List.mem_toFinset.mp h₃)
    simpa [List.mem_toFinset] using hcnd

/-- Lemma 23 (`ᾱ_3(4, 4) = 9`): matches the 9-entry partial table in Section 4.3 (lines 371–375). -/
public theorem lemma23_barAlpha3_4_4 : barAlpha3 4 4 = 9 := by
  apply le_antisymm barAlpha3_four_four_le_nine
  rw [barAlpha3_eq_sSup_triFamily]
  let L : List (Fin 4 × Fin 4 × Fin 4) :=
    [(0, 0, 0), (1, 1, 0), (2, 2, 0), (0, 3, 2), (1, 3, 3), (2, 3, 1),
      (3, 0, 1), (3, 1, 2), (3, 2, 3)]
  have hchk : checkTriList L = true := by decide
  have ⟨hdisj, hstar⟩ := triList_props L hchk
  have hbdd : BddAbove {c : ℕ | ∃ T' : Finset (Fin 4 × Fin 4 × Fin 4),
      IsEdgeDisjointTriFamily T' ∧ IsGStarFree T' ∧ T'.card = c} :=
    ⟨Fintype.card (Fin 4 × Fin 4 × Fin 4), fun _ ⟨T', _, _, hc⟩ => hc ▸ T'.card_le_univ⟩
  exact le_csSup hbdd ⟨L.toFinset, hdisj, hstar, by decide⟩

private lemma derangement_fin3 (j0 j1 j2 : Fin 3)
    (h0 : j0 ≠ 0) (h1 : j1 ≠ 1) (h2 : j2 ≠ 2)
    (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h12 : j1 ≠ j2) :
    (j0 = 1 ∧ j1 = 2 ∧ j2 = 0) ∨ (j0 = 2 ∧ j1 = 0 ∧ j2 = 1) := by
  revert j0 j1 j2; decide

/-- Elementary upper bound: every `4 × 4` Latin square (`IsLineInjective A`) satisfies
`α(funcOfMap A) ≤ 8`, i.e., `α_3(4, 4) ≤ 8`. -/
lemma alphaMax_four_four_le_eight : alphaMax 2 4 4 ≤ 8 := by
  classical
  obtain ⟨f, hf, halpha⟩ := exists_linjection_alpha_eq_alphaMax (m := 2) (n := 4) (N := 4)
    (by decide) le_rfl
  obtain ⟨C, ⟨hCyl, hSub⟩, hCcard⟩ := exists_card_eq_alpha f
  rw [← halpha, ← hCcard]
  by_contra hgt
  push Not at hgt
  -- Extract the total Latin square `A : Fin 4 → Fin 4 → Fin 4` associated to `f`.
  let A : Fin 4 → Fin 4 → Fin 4 := fun r c =>
    nofLast (graphPoint hf.1 (NOF.view (Fin.last 2) (mkNOFInput ![r, c] 0)))
  have hA_eval : ∀ r c, f (mkNOFInput ![r, c] (A r c)) = true := by
    intro r c
    have hpt := graphPoint_mem_line hf.1 (NOF.view (Fin.last 2) (mkNOFInput ![r, c] 0))
    have hpref : nofPrefix (graphPoint hf.1 (NOF.view (Fin.last 2) (mkNOFInput ![r, c] 0))) =
        ![r, c] := by
      simpa [nofPrefix_mkNOFInput] using nofPrefix_eq_of_view_last_eq hpt
    have heq : mkNOFInput ![r, c] (A r c) =
        graphPoint hf.1 (NOF.view (Fin.last 2) (mkNOFInput ![r, c] 0)) := by
      conv_lhs => rw [← hpref]
      exact mkNOFInput_nofPrefix_nofLast _
    rw [heq]
    exact graphPoint_eval hf.1 _
  have hA_iff : ∀ r c w, f (mkNOFInput ![r, c] w) = true ↔ A r c = w := by
    intro r c w
    constructor
    · intro h
      have hv : NOF.view (Fin.last 2) (mkNOFInput ![r, c] w) =
          NOF.view (Fin.last 2) (mkNOFInput ![r, c] 0) :=
        view_last_mkNOFInput_eq ![r, c] w 0
      have heq := eq_graphPoint hf.1 hv h
      simpa [A] using (congrArg nofLast heq).symm
    · rintro rfl; exact hA_eval r c
  have hA_row_inj : ∀ r c₁ c₂, A r c₁ = A r c₂ → c₁ = c₂ := by
    intro r c₁ c₂ hEq
    have hv : NOF.view (1 : Fin 3) (mkNOFInput ![r, c₁] (A r c₁)) =
        NOF.view 1 (mkNOFInput ![r, c₂] (A r c₂)) :=
      (view_triToNOF_iff (r, c₁, A r c₁) (r, c₂, A r c₂)).2.1.mpr ⟨rfl, hEq⟩
    have heq := hf.2 1 _ _ _ hv rfl (hA_eval r c₁) (hA_eval r c₂)
    have := congrArg (fun v => nofPrefix v 1) heq
    simpa using this
  have hA_col_inj : ∀ r₁ r₂ c, A r₁ c = A r₂ c → r₁ = r₂ := by
    intro r₁ r₂ c hEq
    have hv : NOF.view (0 : Fin 3) (mkNOFInput ![r₁, c] (A r₁ c)) =
        NOF.view 0 (mkNOFInput ![r₂, c] (A r₂ c)) :=
      (view_triToNOF_iff (r₁, c, A r₁ c) (r₂, c, A r₂ c)).1.mpr ⟨rfl, hEq⟩
    have heq := hf.2 0 _ _ _ hv rfl (hA_eval r₁ c) (hA_eval r₂ c)
    have := congrArg (fun v => nofPrefix v 0) heq
    simpa using this
  -- Project `C` onto `S ⊆ Fin 4 × Fin 4`.
  let S : Finset (Fin 4 × Fin 4) := C.image (fun v => (nofPrefix v 0, nofPrefix v 1))
  have hS_mem : ∀ r c, (r, c) ∈ S ↔ mkNOFInput ![r, c] (A r c) ∈ C := by
    intro r c
    simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨v, hvC, hrc⟩
      have hr : nofPrefix v 0 = r := congrArg Prod.fst hrc
      have hc : nofPrefix v 1 = c := congrArg Prod.snd hrc
      have hpf : nofPrefix v = ![r, c] := by funext j; fin_cases j <;> assumption
      have hv_eq : v = mkNOFInput ![r, c] (nofLast v) := by
        rw [← hpf]; exact (mkNOFInput_nofPrefix_nofLast v).symm
      have hftrue : f (mkNOFInput ![r, c] (nofLast v)) = true := hv_eq ▸ hSub hvC
      have hAw : A r c = nofLast v := (hA_iff r c _).mp hftrue
      rwa [hAw, ← hv_eq]
    · intro hmem
      exact ⟨mkNOFInput ![r, c] (A r c), hmem, by simp⟩
  have hScard : S.card = C.card := by
    refine Finset.card_image_of_injOn fun u hu v hv hEq => ?_
    have hpf : nofPrefix u = nofPrefix v := by
      funext j; fin_cases j
      · exact congrArg Prod.fst hEq
      · exact congrArg Prod.snd hEq
    have hvu : NOF.view (Fin.last 2) u = NOF.view (Fin.last 2) v :=
      view_last_eq_of_nofPrefix_eq hpf
    exact hf.2 (Fin.last 2) _ u v hvu rfl (hSub hu) (hSub hv)
  -- Star-freeness of `S` for `A`: if `(r, c) ∈ S`, `(r', c) ∈ S`, `(r, c') ∈ S` with
  -- `A r' c = A r c' = w`, then `A r c = w`.
  have hS_star : ∀ r c r' c' : Fin 4,
      (r, c) ∈ S → (r', c) ∈ S → (r, c') ∈ S → A r' c = A r c' → A r c = A r' c := by
    intro r c r' c' hrc hr'c hrc' hAw
    have hnoex := (no_extra_clique_iff_isCylinderIntersection C).mpr hCyl
    have hmemC : mkNOFInput ![r, c] (A r' c) ∈ C := by
      refine hnoex (mkNOFInput ![r, c] (A r' c)) fun i => ?_
      fin_cases i
      · exact ⟨mkNOFInput ![r', c] (A r' c), (hS_mem r' c).mp hr'c,
          (view_triToNOF_iff (r', c, A r' c) (r, c, A r' c)).1.mpr ⟨rfl, rfl⟩⟩
      · exact ⟨mkNOFInput ![r, c'] (A r c'), (hS_mem r c').mp hrc',
          (view_triToNOF_iff (r, c', A r c') (r, c, A r' c)).2.1.mpr ⟨rfl, hAw.symm⟩⟩
      · exact ⟨mkNOFInput ![r, c] (A r c), (hS_mem r c).mp hrc,
          (view_triToNOF_iff (r, c, A r c) (r, c, A r' c)).2.2.mpr ⟨rfl, rfl⟩⟩
    exact (hA_iff r c (A r' c)).mp (hSub hmemC)
  -- By pigeonhole over `w : Fin 4`, some symbol `w₀` appears at least 3 times in `S`.
  have hsum_w : ∑ w : Fin 4, (S.filter (fun p => A p.1 p.2 = w)).card = S.card := by
    have hpart : S = Finset.univ.biUnion fun w : Fin 4 => S.filter (fun p => A p.1 p.2 = w) := by
      ext p; simp
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro w₁ _ w₂ _ hne'
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne' ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hex_w : ∃ w₀ : Fin 4, 3 ≤ (S.filter (fun p => A p.1 p.2 = w₀)).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ w : Fin 4, (S.filter (fun p => A p.1 p.2 = w)).card ≤ ∑ _w : Fin 4, 2 :=
      Finset.sum_le_sum fun w _ => Nat.le_of_lt_succ (hall w)
    simp at hle
    omega
  obtain ⟨w₀, hw₀⟩ := hex_w
  set Sw := S.filter (fun p => A p.1 p.2 = w₀)
  -- Off-diagonal cells of `Sw` are forbidden in `S`.
  have hforb : ∀ p₁ ∈ Sw, ∀ p₂ ∈ Sw, p₁ ≠ p₂ → (p₁.1, p₂.2) ∉ S := by
    intro p₁ hp₁ p₂ hp₂ hne' hmem
    have h1 := Finset.mem_filter.mp hp₁
    have h2 := Finset.mem_filter.mp hp₂
    have hEq := hS_star p₁.1 p₂.2 p₂.1 p₁.2 hmem h2.1 h1.1 (h2.2.trans h1.2.symm)
    have hc : p₂.2 = p₁.2 := hA_row_inj p₁.1 p₂.2 p₁.2 (hEq.trans (h2.2.trans h1.2.symm))
    have hr : p₁.1 = p₂.1 := hA_col_inj p₁.1 p₂.1 p₁.2 (h1.2.trans (hc ▸ h2.2).symm)
    exact hne' (Prod.ext hr hc.symm)
  let forbPairs : Finset (Fin 4 × Fin 4) := (Sw.offDiag).image (fun q => (q.1.1, q.2.2))
  have hforb_card : forbPairs.card = Sw.card * (Sw.card - 1) := by
    rw [Finset.card_image_of_injOn, Finset.offDiag_card, Nat.mul_sub_one]
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
    have ha₁ := Finset.mem_filter.mp (Finset.mem_offDiag.mp h1).1
    have hb₁ := Finset.mem_filter.mp (Finset.mem_offDiag.mp h1).2.1
    have ha₂ := Finset.mem_filter.mp (Finset.mem_offDiag.mp h2).1
    have hb₂ := Finset.mem_filter.mp (Finset.mem_offDiag.mp h2).2.1
    have h' := Prod.mk.inj hEq
    have hr : a₁.1 = a₂.1 := h'.1
    have hc : b₁.2 = b₂.2 := h'.2
    have ha : a₁ = a₂ := Prod.ext hr (hA_row_inj a₁.1 a₁.2 a₂.2 (ha₁.2.trans (hr ▸ ha₂.2).symm))
    have hb : b₁ = b₂ := Prod.ext (hA_col_inj b₁.1 b₂.1 b₁.2 (hb₁.2.trans (hc ▸ hb₂.2).symm)) hc
    exact Prod.ext ha hb
  have hforb_disj : Disjoint S forbPairs := by
    rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    have ⟨hp₁, hp₂, hne'⟩ := Finset.mem_offDiag.mp hp
    exact hforb p₁ hp₁ p₂ hp₂ hne'
  have hSw_le4 : Sw.card ≤ 4 := by
    have hinj : Set.InjOn Prod.fst (Sw : Set _) := fun p₁ hp₁ p₂ hp₂ hr =>
      Prod.ext hr (hA_row_inj p₁.1 p₁.2 p₂.2
        ((Finset.mem_filter.mp hp₁).2.trans (hr ▸ (Finset.mem_filter.mp hp₂).2).symm))
    calc Sw.card = (Sw.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
      _ = 4 := by simp
  have hScard_le : S.card + forbPairs.card ≤ 16 := by
    have h1 := Finset.card_le_univ (S ∪ forbPairs)
    rw [Finset.card_union_of_disjoint hforb_disj, Fintype.card_prod, Fintype.card_fin] at h1
    exact h1
  have hSw3 : Sw.card = 3 := by
    have hcases : Sw.card = 3 ∨ Sw.card = 4 := by omega
    rcases hcases with h3 | h4
    · exact h3
    · rw [hforb_card, h4] at hScard_le; omega
  -- Extract the 3 points of `Sw` and the 4th row `r₄` and 4th col `c₄`.
  have hrows_card : (Sw.image Prod.fst).card = 3 := by
    rw [Finset.card_image_of_injOn, hSw3]
    intro p₁ hp₁ p₂ hp₂ hr
    exact Prod.ext hr (hA_row_inj p₁.1 p₁.2 p₂.2
      ((Finset.mem_filter.mp hp₁).2.trans (hr ▸ (Finset.mem_filter.mp hp₂).2).symm))
  have hcols_card : (Sw.image Prod.snd).card = 3 := by
    rw [Finset.card_image_of_injOn, hSw3]
    intro p₁ hp₁ p₂ hp₂ hc
    exact Prod.ext (hA_col_inj p₁.1 p₂.1 p₁.2
      ((Finset.mem_filter.mp hp₁).2.trans (hc ▸ (Finset.mem_filter.mp hp₂).2).symm)) hc
  obtain ⟨r₄, _, hr₄⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Sw.image Prod.fst).card < (Finset.univ : Finset (Fin 4)).card by simp [hrows_card])
  obtain ⟨c₄, _, hc₄⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Sw.image Prod.snd).card < (Finset.univ : Finset (Fin 4)).card by simp [hcols_card])
  -- Since `A` is a Latin square, `A r₄ c₄ = w₀`, hence `(r₄, c₄) ∉ S`.
  have hAr₄c₄ : A r₄ c₄ = w₀ := by
    have hbij : Function.Bijective (fun c : Fin 4 => A r₄ c) :=
      (Finite.injective_iff_bijective.mp (fun c₁ c₂ h => hA_row_inj r₄ c₁ c₂ h))
    obtain ⟨c, hc⟩ := hbij.2 w₀
    have hc_eq : c = c₄ := by
      by_contra hne'
      have hc_mem : c ∈ Sw.image Prod.snd := by
        have hcompl : (Finset.univ.erase c₄ : Finset (Fin 4)) = Sw.image Prod.snd := by
          refine Finset.eq_of_subset_of_card_le ?_ (by simp [hcols_card])
          intro x hx
          by_contra hxnot
          have hsub : Sw.image Prod.snd ⊆ Finset.univ.erase c₄ :=
            fun y hy => Finset.mem_erase.mpr ⟨fun h => hc₄ (h ▸ hy), Finset.mem_univ _⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcols_card])
          exact hxnot (heq ▸ hx)
        rw [← hcompl]
        exact Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc_mem
      have hpr : r₄ = p.1 := hA_col_inj r₄ p.1 p.2 (hc.trans (Finset.mem_filter.mp hp).2.symm)
      exact hr₄ (Finset.mem_image.mpr ⟨p, hp, hpr.symm⟩)
    exact hc_eq ▸ hc
  have hr₄c₄_notS : (r₄, c₄) ∉ S := fun hmem =>
    hr₄ (Finset.mem_image.mpr ⟨(r₄, c₄), Finset.mem_filter.mpr ⟨hmem, hAr₄c₄⟩, rfl⟩)
  have hr₄c₄_notF : (r₄, c₄) ∉ forbPairs := by
    intro hf
    obtain ⟨⟨p₁, _⟩, hp, hEq⟩ := Finset.mem_image.mp hf
    exact hr₄ (Finset.mem_image.mpr ⟨p₁, (Finset.mem_offDiag.mp hp).1, congrArg Prod.fst hEq⟩)
  -- `S`, `forbPairs`, and `{(r₄, c₄)}` are pairwise disjoint, forcing `S.card = 9` and
  -- `S = Finset.univ \ insert (r₄, c₄) forbPairs`.
  have hS9 : S.card = 9 := by
    have hdisj2 : Disjoint (S ∪ forbPairs) {(r₄, c₄)} := by
      simp [hr₄c₄_notS, hr₄c₄_notF]
    have hle := Finset.card_le_univ ((S ∪ forbPairs) ∪ {(r₄, c₄)})
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hforb_disj,
      Finset.card_singleton, hforb_card, hSw3, Fintype.card_prod, Fintype.card_fin] at hle
    omega
  have hS_eq : S = Finset.univ \ insert (r₄, c₄) forbPairs := by
    have hsub : S ⊆ Finset.univ \ insert (r₄, c₄) forbPairs := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hf
      · exact hr₄c₄_notS hx
      · exact Finset.disjoint_left.mp hforb_disj hx hf
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem hr₄c₄_notF,
      hforb_card, hSw3, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hS9]
  -- Enumerate the 3 points of `Sw` as `p 0, p 1, p 2`.
  have hex3 : ∃ p : Fin 3 → Fin 4 × Fin 4, Function.Injective p ∧ ∀ i, p i ∈ Sw := by
    let e := (Fintype.equivFinOfCardEq (by simp [hSw3] : Fintype.card {x // x ∈ Sw} = 3)).symm
    exact ⟨fun i => (e i).1, fun a b h => e.injective (Subtype.ext h), fun i => (e i).2⟩
  obtain ⟨p, hp_inj, hp_mem⟩ := hex3
  let r : Fin 3 → Fin 4 := fun i => (p i).1
  let col : Fin 3 → Fin 4 := fun i => (p i).2
  have hr_inj : Function.Injective r := fun i j h => by
    have h' : (p i).1 = (p j).1 := h
    exact hp_inj (Prod.ext h' (hA_row_inj _ _ _
      ((Finset.mem_filter.mp (hp_mem i)).2.trans (h' ▸ (Finset.mem_filter.mp (hp_mem j)).2).symm)))
  have hc_inj : Function.Injective col := fun i j h => by
    have h' : (p i).2 = (p j).2 := h
    have hwi := (Finset.mem_filter.mp (hp_mem i)).2
    have hwj := (Finset.mem_filter.mp (hp_mem j)).2
    exact hp_inj (Prod.ext (hA_col_inj _ _ _ (hwi.trans (h' ▸ hwj).symm)) h')
  have hr_ne4 : ∀ i, r i ≠ r₄ := fun i h => hr₄ (Finset.mem_image.mpr ⟨p i, hp_mem i, h⟩)
  have hc_ne4 : ∀ i, col i ≠ c₄ := fun i h => hc₄ (Finset.mem_image.mpr ⟨p i, hp_mem i, h⟩)
  have hS_row4 : ∀ i : Fin 3, (r₄, col i) ∈ S := by
    intro i
    rw [hS_eq, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hi => ?_⟩
    rcases Finset.mem_insert.mp hi with hEq | hf
    · exact hc_ne4 i (congrArg Prod.snd hEq)
    · obtain ⟨⟨q₁, _⟩, hq, hEq⟩ := Finset.mem_image.mp hf
      exact hr₄ (Finset.mem_image.mpr ⟨q₁, (Finset.mem_offDiag.mp hq).1, congrArg Prod.fst hEq⟩)
  have hS_col4 : ∀ i : Fin 3, (r i, c₄) ∈ S := by
    intro i
    rw [hS_eq, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hi => ?_⟩
    rcases Finset.mem_insert.mp hi with hEq | hf
    · exact hr_ne4 i (congrArg Prod.fst hEq)
    · obtain ⟨⟨_, q₂⟩, hq, hEq⟩ := Finset.mem_image.mp hf
      exact hc₄ (Finset.mem_image.mpr ⟨q₂, (Finset.mem_offDiag.mp hq).2.1, congrArg Prod.snd hEq⟩)
  -- Define `u i = A r₄ (col i)` and `v i = A (r i) c₄`: both are bijections `Fin 3 → Fin 4 \ {w₀}`
  -- with `u i ≠ v i` for all `i` (otherwise `(r i, col i), (r₄, col i), (r i, c₄)` form a star!).
  let u : Fin 3 → Fin 4 := fun i => A r₄ (col i)
  let v : Fin 3 → Fin 4 := fun i => A (r i) c₄
  have hu_ne : ∀ i, u i ≠ w₀ := fun i h => hc_ne4 i (hA_row_inj r₄ (col i) c₄ (h.trans hAr₄c₄.symm))
  have hv_ne : ∀ i, v i ≠ w₀ := fun i h => hr_ne4 i (hA_col_inj (r i) r₄ c₄ (h.trans hAr₄c₄.symm))
  have hu_inj : Function.Injective u := fun i j h => hc_inj (hA_row_inj r₄ _ _ h)
  have hv_inj : Function.Injective v := fun i j h => hr_inj (hA_col_inj _ _ c₄ h)
  have huv_ne : ∀ i : Fin 3, u i ≠ v i := fun i h => by
    have hst := hS_star (r i) (col i) r₄ c₄ (Finset.mem_filter.mp (hp_mem i)).1
      (hS_row4 i) (hS_col4 i) h
    exact hu_ne i (hst.symm.trans (Finset.mem_filter.mp (hp_mem i)).2)
  -- Since `u` and `v` both cover `Fin 4 \ {w₀}`, every `v i` is some `u j` with `j ≠ i`.
  have hv_in_u : ∀ x : Fin 4, x ≠ w₀ → ∃ j : Fin 3, u j = x := by
    intro x hx
    have hcard_u : (Finset.univ.image u).card = 3 := by
      rw [Finset.card_image_of_injective _ hu_inj]; simp
    have hsub : Finset.univ.image u ⊆ Finset.univ.erase w₀ := by
      intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨hu_ne j, Finset.mem_univ _⟩
    have heq : Finset.univ.image u = Finset.univ.erase w₀ :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hcard_u])
    have hxmem : x ∈ Finset.univ.image u := heq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxmem
    exact ⟨j, hj⟩
  -- Every value in `Fin 4` is either `w₀`, `u 0`, `u 1`, or `u 2`.
  have hfour : ∀ x : Fin 4, x = w₀ ∨ x = u 0 ∨ x = u 1 ∨ x = u 2 := by
    intro x
    by_cases hxw : x = w₀
    · exact Or.inl hxw
    · obtain ⟨j, rfl⟩ := hv_in_u x hxw
      fin_cases j <;> simp
  -- Derangement on 3 elements: either `v = (u 1, u 2, u 0)` or `v = (u 2, u 0, u 1)`.
  have hcycle : (v 0 = u 1 ∧ v 1 = u 2 ∧ v 2 = u 0) ∨ (v 0 = u 2 ∧ v 1 = u 0 ∧ v 2 = u 1) := by
    obtain ⟨j0, hj0⟩ := hv_in_u (v 0) (hv_ne 0)
    obtain ⟨j1, hj1⟩ := hv_in_u (v 1) (hv_ne 1)
    obtain ⟨j2, hj2⟩ := hv_in_u (v 2) (hv_ne 2)
    have h0 : j0 ≠ 0 := fun h => huv_ne 0 (h ▸ hj0)
    have h1 : j1 ≠ 1 := fun h => huv_ne 1 (h ▸ hj1)
    have h2 : j2 ≠ 2 := fun h => huv_ne 2 (h ▸ hj2)
    have h01 : j0 ≠ j1 := fun h => absurd (hv_inj (hj0.symm.trans (h ▸ hj1))) (by decide)
    have h02 : j0 ≠ j2 := fun h => absurd (hv_inj (hj0.symm.trans (h ▸ hj2))) (by decide)
    have h12 : j1 ≠ j2 := fun h => absurd (hv_inj (hj1.symm.trans (h ▸ hj2))) (by decide)
    rcases derangement_fin3 j0 j1 j2 h0 h1 h2 h01 h02 h12 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨hj0.symm, hj1.symm, hj2.symm⟩
    · exact Or.inr ⟨hj0.symm, hj1.symm, hj2.symm⟩
  -- Helper: any cell `(r i, col k)` (`i ≠ k`) cannot hold `w₀`, `v i`, or `u k`.
  have hcell_ne : ∀ i k : Fin 3, i ≠ k →
      A (r i) (col k) ≠ w₀ ∧ A (r i) (col k) ≠ v i ∧ A (r i) (col k) ≠ u k := by
    intro i k hik
    refine ⟨fun h => hik (hc_inj (hA_row_inj (r i) (col k) (col i)
        (h.trans (Finset.mem_filter.mp (hp_mem i)).2.symm))).symm,
      fun h => hc_ne4 k (hA_row_inj (r i) (col k) c₄ h),
      fun h => hr_ne4 i (hA_col_inj (r i) r₄ (col k) h)⟩
  -- Both 3-cycle orientations force a duplicate in a column!
  rcases hcycle with ⟨hv0, hv1, hv2⟩ | ⟨hv0, hv1, hv2⟩
  · -- `v 0 = u 1, v 1 = u 2, v 2 = u 0`.
    -- `A (r 0) (col 2)` avoids `w₀, u 1, u 2`, so it must be `u 0`.
    have h02 : A (r 0) (col 2) = u 0 := by
      have ⟨ha, hb, hc⟩ := hcell_ne 0 2 (by decide)
      rcases hfour (A (r 0) (col 2)) with h | h | h | h
      · exact False.elim (ha h)
      · exact h
      · exact False.elim (hb (h.trans hv0.symm))
      · exact False.elim (hc h)
    -- `A (r 2) (col 1)` avoids `w₀, u 0, u 1`, so it must be `u 2`.
    have h21 : A (r 2) (col 1) = u 2 := by
      have ⟨ha, hb, hc⟩ := hcell_ne 2 1 (by decide)
      rcases hfour (A (r 2) (col 1)) with h | h | h | h
      · exact False.elim (ha h)
      · exact False.elim (hb (h.trans hv2.symm))
      · exact False.elim (hc h)
      · exact h
    -- `A (r 0) (col 1)` avoids `w₀, u 1, u 0` (from `(r 0, col 2)`), so it must be `u 2` —
    -- colliding with `A (r 2) (col 1) = u 2`!
    have h01 : A (r 0) (col 1) = u 2 := by
      have ⟨ha, hb, _⟩ := hcell_ne 0 1 (by decide)
      rcases hfour (A (r 0) (col 1)) with h | h | h | h
      · exact False.elim (ha h)
      · exact False.elim ((by decide : (1 : Fin 3) ≠ 2)
          (hc_inj (hA_row_inj (r 0) (col 1) (col 2) (h.trans h02.symm))))
      · exact False.elim (hb (h.trans hv0.symm))
      · exact h
    exact (by decide : (0 : Fin 3) ≠ 2)
      (hr_inj (hA_col_inj (r 0) (r 2) (col 1) (h01.trans h21.symm)))
  · -- `v 0 = u 2, v 1 = u 0, v 2 = u 1`.
    -- `A (r 0) (col 1)` avoids `w₀, u 2, u 1`, so it must be `u 0`.
    have h01 : A (r 0) (col 1) = u 0 := by
      have ⟨ha, hb, hc⟩ := hcell_ne 0 1 (by decide)
      rcases hfour (A (r 0) (col 1)) with h | h | h | h
      · exact False.elim (ha h)
      · exact h
      · exact False.elim (hc h)
      · exact False.elim (hb (h.trans hv0.symm))
    -- `A (r 1) (col 2)` avoids `w₀, u 0, u 2`, so it must be `u 1`.
    have h12 : A (r 1) (col 2) = u 1 := by
      have ⟨ha, hb, hc⟩ := hcell_ne 1 2 (by decide)
      rcases hfour (A (r 1) (col 2)) with h | h | h | h
      · exact False.elim (ha h)
      · exact False.elim (hb (h.trans hv1.symm))
      · exact h
      · exact False.elim (hc h)
    -- `A (r 0) (col 2)` avoids `w₀, u 2, u 0` (from `(r 0, col 1)`), so it must be `u 1` —
    -- colliding with `A (r 1) (col 2) = u 1`!
    have h02 : A (r 0) (col 2) = u 1 := by
      have ⟨ha, hb, _⟩ := hcell_ne 0 2 (by decide)
      rcases hfour (A (r 0) (col 2)) with h | h | h | h
      · exact False.elim (ha h)
      · exact False.elim ((by decide : (2 : Fin 3) ≠ 1)
          (hc_inj (hA_row_inj (r 0) (col 2) (col 1) (h.trans h01.symm))))
      · exact h
      · exact False.elim (hb (h.trans hv0.symm))
    exact (by decide : (0 : Fin 3) ≠ 1)
      (hr_inj (hA_col_inj (r 0) (r 1) (col 2) (h02.trans h12.symm)))

/-- Lemma 23 (`α_3(f_3^{ℤ₂²}) = α_3(4, 4) = 8`). -/
public theorem lemma23_alpha_z2_two_and_alphaMax :
    alpha (groupSumFunc 3 (0 : Fin 2 → ZMod 2)) = 8 ∧ alphaMax 2 4 4 = 8 := by
  classical
  -- Transport `groupSumFunc 3 (0 : Fin 2 → ZMod 2)` to a linjection on `NOFDomain 2 4 4`.
  let e : (Fin 2 → ZMod 2) ≃ Fin 4 := bitsToFin 2
  let A : (Fin 2 → Fin 4) → Fin 4 := fun x => e (e.symm (x 0) + e.symm (x 1))
  have hA_inj : IsLineInjective A := by
    intro x i a b hab
    have hsum := e.injective hab
    fin_cases i
    · have h1 : e.symm a + e.symm (x 1) = e.symm b + e.symm (x 1) := by simpa [A] using hsum
      exact e.symm.injective (add_right_cancel h1)
    · have h1 : e.symm (x 0) + e.symm a = e.symm (x 0) + e.symm b := by simpa [A] using hsum
      exact e.symm.injective (add_left_cancel h1)
  have hle_max : alpha (groupSumFunc 3 (0 : Fin 2 → ZMod 2)) ≤ alphaMax 2 4 4 := by
    obtain ⟨C, ⟨hCyl, hSub⟩, hcard⟩ := exists_card_eq_alpha (groupSumFunc 3 (0 : Fin 2 → ZMod 2))
    rw [← hcard]
    let φ : (Fin 3 → (Fin 2 → ZMod 2)) → (∀ i : Fin 3, NOFDomain 2 4 4 i) :=
      fun x => mkNOFInput ![e (x 0), e (x 1)] (e (x 2))
    have hφ_inj : Function.Injective φ := by
      intro x y h
      funext i
      fin_cases i
      · exact e.injective (by simpa [φ] using congrArg (fun v => nofPrefix v 0) h)
      · exact e.injective (by simpa [φ] using congrArg (fun v => nofPrefix v 1) h)
      · exact e.injective (by simpa [φ] using congrArg nofLast h)
    let C' : Finset (∀ i : Fin 3, NOFDomain 2 4 4 i) := C.image φ
    rw [← Finset.card_image_of_injective C hφ_inj]
    have hSub' : (C' : Set _) ⊆ {v | funcOfMap A v = true} := by
      intro v hv
      rw [Finset.coe_image] at hv
      rcases hv with ⟨x, hx, rfl⟩
      change funcOfMap A (φ x) = true
      rw [funcOfMap_eq_true_iff]
      have hx0 := (groupSumFunc_eq_true_iff 3 (0 : Fin 2 → ZMod 2) x).mp (hSub hx)
      have hz2 : ∀ z : Fin 2 → ZMod 2, z + z = 0 := fun z => by
        funext j; simp only [Pi.add_apply, Pi.zero_apply]; generalize z j = a; fin_cases a <;> rfl
      have hx2 : x 2 = x 0 + x 1 := by
        simp only [Fin.sum_univ_three] at hx0
        calc x 2 = x 2 + ((x 0 + x 1) + (x 0 + x 1)) := by rw [hz2, add_zero]
          _ = (x 0 + x 1 + x 2) + (x 0 + x 1) := by abel
          _ = x 0 + x 1 := by rw [hx0, zero_add]
      simp [φ, A, hx2]
    have hCyl' : NOF.IsCylinderIntersection (C' : Set (∀ i : Fin 3, NOFDomain 2 4 4 i)) := by
      rw [← no_extra_clique_iff_isCylinderIntersection C']
      intro v hv
      let x : Fin 3 → (Fin 2 → ZMod 2) :=
        ![e.symm (nofPrefix v 0), e.symm (nofPrefix v 1), e.symm (nofLast v)]
      have hv_eq : v = φ x := by
        have hpf : ![e (x 0), e (x 1)] = nofPrefix v := by
          funext j; fin_cases j <;> simp [x]
        simp only [φ, hpf, x, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Equiv.apply_symm_apply, mkNOFInput_nofPrefix_nofLast]
      have hx_cyl : ∀ i : Fin 3, ∃ u ∈ C, NOF.view i u = NOF.view i x := by
        intro i
        obtain ⟨w, hwC', hview⟩ := hv i
        obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hwC'
        refine ⟨u, huC, ?_⟩
        rw [hv_eq] at hview
        have htri := view_triToNOF_iff (e (u 0), e (u 1), e (u 2)) (e (x 0), e (x 1), e (x 2))
        funext ⟨j, hj⟩
        fin_cases i <;> fin_cases j
        · exact False.elim (hj rfl)
        · exact e.injective (htri.1.mp hview).1
        · exact e.injective (htri.1.mp hview).2
        · exact e.injective (htri.2.1.mp hview).1
        · exact False.elim (hj rfl)
        · exact e.injective (htri.2.1.mp hview).2
        · exact e.injective (htri.2.2.mp hview).1
        · exact e.injective (htri.2.2.mp hview).2
        · exact False.elim (hj rfl)
      have hx_mem : x ∈ C := by
        obtain ⟨ψ, hψ⟩ := NOF.isCylinderIntersection_iff.mp hCyl
        have hmem_ψ : x ∈ NOF.cylinderIntersection ψ := by
          simp only [NOF.cylinderIntersection, Set.mem_ofPred_eq]
          intro i
          obtain ⟨u, huC, hview⟩ := hx_cyl i
          have hu_ψ : u ∈ NOF.cylinderIntersection ψ := hψ ▸ (Finset.mem_coe.mpr huC)
          simp only [NOF.cylinderIntersection, Set.mem_ofPred_eq] at hu_ψ
          rw [← hview]
          exact hu_ψ i
        exact Finset.mem_coe.mp (hψ.symm ▸ hmem_ψ)
      exact Finset.mem_image.mpr ⟨x, hx_mem, hv_eq.symm⟩
    exact (card_le_alpha ⟨hCyl', hSub'⟩).trans
      (alpha_le_alphaMax ((isLinjection_funcOfMap_iff A).mpr hA_inj))
  have h8 := alpha_z2_two_ge_eight
  have hmax8 := alphaMax_four_four_le_eight
  exact ⟨by omega, by omega⟩

/-! ### Corollary 24: `α_3(f_{3,T}^{ℤ₂ⁿ}) ≥ 2^{3n/2}` for every `n ≥ 2` -/

/-- Explicit 24-element `linialX3`-free subset of `ℤ₄³` (`24² = 576 > 512 = 2⁹`), covering all
odd `n ≥ 3` in Corollary 24 without any gap. -/
def witnessZ4_3 : List (Fin 3 → ZMod 4) :=
  [![0, 0, 2], ![0, 0, 3], ![0, 1, 1], ![0, 1, 3], ![0, 2, 1], ![0, 2, 2],
   ![1, 1, 0], ![1, 1, 3], ![1, 2, 1], ![1, 2, 3], ![1, 3, 0], ![1, 3, 1],
   ![2, 0, 0], ![2, 0, 2], ![2, 1, 0], ![2, 1, 1], ![2, 3, 1], ![2, 3, 2],
   ![3, 0, 0], ![3, 0, 3], ![3, 2, 2], ![3, 2, 3], ![3, 3, 0], ![3, 3, 2]]

lemma alpha_z2_three_ge_24 : 24 ≤ alpha (groupSumFunc 3 (0 : Fin 3 → ZMod 2)) := by
  rw [theorem19 3 0]
  have hnd : witnessZ4_3.Nodup := by decide
  have hchk : checkX3Free witnessZ4_3 = true := by decide
  let W : Finset (Fin 3 → ZMod 4) := witnessZ4_3.toFinset
  have hW : IsPatternFree linialX3 (W : Set (Fin 3 → ZMod 4)) := by
    have hset : (W : Set (Fin 3 → ZMod 4)) = {x | x ∈ witnessZ4_3} := by
      ext x; simp [W]
    rw [hset]
    exact isPatternFree_of_checkX3Free witnessZ4_3 hchk
  have hcard : W.card = 24 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  exact hcard ▸ card_le_maxPatternFree hW

/-- Corollary 24 (exact integer form): for every `n ≥ 2` and `T : Fin n → ZMod 2`,
`2 ^ (3 * n) ≤ (α_3(f_{3,T}^{ℤ₂ⁿ})) ^ 2`. -/
public theorem corollary24_nat {n : ℕ} (hn : 2 ≤ n) (T : Fin n → ZMod 2) :
    2 ^ (3 * n) ≤ (alpha (groupSumFunc 3 T)) ^ 2 := by
  rw [alpha_groupSumFunc_indep_target (by decide : 1 ≤ 3) T 0]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 2 with rfl | hn2
    · have h8 := alpha_z2_two_ge_eight; have : 2 ^ (3 * 2) = 64 := by norm_num
      nlinarith
    · rcases eq_or_ne n 3 with rfl | hn3
      · have h24 := alpha_z2_three_ge_24; have : 2 ^ (3 * 3) = 512 := by norm_num
        nlinarith
      · have hstep := alpha_z2_add_ge (by decide : 1 ≤ 3) (n - 2) 2
        have hadd : n - 2 + 2 = n := by omega
        rw [hadd] at hstep
        have hih := ih (n - 2) (by omega) (by omega) 0
        have h8 := alpha_z2_two_ge_eight
        have hsq : 2 ^ (3 * (n - 2)) * 64 ≤
            (alpha (groupSumFunc 3 (0 : Fin (n - 2) → ZMod 2)) *
              alpha (groupSumFunc 3 (0 : Fin 2 → ZMod 2))) ^ 2 := by
          rw [mul_pow]; exact Nat.mul_le_mul hih (by nlinarith)
        have hpow : 2 ^ (3 * n) = 2 ^ (3 * (n - 2)) * 64 := by
          have hexp : 3 * n = 3 * (n - 2) + 6 := by omega
          rw [hexp, pow_add]; norm_num
        rw [hpow]; exact hsq.trans (Nat.pow_le_pow_left hstep 2)

/-- Corollary 24 (real form): for every `n ≥ 2` and `T : Fin n → ZMod 2`,
`2 ^ (3 * n / 2) ≤ α_3(f_{3,T}^{ℤ₂ⁿ})`. -/
public theorem corollary24 {n : ℕ} (hn : 2 ≤ n) (T : Fin n → ZMod 2) :
    (2 : ℝ) ^ ((3 * n : ℝ) / 2) ≤ (alpha (groupSumFunc 3 T) : ℝ) := by
  have hnat := corollary24_nat hn T
  have hreal : ((2 : ℝ) ^ ((3 * n : ℝ) / 2)) ^ 2 ≤ ((alpha (groupSumFunc 3 T) : ℝ)) ^ 2 := by
    have h2 : ((2 : ℝ) ^ ((3 * n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (3 * n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (3 * (n : ℝ)) / 2 * (2 : ℕ) = ((3 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [h2]; exact_mod_cast hnat
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 * n : ℝ) / 2),
    Nat.cast_nonneg (α := ℝ) (alpha (groupSumFunc 3 T))]

/-! ### Theorem 25: Covering Bounds for All Finite Groups (Abelian and Non-Abelian) -/

/-- Left telescoping factor for coordinate `j : Fin (m + 1)`. -/
@[expose] public def leftFac {G : Type*} [Group G] {m : ℕ} (a : Fin m → G) (j : Fin (m + 1)) : G :=
  if h : j.val = 0 then 1 else (a ⟨j.val - 1, by omega⟩)⁻¹

/-- Right telescoping factor for coordinate `j : Fin (m + 1)`. -/
@[expose] public def rightFac {G : Type*} [Group G] {m : ℕ} (a : Fin m → G) (j : Fin (m + 1)) : G :=
  if h : j.val < m then a ⟨j.val, h⟩ else 1

/-- Telescoping translate action `τ_a(x)_j = leftFac a j * x j * rightFac a j` on
`Fin (m + 1) → G`: works for **every** group `G` (even non-abelian!), preserves ordered products
and cylinder intersections, and acts simply transitively on `(groupProdFunc (m + 1) T)⁻¹(true)`. -/
@[expose] public def telescopeTranslate {G : Type*} [Group G] {m : ℕ} (a : Fin m → G)
    (x : Fin (m + 1) → G) : Fin (m + 1) → G :=
  fun j => leftFac a j * x j * rightFac a j

lemma telescopeTranslate_prod {G : Type*} [Group G] {m : ℕ} (a : Fin m → G)
    (x : Fin (m + 1) → G) :
    (List.ofFn (telescopeTranslate a x)).prod = (List.ofFn x).prod := by
  have hpref : ∀ r : ℕ, (hr : r ≤ m) →
      (List.ofFn (fun j : Fin (r + 1) => telescopeTranslate a x ⟨j.val, by omega⟩)).prod =
        (List.ofFn (fun j : Fin (r + 1) => x ⟨j.val, by omega⟩)).prod *
          rightFac a ⟨r, by omega⟩ := by
    intro r
    induction r with
    | zero => intro _; simp [telescopeTranslate, leftFac]
    | succ r ih =>
      intro hr
      conv_lhs => rw [List.ofFn_succ', List.prod_concat]
      conv_rhs => rw [List.ofFn_succ', List.prod_concat]
      have hih := ih (by omega)
      change (List.ofFn (fun j : Fin (r + 1) => telescopeTranslate a x ⟨j.val, by omega⟩)).prod *
          telescopeTranslate a x ⟨r + 1, by omega⟩ =
        (List.ofFn (fun j : Fin (r + 1) => x ⟨j.val, by omega⟩)).prod *
          x ⟨r + 1, by omega⟩ * rightFac a ⟨r + 1, by omega⟩
      rw [hih]
      have hrf : rightFac a ⟨r, by omega⟩ = a ⟨r, by omega⟩ := by
        simp [rightFac, show r < m by omega]
      have hlf : leftFac a ⟨r + 1, by omega⟩ = (a ⟨r, by omega⟩)⁻¹ := by simp [leftFac]
      simp only [telescopeTranslate, hrf, hlf]; group
  have h := hpref m le_rfl
  have hlast : rightFac a ⟨m, by omega⟩ = 1 := by simp [rightFac]
  rw [hlast, mul_one] at h; exact h

lemma telescopeTranslate_cyl {G : Type*} [Group G] {m : ℕ} (a : Fin m → G)
    {S : Set (Fin (m + 1) → G)} (hS : NOF.IsCylinderIntersection S) :
    NOF.IsCylinderIntersection (telescopeTranslate a '' S) := by
  obtain ⟨φ, rfl⟩ := NOF.isCylinderIntersection_iff.mp hS
  let invA : Fin (m + 1) → G → G := fun j g => (leftFac a j)⁻¹ * g * (rightFac a j)⁻¹
  have hright : ∀ y, telescopeTranslate a (fun j => invA j (y j)) = y := fun y =>
    funext fun j => by simp only [invA, telescopeTranslate]; group
  rw [NOF.isCylinderIntersection_iff]
  refine ⟨fun i v => φ i (fun j => invA j.1 (v j)), ?_⟩
  ext y
  simp only [Set.mem_image, NOF.cylinderIntersection, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hview :
        (fun j : {j : Fin (m + 1) // j ≠ i} => invA j.1 (NOF.view i (telescopeTranslate a x) j)) =
          NOF.view i x := by
      funext ⟨j, hj⟩; simp only [NOF.view, invA, telescopeTranslate]; group
    rw [hview]; exact hx i
  · intro hy; exact ⟨fun j => invA j (y j), fun i => hy i, hright y⟩

/-- Unique witness `a : Fin m → G` transporting `u` to `v` under `telescopeTranslate` whenever
`u` and `v` have the same ordered product. -/
lemma existsUnique_telescopeTranslate {G : Type*} [Group G] {m : ℕ}
    {u v : Fin (m + 1) → G} (hprod : (List.ofFn u).prod = (List.ofFn v).prod) :
    ∃! a : Fin m → G, telescopeTranslate a u = v := by
  let P (w : Fin (m + 1) → G) (r : ℕ) : G := ((List.ofFn w).take (r + 1)).prod
  have hP_zero : ∀ w, P w 0 = w 0 := fun w => by simp [P, List.ofFn_succ]
  have hP_succ : ∀ w (r : ℕ) (hr : r + 1 < m + 1), P w (r + 1) = P w r * w ⟨r + 1, hr⟩ := by
    intro w r hr
    simp only [P]
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
      List.prod_append, List.prod_singleton, List.getElem_ofFn]
  have hP_last : ∀ w, P w m = (List.ofFn w).prod := fun w =>
    congrArg List.prod (List.take_of_length_le (by simp))
  let a₀ : Fin m → G := fun r => (P u r.val)⁻¹ * P v r.val
  refine ⟨a₀, ?_, ?_⟩
  · funext j
    simp only [telescopeTranslate, leftFac, rightFac]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
      by_cases hm0 : 0 < m
      · simp [hm0, a₀, hP_zero]
      · have hm_eq : m = 0 := by omega
        simp only [Fin.val_zero, ↓reduceDIte, hm0, one_mul, mul_one]
        calc u 0 = P u 0 := (hP_zero u).symm
          _ = P u m := by rw [hm_eq]
          _ = (List.ofFn u).prod := hP_last u
          _ = (List.ofFn v).prod := hprod
          _ = P v m := (hP_last v).symm
          _ = P v 0 := by rw [hm_eq]
          _ = v 0 := hP_zero v
    · by_cases hjm : j.val < m
      · simp only [hj0, ↓reduceDIte, hjm, a₀]
        have h1 : j.val - 1 + 1 = j.val := by omega
        have hju : P u j.val = P u (j.val - 1) * u j := by
          simpa [h1] using hP_succ u (j.val - 1) (by omega)
        have hjv : P v j.val = P v (j.val - 1) * v j := by
          simpa [h1] using hP_succ v (j.val - 1) (by omega)
        rw [hju, hjv]; group
      · have hjm_eq : j.val = m := by omega
        simp only [hj0, ↓reduceDIte, hjm, mul_one, a₀]
        have h1 : m - 1 + 1 = m := by omega
        have hj' : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = j :=
          Fin.ext (by dsimp only; omega)
        have hju : (List.ofFn u).prod = P u (m - 1) * u j := by
          conv_lhs => rw [← hP_last u, ← h1]
          rw [hP_succ u (m - 1) (by omega), hj']
        have hjv : (List.ofFn v).prod = P v (m - 1) * v j := by
          conv_lhs => rw [← hP_last v, ← h1]
          rw [hP_succ v (m - 1) (by omega), hj']
        rw [show j.val - 1 = m - 1 by omega]
        calc ((P u (m - 1))⁻¹ * P v (m - 1))⁻¹ * u j
            = (P v (m - 1))⁻¹ * (P u (m - 1) * u j) := by group
          _ = (P v (m - 1))⁻¹ * (List.ofFn u).prod := by rw [← hju]
          _ = (P v (m - 1))⁻¹ * (List.ofFn v).prod := by rw [hprod]
          _ = (P v (m - 1))⁻¹ * (P v (m - 1) * v j) := by rw [hjv]
          _ = v j := by group
  · intro a ha
    have hrec : ∀ r : ℕ, (hr : r < m) → a ⟨r, hr⟩ = a₀ ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero =>
        intro hr
        have h0 := congrFun ha 0
        simp only [telescopeTranslate, leftFac, rightFac, Fin.val_zero, ↓reduceDIte, hr,
          one_mul] at h0
        simp only [a₀, hP_zero]
        calc a ⟨0, hr⟩ = (u 0)⁻¹ * (u 0 * a ⟨0, hr⟩) := by group
          _ = (u 0)⁻¹ * v 0 := by rw [h0]
      | succ r ih =>
        intro hr
        have hstep := congrFun ha ⟨r + 1, by omega⟩
        simp only [telescopeTranslate, leftFac, rightFac, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceDIte, Nat.add_sub_cancel, hr] at hstep
        rw [ih (by omega)] at hstep
        simp only [a₀] at hstep ⊢
        rw [hP_succ u r (by omega), hP_succ v r (by omega)]
        calc a ⟨r + 1, hr⟩
            = (u ⟨r + 1, by omega⟩)⁻¹ * ((P u r)⁻¹ * P v r) *
                (((P u r)⁻¹ * P v r)⁻¹ * u ⟨r + 1, by omega⟩ * a ⟨r + 1, hr⟩) := by group
          _ = (u ⟨r + 1, by omega⟩)⁻¹ * ((P u r)⁻¹ * P v r) * v ⟨r + 1, by omega⟩ := by rw [hstep]
          _ = (P u r * u ⟨r + 1, by omega⟩)⁻¹ * (P v r * v ⟨r + 1, by omega⟩) := by group
    funext ⟨r, hr⟩; exact hrec r hr

/-- Theorem 25 (general finite groups, abelian or non-abelian): for any finite group `G` of order
`n ≥ 1`, `k = m + 1 ≥ 2`, and `T : G`,
`χ_k(f_{k,T}^G) ≤ ⌊(k - 1) * n^(k - 1) * log n / α_k(f_{k,T}^G)⌋ + 1`. -/
public theorem theorem25_groupProd {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 1 ≤ m) (T : G) :
    chi (groupProdFunc (m + 1) T) ≤
      Nat.floor ((m : ℝ) * (Fintype.card G : ℝ) ^ m * Real.log (Fintype.card G) /
        (alpha (groupProdFunc (m + 1) T) : ℝ)) + 1 := by
  classical
  set f := groupProdFunc (m + 1) T
  set n := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  set M := n ^ m
  have hM_pos : 0 < M := pow_pos hn_pos m
  have hperm := isPermutation_groupProdFunc (G := G) (m + 1) T
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨C, ⟨hCyl, hSub⟩, hCcard⟩ := exists_card_eq_alpha f
  set s := alpha f
  let v₀ : Fin (m + 1) → G := Fin.lastCases T (fun _ => 1)
  have hv₀ : f v₀ = true := by
    have hprod : (List.ofFn v₀).prod = T := by
      rw [List.ofFn_succ', List.prod_concat]
      have h1 : (fun j : Fin m => v₀ j.castSucc) = fun _ => (1 : G) := funext fun j => by simp [v₀]
      rw [h1]; simp [v₀]
    exact (groupProdFunc_eq_true_iff _ _ _).mpr hprod
  have hs_pos : 1 ≤ s := by
    have hsing : IsOneMonoCylInter f (({v₀} : Finset (Fin (m + 1) → G)) : Set _) :=
      ⟨by simpa using isCylinderIntersection_singleton (X := fun _ : Fin (m + 1) => G) v₀,
        fun x hx => by simpa [Finset.mem_coe, Finset.mem_singleton.mp hx] using hv₀⟩
    simpa [s] using card_le_alpha hsing
  let Sones : Finset (Fin (m + 1) → G) := Finset.univ.filter (fun x => f x = true)
  have hSones_card : Sones.card = M := by
    have hbij : Sones.card = (Finset.univ : Finset (Fin m → G)).card := by
      refine Finset.card_bij (fun x _ => fun j : Fin m => x j.castSucc)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro u hu v hv hEq
        have hview : NOF.view (Fin.last m) u = NOF.view (Fin.last m) v := by
          funext ⟨j, hj⟩
          have hlt : j.val < m := by
            have := j.isLt; have hne : j.val ≠ m := fun h => hj (Fin.ext h); omega
          exact congrFun hEq ⟨j.val, hlt⟩
        exact (eq_graphPoint (hperm (Fin.last m)) hview (Finset.mem_filter.mp hu).2).trans
          (eq_graphPoint (hperm (Fin.last m)) rfl (Finset.mem_filter.mp hv).2).symm
      · intro prefix_ _
        let a : NOF.View (fun _ : Fin (m + 1) => G) (Fin.last m) := fun ⟨j, hj⟩ =>
          have hlt : j.val < m := by
            have := j.isLt; have hne : j.val ≠ m := fun h => hj (Fin.ext h); omega
          prefix_ ⟨j.val, hlt⟩
        refine ⟨graphPoint (hperm (Fin.last m)) a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, graphPoint_eval _ _⟩, funext fun j => ?_⟩
        exact congrFun (graphPoint_mem_line (hperm (Fin.last m)) a)
          ⟨j.castSucc, Fin.castSucc_ne_last j⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hs_le_M : s ≤ M := by
    rw [← hCcard, ← hSones_card]
    exact Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSub hx⟩)
  set t := Nat.floor ((m : ℝ) * (n : ℝ) ^ m * Real.log n / (s : ℝ)) + 1
  have hcov_count : ∀ x ∈ Sones,
      (Finset.univ.filter (fun a : Fin m → G => x ∉ telescopeTranslate a '' (C : Set _))).card =
        M - s := by
    intro x hx
    have hfx : (List.ofFn x).prod = T := by
      have h := (Finset.mem_filter.mp hx).2
      exact of_decide_eq_true (show decide ((List.ofFn x).prod = T) = true from h)
    have hhit : (Finset.univ.filter (fun a : Fin m → G =>
        x ∈ telescopeTranslate a '' (C : Set _))).card = s := by
      rw [← hCcard]
      refine Finset.card_bij (fun a ha => by
        classical exact (Finset.mem_filter.mp ha).2.choose) ?_ ?_ ?_
      · intro a ha; exact (Finset.mem_filter.mp ha).2.choose_spec.1
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := (Finset.mem_filter.mp ha₁).2
        have h2 := (Finset.mem_filter.mp ha₂).2
        have hu1 : (List.ofFn h1.choose).prod = T :=
          of_decide_eq_true (show decide ((List.ofFn h1.choose).prod = T) = true from
            hSub h1.choose_spec.1)
        obtain ⟨a₀, _, huniq⟩ := existsUnique_telescopeTranslate (u := h1.choose) (v := x)
          (hu1.trans hfx.symm)
        exact (huniq a₁ h1.choose_spec.2).trans (huniq a₂ (hEq ▸ h2.choose_spec.2)).symm
      · intro u hu
        have hfu : (List.ofFn u).prod = T :=
          of_decide_eq_true (show decide ((List.ofFn u).prod = T) = true from hSub hu)
        obtain ⟨a, ha, _⟩ := existsUnique_telescopeTranslate (u := u) (v := x) (hfu.trans hfx.symm)
        have hmem : a ∈ Finset.univ.filter (fun a : Fin m → G =>
            x ∈ telescopeTranslate a '' (C : Set _)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, ha⟩
        refine ⟨a, hmem, funext fun j => ?_⟩
        have hj := congrFun ((Finset.mem_filter.mp hmem).2.choose_spec.2.trans ha.symm) j
        simp only [telescopeTranslate] at hj
        exact mul_left_cancel (mul_right_cancel hj)
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → G)))
      (p := fun a => x ∈ telescopeTranslate a '' (C : Set _))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hhit] at hcompl
    change s + _ = M at hcompl
    omega
  have hlt_bad : M * (M - s) ^ t < M ^ t := by
    by_cases hsM : s = M
    · rw [hsM, Nat.sub_self, zero_pow (by omega)]; simp [pow_pos hM_pos]
    · have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
      have hs_real : (0 : ℝ) < (s : ℝ) := by positivity
      have h1 : (1 - (s : ℝ) / (M : ℝ)) ≤ Real.exp (-(s : ℝ) / (M : ℝ)) := by
        have h := Real.add_one_le_exp (-(s : ℝ) / (M : ℝ))
        rw [neg_div] at h ⊢; linarith
      have hnonneg : (0 : ℝ) ≤ 1 - (s : ℝ) / (M : ℝ) := by
        have : (s : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_real).mpr (by exact_mod_cast hs_le_M)
        linarith
      have hpow_le : (1 - (s : ℝ) / (M : ℝ)) ^ t ≤ Real.exp (-((t : ℝ) * (s : ℝ) / (M : ℝ))) := by
        calc (1 - (s : ℝ) / (M : ℝ)) ^ t
            ≤ (Real.exp (-(s : ℝ) / (M : ℝ))) ^ t := pow_le_pow_left₀ hnonneg h1 t
          _ = Real.exp ((t : ℝ) * (-(s : ℝ) / (M : ℝ))) := (Real.exp_nat_mul _ t).symm
          _ = Real.exp (-((t : ℝ) * (s : ℝ) / (M : ℝ))) := by ring_nf
      have ht_gt : (m : ℝ) * (n : ℝ) ^ m * Real.log n / (s : ℝ) < (t : ℝ) := by
        dsimp only [t]
        exact_mod_cast Nat.lt_floor_add_one ((m : ℝ) * (n : ℝ) ^ m * Real.log n / (s : ℝ))
      have hexp_lt : Real.log (M : ℝ) < (t : ℝ) * (s : ℝ) / (M : ℝ) := by
        have hMn : (M : ℝ) = (n : ℝ) ^ m := by simp [M]
        rw [show Real.log (M : ℝ) = (m : ℝ) * Real.log (n : ℝ) by simp [M, Real.log_pow], hMn,
          lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ m)]
        linarith [(div_lt_iff₀ hs_real).mp ht_gt]
      have hprod_lt : (M : ℝ) * (1 - (s : ℝ) / (M : ℝ)) ^ t < 1 := by
        have hlt1 : (M : ℝ) * Real.exp (-((t : ℝ) * (s : ℝ) / (M : ℝ))) < 1 := by
          have := Real.exp_lt_exp.mpr
            (by linarith : Real.log (M : ℝ) - (t : ℝ) * (s : ℝ) / (M : ℝ) < 0)
          rw [Real.exp_sub, Real.exp_log hM_real, Real.exp_zero,
            div_lt_one (Real.exp_pos _)] at this
          rw [Real.exp_neg]
          calc (M : ℝ) * (Real.exp ((t : ℝ) * (s : ℝ) / (M : ℝ)))⁻¹
              = (M : ℝ) / Real.exp ((t : ℝ) * (s : ℝ) / (M : ℝ)) := by ring
            _ < 1 := (div_lt_one (Real.exp_pos _)).mpr this
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le hM_real.le) hlt1
      have hreal_nat : ((M * (M - s) ^ t : ℕ) : ℝ) < ((M ^ t : ℕ) : ℝ) := by
        have hcast : ((M - s : ℕ) : ℝ) = (M : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_M
        have hEq : ((M * (M - s) ^ t : ℕ) : ℝ) =
            ((M : ℝ) * (1 - (s : ℝ) / (M : ℝ)) ^ t) * ((M ^ t : ℕ) : ℝ) := by
          push_cast [hcast]
          have hsub : (1 - (s : ℝ) / (M : ℝ)) = ((M : ℝ) - (s : ℝ)) / (M : ℝ) := by
            field_simp [ne_of_gt hM_real]
          rw [hsub, div_pow]; field_simp [ne_of_gt hM_real]
        rw [hEq]; nlinarith [show (0 : ℝ) < ((M ^ t : ℕ) : ℝ) by positivity]
      exact_mod_cast hreal_nat
  let bad (x : Fin (m + 1) → G) : Finset (Fin t → (Fin m → G)) :=
    Finset.univ.filter (fun a => ∀ r : Fin t, x ∉ telescopeTranslate (a r) '' (C : Set _))
  have hbad_card : ∀ x ∈ Sones, (bad x).card = (M - s) ^ t := by
    intro x hx
    let F : Finset (Fin m → G) :=
      Finset.univ.filter (fun a => x ∉ telescopeTranslate a '' (C : Set _))
    have hEq : bad x = Fintype.piFinset (fun _ : Fin t => F) := by
      ext a; simp [bad, F, Fintype.mem_piFinset]
    rw [hEq, Fintype.card_piFinset, Finset.prod_const, hcov_count x hx, Finset.card_univ,
      Fintype.card_fin]
  have hunion_lt :
      (Sones.biUnion bad).card < (Finset.univ : Finset (Fin t → (Fin m → G))).card := by
    calc (Sones.biUnion bad).card
        ≤ ∑ x ∈ Sones, (bad x).card := Finset.card_biUnion_le
      _ = ∑ _x ∈ Sones, (M - s) ^ t := Finset.sum_congr rfl hbad_card
      _ = M * (M - s) ^ t := by simp [hSones_card]
      _ < M ^ t := hlt_bad
      _ = (Finset.univ : Finset (Fin t → (Fin m → G))).card := by
          simp [M, n, Fintype.card_fin]
  obtain ⟨a, _, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  refine chi_le_of_cover (fun r : Fin t => telescopeTranslate (a r) '' (C : Set _)) ?_ ?_
  · intro r
    refine ⟨telescopeTranslate_cyl (a r) hCyl, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hfx : (List.ofFn x).prod = T :=
      of_decide_eq_true (show decide ((List.ofFn x).prod = T) = true from hSub hx)
    change decide ((List.ofFn (telescopeTranslate (a r) x)).prod = T) = true
    rw [telescopeTranslate_prod, hfx]; exact decide_eq_true rfl
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hfx
      have hnb : a ∉ bad x := fun h =>
        ha_not (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, h⟩)
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnb
      exact hnb
    · rintro ⟨r, u, hu, rfl⟩
      have hfu : (List.ofFn u).prod = T :=
        of_decide_eq_true (show decide ((List.ofFn u).prod = T) = true from hSub hu)
      change decide ((List.ofFn (telescopeTranslate (a r) u)).prod = T) = true
      rw [telescopeTranslate_prod, hfu]; exact decide_eq_true rfl

/-- Theorem 25 for finite abelian additive groups (`groupSumFunc`). -/
public theorem theorem25_groupSum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 1 ≤ m) (T : G) :
    chi (groupSumFunc (m + 1) T) ≤
      Nat.floor ((m : ℝ) * (Fintype.card G : ℝ) ^ m * Real.log (Fintype.card G) /
        (alpha (groupSumFunc (m + 1) T) : ℝ)) + 1 := by
  have hprod := theorem25_groupProd (G := Multiplicative G) hm (Multiplicative.ofAdd T)
  have hfunc : groupSumFunc (m + 1) T =
      (fun x : Fin (m + 1) → G =>
        groupProdFunc (m + 1) (Multiplicative.ofAdd T) (fun i => Multiplicative.ofAdd (x i))) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [groupSumFunc_eq_true_iff, groupProdFunc_eq_true_iff, List.prod_ofFn, ← ofAdd_sum,
      Equiv.apply_eq_iff_eq]
  have hchi_eq : chi (groupSumFunc (m + 1) T) =
      chi (groupProdFunc (m + 1) (Multiplicative.ofAdd T)) := by rw [hfunc]; rfl
  have halpha_eq : alpha (groupSumFunc (m + 1) T) =
      alpha (groupProdFunc (m + 1) (Multiplicative.ofAdd T)) := by rw [hfunc]; rfl
  have hcard_eq : Fintype.card (Multiplicative G) = Fintype.card G :=
    Fintype.card_congr Multiplicative.toAdd
  rw [hchi_eq, halpha_eq]; simpa [hcard_eq] using hprod

/-! ### Corollary 26: `χ_3(f_{3,T}^{ℤ₂ᵐ}) ≤ O(m * 2^{m/2})` -/

/-- Corollary 26: for every `m ≥ 2` and `T : Fin m → ZMod 2`,
`χ_3(f_{3,T}^{ℤ₂ᵐ}) ≤ ⌊2 * m * log 2 * 2^{m/2}⌋ + 1`. -/
public theorem corollary26 {m : ℕ} (hm : 2 ≤ m) (T : Fin m → ZMod 2) :
    chi (groupSumFunc 3 T) ≤
      Nat.floor (2 * (m : ℝ) * Real.log 2 * (2 : ℝ) ^ ((m : ℝ) / 2)) + 1 := by
  have h25 := theorem25_groupSum (G := Fin m → ZMod 2) (m := 2) (by decide) T
  have h24 := corollary24 hm T
  have hcard : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by simp [ZMod.card]
  have hdiv_le :
      (2 : ℝ) * (Fintype.card (Fin m → ZMod 2) : ℝ) ^ (2 : ℕ) *
          Real.log (Fintype.card (Fin m → ZMod 2)) / (alpha (groupSumFunc 3 T) : ℝ) ≤
        2 * (m : ℝ) * Real.log 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [hcard, Real.log_pow]
    have hnum_nonneg : 0 ≤ (2 : ℝ) * ((2 : ℝ) ^ m) ^ (2 : ℕ) * ((m : ℝ) * Real.log 2) := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
    calc (2 : ℝ) * ((2 : ℝ) ^ m) ^ (2 : ℕ) * ((m : ℝ) * Real.log 2) /
            (alpha (groupSumFunc 3 T) : ℝ)
        ≤ (2 : ℝ) * ((2 : ℝ) ^ m) ^ (2 : ℕ) * ((m : ℝ) * Real.log 2) /
            (2 : ℝ) ^ ((3 * m : ℝ) / 2) :=
          div_le_div_of_nonneg_left hnum_nonneg (Real.rpow_pos_of_pos (by norm_num) _) h24
      _ = 2 * (m : ℝ) * Real.log 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
          have hpow1 : ((2 : ℝ) ^ m) ^ (2 : ℕ) = (2 : ℝ) ^ ((2 * m : ℝ)) := by
            rw [← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
          have hpow2 : (2 : ℝ) ^ ((2 * m : ℝ)) / (2 : ℝ) ^ ((3 * m : ℝ) / 2) =
              (2 : ℝ) ^ ((m : ℝ) / 2) := by
            rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
          rw [hpow1]
          calc (2 : ℝ) * (2 : ℝ) ^ ((2 * m : ℝ)) * ((m : ℝ) * Real.log 2) /
                  (2 : ℝ) ^ ((3 * m : ℝ) / 2)
              = 2 * (m : ℝ) * Real.log 2 *
                  ((2 : ℝ) ^ ((2 * m : ℝ)) / (2 : ℝ) ^ ((3 * m : ℝ) / 2)) := by ring
            _ = 2 * (m : ℝ) * Real.log 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by rw [hpow2]
  exact h25.trans (Nat.add_le_add_right (Nat.floor_mono hdiv_le) 1)

end Papers.lipics_itcs_2019_54
