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

public import Papers.lipics_itcs_2019_9.ProjectionDensity
import Papers.lipics_itcs_2019_9.Completeness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact Grassmann Degree and Expansion Transfer (Section 3.2)

This module proves the degree and expansion transfer theorems of Section 3.2:
1. Exact degree of `𝒢(ℓ, n)` (`2 * (2^ℓ - 1) * (2^{n - ℓ} - 1)` for `1 ≤ ℓ ≤ n`), giving
   **Lemma 19 (Part 2)**: exactly half of the neighbors of any `V ∈ 𝒱_ℓ(B)` lie in `𝒱_ℓ(B)`.
2. **Lemma 20**: for `1 ≤ ℓ < n`, any basis `B`, and any `T ⊆ Mat_{ℓ, n - ℓ}(𝔽₂)`,
   `graphStayProb (grassmannGraph ℓ n) (φ_B⁻¹ '' T)` equals half of
   `graphStayProb (shortcodeGraph ℓ (n - ℓ)) T`.
3. **Lemma 21**: for `1 ≤ ℓ < n` and any nonempty `S ⊆ 𝒱_ℓ` with staying probability at least `η`,
   there exists a basis `B` such that `φ_B(S ∩ 𝒱_ℓ(B))` is nonempty and has staying probability at
   least `η` in `𝒮_{ℓ, n - ℓ}`.
4. **Directed-edge averaging**: for `1 ≤ ℓ < n`, any predicate holding on at least a `δ` fraction
   of directed edges in `𝒢(ℓ, n)` pulls back via some basis `B` to at least a `δ` fraction of
   directed edges in `𝒮_{ℓ, n - ℓ}`.
-/

namespace Papers.lipics_itcs_2019_9

open scoped BigOperators Matrix

/-! ### 1. Exact Degree of `𝒢(ℓ, n)` & Lemma 19 (Part 2) -/

/-- Given a complement `C` of `H'` in `V` of dimension `1`, construct the linear functional
`V →ₗ[𝔽₂] 𝔽₂` with kernel `H'`. -/
private noncomputable def complFunctional {n ℓ : ℕ}
    (V : GrassmannVertex ℓ n) (H' C : Submodule (ZMod 2) V.1)
    (hIsC : IsCompl H' C) (hC : Module.finrank (ZMod 2) C = 1) : V.1 →ₗ[ZMod 2] ZMod 2 :=
  let eC : C ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofFinrankEq C (ZMod 2) (by rw [hC, Module.finrank_self])
  eC.toLinearMap.comp ((LinearMap.snd (ZMod 2) H' C).comp
    (Submodule.prodEquivOfIsCompl H' C hIsC).symm.toLinearMap)

private lemma ker_complFunctional {n ℓ : ℕ}
    (V : GrassmannVertex ℓ n) (H' C : Submodule (ZMod 2) V.1)
    (hIsC : IsCompl H' C) (hC : Module.finrank (ZMod 2) C = 1) :
    LinearMap.ker (complFunctional V H' C hIsC hC) = H' := by
  unfold complFunctional
  let eC : C ≃ₗ[ZMod 2] ZMod 2 :=
    LinearEquiv.ofFinrankEq C (ZMod 2) (by rw [hC, Module.finrank_self])
  let p := Submodule.prodEquivOfIsCompl H' C hIsC
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.snd_apply]
  constructor
  · intro hx
    have h0 : (p.symm x).2 = 0 := eC.injective (by simpa [eC, p] using hx)
    have hpair := p.apply_symm_apply x
    have hp_val : p (p.symm x) = (p.symm x).1.1 + (p.symm x).2.1 := rfl
    rw [hp_val, h0, ZeroMemClass.coe_zero, add_zero] at hpair
    rw [← hpair]
    exact (p.symm x).1.2
  · intro hx
    have hp : p (⟨x, hx⟩, 0) = x := by simp [p]
    have hsymm : p.symm x = (⟨x, hx⟩, 0) := by
      apply p.injective
      rw [LinearEquiv.apply_symm_apply]
      exact hp.symm
    change eC (p.symm x).2 = 0
    rw [hsymm]
    simp

/-- For a codimension-1 subspace `H' ≤ V` over `𝔽₂`, construct the unique nonzero linear functional
`V →ₗ[𝔽₂] 𝔽₂` whose kernel is `H'`. -/
private noncomputable def hyperplaneFunctional {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (V : GrassmannVertex ℓ n) (H' : Submodule (ZMod 2) V.1)
    (hH' : Module.finrank (ZMod 2) H' = ℓ - 1) : V.1 →ₗ[ZMod 2] ZMod 2 :=
  let hC := Submodule.exists_isCompl H'
  have hC_dim : Module.finrank (ZMod 2) hC.choose = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq H' hC.choose
    rw [hC.choose_spec.sup_eq_top, hC.choose_spec.inf_eq_bot, finrank_top, finrank_bot,
      add_zero, V.2] at h
    omega
  complFunctional V H' hC.choose hC.choose_spec hC_dim

private lemma ker_hyperplaneFunctional {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (V : GrassmannVertex ℓ n) (H' : Submodule (ZMod 2) V.1)
    (hH' : Module.finrank (ZMod 2) H' = ℓ - 1) :
    LinearMap.ker (hyperplaneFunctional hℓ V H' hH') = H' := by
  unfold hyperplaneFunctional
  exact ker_complFunctional V H' _ _ _

private lemma hyperplaneFunctional_ne_zero {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (V : GrassmannVertex ℓ n) (H' : Submodule (ZMod 2) V.1)
    (hH' : Module.finrank (ZMod 2) H' = ℓ - 1) :
    hyperplaneFunctional hℓ V H' hH' ≠ 0 := by
  intro h0
  have hker : LinearMap.ker (hyperplaneFunctional hℓ V H' hH') = ⊤ := by rw [h0, LinearMap.ker_zero]
  rw [ker_hyperplaneFunctional] at hker
  have hdim : Module.finrank (ZMod 2) H' = ℓ := by rw [hker, finrank_top, V.2]
  omega

/-- Exact degree of every vertex `V` in `𝒢(ℓ, n)`: `2 * (2^ℓ - 1) * (2^{n - ℓ} - 1)` for
`1 ≤ ℓ ≤ n`. -/
public theorem card_neighbors_grassmannGraph {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (V : GrassmannVertex ℓ n) :
    Nat.card {V' : GrassmannVertex ℓ n // (grassmannGraph ℓ n).Adj V V'} =
      2 * (2 ^ ℓ - 1) * (2 ^ (n - ℓ) - 1) := by
  classical
  let Hyper := {H : Submodule (ZMod 2) (Fin n → ZMod 2) //
    H ≤ V.1 ∧ Module.finrank (ZMod 2) H = ℓ - 1}
  have hcomap_dim : ∀ H : Hyper, Module.finrank (ZMod 2) (H.1.comap V.1.subtype) = ℓ - 1 := by
    intro H
    let e : H.1 ≃ₗ[ZMod 2] (H.1.comap V.1.subtype) :=
      { toFun := fun x ↦ ⟨⟨x.1, H.2.1 x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.finrank_eq, H.2.2]
  have hHyper_card : Nat.card Hyper = 2 ^ ℓ - 1 := by
    let eH : {α : V.1 →ₗ[ZMod 2] ZMod 2 // α ≠ 0} ≃ Hyper :=
      { toFun := fun α ↦ ⟨(LinearMap.ker α.1).map V.1.subtype, Submodule.map_subtype_le _ _, by
          rw [(Submodule.equivMapOfInjective V.1.subtype
            (Submodule.subtype_injective V.1) _).finrank_eq.symm]
          have hrn := LinearMap.finrank_range_add_finrank_ker α.1
          have hsurj : Function.Surjective α.1 := by
            have hex : ∃ v : V.1, α.1 v ≠ 0 := by
              by_contra h
              push Not at h
              exact α.2 (LinearMap.ext h)
            obtain ⟨v, hv⟩ := hex
            have hv1 : α.1 v = 1 := by
              rcases zmod_two_eq_zero_or_one (α.1 v) with h0 | h1
              · exact absurd h0 hv
              · exact h1
            intro y
            refine ⟨y • v, ?_⟩
            rw [map_smul, hv1, smul_eq_mul, mul_one]
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, V.2] at hrn
          omega⟩
        invFun := fun H ↦
          ⟨hyperplaneFunctional hℓ V (H.1.comap V.1.subtype) (hcomap_dim H),
            hyperplaneFunctional_ne_zero hℓ V (H.1.comap V.1.subtype) (hcomap_dim H)⟩
        left_inv := fun ⟨α, hα⟩ ↦ by
          apply Subtype.ext
          dsimp only
          set β := hyperplaneFunctional hℓ V
            (((LinearMap.ker α).map V.1.subtype).comap V.1.subtype) _
          have hH'_eq :
              ((LinearMap.ker α).map V.1.subtype).comap V.1.subtype = LinearMap.ker α := by
            ext x; simp
          have hkerβ : LinearMap.ker β = LinearMap.ker α := by
            rw [ker_hyperplaneFunctional, hH'_eq]
          ext x
          have hiff : β x = 0 ↔ α x = 0 := by
            have := SetLike.ext_iff.mp hkerβ x
            simpa [LinearMap.mem_ker] using this
          rcases zmod_two_eq_zero_or_one (β x) with hβ | hβ <;>
            rcases zmod_two_eq_zero_or_one (α x) with hα' | hα'
          · rw [hβ, hα']
          · exfalso; exact zero_ne_one (hα' ▸ (hiff.mp hβ).symm)
          · exfalso; exact zero_ne_one (hβ ▸ (hiff.mpr hα').symm)
          · rw [hβ, hα']
        right_inv := fun ⟨H, hHV, hHdim⟩ ↦ by
          apply Subtype.ext
          dsimp only
          rw [ker_hyperplaneFunctional]
          ext v
          simp only [Submodule.mem_map, Submodule.coe_subtype, Subtype.exists, Submodule.mem_comap]
          constructor
          · rintro ⟨w, _, hwH, rfl⟩; exact hwH
          · intro hvH; exact ⟨v, hHV hvH, hvH, rfl⟩ }
    rw [← Nat.card_congr eH]
    let bV := (Module.finBasis (ZMod 2) V.1).reindex (finCongr V.2)
    let eD : (V.1 →ₗ[ZMod 2] ZMod 2) ≃ (Fin ℓ → ZMod 2) :=
      { toFun := fun α i ↦ α (bV i)
        invFun := fun y ↦ bV.constr (ZMod 2) y
        left_inv := fun α ↦ bV.ext fun i ↦ by simp
        right_inv := fun y ↦ by ext i; simp }
    have : Finite (V.1 →ₗ[ZMod 2] ZMod 2) := Finite.of_equiv _ eD.symm
    have hsum : Nat.card {α : V.1 →ₗ[ZMod 2] ZMod 2 // α ≠ 0} + 1 =
        Nat.card (V.1 →ₗ[ZMod 2] ZMod 2) := by
      let e0 : {α : V.1 →ₗ[ZMod 2] ZMod 2 // α ≠ 0} ⊕ Unit ≃ (V.1 →ₗ[ZMod 2] ZMod 2) :=
        { toFun := Sum.elim Subtype.val (fun _ ↦ 0)
          invFun := fun α ↦ if h : α = 0 then Sum.inr () else Sum.inl ⟨α, h⟩
          left_inv := fun s ↦ by
            rcases s with ⟨α, hα⟩ | ⟨⟩
            · simp [hα]
            · simp
          right_inv := fun α ↦ by by_cases h : α = 0 <;> simp [h] }
      rw [← Nat.card_congr e0, Nat.card_sum]
      simp
    have hdual : Nat.card (V.1 →ₗ[ZMod 2] ZMod 2) = 2 ^ ℓ := by
      rw [Nat.card_congr eD, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ZMod.card]
    omega
  -- Step 2: For each `H ∈ Hyper`, count `{V' // V ⊓ V' = H}` = `2 * (2^{n - ℓ} - 1)`.
  have hperH : ∀ H : Hyper,
      Nat.card {V' : GrassmannVertex ℓ n // V.1 ⊓ V'.1 = H.1} = 2 * (2 ^ (n - ℓ) - 1) := by
    intro H
    let Out := {w : Fin n → ZMod 2 // w ∉ V.1}
    let mapW : Out → {V' : GrassmannVertex ℓ n // V.1 ⊓ V'.1 = H.1} := fun w ↦
      have hw0 : w.1 ≠ 0 := fun h0 ↦ w.2 (h0 ▸ V.1.zero_mem)
      have hHinf : H.1 ⊓ Submodule.span (ZMod 2) ({w.1} : Set (Fin n → ZMod 2)) = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hvH, hvS⟩
        change v ∈ Submodule.span (ZMod 2) ({w.1} : Set (Fin n → ZMod 2)) at hvS
        rw [Submodule.mem_span_singleton] at hvS
        rcases hvS with ⟨c, rfl⟩
        rcases zmod_two_eq_zero_or_one c with rfl | rfl
        · simp
        · simp only [one_smul] at hvH
          exact absurd (H.2.1 hvH) w.2
      have hdim : Module.finrank (ZMod 2)
          ↥(H.1 ⊔ Submodule.span (ZMod 2) ({w.1} : Set (Fin n → ZMod 2))) = ℓ := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq H.1
          (Submodule.span (ZMod 2) ({w.1} : Set (Fin n → ZMod 2)))
        rw [hHinf, finrank_bot, add_zero, H.2.2, finrank_span_singleton hw0] at h
        omega
      ⟨⟨H.1 ⊔ Submodule.span (ZMod 2) ({w.1} : Set (Fin n → ZMod 2)), hdim⟩, by
        apply le_antisymm
        · intro v ⟨hvV, hvS⟩
          rcases Submodule.mem_sup.mp hvS with ⟨h, hh, s, hs, rfl⟩
          rw [Submodule.mem_span_singleton] at hs
          rcases hs with ⟨c, rfl⟩
          rcases zmod_two_eq_zero_or_one c with rfl | rfl
          · simpa using hh
          · simp only [one_smul] at hvV
            have hwV : w.1 ∈ V.1 := by
              have := Submodule.sub_mem V.1 hvV (H.2.1 hh)
              simpa using this
            exact absurd hwV w.2
        · exact le_inf H.2.1 le_sup_left⟩
    have hfiber_card : ∀ V' : {V' : GrassmannVertex ℓ n // V.1 ⊓ V'.1 = H.1},
        (Finset.univ.filter fun w : Out ↦ mapW w = V').card = 2 ^ (ℓ - 1) := by
      intro V'
      have hHleV' : H.1 ≤ V'.1.1 := fun x hx ↦ by
        have hx' : x ∈ V.1 ⊓ V'.1.1 := V'.2.symm ▸ hx
        exact hx'.2
      have hpred : ∀ w : Out, mapW w = V' ↔ w.1 ∈ V'.1.1 := by
        intro w
        constructor
        · intro h
          rw [← h]
          exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton w.1))
        · intro hwV'
          apply Subtype.ext
          apply Subtype.ext
          apply Submodule.eq_of_le_of_finrank_eq
          · exact sup_le hHleV' (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hwV')
          · rw [(mapW w).1.2, V'.1.2]
      have hfilt_eq : (Finset.univ.filter fun w : Out ↦ mapW w = V').card =
          (Finset.univ.filter fun v : V'.1.1 ↦ v.1 ∉ H.1).card := by
        refine Finset.card_bij (fun w hw ↦ ⟨w.1, (hpred w).mp (Finset.mem_filter.mp hw).2⟩)
          ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun hmem ↦ w.2 (H.2.1 hmem)
        · intro w₁ _ w₂ _ h
          exact Subtype.ext (congrArg (Subtype.val : V'.1.1 → Fin n → ZMod 2) h)
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hv_notV : v.1 ∉ V.1 := fun hvV ↦ hv (by
            have hmem : v.1 ∈ V.1 ⊓ V'.1.1 := ⟨hvV, v.2⟩
            simpa [V'.2] using hmem)
          refine ⟨⟨v.1, hv_notV⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hpred ⟨v.1, hv_notV⟩).mpr v.2
      rw [hfilt_eq]
      have hpart := card_filter_not_add_card_filter (fun v : V'.1.1 ↦ v.1 ∈ H.1)
      have hcardV' : Fintype.card V'.1.1 = 2 ^ ℓ := by
        rw [card_eq_two_pow_finrank, V'.1.2]
      have hcardH : (Finset.univ.filter fun v : V'.1.1 ↦ v.1 ∈ H.1).card = 2 ^ (ℓ - 1) := by
        have heq : (Finset.univ.filter fun v : V'.1.1 ↦ v.1 ∈ H.1).card = Fintype.card H.1 := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun v hv ↦ ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H.1 → Fin n → ZMod 2) h))
            (fun x _ ↦ ⟨⟨x.1, hHleV' x.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        rw [heq, card_eq_two_pow_finrank, H.2.2]
      have hpow : 2 ^ ℓ = 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) := by
        have : ℓ = (ℓ - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        omega
      omega
    have hOut_card : Fintype.card Out = 2 ^ (ℓ - 1) * (2 * (2 ^ (n - ℓ) - 1)) := by
      have hpart := card_filter_not_add_card_filter (fun w : Fin n → ZMod 2 ↦ w ∈ V.1)
      have hOut_eq : Fintype.card Out =
          (Finset.univ.filter fun w : Fin n → ZMod 2 ↦ w ∉ V.1).card :=
        Fintype.card_subtype _
      have hV_eq : (Finset.univ.filter fun w : Fin n → ZMod 2 ↦ w ∈ V.1).card = 2 ^ ℓ := by
        have h1 : (Finset.univ.filter fun w : Fin n → ZMod 2 ↦ w ∈ V.1).card =
            Fintype.card V.1 := (Fintype.card_subtype _).symm
        rw [h1, card_eq_two_pow_finrank, V.2]
      have hall : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hpow1 : 2 ^ n = 2 ^ ℓ * 2 ^ (n - ℓ) := by
        rw [← pow_add, Nat.add_sub_of_le hℓn]
      have hpow2 : 2 ^ ℓ = 2 ^ (ℓ - 1) * 2 := by
        have : ℓ = (ℓ - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [hOut_eq]
      have hdiff : (Finset.univ.filter fun w : Fin n → ZMod 2 ↦ w ∉ V.1).card =
          2 ^ n - 2 ^ ℓ := by omega
      rw [hdiff, hpow1, ← Nat.mul_sub_one, hpow2, mul_assoc]
    have hdouble : Fintype.card Out =
        2 ^ (ℓ - 1) * Nat.card {V' : GrassmannVertex ℓ n // V.1 ⊓ V'.1 = H.1} := by
      have hsum : Fintype.card Out =
          ∑ V' : {V' : GrassmannVertex ℓ n // V.1 ⊓ V'.1 = H.1},
            (Finset.univ.filter fun w : Out ↦ mapW w = V').card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_ones]
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_eq_single (mapW w)]
        · simp
        · intro V' _ hne; simp [Ne.symm hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hsum]
      have hconst : ∑ V' : {V' : GrassmannVertex ℓ n // V.1 ⊓ V'.1 = H.1},
          (Finset.univ.filter fun w : Out ↦ mapW w = V').card =
          ∑ _V' : {V' : GrassmannVertex ℓ n // V.1 ⊓ V'.1 = H.1}, 2 ^ (ℓ - 1) :=
        Finset.sum_congr rfl fun V' _ ↦ hfiber_card V'
      rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
        mul_comm]
    have hpos2 : 0 < 2 ^ (ℓ - 1) := by positivity
    exact Nat.eq_of_mul_eq_mul_left hpos2 (hdouble.symm.trans hOut_card)
  -- Step 3: Partition neighbors of `V` by `H = V ⊓ V' ∈ Hyper`.
  have hpart_nb :
      Nat.card {V' : GrassmannVertex ℓ n // (grassmannGraph ℓ n).Adj V V'} =
      ∑ H : Hyper, Nat.card {V' : GrassmannVertex ℓ n // V.1 ⊓ V'.1 = H.1} := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have h1 : ∀ H : Hyper,
        Nat.card {V' : GrassmannVertex ℓ n // V.1 ⊓ V'.1 = H.1} =
        (Finset.univ.filter fun V' : {V' : GrassmannVertex ℓ n // (grassmannGraph ℓ n).Adj V V'} ↦
          V.1 ⊓ V'.1.1 = H.1).card := by
      intro H
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij
        (fun V' _ ↦ ⟨V'.1, (grassmannGraph_adj V V'.1).mpr (by rw [V'.2, H.2.2]; omega)⟩)
        (fun V' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, V'.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext
          (congrArg (Subtype.val : {V' : GrassmannVertex ℓ n //
            (grassmannGraph ℓ n).Adj V V'} → GrassmannVertex ℓ n) h))
        ?_
      intro V' hV'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV'
      exact ⟨⟨V'.1, hV'⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun V' _ ↦ ?_
    have hdimV' : Module.finrank (ZMod 2) ↥(V.1 ⊓ V'.1.1) = ℓ - 1 := by
      have h := (grassmannGraph_adj V V'.1).mp V'.2
      omega
    let HV' : Hyper := ⟨V.1 ⊓ V'.1.1, inf_le_left, hdimV'⟩
    rw [Finset.sum_eq_single HV']
    · simp [HV']
    · intro H _ hne
      have hne_val : V.1 ⊓ V'.1.1 ≠ H.1 := fun heq ↦ hne (Subtype.ext heq.symm)
      simp [hne_val]
    · intro habs; exact absurd (Finset.mem_univ HV') habs
  rw [hpart_nb]
  have hconst : ∑ H : Hyper, Nat.card {V' : GrassmannVertex ℓ n // V.1 ⊓ V'.1 = H.1} =
      ∑ _H : Hyper, 2 * (2 ^ (n - ℓ) - 1) :=
    Finset.sum_congr rfl fun H _ ↦ hperH H
  rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    hHyper_card]
  ring

/-- **Lemma 19 (Part 2)**: for any `V ∈ 𝒱_ℓ(B)` (`1 ≤ ℓ ≤ n`), exactly half of the neighbors of
`V` in `𝒢(ℓ, n)` lie in `𝒱_ℓ(B)`. -/
public theorem card_neighbors_in_fullProj_exact {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (B : BasisEquiv n) {V : GrassmannVertex ℓ n} (hV : V ∈ fullProjSet hℓn B) :
    2 * Nat.card {V' : GrassmannVertex ℓ n //
        (grassmannGraph ℓ n).Adj V V' ∧ V' ∈ fullProjSet hℓn B} =
      Nat.card {V' : GrassmannVertex ℓ n // (grassmannGraph ℓ n).Adj V V'} := by
  let M := grassmannToShortcode hℓn B V hV
  let e : {V' : GrassmannVertex ℓ n // (grassmannGraph ℓ n).Adj V V' ∧ V' ∈ fullProjSet hℓn B} ≃
      {M' : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) // (shortcodeGraph ℓ (n - ℓ)).Adj M M'} :=
    { toFun := fun V' ↦ ⟨grassmannToShortcode hℓn B V'.1 V'.2.2,
        (grassmannToShortcode_adj_iff hℓn B hV V'.2.2).mp V'.2.1⟩
      invFun := fun M' ↦ ⟨shortcodeToGrassmann hℓn B M'.1,
        ⟨by
          have h := (shortcodeToGrassmann_adj_iff hℓn B M M'.1).mpr M'.2
          simpa [M] using h,
         shortcodeToGrassmann_mem_fullProjSet hℓn B M'.1⟩⟩
      left_inv := fun V' ↦ Subtype.ext (shortcodeToGrassmann_grassmannToShortcode hℓn B V'.2.2)
      right_inv := fun M' ↦ Subtype.ext (grassmannToShortcode_shortcodeToGrassmann hℓn B M'.1) }
  rw [Nat.card_congr e, card_neighbors_shortcodeGraph M, card_neighbors_grassmannGraph hℓ hℓn V]
  ring

/-! ### 2. Lemma 20: Preimage Staying Probability -/

private lemma grassmannToShortcode_of_eq {ℓ n : ℕ} (hℓn : ℓ ≤ n) (B : BasisEquiv n)
    {V : GrassmannVertex ℓ n} (hV : V ∈ fullProjSet hℓn B)
    {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)}
    (h : shortcodeToGrassmann hℓn B M = V) :
    grassmannToShortcode hℓn B V hV = M := by
  subst h
  exact grassmannToShortcode_shortcodeToGrassmann hℓn B M

private lemma graphStayProb_directedEdge_eq {V : Type*} (G : SimpleGraph V) (S : Set V) :
    graphStayProb G S =
      (Nat.card {e : DirectedEdge G // e.1.1 ∈ S ∧ e.1.2 ∈ S} : ℝ) /
        (Nat.card {e : DirectedEdge G // e.1.1 ∈ S} : ℝ) := by
  rw [graphStayProb_eq]
  have hnum : Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} =
      Nat.card {e : DirectedEdge G // e.1.1 ∈ S ∧ e.1.2 ∈ S} :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨⟨p.1, p.2.2.2⟩, ⟨p.2.1, p.2.2.1⟩⟩
        invFun := fun e ↦ ⟨e.1.1, ⟨e.2.1, e.2.2, e.1.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hden : Nat.card {p : V × V // p.1 ∈ S ∧ G.Adj p.1 p.2} =
      Nat.card {e : DirectedEdge G // e.1.1 ∈ S} :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨⟨p.1, p.2.2⟩, p.2.1⟩
        invFun := fun e ↦ ⟨e.1.1, ⟨e.2, e.1.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hnum, hden]

/-- **Lemma 20 (Exact form)**: for `1 ≤ ℓ < n`, any basis `B`, and any subset
`T ⊆ Mat_{ℓ, n - ℓ}(𝔽₂)`, the staying probability of `φ_B⁻¹(T)` in `𝒢(ℓ, n)` is exactly
`1 / 2` times the staying probability of `T` in `𝒮_{ℓ, n - ℓ}`. -/
public theorem preimage_graphStayProb_eq_half {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n)
    (B : BasisEquiv n) (T : Set (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2))) :
    graphStayProb (grassmannGraph ℓ n) (shortcodeToGrassmann hℓn.le B '' T) =
      graphStayProb (shortcodeGraph ℓ (n - ℓ)) T / 2 := by
  classical
  let S := shortcodeToGrassmann hℓn.le B '' T
  change graphStayProb (grassmannGraph ℓ n) S = _
  rw [graphStayProb_directedEdge_eq, graphStayProb_directedEdge_eq]
  let eEdge :
      {e : DirectedEdge (grassmannGraph ℓ n) // e.1.1 ∈ S ∧ e.1.2 ∈ S} ≃
      {e : DirectedEdge (shortcodeGraph ℓ (n - ℓ)) // e.1.1 ∈ T ∧ e.1.2 ∈ T} :=
    { toFun := fun e ↦
        have h1 : e.1.1.1 ∈ fullProjSet hℓn.le B := by
          rcases e.2.1 with ⟨M, _, hM⟩
          rw [← hM]
          exact shortcodeToGrassmann_mem_fullProjSet hℓn.le B M
        have h2 : e.1.1.2 ∈ fullProjSet hℓn.le B := by
          rcases e.2.2 with ⟨M, _, hM⟩
          rw [← hM]
          exact shortcodeToGrassmann_mem_fullProjSet hℓn.le B M
        ⟨⟨(grassmannToShortcode hℓn.le B e.1.1.1 h1,
           grassmannToShortcode hℓn.le B e.1.1.2 h2),
          (grassmannToShortcode_adj_iff hℓn.le B h1 h2).mp e.1.2⟩,
         ⟨by
           rcases e.2.1 with ⟨M, hMT, hMeq⟩
           exact (grassmannToShortcode_of_eq hℓn.le B h1 hMeq) ▸ hMT,
          by
           rcases e.2.2 with ⟨M, hMT, hMeq⟩
           exact (grassmannToShortcode_of_eq hℓn.le B h2 hMeq) ▸ hMT⟩⟩
      invFun := fun e ↦
        ⟨⟨(shortcodeToGrassmann hℓn.le B e.1.1.1,
           shortcodeToGrassmann hℓn.le B e.1.1.2),
          (shortcodeToGrassmann_adj_iff hℓn.le B e.1.1.1 e.1.1.2).mpr e.1.2⟩,
         ⟨⟨e.1.1.1, e.2.1, rfl⟩, ⟨e.1.1.2, e.2.2, rfl⟩⟩⟩
      left_inv := fun ⟨⟨⟨V₁, V₂⟩, h12⟩, hV₁, hV₂⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact Prod.ext
          (shortcodeToGrassmann_grassmannToShortcode hℓn.le B _)
          (shortcodeToGrassmann_grassmannToShortcode hℓn.le B _)
      right_inv := fun ⟨⟨⟨M₁, M₂⟩, h12⟩, hM₁, hM₂⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact Prod.ext
          (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M₁)
          (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M₂) }
  have hS_card : Nat.card {V // V ∈ S} = Nat.card {M // M ∈ T} := by
    refine Nat.card_congr
      { toFun := fun V ↦
          have hV : V.1 ∈ fullProjSet hℓn.le B := by
            rcases V.2 with ⟨M, _, hM⟩
            rw [← hM]
            exact shortcodeToGrassmann_mem_fullProjSet hℓn.le B M
          ⟨grassmannToShortcode hℓn.le B V.1 hV, by
            rcases V.2 with ⟨M, hMT, hMeq⟩
            exact (grassmannToShortcode_of_eq hℓn.le B hV hMeq) ▸ hMT⟩
        invFun := fun M ↦ ⟨shortcodeToGrassmann hℓn.le B M.1, ⟨M.1, M.2, rfl⟩⟩
        left_inv := fun V ↦ Subtype.ext (shortcodeToGrassmann_grassmannToShortcode hℓn.le B _)
        right_inv := fun M ↦ Subtype.ext (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M.1) }
  let dS := (2 ^ ℓ - 1) * (2 ^ (n - ℓ) - 1)
  have hdenG :
      Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // e.1.1 ∈ S} =
        2 * dS * Nat.card {V // V ∈ S} := by
    let eOut : {e : DirectedEdge (grassmannGraph ℓ n) // e.1.1 ∈ S} ≃
        Σ V : {V // V ∈ S}, {V' // (grassmannGraph ℓ n).Adj V.1 V'} :=
      { toFun := fun e ↦ ⟨⟨e.1.1.1, e.2⟩, ⟨e.1.1.2, e.1.2⟩⟩
        invFun := fun p ↦ ⟨⟨(p.1.1, p.2.1), p.2.2⟩, p.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eOut, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst : ∀ V : {V // V ∈ S},
        Fintype.card {V' // (grassmannGraph ℓ n).Adj V.1 V'} = 2 * dS := by
      intro V
      rw [← Nat.card_eq_fintype_card, card_neighbors_grassmannGraph hℓ hℓn.le V.1]
      dsimp only [dS]
      ring
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  have hdenS :
      Nat.card {e : DirectedEdge (shortcodeGraph ℓ (n - ℓ)) // e.1.1 ∈ T} =
        dS * Nat.card {M // M ∈ T} := by
    let eOut : {e : DirectedEdge (shortcodeGraph ℓ (n - ℓ)) // e.1.1 ∈ T} ≃
        Σ M : {M // M ∈ T}, {M' // (shortcodeGraph ℓ (n - ℓ)).Adj M.1 M'} :=
      { toFun := fun e ↦ ⟨⟨e.1.1.1, e.2⟩, ⟨e.1.1.2, e.1.2⟩⟩
        invFun := fun p ↦ ⟨⟨(p.1.1, p.2.1), p.2.2⟩, p.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eOut, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst : ∀ M : {M // M ∈ T},
        Fintype.card {M' // (shortcodeGraph ℓ (n - ℓ)).Adj M.1 M'} = dS := by
      intro M
      rw [← Nat.card_eq_fintype_card, card_neighbors_shortcodeGraph M.1]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  rw [Nat.card_congr eEdge, hdenG, hdenS, hS_card]
  push_cast
  ring

/-- **Lemma 20 (Inequality form)**: if `T ⊆ Mat_{ℓ, n - ℓ}(𝔽₂)` has staying probability at least
`η` in `𝒮_{ℓ, n - ℓ}`, then `φ_B⁻¹(T)` has staying probability at least `η / 2` in `𝒢(ℓ, n)`. -/
public theorem preimage_graphStayProb_ge_half {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n)
    (B : BasisEquiv n) {T : Set (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2))} {η : ℝ}
    (hT : graphStayProb (shortcodeGraph ℓ (n - ℓ)) T ≥ η) :
    graphStayProb (grassmannGraph ℓ n) (shortcodeToGrassmann hℓn.le B '' T) ≥ η / 2 := by
  rw [preimage_graphStayProb_eq_half hℓ hℓn B T]
  linarith

/-! ### 3. Averaging Over Random Bases `B ∈ GL_n(𝔽₂)` & Lemma 21 -/

/-- `BasisEquiv n` is finite (it embeds into `(Fin n → ZMod 2) → (Fin n → ZMod 2)`). -/
public theorem finite_basisEquiv (n : ℕ) : Finite (BasisEquiv n) :=
  Finite.of_injective (fun B : BasisEquiv n ↦ (B : (Fin n → ZMod 2) → (Fin n → ZMod 2)))
    (fun _ _ h ↦ LinearEquiv.ext (congrFun h))

/-- Vertex orbit invariance: `Nat.card {B // V ∈ 𝒱_ℓ(B)}` is independent of `V`. -/
private lemma card_basis_mem_fullProj_const {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (V₁ V₂ : GrassmannVertex ℓ n) :
    Nat.card {B : BasisEquiv n // V₁ ∈ fullProjSet hℓn B} =
      Nat.card {B : BasisEquiv n // V₂ ∈ fullProjSet hℓn B} := by
  obtain ⟨g, rfl⟩ := exists_basisEquiv_map_vertex V₁ V₂
  refine Nat.card_congr
    { toFun := fun B ↦ ⟨B.1.trans g, (mem_fullProjSet_trans hℓn B.1 g _).mpr (by
        simpa using B.2)⟩
      invFun := fun B ↦ ⟨B.1.trans g.symm, by
        have h := (mem_fullProjSet_trans hℓn (B.1.trans g.symm) g (basisEquivAct g V₁)).mp
          (by
            have : (B.1.trans g.symm).trans g = B.1 := by ext x; simp
            simpa [this] using B.2)
        simpa using h⟩
      left_inv := fun B ↦ Subtype.ext (by ext x; simp)
      right_inv := fun B ↦ Subtype.ext (by ext x; simp) }

/-- Directed-edge orbit invariance: `Nat.card {B // e.1.1 ∈ 𝒱_ℓ(B) ∧ e.1.2 ∈ 𝒱_ℓ(B)}` is
independent of the directed edge `e`. -/
private lemma card_basis_edge_mem_fullProj_const {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (e₁ e₂ : DirectedEdge (grassmannGraph ℓ n)) :
    Nat.card {B : BasisEquiv n // e₁.1.1 ∈ fullProjSet hℓn B ∧ e₁.1.2 ∈ fullProjSet hℓn B} =
      Nat.card {B : BasisEquiv n // e₂.1.1 ∈ fullProjSet hℓn B ∧ e₂.1.2 ∈ fullProjSet hℓn B} := by
  obtain ⟨g, hg1, hg2⟩ := exists_basisEquiv_map_edge e₁ e₂
  have h1s : basisEquivAct g.symm e₂.1.1 = e₁.1.1 := by rw [← hg1, basisEquivAct_symm_self]
  have h2s : basisEquivAct g.symm e₂.1.2 = e₁.1.2 := by rw [← hg2, basisEquivAct_symm_self]
  refine Nat.card_congr
    { toFun := fun B ↦ ⟨B.1.trans g,
        ⟨(mem_fullProjSet_trans hℓn B.1 g e₂.1.1).mpr (h1s.symm ▸ B.2.1),
         (mem_fullProjSet_trans hℓn B.1 g e₂.1.2).mpr (h2s.symm ▸ B.2.2)⟩⟩
      invFun := fun B ↦ ⟨B.1.trans g.symm,
        ⟨by
          have h := (mem_fullProjSet_trans hℓn (B.1.trans g.symm) g e₂.1.1).mp
            (by
              have : (B.1.trans g.symm).trans g = B.1 := by ext x; simp
              simpa [this] using B.2.1)
          exact h1s ▸ h,
         by
          have h := (mem_fullProjSet_trans hℓn (B.1.trans g.symm) g e₂.1.2).mp
            (by
              have : (B.1.trans g.symm).trans g = B.1 := by ext x; simp
              simpa [this] using B.2.2)
          exact h2s ▸ h⟩⟩
      left_inv := fun B ↦ Subtype.ext (by ext x; simp)
      right_inv := fun B ↦ Subtype.ext (by ext x; simp) }

/-- Exact relation between vertex-projection count `c₁` and edge-projection count `c₂`:
for `1 ≤ ℓ < n`, `2 * c₂ = c₁`. -/
private lemma two_mul_card_basis_edge_eq_vertex {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n)
    (V₀ : GrassmannVertex ℓ n) (e₀ : DirectedEdge (grassmannGraph ℓ n)) :
    2 * Nat.card {B : BasisEquiv n //
        e₀.1.1 ∈ fullProjSet hℓn.le B ∧ e₀.1.2 ∈ fullProjSet hℓn.le B} =
      Nat.card {B : BasisEquiv n // V₀ ∈ fullProjSet hℓn.le B} := by
  classical
  have : Finite (BasisEquiv n) := finite_basisEquiv n
  have : Fintype (BasisEquiv n) := Fintype.ofFinite (BasisEquiv n)
  let c₁ := Nat.card {B : BasisEquiv n // V₀ ∈ fullProjSet hℓn.le B}
  let c₂ := Nat.card {B : BasisEquiv n //
    e₀.1.1 ∈ fullProjSet hℓn.le B ∧ e₀.1.2 ∈ fullProjSet hℓn.le B}
  let dS := (2 ^ ℓ - 1) * (2 ^ (n - ℓ) - 1)
  have hdS_pos : 0 < dS := by
    have h1 : 1 < 2 ^ ℓ := Nat.one_lt_pow (by omega) (by decide)
    have h2 : 1 < 2 ^ (n - ℓ) := Nat.one_lt_pow (by omega) (by decide)
    exact Nat.mul_pos (by omega) (by omega)
  have hV_double :
      c₁ * Nat.card (GrassmannVertex ℓ n) =
        Fintype.card (BasisEquiv n) * Nat.card (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) := by
    have hlhs : c₁ * Nat.card (GrassmannVertex ℓ n) =
        ∑ V : GrassmannVertex ℓ n,
          (Finset.univ.filter fun B : BasisEquiv n ↦ V ∈ fullProjSet hℓn.le B).card := by
      have hconst : ∀ V : GrassmannVertex ℓ n,
          (Finset.univ.filter fun B : BasisEquiv n ↦ V ∈ fullProjSet hℓn.le B).card = c₁ := by
        intro V
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_basis_mem_fullProj_const hℓn.le V V₀
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      ring
    have hrhs : Fintype.card (BasisEquiv n) *
          Nat.card (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) =
        ∑ B : BasisEquiv n,
          (Finset.univ.filter fun V : GrassmannVertex ℓ n ↦ V ∈ fullProjSet hℓn.le B).card := by
      have hconst : ∀ B : BasisEquiv n,
          (Finset.univ.filter fun V : GrassmannVertex ℓ n ↦ V ∈ fullProjSet hℓn.le B).card =
            Nat.card (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) := by
        intro B
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (fullProjEquivShortcode hℓn.le B)
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hlhs, hrhs]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hE_double :
      c₂ * Nat.card (DirectedEdge (grassmannGraph ℓ n)) =
        Fintype.card (BasisEquiv n) * Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) := by
    have hlhs : c₂ * Nat.card (DirectedEdge (grassmannGraph ℓ n)) =
        ∑ e : DirectedEdge (grassmannGraph ℓ n),
          (Finset.univ.filter fun B : BasisEquiv n ↦
            e.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.2 ∈ fullProjSet hℓn.le B).card := by
      have hconst : ∀ e : DirectedEdge (grassmannGraph ℓ n),
          (Finset.univ.filter fun B : BasisEquiv n ↦
            e.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.2 ∈ fullProjSet hℓn.le B).card = c₂ := by
        intro e
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_basis_edge_mem_fullProj_const hℓn.le e e₀
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      ring
    have hrhs : Fintype.card (BasisEquiv n) *
          Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) =
        ∑ B : BasisEquiv n,
          (Finset.univ.filter fun e : DirectedEdge (grassmannGraph ℓ n) ↦
            e.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.2 ∈ fullProjSet hℓn.le B).card := by
      have hconst : ∀ B : BasisEquiv n,
          (Finset.univ.filter fun e : DirectedEdge (grassmannGraph ℓ n) ↦
            e.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.2 ∈ fullProjSet hℓn.le B).card =
            Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) := by
        intro B
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        refine Nat.card_congr
          { toFun := fun e ↦
              ⟨(grassmannToShortcode hℓn.le B e.1.1.1 e.2.1,
                grassmannToShortcode hℓn.le B e.1.1.2 e.2.2),
               (grassmannToShortcode_adj_iff hℓn.le B e.2.1 e.2.2).mp e.1.2⟩
            invFun := fun e ↦
              ⟨⟨(shortcodeToGrassmann hℓn.le B e.1.1,
                 shortcodeToGrassmann hℓn.le B e.1.2),
                (shortcodeToGrassmann_adj_iff hℓn.le B e.1.1 e.1.2).mpr e.2⟩,
               ⟨shortcodeToGrassmann_mem_fullProjSet hℓn.le B e.1.1,
                shortcodeToGrassmann_mem_fullProjSet hℓn.le B e.1.2⟩⟩
            left_inv := fun ⟨⟨⟨V₁, V₂⟩, h12⟩, h1, h2⟩ ↦ by
              apply Subtype.ext; apply Subtype.ext
              exact Prod.ext
                (shortcodeToGrassmann_grassmannToShortcode hℓn.le B h1)
                (shortcodeToGrassmann_grassmannToShortcode hℓn.le B h2)
            right_inv := fun ⟨⟨M₁, M₂⟩, h12⟩ ↦ by
              apply Subtype.ext
              exact Prod.ext
                (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M₁)
                (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M₂) }
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hlhs, hrhs]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hDE_G : Nat.card (DirectedEdge (grassmannGraph ℓ n)) =
      2 * dS * Nat.card (GrassmannVertex ℓ n) := by
    let eG : DirectedEdge (grassmannGraph ℓ n) ≃
        Σ V : GrassmannVertex ℓ n, {V' // (grassmannGraph ℓ n).Adj V V'} :=
      { toFun := fun e ↦ ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
        invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eG, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst : ∀ V : GrassmannVertex ℓ n,
        Fintype.card {V' // (grassmannGraph ℓ n).Adj V V'} = 2 * dS := by
      intro V
      rw [← Nat.card_eq_fintype_card, card_neighbors_grassmannGraph hℓ hℓn.le V]
      dsimp only [dS]; ring
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  have hDE_S : Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) =
      dS * Nat.card (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) := by
    let eS : DirectedEdge (shortcodeGraph ℓ (n - ℓ)) ≃
        Σ M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2),
          {M' // (shortcodeGraph ℓ (n - ℓ)).Adj M M'} :=
      { toFun := fun e ↦ ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
        invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eS, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst : ∀ M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2),
        Fintype.card {M' // (shortcodeGraph ℓ (n - ℓ)).Adj M M'} = dS := by
      intro M
      rw [← Nat.card_eq_fintype_card, card_neighbors_shortcodeGraph M]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  rw [hDE_G, hDE_S] at hE_double
  have h1 : (2 * c₂) * (dS * Nat.card (GrassmannVertex ℓ n)) =
      c₁ * (dS * Nat.card (GrassmannVertex ℓ n)) := by
    calc (2 * c₂) * (dS * Nat.card (GrassmannVertex ℓ n))
        = c₂ * (2 * dS * Nat.card (GrassmannVertex ℓ n)) := by ring
      _ = Fintype.card (BasisEquiv n) *
            (dS * Nat.card (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2))) := hE_double
      _ = dS * (Fintype.card (BasisEquiv n) *
            Nat.card (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2))) := by ring
      _ = dS * (c₁ * Nat.card (GrassmannVertex ℓ n)) := by rw [hV_double]
      _ = c₁ * (dS * Nat.card (GrassmannVertex ℓ n)) := by ring
  have hG_pos : 0 < Nat.card (GrassmannVertex ℓ n) := by
    have : Nonempty (GrassmannVertex ℓ n) := ⟨V₀⟩
    exact Nat.card_pos (α := GrassmannVertex ℓ n)
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hdS_pos hG_pos) h1

/-- **Lemma 21**: for `1 ≤ ℓ < n` and any nonempty set `S ⊆ 𝒱_ℓ` with staying probability at
least `η` in `𝒢(ℓ, n)`, there exists a basis `B : BasisEquiv n` such that
`T = {M | φ_B⁻¹(M) ∈ S}` is nonempty and has staying probability at least `η` in `𝒮_{ℓ, n - ℓ}`. -/
public theorem exists_basis_shortcode_graphStayProb_ge {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n)
    {S : Set (GrassmannVertex ℓ n)} (hSne : S.Nonempty) {η : ℝ}
    (hS : graphStayProb (grassmannGraph ℓ n) S ≥ η) :
    ∃ B : BasisEquiv n,
      ({M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) |
          shortcodeToGrassmann hℓn.le B M ∈ S} : Set _).Nonempty ∧
      graphStayProb (shortcodeGraph ℓ (n - ℓ))
        {M : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) |
          shortcodeToGrassmann hℓn.le B M ∈ S} ≥ η := by
  classical
  have : Finite (BasisEquiv n) := finite_basisEquiv n
  have : Fintype (BasisEquiv n) := Fintype.ofFinite (BasisEquiv n)
  let dS := (2 ^ ℓ - 1) * (2 ^ (n - ℓ) - 1)
  have hdS_pos : 0 < dS := by
    have h1 : 1 < 2 ^ ℓ := Nat.one_lt_pow (by omega) (by decide)
    have h2 : 1 < 2 ^ (n - ℓ) := Nat.one_lt_pow (by omega) (by decide)
    exact Nat.mul_pos (by omega) (by omega)
  let M₀ : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) := 0
  let B₀ : BasisEquiv n := LinearEquiv.refl (ZMod 2) _
  let a₀ : Fin ℓ → ZMod 2 := Pi.single ⟨0, hℓ⟩ 1
  let b₀ : Fin (n - ℓ) → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  have ha₀ : a₀ ≠ 0 := fun h ↦
    (one_ne_zero (α := ZMod 2)) (by simpa [a₀] using congrFun h ⟨0, hℓ⟩)
  have hb₀ : b₀ ≠ 0 := fun h ↦
    (one_ne_zero (α := ZMod 2)) (by simpa [b₀] using congrFun h ⟨0, by omega⟩)
  let M₁ : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) := M₀ + Matrix.vecMulVec a₀ b₀
  have hM₀₁ : (shortcodeGraph ℓ (n - ℓ)).Adj M₀ M₁ :=
    (shortcodeGraph_adj_iff_vecMulVec M₀ M₁).mpr ⟨a₀, b₀, ha₀, hb₀, rfl⟩
  let V₀ : GrassmannVertex ℓ n := shortcodeToGrassmann hℓn.le B₀ M₀
  let e₀ : DirectedEdge (grassmannGraph ℓ n) :=
    ⟨(V₀, shortcodeToGrassmann hℓn.le B₀ M₁),
      (shortcodeToGrassmann_adj_iff hℓn.le B₀ M₀ M₁).mpr hM₀₁⟩
  let c₁ := Nat.card {B : BasisEquiv n // V₀ ∈ fullProjSet hℓn.le B}
  let c₂ := Nat.card {B : BasisEquiv n //
    e₀.1.1 ∈ fullProjSet hℓn.le B ∧ e₀.1.2 ∈ fullProjSet hℓn.le B}
  have hc_rel : 2 * c₂ = c₁ := two_mul_card_basis_edge_eq_vertex hℓ hℓn V₀ e₀
  have hc₂_pos : 0 < c₂ := by
    have : Nonempty {B : BasisEquiv n //
        e₀.1.1 ∈ fullProjSet hℓn.le B ∧ e₀.1.2 ∈ fullProjSet hℓn.le B} :=
      ⟨⟨B₀, shortcodeToGrassmann_mem_fullProjSet hℓn.le B₀ M₀,
        shortcodeToGrassmann_mem_fullProjSet hℓn.le B₀ M₁⟩⟩
    exact Nat.card_pos
  let TB : BasisEquiv n → Set (Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2)) := fun B ↦
    {M | shortcodeToGrassmann hℓn.le B M ∈ S}
  let nV : BasisEquiv n → ℕ := fun B ↦ Nat.card {M // M ∈ TB B}
  let nE : BasisEquiv n → ℕ := fun B ↦
    Nat.card {e : DirectedEdge (shortcodeGraph ℓ (n - ℓ)) // e.1.1 ∈ TB B ∧ e.1.2 ∈ TB B}
  have hsum_V : ∑ B : BasisEquiv n, nV B = c₁ * Nat.card {V // V ∈ S} := by
    have hB_eq : ∀ B : BasisEquiv n, nV B =
        (Finset.univ.filter fun V : {V // V ∈ S} ↦ V.1 ∈ fullProjSet hℓn.le B).card := by
      intro B
      dsimp only [nV]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun M ↦ ⟨⟨shortcodeToGrassmann hℓn.le B M.1, M.2⟩,
            shortcodeToGrassmann_mem_fullProjSet hℓn.le B M.1⟩
          invFun := fun V ↦ ⟨grassmannToShortcode hℓn.le B V.1.1 V.2, by
            change shortcodeToGrassmann hℓn.le B (grassmannToShortcode hℓn.le B V.1.1 V.2) ∈ S
            rw [shortcodeToGrassmann_grassmannToShortcode]
            exact V.1.2⟩
          left_inv := fun M ↦ Subtype.ext (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M.1)
          right_inv := fun V ↦ Subtype.ext (Subtype.ext
            (shortcodeToGrassmann_grassmannToShortcode hℓn.le B V.2)) }
    simp_rw [hB_eq, Finset.card_filter]
    rw [Finset.sum_comm]
    have hV_const : ∀ V : {V // V ∈ S},
        (∑ B : BasisEquiv n, if V.1 ∈ fullProjSet hℓn.le B then 1 else 0) = c₁ := by
      intro V
      rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_basis_mem_fullProj_const hℓn.le V.1 V₀
    simp_rw [hV_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  have hsum_E : ∑ B : BasisEquiv n, nE B =
      c₂ * Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // e.1.1 ∈ S ∧ e.1.2 ∈ S} := by
    have hB_eq : ∀ B : BasisEquiv n, nE B =
        (Finset.univ.filter fun e : {e : DirectedEdge (grassmannGraph ℓ n) //
            e.1.1 ∈ S ∧ e.1.2 ∈ S} ↦
          e.1.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.1.2 ∈ fullProjSet hℓn.le B).card := by
      intro B
      dsimp only [nE]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun e ↦
            ⟨⟨⟨(shortcodeToGrassmann hℓn.le B e.1.1.1,
                shortcodeToGrassmann hℓn.le B e.1.1.2),
               (shortcodeToGrassmann_adj_iff hℓn.le B e.1.1.1 e.1.1.2).mpr e.1.2⟩,
              ⟨e.2.1, e.2.2⟩⟩,
             ⟨shortcodeToGrassmann_mem_fullProjSet hℓn.le B e.1.1.1,
              shortcodeToGrassmann_mem_fullProjSet hℓn.le B e.1.1.2⟩⟩
          invFun := fun e ↦
            ⟨⟨(grassmannToShortcode hℓn.le B e.1.1.1.1 e.2.1,
               grassmannToShortcode hℓn.le B e.1.1.1.2 e.2.2),
              (grassmannToShortcode_adj_iff hℓn.le B e.2.1 e.2.2).mp e.1.1.2⟩,
             ⟨by
               change shortcodeToGrassmann hℓn.le B _ ∈ S
               rw [shortcodeToGrassmann_grassmannToShortcode]; exact e.1.2.1,
              by
               change shortcodeToGrassmann hℓn.le B _ ∈ S
               rw [shortcodeToGrassmann_grassmannToShortcode]; exact e.1.2.2⟩⟩
          left_inv := fun ⟨⟨⟨M₁, M₂⟩, h12⟩, h1, h2⟩ ↦ by
            apply Subtype.ext; apply Subtype.ext
            exact Prod.ext
              (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M₁)
              (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M₂)
          right_inv := fun ⟨⟨⟨⟨V₁, V₂⟩, h12⟩, hS1, hS2⟩, h1, h2⟩ ↦ by
            apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
            exact Prod.ext
              (shortcodeToGrassmann_grassmannToShortcode hℓn.le B h1)
              (shortcodeToGrassmann_grassmannToShortcode hℓn.le B h2) }
    simp_rw [hB_eq, Finset.card_filter]
    rw [Finset.sum_comm]
    have hE_const : ∀ e : {e : DirectedEdge (grassmannGraph ℓ n) // e.1.1 ∈ S ∧ e.1.2 ∈ S},
        (∑ B : BasisEquiv n,
          if e.1.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.1.2 ∈ fullProjSet hℓn.le B
          then 1 else 0) = c₂ := by
      intro e
      rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_basis_edge_mem_fullProj_const hℓn.le e.1 e₀
    simp_rw [hE_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  have hdenG : Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // e.1.1 ∈ S} =
      2 * dS * Nat.card {V // V ∈ S} := by
    let eOut : {e : DirectedEdge (grassmannGraph ℓ n) // e.1.1 ∈ S} ≃
        Σ V : {V // V ∈ S}, {V' // (grassmannGraph ℓ n).Adj V.1 V'} :=
      { toFun := fun e ↦ ⟨⟨e.1.1.1, e.2⟩, ⟨e.1.1.2, e.1.2⟩⟩
        invFun := fun p ↦ ⟨⟨(p.1.1, p.2.1), p.2.2⟩, p.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eOut, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst : ∀ V : {V // V ∈ S},
        Fintype.card {V' // (grassmannGraph ℓ n).Adj V.1 V'} = 2 * dS := by
      intro V
      rw [← Nat.card_eq_fintype_card, card_neighbors_grassmannGraph hℓ hℓn.le V.1]
      dsimp only [dS]; ring
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  have hS_pos : 0 < Nat.card {V // V ∈ S} := by
    obtain ⟨V, hV⟩ := hSne
    have : Nonempty {V // V ∈ S} := ⟨⟨V, hV⟩⟩
    exact Nat.card_pos
  have hS_edges :
      η * (2 * (dS : ℝ) * (Nat.card {V // V ∈ S} : ℝ)) ≤
        (Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // e.1.1 ∈ S ∧ e.1.2 ∈ S} : ℝ) := by
    rw [graphStayProb_directedEdge_eq, hdenG] at hS
    have hden_pos : (0 : ℝ) < (2 * dS * Nat.card {V // V ∈ S} : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hdS_pos) hS_pos
    have h1 := (le_div_iff₀ hden_pos).mp hS
    push_cast at h1
    linarith
  have havg :
      η * (dS : ℝ) * (∑ B : BasisEquiv n, (nV B : ℝ)) ≤
        ∑ B : BasisEquiv n, (nE B : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_V, hsum_E, ← hc_rel]
    push_cast
    have hc₂_nn : (0 : ℝ) ≤ (c₂ : ℝ) := by positivity
    nlinarith
  have hsum_V_pos : (0 : ℝ) < ∑ B : BasisEquiv n, (nV B : ℝ) := by
    rw [← Nat.cast_sum, hsum_V]
    have hc₁_pos : 0 < c₁ := by omega
    exact_mod_cast Nat.mul_pos hc₁_pos hS_pos
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ B : BasisEquiv n,
      (nE B : ℝ) ≤ η * (dS : ℝ) * (nV B : ℝ) ∧
      (0 < nV B → (nE B : ℝ) < η * (dS : ℝ) * (nV B : ℝ)) := by
    intro B
    by_cases hneB : (TB B).Nonempty
    · have hlt := hnone B hneB
      have hdenB :
          Nat.card {e : DirectedEdge (shortcodeGraph ℓ (n - ℓ)) // e.1.1 ∈ TB B} =
            dS * nV B := by
        let eOut : {e : DirectedEdge (shortcodeGraph ℓ (n - ℓ)) // e.1.1 ∈ TB B} ≃
            Σ M : {M // M ∈ TB B}, {M' // (shortcodeGraph ℓ (n - ℓ)).Adj M.1 M'} :=
          { toFun := fun e ↦ ⟨⟨e.1.1.1, e.2⟩, ⟨e.1.1.2, e.1.2⟩⟩
            invFun := fun p ↦ ⟨⟨(p.1.1, p.2.1), p.2.2⟩, p.1.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr eOut, Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hconst : ∀ M : {M // M ∈ TB B},
            Fintype.card {M' // (shortcodeGraph ℓ (n - ℓ)).Adj M.1 M'} = dS := by
          intro M
          rw [← Nat.card_eq_fintype_card, card_neighbors_shortcodeGraph M.1]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Nat.card_eq_fintype_card]
        dsimp only [nV]
        ring
      have hnVB_pos : 0 < nV B := by
        obtain ⟨M, hM⟩ := hneB
        have : Nonempty {M // M ∈ TB B} := ⟨⟨M, hM⟩⟩
        exact Nat.card_pos
      rw [graphStayProb_directedEdge_eq, hdenB] at hlt
      have hden_pos : (0 : ℝ) < (dS * nV B : ℕ) := by
        exact_mod_cast Nat.mul_pos hdS_pos hnVB_pos
      have h1 := (div_lt_iff₀ hden_pos).mp hlt
      push_cast at h1
      have h2 : (nE B : ℝ) < η * (dS : ℝ) * (nV B : ℝ) := by
        dsimp only [nE]
        linarith
      exact ⟨le_of_lt h2, fun _ ↦ h2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hneB
      have hnV0 : nV B = 0 := by
        dsimp only [nV]
        rw [hneB]
        exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ x.2⟩)
      have hnE0 : nE B = 0 := by
        dsimp only [nE]
        rw [hneB]
        exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ x.2.1⟩)
      rw [hnV0, hnE0]
      exact ⟨by simp, fun h ↦ absurd h (by omega)⟩
  have hex_pos : ∃ B : BasisEquiv n, 0 < nV B := by
    by_contra hall0
    push Not at hall0
    have h0 : ∑ B : BasisEquiv n, (nV B : ℝ) = 0 :=
      Finset.sum_eq_zero fun B _ ↦ by
        have : nV B = 0 := Nat.eq_zero_of_le_zero (hall0 B)
        simp [this]
    linarith
  obtain ⟨B₁, hB₁⟩ := hex_pos
  have hstrict :
      ∑ B : BasisEquiv n, (nE B : ℝ) <
        ∑ B : BasisEquiv n, η * (dS : ℝ) * (nV B : ℝ) :=
    Finset.sum_lt_sum (fun B _ ↦ (hlt_all B).1)
      ⟨B₁, Finset.mem_univ B₁, (hlt_all B₁).2 hB₁⟩
  rw [← Finset.mul_sum] at hstrict
  linarith

/-- **Directed-edge averaging over bases `B ∈ GL_n(𝔽₂)`** (used in Theorem 10 / Lemma 23):
for `1 ≤ ℓ < n`, if a predicate `P` holds on at least a `δ` fraction of all directed edges in
`𝒢(ℓ, n)`, there exists a basis `B : BasisEquiv n` such that `P (φ_B⁻¹ M, φ_B⁻¹ M')` holds on at
least a `δ` fraction of all directed edges `(M, M')` in `𝒮_{ℓ, n - ℓ}`. -/
public theorem exists_basis_directedEdge_prop_ge {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n)
    (P : DirectedEdge (grassmannGraph ℓ n) → Prop) {δ : ℝ}
    (hP : (Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // P e} : ℝ) /
        (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ) ≥ δ) :
    ∃ B : BasisEquiv n,
      (Nat.card {e : DirectedEdge (shortcodeGraph ℓ (n - ℓ)) //
          P ⟨(shortcodeToGrassmann hℓn.le B e.1.1,
              shortcodeToGrassmann hℓn.le B e.1.2),
             (shortcodeToGrassmann_adj_iff hℓn.le B e.1.1 e.1.2).mpr e.2⟩} : ℝ) /
        (Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) : ℝ) ≥ δ := by
  classical
  have : Finite (BasisEquiv n) := finite_basisEquiv n
  have : Fintype (BasisEquiv n) := Fintype.ofFinite (BasisEquiv n)
  let M₀ : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) := 0
  let B₀ : BasisEquiv n := LinearEquiv.refl (ZMod 2) _
  let a₀ : Fin ℓ → ZMod 2 := Pi.single ⟨0, hℓ⟩ 1
  let b₀ : Fin (n - ℓ) → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  have ha₀ : a₀ ≠ 0 := fun h ↦
    (one_ne_zero (α := ZMod 2)) (by simpa [a₀] using congrFun h ⟨0, hℓ⟩)
  have hb₀ : b₀ ≠ 0 := fun h ↦
    (one_ne_zero (α := ZMod 2)) (by simpa [b₀] using congrFun h ⟨0, by omega⟩)
  let M₁ : Matrix (Fin ℓ) (Fin (n - ℓ)) (ZMod 2) := M₀ + Matrix.vecMulVec a₀ b₀
  have hM₀₁ : (shortcodeGraph ℓ (n - ℓ)).Adj M₀ M₁ :=
    (shortcodeGraph_adj_iff_vecMulVec M₀ M₁).mpr ⟨a₀, b₀, ha₀, hb₀, rfl⟩
  let e₀ : DirectedEdge (grassmannGraph ℓ n) :=
    ⟨(shortcodeToGrassmann hℓn.le B₀ M₀, shortcodeToGrassmann hℓn.le B₀ M₁),
      (shortcodeToGrassmann_adj_iff hℓn.le B₀ M₀ M₁).mpr hM₀₁⟩
  let c₂ := Nat.card {B : BasisEquiv n //
    e₀.1.1 ∈ fullProjSet hℓn.le B ∧ e₀.1.2 ∈ fullProjSet hℓn.le B}
  let goodB : BasisEquiv n → ℕ := fun B ↦
    Nat.card {e : DirectedEdge (shortcodeGraph ℓ (n - ℓ)) //
      P ⟨(shortcodeToGrassmann hℓn.le B e.1.1,
          shortcodeToGrassmann hℓn.le B e.1.2),
         (shortcodeToGrassmann_adj_iff hℓn.le B e.1.1 e.1.2).mpr e.2⟩}
  have hsum_good : ∑ B : BasisEquiv n, goodB B =
      c₂ * Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // P e} := by
    have hB_eq : ∀ B : BasisEquiv n, goodB B =
        (Finset.univ.filter fun e : {e : DirectedEdge (grassmannGraph ℓ n) // P e} ↦
          e.1.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.1.2 ∈ fullProjSet hℓn.le B).card := by
      intro B
      dsimp only [goodB]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun e ↦
            ⟨⟨⟨(shortcodeToGrassmann hℓn.le B e.1.1.1,
                shortcodeToGrassmann hℓn.le B e.1.1.2),
               (shortcodeToGrassmann_adj_iff hℓn.le B e.1.1.1 e.1.1.2).mpr e.1.2⟩, e.2⟩,
             ⟨shortcodeToGrassmann_mem_fullProjSet hℓn.le B e.1.1.1,
              shortcodeToGrassmann_mem_fullProjSet hℓn.le B e.1.1.2⟩⟩
          invFun := fun e ↦
            ⟨⟨(grassmannToShortcode hℓn.le B e.1.1.1.1 e.2.1,
               grassmannToShortcode hℓn.le B e.1.1.1.2 e.2.2),
              (grassmannToShortcode_adj_iff hℓn.le B e.2.1 e.2.2).mp e.1.1.2⟩, by
              have heq : (⟨(shortcodeToGrassmann hℓn.le B
                    (grassmannToShortcode hℓn.le B e.1.1.1.1 e.2.1),
                  shortcodeToGrassmann hℓn.le B
                    (grassmannToShortcode hℓn.le B e.1.1.1.2 e.2.2)),
                (shortcodeToGrassmann_adj_iff hℓn.le B _ _).mpr
                  ((grassmannToShortcode_adj_iff hℓn.le B e.2.1 e.2.2).mp e.1.1.2)⟩ :
                  DirectedEdge (grassmannGraph ℓ n)) = e.1.1 := by
                apply Subtype.ext
                exact Prod.ext
                  (shortcodeToGrassmann_grassmannToShortcode hℓn.le B e.2.1)
                  (shortcodeToGrassmann_grassmannToShortcode hℓn.le B e.2.2)
              rw [heq]
              exact e.1.2⟩
          left_inv := fun ⟨⟨⟨M₁, M₂⟩, h12⟩, hPe⟩ ↦ by
            apply Subtype.ext; apply Subtype.ext
            exact Prod.ext
              (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M₁)
              (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M₂)
          right_inv := fun ⟨⟨⟨⟨V₁, V₂⟩, h12⟩, hPe⟩, h1, h2⟩ ↦ by
            apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
            exact Prod.ext
              (shortcodeToGrassmann_grassmannToShortcode hℓn.le B h1)
              (shortcodeToGrassmann_grassmannToShortcode hℓn.le B h2) }
    simp_rw [hB_eq, Finset.card_filter]
    rw [Finset.sum_comm]
    have hE_const : ∀ e : {e : DirectedEdge (grassmannGraph ℓ n) // P e},
        (∑ B : BasisEquiv n,
          if e.1.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.1.2 ∈ fullProjSet hℓn.le B
          then 1 else 0) = c₂ := by
      intro e
      rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_basis_edge_mem_fullProj_const hℓn.le e.1 e₀
    simp_rw [hE_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  have htot_eq :
      c₂ * Nat.card (DirectedEdge (grassmannGraph ℓ n)) =
        Fintype.card (BasisEquiv n) * Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) := by
    have h1 : ∀ B : BasisEquiv n,
        Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) =
        (Finset.univ.filter fun e : DirectedEdge (grassmannGraph ℓ n) ↦
          e.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.2 ∈ fullProjSet hℓn.le B).card := by
      intro B
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr
        { toFun := fun e ↦
            ⟨⟨(shortcodeToGrassmann hℓn.le B e.1.1,
               shortcodeToGrassmann hℓn.le B e.1.2),
              (shortcodeToGrassmann_adj_iff hℓn.le B e.1.1 e.1.2).mpr e.2⟩,
             ⟨shortcodeToGrassmann_mem_fullProjSet hℓn.le B e.1.1,
              shortcodeToGrassmann_mem_fullProjSet hℓn.le B e.1.2⟩⟩
          invFun := fun e ↦
            ⟨(grassmannToShortcode hℓn.le B e.1.1.1 e.2.1,
              grassmannToShortcode hℓn.le B e.1.1.2 e.2.2),
             (grassmannToShortcode_adj_iff hℓn.le B e.2.1 e.2.2).mp e.1.2⟩
          left_inv := fun ⟨⟨M₁, M₂⟩, h12⟩ ↦ by
            apply Subtype.ext
            exact Prod.ext
              (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M₁)
              (grassmannToShortcode_shortcodeToGrassmann hℓn.le B M₂)
          right_inv := fun ⟨⟨⟨V₁, V₂⟩, h12⟩, h1, h2⟩ ↦ by
            apply Subtype.ext; apply Subtype.ext
            exact Prod.ext
              (shortcodeToGrassmann_grassmannToShortcode hℓn.le B h1)
              (shortcodeToGrassmann_grassmannToShortcode hℓn.le B h2) }
    calc c₂ * Nat.card (DirectedEdge (grassmannGraph ℓ n))
        = ∑ e : DirectedEdge (grassmannGraph ℓ n),
            (Finset.univ.filter fun B : BasisEquiv n ↦
              e.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.2 ∈ fullProjSet hℓn.le B).card := by
          have hconst : ∀ e : DirectedEdge (grassmannGraph ℓ n),
              (Finset.univ.filter fun B : BasisEquiv n ↦
                e.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.2 ∈ fullProjSet hℓn.le B).card = c₂ := by
            intro e
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
            exact card_basis_edge_mem_fullProj_const hℓn.le e e₀
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Nat.card_eq_fintype_card]
          ring
      _ = ∑ B : BasisEquiv n,
            (Finset.univ.filter fun e : DirectedEdge (grassmannGraph ℓ n) ↦
              e.1.1 ∈ fullProjSet hℓn.le B ∧ e.1.2 ∈ fullProjSet hℓn.le B).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
      _ = Fintype.card (BasisEquiv n) * Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) := by
          simp_rw [← h1, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hDEG_pos : (0 : ℝ) < (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ) := by
    have : Nonempty (DirectedEdge (grassmannGraph ℓ n)) := ⟨e₀⟩
    exact_mod_cast Nat.card_pos (α := DirectedEdge (grassmannGraph ℓ n))
  have hDES_pos : (0 : ℝ) < (Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) : ℝ) := by
    have : Nonempty (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) := ⟨⟨(M₀, M₁), hM₀₁⟩⟩
    exact_mod_cast Nat.card_pos (α := DirectedEdge (shortcodeGraph ℓ (n - ℓ)))
  have hP_mul : δ * (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ) ≤
      (Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // P e} : ℝ) :=
    (le_div_iff₀ hDEG_pos).mp hP
  have hsum_ge :
      ∑ _B : BasisEquiv n, δ * (Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) : ℝ) ≤
        ∑ B : BasisEquiv n, (goodB B : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_sum, hsum_good]
    have htot_real : (c₂ : ℝ) * (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ) =
        (Fintype.card (BasisEquiv n) : ℝ) *
          (Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) : ℝ) := by
      exact_mod_cast htot_eq
    have hc₂_nn : (0 : ℝ) ≤ (c₂ : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hP_mul hc₂_nn
    push_cast
    calc (Fintype.card (BasisEquiv n) : ℝ) *
          (δ * (Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) : ℝ))
        = δ * ((Fintype.card (BasisEquiv n) : ℝ) *
            (Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) : ℝ)) := by ring
      _ = δ * ((c₂ : ℝ) * (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ)) := by
            rw [← htot_real]
      _ = (c₂ : ℝ) * (δ * (Nat.card (DirectedEdge (grassmannGraph ℓ n)) : ℝ)) := by ring
      _ ≤ (c₂ : ℝ) * (Nat.card {e : DirectedEdge (grassmannGraph ℓ n) // P e} : ℝ) := hmul
  by_contra hnone
  push Not at hnone
  have hlt : ∀ B : BasisEquiv n,
      (goodB B : ℝ) < δ * (Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) : ℝ) := by
    intro B
    exact (div_lt_iff₀ hDES_pos).mp (hnone B)
  have hstrict : ∑ B : BasisEquiv n, (goodB B : ℝ) <
      ∑ _B : BasisEquiv n, δ * (Nat.card (DirectedEdge (shortcodeGraph ℓ (n - ℓ))) : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨B₀, Finset.mem_univ B₀⟩ fun B _ ↦ hlt B
  linarith

end Papers.lipics_itcs_2019_9
