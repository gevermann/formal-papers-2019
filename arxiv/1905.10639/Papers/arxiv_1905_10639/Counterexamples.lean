module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Karaçuha, "Covariant Differential
   Calculus Over Monoidal Hom-Hopf Algebras", arXiv:1905.10639v1,
   https://arxiv.org/abs/1905.10639. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidalHomHopf.YauTwist
public import Papers.arxiv_1905_10639.UniversalDCEnvelope
public import Papers.arxiv_1905_10639.QuantumHomLieAlgebra

/-!
# Joint Non-Vacuity Witnesses and Counterexamples

Concrete finite-dimensional witnesses over `ℚ` built from the Yau-twisted group Hopf algebras
`TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) permAut3` and
`TwistedGroupAlgebra ℚ (Equiv.Perm (Fin 3)) permAut3` (where `permAut3` is conjugation by the
3-cycle `(0 1 2)` in `S₃`) together with their universal Hom-differential calculus `UniversalDC`
and universal bicovariant Hom-FODCs `UniversalHopfFODC`:

1. **Joint non-vacuity (`joint_nonvacuity_bicovariant_quantumHomLie`,
   `nonvacuity_universalDC_witnessDual`)**: certifies that the standing hypotheses of Sections 2–5
   hold simultaneously on a genuinely non-associative, non-cocommutative monoidal Hom-Hopf algebra
   with bijective antipode, nontrivial universal Hom-differential calculus `HomDC`, bicovariant
   Hom-FODC, finite-dimensional quantum Hom-tangent space, nontrivial quantum Hom-Lie bracket, and
   non-flip Woronowicz braiding.
2. **Note 1 (`counterexample_comul_tangentFD_literal`)**: refutes the literal transposed index
   `γ^l_i` in the second term of the dual coproduct formula for `Δ(X_l)` in `H^∘` (eq. (4.17),
   `main.tex:620`, `arXiv:1905.10639v1`).
3. **Note 2 (`counterexample_adLeftCoact_literal_eq`,
   `counterexample_adLeftCoact_literal_lemma56`)**: refutes the literal equality between the two
   formulas for `Ad_L` in Lemma 5.5(2) (`main.tex:665`, `arXiv:1905.10639v1`) and shows that the
   literal first formula fails Lemma 5.6(2) (`main.tex:700`).
4. **Note 3 (`counterexample_theorem58_part3_literal`)**: refutes the literal quantum Hom-Jacobi
   identity of Theorem 5.8(3) (`main.tex:756`, `arXiv:1905.10639v1`), where `B^t(Y ⊗ Z)` is
   substituted in place of `B^t(Y ⊗ τ⁻¹(Z))`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1905_10639

open MonoidalHom
open scoped TensorProduct

/-! ### 1. Order-3 Yau-Twisted `S₃` Monoidal Hom-Hopf Algebra Witnesses -/

/-- The 3-cycle `(0 1 2)` in `Equiv.Perm (Fin 3)`. -/
def permCycle3 : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

/-- Order-3 inner automorphism of `Equiv.Perm (Fin 3)` given by conjugation by `permCycle3`. -/
def permAut3 : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) :=
  MulAut.conj permCycle3

/-- The 6-dimensional non-associative, non-cocommutative monoidal Hom-Hopf algebra
`(ℚ^{S₃}, permAut3)` over `ℚ`. -/
abbrev WitnessDualHopf : Type :=
  TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) permAut3

/-- Universal bicovariant Hom-FODC `Ω¹(WitnessDualHopf)` over `WitnessDualHopf`. -/
abbrev WitnessDualFODC : Type :=
  UniversalHopfFODC ℚ WitnessDualHopf

/-- The 6-dimensional non-associative Yau-twisted group algebra `(ℚ[S₃], permAut3)` over `ℚ`. -/
abbrev WitnessAlgHopf : Type :=
  TwistedGroupAlgebra ℚ (Equiv.Perm (Fin 3)) permAut3

/-- The index type `{g : Equiv.Perm (Fin 3) // g ≠ 1}` of non-identity permutations in `S₃`. -/
abbrev NonUnitPerm : Type :=
  {g : Equiv.Perm (Fin 3) // g ≠ 1}

private lemma permAut3_swap01 : permAut3 (Equiv.swap 0 1) = Equiv.swap 1 2 := by
  ext x; fin_cases x <;> decide

private lemma permAut3_swap12 : permAut3 (Equiv.swap 1 2) = Equiv.swap 0 2 := by
  ext x; fin_cases x <;> decide

private lemma permAut3_swap02 : permAut3 (Equiv.swap 0 2) = Equiv.swap 0 1 := by
  ext x; fin_cases x <;> decide

private lemma permAut3_symm_swap01 : permAut3.symm (Equiv.swap 0 1) = Equiv.swap 0 2 := by
  apply permAut3.injective; simp [permAut3_swap02]

private lemma permAut3_symm_swap12 : permAut3.symm (Equiv.swap 1 2) = Equiv.swap 0 1 := by
  apply permAut3.injective; simp [permAut3_swap01]

private lemma permAut3_symm_swap02 : permAut3.symm (Equiv.swap 0 2) = Equiv.swap 1 2 := by
  apply permAut3.injective; simp [permAut3_swap12]

private lemma swap01_ne_one : (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by decide
private lemma swap12_ne_one : (Equiv.swap (1 : Fin 3) 2) ≠ 1 := by decide
private lemma swap02_ne_one : (Equiv.swap (0 : Fin 3) 2) ≠ 1 := by decide

/-- Transposition `(0 1)` as an element of `NonUnitPerm`. -/
def s01 : NonUnitPerm := ⟨Equiv.swap 0 1, swap01_ne_one⟩

/-- Transposition `(1 2)` as an element of `NonUnitPerm`. -/
def s12 : NonUnitPerm := ⟨Equiv.swap 1 2, swap12_ne_one⟩

/-- Transposition `(0 2)` as an element of `NonUnitPerm`. -/
def s02 : NonUnitPerm := ⟨Equiv.swap 0 2, swap02_ne_one⟩

/-! ### 2. Evaluation Functionals and Explicit Dual Bases for `Ω¹(WitnessDualHopf)` -/

/-- Point evaluation functional `ev_g ∈ (WitnessDualHopf)'` sending `u ↦ funEquiv u g`. -/
noncomputable def evDual (g : Equiv.Perm (Fin 3)) : HomDual ℚ WitnessDualHopf :=
  ⟨(LinearMap.proj g).comp (TwistedGroupDual.funEquiv permAut3).toLinearMap⟩

@[simp] private lemma evDual_apply (g : Equiv.Perm (Fin 3)) (u : WitnessDualHopf) :
    evDual g u = TwistedGroupDual.funEquiv permAut3 u g := by
  rfl

private lemma evDual_one_apply (g : Equiv.Perm (Fin 3)) :
    evDual g (one (R := ℚ) (A := WitnessDualHopf)) = 1 := by
  rw [evDual_apply, TwistedGroupDual.funEquiv_one]

private lemma funEquiv_twistInv (u : WitnessDualHopf) (g : Equiv.Perm (Fin 3)) :
    TwistedGroupDual.funEquiv permAut3 (twistInv (R := ℚ) u) g =
      TwistedGroupDual.funEquiv permAut3 u (permAut3 g) := by
  have h := TwistedGroupDual.funEquiv_twist (R := ℚ) (φ := permAut3)
    (twistInv (R := ℚ) u) (permAut3 g)
  simpa only [twist_twistInv, MulEquiv.symm_apply_apply] using h.symm

private lemma delta_twist (g : Equiv.Perm (Fin 3)) :
    twist (R := ℚ) (TwistedGroupDual.delta (R := ℚ) permAut3 g) =
      TwistedGroupDual.delta (R := ℚ) permAut3 (permAut3 g) := by
  apply (TwistedGroupDual.funEquiv (R := ℚ) permAut3).injective
  ext x
  rw [TwistedGroupDual.funEquiv_twist, TwistedGroupDual.funEquiv_delta,
    TwistedGroupDual.funEquiv_delta, Pi.single_apply, Pi.single_apply]
  simp only [MulEquiv.symm_apply_eq]

private lemma delta_twistInv (g : Equiv.Perm (Fin 3)) :
    twistInv (R := ℚ) (TwistedGroupDual.delta (R := ℚ) permAut3 g) =
      TwistedGroupDual.delta (R := ℚ) permAut3 (permAut3.symm g) := by
  apply (twist (R := ℚ) (M := WitnessDualHopf)).injective
  rw [twist_twistInv, delta_twist, MulEquiv.apply_symm_apply]

private lemma evDual_hmul (a b : Equiv.Perm (Fin 3)) :
    hmul ℚ (evDual a) (evDual b) = evDual (permAut3 (a * b)) := by
  apply HomDual.ext; intro u
  rw [HomDual.hmul_apply, evDual_apply, map_mul permAut3]
  exact TwistedGroupDual.comul_eval (R := ℚ) (φ := permAut3) a b u

private lemma evDual_mem_finiteDual (g : Equiv.Perm (Fin 3)) :
    evDual g ∈ finiteDualSubmodule ℚ WitnessDualHopf := by
  rw [mem_finiteDualSubmodule, isFiniteDualPred_def]
  refine ⟨evDual (permAut3.symm g) ⊗ₜ[ℚ] evDual (permAut3.symm g), fun u v ↦ ?_⟩
  rw [dualTensorMap_tmul_apply, evDual_apply, evDual_apply, evDual_apply,
    TwistedGroupDual.funEquiv_hmul]

/-- Point evaluation `ev_g` viewed inside `FiniteDual ℚ WitnessDualHopf`. -/
noncomputable def evDualFD (g : Equiv.Perm (Fin 3)) : FiniteDual ℚ WitnessDualHopf :=
  ⟨evDual g, evDual_mem_finiteDual g⟩

@[simp] private lemma evDualFD_apply (g : Equiv.Perm (Fin 3)) (u : WitnessDualHopf) :
    evDualFD g u = TwistedGroupDual.funEquiv permAut3 u g := by
  rfl

private lemma evDualFD_one_eq : evDualFD 1 = (one (R := ℚ) : FiniteDual ℚ WitnessDualHopf) :=
  FiniteDual.ext fun u ↦ by rw [evDualFD_apply, FiniteDual.one_apply, TwistedGroupDual.counit_apply]

private lemma evDualFD_twist (g : Equiv.Perm (Fin 3)) :
    twist (R := ℚ) (evDualFD g) = evDualFD (permAut3 g) :=
  FiniteDual.ext fun u ↦ by
    rw [FiniteDual.twist_apply, evDualFD_apply, evDualFD_apply, funEquiv_twistInv]

private lemma evDualFD_twistInv (g : Equiv.Perm (Fin 3)) :
    twistInv (R := ℚ) (evDualFD g) = evDualFD (permAut3.symm g) :=
  FiniteDual.ext fun u ↦ by
    rw [FiniteDual.twistInv_apply, evDualFD_apply, evDualFD_apply, TwistedGroupDual.funEquiv_twist]

private lemma evDualFD_hmul (a b : Equiv.Perm (Fin 3)) :
    hmul ℚ (evDualFD a) (evDualFD b) = evDualFD (permAut3 (a * b)) := by
  apply FiniteDual.ext; intro u
  rw [FiniteDual.hmul_apply, show (evDualFD a).val = evDual a from rfl,
    show (evDualFD b).val = evDual b from rfl, evDual_hmul]
  rfl

private lemma evDualFD_antipode (g : Equiv.Perm (Fin 3)) :
    antipode (R := ℚ) (evDualFD g) = evDualFD g⁻¹ :=
  FiniteDual.ext fun u ↦ by
    rw [FiniteDual.antipode_apply, evDualFD_apply, evDualFD_apply,
      TwistedGroupDual.funEquiv_antipode]

private lemma evDualFD_comul (g : Equiv.Perm (Fin 3)) :
    comul (R := ℚ) (evDualFD g) = evDualFD (permAut3.symm g) ⊗ₜ[ℚ] evDualFD (permAut3.symm g) := by
  rw [FiniteDual.comul_eq_iff]
  intro u v
  rw [FiniteDual.tensorMap_tmul_apply, evDualFD_apply, evDualFD_apply, evDualFD_apply,
    TwistedGroupDual.funEquiv_hmul]

private lemma evDualFD_counit (g : Equiv.Perm (Fin 3)) :
    counit (R := ℚ) (evDualFD g) = 1 := by
  rw [FiniteDual.counit_apply, evDualFD_apply, TwistedGroupDual.funEquiv_one]

private lemma adRight_sub_right {H : Type*} [AddCommGroup H] [Module ℚ H]
    [MonoidalHomHopfAlgebra ℚ H] (x a b : H) :
    adRight ℚ x (a - b) = adRight ℚ x a - adRight ℚ x b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℚ b, adRight_add, adRight_smul, neg_one_smul, sub_eq_add_neg]

private lemma adRight_sub_left {H : Type*} [AddCommGroup H] [Module ℚ H]
    [MonoidalHomHopfAlgebra ℚ H] (a b h : H) :
    adRight ℚ (a - b) h = adRight ℚ a h - adRight ℚ b h := by
  rw [sub_eq_add_neg, ← neg_one_smul ℚ b, add_adRight, smul_adRight, neg_one_smul, sub_eq_add_neg]

private lemma evDualFD_adRight (a b : Equiv.Perm (Fin 3)) :
    adRight ℚ (evDualFD a) (evDualFD b) = evDualFD (permAut3 (b⁻¹ * a * b)) := by
  rw [adRight_def, evDualFD_comul, adRightStep_tmul, evDualFD_antipode, evDualFD_twistInv,
    evDualFD_twist, evDualFD_hmul, evDualFD_hmul]
  congr 1
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, mul_assoc]

private lemma associatedRightHomIdeal_witnessDual_eq_bot :
    associatedRightHomIdeal ℚ WitnessDualHopf WitnessDualFODC = ⊥ := by
  ext h
  rw [Submodule.mem_bot, mem_associatedRightHomIdeal_iff]
  refine ⟨fun ⟨hker, hω⟩ ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hω' : omegaVal ℚ WitnessDualHopf WitnessDualFODC h = 0 := by
    rw [← coe_omega, hω, ZeroMemClass.coe_zero]
  rw [omegaVal_universalHopfFODC] at hω'
  have hten := congrArg (UniversalHopfFODC.toTensor ℚ WitnessDualHopf) hω'
  rw [UniversalHopfFODC.toTensor_univOmega, map_zero] at hten
  have h1 : bar ℚ (twistInv (R := ℚ) h) = twistInv (R := ℚ) h :=
    bar_eq_self_of_counit_eq_zero (by rw [counit_twistInv_apply]; exact hker)
  rw [h1] at hten
  have hmap := congrArg ((TensorProduct.lid ℚ WitnessDualHopf).toLinearMap.comp
    (TensorProduct.map (counit (R := ℚ) (C := WitnessDualHopf)) LinearMap.id)) hten
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, counit_one_apply,
    LinearMap.id_apply, TensorProduct.lid_tmul, one_smul, map_zero] at hmap
  exact (twistInv (R := ℚ) (M := WitnessDualHopf)).injective (by rw [hmap, map_zero])

/-- Tangent vector `X_g = ev_g - ev_1 ∈ 𝒯_{Ω¹(WitnessDualHopf)}` for `g ∈ S₃ \ {1}`. -/
noncomputable def witnessTangent (g : NonUnitPerm) :
    quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC :=
  ⟨evDual g.1 - evDual 1, by
    rw [mem_quantumHomTangentSpace_iff, associatedRightHomIdeal_witnessDual_eq_bot]
    refine ⟨?_, fun h hh ↦ ?_⟩
    · rw [HomDual.sub_apply, evDual_one_apply, evDual_one_apply, sub_self]
    · rw [Submodule.mem_bot] at hh; rw [hh, map_zero]⟩

@[simp] private lemma witnessTangent_apply (g : NonUnitPerm) (u : WitnessDualHopf) :
    (witnessTangent g).1 u =
      TwistedGroupDual.funEquiv permAut3 u g.1 - TwistedGroupDual.funEquiv permAut3 u 1 := by
  rfl

private lemma witnessTangent_delta (g h : NonUnitPerm) :
    (witnessTangent g).1 (TwistedGroupDual.delta (R := ℚ) permAut3 h.1) =
      if g = h then 1 else 0 := by
  rw [witnessTangent_apply, TwistedGroupDual.funEquiv_delta, Pi.single_apply, Pi.single_apply]
  have h1 : (1 : Equiv.Perm (Fin 3)) ≠ h.1 := h.2.symm
  by_cases hgh : g = h
  · subst hgh; simp [h1]
  · have hne : g.1 ≠ h.1 := fun heq ↦ hgh (Subtype.ext heq)
    simp [hgh, hne, h1]

/-- Left-coinvariant 1-form `ω_g = ω(δ_{φ₃ g}) ∈ ^{coH} Ω¹(WitnessDualHopf)` for `g ∈ S₃ \ {1}`. -/
noncomputable def witnessCoinv (g : NonUnitPerm) :
    leftCoinvariants ℚ WitnessDualHopf WitnessDualFODC :=
  omega ℚ WitnessDualHopf WitnessDualFODC
    (TwistedGroupDual.delta (R := ℚ) permAut3 (permAut3 g.1))

private lemma witness_pairing (g h : NonUnitPerm) :
    tangentPairing ℚ WitnessDualHopf WitnessDualFODC (witnessTangent g)
      (witnessCoinv h : WitnessDualFODC) = if g = h then 1 else 0 := by
  rw [witnessCoinv, coe_omega, tangentPairing_omegaVal, delta_twistInv,
    MulEquiv.symm_apply_apply, witnessTangent_delta]

private lemma witnessDualHopf_sum_delta (u : WitnessDualHopf) :
    u = ∑ g : Equiv.Perm (Fin 3),
      TwistedGroupDual.funEquiv permAut3 u g • TwistedGroupDual.delta (R := ℚ) permAut3 g := by
  apply (TwistedGroupDual.funEquiv (R := ℚ) permAut3).injective
  ext x
  simp only [map_sum, map_smul, TwistedGroupDual.funEquiv_delta, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Explicit `ℚ`-basis `{X_g | g ∈ S₃ \ {1}}` of `𝒯_{Ω¹(WitnessDualHopf)}`. -/
noncomputable def witnessTangentBasis :
    Module.Basis NonUnitPerm ℚ (quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC) :=
  Module.Basis.mk
    (v := witnessTangent)
    (by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have hev := congrArg
        (fun X : quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC ↦
          X.1 (TwistedGroupDual.delta (R := ℚ) permAut3 i.1)) hc
      simp only [Submodule.coe_sum, SetLike.val_smul, HomDual.sum_apply, HomDual.smul_apply,
        ZeroMemClass.coe_zero, HomDual.zero_apply, witnessTangent_delta,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi, ↓reduceIte] at hev
      exact hev)
    (by
      rintro X -
      have hX : X = ∑ g : NonUnitPerm,
          X.1 (TwistedGroupDual.delta (R := ℚ) permAut3 g.1) • witnessTangent g := by
        apply Subtype.ext; apply HomDual.ext; intro u
        have hu := witnessDualHopf_sum_delta u
        conv_lhs => rw [hu]
        have hone : X.1 (TwistedGroupDual.delta (R := ℚ) permAut3 1) =
            -(∑ g : NonUnitPerm, X.1 (TwistedGroupDual.delta (R := ℚ) permAut3 g.1)) := by
          have h1 : (one (R := ℚ) (A := WitnessDualHopf)) =
              ∑ g : Equiv.Perm (Fin 3), TwistedGroupDual.delta (R := ℚ) permAut3 g := by
            conv_lhs => rw [witnessDualHopf_sum_delta (one (R := ℚ) (A := WitnessDualHopf))]
            refine Finset.sum_congr rfl fun g _ ↦ by rw [TwistedGroupDual.funEquiv_one, one_smul]
          have h0 : X.1 (one (R := ℚ) (A := WitnessDualHopf)) = 0 :=
            quantumHomTangentSpace_one X
          rw [h1, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))]
            at h0
          have herase :
              ∑ g ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 3)),
                X.1 (TwistedGroupDual.delta (R := ℚ) permAut3 g) =
              ∑ g : NonUnitPerm, X.1 (TwistedGroupDual.delta (R := ℚ) permAut3 g.1) := by
            refine Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_erase.mp hg).1⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [herase] at h0
          exact eq_neg_of_add_eq_zero_left h0
        simp only [map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul, HomDual.sum_apply,
          HomDual.smul_apply, witnessTangent_apply, smul_eq_mul, mul_sub]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin 3))), hone,
          Finset.sum_sub_distrib, ← Finset.sum_mul]
        have herase2 :
            ∑ g ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 3)),
              TwistedGroupDual.funEquiv permAut3 u g *
                X.1 (TwistedGroupDual.delta (R := ℚ) permAut3 g) =
            ∑ g : NonUnitPerm,
              X.1 (TwistedGroupDual.delta (R := ℚ) permAut3 g.1) *
                TwistedGroupDual.funEquiv permAut3 u g.1 := by
          refine Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_erase.mp hg).1⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ ↦ mul_comm _ _)
        rw [herase2]
        ring
      rw [hX]
      exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩))

@[simp] private lemma witnessTangentBasis_apply (g : NonUnitPerm) :
    witnessTangentBasis g = witnessTangent g := by
  rw [witnessTangentBasis, Module.Basis.coe_mk]

/-- Finite-dimensionality of `𝒯_{Ω¹(WitnessDualHopf)}`. -/
instance instFiniteWitnessTangentSpace :
    Module.Finite ℚ (quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC) :=
  Module.Finite.of_basis witnessTangentBasis

/-- Explicit dual `ℚ`-basis `{ω_g | g ∈ S₃ \ {1}}` of `^{coH} Ω¹(WitnessDualHopf)`. -/
noncomputable def witnessCoinvBasis :
    Module.Basis NonUnitPerm ℚ (leftCoinvariants ℚ WitnessDualHopf WitnessDualFODC) :=
  Module.Basis.mk
    (v := witnessCoinv)
    (by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have hpair := congrArg
        (fun u : leftCoinvariants ℚ WitnessDualHopf WitnessDualFODC ↦
          tangentPairing ℚ WitnessDualHopf WitnessDualFODC (witnessTangent i) (u : WitnessDualFODC))
        hc
      simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, ZeroMemClass.coe_zero,
        map_zero, witness_pairing, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, hi, ↓reduceIte] at hpair
      exact hpair)
    (by
      rintro u -
      have hu : u = ∑ g : NonUnitPerm,
          tangentPairing ℚ WitnessDualHopf WitnessDualFODC (witnessTangent g)
            (u : WitnessDualFODC) • witnessCoinv g := by
        apply sub_eq_zero.mp
        apply tangentPairing_left_nondegenerate (K := ℚ) (H := WitnessDualHopf)
          (Γ := WitnessDualFODC)
        intro X
        rw [← witnessTangentBasis.sum_repr X]
        simp only [Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul, map_sub, map_sum,
          map_smul, LinearMap.sum_apply, LinearMap.smul_apply, witnessTangentBasis_apply,
          witness_pairing, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [sub_eq_zero]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hu]
      exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩))

@[simp] private lemma witnessCoinvBasis_apply (g : NonUnitPerm) :
    witnessCoinvBasis g = witnessCoinv g := by
  rw [witnessCoinvBasis, Module.Basis.coe_mk]

/-- Dual pairing orthogonality `<X_i, ω_j> = δ_{ij}` for `witnessTangentBasis` and
`witnessCoinvBasis`. -/
theorem witness_dual_pairing (i j : NonUnitPerm) :
    tangentPairing ℚ WitnessDualHopf WitnessDualFODC (witnessTangentBasis i)
      (witnessCoinvBasis j : WitnessDualFODC) = if i = j then 1 else 0 := by
  simp [witness_pairing]

private lemma witnessCoinv_twist (g : NonUnitPerm) :
    twist (R := ℚ) (witnessCoinv g) = witnessCoinv ⟨permAut3 g.1, by
      intro h; exact g.2 (permAut3.injective (by rw [h, map_one]))⟩ := by
  rw [witnessCoinv, witnessCoinv, ← omega_twist, delta_twist]

private lemma witness_twistMat (i j : NonUnitPerm) :
    twistMat witnessCoinvBasis i j = if permAut3 i.1 = j.1 then 1 else 0 := by
  rw [twistMat_apply, witnessCoinvBasis_apply, witnessCoinv_twist]
  let i' : NonUnitPerm := ⟨permAut3 i.1, fun h ↦ i.2 (permAut3.injective (by rw [h, map_one]))⟩
  rw [← witnessCoinvBasis_apply i', witnessCoinvBasis.repr_self, Finsupp.single_apply]
  by_cases h : i' = j
  · subst h; simp [i']
  · have hne : permAut3 i.1 ≠ j.1 := fun heq ↦ h (Subtype.ext heq)
    simp [h, hne]

/-! ### 3. Explicit Quantum Hom-Lie Bracket and Transpose Braiding on `WitnessDualFODC` -/

private lemma tangentToFiniteDual_witnessTangent (g : NonUnitPerm) :
    tangentToFiniteDual ℚ WitnessDualHopf WitnessDualFODC (witnessTangent g) =
      evDualFD g.1 - evDualFD 1 := by
  apply FiniteDual.ext; intro u
  rw [tangentToFiniteDual_apply, FiniteDual.sub_apply]
  rfl

private lemma witnessTangent_twist (g : NonUnitPerm) :
    twist (R := ℚ) (witnessTangent g) =
      witnessTangent ⟨permAut3 g.1, fun h ↦ g.2 (permAut3.injective (by rw [h, map_one]))⟩ := by
  apply Subtype.ext; apply HomDual.ext; intro u
  rw [twist_quantumHomTangentSpace_apply, witnessTangent_apply, witnessTangent_apply,
    funEquiv_twistInv, funEquiv_twistInv]
  simp only [map_one]

private lemma witnessTangent_twistInv (g : NonUnitPerm) :
    twistInv (R := ℚ) (witnessTangent g) =
      witnessTangent ⟨permAut3.symm g.1, fun h ↦
        g.2 (permAut3.symm.injective (by rw [h, map_one]))⟩ := by
  apply (twist (R := ℚ)).injective
  rw [twist_twistInv, witnessTangent_twist]
  congr 1; apply Subtype.ext; exact (permAut3.apply_symm_apply g.1).symm

private lemma witness_homLieBracket_in_FD (a b : NonUnitPerm) :
    tangentToFiniteDual ℚ WitnessDualHopf WitnessDualFODC
        (homLieBracket ℚ WitnessDualHopf WitnessDualFODC (witnessTangent a) (witnessTangent b)) =
      evDualFD (permAut3 (b.1⁻¹ * a.1 * b.1)) - evDualFD (permAut3 a.1) := by
  rw [homLieBracket_eq_adRight, tangentToFiniteDual_witnessTangent,
    tangentToFiniteDual_witnessTangent, adRight_sub_right, adRight_sub_left, adRight_sub_left,
    evDualFD_adRight, evDualFD_adRight, evDualFD_adRight, evDualFD_adRight]
  simp only [inv_one, one_mul, mul_one, inv_mul_cancel, map_one]
  abel

private lemma tensor_tangentToFiniteDual_injective :
    Function.Injective
      (TensorProduct.map
        (tangentToFiniteDual ℚ WitnessDualHopf WitnessDualFODC)
        (tangentToFiniteDual ℚ WitnessDualHopf WitnessDualFODC)) := by
  intro z₁ z₂ h
  apply (coinvPairFormEquiv ℚ WitnessDualHopf WitnessDualFODC).injective
  apply LinearMap.ext; intro uv
  rw [coinvPairFormEquiv_apply, coinvPairFormEquiv_apply]
  have heq_map (z : quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC ⊗[ℚ]
      quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC) (i j : NonUnitPerm) :
      coinvPairForm ℚ WitnessDualHopf WitnessDualFODC z
          (witnessCoinv i ⊗ₜ[ℚ] witnessCoinv j) =
        FiniteDual.tensorMap ℚ WitnessDualHopf
          ((TensorProduct.map
            (tangentToFiniteDual ℚ WitnessDualHopf WitnessDualFODC)
            (tangentToFiniteDual ℚ WitnessDualHopf WitnessDualFODC)) z)
          (TwistedGroupDual.delta (R := ℚ) permAut3 i.1 ⊗ₜ[ℚ]
            TwistedGroupDual.delta (R := ℚ) permAut3 j.1) := by
    induction z using TensorProduct.inductionOn with
    | tmul X Y =>
      simp only [coinvPairForm_tmul, witnessCoinv, coe_omega, tangentPairing_omegaVal,
        delta_twistInv, MulEquiv.symm_apply_apply, TensorProduct.map_tmul,
        FiniteDual.tensorMap_tmul_apply, tangentToFiniteDual_apply]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, HomDual.add_apply, hx, hy]
  induction uv using TensorProduct.inductionOn with
  | tmul u v =>
    rw [← witnessCoinvBasis.sum_repr u, ← witnessCoinvBasis.sum_repr v]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_sum, map_smul, witnessCoinvBasis_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [heq_map z₁ j i, heq_map z₂ j i, h]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma witness_transposeBraiding (a b : NonUnitPerm) :
    transposeBraiding ℚ WitnessDualHopf WitnessDualFODC
        (witnessTangent a ⊗ₜ[ℚ] witnessTangent b) =
      witnessTangent b ⊗ₜ[ℚ] witnessTangent ⟨b.1⁻¹ * a.1 * b.1, by
        intro h
        have h1 : a.1 = 1 := by
          have := congrArg (fun x ↦ b.1 * x * b.1⁻¹) h
          simpa [mul_assoc] using this
        exact a.2 h1⟩ := by
  apply tensor_tangentToFiniteDual_injective
  rw [transposeBraiding_in_finiteDual, TensorProduct.map_tmul,
    tangentToFiniteDual_witnessTangent, tangentToFiniteDual_witnessTangent,
    tangentToFiniteDual_witnessTangent, map_sub (comul (R := ℚ)), evDualFD_comul, evDualFD_comul]
  simp only [map_sub, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.sub_apply, TensorProduct.mk_apply, adRightMap_tmul, barLinearMap_apply,
    evDualFD_twist, evDualFD_twistInv, MulEquiv.apply_symm_apply, map_one, bar_def,
    evDualFD_counit, one_smul, sub_self, TensorProduct.zero_tmul, sub_zero,
    ← evDualFD_one_eq, evDualFD_adRight, mul_one, inv_mul_cancel, map_mul, map_inv]

/-! ### 4. Joint Non-Vacuity Theorem -/

/-- Joint non-vacuity of the main theorems of Sections 2–5: `WitnessDualHopf` and its universal
bicovariant Hom-FODC `WitnessDualFODC` form a genuinely non-associative, non-cocommutative
monoidal Hom-Hopf algebra over `ℚ` with bijective antipode, bicovariant Hom-FODC,
finite-dimensional quantum Hom-tangent space, nonzero quantum Hom-Lie bracket, and non-flip
Woronowicz braiding `B^t`. -/
theorem joint_nonvacuity_bicovariant_quantumHomLie :
    (∃ a b c : WitnessDualHopf, hmul ℚ (hmul ℚ a b) c ≠ hmul ℚ a (hmul ℚ b c)) ∧
    (∃ x : WitnessDualHopf,
      comul (R := ℚ) x ≠
        (TensorProduct.comm ℚ WitnessDualHopf WitnessDualHopf) (comul (R := ℚ) x)) ∧
    Function.Bijective (antipode (R := ℚ) (H := WitnessDualHopf)) ∧
    Module.Finite ℚ (quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC) ∧
    (∃ X Y : quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC,
      homLieBracket ℚ WitnessDualHopf WitnessDualFODC X Y ≠ 0) ∧
    (transposeBraiding ℚ WitnessDualHopf WitnessDualFODC ≠
      (TensorProduct.comm ℚ (quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC)
        (quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC)).toLinearMap) := by
  refine ⟨?_, ?_, TwistedGroupDual.antipode_bijective permAut3, inferInstance, ?_, ?_⟩
  · -- Non-associativity: (δ_{s01} * 1) * 1 ≠ δ_{s01} * (1 * 1)
    refine ⟨TwistedGroupDual.delta (R := ℚ) permAut3 (Equiv.swap 0 1),
      one (R := ℚ) (A := WitnessDualHopf), one (R := ℚ) (A := WitnessDualHopf), fun heq ↦ ?_⟩
    have h0 := congrArg (fun u : WitnessDualHopf ↦
      TwistedGroupDual.funEquiv permAut3 u (Equiv.swap 0 2)) heq
    simp only [TwistedGroupDual.funEquiv_hmul, TwistedGroupDual.funEquiv_one, mul_one,
      TwistedGroupDual.funEquiv_delta, permAut3_symm_swap02, permAut3_symm_swap12,
      Pi.single_apply] at h0
    have hne2 : (Equiv.swap (1 : Fin 3) 2) ≠ Equiv.swap 0 1 := by decide
    simp [hne2] at h0
  · -- Non-cocommutativity at δ_{φ₃(s01 * s12)}
    refine ⟨TwistedGroupDual.delta (R := ℚ) permAut3 (permAut3 (Equiv.swap 0 1 * Equiv.swap 1 2)),
      fun heq ↦ ?_⟩
    have h0 := congrArg
      ((TensorProduct.lid ℚ ℚ).toLinearMap.comp
        (TensorProduct.map
          ((LinearMap.proj (Equiv.swap (0 : Fin 3) 1)).comp
            (TwistedGroupDual.funEquiv permAut3).toLinearMap)
          ((LinearMap.proj (Equiv.swap (1 : Fin 3) 2)).comp
            (TwistedGroupDual.funEquiv permAut3).toLinearMap)))
      heq
    have hcomm (w : WitnessDualHopf ⊗[ℚ] WitnessDualHopf) :
        (TensorProduct.lid ℚ ℚ).toLinearMap
            ((TensorProduct.map
              ((LinearMap.proj (Equiv.swap (0 : Fin 3) 1)).comp
                (TwistedGroupDual.funEquiv permAut3).toLinearMap)
              ((LinearMap.proj (Equiv.swap (1 : Fin 3) 2)).comp
                (TwistedGroupDual.funEquiv permAut3).toLinearMap))
              ((TensorProduct.comm ℚ WitnessDualHopf WitnessDualHopf) w)) =
          (TensorProduct.lid ℚ ℚ).toLinearMap
            ((TensorProduct.map
              ((LinearMap.proj (Equiv.swap (1 : Fin 3) 2)).comp
                (TwistedGroupDual.funEquiv permAut3).toLinearMap)
              ((LinearMap.proj (Equiv.swap (0 : Fin 3) 1)).comp
                (TwistedGroupDual.funEquiv permAut3).toLinearMap)) w) := by
      induction w using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearMap.proj_apply, TensorProduct.lid_tmul, smul_eq_mul, mul_comm]
      | add _ _ hx hy => simp only [map_add, hx, hy]
    simp only [LinearMap.comp_apply] at h0
    rw [hcomm, TwistedGroupDual.comul_eval, TwistedGroupDual.comul_eval,
      TwistedGroupDual.funEquiv_delta, Pi.single_apply, Pi.single_apply,
      ← map_mul permAut3, ← map_mul permAut3] at h0
    have hne : permAut3 (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) ≠
        permAut3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) := by
      intro h
      have := permAut3.injective h
      revert this; decide
    simp only [↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at h0
    exact one_ne_zero h0
  · -- Nonzero bracket: [X_{s01}, X_{s12}] ≠ 0
    refine ⟨witnessTangent s01, witnessTangent s12, fun h0 ↦ ?_⟩
    have hfd := congrArg (tangentToFiniteDual ℚ WitnessDualHopf WitnessDualFODC) h0
    rw [witness_homLieBracket_in_FD, map_zero] at hfd
    have hev := congrArg
      (fun f : FiniteDual ℚ WitnessDualHopf ↦
        f (TwistedGroupDual.delta (R := ℚ) permAut3 (Equiv.swap 0 1))) hfd
    have hconj : (s12.1⁻¹ * s01.1 * s12.1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 2 := by
      ext x; fin_cases x <;> decide
    rw [FiniteDual.sub_apply, evDualFD_apply, evDualFD_apply, FiniteDual.zero_apply,
      hconj, permAut3_swap02, show s01.1 = Equiv.swap 0 1 from rfl, permAut3_swap01,
      TwistedGroupDual.funEquiv_delta, Pi.single_apply, Pi.single_apply] at hev
    have hne : (Equiv.swap (1 : Fin 3) 2) ≠ Equiv.swap 0 1 := by decide
    simp [hne] at hev
  · -- Non-flip transpose braiding: B^t(X_{s01} ⊗ X_{s12}) = X_{s12} ⊗ X_{s02} ≠ X_{s12} ⊗ X_{s01}
    intro hflip
    have h1 := congrArg (fun T ↦ T (witnessTangent s01 ⊗ₜ[ℚ] witnessTangent s12)) hflip
    rw [witness_transposeBraiding] at h1
    simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul] at h1
    have hconj : (s12.1⁻¹ * s01.1 * s12.1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 2 := by
      ext x; fin_cases x <;> decide
    have hpair := congrArg
      (fun z ↦ coinvPairForm ℚ WitnessDualHopf WitnessDualFODC z
        (witnessCoinv s12 ⊗ₜ[ℚ] witnessCoinv s01)) h1
    simp only [coinvPairForm_tmul, witness_pairing] at hpair
    have hne : (⟨s12.1⁻¹ * s01.1 * s12.1, by rw [hconj]; decide⟩ : NonUnitPerm) ≠ s01 := by
      intro heq
      have hval : s12.1⁻¹ * s01.1 * s12.1 = s01.1 := congrArg Subtype.val heq
      rw [hconj] at hval
      revert hval; decide
    simp [hne] at hpair

/-- Non-vacuity witness for `HomDC` and the universal Hom-differential calculus `UniversalDC`
on the genuinely non-associative monoidal Hom-algebra `WitnessDualHopf`: the universal exterior
differential `d(δ₁)` is nonzero in degree 1 while `d(d(δ₁)) = 0`. -/
theorem nonvacuity_universalDC_witnessDual :
    let D := instHomDCUniversalDC ℚ WitnessDualHopf
    D.extDiff (D.ι₀ (TwistedGroupDual.delta (R := ℚ) permAut3 1)) ≠ 0 ∧
      D.extDiff (D.extDiff (D.ι₀ (TwistedGroupDual.delta (R := ℚ) permAut3 1))) = 0 := by
  dsimp only
  refine ⟨fun h0 ↦ ?_, (instHomDCUniversalDC ℚ WitnessDualHopf).extDiff_apply_extDiff _⟩
  rw [instHomDCUniversalDC_extDiff, instHomDCUniversalDC_ι₀, universalι₀_apply,
    universalDiff_lof, diffDeg_zero, delta_twistInv, map_one] at h0
  have h1 : omegaSucc ℚ WitnessDualHopf 0
      (one (R := ℚ) (A := WitnessDualHopf) ⊗ₜ[ℚ]
        barZero ℚ WitnessDualHopf
          (augMk ℚ WitnessDualHopf (TwistedGroupDual.delta (R := ℚ) permAut3 1))) = 0 := by
    have hev := congrArg (fun x : UniversalDC ℚ WitnessDualHopf ↦ x 1) h0
    simpa [DirectSum.lof_eq_of] using hev
  have h2 := congrArg
    (fun z ↦ (TensorProduct.lid ℚ ℚ).toLinearMap
      ((TensorProduct.map (evDual (Equiv.swap 0 1)).toLinearMap (evDual 1).toLinearMap)
        (TensorSquareBimodule.toTensor ℚ WitnessDualHopf
          (UniversalFODC.val ℚ WitnessDualHopf (omegaOneFODCEquiv ℚ WitnessDualHopf z))))) h1
  rw [omegaOneFODCEquiv_tmul, one_hsmulLeft, ← diff_twist_apply,
    UniversalFODC.val_diff, toTensor_univDiff₀, twistInv_twist, map_sub, map_sub,
    TensorProduct.map_tmul, TensorProduct.map_tmul, map_zero, map_zero, map_zero, map_zero,
    map_zero] at h2
  simp only [LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul] at h2
  change evDual (Equiv.swap 0 1) (one (R := ℚ) (A := WitnessDualHopf)) *
      evDual 1 (TwistedGroupDual.delta (R := ℚ) permAut3 1) -
    evDual (Equiv.swap 0 1) (TwistedGroupDual.delta (R := ℚ) permAut3 1) *
      evDual 1 (one (R := ℚ) (A := WitnessDualHopf)) = 0 at h2
  simp only [evDual_apply, TwistedGroupDual.funEquiv_one, TwistedGroupDual.funEquiv_delta,
    Pi.single_apply] at h2
  simp at h2

/-! ### 5. Note 1 Counterexample: Dual Coproduct Eq. (4.17) (`main.tex:620`) -/

/-- Counterexample to the literal transposed-index second term `ε ⊗ ∑_i γ^l_i X_i` in the dual
coproduct equation `Δ(X_l) = ∑_j X_j ⊗ (∑_k γ^k_l f̄^j_k) + ε ⊗ (∑_i γ^l_i X_i)` at
`main.tex:620` (`arXiv:1905.10639v1`). On `WitnessDualHopf` and
`WitnessDualFODC` at `l = s12`, the true coefficient `γ^i_{s12}` selects `X_{s01}`, whereas the
transposed coefficient `γ^{s12}_i` selects `X_{s02}`. -/
theorem counterexample_comul_tangentFD_literal :
    comul (R := ℚ)
        (tangentFD witnessTangentBasis witnessCoinvBasis witness_dual_pairing s12) ≠
      ∑ j : NonUnitPerm,
          tangentFD witnessTangentBasis witnessCoinvBasis witness_dual_pairing j ⊗ₜ[ℚ]
            (∑ k : NonUnitPerm,
              twistMat witnessCoinvBasis k s12 • barStructFuncFD witnessCoinvBasis j k) +
        (one (R := ℚ) : FiniteDual ℚ WitnessDualHopf) ⊗ₜ[ℚ]
          (∑ i : NonUnitPerm,
            twistMat witnessCoinvBasis s12 i •
              tangentFD witnessTangentBasis witnessCoinvBasis witness_dual_pairing i) := by
  intro heq
  rw [comul_tangentFD] at heq
  have hcancel := add_left_cancel heq
  have heval := congrArg
    (fun w ↦ FiniteDual.tensorMap ℚ WitnessDualHopf w
      (one (R := ℚ) (A := WitnessDualHopf) ⊗ₜ[ℚ]
        TwistedGroupDual.delta (R := ℚ) permAut3 (Equiv.swap 0 1)))
    hcancel
  simp only [FiniteDual.tensorMap_tmul_apply, FiniteDual.one_apply, counit_one_apply, one_mul,
    FiniteDual.sum_apply, FiniteDual.smul_apply, tangentFD_apply, witnessTangentBasis_apply,
    witness_twistMat, ite_mul, zero_mul] at heval
  have hL :
      ∑ i : NonUnitPerm,
        (if permAut3 i.1 = s12.1 then
          (witnessTangent i).1 (TwistedGroupDual.delta (R := ℚ) permAut3 (Equiv.swap 0 1))
        else 0) = 1 := by
    rw [Finset.sum_eq_single s01]
    · have hcond : permAut3 s01.1 = s12.1 := permAut3_swap01
      simp only [hcond, ↓reduceIte]
      change (witnessTangent s01).1 (TwistedGroupDual.delta (R := ℚ) permAut3 s01.1) = 1
      rw [witnessTangent_delta]; simp
    · intro i _ hi
      have hne : permAut3 i.1 ≠ s12.1 := fun h ↦
        hi (Subtype.ext (permAut3.injective (h.trans permAut3_swap01.symm)))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ s01) h
  have hR :
      ∑ i : NonUnitPerm,
        (if permAut3 s12.1 = i.1 then
          (witnessTangent i).1 (TwistedGroupDual.delta (R := ℚ) permAut3 (Equiv.swap 0 1))
        else 0) = 0 := by
    rw [Finset.sum_eq_single s02]
    · have hcond : permAut3 s12.1 = s02.1 := permAut3_swap12
      simp only [hcond, ↓reduceIte]
      have hne : s02 ≠ s01 := fun h ↦ by
        have := congrArg Subtype.val h; revert this; decide
      change (witnessTangent s02).1 (TwistedGroupDual.delta (R := ℚ) permAut3 s01.1) = 0
      rw [witnessTangent_delta]; simp [hne]
    · intro i _ hi
      have hne : permAut3 s12.1 ≠ i.1 := fun h ↦
        hi (Subtype.ext (permAut3_swap12.symm.trans h).symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ s02) h
  rw [hL, hR] at heval
  exact one_ne_zero heval

/-! ### 6. Note 2 Counterexample: Lemma 5.5(2) (`main.tex:665`) and Lemma 5.6(2) -/

/-- Literal first expression for `Ad_L` in Lemma 5.5(2) (`main.tex:665`):
`h ↦ α(h₁₁) S(α⁻¹(h₂)) ⊗ α(h₁₂)`. -/
def adLeftCoactLiteral (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : H →ₗ[R] H ⊗[R] H :=
  ((adLeftFromThree R H).comp
    (TensorProduct.map (TensorProduct.map (twist (R := R) (M := H)).toLinearMap LinearMap.id)
      LinearMap.id)).comp
    ((TensorProduct.map (comul (R := R) (C := H)) (twistInv (R := R) (M := H)).toLinearMap).comp
      (comul (R := R) (C := H)))

/-- Literal second expression for `Ad_L` in Lemma 5.5(2) (`main.tex:665`):
`h ↦ α⁻¹(h₁) S(h₂₂) ⊗ α(h₂₁)`. -/
def adLeftCoactSecond (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    [MonoidalHomHopfAlgebra R H] : H →ₗ[R] H ⊗[R] H :=
  ((adLeftFromThree R H).comp (TensorProduct.assoc R H H H).symm.toLinearMap).comp
    ((TensorProduct.map (twistInv (R := R) (M := H)).toLinearMap (comul (R := R) (C := H))).comp
      (comul (R := R) (C := H)))

private lemma twistedGroupAlgebra_comul_single (g : Equiv.Perm (Fin 3)) :
    comul (R := ℚ) (TwistedGroupAlgebra.single (R := ℚ) permAut3 g 1) =
      TwistedGroupAlgebra.single (R := ℚ) permAut3 (permAut3.symm g) 1 ⊗ₜ[ℚ]
        TwistedGroupAlgebra.single (R := ℚ) permAut3 (permAut3.symm g) 1 := by
  change comul (R := ℚ) (YauTwist.of (MonoidAlgebra.single g (1 : ℚ)) : WitnessAlgHopf) = _
  rw [YauTwist.comul_of, MonoidAlgebra.comul_single, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidAlgebra.lsingle_apply,
    YauTwist.linearEquiv_symm_apply]
  have hsymm :
      (TwistedGroupAlgebra.bialgEquivOfMulEquiv ℚ permAut3).symm.toLinearMap
          (MonoidAlgebra.single g (1 : ℚ)) =
        MonoidAlgebra.single (permAut3.symm g) (1 : ℚ) :=
    TwistedGroupAlgebra.bialgEquivOfMulEquiv_symm_single ℚ permAut3 g (1 : ℚ)
  rw [hsymm]
  rfl

private lemma adLeftCoactLiteral_single (g : Equiv.Perm (Fin 3)) :
    adLeftCoactLiteral ℚ WitnessAlgHopf
        (TwistedGroupAlgebra.single (R := ℚ) permAut3 g 1) =
      TwistedGroupAlgebra.single (R := ℚ) permAut3 (g * (permAut3.symm g)⁻¹) 1 ⊗ₜ[ℚ]
        TwistedGroupAlgebra.single (R := ℚ) permAut3 (permAut3.symm g) 1 := by
  rw [adLeftCoactLiteral, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [twistedGroupAlgebra_comul_single, TensorProduct.map_tmul, twistedGroupAlgebra_comul_single]
  simp only [LinearEquiv.coe_coe, LinearMap.id_apply, TensorProduct.map_tmul,
    TwistedGroupAlgebra.twist_single, TwistedGroupAlgebra.twistInv_single,
    adLeftFromThree_tmul, TwistedGroupAlgebra.antipode_single, TwistedGroupAlgebra.hmul_single,
    MulEquiv.apply_symm_apply, map_mul, map_inv, mul_one]

private lemma adLeftCoactSecond_single (g : Equiv.Perm (Fin 3)) :
    adLeftCoactSecond ℚ WitnessAlgHopf
        (TwistedGroupAlgebra.single (R := ℚ) permAut3 g 1) =
      TwistedGroupAlgebra.single (R := ℚ) permAut3 1 1 ⊗ₜ[ℚ]
        TwistedGroupAlgebra.single (R := ℚ) permAut3 (permAut3.symm g) 1 := by
  rw [adLeftCoactSecond, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [twistedGroupAlgebra_comul_single, TensorProduct.map_tmul, twistedGroupAlgebra_comul_single]
  simp only [LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    TwistedGroupAlgebra.twistInv_single, adLeftFromThree_tmul,
    TwistedGroupAlgebra.antipode_single, TwistedGroupAlgebra.hmul_single,
    TwistedGroupAlgebra.twist_single, MulEquiv.apply_symm_apply, mul_inv_cancel, map_one, mul_one]

private noncomputable def algCoeff (g : Equiv.Perm (Fin 3)) : WitnessAlgHopf →ₗ[ℚ] ℚ :=
  { toFun := fun x ↦ x.val.coeff g
    map_add' := fun x y ↦ by simp [YauTwist.val_add]
    map_smul' := fun r x ↦ by simp [YauTwist.val_smul] }

@[simp] private lemma algCoeff_single (g h : Equiv.Perm (Fin 3)) (r : ℚ) :
    algCoeff g (TwistedGroupAlgebra.single (R := ℚ) permAut3 h r) = if h = g then r else 0 := by
  change (MonoidAlgebra.single h r).coeff g = _
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Counterexample to Lemma 5.5(2) (`main.tex:665`,
`arXiv:1905.10639v1`): the literal first formula `α(h₁₁) S(α⁻¹(h₂)) ⊗ α(h₁₂)` does not equal the
second formula `α⁻¹(h₁) S(h₂₂) ⊗ α(h₂₁)` on `WitnessAlgHopf` at `single (swap 0 1) 1`. -/
theorem counterexample_adLeftCoact_literal_eq :
    ∃ h : WitnessAlgHopf,
      adLeftCoactLiteral ℚ WitnessAlgHopf h ≠ adLeftCoactSecond ℚ WitnessAlgHopf h := by
  refine ⟨TwistedGroupAlgebra.single (R := ℚ) permAut3 (Equiv.swap 0 1) 1, fun heq ↦ ?_⟩
  rw [adLeftCoactLiteral_single, adLeftCoactSecond_single] at heq
  have hval := congrArg ((TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (TensorProduct.map (algCoeff 1) (algCoeff (Equiv.swap 0 2)))) heq
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, smul_eq_mul, algCoeff_single, permAut3_symm_swap01] at hval
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 ≠ 1 := by decide
  simp [hne] at hval

/-- Counterexample showing the literal first formula `adLeftCoactLiteral` of Lemma 5.5(2)
(`main.tex:665`) fails Lemma 5.6(2) (`main.tex:700`):
`φ_L(η(h)) ≠ (id ⊗ η)(adLeftCoactLiteral h)` on `Ω¹(WitnessAlgHopf)`. -/
theorem counterexample_adLeftCoact_literal_lemma56 :
    ∃ h : WitnessAlgHopf,
      coactLeft (R := ℚ) (C := WitnessAlgHopf)
          (etaVal ℚ WitnessAlgHopf (UniversalHopfFODC ℚ WitnessAlgHopf) h) ≠
        (TensorProduct.map LinearMap.id
          (etaVal ℚ WitnessAlgHopf (UniversalHopfFODC ℚ WitnessAlgHopf)))
          (adLeftCoactLiteral ℚ WitnessAlgHopf h) := by
  refine ⟨TwistedGroupAlgebra.single (R := ℚ) permAut3 (Equiv.swap 0 1) 1, fun heq ↦ ?_⟩
  rw [coactLeft_etaVal, adLeftCoact_eq] at heq
  change (TensorProduct.map LinearMap.id
      (etaVal ℚ WitnessAlgHopf (UniversalHopfFODC ℚ WitnessAlgHopf)))
      (adLeftCoactSecond ℚ WitnessAlgHopf
        (TwistedGroupAlgebra.single (R := ℚ) permAut3 (Equiv.swap 0 1) 1)) = _ at heq
  rw [adLeftCoactSecond_single, adLeftCoactLiteral_single, TensorProduct.map_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply] at heq
  have hval := congrArg
    ((TensorProduct.lid ℚ (UniversalHopfFODC ℚ WitnessAlgHopf)).toLinearMap.comp
      (TensorProduct.map (algCoeff 1) LinearMap.id)) heq
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, LinearMap.id_apply, algCoeff_single, permAut3_symm_swap01] at hval
  have hne : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 2)⁻¹ ≠ 1 := by decide
  simp only [↓reduceIte, one_smul, hne, zero_smul] at hval
  have heta0 : etaVal ℚ WitnessAlgHopf (UniversalHopfFODC ℚ WitnessAlgHopf)
      (TwistedGroupAlgebra.single (R := ℚ) permAut3 (Equiv.swap 0 2) 1) ≠ 0 := by
    intro h0
    have hone_single : (one (R := ℚ) (A := WitnessAlgHopf)) =
        TwistedGroupAlgebra.single (R := ℚ) permAut3 1 1 := by
      rw [YauTwist.one_eq, MonoidAlgebra.one_def]; rfl
    have hc01 : counit (R := ℚ)
        (TwistedGroupAlgebra.single (R := ℚ) permAut3 (Equiv.swap 0 1) 1) = 1 := by
      change counit (R := ℚ) (YauTwist.of (MonoidAlgebra.single (Equiv.swap 0 1) (1 : ℚ)) :
        WitnessAlgHopf) = 1
      rw [YauTwist.counit_of]; simp
    have h1 : etaVal ℚ WitnessAlgHopf (UniversalHopfFODC ℚ WitnessAlgHopf)
        (TwistedGroupAlgebra.single (R := ℚ) permAut3 (Equiv.swap 0 2) 1) =
        -univOmega ℚ WitnessAlgHopf
          (TwistedGroupAlgebra.single (R := ℚ) permAut3 (Equiv.swap 0 2) 1) := by
      rw [etaVal_eq_hract_diff_antipode, twistedGroupAlgebra_comul_single, TensorProduct.map_tmul,
        TwistedGroupAlgebra.antipode_single, hract_tmul, diff_eq_hlact_omega,
        twistedGroupAlgebra_comul_single, TensorProduct.map_tmul, LinearMap.id_apply, hlact_tmul,
        hsmulRight_hsmulLeft_omegaVal, twistedGroupAlgebra_comul_single, TensorProduct.map_tmul]
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, hlact_tmul, ← hmul_def,
        permAut3_symm_swap02, permAut3_symm_swap12,
        show (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap 1 2 from by decide,
        TwistedGroupAlgebra.hmul_single,
        show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 1 from by decide,
        map_one, mul_one, bar_def, hc01, one_smul, sub_hmul]
      rw [hone_single, TwistedGroupAlgebra.hmul_single, one_mul, mul_one, permAut3_swap01,
        ← hone_single, map_sub, omegaVal_one, zero_sub, ← neg_one_smul ℚ, hsmulLeft_smul,
        neg_one_smul, one_hsmulLeft, omegaVal_universalHopfFODC, ← univOmega_twist,
        TwistedGroupAlgebra.twist_single, permAut3_swap12]
    rw [h1] at h0
    have hten := congrArg (UniversalHopfFODC.toTensor ℚ WitnessAlgHopf) (neg_eq_zero.mp h0)
    rw [UniversalHopfFODC.toTensor_univOmega, map_zero, TwistedGroupAlgebra.twistInv_single,
      permAut3_symm_swap02, bar_def] at hten
    have hc : counit (R := ℚ) (TwistedGroupAlgebra.single (R := ℚ) permAut3 (Equiv.swap 1 2) 1) =
        1 := by
      change counit (R := ℚ) (YauTwist.of (MonoidAlgebra.single (Equiv.swap 1 2) (1 : ℚ)) :
        WitnessAlgHopf) = 1
      rw [YauTwist.counit_of]; simp
    rw [hc, one_smul, hone_single] at hten
    have hnum := congrArg ((TensorProduct.lid ℚ ℚ).toLinearMap.comp
      (TensorProduct.map (algCoeff 1) (algCoeff (Equiv.swap 1 2)))) hten
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      TensorProduct.lid_tmul, smul_eq_mul, map_sub, map_zero, algCoeff_single] at hnum
    have hne12 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
    simp [hne12] at hnum
  exact heta0 hval

/-! ### 7. Note 3 Counterexample: Theorem 5.8(3) (`main.tex:756`) -/

/-- Counterexample to the literal quantum Hom-Jacobi identity of Theorem 5.8(3)
(`main.tex:756, 804-808`, `arXiv:1905.10639v1`):
on `WitnessDualHopf` and `WitnessDualFODC` at `X = Y = Z = X_{s01}`,
`B^t(Y ⊗ Z) = X_{s01} ⊗ X_{s01}` (single term `Z₁ = Y₁ = X_{s01}`), yet
`[τ(X), [Y, τ⁻¹(Z)]] ≠ [[X, Y], Z] - [[X, τ⁻¹(Z₁)], τ(Y₁)]`. -/
theorem counterexample_theorem58_part3_literal :
    ∃ (X Y Z Z₁ Y₁ : quantumHomTangentSpace ℚ WitnessDualHopf WitnessDualFODC),
      transposeBraiding ℚ WitnessDualHopf WitnessDualFODC (Y ⊗ₜ[ℚ] Z) = Z₁ ⊗ₜ[ℚ] Y₁ ∧
      homLieBracket ℚ WitnessDualHopf WitnessDualFODC (twist (R := ℚ) X)
          (homLieBracket ℚ WitnessDualHopf WitnessDualFODC Y (twistInv (R := ℚ) Z)) ≠
        homLieBracket ℚ WitnessDualHopf WitnessDualFODC
            (homLieBracket ℚ WitnessDualHopf WitnessDualFODC X Y) Z -
          homLieBracket ℚ WitnessDualHopf WitnessDualFODC
            (homLieBracket ℚ WitnessDualHopf WitnessDualFODC X (twistInv (R := ℚ) Z₁))
            (twist (R := ℚ) Y₁) := by
  refine ⟨witnessTangent s01, witnessTangent s01, witnessTangent s01,
    witnessTangent s01, witnessTangent s01, ?_, ?_⟩
  · rw [witness_transposeBraiding]
    congr 2
    apply Subtype.ext
    change (Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 1 * Equiv.swap 0 1 = Equiv.swap 0 1
    decide
  · intro heq
    have hs02' : twistInv (R := ℚ) (witnessTangent s01) = witnessTangent s02 := by
      rw [witnessTangent_twistInv]; congr 1; exact Subtype.ext permAut3_symm_swap01
    have hs12' : twist (R := ℚ) (witnessTangent s01) = witnessTangent s12 := by
      rw [witnessTangent_twist]; congr 1; exact Subtype.ext permAut3_swap01
    have hs02'' : twist (R := ℚ) (witnessTangent s12) = witnessTangent s02 := by
      rw [witnessTangent_twist]; congr 1; exact Subtype.ext permAut3_swap12
    have hBinv : transposeBraiding ℚ WitnessDualHopf WitnessDualFODC
        (witnessTangent s01 ⊗ₜ[ℚ] twistInv (R := ℚ) (witnessTangent s01)) =
        ∑ _i ∈ ({0} : Finset ℕ), witnessTangent s02 ⊗ₜ[ℚ] witnessTangent s12 := by
      rw [Finset.sum_singleton, hs02', witness_transposeBraiding]
      congr 2
      apply Subtype.ext
      change (Equiv.swap (0 : Fin 3) 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 0 2 = Equiv.swap 1 2
      decide
    have htrue := homLieBracket_jacobi_twistInv (K := ℚ) (H := WitnessDualHopf)
      (Γ := WitnessDualFODC) ({0} : Finset ℕ) (witnessTangent s01) (witnessTangent s01)
      (witnessTangent s01) (fun _ ↦ witnessTangent s02) (fun _ ↦ witnessTangent s12) hBinv
    rw [Finset.sum_singleton] at htrue
    have hterm :
        homLieBracket ℚ WitnessDualHopf WitnessDualFODC
            (homLieBracket ℚ WitnessDualHopf WitnessDualFODC (witnessTangent s01)
              (witnessTangent s02)) (twist (R := ℚ) (witnessTangent s12)) =
          homLieBracket ℚ WitnessDualHopf WitnessDualFODC
            (homLieBracket ℚ WitnessDualHopf WitnessDualFODC (witnessTangent s01)
              (twistInv (R := ℚ) (witnessTangent s01)))
            (twist (R := ℚ) (witnessTangent s01)) :=
      sub_right_inj.mp (htrue.symm.trans heq)
    rw [hs02', hs12', hs02''] at hterm
    have hfd := congrArg (tangentToFiniteDual ℚ WitnessDualHopf WitnessDualFODC) hterm
    rw [homLieBracket_eq_adRight
        (homLieBracket ℚ WitnessDualHopf WitnessDualFODC (witnessTangent s01) (witnessTangent s02))
        (witnessTangent s02),
      homLieBracket_eq_adRight
        (homLieBracket ℚ WitnessDualHopf WitnessDualFODC (witnessTangent s01) (witnessTangent s02))
        (witnessTangent s12),
      witness_homLieBracket_in_FD, tangentToFiniteDual_witnessTangent,
      tangentToFiniteDual_witnessTangent] at hfd
    have hconj1 : (s02.1⁻¹ * s01.1 * s02.1 : Equiv.Perm (Fin 3)) = Equiv.swap 1 2 := by
      ext x; fin_cases x <;> decide
    rw [hconj1, permAut3_swap12, show s01.1 = Equiv.swap 0 1 from rfl, permAut3_swap01] at hfd
    simp only [adRight_sub_right, adRight_sub_left, evDualFD_adRight] at hfd
    have hev := congrArg
      (fun f : FiniteDual ℚ WitnessDualHopf ↦
        f (TwistedGroupDual.delta (R := ℚ) permAut3 (Equiv.swap 0 1))) hfd
    simp only [FiniteDual.sub_apply, evDualFD_apply, TwistedGroupDual.funEquiv_delta,
      Pi.single_apply, inv_one, one_mul, mul_one] at hev
    have hc1 : permAut3 (s02.1⁻¹ * Equiv.swap 0 2 * s02.1) = Equiv.swap 0 1 := by
      change permAut3 ((Equiv.swap 0 2)⁻¹ * Equiv.swap 0 2 * Equiv.swap 0 2) = Equiv.swap 0 1
      rw [inv_mul_cancel, one_mul, permAut3_swap02]
    have hc2 : permAut3 (s02.1⁻¹ * Equiv.swap 1 2 * s02.1) = Equiv.swap 1 2 := by
      have : (s02.1⁻¹ * Equiv.swap 1 2 * s02.1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 := by
        ext x; fin_cases x <;> decide
      rw [this, permAut3_swap01]
    have hc3 : permAut3 (s12.1⁻¹ * Equiv.swap 0 2 * s12.1) = Equiv.swap 1 2 := by
      have : (s12.1⁻¹ * Equiv.swap 0 2 * s12.1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 := by
        ext x; fin_cases x <;> decide
      rw [this, permAut3_swap01]
    have hc4 : permAut3 (s12.1⁻¹ * Equiv.swap 1 2 * s12.1) = Equiv.swap 0 2 := by
      change permAut3 ((Equiv.swap 1 2)⁻¹ * Equiv.swap 1 2 * Equiv.swap 1 2) = Equiv.swap 0 2
      rw [inv_mul_cancel, one_mul, permAut3_swap12]
    rw [hc1, hc2, hc3, hc4, permAut3_swap02, permAut3_swap12] at hev
    have hne1 : (Equiv.swap (1 : Fin 3) 2) ≠ Equiv.swap 0 1 := by decide
    have hne2 : (Equiv.swap (0 : Fin 3) 2) ≠ Equiv.swap 0 1 := by decide
    simp [hne1, hne2] at hev

end Papers.arxiv_1905_10639
