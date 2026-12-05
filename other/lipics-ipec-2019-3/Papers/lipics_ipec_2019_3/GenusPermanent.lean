module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.KasteleynSubgraph
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Permanent of Bounded-Genus Bipartite Graphs in `VFPT`

This module completes the formalization of **Example 4.5** and **Theorem 5.4**
(Galluccio–Loebl / Kasteleyn) of Bläser's *Parameterized Valiant's Classes* (IPEC 2019):
for every field `K` and every family `𝒢` of bounded-genus bipartite graphs on `n + n`
vertices, `genusPermFamily K 𝒢 ∈ VFPT K`.

Over fields of characteristic `≠ 2`, Walsh–Hadamard Fourier inversion over
`H₁(Γ; 𝔽₂) ≅ 𝔽₂^{2g}` expresses `per(A_Γ)` as a `K`-linear combination of `4 ^ g` signed
determinants (`exists_pfaffian_sum_genusPermPoly`). Over characteristic `2`, the permanent
equals the determinant directly. Combining with `Cslib.Circuits.Arithmetic.exists_circuit_det`
and `ComputedWithin.of_isAffineProjection` gives circuits of size `O(4 ^ k · n ^ 4)`.
-/

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial TauCeti

public section

namespace Papers.lipics_ipec_2019_3

universe u

section GalluccioLoebl

/-- Map `ZMod 2 → K` sending `0 ↦ 1` and `1 ↦ -1`. -/
private def signK (K : Type u) [Ring K] (b : ZMod 2) : K :=
  if b = 0 then 1 else -1

variable {K : Type u} [Field K]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma signK_add (a b : ZMod 2) : signK K (a + b) = signK K a * signK K b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [signK, h10, h11]

private lemma signK_zero : signK K 0 = 1 := by simp [signK]

private lemma signK_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signK K (∑ i ∈ s, f i) = ∏ i ∈ s, signK K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signK_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, signK_add, ih]

private lemma signK_mul_self (a : ZMod 2) : signK K a * signK K a = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signK, h10]

private lemma signK_natCast (m : ℕ) : signK K (m : ZMod 2) = (-1 : K) ^ m := by
  induction m with
  | zero => simp [signK]
  | succ m ih =>
    rw [Nat.cast_succ, signK_add, ih, pow_succ]
    simp [signK]

/-- Walsh–Hadamard orthogonality on `Fin d → ZMod 2`:
`∑ v, (-1)^{⟨v, x⟩} = if x = 0 then 2 ^ d else 0`. -/
private lemma walsh_orthogonality (d : ℕ) (x : Fin d → ZMod 2) :
    ∑ v : Fin d → ZMod 2, signK K (∑ i : Fin d, v i * x i) =
      if x = 0 then (2 : K) ^ d else 0 := by
  classical
  have hprod : ∑ v : Fin d → ZMod 2, signK K (∑ i : Fin d, v i * x i) =
      ∏ i : Fin d, ∑ b : ZMod 2, signK K (b * x i) := by
    have h1 : ∀ v : Fin d → ZMod 2,
        signK K (∑ i : Fin d, v i * x i) = ∏ i : Fin d, signK K (v i * x i) := fun v =>
      signK_sum Finset.univ _
    simp_rw [h1]
    exact (Fintype.prod_sum (fun i b => signK K (b * x i))).symm
  rw [hprod]
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, Pi.zero_apply, mul_zero, signK_zero, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_fin]
    norm_cast
  · rw [ite_eq_right_iff.mpr fun h => absurd h hx]
    have hex : ∃ i : Fin d, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hxi : x i = 1 := (zmod2_eq_zero_or_one (x i)).resolve_left hi
    rw [hxi]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp [signK]

/-- Walsh–Hadamard Fourier inversion on `Fin d → ZMod 2` over any field of characteristic `≠ 2`. -/
private lemma walsh_fourier_inversion (d : ℕ) (h2 : (2 : K) ≠ 0)
    (Φ : (Fin d → ZMod 2) → K) (y : Fin d → ZMod 2) :
    ∑ v : Fin d → ZMod 2,
      (((2 : K) ^ d)⁻¹ * ∑ x : Fin d → ZMod 2, Φ x * signK K (∑ i : Fin d, v i * x i)) *
        signK K (∑ i : Fin d, v i * y i) = Φ y := by
  classical
  have hpow2 : (2 : K) ^ d ≠ 0 := pow_ne_zero d h2
  have hstep1 :
      ∑ v : Fin d → ZMod 2,
        (((2 : K) ^ d)⁻¹ * ∑ x : Fin d → ZMod 2, Φ x * signK K (∑ i : Fin d, v i * x i)) *
          signK K (∑ i : Fin d, v i * y i) =
      ((2 : K) ^ d)⁻¹ *
        ∑ x : Fin d → ZMod 2, Φ x * ∑ v : Fin d → ZMod 2,
          signK K (∑ i : Fin d, v i * (x i + y i)) := by
    have hinner : ∀ v : Fin d → ZMod 2,
        (((2 : K) ^ d)⁻¹ * ∑ x : Fin d → ZMod 2, Φ x * signK K (∑ i : Fin d, v i * x i)) *
          signK K (∑ i : Fin d, v i * y i) =
        ((2 : K) ^ d)⁻¹ *
          ∑ x : Fin d → ZMod 2, Φ x * signK K (∑ i : Fin d, v i * (x i + y i)) := fun v => by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_assoc, ← signK_add, ← Finset.sum_add_distrib]
      congr 2
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hinner]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  rw [hstep1]
  have hsum : ∑ x : Fin d → ZMod 2,
      Φ x * ∑ v : Fin d → ZMod 2, signK K (∑ i : Fin d, v i * (x i + y i)) =
      Φ y * (2 : K) ^ d := by
    rw [Finset.sum_eq_single y]
    · have hz : (fun i => y i + y i) = 0 := funext fun i => zmod2_add_self (y i)
      have hwo := walsh_orthogonality (K := K) d (fun i => y i + y i)
      rw [hz] at hwo
      simp only [↓reduceIte] at hwo
      rw [hwo]
    · intro x _ hxy
      have hne : (fun i => x i + y i) ≠ 0 := fun h => by
        apply hxy; ext i
        have hi : x i + y i = 0 := congrFun h i
        have h2' : x i + y i + y i = y i := by rw [hi, zero_add]
        rwa [add_assoc, zmod2_add_self, add_zero] at h2'
      have hwo := walsh_orthogonality (K := K) d (fun i => x i + y i)
      rw [ite_eq_right_iff.mpr fun h => absurd h hne] at hwo
      rw [hwo, mul_zero]
    · intro h; exact absurd (Finset.mem_univ y) h
  rw [hsum]
  field_simp [hpow2]

/-- **Galluccio–Loebl theorem (char ≠ 2)**: Over any field `K` with `2 ≠ 0`, the permanent
of a simple connected bipartite ribbon graph `Γ` of genus `g` on `n + n` vertices is a
`K`-linear combination of `4 ^ g` signed determinants of `Γ`. -/
theorem exists_pfaffian_sum_genusPermPoly {n k : ℕ} (G : BoundedGenusBipartite n k)
    (h2 : (2 : K) ≠ 0) :
    ∃ (coeffs : (Fin (2 * G.graph.genus) → ZMod 2) → K)
      (signs : (Fin (2 * G.graph.genus) → ZMod 2) → G.graph.E → ZMod 2),
      genusPermPoly K G =
        ∑ v : Fin (2 * G.graph.genus) → ZMod 2,
          C (coeffs v) *
            Matrix.det (signedRibbonAdjMatrix K G.graph G.blackEquiv G.whiteEquiv (signs v)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Γ := G.graph
  set eB := G.blackEquiv
  set eW := G.whiteEquiv
  set g := Γ.genus
  by_cases hMatch : ∃ σ : Equiv.Perm (Fin n), IsMatchingPerm Γ eB eW σ
  · obtain ⟨σ₀, hσ₀⟩ := hMatch
    have hcardBW : Fintype.card Γ.B = Fintype.card Γ.W :=
      (Fintype.card_congr eB).trans (Fintype.card_congr eW).symm
    obtain ⟨ε, hε⟩ := exists_kasteleyn_signing Γ G.connected hcardBW
    have hfinH1 := finrank_H1 Γ G.connected
    let eH : H1 Γ ≃ₗ[ZMod 2] (Fin (2 * g) → ZMod 2) :=
      ((Module.finBasis (ZMod 2) (H1 Γ)).reindex (finCongr hfinH1)).equivFun
    let q : LinearMap.ker (d1 Γ) →ₗ[ZMod 2] (Fin (2 * g) → ZMod 2) :=
      eH.toLinearMap.comp (Submodule.mkQ _)
    let hClass {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ) :
        Fin (2 * g) → ZMod 2 :=
      q ⟨edgeInd Γ (matchingSet Γ eB eW hσ) + edgeInd Γ (matchingSet Γ eB eW hσ₀),
        matching_diff_mem_ker_d1 Γ eB eW hσ hσ₀ G.simple⟩
    let matchSign {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ) : K :=
      ((σ.sign : ℤ) : K) * signK K (∑ e ∈ matchingSet Γ eB eW hσ, ε e)
    have hSignEq : ∀ {σ₁ σ₂ : Equiv.Perm (Fin n)}
        (h₁ : IsMatchingPerm Γ eB eW σ₁) (h₂ : IsMatchingPerm Γ eB eW σ₂),
        hClass h₁ = hClass h₂ → matchSign h₁ = matchSign h₂ := by
      intro σ₁ σ₂ h₁ h₂ hceq
      have hdiff : edgeInd Γ (matchingSet Γ eB eW h₁) +
          edgeInd Γ (matchingSet Γ eB eW h₂) ∈ LinearMap.range (d2 Γ) := by
        have hker : (⟨edgeInd Γ (matchingSet Γ eB eW h₁) +
            edgeInd Γ (matchingSet Γ eB eW h₂),
            matching_diff_mem_ker_d1 Γ eB eW h₁ h₂ G.simple⟩ : LinearMap.ker (d1 Γ)) ∈
            LinearMap.ker q := by
          rw [LinearMap.mem_ker]
          have hsub : (⟨edgeInd Γ (matchingSet Γ eB eW h₁) +
              edgeInd Γ (matchingSet Γ eB eW h₂),
              matching_diff_mem_ker_d1 Γ eB eW h₁ h₂ G.simple⟩ : LinearMap.ker (d1 Γ)) =
              ⟨edgeInd Γ (matchingSet Γ eB eW h₁) + edgeInd Γ (matchingSet Γ eB eW hσ₀),
                matching_diff_mem_ker_d1 Γ eB eW h₁ hσ₀ G.simple⟩ -
              ⟨edgeInd Γ (matchingSet Γ eB eW h₂) + edgeInd Γ (matchingSet Γ eB eW hσ₀),
                matching_diff_mem_ker_d1 Γ eB eW h₂ hσ₀ G.simple⟩ := by
            ext e
            simp only [Submodule.coe_sub, Pi.sub_apply, Pi.add_apply]
            have hz := zmod2_add_self (edgeInd Γ (matchingSet Γ eB eW hσ₀) e)
            have hneg : ∀ a : ZMod 2, -a = a := fun a => by fin_cases a <;> rfl
            rw [sub_eq_add_neg, hneg]
            calc edgeInd Γ (matchingSet Γ eB eW h₁) e + edgeInd Γ (matchingSet Γ eB eW h₂) e
                = edgeInd Γ (matchingSet Γ eB eW h₁) e + edgeInd Γ (matchingSet Γ eB eW h₂) e +
                    (edgeInd Γ (matchingSet Γ eB eW hσ₀) e +
                      edgeInd Γ (matchingSet Γ eB eW hσ₀) e) := by rw [hz, add_zero]
              _ = _ := by ring
          rw [hsub, map_sub]
          exact sub_eq_zero.mpr hceq
        have hmk : Submodule.mkQ (Submodule.comap (LinearMap.ker (d1 Γ)).subtype
            (LinearMap.range (d2 Γ))) (⟨edgeInd Γ (matchingSet Γ eB eW h₁) +
            edgeInd Γ (matchingSet Γ eB eW h₂),
            matching_diff_mem_ker_d1 Γ eB eW h₁ h₂ G.simple⟩ : LinearMap.ker (d1 Γ)) = 0 :=
          eH.injective (by simpa [q] using hker)
        exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp hmk)
      obtain ⟨c, hc⟩ := hdiff
      let R : Finset Γ.Face := Finset.univ.filter fun f => c f = 1
      have hcEq : c = faceInd Γ R := by
        ext f
        simp only [R, faceInd_apply, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (c f) with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp
      rw [hcEq] at hc
      have hKast := kasteleyn_sign_of_boundary Γ eB eW G.simple hε h₁ h₂ R hc
      have hε_split : (∑ e : Γ.E, ε e * (edgeInd Γ (matchingSet Γ eB eW h₁) e +
          edgeInd Γ (matchingSet Γ eB eW h₂) e)) =
          (∑ e ∈ matchingSet Γ eB eW h₁, ε e) + (∑ e ∈ matchingSet Γ eB eW h₂, ε e) := by
        simp only [mul_add, Finset.sum_add_distrib, edgeInd_apply, mul_ite, mul_one, mul_zero,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hε_split] at hKast
      have hsignK := congrArg (signK K) hKast
      rw [signK_add, signK_natCast] at hsignK
      have hpermSign : (((σ₁⁻¹ * σ₂).sign : ℤ) : K) =
          (-1 : K) ^ ((σ₁⁻¹ * σ₂).support.card + (σ₁⁻¹ * σ₂).cycleFactorsFinset.card) := by
        rw [perm_sign_eq_neg_one_pow]; push_cast; rfl
      rw [← hpermSign] at hsignK
      have hmulSign : (((σ₁⁻¹ * σ₂).sign : ℤ) : K) =
          ((σ₁.sign : ℤ) : K) * ((σ₂.sign : ℤ) : K) := by
        rw [map_mul, map_inv, Units.val_mul, Int.cast_mul]
        have hinv : ((σ₁.sign⁻¹ : ℤˣ) : ℤ) = (σ₁.sign : ℤ) := by
          rcases Int.units_eq_one_or σ₁.sign with h | h <;> rw [h] <;> decide
        rw [hinv]
      rw [hmulSign] at hsignK
      have hs1sq : ((σ₁.sign : ℤ) : K) * ((σ₁.sign : ℤ) : K) = 1 := by
        rcases Int.units_eq_one_or σ₁.sign with h | h <;> simp [h]
      have hsk2sq := signK_mul_self (K := K) (∑ e ∈ matchingSet Γ eB eW h₂, ε e)
      calc matchSign h₁
          = ((σ₁.sign : ℤ) : K) * signK K (∑ e ∈ matchingSet Γ eB eW h₁, ε e) := rfl
        _ = ((σ₁.sign : ℤ) : K) * signK K (∑ e ∈ matchingSet Γ eB eW h₁, ε e) *
              (signK K (∑ e ∈ matchingSet Γ eB eW h₂, ε e) *
                signK K (∑ e ∈ matchingSet Γ eB eW h₂, ε e)) := by rw [hsk2sq, mul_one]
        _ = ((σ₁.sign : ℤ) : K) *
              (signK K (∑ e ∈ matchingSet Γ eB eW h₁, ε e) *
                signK K (∑ e ∈ matchingSet Γ eB eW h₂, ε e)) *
              signK K (∑ e ∈ matchingSet Γ eB eW h₂, ε e) := by ring
        _ = ((σ₁.sign : ℤ) : K) * (((σ₁.sign : ℤ) : K) * ((σ₂.sign : ℤ) : K)) *
              signK K (∑ e ∈ matchingSet Γ eB eW h₂, ε e) := by rw [hsignK]
        _ = (((σ₁.sign : ℤ) : K) * ((σ₁.sign : ℤ) : K)) *
              (((σ₂.sign : ℤ) : K) * signK K (∑ e ∈ matchingSet Γ eB eW h₂, ε e)) := by ring
        _ = matchSign h₂ := by rw [hs1sq, one_mul]
    let Φ : (Fin (2 * g) → ZMod 2) → K := fun x =>
      if h : ∃ (σ : Equiv.Perm (Fin n)) (hσ : IsMatchingPerm Γ eB eW σ), hClass hσ = x then
        matchSign (Classical.choose_spec h).choose
      else 0
    have hΦ_apply : ∀ {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ),
        Φ (hClass hσ) = matchSign hσ := fun hσ => by
      have hex : ∃ (σ' : Equiv.Perm (Fin n)) (hσ' : IsMatchingPerm Γ eB eW σ'),
          hClass hσ' = hClass hσ := ⟨_, hσ, rfl⟩
      simp only [Φ, dite_eq_left_of_eq_true (eq_true hex)]
      exact hSignEq (Classical.choose_spec hex).choose hσ (Classical.choose_spec hex).choose_spec
    have hExtend : ∀ v : Fin (2 * g) → ZMod 2, ∃ w : Γ.E → ZMod 2,
        ∀ z : LinearMap.ker (d1 Γ), ∑ e : Γ.E, w e * z.1 e = ∑ i : Fin (2 * g), v i * q z i := by
      intro v
      let ψ : LinearMap.ker (d1 Γ) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun z => ∑ i : Fin (2 * g), v i * q z i
          map_add' := fun z₁ z₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a z => by
            simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      obtain ⟨Qsub, hQ⟩ := Submodule.exists_isCompl (LinearMap.ker (d1 Γ))
      let η : (Γ.E → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        ψ.comp (Submodule.projectionOnto _ Qsub hQ)
      refine ⟨fun e => η (Pi.single e 1), fun z => ?_⟩
      have hdecomp : z.1 = ∑ e : Γ.E, z.1 e • Pi.single e (1 : ZMod 2) := by
        ext e'
        simp [Finset.sum_apply, Pi.single_apply]
      have h1 : η z.1 = ∑ e : Γ.E, η (Pi.single e 1) * z.1 e := by
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => by
          rw [map_smul, smul_eq_mul, mul_comm]
      rw [← h1]
      change ψ (Submodule.projectionOnto (LinearMap.ker (d1 Γ)) Qsub hQ z.1) = _
      rw [Submodule.projectionOnto_apply_left hQ z]
      rfl
    choose w hw using hExtend
    let cF : (Fin (2 * g) → ZMod 2) → K := fun v =>
      ((2 : K) ^ (2 * g))⁻¹ *
        ∑ x : Fin (2 * g) → ZMod 2, Φ x * signK K (∑ i : Fin (2 * g), v i * x i)
    let coeffs : (Fin (2 * g) → ZMod 2) → K := fun v =>
      cF v * signK K (∑ e ∈ matchingSet Γ eB eW hσ₀, w v e)
    let signs : (Fin (2 * g) → ZMod 2) → Γ.E → ZMod 2 := fun v e => ε e + w v e
    refine ⟨coeffs, signs, ?_⟩
    have hFourier : ∀ y : Fin (2 * g) → ZMod 2,
        ∑ v : Fin (2 * g) → ZMod 2, cF v * signK K (∑ i : Fin (2 * g), v i * y i) = Φ y :=
      walsh_fourier_inversion (2 * g) h2 Φ
    rw [genusPermPoly_eq, Matrix.permanent]
    simp_rw [Matrix.det_apply', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : IsMatchingPerm Γ eB eW σ⁻¹
    · have hprod_un : ∏ i : Fin n, ribbonAdjMatrix K Γ eB eW (σ i) i =
          ∏ j : Fin n, X (finProdFinEquiv (j, σ⁻¹ j)) := by
        rw [← Equiv.prod_comp σ⁻¹]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hσs : σ (σ⁻¹ j) = j := by simp
        simp only [hσs, ribbonAdjMatrix_apply]
        split_ifs with h
        · rfl
        · exact absurd (hσ j) h
      have hprod_sgn : ∀ v : Fin (2 * g) → ZMod 2,
          ∏ i : Fin n, signedRibbonAdjMatrix K Γ eB eW (signs v) (σ i) i =
            C (signK K (∑ e ∈ matchingSet Γ eB eW hσ, signs v e)) *
              ∏ j : Fin n, X (finProdFinEquiv (j, σ⁻¹ j)) := fun v => by
        rw [← Equiv.prod_comp σ⁻¹]
        have hentry : ∀ j : Fin n,
            signedRibbonAdjMatrix K Γ eB eW (signs v) (σ (σ⁻¹ j)) (σ⁻¹ j) =
              C (signK K (signs v (matchingEdge Γ eB eW hσ j))) *
                X (finProdFinEquiv (j, σ⁻¹ j)) := fun j => by
          have hσs : σ (σ⁻¹ j) = j := by simp
          simp only [hσs, signedRibbonAdjMatrix_apply]
          rw [dite_eq_left_of_eq_true (eq_true (hσ j))]
          have hch : Classical.choose (hσ j) = matchingEdge Γ eB eW hσ j :=
            (matchingEdge_eq_iff Γ eB eW hσ G.simple j _).mpr (Classical.choose_spec (hσ j))
          rw [hch]
          simp only [signK]
        simp_rw [hentry, Finset.prod_mul_distrib, ← map_prod, ← signK_sum]
        congr 2
        rw [matchingSet_eq_image,
          Finset.sum_image (fun a _ b _ h => matchingEdge_inj Γ eB eW hσ h)]
      rw [hprod_un]
      have hsmul : ∀ (a : K) (P : MvPolynomial (Fin (n * n)) K),
          C a * (((σ.sign : ℤ) : MvPolynomial (Fin (n * n)) K) * P) =
            C (a * ((σ⁻¹.sign : ℤ) : K)) * P := fun a P => by
        have hs : (σ.sign : ℤ) = (σ⁻¹.sign : ℤ) := by
          rw [map_inv]
          rcases Int.units_eq_one_or σ.sign with h | h <;> rw [h] <;> decide
        rw [hs, ← map_intCast (C : K →+* _), ← mul_assoc, ← map_mul]
      have hsum_term : ∀ v : Fin (2 * g) → ZMod 2,
          C (coeffs v) *
              (((σ.sign : ℤ) : MvPolynomial (Fin (n * n)) K) *
                ∏ i : Fin n, signedRibbonAdjMatrix K Γ eB eW (signs v) (σ i) i) =
            C (coeffs v * ((σ⁻¹.sign : ℤ) : K) *
                signK K (∑ e ∈ matchingSet Γ eB eW hσ, signs v e)) *
              ∏ j : Fin n, X (finProdFinEquiv (j, σ⁻¹ j)) := fun v => by
        rw [hprod_sgn v, hsmul, ← mul_assoc, ← map_mul]
      have hsum_rw :
          (∑ v : Fin (2 * g) → ZMod 2,
            C (coeffs v) *
              (((σ.sign : ℤ) : MvPolynomial (Fin (n * n)) K) *
                ∏ i : Fin n, signedRibbonAdjMatrix K Γ eB eW (signs v) (σ i) i)) =
          C (∑ v : Fin (2 * g) → ZMod 2,
              coeffs v * ((σ⁻¹.sign : ℤ) : K) *
                signK K (∑ e ∈ matchingSet Γ eB eW hσ, signs v e)) *
            ∏ j : Fin n, X (finProdFinEquiv (j, σ⁻¹ j)) := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => hsum_term v
      rw [hsum_rw]
      suffices hcoeff : ∑ v : Fin (2 * g) → ZMod 2,
          coeffs v * ((σ⁻¹.sign : ℤ) : K) *
            signK K (∑ e ∈ matchingSet Γ eB eW hσ, signs v e) = 1 by
        rw [hcoeff, map_one, one_mul]
      have hterm_eq : ∀ v : Fin (2 * g) → ZMod 2,
          coeffs v * ((σ⁻¹.sign : ℤ) : K) *
            signK K (∑ e ∈ matchingSet Γ eB eW hσ, signs v e) =
            matchSign hσ * (cF v * signK K (∑ i : Fin (2 * g), v i * hClass hσ i)) := fun v => by
        have hsum_s : ∑ e ∈ matchingSet Γ eB eW hσ, signs v e =
            (∑ e ∈ matchingSet Γ eB eW hσ, ε e) + (∑ e ∈ matchingSet Γ eB eW hσ, w v e) :=
          Finset.sum_add_distrib
        have hw_eval : (∑ e ∈ matchingSet Γ eB eW hσ, w v e) +
            (∑ e ∈ matchingSet Γ eB eW hσ₀, w v e) =
            ∑ i : Fin (2 * g), v i * hClass hσ i := by
          have h1 := hw v ⟨edgeInd Γ (matchingSet Γ eB eW hσ) +
              edgeInd Γ (matchingSet Γ eB eW hσ₀),
            matching_diff_mem_ker_d1 Γ eB eW hσ hσ₀ G.simple⟩
          rw [← h1]
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, edgeInd_apply, mul_ite,
            mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsum_s, signK_add, ← hw_eval, signK_add]
        simp only [coeffs, matchSign]
        ring
      simp_rw [hterm_eq, ← Finset.mul_sum, hFourier, hΦ_apply hσ]
      have hsq : matchSign hσ * matchSign hσ = 1 := by
        simp only [matchSign]
        have hs1 : ((σ⁻¹.sign : ℤ) : K) * ((σ⁻¹.sign : ℤ) : K) = 1 := by
          rcases Int.units_eq_one_or σ⁻¹.sign with h | h <;> simp [h]
        calc (((σ⁻¹.sign : ℤ) : K) * signK K (∑ e ∈ matchingSet Γ eB eW hσ, ε e)) *
              (((σ⁻¹.sign : ℤ) : K) * signK K (∑ e ∈ matchingSet Γ eB eW hσ, ε e))
            = (((σ⁻¹.sign : ℤ) : K) * ((σ⁻¹.sign : ℤ) : K)) *
                (signK K (∑ e ∈ matchingSet Γ eB eW hσ, ε e) *
                  signK K (∑ e ∈ matchingSet Γ eB eW hσ, ε e)) := by ring
          _ = 1 := by rw [hs1, signK_mul_self, mul_one]
      exact hsq
    · rw [isMatchingPerm_iff] at hσ
      push Not at hσ
      obtain ⟨j, hj⟩ := hσ
      have hzero_un : ∏ i : Fin n, ribbonAdjMatrix K Γ eB eW (σ i) i = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ j)) ?_
        have hσs : σ (σ⁻¹ j) = j := by simp
        simp only [hσs, ribbonAdjMatrix_apply]
        split_ifs with h
        · obtain ⟨e, hb, hw⟩ := h; exact absurd hw (hj e hb)
        · rfl
      have hzero_sgn : ∀ v : Fin (2 * g) → ZMod 2,
          ∏ i : Fin n, signedRibbonAdjMatrix K Γ eB eW (signs v) (σ i) i = 0 := fun v => by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ j)) ?_
        have hσs : σ (σ⁻¹ j) = j := by simp
        simp only [hσs, signedRibbonAdjMatrix_apply]
        rw [dite_eq_right_of_eq_false (eq_false (fun ⟨e, hb, hw⟩ => hj e hb hw))]
      rw [hzero_un]
      symm
      refine Finset.sum_eq_zero fun v _ => by rw [hzero_sgn v, mul_zero, mul_zero]
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_⟩
    simp only [map_zero, zero_mul, Finset.sum_const_zero]
    rw [genusPermPoly_eq, Matrix.permanent]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hnot : ¬ IsMatchingPerm Γ eB eW σ⁻¹ := fun h => hMatch ⟨σ⁻¹, h⟩
    rw [isMatchingPerm_iff] at hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ j)) ?_
    have hσs : σ (σ⁻¹ j) = j := by simp
    simp only [hσs, ribbonAdjMatrix_apply]
    split_ifs with h
    · obtain ⟨e, hb, hw⟩ := h; exact absurd hw (hj e hb)
    · rfl

/-- Circuit bound for the determinant of any scalar-scaled variable matrix
`(Matrix.of fun i j => C (S i j) * X (finProdFinEquiv (i, j))).det` via
`Cslib.Circuits.Arithmetic.exists_circuit_det` and `ComputedWithin.of_isAffineProjection`. -/
private theorem computedWithin_scaled_det {n : ℕ} (S : Matrix (Fin n) (Fin n) K) :
    ComputedWithin
      (Matrix.of fun i j => C (S i j) * X (finProdFinEquiv (i, j))).det
      (5 * (n * n + (3 * n ^ 4 + 4))) := by
  obtain ⟨c, hc, hcs⟩ := exists_circuit_det (K := K) n
  have hdet : ComputedWithin (genericMatrix K n).det (n * n + (3 * n ^ 4 + 4)) :=
    ⟨n * n, id, c, Nat.add_le_add_left hcs _, by rw [rename_id, AlgHom.id_apply, hc]⟩
  refine hdet.of_isAffineProjection ⟨fun p =>
      C (S (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) * X p, fun p => ?_, ?_⟩
  · exact Or.inr ⟨p, S (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2, 0, by simp⟩
  · rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
      aeval_X, Equiv.symm_apply_apply]

/-- **Circuit bound for bounded-genus permanents**: Over every field `K`, the permanent of
a simple connected bipartite graph `G` on `n + n` vertices of genus `≤ k` is computed by an
arithmetic circuit of size at most `4 ^ k * (5 * (n * n + (3 * n ^ 4 + 4)) + 3) + 1`. -/
theorem computedWithin_genusPermPoly {n k : ℕ} (G : BoundedGenusBipartite n k) :
    ComputedWithin (genusPermPoly K G)
      (4 ^ k * (5 * (n * n + (3 * n ^ 4 + 4)) + 3) + 1) := by
  classical
  by_cases h2 : (2 : K) = 0
  · -- Characteristic 2: `per = det`!
    have hper_eq_det : genusPermPoly K G =
        (ribbonAdjMatrix K G.graph G.blackEquiv G.whiteEquiv).det := by
      rw [genusPermPoly_eq, Matrix.permanent, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hneg1 : (-1 : K) = 1 := by
        have h11 : (1 : K) + 1 = 0 := by rw [← two_mul, mul_one, h2]
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -h11)
      have hsgn : ((σ.sign : ℤ) : K) = 1 := by
        rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h, hneg1]
      rw [← map_intCast (C : K →+* _), hsgn, map_one, one_mul]
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
      if ∃ e : G.graph.E, G.blackEquiv (G.graph.blackEnd e) = i ∧
          G.whiteEquiv (G.graph.whiteEnd e) = j then 1 else 0
    have hmat_eq : ribbonAdjMatrix K G.graph G.blackEquiv G.whiteEquiv =
        Matrix.of fun i j => C (S i j) * X (finProdFinEquiv (i, j)) := by
      refine Matrix.ext fun i j => ?_
      simp only [ribbonAdjMatrix_apply, S, Matrix.of_apply]
      split_ifs <;> simp
    rw [hper_eq_det, hmat_eq]
    have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have hle : 5 * (n * n + (3 * n ^ 4 + 4)) ≤
        4 ^ k * (5 * (n * n + (3 * n ^ 4 + 4)) + 3) + 1 := by
      calc 5 * (n * n + (3 * n ^ 4 + 4))
          ≤ 1 * (5 * (n * n + (3 * n ^ 4 + 4)) + 3) + 1 := by omega
        _ ≤ 4 ^ k * (5 * (n * n + (3 * n ^ 4 + 4)) + 3) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ h4pos) 1
    exact (computedWithin_scaled_det S).mono hle
  · -- Characteristic ≠ 2: Galluccio–Loebl linear combination of `4 ^ g ≤ 4 ^ k` determinants!
    obtain ⟨coeffs, signs, hGL⟩ := exists_pfaffian_sum_genusPermPoly (K := K) G h2
    let idx := Fin (2 * G.graph.genus) → ZMod 2
    let matOf (v : idx) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
      if h : ∃ e : G.graph.E, G.blackEquiv (G.graph.blackEnd e) = i ∧
          G.whiteEquiv (G.graph.whiteEnd e) = j then
        signK K (signs v (Classical.choose h))
      else 0
    have hterm : ∀ v : idx,
        ComputedWithin (C (coeffs v) *
            Matrix.det (signedRibbonAdjMatrix K G.graph G.blackEquiv G.whiteEquiv (signs v)))
          (5 * (n * n + (3 * n ^ 4 + 4)) + 2) := fun v => by
      have hmat : signedRibbonAdjMatrix K G.graph G.blackEquiv G.whiteEquiv (signs v) =
          Matrix.of fun i j => C (matOf v i j) * X (finProdFinEquiv (i, j)) := by
        refine Matrix.ext fun i j => ?_
        simp only [signedRibbonAdjMatrix_apply, matOf, Matrix.of_apply]
        by_cases h : ∃ e : G.graph.E, G.blackEquiv (G.graph.blackEnd e) = i ∧
            G.whiteEquiv (G.graph.whiteEnd e) = j
        · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
          simp only [signK]
        · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
          simp
      rw [hmat]
      exact ((computedWithin_C (coeffs v)).mul (computedWithin_scaled_det (matOf v))).mono
        (by omega)
    rw [hGL]
    have hsum : ComputedWithin
        (∑ v : idx, C (coeffs v) *
          Matrix.det (signedRibbonAdjMatrix K G.graph G.blackEquiv G.whiteEquiv (signs v)))
        ((Finset.univ : Finset idx).card * (5 * (n * n + (3 * n ^ 4 + 4)) + 3) + 1) := by
      have hrec : ∀ s : Finset idx,
          ComputedWithin
            (∑ v ∈ s, C (coeffs v) *
              Matrix.det (signedRibbonAdjMatrix K G.graph G.blackEquiv G.whiteEquiv (signs v)))
            (s.card * (5 * (n * n + (3 * n ^ 4 + 4)) + 3) + 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simpa using computedWithin_C (σ := Fin (n * n)) (0 : K)
        | @insert v s hv ih =>
          rw [Finset.sum_insert hv, Finset.card_insert_of_notMem hv]
          exact ((hterm v).add ih).mono (by ring_nf; omega)
      exact hrec Finset.univ
    have hcard : (Finset.univ : Finset idx).card = 4 ^ G.graph.genus := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      norm_num
    have hpow_le : 4 ^ G.graph.genus ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) G.genus_le
    rw [hcard] at hsum
    exact hsum.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hpow_le) 1)

/-- **Theorem 5.4**: For every field `K` and every family `𝒢` of bounded-genus bipartite
graphs, the permanent family `per^𝒢` belongs to `VFPT`. -/
theorem genusPermFamily_mem_VFPT
    (𝒢 : (n k : ℕ) → Option (BoundedGenusBipartite n k)) :
    genusPermFamily K 𝒢 ∈ VFPT K := by
  classical
  rw [mem_VFPT_iff_computedWithin]
  have hParam : (genusPermFamily K 𝒢).IsParamPFamily := by
    refine ⟨PolynomiallyBounded.id.mul PolynomiallyBounded.id, fun m => m,
      PolynomiallyBounded.id, fun n k => ?_⟩
    change ((genusPermFamily K 𝒢).poly n k).totalDegree ≤ n + k
    cases hG : 𝒢 n k with
    | none =>
      rw [genusPermFamily_poly_none K 𝒢 hG]
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, totalDegree_one]; omega
      · simp only [hn, ↓reduceIte, totalDegree_zero]; omega
    | some G =>
      rw [genusPermFamily_poly_some K 𝒢 hG, genusPermPoly_eq, Matrix.permanent]
      refine (totalDegree_finsetSum_le (d := n) fun σ _ =>
        (totalDegree_finsetProd _ _).trans ?_).trans (Nat.le_add_right n k)
      calc ∑ i : Fin n,
            (ribbonAdjMatrix K G.graph G.blackEquiv G.whiteEquiv (σ i) i).totalDegree
          ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
            simp only [ribbonAdjMatrix_apply]
            split_ifs
            · exact le_of_eq (totalDegree_X _)
            · simp
        _ = n := by simp
  refine ⟨hParam, fun n k => 4 ^ k * (5 * (n * n + (3 * n ^ 4 + 4)) + 3) + 1, ?_, fun n k => ?_⟩
  · have hpoly : PolynomiallyBounded (fun n => 5 * (n * n + (3 * n ^ 4 + 4)) + 4) :=
      ((PolynomiallyBounded.const 5).mul
        ((PolynomiallyBounded.id.mul PolynomiallyBounded.id).add
          (((PolynomiallyBounded.const 3).mul (PolynomiallyBounded.id.pow 4)).add
            (PolynomiallyBounded.const 4)))).add (PolynomiallyBounded.const 4)
    refine ⟨fun k => 4 ^ k, fun n => 5 * (n * n + (3 * n ^ 4 + 4)) + 4, hpoly, fun n k => ?_⟩
    have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    nlinarith
  · cases hG : 𝒢 n k with
    | none =>
      rw [genusPermFamily_poly_none K 𝒢 hG]
      split_ifs
      · rw [← map_one (C : K →+* MvPolynomial _ K)]
        exact (computedWithin_C 1).mono (Nat.le_add_left 1 _)
      · rw [← map_zero (C : K →+* MvPolynomial _ K)]
        exact (computedWithin_C 0).mono (Nat.le_add_left 1 _)
    | some G =>
      rw [genusPermFamily_poly_some K 𝒢 hG]
      exact computedWithin_genusPermPoly G

end GalluccioLoebl

end Papers.lipics_ipec_2019_3
