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

public import Papers.lipics_ipec_2019_3.Defs
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Closure Properties, Transitivity, and Basic VW-Hierarchy Lemmas

Formalizes:
- **Lemma 4.9**: `VFPT` (and `VFPT_deg` for degree-parameterized families) is closed under
  fpt-projections, together with a counterexample showing why the degree-parameterization
  hypothesis on `g` is necessary for `VFPT_deg`.
- **Lemma 4.10**: `≤_p^{fpt}` is reflexive and transitive, together with a counterexample showing
  why `n' ≤ r n * s k` is required instead of the literal exact product `n' = r n * s k`.
- **Lemmas 4.12 & 4.13**: `VFPT` is closed under `≤_s^{fpt}`, and `≤_s^{fpt}` is transitive.
- **Lemmas 4.17 & 4.18**: `VFPT` is closed under `≤_c^{fpt}`, and `≤_c^{fpt}` is transitive.
- **Lemma 6.1**: `VFPT = VW[0]` and `VFPT_deg = VW_deg[0]`.
- **Lemma 6.2**: `VW[t] ⊆ VW[t + 1]` and `VW_deg[t] ⊆ VW_deg[t + 1]`.
- **Lemma 6.3**: Completeness collapse lemmas for `VW[t]` and `VW_deg[t]`.
-/

public section

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

variable {K : Type u} [CommSemiring K]

/-! ### Helper lemmas for degree and circuit composition -/

/-- Substituting polynomials of degree at most `B` into a polynomial `P` produces a polynomial of
total degree at most `P.totalDegree * B`. -/
theorem totalDegree_aeval_le_mul {σ τ : Type*} (h : τ → MvPolynomial σ K) (B : ℕ)
    (hB : ∀ i, (h i).totalDegree ≤ B) (P : MvPolynomial τ K) :
    (aeval h P).totalDegree ≤ P.totalDegree * B := by
  classical
  rw [aeval_def, MvPolynomial.eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [algebraMap_eq]
  have hcmul : (C (P.coeff m) * ∏ i ∈ m.support, h i ^ m i).totalDegree ≤
      (∏ i ∈ m.support, h i ^ m i).totalDegree := by
    simpa [totalDegree_C] using totalDegree_mul (C (P.coeff m)) (∏ i ∈ m.support, h i ^ m i)
  refine hcmul.trans ?_
  have hprod : (∏ i ∈ m.support, h i ^ m i).totalDegree ≤ (m.sum fun _ e => e) * B := by
    rw [Finsupp.sum]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (h i ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i * (h i).totalDegree :=
          Finset.sum_le_sum fun i _ => totalDegree_pow _ _
      _ ≤ ∑ i ∈ m.support, m i * B :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hB i)
      _ = (∑ i ∈ m.support, m i) * B := (Finset.sum_mul _ _ _).symm
  exact hprod.trans (Nat.mul_le_mul_right B (le_totalDegree hm))

/-- Composing a circuit `c` with `m` single-output circuits `hs` computes `aeval` of `c`'s
polynomial at the polynomials of `hs`. -/
theorem polynomial_comp_pi {m n p : ℕ} (c : Circuit (arithSignature K) m p)
    (hs : Fin m → Circuit (arithSignature K) n 1) (j : Fin p) :
    (c.comp (Circuit.pi hs)).polynomial j =
      aeval (fun i => (hs i).polynomial 0) (c.polynomial j) := by
  rw [Circuit.aeval_polynomial_mvPolynomial, Circuit.polynomial, Circuit.eval_comp]
  congr 1 with i : 1
  simp [Circuit.eval_pi, Circuit.polynomial]

/-! ### Lemma 4.9 & Lemma 4.10: FPT-projections -/

/-- **Lemma 4.9 (VFPT)**: if `f ∈ VFPT` and a parameterized p-family `g` satisfies `g ≤_p^{fpt} f`,
then `g ∈ VFPT`. -/
theorem VFPT.of_isFptProjection {f g : ParamPolynomialFamily K} (hf : f ∈ VFPT K)
    (hg : g.IsParamPFamily) (hgf : IsFptProjection g f) : g ∈ VFPT K := by
  obtain ⟨⟨hfvars, _⟩, cf, hcfSize, hcfPoly⟩ := hf
  obtain ⟨r, s, t, hr, hproj⟩ := hgf
  have hspec : ∀ n k, ∃ c : Circuit (arithSignature K) (g.vars n) 1,
      c.polynomial 0 = g.poly n k ∧
      ∃ n' ≤ r n * s k, ∃ k' ≤ t k, c.size ≤ f.vars n' + (cf n' k').size := by
    intro n k
    obtain ⟨n', hn', k', hk', ρ, hρ⟩ := hproj n k
    refine ⟨(cf n' k').comp (projectionCircuit ρ), ?_, n', hn', k', hk', ?_⟩
    · rw [polynomial_comp_projectionCircuit, hcfPoly, hρ]
    · rw [Circuit.size_comp]
      exact Nat.add_le_add_right (size_projectionCircuit_le ρ) _
  choose cg hcgPoly hcgBound using hspec
  refine ⟨hg, cg, ?_, hcgPoly⟩
  have hbound : FptBounded (fun n' k' => f.vars n' + (cf n' k').size) :=
    (FptBounded.of_poly hfvars).add hcfSize
  exact hbound.comp_pointwise ((FptBounded.of_poly hr).mul (FptBounded.of_param s)) hcgBound

/-- **Lemma 4.9 (`VFPT_deg`)**: if `f ∈ VFPT_deg` and a degree-parameterized family `g` satisfies
`g ≤_p^{fpt} f`, then `g ∈ VFPT_deg`. -/
theorem VFPTDeg.of_isFptProjection {f g : ParamPolynomialFamily K} (hf : f ∈ VFPTDeg K)
    (hg : g.IsDegreeParameterized) (hgf : IsFptProjection g f) : g ∈ VFPTDeg K :=
  ⟨VFPT.of_isFptProjection hf.1 hg.isParamPFamily hgf, hg⟩

/-- Sharpness witness for Lemma 4.9 (`VFPT_deg`): without assuming that `g` is degree-parameterized,
a parameterized p-family `g ≤_p^{fpt} f` with `f ∈ VFPT_deg` need not be degree-parameterized
(evaluating one variable of `X_0 + X_1` to `1` produces the inhomogeneous polynomial `X_0 + 1`). -/
theorem exists_fptProjection_vfptDeg_not_degParam [Nontrivial K] :
    ∃ f g : ParamPolynomialFamily K,
      f ∈ VFPTDeg K ∧ g.IsParamPFamily ∧ IsFptProjection g f ∧ ¬ g.IsDegreeParameterized := by
  let f : ParamPolynomialFamily K :=
    { vars := fun _ => 2
      poly := fun _ k => (X 0 + X 1 : MvPolynomial (Fin 2) K).homogeneousComponent k }
  let g : ParamPolynomialFamily K :=
    { vars := fun _ => 1
      poly := fun _ k => if k = 1 then X 0 + 1 else 0 }
  have hfDeg : f.IsDegreeParameterized := by
    refine ⟨fun _ => X 0 + X 1, id, ⟨PolynomiallyBounded.const 2, ?_⟩, fun _ _ => rfl⟩
    refine (PolynomiallyBounded.const 1).mono_of_le fun _ => ?_
    exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) (totalDegree_X_le _))
  have hfHom : ∀ k, (X 0 + X 1 : MvPolynomial (Fin 2) K).homogeneousComponent k =
      if k = 1 then X 0 + X 1 else 0 := by
    intro k
    have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
      (isHomogeneous_X K 0).add (isHomogeneous_X K 1)
    by_cases hk : k = 1
    · subst hk
      simp only [↓reduceIte]
      ext d
      rw [coeff_homogeneousComponent]
      split_ifs with hd
      · rfl
      · symm; by_contra hne
        have := h1 hne
        rw [Finsupp.degree_eq_weight_one] at hd
        exact hd this
    · simp only [hk, ↓reduceIte]
      ext d
      rw [coeff_homogeneousComponent]
      simp only [AddMonoidAlgebra.coeff_zero]
      split_ifs with hd
      · by_contra hne
        have := h1 hne
        rw [Finsupp.degree_eq_weight_one] at hd
        exact hk (hd.symm.trans this)
      · rfl
  have hfVFPT : f ∈ VFPT K := by
    rw [mem_VFPT_iff_computedWithin]
    refine ⟨hfDeg.isParamPFamily, fun _ _ => 3, FptBounded.const 3, fun _ k => ?_⟩
    change ComputedWithin ((X 0 + X 1 : MvPolynomial (Fin 2) K).homogeneousComponent k) 3
    rw [hfHom k]
    split_ifs
    · exact (computedWithin_X 0).add (computedWithin_X 1)
    · rw [← map_zero (C : K →+* MvPolynomial (Fin 2) K)]
      exact (computedWithin_C 0).mono (by omega)
  have hgParam : g.IsParamPFamily := by
    refine ⟨PolynomiallyBounded.const 1, fun _ => 1, PolynomiallyBounded.const 1, fun _ k => ?_⟩
    change (if k = 1 then X 0 + 1 else (0 : MvPolynomial (Fin 1) K)).totalDegree ≤ 1
    split_ifs
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le _) (by simp))
    · simp
  have hgf : IsFptProjection g f := by
    refine ⟨fun _ => 0, fun _ => 0, id, PolynomiallyBounded.const 0, fun n k => ?_⟩
    refine ⟨0, le_rfl, k, le_rfl, ?_⟩
    change IsProjection (if k = 1 then X 0 + 1 else 0)
      ((X 0 + X 1 : MvPolynomial (Fin 2) K).homogeneousComponent k)
    rw [hfHom k]
    refine ⟨![Sum.inl 0, Sum.inr 1], ?_⟩
    split_ifs <;> simp
  refine ⟨f, g, ⟨hfVFPT, hfDeg⟩, hgParam, hgf, ?_⟩
  rintro ⟨p, t, _, hpeq⟩
  have h1 : (X 0 + 1 : MvPolynomial (Fin 1) K) = (p 0).homogeneousComponent (t 1) := by
    simpa [g] using hpeq 0 1
  have hhom : (X 0 + 1 : MvPolynomial (Fin 1) K).IsHomogeneous (t 1) := by
    rw [h1]; exact homogeneousComponent_isHomogeneous _ _
  have h0 : (X 0 + 1 : MvPolynomial (Fin 1) K).coeff (0 : Fin 1 →₀ ℕ) = 1 := by
    simp [coeff_X]
  have hX : (X 0 + 1 : MvPolynomial (Fin 1) K).coeff (Finsupp.single (0 : Fin 1) 1) = 1 := by
    simp [coeff_X, coeff_one, eq_comm]
  have hd0 := hhom (d := (0 : Fin 1 →₀ ℕ)) (by rw [h0]; exact one_ne_zero)
  have hd1 := hhom (d := Finsupp.single (0 : Fin 1) 1) (by rw [hX]; exact one_ne_zero)
  simp [Finsupp.weight_apply] at hd0 hd1
  omega

/-- Reflexivity of fpt-projections. -/
theorem IsFptProjection.refl (f : ParamPolynomialFamily K) : IsFptProjection f f :=
  ⟨fun n => n, fun _ => 1, id, PolynomiallyBounded.id,
    fun n k => ⟨n, by simp, k, le_rfl, IsProjection.refl _⟩⟩

/-- **Lemma 4.10**: `≤_p^{fpt}` is transitive. -/
theorem IsFptProjection.trans {f g h : ParamPolynomialFamily K}
    (hfg : IsFptProjection f g) (hgh : IsFptProjection g h) : IsFptProjection f h := by
  obtain ⟨r₁, s₁, t₁, hr₁, h₁⟩ := hfg
  obtain ⟨r₂, s₂, t₂, hr₂, h₂⟩ := hgh
  have hbound : FptBounded (fun n k =>
      (Finset.range (t₁ k + 1)).sup fun k' =>
        (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => r₂ n' * s₂ k') :=
    ((FptBounded.of_poly hr₂).mul (FptBounded.of_param s₂)).comp_le
      ((FptBounded.of_poly hr₁).mul (FptBounded.of_param s₁)) (t := t₁)
  obtain ⟨r, s, hr, hrs⟩ := hbound.exists_poly_mul
  refine ⟨r, s, fun k => FptBounded.paramSup t₂ (t₁ k), hr, fun n k => ?_⟩
  obtain ⟨n₁, hn₁, k₁, hk₁, hp₁⟩ := h₁ n k
  obtain ⟨n₂, hn₂, k₂, hk₂, hp₂⟩ := h₂ n₁ k₁
  refine ⟨n₂, ?_, k₂, hk₂.trans (FptBounded.le_paramSup t₂ hk₁), hp₁.trans hp₂⟩
  refine hn₂.trans (le_trans ?_ (hrs n k))
  refine le_trans ?_ (Finset.le_sup (f := fun k' =>
    (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => r₂ n' * s₂ k')
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁)))
  exact Finset.le_sup (f := fun n' => r₂ n' * s₂ k₁)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁))

/-- Helper: over a nontrivial semiring, `X 0 ^ d` (`d ≥ 1`) is a projection of `X 0 ^ m` only if
`d = m`. -/
private theorem eq_of_isProjection_X_pow [Nontrivial K] {d m : ℕ} (hd : 1 ≤ d)
    (h : IsProjection (X 0 ^ d : MvPolynomial (Fin 1) K) (X 0 ^ m : MvPolynomial (Fin 1) K)) :
    d = m := by
  obtain ⟨ρ, hρ⟩ := h
  rw [map_pow, projection_X] at hρ
  rcases hρ0 : ρ 0 with i | a
  · rw [hρ0, Sum.elim_inl] at hρ
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hdeg := congrArg MvPolynomial.totalDegree hρ
    simpa [totalDegree_X_pow] using hdeg.symm
  · rw [hρ0, Sum.elim_inr] at hρ
    have hpow : (C a : MvPolynomial (Fin 1) K) ^ m = C (a ^ m) := (map_pow C a m).symm
    rw [hpow] at hρ
    have hdeg := congrArg MvPolynomial.totalDegree hρ
    rw [totalDegree_C, totalDegree_X_pow] at hdeg
    omega

/-- Sharpness witness for Lemma 4.10: the literal exact-product variant `n' = r n * s k` of
Definition 4.8 is not transitive, because `n * k + 1` cannot be factored as `R n * S k`. -/
theorem not_trans_isLiteralFptProjection [Nontrivial K] :
    ∃ f g h : ParamPolynomialFamily K,
      f.IsParamPFamily ∧ g.IsParamPFamily ∧ h.IsParamPFamily ∧
      IsLiteralFptProjection f g ∧ IsLiteralFptProjection g h ∧
      ¬ IsLiteralFptProjection f h := by
  let h : ParamPolynomialFamily K := { vars := fun _ => 1, poly := fun m _ => X 0 ^ m }
  let g : ParamPolynomialFamily K := { vars := fun _ => 1, poly := fun m _ => X 0 ^ (m + 1) }
  let f : ParamPolynomialFamily K := { vars := fun _ => 1, poly := fun n k => X 0 ^ (n * k + 1) }
  have hP : h.IsParamPFamily :=
    ⟨PolynomiallyBounded.const 1, id, PolynomiallyBounded.id, fun m k => by
      simp [h, totalDegree_X_pow]⟩
  have gP : g.IsParamPFamily :=
    ⟨PolynomiallyBounded.const 1, fun m => m + 1,
      PolynomiallyBounded.id.add (PolynomiallyBounded.const 1), fun m k => by
      simp [g, totalDegree_X_pow]⟩
  have fP : f.IsParamPFamily :=
    ⟨PolynomiallyBounded.const 1, fun m => m * m + 1,
      (PolynomiallyBounded.id.mul PolynomiallyBounded.id).add (PolynomiallyBounded.const 1),
      fun n k => by
        simp only [f, totalDegree_X_pow]
        nlinarith⟩
  have hfg : IsLiteralFptProjection f g :=
    ⟨id, id, id, PolynomiallyBounded.id, fun n k => ⟨k, le_rfl, IsProjection.refl _⟩⟩
  have hgh : IsLiteralFptProjection g h :=
    ⟨fun m => m + 1, fun _ => 1, id, PolynomiallyBounded.id.add (PolynomiallyBounded.const 1),
      fun m k => ⟨k, le_rfl,
        by simpa [g, h] using IsProjection.refl (X 0 ^ (m + 1) : MvPolynomial (Fin 1) K)⟩⟩
  refine ⟨f, g, h, fP, gP, hP, hfg, hgh, ?_⟩
  rintro ⟨R, S, _, _, hfh⟩
  have heq : ∀ n k, n * k + 1 = R n * S k := fun n k => by
    obtain ⟨k', _, hproj⟩ := hfh n k
    exact eq_of_isProjection_X_pow (by omega) hproj
  have h0 : ∀ k, R 0 * S k = 1 := fun k => (heq 0 k).symm.trans (by simp)
  have hS : ∀ k, S k = 1 := fun k => (mul_eq_one.mp (h0 k)).2
  have h12 : 3 = R 1 := by simpa [hS 2] using heq 1 2
  have h13 : 4 = R 1 := by simpa [hS 3] using heq 1 3
  omega

/-! ### Lemmas 4.12 & 4.13: FPT-substitutions -/

/-- **Lemma 4.12**: if `f ∈ VFPT` and a parameterized p-family `g` satisfies `g ≤_s^{fpt} f`, then
`g ∈ VFPT`. -/
theorem VFPT.of_isFptSubstitution {f g : ParamPolynomialFamily K} (hf : f ∈ VFPT K)
    (hg : g.IsParamPFamily) (hgf : IsFptSubstitution g f) : g ∈ VFPT K := by
  obtain ⟨⟨hfvars, _⟩, cf, hcfSize, hcfPoly⟩ := hf
  obtain ⟨r, s, t, bDeg, bSize, hr, _, hbSize, hsubst⟩ := hgf
  have hspec : ∀ n k, ∃ c : Circuit (arithSignature K) (g.vars n) 1,
      c.polynomial 0 = g.poly n k ∧
      ∃ n' ≤ r n * s k, ∃ k' ≤ t k,
        c.size ≤ f.vars n' * bSize n k + (cf n' k').size := by
    intro n k
    obtain ⟨n', hn', k', hk', h, hEq, _, hCirc⟩ := hsubst n k
    choose ch hchPoly hchSize using hCirc
    refine ⟨(cf n' k').comp (Circuit.pi ch), ?_, n', hn', k', hk', ?_⟩
    · rw [polynomial_comp_pi, hcfPoly]
      simpa [hchPoly] using hEq
    · rw [Circuit.size_comp, Circuit.size_pi]
      refine Nat.add_le_add_right ?_ _
      calc ∑ i : Fin (f.vars n'), (ch i).size
          ≤ ∑ _i : Fin (f.vars n'), bSize n k := Finset.sum_le_sum fun i _ => hchSize i
        _ = f.vars n' * bSize n k := by simp
  choose cg hcgPoly hcgBound using hspec
  refine ⟨hg, cg, ?_, hcgPoly⟩
  have hvarsBound : FptBounded (fun n k =>
      (Finset.range (r n * s k + 1)).sup f.vars) := by
    have := (FptBounded.of_poly hfvars).comp_le
      ((FptBounded.of_poly hr).mul (FptBounded.of_param s)) (t := fun _ => 0)
    exact this.mono_of_le fun n k =>
      Finset.le_sup (f := fun _ => (Finset.range (r n * s k + 1)).sup f.vars)
        (Finset.mem_range.mpr (Nat.zero_lt_succ 0))
  have hcfBound : FptBounded (fun n k =>
      (Finset.range (t k + 1)).sup fun k' =>
        (Finset.range (r n * s k + 1)).sup fun n' => (cf n' k').size) :=
    hcfSize.comp_le ((FptBounded.of_poly hr).mul (FptBounded.of_param s)) (t := t)
  refine ((hvarsBound.mul hbSize).add hcfBound).mono_of_le fun n k => ?_
  obtain ⟨n', hn', k', hk', hle⟩ := hcgBound n k
  refine hle.trans (Nat.add_le_add ?_ ?_)
  · exact Nat.mul_le_mul_right _ (Finset.le_sup (f := f.vars)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn')))
  · refine le_trans ?_ (Finset.le_sup (f := fun k' =>
      (Finset.range (r n * s k + 1)).sup fun n' => (cf n' k').size)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk')))
    exact Finset.le_sup (f := fun n' => (cf n' k').size)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn'))

/-- Reflexivity of fpt-substitutions. -/
theorem IsFptSubstitution.refl (f : ParamPolynomialFamily K) : IsFptSubstitution f f := by
  refine ⟨fun n => n, fun _ => 1, id, fun _ _ => 1, fun _ _ => 0,
    PolynomiallyBounded.id, FptBounded.const 1, FptBounded.const 0, fun n k => ?_⟩
  refine ⟨n, by simp, k, le_rfl, X, aeval_X_left_apply _, fun i => totalDegree_X_le i, fun i => ?_⟩
  exact ⟨Circuit.wiring _ (fun _ => i), rfl, le_rfl⟩

/-- Every fpt-projection is an fpt-substitution. -/
theorem IsFptProjection.to_isFptSubstitution {f g : ParamPolynomialFamily K}
    (h : IsFptProjection f g) : IsFptSubstitution f g := by
  obtain ⟨r, s, t, hr, hproj⟩ := h
  refine ⟨r, s, t, fun _ _ => 1, fun _ _ => 1, hr, FptBounded.const 1, FptBounded.const 1,
    fun n k => ?_⟩
  obtain ⟨n', hn', k', hk', ρ, hρ⟩ := hproj n k
  refine ⟨n', hn', k', hk', fun i => Sum.elim X C (ρ i), hρ, fun i => ?_, fun i => ?_⟩
  · rcases hρi : ρ i with j | a
    · dsimp only; rw [hρi]; simpa using totalDegree_X_le (R := K) j
    · dsimp only; rw [hρi]; simp [totalDegree_C]
  · rcases hρi : ρ i with j | a
    · exact ⟨Circuit.wiring _ (fun _ => j), by simp [Circuit.polynomial, hρi], by simp⟩
    · exact ⟨Circuit.oneGate (.const a) Fin.elim0, by simp [Circuit.polynomial, hρi], le_rfl⟩

/-- **Lemma 4.13**: `≤_s^{fpt}` is transitive (provided the intermediate family `g` has
polynomially bounded variable count, as in Definition 4.11). -/
theorem IsFptSubstitution.trans {f g h : ParamPolynomialFamily K}
    (hgvars : PolynomiallyBounded g.vars)
    (hfg : IsFptSubstitution f g) (hgh : IsFptSubstitution g h) : IsFptSubstitution f h := by
  obtain ⟨r₁, s₁, t₁, bDeg₁, bSize₁, hr₁, hbDeg₁, hbSize₁, h₁⟩ := hfg
  obtain ⟨r₂, s₂, t₂, bDeg₂, bSize₂, hr₂, hbDeg₂, hbSize₂, h₂⟩ := hgh
  have hM : FptBounded (fun n k => r₁ n * s₁ k) :=
    (FptBounded.of_poly hr₁).mul (FptBounded.of_param s₁)
  have hIdxBound : FptBounded (fun n k =>
      (Finset.range (t₁ k + 1)).sup fun k' =>
        (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => r₂ n' * s₂ k') :=
    ((FptBounded.of_poly hr₂).mul (FptBounded.of_param s₂)).comp_le hM (t := t₁)
  obtain ⟨r, s, hr, hrs⟩ := hIdxBound.exists_poly_mul
  let bDeg₂' : ℕ → ℕ → ℕ := fun n k =>
    (Finset.range (t₁ k + 1)).sup fun k' =>
      (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => bDeg₂ n' k'
  let bSize₂' : ℕ → ℕ → ℕ := fun n k =>
    (Finset.range (t₁ k + 1)).sup fun k' =>
      (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => bSize₂ n' k'
  let bVars' : ℕ → ℕ → ℕ := fun n k =>
    (Finset.range (r₁ n * s₁ k + 1)).sup g.vars
  have hbDeg₂' : FptBounded bDeg₂' := hbDeg₂.comp_le hM (t := t₁)
  have hbSize₂' : FptBounded bSize₂' := hbSize₂.comp_le hM (t := t₁)
  have hbVars' : FptBounded bVars' := by
    have := (FptBounded.of_poly hgvars).comp_le hM (t := fun _ => 0)
    exact this.mono_of_le fun n k =>
      Finset.le_sup (f := fun _ => (Finset.range (r₁ n * s₁ k + 1)).sup g.vars)
        (Finset.mem_range.mpr (Nat.zero_lt_succ 0))
  refine ⟨r, s, fun k => FptBounded.paramSup t₂ (t₁ k),
    fun n k => bDeg₂' n k * bDeg₁ n k,
    fun n k => bVars' n k * bSize₁ n k + bSize₂' n k,
    hr, hbDeg₂'.mul hbDeg₁, (hbVars'.mul hbSize₁).add hbSize₂', fun n k => ?_⟩
  obtain ⟨n₁, hn₁, k₁, hk₁, u, huEq, huDeg, huCirc⟩ := h₁ n k
  obtain ⟨n₂, hn₂, k₂, hk₂, v, hvEq, hvDeg, hvCirc⟩ := h₂ n₁ k₁
  choose cu hcuPoly hcuSize using huCirc
  choose cv hcvPoly hcvSize using hvCirc
  refine ⟨n₂, ?_, k₂, hk₂.trans (FptBounded.le_paramSup t₂ hk₁),
    fun i => aeval u (v i), ?_, fun i => ?_, fun i => ?_⟩
  · refine hn₂.trans (le_trans ?_ (hrs n k))
    refine le_trans ?_ (Finset.le_sup (f := fun k' =>
      (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => r₂ n' * s₂ k')
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁)))
    exact Finset.le_sup (f := fun n' => r₂ n' * s₂ k₁)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁))
  · have hcomp : aeval (fun i => aeval u (v i)) (h.poly n₂ k₂) =
        aeval u (aeval v (h.poly n₂ k₂)) := by
      change (aeval (fun i => aeval u (v i))) (h.poly n₂ k₂) =
        ((aeval u).comp (aeval v)) (h.poly n₂ k₂)
      congr 1
      exact algHom_ext fun i => by simp
    rw [hcomp, hvEq, huEq]
  · refine (totalDegree_aeval_le_mul u (bDeg₁ n k) huDeg (v i)).trans ?_
    refine Nat.mul_le_mul_right _ ((hvDeg i).trans ?_)
    refine le_trans ?_ (Finset.le_sup (f := fun k' =>
      (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => bDeg₂ n' k')
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁)))
    exact Finset.le_sup (f := fun n' => bDeg₂ n' k₁)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁))
  · refine ⟨(cv i).comp (Circuit.pi cu), ?_, ?_⟩
    · rw [polynomial_comp_pi, hcvPoly i]
      have hfun : (fun j => (cu j).polynomial 0) = u := funext hcuPoly
      rw [hfun]
    · rw [Circuit.size_comp, Circuit.size_pi]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ j : Fin (g.vars n₁), (cu j).size
            ≤ ∑ _j : Fin (g.vars n₁), bSize₁ n k := Finset.sum_le_sum fun j _ => hcuSize j
          _ = g.vars n₁ * bSize₁ n k := by simp
          _ ≤ bVars' n k * bSize₁ n k :=
              Nat.mul_le_mul_right _ (Finset.le_sup (f := g.vars)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁)))
      · refine (hcvSize i).trans ?_
        refine le_trans ?_ (Finset.le_sup (f := fun k' =>
          (Finset.range (r₁ n * s₁ k + 1)).sup fun n' => bSize₂ n' k')
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₁)))
        exact Finset.le_sup (f := fun n' => bSize₂ n' k₁)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn₁))

/-! ### Program appending and oracle-gate inlining (Lemmas 4.17 & 4.18) -/

section ProgramAppend

variable {σ : Signature}

/-- Widen a wire in a program of `g₁` gates into one of `g₁ + g₂` gates. -/
private def wireCastAdd {m g₁ : ℕ} (g₂ : ℕ) : Wire m g₁ → Wire m (g₁ + g₂)
  | .input i => .input i
  | .gate j => .gate (Fin.castAdd g₂ j)

/-- Map wires of a subprogram with `r` inputs and `k` gates into a larger program with `g₁ + k`
gates, routing subprogram inputs through `w`. -/
private def wireShift {m r g₁ k : ℕ} (w : Fin r → Wire m g₁) : Wire r k → Wire m (g₁ + k)
  | .input i => wireCastAdd k (w i)
  | .gate j => .gate (Fin.natAdd g₁ j)

/-- Append `p₂` onto `p₁`, wiring the inputs of `p₂` to `w`. -/
private def appendWithProgram {m r g₁ : ℕ} (p₁ : Program σ m g₁) (w : Fin r → Wire m g₁) :
    {g₂ : ℕ} → Program σ r g₂ → Program σ m (g₁ + g₂)
  | 0, .empty => p₁
  | _ + 1, .gate q line =>
      (appendWithProgram p₁ w q).gate (line.mapWires (wireShift w))

private theorem trace_gate_gate_castSucc {U : Type*} (I : Interpretation σ U)
    {m k : ℕ} (p : Program σ m k) (line : Line σ m k) (x : Fin m → U) (j : Fin k) :
    (p.gate line).trace I x (.gate j.castSucc) = p.trace I x (.gate j) :=
  Program.trace_gate_castSucc p line I x (.gate j)

private theorem trace_appendWithProgram_left {U : Type*} (I : Interpretation σ U)
    {m r g₁ g₂ : ℕ} (p₁ : Program σ m g₁) (w : Fin r → Wire m g₁) (p₂ : Program σ r g₂)
    (x : Fin m → U) (u : Wire m g₁) :
    (appendWithProgram p₁ w p₂).trace I x (wireCastAdd g₂ u) = p₁.trace I x u := by
  induction p₂ with
  | empty =>
    cases u with
    | input i => rfl
    | gate j => rfl
  | @gate k q line ih =>
    have hcast : wireCastAdd (k + 1) u = (wireCastAdd k u).castSucc := by
      cases u <;> rfl
    rw [appendWithProgram, hcast, Program.trace_gate_castSucc, ih]

private theorem trace_appendWithProgram_right {U : Type*} (I : Interpretation σ U)
    {m r g₁ g₂ : ℕ} (p₁ : Program σ m g₁) (w : Fin r → Wire m g₁) (p₂ : Program σ r g₂)
    (x : Fin m → U) (u : Wire r g₂) :
    (appendWithProgram p₁ w p₂).trace I x (wireShift w u) =
      p₂.trace I (fun i => p₁.trace I x (w i)) u := by
  induction p₂ with
  | empty =>
    cases u with
    | input i => exact trace_appendWithProgram_left I p₁ w .empty x (w i)
    | gate j => exact j.elim0
  | @gate k q line ih =>
    cases u with
    | input i =>
      exact trace_appendWithProgram_left I p₁ w (q.gate line) x (w i)
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · change (appendWithProgram p₁ w (q.gate line)).trace I x (.gate (Fin.last (g₁ + k))) = _
        rw [appendWithProgram, Program.trace_gate_last, Program.trace_gate_last]
        congr 1 with a : 1
        exact ih (line.wires a)
      · have hstep : wireShift w (.gate j'.castSucc) = (wireShift w (.gate j')).castSucc := rfl
        rw [hstep, appendWithProgram, Program.trace_gate_castSucc, trace_gate_gate_castSucc, ih]

private theorem sum_cost_gate {m k : ℕ} (cost : σ.Op → ℕ)
    (p : Program σ m k) (line : Line σ m k) :
    (∑ idx : Fin (k + 1), cost ((p.gate line).lines idx).op) =
      (∑ idx : Fin k, cost (p.lines idx).op) + cost line.op := by
  rw [Fin.sum_univ_castSucc]
  simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]

private theorem sum_cost_appendWithProgram {m r g₁ g₂ : ℕ} (cost : σ.Op → ℕ)
    (p₁ : Program σ m g₁) (w : Fin r → Wire m g₁) (p₂ : Program σ r g₂) :
    ∑ idx : Fin (g₁ + g₂), cost ((appendWithProgram p₁ w p₂).lines idx).op =
      (∑ idx : Fin g₁, cost (p₁.lines idx).op) + (∑ idx : Fin g₂, cost (p₂.lines idx).op) := by
  induction p₂ with
  | empty => simp [appendWithProgram]
  | @gate k q line ih =>
    rw [appendWithProgram]
    change (∑ idx : Fin ((g₁ + k) + 1),
        cost (((appendWithProgram p₁ w q).gate (line.mapWires (wireShift w))).lines idx).op) = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]
    rw [ih, Nat.add_assoc]

private theorem op_lines_mapOp {σ₁ σ₂ : Signature} (f : σ₁.Hom σ₂) {m g : ℕ}
    (p : Program σ₁ m g) (idx : Fin g) :
    ((p.mapOp f).lines idx).op = f.toFun (p.lines idx).op := by
  induction p with
  | empty => exact idx.elim0
  | @gate k q line ih =>
    induction idx using Fin.lastCases with
    | last => simp [Program.mapOp]
    | cast j =>
      simp only [Program.mapOp, Program.mapLines, Program.lines_gate_castSucc]
      exact ih j

end ProgramAppend

/-- Generic oracle-gate inlining: given an oracle circuit `c` over `g` and a target signature `σ`
carrying `add`, `mul`, `const` gates plus a circuit `sub i j` computing each `g.poly i j`,
produce a single `σ`-circuit computing the exact same polynomial with bounded total gate cost. -/
private theorem inlineOracleCircuit {g : ParamPolynomialFamily K} {nB kB m : ℕ}
    {σ : Signature} (I : Interpretation σ (MvPolynomial (Fin m) K))
    (cost : σ.Op → ℕ)
    (opAdd opMul : σ.Op) (opConst : K → σ.Op)
    (hAddAr : σ.Arity opAdd = 2) (hMulAr : σ.Arity opMul = 2)
    (hConstAr : ∀ a, σ.Arity (opConst a) = 0)
    (hAddEval : ∀ x, I opAdd x = x (Fin.cast hAddAr.symm 0) + x (Fin.cast hAddAr.symm 1))
    (hMulEval : ∀ x, I opMul x = x (Fin.cast hMulAr.symm 0) * x (Fin.cast hMulAr.symm 1))
    (hConstEval : ∀ a x, I (opConst a) x = C a)
    (hAddCost : cost opAdd ≤ 1) (hMulCost : cost opMul ≤ 1) (hConstCost : ∀ a, cost (opConst a) ≤ 1)
    (sub : ∀ (i : Fin (nB + 1)) (_j : Fin (kB + 1)), Circuit σ (g.vars i.val) 1)
    (hSubEval : ∀ i j (x : Fin (g.vars i.val) → MvPolynomial (Fin m) K),
      (sub i j).eval I x 0 = aeval x (g.poly i.val j.val))
    (M : ℕ)
    (hSubCost : ∀ i j, ∑ idx : Fin (sub i j).size, cost ((sub i j).program.lines idx).op ≤ M)
    (c : Circuit (paramOracleSignature g nB kB) m 1) :
    ∃ d : Circuit σ m 1,
      d.eval I X 0 = oracleCircuitPoly c 0 ∧
      (∑ idx : Fin d.size, cost (d.program.lines idx).op) ≤ c.size * (M + 1) := by
  suffices hprog : ∀ {gCount : ℕ} (p : Program (paramOracleSignature g nB kB) m gCount),
      ∃ (G : ℕ) (q : Program σ m G) (φ : Wire m gCount → Wire m G),
        (∀ w, q.trace I X (φ w) = p.trace (paramOracleInterp g nB kB m) X w) ∧
        (∑ idx : Fin G, cost (q.lines idx).op) ≤ gCount * (M + 1) by
    obtain ⟨G, q, φ, hφ, hcost⟩ := hprog c.program
    exact ⟨⟨q, fun _ => φ (c.outputs 0)⟩, hφ (c.outputs 0), hcost⟩
  intro gCount p
  induction p with
  | empty =>
    exact ⟨0, .empty, id, fun w => by cases w with | input i => rfl | gate j => exact j.elim0,
      by simp⟩
  | @gate k p line ih =>
    obtain ⟨G, q, φ, hφ, hcost⟩ := ih
    rcases line with ⟨op, wires⟩
    cases op with
    | add =>
      let l' : Line σ m G := ⟨opAdd, fun a => φ (wires (Fin.cast hAddAr a))⟩
      refine ⟨G + 1, q.gate l', fun w => match w with
        | .input i => (φ (.input i)).castSucc
        | .gate j => Fin.lastCases (.gate (Fin.last G)) (fun j' => (φ (.gate j')).castSucc) j,
        ?_, ?_⟩
      · intro w
        cases w with
        | input i =>
          rw [Program.trace_gate_castSucc, hφ, Program.trace_input, Program.trace_input]
        | gate j =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.lastCases_last]
            rw [Program.trace_gate_last, Program.trace_gate_last]
            change I opAdd (fun a => q.trace I X (φ (wires (Fin.cast hAddAr a)))) = _
            rw [hAddEval]
            simp [hφ]
          · simp only [Fin.lastCases_castSucc]
            rw [Program.trace_gate_castSucc, trace_gate_gate_castSucc, hφ]
      · rw [sum_cost_gate]
        have : cost l'.op ≤ 1 := hAddCost
        nlinarith
    | mul =>
      let l' : Line σ m G := ⟨opMul, fun a => φ (wires (Fin.cast hMulAr a))⟩
      refine ⟨G + 1, q.gate l', fun w => match w with
        | .input i => (φ (.input i)).castSucc
        | .gate j => Fin.lastCases (.gate (Fin.last G)) (fun j' => (φ (.gate j')).castSucc) j,
        ?_, ?_⟩
      · intro w
        cases w with
        | input i =>
          rw [Program.trace_gate_castSucc, hφ, Program.trace_input, Program.trace_input]
        | gate j =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.lastCases_last]
            rw [Program.trace_gate_last, Program.trace_gate_last]
            change I opMul (fun a => q.trace I X (φ (wires (Fin.cast hMulAr a)))) = _
            rw [hMulEval]
            simp [hφ]
          · simp only [Fin.lastCases_castSucc]
            rw [Program.trace_gate_castSucc, trace_gate_gate_castSucc, hφ]
      · rw [sum_cost_gate]
        have : cost l'.op ≤ 1 := hMulCost
        nlinarith
    | const a =>
      let l' : Line σ m G := ⟨opConst a, fun idx => Fin.elim0 (Fin.cast (hConstAr a) idx)⟩
      refine ⟨G + 1, q.gate l', fun w => match w with
        | .input i => (φ (.input i)).castSucc
        | .gate j => Fin.lastCases (.gate (Fin.last G)) (fun j' => (φ (.gate j')).castSucc) j,
        ?_, ?_⟩
      · intro w
        cases w with
        | input i =>
          rw [Program.trace_gate_castSucc, hφ, Program.trace_input, Program.trace_input]
        | gate j =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.lastCases_last]
            rw [Program.trace_gate_last, Program.trace_gate_last]
            change I (opConst a) _ = _
            rw [hConstEval]
            rfl
          · simp only [Fin.lastCases_castSucc]
            rw [Program.trace_gate_castSucc, trace_gate_gate_castSucc, hφ]
      · rw [sum_cost_gate]
        have : cost l'.op ≤ 1 := hConstCost a
        nlinarith
    | oracle i j =>
      let sc := sub i j
      let wIn : Fin (g.vars i.val) → Wire m G := fun a => φ (wires a)
      let q' := appendWithProgram q wIn sc.program
      refine ⟨G + sc.size, q', fun w => match w with
        | .input idx => wireCastAdd sc.size (φ (.input idx))
        | .gate idx => Fin.lastCases (wireShift wIn (sc.outputs 0))
            (fun j' => wireCastAdd sc.size (φ (.gate j'))) idx,
        ?_, ?_⟩
      · intro w
        cases w with
        | input idx =>
          rw [trace_appendWithProgram_left, hφ, Program.trace_input, Program.trace_input]
        | gate idx =>
          refine Fin.lastCases ?_ (fun j' => ?_) idx
          · simp only [Fin.lastCases_last]
            rw [trace_appendWithProgram_right, Program.trace_gate_last]
            have hev := hSubEval i j (fun a => q.trace I X (wIn a))
            simpa only [Circuit.eval, Function.comp_apply, wIn, hφ, paramOracleInterp_oracle]
              using hev
          · simp only [Fin.lastCases_castSucc]
            rw [trace_appendWithProgram_left, trace_gate_gate_castSucc, hφ]
      · rw [sum_cost_appendWithProgram]
        have hsc := hSubCost i j
        nlinarith

private theorem circuit_size_le_oracleCircuitSize {g : ParamPolynomialFamily K} {nB kB m p : ℕ}
    (c : Circuit (paramOracleSignature g nB kB) m p) : c.size ≤ oracleCircuitSize c := by
  calc c.size = ∑ _idx : Fin c.size, 1 := by simp
    _ ≤ ∑ idx : Fin c.size, ParamOracleOp.cost (c.program.lines idx).op := by
        refine Finset.sum_le_sum fun idx _ => ?_
        cases (c.program.lines idx).op <;> simp

/-- **Lemma 4.17**: if `f ∈ VFPT` and a parameterized p-family `g` satisfies `g ≤_c^{fpt} f`, then
`g ∈ VFPT`. -/
theorem VFPT.of_isFptCReduction {f g : ParamPolynomialFamily K} (hf : f ∈ VFPT K)
    (hg : g.IsParamPFamily) (hgf : IsFptCReduction g f) : g ∈ VFPT K := by
  obtain ⟨_, cf, hcfSize, hcfPoly⟩ := hf
  obtain ⟨q, s, t, hq, cg, hcgSize, hcgPoly⟩ := hgf
  let M : ℕ → ℕ → ℕ := fun n k =>
    (Finset.range (t k + 1)).sup fun j =>
      (Finset.range (q n * s k + 1)).sup fun i => (cf i j).size
  have hM : FptBounded M :=
    hcfSize.comp_le ((FptBounded.of_poly hq).mul (FptBounded.of_param s)) (t := t)
  have hspec : ∀ n k, ∃ d : Circuit (arithSignature K) (g.vars n) 1,
      d.polynomial 0 = g.poly n k ∧ d.size ≤ (cg n k).size * (M n k + 1) := by
    intro n k
    obtain ⟨d, hdEval, hdCost⟩ := inlineOracleCircuit (g := f) (nB := q n * s k) (kB := t k)
      (m := g.vars n) (I := arithInterpretationWith K C) (cost := fun _ => 1)
      .add .mul .const rfl rfl (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      le_rfl le_rfl (fun _ => le_rfl)
      (fun i j => cf i.val j.val)
      (fun i j x => by
        rw [← Circuit.aeval_polynomial_mvPolynomial, hcfPoly])
      (M n k)
      (fun i j => by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        refine le_trans ?_ (Finset.le_sup (f := fun j' =>
          (Finset.range (q n * s k + 1)).sup fun i' => (cf i' j').size)
          (Finset.mem_range.mpr j.isLt))
        exact Finset.le_sup (f := fun i' => (cf i' j.val).size) (Finset.mem_range.mpr i.isLt))
      (cg n k)
    refine ⟨d, hdEval.trans (hcgPoly n k), ?_⟩
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      using hdCost
  choose cd hcdPoly hcdSize using hspec
  refine ⟨hg, cd, ?_, hcdPoly⟩
  exact (hcgSize.mul (hM.add (FptBounded.const 1))).mono_of_le fun n k =>
    (hcdSize n k).trans (Nat.mul_le_mul_right _ (circuit_size_le_oracleCircuitSize _))

/-- Evaluating an oracle circuit commutes with ring homomorphisms `aeval x` on its polynomial
interpretation. -/
private theorem oracleCircuit_eval_aeval {h : ParamPolynomialFamily K} {nB kB m r : ℕ}
    (c : Circuit (paramOracleSignature h nB kB) r 1) (x : Fin r → MvPolynomial (Fin m) K) :
    c.eval (paramOracleInterp h nB kB m) x 0 = aeval x (oracleCircuitPoly c 0) := by
  let hom : Homomorphism (paramOracleInterp h nB kB r) (paramOracleInterp h nB kB m) :=
    ⟨aeval x, fun op args => by
      cases op with
      | add => simp
      | mul => simp
      | const a => simp
      | oracle i j =>
        simp only [paramOracleInterp_oracle]
        change ((aeval x).comp (aeval args)) (h.poly i.val j.val) = _
        congr 1
        exact algHom_ext fun a => by simp⟩
  have hmap := congrFun (c.map_eval hom X) 0
  simpa only [oracleCircuitPoly_eq_eval, hom, Function.comp_def, aeval_X] using hmap.symm

/-- Embed an oracle circuit with bounds `(nB₁, kB₁)` into larger bounds `(nB₂, kB₂)`. -/
private def widenOracleOp {h : ParamPolynomialFamily K} {nB₁ kB₁ nB₂ kB₂ : ℕ}
    (hn : nB₁ ≤ nB₂) (hk : kB₁ ≤ kB₂) :
    (paramOracleSignature h nB₁ kB₁).Hom (paramOracleSignature h nB₂ kB₂) where
  toFun
    | .add => .add
    | .mul => .mul
    | .const a => .const a
    | .oracle i j => .oracle ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  arity_eq op := by cases op <;> rfl

private theorem widenOracleOp_cost {h : ParamPolynomialFamily K} {nB₁ kB₁ nB₂ kB₂ : ℕ}
    (hn : nB₁ ≤ nB₂) (hk : kB₁ ≤ kB₂) (op : ParamOracleOp K h nB₁ kB₁) :
    ParamOracleOp.cost ((widenOracleOp hn hk).toFun op) = ParamOracleOp.cost op := by
  cases op <;> rfl

private theorem widenOracleOp_eval {h : ParamPolynomialFamily K} {nB₁ kB₁ nB₂ kB₂ m r : ℕ}
    (hn : nB₁ ≤ nB₂) (hk : kB₁ ≤ kB₂) (c : Circuit (paramOracleSignature h nB₁ kB₁) r 1)
    (x : Fin r → MvPolynomial (Fin m) K) :
    (c.mapOp (widenOracleOp hn hk)).eval (paramOracleInterp h nB₂ kB₂ m) x 0 =
      c.eval (paramOracleInterp h nB₁ kB₁ m) x 0 := by
  have : (widenOracleOp hn hk).Preserves (paramOracleInterp h nB₁ kB₁ m)
      (paramOracleInterp h nB₂ kB₂ m) :=
    ⟨fun op args => by cases op <;> rfl⟩
  exact congrFun (c.eval_mapOp (φ := widenOracleOp hn hk) x) 0

private theorem widenOracleOp_size {h : ParamPolynomialFamily K} {nB₁ kB₁ nB₂ kB₂ r : ℕ}
    (hn : nB₁ ≤ nB₂) (hk : kB₁ ≤ kB₂) (c : Circuit (paramOracleSignature h nB₁ kB₁) r 1) :
    oracleCircuitSize (c.mapOp (widenOracleOp hn hk)) = oracleCircuitSize c := by
  rw [oracleCircuitSize_eq_sum, oracleCircuitSize_eq_sum]
  change ∑ idx : Fin c.size,
      ParamOracleOp.cost (((c.program.mapOp (widenOracleOp hn hk)).lines idx).op) =
    ∑ idx : Fin c.size, ParamOracleOp.cost (c.program.lines idx).op
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [op_lines_mapOp, widenOracleOp_cost]

/-- Reflexivity of fpt-c-reductions. -/
theorem IsFptCReduction.refl (f : ParamPolynomialFamily K) (hfvars : PolynomiallyBounded f.vars) :
    IsFptCReduction f f := by
  refine ⟨fun n => n, fun _ => 1, fun k => k, PolynomiallyBounded.id,
    fun n k => Circuit.oneGate (.oracle ⟨n, by simp⟩ ⟨k, Nat.lt_succ_self k⟩) id, ?_,
    fun n k => ?_⟩
  · refine ((FptBounded.of_poly hfvars).add (FptBounded.const 1)).mono_of_le fun n k => ?_
    rw [oracleCircuitSize_eq_sum]
    let g0 : Circuit (paramOracleSignature f (n * 1) k) (f.vars n) 1 :=
      Circuit.oneGate (.oracle ⟨n, by simp⟩ ⟨k, Nat.lt_succ_self k⟩) id
    change (∑ idx : Fin 1, ParamOracleOp.cost (g0.program.lines idx).op) ≤ f.vars n + 1
    rw [Fin.sum_univ_one]
    rfl
  · simp [oracleCircuitPoly_eq_eval, Circuit.eval_oneGate, aeval_X_left_apply]

/-- Lift a standard arithmetic circuit into an oracle circuit with the same polynomial and size. -/
private def liftArithToOracle {g : ParamPolynomialFamily K} {nB kB : ℕ} :
    (arithSignature K).Hom (paramOracleSignature g nB kB) where
  toFun
    | .add => .add
    | .mul => .mul
    | .const a => .const a
  arity_eq op := by cases op <;> rfl

private theorem liftArithToOracle_poly {g : ParamPolynomialFamily K} {nB kB m : ℕ}
    (c : Circuit (arithSignature K) m 1) :
    oracleCircuitPoly (c.mapOp (liftArithToOracle (g := g) (nB := nB) (kB := kB))) 0 =
      c.polynomial 0 := by
  have : (liftArithToOracle (g := g) (nB := nB) (kB := kB)).Preserves
      (arithInterpretationWith K C) (paramOracleInterp g nB kB m) :=
    ⟨fun op args => by cases op <;> rfl⟩
  exact congrFun (c.eval_mapOp (φ := liftArithToOracle (g := g) (nB := nB) (kB := kB)) X) 0

private theorem liftArithToOracle_size {g : ParamPolynomialFamily K} {nB kB m : ℕ}
    (c : Circuit (arithSignature K) m 1) :
    oracleCircuitSize (c.mapOp (liftArithToOracle (g := g) (nB := nB) (kB := kB))) = c.size := by
  rw [oracleCircuitSize_eq_sum]
  change ∑ idx : Fin c.size,
      ParamOracleOp.cost (((c.program.mapOp liftArithToOracle).lines idx).op) = c.size
  calc ∑ idx : Fin c.size,
        ParamOracleOp.cost (((c.program.mapOp liftArithToOracle).lines idx).op)
      = ∑ _idx : Fin c.size, 1 := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [op_lines_mapOp]
        cases (c.program.lines idx).op <;> rfl
    _ = c.size := by simp

/-- Every fpt-substitution is an fpt-c-reduction (when `g` has polynomially bounded variable
count). -/
theorem IsFptSubstitution.to_isFptCReduction {f g : ParamPolynomialFamily K}
    (hgvars : PolynomiallyBounded g.vars) (h : IsFptSubstitution f g) : IsFptCReduction f g := by
  obtain ⟨r, s, t, _, bSize, hr, _, hbSize, hsubst⟩ := h
  have hspec : ∀ n k, ∃ c : Circuit (paramOracleSignature g (r n * s k) (t k)) (f.vars n) 1,
      oracleCircuitPoly c 0 = f.poly n k ∧
      ∃ n' ≤ r n * s k, oracleCircuitSize c ≤ g.vars n' * bSize n k + (g.vars n' + 1) := by
    intro n k
    obtain ⟨n', hn', k', hk', hs, hEq, _, hCirc⟩ := hsubst n k
    choose ch hchPoly hchSize using hCirc
    -- Build sequentially via `appendWithProgram` for all `g.vars n'` inputs, then 1 oracle gate
    suffices hbuild : ∀ (len : ℕ) (sub : Fin len → Circuit (arithSignature K) (f.vars n) 1),
        (∀ i, (sub i).size ≤ bSize n k) →
        ∃ (G : ℕ) (p : Program (paramOracleSignature g (r n * s k) (t k)) (f.vars n) G)
          (outs : Fin len → Wire (f.vars n) G),
          (∀ i, p.trace (paramOracleInterp g (r n * s k) (t k) (f.vars n)) X (outs i) =
            (sub i).polynomial 0) ∧
          (∑ idx : Fin G, ParamOracleOp.cost (p.lines idx).op) ≤ len * bSize n k by
      obtain ⟨G, p, outs, houts, hcost⟩ := hbuild (g.vars n') ch hchSize
      let oLine : Line (paramOracleSignature g (r n * s k) (t k)) (f.vars n) G :=
        ⟨.oracle ⟨n', Nat.lt_succ_of_le hn'⟩ ⟨k', Nat.lt_succ_of_le hk'⟩, outs⟩
      refine ⟨⟨p.gate oLine, fun _ => .gate (Fin.last G)⟩, ?_, n', hn', ?_⟩
      · rw [oracleCircuitPoly_eq_eval, Circuit.eval, Function.comp_apply, Program.trace_gate_last]
        change aeval (fun i => p.trace _ X (outs i)) (g.poly n' k') = f.poly n k
        simp only [houts, hchPoly, hEq]
      · rw [oracleCircuitSize_eq_sum]
        change ∑ idx : Fin (G + 1), ParamOracleOp.cost ((p.gate oLine).lines idx).op ≤ _
        rw [sum_cost_gate]
        exact Nat.add_le_add hcost le_rfl
    intro len sub hsub
    induction len with
    | zero =>
      exact ⟨0, .empty, Fin.elim0, fun i => i.elim0, by simp⟩
    | succ len ih =>
      obtain ⟨G, p, outs, houts, hcost⟩ :=
        ih (fun i => sub i.castSucc) (fun i => hsub i.castSucc)
      let cLast := (sub (Fin.last len)).mapOp
        (liftArithToOracle (g := g) (nB := r n * s k) (kB := t k))
      let p' := appendWithProgram p (fun i => Wire.input i) cLast.program
      refine ⟨G + cLast.size, p',
        Fin.lastCases (wireShift (fun i => Wire.input i) (cLast.outputs 0))
          (fun i => wireCastAdd cLast.size (outs i)), ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          rw [trace_appendWithProgram_right]
          have hpol := liftArithToOracle_poly (g := g) (nB := r n * s k) (kB := t k)
            (sub (Fin.last len))
          simpa only [oracleCircuitPoly_eq_eval, Circuit.eval, Function.comp_apply,
            Program.trace_input] using hpol
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          rw [trace_appendWithProgram_left, houts j]
      · rw [sum_cost_appendWithProgram]
        have hsz : ∑ idx : Fin cLast.size, ParamOracleOp.cost (cLast.program.lines idx).op =
            (sub (Fin.last len)).size := liftArithToOracle_size (sub (Fin.last len))
        rw [hsz]
        have hle := hsub (Fin.last len)
        rw [Nat.succ_mul]
        omega
  choose cc hccPoly hccBound using hspec
  refine ⟨r, s, t, hr, cc, ?_, hccPoly⟩
  have hM : FptBounded (fun n k => r n * s k) :=
    (FptBounded.of_poly hr).mul (FptBounded.of_param s)
  have hV : FptBounded (fun n k => (Finset.range (r n * s k + 1)).sup g.vars) := by
    have := (FptBounded.of_poly hgvars).comp_le hM (t := fun _ => 0)
    exact this.mono_of_le fun n k =>
      Finset.le_sup (f := fun _ => (Finset.range (r n * s k + 1)).sup g.vars)
        (Finset.mem_range.mpr (Nat.zero_lt_succ 0))
  refine ((hV.mul hbSize).add (hV.add (FptBounded.const 1))).mono_of_le fun n k => ?_
  obtain ⟨n', hn', hle⟩ := hccBound n k
  have hvle : g.vars n' ≤ (Finset.range (r n * s k + 1)).sup g.vars :=
    Finset.le_sup (f := g.vars) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn'))
  exact hle.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hvle) (Nat.add_le_add_right hvle 1))

/-- **Lemma 4.18**: `≤_c^{fpt}` is transitive. -/
theorem IsFptCReduction.trans {f g h : ParamPolynomialFamily K}
    (hfg : IsFptCReduction f g) (hgh : IsFptCReduction g h) : IsFptCReduction f h := by
  obtain ⟨q₁, s₁, t₁, hq₁, c₁, hc₁Size, hc₁Poly⟩ := hfg
  obtain ⟨q₂, s₂, t₂, hq₂, c₂, hc₂Size, hc₂Poly⟩ := hgh
  have hM₁ : FptBounded (fun n k => q₁ n * s₁ k) :=
    (FptBounded.of_poly hq₁).mul (FptBounded.of_param s₁)
  have hNB : FptBounded (fun n k =>
      (Finset.range (t₁ k + 1)).sup fun j =>
        (Finset.range (q₁ n * s₁ k + 1)).sup fun i => q₂ i * s₂ j) :=
    ((FptBounded.of_poly hq₂).mul (FptBounded.of_param s₂)).comp_le hM₁ (t := t₁)
  obtain ⟨q, s, hq, hqs⟩ := hNB.exists_poly_mul
  let t : ℕ → ℕ := fun k => FptBounded.paramSup t₂ (t₁ k)
  let M : ℕ → ℕ → ℕ := fun n k =>
    (Finset.range (t₁ k + 1)).sup fun j =>
      (Finset.range (q₁ n * s₁ k + 1)).sup fun i => oracleCircuitSize (c₂ i j)
  have hM : FptBounded M := hc₂Size.comp_le hM₁ (t := t₁)
  have hspec : ∀ n k, ∃ d : Circuit (paramOracleSignature h (q n * s k) (t k)) (f.vars n) 1,
      oracleCircuitPoly d 0 = f.poly n k ∧
      oracleCircuitSize d ≤ (c₁ n k).size * (M n k + 1) := by
    intro n k
    have hnLe : ∀ (i : Fin (q₁ n * s₁ k + 1)) (j : Fin (t₁ k + 1)),
        q₂ i.val * s₂ j.val ≤ q n * s k := fun i j => by
      refine le_trans ?_ (hqs n k)
      refine le_trans ?_ (Finset.le_sup (f := fun j' =>
        (Finset.range (q₁ n * s₁ k + 1)).sup fun i' => q₂ i' * s₂ j')
        (Finset.mem_range.mpr j.isLt))
      exact Finset.le_sup (f := fun i' => q₂ i' * s₂ j.val) (Finset.mem_range.mpr i.isLt)
    have hkLe : ∀ j : Fin (t₁ k + 1), t₂ j.val ≤ t k :=
      fun j => FptBounded.le_paramSup t₂ (Nat.lt_succ_iff.mp j.isLt)
    obtain ⟨d, hdEval, hdCost⟩ := inlineOracleCircuit (g := g) (nB := q₁ n * s₁ k) (kB := t₁ k)
      (m := f.vars n) (σ := paramOracleSignature h (q n * s k) (t k))
      (I := paramOracleInterp h (q n * s k) (t k) (f.vars n))
      (cost := ParamOracleOp.cost)
      .add .mul .const rfl rfl (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      le_rfl le_rfl (fun _ => le_rfl)
      (fun i j => (c₂ i.val j.val).mapOp (widenOracleOp (hnLe i j) (hkLe j)))
      (fun i j x => by
        rw [widenOracleOp_eval, oracleCircuit_eval_aeval, hc₂Poly])
      (M n k)
      (fun i j => by
        change oracleCircuitSize ((c₂ i.val j.val).mapOp _) ≤ M n k
        rw [widenOracleOp_size]
        refine le_trans ?_ (Finset.le_sup (f := fun j' =>
          (Finset.range (q₁ n * s₁ k + 1)).sup fun i' => oracleCircuitSize (c₂ i' j'))
          (Finset.mem_range.mpr j.isLt))
        exact Finset.le_sup (f := fun i' => oracleCircuitSize (c₂ i' j.val))
          (Finset.mem_range.mpr i.isLt))
      (c₁ n k)
    exact ⟨d, hdEval.trans (hc₁Poly n k), hdCost⟩
  choose cd hcdPoly hcdSize using hspec
  refine ⟨q, s, t, hq, cd, ?_, hcdPoly⟩
  exact (hc₁Size.mul (hM.add (FptBounded.const 1))).mono_of_le fun n k =>
    (hcdSize n k).trans (Nat.mul_le_mul_right _ (circuit_size_le_oracleCircuitSize _))

/-! ### Lemmas 6.1, 6.2, and 6.3: Basic properties of the VW-hierarchy -/

/-- A weft-0 unbounded-fan-in circuit has fan-in at most `2` at every gate along every path to an
output; in particular, its wire support has cardinality at most `2 ^ depth`. -/
private theorem card_wireSupport_le_two_pow {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (w : Wire n g) (hweft : p.wireDepthsWith (largeGateCost σ) w = 0) :
    (p.wireSupport w).card ≤ 2 ^ (p.wireDepths w) := by
  induction p with
  | empty =>
    cases w with
    | input i => simp
    | gate j => exact j.elim0
  | @gate k p line ih =>
    cases w with
    | input i => simp
    | gate j =>
      induction j using Fin.lastCases with
      | last =>
        have hwd : line.depthWith (largeGateCost σ) (p.wireDepthsWith (largeGateCost σ)) = 0 := by
          simpa using hweft
        have hcost0 : largeGateCost σ line.op = 0 :=
          Nat.eq_zero_of_le_zero ((line.cost_le_depthWith _ _).trans_eq hwd)
        have har : σ.Arity line.op ≤ 2 := by
          unfold largeGateCost at hcost0
          by_cases h : σ.Arity line.op ≤ 2
          · exact h
          · simp [h] at hcost0
        have hargWeft : ∀ a, p.wireDepthsWith (largeGateCost σ) (line.wires a) = 0 := fun a =>
          Nat.eq_zero_of_le_zero
            (((Nat.le_add_right _ _).trans (line.wireDepth_add_le_depthWith _ _ a)).trans_eq hwd)
        have hargDep : ∀ a, p.wireDepths (line.wires a) + 1 ≤ line.depth p.wireDepths := fun a =>
          line.wireDepth_lt_depth p.wireDepths a
        have hsupp : (p.gate line).wireSupport (.gate (Fin.last k)) =
            Finset.univ.biUnion (fun a => p.wireSupport (line.wires a)) := by
          rw [Program.wireSupport_gate_last]
          rfl
        have hdepLast : (p.gate line).wireDepths (.gate (Fin.last k)) =
            line.depth p.wireDepths := by
          simp [Program.wireDepths, Program.depths_gate_last]
        rw [hsupp, hdepLast]
        calc (Finset.univ.biUnion fun a => p.wireSupport (line.wires a)).card
            ≤ ∑ a : Fin (σ.Arity line.op), (p.wireSupport (line.wires a)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ a : Fin (σ.Arity line.op), 2 ^ (p.wireDepths (line.wires a)) :=
              Finset.sum_le_sum fun a _ => ih (line.wires a) (hargWeft a)
          _ ≤ ∑ _a : Fin (σ.Arity line.op), 2 ^ (line.depth p.wireDepths - 1) := by
              refine Finset.sum_le_sum fun a _ => Nat.pow_le_pow_right (by omega) ?_
              have := hargDep a; omega
          _ = σ.Arity line.op * 2 ^ (line.depth p.wireDepths - 1) := by simp
          _ ≤ 2 * 2 ^ (line.depth p.wireDepths - 1) := Nat.mul_le_mul_right _ har
          _ = 2 ^ line.depth p.wireDepths := by
              have hpos : 0 < line.depth p.wireDepths := line.depth_pos _
              rw [← pow_succ', Nat.sub_add_cancel hpos]
      | cast j' =>
        have hsupp : (p.gate line).wireSupport (.gate j'.castSucc) = p.wireSupport (.gate j') :=
          Program.wireSupport_gate_castSucc p line (.gate j')
        have hdep : (p.gate line).wireDepths (.gate j'.castSucc) = p.wireDepths (.gate j') :=
          Program.wireDepths_gate_castSucc p line (.gate j')
        have hw' : p.wireDepthsWith (largeGateCost σ) (.gate j') = 0 := by
          simpa using hweft
        rw [hsupp, hdep]
        exact ih (.gate j') hw'

/-- Simulate a weft-0 unbounded-fan-in arithmetic circuit via a binary arithmetic circuit. -/
private theorem computedWithin_of_unbounded_weft_zero {n : ℕ}
    (c : Circuit (unboundedArithSignature K) n 1) (hweft : c.weft = 0) :
    ComputedWithin (unboundedPolynomial c 0) (3 * c.size + n + 2) := by
  have hprog : ∀ {g : ℕ} (p : Program (unboundedArithSignature K) n g),
      ∃ (G : ℕ) (q : Program (arithSignature K) n G)
        (φ : ∀ w : Wire n g, p.wireDepthsWith (largeGateCost _) w = 0 → Wire n G),
        (∀ w hw, q.trace (arithInterpretationWith K C) X (φ w hw) =
          p.trace (unboundedArithInterpWith C) X w) ∧
        G ≤ 3 * g + 2 := by
    intro g p
    induction p with
    | empty =>
      exact ⟨0, .empty, fun w _ => match w with
        | .input i => .input i
        | .gate j => j.elim0,
        fun w _ => by cases w with | input i => rfl | gate j => exact j.elim0,
        by omega⟩
    | @gate k p line ih =>
      obtain ⟨G, q, φ, hφ, hG⟩ := ih
      by_cases hwd : line.depthWith (largeGateCost _)
          (p.wireDepthsWith (largeGateCost _)) = 0
      · have hcost0 : largeGateCost (unboundedArithSignature K) line.op = 0 :=
          Nat.eq_zero_of_le_zero ((line.cost_le_depthWith _ _).trans_eq hwd)
        have harg0 : ∀ a, p.wireDepthsWith (largeGateCost _) (line.wires a) = 0 := fun a =>
          Nat.eq_zero_of_le_zero
            (((Nat.le_add_right _ _).trans (line.wireDepth_add_le_depthWith _ _ a)).trans_eq hwd)
        have har : line.op.arity ≤ 2 := by
          change (unboundedArithSignature K).Arity line.op ≤ 2
          unfold largeGateCost at hcost0
          by_cases h : (unboundedArithSignature K).Arity line.op ≤ 2
          · exact h
          · simp [h] at hcost0
        have hstep : ∃ (G' : ℕ) (q' : Program (arithSignature K) n G')
            (wOut : Wire n G') (lift : Wire n G → Wire n G'),
            G' ≤ G + 1 ∧
            (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
              q.trace (arithInterpretationWith K C) X u) ∧
            q'.trace (arithInterpretationWith K C) X wOut =
              unboundedArithInterpWith C line.op
                (fun a => p.trace (unboundedArithInterpWith C) X (line.wires a)) := by
          rcases line with ⟨op, wires⟩
          cases op with
          | const a =>
            refine ⟨G + 1, q.gate ⟨.const a, Fin.elim0⟩, .gate (Fin.last G), Wire.castSucc,
              le_rfl, fun u => Program.trace_gate_castSucc _ _ _ _ _, ?_⟩
            rw [Program.trace_gate_last]
            rfl
          | add m =>
            match m with
            | 0 =>
              refine ⟨G + 1, q.gate ⟨.const 0, Fin.elim0⟩, .gate (Fin.last G), Wire.castSucc,
                le_rfl, fun u => Program.trace_gate_castSucc _ _ _ _ _, ?_⟩
              rw [Program.trace_gate_last]
              simp [arithInterpretationWith]
            | 1 =>
              refine ⟨G, q, φ (wires 0) (harg0 0), id, by omega, fun _ => rfl, ?_⟩
              simp [hφ]
            | 2 =>
              let l' : Line (arithSignature K) n G :=
                ⟨.add, ![φ (wires 0) (harg0 0), φ (wires 1) (harg0 1)]⟩
              refine ⟨G + 1, q.gate l', .gate (Fin.last G), Wire.castSucc, le_rfl,
                fun u => Program.trace_gate_castSucc _ _ _ _ _, ?_⟩
              rw [Program.trace_gate_last]
              simp [l', arithInterpretationWith, hφ, Fin.sum_univ_two]
            | m + 3 => exact absurd har (by simp)
          | mul m =>
            match m with
            | 0 =>
              refine ⟨G + 1, q.gate ⟨.const 1, Fin.elim0⟩, .gate (Fin.last G), Wire.castSucc,
                le_rfl, fun u => Program.trace_gate_castSucc _ _ _ _ _, ?_⟩
              rw [Program.trace_gate_last]
              simp [arithInterpretationWith]
            | 1 =>
              refine ⟨G, q, φ (wires 0) (harg0 0), id, by omega, fun _ => rfl, ?_⟩
              simp [hφ]
            | 2 =>
              let l' : Line (arithSignature K) n G :=
                ⟨.mul, ![φ (wires 0) (harg0 0), φ (wires 1) (harg0 1)]⟩
              refine ⟨G + 1, q.gate l', .gate (Fin.last G), Wire.castSucc, le_rfl,
                fun u => Program.trace_gate_castSucc _ _ _ _ _, ?_⟩
              rw [Program.trace_gate_last]
              simp [l', arithInterpretationWith, hφ, Fin.prod_univ_two]
            | m + 3 => exact absurd har (by simp)
        obtain ⟨G', q', wOut, lift, hG'le, hlift, hwOut⟩ := hstep
        let φ' : ∀ w : Wire n (k + 1),
            (p.gate line).wireDepthsWith (largeGateCost _) w = 0 → Wire n G' := fun w hw =>
          match w with
          | .input i => lift (φ (.input i) rfl)
          | .gate j =>
              if hjl : j = Fin.last k then wOut
              else
                let j' : Fin k := ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
                  (fun h => hjl (Fin.ext h))⟩
                have hjeq : j = j'.castSucc := Fin.ext rfl
                lift (φ (.gate j') (by
                  rw [hjeq] at hw
                  simpa using hw))
        refine ⟨G', q', φ', ?_, by omega⟩
        intro w hw
        cases w with
        | input i =>
          change q'.trace _ X (lift (φ (.input i) rfl)) = _
          rw [hlift, hφ (.input i) rfl, Program.trace_input, Program.trace_input]
        | gate j =>
          induction j using Fin.lastCases with
          | last =>
            change q'.trace _ X (if _ : Fin.last k = Fin.last k then wOut else _) = _
            simp only [↓reduceDIte]
            rw [Program.trace_gate_last]
            exact hwOut
          | cast j' =>
            have hne : j'.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j'
            change q'.trace _ X (if _ : j'.castSucc = Fin.last k then wOut else _) = _
            simp only [hne, ↓reduceDIte]
            rw [hlift, hφ, trace_gate_gate_castSucc]
            rfl
      · let φ' : ∀ w : Wire n (k + 1),
            (p.gate line).wireDepthsWith (largeGateCost _) w = 0 → Wire n G := fun w hw =>
          match w with
          | .input i => φ (.input i) rfl
          | .gate j =>
              if hjl : j = Fin.last k then
                absurd (by rw [hjl] at hw; simpa using hw) hwd
              else
                let j' : Fin k := ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
                  (fun h => hjl (Fin.ext h))⟩
                have hjeq : j = j'.castSucc := Fin.ext rfl
                φ (.gate j') (by rw [hjeq] at hw; simpa using hw)
        refine ⟨G, q, φ', ?_, by omega⟩
        intro w hw
        cases w with
        | input i =>
          change q.trace _ X (φ (.input i) rfl) = _
          rw [hφ (.input i) rfl, Program.trace_input, Program.trace_input]
        | gate j =>
          induction j using Fin.lastCases with
          | last =>
            exact absurd (by simpa using hw) hwd
          | cast j' =>
            have hne : j'.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j'
            change q.trace _ X (if _ : j'.castSucc = Fin.last k then _ else _) = _
            simp only [hne, ↓reduceDIte]
            rw [hφ, trace_gate_gate_castSucc]
            rfl
  obtain ⟨G, q, φ, hφ, hG⟩ := hprog c.program
  have hout0 : c.program.wireDepthsWith (largeGateCost _) (c.outputs 0) = 0 :=
    Nat.eq_zero_of_le_zero ((Circuit.weft_le_iff c).1 hweft.le 0)
  refine ⟨n, id, ⟨q, fun _ => φ (c.outputs 0) hout0⟩, ?_, ?_⟩
  · change n + G ≤ 3 * c.size + n + 2
    omega
  · rw [rename_id, AlgHom.id_apply, Circuit.polynomial, Circuit.eval, Function.comp_apply,
      hφ (c.outputs 0) hout0]
    rfl

/-- Substituting into `unboundedPolynomial c 0` depends only on `c.inputSupport`. -/
private theorem projection_unboundedPolynomial_congr {n m : ℕ}
    (c : Circuit (unboundedArithSignature K) n 1) (ρ₁ ρ₂ : Fin n → Fin m ⊕ K)
    (h : ∀ i ∈ c.inputSupport, ρ₁ i = ρ₂ i) :
    projection ρ₁ (unboundedPolynomial c 0) = projection ρ₂ (unboundedPolynomial c 0) := by
  have heval : ∀ ρ : Fin n → Fin m ⊕ K,
      projection ρ (unboundedPolynomial c 0) =
        c.eval (unboundedArithInterpWith C) (fun i => Sum.elim X C (ρ i)) 0 := by
    intro ρ
    let hom : Homomorphism (unboundedArithInterpWith (K := K) (C : K → MvPolynomial (Fin n) K))
        (unboundedArithInterpWith (K := K) (C : K → MvPolynomial (Fin m) K)) :=
      ⟨projection ρ, fun op args => by
        cases op with
        | add _ => simp [map_sum]
        | mul _ => simp [map_prod]
        | const a => simp⟩
    have hmap := congrFun (c.map_eval hom X) 0
    simpa only [unboundedPolynomial_eq_eval, hom, Function.comp_def, projection_X] using hmap
  rw [heval ρ₁, heval ρ₂]
  have hdep := c.dependsOn_eval (unboundedArithInterpWith (K := K) (C : K → MvPolynomial (Fin m) K))
  exact congrFun (hdep fun i hi => by rw [h i hi]) 0

/-- **Lemma 6.1 (`VFPT = VW[0]`)**: `VFPT` coincides with `VW[0]`. -/
theorem VFPT_eq_VW_zero : VFPT K = VW K 0 := by
  ext f
  constructor
  · intro hf
    obtain ⟨hfP, cf, hcfSize, hcfPoly⟩ := hf
    refine ⟨hfP, fun _ => 1, fun _ => 0, 0, fun _ => Circuit.wiring _ (fun _ => 0),
      PolynomiallyBounded.const 1, PolynomiallyBounded.const 0,
      (PolynomiallyBounded.const 0).mono_of_le (fun _ => by simp [unboundedSize_eq_sum]),
      (PolynomiallyBounded.const 1).mono_of_le (fun _ => by
        simpa [unboundedPolynomial_eq_eval] using totalDegree_X_le (R := K) (0 : Fin 1)),
      fun _ => by simp, fun _ => by simp [Circuit.weft], ?_⟩
    have hdegFpt : FptBounded (fun n k => (f.poly n k).totalDegree) := by
      obtain ⟨_, p, hp, hfp⟩ := hfP
      exact (FptBounded.of_poly_add hp).mono_of_le hfp
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun n k => (f.poly n k).totalDegree,
      fun n k => (cf n k).size, PolynomiallyBounded.const 0, hdegFpt, hcfSize, fun n k => ?_⟩
    refine ⟨0, le_rfl, 0, le_rfl, fun _ => f.poly n k, ?_, fun _ => le_rfl,
      fun _ => ⟨cf n k, hcfPoly n k, le_rfl⟩⟩
    change aeval (fun _ : Fin 1 => f.poly n k) (weightKBooleanSum 0 0 (X 0)) = f.poly n k
    have hw : weightKVectors 0 0 = Finset.univ := by
      ext e; simp only [mem_weightKVectors_iff, Finset.mem_univ, iff_true]; simp
    have hsum : weightKBooleanSum (K := K) (n := 1) 0 0 (X 0) = X 0 := by
      rw [weightKBooleanSum_eq_sum, hw, Fintype.sum_unique, projection_X]
      rw [show (0 : Fin (1 + 0)) = Fin.castAdd 0 (0 : Fin 1) from rfl, booleanAssignment,
        Fin.append_left]
      rfl
    rw [hsum, aeval_X]
  · rintro ⟨hfP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft, hsubst⟩
    let gFam : ParamPolynomialFamily K :=
      weightKSumFamily p q fun n => unboundedPolynomial (c n) 0
    have hgP : gFam.IsParamPFamily := by
      refine ⟨hp, fun m => (Finset.range (m + 1)).sup
          (fun n => (unboundedPolynomial (c n) 0).totalDegree), ?_, fun n k => ?_⟩
      · obtain ⟨C₀, D₀, hCD⟩ := polynomiallyBounded_iff_le.1 hcDeg
        refine PolynomiallyBounded.of_forall_le C₀ D₀ fun m => Finset.sup_le fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (hCD i).trans (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (by omega) D₀))
      · refine (totalDegree_finsetSum_le fun e _ => totalDegree_projection_le _ _).trans ?_
        exact Finset.le_sup (f := fun i => (unboundedPolynomial (c i) 0).totalDegree)
          (Finset.mem_range.mpr (by omega))
    have hgVFPT : gFam ∈ VFPT K := by
      rw [mem_VFPT_iff_computedWithin]
      refine ⟨hgP, fun n k => 2 ^ (2 ^ d) * (5 * (3 * (c n).size + (p n + q n) + 2) + 3) + 1,
        ?_, fun n k => ?_⟩
      · have hcSz : PolynomiallyBounded (fun n => (c n).size) :=
          hcSize.mono_of_le fun n => by
            calc (c n).size = ∑ _idx : Fin (c n).size, 1 := by simp
              _ ≤ unboundedSize (c n) :=
                  Finset.sum_le_sum fun idx _ => Nat.le_add_left 1 _
        have hpoly : PolynomiallyBounded
            (fun n => 2 ^ (2 ^ d) * (5 * (3 * (c n).size + (p n + q n) + 2) + 3) + 1) := by
          fun_prop
        exact FptBounded.of_poly hpoly
      · classical
        let S : Finset (Fin (q n)) := Finset.univ.filter fun j =>
          Fin.natAdd (p n) j ∈ (c n).inputSupport
        have hScard : S.card ≤ 2 ^ d := by
          have h1 : S.card ≤ (c n).inputSupport.card := by
            have hinj : Set.InjOn (Fin.natAdd (p n)) (S : Set (Fin (q n))) := fun _ _ _ _ h =>
              Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
            rw [← Finset.card_image_of_injOn hinj]
            refine Finset.card_le_card fun x hx => ?_
            rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
            exact (Finset.mem_filter.mp hj).2
          have h2 : (c n).inputSupport.card ≤ 2 ^ d := by
            have hsup : (c n).inputSupport = (c n).program.wireSupport ((c n).outputs 0) := by
              simp [Circuit.inputSupport]
            rw [hsup]
            have hw0 : (c n).program.wireDepthsWith (largeGateCost _) ((c n).outputs 0) = 0 :=
              Nat.eq_zero_of_le_zero ((Circuit.weft_le_iff (c n)).1 (hcWeft n) 0)
            have hd0 : (c n).program.wireDepths ((c n).outputs 0) ≤ d := by
              have := hcDepth n
              simpa [Circuit.depth, Circuit.outputDepths, Fin.foldl_succ] using this
            exact (card_wireSupport_le_two_pow (c n).program ((c n).outputs 0) hw0).trans
              (Nat.pow_le_pow_right (by omega) hd0)
          exact h1.trans h2
        let res : (Fin (q n) → Bool) → (S → Bool) := fun e j => e j.1
        have hEqSum : gFam.poly n k =
            ∑ α : S → Bool,
              C (((weightKVectors (q n) k).filter (fun e => res e = α)).card : K) *
              projection (booleanAssignment (fun j => if hj : j ∈ S then α ⟨j, hj⟩ else false))
                (unboundedPolynomial (c n) 0) := by
          change ∑ e ∈ weightKVectors (q n) k,
              projection (booleanAssignment e) (unboundedPolynomial (c n) 0) = _
          rw [← Finset.sum_fiberwise_of_maps_to (g := res) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hcongr : ∀ e ∈ (weightKVectors (q n) k).filter (fun e => res e = α),
              projection (booleanAssignment e) (unboundedPolynomial (c n) 0) =
                projection (booleanAssignment (fun j => if hj : j ∈ S then α ⟨j, hj⟩ else false))
                  (unboundedPolynomial (c n) 0) := by
            intro e he
            have hres : res e = α := (Finset.mem_filter.mp he).2
            refine projection_unboundedPolynomial_congr (c n) _ _ fun idx hidx => ?_
            induction idx using Fin.addCases with
            | left i => simp [booleanAssignment]
            | right j =>
              have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hidx⟩
              have hej : e j = α ⟨j, hjS⟩ := congrFun hres ⟨j, hjS⟩
              simp [booleanAssignment, hjS, hej]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, map_natCast]
          rfl
        rw [hEqSum]
        have hbase : ComputedWithin (unboundedPolynomial (c n) 0)
            (3 * (c n).size + (p n + q n) + 2) :=
          computedWithin_of_unbounded_weft_zero (c n) (Nat.eq_zero_of_le_zero (hcWeft n))
        have hterm : ∀ α ∈ (Finset.univ : Finset (S → Bool)),
            ComputedWithin
              (C (((weightKVectors (q n) k).filter (fun e => res e = α)).card : K) *
                projection (booleanAssignment (fun j => if hj : j ∈ S then α ⟨j, hj⟩ else false))
                  (unboundedPolynomial (c n) 0))
              (5 * (3 * (c n).size + (p n + q n) + 2) + 2) := by
          intro α _
          have hpr : ComputedWithin
              (projection (booleanAssignment (fun j => if hj : j ∈ S then α ⟨j, hj⟩ else false))
                (unboundedPolynomial (c n) 0))
              (5 * (3 * (c n).size + (p n + q n) + 2)) :=
            hbase.of_isAffineProjection (IsProjection.isAffineProjection ⟨_, rfl⟩)
          exact ((computedWithin_C _).mul hpr).mono (by omega)
        refine (ComputedWithin.sum Finset.univ hterm).mono ?_
        have hcard : (Finset.univ : Finset (S → Bool)).card ≤ 2 ^ (2 ^ d) := by
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
          exact Nat.pow_le_pow_right (by omega) hScard
        exact (by
          calc (Finset.univ : Finset (S → Bool)).card *
                (5 * (3 * (c n).size + (p n + q n) + 2) + 2 + 1) + 1
              ≤ 2 ^ (2 ^ d) * (5 * (3 * (c n).size + (p n + q n) + 2) + 3) + 1 := by gcongr)
    exact VFPT.of_isFptSubstitution hgVFPT hfP hsubst

/-- **Lemma 6.1 (`VFPT_deg = VW_deg[0]`)**: `VFPT_deg` coincides with `VW_deg[0]`. -/
theorem VFPTDeg_eq_VWDeg_zero : VFPTDeg K = VWDeg K 0 := by
  ext f
  simp [mem_VFPTDeg_iff, mem_VWDeg_iff, VFPT_eq_VW_zero]

/-- `VW[t]` is closed downward under fpt-substitutions (for parameterized p-families). -/
theorem VW.of_isFptSubstitution {t : ℕ} {f g : ParamPolynomialFamily K} (hg : g ∈ VW K t)
    (hf : f.IsParamPFamily) (hfg : IsFptSubstitution f g) : f ∈ VW K t := by
  obtain ⟨hgP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft, hgsub⟩ := hg
  exact ⟨hf, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft,
    hfg.trans hgP.1 hgsub⟩

/-- **Lemma 6.2 (`VW[t] ⊆ VW[t + 1]`)**. -/
theorem VW_subset_VW_succ (t : ℕ) : VW K t ⊆ VW K (t + 1) := by
  rintro f ⟨hfP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft, hsub⟩
  exact ⟨hfP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth,
    fun n => (hcWeft n).trans (Nat.le_succ t), hsub⟩

/-- **Lemma 6.2 (`VW_deg[t] ⊆ VW_deg[t + 1]`)**. -/
theorem VWDeg_subset_VWDeg_succ (t : ℕ) : VWDeg K t ⊆ VWDeg K (t + 1) :=
  fun _ ⟨hvw, hdeg⟩ => ⟨VW_subset_VW_succ t hvw, hdeg⟩

/-- **Lemma 6.3 (`VW[t]`)**: if `f` is `VW[t + 1]`-complete under fpt-substitutions and
`f ∈ VW[t]`, then `VW[t] = VW[t + 1]`. -/
theorem VW_eq_succ_of_complete {t : ℕ} {f : ParamPolynomialFamily K}
    (hcomp : IsVWCompleteSubst (t + 1) f) (hmem : f ∈ VW K t) :
    VW K t = VW K (t + 1) := by
  refine Set.Subset.antisymm (VW_subset_VW_succ t) fun g hg => ?_
  exact VW.of_isFptSubstitution hmem hg.1 (hcomp.2 g hg)

/-- **Lemma 6.3 (`VW_deg[t]`, under fpt-substitutions)**. -/
theorem VWDeg_eq_succ_of_complete_subst {t : ℕ} {f : ParamPolynomialFamily K}
    (hcomp : IsVWDegCompleteSubst (t + 1) f) (hmem : f ∈ VWDeg K t) :
    VWDeg K t = VWDeg K (t + 1) := by
  refine Set.Subset.antisymm (VWDeg_subset_VWDeg_succ t) fun g hg => ?_
  exact ⟨VW.of_isFptSubstitution hmem.1 hg.1.1 (hcomp.2 g hg), hg.2⟩

/-- **Lemma 6.3 (`VW_deg[t]`, under fpt-projections)**. -/
theorem VWDeg_eq_succ_of_complete_proj {t : ℕ} {f : ParamPolynomialFamily K}
    (hcomp : IsVWDegCompleteProj (t + 1) f) (hmem : f ∈ VWDeg K t) :
    VWDeg K t = VWDeg K (t + 1) := by
  refine Set.Subset.antisymm (VWDeg_subset_VWDeg_succ t) fun g hg => ?_
  exact ⟨VW.of_isFptSubstitution hmem.1 hg.1.1 (hcomp.2 g hg).to_isFptSubstitution, hg.2⟩

end Papers.lipics_ipec_2019_3
