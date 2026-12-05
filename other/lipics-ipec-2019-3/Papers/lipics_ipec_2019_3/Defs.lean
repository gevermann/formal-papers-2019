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

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Weft
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Finset.Max

/-!
# Parameterized Valiant's Classes: Core Definitions

Core definitions of parameterized algebraic complexity classes and reductions:
- `FptBounded`: functions bounded by `a k * b n` with `b` polynomially bounded;
- `ParamPolynomialFamily`, `IsParamPFamily`, `IsDegreeParameterized` (Definition 4.1);
- `VFPT` and `VFPTDeg` (Definition 4.7);
- `IsFptProjection` (`≤_p^{fpt}`, Definition 4.8) and `IsLiteralFptProjection`;
- `IsFptSubstitution` (`≤_s^{fpt}`, Definition 4.11);
- `ParamOracleOp`, `IsFptCReduction` (`≤_c^{fpt}`, Definitions 2.4 & 4.16);
- `UnboundedArithOp`, `unboundedArithSignature`, `weightKBooleanSum`, `VW`, `VWDeg`
  (Definitions 4.14 & 4.15);
- Hardness and completeness predicates for `VW[t]` and `VW_deg[t]`.
-/

public section

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### FPT-bounded functions -/

/-- A two-parameter function `f : ℕ → ℕ → ℕ` is *fpt-bounded* if `f n k ≤ a k * b n` for some
arbitrary `a : ℕ → ℕ` and polynomially bounded `b : ℕ → ℕ`. -/
@[expose] def FptBounded (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ (a b : ℕ → ℕ), PolynomiallyBounded b ∧ ∀ n k, f n k ≤ a k * b n

namespace FptBounded

theorem mono_of_le {f g : ℕ → ℕ → ℕ} (hg : FptBounded g) (h : ∀ n k, f n k ≤ g n k) :
    FptBounded f := by
  obtain ⟨a, b, hb, hgb⟩ := hg
  exact ⟨a, b, hb, fun n k => (h n k).trans (hgb n k)⟩

theorem const (c : ℕ) : FptBounded (fun _ _ => c) :=
  ⟨fun _ => c, fun _ => 1, PolynomiallyBounded.const 1, fun _ _ => by simp⟩

theorem of_poly {b : ℕ → ℕ} (hb : PolynomiallyBounded b) : FptBounded (fun n _ => b n) :=
  ⟨fun _ => 1, b, hb, fun _ _ => by simp⟩

theorem of_param (a : ℕ → ℕ) : FptBounded (fun _ k => a k) :=
  ⟨a, fun _ => 1, PolynomiallyBounded.const 1, fun _ _ => by simp⟩

theorem add {f g : ℕ → ℕ → ℕ} (hf : FptBounded f) (hg : FptBounded g) :
    FptBounded (fun n k => f n k + g n k) := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := hf
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hg
  refine ⟨fun k => a₁ k + a₂ k, fun n => b₁ n + b₂ n, hb₁.add hb₂, fun n k => ?_⟩
  calc f n k + g n k ≤ a₁ k * b₁ n + a₂ k * b₂ n := Nat.add_le_add (h₁ n k) (h₂ n k)
    _ ≤ a₁ k * (b₁ n + b₂ n) + a₂ k * (b₁ n + b₂ n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
          (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    _ = (a₁ k + a₂ k) * (b₁ n + b₂ n) := by ring

theorem mul {f g : ℕ → ℕ → ℕ} (hf : FptBounded f) (hg : FptBounded g) :
    FptBounded (fun n k => f n k * g n k) := by
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := hf
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hg
  refine ⟨fun k => a₁ k * a₂ k, fun n => b₁ n * b₂ n, hb₁.mul hb₂, fun n k => ?_⟩
  calc f n k * g n k ≤ (a₁ k * b₁ n) * (a₂ k * b₂ n) := Nat.mul_le_mul (h₁ n k) (h₂ n k)
    _ = (a₁ k * a₂ k) * (b₁ n * b₂ n) := by ring

theorem pow {f : ℕ → ℕ → ℕ} (hf : FptBounded f) (d : ℕ) :
    FptBounded (fun n k => f n k ^ d) := by
  obtain ⟨a, b, hb, h⟩ := hf
  refine ⟨fun k => a k ^ d, fun n => b n ^ d, hb.pow d, fun n k => ?_⟩
  calc f n k ^ d ≤ (a k * b n) ^ d := Nat.pow_le_pow_left (h n k) d
    _ = a k ^ d * b n ^ d := mul_pow _ _ _

/-- Upper bound of `a j` over `j ≤ t`. -/
@[expose] def paramSup (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  (Finset.range (t + 1)).sup a

theorem le_paramSup (a : ℕ → ℕ) {j t : ℕ} (hj : j ≤ t) : a j ≤ paramSup a t :=
  Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem mono_paramSup (a : ℕ → ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    paramSup a t₁ ≤ paramSup a t₂ :=
  Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right h 1))

/-- Any polynomially bounded function evaluated at an fpt-bounded argument is fpt-bounded. -/
theorem poly_comp_fpt {p : ℕ → ℕ} (hp : PolynomiallyBounded p) {m : ℕ → ℕ → ℕ}
    (hm : FptBounded m) : FptBounded (fun n k => p (m n k)) := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hp
  obtain ⟨a, b, hb, hmb⟩ := hm
  refine ⟨fun k => c * (a k + 1) ^ d, fun n => (b n + 1) ^ d,
    (hb.add (PolynomiallyBounded.const 1)).pow d, fun n k => ?_⟩
  have h1 : m n k + 1 ≤ (a k + 1) * (b n + 1) := by
    have := hmb n k
    nlinarith
  calc p (m n k) ≤ c * (m n k + 1) ^ d := hcd (m n k)
    _ ≤ c * ((a k + 1) * (b n + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 d)
    _ = c * (a k + 1) ^ d * (b n + 1) ^ d := by rw [mul_pow, mul_assoc]

/-- Composing an fpt-bounded function with fpt-bounded first argument and `t`-bounded second
argument yields an fpt-bounded function. -/
theorem comp_le {f : ℕ → ℕ → ℕ} (hf : FptBounded f) {m : ℕ → ℕ → ℕ} (hm : FptBounded m)
    {t : ℕ → ℕ} :
    FptBounded (fun n k => (Finset.range (t k + 1)).sup fun k' =>
      (Finset.range (m n k + 1)).sup fun n' => f n' k') := by
  obtain ⟨a, b, hb, hfab⟩ := hf
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hb
  have hbm : FptBounded (fun n k => c * (m n k + 1) ^ d) :=
    (const c).mul ((hm.add (const 1)).pow d)
  refine ((of_param (fun k => paramSup a (t k))).mul hbm).mono_of_le fun n k => ?_
  refine Finset.sup_le fun k' hk' => Finset.sup_le fun n' hn' => ?_
  have hk'le : k' ≤ t k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
  have hn'le : n' ≤ m n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')
  calc f n' k' ≤ a k' * b n' := hfab n' k'
    _ ≤ paramSup a (t k) * (c * (n' + 1) ^ d) :=
        Nat.mul_le_mul (le_paramSup a hk'le) (hcd n')
    _ ≤ paramSup a (t k) * (c * (m n k + 1) ^ d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))

/-- A pointwise bound `f n k ≤ g n' k'` with `n' ≤ m n k` and `k' ≤ t k` preserves
fpt-boundedness. -/
theorem comp_pointwise {g : ℕ → ℕ → ℕ} (hg : FptBounded g) {m : ℕ → ℕ → ℕ} (hm : FptBounded m)
    {t : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (h : ∀ n k, ∃ n' ≤ m n k, ∃ k' ≤ t k, f n k ≤ g n' k') :
    FptBounded f := by
  refine (hg.comp_le hm (t := t)).mono_of_le fun n k => ?_
  obtain ⟨n', hn', k', hk', hle⟩ := h n k
  refine hle.trans (le_trans ?_ (Finset.le_sup (f := fun k' =>
    (Finset.range (m n k + 1)).sup fun n' => g n' k')
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))))
  exact Finset.le_sup (f := fun n' => g n' k') (Finset.mem_range.mpr (Nat.lt_succ_of_le hn'))

/-- A polynomially bounded function of `n + k` is fpt-bounded. -/
theorem of_poly_add {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    FptBounded (fun n k => p (n + k)) :=
  poly_comp_fpt hp ((of_poly PolynomiallyBounded.id).add (of_param id))

/-- A family bounded by `a k * b n` with `b` p-bounded also has a bound of the form `r n * s k`
with `r` p-bounded. -/
theorem exists_poly_mul {f : ℕ → ℕ → ℕ} (hf : FptBounded f) :
    ∃ (r s : ℕ → ℕ), PolynomiallyBounded r ∧ ∀ n k, f n k ≤ r n * s k := by
  obtain ⟨a, b, hb, h⟩ := hf
  exact ⟨b, a, hb, fun n k => by rw [mul_comm]; exact h n k⟩

end FptBounded

/-! ### Parameterized polynomial families (Definition 4.1) -/

/-- A two-index family of polynomials `(p_{n,k})` over `K`, where `p_{n,k}` has `vars n` variables
(Definition 4.1). -/
structure ParamPolynomialFamily (K : Type u) [CommSemiring K] where
  /-- Number of indeterminates as a function of `n`. -/
  vars : ℕ → ℕ
  /-- The `(n, k)`-th polynomial in `vars n` variables. -/
  poly (n k : ℕ) : MvPolynomial (Fin (vars n)) K

namespace ParamPolynomialFamily

variable {K : Type u} [CommSemiring K]

/-- Definition 4.1: a *parameterized p-family* has polynomially bounded variable count `vars n`
and degree polynomially bounded in `n + k`. -/
@[expose] def IsParamPFamily (f : ParamPolynomialFamily K) : Prop :=
  PolynomiallyBounded f.vars ∧
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n k, (f.poly n k).totalDegree ≤ p (n + k)

/-- Definition 4.1 (degree parameterization): `f_{n,k} = H_{t(k)}(p_n)` for some p-family `(p_n)`
and function `t : ℕ → ℕ` depending solely on `k`. -/
@[expose] def IsDegreeParameterized (f : ParamPolynomialFamily K) : Prop :=
  ∃ (p : ∀ n, MvPolynomial (Fin (f.vars n)) K) (t : ℕ → ℕ),
    (⟨f.vars, p⟩ : PolynomialFamily K).IsPFamily ∧
    ∀ n k, f.poly n k = (p n).homogeneousComponent (t k)

/-- Every degree-parameterized family is a parameterized p-family. -/
theorem IsDegreeParameterized.isParamPFamily {f : ParamPolynomialFamily K}
    (hf : f.IsDegreeParameterized) : f.IsParamPFamily := by
  obtain ⟨p, t, ⟨hvars, hdeg⟩, hfeq⟩ := hf
  refine ⟨hvars, fun m => (Finset.range (m + 1)).sup (fun n => (p n).totalDegree), ?_, ?_⟩
  · obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hdeg
    refine PolynomiallyBounded.of_forall_le c d fun m => Finset.sup_le fun n hn => ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact (hcd n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  · intro n k
    rw [hfeq n k]
    have hle : ((p n).homogeneousComponent (t k)).totalDegree ≤ (p n).totalDegree := by
      rw [totalDegree]
      refine Finset.sup_le fun s hs => ?_
      have hs' : s ∈ (p n).support := by
        rw [mem_support_iff] at hs ⊢
        rw [coeff_homogeneousComponent] at hs
        split_ifs at hs with h
        · exact hs
        · exact absurd rfl hs
      exact le_totalDegree hs'
    exact hle.trans (Finset.le_sup (f := fun i => (p i).totalDegree)
      (Finset.mem_range.mpr (by omega)))

end ParamPolynomialFamily

/-! ### The classes `VFPT` and `VFPT_deg` (Definition 4.7) -/

section VFPT

/-- Definition 4.7 (1): `VFPT` consists of all parameterized p-families computed by arithmetic
circuits of fpt-bounded size. -/
@[expose] def VFPT (K : Type u) [CommSemiring K] : Set (ParamPolynomialFamily K) :=
  {f | f.IsParamPFamily ∧
    ∃ c : ∀ n, ℕ → Circuit (arithSignature K) (f.vars n) 1,
      FptBounded (fun n k => (c n k).size) ∧
      ∀ n k, (c n k).polynomial 0 = f.poly n k}

/-- Definition 4.7 (2): `VFPT_deg` is the subclass of `VFPT` of all families parameterized by
the degree. -/
@[expose] def VFPTDeg (K : Type u) [CommSemiring K] : Set (ParamPolynomialFamily K) :=
  {f | f ∈ VFPT K ∧ f.IsDegreeParameterized}

variable {K : Type u} [CommSemiring K]

@[simp] theorem mem_VFPTDeg_iff {f : ParamPolynomialFamily K} :
    f ∈ VFPTDeg K ↔ f ∈ VFPT K ∧ f.IsDegreeParameterized := Iff.rfl

theorem VFPT.isParamPFamily {f : ParamPolynomialFamily K} (hf : f ∈ VFPT K) :
    f.IsParamPFamily := hf.1

/-- Characterization of `VFPT` via `ComputedWithin` (matching
`Cslib.Circuits.Arithmetic.mem_VP_iff`). -/
theorem mem_VFPT_iff_computedWithin {f : ParamPolynomialFamily K} :
    f ∈ VFPT K ↔ f.IsParamPFamily ∧
      ∃ b : ℕ → ℕ → ℕ, FptBounded b ∧ ∀ n k, ComputedWithin (f.poly n k) (b n k) := by
  constructor
  · rintro ⟨hf, c, hc, hcf⟩
    refine ⟨hf, fun n k => f.vars n + (c n k).size, (FptBounded.of_poly hf.1).add hc,
      fun n k => ⟨f.vars n, id, c n k, le_rfl, by rw [rename_id, AlgHom.id_apply, hcf]⟩⟩
  · rintro ⟨hf, b, hb, h⟩
    choose m x c hs hc using h
    refine ⟨hf, fun n k => (c n k).mapInputs (x n k),
      hb.mono_of_le fun n k => (Nat.le_add_left _ _).trans (hs n k), fun n k => ?_⟩
    rw [Circuit.polynomial, Circuit.eval_mapInputs, ← Circuit.rename_polynomial, hc]

end VFPT

/-! ### FPT-projections and FPT-substitutions (Definitions 4.8 and 4.11) -/

section Reductions

variable {K : Type u} [CommSemiring K]

/-- Definition 4.8 (fpt-projection `f ≤_p^{fpt} g`): `f_{n,k}` is a projection of `g_{n', k'}`
for some `n' ≤ r n * s k` and `k' ≤ t k` with `r` polynomially bounded. -/
@[expose] def IsFptProjection (f g : ParamPolynomialFamily K) : Prop :=
  ∃ (r s t : ℕ → ℕ), PolynomiallyBounded r ∧
    ∀ n k, ∃ n' ≤ r n * s k, ∃ k' ≤ t k, IsProjection (f.poly n k) (g.poly n' k')

/-- Literal exact-product variant of Definition 4.8 (`n' = r n * s k`), retained to witness why
`n' ≤ r n * s k` is required for transitivity (Lemma 4.10). -/
@[expose] def IsLiteralFptProjection (f g : ParamPolynomialFamily K) : Prop :=
  ∃ (r s t : ℕ → ℕ), PolynomiallyBounded r ∧
    ∀ n k, ∃ k' ≤ t k, IsProjection (f.poly n k) (g.poly (r n * s k) k')

/-- Definition 4.11 (fpt-substitution `f ≤_s^{fpt} g`): `f_{n,k} = g_{n', k'}(h_1, …, h_m)` for
some `n' ≤ r n * s k` and `k' ≤ t k`, where the degrees and circuit sizes of all `h_i` are
uniformly fpt-bounded in `(n, k)`. -/
@[expose] def IsFptSubstitution (f g : ParamPolynomialFamily K) : Prop :=
  ∃ (r s t : ℕ → ℕ) (bDeg bSize : ℕ → ℕ → ℕ),
    PolynomiallyBounded r ∧ FptBounded bDeg ∧ FptBounded bSize ∧
    ∀ n k, ∃ n' ≤ r n * s k, ∃ k' ≤ t k,
      ∃ h : Fin (g.vars n') → MvPolynomial (Fin (f.vars n)) K,
        aeval h (g.poly n' k') = f.poly n k ∧
        (∀ i, (h i).totalDegree ≤ bDeg n k) ∧
        (∀ i, ∃ c : Circuit (arithSignature K) (f.vars n) 1,
          c.polynomial 0 = h i ∧ c.size ≤ bSize n k)

end Reductions

/-! ### Oracle circuits and FPT-c-reductions (Definitions 2.4 & 4.16) -/

section OracleCircuits

/-- Operations of an arithmetic circuit with oracle gates from `G_{nBound, kBound}` of a
parameterized polynomial family `g` (Definitions 2.4 & 4.16). -/
inductive ParamOracleOp (K : Type u) [CommSemiring K] (g : ParamPolynomialFamily K)
    (nBound kBound : ℕ) : Type u
  | add
  | mul
  | const (c : K)
  | oracle (i : Fin (nBound + 1)) (j : Fin (kBound + 1))

variable {K : Type u} [CommSemiring K]

/-- Arity of each gate in `ParamOracleOp`: 2 for add/mul, 0 for const, `g.vars i` for an oracle
gate computing `g.poly i j`. -/
abbrev ParamOracleOp.arity {g : ParamPolynomialFamily K} {nBound kBound : ℕ} :
    ParamOracleOp K g nBound kBound → ℕ
  | .add => 2
  | .mul => 2
  | .const _ => 0
  | .oracle i _ => g.vars i.val

/-- Signature of arithmetic circuits with oracle gates from `G_{nBound, kBound}`. -/
abbrev paramOracleSignature (g : ParamPolynomialFamily K) (nBound kBound : ℕ) :
    Signature.{u} where
  Op := ParamOracleOp K g nBound kBound
  Arity := ParamOracleOp.arity

/-- Size cost of a single oracle-circuit gate: 1 for arithmetic gates, `g.vars i + 1` for an
oracle gate of arity `g.vars i` (Definition 2.4: size of a `g`-oracle gate is its arity). -/
@[expose] def ParamOracleOp.cost {g : ParamPolynomialFamily K} {nBound kBound : ℕ} :
    ParamOracleOp K g nBound kBound → ℕ
  | .add => 1
  | .mul => 1
  | .const _ => 1
  | .oracle i _ => g.vars i.val + 1

@[simp] theorem ParamOracleOp.cost_add {g : ParamPolynomialFamily K} {nBound kBound : ℕ} :
    (ParamOracleOp.add (g := g) (nBound := nBound) (kBound := kBound)).cost = 1 := rfl

@[simp] theorem ParamOracleOp.cost_mul {g : ParamPolynomialFamily K} {nBound kBound : ℕ} :
    (ParamOracleOp.mul (g := g) (nBound := nBound) (kBound := kBound)).cost = 1 := rfl

@[simp] theorem ParamOracleOp.cost_const {g : ParamPolynomialFamily K} {nBound kBound : ℕ}
    (a : K) :
    (ParamOracleOp.const (g := g) (nBound := nBound) (kBound := kBound) a).cost = 1 := rfl

@[simp] theorem ParamOracleOp.cost_oracle {g : ParamPolynomialFamily K} {nBound kBound : ℕ}
    (i : Fin (nBound + 1)) (j : Fin (kBound + 1)) :
    (ParamOracleOp.oracle (g := g) i j).cost = g.vars i.val + 1 := rfl

/-- Total oracle-circuit size, charging `g.vars i + 1` per oracle gate and `1` per arithmetic
gate. -/
@[expose] def oracleCircuitSize {g : ParamPolynomialFamily K} {nBound kBound m p : ℕ}
    (c : Circuit (paramOracleSignature g nBound kBound) m p) : ℕ :=
  ∑ idx : Fin c.size, ParamOracleOp.cost (c.program.lines idx).op

theorem oracleCircuitSize_eq_sum {g : ParamPolynomialFamily K} {nBound kBound m p : ℕ}
    (c : Circuit (paramOracleSignature g nBound kBound) m p) :
    oracleCircuitSize c = ∑ idx : Fin c.size, ParamOracleOp.cost (c.program.lines idx).op := rfl

/-- Formal polynomial interpretation of oracle circuits in `MvPolynomial (Fin m) K`. -/
@[expose] noncomputable def paramOracleInterp (g : ParamPolynomialFamily K) (nBound kBound m : ℕ) :
    Interpretation (paramOracleSignature g nBound kBound) (MvPolynomial (Fin m) K)
  | .add, x => x 0 + x 1
  | .mul, x => x 0 * x 1
  | .const a, _ => C a
  | .oracle i j, x => aeval x (g.poly i.val j.val)

@[simp] theorem paramOracleInterp_add (g : ParamPolynomialFamily K) (nBound kBound m : ℕ)
    (x : Fin 2 → MvPolynomial (Fin m) K) :
    paramOracleInterp g nBound kBound m .add x = x 0 + x 1 := rfl

@[simp] theorem paramOracleInterp_mul (g : ParamPolynomialFamily K) (nBound kBound m : ℕ)
    (x : Fin 2 → MvPolynomial (Fin m) K) :
    paramOracleInterp g nBound kBound m .mul x = x 0 * x 1 := rfl

@[simp] theorem paramOracleInterp_const (g : ParamPolynomialFamily K) (nBound kBound m : ℕ)
    (a : K) (x : Fin 0 → MvPolynomial (Fin m) K) :
    paramOracleInterp g nBound kBound m (.const a) x = C a := rfl

@[simp] theorem paramOracleInterp_oracle (g : ParamPolynomialFamily K) (nBound kBound m : ℕ)
    (i : Fin (nBound + 1)) (j : Fin (kBound + 1))
    (x : Fin (g.vars i.val) → MvPolynomial (Fin m) K) :
    paramOracleInterp g nBound kBound m (.oracle i j) x = aeval x (g.poly i.val j.val) := rfl

/-- Formal polynomial computed at output `out` of an oracle circuit. -/
@[expose] noncomputable def oracleCircuitPoly {g : ParamPolynomialFamily K} {nBound kBound m p : ℕ}
    (c : Circuit (paramOracleSignature g nBound kBound) m p) (out : Fin p) :
    MvPolynomial (Fin m) K :=
  c.eval (paramOracleInterp g nBound kBound m) X out

theorem oracleCircuitPoly_eq_eval {g : ParamPolynomialFamily K} {nBound kBound m p : ℕ}
    (c : Circuit (paramOracleSignature g nBound kBound) m p) (out : Fin p) :
    oracleCircuitPoly c out = c.eval (paramOracleInterp g nBound kBound m) X out := rfl

/-- Definition 4.16 (fpt-c-reduction `f ≤_c^{fpt} g`): `f_{n,k}` is computed by an oracle circuit
of fpt-bounded size using oracle gates from `G_{q n * s k, t k}`. -/
@[expose] def IsFptCReduction (f g : ParamPolynomialFamily K) : Prop :=
  ∃ (q s t : ℕ → ℕ), PolynomiallyBounded q ∧
    ∃ c : ∀ n k, Circuit (paramOracleSignature g (q n * s k) (t k)) (f.vars n) 1,
      FptBounded (fun n k => oracleCircuitSize (c n k)) ∧
      ∀ n k, oracleCircuitPoly (c n k) 0 = f.poly n k

end OracleCircuits

/-! ### Unbounded fan-in arithmetic circuits and the `VW[t]` hierarchy (Definitions 4.14 & 4.15) -/

section VW

/-- Unbounded fan-in arithmetic gate operations: arbitrary-arity addition and multiplication, plus
constants from `K`. Gates of arity `≤ 2` are bounded fan-in; gates of arity `> 2` are unbounded
fan-in (matching `Cslib.Circuits.Circuit.weft`). -/
inductive UnboundedArithOp (K : Type u) : Type u
  | add (arity : ℕ)
  | mul (arity : ℕ)
  | const (c : K)

/-- Arity of an unbounded fan-in arithmetic operation. -/
abbrev UnboundedArithOp.arity {K : Type u} : UnboundedArithOp K → ℕ
  | .add m => m
  | .mul m => m
  | .const _ => 0

theorem UnboundedArithOp.arity_add {K : Type u} (m : ℕ) :
    (UnboundedArithOp.add (K := K) m).arity = m := rfl

theorem UnboundedArithOp.arity_mul {K : Type u} (m : ℕ) :
    (UnboundedArithOp.mul (K := K) m).arity = m := rfl

theorem UnboundedArithOp.arity_const {K : Type u} (a : K) :
    (UnboundedArithOp.const a).arity = 0 := rfl

/-- Signature of unbounded fan-in arithmetic circuits over `K`. -/
abbrev unboundedArithSignature (K : Type u) : Signature.{u} where
  Op := UnboundedArithOp K
  Arity := UnboundedArithOp.arity

@[simp] theorem unboundedArithSignature_arity {K : Type u} (op : UnboundedArithOp K) :
    (unboundedArithSignature K).Arity op = op.arity := rfl

section VWCommSemiring

variable {K : Type u} [CommSemiring K]

/-- Interpretation of unbounded fan-in arithmetic operations in a commutative semiring `R`. -/
@[expose] def unboundedArithInterpWith {R : Type*} [CommSemiring R] (constant : K → R) :
    Interpretation (unboundedArithSignature K) R
  | .add _, x => ∑ i, x i
  | .mul _, x => ∏ i, x i
  | .const a, _ => constant a

omit [CommSemiring K] in
@[simp] theorem unboundedArithInterpWith_add {R : Type*} [CommSemiring R] (constant : K → R)
    (m : ℕ) (x : Fin m → R) :
    unboundedArithInterpWith constant (.add m) x = ∑ i, x i := rfl

omit [CommSemiring K] in
@[simp] theorem unboundedArithInterpWith_mul {R : Type*} [CommSemiring R] (constant : K → R)
    (m : ℕ) (x : Fin m → R) :
    unboundedArithInterpWith constant (.mul m) x = ∏ i, x i := rfl

omit [CommSemiring K] in
@[simp] theorem unboundedArithInterpWith_const {R : Type*} [CommSemiring R] (constant : K → R)
    (a : K) (x : Fin 0 → R) :
    unboundedArithInterpWith constant (.const a) x = constant a := rfl

/-- Formal polynomial computed at output `j` of an unbounded fan-in arithmetic circuit. -/
@[expose] noncomputable def unboundedPolynomial {n m : ℕ}
    (c : Circuit (unboundedArithSignature K) n m) (j : Fin m) : MvPolynomial (Fin n) K :=
  c.eval (unboundedArithInterpWith (K := K) C) X j

theorem unboundedPolynomial_eq_eval {n m : ℕ}
    (c : Circuit (unboundedArithSignature K) n m) (j : Fin m) :
    unboundedPolynomial c j = c.eval (unboundedArithInterpWith (K := K) C) X j := rfl

/-- Size of an unbounded fan-in arithmetic circuit (counting wires + gates so fan-in is charged). -/
@[expose] def unboundedSize {n m : ℕ} (c : Circuit (unboundedArithSignature K) n m) : ℕ :=
  ∑ idx : Fin c.size, ((c.program.lines idx).op.arity + 1)

omit [CommSemiring K] in
theorem unboundedSize_eq_sum {n m : ℕ} (c : Circuit (unboundedArithSignature K) n m) :
    unboundedSize c = ∑ idx : Fin c.size, ((c.program.lines idx).op.arity + 1) := rfl

/-- The set `⟨q, k⟩` of Boolean vectors of length `q` with Hamming weight exactly `k`. -/
@[expose] def weightKVectors (q k : ℕ) : Finset (Fin q → Bool) :=
  Finset.univ.filter fun e => (Finset.univ.filter fun i => e i = true).card = k

@[simp] theorem mem_weightKVectors_iff {q k : ℕ} {e : Fin q → Bool} :
    e ∈ weightKVectors q k ↔ (Finset.univ.filter fun i => e i = true).card = k := by
  simp [weightKVectors]

theorem weightKVectors_eq_filter (q k : ℕ) :
    weightKVectors q k =
      Finset.univ.filter fun e => (Finset.univ.filter fun i => e i = true).card = k := rfl

/-- The bounded exponential sum `∑_{e ∈ ⟨q, k⟩} P(X, e)` over weight-`k` Boolean vectors. -/
@[expose] noncomputable def weightKBooleanSum {n : ℕ} (q k : ℕ)
    (P : MvPolynomial (Fin (n + q)) K) : MvPolynomial (Fin n) K :=
  ∑ e ∈ weightKVectors q k, projection (booleanAssignment e) P

theorem weightKBooleanSum_eq_sum {n : ℕ} (q k : ℕ) (P : MvPolynomial (Fin (n + q)) K) :
    weightKBooleanSum q k P = ∑ e ∈ weightKVectors q k, projection (booleanAssignment e) P := rfl

/-- The parameterized family obtained by taking weight-`k` Boolean sums of a polynomial family
`g_n(X_1, …, X_{p n}, Y_1, …, Y_{q n})`. -/
@[expose] noncomputable def weightKSumFamily (p q : ℕ → ℕ)
    (g : ∀ n, MvPolynomial (Fin (p n + q n)) K) : ParamPolynomialFamily K where
  vars := p
  poly n k := weightKBooleanSum (q n) k (g n)

@[simp] theorem weightKSumFamily_vars (p q : ℕ → ℕ)
    (g : ∀ n, MvPolynomial (Fin (p n + q n)) K) :
    (weightKSumFamily p q g).vars = p := rfl

@[simp] theorem weightKSumFamily_poly (p q : ℕ → ℕ)
    (g : ∀ n, MvPolynomial (Fin (p n + q n)) K) (n k : ℕ) :
    (weightKSumFamily p q g).poly n k = weightKBooleanSum (q n) k (g n) := rfl

end VWCommSemiring

/-- Definition 4.15 (1): the class `VW[t]` over `K`. A parameterized p-family `f` belongs to `VW[t]`
iff it fpt-substitutes into `∑_{e ∈ ⟨q(n), k⟩} g_n(X, e)` for a p-family `(g_n)` computed by
constant-depth, weft-`≤ t`, polynomial-size unbounded fan-in arithmetic circuits. -/
@[expose] def VW (K : Type u) [CommSemiring K] (t : ℕ) : Set (ParamPolynomialFamily K) :=
  {f | f.IsParamPFamily ∧
    ∃ (p q : ℕ → ℕ) (d : ℕ)
      (c : ∀ n, Circuit (unboundedArithSignature K) (p n + q n) 1),
      PolynomiallyBounded p ∧
      PolynomiallyBounded q ∧
      PolynomiallyBounded (fun n => unboundedSize (c n)) ∧
      PolynomiallyBounded (fun n => (unboundedPolynomial (c n) 0).totalDegree) ∧
      (∀ n, (c n).depth ≤ d) ∧
      (∀ n, (c n).weft ≤ t) ∧
      IsFptSubstitution f (weightKSumFamily p q fun n => unboundedPolynomial (c n) 0)}

/-- Definition 4.15 (2): `VW_deg[t]` is the subclass of `VW[t]` of families parameterized by the
degree. -/
@[expose] def VWDeg (K : Type u) [CommSemiring K] (t : ℕ) : Set (ParamPolynomialFamily K) :=
  {f | f ∈ VW K t ∧ f.IsDegreeParameterized}

section VWHardness

variable {K : Type u} [CommSemiring K]

@[simp] theorem mem_VWDeg_iff {t : ℕ} {f : ParamPolynomialFamily K} :
    f ∈ VWDeg K t ↔ f ∈ VW K t ∧ f.IsDegreeParameterized := Iff.rfl

/-! ### Hardness and completeness definitions (Section 6) -/

/-- `VW[t]`-hardness under fpt-substitutions. -/
@[expose] def IsVWHardSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VW K t, IsFptSubstitution g f

/-- `VW[t]`-completeness under fpt-substitutions. -/
@[expose] def IsVWCompleteSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VW K t ∧ IsVWHardSubst t f

/-- `VW[t]`-hardness under fpt-c-reductions. -/
@[expose] def IsVWHardC (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VW K t, IsFptCReduction g f

/-- `VW[t]`-completeness under fpt-c-reductions. -/
@[expose] def IsVWCompleteC (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VW K t ∧ IsVWHardC t f

/-- `VW_deg[t]`-hardness under fpt-substitutions. -/
@[expose] def IsVWDegHardSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VWDeg K t, IsFptSubstitution g f

/-- `VW_deg[t]`-completeness under fpt-substitutions. -/
@[expose] def IsVWDegCompleteSubst (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VWDeg K t ∧ IsVWDegHardSubst t f

/-- `VW_deg[t]`-hardness under fpt-projections. -/
@[expose] def IsVWDegHardProj (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  ∀ g ∈ VWDeg K t, IsFptProjection g f

/-- `VW_deg[t]`-completeness under fpt-projections. -/
@[expose] def IsVWDegCompleteProj (t : ℕ) (f : ParamPolynomialFamily K) : Prop :=
  f ∈ VWDeg K t ∧ IsVWDegHardProj t f

end VWHardness

end VW

end Papers.lipics_ipec_2019_3
