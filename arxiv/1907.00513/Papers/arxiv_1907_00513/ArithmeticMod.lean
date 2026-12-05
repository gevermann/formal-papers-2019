module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthé van der Lee, "Elementary Proof of a
   Theorem of Hawkes, Isaacs and Özaydın", arXiv:1907.00513, https://arxiv.org/abs/1907.00513.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import Papers.arxiv_1907_00513.GroupAction

/-!
# Special Arithmetic Functions Modulo $n$ and Wielandt Convolution Equivalences

This module formalizes Section 3 of Matthé van der Lee, *Elementary Proof of a Theorem of Hawkes,
Isaacs and Özaydın* (`arXiv:1907.00513`, `main.tex`): the commutative
ring $\mathrm{Ar}_n$ (`ArithmeticFunction (ZMod n)`), the unitary subring
$R_n = \{f \in \mathrm{Ar}_n \mid \forall t \mid n,\, f(t) \equiv 0 \pmod t\}$ (`specialSubring n`)
of special arithmetic functions modulo $n$, closure under Dirichlet inversion
($R_n^* = R_n \cap \mathrm{Ar}_n^*$), the convolution transfer equivalences linking $\mu$,
$E = \zeta$, $\varphi$, and the Wielandt binomial function $b_m$ (`wielandtBinomArith`), and the
strengthened divisor-sum congruence equivalence over both `ZMod n` and `ℤ`.

## Main declarations

- `Papers.arxiv_1907_00513.specialSubring`: the unitary subring $R_n \le \mathrm{Ar}_n$ of
  special arithmetic functions modulo $n$, with `mem_specialSubring_iff`,
  `castHom_eq_zero_iff_dvd_val`, and `mem_specialSubring_iff_dvd_val`.
- `Papers.arxiv_1907_00513.inv_mem_specialSubring`,
  `Papers.arxiv_1907_00513.isUnit_specialSubring_iff`: unit-inverse closure
  $R_n^* = R_n \cap \mathrm{Ar}_n^*$.
- `Papers.arxiv_1907_00513.mul_mem_specialSubring_of_mul_moebius_mem`,
  `Papers.arxiv_1907_00513.mul_moebius_mem_specialSubring_iff`,
  `Papers.arxiv_1907_00513.mul_zeta_mem_specialSubring_iff_units`,
  `Papers.arxiv_1907_00513.mul_zeta_mem_specialSubring_iff_isUnit`: convolution transfer criteria
  modulo $R_n$.
- `Papers.arxiv_1907_00513.coe_totient_mul_zeta`,
  `Papers.arxiv_1907_00513.coe_id_mem_specialSubring`,
  `Papers.arxiv_1907_00513.isUnit_coe_totient`,
  `Papers.arxiv_1907_00513.coe_totient_mul_zeta_mem_specialSubring`: specialization to Euler's
  totient $\varphi$.
- `Papers.arxiv_1907_00513.wielandtBinomArith`,
  `Papers.arxiv_1907_00513.mul_zeta_mem_specialSubring_iff_mul_wielandtBinomArith`: equivalence
  $h * E \in R_n \iff h * b_m \in R_n$ for $m > 0$.
- `Papers.arxiv_1907_00513.forall_castHom_sum_divisors_eq_zero_iff_exists_wielandtBinom`,
  `Papers.arxiv_1907_00513.forall_dvd_sum_divisors_iff_exists_wielandtBinom`: divisor-sum
  congruence equivalence with divisor-dependent $m > 0$, over `ZMod n` and over `ℤ`.
- `Papers.arxiv_1907_00513.specialSubring_nonvacuity_six`: non-vacuity check on `n = 6`.

## Source correspondence

All references are to `main.tex`:
- Section 3 (lines 117–138): `ArithmeticFunction (ZMod n)`,
  `ArithmeticFunction.coe_zeta_mul_coe_moebius` (Equation (1)), `specialSubring`,
  `mem_specialSubring_iff`, `castHom_eq_zero_iff_dvd_val`, `mem_specialSubring_iff_dvd_val`.
- Proposition 3.1 (lines 139–147): `specialSubring`,
  `inv_mem_specialSubring`, `isUnit_specialSubring_iff`.
- Corollary 3.2 (lines 149–167):
  `mul_mem_specialSubring_of_mul_moebius_mem`, `mul_moebius_mem_specialSubring_iff`,
  `mul_zeta_mem_specialSubring_iff_units`, `mul_zeta_mem_specialSubring_iff_isUnit`.
- Section 3 remark (lines 169–170): `coe_totient_mul_zeta`, `coe_id_mem_specialSubring`,
  `isUnit_coe_totient`, `coe_totient_mul_zeta_mem_specialSubring`.
- Proposition 3.3 (lines 171–184): `wielandtBinomArith`,
  `wielandtBinomArith_def`, `wielandtBinomArith_apply`, `wielandtBinomArith_one`,
  `isUnit_wielandtBinomArith`, `wielandtBinomArith_mul_totient_mem_specialSubring`,
  `wielandtBinomArith_mul_moebius_mem_specialSubring`,
  `mul_zeta_mem_specialSubring_iff_mul_wielandtBinomArith`.
- Corollary 3.4 (lines 188–202):
  `forall_castHom_sum_divisors_eq_zero_iff_exists_wielandtBinom`,
  `forall_dvd_sum_divisors_iff_exists_wielandtBinom`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1907_00513

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### 1. The Subring $R_n$ of Special Arithmetic Functions Modulo $n$ -/

section SpecialSubring

private lemma castHom_mul_eq_zero_of_mul_eq {n d k t : ℕ} (hdn : d ∣ n) (hkn : k ∣ n)
    (htn : t ∣ n) (hdkt : d * k = t) {x y : ZMod n}
    (hx : ZMod.castHom hdn (ZMod d) x = 0) (hy : ZMod.castHom hkn (ZMod k) y = 0) :
    ZMod.castHom htn (ZMod t) (x * y) = 0 := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  rw [ZMod.castHom_apply, ZMod.cast_intCast hdn, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  rw [ZMod.castHom_apply, ZMod.cast_intCast hkn, ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
  rw [← Int.cast_mul, ZMod.castHom_apply, ZMod.cast_intCast htn,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← hdkt, Nat.cast_mul]
  exact mul_dvd_mul hx hy

/-- For $n > 0$ and a divisor $t \mid n$, an element $x \in \mathbb{Z}/n\mathbb{Z}$ projects to $0$
in $\mathbb{Z}/t\mathbb{Z}$ if and only if $t$ divides its canonical representative `x.val`. -/
theorem castHom_eq_zero_iff_dvd_val {n t : ℕ} (hn : 0 < n) (htn : t ∣ n) (x : ZMod n) :
    ZMod.castHom htn (ZMod t) x = 0 ↔ t ∣ x.val := by
  let _ : NeZero n := ⟨hn.ne'⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.castHom_apply, ZMod.cast_natCast htn, CharP.cast_eq_zero_iff (ZMod t) t x.val]

/-- The unitary subring $R_n = \{f \in \mathrm{Ar}_n \mid \forall t \mid n,\, f(t) \equiv 0
\pmod{t}\}$ of special arithmetic functions modulo $n$. -/
def specialSubring (n : ℕ) : Subring (ArithmeticFunction (ZMod n)) where
  carrier := {f | ∀ (t : ℕ) (htn : t ∣ n), ZMod.castHom htn (ZMod t) (f t) = 0}
  mul_mem' {f g} hf hg t htn := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    rw [ArithmeticFunction.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, _⟩
    have hx1_dvd : x.1 ∣ n := dvd_trans ⟨x.2, hprod.symm⟩ htn
    have hx2_dvd : x.2 ∣ n := dvd_trans ⟨x.1, by rw [mul_comm, hprod]⟩ htn
    exact castHom_mul_eq_zero_of_mul_eq hx1_dvd hx2_dvd htn hprod (hf x.1 hx1_dvd) (hg x.2 hx2_dvd)
  one_mem' t htn := by
    rcases eq_or_ne t 1 with rfl | ht1
    · exact Subsingleton.elim _ _
    · rw [ArithmeticFunction.one_apply_ne ht1, map_zero]
  add_mem' {f g} hf hg t htn := by
    rw [add_apply, map_add, hf t htn, hg t htn, add_zero]
  zero_mem' t _ := by simp
  neg_mem' {f} hf t htn := by
    rw [neg_apply, map_neg, hf t htn, neg_zero]

/-- Membership characterization for the special subring $R_n$. -/
@[simp, grind =]
theorem mem_specialSubring_iff {n : ℕ} {f : ArithmeticFunction (ZMod n)} :
    f ∈ specialSubring n ↔ ∀ (t : ℕ) (htn : t ∣ n), ZMod.castHom htn (ZMod t) (f t) = 0 :=
  Iff.rfl

/-- Characterization of $f \in R_n$ for $n > 0$ via divisibility of canonical representatives
`t ∣ (f t).val`. -/
theorem mem_specialSubring_iff_dvd_val {n : ℕ} (hn : 0 < n) {f : ArithmeticFunction (ZMod n)} :
    f ∈ specialSubring n ↔ ∀ (t : ℕ), t ∣ n → t ∣ (f t).val := by
  rw [mem_specialSubring_iff]
  exact forall_congr' fun t ↦ forall_congr' fun htn ↦ castHom_eq_zero_iff_dvd_val hn htn (f t)

/-- If a unit $u \in \mathrm{Ar}_n^*$ belongs to the special subring $R_n$, then its Dirichlet
inverse $u^{-1}$ also belongs to $R_n$. -/
theorem inv_mem_specialSubring {n : ℕ} {u : (ArithmeticFunction (ZMod n))ˣ}
    (hu : (u : ArithmeticFunction (ZMod n)) ∈ specialSubring n) :
    (↑u⁻¹ : ArithmeticFunction (ZMod n)) ∈ specialSubring n := by
  rw [mem_specialSubring_iff] at hu ⊢
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htn
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    rcases eq_or_ne t 1 with rfl | ht1
    · exact Subsingleton.elim _ _
    have hmul_zero : ((u : ArithmeticFunction (ZMod n)) * ↑u⁻¹) t = 0 := by
      rw [Units.mul_inv, ArithmeticFunction.one_apply_ne ht1]
    rw [ArithmeticFunction.mul_apply] at hmul_zero
    have hmem1t : (1, t) ∈ t.divisorsAntidiagonal := by
      simp [Nat.mem_divisorsAntidiagonal, ht0]
    rw [← Finset.add_sum_erase _ _ hmem1t] at hmul_zero
    have hφ := congrArg (ZMod.castHom htn (ZMod t)) hmul_zero
    rw [map_zero, map_add, map_mul, map_sum] at hφ
    have hrest :
        ∑ x ∈ t.divisorsAntidiagonal.erase (1, t),
          (ZMod.castHom htn (ZMod t))
            ((u : ArithmeticFunction (ZMod n)) x.1 *
              (↑u⁻¹ : ArithmeticFunction (ZMod n)) x.2) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rcases Finset.mem_erase.mp hx with ⟨hxne, hxmem⟩
      rcases Nat.mem_divisorsAntidiagonal.mp hxmem with ⟨hprod, _⟩
      have hx1_pos : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦ ht0 (by rw [← hprod, h0, zero_mul])
      have hx2_pos : 0 < x.2 := Nat.pos_of_ne_zero fun h0 ↦ ht0 (by rw [← hprod, h0, mul_zero])
      have hx1_gt : 1 < x.1 := by
        by_contra hle
        have hx1_eq : x.1 = 1 := by omega
        have hx2_eq : x.2 = t := by
          rw [hx1_eq, one_mul] at hprod
          exact hprod
        exact hxne (Prod.ext hx1_eq hx2_eq)
      have hx2_lt : x.2 < t := by
        rw [← hprod]
        exact lt_mul_of_one_lt_left hx2_pos hx1_gt
      have hx1_dvd : x.1 ∣ n := dvd_trans ⟨x.2, hprod.symm⟩ htn
      have hx2_dvd : x.2 ∣ n := dvd_trans ⟨x.1, by rw [mul_comm, hprod]⟩ htn
      exact castHom_mul_eq_zero_of_mul_eq hx1_dvd hx2_dvd htn hprod
        (hu x.1 hx1_dvd) (ih x.2 hx2_lt hx2_dvd)
    rw [hrest, add_zero] at hφ
    have hu1 : IsUnit ((u : ArithmeticFunction (ZMod n)) 1) :=
      ArithmeticFunction.isUnit_iff_isUnit_apply_one.mp u.isUnit
    exact (hu1.map (ZMod.castHom htn (ZMod t))).mul_right_eq_zero.mp hφ

/-- An element $f \in R_n$ is a unit in $R_n$ if and only if it is a unit in $\mathrm{Ar}_n$
($R_n^* = R_n \cap \mathrm{Ar}_n^*$). -/
@[simp, grind =]
theorem isUnit_specialSubring_iff {n : ℕ} {f : specialSubring n} :
    IsUnit f ↔ IsUnit (f : ArithmeticFunction (ZMod n)) := by
  constructor
  · exact fun hf ↦ hf.map (specialSubring n).subtype
  · intro hf
    refine ⟨⟨f, ⟨↑hf.unit⁻¹, inv_mem_specialSubring ?_⟩,
      Subtype.ext hf.unit.val_inv, Subtype.ext hf.unit.inv_val⟩, rfl⟩
    simpa only [IsUnit.unit_spec] using f.2

end SpecialSubring

/-! ### 2. Convolution Transfer Lemmas and Specialization to $\varphi$ -/

section ConvolutionTransfer

/-- If $f * \zeta \in R_n$ and $h * \mu \in R_n$, then $h * f \in R_n$. -/
theorem mul_mem_specialSubring_of_mul_moebius_mem {n : ℕ} {f h : ArithmeticFunction (ZMod n)}
    (hfE : f * ζ ∈ specialSubring n) (hh : h * μ ∈ specialSubring n) :
    h * f ∈ specialSubring n := by
  have hprod : (h * μ) * (f * ζ) = h * f := by
    calc
      (h * μ) * (f * ζ) = h * f * (μ * ζ) := by ring
      _ = h * f * 1 := by rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
      _ = h * f := mul_one _
  exact hprod ▸ (specialSubring n).mul_mem hh hfE

/-- If $f \in \mathrm{Ar}_n^*$ satisfies $f * \zeta \in R_n$, then $h * \mu \in R_n$ if and only if
$h * f \in R_n$. -/
theorem mul_moebius_mem_specialSubring_iff {n : ℕ} {f h : ArithmeticFunction (ZMod n)}
    (hfE : f * ζ ∈ specialSubring n) (hf : IsUnit f) :
    h * μ ∈ specialSubring n ↔ h * f ∈ specialSubring n := by
  refine ⟨mul_mem_specialSubring_of_mul_moebius_mem hfE, fun hhf ↦ ?_⟩
  let w : (ArithmeticFunction (ZMod n))ˣ := hf.unit * ArithmeticFunction.zetaUnit
  have hw : (w : ArithmeticFunction (ZMod n)) ∈ specialSubring n := by
    simpa [w] using hfE
  have hwinv : (↑w⁻¹ : ArithmeticFunction (ZMod n)) ∈ specialSubring n :=
    inv_mem_specialSubring hw
  have hwinv_eq : (↑w⁻¹ : ArithmeticFunction (ZMod n)) = ↑hf.unit⁻¹ * μ := by
    simp [w, mul_inv_rev, mul_comm]
  have hprod : (h * f) * (↑hf.unit⁻¹ * μ) = h * μ := by
    calc
      (h * f) * (↑hf.unit⁻¹ * μ) = h * (f * ↑hf.unit⁻¹) * μ := by ring
      _ = h * 1 * μ := by rw [IsUnit.mul_val_inv]
      _ = h * μ := by rw [mul_one]
  exact hprod ▸ (specialSubring n).mul_mem hhf (hwinv_eq ▸ hwinv)

/-- For a unit $u \in \mathrm{Ar}_n^*$ with $u * \zeta \in R_n$, one has
$h * \zeta \in R_n \iff h * u^{-1} \in R_n$. -/
theorem mul_zeta_mem_specialSubring_iff_units {n : ℕ} {u : (ArithmeticFunction (ZMod n))ˣ}
    {h : ArithmeticFunction (ZMod n)}
    (huE : (u : ArithmeticFunction (ZMod n)) * ζ ∈ specialSubring n) :
    h * ζ ∈ specialSubring n ↔ h * ↑u⁻¹ ∈ specialSubring n := by
  let w : (ArithmeticFunction (ZMod n))ˣ := u * ArithmeticFunction.zetaUnit
  have hw : (w : ArithmeticFunction (ZMod n)) ∈ specialSubring n := by
    simpa [w] using huE
  have hwinv : (↑w⁻¹ : ArithmeticFunction (ZMod n)) ∈ specialSubring n :=
    inv_mem_specialSubring hw
  have hwinv_eq : (↑w⁻¹ : ArithmeticFunction (ZMod n)) = ↑u⁻¹ * μ := by
    simp [w, mul_inv_rev, mul_comm]
  constructor
  · intro hhE
    have hprod : (h * ζ) * (↑u⁻¹ * μ) = h * ↑u⁻¹ := by
      calc
        (h * ζ) * (↑u⁻¹ * μ) = h * ↑u⁻¹ * (ζ * μ) := by ring
        _ = h * ↑u⁻¹ * 1 := by rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
        _ = h * ↑u⁻¹ := mul_one _
    exact hprod ▸ (specialSubring n).mul_mem hhE (hwinv_eq ▸ hwinv)
  · intro hhu
    have hprod : (h * ↑u⁻¹) * (↑u * ζ) = h * ζ := by
      calc
        (h * ↑u⁻¹) * (↑u * ζ) = h * (↑u⁻¹ * ↑u) * ζ := by ring
        _ = h * 1 * ζ := by rw [Units.inv_mul]
        _ = h * ζ := by rw [mul_one]
    exact hprod ▸ (specialSubring n).mul_mem hhu huE

/-- For $f \in \mathrm{Ar}_n$ with `hf : IsUnit f` and $f * \zeta \in R_n$, one has
$h * \zeta \in R_n \iff h * f^{-1} \in R_n$. -/
theorem mul_zeta_mem_specialSubring_iff_isUnit {n : ℕ} {f h : ArithmeticFunction (ZMod n)}
    (hfE : f * ζ ∈ specialSubring n) (hf : IsUnit f) :
    h * ζ ∈ specialSubring n ↔ h * ↑hf.unit⁻¹ ∈ specialSubring n :=
  mul_zeta_mem_specialSubring_iff_units (by simpa only [IsUnit.unit_spec] using hfE)

/-- Gauss's identity $\varphi * \zeta = I$ in $\mathrm{Ar}_n$. -/
theorem coe_totient_mul_zeta (n : ℕ) :
    (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) * ζ = ArithmeticFunction.id := by
  rw [← ArithmeticFunction.natCoe_mul, ArithmeticFunction.totient_mul_zeta]

/-- The identity arithmetic function $I(a) = a \pmod n$ belongs to the special subring $R_n$. -/
theorem coe_id_mem_specialSubring (n : ℕ) :
    (ArithmeticFunction.id : ArithmeticFunction (ZMod n)) ∈ specialSubring n := by
  rw [mem_specialSubring_iff]
  intro t htn
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply, ZMod.castHom_apply,
    ZMod.cast_natCast htn, CharP.cast_eq_zero]

/-- Euler's totient $\varphi$ is a unit in $\mathrm{Ar}_n$. -/
theorem isUnit_coe_totient (n : ℕ) :
    IsUnit (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) := by
  rw [ArithmeticFunction.isUnit_iff_isUnit_apply_one, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.totient_apply, Nat.totient_one, Nat.cast_one]
  exact isUnit_one

/-- In $\mathrm{Ar}_n$, the Dirichlet convolution $\varphi * \zeta$ lies in $R_n$. -/
theorem coe_totient_mul_zeta_mem_specialSubring (n : ℕ) :
    (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) * ζ ∈ specialSubring n := by
  rw [coe_totient_mul_zeta]
  exact coe_id_mem_specialSubring n

end ConvolutionTransfer

/-! ### 3. Wielandt Binomial Arithmetic Function and Divisor-Sum Equivalences -/

section WielandtEquivalence

/-- The Wielandt binomial coefficient $d \mapsto b_m(d) \pmod{n}$ as an element of
$\mathrm{Ar}_n$ (vanishing at $0$). -/
def wielandtBinomArith (n m : ℕ) : ArithmeticFunction (ZMod n) where
  toFun d := if d = 0 then 0 else (wielandtBinom m d : ZMod n)
  map_zero' := rfl

/-- Definitional formula for `wielandtBinomArith`. -/
theorem wielandtBinomArith_def (n m : ℕ) :
    wielandtBinomArith n m = ⟨fun d ↦ if d = 0 then 0 else (wielandtBinom m d : ZMod n), rfl⟩ := by
  rfl

/-- Pointwise evaluation of `wielandtBinomArith n m` at $d \in \mathbb{N}$. -/
@[simp, grind =]
theorem wielandtBinomArith_apply (n m d : ℕ) :
    wielandtBinomArith n m d = if d = 0 then 0 else (wielandtBinom m d : ZMod n) := by
  rfl

/-- Evaluation of `wielandtBinomArith n m` at a nonzero argument $d \neq 0$. -/
theorem wielandtBinomArith_apply_of_ne_zero {n m d : ℕ} (hd : d ≠ 0) :
    wielandtBinomArith n m d = (wielandtBinom m d : ZMod n) :=
  ite_eq_right hd

/-- At $d = 1$, `wielandtBinomArith n m` evaluates to $1$. -/
@[grind =]
theorem wielandtBinomArith_one (n m : ℕ) : wielandtBinomArith n m 1 = 1 := by
  simp [wielandtBinomArith_apply]

/-- For all $n, m \in \mathbb{N}$, `wielandtBinomArith n m` is a unit in $\mathrm{Ar}_n$ since
$b_m(1) = 1$. -/
theorem isUnit_wielandtBinomArith (n m : ℕ) : IsUnit (wielandtBinomArith n m) := by
  rw [ArithmeticFunction.isUnit_iff_isUnit_apply_one, wielandtBinomArith_one]
  exact isUnit_one

private lemma isCyclic_multiplicative_zmod (N : ℕ) :
    IsCyclic (Multiplicative (ZMod N)) := by
  refine ⟨⟨Multiplicative.ofAdd (1 : ZMod N), fun x ↦ ?_⟩⟩
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  refine ⟨z, ?_⟩
  change Multiplicative.ofAdd (1 : ZMod N) ^ z = x
  rw [← ofAdd_zsmul, zsmul_one, hz, ofAdd_toAdd]

/-- For $m > 0$, the convolution $b_m * \varphi$ lies in the special subring $R_n$. -/
theorem wielandtBinomArith_mul_totient_mem_specialSubring {n m : ℕ} (hm : 0 < m) :
    wielandtBinomArith n m * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈
      specialSubring n := by
  rw [mem_specialSubring_iff]
  intro t htn
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have ht : 0 < t := Nat.pos_of_ne_zero ht0
  have htm : 0 < t * m := Nat.mul_pos ht hm
  let _ : NeZero (t * m) := ⟨htm.ne'⟩
  let _ : IsCyclic (Multiplicative (ZMod (t * m))) := isCyclic_multiplicative_zmod (t * m)
  have hcard : Nat.card (Multiplicative (ZMod (t * m))) = t * m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hdvd := dvd_sum_wielandtBinom_mul_elementOrderCount hm ht hcard
  have hsum_eq :
      (∑ d ∈ t.divisors,
          wielandtBinom m d * elementOrderCount (Multiplicative (ZMod (t * m))) (t / d)) =
        ∑ d ∈ t.divisors, wielandtBinom m d * (t / d).totient := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have htd_dvd : t / d ∣ Nat.card (Multiplicative (ZMod (t * m))) := by
      rw [hcard]
      exact (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)).trans (dvd_mul_right t m)
    rw [elementOrderCount_eq_totient_of_isCyclic htd_dvd]
  rw [hsum_eq] at hdvd
  have hconv :
      (wielandtBinomArith n m * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n))) t =
        ((∑ d ∈ t.divisors, wielandtBinom m d * (t / d).totient : ℕ) : ZMod n) := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun x y ↦
        wielandtBinomArith n m x * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) y,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    rw [wielandtBinomArith_apply_of_ne_zero hd0, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.totient_apply, Nat.cast_mul]
  rw [hconv, ZMod.castHom_apply, ZMod.cast_natCast htn,
    CharP.cast_eq_zero_iff (ZMod t) t]
  exact hdvd

/-- For $m > 0$, the convolution $b_m * \mu$ lies in the special subring $R_n$. -/
theorem wielandtBinomArith_mul_moebius_mem_specialSubring {n m : ℕ} (hm : 0 < m) :
    wielandtBinomArith n m * μ ∈ specialSubring n :=
  (mul_moebius_mem_specialSubring_iff (coe_totient_mul_zeta_mem_specialSubring n)
    (isUnit_coe_totient n)).mpr (wielandtBinomArith_mul_totient_mem_specialSubring hm)

/-- For $m > 0$ and any $h \in \mathrm{Ar}_n$, $h * \zeta \in R_n$ if and only if
$h * b_m \in R_n$. -/
theorem mul_zeta_mem_specialSubring_iff_mul_wielandtBinomArith {n m : ℕ} (hm : 0 < m)
    (h : ArithmeticFunction (ZMod n)) :
    h * ζ ∈ specialSubring n ↔ h * wielandtBinomArith n m ∈ specialSubring n := by
  let u : (ArithmeticFunction (ZMod n))ˣ := (isUnit_wielandtBinomArith n m).unit
  let w : (ArithmeticFunction (ZMod n))ˣ := u * ArithmeticFunction.zetaUnit⁻¹
  have hw : (w : ArithmeticFunction (ZMod n)) ∈ specialSubring n := by
    simpa [w, u] using wielandtBinomArith_mul_moebius_mem_specialSubring (n := n) hm
  have hwinv : (↑w⁻¹ : ArithmeticFunction (ZMod n)) ∈ specialSubring n :=
    inv_mem_specialSubring hw
  have huinv_zeta : (↑u⁻¹ : ArithmeticFunction (ZMod n)) * ζ ∈ specialSubring n := by
    have heq : (↑w⁻¹ : ArithmeticFunction (ZMod n)) = ↑u⁻¹ * ζ := by
      simp [w, mul_inv_rev, mul_comm]
    exact heq ▸ hwinv
  simpa [u] using mul_zeta_mem_specialSubring_iff_units (u := u⁻¹) (h := h) huinv_zeta

private def mapCastHom {n t : ℕ} (ht : t ∣ n) (h : ArithmeticFunction (ZMod n)) :
    ArithmeticFunction (ZMod t) where
  toFun d := ZMod.castHom ht (ZMod t) (h d)
  map_zero' := by simp

private lemma mapCastHom_apply {n t : ℕ} (ht : t ∣ n) (h : ArithmeticFunction (ZMod n)) (d : ℕ) :
    mapCastHom ht h d = ZMod.castHom ht (ZMod t) (h d) :=
  rfl

private lemma castHom_self_apply {t : ℕ} (x : ZMod t) :
    ZMod.castHom dvd_rfl (ZMod t) x = x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  simp

private lemma castHom_comp_apply {n t k : ℕ} (hkt : k ∣ t) (ht : t ∣ n) (x : ZMod n) :
    ZMod.castHom hkt (ZMod k) (ZMod.castHom ht (ZMod t) x) =
      ZMod.castHom (hkt.trans ht) (ZMod k) x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  simp

private lemma mul_wielandtBinomArith_apply {n m t : ℕ} (h : ArithmeticFunction (ZMod n)) :
    (h * wielandtBinomArith n m) t =
      ∑ d ∈ t.divisors, h d * (wielandtBinom m (t / d) : ZMod n) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun x y ↦ h x * wielandtBinomArith n m y]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have htd0 : t / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)).ne'
  rw [wielandtBinomArith_apply_of_ne_zero htd0]

/-- Strengthened divisor-sum equivalence over `ZMod n`: $\sum_{d \mid t} h(d) \equiv 0 \pmod{t}$
holds for all $t \mid n$ if and only if for every $t \mid n$ there exists $m > 0$ such that
$\sum_{d \mid t} h(d) \, b_m(t / d) \equiv 0 \pmod{t}$. -/
theorem forall_castHom_sum_divisors_eq_zero_iff_exists_wielandtBinom {n : ℕ}
    (h : ArithmeticFunction (ZMod n)) :
    (∀ (t : ℕ) (ht : t ∣ n), ZMod.castHom ht (ZMod t) (∑ d ∈ t.divisors, h d) = 0) ↔
      ∀ (t : ℕ) (ht : t ∣ n), ∃ m > 0,
        ZMod.castHom ht (ZMod t)
          (∑ d ∈ t.divisors, h d * (wielandtBinom m (t / d) : ZMod n)) = 0 := by
  constructor
  · intro hh t ht
    refine ⟨1, Nat.one_pos, ?_⟩
    have hhE : h * ζ ∈ specialSubring n := by
      rw [mem_specialSubring_iff]
      intro k hk
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      exact hh k hk
    have hhb :=
      (mul_zeta_mem_specialSubring_iff_mul_wielandtBinomArith Nat.one_pos h).mp hhE
    rw [mem_specialSubring_iff] at hhb
    simpa only [mul_wielandtBinomArith_apply] using hhb t ht
  · intro hh t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      obtain ⟨m, hm, htm⟩ := hh t ht
      have hmem_t : mapCastHom ht h * wielandtBinomArith t m ∈ specialSubring t := by
        rw [mem_specialSubring_iff]
        intro k hkt
        rcases eq_or_ne t k with rfl | htk
        · rw [mul_wielandtBinomArith_apply, castHom_self_apply, ← htm, map_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [map_mul, map_natCast, mapCastHom_apply]
        · have hk_lt : k < t := lt_of_le_of_ne (Nat.le_of_dvd ht_pos hkt) htk.symm
          have hk0 : k ≠ 0 := fun h0 ↦ ht0 (zero_dvd_iff.mp (h0 ▸ hkt))
          have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          have hk_zeta : mapCastHom (hkt.trans ht) h * ζ ∈ specialSubring k := by
            rw [mem_specialSubring_iff]
            intro j hjk
            have hj_lt : j < t := lt_of_le_of_lt (Nat.le_of_dvd hk_pos hjk) hk_lt
            rw [ArithmeticFunction.coe_mul_zeta_apply, map_sum, ← ih j hj_lt
              (hjk.trans (hkt.trans ht)), map_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [mapCastHom_apply, castHom_comp_apply]
          have hk_b :=
            (mul_zeta_mem_specialSubring_iff_mul_wielandtBinomArith hm
              (mapCastHom (hkt.trans ht) h)).mp hk_zeta
          rw [mem_specialSubring_iff] at hk_b
          have hk_self := hk_b k dvd_rfl
          rw [mul_wielandtBinomArith_apply, castHom_self_apply] at hk_self
          rw [mul_wielandtBinomArith_apply, ← hk_self, map_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [map_mul, map_natCast, mapCastHom_apply, castHom_comp_apply, mapCastHom_apply]
      have hzeta_t :=
        (mul_zeta_mem_specialSubring_iff_mul_wielandtBinomArith hm (mapCastHom ht h)).mpr hmem_t
      rw [mem_specialSubring_iff] at hzeta_t
      have hself := hzeta_t t dvd_rfl
      rw [ArithmeticFunction.coe_mul_zeta_apply, castHom_self_apply] at hself
      rw [map_sum, ← hself]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [mapCastHom_apply]

/-- Integer-valued divisor-sum equivalence: for any $h : \mathbb{N} \to \mathbb{Z}$,
$t \mid \sum_{d \mid t} h(d)$ holds for all $t \mid n$ if and only if for every $t \mid n$ there
exists $m > 0$ such that $t \mid \sum_{d \mid t} h(d) \, b_m(t / d)$. -/
theorem forall_dvd_sum_divisors_iff_exists_wielandtBinom {n : ℕ} (h : ℕ → ℤ) :
    (∀ t, t ∣ n → (t : ℤ) ∣ ∑ d ∈ t.divisors, h d) ↔
      ∀ t, t ∣ n → ∃ m > 0, (t : ℤ) ∣ ∑ d ∈ t.divisors, h d * (wielandtBinom m (t / d) : ℤ) := by
  let hMod : ArithmeticFunction (ZMod n) :=
    ⟨fun d ↦ if d = 0 then 0 else (h d : ZMod n), rfl⟩
  have h1 :
      (∀ t, t ∣ n → (t : ℤ) ∣ ∑ d ∈ t.divisors, h d) ↔
        ∀ (t : ℕ) (ht : t ∣ n), ZMod.castHom ht (ZMod t) (∑ d ∈ t.divisors, hMod d) = 0 := by
    refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
    have hsum : ∑ d ∈ t.divisors, hMod d = ((∑ d ∈ t.divisors, h d : ℤ) : ZMod n) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      exact ite_eq_right (Nat.pos_of_mem_divisors hd).ne'
    rw [hsum, ZMod.castHom_apply, ZMod.cast_intCast ht, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 :
      (∀ t, t ∣ n → ∃ m > 0, (t : ℤ) ∣ ∑ d ∈ t.divisors, h d * (wielandtBinom m (t / d) : ℤ)) ↔
        ∀ (t : ℕ) (ht : t ∣ n), ∃ m > 0,
          ZMod.castHom ht (ZMod t)
            (∑ d ∈ t.divisors, hMod d * (wielandtBinom m (t / d) : ZMod n)) = 0 := by
    refine forall_congr' fun t ↦ forall_congr' fun ht ↦ exists_congr fun m ↦
      and_congr_right fun _ ↦ ?_
    have hsum :
        (∑ d ∈ t.divisors, hMod d * (wielandtBinom m (t / d) : ZMod n)) =
          ((∑ d ∈ t.divisors, h d * (wielandtBinom m (t / d) : ℤ) : ℤ) : ZMod n) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      change (if d = 0 then 0 else (h d : ZMod n)) * (wielandtBinom m (t / d) : ZMod n) = _
      rw [ite_eq_right hd0, Int.cast_mul, Int.cast_natCast]
    rw [hsum, ZMod.castHom_apply, ZMod.cast_intCast ht, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [h1, h2]
  exact forall_castHom_sum_divisors_eq_zero_iff_exists_wielandtBinom hMod

end WielandtEquivalence

/-! ### 4. Concrete Non-Vacuity Check on $n = 6$ -/

section NonVacuity

/-- Concrete non-vacuity check on `specialSubring 6`: `ArithmeticFunction.id` and
`wielandtBinomArith 6 2 * totient` both lie in `specialSubring 6`, and `specialSubring 6` has a
nontrivial unit. -/
theorem specialSubring_nonvacuity_six :
    (ArithmeticFunction.id : ArithmeticFunction (ZMod 6)) ∈ specialSubring 6 ∧
      wielandtBinomArith 6 2 * (ArithmeticFunction.totient : ArithmeticFunction (ZMod 6)) ∈
        specialSubring 6 ∧
      IsUnit (wielandtBinomArith 6 2) :=
  ⟨coe_id_mem_specialSubring 6,
    wielandtBinomArith_mul_totient_mem_specialSubring (n := 6) (by decide),
    isUnit_wielandtBinomArith 6 2⟩

end NonVacuity

end Papers.arxiv_1907_00513
