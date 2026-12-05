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
public import Papers.arxiv_1907_00513.ArithmeticMod

/-!
# The Coset $\varphi^{-1} * R_n^* = E * R_n^*$ and Canonical Examples

This module formalizes the coset extension in Section 6 of Matthé van der Lee, *Elementary Proof of
a Theorem of Hawkes, Isaacs and Özaydın* (`arXiv:1907.00513`,
`main.tex`, lines 409–420): the coset equality
$\varphi^{-1} * R_n^* = E * R_n^*$ inside $\mathrm{Ar}_n^*$, the divisor-sum equivalence for any
element $b$ of that coset, and the four canonical examples $\varphi^{-1}(a) = \prod_{p \mid a}
(1 - p)$, $\sigma_1$, $\sigma_k$ ($k > 0$), and $a \mapsto u^a$ for $u \in (\mathbb{Z}/n)^*$.

## Main declarations

- `Papers.arxiv_1907_00513.isUnit_and_mul_totient_mem_specialSubring_iff_mul_moebius`,
  `Papers.arxiv_1907_00513.isUnit_and_mul_totient_mem_specialSubring_iff_exists_zeta_mul`,
  `Papers.arxiv_1907_00513.isUnit_and_mul_totient_mem_specialSubring_iff_exists_totientInv_mul`:
  characterizations of the coset $\varphi^{-1} * R_n^* = E * R_n^*$.
- `Papers.arxiv_1907_00513.intModArith`,
  `Papers.arxiv_1907_00513.mul_zeta_mem_specialSubring_iff_of_mul_totient_mem`,
  `Papers.arxiv_1907_00513.forall_castHom_sum_divisors_eq_zero_iff_of_mul_totient_mem`,
  `Papers.arxiv_1907_00513.forall_dvd_sum_divisors_iff_of_mul_totient_mem`: general divisor-sum
  equivalence modulo `t ∣ n` for any $b \in E * R_n^*$.
- `Papers.arxiv_1907_00513.totient_mul_prodPrimeFactors_one_sub_eq_one`,
  `Papers.arxiv_1907_00513.coe_totient_mul_prodPrimeFactors_one_sub_eq_one`,
  `Papers.arxiv_1907_00513.isUnit_prodPrimeFactors_one_sub_and_mul_totient_mem`: explicit
  Dirichlet inverse $\varphi^{-1}(a) = \prod_{p \mid a} (1 - p)$ and first coset example.
- `Papers.arxiv_1907_00513.isUnit_coe_sigma_one_and_mul_totient_mem`,
  `Papers.arxiv_1907_00513.isUnit_coe_sigma_and_mul_totient_mem`: second and third coset
  examples ($\sigma_1$ and $\sigma_k$ for $k > 0$).
- `Papers.arxiv_1907_00513.expArith`,
  `Papers.arxiv_1907_00513.sum_divisors_pow_mul_totient_eq_zero`,
  `Papers.arxiv_1907_00513.expArith_mul_totient_mem_specialSubring`,
  `Papers.arxiv_1907_00513.isUnit_expArith_and_mul_totient_mem`: necklace Burnside congruence
  and fourth coset example ($a \mapsto u^a$ for $u \in (\mathbb{Z}/n)^*$).
- `Papers.arxiv_1907_00513.coset_examples_nonvacuity`: concrete non-vacuity witness on `n = 5`
  and `n = 6`.

## Source correspondence

All references are to `main.tex`, Section 6 (lines 409–420):
- Coset $\varphi^{-1} * R_n^* = E * R_n^*$ (lines 409–411):
  `isUnit_and_mul_totient_mem_specialSubring_iff_mul_moebius`,
  `isUnit_and_mul_totient_mem_specialSubring_iff_exists_zeta_mul`,
  `isUnit_and_mul_totient_mem_specialSubring_iff_exists_totientInv_mul`.
- Coset divisor-sum equivalence (lines 411–417):
  `mul_zeta_mem_specialSubring_iff_of_mul_totient_mem`,
  `forall_castHom_sum_divisors_eq_zero_iff_of_mul_totient_mem`,
  `forall_dvd_sum_divisors_iff_of_mul_totient_mem`.
- Examples $\varphi^{-1}$, $\sigma$, $\sigma_k$, and $a \mapsto u^a$ (lines 419–420):
  `totient_mul_prodPrimeFactors_one_sub_eq_one`,
  `coe_totient_mul_prodPrimeFactors_one_sub_eq_one`,
  `isUnit_prodPrimeFactors_one_sub_and_mul_totient_mem`,
  `coe_sigma_eq_zeta_mul_pow`, `coe_sigma_one_eq_zeta_mul_id`, `coe_pow_mem_specialSubring`,
  `isUnit_coe_pow`, `isUnit_coe_sigma_one_and_mul_totient_mem`,
  `isUnit_coe_sigma_and_mul_totient_mem`, `expArith`, `expArith_def`, `expArith_apply`,
  `expArith_one`, `isUnit_expArith_iff`, `sum_divisors_pow_mul_totient_eq_zero`,
  `expArith_mul_totient_mem_specialSubring`, `isUnit_expArith_and_mul_totient_mem`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1907_00513

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.sigma

/-! ### 1. Coset Characterization $\varphi^{-1} * R_n^* = E * R_n^*$ -/

section CosetEquivalence

/-- For $b \in \mathrm{Ar}_n$, being a unit with $b * \varphi \in R_n$ is equivalent to being a
unit with $b * \mu \in R_n$. -/
theorem isUnit_and_mul_totient_mem_specialSubring_iff_mul_moebius {n : ℕ}
    {b : ArithmeticFunction (ZMod n)} :
    (IsUnit b ∧
        b * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈ specialSubring n) ↔
      (IsUnit b ∧ b * μ ∈ specialSubring n) :=
  and_congr_right fun _ ↦
    (mul_moebius_mem_specialSubring_iff (coe_totient_mul_zeta_mem_specialSubring n)
      (isUnit_coe_totient n)).symm

/-- Characterization of the coset $\varphi^{-1} * R_n^* = \zeta * R_n^*$: $b \in \mathrm{Ar}_n^*$
satisfies $b * \varphi \in R_n$ if and only if $b = \zeta * r$ for some unit $r \in \mathrm{Ar}_n^*$
lying in $R_n$. -/
theorem isUnit_and_mul_totient_mem_specialSubring_iff_exists_zeta_mul {n : ℕ}
    {b : ArithmeticFunction (ZMod n)} :
    (IsUnit b ∧
        b * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈ specialSubring n) ↔
      ∃ r : (ArithmeticFunction (ZMod n))ˣ,
        (r : ArithmeticFunction (ZMod n)) ∈ specialSubring n ∧
          b = ζ * (r : ArithmeticFunction (ZMod n)) := by
  rw [isUnit_and_mul_totient_mem_specialSubring_iff_mul_moebius]
  constructor
  · rintro ⟨hb, hbμ⟩
    refine ⟨hb.unit * ArithmeticFunction.zetaUnit⁻¹, ?_, ?_⟩
    · simpa using hbμ
    · calc
        b = b * 1 := (mul_one b).symm
        _ = b * (ζ * μ) := by rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
        _ = ζ * (b * μ) := by ring
        _ = ζ * ((hb.unit * ArithmeticFunction.zetaUnit⁻¹ :
            (ArithmeticFunction (ZMod n))ˣ) : ArithmeticFunction (ZMod n)) := by
          rw [Units.val_mul, IsUnit.unit_spec, ArithmeticFunction.inv_zetaUnit]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(ArithmeticFunction.zetaUnit * r).isUnit, ?_⟩
    have heq : (ζ : ArithmeticFunction (ZMod n)) * r * μ = r := by
      calc
        (ζ : ArithmeticFunction (ZMod n)) * r * μ = r * (ζ * μ) := by ring
        _ = r * 1 := by rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
        _ = r := mul_one _
    rwa [heq]

/-- For any unit $b \in \mathrm{Ar}_n^*$ satisfying $b * \varphi \in R_n$ and any
$h \in \mathrm{Ar}_n$, one has $h * \zeta \in R_n \iff h * b \in R_n$. -/
theorem mul_zeta_mem_specialSubring_iff_of_mul_totient_mem {n : ℕ}
    {b : ArithmeticFunction (ZMod n)} (hb : IsUnit b)
    (hbφ : b * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈ specialSubring n)
    (h : ArithmeticFunction (ZMod n)) :
    h * ζ ∈ specialSubring n ↔ h * b ∈ specialSubring n := by
  obtain ⟨r, hr, rfl⟩ :=
    isUnit_and_mul_totient_mem_specialSubring_iff_exists_zeta_mul.mp ⟨hb, hbφ⟩
  have hrinv : (↑r⁻¹ : ArithmeticFunction (ZMod n)) ∈ specialSubring n :=
    inv_mem_specialSubring hr
  constructor
  · intro hhE
    have heq : (h * ζ) * (r : ArithmeticFunction (ZMod n)) = h * (ζ * r) := mul_assoc _ _ _
    exact heq ▸ (specialSubring n).mul_mem hhE hr
  · intro hhb
    have heq : h * (ζ * (r : ArithmeticFunction (ZMod n))) * ↑r⁻¹ = h * ζ := by
      calc
        h * (ζ * (r : ArithmeticFunction (ZMod n))) * ↑r⁻¹ =
            (h * ζ) * ((r : ArithmeticFunction (ZMod n)) * ↑r⁻¹) := by ring
        _ = (h * ζ) * 1 := by rw [Units.mul_inv]
        _ = h * ζ := mul_one _
    exact heq ▸ (specialSubring n).mul_mem hhb hrinv

/-- Divisor-sum congruence equivalence for any unit $b \in \mathrm{Ar}_n^*$ with
$b * \varphi \in R_n$: $\forall t \mid n,\, \sum_{d \mid t} h(d) \equiv 0 \pmod{t}$ holds if and
only if $\forall t \mid n,\, \sum_{d \mid t} h(d) \, b(t / d) \equiv 0 \pmod{t}$. -/
theorem forall_castHom_sum_divisors_eq_zero_iff_of_mul_totient_mem {n : ℕ}
    {b : ArithmeticFunction (ZMod n)} (hb : IsUnit b)
    (hbφ : b * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈ specialSubring n)
    (h : ArithmeticFunction (ZMod n)) :
    (∀ (t : ℕ) (ht : t ∣ n), ZMod.castHom ht (ZMod t) (∑ d ∈ t.divisors, h d) = 0) ↔
      ∀ (t : ℕ) (ht : t ∣ n),
        ZMod.castHom ht (ZMod t) (∑ d ∈ t.divisors, h d * b (t / d)) = 0 := by
  have heq := mul_zeta_mem_specialSubring_iff_of_mul_totient_mem hb hbφ h
  simp only [mem_specialSubring_iff, ArithmeticFunction.coe_mul_zeta_apply] at heq
  refine heq.trans (forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_)
  have hconv : (h * b) t = ∑ d ∈ t.divisors, h d * b (t / d) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun x y ↦ h x * b y]
  rw [hconv]

/-- Reduction modulo $n$ of an arithmetic function $b : \mathbb{N} \to \mathbb{Z}$ as an element of
`ArithmeticFunction (ZMod n)` (vanishing at $0$). -/
def intModArith (n : ℕ) (b : ℕ → ℤ) : ArithmeticFunction (ZMod n) where
  toFun d := if d = 0 then 0 else (b d : ZMod n)
  map_zero' := rfl

/-- Pointwise evaluation of `intModArith n b`. -/
@[simp, grind =]
theorem intModArith_apply (n : ℕ) (b : ℕ → ℤ) (d : ℕ) :
    intModArith n b d = if d = 0 then 0 else (b d : ZMod n) := by
  rfl

/-- Integer-valued divisor-sum equivalence for any coset function $b : \mathbb{N} \to \mathbb{Z}$
whose reduction modulo $n$ belongs to $\varphi^{-1} * R_n^* = E * R_n^*$. -/
theorem forall_dvd_sum_divisors_iff_of_mul_totient_mem {n : ℕ} {b : ℕ → ℤ}
    (hb : IsUnit (intModArith n b))
    (hbφ : intModArith n b * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈
      specialSubring n)
    (h : ℕ → ℤ) :
    (∀ t, t ∣ n → (t : ℤ) ∣ ∑ d ∈ t.divisors, h d) ↔
      ∀ t, t ∣ n → (t : ℤ) ∣ ∑ d ∈ t.divisors, h d * b (t / d) := by
  let hMod : ArithmeticFunction (ZMod n) := intModArith n h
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
      (∀ t, t ∣ n → (t : ℤ) ∣ ∑ d ∈ t.divisors, h d * b (t / d)) ↔
        ∀ (t : ℕ) (ht : t ∣ n),
          ZMod.castHom ht (ZMod t) (∑ d ∈ t.divisors, hMod d * intModArith n b (t / d)) = 0 := by
    refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
    have hsum :
        (∑ d ∈ t.divisors, hMod d * intModArith n b (t / d)) =
          ((∑ d ∈ t.divisors, h d * b (t / d) : ℤ) : ZMod n) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have ht_pos : 0 < t := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
      have htd0 : t / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd ht_pos (Nat.dvd_of_mem_divisors hd)) hd_pos).ne'
      simp [hMod, intModArith_apply, hd_pos.ne', htd0]
    rw [hsum, ZMod.castHom_apply, ZMod.cast_intCast ht, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [h1, h2]
  exact forall_castHom_sum_divisors_eq_zero_iff_of_mul_totient_mem hb hbφ hMod

end CosetEquivalence

/-! ### 2. First Three Examples: $\varphi^{-1}$, $\sigma_1$, and $\sigma_k$ -/

section InverseTotientAndSigma

/-- Explicit Dirichlet inverse of Euler's totient in `ArithmeticFunction ℤ`:
$\varphi * (a \mapsto \prod_{p \mid a} (1 - p)) = 1$. -/
theorem totient_mul_prodPrimeFactors_one_sub_eq_one :
    (ArithmeticFunction.totient : ArithmeticFunction ℤ) *
        ArithmeticFunction.prodPrimeFactors (fun p ↦ 1 - (p : ℤ)) = 1 := by
  let idZ : ArithmeticFunction ℤ := (ArithmeticFunction.id : ArithmeticFunction ℤ)
  have hpmul_eq :
      ArithmeticFunction.prodPrimeFactors (fun p ↦ 1 - (p : ℤ)) = (idZ.pmul μ) * ζ := by
    ext a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rw [ArithmeticFunction.prodPrimeFactors_apply ha, ArithmeticFunction.coe_mul_zeta_apply]
    have hsub := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub idZ
      ArithmeticFunction.isMultiplicative_id.natCast ha
    simpa [idZ, ArithmeticFunction.pmul_apply, mul_comm] using hsub
  have hid_inv : idZ * idZ.pmul μ = 1 := by
    ext a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rw [ArithmeticFunction.mul_apply]
    have hpull :
        (∑ x ∈ a.divisorsAntidiagonal, idZ x.1 * idZ.pmul μ x.2) =
          (a : ℤ) * ((ζ : ArithmeticFunction ℤ) * μ) a := by
      rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, _⟩
      have hx1 : x.1 ≠ 0 := fun h0 ↦ ha (by rw [← hprod, h0, zero_mul])
      simp only [idZ, ArithmeticFunction.pmul_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.id_apply, ArithmeticFunction.zeta_apply_ne hx1, Nat.cast_one]
      rw [← hprod, Nat.cast_mul]
      ring
    rw [hpull, ArithmeticFunction.coe_zeta_mul_moebius]
    rcases eq_or_ne a 1 with rfl | ha1
    · simp
    · simp [ArithmeticFunction.one_apply_ne ha1]
  rw [hpmul_eq, ArithmeticFunction.coe_totient_int_eq_id_mul_moebius]
  calc
    idZ * μ * (idZ.pmul μ * ζ) = (idZ * idZ.pmul μ) * (μ * ζ) := by ring
    _ = 1 * 1 := by rw [hid_inv, ArithmeticFunction.moebius_mul_coe_zeta]
    _ = 1 := mul_one 1

/-- Over `ZMod n`, the prime-factor product $a \mapsto \prod_{p \mid a} (1 - p)$ is the Dirichlet
inverse of Euler's totient $\varphi$. -/
theorem coe_totient_mul_prodPrimeFactors_one_sub_eq_one (n : ℕ) :
    (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) *
        ArithmeticFunction.prodPrimeFactors (fun p ↦ (1 : ZMod n) - (p : ZMod n)) = 1 := by
  have hcast :
      ArithmeticFunction.prodPrimeFactors (fun p ↦ (1 : ZMod n) - (p : ZMod n)) =
        (↑(ArithmeticFunction.prodPrimeFactors (fun p ↦ 1 - (p : ℤ))) :
          ArithmeticFunction (ZMod n)) := by
    ext a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    simp [ha]
  rw [hcast, ← ArithmeticFunction.coe_coe,
    ← ArithmeticFunction.intCoe_mul, totient_mul_prodPrimeFactors_one_sub_eq_one,
    ArithmeticFunction.intCoe_one]

/-- Direct $\varphi^{-1} * R_n^*$ parametrization: $b \in \mathrm{Ar}_n^*$ satisfies
$b * \varphi \in R_n$ if and only if $b = \varphi^{-1} * r$ for some unit $r \in R_n^*$. -/
theorem isUnit_and_mul_totient_mem_specialSubring_iff_exists_totientInv_mul {n : ℕ}
    {b : ArithmeticFunction (ZMod n)} :
    (IsUnit b ∧
        b * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈ specialSubring n) ↔
      ∃ r : (ArithmeticFunction (ZMod n))ˣ,
        (r : ArithmeticFunction (ZMod n)) ∈ specialSubring n ∧
          b = ArithmeticFunction.prodPrimeFactors (fun p ↦ (1 : ZMod n) - (p : ZMod n)) *
            (r : ArithmeticFunction (ZMod n)) := by
  let φinv : ArithmeticFunction (ZMod n) :=
    ArithmeticFunction.prodPrimeFactors (fun p ↦ (1 : ZMod n) - (p : ZMod n))
  have hinv : (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) * φinv = 1 :=
    coe_totient_mul_prodPrimeFactors_one_sub_eq_one n
  have hinv' : φinv * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) = 1 := by
    rw [mul_comm, hinv]
  constructor
  · rintro ⟨hb, hbφ⟩
    refine ⟨hb.unit * (isUnit_coe_totient n).unit, ?_, ?_⟩
    · simpa using hbφ
    · calc
        b = b * 1 := (mul_one b).symm
        _ = b * ((ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) * φinv) := by
          rw [hinv]
        _ = φinv * (b * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n))) := by ring
        _ = φinv * ((hb.unit * (isUnit_coe_totient n).unit :
            (ArithmeticFunction (ZMod n))ˣ) : ArithmeticFunction (ZMod n)) := by
          rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec]
  · rintro ⟨r, hr, rfl⟩
    have hunit : IsUnit φinv := IsUnit.of_mul_eq_one _ hinv'
    refine ⟨hunit.mul r.isUnit, ?_⟩
    have heq :
        φinv * (r : ArithmeticFunction (ZMod n)) *
            (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) =
          (r : ArithmeticFunction (ZMod n)) := by
      calc
        φinv * (r : ArithmeticFunction (ZMod n)) *
            (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) =
          (r : ArithmeticFunction (ZMod n)) *
            (φinv * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n))) := by ring
        _ = (r : ArithmeticFunction (ZMod n)) * 1 := by rw [hinv']
        _ = r := mul_one _
    rwa [heq]

/-- First canonical coset example: $\varphi^{-1}(a) = \prod_{p \mid a} (1 - p)$ is a unit in
$\mathrm{Ar}_n$ whose convolution with $\varphi$ belongs to $R_n$. -/
theorem isUnit_prodPrimeFactors_one_sub_and_mul_totient_mem (n : ℕ) :
    IsUnit (ArithmeticFunction.prodPrimeFactors (fun p ↦ (1 : ZMod n) - (p : ZMod n))) ∧
      ArithmeticFunction.prodPrimeFactors (fun p ↦ (1 : ZMod n) - (p : ZMod n)) *
          (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈ specialSubring n := by
  have hmul :
      ArithmeticFunction.prodPrimeFactors (fun p ↦ (1 : ZMod n) - (p : ZMod n)) *
          (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) = 1 := by
    rw [mul_comm, coe_totient_mul_prodPrimeFactors_one_sub_eq_one]
  refine ⟨IsUnit.of_mul_eq_one _ hmul, ?_⟩
  rw [hmul]
  exact (specialSubring n).one_mem

/-- In $\mathrm{Ar}_n$, the divisor-power sum $\sigma_k$ factors as $\zeta * I_k$. -/
theorem coe_sigma_eq_zeta_mul_pow (n k : ℕ) :
    (σ k : ArithmeticFunction (ZMod n)) = ζ * ArithmeticFunction.pow k := by
  rw [← ArithmeticFunction.natCoe_mul, ArithmeticFunction.zeta_mul_pow_eq_sigma]

/-- In $\mathrm{Ar}_n$, the sum-of-divisors function $\sigma_1$ factors as $\zeta * I$. -/
theorem coe_sigma_one_eq_zeta_mul_id (n : ℕ) :
    (σ 1 : ArithmeticFunction (ZMod n)) = ζ * ArithmeticFunction.id := by
  rw [coe_sigma_eq_zeta_mul_pow, ArithmeticFunction.pow_one_eq_id]

/-- For every $k > 0$, the power function $I_k(a) = a^k \pmod{n}$ belongs to $R_n$. -/
theorem coe_pow_mem_specialSubring {k : ℕ} (n : ℕ) (hk : 0 < k) :
    (ArithmeticFunction.pow k : ArithmeticFunction (ZMod n)) ∈ specialSubring n := by
  rw [mem_specialSubring_iff]
  intro t htn
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply,
    ite_eq_right (fun h ↦ hk.ne' h.1), ZMod.castHom_apply, ZMod.cast_natCast htn, Nat.cast_pow,
    CharP.cast_eq_zero, zero_pow hk.ne']

/-- For every $k \in \mathbb{N}$, the power function $I_k$ is a unit in $\mathrm{Ar}_n$. -/
theorem isUnit_coe_pow (n k : ℕ) :
    IsUnit (ArithmeticFunction.pow k : ArithmeticFunction (ZMod n)) := by
  rw [ArithmeticFunction.isUnit_iff_isUnit_apply_one, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.pow_apply, ite_eq_right (by simp), one_pow, Nat.cast_one]
  exact isUnit_one

/-- Third canonical coset example: for every $k > 0$, $\sigma_k = \zeta * I_k$ is a unit in
$\mathrm{Ar}_n$ satisfying $\sigma_k * \varphi \in R_n$. -/
theorem isUnit_coe_sigma_and_mul_totient_mem {k : ℕ} (n : ℕ) (hk : 0 < k) :
    IsUnit (σ k : ArithmeticFunction (ZMod n)) ∧
      (σ k : ArithmeticFunction (ZMod n)) *
          (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈ specialSubring n := by
  rw [isUnit_and_mul_totient_mem_specialSubring_iff_exists_zeta_mul]
  refine ⟨(isUnit_coe_pow n k).unit, ?_, ?_⟩
  · simpa only [IsUnit.unit_spec] using coe_pow_mem_specialSubring n hk
  · simp [coe_sigma_eq_zeta_mul_pow]

/-- Second canonical coset example: the sum-of-divisors function $\sigma_1 = \zeta * I$ is a unit in
$\mathrm{Ar}_n$ satisfying $\sigma_1 * \varphi \in R_n$. -/
theorem isUnit_coe_sigma_one_and_mul_totient_mem (n : ℕ) :
    IsUnit (σ 1 : ArithmeticFunction (ZMod n)) ∧
      (σ 1 : ArithmeticFunction (ZMod n)) *
          (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈ specialSubring n :=
  isUnit_coe_sigma_and_mul_totient_mem n Nat.one_pos

end InverseTotientAndSigma

/-! ### 3. Fourth Example: Exponential Arithmetic Functions $a \mapsto u^a$ -/

section ExponentialExample

/-- The exponential arithmetic function $a \mapsto u^a$ in $\mathrm{Ar}_n$ (vanishing at $0$). -/
def expArith (n : ℕ) (u : ZMod n) : ArithmeticFunction (ZMod n) where
  toFun a := if a = 0 then 0 else u ^ a
  map_zero' := rfl

/-- Definitional formula for `expArith`. -/
theorem expArith_def (n : ℕ) (u : ZMod n) :
    expArith n u = ⟨fun a ↦ if a = 0 then 0 else u ^ a, rfl⟩ := by
  rfl

/-- Pointwise evaluation of `expArith n u` at $a \in \mathbb{N}$. -/
@[simp, grind =]
theorem expArith_apply (n : ℕ) (u : ZMod n) (a : ℕ) :
    expArith n u a = if a = 0 then 0 else u ^ a := by
  rfl

/-- Evaluation of `expArith n u` at a nonzero argument $a \neq 0$. -/
theorem expArith_apply_of_ne_zero {n : ℕ} (u : ZMod n) {a : ℕ} (ha : a ≠ 0) :
    expArith n u a = u ^ a :=
  ite_eq_right ha

/-- At $a = 1$, `expArith n u` evaluates to $u$. -/
@[grind =]
theorem expArith_one (n : ℕ) (u : ZMod n) : expArith n u 1 = u := by
  simp [expArith_apply]

/-- `expArith n u` is a unit in $\mathrm{Ar}_n$ if and only if $u$ is a unit in `ZMod n`. -/
@[simp, grind =]
theorem isUnit_expArith_iff {n : ℕ} {u : ZMod n} :
    IsUnit (expArith n u) ↔ IsUnit u := by
  rw [ArithmeticFunction.isUnit_iff_isUnit_apply_one, expArith_one]

private lemma isCyclic_multiplicative_zmod (N : ℕ) :
    IsCyclic (Multiplicative (ZMod N)) := by
  refine ⟨⟨Multiplicative.ofAdd (1 : ZMod N), fun x ↦ ?_⟩⟩
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  refine ⟨z, ?_⟩
  change Multiplicative.ofAdd (1 : ZMod N) ^ z = x
  rw [← ofAdd_zsmul, zsmul_one, hz, ofAdd_toAdd]

private def Necklace (n k : ℕ) : Type :=
  ZMod n → Fin k

private instance instFiniteNecklace (n k : ℕ) [NeZero n] : Finite (Necklace n k) :=
  Pi.finite

private instance instMulActionNecklace (n k : ℕ) :
    MulAction (Multiplicative (ZMod n)) (Necklace n k) where
  smul g c x := c (x + Multiplicative.toAdd g)
  one_smul c := funext fun x ↦ by
    change c (x + Multiplicative.toAdd (1 : Multiplicative (ZMod n))) = c x
    rw [toAdd_one, add_zero]
  mul_smul g₁ g₂ c := funext fun x ↦ by
    change c (x + Multiplicative.toAdd (g₁ * g₂)) =
      c (x + Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂)
    rw [toAdd_mul, add_assoc]

private lemma natCard_fixedBy_necklace {n : ℕ} (hn : 0 < n) (k : ℕ)
    (g : Multiplicative (ZMod n)) :
    Nat.card (MulAction.fixedBy (Necklace n k) g) = k ^ (n / orderOf g) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let a : ZMod n := Multiplicative.toAdd g
  let A : AddSubgroup (ZMod n) := AddSubgroup.zmultiples a
  have hper :
      ∀ (c : Necklace n k),
        g • c = c ↔ ∀ x y : ZMod n,
          QuotientAddGroup.mk (s := A) x = QuotientAddGroup.mk (s := A) y → c x = c y := by
    intro c
    constructor
    · intro hc x y hxy
      have hstep : ∀ z : ZMod n, c (z + a) = c z := fun z ↦ congrFun hc z
      have hnat : ∀ (j : ℕ) (z : ZMod n), c (z + j • a) = c z := by
        intro j
        induction j with
        | zero => intro z; simp
        | succ j ih =>
          intro z
          rw [succ_nsmul, ← add_assoc, hstep, ih]
      have hint : ∀ (m : ℤ) (z : ZMod n), c (z + m • a) = c z := by
        intro m z
        cases m with
        | ofNat j => simpa using hnat j z
        | negSucc j =>
          have hcancel : z + Int.negSucc j • a + (j + 1 : ℕ) • a = z := by
            rw [add_assoc, ← natCast_zsmul]
            have hz : Int.negSucc j + ((j + 1 : ℕ) : ℤ) = 0 := by omega
            rw [← add_zsmul, hz, zero_zsmul, add_zero]
          rw [← hnat (j + 1) (z + Int.negSucc j • a), hcancel]
      have hmem : -x + y ∈ A := QuotientAddGroup.eq.mp hxy
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have hy_eq : y = x + m • a := by
        rw [hm]
        abel
      rw [hy_eq, hint]
    · intro hquot
      funext x
      apply (hquot (x + a) x)
      rw [QuotientAddGroup.eq]
      have hmem : -(x + a) + x = -a := by abel
      rw [hmem]
      exact A.neg_mem (AddSubgroup.mem_zmultiples a)
  let e : (ZMod n ⧸ A → Fin k) ≃ MulAction.fixedBy (Necklace n k) g :=
    { toFun := fun f ↦
        ⟨fun x ↦ f (QuotientAddGroup.mk x),
          (hper _).mpr fun _ _ hxy ↦ congrArg f hxy⟩
      invFun := fun c ↦
        Quotient.lift c.1 fun x y hxy ↦ (hper c.1).mp c.2 x y (Quotient.sound hxy)
      left_inv := fun f ↦ funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hA_card : Nat.card A = orderOf g := by
    rw [Nat.card_zmultiples a]
    rfl
  have hQ_card : Nat.card (ZMod n ⧸ A) = n / orderOf g := by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup A
    rw [Nat.card_eq_fintype_card (α := ZMod n), ZMod.card n, hA_card] at hlag
    have hpos : 0 < orderOf g := orderOf_pos g
    calc
      Nat.card (ZMod n ⧸ A) = Nat.card (ZMod n ⧸ A) * orderOf g / orderOf g :=
        (Nat.mul_div_cancel _ hpos).symm
      _ = n / orderOf g := by rw [← hlag]
  classical
  let _ := Fintype.ofFinite (ZMod n ⧸ A)
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, hQ_card]

/-- Necklace congruence modulo $n$: for $n > 0$ and every $u \in \mathbb{Z}/n\mathbb{Z}$,
$\sum_{d \mid n} u^d \, \varphi(n / d) = 0$ in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem sum_divisors_pow_mul_totient_eq_zero {n : ℕ} (hn : 0 < n) (u : ZMod n) :
    ∑ d ∈ n.divisors, u ^ d * ((n / d).totient : ZMod n) = 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : IsCyclic (Multiplicative (ZMod n)) := isCyclic_multiplicative_zmod n
  let k : ℕ := u.val + n
  have hk_cast : (k : ZMod n) = u := by
    simp [k, CharP.cast_eq_zero]
  have hcardG : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  classical
  let _ := Fintype.ofFinite (Necklace n k)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (Multiplicative (ZMod n)) (Necklace n k))
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Multiplicative (ZMod n)) (Necklace n k)
  simp only [← Nat.card_eq_fintype_card, hcardG] at hburn
  simp_rw [natCard_fixedBy_necklace hn k] at hburn
  have hfib :
      (∑ g : Multiplicative (ZMod n), k ^ (n / orderOf g)) =
        ∑ m ∈ n.divisors, m.totient * k ^ (n / m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := n.divisors) (g := orderOf)
      (fun g _ ↦ Nat.mem_divisors.mpr
        ⟨by have hd := orderOf_dvd_natCard g; rwa [hcardG] at hd, hn.ne'⟩)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_dvd : m ∣ Nat.card (Multiplicative (ZMod n)) := by
      rw [hcardG]
      exact Nat.dvd_of_mem_divisors hm
    have hconst :
        (∑ g ∈ Finset.univ.filter (fun g : Multiplicative (ZMod n) ↦ orderOf g = m),
            k ^ (n / orderOf g)) =
          ∑ _g ∈ Finset.univ.filter (fun g : Multiplicative (ZMod n) ↦ orderOf g = m),
            k ^ (n / m) := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [(Finset.mem_filter.mp hg).2]
    rw [hconst, Finset.sum_const, smul_eq_mul]
    have hcnt :
        (Finset.univ.filter (fun g : Multiplicative (ZMod n) ↦ orderOf g = m)).card =
          m.totient := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← elementOrderCount_def]
      exact elementOrderCount_eq_totient_of_isCyclic hm_dvd
    rw [hcnt]
  have hreindex :
      (∑ m ∈ n.divisors, m.totient * k ^ (n / m)) =
        ∑ d ∈ n.divisors, k ^ d * (n / d).totient := by
    rw [← Nat.sum_div_divisors n (fun m ↦ m.totient * k ^ (n / m))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne', mul_comm]
  rw [hfib, hreindex] at hburn
  have hdvd : n ∣ ∑ d ∈ n.divisors, k ^ d * (n / d).totient :=
    ⟨_, hburn.trans (mul_comm _ _)⟩
  have hzero : ((∑ d ∈ n.divisors, k ^ d * (n / d).totient : ℕ) : ZMod n) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod n) n _).mpr hdvd
  simpa [Nat.cast_sum, hk_cast] using hzero

/-- For every $u \in \mathbb{Z}/n\mathbb{Z}$, the convolution $(a \mapsto u^a) * \varphi$ belongs
to the special subring $R_n$. -/
theorem expArith_mul_totient_mem_specialSubring (n : ℕ) (u : ZMod n) :
    expArith n u * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈
      specialSubring n := by
  rw [mem_specialSubring_iff]
  intro t htn
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have ht : 0 < t := Nat.pos_of_ne_zero ht0
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun x y ↦
      expArith n u x * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) y,
    map_sum]
  have heq :
      (∑ d ∈ t.divisors,
          ZMod.castHom htn (ZMod t)
            (expArith n u d * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) (t / d))) =
        ∑ d ∈ t.divisors,
          (ZMod.castHom htn (ZMod t) u) ^ d * ((t / d).totient : ZMod t) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    rw [expArith_apply_of_ne_zero u hd0, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.totient_apply, map_mul, map_pow, map_natCast]
  rw [heq]
  exact sum_divisors_pow_mul_totient_eq_zero ht (ZMod.castHom htn (ZMod t) u)

/-- Fourth canonical coset example: when $u \in (\mathbb{Z}/n\mathbb{Z})^*$, the exponential
function $a \mapsto u^a$ is a unit in $\mathrm{Ar}_n$ satisfying `expArith n u * totient ∈ R_n`. -/
theorem isUnit_expArith_and_mul_totient_mem {n : ℕ} {u : ZMod n} (hu : IsUnit u) :
    IsUnit (expArith n u) ∧
      expArith n u * (ArithmeticFunction.totient : ArithmeticFunction (ZMod n)) ∈
        specialSubring n :=
  ⟨isUnit_expArith_iff.mpr hu, expArith_mul_totient_mem_specialSubring n u⟩

end ExponentialExample

/-! ### 4. Concrete Non-Vacuity Check on Coset Examples -/

section NonVacuity

/-- Concrete non-vacuity check on `n = 5` and `n = 6` verifying `expArith 5 2` (`2 ∈ (ℤ/5ℤ)*`) and
`σ 2` (`n = 6`) lie in the coset $\varphi^{-1} * R_n^* = E * R_n^*$. -/
theorem coset_examples_nonvacuity :
    (IsUnit (expArith 5 2) ∧
        expArith 5 2 * (ArithmeticFunction.totient : ArithmeticFunction (ZMod 5)) ∈
          specialSubring 5) ∧
      (IsUnit (σ 2 : ArithmeticFunction (ZMod 6)) ∧
        (σ 2 : ArithmeticFunction (ZMod 6)) *
            (ArithmeticFunction.totient : ArithmeticFunction (ZMod 6)) ∈ specialSubring 6) := by
  have hu : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  exact ⟨isUnit_expArith_and_mul_totient_mem hu,
    isUnit_coe_sigma_and_mul_totient_mem 6 (by decide)⟩

end NonVacuity

end Papers.arxiv_1907_00513
