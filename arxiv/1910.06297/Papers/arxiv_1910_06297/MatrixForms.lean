module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaurav Mittal, "Non trivial idempotents of the matrix rings over polynomial ring Z_{pqr}[x]",
arXiv:1910.06297, https://arxiv.org/abs/1910.06297. Original paper copyright (c) 2019 Gaurav
Mittal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1910_06297.Congruences
public import Papers.arxiv_1910_06297.Preliminaries

/-!
# Matrix Forms and Zero-Determinant Classification in $M_2(\mathbb{Z}_{pqr}[x])$

This module introduces the $2 \times 2$ matrix representation and all normal-form predicates for
Theorem 3.1 of Gaurav Mittal, *Non trivial idempotents of the matrix rings over polynomial ring
`Z_{pqr}[x]`* (`arXiv:1910.06297`), develops Chinese remainder divisibility and matrix-reduction
lemmas over `(ZMod (p * q * r))[X]`, and proves Part 1 (zero determinant) of Theorem 3.1.

## Main declarations (in `namespace Papers.arxiv_1910_06297`)

- **Explicit $2 \times 2$ matrix constructors (`Matrix.ofFinTwo`)**:
  - `Matrix.ofFinTwo`, `Matrix.ofFinTwo_def`, `Matrix.ofFinTwo_zero_zero`,
    `Matrix.ofFinTwo_zero_one`, `Matrix.ofFinTwo_one_zero`, `Matrix.ofFinTwo_one_one`,
    `Matrix.eq_ofFinTwo`, `Matrix.ofFinTwo_inj`, `Matrix.ofFinTwo_det`, `Matrix.ofFinTwo_trace`,
    `Matrix.ofFinTwo_map`, `Matrix.ofFinTwo_zero`, `Matrix.ofFinTwo_one`.
- **Classification form predicates**:
  - Zero-determinant forms: `Matrix.IsDetZeroUnitTraceForm`, `Matrix.detZeroIdempotentPairs`,
    `Matrix.IsDetZeroScaledForm`, `Matrix.IsDetZeroClass`.
  - Pair-power determinant forms ($\det G = (ab)^{c-1}$): `Matrix.IsPairDetScalarForm`,
    `Matrix.IsPairDetSplitForm`, `Matrix.pairDetMixedTrace`, `Matrix.IsPairDetMixedForm`,
    `Matrix.IsPairDetClass`.
  - Single-power determinant forms ($\det G = a^{(b-1)(c-1)}$): `Matrix.IsSingleDetScalarForm`,
    `Matrix.IsSingleDetSplitForm`, `Matrix.IsSingleDetClass`.
- **Part 1 of Theorem 3.1**:
  - `Matrix.isDetZeroClass_iff`: characterization of nonzero idempotents in
    `Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]` with `G.det = 0`.

## Source correspondence

- `main.tex`, Section 3, Theorem 3.1 (`lines 177–256`):
  - Form definitions (`lines 180–224`): `Matrix.IsDetZeroUnitTraceForm`,
    `Matrix.detZeroIdempotentPairs`, `Matrix.IsDetZeroScaledForm`, `Matrix.IsDetZeroClass`,
    `Matrix.IsPairDetScalarForm`, `Matrix.IsPairDetSplitForm`, `Matrix.pairDetMixedTrace`,
    `Matrix.IsPairDetMixedForm`, `Matrix.IsPairDetClass`, `Matrix.IsSingleDetScalarForm`,
    `Matrix.IsSingleDetSplitForm`, `Matrix.IsSingleDetClass`.
  - Part 1 (`lines 180–192`, `lines 237–256`): `Matrix.isDetZeroClass_iff`.

## Formalization notes

- In the proof of Case 2(4) (`arXiv:1910.06297`, `line 255`), the polynomial divisibility
  condition for `I = p^{(q-1)(r-1)}` is printed as `e(x)(1 - e(x)) - f(x)g(x) = pq k(x)` rather
  than `qr k(x)`; the theorem statement at `line 190` states `J = qr` accurately.
-/

public section

open Polynomial Matrix

namespace Papers.arxiv_1910_06297

namespace Matrix

/-! ### Explicit $2 \times 2$ Matrix API -/

/-- Construct a $2 \times 2$ matrix over `R` from its four entries `a, b, c, d : R`. -/
@[expose]
def ofFinTwo {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Definitional expansion of `Matrix.ofFinTwo`. -/
theorem ofFinTwo_def {R : Type*} (a b c d : R) :
    ofFinTwo a b c d =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) :=
  rfl

@[simp, grind =]
theorem ofFinTwo_zero_zero {R : Type*} (a b c d : R) : ofFinTwo a b c d 0 0 = a := rfl

@[simp, grind =]
theorem ofFinTwo_zero_one {R : Type*} (a b c d : R) : ofFinTwo a b c d 0 1 = b := rfl

@[simp, grind =]
theorem ofFinTwo_one_zero {R : Type*} (a b c d : R) : ofFinTwo a b c d 1 0 = c := rfl

@[simp, grind =]
theorem ofFinTwo_one_one {R : Type*} (a b c d : R) : ofFinTwo a b c d 1 1 = d := rfl

/-- Any $2 \times 2$ matrix equals `Matrix.ofFinTwo` applied to its four entries. -/
theorem eq_ofFinTwo {R : Type*} (G : Matrix (Fin 2) (Fin 2) R) :
    G = ofFinTwo (G 0 0) (G 0 1) (G 1 0) (G 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise injectivity of `Matrix.ofFinTwo`. -/
theorem ofFinTwo_inj {R : Type*} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R} :
    ofFinTwo a₁ b₁ c₁ d₁ = ofFinTwo a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congr_fun (congr_fun h 0) 0
    · simpa using congr_fun (congr_fun h 0) 1
    · simpa using congr_fun (congr_fun h 1) 0
    · simpa using congr_fun (congr_fun h 1) 1
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

@[simp]
theorem ofFinTwo_det {R : Type*} [CommRing R] (a b c d : R) :
    (ofFinTwo a b c d).det = a * d - b * c := by
  rw [det_fin_two]
  rfl

@[simp]
theorem ofFinTwo_trace {R : Type*} [AddCommMonoid R] (a b c d : R) :
    (ofFinTwo a b c d).trace = a + d := by
  rw [trace_fin_two]
  rfl

/-- Entrywise map of `Matrix.ofFinTwo`. -/
theorem ofFinTwo_map {R S : Type*} (f : R → S) (a b c d : R) :
    (ofFinTwo a b c d).map f = ofFinTwo (f a) (f b) (f c) (f d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The zero $2 \times 2$ matrix in `Matrix.ofFinTwo` form. -/
theorem ofFinTwo_zero {R : Type*} [Zero R] :
    (ofFinTwo 0 0 0 0 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The identity $2 \times 2$ matrix in `Matrix.ofFinTwo` form. -/
theorem ofFinTwo_one {R : Type*} [Zero R] [One R] :
    (ofFinTwo 1 0 0 1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ### Classification Predicates for Theorem 3.1 -/

/-- Part 1(a) form: `G = [[e, f], [g, 1 - e]]` with `e * (1 - e) - g * f = 0`. -/
@[expose]
def IsDetZeroUnitTraceForm {N : ℕ} (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) : Prop :=
  ∃ e f g : (ZMod N)[X], G = ofFinTwo e f g (1 - e) ∧ e * (1 - e) - g * f = 0

/-- Definitional expansion of `Matrix.IsDetZeroUnitTraceForm`. -/
theorem isDetZeroUnitTraceForm_def {N : ℕ} (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    IsDetZeroUnitTraceForm G ↔
      ∃ e f g : (ZMod N)[X], G = ofFinTwo e f g (1 - e) ∧ e * (1 - e) - g * f = 0 :=
  Iff.rfl

/-- The six ordered pairs `(I, J)` of nontrivial idempotents `I` of `ZMod (p * q * r)` and their
corresponding complementary moduli `J` from Part 1(b) of Theorem 3.1. -/
@[expose]
def detZeroIdempotentPairs (p q r : ℕ) :
    List (ZMod (p * q * r) × ZMod (p * q * r)) :=
  [ ((p * q : ZMod (p * q * r)) ^ (r - 1), (r : ZMod (p * q * r))),
    ((p * r : ZMod (p * q * r)) ^ (q - 1), (q : ZMod (p * q * r))),
    ((q * r : ZMod (p * q * r)) ^ (p - 1), (p : ZMod (p * q * r))),
    ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)), (q * r : ZMod (p * q * r))),
    ((q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1)), (p * r : ZMod (p * q * r))),
    ((r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1)), (p * q : ZMod (p * q * r))) ]

/-- Definitional expansion of `Matrix.detZeroIdempotentPairs`. -/
theorem detZeroIdempotentPairs_def (p q r : ℕ) :
    detZeroIdempotentPairs p q r =
      [ ((p * q : ZMod (p * q * r)) ^ (r - 1), (r : ZMod (p * q * r))),
        ((p * r : ZMod (p * q * r)) ^ (q - 1), (q : ZMod (p * q * r))),
        ((q * r : ZMod (p * q * r)) ^ (p - 1), (p : ZMod (p * q * r))),
        ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)), (q * r : ZMod (p * q * r))),
        ((q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1)), (p * r : ZMod (p * q * r))),
        ((r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1)), (p * q : ZMod (p * q * r))) ] :=
  rfl

/-- Part 1(b) parametrized form: `G = [[I * e, I * f], [I * g, I * (1 - e)]]` with
`e * (1 - e) - g * f = J * k`. -/
@[expose]
def IsDetZeroScaledForm {N : ℕ} (I J : ZMod N)
    (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) : Prop :=
  ∃ e f g k : (ZMod N)[X],
    G = ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e)) ∧
      e * (1 - e) - g * f = C J * k

/-- Definitional expansion of `Matrix.IsDetZeroScaledForm`. -/
theorem isDetZeroScaledForm_def {N : ℕ} (I J : ZMod N)
    (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    IsDetZeroScaledForm I J G ↔
      ∃ e f g k : (ZMod N)[X],
        G = ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e)) ∧
          e * (1 - e) - g * f = C J * k :=
  Iff.rfl

/-- Combined Part 1 zero-determinant classification predicate. -/
@[expose]
def IsDetZeroClass (p q r : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]) : Prop :=
  IsDetZeroUnitTraceForm G ∨ ∃ ij ∈ detZeroIdempotentPairs p q r, IsDetZeroScaledForm ij.1 ij.2 G

/-- Definitional expansion of `Matrix.IsDetZeroClass`. -/
theorem isDetZeroClass_def (p q r : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]) :
    IsDetZeroClass p q r G ↔
      IsDetZeroUnitTraceForm G ∨
        ∃ ij ∈ detZeroIdempotentPairs p q r, IsDetZeroScaledForm ij.1 ij.2 G :=
  Iff.rfl

/-- Part 2(a) scalar form for `det G = (a * b) ^ (c - 1)`:
`G = [[(a * b) ^ (c - 1), 0], [0, (a * b) ^ (c - 1)]]`. -/
@[expose]
def IsPairDetScalarForm (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) : Prop :=
  G = ofFinTwo (C ((a * b : ZMod N) ^ (c - 1))) 0 0 (C ((a * b : ZMod N) ^ (c - 1)))

/-- Definitional expansion of `Matrix.IsPairDetScalarForm`. -/
theorem isPairDetScalarForm_def (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    IsPairDetScalarForm N a b c G ↔
      G = ofFinTwo (C ((a * b : ZMod N) ^ (c - 1))) 0 0 (C ((a * b : ZMod N) ^ (c - 1))) :=
  Iff.rfl

/-- Part 2(b) split form for `det G = (a * b) ^ (c - 1)`:
`G = [[1 + c * e, c * f], [c * g, (a * b) ^ (c - 1) - c * e]]` with
`e * (1 + c * e) + c * g * f = (a * b) * k`. -/
@[expose]
def IsPairDetSplitForm (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) : Prop :=
  ∃ e f g k : (ZMod N)[X],
    G = ofFinTwo (1 + C (c : ZMod N) * e) (C (c : ZMod N) * f) (C (c : ZMod N) * g)
        (C ((a * b : ZMod N) ^ (c - 1)) - C (c : ZMod N) * e) ∧
      e * (1 + C (c : ZMod N) * e) + C (c : ZMod N) * g * f = C (a * b : ZMod N) * k

/-- Definitional expansion of `Matrix.IsPairDetSplitForm`. -/
theorem isPairDetSplitForm_def (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    IsPairDetSplitForm N a b c G ↔
      ∃ e f g k : (ZMod N)[X],
        G = ofFinTwo (1 + C (c : ZMod N) * e) (C (c : ZMod N) * f) (C (c : ZMod N) * g)
            (C ((a * b : ZMod N) ^ (c - 1)) - C (c : ZMod N) * e) ∧
          e * (1 + C (c : ZMod N) * e) + C (c : ZMod N) * g * f = C (a * b : ZMod N) * k :=
  Iff.rfl

/-- Trace parameter `t = (2 - a ^ (b - 1)) * (a * b) ^ (c - 1) + a ^ (b - 1)` appearing in Parts
2(c) and 2(d) of Theorem 3.1. -/
@[expose]
def pairDetMixedTrace (N a b c : ℕ) : ZMod N :=
  (2 - (a : ZMod N) ^ (b - 1)) * (a * b : ZMod N) ^ (c - 1) + (a : ZMod N) ^ (b - 1)

/-- Definitional expansion of `Matrix.pairDetMixedTrace`. -/
theorem pairDetMixedTrace_def (N a b c : ℕ) :
    pairDetMixedTrace N a b c =
      (2 - (a : ZMod N) ^ (b - 1)) * (a * b : ZMod N) ^ (c - 1) + (a : ZMod N) ^ (b - 1) :=
  rfl

/-- Part 2(c)/2(d) mixed form for `det G = (a * b) ^ (c - 1)`:
`G = [[u + a * c * e, a * c * f], [a * c * g, t - (u + a * c * e)]]` with `u ≡ 0 (mod a)`,
`u ≡ 1 (mod c)`, and `(u + a * c * e) * t - (u + a * c * e) ^ 2 - (a * c) ^ 2 * f * g =
(a * b) ^ (c - 1)`. -/
@[expose]
def IsPairDetMixedForm (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) : Prop :=
  ∃ u : ZMod N, (ZMod.cast u : ZMod a) = 0 ∧ (ZMod.cast u : ZMod c) = 1 ∧
    ∃ e f g : (ZMod N)[X],
      G = ofFinTwo (C u + C (a * c : ZMod N) * e) (C (a * c : ZMod N) * f)
          (C (a * c : ZMod N) * g)
          (C (pairDetMixedTrace N a b c) - (C u + C (a * c : ZMod N) * e)) ∧
        (C u + C (a * c : ZMod N) * e) * C (pairDetMixedTrace N a b c) -
            (C u + C (a * c : ZMod N) * e) ^ 2 - C ((a * c : ZMod N) ^ 2) * f * g =
          C ((a * b : ZMod N) ^ (c - 1))

/-- Definitional expansion of `Matrix.IsPairDetMixedForm`. -/
theorem isPairDetMixedForm_def (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    IsPairDetMixedForm N a b c G ↔
      ∃ u : ZMod N, (ZMod.cast u : ZMod a) = 0 ∧ (ZMod.cast u : ZMod c) = 1 ∧
        ∃ e f g : (ZMod N)[X],
          G = ofFinTwo (C u + C (a * c : ZMod N) * e) (C (a * c : ZMod N) * f)
              (C (a * c : ZMod N) * g)
              (C (pairDetMixedTrace N a b c) - (C u + C (a * c : ZMod N) * e)) ∧
            (C u + C (a * c : ZMod N) * e) * C (pairDetMixedTrace N a b c) -
                (C u + C (a * c : ZMod N) * e) ^ 2 - C ((a * c : ZMod N) ^ 2) * f * g =
              C ((a * b : ZMod N) ^ (c - 1)) :=
  Iff.rfl

/-- Combined Part 2 classification predicate for `det G = (a * b) ^ (c - 1)`. -/
@[expose]
def IsPairDetClass (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) : Prop :=
  IsPairDetScalarForm N a b c G ∨ IsPairDetSplitForm N a b c G ∨
    IsPairDetMixedForm N a b c G ∨ IsPairDetMixedForm N b a c G

/-- Definitional expansion of `Matrix.IsPairDetClass`. -/
theorem isPairDetClass_def (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    IsPairDetClass N a b c G ↔
      IsPairDetScalarForm N a b c G ∨ IsPairDetSplitForm N a b c G ∨
        IsPairDetMixedForm N a b c G ∨ IsPairDetMixedForm N b a c G :=
  Iff.rfl

/-- Part 3(a) scalar form for `det G = a ^ ((b - 1) * (c - 1))`:
`G = [[a ^ ((b - 1) * (c - 1)), 0], [0, a ^ ((b - 1) * (c - 1))]]`. -/
@[expose]
def IsSingleDetScalarForm (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) : Prop :=
  G = ofFinTwo (C ((a : ZMod N) ^ ((b - 1) * (c - 1)))) 0 0
      (C ((a : ZMod N) ^ ((b - 1) * (c - 1))))

/-- Definitional expansion of `Matrix.IsSingleDetScalarForm`. -/
theorem isSingleDetScalarForm_def (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    IsSingleDetScalarForm N a b c G ↔
      G = ofFinTwo (C ((a : ZMod N) ^ ((b - 1) * (c - 1)))) 0 0
          (C ((a : ZMod N) ^ ((b - 1) * (c - 1)))) :=
  Iff.rfl

/-- Part 3(b) split form for `det G = a ^ ((b - 1) * (c - 1))`:
`G = [[1 + b * c * e, b * c * f], [b * c * g, a ^ ((b - 1) * (c - 1)) - b * c * e]]` with
`e * (1 + b * c * e) + b * c * f * g = a * k`. -/
@[expose]
def IsSingleDetSplitForm (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) : Prop :=
  ∃ e f g k : (ZMod N)[X],
    G = ofFinTwo (1 + C (b * c : ZMod N) * e) (C (b * c : ZMod N) * f) (C (b * c : ZMod N) * g)
        (C ((a : ZMod N) ^ ((b - 1) * (c - 1))) - C (b * c : ZMod N) * e) ∧
      e * (1 + C (b * c : ZMod N) * e) + C (b * c : ZMod N) * f * g = C (a : ZMod N) * k

/-- Definitional expansion of `Matrix.IsSingleDetSplitForm`. -/
theorem isSingleDetSplitForm_def (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    IsSingleDetSplitForm N a b c G ↔
      ∃ e f g k : (ZMod N)[X],
        G = ofFinTwo (1 + C (b * c : ZMod N) * e) (C (b * c : ZMod N) * f) (C (b * c : ZMod N) * g)
            (C ((a : ZMod N) ^ ((b - 1) * (c - 1))) - C (b * c : ZMod N) * e) ∧
          e * (1 + C (b * c : ZMod N) * e) + C (b * c : ZMod N) * f * g = C (a : ZMod N) * k :=
  Iff.rfl

/-- Combined Part 3 classification predicate for `det G = a ^ ((b - 1) * (c - 1))`. -/
@[expose]
def IsSingleDetClass (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) : Prop :=
  IsSingleDetScalarForm N a b c G ∨ IsSingleDetSplitForm N a b c G

/-- Definitional expansion of `Matrix.IsSingleDetClass`. -/
theorem isSingleDetClass_def (N a b c : ℕ) (G : Matrix (Fin 2) (Fin 2) (ZMod N)[X]) :
    IsSingleDetClass N a b c G ↔
      IsSingleDetScalarForm N a b c G ∨ IsSingleDetSplitForm N a b c G :=
  Iff.rfl

/-! ### Shared CRT, Divisibility, and Matrix-Reduction Helpers -/

/-- Prime-factored CRT coprimality and `Fact` instances for distinct primes `p, q, r`. -/
theorem prime_coprime_triple_gt_three {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Fact p.Prime ∧ Fact q.Prime ∧ Fact r.Prime ∧
      p.Coprime q ∧ p.Coprime r ∧ q.Coprime r :=
  ⟨⟨hp⟩, ⟨hq⟩, ⟨hr⟩,
    (Nat.coprime_primes hp hq).mpr hpq,
    (Nat.coprime_primes hp hr).mpr hpr,
    (Nat.coprime_primes hq hr).mpr hqr⟩

/-- A triple product `p * q * r` of distinct primes is squarefree. -/
theorem squarefree_prime_triple {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Squarefree (p * q * r) := by
  have cop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have cop_pr : p.Coprime r := (Nat.coprime_primes hp hr).mpr hpr
  have cop_qr : q.Coprime r := (Nat.coprime_primes hq hr).mpr hqr
  have h1 : Squarefree (p * q) :=
    squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp cop_pq, hp.squarefree, hq.squarefree⟩
  exact squarefree_mul_iff.mpr
    ⟨Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.mul_left cop_pr cop_qr), h1, hr.squarefree⟩

/-- Distinctness of small residues `0, 1, 2, -1` in `ZMod l` for prime `l > 3`. -/
theorem zmod_ne_of_prime_gt_three {l : ℕ} (hl : l.Prime) (hl3 : 3 < l) :
    (1 : ZMod l) ≠ 0 ∧ (2 : ZMod l) ≠ 0 ∧ (2 : ZMod l) ≠ 1 ∧
      (2 : ZMod l) ≠ -1 ∧ (1 : ZMod l) ≠ -1 ∧ (0 : ZMod l) ≠ -1 := by
  have : Fact l.Prime := ⟨hl⟩
  refine ⟨one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  · intro h
    have h1 : (1 : ZMod l) = 0 := by linear_combination h
    exact one_ne_zero h1
  · intro h
    have h3 : ((3 : ℕ) : ZMod l) = 0 := by linear_combination h
    have hd : l ∣ 3 := (ZMod.natCast_eq_zero_iff 3 l).mp h3
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  · intro h
    have h2 : ((2 : ℕ) : ZMod l) = 0 := by linear_combination h
    have hd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h2
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  · intro h
    exact one_ne_zero (neg_eq_zero.mp h.symm)

/-- Two $2 \times 2$ matrices over `(ZMod (p * q * r))[X]` are equal iff their reductions modulo
`p`, `q`, and `r` agree. -/
theorem eq_iff_zmodCrtTriple {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    {A B : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]} :
    A = B ↔
      A.map (Polynomial.mapRingHom
        (ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p))) =
      B.map (Polynomial.mapRingHom
        (ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p))) ∧
      A.map (Polynomial.mapRingHom
        (ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q))) =
      B.map (Polynomial.mapRingHom
        (ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q))) ∧
      A.map (Polynomial.mapRingHom
        (ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r))) =
      B.map (Polynomial.mapRingHom
        (ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r))) := by
  simp only [← Matrix.ext_iff, Matrix.map_apply, Polynomial.coe_mapRingHom]
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> rw [h i j]
  · rintro ⟨h1, h2, h3⟩ i j
    exact (Polynomial.eq_iff_zmodCrtTriple hpq hpr hqr).mpr ⟨h1 i j, h2 i j, h3 i j⟩

/-- A $2 \times 2$ matrix over `(ZMod (p * q * r))[X]` is idempotent iff its reductions modulo
`p`, `q`, and `r` are all idempotent. -/
theorem isIdempotentElem_iff_zmodCrtTriple {p q r : ℕ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    {G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]} :
    IsIdempotentElem G ↔
      IsIdempotentElem (G.map (Polynomial.mapRingHom
        (ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p)))) ∧
      IsIdempotentElem (G.map (Polynomial.mapRingHom
        (ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q)))) ∧
      IsIdempotentElem (G.map (Polynomial.mapRingHom
        (ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r)))) := by
  simp only [IsIdempotentElem, ← Matrix.map_mul]
  exact eq_iff_zmodCrtTriple hpq hpr hqr

/-- CRT divisibility criterion in `(ZMod (p * q * r))[X]`: a polynomial `P` is a multiple of a
constant `C c` if and only if `P` vanishes modulo every prime `l ∈ {p, q, r}` dividing `c`. -/
theorem exists_mul_C_eq_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (c : ZMod (p * q * r)) (P : (ZMod (p * q * r))[X]) :
    (∃ k : (ZMod (p * q * r))[X], P = C c * k) ↔
      ((ZMod.cast c : ZMod p) = 0 →
        P.map (ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p)) = 0) ∧
      ((ZMod.cast c : ZMod q) = 0 →
        P.map (ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q)) = 0) ∧
      ((ZMod.cast c : ZMod r) = 0 →
        P.map (ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r)) = 0) := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
    prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
  let π₁ := ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p)
  let π₂ := ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q)
  let π₃ := ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r)
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [Polynomial.map_mul, Polynomial.map_C, ZMod.castHom_apply, h, C_0, zero_mul]
    · rw [Polynomial.map_mul, Polynomial.map_C, ZMod.castHom_apply, h, C_0, zero_mul]
    · rw [Polynomial.map_mul, Polynomial.map_C, ZMod.castHom_apply, h, C_0, zero_mul]
  · rintro ⟨h1, h2, h3⟩
    classical
    let k₁ : (ZMod p)[X] := if (ZMod.cast c : ZMod p) = 0 then 0 else
      C ((ZMod.cast c : ZMod p)⁻¹) * P.map π₁
    let k₂ : (ZMod q)[X] := if (ZMod.cast c : ZMod q) = 0 then 0 else
      C ((ZMod.cast c : ZMod q)⁻¹) * P.map π₂
    let k₃ : (ZMod r)[X] := if (ZMod.cast c : ZMod r) = 0 then 0 else
      C ((ZMod.cast c : ZMod r)⁻¹) * P.map π₃
    refine ⟨(Polynomial.zmodCrtTripleEquiv cop_pq cop_pr cop_qr).symm (k₁, k₂, k₃), ?_⟩
    rw [Polynomial.eq_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.map_mul, Polynomial.map_C, ZMod.castHom_apply,
        Polynomial.map_zmodCrtTripleEquiv_symm_fst]
      by_cases hc : (ZMod.cast c : ZMod p) = 0
      · simp [k₁, hc, h1 hc]
      · simp only [k₁, hc, ↓reduceIte, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]; rfl
    · rw [Polynomial.map_mul, Polynomial.map_C, ZMod.castHom_apply,
        Polynomial.map_zmodCrtTripleEquiv_symm_snd]
      by_cases hc : (ZMod.cast c : ZMod q) = 0
      · simp [k₂, hc, h2 hc]
      · simp only [k₂, hc, ↓reduceIte, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]; rfl
    · rw [Polynomial.map_mul, Polynomial.map_C, ZMod.castHom_apply,
        Polynomial.map_zmodCrtTripleEquiv_symm_thd]
      by_cases hc : (ZMod.cast c : ZMod r) = 0
      · simp [k₃, hc, h3 hc]
      · simp only [k₃, hc, ↓reduceIte, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]; rfl

/-! ### Part 1: Zero-Determinant Classification -/

private lemma detZeroIdempotentPairs_cast_spec {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {I J : ZMod (p * q * r)} (hIJ : (I, J) ∈ detZeroIdempotentPairs p q r) :
    ((ZMod.cast I : ZMod p) = 0 ∨ (ZMod.cast I : ZMod p) = 1) ∧
    ((ZMod.cast I : ZMod q) = 0 ∨ (ZMod.cast I : ZMod q) = 1) ∧
    ((ZMod.cast I : ZMod r) = 0 ∨ (ZMod.cast I : ZMod r) = 1) ∧
    ((ZMod.cast J : ZMod p) = 0 ↔ (ZMod.cast I : ZMod p) = 1) ∧
    ((ZMod.cast J : ZMod q) = 0 ↔ (ZMod.cast I : ZMod q) = 1) ∧
    ((ZMod.cast J : ZMod r) = 0 ↔ (ZMod.cast I : ZMod r) = 1) := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
    prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
  let φ := ZMod.crtTripleEquiv cop_pq cop_pr cop_qr
  have hcast : ∀ z : ZMod (p * q * r),
      (ZMod.cast z : ZMod p) = (φ z).1 ∧
      (ZMod.cast z : ZMod q) = (φ z).2.1 ∧
      (ZMod.cast z : ZMod r) = (φ z).2.2 := fun z ↦ by
    simp [φ, ZMod.crtTripleEquiv_apply]
  have hp_dvd : p ∣ p * q * r := (dvd_mul_right p q).trans (dvd_mul_right _ r)
  have hq_dvd : q ∣ p * q * r := (dvd_mul_left q p).trans (dvd_mul_right _ r)
  have hr_dvd : r ∣ p * q * r := dvd_mul_left r (p * q)
  have hp_ne_q : (p : ZMod q) ≠ 0 := fun h ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hpq ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one).symm
  have hp_ne_r : (p : ZMod r) ≠ 0 := fun h ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hpr ((Nat.dvd_prime hp).mp h |>.resolve_left hr.ne_one).symm
  have hq_ne_p : (q : ZMod p) ≠ 0 := fun h ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hpq ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one)
  have hq_ne_r : (q : ZMod r) ≠ 0 := fun h ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hqr ((Nat.dvd_prime hq).mp h |>.resolve_left hr.ne_one).symm
  have hr_ne_p : (r : ZMod p) ≠ 0 := fun h ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hpr ((Nat.dvd_prime hr).mp h |>.resolve_left hp.ne_one)
  have hr_ne_q : (r : ZMod q) ≠ 0 := fun h ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hqr ((Nat.dvd_prime hr).mp h |>.resolve_left hq.ne_one)
  rw [detZeroIdempotentPairs_def] at hIJ
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hIJ
  rcases hIJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hI := ZMod.crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr
    have hp0 : (ZMod.cast (r : ZMod (p * q * r)) : ZMod p) = r := ZMod.cast_natCast hp_dvd r
    have hq0 : (ZMod.cast (r : ZMod (p * q * r)) : ZMod q) = r := ZMod.cast_natCast hq_dvd r
    have hr0 : (ZMod.cast (r : ZMod (p * q * r)) : ZMod r) = 0 := by
      rw [ZMod.cast_natCast hr_dvd, ZMod.natCast_self]
    rcases hcast ((p * q : ZMod (p * q * r)) ^ (r - 1)) with ⟨hpI, hqI, hrI⟩
    rw [hI] at hpI hqI hrI
    simp [hpI, hqI, hrI, hp0, hq0, hr0, hr_ne_p, hr_ne_q]
  · have hI := ZMod.crtTripleEquiv_mul_fst_thd_pow hq cop_pq cop_pr cop_qr
    have hp0 : (ZMod.cast (q : ZMod (p * q * r)) : ZMod p) = q := ZMod.cast_natCast hp_dvd q
    have hq0 : (ZMod.cast (q : ZMod (p * q * r)) : ZMod q) = 0 := by
      rw [ZMod.cast_natCast hq_dvd, ZMod.natCast_self]
    have hr0 : (ZMod.cast (q : ZMod (p * q * r)) : ZMod r) = q := ZMod.cast_natCast hr_dvd q
    rcases hcast ((p * r : ZMod (p * q * r)) ^ (q - 1)) with ⟨hpI, hqI, hrI⟩
    rw [hI] at hpI hqI hrI
    simp [hpI, hqI, hrI, hp0, hq0, hr0, hq_ne_p, hq_ne_r]
  · have hI := ZMod.crtTripleEquiv_mul_snd_thd_pow hp cop_pq cop_pr cop_qr
    have hp0 : (ZMod.cast (p : ZMod (p * q * r)) : ZMod p) = 0 := by
      rw [ZMod.cast_natCast hp_dvd, ZMod.natCast_self]
    have hq0 : (ZMod.cast (p : ZMod (p * q * r)) : ZMod q) = p := ZMod.cast_natCast hq_dvd p
    have hr0 : (ZMod.cast (p : ZMod (p * q * r)) : ZMod r) = p := ZMod.cast_natCast hr_dvd p
    rcases hcast ((q * r : ZMod (p * q * r)) ^ (p - 1)) with ⟨hpI, hqI, hrI⟩
    rw [hI] at hpI hqI hrI
    simp [hpI, hqI, hrI, hp0, hq0, hr0, hp_ne_q, hp_ne_r]
  · have hI := ZMod.crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr
    have hp0 : (ZMod.cast (q * r : ZMod (p * q * r)) : ZMod p) = q * r := by
      rw [← Nat.cast_mul, ZMod.cast_natCast hp_dvd, Nat.cast_mul]
    have hq0 : (ZMod.cast (q * r : ZMod (p * q * r)) : ZMod q) = 0 := by
      rw [← Nat.cast_mul, ZMod.cast_natCast hq_dvd, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hr0 : (ZMod.cast (q * r : ZMod (p * q * r)) : ZMod r) = 0 := by
      rw [← Nat.cast_mul, ZMod.cast_natCast hr_dvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rcases hcast ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1))) with ⟨hpI, hqI, hrI⟩
    rw [hI] at hpI hqI hrI
    simp [hpI, hqI, hrI, hp0, hq0, hr0, hq_ne_p, hr_ne_p]
  · have hI := ZMod.crtTripleEquiv_snd_pow_mul_sub_one hp hr cop_pq cop_pr cop_qr
    have hp0 : (ZMod.cast (p * r : ZMod (p * q * r)) : ZMod p) = 0 := by
      rw [← Nat.cast_mul, ZMod.cast_natCast hp_dvd, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hq0 : (ZMod.cast (p * r : ZMod (p * q * r)) : ZMod q) = p * r := by
      rw [← Nat.cast_mul, ZMod.cast_natCast hq_dvd, Nat.cast_mul]
    have hr0 : (ZMod.cast (p * r : ZMod (p * q * r)) : ZMod r) = 0 := by
      rw [← Nat.cast_mul, ZMod.cast_natCast hr_dvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rcases hcast ((q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1))) with ⟨hpI, hqI, hrI⟩
    rw [hI] at hpI hqI hrI
    simp [hpI, hqI, hrI, hp0, hq0, hr0, hp_ne_q, hr_ne_q]
  · have hI := ZMod.crtTripleEquiv_thd_pow_mul_sub_one hp hq cop_pq cop_pr cop_qr
    have hp0 : (ZMod.cast (p * q : ZMod (p * q * r)) : ZMod p) = 0 := by
      rw [← Nat.cast_mul, ZMod.cast_natCast hp_dvd, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hq0 : (ZMod.cast (p * q : ZMod (p * q * r)) : ZMod q) = 0 := by
      rw [← Nat.cast_mul, ZMod.cast_natCast hq_dvd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have hr0 : (ZMod.cast (p * q : ZMod (p * q * r)) : ZMod r) = p * q := by
      rw [← Nat.cast_mul, ZMod.cast_natCast hr_dvd, Nat.cast_mul]
    rcases hcast ((r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1))) with ⟨hpI, hqI, hrI⟩
    rw [hI] at hpI hqI hrI
    simp [hpI, hqI, hrI, hp0, hq0, hr0, hp_ne_r, hq_ne_r]

private lemma detZeroIdempotentPairs_ne_zero {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {I J : ZMod (p * q * r)} (hIJ : (I, J) ∈ detZeroIdempotentPairs p q r) :
    I ≠ 0 := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
    prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
  intro h0
  have hcast : (ZMod.cast I : ZMod p) = 0 ∧ (ZMod.cast I : ZMod q) = 0 ∧
      (ZMod.cast I : ZMod r) = 0 := by
    rw [h0]; simp
  rw [detZeroIdempotentPairs_def] at hIJ
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hIJ
  rcases hIJ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · have h := ZMod.crtTripleEquiv_mul_fst_snd_pow hr cop_pq cop_pr cop_qr
    rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at h
    exact one_ne_zero (h.2.2.symm.trans hcast.2.2)
  · have h := ZMod.crtTripleEquiv_mul_fst_thd_pow hq cop_pq cop_pr cop_qr
    rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at h
    exact one_ne_zero (h.2.1.symm.trans hcast.2.1)
  · have h := ZMod.crtTripleEquiv_mul_snd_thd_pow hp cop_pq cop_pr cop_qr
    rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at h
    exact one_ne_zero (h.1.symm.trans hcast.1)
  · have h := ZMod.crtTripleEquiv_fst_pow_mul_sub_one hq hr cop_pq cop_pr cop_qr
    rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at h
    exact one_ne_zero (h.2.1.symm.trans hcast.2.1)
  · have h := ZMod.crtTripleEquiv_snd_pow_mul_sub_one hp hr cop_pq cop_pr cop_qr
    rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at h
    exact one_ne_zero (h.1.symm.trans hcast.1)
  · have h := ZMod.crtTripleEquiv_thd_pow_mul_sub_one hp hq cop_pq cop_pr cop_qr
    rw [ZMod.crtTripleEquiv_apply, Prod.ext_iff, Prod.ext_iff] at h
    exact one_ne_zero (h.1.symm.trans hcast.1)

private lemma isDetZeroScaled_iff_trace_eq {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {I J : ZMod (p * q * r)} (hIJ : (I, J) ∈ detZeroIdempotentPairs p q r)
    {G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]} :
    (IsIdempotentElem G ∧ G.det = 0 ∧ G.trace = C I) ↔ IsDetZeroScaledForm I J G := by
  obtain ⟨_, _, _, cop_pq, cop_pr, cop_qr⟩ :=
    prime_coprime_triple_gt_three hp hq hr hpq hpr hqr
  obtain ⟨hIp, hIq, hIr, hJp, hJq, hJr⟩ :=
    detZeroIdempotentPairs_cast_spec hp hq hr hpq hpr hqr hIJ
  let π₁ : (ZMod (p * q * r))[X] →+* (ZMod p)[X] :=
    Polynomial.mapRingHom (ZMod.castHom ((dvd_mul_right p q).trans (dvd_mul_right _ r)) (ZMod p))
  let π₂ : (ZMod (p * q * r))[X] →+* (ZMod q)[X] :=
    Polynomial.mapRingHom (ZMod.castHom ((dvd_mul_left q p).trans (dvd_mul_right _ r)) (ZMod q))
  let π₃ : (ZMod (p * q * r))[X] →+* (ZMod r)[X] :=
    Polynomial.mapRingHom (ZMod.castHom (dvd_mul_left r (p * q)) (ZMod r))
  have hπ₁C : ∀ z : ZMod (p * q * r), π₁ (C z) = C (ZMod.cast z) := fun z ↦ by
    simp [π₁, Polynomial.map_C]
  have hπ₂C : ∀ z : ZMod (p * q * r), π₂ (C z) = C (ZMod.cast z) := fun z ↦ by
    simp [π₂, Polynomial.map_C]
  have hπ₃C : ∀ z : ZMod (p * q * r), π₃ (C z) = C (ZMod.cast z) := fun z ↦ by
    simp [π₃, Polynomial.map_C]
  constructor
  · rintro ⟨hG, hdet, htr⟩
    have hG1 := hG.map π₁.mapMatrix
    have hG2 := hG.map π₂.mapMatrix
    have hG3 := hG.map π₃.mapMatrix
    have hd1 : (G.map π₁).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← π₁.map_det, hdet, map_zero]
    have hd2 : (G.map π₂).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← π₂.map_det, hdet, map_zero]
    have hd3 : (G.map π₃).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← π₃.map_det, hdet, map_zero]
    have ht1 : (G.map π₁).trace = C (ZMod.cast I : ZMod p) := by
      rw [← AddMonoidHom.map_trace, htr, hπ₁C]
    have ht2 : (G.map π₂).trace = C (ZMod.cast I : ZMod q) := by
      rw [← AddMonoidHom.map_trace, htr, hπ₂C]
    have ht3 : (G.map π₃).trace = C (ZMod.cast I : ZMod r) := by
      rw [← AddMonoidHom.map_trace, htr, hπ₃C]
    have hz1 : (ZMod.cast I : ZMod p) = 0 → G.map π₁ = 0 := fun h ↦
      eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero hG1 hd1 (by simp [ht1, h])
    have hz2 : (ZMod.cast I : ZMod q) = 0 → G.map π₂ = 0 := fun h ↦
      eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero hG2 hd2 (by simp [ht2, h])
    have hz3 : (ZMod.cast I : ZMod r) = 0 → G.map π₃ = 0 := fun h ↦
      eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero hG3 hd3 (by simp [ht3, h])
    let e := G 0 0
    let f := G 0 1
    let g := G 1 0
    have htr_e : G 1 1 = C I - e := by
      have h := htr
      rw [trace_fin_two] at h
      exact eq_sub_of_add_eq' h
    have hG_eq : G = ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e)) := by
      rw [eq_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
      refine ⟨?_, ?_, ?_⟩
      · rcases hIp with h0 | h1
        · change G.map π₁ = (ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).map π₁
          rw [hz1 h0, ofFinTwo_map]
          simp only [map_mul, hπ₁C, h0, C_0, zero_mul, ofFinTwo_zero]
        · change G.map π₁ = (ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).map π₁
          conv_lhs => rw [eq_ofFinTwo G, htr_e]
          rw [ofFinTwo_map, ofFinTwo_map]
          simp [map_sub, map_mul, hπ₁C, h1, e, f, g]
      · rcases hIq with h0 | h1
        · change G.map π₂ = (ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).map π₂
          rw [hz2 h0, ofFinTwo_map]
          simp only [map_mul, hπ₂C, h0, C_0, zero_mul, ofFinTwo_zero]
        · change G.map π₂ = (ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).map π₂
          conv_lhs => rw [eq_ofFinTwo G, htr_e]
          rw [ofFinTwo_map, ofFinTwo_map]
          simp [map_sub, map_mul, hπ₂C, h1, e, f, g]
      · rcases hIr with h0 | h1
        · change G.map π₃ = (ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).map π₃
          rw [hz3 h0, ofFinTwo_map]
          simp only [map_mul, hπ₃C, h0, C_0, zero_mul, ofFinTwo_zero]
        · change G.map π₃ = (ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).map π₃
          conv_lhs => rw [eq_ofFinTwo G, htr_e]
          rw [ofFinTwo_map, ofFinTwo_map]
          simp [map_sub, map_mul, hπ₃C, h1, e, f, g]
    have hdiv : ∃ k : (ZMod (p * q * r))[X], e * (1 - e) - g * f = C J * k := by
      rw [exists_mul_C_eq_iff hp hq hr hpq hpr hqr]
      refine ⟨fun hJp0 ↦ ?_, fun hJq0 ↦ ?_, fun hJr0 ↦ ?_⟩
      · have hI1 : (ZMod.cast I : ZMod p) = 1 := hJp.mp hJp0
        have h11 : π₁ (G 1 1) = 1 - π₁ e := by
          rw [htr_e, map_sub, hπ₁C, hI1, C_1]
        have hd : π₁ e * (1 - π₁ e) - π₁ f * π₁ g = 0 := by
          have hd0 : π₁ (G 0 0) * π₁ (G 1 1) - π₁ (G 0 1) * π₁ (G 1 0) = 0 := by
            simpa [det_fin_two] using hd1
          simpa [e, f, g, h11] using hd0
        change π₁ (e * (1 - e) - g * f) = 0
        rw [map_sub, map_mul, map_mul, map_sub, map_one]
        linear_combination hd
      · have hI1 : (ZMod.cast I : ZMod q) = 1 := hJq.mp hJq0
        have h11 : π₂ (G 1 1) = 1 - π₂ e := by
          rw [htr_e, map_sub, hπ₂C, hI1, C_1]
        have hd : π₂ e * (1 - π₂ e) - π₂ f * π₂ g = 0 := by
          have hd0 : π₂ (G 0 0) * π₂ (G 1 1) - π₂ (G 0 1) * π₂ (G 1 0) = 0 := by
            simpa [det_fin_two] using hd2
          simpa [e, f, g, h11] using hd0
        change π₂ (e * (1 - e) - g * f) = 0
        rw [map_sub, map_mul, map_mul, map_sub, map_one]
        linear_combination hd
      · have hI1 : (ZMod.cast I : ZMod r) = 1 := hJr.mp hJr0
        have h11 : π₃ (G 1 1) = 1 - π₃ e := by
          rw [htr_e, map_sub, hπ₃C, hI1, C_1]
        have hd : π₃ e * (1 - π₃ e) - π₃ f * π₃ g = 0 := by
          have hd0 : π₃ (G 0 0) * π₃ (G 1 1) - π₃ (G 0 1) * π₃ (G 1 0) = 0 := by
            simpa [det_fin_two] using hd3
          simpa [e, f, g, h11] using hd0
        change π₃ (e * (1 - e) - g * f) = 0
        rw [map_sub, map_mul, map_mul, map_sub, map_one]
        linear_combination hd
    obtain ⟨k, hk⟩ := hdiv
    exact ⟨e, f, g, k, hG_eq, hk⟩
  · rintro ⟨e, f, g, k, rfl, hk⟩
    have hdet : (ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).det = 0 := by
      rw [ofFinTwo_det, Polynomial.eq_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
      refine ⟨?_, ?_, ?_⟩
      · change π₁ (C I * e * (C I * (1 - e)) - C I * f * (C I * g)) = π₁ 0
        rcases hIp with h0 | h1
        · simp only [map_zero, map_sub, map_mul, hπ₁C, h0, zero_mul, sub_self]
        · have hk1 := congr_arg π₁ hk
          simp only [map_sub, map_mul, map_one, hπ₁C, hJp.mpr h1, C_0, zero_mul] at hk1
          simp only [map_zero, map_sub, map_mul, map_one, hπ₁C, h1, one_mul]
          linear_combination hk1
      · change π₂ (C I * e * (C I * (1 - e)) - C I * f * (C I * g)) = π₂ 0
        rcases hIq with h0 | h1
        · simp only [map_zero, map_sub, map_mul, hπ₂C, h0, zero_mul, sub_self]
        · have hk2 := congr_arg π₂ hk
          simp only [map_sub, map_mul, map_one, hπ₂C, hJq.mpr h1, C_0, zero_mul] at hk2
          simp only [map_zero, map_sub, map_mul, map_one, hπ₂C, h1, one_mul]
          linear_combination hk2
      · change π₃ (C I * e * (C I * (1 - e)) - C I * f * (C I * g)) = π₃ 0
        rcases hIr with h0 | h1
        · simp only [map_zero, map_sub, map_mul, hπ₃C, h0, zero_mul, sub_self]
        · have hk3 := congr_arg π₃ hk
          simp only [map_sub, map_mul, map_one, hπ₃C, hJr.mpr h1, C_0, zero_mul] at hk3
          simp only [map_zero, map_sub, map_mul, map_one, hπ₃C, h1, one_mul]
          linear_combination hk3
    have htr : (ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).trace = C I := by
      rw [ofFinTwo_trace]
      ring
    refine ⟨?_, hdet, htr⟩
    rw [isIdempotentElem_iff_zmodCrtTriple cop_pq cop_pr cop_qr]
    refine ⟨?_, ?_, ?_⟩
    · change IsIdempotentElem ((ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).map π₁)
      rcases hIp with h0 | h1
      · rw [ofFinTwo_map]
        simp only [map_mul, hπ₁C, h0, C_0, zero_mul, ofFinTwo_zero]
        exact IsIdempotentElem.zero
      · refine isIdempotentElem_of_det_eq_zero_of_trace_eq_one ?_ ?_
        · rw [← RingHom.mapMatrix_apply, ← π₁.map_det, hdet, map_zero]
        · rw [← AddMonoidHom.map_trace, htr, hπ₁C, h1, C_1]
    · change IsIdempotentElem ((ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).map π₂)
      rcases hIq with h0 | h1
      · rw [ofFinTwo_map]
        simp only [map_mul, hπ₂C, h0, C_0, zero_mul, ofFinTwo_zero]
        exact IsIdempotentElem.zero
      · refine isIdempotentElem_of_det_eq_zero_of_trace_eq_one ?_ ?_
        · rw [← RingHom.mapMatrix_apply, ← π₂.map_det, hdet, map_zero]
        · rw [← AddMonoidHom.map_trace, htr, hπ₂C, h1, C_1]
    · change IsIdempotentElem ((ofFinTwo (C I * e) (C I * f) (C I * g) (C I * (1 - e))).map π₃)
      rcases hIr with h0 | h1
      · rw [ofFinTwo_map]
        simp only [map_mul, hπ₃C, h0, C_0, zero_mul, ofFinTwo_zero]
        exact IsIdempotentElem.zero
      · refine isIdempotentElem_of_det_eq_zero_of_trace_eq_one ?_ ?_
        · rw [← RingHom.mapMatrix_apply, ← π₃.map_det, hdet, map_zero]
        · rw [← AddMonoidHom.map_trace, htr, hπ₃C, h1, C_1]

/-- **Theorem 3.1, Part 1**: For distinct primes `p, q, r` and any matrix
`G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]`, `G` is a nonzero idempotent with `G.det = 0`
if and only if `G` satisfies `Matrix.IsDetZeroClass p q r G`. -/
theorem isDetZeroClass_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (G : Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]) :
    (IsIdempotentElem G ∧ G.det = 0 ∧ G ≠ 0) ↔ IsDetZeroClass p q r G := by
  have : NeZero (p * q * r) := ⟨mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  have hp_dvd : p ∣ p * q * r := (dvd_mul_right p q).trans (dvd_mul_right _ r)
  have h10 : (1 : ZMod (p * q * r)) ≠ 0 := by
    have : Fact p.Prime := ⟨hp⟩
    intro h
    have hc : ZMod.castHom hp_dvd (ZMod p) 1 = ZMod.castHom hp_dvd (ZMod p) 0 := congrArg _ h
    rw [map_one, map_zero] at hc
    exact one_ne_zero hc
  have hsq : Squarefree (p * q * r) := squarefree_prime_triple hp hq hr hpq hpr hqr
  constructor
  · rintro ⟨hG, hdet, hne⟩
    obtain ⟨_, ⟨t, ht_eq⟩⟩ := zmod_det_and_trace_mem_range_C_of_isIdempotentElem hsq hG
    have htsq : G.trace ^ 2 = G.trace + 2 * G.det :=
      trace_sq_eq_trace_add_two_mul_det_of_isIdempotentElem hG
    rw [hdet, mul_zero, add_zero, ht_eq, ← C_pow] at htsq
    have ht_idem : IsIdempotentElem t := by
      rw [IsIdempotentElem, ← sq]
      exact C_injective htsq
    rcases (ZMod.isIdempotentElem_triple_iff hp hq hr hpq hpr hqr).mp ht_idem with
      rfl | rfl | ht | ht | ht | ht | ht | ht
    · exfalso
      apply hne
      exact eq_zero_of_isIdempotentElem_of_det_eq_zero_of_trace_eq_zero hG hdet
        (by simpa using ht_eq)
    · left
      have h11 : G 1 1 = 1 - G 0 0 := by
        have := ht_eq
        rw [trace_fin_two, C_1] at this
        exact eq_sub_of_add_eq' this
      refine ⟨G 0 0, G 0 1, G 1 0, ?_, ?_⟩
      · conv_lhs => rw [eq_ofFinTwo G, h11]
      · have hd : G 0 0 * (1 - G 0 0) - G 0 1 * G 1 0 = 0 := by
          rw [← h11, ← det_fin_two, hdet]
        linear_combination hd
    · right
      refine ⟨_, List.mem_cons_self, (isDetZeroScaled_iff_trace_eq hp hq hr hpq hpr hqr
        List.mem_cons_self).mp ⟨hG, hdet, ht ▸ ht_eq⟩⟩
    · right
      have hmem : ((p * r : ZMod (p * q * r)) ^ (q - 1), (q : ZMod (p * q * r))) ∈
          detZeroIdempotentPairs p q r := by
        simp [detZeroIdempotentPairs]
      refine ⟨_, hmem, (isDetZeroScaled_iff_trace_eq hp hq hr hpq hpr hqr hmem).mp
        ⟨hG, hdet, ht ▸ ht_eq⟩⟩
    · right
      have hmem : ((q * r : ZMod (p * q * r)) ^ (p - 1), (p : ZMod (p * q * r))) ∈
          detZeroIdempotentPairs p q r := by
        simp [detZeroIdempotentPairs]
      refine ⟨_, hmem, (isDetZeroScaled_iff_trace_eq hp hq hr hpq hpr hqr hmem).mp
        ⟨hG, hdet, ht ▸ ht_eq⟩⟩
    · right
      have hmem : ((p : ZMod (p * q * r)) ^ ((q - 1) * (r - 1)),
          (q * r : ZMod (p * q * r))) ∈ detZeroIdempotentPairs p q r := by
        simp [detZeroIdempotentPairs]
      refine ⟨_, hmem, (isDetZeroScaled_iff_trace_eq hp hq hr hpq hpr hqr hmem).mp
        ⟨hG, hdet, ht ▸ ht_eq⟩⟩
    · right
      have hmem : ((q : ZMod (p * q * r)) ^ ((p - 1) * (r - 1)),
          (p * r : ZMod (p * q * r))) ∈ detZeroIdempotentPairs p q r := by
        simp [detZeroIdempotentPairs]
      refine ⟨_, hmem, (isDetZeroScaled_iff_trace_eq hp hq hr hpq hpr hqr hmem).mp
        ⟨hG, hdet, ht ▸ ht_eq⟩⟩
    · right
      have hmem : ((r : ZMod (p * q * r)) ^ ((p - 1) * (q - 1)),
          (p * q : ZMod (p * q * r))) ∈ detZeroIdempotentPairs p q r := by
        simp [detZeroIdempotentPairs]
      refine ⟨_, hmem, (isDetZeroScaled_iff_trace_eq hp hq hr hpq hpr hqr hmem).mp
        ⟨hG, hdet, ht ▸ ht_eq⟩⟩
  · rintro (⟨e, f, g, rfl, hfg⟩ | ⟨⟨I, J⟩, hIJ, hscaled⟩)
    · have hdet : (ofFinTwo e f g (1 - e)).det = 0 := by
        rw [ofFinTwo_det]
        linear_combination hfg
      have htr : (ofFinTwo e f g (1 - e)).trace = 1 := by
        rw [ofFinTwo_trace]
        ring
      refine ⟨isIdempotentElem_of_det_eq_zero_of_trace_eq_one hdet htr, hdet, fun h0 ↦ ?_⟩
      have htr0 : (ofFinTwo e f g (1 - e)).trace = 0 := by rw [h0, trace_zero]
      rw [htr0] at htr
      exact h10 (C_injective (by simpa using htr.symm))
    · obtain ⟨hG, hdet, htr⟩ :=
        (isDetZeroScaled_iff_trace_eq hp hq hr hpq hpr hqr hIJ).mpr hscaled
      refine ⟨hG, hdet, fun h0 ↦ ?_⟩
      have htr0 : G.trace = 0 := by rw [h0, trace_zero]
      rw [htr0] at htr
      exact detZeroIdempotentPairs_ne_zero hp hq hr hpq hpr hqr hIJ
        (C_injective (by simpa using htr.symm))

end Matrix

end Papers.arxiv_1910_06297
