module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sama Arjika, Manuel Calixto, Julio
   Guerrero, "Quantum statistical properties of multiphoton hypergeometric coherent states and
   the discrete circle representation", arXiv:1910.08180 (v1), https://arxiv.org/abs/1910.08180,
   DOI: https://doi.org/10.1063/1.5099683. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Fin.VecNotation

/-!
# Bosonic Fock Space and Nonlinear $f$-Oscillator Operators

This module formalizes the bosonic Fock space $\ell^2(\mathbb{N}, \mathbb{C})$, its photon-number
orthonormal basis $\{|n\rangle\}_{n \in \mathbb{N}}$, deformed factorials $f(n)!$, partially defined
operator composition and powers (`pMapMul`, `pMapPow`), and the $f$-deformed annihilation,
creation, number, and Hamiltonian operators together with their maximal domains and Hilbert-space
adjoint relation $(\hat{a}_f)^* = \hat{a}_f^\dagger$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1910_08180.BosonicFockSpace`, `Papers.arxiv_1910_08180.fockKet`,
  `Papers.arxiv_1910_08180.fockHilbertBasis`: the bosonic Hilbert space $\ell^2(\mathbb{N},
  \mathbb{C})$ and its orthonormal number basis $\{|n\rangle\}_{n \in \mathbb{N}}$.
* `Papers.arxiv_1910_08180.deformedFactorial`, `Papers.arxiv_1910_08180.pMapMul`,
  `Papers.arxiv_1910_08180.pMapPow`: deformed factorials $f(n)!$ and composition/powers of
  partially defined linear operators (`LinearPMap`).
* `Papers.arxiv_1910_08180.fAnnihilationOp`, `Papers.arxiv_1910_08180.fCreationOp`,
  `Papers.arxiv_1910_08180.fNumberOp`, `Papers.arxiv_1910_08180.fHamiltonian`: maximal-domain
  unbounded $f$-oscillator operators $\hat{a}_f$, $\hat{a}_f^\dagger$, $\hat{n}_f$, and $H_f$,
  with `(fAnnihilationOp f).adjoint = fCreationOp f` (`adjoint_fAnnihilationOp`).
* `Papers.arxiv_1910_08180.canonicalAnnihilationOp`,
  `Papers.arxiv_1910_08180.canonicalCreationOp`, `Papers.arxiv_1910_08180.numberOp`: the
  undeformed ($f \equiv 1$) canonical bosonic operators.

## Source correspondence

* Section I, Eq. (1): `fAnnihilationOp`, `fCreationOp`, `fNumberOp`, `fHamiltonian`,
  `adjoint_fAnnihilationOp`, `fHamiltonian_fockKet`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter
open scoped Topology ComplexConjugate BigOperators InnerProductSpace

/-! ### 1. Bosonic Fock Space and Number Basis -/

/-- The bosonic Fock space $\ell^2(\mathbb{N}, \mathbb{C})$ of square-summable photon-number
amplitudes. -/
abbrev BosonicFockSpace : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The $n$-photon number basis ket $|n\rangle \in \ell^2(\mathbb{N}, \mathbb{C})$. -/
def fockKet (n : ℕ) : BosonicFockSpace := lp.single 2 n (1 : ℂ)

/-- Unfolding identity for `fockKet`. -/
theorem fockKet_def (n : ℕ) : fockKet n = lp.single 2 n (1 : ℂ) := rfl

/-- Coordinate evaluation of the number ket $|n\rangle$ in the photon-number representation. -/
@[simp, grind =]
theorem fockKet_apply (n m : ℕ) : fockKet n m = if m = n then 1 else 0 := by
  simp [fockKet, lp.single_apply, Pi.single_apply]

/-- Every number basis ket $|n\rangle$ has unit norm. -/
@[simp]
theorem norm_fockKet (n : ℕ) : ‖fockKet n‖ = 1 := by
  simp [fockKet]

/-- Every number basis ket $|n\rangle$ is nonzero. -/
theorem fockKet_ne_zero (n : ℕ) : fockKet n ≠ 0 := by
  intro h
  have h1 : ‖fockKet n‖ = 1 := norm_fockKet n
  simp [h] at h1

/-- Inner product $\langle n | \psi \rangle$ extracts the $n$-th amplitude $\psi(n)$. -/
@[simp]
theorem inner_fockKet_left (n : ℕ) (ψ : BosonicFockSpace) : ⟪fockKet n, ψ⟫_ℂ = ψ n := by
  rw [fockKet, lp.inner_single_left]
  simp

/-- Inner product $\langle \psi | n \rangle$ extracts the conjugate amplitude $\overline{\psi(n)}$.
-/
@[simp]
theorem inner_fockKet_right (ψ : BosonicFockSpace) (n : ℕ) :
    ⟪ψ, fockKet n⟫_ℂ = starRingEnd ℂ (ψ n) := by
  rw [fockKet, lp.inner_single_right]
  simp

/-- Orthonormality relation $\langle n | m \rangle = \delta_{n, m}$ for number basis kets. -/
theorem inner_fockKet_fockKet (n m : ℕ) :
    ⟪fockKet n, fockKet m⟫_ℂ = if n = m then 1 else 0 := by
  rw [inner_fockKet_left, fockKet_apply, eq_comm]

/-- The photon-number kets $\{|n\rangle\}_{n \in \mathbb{N}}$ form an orthonormal family. -/
theorem orthonormal_fockKet : Orthonormal ℂ fockKet := by
  rw [orthonormal_iff_ite]
  exact inner_fockKet_fockKet

/-- The canonical Hilbert basis of `BosonicFockSpace` indexed by photon number $n \in \mathbb{N}$.
-/
def fockHilbertBasis : HilbertBasis ℕ ℂ BosonicFockSpace :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ BosonicFockSpace)

/-- Unfolding identity for `fockHilbertBasis`. -/
theorem fockHilbertBasis_def :
    fockHilbertBasis = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ BosonicFockSpace) := rfl

/-- The $n$-th vector of `fockHilbertBasis` is `fockKet n`. -/
@[simp, grind =]
theorem fockHilbertBasis_apply (n : ℕ) : fockHilbertBasis n = fockKet n := by
  rw [← fockHilbertBasis.repr_symm_single n]
  rfl

/-- Coordinate representation under `fockHilbertBasis` is the identity on `BosonicFockSpace`. -/
@[simp, grind =]
theorem fockHilbertBasis_repr_apply (ψ : BosonicFockSpace) : fockHilbertBasis.repr ψ = ψ := rfl

/-- Unconditional Fock-basis expansion $\psi = \sum_{n=0}^\infty \psi(n)\,|n\rangle$. -/
theorem hasSum_fockKet (ψ : BosonicFockSpace) : HasSum (fun n ↦ (ψ n) • fockKet n) ψ := by
  simpa using fockHilbertBasis.hasSum_repr ψ

/-- The linear span of the number basis kets $\{|n\rangle\}_{n \in \mathbb{N}}$ is dense in
`BosonicFockSpace`. -/
theorem dense_span_fockKet :
    Dense ((Submodule.span ℂ (Set.range fockKet) : Submodule ℂ BosonicFockSpace) :
      Set BosonicFockSpace) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hr : Set.range fockKet = Set.range (⇑fockHilbertBasis) := by
    ext x
    simp [fockHilbertBasis_apply]
  rw [hr]
  exact fockHilbertBasis.dense_span

/-! ### 2. Deformed Factorials and Unbounded Operator Powers -/

/-- The deformed factorial $f(n)! = \prod_{k=1}^n f(k)$ with $f(0)! = 1$. -/
def deformedFactorial (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 n, f k

/-- Unfolding identity for `deformedFactorial`. -/
theorem deformedFactorial_def (f : ℕ → ℂ) (n : ℕ) :
    deformedFactorial f n = ∏ k ∈ Finset.Icc 1 n, f k := rfl

/-- Base value $f(0)! = 1$ of the deformed factorial. -/
@[simp, grind =]
theorem deformedFactorial_zero (f : ℕ → ℂ) : deformedFactorial f 0 = 1 := by
  simp [deformedFactorial]

/-- Step recurrence $f(n + 1)! = f(n)!\,f(n + 1)$ for the deformed factorial. -/
@[simp, grind =]
theorem deformedFactorial_succ (f : ℕ → ℂ) (n : ℕ) :
    deformedFactorial f (n + 1) = deformedFactorial f n * f (n + 1) := by
  rw [deformedFactorial, deformedFactorial,
    Finset.prod_Icc_succ_top (Nat.le_add_left 1 n)]

/-- Value $f(1)! = f(1)$ at $n = 1$. -/
theorem deformedFactorial_one (f : ℕ → ℂ) : deformedFactorial f 1 = f 1 := by
  simp

/-- If $f(k) \ne 0$ for $1 \le k \le n$, then $f(n)! \ne 0$. -/
theorem deformedFactorial_ne_zero {f : ℕ → ℂ} {n : ℕ}
    (hf : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0) : deformedFactorial f n ≠ 0 := by
  rw [deformedFactorial]
  refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact hf k hk.1 hk.2

/-- For the constant deformation $f \equiv 1$, the deformed factorial is identically $1$. -/
@[simp]
theorem deformedFactorial_const_one (n : ℕ) : deformedFactorial (fun _ ↦ 1) n = 1 := by
  simp [deformedFactorial]

/-- Complex conjugation commutes with `deformedFactorial`. -/
theorem deformedFactorial_conj (f : ℕ → ℂ) (n : ℕ) :
    deformedFactorial (fun k ↦ starRingEnd ℂ (f k)) n =
      starRingEnd ℂ (deformedFactorial f n) := by
  simp [deformedFactorial, map_prod]

/-- Pointwise inversion commutes with `deformedFactorial`. -/
theorem deformedFactorial_inv (f : ℕ → ℂ) (n : ℕ) :
    deformedFactorial (fun k ↦ (f k)⁻¹) n = (deformedFactorial f n)⁻¹ := by
  simp [deformedFactorial, Finset.prod_inv_distrib]

/-- Composition $S T$ of two partially defined linear operators on their maximal composite domain
$\{x \in \mathrm{dom}(T) \mid T x \in \mathrm{dom}(S)\}$. -/
def pMapMul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S T : E →ₗ.[ℂ] E) : E →ₗ.[ℂ] E where
  domain :=
    { carrier := {x : E | ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ ∈ S.domain}
      zero_mem' := ⟨T.domain.zero_mem, by
        have hz : (⟨0, T.domain.zero_mem⟩ : T.domain) = 0 := rfl
        rw [hz, T.map_zero]
        exact S.domain.zero_mem⟩
      add_mem' := fun {x y} ⟨hx, hTx⟩ ⟨hy, hTy⟩ ↦
        ⟨T.domain.add_mem hx hy, by
          have heq : (⟨x + y, T.domain.add_mem hx hy⟩ : T.domain) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
          rw [heq, T.map_add]
          exact S.domain.add_mem hTx hTy⟩
      smul_mem' := fun c x ⟨hx, hTx⟩ ↦
        ⟨T.domain.smul_mem c hx, by
          have heq : (⟨c • x, T.domain.smul_mem c hx⟩ : T.domain) = c • ⟨x, hx⟩ := rfl
          rw [heq, T.map_smul]
          exact S.domain.smul_mem c hTx⟩ }
  toFun :=
    { toFun := fun x ↦ S ⟨T ⟨x.1, x.2.1⟩, x.2.2⟩
      map_add' := fun x y ↦ by
        have hS : (⟨T ⟨(x + y).1, (x + y).2.1⟩, (x + y).2.2⟩ : S.domain) =
            ⟨T ⟨x.1, x.2.1⟩, x.2.2⟩ + ⟨T ⟨y.1, y.2.1⟩, y.2.2⟩ := by
          ext
          exact T.map_add ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
        rw [hS, S.map_add]
      map_smul' := fun c x ↦ by
        have hS : (⟨T ⟨(c • x).1, (c • x).2.1⟩, (c • x).2.2⟩ : S.domain) =
            c • ⟨T ⟨x.1, x.2.1⟩, x.2.2⟩ := by
          ext
          exact T.map_smul c ⟨x.1, x.2.1⟩
        rw [RingHom.id_apply, hS, S.map_smul] }

/-- Unfolding characterization of `pMapMul`. -/
theorem pMapMul_def {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S T : E →ₗ.[ℂ] E) :
    (pMapMul S T).domain.carrier = {x : E | ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ ∈ S.domain} := rfl

/-- Domain membership in the composite operator `pMapMul S T`. -/
@[simp, grind =]
theorem mem_pMapMul_domain_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S T : E →ₗ.[ℂ] E) (x : E) :
    x ∈ (pMapMul S T).domain ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ ∈ S.domain := Iff.rfl

/-- Evaluation of the composite unbounded operator `pMapMul S T`. -/
@[simp, grind =]
theorem pMapMul_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S T : E →ₗ.[ℂ] E) (x : E) (hx : x ∈ (pMapMul S T).domain) :
    pMapMul S T ⟨x, hx⟩ = S ⟨T ⟨x, hx.1⟩, hx.2⟩ := rfl

/-- Associativity of unbounded operator composition `pMapMul`. -/
theorem pMapMul_assoc {E : Type*} [AddCommGroup E] [Module ℂ E]
    (R S T : E →ₗ.[ℂ] E) :
    pMapMul (pMapMul R S) T = pMapMul R (pMapMul S T) := by
  ext x hx₁ hx₂
  · simp only [mem_pMapMul_domain_iff]
    exact ⟨fun ⟨hx, hTx, hSTx⟩ ↦ ⟨⟨hx, hTx⟩, hSTx⟩,
      fun ⟨⟨hx, hTx⟩, hSTx⟩ ↦ ⟨hx, hTx, hSTx⟩⟩
  · rfl

/-- Iterated operator power $T^k$ of a partially defined linear operator $T$. -/
def pMapPow {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ.[ℂ] E) : ℕ → (E →ₗ.[ℂ] E)
  | 0 => (LinearMap.id : E →ₗ[ℂ] E).toPMap ⊤
  | k + 1 => pMapMul T (pMapPow T k)

/-- Recursive unfolding identity for `pMapPow`. -/
theorem pMapPow_def {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ.[ℂ] E) (k : ℕ) :
    pMapPow T k = match k with
      | 0 => (LinearMap.id : E →ₗ[ℂ] E).toPMap ⊤
      | m + 1 => pMapMul T (pMapPow T m) := by
  cases k <;> rfl

/-- Zeroth power $T^0$ is the everywhere-defined identity operator. -/
@[simp, grind =]
theorem pMapPow_zero {E : Type*} [AddCommGroup E] [Module ℂ E] (T : E →ₗ.[ℂ] E) :
    pMapPow T 0 = (LinearMap.id : E →ₗ[ℂ] E).toPMap ⊤ := rfl

/-- Successor power $T^{k + 1} = T \, T^k$. -/
@[simp, grind =]
theorem pMapPow_succ {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ.[ℂ] E) (k : ℕ) :
    pMapPow T (k + 1) = pMapMul T (pMapPow T k) := rfl

/-- First power $T^1 = T$. -/
theorem pMapPow_one {E : Type*} [AddCommGroup E] [Module ℂ E] (T : E →ₗ.[ℂ] E) :
    pMapPow T 1 = T := by
  ext x hx₁ hx₂
  · simp
  · rfl

/-- Right-factored successor power $T^{k + 1} = T^k \, T$. -/
theorem pMapPow_succ_right {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ.[ℂ] E) (k : ℕ) :
    pMapPow T (k + 1) = pMapMul (pMapPow T k) T := by
  induction k with
  | zero =>
    rw [pMapPow_zero, pMapPow_one]
    ext x hx₁ hx₂
    · simp
    · rfl
  | succ k ih =>
    calc
      pMapPow T (k + 1 + 1) = pMapMul T (pMapPow T (k + 1)) := rfl
      _ = pMapMul T (pMapMul (pMapPow T k) T) := by rw [ih]
      _ = pMapMul (pMapMul T (pMapPow T k)) T := (pMapMul_assoc T (pMapPow T k) T).symm
      _ = pMapMul (pMapPow T (k + 1)) T := rfl

/-- Right-associative domain characterization for $T^{k + 1} = T^k T$. -/
theorem mem_pMapPow_succ_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ.[ℂ] E) (k : ℕ) (x : E) :
    x ∈ (pMapPow T (k + 1)).domain ↔
      ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ ∈ (pMapPow T k).domain := by
  rw [pMapPow_succ_right, mem_pMapMul_domain_iff]

/-- If $T x = c x$, then $x$ belongs to the domain of $T^k$ and $T^k x = c^k x$ for every
$k \in \mathbb{N}$. -/
theorem pMapPow_eigenstate {E : Type*} [AddCommGroup E] [Module ℂ E]
    {T : E →ₗ.[ℂ] E} {x : E} {c : ℂ} (hx : x ∈ T.domain) (heig : T ⟨x, hx⟩ = c • x) (k : ℕ) :
    ∃ hxk : x ∈ (pMapPow T k).domain, pMapPow T k ⟨x, hxk⟩ = (c ^ k) • x := by
  induction k with
  | zero =>
    exact ⟨Submodule.mem_top, by simp⟩
  | succ k ih =>
    rcases ih with ⟨hxk, ih_eq⟩
    have hmem : x ∈ (pMapPow T (k + 1)).domain := by
      rw [pMapPow_succ, mem_pMapMul_domain_iff]
      refine ⟨hxk, ?_⟩
      rw [ih_eq]
      exact T.domain.smul_mem (c ^ k) hx
    refine ⟨hmem, ?_⟩
    change T ⟨pMapPow T k ⟨x, hmem.1⟩, hmem.2⟩ = (c ^ (k + 1)) • x
    have hsub : (⟨pMapPow T k ⟨x, hmem.1⟩, hmem.2⟩ : T.domain) = (c ^ k) • ⟨x, hx⟩ := by
      ext; exact ih_eq
    rw [hsub, T.map_smul, heig, smul_smul, pow_succ]

/-! ### 3. Unbounded $f$-Oscillator Operators and Hilbert-Space Adjoint -/

/-- The $f$-deformed annihilation operator $\hat{a}_f = f(\hat{n} + 1)\hat{a}$ on its maximal
domain in `BosonicFockSpace`. -/
def fAnnihilationOp (f : ℕ → ℂ) : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace where
  domain :=
    { carrier := {ψ : BosonicFockSpace |
        Memℓp (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ (n + 1)) 2}
      zero_mem' := by
        refine (memℓp_zero ?_).of_exponent_ge (by simp)
        simp
      add_mem' := fun {ψ φ} hψ hφ ↦ by
        have h : Memℓp ((fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ (n + 1)) +
            (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * φ (n + 1))) 2 := hψ.add hφ
        have heq : (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * (ψ + φ) (n + 1)) =
            (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ (n + 1)) +
              (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * φ (n + 1)) := by
          funext n
          change (Real.sqrt (n + 1) : ℂ) * f (n + 1) * (ψ (n + 1) + φ (n + 1)) =
            (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ (n + 1) +
              (Real.sqrt (n + 1) : ℂ) * f (n + 1) * φ (n + 1)
          ring
        change Memℓp (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * (ψ + φ) (n + 1)) 2
        rwa [heq]
      smul_mem' := fun c ψ hψ ↦ by
        have h : Memℓp (c • fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ (n + 1)) 2 :=
          hψ.const_smul c
        have heq : (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * (c • ψ) (n + 1)) =
            c • fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ (n + 1) := by
          funext n
          change (Real.sqrt (n + 1) : ℂ) * f (n + 1) * (c * ψ (n + 1)) =
            c * ((Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ (n + 1))
          ring
        change Memℓp (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * (c • ψ) (n + 1)) 2
        rwa [heq] }
  toFun :=
    { toFun := fun ψ ↦ ⟨fun n ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ.1 (n + 1), ψ.2⟩
      map_add' := fun ψ φ ↦ by
        ext n
        change (Real.sqrt (n + 1) : ℂ) * f (n + 1) * (ψ.1 (n + 1) + φ.1 (n + 1)) =
          (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ.1 (n + 1) +
            (Real.sqrt (n + 1) : ℂ) * f (n + 1) * φ.1 (n + 1)
        ring
      map_smul' := fun c ψ ↦ by
        ext n
        change (Real.sqrt (n + 1) : ℂ) * f (n + 1) * (c * ψ.1 (n + 1)) =
          (RingHom.id ℂ c) * ((Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ.1 (n + 1))
        rw [RingHom.id_apply]
        ring }

/-- Unfolding domain identity for `fAnnihilationOp`. -/
theorem fAnnihilationOp_def (f : ℕ → ℂ) :
    (fAnnihilationOp f).domain.carrier =
      {ψ : BosonicFockSpace |
        Memℓp (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ (n + 1)) 2} := rfl

/-- Maximal-domain membership criterion for `fAnnihilationOp`. -/
@[simp, grind =]
theorem mem_fAnnihilationOp_domain_iff (f : ℕ → ℂ) (ψ : BosonicFockSpace) :
    ψ ∈ (fAnnihilationOp f).domain ↔
      Memℓp (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ (n + 1)) 2 := Iff.rfl

/-- Coordinate action of `fAnnihilationOp` on an element of its domain. -/
@[simp, grind =]
theorem fAnnihilationOp_apply_coe (f : ℕ → ℂ) (ψ : BosonicFockSpace)
    (hψ : ψ ∈ (fAnnihilationOp f).domain) (n : ℕ) :
    (fAnnihilationOp f ⟨ψ, hψ⟩) n = (Real.sqrt (n + 1) : ℂ) * f (n + 1) * ψ (n + 1) := rfl

/-- Every number ket $|n\rangle$ belongs to the domain of $\hat{a}_f$. -/
theorem fockKet_mem_fAnnihilationOp_domain (f : ℕ → ℂ) (n : ℕ) :
    fockKet n ∈ (fAnnihilationOp f).domain := by
  rw [mem_fAnnihilationOp_domain_iff]
  refine (memℓp_zero ?_).of_exponent_ge (by simp)
  refine (Set.finite_singleton (n - 1)).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, fockKet_apply] at hm
  by_cases hmn : m + 1 = n
  · cases n with
    | zero => omega
    | succ k => simp; omega
  · simp [hmn] at hm

/-- The $f$-annihilation operator annihilates the vacuum ket $|0\rangle$. -/
@[simp]
theorem fAnnihilationOp_fockKet_zero (f : ℕ → ℂ) :
    fAnnihilationOp f ⟨fockKet 0, fockKet_mem_fAnnihilationOp_domain f 0⟩ = 0 := by
  ext n
  simp

/-- Action $\hat{a}_f |n + 1\rangle = \sqrt{n + 1}\,f(n + 1)\,|n\rangle$ on excited number kets. -/
@[simp]
theorem fAnnihilationOp_fockKet_succ (f : ℕ → ℂ) (n : ℕ) :
    fAnnihilationOp f ⟨fockKet (n + 1), fockKet_mem_fAnnihilationOp_domain f (n + 1)⟩ =
      ((Real.sqrt (n + 1) : ℂ) * f (n + 1)) • fockKet n := by
  ext m
  simp only [fAnnihilationOp_apply_coe, fockKet_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    Nat.add_right_cancel_iff]
  split_ifs with h
  · subst h; simp
  · simp

/-- The domain of `fAnnihilationOp f` is dense in `BosonicFockSpace`. -/
theorem dense_fAnnihilationOp_domain (f : ℕ → ℂ) :
    Dense ((fAnnihilationOp f).domain : Set BosonicFockSpace) := by
  refine dense_span_fockKet.mono ?_
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (fockKet_mem_fAnnihilationOp_domain f))

/-- Explicit coordinate formula for the $k$-th power $\hat{a}_f^k$ on its maximal domain. -/
theorem pMapPow_fAnnihilationOp_apply_coe (f : ℕ → ℂ) (k : ℕ) (ψ : BosonicFockSpace)
    (hψ : ψ ∈ (pMapPow (fAnnihilationOp f) k).domain) (n : ℕ) :
    (pMapPow (fAnnihilationOp f) k ⟨ψ, hψ⟩) n =
      (∏ m ∈ Finset.range k, (Real.sqrt (n + m + 1) : ℂ) * f (n + m + 1)) * ψ (n + k) := by
  induction k generalizing n with
  | zero =>
    simp
  | succ k ih =>
    have hstep :
        (pMapPow (fAnnihilationOp f) (k + 1) ⟨ψ, hψ⟩) n =
          (fAnnihilationOp f ⟨pMapPow (fAnnihilationOp f) k ⟨ψ, hψ.1⟩, hψ.2⟩) n := rfl
    rw [hstep, fAnnihilationOp_apply_coe, ih hψ.1 (n + 1)]
    have hprod :
        (Real.sqrt ((n : ℝ) + 1) : ℂ) * f (n + 1) *
            (∏ m ∈ Finset.range k,
              (Real.sqrt ((n + 1 : ℕ) + (m : ℝ) + 1) : ℂ) * f (n + 1 + m + 1)) =
          ∏ m ∈ Finset.range (k + 1),
            (Real.sqrt ((n : ℝ) + (m : ℝ) + 1) : ℂ) * f (n + m + 1) := by
      have hr :
          (∏ m ∈ Finset.range (k + 1),
              (Real.sqrt ((n : ℝ) + (m : ℝ) + 1) : ℂ) * f (n + m + 1)) =
            (∏ m ∈ Finset.range k,
                (Real.sqrt ((n : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) : ℂ) * f (n + (m + 1) + 1)) *
              ((Real.sqrt ((n : ℝ) + ((0 : ℕ) : ℝ) + 1) : ℂ) * f (n + 0 + 1)) :=
        Finset.prod_range_succ'
          (fun m : ℕ ↦ (Real.sqrt ((n : ℝ) + (m : ℝ) + 1) : ℂ) * f (n + m + 1)) k
      rw [hr, mul_comm]
      simp only [Nat.cast_zero, add_zero]
      congr 1
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hnat : n + 1 + m + 1 = n + (m + 1) + 1 := by omega
      have hreal : ((n + 1 : ℕ) : ℝ) + (m : ℝ) + 1 = (n : ℝ) + ((m + 1 : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [hnat, hreal]
    have hidx : n + 1 + k = n + (k + 1) := by omega
    rw [← mul_assoc, hprod, hidx]

/-- Every number ket $|n\rangle$ belongs to the domain of $\hat{a}_f^k$ for all $k \in \mathbb{N}$.
-/
theorem fockKet_mem_pMapPow_fAnnihilationOp_domain (f : ℕ → ℂ) (k n : ℕ) :
    fockKet n ∈ (pMapPow (fAnnihilationOp f) k).domain := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [mem_pMapPow_succ_iff]
    refine ⟨fockKet_mem_fAnnihilationOp_domain f n, ?_⟩
    cases n with
    | zero =>
      rw [fAnnihilationOp_fockKet_zero]
      exact (pMapPow (fAnnihilationOp f) k).domain.zero_mem
    | succ m =>
      rw [fAnnihilationOp_fockKet_succ]
      exact (pMapPow (fAnnihilationOp f) k).domain.smul_mem _ (ih m)

/-- For $n < k$, the $k$-th power $\hat{a}_f^k$ annihilates $|n\rangle$. -/
theorem pMapPow_fAnnihilationOp_fockKet_of_lt (f : ℕ → ℂ) {k n : ℕ} (hnk : n < k) :
    pMapPow (fAnnihilationOp f) k
        ⟨fockKet n, fockKet_mem_pMapPow_fAnnihilationOp_domain f k n⟩ = 0 := by
  ext m
  rw [pMapPow_fAnnihilationOp_apply_coe]
  have hne : m + k ≠ n := by omega
  simp [fockKet_apply, hne]

/-- For $k \le n$, $\hat{a}_f^k |n\rangle$ shifts the number ket to $|n - k\rangle$ multiplied by
$\prod_{m=0}^{k-1} \sqrt{n - k + m + 1}\,f(n - k + m + 1)$. -/
theorem pMapPow_fAnnihilationOp_fockKet_of_le (f : ℕ → ℂ) {k n : ℕ} (hkn : k ≤ n) :
    pMapPow (fAnnihilationOp f) k
        ⟨fockKet n, fockKet_mem_pMapPow_fAnnihilationOp_domain f k n⟩ =
      (∏ m ∈ Finset.range k,
        (Real.sqrt ((n - k : ℕ) + (m : ℝ) + 1) : ℂ) * f (n - k + m + 1)) •
        fockKet (n - k) := by
  ext j
  rw [pMapPow_fAnnihilationOp_apply_coe]
  simp only [fockKet_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = n - k
  · subst hj
    have hjk : n - k + k = n := Nat.sub_add_cancel hkn
    simp [hjk]
  · have hjk : j + k ≠ n := by omega
    simp [hj, hjk]

/-- The $f$-deformed creation operator $\hat{a}_f^\dagger = \hat{a}^\dagger \bar{f}(\hat{n} + 1)$
on its maximal domain in `BosonicFockSpace`. -/
def fCreationOp (f : ℕ → ℂ) : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace where
  domain :=
    { carrier := {ψ : BosonicFockSpace | Memℓp (fun n : ℕ ↦
        if n = 0 then (0 : ℂ) else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * ψ (n - 1)) 2}
      zero_mem' := by
        refine (memℓp_zero ?_).of_exponent_ge (by simp)
        simp
      add_mem' := fun {ψ φ} hψ hφ ↦ by
        have h : Memℓp
            ((fun n : ℕ ↦
                if n = 0 then (0 : ℂ) else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * ψ (n - 1)) +
              (fun n : ℕ ↦
                if n = 0 then (0 : ℂ) else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * φ (n - 1)))
            2 := hψ.add hφ
        have heq :
            (fun n : ℕ ↦
                if n = 0 then (0 : ℂ)
                else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * (ψ + φ) (n - 1)) =
              (fun n : ℕ ↦
                if n = 0 then (0 : ℂ) else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * ψ (n - 1)) +
              (fun n : ℕ ↦
                if n = 0 then (0 : ℂ)
                else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * φ (n - 1)) := by
          funext n
          by_cases hn : n = 0
          · simp [hn]
          · simp [hn, mul_add]
        change Memℓp (fun n : ℕ ↦ if n = 0 then (0 : ℂ)
            else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * (ψ + φ) (n - 1)) 2
        rwa [heq]
      smul_mem' := fun c ψ hψ ↦ by
        have h : Memℓp
            (c • fun n : ℕ ↦ if n = 0 then (0 : ℂ)
              else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * ψ (n - 1)) 2 :=
          hψ.const_smul c
        have heq :
            (fun n : ℕ ↦
                if n = 0 then (0 : ℂ)
                else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * (c • ψ) (n - 1)) =
              c • fun n : ℕ ↦ if n = 0 then (0 : ℂ)
                else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * ψ (n - 1) := by
          funext n
          by_cases hn : n = 0
          · simp [hn]
          · simp only [hn, ↓reduceIte, Pi.smul_apply, smul_eq_mul, lp.coeFn_smul]
            ring
        change Memℓp (fun n : ℕ ↦ if n = 0 then (0 : ℂ)
            else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * (c • ψ) (n - 1)) 2
        rwa [heq] }
  toFun :=
    { toFun := fun ψ ↦
        ⟨fun n ↦ if n = 0 then 0 else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * ψ.1 (n - 1), ψ.2⟩
      map_add' := fun ψ φ ↦ by
        ext n
        by_cases hn : n = 0
        · subst hn
          change (0 : ℂ) = (0 : ℂ) + 0
          ring
        · simp only [lp.coeFn_add, Pi.add_apply, Submodule.coe_add, hn, ↓reduceIte]
          change (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * (ψ.1 (n - 1) + φ.1 (n - 1)) =
            (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * ψ.1 (n - 1) +
              (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * φ.1 (n - 1)
          ring
      map_smul' := fun c ψ ↦ by
        ext n
        by_cases hn : n = 0
        · simp [hn]
        · simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, Submodule.coe_smul,
            smul_eq_mul, hn, ↓reduceIte]
          ring }

/-- Unfolding domain identity for `fCreationOp`. -/
theorem fCreationOp_def (f : ℕ → ℂ) :
    (fCreationOp f).domain.carrier =
      {ψ : BosonicFockSpace | Memℓp (fun n : ℕ ↦
        if n = 0 then (0 : ℂ) else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * ψ (n - 1)) 2} := rfl

/-- Maximal-domain membership criterion for `fCreationOp`. -/
@[simp, grind =]
theorem mem_fCreationOp_domain_iff (f : ℕ → ℂ) (ψ : BosonicFockSpace) :
    ψ ∈ (fCreationOp f).domain ↔
      Memℓp (fun n : ℕ ↦
        if n = 0 then (0 : ℂ) else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * ψ (n - 1)) 2 :=
  Iff.rfl

/-- Coordinate action of `fCreationOp` on an element of its domain. -/
@[simp, grind =]
theorem fCreationOp_apply_coe (f : ℕ → ℂ) (ψ : BosonicFockSpace)
    (hψ : ψ ∈ (fCreationOp f).domain) (n : ℕ) :
    (fCreationOp f ⟨ψ, hψ⟩) n =
      if n = 0 then 0 else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * ψ (n - 1) := rfl

/-- Every number ket $|n\rangle$ belongs to the domain of $\hat{a}_f^\dagger$. -/
theorem fockKet_mem_fCreationOp_domain (f : ℕ → ℂ) (n : ℕ) :
    fockKet n ∈ (fCreationOp f).domain := by
  rw [mem_fCreationOp_domain_iff]
  refine (memℓp_zero ?_).of_exponent_ge (by simp)
  refine (Set.finite_singleton (n + 1)).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq] at hm
  by_cases hm0 : m = 0
  · simp [hm0] at hm
  · simp only [hm0, ↓reduceIte, fockKet_apply] at hm
    by_cases hmn : m - 1 = n
    · simp; omega
    · simp [hmn] at hm

/-- Action $\hat{a}_f^\dagger |n\rangle = \sqrt{n + 1}\,\overline{f(n + 1)}\,|n + 1\rangle$ on
number kets. -/
@[simp]
theorem fCreationOp_fockKet (f : ℕ → ℂ) (n : ℕ) :
    fCreationOp f ⟨fockKet n, fockKet_mem_fCreationOp_domain f n⟩ =
      ((Real.sqrt (n + 1) : ℂ) * starRingEnd ℂ (f (n + 1))) • fockKet (n + 1) := by
  ext m
  rw [fCreationOp_apply_coe]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, fockKet_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, Nat.add_right_cancel_iff, Nat.cast_add, Nat.cast_one]
    split_ifs with h
    · subst h; simp
    · simp

/-- Every number ket $|n\rangle$ belongs to the domain of $(\hat{a}_f^\dagger)^k$. -/
theorem fockKet_mem_pMapPow_fCreationOp_domain (f : ℕ → ℂ) (k n : ℕ) :
    fockKet n ∈ (pMapPow (fCreationOp f) k).domain := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [mem_pMapPow_succ_iff]
    refine ⟨fockKet_mem_fCreationOp_domain f n, ?_⟩
    rw [fCreationOp_fockKet]
    exact (pMapPow (fCreationOp f) k).domain.smul_mem _ (ih (n + 1))

/-- Iterated action $(\hat{a}_f^\dagger)^n |0\rangle = \sqrt{n!}\,\overline{f(n)!}\,|n\rangle$ on
the vacuum ket. -/
theorem pMapPow_fCreationOp_fockKet_zero (f : ℕ → ℂ) (n : ℕ) :
    pMapPow (fCreationOp f) n ⟨fockKet 0, fockKet_mem_pMapPow_fCreationOp_domain f n 0⟩ =
      ((Real.sqrt n.factorial : ℂ) * starRingEnd ℂ (deformedFactorial f n)) • fockKet n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem := fockKet_mem_pMapPow_fCreationOp_domain f (n + 1) 0
    change fCreationOp f ⟨pMapPow (fCreationOp f) n ⟨fockKet 0, hmem.1⟩, hmem.2⟩ = _
    have hsub : (⟨pMapPow (fCreationOp f) n ⟨fockKet 0, hmem.1⟩, hmem.2⟩ :
        (fCreationOp f).domain) =
        ((Real.sqrt n.factorial : ℂ) * starRingEnd ℂ (deformedFactorial f n)) •
          ⟨fockKet n, fockKet_mem_fCreationOp_domain f n⟩ := by
      ext m
      exact congrArg (fun v : BosonicFockSpace ↦ v m) ih
    rw [hsub, (fCreationOp f).map_smul, fCreationOp_fockKet, smul_smul]
    congr 1
    have hsqrt : Real.sqrt ((n + 1).factorial : ℝ) =
        Real.sqrt (n.factorial : ℝ) * Real.sqrt ((n : ℝ) + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.sqrt_mul (by positivity), mul_comm]
    rw [hsqrt, Complex.ofReal_mul, deformedFactorial_succ, map_mul]
    ring

/-- The operators $\hat{a}_f$ and $\hat{a}_f^\dagger$ are formal adjoints of one another. -/
theorem isFormalAdjoint_fAnnihilationOp_fCreationOp (f : ℕ → ℂ) :
    (fAnnihilationOp f).IsFormalAdjoint (fCreationOp f) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hs : Summable (fun m : ℕ ↦ ⟪x.1 m, (fCreationOp f y) m⟫_ℂ) :=
    lp.summable_inner x.1 (fCreationOp f y)
  rw [hs.tsum_eq_zero_add]
  have h0 : ⟪x.1 0, (fCreationOp f y) 0⟫_ℂ = 0 := by
    have hy : (fCreationOp f y) 0 = (fCreationOp f ⟨y.1, y.2⟩) 0 := rfl
    rw [hy, fCreationOp_apply_coe]
    simp
  rw [h0, zero_add]
  refine tsum_congr fun n ↦ ?_
  have hx : (fAnnihilationOp f x) n = (fAnnihilationOp f ⟨x.1, x.2⟩) n := rfl
  have hy : (fCreationOp f y) (n + 1) = (fCreationOp f ⟨y.1, y.2⟩) (n + 1) := rfl
  rw [hx, hy, fAnnihilationOp_apply_coe, fCreationOp_apply_coe]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal, Nat.cast_add, Nat.cast_one]
  ring

/-- The exact Hilbert-space adjoint of `fAnnihilationOp f` is `fCreationOp f`. -/
@[simp]
theorem adjoint_fAnnihilationOp (f : ℕ → ℂ) :
    (fAnnihilationOp f).adjoint = fCreationOp f := by
  have hdense := dense_fAnnihilationOp_domain f
  have hle : fCreationOp f ≤ (fAnnihilationOp f).adjoint :=
    (isFormalAdjoint_fAnnihilationOp_fCreationOp f).le_adjoint hdense
  refine (LinearPMap.eq_of_le_of_domain_eq hle ?_).symm
  refine le_antisymm hle.1 fun y hy ↦ ?_
  let w : BosonicFockSpace := (fAnnihilationOp f).adjoint ⟨y, hy⟩
  have hw_inner : ∀ x : (fAnnihilationOp f).domain, ⟪w, x.1⟫_ℂ = ⟪y, fAnnihilationOp f x⟫_ℂ :=
    fun x ↦ (fAnnihilationOp f).adjoint_isFormalAdjoint hdense ⟨y, hy⟩ x
  have hw_coord : ∀ n : ℕ,
      (if n = 0 then (0 : ℂ) else (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * y (n - 1)) = w n := by
    intro n
    cases n with
    | zero =>
      have h0 := hw_inner ⟨fockKet 0, fockKet_mem_fAnnihilationOp_domain f 0⟩
      rw [fAnnihilationOp_fockKet_zero, inner_zero_right, inner_fockKet_right] at h0
      have h0' := congrArg (starRingEnd ℂ) h0
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at h0'
      simpa using h0'.symm
    | succ m =>
      have hm := hw_inner ⟨fockKet (m + 1), fockKet_mem_fAnnihilationOp_domain f (m + 1)⟩
      rw [fAnnihilationOp_fockKet_succ, inner_smul_right, inner_fockKet_right,
        inner_fockKet_right] at hm
      have hm' := congrArg (starRingEnd ℂ) hm
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul,
        Complex.conj_ofReal] at hm'
      simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using hm'.symm
  rw [mem_fCreationOp_domain_iff]
  simpa only [hw_coord] using lp.memℓp w

/-- The $f$-deformed number operator $\hat{n}_f = \hat{a}_f^\dagger \hat{a}_f$. -/
def fNumberOp (f : ℕ → ℂ) : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
  pMapMul (fCreationOp f) (fAnnihilationOp f)

/-- Unfolding identity for `fNumberOp`. -/
theorem fNumberOp_def (f : ℕ → ℂ) :
    fNumberOp f = pMapMul (fCreationOp f) (fAnnihilationOp f) := rfl

private lemma fNumberOp_coord_eq (f : ℕ → ℂ) {ψ : BosonicFockSpace}
    (hψ : ψ ∈ (fAnnihilationOp f).domain) (n : ℕ) :
    (if n = 0 then (0 : ℂ) else
      (Real.sqrt n : ℂ) * starRingEnd ℂ (f n) * (fAnnihilationOp f ⟨ψ, hψ⟩) (n - 1)) =
    ((n : ℝ) * ‖f n‖ ^ 2 : ℂ) * ψ n := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, fAnnihilationOp_apply_coe,
      Nat.cast_add, Nat.cast_one]
    have hsq : (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) =
        (((m : ℝ) + 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    have hnorm : starRingEnd ℂ (f (m + 1)) * f (m + 1) = ((‖f (m + 1)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    calc
      (Real.sqrt ((m : ℝ) + 1) : ℂ) * starRingEnd ℂ (f (m + 1)) *
          ((Real.sqrt ((m : ℝ) + 1) : ℂ) * f (m + 1) * ψ (m + 1)) =
        ((Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ)) *
          (starRingEnd ℂ (f (m + 1)) * f (m + 1)) * ψ (m + 1) := by ring
      _ = ((((m : ℝ) + 1) * ‖f (m + 1)‖ ^ 2 : ℝ) : ℂ) * ψ (m + 1) := by
        rw [hsq, hnorm, Complex.ofReal_mul]
      _ = _ := by push_cast; rfl

private lemma summable_fNumberOp_bound (f : ℕ → ℂ) {ψ : BosonicFockSpace}
    (hnum : Memℓp (fun n : ℕ ↦ ((n : ℝ) * ‖f n‖ ^ 2 : ℂ) * ψ n) 2) :
    Summable (fun m : ℕ ↦
      ‖(Real.sqrt (m + 1) : ℂ) * f (m + 1) * ψ (m + 1)‖ ^ (2 : ENNReal).toReal) := by
  have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hs1 : Summable (fun m : ℕ ↦ ‖ψ (m + 1)‖ ^ 2) := by
    have h0 : Summable (fun i : ℕ ↦ ‖ψ i‖ ^ 2) := by
      simpa using (lp.memℓp ψ).summable hp2
    exact h0.comp_injective (add_left_injective 1)
  have hs2 : Summable (fun m : ℕ ↦
      (((m : ℝ) + 1) * ‖f (m + 1)‖ ^ 2) ^ 2 * ‖ψ (m + 1)‖ ^ 2) := by
    have h0 : Summable (fun i : ℕ ↦ (((i : ℝ) * ‖f i‖ ^ 2) ^ 2) * ‖ψ i‖ ^ 2) := by
      have hm := hnum.summable hp2
      convert hm using 1
      ext i
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow, norm_norm]
    have h1 := h0.comp_injective (add_left_injective 1)
    convert h1 using 1
    ext m
    simp [Nat.cast_add, Nat.cast_one]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hs1.add hs2)
  set t : ℝ := ((m : ℝ) + 1) * ‖f (m + 1)‖ ^ 2
  have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
  have hnorm_lhs :
      ‖(Real.sqrt (m + 1) : ℂ) * f (m + 1) * ψ (m + 1)‖ ^ (2 : ENNReal).toReal =
        t * ‖ψ (m + 1)‖ ^ 2 := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hm1]
    rfl
  have ht_le : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  rw [hnorm_lhs]
  calc
    t * ‖ψ (m + 1)‖ ^ 2 ≤ (1 + t ^ 2) * ‖ψ (m + 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ht_le (sq_nonneg _)
    _ = ‖ψ (m + 1)‖ ^ 2 + t ^ 2 * ‖ψ (m + 1)‖ ^ 2 := by ring

/-- Maximal-domain characterization of $\hat{n}_f = \hat{a}_f^\dagger \hat{a}_f$. -/
@[simp, grind =]
theorem mem_fNumberOp_domain_iff (f : ℕ → ℂ) (ψ : BosonicFockSpace) :
    ψ ∈ (fNumberOp f).domain ↔
      Memℓp (fun n : ℕ ↦ ((n : ℝ) * ‖f n‖ ^ 2 : ℂ) * ψ n) 2 := by
  rw [fNumberOp, mem_pMapMul_domain_iff]
  constructor
  · rintro ⟨hψ, hcr⟩
    rw [mem_fCreationOp_domain_iff] at hcr
    simpa only [fNumberOp_coord_eq f hψ] using hcr
  · intro hnum
    have hψ : ψ ∈ (fAnnihilationOp f).domain := by
      rw [mem_fAnnihilationOp_domain_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
      exact summable_fNumberOp_bound f hnum
    refine ⟨hψ, ?_⟩
    rw [mem_fCreationOp_domain_iff]
    simpa only [fNumberOp_coord_eq f hψ] using hnum

/-- Coordinate action of the $f$-number operator $\hat{n}_f$. -/
@[simp, grind =]
theorem fNumberOp_apply_coe (f : ℕ → ℂ) (ψ : BosonicFockSpace)
    (hψ : ψ ∈ (fNumberOp f).domain) (n : ℕ) :
    (fNumberOp f ⟨ψ, hψ⟩) n = ((n : ℝ) * ‖f n‖ ^ 2 : ℂ) * ψ n := by
  change (fCreationOp f ⟨fAnnihilationOp f ⟨ψ, hψ.1⟩, hψ.2⟩) n = _
  rw [fCreationOp_apply_coe]
  exact fNumberOp_coord_eq f hψ.1 n

/-- Every number ket $|n\rangle$ belongs to the domain of $\hat{n}_f$. -/
theorem fockKet_mem_fNumberOp_domain (f : ℕ → ℂ) (n : ℕ) :
    fockKet n ∈ (fNumberOp f).domain := by
  rw [mem_fNumberOp_domain_iff]
  refine (memℓp_zero ?_).of_exponent_ge (by simp)
  refine (Set.finite_singleton n).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, fockKet_apply] at hm
  by_cases hmn : m = n
  · exact hmn
  · simp [hmn] at hm

/-- Eigenvalue equation $\hat{n}_f |n\rangle = n |f(n)|^2 |n\rangle$ on the number basis. -/
@[simp]
theorem fNumberOp_fockKet (f : ℕ → ℂ) (n : ℕ) :
    fNumberOp f ⟨fockKet n, fockKet_mem_fNumberOp_domain f n⟩ =
      ((n : ℝ) * ‖f n‖ ^ 2 : ℂ) • fockKet n := by
  ext m
  simp only [fNumberOp_apply_coe, fockKet_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

/-- The nonlinear oscillator Hamiltonian $H_f = \omega \hat{a}_f^\dagger \hat{a}_f$. -/
def fHamiltonian (ω : ℝ) (f : ℕ → ℂ) : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
  (ω : ℂ) • fNumberOp f

/-- Unfolding identity for `fHamiltonian`. -/
theorem fHamiltonian_def (ω : ℝ) (f : ℕ → ℂ) :
    fHamiltonian ω f = (ω : ℂ) • fNumberOp f := rfl

/-- Domain characterization of `fHamiltonian`. -/
@[simp, grind =]
theorem mem_fHamiltonian_domain_iff (ω : ℝ) (f : ℕ → ℂ) (ψ : BosonicFockSpace) :
    ψ ∈ (fHamiltonian ω f).domain ↔ ψ ∈ (fNumberOp f).domain := Iff.rfl

/-- Coordinate action of the nonlinear Hamiltonian $H_f$. -/
@[simp, grind =]
theorem fHamiltonian_apply_coe (ω : ℝ) (f : ℕ → ℂ) (ψ : BosonicFockSpace)
    (hψ : ψ ∈ (fHamiltonian ω f).domain) (n : ℕ) :
    (fHamiltonian ω f ⟨ψ, hψ⟩) n = ((ω * (n : ℝ) * ‖f n‖ ^ 2 : ℝ) : ℂ) * ψ n := by
  change ((ω : ℂ) • fNumberOp f ⟨ψ, hψ⟩) n = _
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fNumberOp_apply_coe f ψ hψ n]
  push_cast
  ring

/-- Every number ket $|n\rangle$ belongs to the domain of $H_f$. -/
theorem fockKet_mem_fHamiltonian_domain (ω : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    fockKet n ∈ (fHamiltonian ω f).domain :=
  fockKet_mem_fNumberOp_domain f n

/-- Energy eigenvalue equation $H_f |n\rangle = (\omega n |f(n)|^2)\,|n\rangle$. -/
@[simp]
theorem fHamiltonian_fockKet (ω : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    fHamiltonian ω f ⟨fockKet n, fockKet_mem_fHamiltonian_domain ω f n⟩ =
      ((ω * (n : ℝ) * ‖f n‖ ^ 2 : ℝ) : ℂ) • fockKet n := by
  ext m
  simp only [fHamiltonian_apply_coe, fockKet_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

/-- The canonical bosonic annihilation operator $\hat{a} = \hat{a}_1$. -/
def canonicalAnnihilationOp : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
  fAnnihilationOp (fun _ ↦ 1)

/-- Unfolding identity for `canonicalAnnihilationOp`. -/
theorem canonicalAnnihilationOp_def :
    canonicalAnnihilationOp = fAnnihilationOp (fun _ ↦ 1) := rfl

/-- Maximal-domain membership criterion for `canonicalAnnihilationOp`. -/
@[simp, grind =]
theorem mem_canonicalAnnihilationOp_domain_iff (ψ : BosonicFockSpace) :
    ψ ∈ canonicalAnnihilationOp.domain ↔
      Memℓp (fun n : ℕ ↦ (Real.sqrt (n + 1) : ℂ) * ψ (n + 1)) 2 := by
  simp [canonicalAnnihilationOp]

/-- Coordinate action of `canonicalAnnihilationOp`. -/
@[simp, grind =]
theorem canonicalAnnihilationOp_apply_coe (ψ : BosonicFockSpace)
    (hψ : ψ ∈ canonicalAnnihilationOp.domain) (n : ℕ) :
    (canonicalAnnihilationOp ⟨ψ, hψ⟩) n = (Real.sqrt (n + 1) : ℂ) * ψ (n + 1) :=
  (fAnnihilationOp_apply_coe (fun _ ↦ 1) ψ hψ n).trans (by simp)

/-- Number kets belong to the domain of `canonicalAnnihilationOp`. -/
theorem fockKet_mem_canonicalAnnihilationOp_domain (n : ℕ) :
    fockKet n ∈ canonicalAnnihilationOp.domain :=
  fockKet_mem_fAnnihilationOp_domain (fun _ ↦ 1) n

/-- Action $\hat{a}|0\rangle = 0$ on the vacuum ket. -/
@[simp]
theorem canonicalAnnihilationOp_fockKet_zero :
    canonicalAnnihilationOp ⟨fockKet 0, fockKet_mem_canonicalAnnihilationOp_domain 0⟩ = 0 :=
  fAnnihilationOp_fockKet_zero (fun _ ↦ 1)

/-- Action $\hat{a}|n + 1\rangle = \sqrt{n + 1}\,|n\rangle$ on excited number kets. -/
@[simp]
theorem canonicalAnnihilationOp_fockKet_succ (n : ℕ) :
    canonicalAnnihilationOp
        ⟨fockKet (n + 1), fockKet_mem_canonicalAnnihilationOp_domain (n + 1)⟩ =
      (Real.sqrt (n + 1) : ℂ) • fockKet n :=
  (fAnnihilationOp_fockKet_succ (fun _ ↦ 1) n).trans (by simp)

/-- The canonical bosonic creation operator $\hat{a}^\dagger = \hat{a}_1^\dagger$. -/
def canonicalCreationOp : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
  fCreationOp (fun _ ↦ 1)

/-- Unfolding identity for `canonicalCreationOp`. -/
theorem canonicalCreationOp_def :
    canonicalCreationOp = fCreationOp (fun _ ↦ 1) := rfl

/-- Maximal-domain membership criterion for `canonicalCreationOp`. -/
@[simp, grind =]
theorem mem_canonicalCreationOp_domain_iff (ψ : BosonicFockSpace) :
    ψ ∈ canonicalCreationOp.domain ↔
      Memℓp (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (Real.sqrt n : ℂ) * ψ (n - 1)) 2 := by
  simp [canonicalCreationOp]

/-- Coordinate action of `canonicalCreationOp`. -/
@[simp, grind =]
theorem canonicalCreationOp_apply_coe (ψ : BosonicFockSpace)
    (hψ : ψ ∈ canonicalCreationOp.domain) (n : ℕ) :
    (canonicalCreationOp ⟨ψ, hψ⟩) n =
      if n = 0 then 0 else (Real.sqrt n : ℂ) * ψ (n - 1) :=
  (fCreationOp_apply_coe (fun _ ↦ 1) ψ hψ n).trans (by simp)

/-- Number kets belong to the domain of `canonicalCreationOp`. -/
theorem fockKet_mem_canonicalCreationOp_domain (n : ℕ) :
    fockKet n ∈ canonicalCreationOp.domain :=
  fockKet_mem_fCreationOp_domain (fun _ ↦ 1) n

/-- Action $\hat{a}^\dagger |n\rangle = \sqrt{n + 1}\,|n + 1\rangle$ on number kets. -/
@[simp]
theorem canonicalCreationOp_fockKet (n : ℕ) :
    canonicalCreationOp ⟨fockKet n, fockKet_mem_canonicalCreationOp_domain n⟩ =
      (Real.sqrt (n + 1) : ℂ) • fockKet (n + 1) :=
  (fCreationOp_fockKet (fun _ ↦ 1) n).trans (by simp)

/-- Exact Hilbert-space adjoint $\hat{a}^\dagger$ of the canonical annihilation operator $\hat{a}$.
-/
@[simp]
theorem adjoint_canonicalAnnihilationOp :
    canonicalAnnihilationOp.adjoint = canonicalCreationOp :=
  adjoint_fAnnihilationOp (fun _ ↦ 1)

/-- The canonical photon number operator $\hat{n} = \hat{a}^\dagger \hat{a}$. -/
def numberOp : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
  fNumberOp (fun _ ↦ 1)

/-- Unfolding identity for `numberOp`. -/
theorem numberOp_def : numberOp = fNumberOp (fun _ ↦ 1) := rfl

/-- Factorization $\hat{n} = \hat{a}^\dagger \hat{a}$ of the canonical number operator. -/
theorem numberOp_eq_pMapMul :
    numberOp = pMapMul canonicalCreationOp canonicalAnnihilationOp := rfl

/-- Maximal-domain membership criterion for `numberOp`. -/
@[simp, grind =]
theorem mem_numberOp_domain_iff (ψ : BosonicFockSpace) :
    ψ ∈ numberOp.domain ↔ Memℓp (fun n : ℕ ↦ (n : ℂ) * ψ n) 2 := by
  simp [numberOp]

/-- Coordinate action of `numberOp`. -/
@[simp, grind =]
theorem numberOp_apply_coe (ψ : BosonicFockSpace) (hψ : ψ ∈ numberOp.domain) (n : ℕ) :
    (numberOp ⟨ψ, hψ⟩) n = (n : ℂ) * ψ n :=
  (fNumberOp_apply_coe (fun _ ↦ 1) ψ hψ n).trans (by simp)

/-- Number kets belong to the domain of `numberOp`. -/
theorem fockKet_mem_numberOp_domain (n : ℕ) : fockKet n ∈ numberOp.domain :=
  fockKet_mem_fNumberOp_domain (fun _ ↦ 1) n

/-- Eigenvalue equation $\hat{n}|n\rangle = n|n\rangle$ for the canonical photon number operator. -/
@[simp]
theorem numberOp_fockKet (n : ℕ) :
    numberOp ⟨fockKet n, fockKet_mem_numberOp_domain n⟩ = (n : ℂ) • fockKet n :=
  (fNumberOp_fockKet (fun _ ↦ 1) n).trans (by simp)

end Papers.arxiv_1910_08180
end
