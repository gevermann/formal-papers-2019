module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bournez and Arnaud Durand, "Recursion
   Schemes, Discrete Differential Equations and Characterization of Polynomial Time Computations",
   lipics-mfcs-2019-23, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.23. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Primrec.List
public import Papers.lipics_mfcs_2019_23.Elementary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computability and Discrete ODEs (Theorem 19)

Formalizes Section 4 (Theorem 19) of Bournez & Durand (MFCS 2019):
- `OdeClassNoSub`, `odeClassNoSub_mono`, `not_totalRecursive_of_odeClassNoSub`: literal refutation
  when subtraction `-` is omitted from the basis `{0, π_i^p, s}`.
- `OdeClass`: repaired ODE closure over `{0, π_i^p, s, -}`.
- `computable_iff_odeClass_rfind`: equivalence between `Computable` (total recursive functions) and
  minimization over `OdeClass` (repaired Theorem 19 via Kleene normal form).
-/

public section

namespace Papers.lipics_mfcs_2019_23

/-! ### Literal Refutation of Theorem 19 Without Subtraction -/

/-- Literal basis `{0, π_i^p, s}` without `-` closed under composition and `ℕ`-valued discrete
ODEs (literal statement of Theorem 19). -/
inductive OdeClassNoSub : ∀ {p k : ℕ}, ((Fin p → ℕ) → (Fin k → ℕ)) → Prop
  | zero {p k : ℕ} : OdeClassNoSub (fun _ : Fin p → ℕ => (0 : Fin k → ℕ))
  | proj {p : ℕ} (i : Fin p) : OdeClassNoSub (fun y : Fin p → ℕ => fun _ : Fin 1 => y i)
  | succ : OdeClassNoSub (fun y : Fin 1 → ℕ => fun _ : Fin 1 => y 0 + 1)
  | vec {p k : ℕ} {f : Fin k → (Fin p → ℕ) → ℕ} :
      (∀ i, OdeClassNoSub (fun y (_ : Fin 1) => f i y)) → OdeClassNoSub (fun y i => f i y)
  | coord {p k : ℕ} {f : (Fin p → ℕ) → (Fin k → ℕ)} (i : Fin k) :
      OdeClassNoSub f → OdeClassNoSub (fun y (_ : Fin 1) => f y i)
  | comp {p m k : ℕ} {f : (Fin m → ℕ) → (Fin k → ℕ)} {g : Fin m → (Fin p → ℕ) → ℕ} :
      OdeClassNoSub f → (∀ j, OdeClassNoSub (fun y (_ : Fin 1) => g j y)) →
      OdeClassNoSub (fun y => f (fun j => g j y))
  | ode {p k : ℕ} {g : (Fin p → ℕ) → (Fin k → ℕ)}
      {h : (Fin (k + (p + 1)) → ℕ) → (Fin k → ℕ)} :
      OdeClassNoSub g → OdeClassNoSub h →
      OdeClassNoSub (fun y : Fin (p + 1) → ℕ =>
        Nat.rec (g (y ∘ Fin.succ))
          (fun t acc => acc + h (Fin.append acc (Fin.cons t (y ∘ Fin.succ)))) (y 0))

/-- Every function in `OdeClassNoSub` is coordinatewise monotone non-decreasing. -/
theorem odeClassNoSub_mono {p k : ℕ} {f : (Fin p → ℕ) → (Fin k → ℕ)}
    (hf : OdeClassNoSub f) {y₁ y₂ : Fin p → ℕ} (hy : ∀ j, y₁ j ≤ y₂ j) :
    ∀ i, f y₁ i ≤ f y₂ i := by
  induction hf with
  | zero => intro _; exact le_rfl
  | proj j => intro _; exact hy j
  | succ => intro _; exact Nat.add_le_add_right (hy 0) 1
  | vec _ ih => intro i; exact ih i hy 0
  | coord j _ ih => intro _; exact ih hy j
  | comp _ _ ihf ihg =>
    intro i
    exact ihf (fun j => ihg j hy 0) i
  | @ode p k g h _ _ ihg ihh =>
    intro i
    have hrec (t₁ t₂ : ℕ) (ht : t₁ ≤ t₂) :
        ∀ j,
          (Nat.rec (motive := fun _ => Fin k → ℕ) (g (y₁ ∘ Fin.succ))
            (fun t acc => acc + h (Fin.append acc (Fin.cons t (y₁ ∘ Fin.succ)))) t₁) j ≤
          (Nat.rec (motive := fun _ => Fin k → ℕ) (g (y₂ ∘ Fin.succ))
            (fun t acc => acc + h (Fin.append acc (Fin.cons t (y₂ ∘ Fin.succ)))) t₂) j := by
      induction t₂ generalizing t₁ with
      | zero =>
        obtain rfl : t₁ = 0 := Nat.le_zero.mp ht
        intro j
        exact ihg (fun q => hy q.succ) j
      | succ t₂ ih2 =>
        rcases Nat.eq_or_lt_of_le ht with rfl | hlt
        · intro j
          have ihPrev := ih2 t₂ le_rfl
          have harg : ∀ m : Fin (k + (p + 1)),
              Fin.append (Nat.rec (motive := fun _ => Fin k → ℕ) (g (y₁ ∘ Fin.succ))
                (fun t acc => acc + h (Fin.append acc (Fin.cons t (y₁ ∘ Fin.succ)))) t₂)
                (Fin.cons t₂ (y₁ ∘ Fin.succ)) m ≤
              Fin.append (Nat.rec (motive := fun _ => Fin k → ℕ) (g (y₂ ∘ Fin.succ))
                (fun t acc => acc + h (Fin.append acc (Fin.cons t (y₂ ∘ Fin.succ)))) t₂)
                (Fin.cons t₂ (y₂ ∘ Fin.succ)) m := by
            intro m
            refine Fin.addCases (fun a => by simpa only [Fin.append_left] using ihPrev a)
              (fun b => by
                simpa only [Fin.append_right] using Fin.cases le_rfl (fun c => hy c.succ) b) m
          have hStep := ihh harg j
          exact Nat.add_le_add (ihPrev j) hStep
        · intro j
          exact (ih2 t₁ (Nat.lt_succ_iff.mp hlt) j).trans (Nat.le_add_right _ _)
    exact hrec (y₁ 0) (y₂ 0) (hy 0) i

/-- Counterexample to the literal wording of Theorem 19 without subtraction `-`:
the computable total function `y ↦ y % 2` cannot be represented as `h₁(μ T, h₂(T, y) ≠ 0, y)`
for any `h₁, h₂ ∈ OdeClassNoSub`. -/
theorem not_totalRecursive_of_odeClassNoSub :
    let parity : (Fin 1 → ℕ) → ℕ := fun y => y 0 % 2
    Computable parity ∧
      ¬ ∃ (h₁ h₂ : (Fin 2 → ℕ) → (Fin 1 → ℕ)),
        OdeClassNoSub h₁ ∧ OdeClassNoSub h₂ ∧
          (∀ y : Fin 1 → ℕ, ∃ t : ℕ, h₂ (Fin.cons t y) 0 ≠ 0) ∧
          (∀ y : Fin 1 → ℕ,
            ∃ T : ℕ, h₂ (Fin.cons T y) 0 ≠ 0 ∧
              (∀ t < T, h₂ (Fin.cons t y) 0 = 0) ∧
              parity y = h₁ (Fin.cons T y) 0) := by
  refine ⟨?_, ?_⟩
  · have hmod : Computable (fun y : Fin 1 → ℕ => y 0 % 2) :=
      (Primrec.nat_mod.comp (Primrec.fin_app.comp Primrec.id (.const 0)) (.const 2)).to_comp
    exact hmod
  · rintro ⟨h₁, h₂, hh₁, hh₂, _, hspec⟩
    choose T hT_ne hT_min hT_eq using hspec
    have hT_anti : ∀ y₁ y₂ : ℕ, y₁ ≤ y₂ → T (fun _ => y₂) ≤ T (fun _ => y₁) := by
      intro y₁ y₂ hy
      by_contra hlt
      have hgt : T (fun _ => y₁) < T (fun _ => y₂) := Nat.lt_of_not_ge hlt
      have hzero := hT_min (fun _ => y₂) (T (fun _ => y₁)) hgt
      have hmono := odeClassNoSub_mono hh₂
        (y₁ := Fin.cons (T (fun _ => y₁)) (fun _ => y₁))
        (y₂ := Fin.cons (T (fun _ => y₁)) (fun _ => y₂))
        (fun j => Fin.cases le_rfl (fun _ => hy) j) 0
      rw [hzero] at hmono
      exact hT_ne (fun _ => y₁) (Nat.eq_zero_of_le_zero hmono)
    have hmin_exists : ∃ y₀ : ℕ, ∀ y : ℕ, T (fun _ => y₀) ≤ T (fun _ => y) :=
      WellFounded.has_min Nat.lt_wfRel.wf (Set.range fun y => T (fun _ => y)) ⟨_, 0, rfl⟩
        |> fun ⟨_, ⟨y₀, rfl⟩, hy₀⟩ => ⟨y₀, fun y => Nat.le_of_not_gt (hy₀ _ ⟨y, rfl⟩)⟩
    obtain ⟨y₀, hy₀⟩ := hmin_exists
    let y₁ := 2 * y₀ + 1
    let y₂ := 2 * y₀ + 2
    have hT1 : T (fun _ => y₁) = T (fun _ => y₀) :=
      le_antisymm (hT_anti y₀ y₁ (by omega)) (hy₀ y₁)
    have hT2 : T (fun _ => y₂) = T (fun _ => y₀) :=
      le_antisymm (hT_anti y₀ y₂ (by omega)) (hy₀ y₂)
    have hmono1 :
        h₁ (Fin.cons (T (fun _ => y₁)) (fun _ => y₁)) 0 ≤
          h₁ (Fin.cons (T (fun _ => y₂)) (fun _ => y₂)) 0 := by
      rw [hT1, hT2]
      exact odeClassNoSub_mono hh₁
        (fun j => Fin.cases le_rfl (fun k => by fin_cases k; simp only [Fin.cons_succ]; omega) j) 0
    have he1 := hT_eq (fun _ => y₁)
    have he2 := hT_eq (fun _ => y₂)
    dsimp only [y₁, y₂] at he1 he2 hmono1
    omega

/-! ### Repaired ODE Class with Subtraction -/

/-- Repaired ODE class adding subtraction `-` (and `ℤ`-valued derivatives `h`) to the basis.
The `ode` step takes `(g, h)` together with a nonnegativity guard along the trajectory
`0 ≤ f(x, y)` (matching `InDL.comp`), so `(acc i).toNat` is an exact `ℕ`-valued state coercion
with no negative clamping and `Δf(x, y) = h(f(x, y), x, y)` holds literally. -/
inductive OdeClass : ∀ {p k : ℕ}, ((Fin p → ℕ) → (Fin k → ℤ)) → Prop
  | zero {p k : ℕ} : OdeClass (fun _ : Fin p → ℕ => (0 : Fin k → ℤ))
  | proj {p : ℕ} (i : Fin p) : OdeClass (fun y : Fin p → ℕ => fun _ : Fin 1 => (y i : ℤ))
  | succ : OdeClass (fun y : Fin 1 → ℕ => fun _ : Fin 1 => (y 0 : ℤ) + 1)
  | sub : OdeClass (fun y : Fin 2 → ℕ => fun _ : Fin 1 => (y 0 : ℤ) - (y 1 : ℤ))
  | vec {p k : ℕ} {f : Fin k → (Fin p → ℕ) → ℤ} :
      (∀ i, OdeClass (fun y (_ : Fin 1) => f i y)) → OdeClass (fun y i => f i y)
  | coord {p k : ℕ} {f : (Fin p → ℕ) → (Fin k → ℤ)} (i : Fin k) :
      OdeClass f → OdeClass (fun y (_ : Fin 1) => f y i)
  | comp {p m k : ℕ} {f : (Fin m → ℕ) → (Fin k → ℤ)} {g : Fin m → (Fin p → ℕ) → ℕ} :
      OdeClass f → (∀ j, OdeClass (fun y (_ : Fin 1) => (g j y : ℤ))) →
      OdeClass (fun y => f (fun j => g j y))
  | ode {p k : ℕ} {g : (Fin p → ℕ) → (Fin k → ℤ)}
      {h : (Fin (k + (p + 1)) → ℕ) → (Fin k → ℤ)} :
      OdeClass g → OdeClass h →
      (∀ x y' i, 0 ≤ odeSol g
        (fun acc t y'' => h (Fin.append (fun j => (acc j).toNat) (Fin.cons t y''))) x y' i) →
      OdeClass (fun y : Fin (p + 1) → ℕ =>
        odeSol g (fun acc x y' => h (Fin.append (fun i => (acc i).toNat) (Fin.cons x y')))
          (y 0) (y ∘ Fin.succ))

private theorem odeClass_of_eq {p k : ℕ} {f g : (Fin p → ℕ) → (Fin k → ℤ)}
    (hf : OdeClass f) (h : ∀ y, f y = g y) : OdeClass g := by
  convert hf using 1
  funext y; exact (h y).symm

private theorem odeClass_comp1 {p k : ℕ} {f : (Fin 1 → ℕ) → (Fin k → ℤ)} {g : (Fin p → ℕ) → ℕ}
    (hf : OdeClass f) (hg : OdeClass (fun y (_ : Fin 1) => (g y : ℤ))) :
    OdeClass (fun y => f ![g y]) := by
  have h := OdeClass.comp hf (g := ![g]) (fun j => by fin_cases j; exact hg)
  refine odeClass_of_eq h fun y => ?_
  congr 1; funext j; fin_cases j; rfl

private theorem odeClass_comp2 {p k : ℕ} {f : (Fin 2 → ℕ) → (Fin k → ℤ)}
    {g₀ g₁ : (Fin p → ℕ) → ℕ} (hf : OdeClass f)
    (hg₀ : OdeClass (fun y (_ : Fin 1) => (g₀ y : ℤ)))
    (hg₁ : OdeClass (fun y (_ : Fin 1) => (g₁ y : ℤ))) :
    OdeClass (fun y => f ![g₀ y, g₁ y]) := by
  have h := OdeClass.comp hf (g := ![g₀, g₁])
    (fun j => by fin_cases j <;> [exact hg₀; exact hg₁])
  refine odeClass_of_eq h fun y => ?_
  congr 1; funext j; fin_cases j <;> rfl

private theorem odeClass_const {p : ℕ} (c : ℕ) :
    OdeClass (fun _ : Fin p → ℕ => fun _ : Fin 1 => (c : ℤ)) := by
  induction c with
  | zero => exact OdeClass.zero
  | succ c ih =>
    refine odeClass_of_eq (odeClass_comp1 OdeClass.succ ih) fun _ => ?_
    ext i; fin_cases i; simp [Nat.cast_succ]

private theorem odeClass_ode_nat {p : ℕ} {g : (Fin p → ℕ) → (Fin 1 → ℤ)}
    {h : (Fin (1 + (p + 1)) → ℕ) → (Fin 1 → ℤ)} (hg : OdeClass g) (hh : OdeClass h)
    (fNat : ℕ → (Fin p → ℕ) → ℕ)
    (hf : ∀ x y', odeSol g
      (fun acc t y'' => h (Fin.append (fun j => (acc j).toNat) (Fin.cons t y''))) x y' 0 =
      (fNat x y' : ℤ)) :
    OdeClass (fun y : Fin (p + 1) → ℕ => fun _ : Fin 1 => (fNat (y 0) (y ∘ Fin.succ) : ℤ)) := by
  have hode := OdeClass.ode hg hh fun x y' i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hf x y']
    exact Int.natCast_nonneg _
  refine odeClass_of_eq hode fun y => ?_
  ext i; fin_cases i
  exact hf (y 0) (y ∘ Fin.succ)

private theorem odeClass_add :
    OdeClass (fun y : Fin 2 → ℕ => fun _ : Fin 1 => ((y 0 + y 1 : ℕ) : ℤ)) := by
  have h1 : OdeClass (fun _ : Fin 3 → ℕ => fun _ : Fin 1 => (1 : ℤ)) := odeClass_const 1
  have hcons (x : ℕ) (y' : Fin 1 → ℕ) :
      odeSol (fun y'' : Fin 1 → ℕ => fun _ : Fin 1 => (y'' 0 : ℤ))
        (fun _ _ _ _ => (1 : ℤ)) x y' 0 = ((x + y' 0 : ℕ) : ℤ) := by
    induction x with
    | zero => simp
    | succ x ih =>
      simp only [odeSol_succ, Pi.add_apply, ih]
      push_cast; ring
  exact odeClass_ode_nat (OdeClass.proj 0) h1 (fun x y' => x + y' 0) hcons

private theorem odeClass_add' {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : OdeClass (fun y (_ : Fin 1) => (f y : ℤ)))
    (hg : OdeClass (fun y (_ : Fin 1) => (g y : ℤ))) :
    OdeClass (fun y (_ : Fin 1) => ((f y + g y : ℕ) : ℤ)) :=
  odeClass_comp2 odeClass_add hf hg

private theorem odeClass_mul :
    OdeClass (fun y : Fin 2 → ℕ => fun _ : Fin 1 => ((y 0 * y 1 : ℕ) : ℤ)) := by
  have hb : OdeClass (fun v : Fin 3 → ℕ => fun _ : Fin 1 => (v 2 : ℤ)) :=
    OdeClass.proj (p := 3) 2
  have hcons (x : ℕ) (y' : Fin 1 → ℕ) :
      odeSol (fun _ : Fin 1 → ℕ => (0 : Fin 1 → ℤ))
        (fun acc t y'' _ =>
          ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y'') : Fin 3 → ℕ) 2 : ℤ))
        x y' 0 = ((x * y' 0 : ℕ) : ℤ) := by
    induction x with
    | zero => simp
    | succ x ih =>
      simp only [odeSol_succ, Pi.add_apply, ih]
      have h2 (acc : Fin 1 → ℕ) :
          (Fin.append acc (Fin.cons x y') : Fin 3 → ℕ) 2 = y' 0 := rfl
      rw [h2]
      push_cast; ring
  exact odeClass_ode_nat (OdeClass.zero (p := 1) (k := 1)) hb (fun x y' => x * y' 0) hcons

private theorem odeClass_mul' {p : ℕ} {f g : (Fin p → ℕ) → ℕ}
    (hf : OdeClass (fun y (_ : Fin 1) => (f y : ℤ)))
    (hg : OdeClass (fun y (_ : Fin 1) => (g y : ℤ))) :
    OdeClass (fun y (_ : Fin 1) => ((f y * g y : ℕ) : ℤ)) :=
  odeClass_comp2 odeClass_mul hf hg

private theorem odeClass_pred :
    OdeClass (fun y : Fin 1 → ℕ => fun _ : Fin 1 => ((y 0 - 1 : ℕ) : ℤ)) := by
  have hh := odeClass_comp2 OdeClass.sub (OdeClass.proj (p := 2) 1) (OdeClass.proj (p := 2) 0)
  have hcons (x : ℕ) (y' : Fin 0 → ℕ) :
      odeSol (fun _ : Fin 0 → ℕ => (0 : Fin 1 → ℤ))
        (fun acc t y'' => fun _ : Fin 1 =>
          ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y'') : Fin 2 → ℕ) 1 : ℤ) -
          ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y'') : Fin 2 → ℕ) 0 : ℤ))
        x y' 0 = ((x - 1 : ℕ) : ℤ) := by
    induction x with
    | zero => simp
    | succ x ih =>
      simp only [odeSol_succ, Pi.add_apply]
      have hacc : (fun j : Fin 1 =>
          (odeSol (fun _ : Fin 0 → ℕ => (0 : Fin 1 → ℤ))
            (fun acc t y'' => fun _ : Fin 1 =>
              ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y'') : Fin 2 → ℕ) 1 : ℤ) -
              ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y'') : Fin 2 → ℕ) 0 : ℤ))
            x y' j).toNat) = fun _ => x - 1 := by
        funext j; obtain rfl : j = 0 := Subsingleton.elim j 0; rw [ih, Int.toNat_natCast]
      rw [ih, hacc]
      have h1 : (Fin.append (fun _ : Fin 1 => x - 1) (Fin.cons x y') : Fin 2 → ℕ) 1 = x := rfl
      have h0 : (Fin.append (fun _ : Fin 1 => x - 1) (Fin.cons x y') :
          Fin 2 → ℕ) 0 = x - 1 := rfl
      rw [h1, h0]
      omega
  refine odeClass_ode_nat (OdeClass.zero (p := 0) (k := 1)) hh (fun x _ => x - 1) fun x y' => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hcons x y'

private theorem odeClass_subNat :
    OdeClass (fun y : Fin 2 → ℕ => fun _ : Fin 1 => ((y 0 - y 1 : ℕ) : ℤ)) := by
  have hh := odeClass_comp2 OdeClass.sub
    (odeClass_comp1 odeClass_pred (OdeClass.proj (p := 3) 0))
    (OdeClass.proj (p := 3) 0)
  have hcons (n m : ℕ) : odeSol (fun y' : Fin 1 → ℕ => fun _ : Fin 1 => (y' 0 : ℤ))
      (fun acc t y' => fun _ : Fin 1 =>
        ((((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 0 - 1 : ℕ) : ℤ)) -
        ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 0 : ℤ))
      n (fun _ => m) 0 = ((m - n : ℕ) : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [odeSol_succ, Pi.add_apply]
      have hacc : (fun j : Fin 1 =>
          (odeSol (fun y' : Fin 1 → ℕ => fun _ : Fin 1 => (y' 0 : ℤ))
            (fun acc t y' => fun _ : Fin 1 =>
              ((((Fin.append (fun j => (acc j).toNat)
                (Fin.cons t y') : Fin 3 → ℕ) 0 - 1 : ℕ) : ℤ)) -
              ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 0 : ℤ))
            n (fun _ => m) j).toNat) = fun _ => m - n := by
        funext j; obtain rfl : j = 0 := Subsingleton.elim j 0; rw [ih, Int.toNat_natCast]
      rw [ih, hacc]
      have h0 : (Fin.append (fun _ : Fin 1 => m - n)
          (Fin.cons n (fun _ : Fin 1 => m)) : Fin 3 → ℕ) 0 = m - n := rfl
      rw [h0]
      omega
  have hode := odeClass_ode_nat (OdeClass.proj (p := 1) 0) hh (fun x y' => y' 0 - x)
    fun x y' => by
      have hy' : y' = fun _ => y' 0 := funext fun j => by fin_cases j; rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hy', hcons x (y' 0)]
  exact odeClass_comp2 hode (OdeClass.proj (p := 2) 1) (OdeClass.proj (p := 2) 0)

/-- Every Kalmár elementary function lies in `OdeClass` (embedded as `ℕ ↪ ℤ`). -/
theorem isElementary_to_odeClass {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : IsElementary f) :
    OdeClass (fun y (_ : Fin 1) => (f y : ℤ)) := by
  induction hf with
  | zero => exact OdeClass.zero
  | proj i => exact OdeClass.proj i
  | succ => exact OdeClass.succ
  | add => exact odeClass_add
  | sub => exact odeClass_subNat
  | @comp p m f g _ _ ihf ihg => exact OdeClass.comp ihf ihg
  | @boundedSum p g _ ih =>
    have hg' : OdeClass (fun v : Fin (1 + (p + 1)) → ℕ =>
        fun _ : Fin 1 => (g (v ∘ Fin.natAdd 1) : ℤ)) :=
      OdeClass.comp ih (fun j => OdeClass.proj (Fin.natAdd 1 j))
    have hsol (x : ℕ) (y' : Fin p → ℕ) : odeSol (fun _ : Fin p → ℕ => (0 : Fin 1 → ℤ))
        (fun acc t y'' => fun _ : Fin 1 =>
          (g (Fin.append (fun j => (acc j).toNat) (Fin.cons t y'') ∘ Fin.natAdd 1) : ℤ))
        x y' 0 =
        ((∑ u ∈ Finset.range x, g (Fin.cons u y') : ℕ) : ℤ) := by
      induction x with
      | zero => simp
      | succ x ihx =>
        simp only [odeSol_succ, Pi.add_apply, ihx, Finset.sum_range_succ, Nat.cast_add]
        have htail (acc' : Fin 1 → ℕ) :
            Fin.append acc' (Fin.cons x y') ∘ Fin.natAdd 1 = Fin.cons x y' := by
          funext j; simp
        rw [htail]
    exact odeClass_ode_nat (OdeClass.zero (p := p) (k := 1)) hg'
      (fun x y' => ∑ u ∈ Finset.range x, g (Fin.cons u y')) hsol
  | @boundedProd p g _ ih =>
    have hg' : OdeClass (fun v : Fin (1 + (p + 1)) → ℕ =>
        fun _ : Fin 1 => (g (v ∘ Fin.natAdd 1) : ℤ)) :=
      OdeClass.comp ih (fun j => OdeClass.proj (Fin.natAdd 1 j))
    have hmul : OdeClass (fun v : Fin (1 + (p + 1)) → ℕ =>
        fun _ : Fin 1 => ((v 0 * g (v ∘ Fin.natAdd 1) : ℕ) : ℤ)) :=
      odeClass_mul' (OdeClass.proj 0) hg'
    have hsub : OdeClass (fun v : Fin (1 + (p + 1)) → ℕ =>
        fun _ : Fin 1 => ((v 0 * g (v ∘ Fin.natAdd 1) : ℕ) : ℤ) - (v 0 : ℤ)) :=
      odeClass_comp2 OdeClass.sub hmul (OdeClass.proj 0)
    have hsol (x : ℕ) (y' : Fin p → ℕ) :
        odeSol (fun _ : Fin p → ℕ => fun _ : Fin 1 => ((1 : ℕ) : ℤ))
          (fun acc t y'' => fun _ : Fin 1 =>
            ((((Fin.append (fun j => (acc j).toNat)
                (Fin.cons t y'') : Fin (1 + (p + 1)) → ℕ) 0 *
              g (Fin.append (fun j => (acc j).toNat) (Fin.cons t y'') ∘ Fin.natAdd 1) : ℕ) : ℤ) -
              ((Fin.append (fun j => (acc j).toNat)
                (Fin.cons t y'') : Fin (1 + (p + 1)) → ℕ) 0 : ℤ)))
          x y' 0 =
          ((∏ u ∈ Finset.range x, g (Fin.cons u y') : ℕ) : ℤ) := by
      induction x with
      | zero => simp
      | succ x ihx =>
        simp only [odeSol_succ, Pi.add_apply]
        have hacc : (fun j : Fin 1 =>
            (odeSol (fun _ : Fin p → ℕ => fun _ : Fin 1 => ((1 : ℕ) : ℤ))
              (fun acc t y'' => fun _ : Fin 1 =>
                ((((Fin.append (fun j => (acc j).toNat)
                    (Fin.cons t y'') : Fin (1 + (p + 1)) → ℕ) 0 *
                  g (Fin.append (fun j => (acc j).toNat)
                    (Fin.cons t y'') ∘ Fin.natAdd 1) : ℕ) : ℤ) -
                  ((Fin.append (fun j => (acc j).toNat)
                    (Fin.cons t y'') : Fin (1 + (p + 1)) → ℕ) 0 : ℤ)))
              x y' j).toNat) =
            fun _ => ∏ u ∈ Finset.range x, g (Fin.cons u y') := by
          funext j; obtain rfl : j = 0 := Subsingleton.elim j 0; rw [ihx, Int.toNat_natCast]
        rw [ihx, hacc]
        have h0 : (Fin.append (fun _ : Fin 1 =>
              ∏ u ∈ Finset.range x, g (Fin.cons u y'))
            (Fin.cons x y') : Fin (1 + (p + 1)) → ℕ) 0 =
            ∏ u ∈ Finset.range x, g (Fin.cons u y') := rfl
        have htail : Fin.append (fun _ : Fin 1 =>
              ∏ u ∈ Finset.range x, g (Fin.cons u y'))
            (Fin.cons x y') ∘ Fin.natAdd 1 = Fin.cons x y' := by
          funext j; simp
        rw [h0, htail, Finset.prod_range_succ, Nat.cast_mul]
        ring
    exact odeClass_ode_nat (odeClass_const 1) hsub
      (fun x y' => ∏ u ∈ Finset.range x, g (Fin.cons u y')) hsol

private theorem odeClass_prec {f g : ℕ → ℕ}
    (hf : OdeClass (fun y : Fin 1 → ℕ => fun _ : Fin 1 => (f (y 0) : ℤ)))
    (hg : OdeClass (fun y : Fin 1 → ℕ => fun _ : Fin 1 => (g (y 0) : ℤ))) :
    OdeClass (fun y : Fin 2 → ℕ => fun _ : Fin 1 =>
      (((y 1).rec (f (y 0)) fun k ih => g (Nat.pair (y 0) (Nat.pair k ih)) : ℕ) : ℤ)) := by
  have hpair := isElementary_to_odeClass isElementary_natPair
  have hp2 : OdeClass (fun v : Fin 3 → ℕ => fun _ : Fin 1 =>
      (Nat.pair (v 2) (Nat.pair (v 1) (v 0)) : ℤ)) := by
    have hky := odeClass_comp2 hpair (OdeClass.proj (p := 3) 1) (OdeClass.proj (p := 3) 0)
    exact odeClass_comp2 hpair (OdeClass.proj (p := 3) 2) hky
  have hg' := odeClass_comp1 hg hp2
  have hsub := odeClass_comp2 OdeClass.sub hg' (OdeClass.proj (p := 3) 0)
  have hcons (x a : ℕ) :
      odeSol (fun y' : Fin 1 → ℕ => fun _ : Fin 1 => (f (y' 0) : ℤ))
        (fun acc t y' => fun _ : Fin 1 =>
          (g (Nat.pair ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 2)
            (Nat.pair ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 1)
              ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 0))) : ℤ) -
          ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 0 : ℤ))
        x (fun _ => a) 0 =
        ((x.rec (f a) fun k ih => g (Nat.pair a (Nat.pair k ih)) : ℕ) : ℤ) := by
    induction x with
    | zero => simp
    | succ x ih =>
      simp only [odeSol_succ, Pi.add_apply]
      have hacc : (fun j : Fin 1 =>
          (odeSol (fun y' : Fin 1 → ℕ => fun _ : Fin 1 => (f (y' 0) : ℤ))
            (fun acc t y' => fun _ : Fin 1 =>
              (g (Nat.pair ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 2)
                (Nat.pair ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 1)
                  ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 0))) : ℤ) -
              ((Fin.append (fun j => (acc j).toNat) (Fin.cons t y') : Fin 3 → ℕ) 0 : ℤ))
            x (fun _ => a) j).toNat) =
          fun _ => x.rec (f a) fun k ih => g (Nat.pair a (Nat.pair k ih)) := by
        funext j; obtain rfl : j = 0 := Subsingleton.elim j 0; rw [ih, Int.toNat_natCast]
      rw [ih, hacc]
      have h0 : (Fin.append (fun _ : Fin 1 => x.rec (f a) fun k ih =>
            g (Nat.pair a (Nat.pair k ih))) (Fin.cons x (fun _ : Fin 1 => a)) : Fin 3 → ℕ) 0 =
          x.rec (f a) fun k ih => g (Nat.pair a (Nat.pair k ih)) := rfl
      have h1 : (Fin.append (fun _ : Fin 1 => x.rec (f a) fun k ih =>
            g (Nat.pair a (Nat.pair k ih))) (Fin.cons x (fun _ : Fin 1 => a)) : Fin 3 → ℕ) 1 =
          x := rfl
      have h2 : (Fin.append (fun _ : Fin 1 => x.rec (f a) fun k ih =>
            g (Nat.pair a (Nat.pair k ih))) (Fin.cons x (fun _ : Fin 1 => a)) : Fin 3 → ℕ) 2 =
          a := rfl
      rw [h0, h1, h2]
      ring
  have hode := odeClass_ode_nat hf hsub
    (fun x y' => x.rec (f (y' 0)) fun k ih => g (Nat.pair (y' 0) (Nat.pair k ih)))
    fun x y' => by
      have hy' : y' = fun _ => y' 0 := funext fun j => by fin_cases j; rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hy', hcons x (y' 0)]
  exact odeClass_comp2 hode (OdeClass.proj (p := 2) 1) (OdeClass.proj (p := 2) 0)

/-- Every primitive recursive function `f : ℕ → ℕ` belongs to `OdeClass`. -/
theorem natPrimrec_to_odeClass {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    OdeClass (fun y : Fin 1 → ℕ => fun _ : Fin 1 => (f (y 0) : ℤ)) := by
  induction hf with
  | zero => exact OdeClass.zero
  | succ => exact OdeClass.succ
  | left => exact isElementary_to_odeClass isElementary_unpair_fst
  | right => exact isElementary_to_odeClass isElementary_unpair_snd
  | pair _ _ ihf ihg =>
    exact odeClass_comp2 (isElementary_to_odeClass isElementary_natPair) ihf ihg
  | comp _ _ ihf ihg => exact odeClass_comp1 ihf ihg
  | prec _ _ ihf ihg =>
    have hrec := odeClass_prec ihf ihg
    have hl := isElementary_to_odeClass isElementary_unpair_fst
    have hr := isElementary_to_odeClass isElementary_unpair_snd
    exact odeClass_comp2 hrec hl hr

/-! ### Multi-Arity Vector Encoding -/

/-- Cantor-pairing encoding of a tuple `Fin p → ℕ` into a single `ℕ`. -/
@[expose] def encodeVec : ∀ {p : ℕ}, (Fin p → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, y => Nat.pair (y 0) (encodeVec (y ∘ Fin.succ))

/-- Decoding of `ℕ` back into `Fin p → ℕ`. -/
@[expose] def decodeVec : ∀ {p : ℕ}, ℕ → (Fin p → ℕ)
  | 0, _ => Fin.elim0
  | _ + 1, n => Fin.cons (Nat.unpair n).1 (decodeVec (Nat.unpair n).2)

@[simp]
theorem decodeVec_encodeVec {p : ℕ} (y : Fin p → ℕ) : decodeVec (encodeVec y) = y := by
  induction p with
  | zero => ext i; exact Fin.elim0 i
  | succ p ih =>
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [encodeVec, decodeVec, Nat.unpair_pair]
    · simp only [encodeVec, decodeVec, Nat.unpair_pair, Fin.cons_succ]
      exact congrFun (ih (y ∘ Fin.succ)) j

private theorem primrec_finFn {α σ : Type*} [Primcodable α] [Primcodable σ] {n : ℕ}
    {f : α → Fin n → σ} (hf : ∀ i : Fin n, Primrec (fun a => f a i)) : Primrec f :=
  Primrec.fin_curry.2 ((Primrec.fin_curry₁.2 hf).comp₂ Primrec₂.right Primrec₂.left)

private theorem primrec_encodeVec (p : ℕ) : Primrec (encodeVec (p := p)) := by
  induction p with
  | zero => exact Primrec.const 0
  | succ p ih =>
    have h0 : Primrec (fun y : Fin (p + 1) → ℕ => y 0) :=
      Primrec.fin_app.comp Primrec.id (.const 0)
    have htail : Primrec (fun y : Fin (p + 1) → ℕ => encodeVec (y ∘ Fin.succ)) :=
      ih.comp (primrec_finFn fun j => Primrec.fin_app.comp Primrec.id (.const j.succ))
    exact Primrec₂.natPair.comp h0 htail

private theorem primrec_decodeVec (p : ℕ) : Primrec (decodeVec (p := p)) := by
  induction p with
  | zero => exact Primrec.const Fin.elim0
  | succ p ih =>
    refine primrec_finFn fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (Primrec.fst.comp Primrec.unpair).of_eq fun n => by simp [decodeVec]
    · exact (Primrec.fin_app.comp (ih.comp (Primrec.snd.comp Primrec.unpair)) (.const j)).of_eq
        fun n => by simp [decodeVec]

private theorem odeClass_encodeVec (p : ℕ) :
    OdeClass (fun y : Fin p → ℕ => fun _ : Fin 1 => (encodeVec y : ℤ)) := by
  induction p with
  | zero => exact OdeClass.zero
  | succ p ih =>
    have hpair := isElementary_to_odeClass isElementary_natPair
    have htail : OdeClass (fun y : Fin (p + 1) → ℕ =>
        fun _ : Fin 1 => (encodeVec (y ∘ Fin.succ) : ℤ)) :=
      OdeClass.comp ih (fun j => OdeClass.proj j.succ)
    exact odeClass_comp2 hpair (OdeClass.proj 0) htail

/-! ### Backward Direction: `OdeClass` is Primitive Recursive (hence Computable) -/

private def encZAddFn (a b : ℕ) : ℕ :=
  let sa := a % 2; let sb := b % 2; let ma := a / 2; let mb := b / 2
  if sa = 0 then
    if sb = 0 then 2 * (ma + mb)
    else if mb ≤ ma then 2 * (ma - mb) else 2 * (mb - ma) + 1
  else
    if sb = 0 then if ma ≤ mb then 2 * (mb - ma) else 2 * (ma - mb) + 1
    else if ma + mb = 0 then 0 else 2 * (ma + mb) + 1

private theorem encZAddFn_eq (a b : ℕ) : encZAddFn a b = encZ (decZ a + decZ b) := by
  have hdec (n : ℕ) :
      decZ n = if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ) := by
    rw [decZ_eq]; split_ifs <;> omega
  unfold encZAddFn; rw [encZ_eq]
  rw [hdec a, hdec b]
  set m := a / 2; set n := b / 2
  by_cases hsa : a % 2 = 0 <;> by_cases hsb : b % 2 = 0 <;> simp only [hsa, hsb, ↓reduceIte]
  · simp only [show 0 ≤ (m : ℤ) + (n : ℤ) by omega, ↓reduceIte]; omega
  · by_cases hle : n ≤ m
    · simp only [hle, ↓reduceIte, show 0 ≤ (m : ℤ) + -(n : ℤ) by omega]; omega
    · simp only [hle, ↓reduceIte, show ¬ 0 ≤ (m : ℤ) + -(n : ℤ) by omega]; omega
  · by_cases hle : m ≤ n
    · simp only [hle, ↓reduceIte, show 0 ≤ -(m : ℤ) + (n : ℤ) by omega]; omega
    · simp only [hle, ↓reduceIte, show ¬ 0 ≤ -(m : ℤ) + (n : ℤ) by omega]; omega
  · by_cases h0 : m + n = 0
    · simp only [h0, ↓reduceIte]
      have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      simp [hm0, hn0]
    · simp only [h0, ↓reduceIte, show ¬ 0 ≤ -(m : ℤ) + -(n : ℤ) by omega]; omega

private theorem primrec_encZAddFn : Primrec₂ encZAddFn := by
  have hsa : Primrec (fun x : ℕ × ℕ => x.1 % 2) := Primrec.nat_mod.comp Primrec.fst (.const 2)
  have hsb : Primrec (fun x : ℕ × ℕ => x.2 % 2) := Primrec.nat_mod.comp Primrec.snd (.const 2)
  have hma : Primrec (fun x : ℕ × ℕ => x.1 / 2) := Primrec.nat_div.comp Primrec.fst (.const 2)
  have hmb : Primrec (fun x : ℕ × ℕ => x.2 / 2) := Primrec.nat_div.comp Primrec.snd (.const 2)
  have hp1 : Primrec (fun x : ℕ × ℕ => 2 * (x.1 / 2 + x.2 / 2)) :=
    Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp hma hmb)
  have hp2 : Primrec (fun x : ℕ × ℕ =>
      if x.2 / 2 ≤ x.1 / 2 then 2 * (x.1 / 2 - x.2 / 2) else 2 * (x.2 / 2 - x.1 / 2) + 1) :=
    Primrec.ite (Primrec.nat_le.comp hmb hma)
      (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hma hmb))
      (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hmb hma)))
  have hp3 : Primrec (fun x : ℕ × ℕ =>
      if x.1 / 2 ≤ x.2 / 2 then 2 * (x.2 / 2 - x.1 / 2) else 2 * (x.1 / 2 - x.2 / 2) + 1) :=
    Primrec.ite (Primrec.nat_le.comp hma hmb)
      (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hmb hma))
      (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hma hmb)))
  have hp4 : Primrec (fun x : ℕ × ℕ =>
      if x.1 / 2 + x.2 / 2 = 0 then 0 else 2 * (x.1 / 2 + x.2 / 2) + 1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_add.comp hma hmb) (.const 0))
      (.const 0)
      (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp hma hmb)))
  exact Primrec.ite (Primrec.eq.comp hsa (.const 0))
    (Primrec.ite (Primrec.eq.comp hsb (.const 0)) hp1 hp2)
    (Primrec.ite (Primrec.eq.comp hsb (.const 0)) hp3 hp4)

private def encZToNat (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 0

private theorem encZToNat_encZ (z : ℤ) : encZToNat (encZ z) = z.toNat := by
  unfold encZToNat; rw [encZ_eq]
  by_cases hz : 0 ≤ z
  · simp [hz]
    omega
  · simp [hz]
    omega

private theorem primrec_encZToNat : Primrec encZToNat :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (.const 2)) (.const 0))
    (Primrec.nat_div.comp Primrec.id (.const 2)) (.const 0)

/-- Every function in `OdeClass` has primitive recursive `encZ`-coded output. -/
theorem odeClass_to_primrec {p k : ℕ} {h : (Fin p → ℕ) → (Fin k → ℤ)} (hh : OdeClass h) :
    Primrec (fun y : Fin p → ℕ => fun i : Fin k => encZ (h y i)) := by
  induction hh with
  | zero => exact Primrec.const _
  | proj j =>
    refine primrec_finFn fun _ => ?_
    have heq : (fun y : Fin _ → ℕ => encZ (y j : ℤ)) = fun y => 2 * y j := by
      funext y; simp [encZ_eq]
    rw [heq]
    exact Primrec.nat_mul.comp (.const 2) (Primrec.fin_app.comp Primrec.id (.const j))
  | succ =>
    refine primrec_finFn fun _ => ?_
    have heq : (fun y : Fin 1 → ℕ => encZ ((y 0 : ℤ) + 1)) = fun y => 2 * (y 0 + 1) := by
      funext y; rw [← Nat.cast_add_one, encZ_natCast]
    rw [heq]
    exact Primrec.nat_mul.comp (.const 2)
      (Primrec.succ.comp (Primrec.fin_app.comp Primrec.id (.const 0)))
  | sub =>
    refine primrec_finFn fun _ => ?_
    have heq : (fun y : Fin 2 → ℕ => encZ ((y 0 : ℤ) - (y 1 : ℤ))) = fun y =>
        if y 1 ≤ y 0 then 2 * (y 0 - y 1) else 2 * (y 1 - y 0) + 1 := by
      funext y
      rw [encZ_eq]
      by_cases hle : y 1 ≤ y 0
      · have hpos : 0 ≤ (y 0 : ℤ) - (y 1 : ℤ) := by omega
        simp only [hle, hpos, ↓reduceIte]; omega
      · have hneg : ¬ 0 ≤ (y 0 : ℤ) - (y 1 : ℤ) := by omega
        simp only [hle, hneg, ↓reduceIte]; omega
    rw [heq]
    have hy0 : Primrec (fun y : Fin 2 → ℕ => y 0) := Primrec.fin_app.comp Primrec.id (.const 0)
    have hy1 : Primrec (fun y : Fin 2 → ℕ => y 1) := Primrec.fin_app.comp Primrec.id (.const 1)
    exact Primrec.ite (Primrec.nat_le.comp hy1 hy0)
      (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hy0 hy1))
      (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hy1 hy0)))
  | vec _ ih =>
    refine primrec_finFn fun i => Primrec.fin_app.comp (ih i) (.const 0)
  | coord j _ ih =>
    refine primrec_finFn fun _ => Primrec.fin_app.comp ih (.const j)
  | @comp p m k f g _ _ ihf ihg =>
    have hgNat : Primrec (fun y : Fin p → ℕ => fun j : Fin m => g j y) := by
      refine primrec_finFn fun j => ?_
      have hdiv : (fun y : Fin p → ℕ => g j y) =
          fun y => encZ (g j y : ℤ) / 2 := by
        funext y; simp [encZ_eq]
      rw [hdiv]
      exact Primrec.nat_div.comp (Primrec.fin_app.comp (ihg j) (.const 0)) (.const 2)
    exact ihf.comp hgNat
  | @ode p k g h _ _ _ ihg ihh =>
    let tailVec : (Fin (p + 1) → ℕ) → (Fin p → ℕ) := fun y => y ∘ Fin.succ
    have htail : Primrec tailVec :=
      primrec_finFn fun j => Primrec.fin_app.comp Primrec.id (.const j.succ)
    let g0 : (Fin (p + 1) → ℕ) → (Fin k → ℕ) := fun y i => encZ (g (tailVec y) i)
    have hg0 : Primrec g0 := ihg.comp htail
    let step : (Fin (p + 1) → ℕ) → ℕ × (Fin k → ℕ) → (Fin k → ℕ) := fun y p0 =>
      let t := p0.1; let accCode := p0.2
      let arg : Fin (k + (p + 1)) → ℕ :=
        Fin.append (fun j => encZToNat (accCode j)) (Fin.cons t (tailVec y))
      fun i => encZAddFn (accCode i) (encZ (h arg i))
    have harg : Primrec (fun z : (Fin (p + 1) → ℕ) × ℕ × (Fin k → ℕ) =>
        Fin.append (fun j => encZToNat (z.2.2 j)) (Fin.cons z.2.1 (tailVec z.1))) := by
      refine primrec_finFn fun m => ?_
      refine Fin.addCases (fun a => ?_) (fun b => ?_) m
      · have h_eq : (fun z : (Fin (p + 1) → ℕ) × ℕ × (Fin k → ℕ) =>
            Fin.append (fun j => encZToNat (z.2.2 j))
              (Fin.cons z.2.1 (tailVec z.1)) (Fin.castAdd (p + 1) a)) =
            fun z => encZToNat (z.2.2 a) := by
          funext z; simp
        rw [h_eq]
        exact primrec_encZToNat.comp
          (Primrec.fin_app.comp (Primrec.snd.comp Primrec.snd) (.const a))
      · refine Fin.cases ?_ (fun c => ?_) b
        · have h_eq : (fun z : (Fin (p + 1) → ℕ) × ℕ × (Fin k → ℕ) =>
              Fin.append (fun j => encZToNat (z.2.2 j))
                (Fin.cons z.2.1 (tailVec z.1)) (Fin.natAdd k 0)) =
              fun z => z.2.1 := by
            funext z; simp
          rw [h_eq]
          exact Primrec.fst.comp Primrec.snd
        · have h_eq : (fun z : (Fin (p + 1) → ℕ) × ℕ × (Fin k → ℕ) =>
              Fin.append (fun j => encZToNat (z.2.2 j))
                (Fin.cons z.2.1 (tailVec z.1)) (Fin.natAdd k c.succ)) =
              fun z => z.1 c.succ := by
            funext z; simp [tailVec]
          rw [h_eq]
          exact Primrec.fin_app.comp Primrec.fst (.const c.succ)
    have hstep : Primrec₂ step := by
      refine primrec_finFn fun i => ?_
      exact primrec_encZAddFn.comp
        (Primrec.fin_app.comp (Primrec.snd.comp Primrec.snd) (.const i))
        (Primrec.fin_app.comp (ihh.comp harg) (.const i))
    have hrec := Primrec.nat_rec'
      (Primrec.fin_app.comp Primrec.id (.const 0)) hg0 hstep
    refine hrec.of_eq fun y => ?_
    have heq (x : ℕ) :
        Nat.rec (g0 y) (fun t accCode => step y (t, accCode)) x =
          fun i => encZ (odeSol g
            (fun acc t y' => h (Fin.append (fun j => (acc j).toNat) (Fin.cons t y')))
            x (tailVec y) i) := by
      induction x with
      | zero => rfl
      | succ x ihx =>
        funext i
        dsimp only [step]
        rw [ihx]
        have hargEq :
            (fun j => encZToNat (encZ (odeSol g
              (fun acc t y' => h (Fin.append (fun j => (acc j).toNat) (Fin.cons t y')))
              x (tailVec y) j))) =
            fun j => (odeSol g
              (fun acc t y' => h (Fin.append (fun j => (acc j).toNat) (Fin.cons t y')))
              x (tailVec y) j).toNat := by
          funext j; exact encZToNat_encZ _
        rw [hargEq, encZAddFn_eq, decZ_encZ, decZ_encZ]
        rfl
    exact heq (y 0)

/-! ### Theorem 19: Discrete ODE + Minimization Characterization of Computable Functions -/

/-- **Theorem 19 (Computability via discrete ODEs and minimization, repaired)**:
a total function `f : (Fin p → ℕ) → ℕ` is computable (`Computable f`) if and only if it equals
`y ↦ h₁(μ T [h₂(T, y) ≠ 0], y)` for some nonnegative functions `h₁, h₂` in `OdeClass` (where `-` is
included in the basis). -/
theorem computable_iff_odeClass_rfind {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    Computable f ↔
      ∃ (h₁ h₂ : (Fin (p + 1) → ℕ) → (Fin 1 → ℤ)),
        OdeClass h₁ ∧ OdeClass h₂ ∧
          (∀ z, 0 ≤ h₁ z 0) ∧ (∀ z, 0 ≤ h₂ z 0) ∧
          (∀ y : Fin p → ℕ, ∃ T : ℕ, h₂ (Fin.cons T y) 0 ≠ 0) ∧
          (∀ y : Fin p → ℕ,
            ∃ T : ℕ, h₂ (Fin.cons T y) 0 ≠ 0 ∧
              (∀ t < T, h₂ (Fin.cons t y) 0 = 0) ∧
              (f y : ℤ) = h₁ (Fin.cons T y) 0) := by
  classical
  constructor
  · intro hf
    have hf_nat : Nat.Partrec (fun n : ℕ => Part.some (f (decodeVec n))) := by
      have hcomp : Computable (fun n : ℕ => f (decodeVec n)) :=
        hf.comp (primrec_decodeVec p).to_comp
      exact Partrec.nat_iff.mp hcomp
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf_nat
    let stepFn : ℕ → ℕ := fun m =>
      match Nat.Partrec.Code.evaln m.unpair.1 c m.unpair.2 with
      | some v => v + 1
      | none => 0
    have hstepPrim : Primrec stepFn := by
      have hev : Primrec (fun m : ℕ =>
          Nat.Partrec.Code.evaln m.unpair.1 c m.unpair.2) :=
        Nat.Partrec.Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.unpair) (.const c))
            (Primrec.snd.comp Primrec.unpair))
      exact (Primrec.option_casesOn hev (.const 0)
        (Primrec.succ.comp Primrec.snd).to₂).of_eq fun m => by
        cases h : Nat.Partrec.Code.evaln m.unpair.1 c m.unpair.2 <;> simp [stepFn, h]
    have hstepOde := natPrimrec_to_odeClass (Primrec.nat_iff.mp hstepPrim)
    have hsub1Prim : Primrec (fun m => stepFn m - 1) := Primrec.nat_sub.comp hstepPrim (.const 1)
    have hsub1Ode := natPrimrec_to_odeClass (Primrec.nat_iff.mp hsub1Prim)
    have hargOde : OdeClass (fun z : Fin (p + 1) → ℕ =>
        fun _ : Fin 1 => (Nat.pair (z 0) (encodeVec (z ∘ Fin.succ)) : ℤ)) :=
      odeClass_comp2 (isElementary_to_odeClass isElementary_natPair)
        (OdeClass.proj 0)
        (OdeClass.comp (odeClass_encodeVec p) (fun j => OdeClass.proj j.succ))
    let h₁ : (Fin (p + 1) → ℕ) → (Fin 1 → ℤ) := fun z _ =>
      ((stepFn (Nat.pair (z 0) (encodeVec (z ∘ Fin.succ))) - 1 : ℕ) : ℤ)
    let h₂ : (Fin (p + 1) → ℕ) → (Fin 1 → ℤ) := fun z _ =>
      (stepFn (Nat.pair (z 0) (encodeVec (z ∘ Fin.succ))) : ℤ)
    have hh₁ : OdeClass h₁ := odeClass_comp1 hsub1Ode hargOde
    have hh₂ : OdeClass h₂ := odeClass_comp1 hstepOde hargOde
    refine ⟨h₁, h₂, hh₁, hh₂, fun z => Int.natCast_nonneg _, fun z => Int.natCast_nonneg _,
      ?_, ?_⟩
    · intro y
      have hev : f y ∈ c.eval (encodeVec y) := by
        have := congrFun hc (encodeVec y)
        rw [this, decodeVec_encodeVec]
        exact Part.mem_some (f y)
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hev
      have hkv : Nat.Partrec.Code.evaln k c (encodeVec y) = some (f y) := hk
      refine ⟨k, ?_⟩
      have htail : Fin.cons k y ∘ Fin.succ = y := funext fun _ => rfl
      simp only [h₂, Fin.cons_zero, htail, stepFn, Nat.unpair_pair, hkv]
      omega
    · intro y
      have hev : f y ∈ c.eval (encodeVec y) := by
        have := congrFun hc (encodeVec y)
        rw [this, decodeVec_encodeVec]
        exact Part.mem_some (f y)
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hev
      have hkv : Nat.Partrec.Code.evaln k c (encodeVec y) = some (f y) := hk
      have hex : ∃ t : ℕ, h₂ (Fin.cons t y) 0 ≠ 0 := by
        refine ⟨k, ?_⟩
        have htail : Fin.cons k y ∘ Fin.succ = y := funext fun _ => rfl
        simp only [h₂, Fin.cons_zero, htail, stepFn, Nat.unpair_pair, hkv]
        omega
      let T := Nat.find hex
      have hT_ne : h₂ (Fin.cons T y) 0 ≠ 0 := Nat.find_spec hex
      have hT_min : ∀ t < T, h₂ (Fin.cons t y) 0 = 0 := fun t ht =>
        not_ne_iff.mp (Nat.find_min hex ht)
      have htail : Fin.cons T y ∘ Fin.succ = y := funext fun _ => rfl
      have hopt : ∃ v, Nat.Partrec.Code.evaln T c (encodeVec y) = some v := by
        simp only [h₂, Fin.cons_zero, htail, stepFn, Nat.unpair_pair] at hT_ne
        cases heval : Nat.Partrec.Code.evaln T c (encodeVec y) with
        | none => simp [heval] at hT_ne
        | some v => exact ⟨v, rfl⟩
      obtain ⟨v, hv⟩ := hopt
      have hsound : v ∈ c.eval (encodeVec y) := Nat.Partrec.Code.evaln_sound hv
      have hfv : v = f y := by
        have := congrFun hc (encodeVec y)
        rw [this, decodeVec_encodeVec] at hsound
        exact Part.mem_some_iff.mp hsound
      refine ⟨T, hT_ne, hT_min, ?_⟩
      simp only [h₁, Fin.cons_zero, htail, stepFn, Nat.unpair_pair, hv, hfv]
      simp
  · rintro ⟨h₁, h₂, hh₁, hh₂, _, _, _, hspec⟩
    have hp₁ := odeClass_to_primrec hh₁
    have hp₂ := odeClass_to_primrec hh₂
    let pTest : (Fin p → ℕ) → ℕ → Bool := fun y t =>
      if encZ (h₂ (Fin.cons t y) 0) = 0 then false else true
    have hconsPrim :
        Primrec₂ (fun (y : Fin p → ℕ) (t : ℕ) => (Fin.cons t y : Fin (p + 1) → ℕ)) := by
      refine primrec_finFn fun m => ?_
      refine Fin.cases ?_ (fun j => ?_) m
      · exact Primrec.snd.of_eq fun q => by simp
      · exact (Primrec.fin_app.comp Primrec.fst (.const j)).of_eq fun q => by simp
    have hpTest : Primrec₂ pTest := by
      have hcode : Primrec (fun q : (Fin p → ℕ) × ℕ => encZ (h₂ (Fin.cons q.2 q.1) 0)) :=
        Primrec.fin_app.comp (hp₂.comp hconsPrim) (.const 0)
      exact Primrec.ite (Primrec.eq.comp hcode (.const 0)) (.const false) (.const true)
    have hrfind : Partrec (fun y : Fin p → ℕ => Nat.rfind (fun t => Part.some (pTest y t))) :=
      Partrec.rfind hpTest.to_comp.partrec₂
    have hout :
        Primrec₂ (fun (y : Fin p → ℕ) (T : ℕ) => encZToNat (encZ (h₁ (Fin.cons T y) 0))) :=
      primrec_encZToNat.comp (Primrec.fin_app.comp (hp₁.comp hconsPrim) (.const 0))
    have hpart : Partrec (fun y : Fin p → ℕ =>
        (Nat.rfind (fun t => Part.some (pTest y t))).bind
          (fun T => Part.some (encZToNat (encZ (h₁ (Fin.cons T y) 0))))) :=
      hrfind.bind hout.to_comp
    refine hpart.of_eq fun y => ?_
    obtain ⟨T, hT_ne, hT_min, hT_eq⟩ := hspec y
    have hencZ_nz : ∀ z : ℤ, encZ z = 0 ↔ z = 0 := fun z => by
      by_cases hz : 0 ≤ z <;> simp [encZ_eq, hz]
      omega
    have hT_mem : T ∈ Nat.rfind (fun t => Part.some (pTest y t)) := by
      refine Nat.mem_rfind.mpr ⟨?_, fun {t} ht => ?_⟩
      · have hnz : encZ (h₂ (Fin.cons T y) 0) ≠ 0 := fun hc => hT_ne ((hencZ_nz _).mp hc)
        simp [pTest, hnz]
      · have hzero : encZ (h₂ (Fin.cons t y) 0) = 0 := (hencZ_nz _).mpr (hT_min t ht)
        simp [pTest, hzero]
    have hfind_eq : Nat.rfind (fun t => Part.some (pTest y t)) = Part.some T :=
      Part.eq_some_iff.mpr hT_mem
    rw [hfind_eq, Part.bind_some, encZToNat_encZ, ← hT_eq, Int.toNat_natCast]
    rfl

end Papers.lipics_mfcs_2019_23
