module

public import Papers.arxiv_1907_09015.Arithmetic

/-!
# The Involution Principle and Manufactured Involutions

Formalization of Section 6 (*The involution principle*) of Peter G. Doyle, *"A category for
bijective combinatorics"*, `arXiv:1907.09015v1` (manuscript dated Version 16, 20 June 2019; CC0 1.0
public domain dedication), from `zzz.tex` (lines 656–794). All declarations live in
`namespace Papers.arxiv_1907_09015`.

Given signed sets $X, Y$, subsets $A, B \subseteq X$, and cobordisms
$\phi : Y \Rrightarrow X \setminus A$ and $\psi : X \setminus B \Rrightarrow Y$, the signed
involution principle forms the composite cobordism
$$A \xrightarrow{\mathrm{id}(A) + \mathrm{create}(\phi)} A + (X \setminus A) - Y = X - Y =
  B + (X \setminus B) - Y \xrightarrow{\mathrm{id}(B) + \mathrm{destroy}(\psi)} B.$$
When $X$ and $Y$ are unsigned, this composite extracts the Garsia–Milne bijection $A \simeq B$
evaluated via `nestUntil` along $\phi \circ \psi$ (or equivalently along manufactured involutions
$\Phi, \Psi$ on $X + Y$, with the inverse matching obtained by exchanging $\Phi$ and $\Psi$).

## Main declarations

- **Signed involution principle (`SignedSubset`)**:
  `SignedSubset.involutionLeft`, `SignedSubset.involutionLeft_def`,
  `SignedSubset.involutionRight`, `SignedSubset.involutionRight_def`,
  `SignedSubset.add_id_destroyHom_eq_sub_id_createHom`,
  `SignedSubset.involutionRight_eq_sub_createHom`, `SignedSubset.involutionPrinciple`,
  `SignedSubset.involutionPrinciple_def`, `SignedSubset.involutionPrinciple_eq_sub_createHom`,
  `SignedSubset.isUnsigned_toSignedSet`, `SignedSubset.splitPosEquiv_symm_of_mem`,
  `SignedSubset.splitPosEquiv_symm_of_notMem`.
- **Ambient `SignedFinset` involution principle & Garsia–Milne specialization (`SignedFinset`)**:
  `SignedFinset.involutionLeft`, `SignedFinset.involutionLeft_def`,
  `SignedFinset.involutionRight`, `SignedFinset.involutionRight_def`,
  `SignedFinset.add_id_destroyHom_eq_sub_id_createHom`,
  `SignedFinset.involutionRight_eq_sub_createHom`, `SignedFinset.involutionPrinciple`,
  `SignedFinset.involutionPrinciple_def`, `SignedFinset.involutionPrinciple_eq_sub_createHom`,
  `SignedFinset.splitPosEquiv_symm_of_mem`, `SignedFinset.splitPosEquiv_symm_of_notMem`,
  `SignedFinset.exists_garsiaMilne_b_subset_y_counterexample`,
  `SignedFinset.garsiaMilneStep`, `SignedFinset.garsiaMilneStep_def`,
  `SignedFinset.garsiaMilneStep_of_mem`, `SignedFinset.garsiaMilneStep_of_notMem`,
  `SignedFinset.isUnsigned_ofFinset_sdiff`, `SignedFinset.ofFinset_subset_ofFinset`,
  `SignedFinset.finsetSdiffEquivPos`, `SignedFinset.garsiaMilneEquiv`,
  `SignedFinset.garsiaMilneEquiv_def`, `SignedFinset.eventuallyHits_garsiaMilneStep`,
  `SignedFinset.coe_garsiaMilneEquiv_apply`, `SignedFinset.val_garsiaMilneEquiv_apply`.
- **Garsia–Milne involution principle, manufactured involutions, and benchmark**:
  `exists_garsiaMilne_b_subset_y_counterexample`, `garsiaMilneStep`, `garsiaMilneStep_def`,
  `garsiaMilneStep_of_mem`, `garsiaMilneStep_of_notMem`, `garsiaMilneEquiv`,
  `garsiaMilneEquiv_def`, `eventuallyHits_garsiaMilneStep`, `coe_garsiaMilneEquiv_apply`,
  `garsiaMilneEquiv_symm`, `manufacturedPhi`, `manufacturedPhi_def`,
  `manufacturedPhi_inl_of_mem`, `manufacturedPhi_inl_of_notMem`, `manufacturedPhi_inr`,
  `manufacturedPhi_symm`, `manufacturedPhi_apply_self`, `manufacturedPhi_trans_self`,
  `manufacturedPhi_eq_self_iff`, `manufacturedPsi`, `manufacturedPsi_def`,
  `manufacturedPsi_inl_of_mem`, `manufacturedPsi_inl_of_notMem`, `manufacturedPsi_inr`,
  `manufacturedPsi_symm`, `manufacturedPsi_apply_self`, `manufacturedPsi_trans_self`,
  `manufacturedPsi_eq_self_iff`, `manufacturedPhi_symm_eq_manufacturedPsi`,
  `manufacturedPsi_symm_eq_manufacturedPhi`, `eventuallyHits_manufacturedPhiPsi`,
  `inl_garsiaMilneEquiv_apply`, `eventuallyHits_manufacturedPsiPhi`,
  `inl_garsiaMilneEquiv_symm_apply`, `GarsiaMilneBenchmark.setA`, `GarsiaMilneBenchmark.setB`,
  `GarsiaMilneBenchmark.phi`, `GarsiaMilneBenchmark.psi`,
  `GarsiaMilneBenchmark.hittingTime_zero`, `GarsiaMilneBenchmark.garsiaMilneEquiv_zero`,
  `GarsiaMilneBenchmark.hittingTime_one`, `GarsiaMilneBenchmark.garsiaMilneEquiv_one`.

## Source correspondence

Anchored to `arXiv:1907.09015v1` (`zzz.tex`, Section 6, lines 656–794):

- Corollary 6 (*The involution principle*, `zzz.tex:657–695`):
  `SignedSubset.involutionLeft`, `SignedSubset.involutionRight`,
  `SignedSubset.add_id_destroyHom_eq_sub_id_createHom`, `SignedSubset.involutionPrinciple`,
  `SignedFinset.involutionLeft`, `SignedFinset.involutionRight`, and
  `SignedFinset.involutionPrinciple`.
- Corollary 7 (*The Garsia-Milne involution principle*, `zzz.tex:701–720`):
  `garsiaMilneStep`, `garsiaMilneEquiv`, `eventuallyHits_garsiaMilneStep`,
  `coe_garsiaMilneEquiv_apply`, `SignedFinset.garsiaMilneEquiv`, and
  `SignedFinset.coe_garsiaMilneEquiv_apply`.
- Manufactured involutions $\Phi = \mathrm{id}(A) + \phi + \phi^{-1}$ and
  $\Psi = \mathrm{id}(B) + \psi + \psi^{-1}$ with $\Phi \triangleleft \Phi = \mathrm{id}(X+Y)$,
  $\Psi \triangleleft \Psi = \mathrm{id}(X+Y)$, and forward/inverse `nestUntil` formulas
  (`zzz.tex:722–790`): `manufacturedPhi`, `manufacturedPhi_trans_self`, `manufacturedPsi`,
  `manufacturedPsi_trans_self`, `inl_garsiaMilneEquiv_apply`, and
  `inl_garsiaMilneEquiv_symm_apply`.

## Formalization notes

In `arXiv:1907.09015v1` (`zzz.tex`), one statement discrepancy occurs in Corollary 7 (line 704):

- Line 704 states `$B \subset Y \geq 0$` instead of `$B \subset X$` (while writing `$X \setminus B$`
  on line 706 and `$A, B \subset X$` in Corollary 6 on line 658). When $B \subset Y$ is not
  contained in $X$, matchings $\phi : Y \simeq X \setminus A$ and $\psi : X \setminus B \simeq Y$
  need not yield a matching $A \simeq B$: `exists_garsiaMilne_b_subset_y_counterexample` and
  `SignedFinset.exists_garsiaMilne_b_subset_y_counterexample` witness nonempty strict subsets
  $X = \{0, 1, 2, 3\}$, $Y = \{1, 2, 4\}$, $A = \{0\} \subset X$, $B = \{1, 4\} \subset Y$
  with $|Y| = |X \setminus A| = |X \setminus B| = 3$ and $|A| = 1 \neq 2 = |B|$.
  The repaired statements `garsiaMilneEquiv` and `SignedFinset.garsiaMilneEquiv` require
  $A, B \subseteq X$.
-/

public section

universe u v

namespace Papers.arxiv_1907_09015

open CategoryTheory

/-! ### Part 1: Generic Split-Leg Rewiring & Orbit-Simulation Bridge -/

section InternalHelpers

open SignedSet

private lemma involutionLeft_tail_eq {A C X Y : SignedSet.{u}}
    (sIso : A + C ≅ X) (ePos : A.pos ⊕ C.pos ≃ X.pos) (eNeg : A.neg ⊕ C.neg ≃ X.neg)
    (hsHom : sIso.hom = Cobordism.ofEquiv ePos eNeg) :
    (addAssocIso A C (-Y)).inv ≫ Cobordism.add sIso.hom (𝟙 (-Y)) =
      Cobordism.ofEquiv
        ((Equiv.sumAssoc A.pos C.pos (-Y).pos).symm.trans (ePos.sumCongr (Equiv.refl (-Y).pos)))
        ((Equiv.sumAssoc A.neg C.neg (-Y).neg).symm.trans
          (eNeg.sumCongr (Equiv.refl (-Y).neg))) := by
  rw [hsHom, ← Cobordism.ofEquiv_refl (-Y), Cobordism.add_ofEquiv, addAssocIso_inv,
    Cobordism.ofEquiv_comp]
  ext z
  rcases z with (a' | (c' | y')) | (x' | y') <;> simp

private lemma involutionRight_head_eq {B C X Y : SignedSet.{u}}
    (sIso : B + C ≅ X) (ePos : B.pos ⊕ C.pos ≃ X.pos) (eNeg : B.neg ⊕ C.neg ≃ X.neg)
    (hsInv : sIso.inv = Cobordism.ofEquiv ePos.symm eNeg.symm) :
    Cobordism.add sIso.inv (𝟙 (-Y)) ≫ (addAssocIso B C (-Y)).hom =
      Cobordism.ofEquiv
        ((ePos.symm.sumCongr (Equiv.refl (-Y).pos)).trans (Equiv.sumAssoc B.pos C.pos (-Y).pos))
        ((eNeg.symm.sumCongr (Equiv.refl (-Y).neg)).trans
          (Equiv.sumAssoc B.neg C.neg (-Y).neg)) := by
  rw [hsInv, ← Cobordism.ofEquiv_refl (-Y), Cobordism.add_ofEquiv, addAssocIso_hom,
    Cobordism.comp_ofEquiv]
  ext z
  rcases z with (x' | y') | (b' | (c' | y')) <;> simp

private lemma gen_involutionLeft_toEquiv_inl {A C X Y : SignedSet.{u}}
    (sIso : A + C ≅ X) (ePos : A.pos ⊕ C.pos ≃ X.pos) (eNeg : A.neg ⊕ C.neg ≃ X.neg)
    (hsHom : sIso.hom = Cobordism.ofEquiv ePos eNeg)
    (φ : Y ⟶ C) (a : A.pos) :
    ((addZeroIso A).inv ≫ Cobordism.add (𝟙 A) (Cobordism.createHom φ) ≫
        (addAssocIso A C (-Y)).inv ≫ Cobordism.add sIso.hom (𝟙 (-Y))).toEquiv
      (Sum.inl a) = Sum.inr (Sum.inl (ePos (Sum.inl a))) := by
  rw [involutionLeft_tail_eq sIso ePos eNeg hsHom, Cobordism.comp_ofEquiv,
    addZeroIso_inv, Cobordism.ofEquiv_comp]
  dsimp only
  simp [Cobordism.add_toEquiv, Cobordism.id_toEquiv']
  rfl

private lemma gen_involutionLeft_toEquiv_inr_inr {A C X Y : SignedSet.{u}}
    (sIso : A + C ≅ X) (ePos : A.pos ⊕ C.pos ≃ X.pos) (eNeg : A.neg ⊕ C.neg ≃ X.neg)
    (hsHom : sIso.hom = Cobordism.ofEquiv ePos eNeg)
    (φ : Y ⟶ C) {y : Y.pos} {c : C.pos} (hy : φ.toEquiv (Sum.inl y) = Sum.inr c) :
    ((addZeroIso A).inv ≫ Cobordism.add (𝟙 A) (Cobordism.createHom φ) ≫
        (addAssocIso A C (-Y)).inv ≫ Cobordism.add sIso.hom (𝟙 (-Y))).toEquiv
      (Sum.inr (Sum.inr y)) = Sum.inr (Sum.inl (ePos (Sum.inr c))) := by
  rw [involutionLeft_tail_eq sIso ePos eNeg hsHom, Cobordism.comp_ofEquiv,
    addZeroIso_inv, Cobordism.ofEquiv_comp]
  have heNeg :
      ((Equiv.sumAssoc A.neg C.neg (-Y).neg).symm.trans
        (eNeg.sumCongr (Equiv.refl (-Y).neg))).symm (Sum.inr y) = Sum.inr (Sum.inr y) := by
    rw [Equiv.symm_apply_eq]; rfl
  have hcr : (Cobordism.createHom φ).toEquiv (Sum.inr (Sum.inr y)) = Sum.inr (Sum.inl c) := by
    rw [Cobordism.createHom_toEquiv]
    change Sum.inr (Equiv.sumComm _ _ (φ.toEquiv (Sum.inl y))) = Sum.inr (Sum.inl c)
    rw [hy]; rfl
  have hadd :
      (Cobordism.add (𝟙 A) (Cobordism.createHom φ)).toEquiv (Sum.inr (Sum.inr (Sum.inr y))) =
        Sum.inr (Sum.inr (Sum.inl c)) := by
    rw [Cobordism.add_toEquiv]
    change Equiv.sumSumSumComm _ _ _ _
      (Sum.inr ((Cobordism.createHom φ).toEquiv (Sum.inr (Sum.inr y)))) = _
    rw [hcr]; rfl
  dsimp only
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inr, heNeg, hadd]
  rfl

private lemma gen_involutionRight_toEquiv_inl_inl_pos {B C X Y : SignedSet.{u}}
    (sIso : B + C ≅ X) (ePos : B.pos ⊕ C.pos ≃ X.pos) (eNeg : B.neg ⊕ C.neg ≃ X.neg)
    (hsInv : sIso.inv = Cobordism.ofEquiv ePos.symm eNeg.symm)
    (ψ : C ⟶ Y) {x : X.pos} {b : B.pos} (hx : ePos.symm x = Sum.inl b) :
    (Cobordism.add sIso.inv (𝟙 (-Y)) ≫ (addAssocIso B C (-Y)).hom ≫
        Cobordism.add (𝟙 B) (Cobordism.destroyHom ψ) ≫ (addZeroIso B).hom).toEquiv
      (Sum.inl (Sum.inl x)) = Sum.inr b := by
  rw [← Category.assoc _ (addAssocIso B C (-Y)).hom, involutionRight_head_eq sIso ePos eNeg hsInv,
    Cobordism.ofEquiv_comp, addZeroIso_hom, Cobordism.comp_ofEquiv]
  dsimp only
  simp [Cobordism.add_toEquiv, Cobordism.id_toEquiv', hx]

private lemma gen_involutionRight_toEquiv_inl_inl_neg {B C X Y : SignedSet.{u}}
    (sIso : B + C ≅ X) (ePos : B.pos ⊕ C.pos ≃ X.pos) (eNeg : B.neg ⊕ C.neg ≃ X.neg)
    (hsInv : sIso.inv = Cobordism.ofEquiv ePos.symm eNeg.symm)
    (ψ : C ⟶ Y) {x : X.pos} {c : C.pos} {y : Y.pos}
    (hx : ePos.symm x = Sum.inr c) (hy : ψ.toEquiv (Sum.inl c) = Sum.inr y) :
    (Cobordism.add sIso.inv (𝟙 (-Y)) ≫ (addAssocIso B C (-Y)).hom ≫
        Cobordism.add (𝟙 B) (Cobordism.destroyHom ψ) ≫ (addZeroIso B).hom).toEquiv
      (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inr y) := by
  rw [← Category.assoc _ (addAssocIso B C (-Y)).hom, involutionRight_head_eq sIso ePos eNeg hsInv,
    Cobordism.ofEquiv_comp, addZeroIso_hom, Cobordism.comp_ofEquiv]
  have heNeg :
      ((eNeg.symm.sumCongr (Equiv.refl (-Y).neg)).trans
        (Equiv.sumAssoc B.neg C.neg (-Y).neg)).symm (Sum.inr (Sum.inr y)) = Sum.inr y := by
    rw [Equiv.symm_apply_eq]; rfl
  dsimp only
  simp [Cobordism.add_toEquiv, Cobordism.destroyHom_toEquiv, hx, hy]

private lemma involutionPrinciple_orbit_step_lemma
    {SA SB SX SY : SignedSet.{u}}
    (hSA : SA.IsUnsigned) (hSB : SB.IsUnsigned)
    (L : SA ⟶ SX - SY) (R : SX - SY ⟶ SB)
    (ιA : SA.pos → SX.pos) (pB : SX.pos → Prop) (toB : ∀ x : SX.pos, pB x → SB.pos)
    (step : SX.pos → SX.pos) (g : SY.pos → SX.pos)
    (hL_inl : ∀ a : SA.pos, L.toEquiv (Sum.inl a) = Sum.inr (Sum.inl (ιA a)))
    (hL_inr : ∀ y : SY.pos, L.toEquiv (Sum.inr (Sum.inr y)) = Sum.inr (Sum.inl (g y)))
    (hR_pos : ∀ (x : SX.pos) (hx : pB x), R.toEquiv (Sum.inl (Sum.inl x)) = Sum.inr (toB x hx))
    (hR_neg : ∀ x : SX.pos, ¬ pB x →
      ∃ y : SY.pos, R.toEquiv (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inr y) ∧ g y = step x)
    (a : SA.pos) :
    ∃ hHit : EventuallyHits pB step (ιA a),
      Cobordism.unsignedEquiv hSA hSB (L ≫ R) a =
        toB (nestUntil pB step (ιA a) hHit) (prop_nestUntil hHit) := by
  let M := Cobordism.combinedMatch L R
  let z₀ := M (Sum.inl (Sum.inl a))
  have hz₀ : z₀ = Sum.inr (Sum.inl (Sum.inl (ιA a))) := by
    dsimp only [z₀, M]; rw [Cobordism.combinedMatch_inl_inl, hL_inl a]; rfl
  have hStep_pos : ∀ (x : SX.pos) (hx : pB x),
      stepSum M (Sum.inr (Sum.inl (Sum.inl x))) = Sum.inl (Sum.inr (toB x hx)) :=
    fun x hx ↦ by
      rw [stepSum_inr]; dsimp only [M]; rw [Cobordism.combinedMatch_inr_inl, hR_pos x hx]; rfl
  have hStep_neg : ∀ (x : SX.pos) (hx : ¬ pB x),
      ∃ y : SY.pos,
        stepSum M (Sum.inr (Sum.inl (Sum.inl x))) = Sum.inr (Sum.inr (Sum.inr y)) ∧
        stepSum M (Sum.inr (Sum.inr (Sum.inr y))) = Sum.inr (Sum.inl (Sum.inl (step x))) :=
    fun x hx ↦ by
      obtain ⟨y, hy, hgy⟩ := hR_neg x hx
      refine ⟨y, ?_, ?_⟩
      · rw [stepSum_inr]; dsimp only [M]; rw [Cobordism.combinedMatch_inr_inl, hy]; rfl
      · rw [stepSum_inr]; dsimp only [M]
        rw [Cobordism.combinedMatch_inr_inr, hL_inr y, hgy]; rfl
  have hiter : ∀ k : ℕ, (∀ j < k, ¬ pB (step^[j] (ιA a))) →
      (stepSum M)^[2 * k] z₀ = Sum.inr (Sum.inl (Sum.inl (step^[k] (ιA a)))) ∧
      ∀ m < 2 * k, ((stepSum M)^[m] z₀).isRight := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, fun m hm ↦ absurd hm (Nat.not_lt_zero _)⟩
      rw [Nat.mul_zero, Function.iterate_zero_apply, Function.iterate_zero_apply, hz₀]
    | succ k ih =>
      obtain ⟨hk_eq, hk_right⟩ := ih (fun j hj ↦ hk j (Nat.lt_succ_of_lt hj))
      obtain ⟨y, hy1, hy2⟩ := hStep_neg (step^[k] (ιA a)) (hk k (Nat.lt_succ_self k))
      have h2k1 : (stepSum M)^[2 * k + 1] z₀ = Sum.inr (Sum.inr (Sum.inr y)) := by
        rw [Function.iterate_succ_apply', hk_eq, hy1]
      have h2k2 : (stepSum M)^[2 * (k + 1)] z₀ =
          Sum.inr (Sum.inl (Sum.inl (step^[k + 1] (ιA a)))) := by
        have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hidx, Function.iterate_succ_apply', h2k1, hy2, Function.iterate_succ_apply']
      refine ⟨h2k2, fun m hm ↦ ?_⟩
      obtain hlt | rfl | rfl : m < 2 * k ∨ m = 2 * k ∨ m = 2 * k + 1 := by omega
      · exact hk_right m hlt
      · rw [hk_eq]; rfl
      · rw [h2k1]; rfl
  have hHit : EventuallyHits pB step (ιA a) := by
    by_contra hnot
    have hnone : ∀ j : ℕ, ¬ pB (step^[j] (ιA a)) :=
      fun j hj ↦ hnot ((eventuallyHits_iff _ _ _).mpr ⟨j, hj⟩)
    obtain ⟨N, hN, _⟩ := (cancel_apply_eq_iff M (Sum.inl a)).mp rfl
    have hright := (hiter (N + 1) (fun j _ ↦ hnone j)).2 N (by omega)
    change ((stepSum M)^[N] z₀).isRight = true at hright
    rw [hN] at hright; simp at hright
  refine ⟨hHit, ?_⟩
  let n := hittingTime pB step (ιA a) hHit
  have hn : pB (step^[n] (ιA a)) := hittingTime_spec pB step (ιA a) hHit
  obtain ⟨hn_eq, hn_right⟩ := hiter n (fun _ hj ↦ not_prop_iterate_lt_hittingTime hj)
  have hcancel : cancel M (Sum.inl a) = Sum.inr (toB (step^[n] (ιA a)) hn) := by
    refine (cancel_apply_eq_iff M (Sum.inl a)).mpr ⟨2 * n + 1, ?_, fun m hm ↦ ?_⟩
    · rw [Function.iterate_succ_apply']
      change stepSum M ((stepSum M)^[2 * n] z₀) =
        Sum.inl (Sum.inr (toB (step^[n] (ιA a)) hn))
      rw [hn_eq, hStep_pos (step^[n] (ιA a)) hn]
    · obtain hm' | rfl : m < 2 * n ∨ m = 2 * n := by omega
      · exact hn_right m hm'
      · change ((stepSum M)^[2 * n] z₀).isRight = true; rw [hn_eq]; rfl
  rw [Cobordism.unsignedEquiv_apply, Cobordism.comp_toEquiv']
  change (@Equiv.emptySum SA.neg SB.pos ((isUnsigned_iff SA).mp hSA))
    (cancel M (Sum.inl a)) = _
  have : IsEmpty SA.neg := (isUnsigned_iff SA).mp hSA
  rw [hcancel, Equiv.emptySum_apply_inr]
  simp only [nestUntil_def, n]

end InternalHelpers

/-! ### Part 2: Signed Involution Principle (`SignedSubset`) -/

namespace SignedSubset

open SignedSet

/-- Left leg `A ⟶ X - Y` of the involution principle for a signed subset `A` of `X` and a
cobordism `φ : Y ⟶ (⊤ \ A).toSignedSet`, implementing `id(A) + create(φ)`. -/
noncomputable def involutionLeft {X Y : SignedSet.{u}} {A : SignedSubset X}
    (φ : Y ⟶ (⊤ \ A).toSignedSet) : A.toSignedSet ⟶ X - Y :=
  (addZeroIso A.toSignedSet).inv ≫
    Cobordism.add (𝟙 A.toSignedSet) (Cobordism.createHom φ) ≫
    (addAssocIso A.toSignedSet (⊤ \ A).toSignedSet (-Y)).inv ≫
    Cobordism.add (SignedSubset.splitIso A).hom (𝟙 (-Y))

/-- Definitional expansion of `SignedSubset.involutionLeft`. -/
theorem involutionLeft_def {X Y : SignedSet.{u}} {A : SignedSubset X}
    (φ : Y ⟶ (⊤ \ A).toSignedSet) :
    involutionLeft φ =
      (addZeroIso A.toSignedSet).inv ≫
        Cobordism.add (𝟙 A.toSignedSet) (Cobordism.createHom φ) ≫
        (addAssocIso A.toSignedSet (⊤ \ A).toSignedSet (-Y)).inv ≫
        Cobordism.add (SignedSubset.splitIso A).hom (𝟙 (-Y)) := by
  rfl

/-- Right leg `X - Y ⟶ B` of the involution principle for a signed subset `B` of `X` and a
cobordism `ψ : (⊤ \ B).toSignedSet ⟶ Y`, implementing `id(B) + destroy(ψ)`. -/
noncomputable def involutionRight {X Y : SignedSet.{u}} {B : SignedSubset X}
    (ψ : (⊤ \ B).toSignedSet ⟶ Y) : X - Y ⟶ B.toSignedSet :=
  Cobordism.add (SignedSubset.splitIso B).inv (𝟙 (-Y)) ≫
    (addAssocIso B.toSignedSet (⊤ \ B).toSignedSet (-Y)).hom ≫
    Cobordism.add (𝟙 B.toSignedSet) (Cobordism.destroyHom ψ) ≫
    (addZeroIso B.toSignedSet).hom

/-- Definitional expansion of `SignedSubset.involutionRight`. -/
theorem involutionRight_def {X Y : SignedSet.{u}} {B : SignedSubset X}
    (ψ : (⊤ \ B).toSignedSet ⟶ Y) :
    involutionRight ψ =
      Cobordism.add (SignedSubset.splitIso B).inv (𝟙 (-Y)) ≫
        (addAssocIso B.toSignedSet (⊤ \ B).toSignedSet (-Y)).hom ≫
        Cobordism.add (𝟙 B.toSignedSet) (Cobordism.destroyHom ψ) ≫
        (addZeroIso B.toSignedSet).hom := by
  rfl

/-- Bridge expressing `id(B) + destroy(ψ)` in terms of `id(B) - create(ψ)` via
`destroyHom_eq_neg_createHom`. -/
theorem add_id_destroyHom_eq_sub_id_createHom {X Y : SignedSet.{u}} (B : SignedSubset X)
    (ψ : (⊤ \ B).toSignedSet ⟶ Y) :
    Cobordism.add (𝟙 B.toSignedSet) (Cobordism.destroyHom ψ) =
      Cobordism.add (𝟙 B.toSignedSet) (negSubIso Y (⊤ \ B).toSignedSet).inv ≫
        Cobordism.sub (𝟙 B.toSignedSet) (Cobordism.createHom ψ) := by
  rw [Cobordism.destroyHom_eq_neg_createHom, ← Category.comp_id (𝟙 B.toSignedSet),
    Cobordism.add_comp, Category.comp_id, Cobordism.sub_def]

/-- Equivalent presentation of `SignedSubset.involutionRight` using `id(B) - create(ψ)`. -/
theorem involutionRight_eq_sub_createHom {X Y : SignedSet.{u}} {B : SignedSubset X}
    (ψ : (⊤ \ B).toSignedSet ⟶ Y) :
    involutionRight ψ =
      Cobordism.add (SignedSubset.splitIso B).inv (𝟙 (-Y)) ≫
        (addAssocIso B.toSignedSet (⊤ \ B).toSignedSet (-Y)).hom ≫
        Cobordism.add (𝟙 B.toSignedSet) (negSubIso Y (⊤ \ B).toSignedSet).inv ≫
        Cobordism.sub (𝟙 B.toSignedSet) (Cobordism.createHom ψ) ≫
        (addZeroIso B.toSignedSet).hom := by
  rw [involutionRight_def, add_id_destroyHom_eq_sub_id_createHom, Category.assoc]

/-- The signed involution principle: given signed subsets `A, B` of `X` and cobordisms
`φ : Y ⟶ (⊤ \ A).toSignedSet` and `ψ : (⊤ \ B).toSignedSet ⟶ Y`, construct a cobordism
`A.toSignedSet ⟶ B.toSignedSet` via `involutionLeft φ ≫ involutionRight ψ`. -/
noncomputable def involutionPrinciple {X Y : SignedSet.{u}} {A B : SignedSubset X}
    (φ : Y ⟶ (⊤ \ A).toSignedSet) (ψ : (⊤ \ B).toSignedSet ⟶ Y) :
    A.toSignedSet ⟶ B.toSignedSet :=
  involutionLeft φ ≫ involutionRight ψ

/-- Definitional expansion of `SignedSubset.involutionPrinciple`. -/
theorem involutionPrinciple_def {X Y : SignedSet.{u}} {A B : SignedSubset X}
    (φ : Y ⟶ (⊤ \ A).toSignedSet) (ψ : (⊤ \ B).toSignedSet ⟶ Y) :
    involutionPrinciple φ ψ = involutionLeft φ ≫ involutionRight ψ := by
  rfl

/-- Equivalent presentation of `SignedSubset.involutionPrinciple` via `id(B) - create(ψ)`. -/
theorem involutionPrinciple_eq_sub_createHom {X Y : SignedSet.{u}} {A B : SignedSubset X}
    (φ : Y ⟶ (⊤ \ A).toSignedSet) (ψ : (⊤ \ B).toSignedSet ⟶ Y) :
    involutionPrinciple φ ψ =
      involutionLeft φ ≫
        Cobordism.add (SignedSubset.splitIso B).inv (𝟙 (-Y)) ≫
        (addAssocIso B.toSignedSet (⊤ \ B).toSignedSet (-Y)).hom ≫
        Cobordism.add (𝟙 B.toSignedSet) (negSubIso Y (⊤ \ B).toSignedSet).inv ≫
        Cobordism.sub (𝟙 B.toSignedSet) (Cobordism.createHom ψ) ≫
        (addZeroIso B.toSignedSet).hom := by
  rw [involutionPrinciple_def, involutionRight_eq_sub_createHom]

/-- Every signed subset of an unsigned signed set induces an unsigned signed set. -/
theorem isUnsigned_toSignedSet {X : SignedSet.{u}} (hX : X.IsUnsigned) (A : SignedSubset X) :
    A.toSignedSet.IsUnsigned := by
  have hEmpty : IsEmpty X.neg := (isUnsigned_iff X).mp hX
  rw [isUnsigned_iff, toSignedSet_neg]
  exact ⟨fun x ↦ hEmpty.false x.1⟩

/-- Inverse evaluation of `SignedSubset.splitPosEquiv` on elements in `A.pos`. -/
theorem splitPosEquiv_symm_of_mem {X : SignedSet.{u}} (A : SignedSubset X) {x : X.pos}
    (hx : x ∈ A.pos) :
    (splitPosEquiv A).symm x = Sum.inl ⟨x, hx⟩ := by
  rw [Equiv.symm_apply_eq, splitPosEquiv_inl]

/-- Inverse evaluation of `SignedSubset.splitPosEquiv` on elements outside `A.pos`. -/
theorem splitPosEquiv_symm_of_notMem {X : SignedSet.{u}} (A : SignedSubset X) {x : X.pos}
    (hx : x ∉ A.pos) :
    (splitPosEquiv A).symm x = Sum.inr ⟨x, Set.mem_univ x, hx⟩ := by
  rw [Equiv.symm_apply_eq, splitPosEquiv_inr]

private lemma involutionLeft_toEquiv_inl {X Y : SignedSet.{u}} {A : SignedSubset X}
    (φ : Y ⟶ (⊤ \ A).toSignedSet) (a : A.toSignedSet.pos) :
    (involutionLeft φ).toEquiv (Sum.inl a) = Sum.inr (Sum.inl a.1) :=
  (gen_involutionLeft_toEquiv_inl (splitIso A) (splitPosEquiv A) (splitNegEquiv A)
    (splitIso_hom A) φ a).trans (congrArg (fun x ↦ Sum.inr (Sum.inl x)) (splitPosEquiv_inl A a))

private lemma involutionLeft_toEquiv_inr_inr_of {X Y : SignedSet.{u}} {A : SignedSubset X}
    (φ : Y ⟶ (⊤ \ A).toSignedSet) {y : Y.pos} {x' : (⊤ \ A).toSignedSet.pos}
    (hy : φ.toEquiv (Sum.inl y) = Sum.inr x') :
    (involutionLeft φ).toEquiv (Sum.inr (Sum.inr y)) = Sum.inr (Sum.inl x'.1) :=
  (gen_involutionLeft_toEquiv_inr_inr (splitIso A) (splitPosEquiv A) (splitNegEquiv A)
    (splitIso_hom A) φ hy).trans (congrArg (fun x ↦ Sum.inr (Sum.inl x)) (splitPosEquiv_inr A x'))

private lemma involutionRight_toEquiv_inl_inl_of_mem {X Y : SignedSet.{u}} {B : SignedSubset X}
    (ψ : (⊤ \ B).toSignedSet ⟶ Y) {x : X.pos} (hx : x ∈ B.pos) :
    (involutionRight ψ).toEquiv (Sum.inl (Sum.inl x)) = Sum.inr ⟨x, hx⟩ :=
  gen_involutionRight_toEquiv_inl_inl_pos (splitIso B) (splitPosEquiv B) (splitNegEquiv B)
    (splitIso_inv B) ψ (splitPosEquiv_symm_of_mem B hx)

private lemma involutionRight_toEquiv_inl_inl_of_notMem {X Y : SignedSet.{u}} {B : SignedSubset X}
    (ψ : (⊤ \ B).toSignedSet ⟶ Y) {x : X.pos} (hx : x ∉ B.pos) {y : Y.pos}
    (hy : ψ.toEquiv (Sum.inl ⟨x, Set.mem_univ x, hx⟩) = Sum.inr y) :
    (involutionRight ψ).toEquiv (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inr y) :=
  gen_involutionRight_toEquiv_inl_inl_neg (splitIso B) (splitPosEquiv B) (splitNegEquiv B)
    (splitIso_inv B) ψ (splitPosEquiv_symm_of_notMem B hx) hy

end SignedSubset

/-! ### Part 3: Ambient `SignedFinset` Involution Principle & Erratum Counterexample -/

namespace SignedFinset

open SignedSet

/-- Left leg `A.toSignedSet ⟶ X.toSignedSet - Y.toSignedSet` of the involution principle for
`A ⊆ X` and a cobordism `φ : Y.toSignedSet ⟶ (X \ A).toSignedSet`. -/
noncomputable def involutionLeft {α : Type u} {X Y A : SignedFinset α} (hAX : A ⊆ X)
    (φ : Y.toSignedSet ⟶ (X \ A).toSignedSet) :
    A.toSignedSet ⟶ X.toSignedSet - Y.toSignedSet :=
  (addZeroIso A.toSignedSet).inv ≫
    Cobordism.add (𝟙 A.toSignedSet) (Cobordism.createHom φ) ≫
    (addAssocIso A.toSignedSet (X \ A).toSignedSet (-Y.toSignedSet)).inv ≫
    Cobordism.add (SignedFinset.splitIso hAX).hom (𝟙 (-Y.toSignedSet))

/-- Definitional expansion of `SignedFinset.involutionLeft`. -/
theorem involutionLeft_def {α : Type u} {X Y A : SignedFinset α} (hAX : A ⊆ X)
    (φ : Y.toSignedSet ⟶ (X \ A).toSignedSet) :
    involutionLeft hAX φ =
      (addZeroIso A.toSignedSet).inv ≫
        Cobordism.add (𝟙 A.toSignedSet) (Cobordism.createHom φ) ≫
        (addAssocIso A.toSignedSet (X \ A).toSignedSet (-Y.toSignedSet)).inv ≫
        Cobordism.add (SignedFinset.splitIso hAX).hom (𝟙 (-Y.toSignedSet)) := by
  rfl

/-- Right leg `X.toSignedSet - Y.toSignedSet ⟶ B.toSignedSet` of the involution principle for
`B ⊆ X` and a cobordism `ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet`. -/
noncomputable def involutionRight {α : Type u} {X Y B : SignedFinset α} (hBX : B ⊆ X)
    (ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet) :
    X.toSignedSet - Y.toSignedSet ⟶ B.toSignedSet :=
  Cobordism.add (SignedFinset.splitIso hBX).inv (𝟙 (-Y.toSignedSet)) ≫
    (addAssocIso B.toSignedSet (X \ B).toSignedSet (-Y.toSignedSet)).hom ≫
    Cobordism.add (𝟙 B.toSignedSet) (Cobordism.destroyHom ψ) ≫
    (addZeroIso B.toSignedSet).hom

/-- Definitional expansion of `SignedFinset.involutionRight`. -/
theorem involutionRight_def {α : Type u} {X Y B : SignedFinset α} (hBX : B ⊆ X)
    (ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet) :
    involutionRight hBX ψ =
      Cobordism.add (SignedFinset.splitIso hBX).inv (𝟙 (-Y.toSignedSet)) ≫
        (addAssocIso B.toSignedSet (X \ B).toSignedSet (-Y.toSignedSet)).hom ≫
        Cobordism.add (𝟙 B.toSignedSet) (Cobordism.destroyHom ψ) ≫
        (addZeroIso B.toSignedSet).hom := by
  rfl

/-- Bridge expressing `id(B) + destroy(ψ)` in terms of `id(B) - create(ψ)` for ambient
`SignedFinset`s via `destroyHom_eq_neg_createHom`. -/
theorem add_id_destroyHom_eq_sub_id_createHom {α : Type u} (X Y B : SignedFinset α)
    (ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet) :
    Cobordism.add (𝟙 B.toSignedSet) (Cobordism.destroyHom ψ) =
      Cobordism.add (𝟙 B.toSignedSet)
        (negSubIso Y.toSignedSet (X \ B).toSignedSet).inv ≫
        Cobordism.sub (𝟙 B.toSignedSet) (Cobordism.createHom ψ) := by
  rw [Cobordism.destroyHom_eq_neg_createHom, ← Category.comp_id (𝟙 B.toSignedSet),
    Cobordism.add_comp, Category.comp_id, Cobordism.sub_def]

/-- Equivalent presentation of `SignedFinset.involutionRight` using `id(B) - create(ψ)`. -/
theorem involutionRight_eq_sub_createHom {α : Type u} {X Y B : SignedFinset α} (hBX : B ⊆ X)
    (ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet) :
    involutionRight hBX ψ =
      Cobordism.add (SignedFinset.splitIso hBX).inv (𝟙 (-Y.toSignedSet)) ≫
        (addAssocIso B.toSignedSet (X \ B).toSignedSet (-Y.toSignedSet)).hom ≫
        Cobordism.add (𝟙 B.toSignedSet)
          (negSubIso Y.toSignedSet (X \ B).toSignedSet).inv ≫
        Cobordism.sub (𝟙 B.toSignedSet) (Cobordism.createHom ψ) ≫
        (addZeroIso B.toSignedSet).hom := by
  rw [involutionRight_def, add_id_destroyHom_eq_sub_id_createHom, Category.assoc]

/-- The signed involution principle for ambient `SignedFinset`s: given `A ⊆ X`, `B ⊆ X`, and
cobordisms `φ : Y.toSignedSet ⟶ (X \ A).toSignedSet` and
`ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet`, construct `A.toSignedSet ⟶ B.toSignedSet`. -/
noncomputable def involutionPrinciple {α : Type u} {X Y A B : SignedFinset α}
    (hAX : A ⊆ X) (hBX : B ⊆ X)
    (φ : Y.toSignedSet ⟶ (X \ A).toSignedSet) (ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet) :
    A.toSignedSet ⟶ B.toSignedSet :=
  involutionLeft hAX φ ≫ involutionRight hBX ψ

/-- Definitional expansion of `SignedFinset.involutionPrinciple`. -/
theorem involutionPrinciple_def {α : Type u} {X Y A B : SignedFinset α}
    (hAX : A ⊆ X) (hBX : B ⊆ X)
    (φ : Y.toSignedSet ⟶ (X \ A).toSignedSet) (ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet) :
    involutionPrinciple hAX hBX φ ψ = involutionLeft hAX φ ≫ involutionRight hBX ψ := by
  rfl

/-- Equivalent presentation of `SignedFinset.involutionPrinciple` via `id(B) - create(ψ)`. -/
theorem involutionPrinciple_eq_sub_createHom {α : Type u} {X Y A B : SignedFinset α}
    (hAX : A ⊆ X) (hBX : B ⊆ X)
    (φ : Y.toSignedSet ⟶ (X \ A).toSignedSet) (ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet) :
    involutionPrinciple hAX hBX φ ψ =
      involutionLeft hAX φ ≫
        Cobordism.add (SignedFinset.splitIso hBX).inv (𝟙 (-Y.toSignedSet)) ≫
        (addAssocIso B.toSignedSet (X \ B).toSignedSet (-Y.toSignedSet)).hom ≫
        Cobordism.add (𝟙 B.toSignedSet)
          (negSubIso Y.toSignedSet (X \ B).toSignedSet).inv ≫
        Cobordism.sub (𝟙 B.toSignedSet) (Cobordism.createHom ψ) ≫
        (addZeroIso B.toSignedSet).hom := by
  rw [involutionPrinciple_def, involutionRight_eq_sub_createHom]

/-- Inverse evaluation of `SignedFinset.splitPosEquiv` on elements in `A.pos`. -/
theorem splitPosEquiv_symm_of_mem {α : Type u} {A X : SignedFinset α} (h : A ⊆ X) {x : ↥X.pos}
    (hx : x.1 ∈ A.pos) :
    (splitPosEquiv h).symm x = Sum.inl ⟨x.1, hx⟩ := by
  rw [Equiv.symm_apply_eq, splitPosEquiv_inl]

/-- Inverse evaluation of `SignedFinset.splitPosEquiv` on elements outside `A.pos`. -/
theorem splitPosEquiv_symm_of_notMem {α : Type u} {A X : SignedFinset α} (h : A ⊆ X) {x : ↥X.pos}
    (hx : x.1 ∉ A.pos) :
    (splitPosEquiv h).symm x = Sum.inr ⟨x.1, mem_sdiff_pos.mpr ⟨x.2, hx⟩⟩ := by
  rw [Equiv.symm_apply_eq, splitPosEquiv_inr]

private lemma involutionLeft_toEquiv_inl {α : Type u} {X Y A : SignedFinset α} (hAX : A ⊆ X)
    (φ : Y.toSignedSet ⟶ (X \ A).toSignedSet) (a : A.toSignedSet.pos) :
    (involutionLeft hAX φ).toEquiv (Sum.inl a) = Sum.inr (Sum.inl ⟨a.1, hAX.1 a.2⟩) :=
  (gen_involutionLeft_toEquiv_inl (splitIso hAX) (splitPosEquiv hAX) (splitNegEquiv hAX)
    (splitIso_hom hAX) φ a).trans
    (congrArg (fun x ↦ Sum.inr (Sum.inl x)) (splitPosEquiv_inl hAX a))

private lemma involutionLeft_toEquiv_inr_inr_of {α : Type u} {X Y A : SignedFinset α} (hAX : A ⊆ X)
    (φ : Y.toSignedSet ⟶ (X \ A).toSignedSet) {y : Y.toSignedSet.pos}
    {x' : (X \ A).toSignedSet.pos} (hy : φ.toEquiv (Sum.inl y) = Sum.inr x') :
    (involutionLeft hAX φ).toEquiv (Sum.inr (Sum.inr y)) =
      Sum.inr (Sum.inl ⟨x'.1, (sdiff_subset A X).1 x'.2⟩) :=
  (gen_involutionLeft_toEquiv_inr_inr (splitIso hAX) (splitPosEquiv hAX) (splitNegEquiv hAX)
    (splitIso_hom hAX) φ hy).trans
    (congrArg (fun x ↦ Sum.inr (Sum.inl x)) (splitPosEquiv_inr hAX x'))

private lemma involutionRight_toEquiv_inl_inl_of_mem {α : Type u} {X Y B : SignedFinset α}
    (hBX : B ⊆ X) (ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet) {x : X.toSignedSet.pos}
    (hx : x.1 ∈ B.pos) :
    (involutionRight hBX ψ).toEquiv (Sum.inl (Sum.inl x)) = Sum.inr ⟨x.1, hx⟩ :=
  gen_involutionRight_toEquiv_inl_inl_pos (splitIso hBX) (splitPosEquiv hBX) (splitNegEquiv hBX)
    (splitIso_inv hBX) ψ (splitPosEquiv_symm_of_mem hBX hx)

private lemma involutionRight_toEquiv_inl_inl_of_notMem {α : Type u} {X Y B : SignedFinset α}
    (hBX : B ⊆ X) (ψ : (X \ B).toSignedSet ⟶ Y.toSignedSet) {x : X.toSignedSet.pos}
    (hx : x.1 ∉ B.pos) {y : Y.toSignedSet.pos}
    (hy : ψ.toEquiv (Sum.inl ⟨x.1, mem_sdiff_pos.mpr ⟨x.2, hx⟩⟩) = Sum.inr y) :
    (involutionRight hBX ψ).toEquiv (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inr y) :=
  gen_involutionRight_toEquiv_inl_inl_neg (splitIso hBX) (splitPosEquiv hBX) (splitNegEquiv hBX)
    (splitIso_inv hBX) ψ (splitPosEquiv_symm_of_notMem hBX hx) hy

/-- Counterexample showing that replacing `B ⊆ X` with `B ⊆ Y` fails for `SignedFinset`s: there
exist nonnegative `SignedFinset ℕ`s `X, Y, A, B` with `A ⊆ X`, `B ⊆ Y`, cobordisms
`Y ⟶ X \ A` and `X \ B ⟶ Y`, yet no cobordism `A ⟶ B`. -/
theorem exists_garsiaMilne_b_subset_y_counterexample :
    ∃ X Y A B : SignedFinset ℕ,
      0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ A ∧ 0 ≤ B ∧
        X.pos.Nonempty ∧ Y.pos.Nonempty ∧ A.pos.Nonempty ∧ B.pos.Nonempty ∧
        A ⊆ X ∧ A ≠ X ∧ B ⊆ Y ∧ B ≠ Y ∧
        Nonempty (Y.toSignedSet ⟶ (X \ A).toSignedSet) ∧
        Nonempty ((X \ B).toSignedSet ⟶ Y.toSignedSet) ∧
        IsEmpty (A.toSignedSet ⟶ B.toSignedSet) := by
  let X : SignedFinset ℕ := ofFinset ({0, 1, 2, 3} : Finset ℕ)
  let Y : SignedFinset ℕ := ofFinset ({1, 2, 4} : Finset ℕ)
  let A : SignedFinset ℕ := ofFinset ({0} : Finset ℕ)
  let B : SignedFinset ℕ := ofFinset ({1, 4} : Finset ℕ)
  have hY : Y.toSignedSet.IsUnsigned :=
    (isUnsigned_toSignedSet_iff Y).mpr (isUnsigned_ofFinset _)
  have hXA : (X \ A).toSignedSet.IsUnsigned := by
    rw [isUnsigned_toSignedSet_iff, isUnsigned_iff, sdiff_neg]; decide
  have hXB : (X \ B).toSignedSet.IsUnsigned := by
    rw [isUnsigned_toSignedSet_iff, isUnsigned_iff, sdiff_neg]; decide
  have hcardXA : Fintype.card ↥Y.pos = Fintype.card ↥(X \ A).pos := by
    rw [sdiff_pos]; simp only [Fintype.card_coe]; decide
  have hcardXB : Fintype.card ↥(X \ B).pos = Fintype.card ↥Y.pos := by
    rw [sdiff_pos]; simp only [Fintype.card_coe]; decide
  refine ⟨X, Y, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nonneg_iff_isUnsigned.mpr (isUnsigned_ofFinset _)
  · exact nonneg_iff_isUnsigned.mpr (isUnsigned_ofFinset _)
  · exact nonneg_iff_isUnsigned.mpr (isUnsigned_ofFinset _)
  · exact nonneg_iff_isUnsigned.mpr (isUnsigned_ofFinset _)
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨by decide, Finset.Subset.refl _⟩
  · intro hEq; have hc := congrArg (fun s : SignedFinset ℕ ↦ s.pos.card) hEq; simp [A, X] at hc
  · exact ⟨by decide, Finset.Subset.refl _⟩
  · intro hEq; have hc := congrArg (fun s : SignedFinset ℕ ↦ s.pos.card) hEq; simp [B, Y] at hc
  · exact ⟨(Cobordism.unsignedEquiv hY hXA).symm
      (Fintype.equivOfCardEq hcardXA : ↥Y.pos ≃ ↥(X \ A).pos)⟩
  · exact ⟨(Cobordism.unsignedEquiv hXB hY).symm
      (Fintype.equivOfCardEq hcardXB : ↥(X \ B).pos ≃ ↥Y.pos)⟩
  · refine ⟨fun f ↦ ?_⟩
    have he := eulerChar_eq_of_cobordism f
    have hA : A.toSignedSet.eulerChar = 1 := by
      rw [eulerChar_def, toSignedSet_pos, toSignedSet_neg, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card]
      decide
    have hB : B.toSignedSet.eulerChar = 2 := by
      rw [eulerChar_def, toSignedSet_pos, toSignedSet_neg, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card]
      decide
    omega

/-- One iteration step of the Garsia–Milne involution principle on `↥X` for `A, B ⊆ X` and
matchings `φ : ↥Y ≃ ↥(X \ A)` and `ψ : ↥(X \ B) ≃ ↥Y`. -/
def garsiaMilneStep {α : Type u} [DecidableEq α] {X Y A B : Finset α}
    (φ : ↥Y ≃ ↥(X \ A)) (ψ : ↥(X \ B) ≃ ↥Y) (x : ↥X) : ↥X :=
  if hx : x.1 ∈ B then x
  else
    let z := φ (ψ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)
    ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩

/-- Definitional expansion of `SignedFinset.garsiaMilneStep`. -/
theorem garsiaMilneStep_def {α : Type u} [DecidableEq α] {X Y A B : Finset α}
    (φ : ↥Y ≃ ↥(X \ A)) (ψ : ↥(X \ B) ≃ ↥Y) (x : ↥X) :
    garsiaMilneStep φ ψ x =
      if hx : x.1 ∈ B then x
      else
        let z := φ (ψ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)
        ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ := by
  rfl

@[simp]
theorem garsiaMilneStep_of_mem {α : Type u} [DecidableEq α] {X Y A B : Finset α}
    (φ : ↥Y ≃ ↥(X \ A)) (ψ : ↥(X \ B) ≃ ↥Y) {x : ↥X} (hx : x.1 ∈ B) :
    garsiaMilneStep φ ψ x = x :=
  dite_eq_left hx

@[simp]
theorem garsiaMilneStep_of_notMem {α : Type u} [DecidableEq α] {X Y A B : Finset α}
    (φ : ↥Y ≃ ↥(X \ A)) (ψ : ↥(X \ B) ≃ ↥Y) {x : ↥X} (hx : x.1 ∉ B) :
    garsiaMilneStep φ ψ x =
      ⟨(φ (ψ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)).1,
        (Finset.mem_sdiff.mp (φ (ψ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)).2).1⟩ :=
  dite_eq_right hx

/-- Equivalence between `↥(X \ S)` and `↥(ofFinset X \ ofFinset S).pos`. -/
noncomputable def finsetSdiffEquivPos {α : Type u} [DecidableEq α] (X S : Finset α) :
    ↥(X \ S) ≃ ↥(ofFinset X \ ofFinset S).pos where
  toFun z := ⟨z.1, by simp only [ofFinset_pos, mem_sdiff_pos]; exact Finset.mem_sdiff.mp z.2⟩
  invFun z := ⟨z.1, Finset.mem_sdiff.mpr (by simpa [mem_sdiff_pos] using z.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The signed difference `ofFinset X \ ofFinset S` induces an unsigned `SignedSet`. -/
theorem isUnsigned_ofFinset_sdiff {α : Type u} (X S : Finset α) :
    (ofFinset X \ ofFinset S).toSignedSet.IsUnsigned := by
  rw [isUnsigned_toSignedSet_iff, isUnsigned_iff, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  simp only [mem_sdiff_neg, ofFinset_neg] at hz
  exact Finset.notMem_empty z hz.1

/-- Lifting `Finset` inclusion `A ⊆ X` to `ofFinset A ⊆ ofFinset X`. -/
theorem ofFinset_subset_ofFinset {α : Type u} {A X : Finset α} (h : A ⊆ X) :
    ofFinset A ⊆ ofFinset X :=
  ⟨h, Finset.Subset.refl _⟩

/-- Garsia–Milne matching `↥A ≃ ↥B` for finite subsets `A, B ⊆ X` extracted from
`SignedFinset.involutionPrinciple` on `ofFinset`. -/
noncomputable def garsiaMilneEquiv {α : Type u} [DecidableEq α] {X Y A B : Finset α}
    (hAX : A ⊆ X) (hBX : B ⊆ X) (φ : ↥Y ≃ ↥(X \ A)) (ψ : ↥(X \ B) ≃ ↥Y) :
    ↥A ≃ ↥B :=
  let hA := (isUnsigned_toSignedSet_iff (ofFinset A)).mpr (isUnsigned_ofFinset A)
  let hB := (isUnsigned_toSignedSet_iff (ofFinset B)).mpr (isUnsigned_ofFinset B)
  let hY := (isUnsigned_toSignedSet_iff (ofFinset Y)).mpr (isUnsigned_ofFinset Y)
  let φ' : (ofFinset Y).toSignedSet ⟶ (ofFinset X \ ofFinset A).toSignedSet :=
    (Cobordism.unsignedEquiv hY (isUnsigned_ofFinset_sdiff X A)).symm
      (φ.trans (finsetSdiffEquivPos X A))
  let ψ' : (ofFinset X \ ofFinset B).toSignedSet ⟶ (ofFinset Y).toSignedSet :=
    (Cobordism.unsignedEquiv (isUnsigned_ofFinset_sdiff X B) hY).symm
      ((finsetSdiffEquivPos X B).symm.trans ψ)
  Cobordism.unsignedEquiv hA hB
    (involutionPrinciple (ofFinset_subset_ofFinset hAX) (ofFinset_subset_ofFinset hBX) φ' ψ')

/-- Definitional expansion of `SignedFinset.garsiaMilneEquiv`. -/
theorem garsiaMilneEquiv_def {α : Type u} [DecidableEq α] {X Y A B : Finset α}
    (hAX : A ⊆ X) (hBX : B ⊆ X) (φ : ↥Y ≃ ↥(X \ A)) (ψ : ↥(X \ B) ≃ ↥Y) :
    garsiaMilneEquiv hAX hBX φ ψ =
      Cobordism.unsignedEquiv
        ((isUnsigned_toSignedSet_iff (ofFinset A)).mpr (isUnsigned_ofFinset A))
        ((isUnsigned_toSignedSet_iff (ofFinset B)).mpr (isUnsigned_ofFinset B))
        (involutionPrinciple (ofFinset_subset_ofFinset hAX) (ofFinset_subset_ofFinset hBX)
          ((Cobordism.unsignedEquiv
            ((isUnsigned_toSignedSet_iff (ofFinset Y)).mpr (isUnsigned_ofFinset Y))
            (isUnsigned_ofFinset_sdiff X A)).symm (φ.trans (finsetSdiffEquivPos X A)))
          ((Cobordism.unsignedEquiv
            (isUnsigned_ofFinset_sdiff X B)
            ((isUnsigned_toSignedSet_iff (ofFinset Y)).mpr (isUnsigned_ofFinset Y))).symm
            ((finsetSdiffEquivPos X B).symm.trans ψ))) := by
  rfl

private lemma garsiaMilneEquiv_orbit {α : Type u} [DecidableEq α] {X Y A B : Finset α}
    (hAX : A ⊆ X) (hBX : B ⊆ X) (φ : ↥Y ≃ ↥(X \ A)) (ψ : ↥(X \ B) ≃ ↥Y) (a : ↥A) :
    ∃ hHit : EventuallyHits (fun x : ↥X ↦ x.1 ∈ B) (garsiaMilneStep φ ψ)
        ⟨a.1, hAX a.2⟩,
      garsiaMilneEquiv hAX hBX φ ψ a =
        ⟨(nestUntil (fun x : ↥X ↦ x.1 ∈ B) (garsiaMilneStep φ ψ)
          ⟨a.1, hAX a.2⟩ hHit).1, prop_nestUntil hHit⟩ := by
  let hA := (isUnsigned_toSignedSet_iff (ofFinset A)).mpr (isUnsigned_ofFinset A)
  let hB := (isUnsigned_toSignedSet_iff (ofFinset B)).mpr (isUnsigned_ofFinset B)
  let hY := (isUnsigned_toSignedSet_iff (ofFinset Y)).mpr (isUnsigned_ofFinset Y)
  let hXA := isUnsigned_ofFinset_sdiff X A
  let hXB := isUnsigned_ofFinset_sdiff X B
  let φ' : (ofFinset Y).toSignedSet ⟶ (ofFinset X \ ofFinset A).toSignedSet :=
    (Cobordism.unsignedEquiv hY hXA).symm (φ.trans (finsetSdiffEquivPos X A))
  let ψ' : (ofFinset X \ ofFinset B).toSignedSet ⟶ (ofFinset Y).toSignedSet :=
    (Cobordism.unsignedEquiv hXB hY).symm ((finsetSdiffEquivPos X B).symm.trans ψ)
  let g : (ofFinset Y).toSignedSet.pos → (ofFinset X).toSignedSet.pos :=
    fun y ↦ ⟨(φ y).1, (Finset.mem_sdiff.mp (φ y).2).1⟩
  have hL_inl : ∀ a' : (ofFinset A).toSignedSet.pos,
      (involutionLeft (ofFinset_subset_ofFinset hAX) φ').toEquiv (Sum.inl a') =
        Sum.inr (Sum.inl ⟨a'.1, hAX a'.2⟩) :=
    fun a' ↦ involutionLeft_toEquiv_inl (ofFinset_subset_ofFinset hAX) φ' a'
  have hL_inr : ∀ y : (ofFinset Y).toSignedSet.pos,
      (involutionLeft (ofFinset_subset_ofFinset hAX) φ').toEquiv (Sum.inr (Sum.inr y)) =
        Sum.inr (Sum.inl (g y)) := fun y ↦ by
    have hsym := Cobordism.unsignedEquiv_symm_apply hY hXA (φ.trans (finsetSdiffEquivPos X A))
    have hy : φ'.toEquiv (Sum.inl y) = Sum.inr (finsetSdiffEquivPos X A (φ y)) :=
      (Equiv.congr_fun hsym (Sum.inl y)).trans rfl
    exact involutionLeft_toEquiv_inr_inr_of (ofFinset_subset_ofFinset hAX) φ' hy
  have hR_pos : ∀ (x : (ofFinset X).toSignedSet.pos) (hx : x.1 ∈ B),
      (involutionRight (ofFinset_subset_ofFinset hBX) ψ').toEquiv (Sum.inl (Sum.inl x)) =
        Sum.inr ⟨x.1, hx⟩ :=
    fun x hx ↦ involutionRight_toEquiv_inl_inl_of_mem (ofFinset_subset_ofFinset hBX) ψ' hx
  have hR_neg : ∀ (x : (ofFinset X).toSignedSet.pos) (hx : x.1 ∉ B),
      ∃ y : (ofFinset Y).toSignedSet.pos,
        (involutionRight (ofFinset_subset_ofFinset hBX) ψ').toEquiv (Sum.inl (Sum.inl x)) =
          Sum.inl (Sum.inr y) ∧ g y = garsiaMilneStep φ ψ x := fun x hx ↦ by
    let y : (ofFinset Y).toSignedSet.pos := ψ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hsym :=
      Cobordism.unsignedEquiv_symm_apply hXB hY ((finsetSdiffEquivPos X B).symm.trans ψ)
    have hy : ψ'.toEquiv (Sum.inl ⟨x.1, mem_sdiff_pos.mpr ⟨x.2, hx⟩⟩) = Sum.inr y :=
      (Equiv.congr_fun hsym (Sum.inl ⟨x.1, mem_sdiff_pos.mpr ⟨x.2, hx⟩⟩)).trans rfl
    refine
      ⟨y, involutionRight_toEquiv_inl_inl_of_notMem (ofFinset_subset_ofFinset hBX) ψ' hx hy, ?_⟩
    rw [garsiaMilneStep_of_notMem φ ψ hx]; rfl
  have heq : garsiaMilneEquiv hAX hBX φ ψ a =
      Cobordism.unsignedEquiv hA hB
        (involutionLeft (ofFinset_subset_ofFinset hAX) φ' ≫
          involutionRight (ofFinset_subset_ofFinset hBX) ψ') a := rfl
  rw [heq]
  exact involutionPrinciple_orbit_step_lemma hA hB
    (involutionLeft (ofFinset_subset_ofFinset hAX) φ')
    (involutionRight (ofFinset_subset_ofFinset hBX) ψ')
    (fun a' ↦ ⟨a'.1, hAX a'.2⟩) (fun x : ↥X ↦ x.1 ∈ B) (fun x hx ↦ ⟨x.1, hx⟩)
    (garsiaMilneStep φ ψ) g hL_inl hL_inr hR_pos hR_neg a

/-- Iterating `SignedFinset.garsiaMilneStep φ ψ` from any `a : ↥A` eventually hits `B`. -/
theorem eventuallyHits_garsiaMilneStep {α : Type u} [DecidableEq α] {X Y A B : Finset α}
    (hAX : A ⊆ X) (hBX : B ⊆ X) (φ : ↥Y ≃ ↥(X \ A)) (ψ : ↥(X \ B) ≃ ↥Y) (a : ↥A) :
    EventuallyHits (fun x : ↥X ↦ x.1 ∈ B) (garsiaMilneStep φ ψ) ⟨a.1, hAX a.2⟩ :=
  (garsiaMilneEquiv_orbit hAX hBX φ ψ a).1

/-- Evaluating `SignedFinset.garsiaMilneEquiv hAX hBX φ ψ a` inside `↥X` equals
`nestUntil` along `SignedFinset.garsiaMilneStep φ ψ`. -/
theorem coe_garsiaMilneEquiv_apply {α : Type u} [DecidableEq α] {X Y A B : Finset α}
    (hAX : A ⊆ X) (hBX : B ⊆ X) (φ : ↥Y ≃ ↥(X \ A)) (ψ : ↥(X \ B) ≃ ↥Y) (a : ↥A) :
    (⟨(garsiaMilneEquiv hAX hBX φ ψ a).1, hBX (garsiaMilneEquiv hAX hBX φ ψ a).2⟩ : ↥X) =
      nestUntil (fun x : ↥X ↦ x.1 ∈ B) (garsiaMilneStep φ ψ) ⟨a.1, hAX a.2⟩
        (eventuallyHits_garsiaMilneStep hAX hBX φ ψ a) := by
  obtain ⟨hHit, hEq⟩ := garsiaMilneEquiv_orbit hAX hBX φ ψ a
  rw [hEq]

/-- Ambient-element evaluation of `SignedFinset.garsiaMilneEquiv hAX hBX φ ψ a`. -/
theorem val_garsiaMilneEquiv_apply {α : Type u} [DecidableEq α] {X Y A B : Finset α}
    (hAX : A ⊆ X) (hBX : B ⊆ X) (φ : ↥Y ≃ ↥(X \ A)) (ψ : ↥(X \ B) ≃ ↥Y) (a : ↥A) :
    (garsiaMilneEquiv hAX hBX φ ψ a : α) =
      ((nestUntil (fun x : ↥X ↦ x.1 ∈ B) (garsiaMilneStep φ ψ) ⟨a.1, hAX a.2⟩
        (eventuallyHits_garsiaMilneStep hAX hBX φ ψ a) : ↥X) : α) :=
  congrArg Subtype.val (coe_garsiaMilneEquiv_apply hAX hBX φ ψ a)

end SignedFinset

/-! ### Part 4: Type/Set Garsia–Milne Involution Principle & Manufactured Involutions -/

section GarsiaMilneSet

open SignedSet

/-- Counterexample witnessing that replacing `B ⊂ X` with `B ⊂ Y` can fail to produce a matching
`↥A ≃ ↥B`: there exist nonempty finite sets `X, Y` and nonempty strict subsets `A ⊂ X`, `B ⊂ Y`
with `↥Y ≃ ↥(X \ A)` and `↥(X \ B) ≃ ↥Y` while `↥A ≃ ↥B` is empty. -/
theorem exists_garsiaMilne_b_subset_y_counterexample :
    ∃ X Y A B : Finset ℕ,
      X.Nonempty ∧ Y.Nonempty ∧ A.Nonempty ∧ B.Nonempty ∧
        A ⊂ X ∧ B ⊂ Y ∧
        Nonempty (↥Y ≃ ↥(X \ A)) ∧ Nonempty (↥(X \ B) ≃ ↥Y) ∧ IsEmpty (↥A ≃ ↥B) := by
  let X : Finset ℕ := {0, 1, 2, 3}
  let Y : Finset ℕ := {1, 2, 4}
  let A : Finset ℕ := {0}
  let B : Finset ℕ := {1, 4}
  have hcardXA : Fintype.card ↥Y = Fintype.card ↥(X \ A) := by decide
  have hcardXB : Fintype.card ↥(X \ B) = Fintype.card ↥Y := by decide
  refine ⟨X, Y, A, B, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨Fintype.equivOfCardEq hcardXA⟩, ⟨Fintype.equivOfCardEq hcardXB⟩, ⟨fun e ↦ ?_⟩⟩
  have hc := Fintype.card_congr e
  simp only [Fintype.card_coe] at hc
  revert hc
  decide

/-- Single iteration step of the Garsia–Milne involution principle on `X` for subsets `A, B : Set X`
and matchings `φ : Y ≃ ↥(Aᶜ)` and `ψ : ↥(Bᶜ) ≃ Y`. -/
noncomputable def garsiaMilneStep {X Y : Type*} {A B : Set X}
    (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) (x : X) : X := by
  classical
  exact if hx : x ∈ B then x else (φ (ψ ⟨x, hx⟩) : X)

/-- Definitional expansion of `garsiaMilneStep`. -/
theorem garsiaMilneStep_def {X Y : Type*} {A B : Set X}
    (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) (x : X) :
    garsiaMilneStep φ ψ x =
      @dite X (x ∈ B) (Classical.propDecidable _) (fun _ ↦ x) (fun hx ↦ (φ (ψ ⟨x, hx⟩) : X)) := by
  classical
  rfl

@[simp]
theorem garsiaMilneStep_of_mem {X Y : Type*} {A B : Set X}
    (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) {x : X} (hx : x ∈ B) :
    garsiaMilneStep φ ψ x = x := by
  classical
  rw [garsiaMilneStep_def, dite_eq_left hx]

@[simp]
theorem garsiaMilneStep_of_notMem {X Y : Type*} {A B : Set X}
    (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) {x : X} (hx : x ∉ B) :
    garsiaMilneStep φ ψ x = (φ (ψ ⟨x, hx⟩) : X) := by
  classical
  rw [garsiaMilneStep_def, dite_eq_right hx]

/-- Garsia–Milne matching `↥A ≃ ↥B` for finite types `X, Y`, subsets `A, B : Set X`, and
matchings `φ : Y ≃ ↥(Aᶜ)`, `ψ : ↥(Bᶜ) ≃ Y`, extracted from `SignedSubset.involutionPrinciple`. -/
noncomputable def garsiaMilneEquiv {X Y : Type u} [Finite X] [Finite Y] {A B : Set X}
    (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) : ↥A ≃ ↥B :=
  let SX := SignedSet.ofUnsigned (.of X)
  let SY := SignedSet.ofUnsigned (.of Y)
  let SA : SignedSubset SX := ⟨A, ∅⟩
  let SB : SignedSubset SX := ⟨B, ∅⟩
  let hSX := SignedSet.isUnsigned_ofUnsigned (.of X)
  let hSY := SignedSet.isUnsigned_ofUnsigned (.of Y)
  let φHom : SY ⟶ (⊤ \ SA).toSignedSet :=
    (Cobordism.unsignedEquiv hSY (SignedSubset.isUnsigned_toSignedSet hSX (⊤ \ SA))).symm
      (φ.trans (Set.equivOfEq (Set.compl_eq_univ_sdiff A)))
  let ψHom : (⊤ \ SB).toSignedSet ⟶ SY :=
    (Cobordism.unsignedEquiv (SignedSubset.isUnsigned_toSignedSet hSX (⊤ \ SB)) hSY).symm
      ((Set.equivOfEq (Set.compl_eq_univ_sdiff B).symm).trans ψ)
  Cobordism.unsignedEquiv
    (SignedSubset.isUnsigned_toSignedSet hSX SA)
    (SignedSubset.isUnsigned_toSignedSet hSX SB)
    (SignedSubset.involutionPrinciple φHom ψHom)

/-- Definitional expansion of `garsiaMilneEquiv`. -/
theorem garsiaMilneEquiv_def {X Y : Type u} [Finite X] [Finite Y] {A B : Set X}
    (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) :
    garsiaMilneEquiv φ ψ =
      Cobordism.unsignedEquiv
        (SignedSubset.isUnsigned_toSignedSet (SignedSet.isUnsigned_ofUnsigned (.of X)) ⟨A, ∅⟩)
        (SignedSubset.isUnsigned_toSignedSet (SignedSet.isUnsigned_ofUnsigned (.of X)) ⟨B, ∅⟩)
        (SignedSubset.involutionPrinciple
          ((Cobordism.unsignedEquiv
            (SignedSet.isUnsigned_ofUnsigned (.of Y))
            (SignedSubset.isUnsigned_toSignedSet (SignedSet.isUnsigned_ofUnsigned (.of X))
              (⊤ \ (⟨A, ∅⟩ : SignedSubset (SignedSet.ofUnsigned (.of X)))))).symm
            (φ.trans (Set.equivOfEq (Set.compl_eq_univ_sdiff A))))
          ((Cobordism.unsignedEquiv
            (SignedSubset.isUnsigned_toSignedSet (SignedSet.isUnsigned_ofUnsigned (.of X))
              (⊤ \ (⟨B, ∅⟩ : SignedSubset (SignedSet.ofUnsigned (.of X)))))
            (SignedSet.isUnsigned_ofUnsigned (.of Y))).symm
            ((Set.equivOfEq (Set.compl_eq_univ_sdiff B).symm).trans ψ))) := by
  rfl

private lemma garsiaMilneEquiv_orbit {X Y : Type u} [Finite X] [Finite Y] {A B : Set X}
    (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) (a : ↥A) :
    ∃ hHit : EventuallyHits (· ∈ B) (garsiaMilneStep φ ψ) (a : X),
      garsiaMilneEquiv φ ψ a =
        ⟨nestUntil (· ∈ B) (garsiaMilneStep φ ψ) (a : X) hHit,
          prop_nestUntil hHit⟩ := by
  let SX := SignedSet.ofUnsigned (.of X)
  let SY := SignedSet.ofUnsigned (.of Y)
  let SA : SignedSubset SX := ⟨A, ∅⟩
  let SB : SignedSubset SX := ⟨B, ∅⟩
  let hSX := SignedSet.isUnsigned_ofUnsigned (.of X)
  let hSY := SignedSet.isUnsigned_ofUnsigned (.of Y)
  let hSA := SignedSubset.isUnsigned_toSignedSet hSX SA
  let hSB := SignedSubset.isUnsigned_toSignedSet hSX SB
  let hTopA := SignedSubset.isUnsigned_toSignedSet hSX (⊤ \ SA)
  let hTopB := SignedSubset.isUnsigned_toSignedSet hSX (⊤ \ SB)
  let eTopA : ↥(Aᶜ) ≃ ↥(⊤ \ SA).pos := Set.equivOfEq (Set.compl_eq_univ_sdiff A)
  let eTopB : ↥(⊤ \ SB).pos ≃ ↥(Bᶜ) := Set.equivOfEq (Set.compl_eq_univ_sdiff B).symm
  let φHom : SY ⟶ (⊤ \ SA).toSignedSet :=
    (Cobordism.unsignedEquiv hSY hTopA).symm (φ.trans eTopA)
  let ψHom : (⊤ \ SB).toSignedSet ⟶ SY :=
    (Cobordism.unsignedEquiv hTopB hSY).symm (eTopB.trans ψ)
  have hL_inl : ∀ a' : SA.toSignedSet.pos,
      (SignedSubset.involutionLeft φHom).toEquiv (Sum.inl a') = Sum.inr (Sum.inl a'.1) :=
    fun a' ↦ SignedSubset.involutionLeft_toEquiv_inl φHom a'
  have hL_inr : ∀ y : Y,
      (SignedSubset.involutionLeft φHom).toEquiv (Sum.inr (Sum.inr y)) =
        Sum.inr (Sum.inl (φ y : X)) := fun y ↦ by
    have hsym := Cobordism.unsignedEquiv_symm_apply hSY hTopA (φ.trans eTopA)
    have hy : φHom.toEquiv (Sum.inl y) = Sum.inr (eTopA (φ y)) :=
      (Equiv.congr_fun hsym (Sum.inl y)).trans rfl
    exact SignedSubset.involutionLeft_toEquiv_inr_inr_of φHom hy
  have hR_pos : ∀ (x : X) (hx : x ∈ B),
      (SignedSubset.involutionRight ψHom).toEquiv (Sum.inl (Sum.inl x)) = Sum.inr ⟨x, hx⟩ :=
    fun x hx ↦ SignedSubset.involutionRight_toEquiv_inl_inl_of_mem ψHom hx
  have hR_neg : ∀ (x : X) (hx : x ∉ B),
      ∃ y : Y,
        (SignedSubset.involutionRight ψHom).toEquiv (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inr y) ∧
        (φ y : X) = garsiaMilneStep φ ψ x := fun x hx ↦ by
    let y : Y := ψ ⟨x, hx⟩
    have hsym := Cobordism.unsignedEquiv_symm_apply hTopB hSY (eTopB.trans ψ)
    have hy : ψHom.toEquiv (Sum.inl ⟨x, Set.mem_univ x, hx⟩) = Sum.inr y :=
      (Equiv.congr_fun hsym (Sum.inl ⟨x, Set.mem_univ x, hx⟩)).trans rfl
    refine ⟨y, SignedSubset.involutionRight_toEquiv_inl_inl_of_notMem ψHom hx hy, ?_⟩
    rw [garsiaMilneStep_of_notMem φ ψ hx]
  have heq : garsiaMilneEquiv φ ψ a =
      Cobordism.unsignedEquiv hSA hSB
        (SignedSubset.involutionLeft φHom ≫ SignedSubset.involutionRight ψHom) a := rfl
  rw [heq]
  exact involutionPrinciple_orbit_step_lemma hSA hSB
    (SignedSubset.involutionLeft φHom) (SignedSubset.involutionRight ψHom)
    Subtype.val (· ∈ B) (fun x hx ↦ ⟨x, hx⟩) (garsiaMilneStep φ ψ) (fun y ↦ (φ y : X))
    hL_inl hL_inr hR_pos hR_neg a

/-- Iterating `garsiaMilneStep φ ψ` from any `a : ↥A` eventually lands in `B`. -/
theorem eventuallyHits_garsiaMilneStep {X Y : Type u} [Finite X] [Finite Y] {A B : Set X}
    (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) (a : ↥A) :
    EventuallyHits (· ∈ B) (garsiaMilneStep φ ψ) (a : X) :=
  (garsiaMilneEquiv_orbit φ ψ a).1

/-- Orbit evaluation formula for `garsiaMilneEquiv`: the matched element
`(garsiaMilneEquiv φ ψ a : X)` equals `nestUntil (· ∈ B) (garsiaMilneStep φ ψ) (a : X)`.
-/
theorem coe_garsiaMilneEquiv_apply {X Y : Type u} [Finite X] [Finite Y] {A B : Set X}
    (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) (a : ↥A) :
    ((garsiaMilneEquiv φ ψ a : ↥B) : X) =
      nestUntil (· ∈ B) (garsiaMilneStep φ ψ) (a : X)
        (eventuallyHits_garsiaMilneStep φ ψ a) := by
  obtain ⟨hHit, hEq⟩ := garsiaMilneEquiv_orbit φ ψ a
  exact congrArg Subtype.val hEq

/-- Exchanging `(A, B, φ, ψ)` with `(B, A, ψ.symm, φ.symm)` gives the inverse matching
`(garsiaMilneEquiv φ ψ).symm = garsiaMilneEquiv ψ.symm φ.symm`. -/
theorem garsiaMilneEquiv_symm {X Y : Type u} [Finite X] [Finite Y] {A B : Set X}
    (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) :
    (garsiaMilneEquiv φ ψ).symm = garsiaMilneEquiv ψ.symm φ.symm := by
  apply Equiv.ext
  intro b
  rw [Equiv.symm_apply_eq]
  let a' := garsiaMilneEquiv ψ.symm φ.symm b
  let hHit' := eventuallyHits_garsiaMilneStep ψ.symm φ.symm b
  let n := hittingTime (· ∈ A) (garsiaMilneStep ψ.symm φ.symm) (b : X) hHit'
  let x : ℕ → X := fun k ↦ (garsiaMilneStep ψ.symm φ.symm)^[k] (b : X)
  have ha' : (a' : X) = x n := by
    dsimp only [a', x, n]
    rw [coe_garsiaMilneEquiv_apply, nestUntil_def]
  have hHit := eventuallyHits_garsiaMilneStep φ ψ a'
  suffices hval : ((garsiaMilneEquiv φ ψ a' : ↥B) : X) = (b : X) from Subtype.ext hval.symm
  rw [coe_garsiaMilneEquiv_apply]
  cases hn : n with
  | zero =>
    refine (nestUntil_eq_iff hHit).mpr
      ⟨0, ?_, b.2, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    rw [Function.iterate_zero_apply, ha', hn]
    rfl
  | succ m =>
    have hltA : ∀ k ≤ m, x k ∉ A := fun k hk ↦
      not_prop_iterate_lt_hittingTime (h := hHit') (by omega)
    have hstep_fwd : ∀ (k : ℕ) (hk : k ≤ m),
        x (k + 1) = (ψ.symm (φ.symm ⟨x k, hltA k hk⟩) : X) := fun k hk ↦ by
      dsimp only [x]
      rw [Function.iterate_succ_apply', garsiaMilneStep_of_notMem _ _ (hltA k hk)]
    have hnotB : ∀ k ≤ m, x (k + 1) ∉ B := fun k hk ↦ by
      rw [hstep_fwd k hk]
      exact (ψ.symm (φ.symm ⟨x k, hltA k hk⟩)).2
    have hstep_back : ∀ k ≤ m, garsiaMilneStep φ ψ (x (k + 1)) = x k := fun k hk ↦ by
      rw [garsiaMilneStep_of_notMem _ _ (hnotB k hk)]
      have hψ : ψ ⟨x (k + 1), hnotB k hk⟩ = φ.symm ⟨x k, hltA k hk⟩ := by
        rw [← Equiv.eq_symm_apply]
        exact Subtype.ext (hstep_fwd k hk)
      rw [hψ, Equiv.apply_symm_apply]
    have hiter_back :
        ∀ j ≤ m + 1, (garsiaMilneStep φ ψ)^[j] (x (m + 1)) = x (m + 1 - j) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), hsub,
          hstep_back (m - j) (Nat.sub_le m j)]
        congr 1
        omega
    refine (nestUntil_eq_iff hHit).mpr ⟨m + 1, ?_, b.2, fun j hj ↦ ?_⟩
    · rw [ha', hn, hiter_back (m + 1) le_rfl, Nat.sub_self]; rfl
    · have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [ha', hn, hiter_back j (Nat.le_of_lt hj), hsub]
      exact hnotB (m - j) (Nat.sub_le m j)

/-! ### Manufactured Involutions `Φ` and `Ψ` -/

section Manufactured

variable {X : Type u} {Y : Type v} {A B : Set X}

/-- Manufactured involution `Φ = id(A) + φ + φ⁻¹` on `X ⊕ Y` induced by `φ : Y ≃ ↥(Aᶜ)`. -/
noncomputable def manufacturedPhi (φ : Y ≃ ↥(Aᶜ)) : X ⊕ Y ≃ X ⊕ Y := by
  classical
  exact
    { toFun := fun
        | Sum.inl x => if hx : x ∈ A then Sum.inl x else Sum.inr (φ.symm ⟨x, hx⟩)
        | Sum.inr y => Sum.inl (φ y : X)
      invFun := fun
        | Sum.inl x => if hx : x ∈ A then Sum.inl x else Sum.inr (φ.symm ⟨x, hx⟩)
        | Sum.inr y => Sum.inl (φ y : X)
      left_inv := fun z ↦ by
        rcases z with x | y
        · by_cases hx : x ∈ A <;> simp [hx]
        · simp [show (φ y : X) ∉ A from (φ y).2]
      right_inv := fun z ↦ by
        rcases z with x | y
        · by_cases hx : x ∈ A <;> simp [hx]
        · simp [show (φ y : X) ∉ A from (φ y).2] }

/-- Definitional expansion of `manufacturedPhi`. -/
theorem manufacturedPhi_def (φ : Y ≃ ↥(Aᶜ)) (z : X ⊕ Y) :
    manufacturedPhi φ z =
      match z with
      | Sum.inl x =>
        @dite (X ⊕ Y) (x ∈ A) (Classical.propDecidable _)
          (fun _ ↦ Sum.inl x) (fun hx ↦ Sum.inr (φ.symm ⟨x, hx⟩))
      | Sum.inr y => Sum.inl (φ y : X) := by
  classical
  cases z <;> rfl

@[simp]
theorem manufacturedPhi_inl_of_mem (φ : Y ≃ ↥(Aᶜ)) {x : X} (hx : x ∈ A) :
    manufacturedPhi φ (Sum.inl x) = Sum.inl x := by
  classical
  rw [manufacturedPhi_def]; dsimp only; exact dite_eq_left hx

@[simp]
theorem manufacturedPhi_inl_of_notMem (φ : Y ≃ ↥(Aᶜ)) {x : X} (hx : x ∉ A) :
    manufacturedPhi φ (Sum.inl x) = Sum.inr (φ.symm ⟨x, hx⟩) := by
  classical
  rw [manufacturedPhi_def]; dsimp only; exact dite_eq_right hx

@[simp]
theorem manufacturedPhi_inr (φ : Y ≃ ↥(Aᶜ)) (y : Y) :
    manufacturedPhi φ (Sum.inr y) = Sum.inl (φ y : X) := by
  rw [manufacturedPhi_def]

@[simp]
theorem manufacturedPhi_symm (φ : Y ≃ ↥(Aᶜ)) :
    (manufacturedPhi φ).symm = manufacturedPhi φ := by
  ext z
  rw [Equiv.symm_apply_eq]
  rcases z with x | y
  · by_cases hx : x ∈ A <;> simp [hx]
  · rw [manufacturedPhi_inr, manufacturedPhi_inl_of_notMem φ (φ y).2, Equiv.symm_apply_apply]

@[simp]
theorem manufacturedPhi_apply_self (φ : Y ≃ ↥(Aᶜ)) (z : X ⊕ Y) :
    manufacturedPhi φ (manufacturedPhi φ z) = z := by
  conv_lhs => arg 1; rw [← manufacturedPhi_symm]
  exact (manufacturedPhi φ).symm_apply_apply z

/-- The manufactured matching `Φ` is an involution: `Φ.trans Φ = Equiv.refl (X ⊕ Y)`. -/
theorem manufacturedPhi_trans_self (φ : Y ≃ ↥(Aᶜ)) :
    (manufacturedPhi φ).trans (manufacturedPhi φ) = Equiv.refl (X ⊕ Y) :=
  Equiv.ext (manufacturedPhi_apply_self φ)

/-- Fixed points of `Φ` are precisely elements `Sum.inl x` with `x ∈ A`. -/
theorem manufacturedPhi_eq_self_iff (φ : Y ≃ ↥(Aᶜ)) (z : X ⊕ Y) :
    manufacturedPhi φ z = z ↔ ∃ x ∈ A, z = Sum.inl x := by
  rcases z with x | y
  · by_cases hx : x ∈ A <;> simp [hx]
  · simp

/-- Manufactured involution `Ψ = id(B) + ψ + ψ⁻¹` on `X ⊕ Y` induced by `ψ : ↥(Bᶜ) ≃ Y`. -/
noncomputable def manufacturedPsi (ψ : ↥(Bᶜ) ≃ Y) : X ⊕ Y ≃ X ⊕ Y := by
  classical
  exact
    { toFun := fun
        | Sum.inl x => if hx : x ∈ B then Sum.inl x else Sum.inr (ψ ⟨x, hx⟩)
        | Sum.inr y => Sum.inl (ψ.symm y : X)
      invFun := fun
        | Sum.inl x => if hx : x ∈ B then Sum.inl x else Sum.inr (ψ ⟨x, hx⟩)
        | Sum.inr y => Sum.inl (ψ.symm y : X)
      left_inv := fun z ↦ by
        rcases z with x | y
        · by_cases hx : x ∈ B <;> simp [hx]
        · simp [show (ψ.symm y : X) ∉ B from (ψ.symm y).2]
      right_inv := fun z ↦ by
        rcases z with x | y
        · by_cases hx : x ∈ B <;> simp [hx]
        · simp [show (ψ.symm y : X) ∉ B from (ψ.symm y).2] }

/-- Definitional expansion of `manufacturedPsi`. -/
theorem manufacturedPsi_def (ψ : ↥(Bᶜ) ≃ Y) (z : X ⊕ Y) :
    manufacturedPsi ψ z =
      match z with
      | Sum.inl x =>
        @dite (X ⊕ Y) (x ∈ B) (Classical.propDecidable _)
          (fun _ ↦ Sum.inl x) (fun hx ↦ Sum.inr (ψ ⟨x, hx⟩))
      | Sum.inr y => Sum.inl (ψ.symm y : X) := by
  classical
  cases z <;> rfl

@[simp]
theorem manufacturedPsi_inl_of_mem (ψ : ↥(Bᶜ) ≃ Y) {x : X} (hx : x ∈ B) :
    manufacturedPsi ψ (Sum.inl x) = Sum.inl x := by
  classical
  rw [manufacturedPsi_def]; dsimp only; exact dite_eq_left hx

@[simp]
theorem manufacturedPsi_inl_of_notMem (ψ : ↥(Bᶜ) ≃ Y) {x : X} (hx : x ∉ B) :
    manufacturedPsi ψ (Sum.inl x) = Sum.inr (ψ ⟨x, hx⟩) := by
  classical
  rw [manufacturedPsi_def]; dsimp only; exact dite_eq_right hx

@[simp]
theorem manufacturedPsi_inr (ψ : ↥(Bᶜ) ≃ Y) (y : Y) :
    manufacturedPsi ψ (Sum.inr y) = Sum.inl (ψ.symm y : X) := by
  rw [manufacturedPsi_def]

@[simp]
theorem manufacturedPsi_symm (ψ : ↥(Bᶜ) ≃ Y) :
    (manufacturedPsi ψ).symm = manufacturedPsi ψ := by
  ext z
  rw [Equiv.symm_apply_eq]
  rcases z with x | y
  · by_cases hx : x ∈ B <;> simp [hx]
  · rw [manufacturedPsi_inr, manufacturedPsi_inl_of_notMem ψ (ψ.symm y).2, Equiv.apply_symm_apply]

@[simp]
theorem manufacturedPsi_apply_self (ψ : ↥(Bᶜ) ≃ Y) (z : X ⊕ Y) :
    manufacturedPsi ψ (manufacturedPsi ψ z) = z := by
  conv_lhs => arg 1; rw [← manufacturedPsi_symm]
  exact (manufacturedPsi ψ).symm_apply_apply z

/-- The manufactured matching `Ψ` is an involution: `Ψ.trans Ψ = Equiv.refl (X ⊕ Y)`. -/
theorem manufacturedPsi_trans_self (ψ : ↥(Bᶜ) ≃ Y) :
    (manufacturedPsi ψ).trans (manufacturedPsi ψ) = Equiv.refl (X ⊕ Y) :=
  Equiv.ext (manufacturedPsi_apply_self ψ)

/-- Fixed points of `Ψ` are precisely elements `Sum.inl x` with `x ∈ B`. -/
theorem manufacturedPsi_eq_self_iff (ψ : ↥(Bᶜ) ≃ Y) (z : X ⊕ Y) :
    manufacturedPsi ψ z = z ↔ ∃ x ∈ B, z = Sum.inl x := by
  rcases z with x | y
  · by_cases hx : x ∈ B <;> simp [hx]
  · simp

/-- Exchanging `φ` with `ψ.symm` identifies `manufacturedPhi ψ.symm` with `manufacturedPsi ψ`. -/
theorem manufacturedPhi_symm_eq_manufacturedPsi (ψ : ↥(Bᶜ) ≃ Y) :
    manufacturedPhi ψ.symm = manufacturedPsi ψ := by
  ext z
  rcases z with x | y
  · by_cases hx : x ∈ B <;> simp [hx]
  · simp

/-- Exchanging `ψ` with `φ.symm` identifies `manufacturedPsi φ.symm` with `manufacturedPhi φ`. -/
theorem manufacturedPsi_symm_eq_manufacturedPhi (φ : Y ≃ ↥(Aᶜ)) :
    manufacturedPsi φ.symm = manufacturedPhi φ := by
  ext z
  rcases z with x | y
  · by_cases hx : x ∈ A <;> simp [hx]
  · simp

private lemma manufacturedPhiPsi_iterate_of_lt (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) (x₀ : X)
    {k : ℕ} (hlt : ∀ j < k, (garsiaMilneStep φ ψ)^[j] x₀ ∉ B) :
    (fun z : X ⊕ Y ↦ manufacturedPhi φ (manufacturedPsi ψ z))^[k] (Sum.inl x₀) =
      Sum.inl ((garsiaMilneStep φ ψ)^[k] x₀) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := hlt k (Nat.lt_succ_self k)
    rw [Function.iterate_succ_apply', ih (fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj)),
      manufacturedPsi_inl_of_notMem ψ hk, manufacturedPhi_inr,
      Function.iterate_succ_apply', garsiaMilneStep_of_notMem φ ψ hk]

end Manufactured

section ManufacturedEval

variable {X Y : Type u} [Finite X] [Finite Y] {A B : Set X}

/-- Iterating `Φ ∘ Ψ` from `Sum.inl a` eventually hits a fixed point of `Ψ`. -/
theorem eventuallyHits_manufacturedPhiPsi (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) (a : ↥A) :
    EventuallyHits (fun z ↦ manufacturedPsi ψ z = z)
      (fun z ↦ manufacturedPhi φ (manufacturedPsi ψ z)) (Sum.inl (a : X)) := by
  have hHit := eventuallyHits_garsiaMilneStep φ ψ a
  let n := hittingTime (· ∈ B) (garsiaMilneStep φ ψ) (a : X) hHit
  refine (eventuallyHits_iff _ _ _).mpr ⟨n, ?_⟩
  rw [manufacturedPhiPsi_iterate_of_lt φ ψ (a : X)
    (fun _ hj ↦ not_prop_iterate_lt_hittingTime hj)]
  exact manufacturedPsi_inl_of_mem ψ (hittingTime_spec _ _ _ hHit)

/-- Forward evaluation of `garsiaMilneEquiv` via `nestUntil` along the
manufactured involutions `Φ` and `Ψ`. -/
theorem inl_garsiaMilneEquiv_apply (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) (a : ↥A) :
    Sum.inl ((garsiaMilneEquiv φ ψ a : ↥B) : X) =
      nestUntil (fun z ↦ manufacturedPsi ψ z = z)
        (fun z ↦ manufacturedPhi φ (manufacturedPsi ψ z)) (Sum.inl (a : X))
        (eventuallyHits_manufacturedPhiPsi φ ψ a) := by
  have hHit := eventuallyHits_garsiaMilneStep φ ψ a
  let n := hittingTime (· ∈ B) (garsiaMilneStep φ ψ) (a : X) hHit
  have hn : (garsiaMilneStep φ ψ)^[n] (a : X) ∈ B := hittingTime_spec _ _ _ hHit
  have hlt : ∀ j < n, (garsiaMilneStep φ ψ)^[j] (a : X) ∉ B := fun _ hj ↦
    not_prop_iterate_lt_hittingTime hj
  rw [coe_garsiaMilneEquiv_apply, nestUntil_def]
  symm
  refine (nestUntil_eq_iff (eventuallyHits_manufacturedPhiPsi φ ψ a)).mpr
    ⟨n, manufacturedPhiPsi_iterate_of_lt φ ψ (a : X) hlt,
      manufacturedPsi_inl_of_mem ψ hn, fun k hk ↦ ?_⟩
  rw [manufacturedPhiPsi_iterate_of_lt φ ψ (a : X) (fun j hj ↦ hlt j (lt_trans hj hk)),
    manufacturedPsi_eq_self_iff]
  rintro ⟨x, hx, heq⟩
  exact hlt k hk (Sum.inl.inj heq ▸ hx)

/-- Iterating `Ψ ∘ Φ` from `Sum.inl b` eventually hits a fixed point of `Φ`. -/
theorem eventuallyHits_manufacturedPsiPhi (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) (b : ↥B) :
    EventuallyHits (fun z ↦ manufacturedPhi φ z = z)
      (fun z ↦ manufacturedPsi ψ (manufacturedPhi φ z)) (Sum.inl (b : X)) := by
  simpa only [manufacturedPhi_symm_eq_manufacturedPsi, manufacturedPsi_symm_eq_manufacturedPhi]
    using eventuallyHits_manufacturedPhiPsi ψ.symm φ.symm b

/-- Inverse evaluation of `(garsiaMilneEquiv φ ψ).symm` via `nestUntil` obtained by
exchanging `Φ` and `Ψ`. -/
theorem inl_garsiaMilneEquiv_symm_apply (φ : Y ≃ ↥(Aᶜ)) (ψ : ↥(Bᶜ) ≃ Y) (b : ↥B) :
    Sum.inl (((garsiaMilneEquiv φ ψ).symm b : ↥A) : X) =
      nestUntil (fun z ↦ manufacturedPhi φ z = z)
        (fun z ↦ manufacturedPsi ψ (manufacturedPhi φ z)) (Sum.inl (b : X))
        (eventuallyHits_manufacturedPsiPhi φ ψ b) := by
  have h := inl_garsiaMilneEquiv_apply ψ.symm φ.symm b
  simpa only [garsiaMilneEquiv_symm, manufacturedPhi_symm_eq_manufacturedPsi,
    manufacturedPsi_symm_eq_manufacturedPhi] using h

end ManufacturedEval

/-! ### Part 5: Concrete Multi-Step Combinatorial Benchmark -/

namespace GarsiaMilneBenchmark

/-- Subset `{0, 1}` inside `Fin 5`. -/
@[expose]
def setA : Set (Fin 5) := {x | x = 0 ∨ x = 1}

/-- Subset `{3, 4}` inside `Fin 5`. -/
@[expose]
def setB : Set (Fin 5) := {x | x = 3 ∨ x = 4}

/-- Explicit bijection `Fin 3 ≃ ↥(setAᶜ)` sending `y ↦ y + 2` (`0 ↦ 2`, `1 ↦ 3`, `2 ↦ 4`). -/
def phi : Fin 3 ≃ ↥(setAᶜ) where
  toFun y := ⟨⟨y.1 + 2, by omega⟩, by
    rintro (h | h) <;> have hv := congrArg Fin.val h <;> simp at hv⟩
  invFun x := ⟨x.1.1 - 2, by
    have h0 : x.1.1 ≠ 0 := fun h ↦ x.2 (Or.inl (Fin.ext h))
    have h1 : x.1.1 ≠ 1 := fun h ↦ x.2 (Or.inr (Fin.ext h))
    omega⟩
  left_inv y := Fin.ext (by simp)
  right_inv x := by
    apply Subtype.ext; apply Fin.ext
    have h0 : x.1.1 ≠ 0 := fun h ↦ x.2 (Or.inl (Fin.ext h))
    have h1 : x.1.1 ≠ 1 := fun h ↦ x.2 (Or.inr (Fin.ext h))
    dsimp only; omega

/-- Explicit bijection `↥(setBᶜ) ≃ Fin 3` embedding `{0, 1, 2} ⊆ Fin 5` into `Fin 3`. -/
def psi : ↥(setBᶜ) ≃ Fin 3 where
  toFun x := ⟨x.1.1, by
    have h3 : x.1.1 ≠ 3 := fun h ↦ x.2 (Or.inl (Fin.ext h))
    have h4 : x.1.1 ≠ 4 := fun h ↦ x.2 (Or.inr (Fin.ext h))
    omega⟩
  invFun y := ⟨⟨y.1, by omega⟩, by
    rintro (h | h) <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma notMem_setB_zero : (0 : Fin 5) ∉ setB := by rintro (h | h) <;> cases h
private lemma notMem_setB_one : (1 : Fin 5) ∉ setB := by rintro (h | h) <;> cases h
private lemma notMem_setB_two : (2 : Fin 5) ∉ setB := by rintro (h | h) <;> cases h

private lemma step_zero : garsiaMilneStep phi psi 0 = 2 := by
  rw [garsiaMilneStep_of_notMem phi psi notMem_setB_zero]; exact Fin.ext rfl

private lemma step_one : garsiaMilneStep phi psi 1 = 3 := by
  rw [garsiaMilneStep_of_notMem phi psi notMem_setB_one]; exact Fin.ext rfl

private lemma step_two : garsiaMilneStep phi psi 2 = 4 := by
  rw [garsiaMilneStep_of_notMem phi psi notMem_setB_two]; exact Fin.ext rfl

/-- Starting from `0 ∈ setA`, `garsiaMilneStep phi psi` passes through `2 ∉ setA ∪ setB` and
takes strictly `2` iterations to land in `setB` (`0 ↦ 2 ↦ 4`). -/
theorem hittingTime_zero :
    (2 : Fin 5) ∉ setA ∪ setB ∧
      hittingTime (· ∈ setB) (garsiaMilneStep phi psi) (0 : Fin 5)
        (eventuallyHits_garsiaMilneStep phi psi ⟨0, Or.inl rfl⟩) = 2 := by
  refine ⟨?_, ?_⟩
  · rintro ((h | h) | (h | h)) <;> cases h
  · rw [hittingTime_eq_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_one, step_zero, step_two]; exact Or.inr rfl
    · cases k with
      | zero => exact notMem_setB_zero
      | succ k =>
        cases k with
        | zero => rw [Function.iterate_one, step_zero]; exact notMem_setB_two
        | succ _ => omega

/-- On `0 ∈ setA`, `garsiaMilneEquiv phi psi` outputs `4 ∈ setB` after `2` iterations. -/
theorem garsiaMilneEquiv_zero :
    (garsiaMilneEquiv phi psi ⟨0, Or.inl rfl⟩ : Fin 5) = 4 := by
  rw [coe_garsiaMilneEquiv_apply, nestUntil_def, hittingTime_zero.2,
    Function.iterate_succ_apply', Function.iterate_one, step_zero, step_two]

/-- Starting from `1 ∈ setA`, `garsiaMilneStep phi psi` takes `1` iteration (`1 ↦ 3`) to land
in `setB`. -/
theorem hittingTime_one :
    hittingTime (· ∈ setB) (garsiaMilneStep phi psi) (1 : Fin 5)
      (eventuallyHits_garsiaMilneStep phi psi ⟨1, Or.inr rfl⟩) = 1 := by
  rw [hittingTime_eq_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [Function.iterate_one, step_one]; exact Or.inl rfl
  · cases k with
    | zero => exact notMem_setB_one
    | succ _ => omega

/-- On `1 ∈ setA`, `garsiaMilneEquiv phi psi` outputs `3 ∈ setB`. -/
theorem garsiaMilneEquiv_one :
    (garsiaMilneEquiv phi psi ⟨1, Or.inr rfl⟩ : Fin 5) = 3 := by
  rw [coe_garsiaMilneEquiv_apply, nestUntil_def, hittingTime_one,
    Function.iterate_one, step_one]

end GarsiaMilneBenchmark

end GarsiaMilneSet

end Papers.arxiv_1907_09015
