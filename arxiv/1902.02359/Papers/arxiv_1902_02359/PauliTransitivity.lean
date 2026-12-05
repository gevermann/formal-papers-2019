module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Joel J. Wallman, Joseph
   Emerson, "Clifford recompilation for faster classical simulation of quantum circuits",
   arXiv:1902.02359, https://arxiv.org/abs/1902.02359, DOI:
   https://doi.org/10.22331/q-2019-08-05-170. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_1902_02359.Projection

/-!
# Clifford Transitivity on Paulis and $\mathcal{C}_1 / U(1)$ Classification (`arXiv:1902.02359`)

This module proves constructive Clifford transitivity on non-scalar Hermitian Paulis
($P \mapsto Z_0$) and distinct pairs ($(P, Q) \mapsto (Z_0, X_0)$ if anticommuting,
$(Z_0, Z_1)$ if commuting) (`main.tex:493, 516`), together with the exact 24-element
classification of the single-qubit Clifford group $\mathcal{C}_1$ modulo global phase.
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

/-! ### 3. Clifford Transitivity on Non-Scalar Hermitian Paulis (`main.tex:493, 516`) -/

/-- Helper: elementary Clifford conjugation preserves Hermiticity and updates `P` explicitly. -/
private lemma conj_step_compose {n : ℕ} (C₁ C₂ : CliffordGroup n) {P Q R : PauliOp (Fin n)}
    (h1 : (C₁.1 : QubitMatrix n) * P.toMatrix * (C₁.1 : QubitMatrix n)ᴴ = Q.toMatrix)
    (h2 : (C₂.1 : QubitMatrix n) * Q.toMatrix * (C₂.1 : QubitMatrix n)ᴴ = R.toMatrix) :
    ((C₂ * C₁).1 : QubitMatrix n) * P.toMatrix * ((C₂ * C₁).1 : QubitMatrix n)ᴴ = R.toMatrix := by
  simp only [Subgroup.coe_mul, Submonoid.coe_mul, Matrix.conjTranspose_mul]
  calc
    (C₂.1 : QubitMatrix n) * (C₁.1 : QubitMatrix n) * P.toMatrix *
        ((C₁.1 : QubitMatrix n)ᴴ * (C₂.1 : QubitMatrix n)ᴴ)
        = (C₂.1 : QubitMatrix n) * ((C₁.1 : QubitMatrix n) * P.toMatrix *
            (C₁.1 : QubitMatrix n)ᴴ) * (C₂.1 : QubitMatrix n)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (C₂.1 : QubitMatrix n) * Q.toMatrix * (C₂.1 : QubitMatrix n)ᴴ := by rw [h1]
    _ = R.toMatrix := h2

/-- Map any non-scalar Hermitian Pauli supported on coordinates `≥ k` to `pauliZAt q` for a chosen
coordinate `q ≥ k`, acting strictly on qubits `≥ k` (leaving all `Z_i` for `i < k` fixed!). -/
private lemma exists_clifford_conj_pauliZ_ge {n : ℕ} (k : ℕ) (q₀ : Fin n) (hq₀ : k ≤ q₀.val)
    {P : PauliOp (Fin n)} (hP : IsHermitianPauli P)
    (hsup : ∃ r : Fin n, k ≤ r.val ∧ (P.xVec r ≠ 0 ∨ P.zVec r ≠ 0)) :
    ∃ (C : CliffordGroup n) (P' : PauliOp (Fin n)),
      (∀ i : Fin n, i.val < k →
        (C.1 : QubitMatrix n) * (pauliZAt i).toMatrix * (C.1 : QubitMatrix n)ᴴ =
          (pauliZAt i).toMatrix) ∧
      (∀ i : Fin n, i.val < k → P'.xVec i = P.xVec i ∧ P'.zVec i = P.zVec i) ∧
      (∀ i : Fin n, k ≤ i.val → P'.xVec i = 0 ∧ P'.zVec i = if i = q₀ then 1 else 0) ∧
      IsHermitianPauli P' ∧
      (C.1 : QubitMatrix n) * P.toMatrix * (C.1 : QubitMatrix n)ᴴ = P'.toMatrix := by
  -- Step 1: On every qubit `i` with `k ≤ i.val`, clear `xVec i` to `0` (preserving `xVec i ∨ zVec i
  -- ≠ 0`
  -- by applying $S_i$ if $x_i = z_i = 1$ and then $H_i$ if $x_i = 1$).
  have hclearX : ∀ (l : List (Fin n)), l.Nodup → (∀ j ∈ l, k ≤ j.val) →
      ∀ Q : PauliOp (Fin n), IsHermitianPauli Q →
      ∃ (C : CliffordGroup n) (Q' : PauliOp (Fin n)),
        (∀ i : Fin n, i.val < k →
          (C.1 : QubitMatrix n) * (pauliZAt i).toMatrix * (C.1 : QubitMatrix n)ᴴ =
            (pauliZAt i).toMatrix) ∧
        (∀ i : Fin n, i ∉ l → Q'.xVec i = Q.xVec i ∧ Q'.zVec i = Q.zVec i) ∧
        (∀ i ∈ l, Q'.xVec i = 0 ∧ (Q'.zVec i ≠ 0 ↔ Q.xVec i ≠ 0 ∨ Q.zVec i ≠ 0)) ∧
        IsHermitianPauli Q' ∧
        (C.1 : QubitMatrix n) * Q.toMatrix * (C.1 : QubitMatrix n)ᴴ = Q'.toMatrix := by
    intro l
    induction l with
    | nil =>
      intro _ _ Q hQ
      exact ⟨1, Q, fun _ _ ↦ by simp, fun _ _ ↦ ⟨rfl, rfl⟩,
        fun _ h ↦ (List.not_mem_nil h).elim, hQ, by simp⟩
    | cons j js ih =>
      intro hnd hklist Q hQ
      rcases List.nodup_cons.mp hnd with ⟨hjnot, hjsnd⟩
      have hjk : k ≤ j.val := hklist j List.mem_cons_self
      -- Step on single qubit `j`:
      have hsingle : ∃ (C₁ : CliffordGroup n) (Q₁ : PauliOp (Fin n)),
          (∀ i : Fin n, i.val < k →
            (C₁.1 : QubitMatrix n) * (pauliZAt i).toMatrix * (C₁.1 : QubitMatrix n)ᴴ =
              (pauliZAt i).toMatrix) ∧
          (∀ i : Fin n, i ≠ j → Q₁.xVec i = Q.xVec i ∧ Q₁.zVec i = Q.zVec i) ∧
          (Q₁.xVec j = 0 ∧ (Q₁.zVec j ≠ 0 ↔ Q.xVec j ≠ 0 ∨ Q.zVec j ≠ 0)) ∧
          IsHermitianPauli Q₁ ∧
          (C₁.1 : QubitMatrix n) * Q.toMatrix * (C₁.1 : QubitMatrix n)ᴴ = Q₁.toMatrix := by
        have hH_conj : ∀ (q : Fin n) (R : PauliOp (Fin n)),
            (hadamardGate q : QubitMatrix n) * R.toMatrix * (hadamardGate q : QubitMatrix n)ᴴ =
              (conjPauliBySingleH q R).toMatrix := by
          intro q R
          have hH_herm : (hadamardGate q : QubitMatrix n)ᴴ = (hadamardGate q : QubitMatrix n) := by
            ext u v; simp only [Matrix.conjTranspose_apply, hadamardGate_apply]
            have hsym : (∀ r, r ≠ q → v r = u r) ↔ (∀ r, r ≠ q → u r = v r) :=
              ⟨fun h r hr ↦ (h r hr).symm, fun h r hr ↦ (h r hr).symm⟩
            split_ifs with h₁ h₂ h₃
            · simp only [Complex.star_def, map_mul, map_inv₀, map_pow, map_neg, map_one,
                Complex.conj_ofReal, mul_comm (v q) (u q)]
            · exact (h₂ (hsym.mp h₁)).elim
            · exact (h₁ (hsym.mpr h₃)).elim
            · exact star_zero _
          rw [← hH_herm, Matrix.conjTranspose_conjTranspose]
          simpa [hH_herm] using conjPauliBySingleH_correct q R
        have hS_conj : ∀ (q : Fin n) (R : PauliOp (Fin n)),
            ((⟨phaseGate q, phaseGate_mem_cliffordGroup q⟩⁻¹ : CliffordGroup n).1 : QubitMatrix n) *
              R.toMatrix *
              ((⟨phaseGate q,
                phaseGate_mem_cliffordGroup q⟩⁻¹ : CliffordGroup n).1 : QubitMatrix n)ᴴ =
              (conjPauliByS q R).toMatrix := by
          intro q R
          change (phaseGate q : QubitMatrix n)ᴴ * R.toMatrix * ((phaseGate q : QubitMatrix n)ᴴ)ᴴ = _
          rw [Matrix.conjTranspose_conjTranspose]
          exact conjPauliByS_correct q R
        by_cases hxj : Q.xVec j = 0
        · exact ⟨1, Q, fun _ _ ↦ by simp, fun _ _ ↦ ⟨rfl, rfl⟩,
            ⟨hxj, by simp [hxj]⟩, hQ, by simp⟩
        · have hxj1 : Q.xVec j = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hxj
          by_cases hzj : Q.zVec j = 0
          · -- $X_j \mapsto Z_j$ via $H_j$:
            let C₁ : CliffordGroup n := ⟨hadamardGate j, hadamardGate_mem_cliffordGroup j⟩
            let Q₁ := conjPauliBySingleH j Q
            refine ⟨C₁, Q₁, ?_, ?_, ?_, ?_, hH_conj j Q⟩
            · intro i hik
              have hij : i ≠ j := fun h ↦ by subst h; omega
              rw [hH_conj j (pauliZAt i)]
              congr 1; ext t
              · simp [pauliZAt_eq]
              · by_cases ht : t = j
                · subst ht; simp [pauliZAt_eq, Pi.single_eq_of_ne hij.symm]
                · simp [pauliZAt_eq, Function.update_of_ne ht]
              · by_cases ht : t = j
                · subst ht; simp [pauliZAt_eq, Pi.single_eq_of_ne hij.symm]
                · simp [pauliZAt_eq, Function.update_of_ne ht]
            · intro i hij
              simp [Q₁, Function.update_of_ne hij]
            · simp [Q₁, hxj1, hzj]
            · obtain ⟨Q', hQ'h, hQ'eq⟩ := clifford_conj_hermitian C₁ hQ
              have : Q₁ = Q' := PauliOp.toMatrix_injective ((hH_conj j Q).symm.trans hQ'eq)
              rwa [this]
          · -- $Y_j \mapsto X_j \mapsto Z_j$ via $H_j S_j^\dagger$:
            let CS : CliffordGroup n := ⟨phaseGate j, phaseGate_mem_cliffordGroup j⟩⁻¹
            let CH : CliffordGroup n := ⟨hadamardGate j, hadamardGate_mem_cliffordGroup j⟩
            let Qs := conjPauliByS j Q
            let Q₁ := conjPauliBySingleH j Qs
            have hzj1 : Q.zVec j = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hzj
            have hconj := conj_step_compose CS CH (hS_conj j Q) (hH_conj j Qs)
            refine ⟨CH * CS, Q₁, ?_, ?_, ?_, ?_, hconj⟩
            · intro i hik
              have hij : i ≠ j := fun h ↦ by subst h; omega
              have hsZ : (CS.1 : QubitMatrix n) * (pauliZAt i).toMatrix * (CS.1 : QubitMatrix n)ᴴ =
                  (pauliZAt i).toMatrix := by
                rw [hS_conj j (pauliZAt i)]; congr 1; ext t
                · simp [pauliZAt_eq]
                · simp [pauliZAt_eq]
                · by_cases ht : t = j
                  · subst ht; simp [pauliZAt_eq]
                  · simp [pauliZAt_eq, Function.update_of_ne ht]
              have hhZ : (CH.1 : QubitMatrix n) * (pauliZAt i).toMatrix * (CH.1 : QubitMatrix n)ᴴ =
                  (pauliZAt i).toMatrix := by
                rw [hH_conj j (pauliZAt i)]
                congr 1; ext t
                · simp [pauliZAt_eq]
                · by_cases ht : t = j
                  · subst ht; simp [pauliZAt_eq, Pi.single_eq_of_ne hij.symm]
                  · simp [pauliZAt_eq, Function.update_of_ne ht]
                · by_cases ht : t = j
                  · subst ht; simp [pauliZAt_eq, Pi.single_eq_of_ne hij.symm]
                  · simp [pauliZAt_eq, Function.update_of_ne ht]
              exact conj_step_compose CS CH hsZ hhZ
            · intro i hij
              simp [Q₁, Qs, Function.update_of_ne hij]
            · simp [Q₁, Qs, hxj1, hzj1, (by decide : (1 : ZMod 2) + 1 = 0)]
            · obtain ⟨Q', hQ'h, hQ'eq⟩ := clifford_conj_hermitian (CH * CS) hQ
              have : Q₁ = Q' := PauliOp.toMatrix_injective (hconj.symm.trans hQ'eq)
              rwa [this]
      obtain ⟨C₁, Q₁, hfix1, hoth1, hj1, hQ₁h, hconj1⟩ := hsingle
      obtain ⟨C₂, Q₂, hfix2, hoth2, hjs2, hQ₂h, hconj2⟩ :=
        ih hjsnd (fun r hr ↦ hklist r (List.mem_cons_of_mem j hr)) Q₁ hQ₁h
      refine ⟨C₂ * C₁, Q₂, ?_, ?_, ?_, hQ₂h, conj_step_compose C₁ C₂ hconj1 hconj2⟩
      · intro i hik; exact conj_step_compose C₁ C₂ (hfix1 i hik) (hfix2 i hik)
      · intro i hi
        have hij : i ≠ j := fun h ↦ hi (h ▸ List.mem_cons_self)
        have hijs : i ∉ js := fun h ↦ hi (List.mem_cons_of_mem j h)
        exact ⟨(hoth2 i hijs).1.trans (hoth1 i hij).1, (hoth2 i hijs).2.trans (hoth1 i hij).2⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hijs
        · rw [(hoth2 i hjnot).1, (hoth2 i hjnot).2]; exact hj1
        · have hij : i ≠ j := fun h ↦ hjnot (h ▸ hijs)
          have h := hjs2 i hijs
          rw [(hoth1 i hij).1, (hoth1 i hij).2] at h
          exact h
  let geList : List (Fin n) := (List.finRange n).filter (fun i ↦ k ≤ i.val)
  obtain ⟨Cx, Px, hfixX, hothX, hgeX, hPxh, hconjX⟩ :=
    hclearX geList ((List.nodup_finRange n).filter _)
      (fun j hj ↦ by simpa [geList] using (List.mem_filter.mp hj).2) P hP
  -- Step 2: Pick a pivot `r₀ ≥ k` with `Px.zVec r₀ = 1` (exists by `hsup`!).
  obtain ⟨r₀, hr₀k, hr₀ne⟩ := hsup
  have hr₀_mem : r₀ ∈ geList := List.mem_filter.mpr ⟨List.mem_finRange r₀, by simp [hr₀k]⟩
  have hr₀_z : Px.zVec r₀ = 1 := by
    have hne := (hgeX r₀ hr₀_mem).2.mpr hr₀ne
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hne
  -- Helper: `CNOT_{a → b}†` fixes all `Z_i` (`i < k` when `a, b ≥ k`), preserves `xVec = 0` on `≥
  -- k`,
  -- and adds `zVec b` into `zVec a`!
  have hCNOT_inv : ∀ {a b : Fin n} (hab : a ≠ b) (R : PauliOp (Fin n)),
      ((⟨cnotGate hab, cnotGate_mem_cliffordGroup hab⟩⁻¹ : CliffordGroup n).1 : QubitMatrix n) *
        R.toMatrix *
        ((⟨cnotGate hab, cnotGate_mem_cliffordGroup hab⟩⁻¹ : CliffordGroup n).1 : QubitMatrix n)ᴴ =
        (conjPauliByCNOT a b R).toMatrix := by
    intro a b hab R
    change (cnotGate hab : QubitMatrix n)ᴴ * R.toMatrix * ((cnotGate hab : QubitMatrix n)ᴴ)ᴴ = _
    rw [Matrix.conjTranspose_conjTranspose]
    exact conjPauliByCNOT_correct hab R
  -- Step 2a: Ensure `zVec q₀ = 1`: if `Px.zVec q₀ = 0`, apply `CNOT_{q₀ → r₀}†` (adds `zVec r₀ = 1`
  -- into `zVec q₀`!).
  have hmake_q0 : ∃ (Cq : CliffordGroup n) (Pq : PauliOp (Fin n)),
      (∀ i : Fin n, i.val < k →
        (Cq.1 : QubitMatrix n) * (pauliZAt i).toMatrix * (Cq.1 : QubitMatrix n)ᴴ =
          (pauliZAt i).toMatrix) ∧
      (∀ i : Fin n, i.val < k → Pq.xVec i = Px.xVec i ∧ Pq.zVec i = Px.zVec i) ∧
      (∀ i : Fin n, k ≤ i.val → Pq.xVec i = 0) ∧
      Pq.zVec q₀ = 1 ∧ IsHermitianPauli Pq ∧
      (Cq.1 : QubitMatrix n) * Px.toMatrix * (Cq.1 : QubitMatrix n)ᴴ = Pq.toMatrix := by
    by_cases hq0z : Px.zVec q₀ = 1
    · refine ⟨1, Px, fun _ _ ↦ by simp, fun _ _ ↦ ⟨rfl, rfl⟩,
        fun i hik ↦ (hgeX i (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hik]⟩)).1,
        hq0z, hPxh, by simp⟩
    · have hq0_0 : Px.zVec q₀ = 0 := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ hq0z
      have hne : q₀ ≠ r₀ :=
        fun h ↦ by rw [h, hr₀_z] at hq0_0; exact (by decide : (1 : ZMod 2) ≠ 0) hq0_0
      let Cq : CliffordGroup n := ⟨cnotGate hne, cnotGate_mem_cliffordGroup hne⟩⁻¹
      let Pq := conjPauliByCNOT q₀ r₀ Px
      refine ⟨Cq, Pq, ?_, ?_, ?_, ?_, ?_, hCNOT_inv hne Px⟩
      · intro i hik
        have hiq : i ≠ q₀ := fun h ↦ by subst h; omega
        have hir : i ≠ r₀ := fun h ↦ by subst h; omega
        rw [hCNOT_inv hne (pauliZAt i)]
        congr 1; ext t
        · simp [pauliZAt_eq]
        · by_cases ht : t = r₀ <;> simp [pauliZAt_eq, ht]
        · by_cases ht : t = q₀
          · subst ht; simp [pauliZAt_eq, Pi.single_eq_of_ne hiq.symm, Pi.single_eq_of_ne hir.symm]
          · simp [pauliZAt_eq, Function.update_of_ne ht]
      · intro i hik
        have hiq : i ≠ q₀ := fun h ↦ by subst h; omega
        have hir : i ≠ r₀ := fun h ↦ by subst h; omega
        simp [Pq, Function.update_of_ne hiq, Function.update_of_ne hir]
      · intro i hik
        by_cases hir : i = r₀
        · subst hir
          have h1 := (hgeX i (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hik]⟩)).1
          have h2 := (hgeX q₀ (List.mem_filter.mpr ⟨List.mem_finRange q₀, by simp [hq₀]⟩)).1
          simp [Pq, h1, h2]
        · have h1 := (hgeX i (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hik]⟩)).1
          simp [Pq, Function.update_of_ne hir, h1]
      · simp [Pq, hq0_0, hr₀_z]
      · obtain ⟨Q', hQ'h, hQ'eq⟩ := clifford_conj_hermitian Cq hPxh
        have : Pq = Q' := PauliOp.toMatrix_injective ((hCNOT_inv hne Px).symm.trans hQ'eq)
        rwa [this]
  obtain ⟨Cq, Pq, hfixq, hothq, hqx0, hqz1, hPqh, hconjq⟩ := hmake_q0
  -- Step 2b: Clear `zVec j` for every `j ≥ k` with `j ≠ q₀` using `CNOT_{j → q₀}†`:
  have hclearZ : ∀ (l : List (Fin n)), l.Nodup → (∀ j ∈ l, k ≤ j.val ∧ j ≠ q₀) →
      ∀ Q : PauliOp (Fin n), IsHermitianPauli Q → (∀ i, k ≤ i.val → Q.xVec i = 0) → Q.zVec q₀ = 1 →
      ∃ (C : CliffordGroup n) (Q' : PauliOp (Fin n)),
        (∀ i : Fin n, i.val < k →
          (C.1 : QubitMatrix n) * (pauliZAt i).toMatrix * (C.1 : QubitMatrix n)ᴴ =
            (pauliZAt i).toMatrix) ∧
        (∀ i : Fin n, i ∉ l → Q'.xVec i = Q.xVec i ∧ Q'.zVec i = Q.zVec i) ∧
        (∀ i : Fin n, k ≤ i.val → Q'.xVec i = 0) ∧
        (∀ i ∈ l, Q'.zVec i = 0) ∧
        Q'.zVec q₀ = 1 ∧ IsHermitianPauli Q' ∧
        (C.1 : QubitMatrix n) * Q.toMatrix * (C.1 : QubitMatrix n)ᴴ = Q'.toMatrix := by
    intro l
    induction l with
    | nil =>
      intro _ _ Q hQh hQx0 hQz1
      exact ⟨1, Q, fun _ _ ↦ by simp, fun _ _ ↦ ⟨rfl, rfl⟩, hQx0,
        fun _ h ↦ (List.not_mem_nil h).elim, hQz1, hQh, by simp⟩
    | cons j js ih =>
      intro hnd hkl Q hQh hQx0 hQz1
      rcases List.nodup_cons.mp hnd with ⟨hjnot, hjsnd⟩
      have ⟨hjk, hjq⟩ := hkl j List.mem_cons_self
      have hstep : ∃ (C₁ : CliffordGroup n) (Q₁ : PauliOp (Fin n)),
          (∀ i : Fin n, i.val < k →
            (C₁.1 : QubitMatrix n) * (pauliZAt i).toMatrix * (C₁.1 : QubitMatrix n)ᴴ =
              (pauliZAt i).toMatrix) ∧
          (∀ i : Fin n, i ≠ j → Q₁.xVec i = Q.xVec i ∧ Q₁.zVec i = Q.zVec i) ∧
          (∀ i : Fin n, k ≤ i.val → Q₁.xVec i = 0) ∧
          Q₁.zVec j = 0 ∧ Q₁.zVec q₀ = 1 ∧ IsHermitianPauli Q₁ ∧
          (C₁.1 : QubitMatrix n) * Q.toMatrix * (C₁.1 : QubitMatrix n)ᴴ = Q₁.toMatrix := by
        by_cases hzj : Q.zVec j = 0
        · exact ⟨1, Q, fun _ _ ↦ by simp, fun _ _ ↦ ⟨rfl, rfl⟩, hQx0, hzj, hQz1, hQh, by simp⟩
        · have hzj1 : Q.zVec j = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hzj
          let C₁ : CliffordGroup n := ⟨cnotGate hjq, cnotGate_mem_cliffordGroup hjq⟩⁻¹
          let Q₁ := conjPauliByCNOT j q₀ Q
          refine ⟨C₁, Q₁, ?_, ?_, ?_, ?_, ?_, ?_, hCNOT_inv hjq Q⟩
          · intro i hik
            have hij : i ≠ j := fun h ↦ by subst h; omega
            have hiq : i ≠ q₀ := fun h ↦ by subst h; omega
            rw [hCNOT_inv hjq (pauliZAt i)]
            congr 1; ext t
            · simp [pauliZAt_eq]
            · by_cases ht : t = q₀ <;> simp [pauliZAt_eq, ht]
            · by_cases ht : t = j
              · subst ht
                simp [pauliZAt_eq, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hiq.symm]
              · simp [pauliZAt_eq, Function.update_of_ne ht]
          · intro i hij
            constructor
            · by_cases hiq : i = q₀
              · subst hiq; simp [Q₁, hQx0 j hjk, hQx0 i hq₀]
              · simp [Q₁, Function.update_of_ne hiq]
            · simp [Q₁, Function.update_of_ne hij]
          · intro i hik
            by_cases hiq : i = q₀
            · subst hiq; simp [Q₁, hQx0 j hjk, hQx0 i hik]
            · simp [Q₁, Function.update_of_ne hiq, hQx0 i hik]
          · simp only [Q₁, conjPauliByCNOT_zVec, Function.update_self, hzj1, hQz1]; decide
          · simp [Q₁, Function.update_of_ne hjq.symm, hQz1]
          · obtain ⟨Q', hQ'h, hQ'eq⟩ := clifford_conj_hermitian C₁ hQh
            have : Q₁ = Q' := PauliOp.toMatrix_injective ((hCNOT_inv hjq Q).symm.trans hQ'eq)
            rwa [this]
      obtain ⟨C₁, Q₁, hfix1, hoth1, hqx1, hzj0, hqz1', hQ₁h, hconj1⟩ := hstep
      obtain ⟨C₂, Q₂, hfix2, hoth2, hqx2, hjsz, hqz2, hQ₂h, hconj2⟩ :=
        ih hjsnd (fun r hr ↦ hkl r (List.mem_cons_of_mem j hr)) Q₁ hQ₁h hqx1 hqz1'
      refine ⟨C₂ * C₁, Q₂, ?_, ?_, hqx2, ?_, hqz2, hQ₂h, conj_step_compose C₁ C₂ hconj1 hconj2⟩
      · intro i hik; exact conj_step_compose C₁ C₂ (hfix1 i hik) (hfix2 i hik)
      · intro i hi
        have hij : i ≠ j := fun h ↦ hi (h ▸ List.mem_cons_self)
        have hijs : i ∉ js := fun h ↦ hi (List.mem_cons_of_mem j h)
        exact ⟨(hoth2 i hijs).1.trans (hoth1 i hij).1, (hoth2 i hijs).2.trans (hoth1 i hij).2⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hijs
        · rw [(hoth2 i hjnot).2, hzj0]
        · exact hjsz i hijs
  let zList : List (Fin n) := (List.finRange n).filter (fun i ↦ k ≤ i.val ∧ i ≠ q₀)
  obtain ⟨Cz, Pz, hfixz, hothz, hzx0, hzz0, hzzq0, hPzh, hconjz⟩ :=
    hclearZ zList ((List.nodup_finRange n).filter _)
      (fun j hj ↦ by simpa [zList] using (List.mem_filter.mp hj).2) Pq hPqh hqx0 hqz1
  refine ⟨Cz * (Cq * Cx), Pz, ?_, ?_, ?_, hPzh,
    conj_step_compose (Cq * Cx) Cz (conj_step_compose Cx Cq hconjX hconjq) hconjz⟩
  · intro i hik
    exact conj_step_compose (Cq * Cx) Cz
      (conj_step_compose Cx Cq (hfixX i hik) (hfixq i hik)) (hfixz i hik)
  · intro i hik
    have h1 : i ∉ zList := by simp [zList]; omega
    have h2 : i ∉ geList := by simp [geList]; omega
    exact ⟨(hothz i h1).1.trans ((hothq i hik).1.trans (hothX i h2).1),
      (hothz i h1).2.trans ((hothq i hik).2.trans (hothX i h2).2)⟩
  · intro i hik
    refine ⟨hzx0 i hik, ?_⟩
    by_cases hiq : i = q₀
    · subst hiq; simp [hzzq0]
    · simp only [hiq, ↓reduceIte]
      exact hzz0 i (List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hik, hiq]⟩)

/-- **Single-Pauli Clifford Transitivity** (`main.tex:493`):
for every $n \ge 1$ and every non-scalar Hermitian Pauli $P$, there exists $C \in \mathcal{C}_n$
such that $C P C^\dagger = Z_0$. -/
theorem exists_clifford_conj_eq_pauliZ0 {n : ℕ} (hn : 0 < n) {P : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hns : IsNonScalarPauli P) :
    ∃ C : CliffordGroup n,
      (C.1 : QubitMatrix n) * P.toMatrix * (C.1 : QubitMatrix n)ᴴ =
        (pauliZAt (⟨0, hn⟩ : Fin n)).toMatrix := by
  have hsup : ∃ r : Fin n, 0 ≤ r.val ∧ (P.xVec r ≠ 0 ∨ P.zVec r ≠ 0) := by
    rcases (isNonScalarPauli_iff P).mp hns with hx | hz
    · obtain ⟨r, hr⟩ := Function.ne_iff.mp hx; exact ⟨r, Nat.zero_le _, Or.inl hr⟩
    · obtain ⟨r, hr⟩ := Function.ne_iff.mp hz; exact ⟨r, Nat.zero_le _, Or.inr hr⟩
  obtain ⟨C, P', _, _, hge, hP'h, hconj⟩ :=
    exists_clifford_conj_pauliZ_ge 0 ⟨0, hn⟩ (Nat.zero_le _) hP hsup
  have hxz : P'.xVec = 0 ∧ P'.zVec = Pi.single ⟨0, hn⟩ 1 := by
    constructor <;> ext i
    · exact (hge i (Nat.zero_le _)).1
    · rw [(hge i (Nat.zero_le _)).2]; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
  have hZ0 : unsignedPauli P'.xVec P'.zVec = pauliZAt ⟨0, hn⟩ := by
    ext i <;> simp [unsignedPauli_eq, pauliZAt_eq, PauliOp.ofLocalFactors_def, hxz.1, hxz.2]
  rcases hermitianPauli_eq_pm_unsigned hP'h with hpos | hneg
  · exact ⟨C, by rwa [hpos, hZ0] at hconj⟩
  · -- Flip sign using $X_0$!
    let CX : CliffordGroup n :=
      ⟨pauliUnitary (pauliXAt ⟨0, hn⟩), pauliUnitary_mem_cliffordGroup _⟩
    refine ⟨CX * C, ?_⟩
    have hflip : (CX.1 : QubitMatrix n) * P'.toMatrix * (CX.1 : QubitMatrix n)ᴴ =
        (pauliZAt ⟨0, hn⟩).toMatrix := by
      rw [hneg, hZ0, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne]
      have hanti : Anticommute (pauliXAt (⟨0, hn⟩ : Fin n)) (pauliZAt ⟨0, hn⟩) := by
        rw [anticommute_iff_symplecticInner_eq_one, PauliOp.symplecticInner_def,
          Finset.sum_eq_single ⟨0, hn⟩]
        · simp [PauliOp.symplecticVec_apply, pauliXAt_eq, pauliZAt_eq]
        · intro q _ hq
          simp [PauliOp.symplecticVec_apply, pauliXAt_eq, pauliZAt_eq, Pi.single_eq_of_ne hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [CX, coe_pauliUnitary]
      rw [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
        toMatrix_mul_of_anticommute hanti, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
        (isHermitianPauli_iff_matrix_isHermitian _).mp (isHermitianPauli_pauliXAt _),
        toMatrix_mul_self_of_hermitian (isHermitianPauli_pauliXAt _), Matrix.mul_one]
    exact conj_step_compose C CX hconj hflip

/-- **Anticommuting-Pair Clifford Transitivity** (`main.tex:516`):
for any two anticommuting Hermitian Paulis $P, Q$, there exists $C \in \mathcal{C}_n$ such that
$C P C^\dagger = Z_0$ and $C Q C^\dagger = X_0$. -/
theorem exists_clifford_conj_anticomm_pair {n : ℕ} {P Q : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hQ : IsHermitianPauli Q) (hanti : Anticommute P Q) :
    ∃ (hn : 0 < n) (C : CliffordGroup n),
      (C.1 : QubitMatrix n) * P.toMatrix * (C.1 : QubitMatrix n)ᴴ =
          (pauliZAt (⟨0, hn⟩ : Fin n)).toMatrix ∧
      (C.1 : QubitMatrix n) * Q.toMatrix * (C.1 : QubitMatrix n)ᴴ =
          (pauliXAt (⟨0, hn⟩ : Fin n)).toMatrix := by
  have hPns : IsNonScalarPauli P := by
    rw [isNonScalarPauli_iff]
    by_contra hsc; push Not at hsc; rcases hsc with ⟨hx, hz⟩
    have h1 := (anticommute_iff_symplecticInner_eq_one P Q).mp hanti
    rw [PauliOp.symplecticInner_def] at h1
    simp [hx, hz] at h1
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    rw [isNonScalarPauli_iff] at hPns
    rcases hPns with hx | hz
    · exact hx (funext fun i ↦ Fin.elim0 i)
    · exact hz (funext fun i ↦ Fin.elim0 i)
  obtain ⟨C₁, hC₁P⟩ := exists_clifford_conj_eq_pauliZ0 hn hP hPns
  obtain ⟨Q₁, hQ₁h, hC₁Q⟩ := clifford_conj_hermitian C₁ hQ
  have hanti1 : Anticommute (pauliZAt (⟨0, hn⟩ : Fin n)) Q₁ := by
    rw [anticommute_iff_toMatrix_mul, ← hC₁P, ← hC₁Q]
    have hmul : ∀ A B : QubitMatrix n,
        ((C₁.1 : QubitMatrix n) * A * (C₁.1 : QubitMatrix n)ᴴ) *
        ((C₁.1 : QubitMatrix n) * B * (C₁.1 : QubitMatrix n)ᴴ) =
        (C₁.1 : QubitMatrix n) * (A * B) * (C₁.1 : QubitMatrix n)ᴴ := fun A B ↦ by
      simp only [Matrix.mul_assoc]
      congr 2; rw [← Matrix.mul_assoc ((C₁.1 : QubitMatrix n)ᴴ), unitary_conjTranspose_mul,
        Matrix.one_mul]
    rw [hmul, hmul, toMatrix_mul_of_anticommute hanti, Matrix.mul_neg, Matrix.neg_mul]
  have hQ₁x0 : Q₁.xVec ⟨0, hn⟩ = 1 := by
    have hsi := (anticommute_iff_symplecticInner_eq_one _ Q₁).mp hanti1
    rw [PauliOp.symplecticInner_def, Finset.sum_eq_single ⟨0, hn⟩] at hsi
    · simpa [PauliOp.symplecticVec_apply, pauliZAt_eq] using hsi
    · intro q _ hq; simp [PauliOp.symplecticVec_apply, pauliZAt_eq, Pi.single_eq_of_ne hq]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Clear any support of $Q_1$ on qubits `i ≥ 1` while fixing `Z_0`:
  have hclearTail : ∃ (C₂ : CliffordGroup n) (Q₂ : PauliOp (Fin n)),
      (C₂.1 : QubitMatrix n) * (pauliZAt ⟨0, hn⟩).toMatrix * (C₂.1 : QubitMatrix n)ᴴ =
        (pauliZAt ⟨0, hn⟩).toMatrix ∧
      Q₂.xVec = Pi.single ⟨0, hn⟩ 1 ∧ (∀ i : Fin n, i ≠ ⟨0, hn⟩ → Q₂.zVec i = 0) ∧
      IsHermitianPauli Q₂ ∧
      (C₂.1 : QubitMatrix n) * Q₁.toMatrix * (C₂.1 : QubitMatrix n)ᴴ = Q₂.toMatrix := by
    by_cases htail : ∃ r : Fin n, 1 ≤ r.val ∧ (Q₁.xVec r ≠ 0 ∨ Q₁.zVec r ≠ 0)
    · rcases htail with ⟨r, hr1, hrne⟩
      have hrne0 : r ≠ ⟨0, hn⟩ := fun h ↦ by subst h; simp at hr1
      obtain ⟨Ct, Qt, hfixt, hotht, hget, hQth, hconjt⟩ :=
        exists_clifford_conj_pauliZ_ge 1 r hr1 hQ₁h ⟨r, hr1, hrne⟩
      -- Now `Qt` has `xVec = Pi.single 0 1` and on `i ≥ 1`, `zVec i = if i = r then 1 else 0`!
      -- Apply `CZ_{0, r}` (commutes with `Z_0` and eliminates `Z_r` from `X_0 Z_r`!):
      let Ccz : CliffordGroup n := ⟨czGate hrne0.symm, czGate_mem_cliffordGroup hrne0.symm⟩⁻¹
      have hCZ_inv : ∀ R : PauliOp (Fin n),
          (Ccz.1 : QubitMatrix n) * R.toMatrix * (Ccz.1 : QubitMatrix n)ᴴ =
            (conjPauliByCZ ⟨0, hn⟩ r R).toMatrix := by
        intro R
        change (czGate hrne0.symm : QubitMatrix n)ᴴ * R.toMatrix *
            ((czGate hrne0.symm : QubitMatrix n)ᴴ)ᴴ = _
        rw [Matrix.conjTranspose_conjTranspose]
        exact conjPauliByCZ_correct hrne0.symm R
      let Q₂ := conjPauliByCZ ⟨0, hn⟩ r Qt
      have hfixZ : (Ccz.1 : QubitMatrix n) * (pauliZAt ⟨0,
        hn⟩).toMatrix * (Ccz.1 : QubitMatrix n)ᴴ =
          (pauliZAt ⟨0, hn⟩).toMatrix := by
        rw [hCZ_inv]; congr 1; ext t
        · simp [pauliZAt_eq]
        · simp [pauliZAt_eq]
        · by_cases htr : t = r
          · subst htr; simp [pauliZAt_eq]
          · by_cases ht0 : t = ⟨0, hn⟩
            · subst ht0; simp [pauliZAt_eq, hrne0.symm]
            · simp [pauliZAt_eq, htr, ht0]
      have hlt01 : (⟨0, hn⟩ : Fin n).val < 1 := by simp
      refine ⟨Ccz * Ct, Q₂, conj_step_compose Ct Ccz (hfixt ⟨0, hn⟩ hlt01) hfixZ, ?_, ?_, ?_,
        conj_step_compose Ct Ccz hconjt (hCZ_inv Qt)⟩
      · ext i
        by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp [Q₂, (hotht ⟨0, hn⟩ hlt01).1, hQ₁x0]
        · have hi1 : 1 ≤ i.val := by have := Fin.val_ne_of_ne hi; dsimp at this; omega
          simp [Q₂, (hget i hi1).1, Pi.single_eq_of_ne hi]
      · intro i hi
        have hi1 : 1 ≤ i.val := by have := Fin.val_ne_of_ne hi; dsimp at this; omega
        by_cases hir : i = r
        · subst hir
          simp only [Q₂, conjPauliByCZ_zVec, Function.update_self, (hotht ⟨0, hn⟩ hlt01).1,
            hQ₁x0, (hget i hi1).2, ↓reduceIte]
          decide
        · simp [Q₂, Function.update_of_ne hi, (hget i hi1).2, hir]
      · obtain ⟨Q', hQ'h, hQ'eq⟩ := clifford_conj_hermitian Ccz hQth
        have : Q₂ = Q' := PauliOp.toMatrix_injective ((hCZ_inv Qt).symm.trans hQ'eq)
        rwa [this]
    · push Not at htail
      refine ⟨1, Q₁, by simp, ?_, ?_, hQ₁h, by simp⟩
      · ext i
        by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp [hQ₁x0]
        · have hi1 : 1 ≤ i.val := by have := Fin.val_ne_of_ne hi; dsimp at this; omega
          simp [Pi.single_eq_of_ne hi, (htail i hi1).1]
      · intro i hi
        have hi1 : 1 ≤ i.val := by have := Fin.val_ne_of_ne hi; dsimp at this; omega
        exact (htail i hi1).2
  obtain ⟨C₂, Q₂, hfixZ2, hQ₂x, hQ₂z, hQ₂h, hconj2⟩ := hclearTail
  -- If `Q₂.zVec 0 = 1` ($±Y_0$), apply `S_0†` (fixes `Z_0`, maps $±Y_0 \mapsto ±X_0$):
  have hclearY : ∃ (C₃ : CliffordGroup n) (Q₃ : PauliOp (Fin n)),
      (C₃.1 : QubitMatrix n) * (pauliZAt ⟨0, hn⟩).toMatrix * (C₃.1 : QubitMatrix n)ᴴ =
        (pauliZAt ⟨0, hn⟩).toMatrix ∧
      Q₃.xVec = Pi.single ⟨0, hn⟩ 1 ∧ Q₃.zVec = 0 ∧ IsHermitianPauli Q₃ ∧
      (C₃.1 : QubitMatrix n) * Q₂.toMatrix * (C₃.1 : QubitMatrix n)ᴴ = Q₃.toMatrix := by
    by_cases hz0 : Q₂.zVec ⟨0, hn⟩ = 0
    · refine ⟨1, Q₂, by simp, hQ₂x, ?_, hQ₂h, by simp⟩
      ext i; by_cases hi : i = ⟨0, hn⟩
      · subst hi; exact hz0
      · exact hQ₂z i hi
    · have hz01 : Q₂.zVec ⟨0, hn⟩ = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hz0
      let CS : CliffordGroup n := ⟨phaseGate ⟨0, hn⟩, phaseGate_mem_cliffordGroup _⟩⁻¹
      have hS_inv : ∀ R : PauliOp (Fin n),
          (CS.1 : QubitMatrix n) * R.toMatrix * (CS.1 : QubitMatrix n)ᴴ =
            (conjPauliByS ⟨0, hn⟩ R).toMatrix := by
        intro R
        change (phaseGate ⟨0, hn⟩ : QubitMatrix n)ᴴ * R.toMatrix *
            ((phaseGate ⟨0, hn⟩ : QubitMatrix n)ᴴ)ᴴ = _
        rw [Matrix.conjTranspose_conjTranspose]
        exact conjPauliByS_correct ⟨0, hn⟩ R
      let Q₃ := conjPauliByS ⟨0, hn⟩ Q₂
      refine ⟨CS, Q₃, ?_, by simp [Q₃, hQ₂x], ?_, ?_, hS_inv Q₂⟩
      · rw [hS_inv]; congr 1; ext t
        · simp [pauliZAt_eq]
        · simp [pauliZAt_eq]
        · by_cases ht : t = ⟨0, hn⟩ <;> simp [pauliZAt_eq, ht]
      · ext i
        by_cases hi : i = ⟨0, hn⟩
        · subst hi
          simp only [Q₃, conjPauliByS_zVec, Function.update_self, hz01, hQ₂x, Pi.single_eq_same,
            Pi.zero_apply]
          decide
        · simp [Q₃, Function.update_of_ne hi, hQ₂z i hi]
      · obtain ⟨Q', hQ'h, hQ'eq⟩ := clifford_conj_hermitian CS hQ₂h
        have : Q₃ = Q' := PauliOp.toMatrix_injective ((hS_inv Q₂).symm.trans hQ'eq)
        rwa [this]
  obtain ⟨C₃, Q₃, hfixZ3, hQ₃x, hQ₃z, hQ₃h, hconj3⟩ := hclearY
  have hX0 : unsignedPauli Q₃.xVec Q₃.zVec = pauliXAt ⟨0, hn⟩ := by
    ext i <;> simp [unsignedPauli_eq, pauliXAt_eq, PauliOp.ofLocalFactors_def, hQ₃x, hQ₃z]
  rcases hermitianPauli_eq_pm_unsigned hQ₃h with hpos | hneg
  · refine ⟨hn, C₃ * (C₂ * C₁), ?_, ?_⟩
    · exact conj_step_compose (C₂ * C₁) C₃ (conj_step_compose C₁ C₂ hC₁P hfixZ2) hfixZ3
    · rw [← hX0, ← hpos]
      exact conj_step_compose (C₂ * C₁) C₃ (conj_step_compose C₁ C₂ hC₁Q hconj2) hconj3
  · -- Flip $-X_0 \mapsto +X_0$ using $Z_0$ (which fixes $Z_0$!):
    let CZ0 : CliffordGroup n := ⟨pauliUnitary (pauliZAt ⟨0, hn⟩), pauliUnitary_mem_cliffordGroup _⟩
    have hZfix : (CZ0.1 : QubitMatrix n) * (pauliZAt ⟨0, hn⟩).toMatrix * (CZ0.1 : QubitMatrix n)ᴴ =
        (pauliZAt ⟨0, hn⟩).toMatrix := by
      simp only [CZ0, coe_pauliUnitary]
      rw [toMatrix_mul_self_of_hermitian (isHermitianPauli_pauliZAt _), Matrix.one_mul,
        (isHermitianPauli_iff_matrix_isHermitian _).mp (isHermitianPauli_pauliZAt _)]
    have hXflip : (CZ0.1 : QubitMatrix n) * Q₃.toMatrix * (CZ0.1 : QubitMatrix n)ᴴ =
        (pauliXAt ⟨0, hn⟩).toMatrix := by
      rw [hneg, hX0, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne]
      have hantiZX : Anticommute (pauliZAt (⟨0, hn⟩ : Fin n)) (pauliXAt ⟨0, hn⟩) := by
        rw [anticommute_iff_symplecticInner_eq_one, PauliOp.symplecticInner_def,
          Finset.sum_eq_single ⟨0, hn⟩]
        · simp [PauliOp.symplecticVec_apply, pauliXAt_eq, pauliZAt_eq]
        · intro q _ hq
          simp [PauliOp.symplecticVec_apply, pauliXAt_eq, pauliZAt_eq, Pi.single_eq_of_ne hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [CZ0, coe_pauliUnitary]
      rw [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
        toMatrix_mul_of_anticommute hantiZX, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
        (isHermitianPauli_iff_matrix_isHermitian _).mp (isHermitianPauli_pauliZAt _),
        toMatrix_mul_self_of_hermitian (isHermitianPauli_pauliZAt _), Matrix.mul_one]
    refine ⟨hn, CZ0 * (C₃ * (C₂ * C₁)), ?_, ?_⟩
    · exact conj_step_compose (C₃ * (C₂ * C₁)) CZ0
        (conj_step_compose (C₂ * C₁) C₃ (conj_step_compose C₁ C₂ hC₁P hfixZ2) hfixZ3) hZfix
    · exact conj_step_compose (C₃ * (C₂ * C₁)) CZ0
        (conj_step_compose (C₂ * C₁) C₃ (conj_step_compose C₁ C₂ hC₁Q hconj2) hconj3) hXflip

/-- **Commuting-Pair Clifford Transitivity** (`main.tex:516`):
for any two commuting non-scalar Hermitian Paulis $P, Q$ with $(P_x, P_z) \neq (Q_x, Q_z)$
(i.e. $PQ \neq \pm I$), we have $n \ge 2$ and there exists $C \in \mathcal{C}_n$ such that
$C P C^\dagger = Z_0$ and $C Q C^\dagger = Z_1$. -/
theorem exists_clifford_conj_comm_pair {n : ℕ} {P Q : PauliOp (Fin n)}
    (hP : IsHermitianPauli P) (hPns : IsNonScalarPauli P)
    (hQ : IsHermitianPauli Q) (hQns : IsNonScalarPauli Q)
    (hcomm : Commute P Q) (hdiff : P.xVec ≠ Q.xVec ∨ P.zVec ≠ Q.zVec) :
    ∃ (hn : 1 < n) (C : CliffordGroup n),
      (C.1 : QubitMatrix n) * P.toMatrix * (C.1 : QubitMatrix n)ᴴ =
          (pauliZAt (⟨0, by omega⟩ : Fin n)).toMatrix ∧
      (C.1 : QubitMatrix n) * Q.toMatrix * (C.1 : QubitMatrix n)ᴴ =
          (pauliZAt (⟨1, hn⟩ : Fin n)).toMatrix := by
  have hn0 : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    subst this
    rcases (isNonScalarPauli_iff P).mp hPns with hx | hz
    · exact hx (funext fun i ↦ Fin.elim0 i)
    · exact hz (funext fun i ↦ Fin.elim0 i)
  obtain ⟨C₁, hC₁P⟩ := exists_clifford_conj_eq_pauliZ0 hn0 hP hPns
  obtain ⟨Q₁, hQ₁h, hQ₁ns, hC₁Q⟩ := clifford_conj_nonScalar_hermitian C₁ hQ hQns
  have hcomm1 : Commute (pauliZAt (⟨0, hn0⟩ : Fin n)) Q₁ := by
    apply PauliOp.toMatrix_injective
    rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, ← hC₁P, ← hC₁Q]
    have hmul : ∀ A B : QubitMatrix n,
        ((C₁.1 : QubitMatrix n) * A * (C₁.1 : QubitMatrix n)ᴴ) *
        ((C₁.1 : QubitMatrix n) * B * (C₁.1 : QubitMatrix n)ᴴ) =
        (C₁.1 : QubitMatrix n) * (A * B) * (C₁.1 : QubitMatrix n)ᴴ := fun A B ↦ by
      simp only [Matrix.mul_assoc]
      congr 2; rw [← Matrix.mul_assoc ((C₁.1 : QubitMatrix n)ᴴ), unitary_conjTranspose_mul,
        Matrix.one_mul]
    rw [hmul, hmul, ← PauliOp.toMatrix_mul, hcomm.eq, PauliOp.toMatrix_mul]
  have hQ₁x0 : Q₁.xVec ⟨0, hn0⟩ = 0 := by
    have hsi := (PauliOp.commute_iff_symplecticInner_eq_zero _ Q₁).mp hcomm1
    rw [PauliOp.symplecticInner_def, Finset.sum_eq_single ⟨0, hn0⟩] at hsi
    · simpa [pauliZAt_eq] using hsi
    · intro q _ hq; simp [pauliZAt_eq, Pi.single_eq_of_ne hq]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htail : ∃ r : Fin n, 1 ≤ r.val ∧ (Q₁.xVec r ≠ 0 ∨ Q₁.zVec r ≠ 0) := by
    by_contra hno
    push Not at hno
    -- Then `Q₁` is supported only on qubit 0 with `xVec 0 = 0`, so `Q₁ = ±Z_0` (since non-scalar)!
    have hQ₁z0 : Q₁.zVec ⟨0, hn0⟩ = 1 := by
      by_contra hz0
      have hz0' : Q₁.zVec ⟨0, hn0⟩ = 0 := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ hz0
      rcases (isNonScalarPauli_iff Q₁).mp hQ₁ns with hx | hz
      · apply hx; ext i; by_cases hi : i = ⟨0, hn0⟩
        · subst hi; exact hQ₁x0
        · exact (hno i (by have := Fin.val_ne_of_ne hi; dsimp at this; omega)).1
      · apply hz; ext i; by_cases hi : i = ⟨0, hn0⟩
        · subst hi; exact hz0'
        · exact (hno i (by have := Fin.val_ne_of_ne hi; dsimp at this; omega)).2
    have hQ₁xz : Q₁.xVec = (pauliZAt ⟨0, hn0⟩).xVec ∧ Q₁.zVec = (pauliZAt ⟨0, hn0⟩).zVec := by
      constructor <;> ext i <;> by_cases hi : i = ⟨0, hn0⟩
      · subst hi; simp [pauliZAt_eq, hQ₁x0]
      · simp [pauliZAt_eq, (hno i (by have := Fin.val_ne_of_ne hi; dsimp at this; omega)).1]
      · subst hi; simp [pauliZAt_eq, hQ₁z0]
      · simp [pauliZAt_eq, Pi.single_eq_of_ne hi,
          (hno i (by have := Fin.val_ne_of_ne hi; dsimp at this; omega)).2]
    have huns : unsignedPauli Q₁.xVec Q₁.zVec = pauliZAt ⟨0, hn0⟩ := by
      ext i <;> simp [unsignedPauli_eq, pauliZAt_eq, PauliOp.ofLocalFactors_def, hQ₁xz.1, hQ₁xz.2]
    -- Then $Q_1 = \pm Z_0$, so $Q = \pm P$, contradicting `hdiff`!
    have hPQ : Q.toMatrix = P.toMatrix ∨ Q.toMatrix = -P.toMatrix := by
      have hback : ∀ (M : QubitMatrix n),
          (C₁.1 : QubitMatrix n)ᴴ * ((C₁.1 : QubitMatrix n) * M * (C₁.1 : QubitMatrix n)ᴴ) *
            (C₁.1 : QubitMatrix n) = M := fun M ↦ by
        simp only [← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
        simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
      rcases hermitianPauli_eq_pm_unsigned hQ₁h with hpos | hneg
      · left
        rw [← hback Q.toMatrix, hC₁Q, hpos, huns, ← hC₁P, hback P.toMatrix]
      · right
        rw [← hback Q.toMatrix, hC₁Q, hneg, huns, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne,
          Matrix.neg_mul, Matrix.one_mul, ← hC₁P, Matrix.mul_neg, Matrix.neg_mul, hback P.toMatrix]
    have htr0 := trace_pauli_conjTranspose_mul_eq_zero hdiff
    rcases hPQ with hpos | hneg
    · rw [hpos, trace_pauli_conjTranspose_mul_self] at htr0
      exact pow_ne_zero n (by norm_num) htr0
    · rw [hneg, Matrix.mul_neg, Matrix.trace_neg, trace_pauli_conjTranspose_mul_self,
        neg_eq_zero] at htr0
      exact pow_ne_zero n (by norm_num) htr0
  rcases htail with ⟨r, hr1, hrne⟩
  have hn : 1 < n := by omega
  obtain ⟨C₂, Q₂, hfix2, hoth2, hge2, hQ₂h, hconj2⟩ :=
    exists_clifford_conj_pauliZ_ge 1 ⟨1, hn⟩ le_rfl hQ₁h ⟨r, hr1, hrne⟩
  have hlt01 : (⟨0, by omega⟩ : Fin n).val < 1 := by simp
  have hQ₂x0 : Q₂.xVec ⟨0, by omega⟩ = 0 := (hoth2 ⟨0, by omega⟩ hlt01).1.trans hQ₁x0
  have h01_fin : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by intro h; simp at h
  -- If `Q₂.zVec 0 = 1` (i.e. `±Z_0 Z_1`), apply `CNOT_{0 → 1}†` (fixes `Z_0`, maps `±Z_0 Z_1 ↦
  -- ±Z_1`!):
  have hclearZ0 : ∃ (C₃ : CliffordGroup n) (Q₃ : PauliOp (Fin n)),
      (C₃.1 : QubitMatrix n) * (pauliZAt ⟨0, by omega⟩).toMatrix * (C₃.1 : QubitMatrix n)ᴴ =
        (pauliZAt ⟨0, by omega⟩).toMatrix ∧
      Q₃.xVec = 0 ∧ Q₃.zVec = Pi.single ⟨1, hn⟩ 1 ∧ IsHermitianPauli Q₃ ∧
      (C₃.1 : QubitMatrix n) * Q₂.toMatrix * (C₃.1 : QubitMatrix n)ᴴ = Q₃.toMatrix := by
    by_cases hz0 : Q₂.zVec ⟨0, by omega⟩ = 0
    · refine ⟨1, Q₂, by simp, ?_, ?_, hQ₂h, by simp⟩
      · ext i; by_cases hi : i = ⟨0, by omega⟩
        · subst hi; exact hQ₂x0
        · exact (hge2 i (by have := Fin.val_ne_of_ne hi; dsimp at this; omega)).1
      · ext i; by_cases hi : i = ⟨0, by omega⟩
        · subst hi; simp [hz0]
        · rw [(hge2 i (by have := Fin.val_ne_of_ne hi; dsimp at this; omega)).2]
          by_cases hi1 : i = ⟨1, hn⟩ <;> simp [hi1]
    · have hz01 : Q₂.zVec ⟨0, by omega⟩ = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hz0
      let CC : CliffordGroup n := ⟨cnotGate h01_fin, cnotGate_mem_cliffordGroup h01_fin⟩⁻¹
      have hCNOT_inv : ∀ R : PauliOp (Fin n),
          (CC.1 : QubitMatrix n) * R.toMatrix * (CC.1 : QubitMatrix n)ᴴ =
            (conjPauliByCNOT ⟨0, by omega⟩ ⟨1, hn⟩ R).toMatrix := by
        intro R
        change (cnotGate h01_fin : QubitMatrix n)ᴴ * R.toMatrix *
            ((cnotGate h01_fin : QubitMatrix n)ᴴ)ᴴ = _
        rw [Matrix.conjTranspose_conjTranspose]
        exact conjPauliByCNOT_correct h01_fin R
      let Q₃ := conjPauliByCNOT ⟨0, by omega⟩ ⟨1, hn⟩ Q₂
      refine ⟨CC, Q₃, ?_, ?_, ?_, ?_, hCNOT_inv Q₂⟩
      · rw [hCNOT_inv]; congr 1; ext t
        · simp [pauliZAt_eq]
        · by_cases ht : t = ⟨1, hn⟩ <;> simp [pauliZAt_eq, ht]
        · by_cases ht : t = ⟨0, by omega⟩
          · subst ht; simp [pauliZAt_eq]
          · simp [pauliZAt_eq, Function.update_of_ne ht]
      · ext i; by_cases hi1 : i = ⟨1, hn⟩
        · subst hi1; simp [Q₃, hQ₂x0, (hge2 ⟨1, hn⟩ le_rfl).1]
        · by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0; simp [Q₃, hQ₂x0]
          · simp [Q₃, Function.update_of_ne hi1,
              (hge2 i (by have := Fin.val_ne_of_ne hi0; dsimp at this; omega)).1]
      · ext i; by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0
          simp only [Q₃, conjPauliByCNOT_zVec, Function.update_self, hz01, (hge2 ⟨1, hn⟩ le_rfl).2,
            ↓reduceIte, Pi.single_eq_of_ne h01_fin]
          decide
        · simp only [Q₃, conjPauliByCNOT_zVec, Function.update_of_ne hi0,
            (hge2 i (by have := Fin.val_ne_of_ne hi0; dsimp at this; omega)).2]
          by_cases hi1 : i = ⟨1, hn⟩ <;> simp [hi1]
      · obtain ⟨Q', hQ'h, hQ'eq⟩ := clifford_conj_hermitian CC hQ₂h
        have : Q₃ = Q' := PauliOp.toMatrix_injective ((hCNOT_inv Q₂).symm.trans hQ'eq)
        rwa [this]
  obtain ⟨C₃, Q₃, hfix3, hQ₃x, hQ₃z, hQ₃h, hconj3⟩ := hclearZ0
  have hZ1 : unsignedPauli Q₃.xVec Q₃.zVec = pauliZAt ⟨1, hn⟩ := by
    ext i <;> simp [unsignedPauli_eq, pauliZAt_eq, PauliOp.ofLocalFactors_def, hQ₃x, hQ₃z]
  rcases hermitianPauli_eq_pm_unsigned hQ₃h with hpos | hneg
  · refine ⟨hn, C₃ * (C₂ * C₁), ?_, ?_⟩
    · exact conj_step_compose (C₂ * C₁) C₃
        (conj_step_compose C₁ C₂ hC₁P (hfix2 ⟨0, by omega⟩ hlt01)) hfix3
    · rw [← hZ1, ← hpos]
      exact conj_step_compose (C₂ * C₁) C₃ (conj_step_compose C₁ C₂ hC₁Q hconj2) hconj3
  · -- Flip $-Z_1 \mapsto +Z_1$ using $X_1$ (commutes with $Z_0$!):
    let CX1 : CliffordGroup n := ⟨pauliUnitary (pauliXAt ⟨1, hn⟩), pauliUnitary_mem_cliffordGroup _⟩
    have hZ0fix : (CX1.1 : QubitMatrix n) * (pauliZAt ⟨0, by omega⟩).toMatrix *
        (CX1.1 : QubitMatrix n)ᴴ = (pauliZAt ⟨0, by omega⟩).toMatrix := by
      have hcomm01 : Commute (pauliXAt (⟨1, hn⟩ : Fin n)) (pauliZAt ⟨0, by omega⟩) := by
        rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases hq : q = ⟨1, hn⟩
        · subst hq
          simp [PauliOp.symplecticVec_apply, pauliXAt_eq, pauliZAt_eq]
        · simp [PauliOp.symplecticVec_apply, pauliXAt_eq, pauliZAt_eq, Pi.single_eq_of_ne hq]
      simp only [CX1, coe_pauliUnitary]
      rw [← PauliOp.toMatrix_mul, hcomm01.eq, PauliOp.toMatrix_mul, Matrix.mul_assoc,
        (isHermitianPauli_iff_matrix_isHermitian _).mp (isHermitianPauli_pauliXAt _),
        toMatrix_mul_self_of_hermitian (isHermitianPauli_pauliXAt _), Matrix.mul_one]
    have hZ1flip : (CX1.1 : QubitMatrix n) * Q₃.toMatrix * (CX1.1 : QubitMatrix n)ᴴ =
        (pauliZAt ⟨1, hn⟩).toMatrix := by
      rw [hneg, hZ1, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne]
      have hanti1 : Anticommute (pauliXAt (⟨1, hn⟩ : Fin n)) (pauliZAt ⟨1, hn⟩) := by
        rw [anticommute_iff_symplecticInner_eq_one, PauliOp.symplecticInner_def,
          Finset.sum_eq_single ⟨1, hn⟩]
        · simp [PauliOp.symplecticVec_apply, pauliXAt_eq, pauliZAt_eq]
        · intro q _ hq
          simp [PauliOp.symplecticVec_apply, pauliXAt_eq, pauliZAt_eq, Pi.single_eq_of_ne hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [CX1, coe_pauliUnitary]
      rw [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
        toMatrix_mul_of_anticommute hanti1, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
        (isHermitianPauli_iff_matrix_isHermitian _).mp (isHermitianPauli_pauliXAt _),
        toMatrix_mul_self_of_hermitian (isHermitianPauli_pauliXAt _), Matrix.mul_one]
    refine ⟨hn, CX1 * (C₃ * (C₂ * C₁)), ?_, ?_⟩
    · exact conj_step_compose (C₃ * (C₂ * C₁)) CX1
        (conj_step_compose (C₂ * C₁) C₃
          (conj_step_compose C₁ C₂ hC₁P (hfix2 ⟨0, by omega⟩ hlt01)) hfix3) hZ0fix
    · exact conj_step_compose (C₃ * (C₂ * C₁)) CX1
        (conj_step_compose (C₂ * C₁) C₃ (conj_step_compose C₁ C₂ hC₁Q hconj2) hconj3) hZ1flip

/-! ### 4. Exact 24-Element Classification of $\mathcal{C}_1 / U(1)$ -/

/-- Six single-qubit Clifford coset representatives mapping $Z_0$ to
$\{Z, -Z, X, -X, Y, -Y\}$. -/
def clifford1Base : Fin 6 → CliffordGroup 1
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => ⟨pauliUnitary (pauliXAt 0), pauliUnitary_mem_cliffordGroup _⟩
  | ⟨2, _⟩ => ⟨hadamardGate 0, hadamardGate_mem_cliffordGroup 0⟩
  | ⟨3, _⟩ => ⟨hadamardGate 0, hadamardGate_mem_cliffordGroup 0⟩ *
      ⟨pauliUnitary (pauliXAt 0), pauliUnitary_mem_cliffordGroup _⟩
  | ⟨4, _⟩ => ⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩ *
      ⟨hadamardGate 0, hadamardGate_mem_cliffordGroup 0⟩
  | ⟨5, _⟩ => ⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩ *
      ⟨hadamardGate 0, hadamardGate_mem_cliffordGroup 0⟩ *
      ⟨pauliUnitary (pauliXAt 0), pauliUnitary_mem_cliffordGroup _⟩

/-- The 24 single-qubit Clifford representatives `clifford1Base a * S^b` modulo global phase. -/
def clifford1Rep (a : Fin 6) (b : Fin 4) : CliffordGroup 1 :=
  clifford1Base a * (⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩ : CliffordGroup 1) ^ b.val

theorem clifford1Rep_eq (a : Fin 6) (b : Fin 4) :
    clifford1Rep a b =
      clifford1Base a *
        (⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩ : CliffordGroup 1) ^ b.val := by
  rfl

theorem clifford1Base_eq (a : Fin 6) :
    clifford1Base a = match a with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => ⟨pauliUnitary (pauliXAt 0), pauliUnitary_mem_cliffordGroup _⟩
      | ⟨2, _⟩ => ⟨hadamardGate 0, hadamardGate_mem_cliffordGroup 0⟩
      | ⟨3, _⟩ => ⟨hadamardGate 0, hadamardGate_mem_cliffordGroup 0⟩ *
          ⟨pauliUnitary (pauliXAt 0), pauliUnitary_mem_cliffordGroup _⟩
      | ⟨4, _⟩ => ⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩ *
          ⟨hadamardGate 0, hadamardGate_mem_cliffordGroup 0⟩
      | ⟨5, _⟩ => ⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩ *
          ⟨hadamardGate 0, hadamardGate_mem_cliffordGroup 0⟩ *
          ⟨pauliUnitary (pauliXAt 0), pauliUnitary_mem_cliffordGroup _⟩ := by
  fin_cases a <;> rfl

/-- Every single-qubit Clifford $C \in \mathcal{C}_1$ equals
$\omega \cdot \mathrm{clifford1Rep}\,a\,b$ for some unit-modulus phase $\omega \in U(1)$ and
$(a, b) \in \mathrm{Fin}\,6 \times \mathrm{Fin}\,4$. -/
theorem clifford1_exists_phase_eq (C : CliffordGroup 1) :
    ∃ (ω : ℂ) (a : Fin 6) (b : Fin 4),
      ‖ω‖ = 1 ∧ (C.1 : QubitMatrix 1) = ω • ((clifford1Rep a b).1 : QubitMatrix 1) := by
  -- Step 1: Identify $P = C Z_0 C^\dagger \in \{\pm Z_0, \pm X_0, \pm Y_0\}$ and pick `a : Fin 6`:
  obtain ⟨P, hPh, hPns, hPeq⟩ := clifford_conj_nonScalar_hermitian C
    (isHermitianPauli_pauliZAt 0) (isNonScalarPauli_pauliZAt 0)
  have hbaseZ : ∀ a : Fin 6,
      ((clifford1Base a).1 : QubitMatrix 1) * (pauliZAt 0).toMatrix *
        ((clifford1Base a).1 : QubitMatrix 1)ᴴ =
      match a with
      | ⟨0, _⟩ => (pauliZAt 0).toMatrix
      | ⟨1, _⟩ => -(pauliZAt 0).toMatrix
      | ⟨2, _⟩ => (pauliXAt 0).toMatrix
      | ⟨3, _⟩ => -(pauliXAt 0).toMatrix
      | ⟨4, _⟩ => (pauliYAt 0).toMatrix
      | ⟨5, _⟩ => -(pauliYAt 0).toMatrix := by
    intro a
    have hZ_ent : ∀ u v : Fin 1 → ZMod 2,
        (pauliZAt 0).toMatrix u v = if u = v then (-1 : ℂ) ^ (v 0).val else 0 := fun u v ↦ by
      simp [pauliZAt_eq, PauliOp.toMatrix_apply]
    have hX_ent : ∀ u v : Fin 1 → ZMod 2,
        (pauliXAt 0).toMatrix u v = if u 0 ≠ v 0 then 1 else 0 := fun u v ↦ by
      simp only [pauliXAt_eq, PauliOp.toMatrix_apply, PauliOp.phase_pauliX, PauliOp.xVec_pauliX,
        PauliOp.zVec_pauliX, Pi.zero_apply, ZMod.val_zero, pow_zero, zero_mul,
        Finset.prod_const_one, one_mul]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        have h0 : u 0 = v 0 + 1 := by
          have := congrFun h 0
          simpa only [Pi.add_apply, Pi.single_eq_same] using this
        exact (by decide : ∀ x y : ZMod 2, x = y + 1 → x ≠ y) (u 0) (v 0) h0
      · intro h; ext i; fin_cases i
        change u 0 = v 0 + (Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1) 0
        rw [Pi.single_eq_same]
        exact (by decide : ∀ x y : ZMod 2, x ≠ y → x = y + 1) (u 0) (v 0) h
    have hY_ent : ∀ u v : Fin 1 → ZMod 2,
        (pauliYAt 0).toMatrix u v = if u 0 ≠ v 0 then Complex.I * (-1 : ℂ) ^ (v 0).val else 0 :=
          fun u v ↦ by
      simp only [pauliYAt_eq, PauliOp.toMatrix_apply, PauliOp.ofLocalFactors_def, zero_add,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.single_eq_same, one_mul,
        Finset.prod_singleton]
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hv4 : (1 : ZMod 4).val = 1 := by decide
      rw [hv1, Nat.cast_one, hv4, pow_one]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        have h0 : u 0 = v 0 + 1 := by
          have := congrFun h 0
          simpa only [Pi.add_apply, Pi.single_eq_same] using this
        exact (by decide : ∀ x y : ZMod 2, x = y + 1 → x ≠ y) (u 0) (v 0) h0
      · intro h; ext i; fin_cases i
        change u 0 = v 0 + (Pi.single (M := fun _ : Fin 1 ↦ ZMod 2) 0 1) 0
        rw [Pi.single_eq_same]
        exact (by decide : ∀ x y : ZMod 2, x ≠ y → x = y + 1) (u 0) (v 0) h
    have hmem1 : ∀ f : Fin 1 → ZMod 2, f = (fun _ ↦ 0) ∨ f = (fun _ ↦ 1) := fun f ↦ by
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (f 0) with h | h
      · left; ext i; fin_cases i; exact h
      · right; ext i; fin_cases i; exact h
    have huniv1 : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hmem1 f
    have hne01 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ : Fin 1 ↦ (1 : ZMod 2)) := fun h ↦ by
      have := congrFun h 0; exact (by decide : (0 : ZMod 2) ≠ 1) this
    have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
      have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
      field_simp [hne]; rw [sq]; exact h.symm
    fin_cases a <;>
      · ext u v
        rcases hmem1 u with rfl | rfl <;> rcases hmem1 v with rfl | rfl <;>
          simp only [clifford1Base, Subgroup.coe_mul, Submonoid.coe_mul, OneMemClass.coe_one,
            Matrix.conjTranspose_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.neg_apply, Matrix.one_apply, coe_pauliUnitary, hadamardGate_apply,
            phaseGate_apply, hZ_ent, hX_ent, hY_ent, huniv1, Finset.sum_pair hne01,
            hne01, hne01.symm, ↓reduceIte] <;>
          norm_num [Complex.star_def, Complex.I_sq, ZMod.val_zero, ZMod.val_one,
            (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1)] <;>
          first
            | linear_combination hsq2
            | linear_combination -hsq2
            | linear_combination Complex.I * hsq2
            | linear_combination -Complex.I * hsq2
            | linear_combination (2 : ℂ) * hsq2
            | linear_combination -(2 : ℂ) * hsq2
            | linear_combination (2 * Complex.I) * hsq2
            | linear_combination -(2 * Complex.I) * hsq2
  have hex_a : ∃ a : Fin 6,
      ((clifford1Base a).1 : QubitMatrix 1) * (pauliZAt 0).toMatrix *
        ((clifford1Base a).1 : QubitMatrix 1)ᴴ = P.toMatrix := by
    have hxz_cases : (P.xVec 0 = 0 ∧ P.zVec 0 = 1) ∨ (P.xVec 0 = 1 ∧ P.zVec 0 = 0) ∨
        (P.xVec 0 = 1 ∧ P.zVec 0 = 1) := by
      have hx : P.xVec 0 = 0 ∨ P.xVec 0 = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (P.xVec 0)
      have hz : P.zVec 0 = 0 ∨ P.zVec 0 = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (P.zVec 0)
      rcases hx with hx | hx <;> rcases hz with hz | hz
      · exfalso
        rcases (isNonScalarPauli_iff P).mp hPns with hx0 | hz0
        · apply hx0; ext i; fin_cases i; exact hx
        · apply hz0; ext i; fin_cases i; exact hz
      · exact Or.inl ⟨hx, hz⟩
      · exact Or.inr (Or.inl ⟨hx, hz⟩)
      · exact Or.inr (Or.inr ⟨hx, hz⟩)
    rcases hermitianPauli_eq_pm_unsigned hPh with hpos | hneg <;>
      rcases hxz_cases with ⟨hx, hz⟩ | ⟨hx, hz⟩ | ⟨hx, hz⟩
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [hbaseZ ⟨0, by omega⟩, hpos]; apply congrArg PauliOp.toMatrix
      ext i <;> (try fin_cases i) <;>
        simp [unsignedPauli_eq, pauliZAt_eq, PauliOp.ofLocalFactors_def, hx, hz]
    · refine ⟨⟨2, by omega⟩, ?_⟩
      rw [hbaseZ ⟨2, by omega⟩, hpos]; apply congrArg PauliOp.toMatrix
      ext i <;> (try fin_cases i) <;>
        simp [unsignedPauli_eq, pauliXAt_eq, PauliOp.ofLocalFactors_def, hx, hz]
    · refine ⟨⟨4, by omega⟩, ?_⟩
      rw [hbaseZ ⟨4, by omega⟩, hpos]; apply congrArg PauliOp.toMatrix
      ext i <;> (try fin_cases i) <;>
        simp [unsignedPauli_eq, pauliYAt_eq, PauliOp.ofLocalFactors_def, hx, hz]
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [hbaseZ ⟨1, by omega⟩, hneg, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne,
        Matrix.neg_mul, Matrix.one_mul]
      apply congrArg (- ·); apply congrArg PauliOp.toMatrix
      ext i <;> (try fin_cases i) <;>
        simp [unsignedPauli_eq, pauliZAt_eq, PauliOp.ofLocalFactors_def, hx, hz]
    · refine ⟨⟨3, by omega⟩, ?_⟩
      rw [hbaseZ ⟨3, by omega⟩, hneg, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne,
        Matrix.neg_mul, Matrix.one_mul]
      apply congrArg (- ·); apply congrArg PauliOp.toMatrix
      ext i <;> (try fin_cases i) <;>
        simp [unsignedPauli_eq, pauliXAt_eq, PauliOp.ofLocalFactors_def, hx, hz]
    · refine ⟨⟨5, by omega⟩, ?_⟩
      rw [hbaseZ ⟨5, by omega⟩, hneg, PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne,
        Matrix.neg_mul, Matrix.one_mul]
      apply congrArg (- ·); apply congrArg PauliOp.toMatrix
      ext i <;> (try fin_cases i) <;>
        simp [unsignedPauli_eq, pauliYAt_eq, PauliOp.ofLocalFactors_def, hx, hz]
  obtain ⟨a, haZ⟩ := hex_a
  let D : CliffordGroup 1 := (clifford1Base a)⁻¹ * C
  have hDZ : (D.1 : QubitMatrix 1) * (pauliZAt 0).toMatrix * (D.1 : QubitMatrix 1)ᴴ =
      (pauliZAt 0).toMatrix := by
    have hinv : ((clifford1Base a)⁻¹.1 : QubitMatrix 1) * P.toMatrix *
        ((clifford1Base a)⁻¹.1 : QubitMatrix 1)ᴴ = (pauliZAt 0).toMatrix := by
      have h1 : ((clifford1Base a)⁻¹.1 : QubitMatrix 1) *
          ((clifford1Base a).1 : QubitMatrix 1) = 1 := by
        simpa only [Subgroup.coe_mul, Submonoid.coe_mul, OneMemClass.coe_one] using
          congrArg (fun X : CliffordGroup 1 ↦ (X.1 : QubitMatrix 1))
            (inv_mul_cancel (clifford1Base a))
      have h2 : ((clifford1Base a).1 : QubitMatrix 1)ᴴ *
          ((clifford1Base a)⁻¹.1 : QubitMatrix 1)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
      rw [← haZ]
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
    exact conj_step_compose C (clifford1Base a)⁻¹ hPeq hinv
  let z0 : Fin 1 → ZMod 2 := fun _ ↦ 0
  let z1 : Fin 1 → ZMod 2 := fun _ ↦ 1
  have hmem1 : ∀ f : Fin 1 → ZMod 2, f = z0 ∨ f = z1 := fun f ↦ by
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (f 0) with h | h
    · left; ext i; fin_cases i; exact h
    · right; ext i; fin_cases i; exact h
  have huniv1 : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {z0, z1} := by
    ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hmem1 f
  have hne01 : z0 ≠ z1 := fun h ↦ by
    have := congrFun h 0; exact (by decide : (0 : ZMod 2) ≠ 1) this
  have hDZ_comm : (D.1 : QubitMatrix 1) * (pauliZAt 0).toMatrix =
      (pauliZAt 0).toMatrix * (D.1 : QubitMatrix 1) := by
    calc
      (D.1 : QubitMatrix 1) * (pauliZAt 0).toMatrix
          = ((D.1 : QubitMatrix 1) * (pauliZAt 0).toMatrix * (D.1 : QubitMatrix 1)ᴴ) *
              (D.1 : QubitMatrix 1) := by
              simp only [Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
      _ = (pauliZAt 0).toMatrix * (D.1 : QubitMatrix 1) := by rw [hDZ]
  have hD01 : (D.1 : QubitMatrix 1) z0 z1 = 0 := by
    have h := congrFun (congrFun hDZ_comm z0) z1
    simp only [Matrix.mul_apply, huniv1, Finset.sum_pair hne01, pauliZAt_eq,
      PauliOp.toMatrix_apply, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
      ZMod.val_zero, pow_zero, add_zero, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Pi.single_eq_same] at h
    simp only [hne01, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      show z0 0 = 0 from rfl, show z1 0 = 1 from rfl, ZMod.val_zero, ZMod.val_one,
      pow_zero, pow_one, mul_neg_one] at h
    linear_combination -(1 / 2 : ℂ) * h
  have hD10 : (D.1 : QubitMatrix 1) z1 z0 = 0 := by
    have h := congrFun (congrFun hDZ_comm z1) z0
    simp only [Matrix.mul_apply, huniv1, Finset.sum_pair hne01, pauliZAt_eq,
      PauliOp.toMatrix_apply, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
      ZMod.val_zero, pow_zero, add_zero, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Pi.single_eq_same] at h
    simp only [hne01.symm, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      show z0 0 = 0 from rfl, show z1 0 = 1 from rfl, ZMod.val_zero, ZMod.val_one,
      pow_zero, pow_one, neg_one_mul, mul_one] at h
    linear_combination (1 / 2 : ℂ) * h
  set ω : ℂ := (D.1 : QubitMatrix 1) z0 z0
  have hω_norm : ‖ω‖ = 1 := by
    have h := congrFun (congrFun (unitary_conjTranspose_mul D.1) z0) z0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, huniv1,
      Finset.sum_pair hne01, hD10, star_zero, zero_mul, add_zero] at h
    have hsq : (‖ω‖ : ℝ) ^ 2 = 1 := by
      have hre := congrArg Complex.re h
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg ω]
  -- Step 2: Check $Q = D X_0 D^\dagger \in \{X_0, -X_0, Y_0, -Y_0\}$ to pin `D z1 z1 / ω ∈ {1, i,
  -- -1, -i}`:
  obtain ⟨Q, hQh, hQeq⟩ := clifford_conj_hermitian D (isHermitianPauli_pauliXAt 0)
  have hDX10 : (D.1 : QubitMatrix 1) z1 z1 * star ω = Q.toMatrix z1 z0 := by
    have h := congrFun (congrFun hQeq z1) z0
    have hX10 : (pauliXAt 0).toMatrix z1 z0 = 1 := by
      have h11' : z1 = z0 + Pi.single 0 1 := by ext i; fin_cases i; simp [z0, z1]
      simp [pauliXAt_eq, PauliOp.toMatrix_apply, h11']
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, huniv1, Finset.sum_pair hne01,
      hD01, hD10, star_zero, mul_zero, zero_mul, add_zero, zero_add, hX10, mul_one] at h
    exact h
  have hQ10_val : Q.toMatrix z1 z0 = 1 ∨ Q.toMatrix z1 z0 = Complex.I ∨
      Q.toMatrix z1 z0 = -1 ∨ Q.toMatrix z1 z0 = -Complex.I := by
    have hne : Q.toMatrix z1 z0 ≠ 0 := by
      rw [← hDX10]
      have h11 : ‖(D.1 : QubitMatrix 1) z1 z1‖ = 1 := by
        have h := congrFun (congrFun (unitary_conjTranspose_mul D.1) z1) z1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, huniv1,
          Finset.sum_pair hne01, hD01, star_zero, zero_mul, zero_add] at h
        have hre := congrArg Complex.re h
        rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.one_re] at hre
        nlinarith [norm_nonneg ((D.1 : QubitMatrix 1) z1 z1)]
      have hω_ne : star ω ≠ 0 := by
        rw [Complex.star_def]
        exact (map_ne_zero _).mpr (norm_ne_zero_iff.mp (by rw [hω_norm]; norm_num))
      exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [h11]; norm_num)) hω_ne
    simp only [PauliOp.toMatrix_apply] at hne ⊢
    have hcond : z1 = z0 + Q.xVec := by
      by_contra hc; simp [hc] at hne
    simp only [hcond, ↓reduceIte, z0, mul_zero, ZMod.val_zero, pow_zero, Finset.prod_const_one,
      mul_one]
    have hph : Q.phase = 0 ∨ Q.phase = 1 ∨ Q.phase = 2 ∨ Q.phase = 3 :=
      (by decide : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) Q.phase
    rcases hph with hp | hp | hp | hp
    · left; rw [hp]; simp
    · right; left; rw [hp, (by decide : (1 : ZMod 4).val = 1)]; simp
    · right; right; left; rw [hp, (by decide : (2 : ZMod 4).val = 2), Complex.I_sq]
    · right; right; right; rw [hp, (by decide : (3 : ZMod 4).val = 3), pow_three]; simp
  have hω_star : star ω * ω = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hω_norm]; norm_num
  have hD11_eq : (D.1 : QubitMatrix 1) z1 z1 = ω * Q.toMatrix z1 z0 := by
    calc
      (D.1 : QubitMatrix 1) z1 z1 = (D.1 : QubitMatrix 1) z1 z1 * (star ω * ω) := by
          rw [hω_star, mul_one]
      _ = ((D.1 : QubitMatrix 1) z1 z1 * star ω) * ω := by ring
      _ = ω * Q.toMatrix z1 z0 := by rw [hDX10]; ring
  have hpowS : ∀ b : Fin 4,
      (((⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩ : CliffordGroup 1) ^ b.val).1 :
        QubitMatrix 1) =
        Matrix.of fun u v ↦ if u = v then (if u 0 = 0 then 1 else Complex.I ^ b.val) else 0 := by
    intro b
    have hnat : ∀ k : ℕ,
        (((⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩ : CliffordGroup 1) ^ k).1 :
          QubitMatrix 1) =
        Matrix.of fun u v ↦ if u = v then (if u 0 = 0 then 1 else Complex.I ^ k) else 0 := by
      intro k
      induction k with
      | zero =>
        ext u v; simp only [pow_zero, OneMemClass.coe_one, Matrix.one_apply, Matrix.of_apply,
          pow_zero, ite_self]
      | succ k ih =>
        rw [pow_succ, Subgroup.coe_mul, Submonoid.coe_mul, ih]
        ext u v
        simp only [Matrix.mul_apply, Matrix.of_apply, phaseGate_apply, huniv1,
          Finset.sum_pair hne01]
        rcases hmem1 u with rfl | rfl <;> rcases hmem1 v with rfl | rfl <;>
          simp [z0, z1, hne01, hne01.symm, pow_succ]
    exact hnat b.val
  have hchoose_b : ∃ b : Fin 4, Q.toMatrix z1 z0 = Complex.I ^ b.val := by
    rcases hQ10_val with h | h | h | h
    · exact ⟨⟨0, by omega⟩, by rw [h]; simp⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
    · exact ⟨⟨2, by omega⟩, by rw [h]; simp [Complex.I_sq]⟩
    · exact ⟨⟨3, by omega⟩, by rw [h]; simp [pow_three]⟩
  obtain ⟨b, hb⟩ := hchoose_b
  refine ⟨ω, a, b, hω_norm, ?_⟩
  have hDeq : (D.1 : QubitMatrix 1) =
      ω • (((⟨phaseGate 0, phaseGate_mem_cliffordGroup 0⟩ : CliffordGroup 1) ^ b.val).1 :
        QubitMatrix 1) := by
    rw [hpowS b]
    ext u v
    rcases hmem1 u with rfl | rfl <;> rcases hmem1 v with rfl | rfl
    · simp [z0, ω]
    · simp [z0, z1, hne01, hD01]
    · simp [z0, z1, hne01.symm, hD10]
    · rw [hD11_eq, hb]; simp [z1]
  have hCD : (C.1 : QubitMatrix 1) =
      ((clifford1Base a).1 : QubitMatrix 1) * (D.1 : QubitMatrix 1) := by
    have hmul : clifford1Base a * D = C := by simp [D]
    simpa only [Subgroup.coe_mul, Submonoid.coe_mul] using
      (congrArg (fun X : CliffordGroup 1 ↦ (X.1 : QubitMatrix 1)) hmul).symm
  rw [hCD, hDeq, Matrix.mul_smul]
  rfl

end Papers.arxiv_1902_02359
