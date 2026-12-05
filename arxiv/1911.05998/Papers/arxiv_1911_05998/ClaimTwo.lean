module

public import Papers.arxiv_1911_05998.ClaimOne

/-!
# Section 4, Claim 2 and Case 2 Attachment Decomposition (`arXiv:1911.05998`)

Formalization of Claim 2 and the converse-digraph duality lemmas for Case 2 of Theorem D from
Samvel Kh. Darbinyan, *Cycles of many lengths in digraphs with Meyniel-like condition*
(`arXiv:1911.05998`, `main.tex`, lines 303–397), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Converse-digraph cyclic duality (`cycleOpenBetween_reverse_eq_reverse`,
   `cycleSubpath_reverse_eq_reverse`, `isAttachmentDecomp_reverse`)**:
   transports `cycleOpenBetween`, `cycleSubpath`, and `IsAttachmentDecomp` between `D` and
   `D.reverse` along `C.reverse`.
2. **Claim 2 (`theoremD_claim2`) and Case 2 decomposition (`exists_attachmentDecomp_case2`)**:
   establishes the base step at `A_0` or `A_{h-1}` (via `D.reverse`), proves the downward
   induction step `t + 1 → t`, and packages Claim 1 and Claim 2 into `IsAttachmentDecomp`.

## Main declarations

- `Papers.arxiv_1911_05998.cycleOpenBetween_reverse_eq_reverse`,
  `Papers.arxiv_1911_05998.cycleSubpath_reverse_eq_reverse`,
  `Papers.arxiv_1911_05998.isAttachmentDecomp_reverse`
- `Papers.arxiv_1911_05998.theoremD_claim2`,
  `Papers.arxiv_1911_05998.exists_attachmentDecomp_case2`

## Source correspondence

- `main.tex` (`arXiv:1911.05998`, Section 4, lines 303–397):
  `theoremD_claim2`, `exists_attachmentDecomp_case2`.
-/

public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

/-! ### Converse Digraph Duality -/

section ClaimTwoReverse

variable {V : Type*}

private lemma mod_reverse_idx {m t : ℕ} (hm : 0 < m) :
    (m - 1 - (m - 1 - t % m) % m) % m = t % m := by
  have ht := Nat.mod_lt t hm
  rw [Nat.mod_eq_of_lt (by omega : m - 1 - t % m < m),
    show m - 1 - (m - 1 - t % m) = t % m by omega, Nat.mod_eq_of_lt ht]

private lemma cyclicDist_reverse_idx {m a b : ℕ} (hm : 0 < m) :
    cyclicDist m (m - 1 - b % m) (m - 1 - a % m) = cyclicDist m a b := by
  have ha := Nat.mod_lt a hm; have hb := Nat.mod_lt b hm
  rw [cyclicDist_def, cyclicDist_def,
    Nat.mod_eq_of_lt (by omega : m - 1 - a % m < m),
    Nat.mod_eq_of_lt (by omega : m - 1 - b % m < m)]
  by_cases hle : a % m ≤ b % m
  · have h1 : (m - 1 - a % m + m - (m - 1 - b % m)) % m = b % m - a % m := by
      rw [show m - 1 - a % m + m - (m - 1 - b % m) = (b % m - a % m) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (b % m + m - a % m) % m = b % m - a % m := by
      rw [show b % m + m - a % m = (b % m - a % m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
  · rw [Nat.mod_eq_of_lt (by omega : m - 1 - a % m + m - (m - 1 - b % m) < m),
      Nat.mod_eq_of_lt (by omega : b % m + m - a % m < m)]
    omega

private lemma add_left_mod_cancel {m s x y : ℕ} (hm : 0 < m)
    (heq : (s + x) % m = (s + y) % m) : x % m = y % m := by
  have hlt := Nat.mod_lt s hm; have hdiv := Nat.div_add_mod s m
  have hk : (s + (m - s % m)) % m = 0 := by
    rw [show s + (m - s % m) = m * (s / m + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.mul_mod_right]
  have h1 : (s + (m - s % m) + x) % m = x % m := by
    rw [Nat.add_mod (s + _), hk, zero_add, Nat.mod_mod]
  have h2 : (s + (m - s % m) + y) % m = y % m := by
    rw [Nat.add_mod (s + _), hk, zero_add, Nat.mod_mod]
  rw [← h1, ← h2, show s + (m - s % m) + x = (s + x) + (m - s % m) by omega,
    show s + (m - s % m) + y = (s + y) + (m - s % m) by omega, Nat.add_mod (s + x), heq,
    ← Nat.add_mod (s + y)]

private lemma mod_reverse_add_eq {m a b t d : ℕ} (hm : 0 < m)
    (hmod : (a + d) % m = b % m) (ht : t ≤ d) :
    (m - 1 - ((m - 1 - b % m) + t) % m) % m = (a + (d - t)) % m := by
  have hb := Nat.mod_lt b hm
  let s := (m - 1 - b % m) + t
  have hs_lt := Nat.mod_lt s hm
  have h1 : (s + (m - 1 - s % m)) % m = (m - 1) % m := by
    rw [Nat.add_mod s, Nat.mod_eq_of_lt (by omega : m - 1 - s % m < m),
      show s % m + (m - 1 - s % m) = m - 1 by omega]
  have h2 : (s + (a + (d - t))) % m = (m - 1) % m := by
    have hs1 : s + (a + (d - t)) = (m - 1 - b % m) + (a + d) := by dsimp only [s]; omega
    rw [hs1, Nat.add_mod (m - 1 - b % m), Nat.mod_eq_of_lt (by omega : m - 1 - b % m < m),
      hmod, show m - 1 - b % m + b % m = m - 1 by omega]
  exact add_left_mod_cancel hm (h1.trans h2.symm)

/-- Reversing `C` reverses the open cyclic interval `cycleOpenBetween` between the mirrored
endpoints `m - 1 - b % m` and `m - 1 - a % m`. -/
theorem cycleOpenBetween_reverse_eq_reverse {C : List V} (hne : C ≠ []) (a b : ℕ) :
    cycleOpenBetween C.reverse (List.reverse_ne_nil_iff.mpr hne)
        (C.length - 1 - b % C.length) (C.length - 1 - a % C.length) =
      (cycleOpenBetween C hne a b).reverse := by
  have hpos := List.length_pos_iff.mpr hne
  have hd_eq : cyclicDist C.length (C.length - 1 - b % C.length)
      (C.length - 1 - a % C.length) = cyclicDist C.length a b := cyclicDist_reverse_idx hpos
  have hd_lt := cyclicDist_lt hpos a b
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [cycleOpenBetween_length_cyclicDist, List.length_reverse, List.length_reverse,
      cycleOpenBetween_length_cyclicDist, hd_eq]
  · simp only [cycleOpenBetween_eq_map_range, List.getElem_map, List.getElem_range,
      List.getElem_reverse, cycleGet_reverse_eq hne, List.length_reverse, List.length_map,
      List.length_range] at hi1 hi2 ⊢
    rw [hd_eq] at hi1; apply cycleGet_congr hne
    rw [show a + 1 + (cyclicDist C.length a b - 1 - 1 - i) =
        a + (cyclicDist C.length a b - (1 + i)) by omega,
      show C.length - 1 - b % C.length + 1 + i =
        (C.length - 1 - b % C.length) + (1 + i) by omega]
    exact mod_reverse_add_eq hpos (mod_add_cyclicDist hpos a b) (by omega)

/-- Reversing `C` reverses `cycleSubpath C hne b a` between the mirrored endpoints
`m - 1 - a % m` and `m - 1 - b % m`. -/
theorem cycleSubpath_reverse_eq_reverse {C : List V} (hne : C ≠ []) (a b : ℕ) :
    cycleSubpath C.reverse (List.reverse_ne_nil_iff.mpr hne)
        (C.length - 1 - a % C.length) (C.length - 1 - b % C.length) =
      (cycleSubpath C hne b a).reverse := by
  have hpos := List.length_pos_iff.mpr hne
  have hd_eq : cyclicDist C.length (C.length - 1 - a % C.length)
      (C.length - 1 - b % C.length) = cyclicDist C.length b a := cyclicDist_reverse_idx hpos
  have hd_lt := cyclicDist_lt hpos b a
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [cycleSubpath_length_cyclicDist, List.length_reverse, List.length_reverse,
      cycleSubpath_length_cyclicDist, hd_eq]
  · simp only [cycleSubpath_eq_map_range, List.getElem_map, List.getElem_range,
      List.getElem_reverse, cycleGet_reverse_eq hne, List.length_reverse, List.length_map,
      List.length_range] at hi1 hi2 ⊢
    rw [hd_eq] at hi1; apply cycleGet_congr hne
    rw [show b + (cyclicDist C.length b a + 1 - 1 - i) = b + (cyclicDist C.length b a - i) by
        omega]
    exact mod_reverse_add_eq hpos (mod_add_cyclicDist hpos b a) (by omega)

private lemma cycleOpenBetween_reverse_mem_iff {C : List V} (hne : C ≠ []) (a' b' : ℕ) (w : V) :
    w ∈ cycleOpenBetween C hne (C.length - 1 - b' % C.length)
        (C.length - 1 - a' % C.length) ↔
      w ∈ cycleOpenBetween C.reverse (List.reverse_ne_nil_iff.mpr hne) a' b' := by
  have hpos := List.length_pos_iff.mpr hne
  have hr : C.reverse.length = C.length := List.length_reverse
  rw [← List.mem_reverse, ← cycleOpenBetween_reverse_eq_reverse hne,
    mem_cycleOpenBetween_iff, mem_cycleOpenBetween_iff]
  have ha' : (C.length - 1 - (C.length - 1 - a' % C.length) % C.length) % C.length =
      a' % C.length := mod_reverse_idx hpos
  have hb' : (C.length - 1 - (C.length - 1 - b' % C.length) % C.length) % C.length =
      b' % C.length := mod_reverse_idx hpos
  have hd : cyclicDist C.reverse.length (C.length - 1 - (C.length - 1 - a' % C.length) % C.length)
      (C.length - 1 - (C.length - 1 - b' % C.length) % C.length) =
      cyclicDist C.reverse.length a' b' := by
    rw [← cyclicDist_mod_left, ← cyclicDist_mod_right, hr, ha', hb',
      ← hr, cyclicDist_mod_left, cyclicDist_mod_right]
  rw [hd]; refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have hget : cycleGet C.reverse (List.reverse_ne_nil_iff.mpr hne)
      (C.length - 1 - (C.length - 1 - a' % C.length) % C.length + 1 + t) =
      cycleGet C.reverse (List.reverse_ne_nil_iff.mpr hne) (a' + 1 + t) := by
    apply cycleGet_congr; rw [hr, Nat.add_mod _ t, Nat.add_mod _ 1, ha',
      ← Nat.add_mod a' 1, ← Nat.add_mod (a' + 1) t]
  rw [hget]

private lemma mod_reverse_ne {m a b : ℕ} (hm : 0 < m) (hab : a % m ≠ b % m) :
    (m - 1 - b % m) % m ≠ (m - 1 - a % m) % m := by
  have ha := Nat.mod_lt a hm; have hb := Nat.mod_lt b hm
  rw [Nat.mod_eq_of_lt (show m - 1 - b % m < m by omega),
    Nat.mod_eq_of_lt (show m - 1 - a % m < m by omega)]
  omega

private lemma list_getElem_eq_reverse {L₁ L₂ : List V} (h : L₁ = L₂.reverse) {k : ℕ}
    (hk₁ : k < L₁.length) (hk₂ : L₂.length - 1 - k < L₂.length) :
    L₁[k]'hk₁ = L₂[L₂.length - 1 - k]'hk₂ := by
  subst h; exact List.getElem_reverse _

/-- Reversing `D` and `C` reverses `IsAttachmentDecomp` by mirroring `A_part k ↦ A_part k.rev`,
`idx_a k ↦ m - 1 - idx_b k.rev % m`, and `idx_b k ↦ m - 1 - idx_a k.rev % m`. -/
theorem isAttachmentDecomp_reverse [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V} {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b) :
    IsAttachmentDecomp D.reverse (isDirectedCycle_reverse_iff.mpr hC) h
      (fun i ↦ A_part i.rev)
      (fun i ↦ C.length - 1 - idx_b i.rev % C.length)
      (fun i ↦ C.length - 1 - idx_a i.rev % C.length) := by
  classical
  obtain ⟨hh, hmax, hstrong, hmey, hloop, hnotHam, hAne, hmem_iff, hdisj, hAcomp, hAadj, hAno,
    hidx_ne, hatt_in, hatt_out, hBpos, hBcomp, hBout, hBin, hBdeg, hAdeg, hAkBk, hAtot,
    hends, hprev, hnext, hnoins⟩ := isAttachmentDecomp_iff.mp hdec
  let hCrev := isDirectedCycle_reverse_iff.mpr hC
  have hpos := hC.isDirectedPath.length_pos
  have hB_rev : ∀ k : Fin h, ∀ w, w ∈ cycleOpenBetween C.reverse hCrev.ne_nil
      (C.length - 1 - idx_b k.rev % C.length) (C.length - 1 - idx_a k.rev % C.length) ↔
      w ∈ cycleOpenBetween C hC.ne_nil (idx_a k.rev) (idx_b k.rev) := fun k w ↦ by
    rw [cycleOpenBetween_reverse_eq_reverse hC.ne_nil, List.mem_reverse]
  have hBlen_rev : ∀ k : Fin h, (cycleOpenBetween C.reverse hCrev.ne_nil
      (C.length - 1 - idx_b k.rev % C.length) (C.length - 1 - idx_a k.rev % C.length)).length =
      (cycleOpenBetween C hC.ne_nil (idx_a k.rev) (idx_b k.rev)).length := fun k ↦ by
    rw [cycleOpenBetween_reverse_eq_reverse hC.ne_nil, List.length_reverse]
  have hget_ia : ∀ k : Fin h,
      cycleGet C.reverse hCrev.ne_nil (C.length - 1 - idx_b k.rev % C.length) =
        cycleGet C hC.ne_nil (idx_b k.rev) := fun k ↦ by
    rw [cycleGet_reverse_eq hC.ne_nil]; exact cycleGet_congr hC.ne_nil (mod_reverse_idx hpos)
  have hget_ib : ∀ k : Fin h,
      cycleGet C.reverse hCrev.ne_nil (C.length - 1 - idx_a k.rev % C.length) =
        cycleGet C hC.ne_nil (idx_a k.rev) := fun k ↦ by
    rw [cycleGet_reverse_eq hC.ne_nil]; exact cycleGet_congr hC.ne_nil (mod_reverse_idx hpos)
  have hC_fin : C.reverse.toFinset = C.toFinset := by ext w; simp
  refine isAttachmentDecomp_iff.mpr ⟨hh, fun C' hC' ↦
    by simpa using hmax C'.reverse (isDirectedCycle_reverse_iff.mp (by simpa using hC')),
    hstrong.reverse, hasMeynielCondition_reverse_iff.mpr hmey, fun v h ↦ hloop v h,
    mt hasDirectedHamiltonCycle_reverse_iff.mp hnotHam, fun i ↦ hAne i.rev,
    fun v ↦ by simp only [List.mem_reverse, hmem_iff]; exact
      ⟨fun ⟨k, hk⟩ ↦ ⟨k.rev, by simpa using hk⟩, fun ⟨k, hk⟩ ↦ ⟨k.rev, hk⟩⟩,
    fun _ _ hij ↦ hdisj (Fin.rev_injective.ne hij),
    fun k _ hu _ hv huv ↦ hAcomp k.rev hv hu huv.symm,
    fun _ _ hij _ hu _ hv ↦ hAadj _ _ (Fin.rev_lt_rev.mpr hij) _ hv _ hu,
    fun _ _ hij _ hu _ hv ↦ hAno _ _ (Fin.rev_lt_rev.mpr hij) _ hv _ hu,
    fun k ↦ by rw [List.length_reverse]; exact mod_reverse_ne hpos (hidx_ne k.rev),
    fun k ↦ hget_ia k ▸ hatt_out k.rev, fun k ↦ hget_ib k ▸ hatt_in k.rev,
    fun k ↦ hBlen_rev k ▸ hBpos k.rev,
    fun k _ hu _ hv huv ↦ hBcomp k.rev ((hB_rev k _).mp hv) ((hB_rev k _).mp hu) huv.symm,
    fun k y hy j hj z hz ↦ hBin k.rev y ((hB_rev k y).mp hy) j.rev (Fin.rev_le_rev.mpr hj) z hz,
    fun k y hy j hj z hz ↦ hBout k.rev y ((hB_rev k y).mp hy) j.rev (Fin.rev_le_rev.mpr hj) z hz,
    fun k y hy ↦ by
      rw [degreeOn_reverse, hC_fin, List.length_reverse, hBlen_rev k]
      exact hBdeg k.rev y ((hB_rev k y).mp hy),
    fun k z hz ↦ by
      rw [degreeOn_reverse, hC_fin, List.length_reverse, hBlen_rev k]; exact hAdeg k.rev z hz,
    fun k ↦ hBlen_rev k ▸ hAkBk k.rev,
    fun k z hz ↦ by
      rw [totalDegree_eq_degreeOn_univ, degreeOn_reverse, ← totalDegree_eq_degreeOn_univ]
      exact hAtot k.rev z hz,
    fun k w hw ↦ by
      rw [hget_ia k, hget_ib k]
      exact (hends k.rev w (hw.elim Or.inl (fun h ↦ .inr ((hB_rev k w).mp h)))).symm,
    fun k j hj u' hu' w hw ↦ hnext k.rev j.rev (Fin.rev_lt_rev.mpr hj) w
      (hw.elim Or.inl (fun h ↦ .inr ((hB_rev k w).mp h))) u' hu',
    fun k j hj w hw v' hv' ↦ hprev k.rev j.rev (Fin.rev_lt_rev.mpr hj) v' hv' w
      (hw.elim Or.inl (fun h ↦ .inr ((hB_rev k w).mp h))),
    fun k w hw i ⟨h1, h2⟩ ↦ ?_⟩
  have hPeq := cycleSubpath_reverse_eq_reverse hC.ne_nil (idx_a k.rev) (idx_b k.rev)
  set P := cycleSubpath C hC.ne_nil (idx_b k.rev) (idx_a k.rev)
  have hlen_rev : (cycleSubpath C.reverse hCrev.ne_nil (C.length - 1 - idx_a k.rev % C.length)
      (C.length - 1 - idx_b k.rev % C.length)).length = P.length := by
    rw [hPeq, List.length_reverse]
  have hi_lt : i.val + 1 < P.length := by have := i.isLt; omega
  have h1' : D.Adj w (P[P.length - 1 - i.val]'(by omega)) := by
    have h1a : D.Adj w _ := h1; rwa [list_getElem_eq_reverse hPeq (by omega) (by omega)] at h1a
  have h2' : D.Adj (P[P.length - 2 - i.val]'(by omega)) w := by
    have h2a : D.Adj _ w := h2; rw [list_getElem_eq_reverse hPeq (by omega) (by omega)] at h2a
    convert h2a using 2; omega
  have hcongr : P[P.length - 1 - i.val]'(by omega) =
      P[(P.length - 2 - i.val) + 1]'(by omega) := by congr 1; omega
  exact hnoins k.rev w (hw.elim Or.inl (fun h ↦ .inr ((hB_rev k w).mp h)))
    ⟨P.length - 2 - i.val, by change P.length - 2 - i.val < P.length - 1; omega⟩
    ⟨h2', hcongr ▸ h1'⟩

end ClaimTwoReverse

/-! ### Claim 2 Proof: Base Step and Downward Induction (`main.tex` lines 310–397) -/

section ClaimTwoProof

variable {V : Type*}

private def Claim2At {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {h : ℕ} (A_part : Fin h → Finset V) (k : Fin h) : Prop :=
  ∃ (a b : ℕ), a % C.length ≠ b % C.length ∧
    (∃ u ∈ A_part k, D.Adj (cycleGet C hC.ne_nil a) u) ∧
    (∃ v ∈ A_part k, D.Adj v (cycleGet C hC.ne_nil b)) ∧
    (∀ y ∈ cycleOpenBetween C hC.ne_nil a b, ∀ j ≤ k, ∀ z ∈ A_part j, ¬ D.Adj y z) ∧
    (∀ y ∈ cycleOpenBetween C hC.ne_nil a b, ∀ j : Fin h, k ≤ j → ∀ z ∈ A_part j, ¬ D.Adj z y)

private lemma isStronglyConnected_reverse_induce {D : Digraph V} {S : Set V}
    (h : (D.induce S).IsStronglyConnected) : (D.reverse.induce S).IsStronglyConnected := by
  intro u v
  induction isStronglyConnected_reverse_iff.mpr h u v with
  | refl => exact .refl
  | @tail _ _ _ hab ih =>
    have hba : (D.induce S).Adj _ _ := hab
    exact ih.tail (induce_adj.mpr ((@induce_adj V D S _ _).mp hba))

private lemma scc_reverse_props {D : Digraph V} {C : List V}
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    (hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u)
    (hAh_to_C : ∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y) :
    (∀ C' : List V, D.reverse.IsDirectedCycle C' → C'.length ≤ C.reverse.length) ∧
    (∀ v : V, v ∉ C.reverse ↔ ∃ i : Fin h, v ∈ A_part i.rev) ∧
    Pairwise (Disjoint on fun i : Fin h ↦ A_part i.rev) ∧
    (∀ i : Fin h, (D.reverse.induce ((A_part i.rev : Finset V) : Set V)).IsStronglyConnected) ∧
    (∀ i j : Fin h, i < j → ∀ u ∈ A_part j.rev, ∀ v ∈ A_part i.rev, ¬ D.reverse.Adj u v) ∧
    (∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i.rev, ∃ y ∈ A_part (⟨i.val + 1, hi⟩ : Fin h).rev, D.reverse.Adj x y) ∧
    (∃ x ∈ C.reverse, ∃ u ∈ A_part (⟨0, hh⟩ : Fin h).rev, D.reverse.Adj x u) ∧
    (∃ v ∈ A_part (⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩ : Fin h).rev,
      ∃ y ∈ C.reverse, D.reverse.Adj v y) := by
  refine ⟨fun C' hC' ↦ ?_, fun v ↦ ?_, fun _ _ hab ↦ hdisj (Fin.rev_injective.ne hab),
    fun j ↦ isStronglyConnected_reverse_induce (hsc j.rev),
    fun _ _ hij _ hu _ hv ↦ hno_back _ _ (Fin.rev_lt_rev.mpr hij) _ hv _ hu,
    fun j hj ↦ ?_, ?_, ?_⟩
  · simpa using hmax C'.reverse (isDirectedCycle_reverse_iff.mp (by simpa using hC'))
  · rw [List.mem_reverse, hpart_mem]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, by simpa using hj⟩, fun ⟨j, hj⟩ ↦ ⟨j.rev, hj⟩⟩
  · let k' : Fin h := ⟨j.val + 1, hj⟩
    have hlt : k'.rev.val + 1 < h := by dsimp [k']; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := hstep k'.rev hlt
    rw [show (⟨k'.rev.val + 1, hlt⟩ : Fin h) = j.rev from Fin.ext (by dsimp [k']; omega)] at hy
    exact ⟨y, hy, x, hx, hxy⟩
  · obtain ⟨v, hv, y, hy, hvy⟩ := hAh_to_C
    have h0rev : (⟨0, hh⟩ : Fin h).rev = ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩ :=
      Fin.ext (by simp)
    exact ⟨y, List.mem_reverse.mpr hy, v, h0rev.symm ▸ hv, hvy⟩
  · obtain ⟨x, hx, u, hu, hxu⟩ := hC_to_A0
    have hhrev : (⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩ : Fin h).rev = ⟨0, hh⟩ :=
      Fin.ext (by simp; omega)
    exact ⟨u, hhrev.symm ▸ hu, x, List.mem_reverse.mpr hx, hxu⟩

private lemma claim2At_of_reverse {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {h : ℕ} {A_part : Fin h → Finset V} {k : Fin h}
    (hrev : Claim2At (isDirectedCycle_reverse_iff.mpr hC) (fun i ↦ A_part i.rev) k) :
    Claim2At hC A_part k.rev := by
  obtain ⟨a', b', hab', ⟨u, hu, hau⟩, ⟨v, hv, hvb⟩, hBout', hBin'⟩ := hrev
  have hpos := hC.isDirectedPath.length_pos
  have hB_rev := fun w ↦ cycleOpenBetween_reverse_mem_iff hC.ne_nil a' b' w
  have hab : (C.length - 1 - b' % C.length) % C.length ≠
      (C.length - 1 - a' % C.length) % C.length :=
    mod_reverse_ne hpos (by rwa [List.length_reverse] at hab')
  exact ⟨_, _, hab, ⟨v, hv, (cycleGet_reverse_eq hC.ne_nil b').symm ▸ hvb⟩,
    ⟨u, hu, (cycleGet_reverse_eq hC.ne_nil a').symm ▸ hau⟩,
    fun y hy j hj z hz ↦ hBin' y ((hB_rev y).mp hy) j.rev
      (Fin.rev_rev k ▸ Fin.rev_le_rev.mpr hj) z (by simpa using hz),
    fun y hy j hj z hz ↦ hBout' y ((hB_rev y).mp hy) j.rev
      (Fin.rev_rev k ▸ Fin.rev_le_rev.mpr hj) z (by simpa using hz)⟩

private lemma claim2At_reverse_of {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {h : ℕ} {A_part : Fin h → Finset V} {k : Fin h}
    (hfwd : Claim2At hC A_part k) :
    Claim2At (isDirectedCycle_reverse_iff.mpr hC) (fun i ↦ A_part i.rev) k.rev := by
  obtain ⟨a, b, hab, ⟨u, hu, hau⟩, ⟨v, hv, hvb⟩, hBout, hBin⟩ := hfwd
  have hpos := hC.isDirectedPath.length_pos
  let hCrev := isDirectedCycle_reverse_iff.mpr hC
  have hB_rev : ∀ w, w ∈ cycleOpenBetween C.reverse hCrev.ne_nil
      (C.length - 1 - b % C.length) (C.length - 1 - a % C.length) ↔
      w ∈ cycleOpenBetween C hC.ne_nil a b := fun w ↦ by
    rw [cycleOpenBetween_reverse_eq_reverse hC.ne_nil, List.mem_reverse]
  have hab' : (C.length - 1 - b % C.length) % C.reverse.length ≠
      (C.length - 1 - a % C.length) % C.reverse.length := by
    rw [List.length_reverse]; exact mod_reverse_ne hpos hab
  have hga : cycleGet C.reverse hCrev.ne_nil (C.length - 1 - b % C.length) =
      cycleGet C hC.ne_nil b := by
    rw [cycleGet_reverse_eq hC.ne_nil]; exact cycleGet_congr hC.ne_nil (mod_reverse_idx hpos)
  have hgb : cycleGet C.reverse hCrev.ne_nil (C.length - 1 - a % C.length) =
      cycleGet C hC.ne_nil a := by
    rw [cycleGet_reverse_eq hC.ne_nil]; exact cycleGet_congr hC.ne_nil (mod_reverse_idx hpos)
  exact ⟨_, _, hab', ⟨v, by simpa using hv, hga ▸ hvb⟩, ⟨u, by simpa using hu, hgb ▸ hau⟩,
    fun y hy j hj z hz ↦
      hBin y ((hB_rev y).mp hy) j.rev (Fin.rev_rev k ▸ Fin.rev_le_rev.mpr hj) z hz,
    fun y hy j hj z hz ↦
      hBout y ((hB_rev y).mp hy) j.rev (Fin.rev_rev k ▸ Fin.rev_le_rev.mpr hj) z hz⟩

private lemma claim2_base_zero_of_adj_ne [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    (i : ℕ) (hi0 : ∃ u ∈ A_part ⟨0, hh⟩, D.Adj (cycleGet C hC.ne_nil i) u)
    (hi1_in : ∀ w : V, w ∉ C → ¬ D.Adj w (cycleGet C hC.ne_nil (i + 1)))
    (hex_ne : ∃ y ∈ C, y ≠ cycleGet C hC.ne_nil i ∧ ∃ w : V, w ∉ C ∧ D.Adj w y) :
    Claim2At hC A_part ⟨0, hh⟩ := by
  classical
  have hm_pos := hC.isDirectedPath.length_pos
  obtain ⟨y_w, hy_wC, hy_wne, w₀, hw₀C, hw₀y⟩ := hex_ne
  obtain ⟨b₀, _, hget_b₀⟩ := exists_cycleGet_eq_of_mem hC.ne_nil hy_wC
  let S_b := (Finset.range C.length).filter fun d ↦
    ∃ w : V, w ∉ C ∧ D.Adj w (cycleGet C hC.ne_nil (i + 1 + d))
  let d₀ := cyclicDist C.length (i + 1) b₀
  have hd₀_mem : d₀ ∈ S_b := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (cyclicDist_lt hm_pos (i + 1) b₀), w₀, hw₀C, by
      rw [cycleGet_congr hC.ne_nil (mod_add_cyclicDist hm_pos (i + 1) b₀), hget_b₀]; exact hw₀y⟩
  let d_b := S_b.min' ⟨d₀, hd₀_mem⟩
  have hd_b_mem := Finset.min'_mem S_b ⟨d₀, hd₀_mem⟩
  have hd_b_lt : d_b < C.length := Finset.mem_range.mp (Finset.mem_filter.mp hd_b_mem).1
  obtain ⟨z_in, hz_notC, hz_adj⟩ := (Finset.mem_filter.mp hd_b_mem).2
  change D.Adj z_in (cycleGet C hC.ne_nil (i + 1 + d_b)) at hz_adj
  have hd_b_pos : 1 ≤ d_b := by
    by_contra h0
    have h0' : d_b = 0 := by omega
    rw [h0', add_zero] at hz_adj; exact hi1_in z_in hz_notC hz_adj
  have hd_b_ub : d_b ≤ C.length - 2 := by
    have hle : d_b ≤ d₀ := Finset.min'_le S_b d₀ hd₀_mem
    have hd₀_ne : d₀ ≠ C.length - 1 := fun hEq ↦ hy_wne <| by
      rw [← hget_b₀]; apply cycleGet_congr hC.ne_nil
      have hmod := mod_add_cyclicDist hm_pos (i + 1) b₀
      have hd₀_eq : cyclicDist C.length (i + 1) b₀ = C.length - 1 := hEq
      rw [← hmod, hd₀_eq, show i + 1 + (C.length - 1) = i + C.length by omega, Nat.add_mod_right]
    have := cyclicDist_lt hm_pos (i + 1) b₀; omega
  have hmin_b : ∀ t < d_b, ∀ w : V, w ∉ C → ¬ D.Adj w (cycleGet C hC.ne_nil (i + 1 + t)) :=
    fun t ht w hwC hwa ↦ by
      have hle : d_b ≤ t := Finset.min'_le S_b t
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), w, hwC, hwa⟩)
      omega
  obtain ⟨q, hq⟩ := (hpart_mem z_in).mp hz_notC
  let b := i + 1 + d_b
  have hxb_pred : ∀ j ≤ q, ∀ w ∈ A_part j, ¬ D.Adj (cycleGet C hC.ne_nil (i + d_b)) w := by
    intro j hj w hw hwy
    obtain ⟨R, hR, hRA⟩ := exists_directedPathFromTo_in_A_of_le hdisj hsc hstep hj hw hq
    have hRC : ∀ x ∈ R, x ∉ C := fun x hx ↦
      let ⟨j', _, _, hj'⟩ := hRA x hx; (hpart_mem x).mpr ⟨j', hj'⟩
    have hza' : D.Adj z_in (cycleGet C hC.ne_nil ((i + d_b) + 1)) := by
      simpa [Nat.add_assoc, Nat.add_comm 1 d_b] using hz_adj
    obtain ⟨C', hC', hC'len⟩ := exists_isDirectedCycle_of_insert_arc hC hR hRC (i + d_b) hwy hza'
    have := hmax C' hC'; have := hR.1.length_pos; omega
  let S_a := (Finset.range d_b).filter fun t ↦
    ∃ j ≤ q, ∃ u ∈ A_part j, D.Adj (cycleGet C hC.ne_nil (i + t)) u
  have h0_Sa : 0 ∈ S_a := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨0, hh⟩, Fin.le_def.mpr (Nat.zero_le _), hi0⟩
  let t_a := S_a.max' ⟨0, h0_Sa⟩
  have hta_mem := Finset.max'_mem S_a ⟨0, h0_Sa⟩
  have hta_lt : t_a < d_b := Finset.mem_range.mp (Finset.mem_filter.mp hta_mem).1
  obtain ⟨k, hkq, u_out, hu_out, hau_adj⟩ := (Finset.mem_filter.mp hta_mem).2
  let a := i + t_a
  have hdist : cyclicDist C.length a b = d_b + 1 - t_a := by
    rw [show b = a + (d_b + 1 - t_a) by dsimp only [a, b]; omega]
    exact cyclicDist_add_self hm_pos a (d_b + 1 - t_a) (by omega)
  have hab : a % C.length ≠ b % C.length := fun hEq ↦ by
    have h0 := (cyclicDist_eq_zero_iff hm_pos a b).mpr hEq; rw [hdist] at h0; omega
  have hBout : ∀ y ∈ cycleOpenBetween C hC.ne_nil a b,
      ∀ j ≤ k, ∀ z ∈ A_part j, ¬ D.Adj y z := by
    intro y hy j hj z hz hyz
    obtain ⟨s, hs, rfl⟩ := (mem_cycleOpenBetween_iff hC.ne_nil).mp hy
    rw [hdist] at hs
    rw [show a + 1 + s = i + (t_a + 1 + s) by dsimp only [a]; omega] at hyz
    by_cases hlast : t_a + 1 + s = d_b
    · rw [hlast] at hyz; exact hxb_pred j (le_trans hj hkq) z hz hyz
    · have hle : t_a + 1 + s ≤ t_a := Finset.le_max' S_a _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), j, le_trans hj hkq, z, hz, hyz⟩)
      omega
  have hBin_all : ∀ y ∈ cycleOpenBetween C hC.ne_nil a b,
      ∀ j : Fin h, ∀ z ∈ A_part j, ¬ D.Adj z y := by
    intro y hy j z hz hzy
    obtain ⟨s, hs, rfl⟩ := (mem_cycleOpenBetween_iff hC.ne_nil).mp hy
    rw [hdist] at hs
    rw [show a + 1 + s = i + 1 + (t_a + s) by dsimp only [a]; omega] at hzy
    exact hmin_b (t_a + s) (by omega) z ((hpart_mem z).mpr ⟨j, hz⟩) hzy
  have hBin : ∀ y ∈ cycleOpenBetween C hC.ne_nil a b,
      ∀ j : Fin h, k ≤ j → ∀ z ∈ A_part j, ¬ D.Adj z y := fun y hy j _ ↦ hBin_all y hy j
  have hc1 := theoremD_claim1 hloop hC hmax hmey hAne hpart_mem hdisj hsc hno_back hstep
    le_rfl hkq hab hu_out hq hau_adj hz_adj hBout hBin
  obtain ⟨hBlen1, _, hkq_eq, _, _, _, _, _, _, _, hprev, _, _⟩ := hc1
  have hk_zero : k = ⟨0, hh⟩ := by
    by_contra hne
    have h0lt : (⟨0, hh⟩ : Fin h) < k :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))
    obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil (cycleOpenBetween C hC.ne_nil a b)
      (List.length_pos_iff.mp (by omega))
    obtain ⟨u₀, hu₀⟩ := hAne ⟨0, hh⟩
    exact hBin_all y₀ hy₀ ⟨0, hh⟩ u₀ hu₀ (hprev ⟨0, hh⟩ h0lt u₀ hu₀ y₀ (.inr hy₀))
  subst hkq_eq; subst hk_zero
  exact ⟨a, b, hab, ⟨u_out, hu_out, hau_adj⟩, ⟨z_in, hq, hz_adj⟩, hBout, hBin⟩

private lemma exists_adj_A0_not_succ {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    (hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u)
    (hAh_to_C : ∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y) :
    ∃ i : ℕ, (∃ u ∈ A_part ⟨0, hh⟩, D.Adj (cycleGet C hC.ne_nil i) u) ∧
      (∀ u ∈ A_part ⟨0, hh⟩, ¬ D.Adj (cycleGet C hC.ne_nil (i + 1)) u) ∧
      (∀ w : V, w ∉ C → ¬ D.Adj w (cycleGet C hC.ne_nil (i + 1))) := by
  classical
  have hm_pos := hC.isDirectedPath.length_pos
  have hno_succ : ∀ t : ℕ, (∃ u ∈ A_part ⟨0, hh⟩, D.Adj (cycleGet C hC.ne_nil t) u) →
      ∀ w : V, w ∉ C → ¬ D.Adj w (cycleGet C hC.ne_nil (t + 1)) := by
    intro t ⟨u, hu, htu⟩ w hwC hwt
    obtain ⟨q, hq⟩ := (hpart_mem w).mp hwC
    obtain ⟨R, hR, hRA⟩ := exists_directedPathFromTo_in_A_of_le hdisj hsc hstep
      (Fin.le_def.mpr (Nat.zero_le _)) hu hq
    have hRC : ∀ x ∈ R, x ∉ C := fun x hx ↦
      let ⟨j, _, _, hj⟩ := hRA x hx; (hpart_mem x).mpr ⟨j, hj⟩
    obtain ⟨C', hC', hC'len⟩ := exists_isDirectedCycle_of_insert_arc hC hR hRC t htu hwt
    have := hmax C' hC'; have := hR.1.length_pos; omega
  obtain ⟨x₀, hx₀C, u₀, hu₀, hx₀u₀⟩ := hC_to_A0
  obtain ⟨i₀, _, hget_i₀⟩ := exists_cycleGet_eq_of_mem hC.ne_nil hx₀C
  have hex_empty : ∃ t < C.length,
      ∀ u ∈ A_part ⟨0, hh⟩, ¬ D.Adj (cycleGet C hC.ne_nil t) u := by
    by_contra hall; push Not at hall
    obtain ⟨v_last, hv_last, y_last, hy_lastC, hv_adj⟩ := hAh_to_C
    obtain ⟨j₀, _, hget_j₀⟩ := exists_cycleGet_eq_of_mem hC.ne_nil hy_lastC
    let prev := (j₀ + C.length - 1) % C.length
    have hsucc : (prev + 1) % C.length = j₀ % C.length := by
      dsimp only [prev]
      rw [Nat.mod_add_mod, show j₀ + C.length - 1 + 1 = j₀ + C.length by omega, Nat.add_mod_right]
    exact hno_succ prev (hall prev (Nat.mod_lt _ hm_pos)) v_last
      ((hpart_mem v_last).mpr ⟨⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, hv_last⟩)
      ((hget_j₀ ▸ cycleGet_congr hC.ne_nil hsucc) ▸ hv_adj)
  let S_e := (Finset.range C.length).filter fun d ↦
    ∀ u ∈ A_part ⟨0, hh⟩, ¬ D.Adj (cycleGet C hC.ne_nil (i₀ + 1 + d)) u
  obtain ⟨t₁, _, ht₁⟩ := hex_empty
  let d₁ := cyclicDist C.length (i₀ + 1) t₁
  have hd₁_mem : d₁ ∈ S_e := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (cyclicDist_lt hm_pos _ _), fun u hu hadj ↦ by
      rw [cycleGet_congr hC.ne_nil (mod_add_cyclicDist hm_pos (i₀ + 1) t₁)] at hadj
      exact ht₁ u hu hadj⟩
  let d := S_e.min' ⟨d₁, hd₁_mem⟩
  have hd_mem := Finset.min'_mem S_e ⟨d₁, hd₁_mem⟩
  have hd_spec := (Finset.mem_filter.mp hd_mem).2
  have hex_i : ∃ u ∈ A_part ⟨0, hh⟩, D.Adj (cycleGet C hC.ne_nil (i₀ + d)) u := by
    by_cases hd0 : d = 0
    · rw [hd0, add_zero, hget_i₀]; exact ⟨u₀, hu₀, hx₀u₀⟩
    · by_contra hno; push Not at hno
      have hd_lt : d < C.length := Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1
      have hm_le : d ≤ d - 1 := Finset.min'_le S_e (d - 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), fun u hu hadj ↦
          hno u hu ((by rw [show i₀ + 1 + (d - 1) = i₀ + d by omega] :
            cycleGet C hC.ne_nil (i₀ + 1 + (d - 1)) = cycleGet C hC.ne_nil (i₀ + d)) ▸ hadj)⟩)
      omega
  refine ⟨i₀ + d, hex_i, ?_, hno_succ (i₀ + d) hex_i⟩
  rw [show i₀ + d + 1 = i₀ + 1 + d by omega]; exact hd_spec

private lemma claim2_base_zero_or_rev [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    (hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u)
    (hAh_to_C : ∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y)
    (h2adj : ∃ x₁ ∈ C, ∃ x₂ ∈ C, x₁ ≠ x₂ ∧
      (∃ z₁ : V, z₁ ∉ C ∧ (D.Adj x₁ z₁ ∨ D.Adj z₁ x₁)) ∧
      (∃ z₂ : V, z₂ ∉ C ∧ (D.Adj x₂ z₂ ∨ D.Adj z₂ x₂))) :
    Claim2At hC A_part ⟨0, hh⟩ ∨
      Claim2At (isDirectedCycle_reverse_iff.mpr hC) (fun i ↦ A_part i.rev) ⟨0, hh⟩ := by
  obtain ⟨i, hi0, _, hi1_in⟩ :=
    exists_adj_A0_not_succ hC hmax hh hpart_mem hdisj hsc hstep hC_to_A0 hAh_to_C
  by_cases hex : ∃ y ∈ C, y ≠ cycleGet C hC.ne_nil i ∧ ∃ w : V, w ∉ C ∧ D.Adj w y
  · exact .inl (claim2_base_zero_of_adj_ne hloop hC hmax hmey hh hAne hpart_mem hdisj hsc
      hno_back hstep i hi0 hi1_in hex)
  · right; push Not at hex
    have hCrev := isDirectedCycle_reverse_iff.mpr hC
    obtain ⟨hmax', hpm', hdj', hsc', hnb', hst', hC0', hAh'⟩ :=
      scc_reverse_props hmax hh hpart_mem hdisj hsc hno_back hstep hC_to_A0 hAh_to_C
    obtain ⟨i_r, hi_r0, _, hi_r1_in⟩ :=
      exists_adj_A0_not_succ hCrev hmax' hh hpm' hdj' hsc' hst' hC0' hAh'
    obtain ⟨x₁, hx₁C, x₂, hx₂C, hx₁₂, ⟨z₁, hz₁C, hz₁⟩, ⟨z₂, hz₂C, hz₂⟩⟩ := h2adj
    let xi := cycleGet C hC.ne_nil i
    have hxg_exists : ∃ xg ∈ C.reverse, xg ≠ xi ∧
        ∃ w : V, w ∉ C.reverse ∧ D.reverse.Adj w xg := by
      by_cases h1 : x₁ = xi
      · exact ⟨x₂, List.mem_reverse.mpr hx₂C, fun h ↦ hx₁₂ (h1.trans h.symm), z₂,
          by simpa using hz₂C, hz₂.resolve_right (hex x₂ hx₂C (fun h ↦ hx₁₂ (h1.trans h.symm))
            z₂ hz₂C)⟩
      · exact ⟨x₁, List.mem_reverse.mpr hx₁C, h1, z₁, by simpa using hz₁C,
          hz₁.resolve_right (hex x₁ hx₁C h1 z₁ hz₁C)⟩
    obtain ⟨xg, hxgC, hxg_ne, wg, hwgC, hwg⟩ := hxg_exists
    have hex_r : ∃ y ∈ C.reverse, y ≠ cycleGet C.reverse hCrev.ne_nil i_r ∧
        ∃ w : V, w ∉ C.reverse ∧ D.reverse.Adj w y := by
      by_cases hxi_eq : xi = cycleGet C.reverse hCrev.ne_nil i_r
      · exact ⟨xg, hxgC, hxi_eq ▸ hxg_ne, wg, hwgC, hwg⟩
      · obtain ⟨u, hu, hiu⟩ := hi0
        exact ⟨xi, List.mem_reverse.mpr (cycleGet_mem C hC.ne_nil i), hxi_eq,
          u, by rw [List.mem_reverse]; exact (hpart_mem u).mpr ⟨⟨0, hh⟩, hu⟩, hiu⟩
    exact claim2_base_zero_of_adj_ne (D := D.reverse) (fun v h ↦ hloop v h) hCrev hmax'
      (hasMeynielCondition_reverse_iff.mpr hmey) hh (fun j ↦ hAne j.rev) hpm' hdj' hsc'
      hnb' hst' i_r hi_r0 hi_r1_in hex_r

private lemma claim2_step_down [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    (hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u)
    {t : ℕ} (ht1 : t + 1 < h) (h_succ : Claim2At hC A_part ⟨t + 1, ht1⟩) :
    Claim2At hC A_part ⟨t, by omega⟩ := by
  classical
  let tk : Fin h := ⟨t, by omega⟩
  have hm_pos := hC.isDirectedPath.length_pos
  obtain ⟨d, s, hds, ⟨u', hu', hdu'⟩, ⟨v', hv', hv's⟩, hB1_out, hB1_in⟩ := h_succ
  obtain ⟨hB1_pos, _, _, _, _, _, _, _, _, _, hprev1, _, _⟩ :=
    theoremD_claim1 hloop hC hmax hmey hAne hpart_mem hdisj hsc hno_back hstep
      le_rfl le_rfl hds hu' hv' hdu' hv's hB1_out hB1_in
  have hd1_in_B1 : cycleGet C hC.ne_nil (d + 1) ∈ cycleOpenBetween C hC.ne_nil d s := by
    rw [mem_cycleOpenBetween_iff hC.ne_nil]
    have := cycleOpenBetween_length_cyclicDist hC.ne_nil d s; exact ⟨0, by omega, by simp⟩
  have hA_to_xd1 : ∀ j ≤ tk, ∀ w ∈ A_part j, D.Adj w (cycleGet C hC.ne_nil (d + 1)) :=
    fun j hj w hw ↦ hprev1 j (Fin.lt_def.mpr (by
      have hjv := Fin.le_def.mp hj; dsimp only [tk] at hjv; dsimp only; omega))
      w hw _ (.inr hd1_in_B1)
  have hxd_no_out : ∀ j ≤ tk, ∀ w ∈ A_part j, ¬ D.Adj (cycleGet C hC.ne_nil d) w := by
    intro j hj w hw hdw
    obtain ⟨C', hC', hC'len⟩ := exists_isDirectedCycle_of_insert_arc hC
      (isDirectedPathFromTo_singleton D w)
      (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact (hpart_mem w).mpr ⟨j, hw⟩)
      d hdw (hA_to_xd1 j hj w hw)
    have := hmax C' hC'; simp only [List.length_singleton] at hC'len; omega
  obtain ⟨x₀, hx₀C, u₀, hu₀, hx₀u₀⟩ := hC_to_A0
  obtain ⟨c₀, hc₀_lt, hget_c₀⟩ := exists_cycleGet_eq_of_mem hC.ne_nil hx₀C
  let S_i := (Finset.range C.length).filter fun c ↦
    ∃ r ≤ tk, ∃ y ∈ A_part r, D.Adj (cycleGet C hC.ne_nil c) y
  have hc₀_mem : c₀ ∈ S_i := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hc₀_lt, ⟨0, hh⟩, Fin.le_def.mpr (Nat.zero_le _),
      u₀, hu₀, hget_c₀ ▸ hx₀u₀⟩
  obtain ⟨i, hi_mem, hi_min⟩ := S_i.exists_min_image (fun c ↦ cyclicDist C.length c d)
    ⟨c₀, hc₀_mem⟩
  obtain ⟨r, hr_le, y, hy, hiy⟩ := (Finset.mem_filter.mp hi_mem).2
  have hid_ne : i % C.length ≠ d % C.length := fun hEq ↦
    hxd_no_out r hr_le y hy (cycleGet_congr hC.ne_nil hEq ▸ hiy)
  let D_id := cyclicDist C.length i d
  have hDid_pos : 1 ≤ D_id := cyclicDist_pos_of_ne hm_pos hid_ne
  have hDid_lt : D_id < C.length := cyclicDist_lt hm_pos i d
  have hxi_ne_xd1 : i % C.length ≠ (d + 1) % C.length := fun hEq ↦
    hB1_out _ hd1_in_B1 r (Fin.le_def.mpr (by
      have hrv := Fin.le_def.mp hr_le; dsimp only [tk] at hrv; dsimp only; omega))
      y hy (cycleGet_congr hC.ne_nil hEq ▸ hiy)
  have hDid_ub : D_id ≤ C.length - 2 := by
    by_contra hgt; have hEq : D_id = C.length - 1 := by omega
    apply hxi_ne_xd1
    have hEq' : cyclicDist C.length i d = C.length - 1 := hEq
    rw [← Nat.mod_add_mod d C.length 1, ← mod_add_cyclicDist hm_pos i d, Nat.mod_add_mod, hEq',
      show i + (C.length - 1) + 1 = i + C.length by omega, Nat.add_mod_right]
  have h_no_out_mid : ∀ s' : ℕ, 1 ≤ s' → s' ≤ D_id →
      ∀ j ≤ tk, ∀ w ∈ A_part j, ¬ D.Adj (cycleGet C hC.ne_nil (i + s')) w := by
    intro s' hs1 hsd j hj w hw hadj
    let c' := (i + s') % C.length
    have hle_min := hi_min c' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm_pos),
      j, hj, w, hw, by simpa [c', cycleGet_mod] using hadj⟩)
    have hdist_c' : cyclicDist C.length i c' = s' := by
      dsimp only [c']; rw [cyclicDist_mod_right]; exact cyclicDist_add_self hm_pos i s' (by omega)
    have hsp := cyclicDist_split hm_pos i c' d (by rw [hdist_c']; exact hsd)
    dsimp only [D_id] at hle_min hsd; omega
  have h_no_in_succ : ∀ j : Fin h, r ≤ j → ∀ w ∈ A_part j,
      ¬ D.Adj w (cycleGet C hC.ne_nil (i + 1)) := by
    intro j hj w hw hwi
    obtain ⟨R, hR, hRA⟩ := exists_directedPathFromTo_in_A_of_le hdisj hsc hstep hj hy hw
    have hRC : ∀ x ∈ R, x ∉ C := fun x hx ↦
      let ⟨j', _, _, hj'⟩ := hRA x hx; (hpart_mem x).mpr ⟨j', hj'⟩
    obtain ⟨C', hC', hC'len⟩ := exists_isDirectedCycle_of_insert_arc hC hR hRC i hiy hwi
    have := hmax C' hC'; have := hR.1.length_pos; omega
  let S_j := (Finset.range (D_id + 2)).filter fun t' ↦
    1 ≤ t' ∧ ∃ q ≥ r, ∃ w ∈ A_part q, D.Adj w (cycleGet C hC.ne_nil (i + t'))
  have hDid1_mem : D_id + 1 ∈ S_j := by
    obtain ⟨wt, hwt⟩ := hAne tk
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, tk, hr_le, wt, hwt, ?_⟩
    have hmod : (i + (D_id + 1)) % C.length = (d + 1) % C.length := by
      dsimp only [D_id]
      rw [show i + (cyclicDist C.length i d + 1) = i + cyclicDist C.length i d + 1 by omega,
        ← Nat.mod_add_mod _ C.length 1, mod_add_cyclicDist hm_pos i d, Nat.mod_add_mod]
    rw [cycleGet_congr hC.ne_nil hmod]; exact hA_to_xd1 tk le_rfl wt hwt
  let t_j := S_j.min' ⟨D_id + 1, hDid1_mem⟩
  have htj_mem := Finset.min'_mem S_j ⟨D_id + 1, hDid1_mem⟩
  have htj_lt : t_j < D_id + 2 := Finset.mem_range.mp (Finset.mem_filter.mp htj_mem).1
  obtain ⟨htj1, q, hrq, w, hw, hwj⟩ := (Finset.mem_filter.mp htj_mem).2
  change D.Adj w (cycleGet C hC.ne_nil (i + t_j)) at hwj
  have htj2 : 2 ≤ t_j := by
    by_contra hlt; have h1 : t_j = 1 := by omega
    rw [h1] at hwj; exact h_no_in_succ q hrq w hw hwj
  have htj_ub : t_j ≤ D_id + 1 := Finset.min'_le S_j (D_id + 1) hDid1_mem
  let j := i + t_j
  have hdist_ij : cyclicDist C.length i j = t_j :=
    cyclicDist_add_self hm_pos i t_j (by omega)
  have hij_ne : i % C.length ≠ j % C.length := fun hEq ↦ by
    have h0 := (cyclicDist_eq_zero_iff hm_pos i j).mpr hEq; rw [hdist_ij] at h0; omega
  have hB_out : ∀ y' ∈ cycleOpenBetween C hC.ne_nil i j,
      ∀ j' ≤ tk, ∀ z ∈ A_part j', ¬ D.Adj y' z := by
    intro y' hy' j' hj' z hz
    obtain ⟨s', hs', rfl⟩ := (mem_cycleOpenBetween_iff hC.ne_nil).mp hy'
    rw [hdist_ij] at hs'; rw [show i + 1 + s' = i + (1 + s') by omega]
    exact h_no_out_mid (1 + s') (by omega) (by omega) j' hj' z hz
  have hB_in : ∀ y' ∈ cycleOpenBetween C hC.ne_nil i j,
      ∀ j' : Fin h, r ≤ j' → ∀ z ∈ A_part j', ¬ D.Adj z y' := by
    intro y' hy' j' hj' z hz hzy'
    obtain ⟨s', hs', rfl⟩ := (mem_cycleOpenBetween_iff hC.ne_nil).mp hy'
    rw [hdist_ij] at hs'
    have hle : t_j ≤ 1 + s' := Finset.min'_le S_j (1 + s') (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, j', hj', z, hz, by
        simpa [Nat.add_assoc] using hzy'⟩)
    omega
  by_cases hqt : tk ≤ q
  · have hB_in_t : ∀ y' ∈ cycleOpenBetween C hC.ne_nil i j,
        ∀ j' : Fin h, tk ≤ j' → ∀ z ∈ A_part j', ¬ D.Adj z y' :=
      fun y' hy' j' hj' z hz ↦ hB_in y' hy' j' (le_trans hr_le hj') z hz
    obtain ⟨_, hr_eq, htk_eq, _⟩ := theoremD_claim1 hloop hC hmax hmey hAne hpart_mem hdisj
      hsc hno_back hstep hr_le hqt hij_ne hy hw hiy hwj hB_out hB_in_t
    rw [hr_eq] at hy; rw [← htk_eq] at hw
    exact ⟨i, j, hij_ne, ⟨y, hy, hiy⟩, ⟨w, hw, hwj⟩, hB_out, hB_in_t⟩
  · exfalso
    have hq_lt : q < tk := lt_of_not_ge hqt
    let B_cur := cycleOpenBetween C hC.ne_nil i j
    let A := Finset.univ \ C.toFinset
    obtain ⟨_, hsum_card, hdegA_sum⟩ := degreeOn_sdiff_eq_sum_part hC.nodup hpart_mem hdisj
    have hA_card : #A = Fintype.card V - C.length := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        List.toFinset_card_of_nodup hC.nodup]
    have hwC : w ∉ C := (hpart_mem w).mpr ⟨q, hw⟩
    have hwB : ∀ y' ∈ B_cur, ¬ D.Adj y' w ∧ ¬ D.Adj w y' := fun y' hy' ↦
      ⟨hB_out y' hy' q (le_of_lt hq_lt) w hw, hB_in y' hy' q hrq w hw⟩
    obtain ⟨_, _, _, hdegCw⟩ := not_insert_ba_and_degreeOn_cycle_le hC hmax hij_ne hwC hwB
    obtain ⟨hwA_le, hwA_sum⟩ :=
      degreeOn_A_le_at_comp hloop hC.nodup hAne hpart_mem hdisj hno_back hw
    have hw_A_bound : D.degreeOn A w + 2 ≤ #A + #(A_part q) := by
      change D.degreeOn A w ≤ _ at hwA_le; change _ + 2 = #A + #(A_part q) at hwA_sum; omega
    obtain ⟨Q, _, _, _, _, hYB, hY1, _, hYdeg⟩ := exists_max_ba_subpath_outside_deg hloop hC hmax
      hpart_mem hdisj hsc hstep hrq hij_ne hy hw hiy hwj
    let Y := C.toFinset \ Q.toFinset
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hY1
    have hy₀B : y₀ ∈ B_cur := List.mem_toFinset.mp (hYB hy₀)
    have hYleB : #Y ≤ B_cur.length := by
      have hc := Finset.card_le_card hYB
      rwa [List.toFinset_card_of_nodup (cycleOpenBetween_nodup hC.nodup hC.ne_nil i j)] at hc
    have hdegCy₀ := (hYdeg y₀ hy₀).2
    have hy₀_A_bound : D.degreeOn A y₀ + #(A_part q) + #(A_part tk) ≤ #A := by
      have hsum_le : D.degreeOn A y₀ ≤
          ∑ j' : Fin h, (if r ≤ j' ∧ j' ≤ tk then 0 else #(A_part j')) := by
        change D.degreeOn (Finset.univ \ C.toFinset) y₀ ≤ _; rw [hdegA_sum y₀]
        refine Finset.sum_le_sum fun j' _ ↦ ?_; split_ifs with hmid
        · exact le_of_eq (degreeOn_eq_zero_of_not_adj D fun x hx ↦
            ⟨hB_out y₀ hy₀B j' hmid.2 x hx, hB_in y₀ hy₀B j' hmid.1 x hx⟩)
        · by_cases hj't : j' ≤ tk
          · exact degreeOn_le_card_of_not_adj_out D fun x hx ↦ hB_out y₀ hy₀B j' hj't x hx
          · exact degreeOn_le_card_of_not_adj_in D fun x hx ↦
              hB_in y₀ hy₀B j' (le_of_lt (lt_of_le_of_lt hr_le (lt_of_not_ge hj't))) x hx
      have hs := Finset.sum_le_sum fun j' (_ : j' ∈ Finset.univ) ↦ show
          (if r ≤ j' ∧ j' ≤ tk then 0 else #(A_part j')) +
          (if j' = q then #(A_part q) else 0) + (if j' = tk then #(A_part tk) else 0) ≤
          #(A_part j') from by
        by_cases h1 : j' = q <;> by_cases h2 : j' = tk
        · subst h1; exact absurd h2 (ne_of_lt hq_lt)
        · subst h1; simp [hrq, le_of_lt hq_lt, h2]
        · subst h2; simp [hr_le, h1]
        · simp only [h1, ↓reduceIte, h2, add_zero]; split_ifs <;> omega
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ _ (fun _ ↦ _),
        Finset.mem_univ, ↓reduceIte, hsum_card] at hs; omega
    have hyw : y₀ ≠ w := fun hEq ↦ hwC (hEq ▸ List.mem_toFinset.mp (Finset.mem_sdiff.mp hy₀).1)
    have hM := hmey hyw (hwB y₀ hy₀B).1 (hwB y₀ hy₀B).2
    have hty₀ : D.totalDegree y₀ = D.degreeOn C.toFinset y₀ + D.degreeOn A y₀ :=
      totalDegree_eq_degreeOn_add_compl D C.toFinset y₀
    have htw : D.totalDegree w = D.degreeOn C.toFinset w + D.degreeOn A w :=
      totalDegree_eq_degreeOn_add_compl D C.toFinset w
    have hB_le_C : B_cur.length ≤ C.length := by
      have hc := Finset.card_le_card (fun x hx ↦ List.mem_toFinset.mpr
        (cycleOpenBetween_subset hC.ne_nil i j x (List.mem_toFinset.mp hx)))
      rwa [List.toFinset_card_of_nodup (cycleOpenBetween_nodup hC.nodup hC.ne_nil i j),
        List.toFinset_card_of_nodup hC.nodup] at hc
    have hCm_le : C.length ≤ Fintype.card V := hC.nodup.length_le_card
    have hAtk_pos : 1 ≤ #(A_part tk) := Finset.card_pos.mpr (hAne tk)
    change D.degreeOn C.toFinset y₀ ≤ C.length + #Y - 1 at hdegCy₀
    change D.degreeOn C.toFinset w ≤ C.length - B_cur.length + 1 at hdegCw
    omega

private lemma claim2_forall_of_top [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} (hh : 1 ≤ h) {A : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A i).Nonempty)
    (hpm : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A i) (hdj : Pairwise (Disjoint on A))
    (hsc : ∀ i : Fin h, (D.induce (A i : Set V)).IsStronglyConnected)
    (hnb : ∀ i j : Fin h, i < j → ∀ u ∈ A j, ∀ v ∈ A i, ¬ D.Adj u v)
    (hst : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A i, ∃ y ∈ A ⟨i.val + 1, hi⟩, D.Adj x y)
    (hC0 : ∃ x ∈ C, ∃ u ∈ A ⟨0, hh⟩, D.Adj x u)
    (htop : Claim2At hC A ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩) :
    ∀ k : Fin h, Claim2At hC A k := by
  intro k
  suffices hdown : ∀ d : ℕ, ∀ hk : h - 1 - d < h, Claim2At hC A ⟨h - 1 - d, hk⟩ from
    (Fin.ext (by omega : h - 1 - (h - 1 - k.val) = k.val) :
      ⟨h - 1 - (h - 1 - k.val), by omega⟩ = k) ▸ hdown (h - 1 - k.val) (by omega)
  intro d; induction d with
  | zero => intro _; simpa using htop
  | succ d ih =>
    intro hk; by_cases hle : h - 1 ≤ d
    · simpa [show h - 1 - (d + 1) = h - 1 - d by omega] using ih (by omega)
    · have hk1 : (h - 1 - (d + 1)) + 1 < h := by omega
      exact claim2_step_down hloop hC hmax hmey hh hAne hpm hdj hsc hnb hst hC0 hk1
        (by simpa [show (h - 1 - (d + 1)) + 1 = h - 1 - d by omega] using ih (by omega))

/-- **Claim 2** (`main.tex` lines 303–396): in Case 2, every strong component `A_part k` admits
distinct cycle vertices `x_a, x_b` with `E(x_a → A_k) ≠ ∅`, `E(A_k → x_b) ≠ ∅`, and
`E(B_k → A_{≤k}) = E(A_{≥k} → B_k) = ∅`. -/
theorem theoremD_claim2 [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    (hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u)
    (hAh_to_C : ∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y)
    (h2adj : ∃ x₁ ∈ C, ∃ x₂ ∈ C, x₁ ≠ x₂ ∧
      (∃ z₁ : V, z₁ ∉ C ∧ (D.Adj x₁ z₁ ∨ D.Adj z₁ x₁)) ∧
      (∃ z₂ : V, z₂ ∉ C ∧ (D.Adj x₂ z₂ ∨ D.Adj z₂ x₂))) :
    ∀ k : Fin h, ∃ a b : ℕ, a % C.length ≠ b % C.length ∧
      (∃ u ∈ A_part k, D.Adj (cycleGet C hC.ne_nil a) u) ∧
      (∃ v ∈ A_part k, D.Adj v (cycleGet C hC.ne_nil b)) ∧
      (∀ y ∈ cycleOpenBetween C hC.ne_nil a b, ∀ j ≤ k, ∀ z ∈ A_part j, ¬ D.Adj y z) ∧
      (∀ y ∈ cycleOpenBetween C hC.ne_nil a b,
        ∀ j : Fin h, k ≤ j → ∀ z ∈ A_part j, ¬ D.Adj z y) := by
  have h0rev : (⟨0, hh⟩ : Fin h).rev = ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩ := Fin.ext (by simp)
  rcases claim2_base_zero_or_rev hloop hC hmax hmey hh hAne hpart_mem hdisj hsc hno_back hstep
      hC_to_A0 hAh_to_C h2adj with hbase0 | hbase0_rev
  · have hCrev := isDirectedCycle_reverse_iff.mpr hC
    obtain ⟨hmax', hpm', hdj', hsc', hnb', hst', hC0', _⟩ :=
      scc_reverse_props hmax hh hpart_mem hdisj hsc hno_back hstep hC_to_A0 hAh_to_C
    intro k
    exact Fin.rev_rev k ▸ claim2At_of_reverse hC (claim2_forall_of_top (D := D.reverse)
      (fun v h ↦ hloop v h) hCrev hmax' (hasMeynielCondition_reverse_iff.mpr hmey) hh
      (fun i ↦ hAne i.rev) hpm' hdj' hsc' hnb' hst' hC0'
      (h0rev ▸ claim2At_reverse_of hC hbase0) k.rev)
  · exact claim2_forall_of_top hloop hC hmax hmey hh hAne hpart_mem hdisj hsc hno_back hstep
      hC_to_A0 (h0rev ▸ claim2At_of_reverse hC hbase0_rev)

/-- Packages Claim 1 and Claim 2 into an `IsAttachmentDecomp` witness for any ordered strong
component partition `A_part` of `D⟨V \ V(C)⟩` in Case 2. -/
theorem exists_attachmentDecomp_case2 [Fintype V] {D : Digraph V} {C : List V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hnotHam : ¬ D.HasDirectedHamiltonCycle) (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    (hmey : D.HasMeynielCondition 0)
    {h : ℕ} (hh : 1 ≤ h) {A_part : Fin h → Finset V}
    (hAne : ∀ i : Fin h, (A_part i).Nonempty)
    (hpart_mem : ∀ v : V, v ∉ C ↔ ∃ i : Fin h, v ∈ A_part i)
    (hdisj : Pairwise (Disjoint on A_part))
    (hsc : ∀ i : Fin h, (D.induce (A_part i : Set V)).IsStronglyConnected)
    (hno_back : ∀ i j : Fin h, i < j → ∀ u ∈ A_part j, ∀ v ∈ A_part i, ¬ D.Adj u v)
    (hstep : ∀ i : Fin h, ∀ hi : i.val + 1 < h,
      ∃ x ∈ A_part i, ∃ y ∈ A_part ⟨i.val + 1, hi⟩, D.Adj x y)
    (hC_to_A0 : ∃ x ∈ C, ∃ u ∈ A_part ⟨0, hh⟩, D.Adj x u)
    (hAh_to_C : ∃ v ∈ A_part ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩, ∃ y ∈ C, D.Adj v y)
    (h2adj : ∃ x₁ ∈ C, ∃ x₂ ∈ C, x₁ ≠ x₂ ∧
      (∃ z₁ : V, z₁ ∉ C ∧ (D.Adj x₁ z₁ ∨ D.Adj z₁ x₁)) ∧
      (∃ z₂ : V, z₂ ∉ C ∧ (D.Adj x₂ z₂ ∨ D.Adj z₂ x₂))) :
    ∃ idx_a idx_b : Fin h → ℕ, IsAttachmentDecomp D hC h A_part idx_a idx_b := by
  choose idx_a idx_b hidx_ne hatt_in hatt_out hBout hBin using
    theoremD_claim2 hloop hC hmax hmey hh hAne hpart_mem hdisj hsc hno_back hstep
      hC_to_A0 hAh_to_C h2adj
  have hc1 := fun k : Fin h ↦ theoremD_claim1 hloop hC hmax hmey hAne hpart_mem hdisj hsc
    hno_back hstep (l := k) (k := k) (q := k) le_rfl le_rfl (hidx_ne k)
    (hatt_in k).choose_spec.1 (hatt_out k).choose_spec.1
    (hatt_in k).choose_spec.2 (hatt_out k).choose_spec.2 (hBout k) (hBin k)
  refine ⟨idx_a, idx_b, isAttachmentDecomp_iff.mpr
    ⟨hh, hmax, hstrong, hmey, hloop, hnotHam, hAne, hpart_mem, hdisj,
      fun k ↦ (hc1 k).2.2.2.1,
      fun i j hij u hu v hv ↦ (hc1 j).2.2.2.2.2.2.2.2.2.2.1 i hij u hu v (.inl hv),
      hno_back, hidx_ne, hatt_in, hatt_out, fun k ↦ (hc1 k).1, fun k ↦ (hc1 k).2.2.2.2.1,
      hBout, hBin, fun k ↦ (hc1 k).2.2.2.2.2.1, fun k ↦ (hc1 k).2.2.2.2.2.2.1,
      fun k ↦ (hc1 k).2.2.2.2.2.2.2.2.1, fun k ↦ (hc1 k).2.2.2.2.2.2.2.1,
      fun k ↦ (hc1 k).2.2.2.2.2.2.2.2.2.1,
      fun k j hj ↦ (hc1 k).2.2.2.2.2.2.2.2.2.2.1 j hj,
      fun k j hj ↦ (hc1 k).2.2.2.2.2.2.2.2.2.2.2.1 j hj,
      fun k ↦ (hc1 k).2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end ClaimTwoProof

end Papers.arxiv_1911_05998
