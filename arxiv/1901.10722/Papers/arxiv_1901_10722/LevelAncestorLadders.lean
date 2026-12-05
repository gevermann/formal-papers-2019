module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitsuru Funakoshi, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "Computing longest palindromic substring after
   single-character or block-wise edits", arXiv:1901.10722, https://arxiv.org/abs/1901.10722.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_10722.LevelAncestorTree

/-!
# Level Ancestor Extended Ladders and Macro-Leaf Jump Tables

Passes 2 and 3 of the Bender–Farach-Colton (2004) $O(N)$-preprocessing, $O(N)$-space,
$O(1)$-query Level Ancestor algorithm:
- `roots_sum_eq_total`: generic bottom-up tree-sum telescoping identity on `IsTopoForest`.
- `buildLadders`: $O(N)$-time/$O(N)$-space long-path decomposition with extended $2L$-ladders.
- `buildMacroJumps`: $O(N)$-time/$O(N)$-space DFS jump-pointer table on macro-leaves.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean

/-! ## Generic bottom-up forest telescoping identity -/

private theorem list_perm_sum_eq {xs ys : List ℕ} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_filter_ge_of_pairwise_mem' {xs : List ℕ} (hpw : xs.Pairwise (· < ·))
    {v : ℕ} (hv : v ∈ xs) :
    xs.filter (fun c => decide (v ≤ c)) = v :: xs.filter (fun c => decide (v + 1 ≤ c)) := by
  induction xs with
  | nil => simp at hv
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hv with rfl | hmem
    · simp only [List.filter_cons, decide_eq_true_eq, le_refl, ↓reduceIte,
        show ¬ v + 1 ≤ v by omega]
      congr 1
      apply List.filter_congr
      intro c hc
      have hlt : v < c := hpw.1 c hc
      simp [show v ≤ c by omega, show v + 1 ≤ c by omega]
    · have hlt : a < v := hpw.1 v hmem
      simp only [List.filter_cons, show ¬ v ≤ a by omega, show ¬ v + 1 ≤ a by omega,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hpw.2 hmem

/-- Telescoping tree-sum lemma: for any additive function `f u = w u + ∑_{c ∈ ch[u]} f c` on a
topological forest, the sum of `f` over all roots equals the sum of `w` over all `u < N`. -/
theorem roots_sum_eq_total {parent : Array ℕ} {children : Array (Array ℕ)}
    (hf : IsTopoForest parent)
    (hch : ∀ u < parent.size,
      (children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u)
    (w f : ℕ → ℕ)
    (hrec : ∀ u < parent.size, f u = w u + ((children.getD u #[]).toList.map f).sum) :
    (((List.range parent.size).filter (fun r => decide (parent.getD r 0 = r))).map f).sum =
      ((List.range parent.size).map w).sum := by
  set N := parent.size
  have hrev : ∀ d ≤ N,
      let k := N - d
      (((List.range N).filter (fun u =>
        decide (k ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k)))).map f).sum =
      (((List.range N).filter (fun v => decide (k ≤ v))).map w).sum := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have h1 : (List.range N).filter (fun u =>
          decide (N ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < N))) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro u hu; rw [List.mem_range] at hu; simp; omega
      have h2 : (List.range N).filter (fun v => decide (N ≤ v)) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro v hv; rw [List.mem_range] at hv; simp; omega
      dsimp only
      rw [h1, h2]; rfl
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      set k := N - (d + 1)
      have hk_lt : k < N := by omega
      have hk1 : N - d = k + 1 := by omega
      rw [hk1] at hprev
      have hfront_perm :
          ((List.range N).filter (fun u =>
            decide (k ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k))) ++
            (children.getD k #[]).toList).Perm
          (k :: (List.range N).filter (fun u =>
            decide (k + 1 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k + 1)))) := by
        have hnd1 : ((List.range N).filter (fun u =>
            decide (k ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k))) ++
            (children.getD k #[]).toList).Nodup := by
          rw [List.nodup_append]
          refine ⟨List.nodup_range.filter _, (hch k hk_lt).1.nodup, fun a ha b hb heq => ?_⟩
          subst heq
          have ha' := (List.mem_filter.mp ha).2
          have hb' := ((hch k hk_lt).2 a).mp hb
          simp only [decide_eq_true_eq] at ha'
          omega
        have hnd2 : (k :: (List.range N).filter (fun u =>
            decide (k + 1 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k + 1)))).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, List.nodup_range.filter _⟩
          intro hm; have := (List.mem_filter.mp hm).2; simp only [decide_eq_true_eq] at this; omega
        refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun x => ?_)
        rw [List.mem_append, List.mem_cons, List.mem_filter, List.mem_filter, List.mem_range,
          (hch k hk_lt).2 x]
        simp only [decide_eq_true_eq]
        have hpk := hf.le hk_lt
        by_cases hxk : x = k
        · subst hxk; constructor
          · intro _; exact Or.inl rfl
          · intro _; left; exact ⟨hk_lt, le_rfl, by omega⟩
        · constructor
          · rintro (⟨hxN, hxk', hp⟩ | ⟨hxN, hpx, _⟩)
            · right; exact ⟨hxN, by omega, by omega⟩
            · right; have hlt := hf.le hxN; exact ⟨hxN, by omega, Or.inr (by omega)⟩
          · rintro (rfl | ⟨hxN, hxk', hp⟩)
            · exact absurd rfl hxk
            · by_cases hpx : parent.getD x 0 = k
              · right; exact ⟨hxN, hpx, hxk⟩
              · left; exact ⟨hxN, by omega, by omega⟩
      have hsum_eq :
          (((List.range N).filter (fun u =>
            decide (k ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k)))).map f).sum +
          ((children.getD k #[]).toList.map f).sum =
          f k + (((List.range N).filter (fun u =>
            decide (k + 1 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < k + 1)))).map f).sum := by
        have h := list_perm_sum_eq (hfront_perm.map f)
        simpa [List.map_append, List.sum_append] using h
      have hge_eq : (List.range N).filter (fun v => decide (k ≤ v)) =
          k :: (List.range N).filter (fun v => decide (k + 1 ≤ v)) :=
        list_filter_ge_of_pairwise_mem' List.pairwise_lt_range (List.mem_range.mpr hk_lt)
      rw [hge_eq, List.map_cons, List.sum_cons, ← hprev]
      have hfk := hrec k hk_lt
      omega
  have hfinal := hrev N le_rfl
  rw [Nat.sub_self] at hfinal
  have hflt1 : (List.range N).filter (fun u =>
      decide (0 ≤ u ∧ (parent.getD u 0 = u ∨ parent.getD u 0 < 0))) =
      (List.range N).filter (fun r => decide (parent.getD r 0 = r)) := by
    apply List.filter_congr; intro u _; simp
  have hflt2 : (List.range N).filter (fun v => decide (0 ≤ v)) = List.range N := by
    apply List.filter_eq_self.mpr; intro v _; simp
  dsimp only at hfinal
  rw [hflt1, hflt2] at hfinal
  exact hfinal

/-! ## Pass 2: Long-path decomposition and extended ladders (`buildLadders`) -/

/-- Extended ladder decomposition of a topological forest. -/
@[ext]
structure LadderData where
  /-- Index of the ladder containing each vertex `v < N`. -/
  ladderId : Array ℕ
  /-- Position of each vertex `v < N` inside its ladder (`= height[v]`). -/
  ladderPos : Array ℕ
  /-- Extended ladders of length `2 * L` (bottom-to-top long path plus `L` upward ancestors). -/
  ladders : Array (Array ℕ)

/-- Predicate: `v` is the top vertex of a long path. -/
def isLongPathTop (parent heavy : Array ℕ) (v : ℕ) : Bool :=
  let p := parent.getD v 0
  decide (p = v ∨ heavy.getD p 0 ≠ v)

/-- Walk down a long path of length `rem` following `heavy`, recording `ladderId` and
`ladderPos`. -/
private def walkDownAux (heavy : Array ℕ) (lid : ℕ) :
    ℕ → ℕ → Array ℕ → Array ℕ → Array ℕ → TimeM ℕ (Array ℕ × Array ℕ × Array ℕ)
  | _, 0, down, ladId, ladPos => pure (down, ladId, ladPos)
  | cur, rem + 1, down, ladId, ladPos => do
    let down' ← arrPushT down cur
    let ladId' ← arrSetT ladId cur lid
    let ladPos' ← arrSetT ladPos cur rem
    let nxt ← arrGetT heavy cur
    walkDownAux heavy lid nxt rem down' ladId' ladPos'

/-- Push elements of `down` in reverse order (`down[rem-1], ..., down[0]`) into `lad`. -/
private def pushRevAux (down : Array ℕ) : ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, lad => pure lad
  | rem + 1, lad => do
    let v ← arrGetT down rem
    let lad' ← arrPushT lad v
    pushRevAux down rem lad'

/-- Push `rem` upward ancestors starting at `cur` following `parent` into `lad`. -/
private def pushUpAux (parent : Array ℕ) : ℕ → ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | _, 0, lad => pure lad
  | cur, rem + 1, lad => do
    let lad' ← arrPushT lad cur
    let nxt ← arrGetT parent cur
    pushUpAux parent nxt rem lad'

/-- Sweep `top = 0 .. N - 1`, building an extended `2 * L`-ladder for each long-path top. -/
private def buildLaddersAux (parent height heavy : Array ℕ) :
    ℕ → ℕ → Array ℕ → Array ℕ → Array (Array ℕ) → TimeM ℕ LadderData
  | _, 0, ladId, ladPos, ladders => pure ⟨ladId, ladPos, ladders⟩
  | top, fuel + 1, ladId, ladPos, ladders => do
    let p ← arrGetT parent top
    let hp ← arrGetT heavy p
    if p = top ∨ hp ≠ top then
      let htop ← arrGetT height top
      let L := htop + 1
      let lid := ladders.size
      let (down, ladId', ladPos') ← walkDownAux heavy lid top L #[] ladId ladPos
      let lad1 ← pushRevAux down L #[]
      let lad2 ← pushUpAux parent p L lad1
      let ladders' ← arrPushT ladders lad2
      buildLaddersAux parent height heavy (top + 1) fuel ladId' ladPos' ladders'
    else
      buildLaddersAux parent height heavy (top + 1) fuel ladId ladPos ladders

/-- Full Pass 2: build `LadderData` in $O(N)$ time and $O(N)$ space. -/
def buildLadders (parent height heavy : Array ℕ) : TimeM ℕ LadderData := do
  let N := parent.size
  let ladId0 ← arrMkT N 0
  let ladPos0 ← arrMkT N 0
  buildLaddersAux parent height heavy 0 N ladId0 ladPos0 #[]

/-- Pure `k`-th heavy-child step from `v`. -/
private def heavyStep (heavy : Array ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => heavyStep heavy k (heavy.getD v 0)

/-- Unique long-path top ancestor of `v`. -/
private def topOf (parent heavy : Array ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | fuel + 1, v =>
    let p := parent.getD v 0
    if p = v ∨ heavy.getD p 0 ≠ v then v else topOf parent heavy fuel p

private theorem topOf_spec {parent height heavy : Array ℕ} {children : Array (Array ℕ)}
    (hf : IsTopoForest parent)
    (hch : ∀ u < parent.size,
      (children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u)
    (hht : ∀ u < parent.size,
      (∀ c ∈ (children.getD u #[]).toList, height.getD c 0 + 1 ≤ height.getD u 0) ∧
      (0 < height.getD u 0 →
        heavy.getD u 0 ∈ (children.getD u #[]).toList ∧
        height.getD u 0 = height.getD (heavy.getD u 0) 0 + 1)) :
    ∀ v < parent.size, ∀ fuel, v ≤ fuel →
      let t := topOf parent heavy fuel v
      t ≤ v ∧ t < parent.size ∧ isLongPathTop parent heavy t = true ∧
      height.getD v 0 ≤ height.getD t 0 ∧
      heavyStep heavy (height.getD t 0 - height.getD v 0) t = v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv fuel hvf
    have hp_le := hf.le hv
    by_cases htop : parent.getD v 0 = v ∨ heavy.getD (parent.getD v 0) 0 ≠ v
    · cases fuel with
      | zero =>
        have hv0 : v = 0 := by omega
        subst hv0
        dsimp only [topOf, isLongPathTop, heavyStep]
        rw [Nat.sub_self]
        exact ⟨le_rfl, hv, decide_eq_true htop, le_rfl, rfl⟩
      | succ fuel' =>
        simp only [topOf, htop, ↓reduceIte, Nat.sub_self, heavyStep]
        exact ⟨le_rfl, hv, by simp only [isLongPathTop, decide_eq_true_eq]; exact htop,
          le_rfl, trivial⟩
    · obtain ⟨hne, hhv'⟩ := not_or.mp htop
      have hhv : heavy.getD (parent.getD v 0) 0 = v := Classical.not_not.mp hhv'
      have hplt : parent.getD v 0 < v := by omega
      cases fuel with
      | zero => omega
      | succ fuel' =>
        have hstep : topOf parent heavy (fuel' + 1) v =
            topOf parent heavy fuel' (parent.getD v 0) := by
          simp only [topOf, show ¬ (parent.getD v 0 = v ∨ heavy.getD (parent.getD v 0) 0 ≠ v) by
            intro h; rcases h with h | h <;> contradiction, ↓reduceIte]
        rw [hstep]
        have hsub := ih (parent.getD v 0) hplt (by omega) fuel' (by omega)
        dsimp only at hsub
        have hv_in_ch : v ∈ (children.getD (parent.getD v 0) #[]).toList :=
          ((hch (parent.getD v 0) (by omega)).2 v).mpr ⟨hv, rfl, fun h => hne h.symm⟩
        have hht_p_pos : 0 < height.getD (parent.getD v 0) 0 := by
          have := (hht (parent.getD v 0) (by omega)).1 v hv_in_ch; omega
        have hht_eq : height.getD (parent.getD v 0) 0 = height.getD v 0 + 1 := by
          have h := (hht (parent.getD v 0) (by omega)).2 hht_p_pos
          rw [hhv] at h; exact h.2
        have hheavy_step : ∀ k u,
            heavyStep heavy (k + 1) u = heavy.getD (heavyStep heavy k u) 0 := by
          intro k
          induction k with
          | zero => intro u; rfl
          | succ k ihk => intro u; exact ihk (heavy.getD u 0)
        refine ⟨by omega, hsub.2.1, hsub.2.2.1, by omega, ?_⟩
        rw [show height.getD (topOf parent heavy fuel' (parent.getD v 0)) 0 - height.getD v 0 =
          (height.getD (topOf parent heavy fuel' (parent.getD v 0)) 0 -
            height.getD (parent.getD v 0) 0) + 1 by omega,
          hheavy_step, hsub.2.2.2.2, hhv]

private theorem heavyStep_props {parent height heavy : Array ℕ} {children : Array (Array ℕ)}
    (hf : IsTopoForest parent)
    (hch : ∀ u < parent.size,
      (children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u)
    (hht : ∀ u < parent.size,
      (∀ c ∈ (children.getD u #[]).toList, height.getD c 0 + 1 ≤ height.getD u 0) ∧
      (0 < height.getD u 0 →
        heavy.getD u 0 ∈ (children.getD u #[]).toList ∧
        height.getD u 0 = height.getD (heavy.getD u 0) 0 + 1))
    {top : ℕ} (htop_lt : top < parent.size) (htop : isLongPathTop parent heavy top = true) :
    ∀ k ≤ height.getD top 0,
      let x := heavyStep heavy k top
      x < parent.size ∧ height.getD x 0 = height.getD top 0 - k ∧
      topOf parent heavy parent.size x = top ∧
      (0 < k → parent.getD x 0 = heavyStep heavy (k - 1) top) := by
  have hheavy_right : ∀ j u, heavyStep heavy (j + 1) u = heavy.getD (heavyStep heavy j u) 0 := by
    intro j
    induction j with
    | zero => intro u; rfl
    | succ j ihj => intro u; exact ihj (heavy.getD u 0)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [heavyStep, Nat.sub_zero]
    have htop_eq : topOf parent heavy parent.size top = top := by
      cases hN : parent.size with
      | zero => omega
      | succ N' =>
        simp only [isLongPathTop, decide_eq_true_eq] at htop
        simp only [topOf, htop, ↓reduceIte]
    exact ⟨htop_lt, trivial, htop_eq, fun h => by omega⟩
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    dsimp only at hprev
    have hht_pos : 0 < height.getD (heavyStep heavy k top) 0 := by omega
    obtain ⟨hmem, hht_eq⟩ := (hht _ hprev.1).2 hht_pos
    obtain ⟨hx_lt, hpx, hne⟩ := ((hch _ hprev.1).2 _).mp hmem
    have hstep_eq : heavyStep heavy (k + 1) top = heavy.getD (heavyStep heavy k top) 0 :=
      hheavy_right k top
    rw [hstep_eq]
    have htop_x : topOf parent heavy parent.size (heavy.getD (heavyStep heavy k top) 0) = top := by
      have hspec := topOf_spec hf hch hht (heavy.getD (heavyStep heavy k top) 0) hx_lt
        parent.size (by omega)
      have hnot_top : ¬ (parent.getD (heavy.getD (heavyStep heavy k top) 0) 0 =
          heavy.getD (heavyStep heavy k top) 0 ∨
          heavy.getD (parent.getD (heavy.getD (heavyStep heavy k top) 0) 0) 0 ≠
            heavy.getD (heavyStep heavy k top) 0) := by
        rw [hpx]; intro h; rcases h with h | h
        · exact hne h.symm
        · exact h rfl
      cases hN : parent.size with
      | zero => omega
      | succ N' =>
        have hstep1 : topOf parent heavy (N' + 1) (heavy.getD (heavyStep heavy k top) 0) =
            topOf parent heavy N' (heavyStep heavy k top) := by
          simp only [topOf, hnot_top, ↓reduceIte]
          rw [hpx]
        rw [hstep1]
        have htop_ind : ∀ f1 f2 u, u < parent.size → u ≤ f1 → u ≤ f2 →
            topOf parent heavy f1 u = topOf parent heavy f2 u := by
          intro f1 f2 u
          induction u using Nat.strong_induction_on generalizing f1 f2 with
          | _ u ihu =>
            intro hu hf1 hf2
            have hp_le := hf.le hu
            by_cases ht : parent.getD u 0 = u ∨ heavy.getD (parent.getD u 0) 0 ≠ u
            · cases f1 with
              | zero =>
                cases f2 with
                | zero => rfl
                | succ _ => simp only [topOf, ht, ↓reduceIte]
              | succ _ =>
                cases f2 with
                | zero => simp only [topOf, ht, ↓reduceIte]
                | succ _ => simp only [topOf, ht, ↓reduceIte]
            · obtain ⟨hne_u, hhv_u'⟩ := not_or.mp ht
              have hhv_u : heavy.getD (parent.getD u 0) 0 = u := Classical.not_not.mp hhv_u'
              cases f1 with
              | zero => omega
              | succ f1' =>
                cases f2 with
                | zero => omega
                | succ f2' =>
                  simp only [topOf, ht, ↓reduceIte]
                  exact ihu (parent.getD u 0) (by omega) f1' f2' (by omega) (by omega) (by omega)
        have hprev_lt_N' : heavyStep heavy k top ≤ N' := by
          have := hprev.1; omega
        rw [htop_ind N' (N' + 1) (heavyStep heavy k top) hprev.1 hprev_lt_N' (by omega), ← hN]
        exact hprev.2.2.1
    exact ⟨hx_lt, by omega, htop_x, fun _ => hpx⟩

private theorem walkDownAux_spec (heavy : Array ℕ) (lid : ℕ) (N : ℕ)
    (cur rem : ℕ) (down ladId ladPos : Array ℕ)
    (hid_sz : ladId.size = N) (hpos_sz : ladPos.size = N)
    (hstep_lt : ∀ j < rem, heavyStep heavy j cur < N)
    (hdown_disj : ∀ x ∈ down.toList, ∀ j < rem, x ≠ heavyStep heavy j cur)
    (hstep_inj : ∀ j1 j2, j1 < rem → j2 < rem →
      heavyStep heavy j1 cur = heavyStep heavy j2 cur → j1 = j2) :
    let res := (walkDownAux heavy lid cur rem down ladId ladPos).ret
    res.1.size = down.size + rem ∧ res.2.1.size = N ∧ res.2.2.size = N ∧
    (walkDownAux heavy lid cur rem down ladId ladPos).time ≤ 4 * rem ∧
    (∀ i < down.size, res.1.getD i 0 = down.getD i 0) ∧
    (∀ j < rem, res.1.getD (down.size + j) 0 = heavyStep heavy j cur ∧
      res.2.1.getD (heavyStep heavy j cur) 0 = lid ∧
      res.2.2.getD (heavyStep heavy j cur) 0 = rem - 1 - j) ∧
    (∀ u, (∀ j < rem, u ≠ heavyStep heavy j cur) →
      res.2.1.getD u 0 = ladId.getD u 0 ∧ res.2.2.getD u 0 = ladPos.getD u 0) := by
  induction rem generalizing cur down ladId ladPos with
  | zero =>
    simp only [walkDownAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, hid_sz, hpos_sz, Nat.zero_le _, fun _ _ => trivial, fun _ h => by omega,
      fun _ _ => ⟨trivial, trivial⟩⟩
  | succ rem ih =>
    unfold walkDownAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time,
      arrSetT_ret, arrSetT_time, arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
    have hcur_lt : cur < N := hstep_lt 0 (by omega)
    have hsub := ih (heavy.getD cur 0) (down.push cur)
      (ladId.setIfInBounds cur lid) (ladPos.setIfInBounds cur rem)
      (by rw [Array.size_setIfInBounds, hid_sz]) (by rw [Array.size_setIfInBounds, hpos_sz])
      (fun j hj => hstep_lt (j + 1) (by omega))
      (fun x hx j hj => by
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · exact hdown_disj x hx' (j + 1) (by omega)
        · intro heq
          have := hstep_inj 0 (j + 1) (by omega) (by omega) heq
          omega)
      (fun j1 j2 h1 h2 heq => by
        have := hstep_inj (j1 + 1) (j2 + 1) (by omega) (by omega) heq; omega)
    dsimp only at hsub
    rw [Array.size_push] at hsub
    refine ⟨by omega, hsub.2.1, hsub.2.2.1, by omega, ?_, ?_, ?_⟩
    · intro i hi
      rw [hsub.2.2.2.2.1 i (by omega)]
      simp [Array.getD, Array.size_push, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero, heavyStep, Nat.sub_zero]
        have hnot_rest : ∀ j' < rem, cur ≠ heavyStep heavy j' (heavy.getD cur 0) := by
          intro j' hj' heq
          have := hstep_inj 0 (j' + 1) (by omega) (by omega) heq; omega
        have h1 := hsub.2.2.2.2.1 down.size (by omega)
        have h2 := hsub.2.2.2.2.2.2 cur hnot_rest
        refine ⟨by rw [h1]; simp [Array.getD, Array.size_push],
          by rw [h2.1]; exact array_getD_setIfInBounds_eq ladId cur lid (by omega),
          by rw [h2.2]; exact array_getD_setIfInBounds_eq ladPos cur rem (by omega)⟩
      | succ j' =>
        have h := hsub.2.2.2.2.2.1 j' (by omega)
        rw [show down.size + (j' + 1) = down.size + 1 + j' by omega,
          show rem + 1 - 1 - (j' + 1) = rem - 1 - j' by omega]
        exact h
    · intro u hu
      have h := hsub.2.2.2.2.2.2 u (fun j' hj' => hu (j' + 1) (by omega))
      have hne0 : u ≠ cur := hu 0 (by omega)
      rw [h.1, h.2]
      exact ⟨array_getD_setIfInBounds_ne ladId cur u lid hne0,
        array_getD_setIfInBounds_ne ladPos cur u rem hne0⟩

private theorem pushRevAux_spec (down : Array ℕ) (rem : ℕ) (lad : Array ℕ)
    (hrem : rem ≤ down.size) :
    let res := (pushRevAux down rem lad).ret
    res.size = lad.size + rem ∧
    (pushRevAux down rem lad).time ≤ 2 * rem ∧
    (∀ i < lad.size, res.getD i 0 = lad.getD i 0) ∧
    (∀ j < rem, res.getD (lad.size + j) 0 = down.getD (rem - 1 - j) 0) := by
  induction rem generalizing lad with
  | zero =>
    simp only [pushRevAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, Nat.zero_le _, fun _ _ => trivial, fun _ h => by omega⟩
  | succ rem ih =>
    unfold pushRevAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
      arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
    have hsub := ih (lad.push (down.getD rem 0)) (by omega)
    dsimp only at hsub
    rw [Array.size_push] at hsub
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro i hi
      rw [hsub.2.2.1 i (by omega)]
      simp [Array.getD, Array.size_push, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero, Nat.sub_zero]
        rw [hsub.2.2.1 lad.size (by omega)]
        simp [Array.getD, Array.size_push]
      | succ j' =>
        rw [show lad.size + (j' + 1) = lad.size + 1 + j' by omega,
          show rem + 1 - 1 - (j' + 1) = rem - 1 - j' by omega]
        exact hsub.2.2.2 j' (by omega)

private theorem pushUpAux_spec (parent : Array ℕ) (cur rem : ℕ) (lad : Array ℕ) :
    let res := (pushUpAux parent cur rem lad).ret
    res.size = lad.size + rem ∧
    (pushUpAux parent cur rem lad).time ≤ 2 * rem ∧
    (∀ i < lad.size, res.getD i 0 = lad.getD i 0) ∧
    (∀ j < rem, res.getD (lad.size + j) 0 = kthAnc parent j cur) := by
  induction rem generalizing cur lad with
  | zero =>
    simp only [pushUpAux, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, Nat.zero_le _, fun _ _ => trivial, fun _ h => by omega⟩
  | succ rem ih =>
    unfold pushUpAux
    simp only [TimeM.ret_bind, TimeM.time_bind, arrPushT_ret, arrPushT_time,
      arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
    have hsub := ih (parent.getD cur 0) (lad.push cur)
    dsimp only at hsub
    rw [Array.size_push] at hsub
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro i hi
      rw [hsub.2.2.1 i (by omega)]
      simp [Array.getD, Array.size_push, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero, kthAnc_zero]
        rw [hsub.2.2.1 lad.size (by omega)]
        simp [Array.getD, Array.size_push]
      | succ j' =>
        rw [show lad.size + (j' + 1) = lad.size + 1 + j' by omega, kthAnc_succ]
        exact hsub.2.2.2 j' (by omega)

/-- Main Pass-2 specification: `buildLadders` runs in $O(N)$ time and $O(N)$ space, and every
vertex `v < N` sits at index `height[v]` in a ladder whose entries climb exact `kthAnc` steps. -/
theorem buildLadders_spec {parent : Array ℕ} {m : ForestMeta}
    (hf : IsTopoForest parent)
    (hch : ∀ u < parent.size,
      (m.children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (m.children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u)
    (hht : ∀ u < parent.size,
      (∀ c ∈ (m.children.getD u #[]).toList, m.height.getD c 0 + 1 ≤ m.height.getD u 0) ∧
      (0 < m.height.getD u 0 →
        m.heavy.getD u 0 ∈ (m.children.getD u #[]).toList ∧
        m.height.getD u 0 = m.height.getD (m.heavy.getD u 0) 0 + 1)) :
    let ld := (buildLadders parent m.height m.heavy).ret
    let N := parent.size
    (buildLadders parent m.height m.heavy).time ≤ 14 * N + 2 ∧
    ld.ladderId.size = N ∧ ld.ladderPos.size = N ∧
    nestedArraySpace ld.ladders ≤ 3 * N ∧
    ∀ v < N,
      let lid := ld.ladderId.getD v 0
      let pos := ld.ladderPos.getD v 0
      let lad := ld.ladders.getD lid #[]
      lid < ld.ladders.size ∧
      pos = m.height.getD v 0 ∧
      2 * (m.height.getD v 0 + 1) ≤ lad.size ∧
      ∀ r, pos + r < lad.size → lad.getD (pos + r) 0 = kthAnc parent r v := by
  set N := parent.size
  have hstep_lad : ∀ (lad : Array ℕ),
      (∀ idx, idx + 1 < lad.size → lad.getD (idx + 1) 0 = parent.getD (lad.getD idx 0) 0) →
      ∀ idx r, idx + r < lad.size → lad.getD (idx + r) 0 = kthAnc parent r (lad.getD idx 0) := by
    intro lad hstep idx r
    induction r with
    | zero => intro _; simp [kthAnc_zero]
    | succ r ih =>
      intro hlt
      rw [show idx + (r + 1) = (idx + r) + 1 by omega, hstep (idx + r) (by omega),
        ih (by omega), kthAnc_succ_right]
  have haux : ∀ fuel top (ladId ladPos : Array ℕ) (ladders : Array (Array ℕ)),
      top + fuel = N → ladId.size = N → ladPos.size = N →
      let cov := (List.range N).countP (fun x => decide (topOf parent m.heavy N x < top))
      nestedArraySpace ladders ≤ 3 * cov ∧
      (∀ lid < ladders.size, ∀ idx, idx + 1 < (ladders.getD lid #[]).size →
        (ladders.getD lid #[]).getD (idx + 1) 0 =
          parent.getD ((ladders.getD lid #[]).getD idx 0) 0) ∧
      (∀ v < N, topOf parent m.heavy N v < top →
        let lid := ladId.getD v 0
        let pos := ladPos.getD v 0
        let lad := ladders.getD lid #[]
        lid < ladders.size ∧ pos = m.height.getD v 0 ∧
        2 * (m.height.getD v 0 + 1) ≤ lad.size ∧ lad.getD pos 0 = v) →
      let res := (buildLaddersAux parent m.height m.heavy top fuel ladId ladPos ladders).ret
      res.ladderId.size = N ∧ res.ladderPos.size = N ∧
      (buildLaddersAux parent m.height m.heavy top fuel ladId ladPos ladders).time ≤
        4 * fuel + 8 * (N - cov) ∧
      nestedArraySpace res.ladders ≤ 3 * N ∧
      (∀ lid < res.ladders.size, ∀ idx, idx + 1 < (res.ladders.getD lid #[]).size →
        (res.ladders.getD lid #[]).getD (idx + 1) 0 =
          parent.getD ((res.ladders.getD lid #[]).getD idx 0) 0) ∧
      (∀ v < N,
        let lid := res.ladderId.getD v 0
        let pos := res.ladderPos.getD v 0
        let lad := res.ladders.getD lid #[]
        lid < res.ladders.size ∧ pos = m.height.getD v 0 ∧
        2 * (m.height.getD v 0 + 1) ≤ lad.size ∧ lad.getD pos 0 = v) := by
    intro fuel
    induction fuel with
    | zero =>
      intro top ladId ladPos ladders htf hid hpos
      dsimp only
      rintro ⟨hsp, hchain, hcov⟩
      have htopN : top = N := by omega
      subst htopN
      simp only [buildLaddersAux, TimeM.ret_pure, TimeM.time_pure]
      have hcov_all :
          (List.range N).countP (fun x => decide (topOf parent m.heavy N x < N)) = N := by
        have h1 : ∀ x ∈ List.range N, decide (topOf parent m.heavy N x < N) = true := by
          intro x hx; rw [List.mem_range] at hx
          exact decide_eq_true (topOf_spec hf hch hht x hx N (by omega)).2.1
        rw [List.countP_eq_length.mpr h1, List.length_range]
      rw [hcov_all] at hsp
      exact ⟨hid, hpos, Nat.zero_le _, hsp, hchain, fun v hv =>
        hcov v hv (topOf_spec hf hch hht v hv N (by omega)).2.1⟩
    | succ fuel ih =>
      intro top ladId ladPos ladders htf hid hpos
      dsimp only
      rintro ⟨hsp, hchain, hcov⟩
      unfold buildLaddersAux
      simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        show (default : ℕ) = 0 from rfl]
      have htop_lt : top < N := by omega
      have hcov_le_N :
          (List.range N).countP (fun x => decide (topOf parent m.heavy N x < top)) ≤ N := by
        calc _ ≤ (List.range N).length := List.countP_le_length
          _ = N := List.length_range
      have hcount_split :
          (List.range N).countP (fun x => decide (topOf parent m.heavy N x < top + 1)) =
          (List.range N).countP (fun x => decide (topOf parent m.heavy N x < top)) +
          (List.range N).countP (fun x => decide (topOf parent m.heavy N x = top)) := by
        have hgen : ∀ xs : List ℕ,
            xs.countP (fun x => decide (topOf parent m.heavy N x < top + 1)) =
            xs.countP (fun x => decide (topOf parent m.heavy N x < top)) +
            xs.countP (fun x => decide (topOf parent m.heavy N x = top)) := by
          intro xs
          induction xs with
          | nil => simp
          | cons a tl ihtl =>
            simp only [List.countP_cons]
            by_cases h1 : topOf parent m.heavy N a < top
            · simp [h1, show topOf parent m.heavy N a < top + 1 by omega,
                show topOf parent m.heavy N a ≠ top by omega]; omega
            · by_cases h2 : topOf parent m.heavy N a = top
              · simp [h2]; omega
              · simp [h1, h2, show ¬ topOf parent m.heavy N a < top + 1 by omega]; omega
        exact hgen (List.range N)
      by_cases hcond : parent.getD top 0 = top ∨ m.heavy.getD (parent.getD top 0) 0 ≠ top
      · simp only [hcond, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
          arrPushT_ret, arrPushT_time, show (default : ℕ) = 0 from rfl]
        have htop_b : isLongPathTop parent m.heavy top = true := by
          simp only [isLongPathTop, decide_eq_true_eq]; exact hcond
        set L := m.height.getD top 0 + 1
        have hhs := heavyStep_props hf hch hht htop_lt htop_b
        have hstep_inj : ∀ j1 j2, j1 < L → j2 < L →
            heavyStep m.heavy j1 top = heavyStep m.heavy j2 top → j1 = j2 := by
          intro j1 j2 h1 h2 heq
          have ha := (hhs j1 (by omega)).2.1
          have hb := (hhs j2 (by omega)).2.1
          rw [heq] at ha; omega
        have hcnt_eq_L :
            (List.range N).countP (fun x => decide (topOf parent m.heavy N x = top)) = L := by
          have hflt_perm : ((List.range N).filter (fun x =>
              decide (topOf parent m.heavy N x = top))).Perm
              ((List.range L).map (fun j => heavyStep m.heavy j top)) := by
            have hnd2 : ((List.range L).map (fun j => heavyStep m.heavy j top)).Nodup := by
              rw [List.nodup_map_iff_inj_on List.nodup_range]
              intro j1 hj1 j2 hj2 heq
              exact hstep_inj j1 j2 (List.mem_range.mp hj1) (List.mem_range.mp hj2) heq
            refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd2).mpr (fun x => ?_)
            rw [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
            constructor
            · rintro ⟨hxN, hxtop⟩
              have hsp := topOf_spec hf hch hht x hxN N (by omega)
              dsimp only at hsp; rw [hxtop] at hsp
              exact ⟨m.height.getD top 0 - m.height.getD x 0,
                List.mem_range.mpr (by omega), hsp.2.2.2.2⟩
            · rintro ⟨j, hj, rfl⟩
              have hj' := List.mem_range.mp hj
              exact ⟨(hhs j (by omega)).1, (hhs j (by omega)).2.2.1⟩
          rw [List.countP_eq_length_filter, hflt_perm.length_eq, List.length_map, List.length_range]
        have hwd := walkDownAux_spec m.heavy ladders.size N top L #[] ladId ladPos hid hpos
          (fun j hj => (hhs j (by omega)).1) (fun _ hx => by simp at hx) hstep_inj
        dsimp only at hwd
        set wd := (walkDownAux m.heavy ladders.size top L #[] ladId ladPos).ret
        have hrev := pushRevAux_spec wd.1 L #[] (by omega)
        dsimp only at hrev
        set lad1 := (pushRevAux wd.1 L #[]).ret
        have hup := pushUpAux_spec parent (parent.getD top 0) L lad1
        dsimp only at hup
        set lad2 := (pushUpAux parent (parent.getD top 0) L lad1).ret
        have hlad2_sz : lad2.size = 2 * L := by
          have h1 := hrev.1; have h2 := hup.1
          simp only [Array.size_empty, Nat.zero_add] at h1; omega
        have hlad2_bot : ∀ j < L, lad2.getD j 0 = heavyStep m.heavy (L - 1 - j) top := by
          intro j hj
          have h1 := hup.2.2.1 j (by have := hrev.1; simp at this; omega)
          have h2 := hrev.2.2.2 j hj
          have h3 := (hwd.2.2.2.2.2.1 (L - 1 - j) (by omega)).1
          simp only [Array.size_empty, Nat.zero_add] at h2 h3
          rw [h1, h2, h3]
        have hlad2_top : ∀ j < L, lad2.getD (L + j) 0 = kthAnc parent j (parent.getD top 0) := by
          intro j hj
          have h1 := hup.2.2.2 j hj
          have hsz1 : lad1.size = L := by have := hrev.1; simp at this; omega
          rwa [hsz1] at h1
        have hlad2_chain : ∀ idx, idx + 1 < lad2.size →
            lad2.getD (idx + 1) 0 = parent.getD (lad2.getD idx 0) 0 := by
          intro idx hidx
          by_cases h1 : idx + 1 < L
          · rw [hlad2_bot (idx + 1) h1, hlad2_bot idx (by omega)]
            have hpar := (hhs (L - 1 - idx) (by omega)).2.2.2 (by omega)
            rw [hpar, show L - 1 - idx - 1 = L - 1 - (idx + 1) by omega]
          · by_cases h2 : idx + 1 = L
            · have hidx_eq : idx = L - 1 := by omega
              rw [h2, show L = L + 0 by omega, hlad2_top 0 (by omega), kthAnc_zero, hidx_eq,
                hlad2_bot (L - 1) (by omega), Nat.sub_self, heavyStep]
            · have hidx_ge : L ≤ idx := by omega
              set q := idx - L
              rw [show idx + 1 = L + (q + 1) by omega,
                show idx = L + q by omega,
                hlad2_top (q + 1) (by omega), hlad2_top q (by omega),
                kthAnc_succ_right]
        have hsp' : nestedArraySpace (ladders.push lad2) ≤
            3 * (List.range N).countP (fun x => decide (topOf parent m.heavy N x < top + 1)) := by
          rw [nestedArraySpace_push, hlad2_sz, hcount_split, hcnt_eq_L]; omega
        have hchain' : ∀ lid < (ladders.push lad2).size, ∀ idx,
            idx + 1 < ((ladders.push lad2).getD lid #[]).size →
            ((ladders.push lad2).getD lid #[]).getD (idx + 1) 0 =
              parent.getD (((ladders.push lad2).getD lid #[]).getD idx 0) 0 := by
          intro lid hlid idx hidx
          rw [Array.size_push] at hlid
          by_cases hlt : lid < ladders.size
          · have hget : (ladders.push lad2).getD lid #[] = ladders.getD lid #[] := by
              simp [Array.getD, Array.size_push, hlt, Nat.lt_succ_of_lt hlt, Array.getElem_push_lt]
            rw [hget] at hidx ⊢; exact hchain lid hlt idx hidx
          · have heq : lid = ladders.size := by omega
            subst heq
            have hget : (ladders.push lad2).getD ladders.size #[] = lad2 := by
              simp [Array.getD, Array.size_push]
            rw [hget] at hidx ⊢; exact hlad2_chain idx hidx
        have hcov' : ∀ v < N, topOf parent m.heavy N v < top + 1 →
            let lid := wd.2.1.getD v 0
            let pos := wd.2.2.getD v 0
            let lad := (ladders.push lad2).getD lid #[]
            lid < (ladders.push lad2).size ∧ pos = m.height.getD v 0 ∧
            2 * (m.height.getD v 0 + 1) ≤ lad.size ∧ lad.getD pos 0 = v := by
          intro v hv htv
          by_cases hveq : topOf parent m.heavy N v = top
          · have hspv := topOf_spec hf hch hht v hv N (by omega)
            dsimp only at hspv; rw [hveq] at hspv
            set j := m.height.getD top 0 - m.height.getD v 0
            have hjL : j < L := by omega
            have hstep_v : heavyStep m.heavy j top = v := hspv.2.2.2.2
            have hwdv := hwd.2.2.2.2.2.1 j hjL
            rw [hstep_v] at hwdv
            have hget : (ladders.push lad2).getD ladders.size #[] = lad2 := by
              simp [Array.getD, Array.size_push]
            dsimp only
            rw [hwdv.2.1, hwdv.2.2, hget, Array.size_push, hlad2_sz]
            have hpos_eq : L - 1 - j = m.height.getD v 0 := by omega
            refine ⟨by omega, hpos_eq, by omega, ?_⟩
            rw [hlad2_bot (L - 1 - j) (by omega), show L - 1 - (L - 1 - j) = j by omega, hstep_v]
          · have hlt_top : topOf parent m.heavy N v < top := by omega
            have hnot_v : ∀ j < L, v ≠ heavyStep m.heavy j top := by
              intro j hj heq; subst heq; exact hveq (hhs j (by omega)).2.2.1
            have hkeep := hwd.2.2.2.2.2.2 v hnot_v
            have hold := hcov v hv hlt_top
            dsimp only at hold ⊢
            rw [hkeep.1, hkeep.2]
            have hget : (ladders.push lad2).getD (ladId.getD v 0) #[] =
                ladders.getD (ladId.getD v 0) #[] := by
              set lid := ladId.getD v 0
              have hlt : lid < ladders.size := hold.1
              simp only [Array.getD, Array.size_push, hlt, Nat.lt_succ_of_lt hlt, ↓reduceDIte]
              exact Array.getElem_push_lt hlt
            rw [hget, Array.size_push]
            exact ⟨by omega, hold.2.1, hold.2.2.1, hold.2.2.2⟩
        have hsub := ih (top + 1) wd.2.1 wd.2.2 (ladders.push lad2) (by omega)
          hwd.2.1 hwd.2.2.1 ⟨hsp', hchain', hcov'⟩
        dsimp only at hsub
        rw [hcount_split, hcnt_eq_L] at hsub
        have hcov_add_le :
            (List.range N).countP (fun x => decide (topOf parent m.heavy N x < top)) + L ≤ N := by
          rw [← hcnt_eq_L, ← hcount_split]
          calc _ ≤ (List.range N).length := List.countP_le_length
            _ = N := List.length_range
        refine ⟨hsub.1, hsub.2.1, ?_, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩
        have ht1 := hwd.2.2.2.1
        have ht2 := hrev.2.1
        have ht3 := hup.2.1
        have ht4 := hsub.2.2.1
        change 1 + (1 + (1 + ((walkDownAux m.heavy ladders.size top L #[] ladId ladPos).time +
          ((pushRevAux wd.1 L #[]).time + ((pushUpAux parent (parent.getD top 0) L lad1).time +
          (1 + (buildLaddersAux parent m.height m.heavy (top + 1) fuel wd.2.1 wd.2.2
            (ladders.push lad2)).time)))))) ≤ _
        omega
      · simp only [hcond, ↓reduceIte]
        have hcnt0 :
            (List.range N).countP (fun x => decide (topOf parent m.heavy N x = top)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have hxN := List.mem_range.mp hx
          simp only [decide_eq_true_eq]
          intro heq
          have hsp := (topOf_spec hf hch hht x hxN N (by omega)).2.2.1
          rw [heq] at hsp
          simp only [isLongPathTop, decide_eq_true_eq] at hsp
          exact hcond hsp
        have hcov_eq :
            (List.range N).countP (fun x => decide (topOf parent m.heavy N x < top + 1)) =
            (List.range N).countP (fun x => decide (topOf parent m.heavy N x < top)) := by
          rw [hcount_split, hcnt0, Nat.add_zero]
        have hcov' : ∀ v < N, topOf parent m.heavy N v < top + 1 →
            let lid := ladId.getD v 0
            let pos := ladPos.getD v 0
            let lad := ladders.getD lid #[]
            lid < ladders.size ∧ pos = m.height.getD v 0 ∧
            2 * (m.height.getD v 0 + 1) ≤ lad.size ∧ lad.getD pos 0 = v := by
          intro v hv htv
          have hne : topOf parent m.heavy N v ≠ top := by
            intro heq
            have hsp := (topOf_spec hf hch hht v hv N (by omega)).2.2.1
            rw [heq] at hsp
            simp only [isLongPathTop, decide_eq_true_eq] at hsp
            exact hcond hsp
          exact hcov v hv (by omega)
        have hsub := ih (top + 1) ladId ladPos ladders (by omega) hid hpos
          ⟨by rw [hcov_eq]; exact hsp, hchain, hcov'⟩
        dsimp only at hsub
        rw [hcov_eq] at hsub
        exact ⟨hsub.1, hsub.2.1, by omega, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩
  unfold buildLadders
  simp only [TimeM.ret_bind, TimeM.time_bind, arrMkT_ret, arrMkT_time]
  have hcov0 : (List.range N).countP (fun x => decide (topOf parent m.heavy N x < 0)) = 0 := by
    rw [List.countP_eq_zero]; intro _ _; simp
  have hmain := haux N 0 (Array.replicate N 0) (Array.replicate N 0) #[] (by omega)
    Array.size_replicate Array.size_replicate
    ⟨by rw [hcov0, nestedArraySpace_eq]; simp, fun _ h => by simp at h, fun _ _ h => by omega⟩
  dsimp only [N] at hmain
  rw [hcov0, Nat.sub_zero] at hmain
  refine ⟨by omega, hmain.1, hmain.2.1, hmain.2.2.2.1, fun v hv => ?_⟩
  have h := hmain.2.2.2.2.2 v hv
  refine ⟨h.1, h.2.1, h.2.2.1, fun r hr => ?_⟩
  have hch_v := hmain.2.2.2.2.1 _ h.1
  rw [hstep_lad _ hch_v _ r hr, h.2.2.2]


end Papers.arxiv_1901_10722
