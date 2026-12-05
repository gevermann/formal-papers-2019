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

public import Papers.arxiv_1901_10722.LevelAncestorJumps

/-!
# Linear-Time, Constant-Query Level Ancestor Data Structure

Complete Bender–Farach-Colton (2004) Level Ancestor data structure on topological rooted forests
(`IsTopoForest parent`):
- Pass 4 (`encodeMicroTrees`): $O(N)$-time/$O(N)$-space Dyck encoding of maximal micro-trees
  (`subSz[v] < B`) with exact correspondence to `dyckRun` / `buildMicroTable`.
- `LevelAncestorIndex`, `buildLevelAncestor`, `laQuery`, and `buildLevelAncestor_and_query_spec`:
  $O(N)$ preprocessing time, $O(N)$ word space, and $O(1)$ exact `kthAnc` queries.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean

/-! ## Pass 4: Micro-tree Dyck encoding (`encodeMicroTrees`) -/

/-- Encoded micro-tree data for all micro vertices (`subSz[v] < B`). -/
@[ext]
structure MicroTreeData where
  /-- Highest micro ancestor (micro-root) of each micro vertex. -/
  microRoot : Array ℕ
  /-- Local DFS preorder index `0 .. subSz[r] - 1` of each micro vertex. -/
  microLocalId : Array ℕ
  /-- $2B$-bit Dyck code (`< 4^B`) stored at each micro-root `r`. -/
  microCode : Array ℕ
  /-- Local-to-global vertex map stored at each micro-root `r`. -/
  microNodes : Array (Array ℕ)

private theorem nestedArraySpace_set_le' {α : Type*} (aa : Array (Array α)) (i : ℕ)
    (row : Array α) :
    nestedArraySpace (aa.setIfInBounds i row) ≤ nestedArraySpace aa + row.size := by
  rw [nestedArraySpace_eq, nestedArraySpace_eq, Array.size_setIfInBounds]
  by_cases hi : i < aa.size
  · have htoList : (aa.setIfInBounds i row).toList = aa.toList.set i row := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        by_cases hki : k = i
        · subst hki; simp
        · simp [Ne.symm hki]
    rw [htoList, List.map_set]
    have hsum_set : ∀ (xs : List ℕ) (idx val : ℕ), (xs.set idx val).sum ≤ xs.sum + val := by
      intro xs
      induction xs with
      | nil => intro _ _; simp
      | cons a tl ih =>
        intro idx val
        cases idx with
        | zero => simp; omega
        | succ idx' =>
          simp only [List.set_cons_succ, List.sum_cons]
          have := ih idx' val; omega
    have := hsum_set (aa.toList.map Array.size) i row.size
    omega
  · have heq : aa.setIfInBounds i row = aa := Array.setIfInBounds_eq_of_size_le (by omega)
    rw [heq]; omega

/-- Recursive DFS encoding one micro-tree into `(mRoot, mLoc, nodes, code, step)`. -/
private def encodeMicroDFS (children : Array (Array ℕ)) (r : ℕ) :
    ℕ → ℕ → Array ℕ → Array ℕ → Array ℕ → ℕ → ℕ →
      TimeM ℕ (Array ℕ × Array ℕ × Array ℕ × ℕ × ℕ)
  | 0, _, mRoot, mLoc, nodes, code, step => pure (mRoot, mLoc, nodes, code, step)
  | fuel + 1, u, mRoot, mLoc, nodes, code, step => do
    let lid := nodes.size
    let mRoot1 ← arrSetT mRoot u r
    let mLoc1 ← arrSetT mLoc u lid
    let nodes1 ← arrPushT nodes u
    let code1 := code + 2 ^ step
    let step1 := step + 1
    let ch ← arrGetT children u
    let rec loopCh : ℕ → ℕ → Array ℕ → Array ℕ → Array ℕ → ℕ → ℕ →
        TimeM ℕ (Array ℕ × Array ℕ × Array ℕ × ℕ × ℕ)
      | _, 0, mr, ml, nd, cd, st => pure (mr, ml, nd, cd, st)
      | ci, rem + 1, mr, ml, nd, cd, st => do
        let c ← arrGetT ch ci
        let (mr', ml', nd', cd', st') ← encodeMicroDFS children r fuel c mr ml nd cd st
        loopCh (ci + 1) rem mr' ml' nd' cd' st'
    let (mRoot2, mLoc2, nodes2, code2, step2) ←
      loopCh 0 ch.size mRoot1 mLoc1 nodes1 code1 step1
    let _ ← tick1 ()
    pure (mRoot2, mLoc2, nodes2, code2, step2 + 1)

/-- Sweep `r = 0 .. N - 1`, encoding every maximal micro-tree rooted at a micro-root `r`. -/
private def encodeAllMicroAux (parent : Array ℕ) (children : Array (Array ℕ)) (subSz : Array ℕ)
    (B : ℕ) :
    ℕ → ℕ → Array ℕ → Array ℕ → Array ℕ → Array (Array ℕ) → TimeM ℕ MicroTreeData
  | _, 0, mRoot, mLoc, mCode, mNodes => pure ⟨mRoot, mLoc, mCode, mNodes⟩
  | r, fuel + 1, mRoot, mLoc, mCode, mNodes => do
    let sr ← arrGetT subSz r
    let pr ← arrGetT parent r
    let spr ← arrGetT subSz pr
    if sr < B ∧ (pr = r ∨ B ≤ spr) then
      let (mRoot1, mLoc1, nodes, code, _) ←
        encodeMicroDFS children r parent.size r mRoot mLoc #[] 0 0
      let mCode1 ← arrSetT mCode r code
      let mNodes1 ← arrSetT mNodes r nodes
      encodeAllMicroAux parent children subSz B (r + 1) fuel mRoot1 mLoc1 mCode1 mNodes1
    else
      encodeAllMicroAux parent children subSz B (r + 1) fuel mRoot mLoc mCode mNodes

/-- Full Pass 4: encode all maximal micro-trees in $O(N)$ time and space. -/
def encodeMicroTrees (parent : Array ℕ) (m : ForestMeta) (B : ℕ) : TimeM ℕ MicroTreeData := do
  let N := parent.size
  let mRoot0 ← arrMkT N 0
  let mLoc0 ← arrMkT N 0
  let mCode0 ← arrMkT N 0
  let mNodes0 ← arrMkT N (#[] : Array ℕ)
  encodeAllMicroAux parent m.children m.subSz B 0 N mRoot0 mLoc0 mCode0 mNodes0

/-- Predicate: `r` is a micro-root (`subSz[r] < B` and either forest root or macro parent). -/
def isMicroRootAt (parent subSz : Array ℕ) (B r : ℕ) : Prop :=
  subSz.getD r 0 < B ∧ (parent.getD r 0 = r ∨ B ≤ subSz.getD (parent.getD r 0) 0)

theorem isMicroRootAt_iff (parent subSz : Array ℕ) (B r : ℕ) :
    isMicroRootAt parent subSz B r ↔
      subSz.getD r 0 < B ∧ (parent.getD r 0 = r ∨ B ≤ subSz.getD (parent.getD r 0) 0) := by
  simp only [isMicroRootAt]

instance instDecidableIsMicroRootAt (parent subSz : Array ℕ) (B r : ℕ) :
    Decidable (isMicroRootAt parent subSz B r) :=
  decidable_of_iff _ (isMicroRootAt_iff parent subSz B r).symm

private def microSubFAux (children : Array (Array ℕ)) (subSz : Array ℕ) (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
    if subSz.getD u 0 < B then subSz.getD u 0
    else ((children.getD u #[]).toList.map (microSubFAux children subSz B fuel)).sum

private def microSubGAux (parent : Array ℕ) (children : Array (Array ℕ)) (subSz : Array ℕ) (B : ℕ) :
    ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
    (if isMicroRootAt parent subSz B u then subSz.getD u 0 else 0) +
    ((children.getD u #[]).toList.map (microSubGAux parent children subSz B fuel)).sum

private theorem sum_microRoot_subSz_le {parent : Array ℕ} {m : ForestMeta} {B : ℕ}
    (hf : IsTopoForest parent)
    (hch : ∀ u < parent.size,
      (m.children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (m.children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u)
    (hsub : ∀ u < parent.size,
      m.subSz.getD u 0 =
        1 + ((m.children.getD u #[]).toList.map (fun c => m.subSz.getD c 0)).sum) :
    (((List.range parent.size).filter (fun r =>
      decide (isMicroRootAt parent m.subSz B r))).map (fun r => m.subSz.getD r 0)).sum ≤
      parent.size := by
  set N := parent.size
  have hle_sum : ∀ xs : List ℕ, ∀ a ∈ xs, a ≤ xs.sum := by
    intro xs
    induction xs with
    | nil => intro _ h; simp at h
    | cons x tl ih =>
      intro a ha; rw [List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | htl
      · omega
      · have := ih a htl; omega
  have hsub_ch_lt : ∀ u < N, ∀ c ∈ (m.children.getD u #[]).toList,
      m.subSz.getD c 0 < m.subSz.getD u 0 := by
    intro u hu c hc
    have := hle_sum _ _ (List.mem_map_of_mem (f := fun x => m.subSz.getD x 0) hc)
    have := hsub u hu; omega
  have hf_indep : ∀ k u f1 f2, u < N → N - u ≤ k → k ≤ f1 → k ≤ f2 →
      microSubFAux m.children m.subSz B f1 u = microSubFAux m.children m.subSz B f2 u := by
    intro k
    induction k with
    | zero => intro u _ _ hu hle; omega
    | succ k ih =>
      intro u f1 f2 hu hle hf1 hf2
      cases f1 with
      | zero => omega
      | succ f1' =>
        cases f2 with
        | zero => omega
        | succ f2' =>
          simp only [microSubFAux]
          split_ifs
          · rfl
          · congr 1
            apply List.map_congr_left
            intro c hc
            have hcp := ((hch u hu).2 c).mp hc
            have := hf.le hcp.1
            exact ih c f1' f2' hcp.1 (by omega) (by omega) (by omega)
  have hg_indep : ∀ k u f1 f2, u < N → N - u ≤ k → k ≤ f1 → k ≤ f2 →
      microSubGAux parent m.children m.subSz B f1 u =
      microSubGAux parent m.children m.subSz B f2 u := by
    intro k
    induction k with
    | zero => intro u _ _ hu hle; omega
    | succ k ih =>
      intro u f1 f2 hu hle hf1 hf2
      cases f1 with
      | zero => omega
      | succ f1' =>
        cases f2 with
        | zero => omega
        | succ f2' =>
          simp only [microSubGAux]
          congr 1; congr 1
          apply List.map_congr_left
          intro c hc
          have hcp := ((hch u hu).2 c).mp hc
          have := hf.le hcp.1
          exact ih c f1' f2' hcp.1 (by omega) (by omega) (by omega)
  set f := microSubFAux m.children m.subSz B N
  set g := microSubGAux parent m.children m.subSz B N
  have hf_rec : ∀ u < N,
      f u = (if m.subSz.getD u 0 < B then 1 else 0) +
        ((m.children.getD u #[]).toList.map f).sum := by
    intro u hu
    cases hN : N with
    | zero => omega
    | succ N' =>
      have hlhs : f u = if m.subSz.getD u 0 < B then m.subSz.getD u 0
          else ((m.children.getD u #[]).toList.map (microSubFAux m.children m.subSz B N')).sum := by
        dsimp only [f]; rw [hN]; rfl
      rw [hlhs]
      have hmap_eq : (m.children.getD u #[]).toList.map (microSubFAux m.children m.subSz B N') =
          (m.children.getD u #[]).toList.map f := by
        apply List.map_congr_left
        intro c hc
        have hcp := ((hch u hu).2 c).mp hc
        have := hf.le hcp.1
        dsimp only [f]; rw [hN]
        exact hf_indep (N - c) c N' (N' + 1) hcp.1 le_rfl (by omega) (by omega)
      by_cases hlt : m.subSz.getD u 0 < B
      · simp only [hlt, ↓reduceIte]
        have hmap_sub :
            (m.children.getD u #[]).toList.map f =
            (m.children.getD u #[]).toList.map (fun c => m.subSz.getD c 0) := by
          apply List.map_congr_left
          intro c hc
          have hclt := hsub_ch_lt u hu c hc
          dsimp only [f]; rw [hN]
          simp only [microSubFAux, show m.subSz.getD c 0 < B by omega, ↓reduceIte]
        rw [hmap_sub]; exact hsub u hu
      · simp only [hlt, ↓reduceIte, Nat.zero_add, hmap_eq]
  have hg_rec : ∀ u < N,
      g u = (if isMicroRootAt parent m.subSz B u then m.subSz.getD u 0 else 0) +
        ((m.children.getD u #[]).toList.map g).sum := by
    intro u hu
    cases hN : N with
    | zero => omega
    | succ N' =>
      dsimp only [g]; rw [hN]; simp only [microSubGAux]
      congr 1; congr 1
      apply List.map_congr_left
      intro c hc
      have hcp := ((hch u hu).2 c).mp hc
      have := hf.le hcp.1
      exact hg_indep (N - c) c N' (N' + 1) hcp.1 le_rfl (by omega) (by omega)
  have hg_zero_micro : ∀ k u, u < N → N - u ≤ k → m.subSz.getD u 0 < B →
      ¬ isMicroRootAt parent m.subSz B u → g u = 0 := by
    intro k
    induction k with
    | zero => intro u hu hle; omega
    | succ k ih =>
      intro u hu hle hlt hnot
      rw [hg_rec u hu]
      simp only [hnot, ↓reduceIte, Nat.zero_add]
      have hall0 : ∀ x ∈ (m.children.getD u #[]).toList.map g, x = 0 := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        have hcp := ((hch u hu).2 c).mp hc
        have := hf.le hcp.1
        have hclt : m.subSz.getD c 0 < B := (hsub_ch_lt u hu c hc).trans hlt
        have hcnot : ¬ isMicroRootAt parent m.subSz B c := by
          rw [isMicroRootAt_iff, hcp.2.1]
          rintro ⟨_, h1 | h2⟩ <;> [exact hcp.2.2 h1.symm; omega]
        exact ih c hcp.1 (by omega) hclt hcnot
      have hsum0 : ∀ xs : List ℕ, (∀ x ∈ xs, x = 0) → xs.sum = 0 := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons a tl iht =>
          intro h; rw [List.sum_cons, h a (by simp), Nat.zero_add]
          exact iht (fun y hy => h y (by simp [hy]))
      exact hsum0 _ hall0
  have hg_eq_f : ∀ k u, u < N → N - u ≤ k →
      (B ≤ m.subSz.getD u 0 ∨ isMicroRootAt parent m.subSz B u) → g u = f u := by
    intro k
    induction k with
    | zero => intro u hu hle; omega
    | succ k ih =>
      intro u hu hle hor
      rcases hor with hmacro | hmr
      · have hnot_lt : ¬ m.subSz.getD u 0 < B := by omega
        have hnot_mr : ¬ isMicroRootAt parent m.subSz B u := by
          rw [isMicroRootAt_iff]; omega
        rw [hg_rec u hu, hf_rec u hu]
        simp only [hnot_mr, hnot_lt, ↓reduceIte, Nat.zero_add]
        congr 1
        apply List.map_congr_left
        intro c hc
        have hcp := ((hch u hu).2 c).mp hc
        have := hf.le hcp.1
        by_cases hcB : B ≤ m.subSz.getD c 0
        · exact ih c hcp.1 (by omega) (Or.inl hcB)
        · have hcmr : isMicroRootAt parent m.subSz B c := by
            rw [isMicroRootAt_iff, hcp.2.1]; exact ⟨by omega, Or.inr hmacro⟩
          exact ih c hcp.1 (by omega) (Or.inr hcmr)
      · have hlt : m.subSz.getD u 0 < B := (isMicroRootAt_iff parent m.subSz B u).mp hmr |>.1
        rw [hg_rec u hu]
        simp only [hmr, ↓reduceIte]
        have hch0 : ((m.children.getD u #[]).toList.map g).sum = 0 := by
          have hall0 : ∀ x ∈ (m.children.getD u #[]).toList.map g, x = 0 := by
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨c, hc, rfl⟩ := hx
            have hcp := ((hch u hu).2 c).mp hc
            have := hf.le hcp.1
            have hclt : m.subSz.getD c 0 < B := (hsub_ch_lt u hu c hc).trans hlt
            have hcnot : ¬ isMicroRootAt parent m.subSz B c := by
              rw [isMicroRootAt_iff, hcp.2.1]
              rintro ⟨_, h1 | h2⟩ <;> [exact hcp.2.2 h1.symm; omega]
            exact hg_zero_micro (N - c) c hcp.1 le_rfl hclt hcnot
          have hsum0 : ∀ xs : List ℕ, (∀ x ∈ xs, x = 0) → xs.sum = 0 := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons a tl iht =>
              intro h; rw [List.sum_cons, h a (by simp), Nat.zero_add]
              exact iht (fun y hy => h y (by simp [hy]))
          exact hsum0 _ hall0
        have hf_u : f u = m.subSz.getD u 0 := by
          cases hN : N with
          | zero => omega
          | succ N' =>
            dsimp only [f]; rw [hN]; simp only [microSubFAux, hlt, ↓reduceIte]
        rw [hch0, Nat.add_zero, hf_u]
  have hroots_eq :
      (((List.range N).filter (fun r => decide (parent.getD r 0 = r))).map g).sum =
      (((List.range N).filter (fun r => decide (parent.getD r 0 = r))).map f).sum := by
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hr
    by_cases hB : B ≤ m.subSz.getD r 0
    · exact hg_eq_f N r hr.1 (by omega) (Or.inl hB)
    · exact hg_eq_f N r hr.1 (by omega) (Or.inr ((isMicroRootAt_iff _ _ _ _).mpr
        ⟨by omega, Or.inl hr.2⟩))
  have h1 := roots_sum_eq_total hf hch
    (fun u => if isMicroRootAt parent m.subSz B u then m.subSz.getD u 0 else 0) g hg_rec
  have h2 := roots_sum_eq_total hf hch
    (fun u => if m.subSz.getD u 0 < B then 1 else 0) f hf_rec
  have hlhs : ((List.range N).map
      (fun u => if isMicroRootAt parent m.subSz B u then m.subSz.getD u 0 else 0)).sum =
      (((List.range N).filter (fun r => decide (isMicroRootAt parent m.subSz B r))).map
        (fun r => m.subSz.getD r 0)).sum := by
    have hgen : ∀ (xs : List ℕ) (p : ℕ → Bool) (val : ℕ → ℕ),
        (xs.map (fun u => if p u then val u else 0)).sum =
        ((xs.filter p).map val).sum := by
      intro xs p val
      induction xs with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons]
        cases p a <;> simp [ih]
    simpa [decide_eq_true_eq] using hgen (List.range N)
      (fun r => decide (isMicroRootAt parent m.subSz B r)) (fun r => m.subSz.getD r 0)
  have hrhs : ((List.range N).map (fun u => if m.subSz.getD u 0 < B then 1 else 0)).sum ≤ N := by
    have hgen : ∀ (xs : List ℕ) (p : ℕ → Bool),
        (xs.map (fun u => if p u then 1 else 0)).sum ≤ xs.length := by
      intro xs p
      induction xs with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        cases p a <;> simp <;> omega
    simpa [decide_eq_true_eq, List.length_range] using
      hgen (List.range N) (fun u => decide (m.subSz.getD u 0 < B))
  rw [← hlhs, ← h1, hroots_eq, h2]
  exact hrhs

/-- Main Pass-4 specification: `encodeMicroTrees` runs in $O(N)$ time and space and produces
valid $2B$-bit Dyck encodings whose decoded local `kthAnc` agrees with `kthAnc parent`. -/
theorem encodeMicroTrees_spec {parent : Array ℕ} {m : ForestMeta} {B : ℕ}
    (hf : IsTopoForest parent)
    (hdep : ∀ u < parent.size,
      m.depth.getD u 0 ≤ u ∧
      (parent.getD u 0 = u → m.depth.getD u 0 = 0 ∧ m.treeRoot.getD u 0 = u) ∧
      (parent.getD u 0 < u →
        m.depth.getD u 0 = m.depth.getD (parent.getD u 0) 0 + 1 ∧
        m.treeRoot.getD u 0 = m.treeRoot.getD (parent.getD u 0) 0))
    (hch : ∀ u < parent.size,
      (m.children.getD u #[]).toList.Pairwise (· < ·) ∧
      ∀ c, c ∈ (m.children.getD u #[]).toList ↔ c < parent.size ∧ parent.getD c 0 = u ∧ c ≠ u)
    (hsub : ∀ u < parent.size,
      m.subSz.getD u 0 =
        1 + ((m.children.getD u #[]).toList.map (fun c => m.subSz.getD c 0)).sum) :
    let mt := (encodeMicroTrees parent m B).ret
    let N := parent.size
    (encodeMicroTrees parent m B).time ≤ 18 * N + 4 ∧
    mt.microRoot.size = N ∧ mt.microLocalId.size = N ∧ mt.microCode.size = N ∧
    nestedArraySpace mt.microNodes ≤ 2 * N ∧
    ∀ v < N, m.subSz.getD v 0 < B →
      let r := mt.microRoot.getD v 0
      let loc := mt.microLocalId.getD v 0
      let code := mt.microCode.getD r 0
      let nodes := mt.microNodes.getD r #[]
      let par := (dyckRun B code 0 (2 * B) ([], 0, Array.replicate B 0)).2.2
      r < N ∧ isMicroRootAt parent m.subSz B r ∧
      code < 4 ^ B ∧ loc < B ∧
      m.depth.getD r 0 ≤ m.depth.getD v 0 ∧
      kthAnc parent (m.depth.getD v 0 - m.depth.getD r 0) v = r ∧
      ∀ k ≤ m.depth.getD v 0 - m.depth.getD r 0,
        k < B ∧ nodes.getD (kthAnc par k loc) 0 = kthAnc parent k v := by
  set N := parent.size
  have hsub_disj_ch : ∀ u < N, ∀ c1 c2,
      c1 ∈ (m.children.getD u #[]).toList → c2 ∈ (m.children.getD u #[]).toList →
      c1 ≠ c2 → ∀ w < N, (∃ t1, kthAnc parent t1 w = c1) → ¬ ∃ t2, kthAnc parent t2 w = c2 := by
    intro u hu c1 c2 hc1 hc2 hne w hw ⟨t1, ht1⟩ ⟨t2, ht2⟩
    have hc1p := ((hch u hu).2 c1).mp hc1
    have hc2p := ((hch u hu).2 c2).mp hc2
    have hlt_u : ∀ c, c < N → parent.getD c 0 = u → c ≠ u → ∀ k, 0 < k → kthAnc parent k c ≤ u := by
      intro c hc hpc _ k hk
      cases k with
      | zero => omega
      | succ k' => rw [kthAnc_succ, hpc]; exact kthAnc_le hf k' hu
    rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
    · have h1 : kthAnc parent (t2 - t1) c1 = c2 := by
        rw [← ht1, ← kthAnc_add, show t1 + (t2 - t1) = t2 by omega, ht2]
      have h2 := hlt_u c1 hc1p.1 hc1p.2.1 hc1p.2.2 (t2 - t1) (by omega)
      have := hf.le hc2p.1; omega
    · exact hne (ht1.symm.trans ht2)
    · have h1 : kthAnc parent (t1 - t2) c2 = c1 := by
        rw [← ht2, ← kthAnc_add, show t2 + (t1 - t2) = t1 by omega, ht1]
      have h2 := hlt_u c2 hc2p.1 hc2p.2.1 hc2p.2.2 (t1 - t2) (by omega)
      have := hf.le hc1p.1; omega
  have hsub_ne_self : ∀ u < N, ∀ c ∈ (m.children.getD u #[]).toList,
      ¬ ∃ t, kthAnc parent t u = c := by
    intro u hu c hc ⟨t, ht⟩
    have hcp := ((hch u hu).2 c).mp hc
    have h1 := kthAnc_le hf t hu
    have h2 := hf.le hcp.1; omega
  have hsub_ge1 : ∀ u < N, 1 ≤ m.subSz.getD u 0 := fun u hu => by have := hsub u hu; omega
  have hdfs : ∀ fuel r u (mRoot mLoc nodes : Array ℕ) (code step : ℕ),
      u < N → N - u ≤ fuel → mRoot.size = N → mLoc.size = N →
      nodes.size + m.subSz.getD u 0 ≤ B → code < 2 ^ step →
      let res := (encodeMicroDFS m.children r fuel u mRoot mLoc nodes code step).ret
      res.1.size = N ∧ res.2.1.size = N ∧
      res.2.2.1.size = nodes.size + m.subSz.getD u 0 ∧
      res.2.2.2.2 = step + 2 * m.subSz.getD u 0 ∧
      res.2.2.2.1 < 2 ^ (step + 2 * m.subSz.getD u 0) ∧
      (encodeMicroDFS m.children r fuel u mRoot mLoc nodes code step).time + 1 ≤
        6 * m.subSz.getD u 0 ∧
      (∀ t < step, Nat.testBit res.2.2.2.1 t = Nat.testBit code t) ∧
      (∀ i < nodes.size, res.2.2.1.getD i 0 = nodes.getD i 0) ∧
      (∀ w, (∀ t, kthAnc parent t w ≠ u) →
        res.1.getD w 0 = mRoot.getD w 0 ∧ res.2.1.getD w 0 = mLoc.getD w 0) ∧
      (res.1.getD u 0 = r ∧ res.2.1.getD u 0 = nodes.size ∧
        res.2.2.1.getD nodes.size 0 = u) ∧
      (∀ w < N, (∃ t, kthAnc parent t w = u) →
        res.1.getD w 0 = r ∧ nodes.size ≤ res.2.1.getD w 0 ∧
        res.2.1.getD w 0 < nodes.size + m.subSz.getD u 0 ∧
        res.2.2.1.getD (res.2.1.getD w 0) 0 = w) ∧
      (∀ (stk : List ℕ) (par : Array ℕ) (codeFull : ℕ),
        par.size = B →
        (∀ t, step ≤ t → t < step + 2 * m.subSz.getD u 0 →
          Nat.testBit codeFull t = Nat.testBit res.2.2.2.1 t) →
        let out := dyckRun B codeFull step (2 * m.subSz.getD u 0) (stk, nodes.size, par)
        out.1 = stk ∧ out.2.1 = nodes.size + m.subSz.getD u 0 ∧ out.2.2.size = B ∧
        (∀ j < nodes.size, out.2.2.getD j 0 = par.getD j 0) ∧
        out.2.2.getD nodes.size 0 = stk.headD nodes.size ∧
        (∀ w < N, w ≠ u → (∃ t, kthAnc parent t w = u) →
          out.2.2.getD (res.2.1.getD w 0) 0 = res.2.1.getD (parent.getD w 0) 0)) := by
    intro fuel
    induction fuel with
    | zero => intro _ u _ _ _ _ _ hu hle; omega
    | succ fuel ih =>
      intro r u mRoot mLoc nodes code step hu hfuel hmr_sz hml_sz hfit hcode
      unfold encodeMicroDFS
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
        arrSetT_ret, arrSetT_time, arrPushT_ret, arrPushT_time, arrGetT_ret, arrGetT_time,
        tick1_time, show (default : Array ℕ) = #[] from rfl]
      set lid := nodes.size
      set mRoot1 := mRoot.setIfInBounds u r
      set mLoc1 := mLoc.setIfInBounds u lid
      set nodes1 := nodes.push u
      set code1 := code + 2 ^ step
      set step1 := step + 1
      have hcode1_lt : code1 < 2 ^ step1 := by
        dsimp only [code1, step1]; rw [Nat.pow_succ, Nat.mul_two]; omega
      have hmr1_sz : mRoot1.size = N := by rw [Array.size_setIfInBounds, hmr_sz]
      have hml1_sz : mLoc1.size = N := by rw [Array.size_setIfInBounds, hml_sz]
      have hnd1_sz : nodes1.size = lid + 1 := by simp [nodes1, lid]
      set ch := m.children.getD u #[]
      have hsub_u : m.subSz.getD u 0 = 1 + (ch.toList.map (fun c => m.subSz.getD c 0)).sum :=
        hsub u hu
      have hloop : ∀ ci rem (mr ml nd : Array ℕ) (cd st : ℕ),
          ci + rem = ch.size → mr.size = N → ml.size = N →
          nd.size + ((ch.toList.drop ci).map (fun c => m.subSz.getD c 0)).sum ≤ B →
          cd < 2 ^ st →
          let res := (encodeMicroDFS.loopCh m.children r fuel ch ci rem mr ml nd cd st).ret
          let sumSz := ((ch.toList.drop ci).map (fun c => m.subSz.getD c 0)).sum
          res.1.size = N ∧ res.2.1.size = N ∧
          res.2.2.1.size = nd.size + sumSz ∧
          res.2.2.2.2 = st + 2 * sumSz ∧
          res.2.2.2.1 < 2 ^ (st + 2 * sumSz) ∧
          (encodeMicroDFS.loopCh m.children r fuel ch ci rem mr ml nd cd st).time ≤
            6 * sumSz ∧
          (∀ t < st, Nat.testBit res.2.2.2.1 t = Nat.testBit cd t) ∧
          (∀ i < nd.size, res.2.2.1.getD i 0 = nd.getD i 0) ∧
          (∀ w, (∀ c ∈ ch.toList.drop ci, ∀ t, kthAnc parent t w ≠ c) →
            res.1.getD w 0 = mr.getD w 0 ∧ res.2.1.getD w 0 = ml.getD w 0) ∧
          (∀ c ∈ ch.toList.drop ci, ∀ w < N, (∃ t, kthAnc parent t w = c) →
            res.1.getD w 0 = r ∧ nd.size ≤ res.2.1.getD w 0 ∧
            res.2.1.getD w 0 < nd.size + sumSz ∧
            res.2.2.1.getD (res.2.1.getD w 0) 0 = w) ∧
          (∀ (stk : List ℕ) (par : Array ℕ) (codeFull : ℕ),
            par.size = B →
            (∀ t, st ≤ t → t < st + 2 * sumSz →
              Nat.testBit codeFull t = Nat.testBit res.2.2.2.1 t) →
            let out := dyckRun B codeFull st (2 * sumSz) (stk, nd.size, par)
            out.1 = stk ∧ out.2.1 = nd.size + sumSz ∧ out.2.2.size = B ∧
            (∀ j < nd.size, out.2.2.getD j 0 = par.getD j 0) ∧
            (∀ c ∈ ch.toList.drop ci, ∀ w < N, (∃ t, kthAnc parent t w = c) →
              out.2.2.getD (res.2.1.getD w 0) 0 =
                if w = c then stk.headD (res.2.1.getD c 0)
                else res.2.1.getD (parent.getD w 0) 0)) := by
        intro ci rem
        induction rem generalizing ci with
        | zero =>
          intro mr ml nd cd st hcr hmr hml hft hcd
          simp only [encodeMicroDFS.loopCh, TimeM.ret_pure, TimeM.time_pure]
          have hdrop : ch.toList.drop ci = [] := List.drop_eq_nil_of_le (by simp; omega)
          rw [hdrop]
          simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.mul_zero, dyckRun_zero]
          refine ⟨hmr, hml, trivial, trivial, hcd, Nat.zero_le _, fun _ _ => trivial,
            fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩, fun _ hc => by simp at hc,
            fun stk par codeFull hpar _ =>
              ⟨trivial, trivial, hpar, fun _ _ => trivial, fun _ hc => by simp at hc⟩⟩
        | succ rem ihc =>
          intro mr ml nd cd st hcr hmr hml hft hcd
          unfold encodeMicroDFS.loopCh
          simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
            show (default : ℕ) = 0 from rfl]
          have hci_lt : ci < ch.size := by omega
          have hget_c : ch.getD ci 0 = ch[ci]'hci_lt := by simp [Array.getD, hci_lt]
          set c := ch.getD ci 0
          have hc_mem : c ∈ ch.toList := by rw [hget_c]; exact Array.getElem_mem_toList hci_lt
          obtain ⟨hcN, hpc, hne_cu⟩ := ((hch u hu).2 c).mp hc_mem
          have hc_gt_u : u < c := by have := hf.le hcN; omega
          have hdrop_eq : ch.toList.drop ci = c :: ch.toList.drop (ci + 1) := by
            rw [List.drop_eq_getElem_cons (by simp; omega)]; simp [c, hget_c]
          rw [hdrop_eq, List.map_cons, List.sum_cons] at hft ⊢
          set s1 := m.subSz.getD c 0
          set sRest := ((ch.toList.drop (ci + 1)).map (fun x => m.subSz.getD x 0)).sum
          have hcall := ih r c mr ml nd cd st hcN (by omega) hmr hml (by omega) hcd
          dsimp only at hcall
          set r1 := (encodeMicroDFS m.children r fuel c mr ml nd cd st).ret
          have hrest := ihc (ci + 1) r1.1 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2
            (by omega) hcall.1 hcall.2.1 (by rw [hcall.2.2.1]; omega)
            (by rw [hcall.2.2.2.1]; exact hcall.2.2.2.2.1)
          dsimp only at hrest
          set r2 := (encodeMicroDFS.loopCh m.children r fuel ch (ci + 1) rem
            r1.1 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2).ret
          have hnot_rest_c : ∀ w < N, (∃ t, kthAnc parent t w = c) →
              ∀ c' ∈ ch.toList.drop (ci + 1), ∀ t, kthAnc parent t w ≠ c' := by
            intro w hw hanc c' hc' t ht
            have hc'_mem : c' ∈ ch.toList := List.mem_of_mem_drop hc'
            have hpw := (hch u hu).1
            have hdrop_pw : (c :: ch.toList.drop (ci + 1)).Pairwise (· < ·) := by
              rw [← hdrop_eq]; exact hpw.drop
            have hlt := (List.pairwise_cons.mp hdrop_pw).1 c' hc'
            exact hsub_disj_ch u hu c c' hc_mem hc'_mem (by omega) w hw hanc ⟨t, ht⟩
          refine ⟨hrest.1, hrest.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hrest.2.2.1, hcall.2.2.1]; omega
          · rw [hrest.2.2.2.1, hcall.2.2.2.1]; omega
          · rw [show st + 2 * (s1 + sRest) = st + 2 * s1 + 2 * sRest by omega]
            have h1 := hrest.2.2.2.2.1; rw [hcall.2.2.2.1] at h1; exact h1
          · have ht1 := hcall.2.2.2.2.2.1; have ht2 := hrest.2.2.2.2.2.1
            have hmul : 6 * (s1 + sRest) = 6 * s1 + 6 * sRest := Nat.mul_add 6 s1 sRest
            change 1 + ((encodeMicroDFS m.children r fuel c mr ml nd cd st).time +
              (encodeMicroDFS.loopCh m.children r fuel ch (ci + 1) rem
                r1.1 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2).time) ≤ _
            omega
          · intro t ht
            have h1 := hrest.2.2.2.2.2.2.1 t (by rw [hcall.2.2.2.1]; omega)
            have h2 := hcall.2.2.2.2.2.2.1 t ht
            exact h1.trans h2
          · intro i hi
            have h1 := hrest.2.2.2.2.2.2.2.1 i (by rw [hcall.2.2.1]; omega)
            have h2 := hcall.2.2.2.2.2.2.2.1 i hi
            exact h1.trans h2
          · intro w hw
            have h1 := hrest.2.2.2.2.2.2.2.2.1 w (fun c' hc' => hw c' (by simp [hc']))
            have h2 := hcall.2.2.2.2.2.2.2.2.1 w (hw c (by simp))
            exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
          · intro c' hc' w hw hanc
            rcases List.mem_cons.mp hc' with rfl | hc'_tl
            · have hkeep := hrest.2.2.2.2.2.2.2.2.1 w (hnot_rest_c w hw hanc)
              have hc1 := hcall.2.2.2.2.2.2.2.2.2.2.1 w hw hanc
              refine ⟨hkeep.1.trans hc1.1, by rw [hkeep.2]; exact hc1.2.1,
                by rw [hkeep.2]; omega, ?_⟩
              rw [hkeep.2, hrest.2.2.2.2.2.2.2.1 _ (by rw [hcall.2.2.1]; exact hc1.2.2.1)]
              exact hc1.2.2.2
            · have h2 := hrest.2.2.2.2.2.2.2.2.2.1 c' hc'_tl w hw hanc
              rw [hcall.2.2.1] at h2
              exact ⟨h2.1, by omega, by omega, h2.2.2.2⟩
          · intro stk par codeFull hpar hbits
            rw [show 2 * (s1 + sRest) = 2 * s1 + 2 * sRest by omega, dyckRun_add]
            have hbits1 : ∀ t, st ≤ t → t < st + 2 * s1 →
                Nat.testBit codeFull t = Nat.testBit r1.2.2.2.1 t := by
              intro t ht1 ht2
              rw [hbits t ht1 (by omega)]
              exact hrest.2.2.2.2.2.2.1 t (by rw [hcall.2.2.2.1]; omega)
            have hd1 := hcall.2.2.2.2.2.2.2.2.2.2.2 stk par codeFull hpar hbits1
            set out1 := dyckRun B codeFull st (2 * s1) (stk, nd.size, par)
            have hout1_eq : out1 = (stk, nd.size + s1, out1.2.2) :=
              Prod.ext hd1.1 (Prod.ext hd1.2.1 rfl)
            rw [hout1_eq]
            have hbits2 : ∀ t, r1.2.2.2.2 ≤ t → t < r1.2.2.2.2 + 2 * sRest →
                Nat.testBit codeFull t = Nat.testBit r2.2.2.2.1 t := by
              intro t ht1 ht2
              rw [hcall.2.2.2.1] at ht1 ht2
              exact hbits t (by omega) (by omega)
            have hd2 := hrest.2.2.2.2.2.2.2.2.2.2 stk out1.2.2 codeFull hd1.2.2.1 hbits2
            rw [hcall.2.2.2.1, hcall.2.2.1] at hd2
            refine ⟨hd2.1, by rw [hd2.2.1]; omega, hd2.2.2.1, fun j hj => ?_, ?_⟩
            · rw [hd2.2.2.2.1 j (by omega), hd1.2.2.2.1 j hj]
            · intro c' hc' w hw hanc
              rcases List.mem_cons.mp hc' with rfl | hc'_tl
              · have hkeep := hrest.2.2.2.2.2.2.2.2.1 w (hnot_rest_c w hw hanc)
                have hc1 := hcall.2.2.2.2.2.2.2.2.2.2.1 w hw hanc
                rw [hkeep.2, hd2.2.2.2.1 (r1.2.1.getD w 0) hc1.2.2.1]
                by_cases hwc : w = c
                · subst hwc
                  have hlc : r1.2.1.getD c 0 = nd.size := hcall.2.2.2.2.2.2.2.2.2.1.2.1
                  have hkeepc := hrest.2.2.2.2.2.2.2.2.1 c (hnot_rest_c c hw hanc)
                  simp only [↓reduceIte, hkeepc.2, hlc]
                  exact hd1.2.2.2.2.1
                · simp only [hwc, ↓reduceIte]
                  have hp_anc : ∃ t, kthAnc parent t (parent.getD w 0) = c := by
                    obtain ⟨t, ht⟩ := hanc
                    cases t with
                    | zero => rw [kthAnc_zero] at ht; exact absurd ht hwc
                    | succ t' => exact ⟨t', by rwa [kthAnc_succ] at ht⟩
                  have hkeep_p := hrest.2.2.2.2.2.2.2.2.1 (parent.getD w 0)
                    (hnot_rest_c (parent.getD w 0) (by have := hf.le hw; omega) hp_anc)
                  rw [hkeep_p.2]
                  exact hd1.2.2.2.2.2 w hw hwc hanc
              · exact hd2.2.2.2.2 c' hc'_tl w hw hanc
      have hres := hloop 0 ch.size mRoot1 mLoc1 nodes1 code1 step1 (by omega) hmr1_sz hml1_sz
        (by rw [hnd1_sz, List.drop_zero]; omega) hcode1_lt
      dsimp only at hres
      rw [List.drop_zero, hnd1_sz] at hres
      set res2 := (encodeMicroDFS.loopCh m.children r fuel ch 0 ch.size
        mRoot1 mLoc1 nodes1 code1 step1).ret
      have hch_len_le : ch.size ≤ (ch.toList.map (fun c => m.subSz.getD c 0)).sum := by
        have hgen : ∀ xs : List ℕ, (∀ c ∈ xs, 1 ≤ m.subSz.getD c 0) →
            xs.length ≤ (xs.map (fun c => m.subSz.getD c 0)).sum := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons c tl iht =>
            intro hall; simp only [List.length_cons, List.map_cons, List.sum_cons]
            have h1 := hall c (by simp); have h2 := iht (fun x hx => hall x (by simp [hx])); omega
        simpa [Array.length_toList] using hgen ch.toList (fun c hc =>
          hsub_ge1 c (((hch u hu).2 c).mp hc).1)
      have hnot_u_in_ch : ∀ c ∈ ch.toList, ∀ t, kthAnc parent t u ≠ c :=
        fun c hc t ht => hsub_ne_self u hu c hc ⟨t, ht⟩
      have hkeep_u := hres.2.2.2.2.2.2.2.2.1 u hnot_u_in_ch
      have hget_u_mr : mRoot1.getD u 0 = r := array_getD_setIfInBounds_eq mRoot u r (by omega)
      have hget_u_ml : mLoc1.getD u 0 = lid := array_getD_setIfInBounds_eq mLoc u lid (by omega)
      have hget_u_nd : nodes1.getD lid 0 = u := by simp [nodes1, lid, Array.getD, Array.size_push]
      refine ⟨hres.1, hres.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hres.2.2.1]; omega
      · rw [hres.2.2.2.1]; dsimp only [step1]; omega
      · have hlt := hres.2.2.2.2.1
        have hpow_le : 2 ^ (step1 + 2 * (ch.toList.map (fun c => m.subSz.getD c 0)).sum) ≤
            2 ^ (step + 2 * m.subSz.getD u 0) :=
          Nat.pow_le_pow_right (by omega) (by dsimp only [step1]; omega)
        exact Nat.lt_of_lt_of_le hlt hpow_le
      · have ht := hres.2.2.2.2.2.1
        have hmul : 6 * m.subSz.getD u 0 =
            6 + 6 * (ch.toList.map (fun c => m.subSz.getD c 0)).sum := by
          rw [hsub_u, Nat.mul_add, Nat.mul_one]
        omega
      · intro t ht
        have h1 := hres.2.2.2.2.2.2.1 t (by dsimp only [step1]; omega)
        rw [h1, testBit_add_pow_two_of_lt hcode]
        simp [show t ≠ step by omega]
      · intro i hi
        have h1 := hres.2.2.2.2.2.2.2.1 i (by omega)
        rw [h1]
        have hi' : i < nodes.size := hi
        dsimp only [nodes1]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
          Option.getD_some, Array.getElem_push_lt hi', Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hi', Option.getD_some]
      · intro w hw
        have hnot_ch : ∀ c ∈ ch.toList, ∀ t, kthAnc parent t w ≠ c := by
          intro c hc t ht
          have hcp := ((hch u hu).2 c).mp hc
          exact hw (t + 1) (by rw [kthAnc_succ_right, ht, hcp.2.1])
        have h1 := hres.2.2.2.2.2.2.2.2.1 w hnot_ch
        have hwu : w ≠ u := fun h => hw 0 (by rw [kthAnc_zero, h])
        exact ⟨h1.1.trans (array_getD_setIfInBounds_ne mRoot u w r hwu),
          h1.2.trans (array_getD_setIfInBounds_ne mLoc u w lid hwu)⟩
      · refine ⟨hkeep_u.1.trans hget_u_mr, hkeep_u.2.trans hget_u_ml, ?_⟩
        rw [hres.2.2.2.2.2.2.2.1 lid (by omega), hget_u_nd]
      · intro w hw ⟨t, ht⟩
        by_cases hwu : w = u
        · subst hwu
          refine ⟨hkeep_u.1.trans hget_u_mr, by rw [hkeep_u.2, hget_u_ml],
            by rw [hkeep_u.2, hget_u_ml]; omega, ?_⟩
          rw [hkeep_u.2, hget_u_ml, hres.2.2.2.2.2.2.2.1 lid (by omega), hget_u_nd]
        · have hex_min : ∃ t0, 0 < t0 ∧ kthAnc parent t0 w = u ∧ kthAnc parent (t0 - 1) w ≠ u := by
            have haux : ∀ k, kthAnc parent k w = u →
                ∃ t0, 0 < t0 ∧ kthAnc parent t0 w = u ∧ kthAnc parent (t0 - 1) w ≠ u := by
              intro k; induction k with
              | zero => intro h0; rw [kthAnc_zero] at h0; exact absurd h0 hwu
              | succ k' ihk =>
                intro hk
                by_cases hk' : kthAnc parent k' w = u
                · exact ihk hk'
                · exact ⟨k' + 1, by omega, hk, hk'⟩
            exact haux t ht
          obtain ⟨t0, ht0_pos, ht0_eq, ht0_ne⟩ := hex_min
          set c := kthAnc parent (t0 - 1) w
          have hcN : c < N := kthAnc_lt hf (t0 - 1) hw
          have hpc : parent.getD c 0 = u := by
            rw [show t0 = (t0 - 1) + 1 by omega, kthAnc_succ_right] at ht0_eq; exact ht0_eq
          have hc_mem : c ∈ ch.toList := ((hch u hu).2 c).mpr ⟨hcN, hpc, ht0_ne⟩
          have h2 := hres.2.2.2.2.2.2.2.2.2.1 c hc_mem w hw ⟨t0 - 1, rfl⟩
          exact ⟨h2.1, Nat.le_trans (Nat.le_succ _) h2.2.1,
            Nat.lt_of_lt_of_le h2.2.2.1 (by omega), h2.2.2.2⟩
      · intro stk par codeFull hpar hbits
        set sumCh := (ch.toList.map (fun c => m.subSz.getD c 0)).sum
        rw [show 2 * m.subSz.getD u 0 = 1 + (2 * sumCh + 1) by omega, dyckRun_add,
          show 2 * sumCh + 1 = 2 * sumCh + 1 from rfl, dyckRun_add]
        have hbit_enter : Nat.testBit codeFull step = true := by
          rw [hbits step le_rfl (by omega),
            hres.2.2.2.2.2.2.1 step (by dsimp only [step1]; omega),
            testBit_add_pow_two_of_lt hcode]
          simp
        have hstep_enter : dyckRun B codeFull step 1 (stk, lid, par) =
            (lid :: stk, lid + 1, par.setIfInBounds lid (stk.headD lid)) := by
          rw [dyckRun_succ, dyckRun_zero, dyckStep_true_lt hbit_enter (by omega)]
        rw [hstep_enter]
        have hbits_mid : ∀ t, step1 ≤ t → t < step1 + 2 * sumCh →
            Nat.testBit codeFull t = Nat.testBit res2.2.2.2.1 t := by
          intro t ht1 ht2; exact hbits t (by dsimp only [step1] at ht1; omega)
            (by dsimp only [step1] at ht2; omega)
        have hpar1_sz : (par.setIfInBounds lid (stk.headD lid)).size = B := by
          rw [Array.size_setIfInBounds, hpar]
        have hmid := hres.2.2.2.2.2.2.2.2.2.2 (lid :: stk)
          (par.setIfInBounds lid (stk.headD lid)) codeFull hpar1_sz hbits_mid
        set outMid := dyckRun B codeFull step1 (2 * sumCh)
          (lid :: stk, lid + 1, par.setIfInBounds lid (stk.headD lid))
        have houtMid_eq : outMid = (lid :: stk, lid + 1 + sumCh, outMid.2.2) :=
          Prod.ext hmid.1 (Prod.ext hmid.2.1 rfl)
        have hstep_exit_pos : step + 1 + 2 * sumCh = step1 + 2 * sumCh := rfl
        have hbit_exit : Nat.testBit codeFull (step1 + 2 * sumCh) = false := by
          rw [hbits (step1 + 2 * sumCh) (by dsimp only [step1]; omega)
            (by dsimp only [step1]; omega)]
          exact Nat.testBit_lt_two_pow hres.2.2.2.2.1
        change (let out := dyckRun B codeFull (step1 + 2 * sumCh) 1 outMid; _)
        rw [houtMid_eq, dyckRun_succ, dyckRun_zero]
        have hdyck_exit : dyckStep B codeFull (step1 + 2 * sumCh)
            (lid :: stk, lid + 1 + sumCh, outMid.2.2) =
            (stk, lid + 1 + sumCh, outMid.2.2) := by
          rw [dyckStep_false hbit_exit]; rfl
        rw [hdyck_exit]
        refine ⟨rfl, by dsimp only [lid, sumCh]; omega, hmid.2.2.1, fun j hj => ?_, ?_, ?_⟩
        · rw [hmid.2.2.2.1 j (by omega)]
          exact array_getD_setIfInBounds_ne par lid j _ (by omega)
        · rw [hmid.2.2.2.1 lid (by omega)]
          exact array_getD_setIfInBounds_eq par lid _ (by omega)
        · intro w hw hwu ⟨t, ht⟩
          have hex_min : ∃ t0, 0 < t0 ∧ kthAnc parent t0 w = u ∧ kthAnc parent (t0 - 1) w ≠ u := by
            have haux : ∀ k, kthAnc parent k w = u →
                ∃ t0, 0 < t0 ∧ kthAnc parent t0 w = u ∧ kthAnc parent (t0 - 1) w ≠ u := by
              intro k; induction k with
              | zero => intro h0; rw [kthAnc_zero] at h0; exact absurd h0 hwu
              | succ k' ihk =>
                intro hk
                by_cases hk' : kthAnc parent k' w = u
                · exact ihk hk'
                · exact ⟨k' + 1, by omega, hk, hk'⟩
            exact haux t ht
          obtain ⟨t0, ht0_pos, ht0_eq, ht0_ne⟩ := hex_min
          set c := kthAnc parent (t0 - 1) w
          have hcN : c < N := kthAnc_lt hf (t0 - 1) hw
          have hpc : parent.getD c 0 = u := by
            rw [show t0 = (t0 - 1) + 1 by omega, kthAnc_succ_right] at ht0_eq; exact ht0_eq
          have hc_mem : c ∈ ch.toList := ((hch u hu).2 c).mpr ⟨hcN, hpc, ht0_ne⟩
          have h2 := hmid.2.2.2.2 c hc_mem w hw ⟨t0 - 1, rfl⟩
          by_cases hwc : w = c
          · simp only [hwc, ↓reduceIte, List.headD_cons] at h2
            rw [hwc, h2, hpc, hkeep_u.2, hget_u_ml]
          · simp only [hwc, ↓reduceIte] at h2
            exact h2
  -- Helper: unique micro-root for every micro vertex `v < N` (`subSz[v] < B`)
  have hex_mroot : ∀ v < N, m.subSz.getD v 0 < B →
      ∃ r < N, isMicroRootAt parent m.subSz B r ∧
        m.depth.getD r 0 ≤ m.depth.getD v 0 ∧
        kthAnc parent (m.depth.getD v 0 - m.depth.getD r 0) v = r ∧
        ∀ r' < N, isMicroRootAt parent m.subSz B r' → (∃ t, kthAnc parent t v = r') → r' = r := by
    have hmicro_anc : ∀ v < N, m.subSz.getD v 0 < B →
        ∃ r < N, isMicroRootAt parent m.subSz B r ∧
          m.depth.getD r 0 ≤ m.depth.getD v 0 ∧
          kthAnc parent (m.depth.getD v 0 - m.depth.getD r 0) v = r := by
      intro v
      induction v using Nat.strong_induction_on with
      | _ v ih =>
        intro hv hvB
        have hp_le := hf.le hv
        by_cases hmr : parent.getD v 0 = v ∨ B ≤ m.subSz.getD (parent.getD v 0) 0
        · exact ⟨v, hv, (isMicroRootAt_iff _ _ _ _).mpr ⟨hvB, hmr⟩, le_rfl,
            by simp [kthAnc_zero]⟩
        · obtain ⟨hne_v, hltB'⟩ := not_or.mp hmr
          have hltB : m.subSz.getD (parent.getD v 0) 0 < B := Nat.lt_of_not_ge hltB'
          obtain ⟨r, hrN, hrmr, hrdep, hranc⟩ := ih (parent.getD v 0) (by omega) (by omega) hltB
          have hdv : m.depth.getD v 0 = m.depth.getD (parent.getD v 0) 0 + 1 :=
            ((hdep v hv).2.2 (by omega)).1
          refine ⟨r, hrN, hrmr, by omega, ?_⟩
          rw [show m.depth.getD v 0 - m.depth.getD r 0 =
            (m.depth.getD (parent.getD v 0) 0 - m.depth.getD r 0) + 1 by omega, kthAnc_succ]
          exact hranc
    intro v hv hvB
    obtain ⟨r, hrN, hrmr, hrdep, hranc⟩ := hmicro_anc v hv hvB
    refine ⟨r, hrN, hrmr, hrdep, hranc, fun r' hr'N hr'mr ⟨t, ht⟩ => ?_⟩
    have hanc_sub : ∀ k w, w < N → m.subSz.getD w 0 ≤ m.subSz.getD (kthAnc parent k w) 0 := by
      intro k; induction k with
      | zero => intro w _; simp [kthAnc_zero]
      | succ k ihk =>
        intro w hw
        have hku := kthAnc_lt hf k hw
        have hp := hf.le hku
        rw [kthAnc_succ_right]
        by_cases hrt : parent.getD (kthAnc parent k w) 0 = kthAnc parent k w
        · rw [hrt]; exact ihk w hw
        · have hmem : kthAnc parent k w ∈
              (m.children.getD (parent.getD (kthAnc parent k w) 0) #[]).toList :=
            ((hch _ (by omega)).2 _).mpr ⟨hku, rfl, Ne.symm hrt⟩
          have hle_s : m.subSz.getD (kthAnc parent k w) 0 ≤
              ((m.children.getD (parent.getD (kthAnc parent k w) 0) #[]).toList.map
                (fun c => m.subSz.getD c 0)).sum := by
            have hgen : ∀ xs : List ℕ, ∀ a ∈ xs, a ≤ xs.sum := by
              intro xs; induction xs with
              | nil => intro _ h; simp at h
              | cons x tl iht =>
                intro a ha; rw [List.sum_cons]
                rcases List.mem_cons.mp ha with rfl | htl
                · omega
                · have := iht a htl; omega
            exact hgen _ _ (List.mem_map_of_mem (f := fun c => m.subSz.getD c 0) hmem)
          have := hsub (parent.getD (kthAnc parent k w) 0) (by omega); have := ihk w hw; omega
    have hno_prop_anc : ∀ r1 r2, r1 < N → r2 < N →
        isMicroRootAt parent m.subSz B r1 → isMicroRootAt parent m.subSz B r2 →
        ∀ k, 0 < k → kthAnc parent k r1 = r2 → r1 = r2 := by
      intro r1 r2 hr1 hr2 h1 h2 k hk heq
      rw [isMicroRootAt_iff] at h1 h2
      rcases h1.2 with hrt1 | hmac1
      · rw [kthAnc_of_root hrt1] at heq; exact heq
      · cases k with
        | zero => omega
        | succ k' =>
          rw [kthAnc_succ] at heq
          have hle := hanc_sub k' (parent.getD r1 0) (by have := hf.le hr1; omega)
          rw [heq] at hle; omega
    set dr := m.depth.getD v 0 - m.depth.getD r 0
    rcases lt_trichotomy t dr with hlt | heq_t | hgt
    · have h1 : kthAnc parent (dr - t) r' = r := by
        rw [← ht, ← kthAnc_add, show t + (dr - t) = dr by omega, hranc]
      exact hno_prop_anc r' r hr'N hrN hr'mr hrmr _ (by omega) h1
    · rw [← ht, heq_t, hranc]
    · have h1 : kthAnc parent (t - dr) r = r' := by
        rw [← hranc, ← kthAnc_add, show dr + (t - dr) = t by omega, ht]
      exact (hno_prop_anc r r' hrN hr'N hrmr hr'mr _ (by omega) h1).symm
  -- Fold `encodeAllMicroAux` over `r = 0 .. N - 1`
  have hall : ∀ fuel r (mRoot mLoc mCode : Array ℕ) (mNodes : Array (Array ℕ)),
      r + fuel = N → mRoot.size = N → mLoc.size = N → mCode.size = N → mNodes.size = N →
      let res := (encodeAllMicroAux parent m.children m.subSz B r fuel
        mRoot mLoc mCode mNodes).ret
      let remSum := (((List.range N).filter (fun u =>
        decide (r ≤ u ∧ isMicroRootAt parent m.subSz B u))).map (fun u => m.subSz.getD u 0)).sum
      res.microRoot.size = N ∧ res.microLocalId.size = N ∧ res.microCode.size = N ∧
      (encodeAllMicroAux parent m.children m.subSz B r fuel mRoot mLoc mCode mNodes).time ≤
        5 * fuel + 8 * remSum ∧
      nestedArraySpace res.microNodes ≤ nestedArraySpace mNodes + remSum ∧
      (∀ u < N, u < r → res.microCode.getD u 0 = mCode.getD u 0 ∧
        res.microNodes.getD u #[] = mNodes.getD u #[]) ∧
      (∀ w < N, (∀ u < N, r ≤ u → isMicroRootAt parent m.subSz B u →
          ∀ t, kthAnc parent t w ≠ u) →
        res.microRoot.getD w 0 = mRoot.getD w 0 ∧ res.microLocalId.getD w 0 = mLoc.getD w 0) ∧
      (∀ u < N, r ≤ u → isMicroRootAt parent m.subSz B u →
        let code := res.microCode.getD u 0
        let nodes := res.microNodes.getD u #[]
        let par := (dyckRun B code 0 (2 * B) ([], 0, Array.replicate B 0)).2.2
        code < 4 ^ B ∧
        ∀ w < N, (∃ t, kthAnc parent t w = u) →
          res.microRoot.getD w 0 = u ∧ res.microLocalId.getD w 0 < B ∧
          nodes.getD (res.microLocalId.getD w 0) 0 = w ∧
          (w ≠ u → par.getD (res.microLocalId.getD w 0) 0 =
            res.microLocalId.getD (parent.getD w 0) 0)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro r mRoot mLoc mCode mNodes hrf hmr hml hmc hmn
      have hrN : r = N := by omega
      subst hrN
      simp only [encodeAllMicroAux, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨hmr, hml, hmc, Nat.zero_le _, by omega, fun _ _ _ => ⟨trivial, trivial⟩,
        fun _ _ _ => ⟨trivial, trivial⟩, fun _ hu hge => by omega⟩
    | succ fuel ih =>
      intro r mRoot mLoc mCode mNodes hrf hmr hml hmc hmn
      unfold encodeAllMicroAux
      simp only [TimeM.ret_bind, TimeM.time_bind, arrGetT_ret, arrGetT_time,
        show (default : ℕ) = 0 from rfl]
      have hr_lt : r < N := by omega
      have hflt_split :
          (List.range N).filter (fun u => decide (r ≤ u ∧ isMicroRootAt parent m.subSz B u)) =
          (if isMicroRootAt parent m.subSz B r then [r] else []) ++
          (List.range N).filter (fun u =>
            decide (r + 1 ≤ u ∧ isMicroRootAt parent m.subSz B u)) := by
        have h1 : ∀ k (xs : List ℕ),
            xs.filter (fun u => decide (k ≤ u ∧ isMicroRootAt parent m.subSz B u)) =
            (xs.filter (fun u => decide (k ≤ u))).filter
              (fun u => decide (isMicroRootAt parent m.subSz B u)) := by
          intro k xs; induction xs with
          | nil => simp
          | cons a tl iht =>
            simp only [List.filter_cons]
            by_cases h1 : k ≤ a <;> by_cases h2 : isMicroRootAt parent m.subSz B a <;>
              simp only [h1, h2, decide_true, decide_false, and_true, and_false,
                Bool.false_eq_true, ↓reduceIte, List.filter_cons, iht]
        rw [h1 r, h1 (r + 1),
          list_filter_ge_of_pairwise_mem' List.pairwise_lt_range (List.mem_range.mpr hr_lt),
          List.filter_cons]
        by_cases hmr_r : isMicroRootAt parent m.subSz B r <;>
          simp only [hmr_r, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.singleton_append, List.nil_append]
      by_cases hmr_cond : m.subSz.getD r 0 < B ∧
          (parent.getD r 0 = r ∨ B ≤ m.subSz.getD (parent.getD r 0) 0)
      · have hmr_r : isMicroRootAt parent m.subSz B r := (isMicroRootAt_iff _ _ _ _).mpr hmr_cond
        simp only [hmr_cond, and_self, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          arrSetT_ret, arrSetT_time]
        rw [hflt_split]
        simp only [hmr_r, ↓reduceIte, List.singleton_append, List.map_cons, List.sum_cons]
        have hcall := hdfs N r r mRoot mLoc #[] 0 0 hr_lt (by omega) hmr hml
          (by rw [Array.size_empty, Nat.zero_add]; exact hmr_cond.1.le) (by simp)
        dsimp only at hcall
        simp only [Array.size_empty, Nat.zero_add] at hcall
        set r1 := (encodeMicroDFS m.children r N r mRoot mLoc #[] 0 0).ret
        set mCode1 := mCode.setIfInBounds r r1.2.2.2.1
        set mNodes1 := mNodes.setIfInBounds r r1.2.2.1
        have hrest := ih (r + 1) r1.1 r1.2.1 mCode1 mNodes1 (by omega) hcall.1 hcall.2.1
          (by rw [Array.size_setIfInBounds, hmc]) (by rw [Array.size_setIfInBounds, hmn])
        dsimp only at hrest
        have hcode_lt4 : r1.2.2.2.1 < 4 ^ B := by
          have h1 := hcall.2.2.2.2.1
          have h2 : 2 ^ (2 * m.subSz.getD r 0) ≤ 2 ^ (2 * B) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h4 : 4 ^ B = 2 ^ (2 * B) := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
          omega
        refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
        · have ht1 := hcall.2.2.2.2.2.1; have ht2 := hrest.2.2.2.1
          change 1 + (1 + (1 + ((encodeMicroDFS m.children r N r mRoot mLoc #[] 0 0).time +
            (1 + (1 + (encodeAllMicroAux parent m.children m.subSz B (r + 1) fuel
              r1.1 r1.2.1 mCode1 mNodes1).time))))) ≤ _
          omega
        · have hs1 := hrest.2.2.2.2.1
          have hs2 := nestedArraySpace_set_le' mNodes r r1.2.2.1
          rw [hcall.2.2.1] at hs2
          change nestedArraySpace (encodeAllMicroAux parent m.children m.subSz B (r + 1) fuel
            r1.1 r1.2.1 mCode1 mNodes1).ret.microNodes ≤ _
          exact hs1.trans (Nat.add_le_add_right hs2 _ |>.trans (by omega))
        · intro u hu hur
          obtain ⟨hc1, hn1⟩ := hrest.2.2.2.2.2.1 u hu (by omega)
          exact ⟨hc1.trans (array_getD_setIfInBounds_ne mCode r u _ (by omega)),
            hn1.trans (array_getD_setIfInBounds_ne mNodes r u _ (by omega))⟩
        · intro w hw hall_w
          have h1 := hrest.2.2.2.2.2.2.1 w hw (fun u hu hur => hall_w u hu (by omega))
          have h2 := hcall.2.2.2.2.2.2.2.2.1 w (hall_w r hr_lt le_rfl hmr_r)
          exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        · intro u hu hur humr
          by_cases hur_eq : u = r
          · subst u
            obtain ⟨hc1, hn1⟩ := hrest.2.2.2.2.2.1 r hr_lt (by omega)
            have hc_eq : mCode1.getD r 0 = r1.2.2.2.1 :=
              array_getD_setIfInBounds_eq mCode r _ (by omega)
            have hn_eq : mNodes1.getD r #[] = r1.2.2.1 :=
              array_getD_setIfInBounds_eq mNodes r _ (by omega)
            rw [hc1, hn1, hc_eq, hn_eq]
            refine ⟨hcode_lt4, fun w hw hanc => ?_⟩
            have hnot_gt : ∀ u' < N, r + 1 ≤ u' → isMicroRootAt parent m.subSz B u' →
                ∀ t, kthAnc parent t w ≠ u' := by
              intro u' hu' hge' hu'mr t ht
              have hwB : m.subSz.getD w 0 < B := by
                have hanc_le : ∀ k x, x < N →
                    m.subSz.getD x 0 ≤ m.subSz.getD (kthAnc parent k x) 0 := by
                  intro k; induction k with
                  | zero => intro x _; simp [kthAnc_zero]
                  | succ k ihk =>
                    intro x hx
                    have hkx := kthAnc_lt hf k hx
                    have hp := hf.le hkx
                    rw [kthAnc_succ_right]
                    by_cases hrt : parent.getD (kthAnc parent k x) 0 = kthAnc parent k x
                    · rw [hrt]; exact ihk x hx
                    · have hmem : kthAnc parent k x ∈
                          (m.children.getD (parent.getD (kthAnc parent k x) 0) #[]).toList :=
                        ((hch _ (by omega)).2 _).mpr ⟨hkx, rfl, Ne.symm hrt⟩
                      have hle_s : m.subSz.getD (kthAnc parent k x) 0 ≤
                          ((m.children.getD (parent.getD (kthAnc parent k x) 0) #[]).toList.map
                            (fun c => m.subSz.getD c 0)).sum := by
                        have hgen : ∀ xs : List ℕ, ∀ a ∈ xs, a ≤ xs.sum := by
                          intro xs; induction xs with
                          | nil => intro _ h; simp at h
                          | cons a' tl iht =>
                            intro a ha; rw [List.sum_cons]
                            rcases List.mem_cons.mp ha with rfl | htl
                            · omega
                            · have := iht a htl; omega
                        exact hgen _ _ (List.mem_map_of_mem (f := fun c => m.subSz.getD c 0) hmem)
                      have := hsub (parent.getD (kthAnc parent k x) 0) (by omega)
                      have := ihk x hx; omega
                obtain ⟨t1, ht1⟩ := hanc
                have := hanc_le t1 w hw; rw [ht1] at this; omega
              obtain ⟨r0, _, _, _, _, huniq⟩ := hex_mroot w hw hwB
              have hr_eq := huniq r hr_lt hmr_r hanc
              have hu'_eq := huniq u' hu' hu'mr ⟨t, ht⟩
              omega
            have hkeep := hrest.2.2.2.2.2.2.1 w hw hnot_gt
            have hcw := hcall.2.2.2.2.2.2.2.2.2.2.1 w hw hanc
            refine ⟨hkeep.1.trans hcw.1, by rw [hkeep.2]; omega,
              by rw [hkeep.2]; exact hcw.2.2.2, fun hwr => ?_⟩
            have hp_anc : ∃ t, kthAnc parent t (parent.getD w 0) = r := by
              obtain ⟨t, ht⟩ := hanc
              cases t with
              | zero => rw [kthAnc_zero] at ht; exact absurd ht hwr
              | succ t' => exact ⟨t', by rwa [kthAnc_succ] at ht⟩
            have hkeep_p := hrest.2.2.2.2.2.2.1 (parent.getD w 0) (by have := hf.le hw; omega)
              (fun u' hu' hge' hu'mr t ht => hnot_gt u' hu' hge' hu'mr (t + 1)
                (by rw [kthAnc_succ]; exact ht))
            rw [hkeep.2, hkeep_p.2]
            -- Split `dyckRun B r1.2.2.2.1 0 (2 * B)` into `2 * subSz[r]` + rest!
            have hdyck_split :
                dyckRun B r1.2.2.2.1 0 (2 * B) ([], 0, Array.replicate B 0) =
                dyckRun B r1.2.2.2.1 0 (2 * m.subSz.getD r 0) ([], 0, Array.replicate B 0) := by
              rw [show 2 * B = 2 * m.subSz.getD r 0 + (2 * B - 2 * m.subSz.getD r 0) by omega,
                dyckRun_add, Nat.zero_add]
              have hd1 := hcall.2.2.2.2.2.2.2.2.2.2.2 [] (Array.replicate B 0) r1.2.2.2.1
                Array.size_replicate (fun _ _ _ => rfl)
              set out1 := dyckRun B r1.2.2.2.1 0 (2 * m.subSz.getD r 0)
                ([], 0, Array.replicate B 0)
              have hout1 : out1 = ([], m.subSz.getD r 0, out1.2.2) :=
                Prod.ext hd1.1 (Prod.ext hd1.2.1 rfl)
              rw [hout1]
              exact dyckRun_zeros_empty (fun t ht1 _ => Nat.testBit_lt_two_pow
                (Nat.lt_of_lt_of_le hcall.2.2.2.2.1 (Nat.pow_le_pow_right (by omega) ht1)))
            rw [hdyck_split]
            have hd1 := hcall.2.2.2.2.2.2.2.2.2.2.2 [] (Array.replicate B 0) r1.2.2.2.1
              Array.size_replicate (fun _ _ _ => rfl)
            exact hd1.2.2.2.2.2 w hw hwr hanc
          · exact hrest.2.2.2.2.2.2.2 u hu (by omega) humr
      · have hnot_mr : ¬ isMicroRootAt parent m.subSz B r := by
          rw [isMicroRootAt_iff]; exact hmr_cond
        simp only [hmr_cond, ↓reduceIte]
        rw [hflt_split]
        simp only [hnot_mr, ↓reduceIte, List.nil_append]
        have hrest := ih (r + 1) mRoot mLoc mCode mNodes (by omega) hmr hml hmc hmn
        dsimp only at hrest
        exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, by omega, hrest.2.2.2.2.1,
          fun u hu hur => hrest.2.2.2.2.2.1 u hu (by omega),
          fun w hw hall_w => hrest.2.2.2.2.2.2.1 w hw (fun u hu hur => hall_w u hu (by omega)),
          fun u hu hur humr => hrest.2.2.2.2.2.2.2 u hu (by
            by_contra hlt
            have heq : u = r := by omega
            subst heq; exact hnot_mr humr) humr⟩
  unfold encodeMicroTrees
  simp only [TimeM.ret_bind, TimeM.time_bind, arrMkT_ret, arrMkT_time]
  have hmain := hall N 0 (Array.replicate N 0) (Array.replicate N 0) (Array.replicate N 0)
    (Array.replicate N #[]) (by omega) Array.size_replicate Array.size_replicate
    Array.size_replicate Array.size_replicate
  dsimp only at hmain
  have hflt0 : (List.range N).filter (fun u => decide (0 ≤ u ∧ isMicroRootAt parent m.subSz B u)) =
      (List.range N).filter (fun u => decide (isMicroRootAt parent m.subSz B u)) := by
    apply List.filter_congr; intro u _; simp
  rw [hflt0, nestedArraySpace_replicate_empty] at hmain
  have hsum_le := sum_microRoot_subSz_le (B := B) hf hch hsub
  dsimp only [N] at hmain hsum_le
  refine ⟨by omega, hmain.1, hmain.2.1, hmain.2.2.1, by omega, fun v hv hvB => ?_⟩
  obtain ⟨r, hrN, hrmr, hrdep, hranc, _⟩ := hex_mroot v hv hvB
  have hmr_spec := hmain.2.2.2.2.2.2.2 r hrN (Nat.zero_le _) hrmr
  have hv_spec := hmr_spec.2 v hv ⟨m.depth.getD v 0 - m.depth.getD r 0, hranc⟩
  rw [hv_spec.1]
  refine ⟨hrN, hrmr, hmr_spec.1, hv_spec.2.1, hrdep, hranc, fun k hk => ?_⟩
  have hdep_le_sub : ∀ d x, x < N → d ≤ m.depth.getD x 0 →
      kthAnc parent d x = r → d < m.subSz.getD r 0 := by
    intro d x hx hdx hanc_x
    have hstep : ∀ j y, y < N → j ≤ m.depth.getD y 0 →
        m.subSz.getD y 0 + j ≤ m.subSz.getD (kthAnc parent j y) 0 := by
      intro j; induction j with
      | zero => intro y _ _; simp [kthAnc_zero]
      | succ j ihj =>
        intro y hy hjy
        have hpy := hf.le hy
        have hne_y : parent.getD y 0 ≠ y := by
          intro hrt; have := ((hdep y hy).2.1 hrt).1; omega
        have hdy : m.depth.getD y 0 = m.depth.getD (parent.getD y 0) 0 + 1 :=
          ((hdep y hy).2.2 (by omega)).1
        have hmem_y : y ∈ (m.children.getD (parent.getD y 0) #[]).toList :=
          ((hch _ (by omega)).2 y).mpr ⟨hy, rfl, Ne.symm hne_y⟩
        have hle_sy : m.subSz.getD y 0 ≤
            ((m.children.getD (parent.getD y 0) #[]).toList.map
              (fun c => m.subSz.getD c 0)).sum := by
          have hgen : ∀ xs : List ℕ, ∀ a ∈ xs, a ≤ xs.sum := by
            intro xs; induction xs with
            | nil => intro _ h; simp at h
            | cons a' tl iht =>
              intro a ha; rw [List.sum_cons]
              rcases List.mem_cons.mp ha with rfl | htl
              · omega
              · have := iht a htl; omega
          exact hgen _ _ (List.mem_map_of_mem (f := fun c => m.subSz.getD c 0) hmem_y)
        have hsub_py := hsub (parent.getD y 0) (by omega)
        have hrec := ihj (parent.getD y 0) (by omega) (by omega)
        rw [kthAnc_succ]; omega
    have h1 := hstep d x hx hdx
    rw [hanc_x] at h1
    have := hsub_ge1 x hx; omega
  have hdiff_lt_B : m.depth.getD v 0 - m.depth.getD r 0 < B := by
    have h1 := hdep_le_sub (m.depth.getD v 0 - m.depth.getD r 0) v hv (by omega) hranc
    have h2 := (isMicroRootAt_iff _ _ _ _).mp hrmr |>.1
    omega
  refine ⟨by omega, ?_⟩
  set par := (dyckRun B ((encodeAllMicroAux parent m.children m.subSz B 0 N
    (Array.replicate N 0) (Array.replicate N 0) (Array.replicate N 0)
    (Array.replicate N #[])).ret.microCode.getD r 0) 0 (2 * B) ([], 0, Array.replicate B 0)).2.2
  have hkth_loc : ∀ j ≤ m.depth.getD v 0 - m.depth.getD r 0,
      kthAnc par j ((encodeAllMicroAux parent m.children m.subSz B 0 N
        (Array.replicate N 0) (Array.replicate N 0) (Array.replicate N 0)
        (Array.replicate N #[])).ret.microLocalId.getD v 0) =
      (encodeAllMicroAux parent m.children m.subSz B 0 N
        (Array.replicate N 0) (Array.replicate N 0) (Array.replicate N 0)
        (Array.replicate N #[])).ret.microLocalId.getD (kthAnc parent j v) 0 := by
    intro j
    induction j with
    | zero => intro _; simp [kthAnc_zero]
    | succ j ihj =>
      intro hj
      rw [kthAnc_succ_right, ihj (by omega), kthAnc_succ_right]
      set x := kthAnc parent j v
      have hxN : x < N := kthAnc_lt hf j hv
      have hx_anc : ∃ t, kthAnc parent t x = r :=
        ⟨m.depth.getD v 0 - m.depth.getD r 0 - j, by
          dsimp only [x]; rw [← kthAnc_add, show j + (m.depth.getD v 0 - m.depth.getD r 0 - j) =
            m.depth.getD v 0 - m.depth.getD r 0 by omega, hranc]⟩
      have hx_ne_r : x ≠ r := by
        intro hxr
        have hdep_kth : ∀ d u, u < N → d ≤ m.depth.getD u 0 →
            m.depth.getD (kthAnc parent d u) 0 = m.depth.getD u 0 - d := by
          intro d; induction d with
          | zero => intro u _ _; simp [kthAnc_zero]
          | succ d ihd =>
            intro u hu hdu
            have hpu := hf.le hu
            by_cases hrt : parent.getD u 0 = u
            · have := ((hdep u hu).2.1 hrt).1; omega
            · have hd1 := ((hdep u hu).2.2 (by omega)).1
              rw [kthAnc_succ, ihd (parent.getD u 0) (by omega) (by omega)]; omega
        have hdx := hdep_kth j v hv (by omega)
        change m.depth.getD x 0 = _ at hdx
        rw [hxr] at hdx; omega
      exact (hmr_spec.2 x hxN hx_anc).2.2.2 hx_ne_r
  rw [hkth_loc k hk]
  have hkv_anc : ∃ t, kthAnc parent t (kthAnc parent k v) = r :=
    ⟨m.depth.getD v 0 - m.depth.getD r 0 - k, by
      rw [← kthAnc_add, show k + (m.depth.getD v 0 - m.depth.getD r 0 - k) =
        m.depth.getD v 0 - m.depth.getD r 0 by omega, hranc]⟩
  exact (hmr_spec.2 (kthAnc parent k v) (kthAnc_lt hf k hv) hkv_anc).2.2.1

/-! ## Complete `LevelAncestorIndex`, $O(N)$ preprocessing, and $O(1)$ query -/

/-- Complete Bender–Farach-Colton (2004) $O(N)$-space, $O(1)$-query Level Ancestor index. -/
@[ext]
structure LevelAncestorIndex where
  /-- Original topological forest `parent` array. -/
  parent : Array ℕ
  /-- Micro-tree threshold `B = laMicroBound N`. -/
  microBound : ℕ
  /-- Forest metadata (`depth`, `treeRoot`, `subSz`, `descLeaf`). -/
  depth : Array ℕ
  /-- Connected-component tree root for each vertex. -/
  treeRoot : Array ℕ
  /-- Subtree size of each vertex. -/
  subSz : Array ℕ
  /-- Descendant macro-leaf of each macro vertex. -/
  descLeaf : Array ℕ
  /-- Ladder index of each vertex. -/
  ladderId : Array ℕ
  /-- Position of each vertex inside its ladder. -/
  ladderPos : Array ℕ
  /-- Extended `2 * L`-ladders. -/
  ladders : Array (Array ℕ)
  /-- Sequential macro-leaf index. -/
  leafIdx : Array ℕ
  /-- Macro-leaf jump-pointer rows (`2^j`-th ancestors). -/
  jumps : Array (Array ℕ)
  /-- Micro-root of each micro vertex. -/
  microRoot : Array ℕ
  /-- Local preorder ID inside its micro-tree. -/
  microLocalId : Array ℕ
  /-- Dyck code of each micro-root. -/
  microCode : Array ℕ
  /-- Local-to-global vertex array for each micro-root. -/
  microNodes : Array (Array ℕ)
  /-- Four-Russians table indexed by `code < 4^B`. -/
  microTable : Array (Array ℕ)
  /-- Base-2 floor logarithm lookup table for `0 .. N`. -/
  msbTable : Array ℕ

/-- Total word-space of a `LevelAncestorIndex`. -/
def LevelAncestorIndex.wordSpace (idx : LevelAncestorIndex) : ℕ :=
  idx.parent.size + idx.depth.size + idx.treeRoot.size + idx.subSz.size +
  idx.descLeaf.size + idx.ladderId.size + idx.ladderPos.size +
  nestedArraySpace idx.ladders + idx.leafIdx.size + nestedArraySpace idx.jumps +
  idx.microRoot.size + idx.microLocalId.size + idx.microCode.size +
  nestedArraySpace idx.microNodes + nestedArraySpace idx.microTable + idx.msbTable.size

/-- Preprocess a topological forest `parent` for $O(1)$ Level Ancestor queries in $O(N)$ time. -/
def buildLevelAncestor (parent : Array ℕ) : TimeM ℕ LevelAncestorIndex := do
  let N := parent.size
  let B := laMicroBound N
  let J := laJumpLevels N
  let fm ← buildForestMeta parent B
  let lad ← buildLadders parent fm.height fm.heavy
  let mj ← buildMacroJumps parent fm B J
  let mt ← encodeMicroTrees parent fm B
  let mTbl ← buildMicroTable B
  let msb ← buildMsbTable N
  pure ⟨parent, B, fm.depth, fm.treeRoot, fm.subSz, fm.descLeaf,
    lad.ladderId, lad.ladderPos, lad.ladders, mj.leafIdx, mj.jumps,
    mt.microRoot, mt.microLocalId, mt.microCode, mt.microNodes, mTbl, msb⟩

/-- Macro-vertex Level Ancestor helper (`1 ≤ k < depth[u]`, `B ≤ subSz[u]`), in 10 time steps. -/
private def laQueryMacro (idx : LevelAncestorIndex) (u k : ℕ) : TimeM ℕ ℕ := do
  let w ← arrGetT idx.descLeaf u
  let du ← arrGetT idx.depth u
  let dw ← arrGetT idx.depth w
  let k' := k + (dw - du)
  let j ← arrGetT idx.msbTable k'
  let lidW ← arrGetT idx.leafIdx w
  let jrow ← arrGetT idx.jumps lidW
  let x ← arrGetT jrow j
  let rem := k' - 2 ^ j
  let ladId ← arrGetT idx.ladderId x
  let pos ← arrGetT idx.ladderPos x
  let lad ← arrGetT idx.ladders ladId
  arrGetT lad (pos + rem)

/-- Answer `kthAnc parent k v` in $O(1)$ time (at most 22 ticks). -/
def laQuery (idx : LevelAncestorIndex) (v k : ℕ) : TimeM ℕ ℕ := do
  if k = 0 then
    tick1 v
  else
    let dv ← arrGetT idx.depth v
    if dv ≤ k then
      arrGetT idx.treeRoot v
    else
      let sv ← arrGetT idx.subSz v
      if sv < idx.microBound then
        let r ← arrGetT idx.microRoot v
        let dr ← arrGetT idx.depth r
        let dRel := dv - dr
        if k ≤ dRel then
          let loc ← arrGetT idx.microLocalId v
          let code ← arrGetT idx.microCode r
          let tblRow ← arrGetT idx.microTable code
          let ancLoc ← arrGetT tblRow (loc * idx.microBound + k)
          let nodes ← arrGetT idx.microNodes r
          arrGetT nodes ancLoc
        else
          let p ← arrGetT idx.parent r
          let k1 := k - (dRel + 1)
          if k1 = 0 then tick1 p
          else laQueryMacro idx p k1
      else
        laQueryMacro idx v k

private theorem la_prep_time_arith (t1 t2 t3 t4 t5 t6 nb nbj fb n : ℕ)
    (h1 : t1 ≤ 25 * n + 5) (h2 : t2 ≤ 14 * n + 2) (h3 : t3 ≤ 15 * n + (2 * nbj + 4 * nb) + 1)
    (h4 : t4 ≤ 18 * n + 4) (h5 : t5 ≤ 11 * fb) (h6 : t6 ≤ 2 * (n + 1))
    (hfb : fb ≤ 4 * (n + 1)) (hnbj : nbj ≤ 12 * (n + 1)) (hnb : nb ≤ n) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0))))) ≤ 160 * (n + 1) := by omega

private theorem la_word_space_arith
    (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 nb nbj fb n : ℕ)
    (h1 : s1 = n) (h2 : s2 = n) (h3 : s3 = n) (h4 : s4 = n) (h5 : s5 = n) (h6 : s6 = n)
    (h7 : s7 ≤ 3 * n) (h8 : s8 = n) (h9 : s9 ≤ nbj + nb) (h10 : s10 = n) (h11 : s11 = n)
    (h12 : s12 = n) (h13 : s13 ≤ 2 * n) (h14 : s14 ≤ 2 * fb) (h15 : s15 = n + 1)
    (hfb : fb ≤ 4 * (n + 1)) (hnbj : nbj ≤ 12 * (n + 1)) (hnb : nb ≤ n) :
    n + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + s15 ≤
      45 * (n + 1) := by omega

/-- **Main Linear Level-Ancestor Theorem**: `buildLevelAncestor` runs in $O(N)$ time and $O(N)$
word space, and `laQuery` answers every `kthAnc parent k v` (`v < parent.size`) in at most
`22` time units ($O(1)$). -/
theorem buildLevelAncestor_and_query_spec {parent : Array ℕ} (hf : IsTopoForest parent) :
    let idx := (buildLevelAncestor parent).ret
    (buildLevelAncestor parent).time ≤ 160 * (parent.size + 1) ∧
    idx.wordSpace ≤ 45 * (parent.size + 1) ∧
    ∀ v < parent.size, ∀ k,
      (laQuery idx v k).ret = kthAnc parent k v ∧ (laQuery idx v k).time ≤ 22 := by
  set N := parent.size
  set B := laMicroBound N
  set J := laJumpLevels N
  have hB : 1 ≤ B := laMicroBound_pos N
  have h4B : 4 ^ B * (B * B) ≤ 4 * (N + 1) := four_pow_mul_sq_laMicroBound_le N
  have hNBJ : (N / B) * J ≤ 12 * (N + 1) := div_laMicroBound_mul_jumpLevels_le N
  have hNB_le : N / B ≤ N := Nat.div_le_self N B
  have hfm := buildForestMeta_spec parent B hf
  dsimp only at hfm
  set fm := (buildForestMeta parent B).ret
  have hlad := buildLadders_spec hf hfm.2.2.2.2.2.2.2.2.2.2.2.2.1 hfm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only at hlad
  set ld := (buildLadders parent fm.height fm.heavy).ret
  have hmj := buildMacroJumps_spec (J := J) hf hB hfm.2.2.2.2.2.2.2.2.2.1
    hfm.2.2.2.2.2.2.2.2.2.2.1 hfm.2.2.2.2.2.2.2.2.2.2.2.2.1
    hfm.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hfm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at hmj
  set mj := (buildMacroJumps parent fm B J).ret
  have hmt := encodeMicroTrees_spec (B := B) hf hfm.2.2.2.2.2.2.2.2.2.1
    hfm.2.2.2.2.2.2.2.2.2.2.2.2.1 hfm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only at hmt
  set mt := (encodeMicroTrees parent fm B).ret
  have htbl := buildMicroTable_spec B hB; dsimp only at htbl
  have hmsb := buildMsbTable_spec N; dsimp only at hmsb
  have hidx_eq : (buildLevelAncestor parent).ret =
      ⟨parent, B, fm.depth, fm.treeRoot, fm.subSz, fm.descLeaf,
        ld.ladderId, ld.ladderPos, ld.ladders, mj.leafIdx, mj.jumps,
        mt.microRoot, mt.microLocalId, mt.microCode, mt.microNodes,
        (buildMicroTable B).ret, (buildMsbTable N).ret⟩ := by
    simp only [buildLevelAncestor, TimeM.ret_bind, TimeM.ret_pure]; rfl
  have hmacro_ok : ∀ u < N, B ≤ fm.subSz.getD u 0 → ∀ k, 1 ≤ k → k < fm.depth.getD u 0 →
      (laQueryMacro (buildLevelAncestor parent).ret u k).ret = kthAnc parent k u ∧
      (laQueryMacro (buildLevelAncestor parent).ret u k).time = 11 := by
    intro u hu hBu k hk1 hk2
    rw [hidx_eq]
    unfold laQueryMacro
    simp only [TimeM.ret_bind, TimeM.time_bind,
      arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl,
      show (default : Array ℕ) = #[] from rfl]
    have hdl := hfm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu hBu
    set w := fm.descLeaf.getD u 0
    have hw_lt : w < N := hdl.1
    have hdw_le : fm.depth.getD w 0 ≤ w := (hfm.2.2.2.2.2.2.2.2.2.1 w hw_lt).1
    set k' := k + (fm.depth.getD w 0 - fm.depth.getD u 0)
    have hk'_pos : 1 ≤ k' := by omega
    have hk'_lt_dw : k' < fm.depth.getD w 0 := by omega
    have hk'_le_N : k' ≤ N := by omega
    have hj_eq : (buildMsbTable N).ret.getD k' 0 = Nat.log 2 k' := hmsb.2.2 k' hk'_le_N
    set j := Nat.log 2 k'
    have hj_lt_J : j < J := by
      have hle : j ≤ Nat.log 2 (N + 1) :=
        Nat.log_mono_right (hk'_le_N.trans (Nat.le_succ N))
      have hJdef : J = Nat.log 2 (N + 1) + 1 := laJumpLevels_eq N
      exact Nat.lt_of_le_of_lt hle (hJdef ▸ Nat.lt_succ_self _)
    have hpow_le : 2 ^ j ≤ k' := Nat.pow_log_le_self 2 (Nat.ne_of_gt hk'_pos)
    have hlt_2pow : k' < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two k'
    have h2pow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ, Nat.mul_two]
    have hrem_lt : k' - 2 ^ j < 2 ^ j := by omega
    have hmj_w := hmj.2.2.2.2.2 w hw_lt hdl.2.1
    have hx_eq : (mj.jumps.getD (mj.leafIdx.getD w 0) #[]).getD j 0 = kthAnc parent (2 ^ j) w :=
      hmj_w.2.2 j hj_lt_J
    set x := kthAnc parent (2 ^ j) w
    have hx_lt : x < N := kthAnc_lt hf (2 ^ j) hw_lt
    have hht_x : 2 ^ j ≤ fm.height.getD x 0 :=
      (hfm.2.2.2.2.2.2.2.2.2.2.2.1 w hw_lt (2 ^ j) (by omega)).2
    have hlad_x := hlad.2.2.2.2 x hx_lt
    have hpos_eq : ld.ladderPos.getD x 0 = fm.height.getD x 0 := hlad_x.2.1
    have hlad_len :
        2 * (fm.height.getD x 0 + 1) ≤ (ld.ladders.getD (ld.ladderId.getD x 0) #[]).size :=
      hlad_x.2.2.1
    rw [hj_eq, hx_eq]
    refine ⟨?_, trivial⟩
    have hpos_add : ld.ladderPos.getD x 0 + (k' - 2 ^ j) <
        (ld.ladders.getD (ld.ladderId.getD x 0) #[]).size := by
      clear hfm hlad hmj hmt htbl hmsb hidx_eq; omega
    rw [hlad_x.2.2.2 (k' - 2 ^ j) hpos_add]
    dsimp only [x]
    rw [← kthAnc_add, show 2 ^ j + (k' - 2 ^ j) = k' by omega]
    dsimp only [k']
    rw [Nat.add_comm, kthAnc_add, hdl.2.2.2]
  refine ⟨?_, ?_, ?_⟩
  · have hmul : (2 * J + 4) * (N / B) = 2 * ((N / B) * J) + 4 * (N / B) := by
      rw [Nat.add_mul, Nat.mul_comm (2 * J), ← Nat.mul_assoc, Nat.mul_comm (N / B) 2,
        Nat.mul_assoc, Nat.mul_comm 4]
    unfold buildLevelAncestor
    simp only [TimeM.time_bind, TimeM.time_pure]
    exact la_prep_time_arith _ _ _ _ _ _ (N / B) ((N / B) * J) (4 ^ B * (B * B)) N
      hfm.1 hlad.1 (by have h := hmj.1; rw [hmul] at h; exact h) hmt.1 htbl.2.1 hmsb.2.1
      h4B hNBJ hNB_le
  · have hmul : (N / B) * (J + 1) = (N / B) * J + N / B := by rw [Nat.mul_add, Nat.mul_one]
    rw [hidx_eq]
    unfold LevelAncestorIndex.wordSpace
    exact la_word_space_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (N / B) ((N / B) * J)
      (4 ^ B * (B * B)) N hfm.2.1 hfm.2.2.1 hfm.2.2.2.2.1 hfm.2.2.2.2.2.2.2.1
      hlad.2.1 hlad.2.2.1 hlad.2.2.2.1 hmj.2.1
      (by have h := hmj.2.2.2.2.1; rw [hmul] at h; exact h)
      hmt.2.1 hmt.2.2.1 hmt.2.2.2.1 hmt.2.2.2.2.1 htbl.2.2.1 hmsb.1 h4B hNBJ hNB_le
  · intro v hv k
    unfold laQuery
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, tick1_ret, tick1_time, kthAnc_zero]
      exact ⟨trivial, by omega⟩
    · simp only [hk0, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
        arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
      rw [hidx_eq]
      by_cases hdk : fm.depth.getD v 0 ≤ k
      · simp only [hdk, ↓reduceIte, arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
        exact ⟨(hfm.2.2.2.2.2.2.2.2.2.2.1 v hv k hdk).symm, by omega⟩
      · simp only [hdk, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
          arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
        by_cases hmic : fm.subSz.getD v 0 < B
        · simp only [hmic, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
            arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
          have hmtv := hmt.2.2.2.2.2 v hv hmic
          set r := mt.microRoot.getD v 0
          by_cases hkrel : k ≤ fm.depth.getD v 0 - fm.depth.getD r 0
          · simp only [hkrel, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
              arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl,
              show (default : Array ℕ) = #[] from rfl]
            have hspec := hmtv.2.2.2.2.2.2 k hkrel
            have htbl_r := (htbl.2.2.2 (mt.microCode.getD r 0) hmtv.2.2.1).2
              (mt.microLocalId.getD v 0) hmtv.2.2.2.1 k hspec.1
            rw [htbl_r]
            exact ⟨hspec.2, by omega⟩
          · simp only [hkrel, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
              arrGetT_ret, arrGetT_time, show (default : ℕ) = 0 from rfl]
            set p := parent.getD r 0
            have hdr_pos : 0 < fm.depth.getD r 0 := by omega
            have hr_ne_rt : p ≠ r := by
              intro hrt; have := ((hfm.2.2.2.2.2.2.2.2.2.1 r hmtv.1).2.1 hrt).1; omega
            have hp_lt : p < r := by have := hf.le hmtv.1; omega
            have hp_macro : B ≤ fm.subSz.getD p 0 := by
              rcases (isMicroRootAt_iff _ _ _ _).mp hmtv.2.1 |>.2 with h1 | h2
              · exact absurd h1 hr_ne_rt
              · exact h2
            have hdep_r : fm.depth.getD r 0 = fm.depth.getD p 0 + 1 :=
              ((hfm.2.2.2.2.2.2.2.2.2.1 r hmtv.1).2.2 hp_lt).1
            have hanc_p : kthAnc parent (fm.depth.getD v 0 - fm.depth.getD r 0 + 1) v = p := by
              rw [kthAnc_succ_right, hmtv.2.2.2.2.2.1]
            set k1 := k - (fm.depth.getD v 0 - fm.depth.getD r 0 + 1)
            have hk_split : k = (fm.depth.getD v 0 - fm.depth.getD r 0 + 1) + k1 := by omega
            by_cases hk1_0 : k1 = 0
            · simp only [hk1_0, ↓reduceIte, tick1_ret, tick1_time]
              rw [hk_split, hk1_0, Nat.add_zero, hanc_p]
              exact ⟨rfl, by omega⟩
            · simp only [hk1_0, ↓reduceIte]
              have hpN : p < N := Nat.lt_trans hp_lt hmtv.1
              have hk1_pos : 1 ≤ k1 := Nat.pos_of_ne_zero hk1_0
              have hk1_lt : k1 < fm.depth.getD p 0 := by
                have hdep_le := hmtv.2.2.2.2.1
                clear hfm hlad hmj hmt htbl hmsb hidx_eq hmacro_ok; omega
              rw [← hidx_eq]
              have hmq := hmacro_ok p hpN hp_macro k1 hk1_pos hk1_lt
              exact ⟨by rw [hmq.1, ← hanc_p, ← kthAnc_add, ← hk_split],
                by rw [hmq.2]; omega⟩
        · simp only [hmic, ↓reduceIte]
          have hB_le : B ≤ fm.subSz.getD v 0 := Nat.le_of_not_lt hmic
          have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hk_lt : k < fm.depth.getD v 0 := Nat.lt_of_not_ge hdk
          rw [← hidx_eq]
          have hmq := hmacro_ok v hv hB_le k hk_pos hk_lt
          exact ⟨hmq.1, by rw [hmq.2]; omega⟩

end Papers.arxiv_1901_10722
