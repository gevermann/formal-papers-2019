module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Nickerl, "The Minimum Tollbooth
   Problem in Atomic Network Congestion Games with Unsplittable Flows", arXiv:1906.09865,
   https://arxiv.org/abs/1906.09865. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_09865.Defs
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Certificate
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Graph
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# Weft-2 Certificates and Reduction from `WCS 2 d` to `HittingSet`

This module defines bounded-weft, bounded-depth certificates for circuits of weft at most `2` and
proves correctness of the reduction `wcs2ToHittingSet` from `WCS 2 d` to `HittingSet`, reusing
`Cslib.Circuits.Boolean.Unbounded.WeftOne` and `Cslib.Complexity.WCS.ToClique`.

## Main definitions

* `Papers.arxiv_1906_09865.wireWefts`, `Papers.arxiv_1906_09865.wireDepths`
* `Papers.arxiv_1906_09865.claimsValid1Val`, `Papers.arxiv_1906_09865.certs1Val`
* `Papers.arxiv_1906_09865.claimsValid2`, `Papers.arxiv_1906_09865.certs2`
* `Papers.arxiv_1906_09865.wcs2ToHittingSet`

## Main results

* `Papers.arxiv_1906_09865.wcs2ToHittingSet_bound_le`
* `Papers.arxiv_1906_09865.wcs2ToHittingSet_mem_iff`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.Complexity.WCS Cslib.Complexity.WCS.ToClique

/-! ### Wire Wefts and Wire Depths -/

/-- Maximum element of a list of naturals, capped at `B`. -/
@[expose] def maxListCap (B : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun acc x => min B (max acc x)) 0

theorem maxListCap_eq_foldl (B : ℕ) (l : List ℕ) :
    maxListCap B l = l.foldl (fun acc x => min B (max acc x)) 0 := rfl

private def maxList (l : List ℕ) : ℕ :=
  l.foldl max 0

private theorem foldl_max_ge (acc : ℕ) (l : List ℕ) : acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left acc y) (ih (max acc y))

private theorem le_maxList_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ maxList l := by
  unfold maxList
  suffices ∀ acc, a ≤ l.foldl max acc from this 0
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 ha with rfl | hxs
    · exact le_trans (le_max_right acc a) (foldl_max_ge (max acc a) xs)
    · exact ih hxs (max acc x)

private theorem maxList_le {l : List ℕ} {b : ℕ} (h : ∀ a ∈ l, a ≤ b) : maxList l ≤ b := by
  unfold maxList
  suffices ∀ acc, acc ≤ b → l.foldl max acc ≤ b from this 0 (Nat.zero_le b)
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons x xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (fun a ha => h a (List.mem_cons_of_mem x ha)) (max acc x)
      (max_le hacc (h x (List.mem_cons_self ..)))

private theorem maxListCap_eq_min (B : ℕ) (l : List ℕ) : maxListCap B l = min B (maxList l) := by
  unfold maxListCap maxList
  suffices ∀ acc, l.foldl (fun a x => min B (max a x)) (min B acc) =
      min B (l.foldl max acc) by
    simpa using this 0
  induction l with
  | nil => intro acc; rfl
  | cons y ys ih =>
    intro acc
    simp only [List.foldl_cons]
    have hstep : min B (max (min B acc) y) = min B (max acc y) := by omega
    rw [hstep, ih]

private theorem fin_foldl_max_eq_maxList {m : ℕ} (f : Fin m → ℕ) :
    Fin.foldl m (fun acc i => max acc (f i)) 0 = maxList (List.ofFn f) := by
  unfold maxList
  suffices ∀ acc, Fin.foldl m (fun a i => max a (f i)) acc = (List.ofFn f).foldl max acc from
    this 0
  induction m with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    rw [Fin.foldl_succ, List.ofFn_succ, List.foldl_cons, ih (f := fun i => f i.succ)]

/-- One gate step for computing wire wefts capped at `2`. -/
@[expose] def wireWeftStep (ws : List ℕ) (g : Unbounded.Op × List ℕ) : List ℕ :=
  ws ++ [min 2 (maxListCap 2 (g.2.map (ws.getD · 2)) + if 2 < g.2.length then 1 else 0)]

theorem wireWeftStep_eq_append (ws : List ℕ) (g : Unbounded.Op × List ℕ) :
    wireWeftStep ws g =
      ws ++ [min 2 (maxListCap 2 (g.2.map (ws.getD · 2)) + if 2 < g.2.length then 1 else 0)] :=
  rfl

/-- Wefts of all wires in `gates` from `n` inputs, capped at `2`. -/
@[expose] def wireWefts (n : ℕ) (gates : List (Unbounded.Op × List ℕ)) : List ℕ :=
  gates.foldl wireWeftStep (List.replicate n 0)

theorem wireWefts_eq_foldl (n : ℕ) (gates : List (Unbounded.Op × List ℕ)) :
    wireWefts n gates = gates.foldl wireWeftStep (List.replicate n 0) := rfl

/-- One gate step for computing wire depths capped at `d + 1`. -/
@[expose] def wireDepthStep (d : ℕ) (ds : List ℕ) (g : Unbounded.Op × List ℕ) : List ℕ :=
  ds ++ [min (d + 1) (maxListCap (d + 1) (g.2.map (ds.getD · (d + 1))) + 1)]

theorem wireDepthStep_eq_append (d : ℕ) (ds : List ℕ) (g : Unbounded.Op × List ℕ) :
    wireDepthStep d ds g =
      ds ++ [min (d + 1) (maxListCap (d + 1) (g.2.map (ds.getD · (d + 1))) + 1)] := rfl

/-- Depths of all wires in `gates` from `n` inputs, capped at `d + 1`. -/
@[expose] def wireDepths (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) : List ℕ :=
  gates.foldl (wireDepthStep d) (List.replicate n 0)

theorem wireDepths_eq_foldl (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) :
    wireDepths d n gates = gates.foldl (wireDepthStep d) (List.replicate n 0) := rfl

private theorem wireWefts_eq (n : ℕ) {gates : List (Unbounded.Op × List ℕ)}
    (h : ∀ g ∈ gates, g.2.length = g.1.arity) :
    wireWefts n gates =
      evalCode (σ := Unbounded.signature)
        (fun _ a => min 2 (maxListCap 2 (List.ofFn a) + if 2 < (List.ofFn a).length then 1 else 0))
        2 (List.replicate n 0) gates := by
  have hfn : wireWeftStep = fun ws g =>
      ws ++ [min 2 (maxListCap 2 (g.2.map (ws.getD · 2)) +
        if 2 < (g.2.map (ws.getD · 2)).length then 1 else 0)] := by
    funext ws g; simp [wireWeftStep]
  unfold wireWefts
  rw [hfn]
  exact foldl_eq_evalCode (σ := Unbounded.signature)
    (fun _ l => min 2 (maxListCap 2 l + if 2 < l.length then 1 else 0)) 2 _ h

private theorem wireDepths_eq (d n : ℕ) {gates : List (Unbounded.Op × List ℕ)}
    (h : ∀ g ∈ gates, g.2.length = g.1.arity) :
    wireDepths d n gates =
      evalCode (σ := Unbounded.signature)
        (fun _ a => min (d + 1) (maxListCap (d + 1) (List.ofFn a) + 1))
        (d + 1) (List.replicate n 0) gates :=
  foldl_eq_evalCode (σ := Unbounded.signature)
    (fun _ l => min (d + 1) (maxListCap (d + 1) l + 1)) (d + 1) _ h

private theorem getD_evalCode_eq {σ : Signature} {U : Type*} (I : Interpretation σ U) (d : U)
    {n : ℕ} {x : List U} (hx : x.length = n) {gates : List (σ.Op × List ℕ)}
    (h : Program.IsCodeFrom σ n 0 gates) {j : ℕ} {g : σ.Op × List ℕ} (hg : gates[j]? = some g) :
    (evalCode I d x gates).getD (n + j) d =
      I g.1 fun a => g.2[a.val]?.elim d ((evalCode I d x gates).getD · d) := by
  subst hx
  exact getD_evalCode I d x h hg

private theorem gate_of_isCodeFrom {n : ℕ} (j : ℕ) {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) (hj : j < gates.length) :
    ∃ g : Unbounded.Op × List ℕ,
      gates[j]? = some g ∧ g.2.length = g.1.arity ∧ ∀ c ∈ g.2, c < n + j := by
  refine ⟨gates[j], List.getElem?_eq_getElem hj, (h.getElem j hj).1, (h.getElem j hj).2⟩

private theorem getD_wireWefts_eq {n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {w : ℕ} (hw : w < n + gates.length) :
    (wireWefts n gates).getD w 2 =
      min 2 ((evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
        (List.replicate n 0) gates).getD w 0) := by
  have har : ∀ g ∈ gates, g.2.length = g.1.arity := fun g hg => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    exact (h.getElem j hj).1
  rw [wireWefts_eq n har]
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hwn | hwn
    · rw [getD_evalCode_of_lt _ _ _ _ (by simp [hwn]),
        getD_evalCode_of_lt _ _ _ _ (by simp [hwn])]
      simp [List.getD_eq_getElem?_getD, hwn]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hwn
      obtain ⟨g, hg, hlen, hlt⟩ := gate_of_isCodeFrom j h (by omega)
      rw [getD_evalCode_eq _ _ (List.length_replicate) h hg,
        getD_evalCode_eq _ _ (List.length_replicate) h hg]
      have hcost : (if 2 < (List.ofFn fun a : Fin g.1.arity =>
          g.2[a.val]?.elim 2 ((evalCode (σ := Unbounded.signature)
            (fun _ a => min 2 (maxListCap 2 (List.ofFn a) +
              if 2 < (List.ofFn a).length then 1 else 0))
            2 (List.replicate n 0) gates).getD · 2)).length then 1 else 0) =
          largeGateCost Unbounded.signature g.1 := by
        simp only [List.length_ofFn, largeGateCost, Unbounded.signature]
      rw [hcost, maxListCap_eq_min]
      have harg : ∀ a : Fin g.1.arity,
          g.2[a.val]?.elim 2 ((evalCode (σ := Unbounded.signature)
            (fun _ a => min 2 (maxListCap 2 (List.ofFn a) +
              if 2 < (List.ofFn a).length then 1 else 0))
            2 (List.replicate n 0) gates).getD · 2) =
          min 2 (g.2[a.val]?.elim 0 ((evalCode
            (depthInterpretation (largeGateCost Unbounded.signature)) 0
            (List.replicate n 0) gates).getD · 0)) := by
        intro a
        have ha : a.val < g.2.length := hlen.symm ▸ a.isLt
        rw [List.getElem?_eq_getElem ha]
        simp only [Option.elim_some]
        have hlt' : g.2[a.val] < n + j := hlt _ (List.getElem_mem ha)
        exact ih _ hlt' (by omega)
      have hmax : maxList (List.ofFn fun a : Fin g.1.arity =>
          g.2[a.val]?.elim 2 ((evalCode (σ := Unbounded.signature)
            (fun _ a => min 2 (maxListCap 2 (List.ofFn a) +
              if 2 < (List.ofFn a).length then 1 else 0))
            2 (List.replicate n 0) gates).getD · 2)) =
          min 2 (Fin.foldl g.1.arity (fun acc a =>
            max acc (g.2[a.val]?.elim 0 ((evalCode
              (depthInterpretation (largeGateCost Unbounded.signature)) 0
              (List.replicate n 0) gates).getD · 0))) 0) := by
        rw [fin_foldl_max_eq_maxList]
        have hmap_min : ∀ (l : List ℕ), maxList (l.map (min 2)) = min 2 (maxList l) := by
          intro l
          unfold maxList
          suffices ∀ acc, (l.map (min 2)).foldl max (min 2 acc) = min 2 (l.foldl max acc) by
            simpa using this 0
          induction l with
          | nil => intro acc; rfl
          | cons y ys ihy =>
            intro acc
            simp only [List.map_cons, List.foldl_cons]
            have hm : max (min 2 acc) (min 2 y) = min 2 (max acc y) := by omega
            rw [hm, ihy]
        have heql : (List.ofFn fun a : Fin g.1.arity =>
            g.2[a.val]?.elim 2 ((evalCode (σ := Unbounded.signature)
              (fun _ a => min 2 (maxListCap 2 (List.ofFn a) +
                if 2 < (List.ofFn a).length then 1 else 0))
              2 (List.replicate n 0) gates).getD · 2)) =
            (List.ofFn fun a : Fin g.1.arity =>
              g.2[a.val]?.elim 0 ((evalCode
                (depthInterpretation (largeGateCost Unbounded.signature)) 0
                (List.replicate n 0) gates).getD · 0)).map (min 2) := by
          rw [List.map_ofFn]
          exact congrArg List.ofFn (funext harg)
        rw [heql, hmap_min]
      rw [hmax]
      simp only [depthInterpretation]
      omega

private theorem getD_wireDepths_eq {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {w : ℕ} (hw : w < n + gates.length) :
    (wireDepths d n gates).getD w (d + 1) =
      min (d + 1) ((evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
        (List.replicate n 0) gates).getD w 0) := by
  have har : ∀ g ∈ gates, g.2.length = g.1.arity := fun g hg => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    exact (h.getElem j hj).1
  rw [wireDepths_eq d n har]
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hwn | hwn
    · rw [getD_evalCode_of_lt _ _ _ _ (by simp [hwn]),
        getD_evalCode_of_lt _ _ _ _ (by simp [hwn])]
      simp [List.getD_eq_getElem?_getD, hwn]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hwn
      obtain ⟨g, hg, hlen, hlt⟩ := gate_of_isCodeFrom j h (by omega)
      rw [getD_evalCode_eq _ _ (List.length_replicate) h hg,
        getD_evalCode_eq _ _ (List.length_replicate) h hg, maxListCap_eq_min]
      have harg : ∀ a : Fin g.1.arity,
          g.2[a.val]?.elim (d + 1) ((evalCode (σ := Unbounded.signature)
            (fun _ a => min (d + 1) (maxListCap (d + 1) (List.ofFn a) + 1))
            (d + 1) (List.replicate n 0) gates).getD · (d + 1)) =
          min (d + 1) (g.2[a.val]?.elim 0 ((evalCode
            (depthInterpretation (σ := Unbounded.signature) 1) 0
            (List.replicate n 0) gates).getD · 0)) := by
        intro a
        have ha : a.val < g.2.length := hlen.symm ▸ a.isLt
        rw [List.getElem?_eq_getElem ha]
        simp only [Option.elim_some]
        have hlt' : g.2[a.val] < n + j := hlt _ (List.getElem_mem ha)
        exact ih _ hlt' (by omega)
      have hmax : maxList (List.ofFn fun a : Fin g.1.arity =>
          g.2[a.val]?.elim (d + 1) ((evalCode (σ := Unbounded.signature)
            (fun _ a => min (d + 1) (maxListCap (d + 1) (List.ofFn a) + 1))
            (d + 1) (List.replicate n 0) gates).getD · (d + 1))) =
          min (d + 1) (Fin.foldl g.1.arity (fun acc a =>
            max acc (g.2[a.val]?.elim 0 ((evalCode
              (depthInterpretation (σ := Unbounded.signature) 1) 0
              (List.replicate n 0) gates).getD · 0))) 0) := by
        rw [fin_foldl_max_eq_maxList]
        have hmap_min : ∀ (l : List ℕ),
            maxList (l.map (min (d + 1))) = min (d + 1) (maxList l) := by
          intro l
          unfold maxList
          suffices ∀ acc, (l.map (min (d + 1))).foldl max (min (d + 1) acc) =
              min (d + 1) (l.foldl max acc) by
            simpa using this 0
          induction l with
          | nil => intro acc; rfl
          | cons y ys ihy =>
            intro acc
            simp only [List.map_cons, List.foldl_cons]
            have hm : max (min (d + 1) acc) (min (d + 1) y) = min (d + 1) (max acc y) := by omega
            rw [hm, ihy]
        have heql : (List.ofFn fun a : Fin g.1.arity =>
            g.2[a.val]?.elim (d + 1) ((evalCode (σ := Unbounded.signature)
              (fun _ a => min (d + 1) (maxListCap (d + 1) (List.ofFn a) + 1))
              (d + 1) (List.replicate n 0) gates).getD · (d + 1))) =
            (List.ofFn fun a : Fin g.1.arity =>
              g.2[a.val]?.elim 0 ((evalCode
                (depthInterpretation (σ := Unbounded.signature) 1) 0
                (List.replicate n 0) gates).getD · 0)).map (min (d + 1)) := by
          rw [List.map_ofFn]
          exact congrArg List.ofFn (funext harg)
        rw [heql, hmap_min]
      rw [hmax]
      simp only [depthInterpretation, Pi.one_apply]
      omega

/-! ### Value-Parameterized Weft-1 Certificates and Weft-2 Certificates -/

/-- Value-parameterized weft-1 certificate check: `claims` proves wire `w` has value `val` and
every check has small depth at most `d`. -/
@[expose] def claimsValid1Val (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (w : ℕ)
    (val : Bool) (claims : List (ℕ × Bool)) : Bool :=
  decide ((kleeneEval (WeftOne.claimInputs n claims)
      (WeftOne.overrideGates n claims gates)).getD w none = some val) &&
    (claims.flatMap (WeftOne.claimChecks n gates)).all fun e =>
      decide ((WeftOne.smallDepths d n gates).getD e.1 (d + 1) ≤ d)

theorem claimsValid1Val_eq_and (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (w : ℕ)
    (val : Bool) (claims : List (ℕ × Bool)) :
    claimsValid1Val d n gates w val claims =
      (decide ((kleeneEval (WeftOne.claimInputs n claims)
          (WeftOne.overrideGates n claims gates)).getD w none = some val) &&
        (claims.flatMap (WeftOne.claimChecks n gates)).all fun e =>
          decide ((WeftOne.smallDepths d n gates).getD e.1 (d + 1) ≤ d)) := rfl

/-- All valid weft-1 certificates of length `≤ 2 ^ d` proving wire `w` has value `val`. -/
@[expose] def certs1Val (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (w : ℕ)
    (val : Bool) : List (List (ℕ × Bool)) :=
  ((claimUniverse n gates.length).listsUpTo (2 ^ d)).filter (claimsValid1Val d n gates w val)

theorem certs1Val_eq_filter (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (w : ℕ)
    (val : Bool) :
    certs1Val d n gates w val =
      ((claimUniverse n gates.length).listsUpTo (2 ^ d)).filter (claimsValid1Val d n gates w val) :=
  rfl

private theorem mem_certs1Val {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)} {w : ℕ}
    {val : Bool} {cl : List (ℕ × Bool)} :
    cl ∈ certs1Val d n gates w val ↔
      cl.length ≤ 2 ^ d ∧ (∀ c ∈ cl, c.1 < n + gates.length) ∧
      claimsValid1Val d n gates w val cl = true := by
  simp only [certs1Val, List.mem_filter, List.mem_listsUpTo, mem_claimUniverse, and_assoc]

private theorem eval_of_claimsValid1Val {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {w : ℕ} {val : Bool}
    {claims : List (ℕ × Bool)} (hvalid : claimsValid1Val d n gates w val claims = true)
    {x : List Bool} (hx : x.length = n)
    (hchecks : ∀ e ∈ claims.flatMap (WeftOne.claimChecks n gates),
      (evalCode Unbounded.interpretation false x gates).getD e.1 false = e.2) :
    (evalCode Unbounded.interpretation false x gates).getD w false = val := by
  have hcl : ∀ c ∈ claims, (c.1 < n ∨ WeftOne.claimable (WeftOne.gateAt n gates c.1) = some c.2) →
      (evalCode Unbounded.interpretation false x gates).getD c.1 false = c.2 := by
    intro c hc hcases
    rcases Nat.lt_or_ge c.1 n with hlt | hge
    · exact hchecks c (List.mem_flatMap.2 ⟨c, hc, by simp [WeftOne.claimChecks, hlt]⟩)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
      have hb := hcases.resolve_left hge.not_gt
      have hlt' : ¬n + j < n := by omega
      rcases hg : gates[j]? with _ | g
      · simp [WeftOne.gateAt, hj, List.getD_eq_getElem?_getD, hg, WeftOne.claimable] at hb
      rw [hj, WeftOne.gateAt_add hg] at hb
      rw [hj, WeftOne.getD_evalCode_eq_iff_of_claimable h hx hg hb]
      exact fun c' hc' => hchecks (c', c.2)
        (List.mem_flatMap.2 ⟨c, hc,
          by simp [WeftOne.claimChecks, hj, WeftOne.gateAt_add hg, hb, hlt', hc']⟩)
  simp only [claimsValid1Val, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  exact (approx_some.1 (hvalid.1 ▸ WeftOne.approx_override h hx hcl w)).symm

private theorem exists_mem_certs1Val {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {w : ℕ} (hw : w < n + gates.length)
    (hwd : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
      (List.replicate n 0) gates).getD w 0 ≤ 1)
    (hdp : (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
      (List.replicate n 0) gates).getD w 0 ≤ d) :
    ∃ cl ∈ certs1Val d n gates w ((evalCode Unbounded.interpretation false x gates).getD w false),
      ∀ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
        (evalCode Unbounded.interpretation false x gates).getD e.1 false = e.2 := by
  obtain ⟨cl, hlen, hcorr, hsd, hne⟩ := WeftOne.exists_claims h hx hw hwd hdp
  have hval : (kleeneEval (WeftOne.claimInputs n cl)
      (WeftOne.overrideGates n cl gates)).getD w none =
      some ((evalCode Unbounded.interpretation false x gates).getD w false) :=
    WeftOne.getD_kleeneEval_overrideGates_eq h hx (fun c hc => (hcorr c hc).2)
      (hne cl (List.Subset.refl cl) fun c hc => (hcorr c hc).2)
  refine ⟨cl, mem_certs1Val.2 ⟨hlen.trans (Nat.pow_le_pow_right Nat.zero_lt_two hdp),
    fun c hc => (hcorr c hc).1, ?_⟩,
    WeftOne.checks_correct h hx fun c hc => (hcorr c hc).2⟩
  simp only [claimsValid1Val, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨hval, fun e he => hsd e he⟩

/-- Top-level weft-2 certificate check: `claims` proves wire `o` is `true`, and every check has
wire index `< n + gates.length`, weft `≤ 1`, and depth `≤ d`. -/
@[expose] def claimsValid2 (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ)
    (claims : List (ℕ × Bool)) : Bool :=
  decide ((kleeneEval (WeftOne.claimInputs n claims)
      (WeftOne.overrideGates n claims gates)).getD o none = some true) &&
    (claims.flatMap (WeftOne.claimChecks n gates)).all fun e =>
      decide (e.1 < n + gates.length) &&
        decide ((wireWefts n gates).getD e.1 2 ≤ 1) &&
        decide ((wireDepths d n gates).getD e.1 (d + 1) ≤ d)

theorem claimsValid2_eq_and (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ)
    (claims : List (ℕ × Bool)) :
    claimsValid2 d n gates o claims =
      (decide ((kleeneEval (WeftOne.claimInputs n claims)
          (WeftOne.overrideGates n claims gates)).getD o none = some true) &&
        (claims.flatMap (WeftOne.claimChecks n gates)).all fun e =>
          decide (e.1 < n + gates.length) &&
            decide ((wireWefts n gates).getD e.1 2 ≤ 1) &&
            decide ((wireDepths d n gates).getD e.1 (d + 1) ≤ d)) := rfl

/-- All valid top-level weft-2 certificates of length `≤ 2 ^ d` for output wire `o`. -/
@[expose] def certs2 (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ) :
    List (List (ℕ × Bool)) :=
  ((claimUniverse n gates.length).listsUpTo (2 ^ d)).filter (claimsValid2 d n gates o)

theorem certs2_eq_filter (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ) :
    certs2 d n gates o =
      ((claimUniverse n gates.length).listsUpTo (2 ^ d)).filter (claimsValid2 d n gates o) := rfl

private theorem mem_certs2 {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)} {o : ℕ}
    {cl : List (ℕ × Bool)} :
    cl ∈ certs2 d n gates o ↔
      cl.length ≤ 2 ^ d ∧ (∀ c ∈ cl, c.1 < n + gates.length) ∧
      claimsValid2 d n gates o cl = true := by
  simp only [certs2, List.mem_filter, List.mem_listsUpTo, mem_claimUniverse, and_assoc]

private theorem eval_of_claimsValid2 {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {o : ℕ} {claims : List (ℕ × Bool)}
    (hvalid : claimsValid2 d n gates o claims = true) {x : List Bool} (hx : x.length = n)
    (hchecks : ∀ e ∈ claims.flatMap (WeftOne.claimChecks n gates),
      (evalCode Unbounded.interpretation false x gates).getD e.1 false = e.2) :
    (evalCode Unbounded.interpretation false x gates).getD o false = true := by
  have hcl : ∀ c ∈ claims, (c.1 < n ∨ WeftOne.claimable (WeftOne.gateAt n gates c.1) = some c.2) →
      (evalCode Unbounded.interpretation false x gates).getD c.1 false = c.2 := by
    intro c hc hcases
    rcases Nat.lt_or_ge c.1 n with hlt | hge
    · exact hchecks c (List.mem_flatMap.2 ⟨c, hc, by simp [WeftOne.claimChecks, hlt]⟩)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
      have hb := hcases.resolve_left hge.not_gt
      have hlt' : ¬n + j < n := by omega
      rcases hg : gates[j]? with _ | g
      · simp [WeftOne.gateAt, hj, List.getD_eq_getElem?_getD, hg, WeftOne.claimable] at hb
      rw [hj, WeftOne.gateAt_add hg] at hb
      rw [hj, WeftOne.getD_evalCode_eq_iff_of_claimable h hx hg hb]
      exact fun c' hc' => hchecks (c', c.2)
        (List.mem_flatMap.2 ⟨c, hc,
          by simp [WeftOne.claimChecks, hj, WeftOne.gateAt_add hg, hb, hlt', hc']⟩)
  simp only [claimsValid2, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  exact (approx_some.1 (hvalid.1 ▸ WeftOne.approx_override h hx hcl o)).symm

private theorem kleeneAnd_ne_none_of_forall {l : List (Option Bool)} (h : ∀ y ∈ l, y ≠ none) :
    kleeneAnd l ≠ none := by
  unfold kleeneAnd
  by_cases hfalse : some false ∈ l
  · simp [hfalse]
  · simp only [hfalse, ↓reduceIte]
    have hall : (l.all fun x => x == some true) = true := by
      rw [List.all_eq_true]
      intro y hy
      obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 (h y hy)
      cases b
      · exact absurd hy hfalse
      · rfl
    simp [hall]

private theorem kleeneOr_ne_none_of_forall {l : List (Option Bool)} (h : ∀ y ∈ l, y ≠ none) :
    kleeneOr l ≠ none := by
  unfold kleeneOr
  by_cases htrue : some true ∈ l
  · simp [htrue]
  · simp only [htrue, ↓reduceIte]
    have hall : (l.all fun x => x == some false) = true := by
      rw [List.all_eq_true]
      intro y hy
      obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 (h y hy)
      cases b
      · rfl
      · exact absurd hy htrue
    simp [hall]

private theorem exists_claims2 {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {w : ℕ} (hw : w < n + gates.length)
    (hwd : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
      (List.replicate n 0) gates).getD w 0 ≤ 2)
    (hdp : (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
      (List.replicate n 0) gates).getD w 0 ≤ d) :
    ∃ cl : List (ℕ × Bool),
      cl.length ≤ 2 ^ (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
        (List.replicate n 0) gates).getD w 0 ∧
      (∀ c ∈ cl, c.1 < n + gates.length ∧
        (evalCode Unbounded.interpretation false x gates).getD c.1 false = c.2) ∧
      (∀ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
        e.1 < n + gates.length ∧
        (wireWefts n gates).getD e.1 2 ≤ 1 ∧
        (wireDepths d n gates).getD e.1 (d + 1) ≤ d) ∧
      ∀ claims : List (ℕ × Bool), cl ⊆ claims →
        (∀ c ∈ claims, (evalCode Unbounded.interpretation false x gates).getD c.1 false = c.2) →
        (kleeneEval (WeftOne.claimInputs n claims)
          (WeftOne.overrideGates n claims gates)).getD w none ≠ none := by
  have hρ (claims : List (ℕ × Bool)) := WeftOne.length_claimInputs n claims
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hwn | hwn
    · refine ⟨[(w, (evalCode Unbounded.interpretation false x gates).getD w false)],
        by simpa using Nat.one_le_two_pow,
        fun c hc => ?_, fun e he => ?_, fun claims hsub _ => ?_⟩
      · exact List.mem_singleton.1 hc ▸ ⟨hw, rfl⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, WeftOne.claimChecks, hwn,
          ↓reduceIte, List.mem_singleton] at he
        subst he
        refine ⟨hw, ?_, ?_⟩
        · rw [getD_wireWefts_eq h hw, getD_evalCode_of_lt _ _ _ _ (by simp [hwn])]
          simp [List.getD_eq_getElem?_getD, hwn]
        · rw [getD_wireDepths_eq h hw, getD_evalCode_of_lt _ _ _ _ (by simp [hwn])]
          simp [List.getD_eq_getElem?_getD, hwn]
      · have hmem := hsub (List.mem_singleton_self _)
        rw [getD_kleeneEval_of_lt _ _ (by rw [hρ]; exact hwn), WeftOne.getD_claimInputs _ hwn,
          WeftOne.claimInput]
        split_ifs <;> try exact Option.some_ne_none _
        cases hb : (evalCode Unbounded.interpretation false x gates).getD w false <;>
          rw [hb] at hmem <;> contradiction
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hwn
    obtain ⟨g, hg, hlen, hlt⟩ := gate_of_isCodeFrom j h (by omega)
    have hwdc : ∀ c ∈ g.2, (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
        (List.replicate n 0) gates).getD c 0 + largeGateCost Unbounded.signature g.1 ≤ 2 :=
      fun c hc => (getD_evalCode_depth_le _ h hg hc).trans hwd
    have hdpc : ∀ c ∈ g.2,
        (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 (List.replicate n 0)
          gates).getD c 0 + 1 ≤
          (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 (List.replicate n 0)
            gates).getD (n + j) 0 :=
      fun c hc => getD_evalCode_depth_le 1 h hg hc
    have hcw : ∀ c ∈ g.2, c < n + j := fun c hc => by have := hlt c hc; omega
    set v := evalCode Unbounded.interpretation false x gates
    by_cases hlarge : 2 < g.2.length
    · have hcost : largeGateCost Unbounded.signature g.1 = 1 := by
        unfold largeGateCost
        have hgt : 2 < Unbounded.signature.Arity g.1 := by change 2 < g.1.arity; omega
        simp [hgt]
      obtain ⟨b0, hb0⟩ : ∃ b0, WeftOne.claimable g = some b0 := by
        obtain ⟨_ | _ | _, args⟩ := g
        · exact absurd (hlarge : 2 < args.length) (by rw [show args.length = 1 from hlen]; decide)
        all_goals exact ⟨_, rfl⟩
      by_cases hvb : v.getD (n + j) false = b0
      · refine ⟨[(n + j, b0)], ?_, fun c hc => ?_, fun e he => ?_, fun claims hsub _ => ?_⟩
        · simpa only [List.length_singleton] using Nat.one_le_two_pow
        · rw [List.mem_singleton] at hc; subst hc; exact ⟨hw, hvb⟩
        · have hnj : ¬n + j < n := Nat.not_lt.2 (Nat.le_add_right n j)
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, WeftOne.claimChecks,
            hnj, WeftOne.gateAt_add hg, hb0, ↓reduceIte, List.mem_map] at he
          obtain ⟨c, hc, rfl⟩ := he
          have hclt : c < n + gates.length := by have := hcw c hc; omega
          refine ⟨hclt, ?_, ?_⟩
          · rw [getD_wireWefts_eq h hclt]
            have := hwdc c hc; omega
          · rw [getD_wireDepths_eq h hclt]
            have := hdpc c hc; omega
        · have hmem := hsub (List.mem_singleton_self _)
          rw [WeftOne.getD_kleeneEval_overrideGates h (hρ claims) claims hg]
          cases b0 <;> simp [hb0, hmem]
      · obtain ⟨c, hc, hvc⟩ : ∃ c ∈ g.2, v.getD c false = !b0 := by
          by_contra! hcon
          exact hvb ((WeftOne.getD_evalCode_eq_iff_of_claimable h hx hg hb0).2 fun c hc => by
            cases b0 <;> simpa using hcon c hc)
        obtain ⟨cl, hcl_len, hcl_corr, hcl_chk, hcl_fin⟩ := ih c (hcw c hc)
          (by have := hcw c hc; omega) (by have := hwdc c hc; omega)
          (by have := hdpc c hc; omega)
        refine ⟨cl,
          hcl_len.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by have := hdpc c hc; omega)),
          hcl_corr, hcl_chk, fun claims hsub hcorr => ?_⟩
        rw [WeftOne.getD_kleeneEval_overrideGates h (hρ claims) claims hg]
        split_ifs
        · exact Option.some_ne_none _
        · exact Option.some_ne_none _
        · have hce := WeftOne.getD_kleeneEval_overrideGates_eq h hx hcorr
            (hcl_fin claims hsub hcorr)
          have hmem_map : some (!b0) ∈ g.2.map
              ((kleeneEval (WeftOne.claimInputs n claims)
                (WeftOne.overrideGates n claims gates)).getD · none) :=
            List.mem_map.2 ⟨c, hc, hce.trans (congrArg some hvc)⟩
          rcases g with ⟨_ | m | m, args⟩
          · simp [WeftOne.claimable] at hb0
          · obtain rfl := Option.some.inj hb0
            rw [kleeneOp, kleeneAnd_of_mem hmem_map]; exact Option.some_ne_none _
          · obtain rfl := Option.some.inj hb0
            rw [kleeneOp, kleeneOr_of_mem hmem_map]; exact Option.some_ne_none _
    · have hsmall : g.2.length ≤ 2 := Nat.le_of_not_lt hlarge
      have hrec : ∀ c ∈ g.2, ∃ cl : List (ℕ × Bool),
          cl.length ≤ 2 ^ ((evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
            (List.replicate n 0) gates).getD (n + j) 0 - 1) ∧
          (∀ e ∈ cl, e.1 < n + gates.length ∧ v.getD e.1 false = e.2) ∧
          (∀ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
            e.1 < n + gates.length ∧
            (wireWefts n gates).getD e.1 2 ≤ 1 ∧
            (wireDepths d n gates).getD e.1 (d + 1) ≤ d) ∧
          ∀ claims : List (ℕ × Bool), cl ⊆ claims →
            (∀ e ∈ claims, v.getD e.1 false = e.2) →
            (kleeneEval (WeftOne.claimInputs n claims)
              (WeftOne.overrideGates n claims gates)).getD c none ≠ none := by
        intro c hc
        obtain ⟨cl, hlen', hcorr', hchk', hfin'⟩ := ih c (hcw c hc)
          (by have := hcw c hc; omega) (by have := hwdc c hc; omega)
          (by have := hdpc c hc; omega)
        exact ⟨cl, hlen'.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by have := hdpc c hc; omega)),
          hcorr', hchk', hfin'⟩
      have hpos : 1 ≤ (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
          (List.replicate n 0) gates).getD (n + j) 0 := by
        have := cost_le_getD_evalCode_depth (σ := Unbounded.signature) 1 h hg
        simpa using this
      have hkleene_all : ∀ (claims : List (ℕ × Bool)),
          (∀ c ∈ g.2, (kleeneEval (WeftOne.claimInputs n claims)
            (WeftOne.overrideGates n claims gates)).getD c none ≠ none) →
          (kleeneEval (WeftOne.claimInputs n claims)
            (WeftOne.overrideGates n claims gates)).getD (n + j) none ≠ none := by
        intro claims hall
        rw [WeftOne.getD_kleeneEval_overrideGates h (hρ claims) claims hg]
        split_ifs
        · exact Option.some_ne_none _
        · exact Option.some_ne_none _
        · have hall' : ∀ y ∈ g.2.map ((kleeneEval (WeftOne.claimInputs n claims)
              (WeftOne.overrideGates n claims gates)).getD · none), y ≠ none := by
            intro y hy
            obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
            exact hall c hc
          rcases g with ⟨_ | m | m, args⟩
          · rcases args with _ | ⟨a, _ | ⟨b, l⟩⟩
            · simp [Unbounded.Op.arity] at hlen
            · have ha := hall a (List.mem_cons_self ..)
              simp only [List.map_cons, List.map_nil, kleeneOp]
              obtain ⟨bv, hbv⟩ := Option.ne_none_iff_exists'.1 ha
              rw [hbv]; exact Option.some_ne_none _
            · simp [Unbounded.Op.arity] at hlen
          · exact kleeneAnd_ne_none_of_forall hall'
          · exact kleeneOr_ne_none_of_forall hall'
      rcases hargs : g.2 with _ | ⟨c1, _ | ⟨c2, l⟩⟩
      · refine ⟨[], Nat.zero_le _, by simp, by simp, fun claims _ _ =>
          hkleene_all claims (by simp [hargs])⟩
      · obtain ⟨cl1, hlen1, hcorr1, hchk1, hfin1⟩ := hrec c1 (by simp [hargs])
        refine ⟨cl1, hlen1.trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le _ _)),
          hcorr1, hchk1, fun claims hsub hcorr => hkleene_all claims fun c hc => ?_⟩
        rw [hargs, List.mem_singleton] at hc; subst hc
        exact hfin1 claims hsub hcorr
      · rcases l with _ | ⟨c3, l'⟩
        · obtain ⟨cl1, hlen1, hcorr1, hchk1, hfin1⟩ := hrec c1 (by simp [hargs])
          obtain ⟨cl2, hlen2, hcorr2, hchk2, hfin2⟩ := hrec c2 (by simp [hargs])
          refine ⟨cl1 ++ cl2, ?_, ?_, ?_,
            fun claims hsub hcorr => hkleene_all claims fun c hc => ?_⟩
          · rw [List.length_append]
            have hpow : 2 ^ ((evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
                (List.replicate n 0) gates).getD (n + j) 0 - 1) +
                2 ^ ((evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
                (List.replicate n 0) gates).getD (n + j) 0 - 1) =
                2 ^ (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
                (List.replicate n 0) gates).getD (n + j) 0 := by
              rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hpos]
            omega
          · intro e he
            rcases List.mem_append.1 he with h1 | h2
            exacts [hcorr1 e h1, hcorr2 e h2]
          · intro e he
            rw [List.flatMap_append, List.mem_append] at he
            rcases he with h1 | h2
            exacts [hchk1 e h1, hchk2 e h2]
          · rw [hargs, List.mem_cons, List.mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact hfin1 claims (fun e he => hsub (List.mem_append_left cl2 he)) hcorr
            · exact hfin2 claims (fun e he => hsub (List.mem_append_right cl1 he)) hcorr
        · simp [hargs] at hsmall

private theorem exists_mem_certs2_circuit {d n : ℕ} (c : Circuit Unbounded.signature n 1)
    (hw : c.weft ≤ 2) (hd : c.depth ≤ d) (x : BitString n)
    (hx : c.eval Unbounded.interpretation x 0 = true) :
    ∃ cl ∈ certs2 d n c.code.1 (c.outputs 0).toNat,
      ∀ e ∈ cl.flatMap (WeftOne.claimChecks n c.code.1),
        (evalCode Unbounded.interpretation false (List.ofFn x) c.code.1).getD e.1 false = e.2 := by
  rw [c.eval_eq_getD Unbounded.interpretation false] at hx
  have hwd : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
      (List.replicate n 0) c.code.1).getD (c.outputs 0).toNat 0 ≤ 2 := by
    simpa only [Circuit.getD_evalCode_depthInterpretation] using c.weft_le_iff.1 hw 0
  have hdp : (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
      (List.replicate n 0) c.code.1).getD (c.outputs 0).toNat 0 ≤ d := by
    simpa only [Circuit.getD_evalCode_depthInterpretation] using
      (c.wireDepthsWith_outputs_le_depthWith 1 0).trans (c.depthWith_one.trans_le hd)
  obtain ⟨cl, hlen, hcorr, hchk, hne⟩ :=
    exists_claims2 c.isCodeFrom_code List.length_ofFn (c.toNat_outputs_lt 0) hwd hdp
  have hval : (kleeneEval (WeftOne.claimInputs n cl)
      (WeftOne.overrideGates n cl c.code.1)).getD (c.outputs 0).toNat none = some true := by
    rw [← hx]
    exact WeftOne.getD_kleeneEval_overrideGates_eq c.isCodeFrom_code List.length_ofFn
      (fun e he => (hcorr e he).2) (hne cl (List.Subset.refl cl) fun e he => (hcorr e he).2)
  refine ⟨cl, mem_certs2.2 ⟨hlen.trans (Nat.pow_le_pow_right Nat.zero_lt_two hdp),
    fun e he => (hcorr e he).1, ?_⟩,
    WeftOne.checks_correct c.isCodeFrom_code List.length_ofFn fun e he => (hcorr e he).2⟩
  simp only [claimsValid2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨hval, fun e he => ⟨⟨(hchk e he).1, (hchk e he).2.1⟩, (hchk e he).2.2⟩⟩

/-! ### Reduction Construction `WCS 2 d` → `HittingSet` and Correctness -/

/-- Elements corresponding to brackets in `BList` whose index list equals `C`, shifted by `M2`. -/
@[expose] def bracketGroup (M2 : ℕ) (BList : List (List (ℕ × ℕ))) (C : List ℕ) : List ℕ :=
  ((List.range BList.length).filter fun b =>
    decide ((BList.getD b []).map Prod.fst = C)).map (M2 + ·)

theorem bracketGroup_eq_map_filter (M2 : ℕ) (BList : List (List (ℕ × ℕ))) (C : List ℕ) :
    bracketGroup M2 BList C =
      ((List.range BList.length).filter fun b =>
        decide ((BList.getD b []).map Prod.fst = C)).map (M2 + ·) := rfl

/-- Core reduction from a weft-2, depth-`d` circuit and weight `k` to a `HittingSetInstance`. -/
@[expose] def wcs2ToHittingSetCore (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o k : ℕ) :
    HittingSetInstance :=
  let kk := min (n + 1) k
  let C2 := certs2 d n gates o
  let M2 := C2.length
  let IList := indexLists d kk
  let BList := brackets d n kk
  let MB := BList.length
  let certGroup : List ℕ := List.range M2
  let bracketGroups : List (List ℕ) := IList.map (bracketGroup M2 BList)
  let compatSets : List (List ℕ) :=
    (List.range MB).flatMap fun b1 =>
      (List.range MB).flatMap fun b2 =>
        if consistent (BList.getD b1 []) (BList.getD b2 []) then []
        else
          let g1 := (bracketGroup M2 BList ((BList.getD b1 []).map Prod.fst)).filter
            fun x => decide (x ≠ M2 + b1)
          let g2 := (bracketGroup M2 BList ((BList.getD b2 []).map Prod.fst)).filter
            fun x => decide (x ≠ M2 + b2)
          [g1 ++ g2]
  let verifySets : List (List ℕ) :=
    (List.range M2).flatMap fun a =>
      let K := C2.getD a []
      let otherCerts := (List.range M2).filter fun a' => decide (a' ≠ a)
      (K.flatMap (WeftOne.claimChecks n gates)).flatMap fun e =>
        (certs1Val d n gates e.1 (!e.2)).map fun cl' =>
          otherCerts ++
            ((List.range MB).filter fun b => refutes n kk gates cl' (BList.getD b [])).map (M2 + ·)
  ⟨M2 + MB, [certGroup] ++ bracketGroups ++ compatSets ++ verifySets, 1 + IList.length⟩

/-- Reduction from `WCS 2 d` to `HittingSet`. -/
@[expose] def wcs2ToHittingSet {d : ℕ} (x : WCSInstance 2 d) : HittingSetInstance :=
  wcs2ToHittingSetCore d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
    (x.circuit.toCircuit.2.outputs 0).toNat x.weight

theorem wcs2ToHittingSet_eq_core {d : ℕ} (x : WCSInstance 2 d) :
    wcs2ToHittingSet x =
      wcs2ToHittingSetCore d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0) x.weight := by
  simp [wcs2ToHittingSet, Circuit.code]

/-- The parameter of `wcs2ToHittingSet x` depends only on `x.weight` and `d`. -/
theorem wcs2ToHittingSet_bound_le (d : ℕ) (x : WCSInstance 2 d) :
    (wcs2ToHittingSet x).bound ≤ (x.weight + 1) ^ 2 ^ (d + 1) + 1 := by
  have hlen := List.length_listsUpTo_le
    (List.range (min (x.circuit.toCircuit.1 + 1) x.weight)) (2 ^ (d + 1))
  rw [List.length_range] at hlen
  have hpow := Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.min_le_right (x.circuit.toCircuit.1 + 1) x.weight) 1) (2 ^ (d + 1))
  simp only [wcs2ToHittingSet, wcs2ToHittingSetCore, indexLists]
  omega

private theorem exists_strictMonoOn_enum_local (T : Finset ℕ) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio T.card) ∧
      ∀ s, s ∈ T ↔ ∃ i < T.card, u i = s := by
  classical
  let e := T.orderEmbOfFin rfl
  refine ⟨fun j => if h : j < T.card then e ⟨j, h⟩ else 0, ?_, fun s => ?_⟩
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simp only [hi, hj, dite_true]
    exact e.strictMono (Fin.mk_lt_mk.2 hij)
  · constructor
    · intro hs
      obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin T rfl ▸ hs : s ∈ Set.range e)
      exact ⟨i.1, i.2, by simp only [i.2, dite_true, Fin.eta]; exact hi⟩
    · rintro ⟨i, hi, rfl⟩
      simp only [hi, dite_true]
      exact Finset.orderEmbOfFin_mem T rfl _

private def selectedInput (n kk : ℕ) (u : ℕ → ℕ) : BitString n :=
  fun i => decide (∃ j < kk, u j = i.1)

private theorem weight_selectedInput {n kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    (hun : ∀ j < kk, u j < n) : BitString.weight (selectedInput n kk u) = kk := by
  classical
  have himg : (Finset.univ.filter fun i : Fin n => selectedInput n kk u i = true).map
      Fin.valEmbedding = (Finset.range kk).image u := by
    ext s
    simp only [selectedInput, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_image, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨i, ⟨j, hj, hji⟩, rfl⟩
      exact ⟨j, hj, hji⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨u j, hun j hj⟩, ⟨j, hj, rfl⟩, rfl⟩
  have hinj : Set.InjOn u ↑(Finset.range kk) := Finset.coe_range kk ▸ hu.injOn
  rw [BitString.weight, ← Finset.card_map Fin.valEmbedding, himg,
    Finset.card_image_of_injOn hinj, Finset.card_range]

private theorem exists_eq_selectedInput {n k : ℕ} (x : BitString n) (hk : BitString.weight x = k) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio k) ∧ (∀ j < k, u j < n) ∧ x = selectedInput n k u := by
  classical
  set T : Finset ℕ := (Finset.univ.filter fun i : Fin n => x i = true).map Fin.valEmbedding
    with hTdef
  have hmemT : ∀ s, s ∈ T ↔ ∃ h : s < n, x ⟨s, h⟩ = true := by
    intro s
    simp only [hTdef, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩
    · rintro ⟨h, hs⟩; exact ⟨⟨s, h⟩, hs, rfl⟩
  have hTcard : T.card = k := by rw [hTdef, Finset.card_map, ← hk]; rfl
  obtain ⟨u, hu, hTu⟩ := exists_strictMonoOn_enum_local T
  rw [hTcard] at hu hTu
  refine ⟨u, hu, fun j hj => ((hmemT (u j)).1 ((hTu (u j)).2 ⟨j, hj, rfl⟩)).1, ?_⟩
  funext i
  simp only [selectedInput, ← hTu, hmemT, Fin.eta, exists_prop_of_true i.2]
  cases x i <;> rfl

private theorem getD_ofFn_selectedInput {n kk : ℕ} (u : ℕ → ℕ) {s : ℕ} (hs : s < n) :
    (List.ofFn (selectedInput n kk u)).getD s false = decide (∃ j < kk, u j = s) := by
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
  rfl

/-- **Correctness of `wcs2ToHittingSet`**: a weft-2, depth-`d` circuit has a weight-`k` satisfying
assignment if and only if `wcs2ToHittingSet x ∈ HittingSet`. -/
theorem wcs2ToHittingSet_mem_iff {d : ℕ} (x : WCSInstance 2 d) :
    x ∈ WCS 2 d ↔ wcs2ToHittingSet x ∈ HittingSet := by
  classical
  obtain ⟨⟨⟨n, c⟩, hw, hd⟩, k⟩ := x
  rw [mem_WCS, mem_HittingSet]
  simp only [wcs2ToHittingSet, wcs2ToHittingSetCore]
  set kk := min (n + 1) k
  set gates := c.code.1
  set o := (c.outputs 0).toNat
  set C2 := certs2 d n gates o
  set M2 := C2.length
  set IList := indexLists d kk
  set BList := brackets d n kk
  set MB := BList.length
  constructor
  · rintro ⟨y, hyw, hyeval⟩
    have hkn : k ≤ n := hyw ▸ BitString.weight_le_length y
    have hkk : kk = k := min_eq_right (by omega)
    obtain ⟨u, hu, hun, rfl⟩ := exists_eq_selectedInput y hyw
    obtain ⟨K, hKC2, hKchecks⟩ := exists_mem_certs2_circuit c hw hd _ hyeval
    obtain ⟨a0, ha0lt', ha0eq⟩ := List.getElem_of_mem hKC2
    have ha0lt : a0 < M2 := ha0lt'
    have hKget : C2.getD a0 [] = K := by rw [List.getD_eq_getElem _ _ ha0lt]; exact ha0eq
    let B : List ℕ → List (ℕ × ℕ) := fun C => C.map fun j => (j, u j)
    have hBmem : ∀ C ∈ IList, ∃ b < MB, BList.getD b [] = B C := by
      intro C hC
      obtain ⟨hlen, hlt⟩ := mem_indexLists.1 hC
      have hBin : B C ∈ BList := mem_brackets.2 ⟨by simpa [B] using hlen, fun p hp => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
        exact ⟨hlt j hj, hun j (hkk ▸ hlt j hj)⟩⟩
      obtain ⟨b, hblt, hbeq⟩ := List.getElem_of_mem hBin
      exact ⟨b, hblt, by rw [List.getD_eq_getElem _ _ hblt]; exact hbeq⟩
    choose bOf hbOflt hbOfeq using hBmem
    let X : Finset ℕ := insert a0
      (IList.toFinset.attach.image fun C => M2 + bOf C.1 (List.mem_toFinset.1 C.2))
    have hXlt : ∀ z ∈ X, z < M2 + MB := by
      intro z hz
      simp only [X, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hz
      rcases hz with rfl | ⟨C, hC, rfl⟩
      · omega
      · have := hbOflt C (List.mem_toFinset.1 hC); omega
    have hXcard : X.card ≤ 1 + IList.length := by
      calc X.card ≤ 1 + (IList.toFinset.attach.image fun C =>
              M2 + bOf C.1 (List.mem_toFinset.1 C.2)).card :=
            (Finset.card_insert_le _ _).trans (by omega)
        _ ≤ 1 + IList.toFinset.attach.card := Nat.add_le_add_left Finset.card_image_le 1
        _ = 1 + IList.toFinset.card := by rw [Finset.card_attach]
        _ ≤ 1 + IList.length := Nat.add_le_add_left (List.toFinset_card_le _) 1
    refine ⟨X, hXlt, hXcard, fun S hS => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hS
    rcases hS with ((rfl | hbg) | hcomp) | hver
    · exact ⟨a0, Finset.mem_insert_self _ _, List.mem_range.2 ha0lt⟩
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hbg
      refine ⟨M2 + bOf C hC, ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2
          ⟨⟨C, List.mem_toFinset.2 hC⟩, Finset.mem_attach _ _, rfl⟩)
      · simp only [bracketGroup, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
        refine ⟨bOf C hC, ⟨hbOflt C hC, ?_⟩, rfl⟩
        rw [hbOfeq C hC]
        exact List.map_map.trans (List.map_id C)
    · obtain ⟨b1, hb1, hS2⟩ := List.mem_flatMap.1 hcomp
      obtain ⟨b2, hb2, hS3⟩ := List.mem_flatMap.1 hS2
      split_ifs at hS3 with hcons
      · simp at hS3
      rw [List.mem_singleton] at hS3
      subst hS3
      rw [List.mem_range] at hb1 hb2
      have hC1 : (BList.getD b1 []).map Prod.fst ∈ IList := by
        have hPmem : BList.getD b1 [] ∈ BList := by
          rw [List.getD_eq_getElem _ _ hb1]; exact List.getElem_mem hb1
        have hP := mem_brackets.1 hPmem
        exact mem_indexLists.2 ⟨by simpa using hP.1, fun j hj => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj; exact (hP.2 p hp).1⟩
      have hC2 : (BList.getD b2 []).map Prod.fst ∈ IList := by
        have hPmem : BList.getD b2 [] ∈ BList := by
          rw [List.getD_eq_getElem _ _ hb2]; exact List.getElem_mem hb2
        have hP := mem_brackets.1 hPmem
        exact mem_indexLists.2 ⟨by simpa using hP.1, fun j hj => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj; exact (hP.2 p hp).1⟩
      set C1 := (BList.getD b1 []).map Prod.fst
      set C2' := (BList.getD b2 []).map Prod.fst
      by_cases h1 : bOf C1 hC1 = b1
      · by_cases h2 : bOf C2' hC2 = b2
        · exfalso
          have hok : consistent (BList.getD b1 []) (BList.getD b2 []) = true := by
            rw [← h1, hbOfeq C1 hC1, ← h2, hbOfeq C2' hC2, consistent_iff]
            intro p hp q hq
            obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
            obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
            rw [pairOk_iff]
            have hi' : i < k := hkk ▸ (mem_indexLists.1 hC1).2 i hi
            have hj' : j < k := hkk ▸ (mem_indexLists.1 hC2).2 j hj
            exact ⟨(hu.injOn.eq_iff hi' hj').symm,
              (hu.lt_iff_lt (Set.mem_Iio.2 hi') (Set.mem_Iio.2 hj')).symm⟩
          exact hcons hok
        · refine ⟨M2 + bOf C2' hC2, Finset.mem_insert_of_mem (Finset.mem_image.2
            ⟨⟨C2', List.mem_toFinset.2 hC2⟩, Finset.mem_attach _ _, rfl⟩),
            List.mem_append_right _ ?_⟩
          simp only [List.mem_filter, bracketGroup, List.mem_map, List.mem_range,
            decide_eq_true_eq, ne_eq]
          refine ⟨⟨bOf C2' hC2, ⟨hbOflt C2' hC2, ?_⟩, rfl⟩, by omega⟩
          rw [hbOfeq C2' hC2]
          exact List.map_map.trans (List.map_id C2')
      · refine ⟨M2 + bOf C1 hC1, Finset.mem_insert_of_mem (Finset.mem_image.2
          ⟨⟨C1, List.mem_toFinset.2 hC1⟩, Finset.mem_attach _ _, rfl⟩),
          List.mem_append_left _ ?_⟩
        simp only [List.mem_filter, bracketGroup, List.mem_map, List.mem_range,
          decide_eq_true_eq, ne_eq]
        refine ⟨⟨bOf C1 hC1, ⟨hbOflt C1 hC1, ?_⟩, rfl⟩, by omega⟩
        rw [hbOfeq C1 hC1]
        exact List.map_map.trans (List.map_id C1)
    · obtain ⟨a, ha, hS1⟩ := List.mem_flatMap.1 hver
      obtain ⟨e, he, hS2⟩ := List.mem_flatMap.1 hS1
      obtain ⟨cl', hcl', rfl⟩ := List.mem_map.1 hS2
      by_cases haeq : a = a0
      · subst haeq
        rw [hKget] at he
        have heval_e : (evalCode Unbounded.interpretation false (List.ofFn (selectedInput n k u))
            gates).getD e.1 false = e.2 := hKchecks e he
        have hnotall : ¬ ∀ ch ∈ cl'.flatMap (WeftOne.claimChecks n gates),
            (evalCode Unbounded.interpretation false (List.ofFn (selectedInput n k u))
              gates).getD ch.1 false = ch.2 := by
          intro hall
          have hbad := eval_of_claimsValid1Val c.isCodeFrom_code (mem_certs1Val.1 hcl').2.2
            List.length_ofFn hall
          rw [heval_e] at hbad
          cases e.2 <;> simp at hbad
        push Not at hnotall
        obtain ⟨ch, hchmem, hchfail⟩ := hnotall
        have hsd : (WeftOne.smallDepths d n gates).getD ch.1 (d + 1) ≤ d := by
          have hv := (mem_certs1Val.1 hcl').2.2
          simp only [claimsValid1Val, Bool.and_eq_true, List.all_eq_true,
            decide_eq_true_eq] at hv
          exact hv.2 ch hchmem
        obtain ⟨Sdet, hScard, hSlt, hSdet⟩ :=
          WeftOne.exists_determining c.isCodeFrom_code hsd le_rfl
        obtain ⟨J, hJcard, hJlt, hJknow⟩ := exists_cover hu Sdet
        have hJlen : J.toList.length ≤ 2 ^ (d + 1) := by
          rw [Finset.length_toList, pow_succ, mul_comm]
          exact hJcard.trans (Nat.mul_le_mul_left 2 hScard)
        have hJmem : J.toList ∈ IList := mem_indexLists.2
          ⟨hJlen, fun j hj => hkk.symm ▸ hJlt j (Finset.mem_toList.1 hj)⟩
        set P := B J.toList
        have hPu : ∀ p ∈ P, p.1 < k ∧ p.2 = u p.1 := by
          intro p hp
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
          exact ⟨hJlt j (Finset.mem_toList.1 hj), rfl⟩
        have hJP : ∀ j ∈ J, (j, u j) ∈ P := fun j hj =>
          List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩
        have hdet := hSdet (List.ofFn (selectedInput n k u)) (knowList n kk P)
            List.length_ofFn (length_knowList n kk P) fun s hs => by
          rw [getD_knowList P (hSlt s hs), getD_ofFn_selectedInput u (hSlt s hs), hkk]
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hJknow P hJP s hs)
          rw [hb, know_sound hu hPu hb]
        have href : refutes n kk gates cl' P = true := by
          rw [refutes, List.any_eq_true]
          refine ⟨ch, hchmem, ?_⟩
          rw [hdet, beq_iff_eq]
          congr 1
          cases h1 : (evalCode Unbounded.interpretation false (List.ofFn (selectedInput n k u))
              gates).getD ch.1 false <;> cases h2 : ch.2 <;> simp_all
        refine ⟨M2 + bOf J.toList hJmem, Finset.mem_insert_of_mem (Finset.mem_image.2
          ⟨⟨J.toList, List.mem_toFinset.2 hJmem⟩, Finset.mem_attach _ _, rfl⟩),
          List.mem_append_right _ ?_⟩
        simp only [List.mem_map, List.mem_filter, List.mem_range]
        exact ⟨bOf J.toList hJmem,
          ⟨hbOflt J.toList hJmem, by rw [hbOfeq J.toList hJmem]; exact href⟩, rfl⟩
      · refine ⟨a0, Finset.mem_insert_self _ _, List.mem_append_left _ ?_⟩
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨ha0lt, Ne.symm haeq⟩
  · rintro ⟨X, hXlt, hXcard, hhit⟩
    let lbl : ℕ → Option (List ℕ) := fun z =>
      if z < M2 then none else some ((BList.getD (z - M2) []).map Prod.fst)
    have hnone : none ∈ X.image lbl := by
      obtain ⟨z, hzX, hzmem⟩ := hhit (List.range M2) (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))))
      rw [List.mem_range] at hzmem
      exact Finset.mem_image.2 ⟨z, hzX, by simp [lbl, hzmem]⟩
    have hsome : ∀ C ∈ IList, some C ∈ X.image lbl := by
      intro C hC
      obtain ⟨z, hzX, hzmem⟩ := hhit (bracketGroup M2 BList C)
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.2 ⟨C, hC, rfl⟩))))
      simp only [bracketGroup, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hzmem
      obtain ⟨b, ⟨_, hbeq⟩, rfl⟩ := hzmem
      refine Finset.mem_image.2 ⟨M2 + b, hzX, ?_⟩
      have hnot : ¬M2 + b < M2 := by omega
      simp only [lbl, hnot, ↓reduceIte, Nat.add_sub_cancel_left, hbeq]
    let target : Finset (Option (List ℕ)) := insert none (IList.toFinset.image some)
    have htsub : target ⊆ X.image lbl := by
      intro t ht
      simp only [target, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at ht
      rcases ht with rfl | ⟨C, hC, rfl⟩
      exacts [hnone, hsome C hC]
    have htcard : target.card = 1 + IList.length := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective _),
        List.toFinset_card_of_nodup (nodup_indexLists d kk), add_comm]
    have hcard_eq : (X.image lbl).card = X.card := by
      have h1 : 1 + IList.length ≤ (X.image lbl).card := htcard ▸ Finset.card_le_card htsub
      have h2 : (X.image lbl).card ≤ X.card := Finset.card_image_le
      omega
    have hinj : Set.InjOn lbl ↑X := Finset.injOn_of_card_image_eq hcard_eq
    obtain ⟨a0, ha0X, ha0lbl⟩ := Finset.mem_image.1 hnone
    have ha0lt : a0 < M2 := by
      by_contra hge
      simp [lbl, hge] at ha0lbl
    have ha0_uniq : ∀ z ∈ X, z < M2 → z = a0 := fun z hz hlt =>
      hinj hz ha0X (by simp [lbl, hlt, ha0lt])
    have hcover : ∀ C ∈ IList, ∃ b < MB, M2 + b ∈ X ∧ (BList.getD b []).map Prod.fst = C := by
      intro C hC
      obtain ⟨z, hzX, hzlbl⟩ := Finset.mem_image.1 (hsome C hC)
      have hzge : ¬z < M2 := by
        intro hlt; simp [lbl, hlt] at hzlbl
      have hzlt : z < M2 + MB := hXlt z hzX
      refine ⟨z - M2, by omega, by rwa [Nat.add_sub_of_le (by omega)], ?_⟩
      simpa [lbl, hzge] using hzlbl
    have huniq_b : ∀ {b1 b2 : ℕ}, M2 + b1 ∈ X → M2 + b2 ∈ X →
        (BList.getD b1 []).map Prod.fst = (BList.getD b2 []).map Prod.fst → b1 = b2 := by
      intro b1 b2 h1 h2 heq
      have hnot1 : ¬M2 + b1 < M2 := by omega
      have hnot2 : ¬M2 + b2 < M2 := by omega
      have hlbl : lbl (M2 + b1) = lbl (M2 + b2) := by
        simp only [lbl, hnot1, hnot2, ↓reduceIte, Nat.add_sub_cancel_left, heq]
      have := hinj h1 h2 hlbl
      omega
    have hcompat : ∀ {b1 b2 : ℕ}, b1 < MB → b2 < MB → M2 + b1 ∈ X → M2 + b2 ∈ X →
        consistent (BList.getD b1 []) (BList.getD b2 []) = true := by
      intro b1 b2 hb1 hb2 h1 h2
      by_contra hbad
      have hfalse : consistent (BList.getD b1 []) (BList.getD b2 []) = false :=
        Bool.eq_false_iff.2 hbad
      have hmem_comp : ((bracketGroup M2 BList ((BList.getD b1 []).map Prod.fst)).filter
          fun x => decide (x ≠ M2 + b1)) ++
          ((bracketGroup M2 BList ((BList.getD b2 []).map Prod.fst)).filter
          fun x => decide (x ≠ M2 + b2)) ∈
          ((List.range MB).flatMap fun b1 =>
            (List.range MB).flatMap fun b2 =>
              if consistent (BList.getD b1 []) (BList.getD b2 []) then []
              else
                [(bracketGroup M2 BList ((BList.getD b1 []).map Prod.fst)).filter
                    (fun x => decide (x ≠ M2 + b1)) ++
                  (bracketGroup M2 BList ((BList.getD b2 []).map Prod.fst)).filter
                    (fun x => decide (x ≠ M2 + b2))]) := by
        refine List.mem_flatMap.2 ⟨b1, List.mem_range.2 hb1,
          List.mem_flatMap.2 ⟨b2, List.mem_range.2 hb2, ?_⟩⟩
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
      obtain ⟨z, hzX, hzmem⟩ := hhit _ (List.mem_append_left _ (List.mem_append_right _ hmem_comp))
      rcases List.mem_append.1 hzmem with hz1 | hz2
      · simp only [List.mem_filter, bracketGroup, List.mem_map, List.mem_range,
          decide_eq_true_eq, ne_eq] at hz1
        obtain ⟨⟨b, ⟨_, hbeq⟩, rfl⟩, hne⟩ := hz1
        exact hne (by rw [huniq_b hzX h1 hbeq])
      · simp only [List.mem_filter, bracketGroup, List.mem_map, List.mem_range,
          decide_eq_true_eq, ne_eq] at hz2
        obtain ⟨⟨b, ⟨_, hbeq⟩, rfl⟩, hne⟩ := hz2
        exact hne (by rw [huniq_b hzX h2 hbeq])
    have hsing : ∀ j < kk, ∃ b < MB, M2 + b ∈ X ∧ ∃ s < n, BList.getD b [] = [(j, s)] := by
      intro j hj
      obtain ⟨b, hblt, hbX, hbeq⟩ := hcover [j]
        (mem_indexLists.2 ⟨by simp [Nat.one_le_two_pow], by simpa using hj⟩)
      obtain ⟨⟨j', s⟩, hPeq, rfl⟩ := List.map_eq_singleton_iff.1 hbeq
      have hPmem : BList.getD b [] ∈ BList := by
        rw [List.getD_eq_getElem _ _ hblt]; exact List.getElem_mem hblt
      have hslt : s < n := ((mem_brackets.1 hPmem).2 (j', s) (hPeq ▸ List.mem_singleton_self _)).2
      exact ⟨b, hblt, hbX, s, hslt, hPeq⟩
    choose! bs hbslt hbsX u hun hbsEq using hsing
    have hpairs : ∀ {b : ℕ}, b < MB → M2 + b ∈ X →
        ∀ p ∈ BList.getD b [], p.1 < kk ∧ p.2 = u p.1 := by
      intro b hblt hbX p hp
      have hPmem : BList.getD b [] ∈ BList := by
        rw [List.getD_eq_getElem _ _ hblt]; exact List.getElem_mem hblt
      have hp1 : p.1 < kk := ((mem_brackets.1 hPmem).2 p hp).1
      refine ⟨hp1, ?_⟩
      have hcons := hcompat hblt (hbslt p.1 hp1) hbX (hbsX p.1 hp1)
      have hok := consistent_iff.1 hcons p hp (p.1, u p.1)
        (hbsEq p.1 hp1 ▸ List.mem_singleton_self _)
      exact ((pairOk_iff _ _).1 hok).1.1 rfl
    have hmono : StrictMonoOn u (Set.Iio kk) := by
      intro i hi j hj hij
      simp only [Set.mem_Iio] at hi hj
      have hcons := hcompat (hbslt i hi) (hbslt j hj) (hbsX i hi) (hbsX j hj)
      have hok := consistent_iff.1 hcons (i, u i) (hbsEq i hi ▸ List.mem_singleton_self _)
        (j, u j) (hbsEq j hj ▸ List.mem_singleton_self _)
      exact ((pairOk_iff _ _).1 hok).2.1 hij
    have hkk' : kk = k := by
      have := (weight_selectedInput hmono hun).symm.trans_le (BitString.weight_le_length _)
      omega
    set K := C2.getD a0 [] with hKdef
    have hKmem : K ∈ C2 := by
      rw [hKdef, List.getD_eq_getElem _ _ ha0lt]; exact List.getElem_mem ha0lt
    have hKvalid : claimsValid2 d n gates o K = true := (mem_certs2.1 hKmem).2.2
    refine ⟨selectedInput n kk u, hkk' ▸ weight_selectedInput hmono hun, ?_⟩
    rw [c.eval_eq_getD Unbounded.interpretation false]
    refine eval_of_claimsValid2 c.isCodeFrom_code hKvalid List.length_ofFn fun e he => ?_
    by_contra hfail
    have hval_e : (evalCode Unbounded.interpretation false
        (List.ofFn (selectedInput n kk u)) gates).getD e.1 false = !e.2 := by
      cases h1 : (evalCode Unbounded.interpretation false
          (List.ofFn (selectedInput n kk u)) gates).getD e.1 false <;>
        cases h2 : e.2
      · exact absurd (h1.trans h2.symm) hfail
      · rfl
      · rfl
      · exact absurd (h1.trans h2.symm) hfail
    have hchk_bounds : e.1 < n + gates.length ∧
        (wireWefts n gates).getD e.1 2 ≤ 1 ∧ (wireDepths d n gates).getD e.1 (d + 1) ≤ d := by
      have hv := hKvalid
      simp only [claimsValid2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
      have := hv.2 e he
      exact ⟨this.1.1, this.1.2, this.2⟩
    have hwd1 : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
        (List.replicate n 0) gates).getD e.1 0 ≤ 1 := by
      have hcode : Program.IsCodeFrom Unbounded.signature n 0 gates := c.isCodeFrom_code
      have := getD_wireWefts_eq hcode hchk_bounds.1
      omega
    have hdp1 : (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
        (List.replicate n 0) gates).getD e.1 0 ≤ d := by
      have hcode : Program.IsCodeFrom Unbounded.signature n 0 gates := c.isCodeFrom_code
      have := getD_wireDepths_eq (d := d) hcode hchk_bounds.1
      omega
    obtain ⟨cl', hcl'mem, hcl'checks⟩ :=
      exists_mem_certs1Val c.isCodeFrom_code List.length_ofFn hchk_bounds.1 hwd1 hdp1
    rw [hval_e] at hcl'mem
    have hmem_ver : ((List.range M2).filter fun a' => decide (a' ≠ a0)) ++
        ((List.range MB).filter fun b => refutes n kk gates cl' (BList.getD b [])).map (M2 + ·) ∈
        (List.range M2).flatMap fun a =>
          ((C2.getD a []).flatMap (WeftOne.claimChecks n gates)).flatMap fun e =>
            (certs1Val d n gates e.1 (!e.2)).map fun cl' =>
              ((List.range M2).filter fun a' => decide (a' ≠ a)) ++
                ((List.range MB).filter fun b =>
                  refutes n kk gates cl' (BList.getD b [])).map (M2 + ·) :=
      List.mem_flatMap.2 ⟨a0, List.mem_range.2 ha0lt,
        List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨cl', hcl'mem, rfl⟩⟩⟩
    obtain ⟨z, hzX, hzmem⟩ := hhit _ (List.mem_append_right _ hmem_ver)
    rcases List.mem_append.1 hzmem with hz1 | hz2
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hz1
      exact hz1.2 (ha0_uniq z hzX hz1.1)
    · simp only [List.mem_map, List.mem_filter, List.mem_range] at hz2
      obtain ⟨b, ⟨hblt, href⟩, rfl⟩ := hz2
      have hnoref := refutes_eq_false c.isCodeFrom_code
        (forall₂_knowList List.length_ofFn fun s hs bv hbv => by
          rw [know_sound hmono (hpairs hblt hzX) hbv, getD_ofFn_selectedInput u hs])
        hcl'checks
      rw [href] at hnoref
      exact Bool.noConfusion hnoref

end Papers.arxiv_1906_09865
