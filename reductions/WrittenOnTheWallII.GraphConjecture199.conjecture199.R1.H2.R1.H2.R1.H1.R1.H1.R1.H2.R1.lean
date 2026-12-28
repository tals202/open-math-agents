-- Credit: @tals202
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-
# Reduction of the Sparse 1-Tough Compact Regime (`H2`) of Conjecture 199

This reduction advances the sparse 1-tough compact regime `3 * κ < |V| ≤ 5 * (κ - 1)`
(`5 ≤ κ`) in four ways:

1. **Universal induced-tree locks** (`p3_double_fan_indep_bound`, `caterpillar_indep_bound`,
   `d1_card_le_two_of_triangleFree`, `bfs_layer3_bounds`): sharper neighborhood and BFS
   Layer-3 constraints valid across the entire sparse compact regime.
2. **Dominating longest cycle up to `4 * κ - 1`**
   (`dominating_longest_cycle_of_card_le_four_mul_sub_one`) via a Hall-based Menger matching
   argument and sharp cyclic gap counting, together with the **component longest-path bound**
   (`component_longest_path_le_of_compact`: `4 * κ + P.length ≤ |V| + 4`) up to `5 * (κ - 1)`.
3. **Generalized Woodall Hopping Lemma** (`woodall_fixed_point_properties_of_dom`) for any
   dominating longest cycle, including open-path hopping extensions to `X^+ \ Y` and `X^- \ Y`.
4. **Complete traceability proof for `|V| = 3 * κ + 1`**
   (`hamiltonian_path_of_card_eq_three_mul_add_one`), closing the boundary case and splitting
   the remaining sparse regime into:
   - `H1`: Dominating sparse 1-tough regime (`3 * κ + 2 ≤ |V| ≤ 4 * κ - 1`), equipped with a
     dominating longest simple cycle `C` of length `≥ 2 * κ`.
   - `H2`: Ultra-sparse 1-tough regime (`4 * κ ≤ |V| ≤ 5 * (κ - 1)`), equipped with a longest
     simple cycle `C` of length `≥ 2 * κ` and the component longest-path bound
     `4 * κ + P.length ≤ |V| + 4`.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private theorem singleton_tree' (v : V) : (G.induce ({v} : Set V)).IsTree := by
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem star_isTree' (v : V) (S : Finset V)
    (hSi : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hadj : ∀ x ∈ S, G.Adj v x) :
    (G.induce (↑(insert v S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty =>
    have hs : (↑(insert v (∅ : Finset V)) : Set V) = {v} := by ext y; simp
    rw [hs]; exact singleton_tree' (G := G) v
  | @insert a S ha ih =>
    have hSi' : (S : Set V).Pairwise (fun x y => ¬ G.Adj x y) :=
      hSi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have hT := ih hSi' (fun x hx => hadj x (mem_insert_of_mem hx))
    have hav : G.Adj a v := (hadj a (mem_insert_self a S)).symm
    have ha_not : a ∉ insert v S := by
      simp only [mem_insert, not_or]; exact ⟨hav.ne, ha⟩
    have hnew := hT.induce_insert_of_unique_adj ha_not (mem_insert_self v S) hav (by
      intro y hy hay
      rcases mem_insert.mp hy with rfl | hyS
      · rfl
      · exact (hSi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [insert_comm]

omit [Fintype V] in
private theorem tree_add_leaves' (B S : Finset V) (u : V)
    (hB : (G.induce (B : Set V)).IsTree) (hu : u ∈ B) (hSB : Disjoint S B)
    (hSi : G.IsIndepSet (S : Set V)) (hS : ∀ x ∈ S, G.Adj x u)
    (hSu : ∀ x ∈ S, ∀ y ∈ B, G.Adj x y → y = u) :
    (G.induce (↑(B ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rw [union_empty]; exact hB
  | @insert a S ha ih =>
    have hSB' : Disjoint S B := hSB.mono_left (subset_insert a S)
    have hSi' : G.IsIndepSet (S : Set V) := hSi.mono (by simp [Set.subset_insert])
    have hT := ih hSB' hSi' (fun x hx => hS x (mem_insert_of_mem hx))
      (fun x hx y hy hxy => hSu x (mem_insert_of_mem hx) y hy hxy)
    have haB : a ∉ B := Finset.disjoint_left.mp hSB (mem_insert_self a S)
    have ha_not : a ∉ B ∪ S := by simp [haB, ha]
    have hnew := hT.induce_insert_of_unique_adj ha_not (mem_union_left S hu)
      (hS a (mem_insert_self a S)) (by
        intro y hy hay
        rcases mem_union.mp hy with hyB | hyS
        · exact hSu a (mem_insert_self a S) y hyB hay
        · exact (hSi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rw [union_insert]; exact hnew

omit [Fintype V] in
private theorem path3_isTree (a b c : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hnac : ¬ G.Adj a c) (hac : a ≠ c) :
    (G.induce (↑({a, b, c} : Finset V) : Set V)).IsTree := by
  have h1 : (G.induce (↑({a} : Finset V) : Set V)).IsTree := by
    rw [coe_singleton]; exact singleton_tree' (G := G) a
  have h2 : (G.induce (↑({b, a} : Finset V) : Set V)).IsTree :=
    h1.induce_insert_of_unique_adj (by simp [hab.ne.symm]) (mem_singleton_self a) hab.symm
      (fun y hy _ => mem_singleton.mp hy)
  have h3 : (G.induce (↑({c, b, a} : Finset V) : Set V)).IsTree :=
    h2.induce_insert_of_unique_adj (by simp [hbc.ne.symm, hac.symm]) (mem_insert_self b {a}) hbc.symm
      (fun y hy hcy => by
        rcases mem_insert.mp hy with rfl | hy
        · rfl
        · rw [mem_singleton.mp hy] at hcy; exact (hnac hcy.symm).elim)
  have heq : ({c, b, a} : Finset V) = {a, b, c} := by ext x; simp [or_comm, or_left_comm]
  rwa [heq] at h3

omit [Fintype V] in
private theorem path4_isTree' (a b c d : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a, b, c, d} : Finset V) : Set V)).IsTree := by
  have h3 := path3_isTree a b c hab hbc hnac hac
  have hd_not : d ∉ ({a, b, c} : Finset V) := by
    simp [had.symm, hbd.symm, hcd.ne.symm]
  have h4 := h3.induce_insert_of_unique_adj hd_not (by simp) hcd.symm (by
    intro y hy hdy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact (hnad hdy.symm).elim
    · exact (hnbd hdy.symm).elim
    · rfl)
  have heq : insert d ({a, b, c} : Finset V) = {a, b, c, d} := by
    ext x; simp [or_comm, or_left_comm]
  rwa [heq] at h4

/-- `P_3` double-fan bound on an independent set `I`: any two distinct non-adjacent vertices
`u, w ∉ I` sharing a common neighbor `v` (inside or outside `I`) satisfy
`|(N(u) ∩ I) \ (N(w) ∩ I)| + |(N(w) ∩ I) \ (N(u) ∩ I)| ≤ κ(G) - 1`. -/
theorem p3_double_fan_indep_bound [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {u v w : V} (hu : u ∉ I) (hw : w ∉ I) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (huv : G.Adj u v) (hvw : G.Adj v w) :
    ((G.neighborFinset u ∩ I) \ (G.neighborFinset w ∩ I)).card +
      ((G.neighborFinset w ∩ I) \ (G.neighborFinset u ∩ I)).card ≤
      vertexConnectivity G - 1 := by
  let B : Finset V := {u, v, w}
  let S : Finset V := (G.neighborFinset u ∩ I) \ (G.neighborFinset w ∩ I)
  let T : Finset V := (G.neighborFinset w ∩ I) \ (G.neighborFinset u ∩ I)
  have hBtree : (G.induce (B : Set V)).IsTree := path3_isTree u v w huv hvw hnadj huw
  have hBcard : B.card = 3 := by
    dsimp [B]
    rw [card_insert_of_notMem (by simp [huv.ne, huw]),
      card_insert_of_notMem (by simp [hvw.ne]), card_singleton]
  have hSsubI : S ⊆ I := fun x hx => (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hTsubI : T ⊆ I := fun x hx => (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hvS : v ∉ S := fun hv => (mem_sdiff.mp hv).2
    (mem_inter.mpr ⟨(G.mem_neighborFinset w v).mpr hvw.symm, hSsubI hv⟩)
  have hvT : v ∉ T := fun hv => (mem_sdiff.mp hv).2
    (mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hTsubI hv⟩)
  have hSB : Disjoint S B := Finset.disjoint_left.mpr fun x hx hxb => by
    simp only [B, mem_insert, mem_singleton] at hxb
    rcases hxb with rfl | rfl | rfl
    · exact hu (hSsubI hx)
    · exact hvS hx
    · exact hw (hSsubI hx)
  have hTB : Disjoint T B := Finset.disjoint_left.mpr fun x hx hxb => by
    simp only [B, mem_insert, mem_singleton] at hxb
    rcases hxb with rfl | rfl | rfl
    · exact hu (hTsubI hx)
    · exact hvT hx
    · exact hw (hTsubI hx)
  have hST : ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ G.Adj x y := fun x hx y hy => by
    have hne : x ≠ y := by
      intro e; subst e
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
    exact ⟨hne, hI (hSsubI hx) (hTsubI hy) hne⟩
  have hSu : ∀ x ∈ S, G.Adj x u := fun x hx =>
    ((G.mem_neighborFinset u x).mp (mem_inter.mp (mem_sdiff.mp hx).1).1).symm
  have hTw : ∀ y ∈ T, G.Adj y w := fun y hy =>
    ((G.mem_neighborFinset w y).mp (mem_inter.mp (mem_sdiff.mp hy).1).1).symm
  have hSuB : ∀ x ∈ S, ∀ y ∈ B, G.Adj x y → y = u := fun x hx y hy hxy => by
    simp only [B, mem_insert, mem_singleton] at hy
    rcases hy with hy | hy | hy
    · exact hy
    · rw [hy] at hxy
      exact (isIndepSet_neighborSet_of_triangleFree G htri u (hSu x hx).symm huv hxy.ne hxy).elim
    · rw [hy] at hxy
      exact ((mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w x).mpr hxy.symm, hSsubI hx⟩)).elim
  have hTwB : ∀ x ∈ T, ∀ y ∈ B, G.Adj x y → y = w := fun x hx y hy hxy => by
    simp only [B, mem_insert, mem_singleton] at hy
    rcases hy with hy | hy | hy
    · rw [hy] at hxy
      exact ((mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hxy.symm, hTsubI hx⟩)).elim
    · rw [hy] at hxy
      exact (isIndepSet_neighborSet_of_triangleFree G htri w (hTw x hx).symm hvw.symm hxy.ne hxy).elim
    · exact hy
  have htree := leaf_sets_on_induced_tree B S T u w hBtree (by simp [B]) (by simp [B])
    hSB hTB (hI.mono (by exact_mod_cast hSsubI)) (hI.mono (by exact_mod_cast hTsubI))
    hST hSu hTw hSuB hTwB
  rw [hBcard] at htree
  dsimp only [S, T] at htree
  omega

/-- Caterpillar bound on an independent set `I`: any induced `P_3` `(u, v, w)` outside `I`
satisfies `|N(v) ∩ I| + |(N(u) ∩ I) \ (N(w) ∩ I)| + |(N(w) ∩ I) \ (N(u) ∩ I)| ≤ κ(G) - 1`. -/
theorem caterpillar_indep_bound [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {u v w : V} (hu : u ∉ I) (hv : v ∉ I) (hw : w ∉ I)
    (huw : u ≠ w) (hnadj : ¬ G.Adj u w) (huv : G.Adj u v) (hvw : G.Adj v w) :
    (G.neighborFinset v ∩ I).card +
      ((G.neighborFinset u ∩ I) \ (G.neighborFinset w ∩ I)).card +
      ((G.neighborFinset w ∩ I) \ (G.neighborFinset u ∩ I)).card ≤
      vertexConnectivity G - 1 := by
  let B : Finset V := {u, v, w}
  let R : Finset V := G.neighborFinset v ∩ I
  let S : Finset V := (G.neighborFinset u ∩ I) \ (G.neighborFinset w ∩ I)
  let T : Finset V := (G.neighborFinset w ∩ I) \ (G.neighborFinset u ∩ I)
  have hBtree : (G.induce (B : Set V)).IsTree := path3_isTree u v w huv hvw hnadj huw
  have hBcard : B.card = 3 := by
    dsimp [B]
    rw [card_insert_of_notMem (by simp [huv.ne, huw]),
      card_insert_of_notMem (by simp [hvw.ne]), card_singleton]
  have hRsubI : R ⊆ I := inter_subset_right
  have hSsubI : S ⊆ I := fun x hx => (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hTsubI : T ⊆ I := fun x hx => (mem_inter.mp (mem_sdiff.mp hx).1).2
  have hRB : Disjoint R B := Finset.disjoint_left.mpr fun x hx hxb => by
    simp only [B, mem_insert, mem_singleton] at hxb
    rcases hxb with rfl | rfl | rfl
    · exact hu (hRsubI hx)
    · exact hv (hRsubI hx)
    · exact hw (hRsubI hx)
  have hBRtree : (G.induce (↑(B ∪ R) : Set V)).IsTree :=
    tree_add_leaves' B R v hBtree (by simp [B]) hRB (hI.mono (by exact_mod_cast hRsubI))
      (fun x hx => ((G.mem_neighborFinset v x).mp (mem_inter.mp hx).1).symm)
      (fun x hx y hy hxy => by
        have hxv : G.Adj v x := (G.mem_neighborFinset v x).mp (mem_inter.mp hx).1
        simp only [B, mem_insert, mem_singleton] at hy
        rcases hy with hy | hy | hy
        · rw [hy] at hxy
          exact (isIndepSet_neighborSet_of_triangleFree G htri v huv.symm hxv hxy.ne.symm hxy.symm).elim
        · exact hy
        · rw [hy] at hxy
          exact (isIndepSet_neighborSet_of_triangleFree G htri v hvw hxv hxy.ne.symm hxy.symm).elim)
  have hSR : Disjoint S R := Finset.disjoint_left.mpr fun x hxS hxR =>
    isIndepSet_neighborSet_of_triangleFree G htri x
      ((G.mem_neighborFinset u x).mp (mem_inter.mp (mem_sdiff.mp hxS).1).1).symm
      ((G.mem_neighborFinset v x).mp (mem_inter.mp hxR).1).symm huv.ne huv
  have hTR : Disjoint T R := Finset.disjoint_left.mpr fun x hxT hxR =>
    isIndepSet_neighborSet_of_triangleFree G htri x
      ((G.mem_neighborFinset w x).mp (mem_inter.mp (mem_sdiff.mp hxT).1).1).symm
      ((G.mem_neighborFinset v x).mp (mem_inter.mp hxR).1).symm hvw.ne.symm hvw.symm
  have hSB : Disjoint S B := Finset.disjoint_left.mpr fun x hx hxb => by
    simp only [B, mem_insert, mem_singleton] at hxb
    rcases hxb with rfl | rfl | rfl
    · exact hu (hSsubI hx)
    · exact hv (hSsubI hx)
    · exact hw (hSsubI hx)
  have hTB : Disjoint T B := Finset.disjoint_left.mpr fun x hx hxb => by
    simp only [B, mem_insert, mem_singleton] at hxb
    rcases hxb with rfl | rfl | rfl
    · exact hu (hTsubI hx)
    · exact hv (hTsubI hx)
    · exact hw (hTsubI hx)
  have hST : ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ G.Adj x y := fun x hx y hy => by
    have hne : x ≠ y := fun e => (mem_sdiff.mp hx).2 (e ▸ (mem_sdiff.mp hy).1)
    exact ⟨hne, hI (hSsubI hx) (hTsubI hy) hne⟩
  have hSu : ∀ x ∈ S, G.Adj x u := fun x hx =>
    ((G.mem_neighborFinset u x).mp (mem_inter.mp (mem_sdiff.mp hx).1).1).symm
  have hTw : ∀ y ∈ T, G.Adj y w := fun y hy =>
    ((G.mem_neighborFinset w y).mp (mem_inter.mp (mem_sdiff.mp hy).1).1).symm
  have htree := leaf_sets_on_induced_tree (B ∪ R) S T u w hBRtree (by simp [B]) (by simp [B])
    (Finset.disjoint_union_right.mpr ⟨hSB, hSR⟩)
    (Finset.disjoint_union_right.mpr ⟨hTB, hTR⟩)
    (hI.mono (by exact_mod_cast hSsubI)) (hI.mono (by exact_mod_cast hTsubI))
    hST hSu hTw
    (fun x hx y hy hxy => by
      rcases mem_union.mp hy with hyB | hyR
      · simp only [B, mem_insert, mem_singleton] at hyB
        rcases hyB with hyB | hyB | hyB
        · exact hyB
        · rw [hyB] at hxy
          exact (isIndepSet_neighborSet_of_triangleFree G htri u (hSu x hx).symm huv hxy.ne hxy).elim
        · rw [hyB] at hxy
          exact ((mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(G.mem_neighborFinset w x).mpr hxy.symm, hSsubI hx⟩)).elim
      · exact (hI (hSsubI hx) (hRsubI hyR) hxy.ne hxy).elim)
    (fun x hx y hy hxy => by
      rcases mem_union.mp hy with hyB | hyR
      · simp only [B, mem_insert, mem_singleton] at hyB
        rcases hyB with hyB | hyB | hyB
        · rw [hyB] at hxy
          exact ((mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hxy.symm, hTsubI hx⟩)).elim
        · rw [hyB] at hxy
          exact (isIndepSet_neighborSet_of_triangleFree G htri w (hTw x hx).symm hvw.symm hxy.ne hxy).elim
        · exact hyB
      · exact (hI (hTsubI hx) (hRsubI hyR) hxy.ne hxy).elim)
  rw [card_union_of_disjoint hRB.symm, hBcard] at htree
  dsimp only [R, S, T] at htree
  omega

/-- Global `|D_1(v)| ≤ 2` lock: around any vertex `v`, the set `D_1(v)` of vertices at distance 2
having exactly one neighbor in `N(v)` is empty when `deg(v) = κ + 1`, forms a clique of size at
most 2 in general, and has no edges into the distance-3 layer `L_3(v)`. -/
theorem d1_card_le_two_of_triangleFree [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (v : V) :
    let L1 := G.neighborFinset v
    let L2 := (univ \ insert v L1).filter (fun u => (G.neighborFinset u ∩ L1).Nonempty)
    let L3 := (univ \ insert v L1).filter (fun u => G.neighborFinset u ∩ L1 = ∅)
    let D1 := L2.filter (fun u => (G.neighborFinset u ∩ L1).card = 1)
    (L1.card = vertexConnectivity G + 1 → D1 = ∅) ∧
    (∀ x ∈ D1, ∀ y ∈ D1, x ≠ y → G.Adj x y) ∧
    D1.card ≤ 2 ∧
    (∀ u ∈ D1, ∀ z ∈ L3, ¬ G.Adj u z) := by
  intro L1 L2 L3 D1
  have hL1_ind : (L1 : Set V).Pairwise (fun a b => ¬ G.Adj a b) := fun a ha b hb hne =>
    isIndepSet_neighborSet_of_triangleFree G htri v
      ((G.mem_neighborFinset v a).mp ha) ((G.mem_neighborFinset v b).mp hb) hne
  have hstar : (G.induce (↑(insert v L1) : Set V)).IsTree :=
    star_isTree' v L1 hL1_ind (fun x hx => (G.mem_neighborFinset v x).mp hx)
  have hv_notL1 : v ∉ L1 := by simp [L1]
  have hstar_card : (insert v L1).card = L1.card + 1 := card_insert_of_notMem hv_notL1
  have hdeg_v : vertexConnectivity G ≤ L1.card := connectivity_le_neighbor_card v
  have hadd1 : ∀ u ∈ D1, (G.induce (↑(insert u (insert v L1)) : Set V)).IsTree ∧
      u ∉ insert v L1 := by
    intro u hu
    have huL2 : u ∈ L2 := (mem_filter.mp hu).1
    have hu_not : u ∉ insert v L1 := (mem_sdiff.mp (mem_filter.mp huL2).1).2
    have hcard1 : (G.neighborFinset u ∩ L1).card = 1 := (mem_filter.mp hu).2
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
    have hx_in : x ∈ G.neighborFinset u ∩ L1 := hx_eq.symm ▸ mem_singleton_self x
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp hx_in).1
    have hxL1 : x ∈ L1 := (mem_inter.mp hx_in).2
    have hnot_uv : ¬ G.Adj u v := fun huv => hu_not (mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huv.symm))
    refine ⟨hstar.induce_insert_of_unique_adj hu_not (mem_insert_of_mem hxL1) hux (fun y hy huy => ?_), hu_not⟩
    rcases mem_insert.mp hy with rfl | hyL1
    · exact (hnot_uv huy).elim
    · have : y ∈ G.neighborFinset u ∩ L1 := mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, hyL1⟩
      rw [hx_eq, mem_singleton] at this
      exact this
  have h1 : L1.card = vertexConnectivity G + 1 → D1 = ∅ := by
    intro hmax
    by_contra hne
    obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨ht1, hu_not⟩ := hadd1 u hu
    have hc := card_le_largestInducedTreeSize ht1
    rw [card_insert_of_notMem hu_not, hstar_card, hmax] at hc
    omega
  have h2 : ∀ x ∈ D1, ∀ y ∈ D1, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    by_contra hnxy
    obtain ⟨ht1, hx_not⟩ := hadd1 x hx
    have hy_not : y ∉ insert v L1 := (hadd1 y hy).2
    have hy_not' : y ∉ insert x (insert v L1) := by simp [hxy.symm, hy_not]
    have hcard1 : (G.neighborFinset y ∩ L1).card = 1 := (mem_filter.mp hy).2
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
    have ha_in : a ∈ G.neighborFinset y ∩ L1 := ha_eq.symm ▸ mem_singleton_self a
    have hya : G.Adj y a := (G.mem_neighborFinset y a).mp (mem_inter.mp ha_in).1
    have haL1 : a ∈ L1 := (mem_inter.mp ha_in).2
    have hnot_yv : ¬ G.Adj y v := fun hyv => hy_not (mem_insert_of_mem ((G.mem_neighborFinset v y).mpr hyv.symm))
    have ht2 := ht1.induce_insert_of_unique_adj hy_not' (mem_insert_of_mem (mem_insert_of_mem haL1)) hya
      (fun z hz hyz => by
        rcases mem_insert.mp hz with rfl | hz1
        · exact (hnxy hyz.symm).elim
        · rcases mem_insert.mp hz1 with rfl | hzL1
          · exact (hnot_yv hyz).elim
          · have : z ∈ G.neighborFinset y ∩ L1 := mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hyz, hzL1⟩
            rw [ha_eq, mem_singleton] at this
            exact this)
    have hc := card_le_largestInducedTreeSize ht2
    rw [card_insert_of_notMem hy_not', card_insert_of_notMem hx_not, hstar_card] at hc
    omega
  have h3 : D1.card ≤ 2 := by
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < D1.card)
    have hpos : 0 < ((D1.erase a).erase b).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos
    have hcb : c ≠ b := (mem_erase.mp hc).1
    have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
    have hcD : c ∈ D1 := (mem_erase.mp (mem_erase.mp hc).2).2
    exact isIndepSet_neighborSet_of_triangleFree G htri a
      (h2 a ha b hb hab) (h2 a ha c hcD hca.symm) hcb.symm (h2 b hb c hcD hcb.symm)
  have h4 : ∀ u ∈ D1, ∀ z ∈ L3, ¬ G.Adj u z := by
    intro u hu z hz huz
    obtain ⟨ht1, hu_not⟩ := hadd1 u hu
    have hz_not : z ∉ insert v L1 := (mem_sdiff.mp (mem_filter.mp hz).1).2
    have hz_not' : z ∉ insert u (insert v L1) := by simp [huz.ne.symm, hz_not]
    have hz_empty : G.neighborFinset z ∩ L1 = ∅ := (mem_filter.mp hz).2
    have hnot_zv : ¬ G.Adj z v := fun hzv => hz_not (mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hzv.symm))
    have ht2 := ht1.induce_insert_of_unique_adj hz_not' (mem_insert_self u _) huz.symm
      (fun y hy hzy => by
        rcases mem_insert.mp hy with rfl | hy1
        · rfl
        · rcases mem_insert.mp hy1 with rfl | hyL1
          · exact (hnot_zv hzy).elim
          · have : y ∈ G.neighborFinset z ∩ L1 := mem_inter.mpr ⟨(G.mem_neighborFinset z y).mpr hzy, hyL1⟩
            rw [hz_empty] at this
            exact (notMem_empty y this).elim)
    have hc := card_le_largestInducedTreeSize ht2
    rw [card_insert_of_notMem hz_not', card_insert_of_notMem hu_not, hstar_card] at hc
    omega
  exact ⟨h1, h2, h3, h4⟩

/-- BFS Layer-3 induced-tree bounds around any vertex `v`:
1. Every `u ∈ L_2(v)` satisfies `d_{L_3}(u) + 1 ≤ d_{L_1}(u)`;
2. Summing over `L_2(v)` gives `e(L_2, L_3) + |L_2| ≤ e(L_1, L_2)`;
3. Every `z ∈ L_3(v)` adjacent to `u ∈ L_2(v)` satisfies `d_{L_3}(z) + 2 ≤ d_{L_1}(u)`. -/
theorem bfs_layer3_bounds [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (v : V) :
    let L1 := G.neighborFinset v
    let L2 := (univ \ insert v L1).filter (fun u => (G.neighborFinset u ∩ L1).Nonempty)
    let L3 := (univ \ insert v L1).filter (fun u => G.neighborFinset u ∩ L1 = ∅)
    (∀ u ∈ L2, (G.neighborFinset u ∩ L3).card + 1 ≤ (G.neighborFinset u ∩ L1).card) ∧
    (∑ u ∈ L2, (G.neighborFinset u ∩ L3).card) + L2.card ≤
      ∑ u ∈ L2, (G.neighborFinset u ∩ L1).card ∧
    (∀ z ∈ L3, ∀ u ∈ L2, G.Adj u z →
      (G.neighborFinset z ∩ L3).card + 2 ≤ (G.neighborFinset u ∩ L1).card) := by
  intro L1 L2 L3
  have hdeg_v : vertexConnectivity G ≤ L1.card := connectivity_le_neighbor_card v
  have hno_L1_L3 : ∀ a ∈ L1, ∀ b ∈ L3, ¬ G.Adj a b := fun a ha b hb hab => by
    have hmem : a ∈ G.neighborFinset b ∩ L1 := mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, ha⟩
    rw [(mem_filter.mp hb).2] at hmem
    exact notMem_empty a hmem
  have hL1_ind : G.IsIndepSet (L1 : Set V) := fun a ha b hb hne =>
    isIndepSet_neighborSet_of_triangleFree G htri v
      ((G.mem_neighborFinset v a).mp ha) ((G.mem_neighborFinset v b).mp hb) hne
  have h1 : ∀ u ∈ L2, (G.neighborFinset u ∩ L3).card + 1 ≤ (G.neighborFinset u ∩ L1).card := by
    intro u hu
    have hu_not : u ∉ insert v L1 := (mem_sdiff.mp (mem_filter.mp hu).1).2
    obtain ⟨x, hx⟩ := (mem_filter.mp hu).2
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp hx).1
    have hxL1 : x ∈ L1 := (mem_inter.mp hx).2
    have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hxL1
    have hnvu : ¬ G.Adj v u := fun h => hu_not (mem_insert_of_mem ((G.mem_neighborFinset v u).mpr h))
    have hvu : v ≠ u := fun e => hu_not (e ▸ mem_insert_self v L1)
    let B : Finset V := {v, x, u}
    let S : Finset V := L1 \ G.neighborFinset u
    let T : Finset V := G.neighborFinset u ∩ L3
    have hBtree : (G.induce (B : Set V)).IsTree := path3_isTree v x u hvx hux.symm hnvu hvu
    have hBcard : B.card = 3 := by
      dsimp [B]
      rw [card_insert_of_notMem (by simp [hvx.ne, hvu]),
        card_insert_of_notMem (by simp [hux.ne.symm]), card_singleton]
    have hSB : Disjoint S B := Finset.disjoint_left.mpr fun a ha hab => by
      simp only [B, mem_insert, mem_singleton] at hab
      rcases hab with hab | hab | hab
      · rw [hab] at ha; exact (G.loopless.irrefl v) ((G.mem_neighborFinset v v).mp (mem_sdiff.mp ha).1)
      · rw [hab] at ha; exact (mem_sdiff.mp ha).2 (mem_inter.mp hx).1
      · rw [hab] at ha; exact hu_not (mem_insert_of_mem (mem_sdiff.mp ha).1)
    have hTB : Disjoint T B := Finset.disjoint_left.mpr fun a ha hab => by
      have ha_not : a ∉ insert v L1 := (mem_sdiff.mp (mem_filter.mp (mem_inter.mp ha).2).1).2
      simp only [B, mem_insert, mem_singleton] at hab
      rcases hab with hab | hab | hab
      · rw [hab] at ha_not; exact ha_not (mem_insert_self v L1)
      · rw [hab] at ha_not; exact ha_not (mem_insert_of_mem hxL1)
      · rw [hab] at ha; exact (G.loopless.irrefl u) ((G.mem_neighborFinset u u).mp (mem_inter.mp ha).1)
    have hSi : G.IsIndepSet (S : Set V) := hL1_ind.mono (by exact_mod_cast sdiff_subset)
    have hTi : G.IsIndepSet (T : Set V) := fun a ha b hb hne =>
      isIndepSet_neighborSet_of_triangleFree G htri u
        ((G.mem_neighborFinset u a).mp (mem_inter.mp ha).1)
        ((G.mem_neighborFinset u b).mp (mem_inter.mp hb).1) hne
    have hST : ∀ a ∈ S, ∀ b ∈ T, a ≠ b ∧ ¬ G.Adj a b := fun a ha b hb =>
      ⟨fun e => (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hb).2).1).2
        (mem_insert_of_mem (e ▸ (mem_sdiff.mp ha).1)),
       hno_L1_L3 a (mem_sdiff.mp ha).1 b (mem_inter.mp hb).2⟩
    have htree := leaf_sets_on_induced_tree B S T v u hBtree (by simp [B]) (by simp [B])
      hSB hTB hSi hTi hST
      (fun a ha => ((G.mem_neighborFinset v a).mp (mem_sdiff.mp ha).1).symm)
      (fun b hb => ((G.mem_neighborFinset u b).mp (mem_inter.mp hb).1).symm)
      (fun a ha y hy hay => by
        simp only [B, mem_insert, mem_singleton] at hy
        rcases hy with hy | hy | hy
        · exact hy
        · rw [hy] at hay; exact (hL1_ind (mem_sdiff.mp ha).1 hxL1 hay.ne hay).elim
        · rw [hy] at hay; exact ((mem_sdiff.mp ha).2 ((G.mem_neighborFinset u a).mpr hay.symm)).elim)
      (fun b hb y hy hby => by
        have hbL3 : b ∈ L3 := (mem_inter.mp hb).2
        simp only [B, mem_insert, mem_singleton] at hy
        rcases hy with hy | hy | hy
        · rw [hy] at hby
          exact ((mem_sdiff.mp (mem_filter.mp hbL3).1).2
            (mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hby.symm))).elim
        · rw [hy] at hby; exact (hno_L1_L3 x hxL1 b hbL3 hby.symm).elim
        · exact hy)
    have hScard : S.card + (G.neighborFinset u ∩ L1).card = L1.card := by
      have : S = L1 \ (G.neighborFinset u ∩ L1) := by ext a; simp [S, mem_sdiff]
      rw [this]
      exact card_sdiff_add_card_eq_card inter_subset_right
    rw [hBcard] at htree
    dsimp only [T] at htree
    omega
  have h2 : (∑ u ∈ L2, (G.neighborFinset u ∩ L3).card) + L2.card ≤
      ∑ u ∈ L2, (G.neighborFinset u ∩ L1).card := by
    calc (∑ u ∈ L2, (G.neighborFinset u ∩ L3).card) + L2.card
        = ∑ u ∈ L2, ((G.neighborFinset u ∩ L3).card + 1) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ L2, (G.neighborFinset u ∩ L1).card := sum_le_sum fun u hu => h1 u hu
  have h3 : ∀ z ∈ L3, ∀ u ∈ L2, G.Adj u z →
      (G.neighborFinset z ∩ L3).card + 2 ≤ (G.neighborFinset u ∩ L1).card := by
    intro z hz u hu huz
    have hu_not : u ∉ insert v L1 := (mem_sdiff.mp (mem_filter.mp hu).1).2
    have hz_not : z ∉ insert v L1 := (mem_sdiff.mp (mem_filter.mp hz).1).2
    obtain ⟨x, hx⟩ := (mem_filter.mp hu).2
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp hx).1
    have hxL1 : x ∈ L1 := (mem_inter.mp hx).2
    have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hxL1
    have hnvu : ¬ G.Adj v u := fun h => hu_not (mem_insert_of_mem ((G.mem_neighborFinset v u).mpr h))
    have hnvz : ¬ G.Adj v z := fun h => hz_not (mem_insert_of_mem ((G.mem_neighborFinset v z).mpr h))
    have hnxz : ¬ G.Adj x z := hno_L1_L3 x hxL1 z hz
    have hvu : v ≠ u := fun e => hu_not (e ▸ mem_insert_self v L1)
    have hvz : v ≠ z := fun e => hz_not (e ▸ mem_insert_self v L1)
    have hxz : x ≠ z := fun e => hz_not (mem_insert_of_mem (e ▸ hxL1))
    let B : Finset V := {v, x, u, z}
    let S : Finset V := L1 \ G.neighborFinset u
    let T : Finset V := G.neighborFinset z ∩ L3
    have hBtree : (G.induce (B : Set V)).IsTree :=
      path4_isTree' v x u z hvx hux.symm huz hnvu hnvz hnxz hvu hvz hxz
    have hBcard : B.card = 4 := by
      dsimp [B]
      rw [card_insert_of_notMem (by simp [hvx.ne, hvu, hvz]),
        card_insert_of_notMem (by simp [hux.ne.symm, hxz]),
        card_insert_of_notMem (by simp [huz.ne]), card_singleton]
    have hSB : Disjoint S B := Finset.disjoint_left.mpr fun a ha hab => by
      simp only [B, mem_insert, mem_singleton] at hab
      rcases hab with hab | hab | hab | hab
      · rw [hab] at ha; exact (G.loopless.irrefl v) ((G.mem_neighborFinset v v).mp (mem_sdiff.mp ha).1)
      · rw [hab] at ha; exact (mem_sdiff.mp ha).2 (mem_inter.mp hx).1
      · rw [hab] at ha; exact hu_not (mem_insert_of_mem (mem_sdiff.mp ha).1)
      · rw [hab] at ha; exact hz_not (mem_insert_of_mem (mem_sdiff.mp ha).1)
    have hTB : Disjoint T B := Finset.disjoint_left.mpr fun a ha hab => by
      have ha_not : a ∉ insert v L1 := (mem_sdiff.mp (mem_filter.mp (mem_inter.mp ha).2).1).2
      simp only [B, mem_insert, mem_singleton] at hab
      rcases hab with hab | hab | hab | hab
      · rw [hab] at ha_not; exact ha_not (mem_insert_self v L1)
      · rw [hab] at ha_not; exact ha_not (mem_insert_of_mem hxL1)
      · have hempty : G.neighborFinset a ∩ L1 = ∅ := (mem_filter.mp (mem_inter.mp ha).2).2
        rw [hab] at hempty
        exact Finset.not_nonempty_empty (hempty ▸ (mem_filter.mp hu).2)
      · rw [hab] at ha; exact (G.loopless.irrefl z) ((G.mem_neighborFinset z z).mp (mem_inter.mp ha).1)
    have hSi : G.IsIndepSet (S : Set V) := hL1_ind.mono (by exact_mod_cast sdiff_subset)
    have hTi : G.IsIndepSet (T : Set V) := fun a ha b hb hne =>
      isIndepSet_neighborSet_of_triangleFree G htri z
        ((G.mem_neighborFinset z a).mp (mem_inter.mp ha).1)
        ((G.mem_neighborFinset z b).mp (mem_inter.mp hb).1) hne
    have hST : ∀ a ∈ S, ∀ b ∈ T, a ≠ b ∧ ¬ G.Adj a b := fun a ha b hb =>
      ⟨fun e => (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hb).2).1).2
        (mem_insert_of_mem (e ▸ (mem_sdiff.mp ha).1)),
       hno_L1_L3 a (mem_sdiff.mp ha).1 b (mem_inter.mp hb).2⟩
    have htree := leaf_sets_on_induced_tree B S T v z hBtree (by simp [B]) (by simp [B])
      hSB hTB hSi hTi hST
      (fun a ha => ((G.mem_neighborFinset v a).mp (mem_sdiff.mp ha).1).symm)
      (fun b hb => ((G.mem_neighborFinset z b).mp (mem_inter.mp hb).1).symm)
      (fun a ha y hy hay => by
        simp only [B, mem_insert, mem_singleton] at hy
        rcases hy with hy | hy | hy | hy
        · exact hy
        · rw [hy] at hay; exact (hL1_ind (mem_sdiff.mp ha).1 hxL1 hay.ne hay).elim
        · rw [hy] at hay; exact ((mem_sdiff.mp ha).2 ((G.mem_neighborFinset u a).mpr hay.symm)).elim
        · rw [hy] at hay; exact (hno_L1_L3 a (mem_sdiff.mp ha).1 z hz hay).elim)
      (fun b hb y hy hby => by
        have hbL3 : b ∈ L3 := (mem_inter.mp hb).2
        have hzb : G.Adj z b := (G.mem_neighborFinset z b).mp (mem_inter.mp hb).1
        simp only [B, mem_insert, mem_singleton] at hy
        rcases hy with hy | hy | hy | hy
        · rw [hy] at hby
          exact ((mem_sdiff.mp (mem_filter.mp hbL3).1).2
            (mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hby.symm))).elim
        · rw [hy] at hby; exact (hno_L1_L3 x hxL1 b hbL3 hby.symm).elim
        · rw [hy] at hby
          exact (isIndepSet_neighborSet_of_triangleFree G htri z huz.symm hzb hby.ne.symm hby.symm).elim
        · exact hy)
    have hScard : S.card + (G.neighborFinset u ∩ L1).card = L1.card := by
      have : S = L1 \ (G.neighborFinset u ∩ L1) := by ext a; simp [S, mem_sdiff]
      rw [this]
      exact card_sdiff_add_card_eq_card inter_subset_right
    rw [hBcard] at htree
    dsimp only [T] at htree
    omega
  exact ⟨h1, h2, h3⟩


private def IsSimplePath (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj

private def IsSimpleCycle (G : SimpleGraph V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
    ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h)

omit [Fintype V] [DecidableEq V] in
private theorem isChain_reverse {L : List V} (h : L.IsChain G.Adj) :
    L.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ hab => hab.symm)

omit [Fintype V] [DecidableEq V] in
private theorem isChain_append_of_adj {P Q : List V}
    (hP : P.IsChain G.Adj) (hQ : Q.IsChain G.Adj)
    (hPne : P ≠ []) (hQne : Q ≠ [])
    (hadj : G.Adj (P.getLast hPne) (Q.head hQne)) :
    (P ++ Q).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨hP, hQ, fun a ha b hb => ?_⟩
  rw [List.getLast?_eq_some_getLast hPne] at ha
  rw [List.head?_eq_some_head hQne] at hb
  cases ha; cases hb; exact hadj

omit [Fintype V] [DecidableEq V] in
private theorem isChain_adj_getElem {L : List V} (h : L.IsChain G.Adj)
    {i : ℕ} (hi : i + 1 < L.length) :
    G.Adj L[i] L[i + 1] :=
  List.isChain_iff_getElem.mp h i hi

omit [Fintype V] [DecidableEq V] in
private theorem isSimpleCycle_adj_mod {C : List V} (hC : IsSimpleCycle G C) (i : ℕ) :
    G.Adj (C[i % C.length]'(Nat.mod_lt i (by have := hC.1; omega)))
      (C[(i + 1) % C.length]'(Nat.mod_lt (i + 1) (by have := hC.1; omega))) := by
  have hc : 3 ≤ C.length := hC.1
  let r := i % C.length
  have hr : r < C.length := Nat.mod_lt i (by omega)
  by_cases hlast : r + 1 < C.length
  · have hmod : (i + 1) % C.length = r + 1 := by
      have h1 : (i + 1) % C.length = (i % C.length + 1) % C.length := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < C.length)]
      rw [h1, Nat.mod_eq_of_lt hlast]
    have hadj := isChain_adj_getElem hC.2.2.1 hlast
    simpa [r, hmod] using hadj
  · have hr_eq : r = C.length - 1 := by omega
    have hmod : (i + 1) % C.length = 0 := by
      have h1 : (i + 1) % C.length = (i % C.length + 1) % C.length := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < C.length)]
      rw [h1]
      change (r + 1) % C.length = 0
      rw [hr_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
    obtain ⟨hne, hcl⟩ := hC.2.2.2
    have hgl : C.getLast hne = C[C.length - 1]'(by omega) := List.getLast_eq_getElem hne
    have hhd : C.head hne = C[0]'(by omega) := List.head_eq_getElem_zero hne
    rw [hgl, hhd] at hcl
    have h1 : C[i % C.length]'(Nat.mod_lt i (by omega)) = C[C.length - 1]'(by omega) := by
      congr 1
    have h2 : C[(i + 1) % C.length]'(Nat.mod_lt (i + 1) (by omega)) = C[0]'(by omega) := by
      congr 1
    rw [h1, h2]
    exact hcl

private lemma no_consec_card_le_sharp : ∀ (L : ℕ) (A : Finset (Fin L)),
    (∀ a b : Fin L, a.val + 1 = b.val → ¬ (a ∈ A ∧ b ∈ A)) →
    2 * A.card ≤ L + L % 2 := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro A hA
    by_cases hL2 : L < 2
    · by_cases hL0 : L = 0
      · subst hL0; have : A = ∅ := Finset.eq_empty_of_isEmpty A; simp [this]
      · have hL1 : L = 1 := by omega
        subst hL1
        have hle : A.card ≤ Fintype.card (Fin 1) := card_le_univ A
        simp at hle; omega
    · let L' := L - 2
      let f : Fin L' → Fin L := fun i => ⟨i.val, by omega⟩
      have hf : Function.Injective f := fun a b h => Fin.ext (congrArg (fun x : Fin L => x.val) h)
      let A' : Finset (Fin L') := univ.filter (fun i => f i ∈ A)
      have hA' : ∀ a b : Fin L', a.val + 1 = b.val → ¬ (a ∈ A' ∧ b ∈ A') := by
        intro a b hab ⟨ha, hb⟩
        exact hA (f a) (f b) hab ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
      have hih := ih L' (by omega) A' hA'
      let x0 : Fin L := ⟨L', by omega⟩
      let x1 : Fin L := ⟨L' + 1, by omega⟩
      have hnotboth : ¬ (x0 ∈ A ∧ x1 ∈ A) := hA x0 x1 rfl
      have hcard_le : A.card ≤ A'.card + 1 := by
        have hsub : A ⊆ A'.image f ∪ (if x0 ∈ A then {x0} else if x1 ∈ A then {x1} else ∅) := by
          intro a ha
          by_cases hlt : a.val < L'
          · exact mem_union_left _ (mem_image.mpr ⟨⟨a.val, hlt⟩,
              mem_filter.mpr ⟨mem_univ _, by simpa [f] using ha⟩, Fin.ext rfl⟩)
          · apply mem_union_right
            by_cases hx0 : a = x0
            · subst hx0; simp [ha]
            · have hx1 : a = x1 := Fin.ext (by
                have ha_lt := a.isLt
                have hne : a.val ≠ L' := fun e => hx0 (Fin.ext e)
                dsimp only [x1]; omega)
              subst hx1
              have hx0_not : x0 ∉ A := fun h => hnotboth ⟨h, ha⟩
              simp [hx0_not, ha]
        have h1 := card_le_card hsub
        have h2 : (A'.image f ∪ (if x0 ∈ A then {x0} else if x1 ∈ A then {x1} else ∅)).card ≤
            (A'.image f).card + (if x0 ∈ A then ({x0} : Finset (Fin L)) else if x1 ∈ A then {x1} else ∅).card :=
          card_union_le _ _
        rw [card_image_of_injective _ hf] at h2
        have h3 : (if x0 ∈ A then ({x0} : Finset (Fin L)) else if x1 ∈ A then {x1} else ∅).card ≤ 1 := by
          split_ifs <;> simp
        omega
      have hmod : L % 2 = L' % 2 := by
        have : L = L' + 2 := by omega
        rw [this, Nat.add_mod_right]
      omega


/- ### External path gap lower bound on a longest cycle -/

omit [Fintype V] [DecidableEq V] in
private theorem cyc_gap_ge_of_external_path
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (i d : ℕ) (hi : i < C.length) (hd1 : 1 ≤ d) (hdc : d < C.length)
    (Q : List V) (hQ : IsSimplePath G Q) (hQout : ∀ x ∈ Q, x ∉ C)
    (h1 : G.Adj C[i] (Q.head hQ.1))
    (h2 : G.Adj (Q.getLast hQ.1) (C[(i + d) % C.length]'(Nat.mod_lt _ (by omega)))) :
    Q.length + 1 ≤ d := by
  by_contra hlt
  push Not at hlt
  let c := C.length
  have hc3 : 3 ≤ c := hC.1
  let C' := (C.rotate (i + d)).take (c + 1 - d)
  have hC'len : C'.length = c + 1 - d := by
    rw [List.length_take, List.length_rotate]; omega
  have hC'nodup : C'.Nodup := (List.nodup_rotate.mpr hC.2.1).sublist (List.take_sublist _ _)
  have hC'ne : C' ≠ [] := by intro h; rw [h] at hC'len; simp at hC'len; omega
  have hC'mem : ∀ x, x ∈ C' → x ∈ C := fun x hx =>
    List.mem_rotate.mp (List.mem_of_mem_take hx)
  have hC'get : ∀ j (hj : j < c + 1 - d),
      C'[j]'(by omega) = C[(j + (i + d)) % c]'(Nat.mod_lt _ (by omega)) := by
    intro j hj
    rw [List.getElem_take, List.getElem_rotate]
  have hC'chain : C'.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    rw [hC'get j (by omega), hC'get (j + 1) (by omega)]
    have heq : (j + 1 + (i + d)) % c = (j + (i + d) + 1) % c := by congr 1; omega
    simpa [heq] using isSimpleCycle_adj_mod hC (j + (i + d))
  have hC'head : C'.head hC'ne = C[(i + d) % c]'(Nat.mod_lt _ (by omega)) := by
    rw [List.head_eq_getElem_zero, hC'get 0 (by omega)]; simp
  have hC'last : C'.getLast hC'ne = C[i] := by
    rw [List.getLast_eq_getElem]
    have hidx : C'.length - 1 = c - d := by omega
    have hmod : (c - d + (i + d)) % c = i := by
      have : c - d + (i + d) = i + c := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    simpa [hidx, hmod] using hC'get (c - d) (by omega)
  let D := C' ++ Q
  have hDne : D ≠ [] := List.append_ne_nil_of_left_ne_nil hC'ne Q
  have hDnodup : D.Nodup := by
    rw [List.nodup_append]
    exact ⟨hC'nodup, hQ.2.1, fun x hx y hy e => hQout y hy (e ▸ hC'mem x hx)⟩
  have hDchain : D.IsChain G.Adj := by
    apply isChain_append_of_adj hC'chain hQ.2.2 hC'ne hQ.1
    rw [hC'last]; exact h1
  have hDhead : D.head hDne = C'.head hC'ne := List.head_append_of_ne_nil hC'ne
  have hDlast : D.getLast hDne = Q.getLast hQ.1 := List.getLast_append_of_ne_nil hDne hQ.1
  have hDlen : D.length = (c + 1 - d) + Q.length := by rw [List.length_append, hC'len]
  have hDcyc : IsSimpleCycle G D :=
    ⟨by omega, hDnodup, hDchain, hDne, by rw [hDlast, hDhead, hC'head]; exact h2⟩
  have := hCmax D hDcyc
  omega

/- ### Cyclic transition and gap summation on a sorted list of cycle indices -/

private lemma cyc_transition_exists {k : ℕ} (hk : 1 ≤ k) (P : Fin k → Prop)
    (h1 : ∃ r : Fin k, P r) (h0 : ∃ r : Fin k, ¬ P r) :
    ∃ r : Fin k, P r ∧ ¬ P ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  by_contra hall
  push Not at hall
  obtain ⟨r0, hr0⟩ := h1
  obtain ⟨r1, hr1⟩ := h0
  have hstep : ∀ t : ℕ, P ⟨(r0.val + t) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro t
    induction t with
    | zero =>
      have : (⟨(r0.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = r0 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt r0.isLt])
      rwa [this]
    | succ t ih =>
      have hnext := hall ⟨(r0.val + t) % k, Nat.mod_lt _ (by omega)⟩ ih
      have heq : ((r0.val + t) % k + 1) % k = (r0.val + (t + 1)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      convert hnext using 1
      exact Fin.ext heq.symm
  let d := (k + r1.val - r0.val) % k
  have hmod : (r0.val + d) % k = r1.val := by
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : r0.val + (k + r1.val - r0.val) = r1.val + k := by
      have := r0.isLt; have := r1.isLt; omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r1.isLt]
  have hp1 := hstep d
  have hfin : (⟨(r0.val + d) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = r1 := Fin.ext hmod
  rw [hfin] at hp1
  exact hr1 hp1

private def sortedGap (c : ℕ) (L : List (Fin c)) (r : Fin L.length) : ℕ :=
  if h : r.val + 1 < L.length then
    (L[r.val + 1]'h).val - (L[r.val]'r.isLt).val
  else
    c + (L[0]'(by have := r.isLt; omega)).val - (L[r.val]'r.isLt).val

private lemma sortedGap_sum_eq (c : ℕ) (L : List (Fin c)) (hne : 1 ≤ L.length)
    (hinc : ∀ r : ℕ, (h : r + 1 < L.length) → (L[r]'(by omega)).val < (L[r + 1]'h).val) :
    ∑ r : Fin L.length, sortedGap c L r = c := by
  let k := L.length
  let valAt : ℕ → ℕ := fun j => if h : j < L.length then (L[j]'h).val else 0
  have hmono0 : ∀ m : ℕ, m < k → valAt 0 ≤ valAt m := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m' ih =>
      have hstep : valAt m' < valAt (m' + 1) := by
        simp only [valAt, show m' < L.length by omega, show m' + 1 < L.length by omega, ↓reduceDIte]
        exact hinc m' (by omega)
      exact le_trans (ih (by omega)) (le_of_lt hstep)
  have htel : ∀ m : ℕ, m < k →
      ∑ j ∈ Finset.range m, (valAt (j + 1) - valAt j) = valAt m - valAt 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have h0 := hmono0 m (by omega)
      have hstep : valAt m < valAt (m + 1) := by
        simp only [valAt, show m < L.length by omega, show m + 1 < L.length by omega, ↓reduceDIte]
        exact hinc m (by omega)
      omega
  have hfin_sum : ∑ r : Fin k, sortedGap c L r =
      (∑ j ∈ Finset.range (k - 1), (valAt (j + 1) - valAt j)) +
      (c + valAt 0 - valAt (k - 1)) := by
    have hcongr : ∑ r : Fin k, sortedGap c L r =
        ∑ r : Fin k, (if hj : r.val < k then sortedGap c L ⟨r.val, hj⟩ else 0) :=
      Finset.sum_congr rfl fun r _ => by simp [r.isLt]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun j =>
      if hj : j < k then sortedGap c L ⟨j, hj⟩ else 0)]
    have hsplit : k = (k - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < k - 1 := mem_range.mp hj
      have hjlt' : j < k := by omega
      simp [hjlt', sortedGap, valAt, show j < L.length by omega, show j + 1 < L.length by omega]
    · have hk1 : k - 1 < k := by omega
      have hnot : ¬ (k - 1 + 1 < L.length) := by dsimp only [k]; omega
      simp [hk1, sortedGap, hnot, valAt, show 0 < L.length by omega, show k - 1 < L.length by omega]
  rw [hfin_sum, htel (k - 1) (by omega)]
  have h0last := hmono0 (k - 1) (by omega)
  have hlt : valAt (k - 1) < c := by
    simp only [valAt, show k - 1 < L.length by omega, ↓reduceDIte]
    exact (L[k - 1]'(by omega)).isLt
  omega

private lemma sortedGap_props (c : ℕ) (L : List (Fin c)) (h2 : 2 ≤ L.length)
    (hinc : ∀ r : ℕ, (h : r + 1 < L.length) → (L[r]'(by omega)).val < (L[r + 1]'h).val)
    (r : Fin L.length) :
    let d := sortedGap c L r
    1 ≤ d ∧ d < c ∧
    ((L[r.val]'r.isLt).val + d) % c =
      (L[(r.val + 1) % L.length]'(Nat.mod_lt _ (by omega))).val := by
  have hmono : ∀ a b : ℕ, (hab : a < b) → (hb : b < L.length) →
      (L[a]'(lt_trans hab hb)).val < (L[b]'hb).val := by
    intro a b
    induction b with
    | zero => intro hab _; omega
    | succ b ih =>
      intro hab hb
      by_cases heq : a = b
      · subst heq; exact hinc a hb
      · exact lt_trans (ih (by omega) (by omega)) (hinc b hb)
  dsimp only [sortedGap]
  split_ifs with h
  · have hlt := hinc r.val h
    have hnext : (r.val + 1) % L.length = r.val + 1 := Nat.mod_eq_of_lt h
    have hb_lt : (L[r.val + 1]'h).val < c := (L[r.val + 1]'h).isLt
    refine ⟨by omega, by omega, ?_⟩
    have hsum : (L[r.val]'r.isLt).val + ((L[r.val + 1]'h).val - (L[r.val]'r.isLt).val) =
        (L[r.val + 1]'h).val := by omega
    rw [hsum, Nat.mod_eq_of_lt hb_lt]
    exact congrArg Fin.val (by congr 1; exact hnext.symm)
  · have hreq : r.val = L.length - 1 := by have := r.isLt; omega
    have hnext : (r.val + 1) % L.length = 0 := by
      rw [hreq, Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h0r : (L[0]'(by omega)).val < (L[r.val]'r.isLt).val := hmono 0 r.val (by omega) r.isLt
    have hr_lt : (L[r.val]'r.isLt).val < c := (L[r.val]'r.isLt).isLt
    have h0_lt : (L[0]'(by omega)).val < c := (L[0]'(by omega)).isLt
    refine ⟨by omega, by omega, ?_⟩
    have hsum : (L[r.val]'r.isLt).val + (c + (L[0]'(by omega)).val - (L[r.val]'r.isLt).val) =
        (L[0]'(by omega)).val + c := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt h0_lt]
    exact congrArg Fin.val (by congr 1; exact hnext.symm)

private lemma sortedGap_split_by_point (c : ℕ) (L : List (Fin c)) (h2 : 2 ≤ L.length)
    (hinc : ∀ r : ℕ, (h : r + 1 < L.length) → (L[r]'(by omega)).val < (L[r + 1]'h).val)
    (z : Fin c) (hz : z ∉ L) :
    ∃ (r : Fin L.length) (d1 d2 : ℕ),
      1 ≤ d1 ∧ d1 < c ∧ 1 ≤ d2 ∧ d2 < c ∧
      d1 + d2 = sortedGap c L r ∧
      ((L[r.val]'r.isLt).val + d1) % c = z.val ∧
      (z.val + d2) % c = (L[(r.val + 1) % L.length]'(Nat.mod_lt _ (by omega))).val := by
  have hne_all : ∀ j : ℕ, (hj : j < L.length) → z.val ≠ (L[j]'hj).val := by
    intro j hj heq
    exact hz (by
      have : z = L[j]'hj := Fin.ext heq
      rw [this]; exact List.getElem_mem hj)
  have hmono : ∀ a b : ℕ, (hab : a < b) → (hb : b < L.length) →
      (L[a]'(lt_trans hab hb)).val < (L[b]'hb).val := by
    intro a b
    induction b with
    | zero => intro hab _; omega
    | succ b ih =>
      intro hab hb
      by_cases heq : a = b
      · subst heq; exact hinc a hb
      · exact lt_trans (ih (by omega) (by omega)) (hinc b hb)
  by_cases hwrap : z.val < (L[0]'(by omega)).val ∨ (L[L.length - 1]'(by omega)).val < z.val
  · let r : Fin L.length := ⟨L.length - 1, by omega⟩
    have hr_def : (L[r.val]'r.isLt).val = (L[L.length - 1]'(by omega)).val := rfl
    have hnot : ¬ (r.val + 1 < L.length) := by dsimp only [r]; omega
    have hnext : (r.val + 1) % L.length = 0 := by
      dsimp only [r]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h0r : (L[0]'(by omega)).val < (L[r.val]'r.isLt).val := hmono 0 r.val (by omega) r.isLt
    have hr_lt : (L[r.val]'r.isLt).val < c := (L[r.val]'r.isLt).isLt
    have h0_lt : (L[0]'(by omega)).val < c := (L[0]'(by omega)).isLt
    have hz_lt : z.val < c := z.isLt
    rcases hwrap with hlt0 | hgtlast
    · refine ⟨r, c + z.val - (L[r.val]'r.isLt).val, (L[0]'(by omega)).val - z.val,
        by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · simp [sortedGap, hnot]; omega
      · have hsum : (L[r.val]'r.isLt).val + (c + z.val - (L[r.val]'r.isLt).val) = z.val + c := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hz_lt]
      · have hsum : z.val + ((L[0]'(by omega)).val - z.val) = (L[0]'(by omega)).val := by omega
        rw [hsum, Nat.mod_eq_of_lt h0_lt]
        exact congrArg Fin.val (by congr 1; exact hnext.symm)
    · rw [← hr_def] at hgtlast
      refine ⟨r, z.val - (L[r.val]'r.isLt).val, c + (L[0]'(by omega)).val - z.val,
        by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · simp [sortedGap, hnot]; omega
      · have hsum : (L[r.val]'r.isLt).val + (z.val - (L[r.val]'r.isLt).val) = z.val := by omega
        rw [hsum, Nat.mod_eq_of_lt hz_lt]
      · have hsum : z.val + (c + (L[0]'(by omega)).val - z.val) = (L[0]'(by omega)).val + c := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt h0_lt]
        exact congrArg Fin.val (by congr 1; exact hnext.symm)
  · push Not at hwrap
    have hgt0 : (L[0]'(by omega)).val < z.val := lt_of_le_of_ne hwrap.1 (hne_all 0 (by omega)).symm
    have hltlast : z.val < (L[L.length - 1]'(by omega)).val :=
      lt_of_le_of_ne hwrap.2 (hne_all (L.length - 1) (by omega))
    let S := (Finset.range L.length).filter (fun j => ∃ hj : j < L.length, (L[j]'hj).val < z.val)
    have hSne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hgt0⟩⟩
    let j0 := S.max' hSne
    have hj0_mem : j0 ∈ S := Finset.max'_mem S hSne
    obtain ⟨hj0_lt, hj0_val⟩ := (mem_filter.mp hj0_mem).2
    have hj0_ne_last : j0 ≠ L.length - 1 := by
      intro heq
      have h1 : (L[j0]'hj0_lt).val = (L[L.length - 1]'(by omega)).val := congrArg Fin.val (by congr 1)
      omega
    have hj1_lt : j0 + 1 < L.length := by omega
    have hj1_ge : z.val ≤ (L[j0 + 1]'hj1_lt).val := by
      by_contra hlt; push Not at hlt
      have hmem : j0 + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hj1_lt, hj1_lt, hlt⟩
      have hle := Finset.le_max' S (j0 + 1) hmem
      omega
    have hj1_gt : z.val < (L[j0 + 1]'hj1_lt).val :=
      lt_of_le_of_ne hj1_ge (hne_all (j0 + 1) hj1_lt)
    let r : Fin L.length := ⟨j0, hj0_lt⟩
    have hnext : (r.val + 1) % L.length = j0 + 1 := Nat.mod_eq_of_lt hj1_lt
    have hz_lt : z.val < c := z.isLt
    have hj1_c : (L[j0 + 1]'hj1_lt).val < c := (L[j0 + 1]'hj1_lt).isLt
    refine ⟨r, z.val - (L[j0]'hj0_lt).val, (L[j0 + 1]'hj1_lt).val - z.val,
      by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · simp [sortedGap, r, hj1_lt]; omega
    · have hsum : (L[j0]'hj0_lt).val + (z.val - (L[j0]'hj0_lt).val) = z.val := by omega
      dsimp only [r]; rw [hsum, Nat.mod_eq_of_lt hz_lt]
    · have hsum : z.val + ((L[j0 + 1]'hj1_lt).val - z.val) = (L[j0 + 1]'hj1_lt).val := by omega
      rw [hsum, Nat.mod_eq_of_lt hj1_c]
      exact congrArg Fin.val (by congr 1; exact hnext.symm)

/- ### Menger-via-Hall: `κ` vertex-disjoint edges from a large component `H` to `C` -/

omit [DecidableEq V] in
private theorem exists_kappa_disjoint_edges_of_component [DecidableRel G.Adj]
    (_hG : G.Connected)
    (H Cset : Finset V) (hdisj : Disjoint H Cset)
    (hclosed : ∀ h ∈ H, ∀ v : V, G.Adj h v → v ∈ H ∨ v ∈ Cset)
    (hHge : vertexConnectivity G ≤ H.card)
    (hCge : vertexConnectivity G ≤ Cset.card) :
    ∃ (M : Finset V) (partner : V → V),
      M ⊆ Cset ∧ vertexConnectivity G ≤ M.card ∧
      (∀ c ∈ M, partner c ∈ H ∧ G.Adj (partner c) c) ∧
      (∀ c1 ∈ M, ∀ c2 ∈ M, partner c1 = partner c2 → c1 = c2) := by
  classical
  let K := vertexConnectivity G
  -- Helper: any separator U of size < K leaves an edge between H \ U and Cset \ U
  have hsep : ∀ U : Finset V, U.card < K →
      ∃ h ∈ H \ U, ∃ c ∈ Cset \ U, G.Adj h c := by
    intro U hU
    have hHU_ne : (H \ U).Nonempty := by
      rw [← card_pos]
      have := card_sdiff_add_card_inter H U
      have : (H ∩ U).card ≤ U.card := card_le_card inter_subset_right
      omega
    have hCU_ne : (Cset \ U).Nonempty := by
      rw [← card_pos]
      have := card_sdiff_add_card_inter Cset U
      have : (Cset ∩ U).card ≤ U.card := card_le_card inter_subset_right
      omega
    have hconn : (G.induce ((U : Set V)ᶜ)).Connected := by
      by_contra hdisc
      have hle : K ≤ U.card := by
        dsimp only [K]; unfold vertexConnectivity
        split_ifs with htriv
        · exfalso
          obtain ⟨h0, hh0⟩ := hHU_ne
          obtain ⟨c0, hc0⟩ := hCU_ne
          have hne : h0 ≠ c0 := fun e =>
            Finset.disjoint_left.mp hdisj (mem_sdiff.mp hh0).1 (e ▸ (mem_sdiff.mp hc0).1)
          have h2 : 2 ≤ Fintype.card V := by
            have := Finset.card_le_univ ({h0, c0} : Finset V)
            rw [card_pair hne] at this; exact this
          have hUc : U.card ≤ Fintype.card V - 2 := by
            have hsub : {h0, c0} ⊆ Uᶜ := by
              intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rw [mem_compl]
              rcases hx with rfl | rfl
              · exact (mem_sdiff.mp hh0).2
              · exact (mem_sdiff.mp hc0).2
            have := card_le_card hsub
            rw [card_pair hne, card_compl] at this
            omega
          omega
        · exact csInf_le' ⟨U, rfl, Or.inl hdisc⟩
      omega
    obtain ⟨h0, hh0⟩ := hHU_ne
    obtain ⟨c0, hc0⟩ := hCU_ne
    have hh0U : h0 ∉ (U : Set V) := (mem_sdiff.mp hh0).2
    have hc0U : c0 ∉ (U : Set V) := (mem_sdiff.mp hc0).2
    have hreach := ((G.induce ((U : Set V)ᶜ)).reachable_iff_reflTransGen ⟨h0, hh0U⟩ ⟨c0, hc0U⟩).mp
      (hconn ⟨h0, hh0U⟩ ⟨c0, hc0U⟩)
    -- Walk along hreach until first vertex outside H
    have hstep_walk : ∀ (y : ↥((U : Set V)ᶜ)),
        Relation.ReflTransGen (G.induce ((U : Set V)ᶜ)).Adj ⟨h0, hh0U⟩ y →
        y.val ∉ H → ∃ h ∈ H \ U, ∃ c ∈ Cset \ U, G.Adj h c := by
      intro y hr
      induction hr with
      | refl => intro hnot; exact (hnot (mem_sdiff.mp hh0).1).elim
      | @tail a b _ hab ih =>
        intro hbH
        by_cases haH : a.val ∈ H
        · have hadj : G.Adj a.val b.val := hab
          have hbC : b.val ∈ Cset := by
            rcases hclosed a.val haH b.val hadj with h | h
            · exact (hbH h).elim
            · exact h
          exact ⟨a.val, mem_sdiff.mpr ⟨haH, a.property⟩,
                 b.val, mem_sdiff.mpr ⟨hbC, b.property⟩, hadj⟩
        · exact ih haH
    exact hstep_walk ⟨c0, hc0U⟩ hreach
      (fun hcH => Finset.disjoint_left.mp hdisj hcH (mem_sdiff.mp hc0).1)
  -- Apply Hall's Marriage Theorem to H → Cset ⊕ Fin (H.card - K)
  let D := Fin (H.card - K)
  let t : ↥H → Finset (V ⊕ D) := fun h =>
    (G.neighborFinset h.val ∩ Cset).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (univ : Finset D).map ⟨Sum.inr, Sum.inr_injective⟩
  have hHall : ∀ s : Finset ↥H, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs0 : s = ∅
    · subst hs0; simp
    have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let S : Finset V := s.image Subtype.val
    have hScard : S.card = s.card := card_image_of_injective s Subtype.val_injective
    have hSH : S ⊆ H := fun x hx => by
      obtain ⟨h, _, rfl⟩ := mem_image.mp hx; exact h.property
    let N_C : Finset V := S.biUnion (fun h => G.neighborFinset h ∩ Cset)
    have hNCsub : N_C ⊆ Cset := by
      intro x hx
      obtain ⟨h, _, hx'⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hx').2
    have hbi_eq : s.biUnion t =
        N_C.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (univ : Finset D).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext z
      simp only [mem_biUnion, mem_union, mem_map, mem_image, Function.Embedding.coeFn_mk, mem_univ, true_and,
        t, N_C, S]
      constructor
      · rintro ⟨h, hs, (⟨x, hx, rfl⟩ | ⟨d, rfl⟩)⟩
        · exact Or.inl ⟨x, ⟨h.val, ⟨h, hs, rfl⟩, hx⟩, rfl⟩
        · exact Or.inr ⟨d, rfl⟩
      · rintro (⟨x, ⟨v, ⟨h, hs, rfl⟩, hx⟩, rfl⟩ | ⟨d, rfl⟩)
        · exact ⟨h, hs, Or.inl ⟨x, hx, rfl⟩⟩
        · obtain ⟨h0, hh0⟩ := hsne
          exact ⟨h0, hh0, Or.inr ⟨d, rfl⟩⟩
    have hbi_card : (s.biUnion t).card = N_C.card + (H.card - K) := by
      rw [hbi_eq, card_union_of_disjoint, card_map, card_map, card_univ, Fintype.card_fin]
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨x, _, rfl⟩ := mem_map.mp h1
      obtain ⟨d, _, hd⟩ := mem_map.mp h2
      cases hd
    rw [hbi_card, ← hScard]
    by_contra hlt
    push Not at hlt
    let U : Finset V := (H \ S) ∪ N_C
    have hUdisj : Disjoint (H \ S) N_C :=
      hdisj.mono sdiff_subset hNCsub
    have hUcard : U.card < K := by
      rw [card_union_of_disjoint hUdisj, card_sdiff_of_subset hSH]
      have hSle : S.card ≤ H.card := card_le_card hSH
      omega
    obtain ⟨h, hh, c, hc, hadj⟩ := hsep U hUcard
    have hhH : h ∈ H := (mem_sdiff.mp hh).1
    have hhU : h ∉ U := (mem_sdiff.mp hh).2
    have hhS : h ∈ S := by
      by_contra hhS'
      exact hhU (mem_union_left _ (mem_sdiff.mpr ⟨hhH, hhS'⟩))
    have hcC : c ∈ Cset := (mem_sdiff.mp hc).1
    have hcU : c ∉ U := (mem_sdiff.mp hc).2
    have hcNC : c ∈ N_C := mem_biUnion.mpr ⟨h, hhS, mem_inter.mpr ⟨(G.mem_neighborFinset h c).mpr hadj, hcC⟩⟩
    exact hcU (mem_union_right _ hcNC)
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let H_left : Finset ↥H := univ.filter (fun h => (f h).isLeft)
  let H_right : Finset ↥H := univ.filter (fun h => (f h).isRight)
  have hHr_le : H_right.card ≤ H.card - K := by
    let g : ↥H_right → D := fun h =>
      match hEq : f h.val with
      | Sum.inr d => d
      | Sum.inl _ => False.elim (by
          have hR := (mem_filter.mp h.property).2
          rw [hEq] at hR; simp [Sum.isRight] at hR)
    have hg_spec : ∀ h : ↥H_right, f h.val = Sum.inr (g h) := by
      intro h
      dsimp only [g]
      split
      · assumption
      · rename_i _ hEq
        exfalso
        have hR := (mem_filter.mp h.property).2
        rw [hEq] at hR; simp [Sum.isRight] at hR
    have hg_inj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply hf_inj
      rw [hg_spec a, hg_spec b, hab]
    have hc := Fintype.card_le_of_injective g hg_inj
    simpa [D] using hc
  have hHl_ge : K ≤ H_left.card := by
    have hdisjLR : Disjoint H_left H_right := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      have h1' := (mem_filter.mp h1).2
      have h2' := (mem_filter.mp h2).2
      cases hfh : f h with
      | inl _ => rw [hfh] at h2'; simp [Sum.isRight] at h2'
      | inr _ => rw [hfh] at h1'; simp [Sum.isLeft] at h1'
    have hun : H_left ∪ H_right = univ := by
      ext h
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, H_left, H_right]
      cases f h <;> simp [Sum.isLeft, Sum.isRight]
    have hsum := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisjLR, card_univ, Fintype.card_coe] at hsum
    omega
  -- Extract M ⊆ Cset and partner function
  let extract : ↥H_left → V := fun h =>
    match hEq : f h.val with
    | Sum.inl c => c
    | Sum.inr _ => False.elim (by
        have hL := (mem_filter.mp h.property).2
        rw [hEq] at hL; simp [Sum.isLeft] at hL)
  have hextract_spec : ∀ h : ↥H_left, f h.val = Sum.inl (extract h) := by
    intro h
    dsimp only [extract]
    split
    · assumption
    · rename_i _ hEq
      exfalso
      have hL := (mem_filter.mp h.property).2
      rw [hEq] at hL; simp [Sum.isLeft] at hL
  have hextract_inj : Function.Injective extract := by
    intro a b hab
    apply Subtype.ext
    apply hf_inj
    rw [hextract_spec a, hextract_spec b, hab]
  have hextract_prop : ∀ h : ↥H_left, extract h ∈ Cset ∧ G.Adj h.val.val (extract h) := by
    intro h
    have hmem := hf_mem h.val
    rw [hextract_spec h] at hmem
    simp only [t, mem_union, mem_map, Function.Embedding.coeFn_mk] at hmem
    rcases hmem with ⟨x, hx, hxc⟩ | ⟨d, _, hd⟩
    · cases hxc
      exact ⟨(mem_inter.mp hx).2, (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩
    · cases hd
  let M : Finset V := (univ : Finset ↥H_left).image extract
  have hMsub : M ⊆ Cset := by
    intro c hc
    obtain ⟨h, _, rfl⟩ := mem_image.mp hc
    exact (hextract_prop h).1
  have hMcard : K ≤ M.card := by
    rw [card_image_of_injective _ hextract_inj, card_univ, Fintype.card_coe]
    exact hHl_ge
  let partner : V → V := fun c =>
    if hc : c ∈ M then
      ((mem_image.mp hc).choose).val.val
    else c
  refine ⟨M, partner, hMsub, hMcard, ?_, ?_⟩
  · intro c hc
    have hspec := (mem_image.mp hc).choose_spec
    have hEq : extract ((mem_image.mp hc).choose) = c := hspec.2
    have hprop := hextract_prop ((mem_image.mp hc).choose)
    rw [hEq] at hprop
    dsimp only [partner]
    rw [dif_pos hc]
    exact ⟨((mem_image.mp hc).choose).val.property, hprop.2⟩
  · intro c1 hc1 c2 hc2 heq
    have h1 := (mem_image.mp hc1).choose_spec.2
    have h2 := (mem_image.mp hc2).choose_spec.2
    dsimp only [partner] at heq
    rw [dif_pos hc1, dif_pos hc2] at heq
    have hsub_eq : (mem_image.mp hc1).choose = (mem_image.mp hc2).choose :=
      Subtype.ext (Subtype.ext heq)
    rw [← h1, ← h2, hsub_eq]

private lemma subcase2c_quad_bound (K p : ℕ) (hK5 : 5 ≤ K) (hp4 : 4 ≤ p) (hbig : p < 2 * K - 5) :
    4 * K ≤ (p + 2) * (K - (p + 1) / 2) + 4 := by
  set hlf := (p + 1) / 2
  by_cases hp4eq : p = 4
  · subst hp4eq; omega
  · have hp5 : 5 ≤ p := by omega
    have hK6 : 6 ≤ K := by omega
    have h2hlf : 2 * hlf ≤ p + 1 := by omega
    have h2mul : (p + 2) * (2 * K - p - 1) ≤ 2 * ((p + 2) * (K - hlf)) := by
      have : 2 * K - p - 1 ≤ 2 * (K - hlf) := by omega
      calc (p + 2) * (2 * K - p - 1) ≤ (p + 2) * (2 * (K - hlf)) := Nat.mul_le_mul_left _ this
        _ = 2 * ((p + 2) * (K - hlf)) := by ring
    have hquad : 8 * K ≤ (p + 2) * (2 * K - p - 1) + 8 := by
      by_cases hp5eq : p = 5
      · subst hp5eq; omega
      · have hp6 : 6 ≤ p := by omega
        have h2K_ge : p + 6 ≤ 2 * K := by omega
        zify [show p ≤ 2 * K by omega, show 1 ≤ 2 * K - p by omega]
        nlinarith
    omega

/- ### Master component longest-path cardinality bound -/

private theorem longest_path_component_card_bound_aux [DecidableRel G.Adj]
    (hG : G.Connected) (htri : G.CliqueFree 3)
    (hK5 : 5 ≤ vertexConnectivity G)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (P : List V) (hP : IsSimplePath G P) (hP2 : 2 ≤ P.length)
    (hPout : ∀ x ∈ P, x ∉ C) :
    (4 * vertexConnectivity G ≤ Fintype.card V ∧
     4 * vertexConnectivity G + P.length ≤ Fintype.card V + 4) ∨
    5 * vertexConnectivity G - 4 ≤ Fintype.card V := by
  classical
  let K := vertexConnectivity G
  let c := C.length
  have hc3 : 3 ≤ c := hC.1
  let Cset : Finset V := C.toFinset
  have hCset_card : Cset.card = c := List.toFinset_card_of_nodup hC.2.1
  have hdeg : ∀ v : V, K ≤ (G.neighborFinset v).card := fun v => connectivity_le_neighbor_card v
  -- Define the connected component H of G - C containing P
  let Gout := G.induce ({x : V | x ∉ C} : Set V)
  let v0 : ↥({x : V | x ∉ C} : Set V) := ⟨P.head hP.1, hPout _ (List.head_mem hP.1)⟩
  let H : Finset V := univ.filter (fun v => ∃ hv : v ∉ C, Gout.Reachable v0 ⟨v, hv⟩)
  have hdisjHC : Disjoint H Cset := by
    rw [Finset.disjoint_left]
    intro x hxH hxC
    obtain ⟨hxout, _⟩ := (mem_filter.mp hxH).2
    exact hxout (List.mem_toFinset.mp hxC)
  have hHclosed : ∀ h ∈ H, ∀ v : V, G.Adj h v → v ∈ H ∨ v ∈ Cset := by
    intro h hh v hadj
    by_cases hvC : v ∈ C
    · exact Or.inr (List.mem_toFinset.mpr hvC)
    · left
      obtain ⟨hhout, hreach⟩ := (mem_filter.mp hh).2
      exact mem_filter.mpr ⟨mem_univ v, hvC, hreach.trans (Adj.reachable (show Gout.Adj ⟨h, hhout⟩ ⟨v, hvC⟩ from hadj))⟩
  have hPsubH : P.toFinset ⊆ H := by
    intro x hx
    have hxP : x ∈ P := List.mem_toFinset.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxP
    have hreach : ∀ m : ℕ, (hm : m < P.length) →
        Gout.Reachable v0 ⟨P[m]'hm, hPout _ (List.getElem_mem hm)⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 : P[0]'hm = P.head hP.1 := (List.head_eq_getElem_zero hP.1).symm
        have : (⟨P[0]'hm, hPout _ (List.getElem_mem hm)⟩ : ↥({x : V | x ∉ C} : Set V)) = v0 :=
          Subtype.ext h0
        rw [this]
      | succ m ih =>
        intro hm
        have hadj : Gout.Adj ⟨P[m]'(by omega), hPout _ (List.getElem_mem (by omega))⟩
            ⟨P[m + 1]'hm, hPout _ (List.getElem_mem hm)⟩ := isChain_adj_getElem hP.2.2 hm
        exact (ih (by omega)).trans hadj.reachable
    exact mem_filter.mpr ⟨mem_univ _, hPout _ (List.getElem_mem hj), hreach j hj⟩
  -- Choose a longest simple path Q inside H
  let PathLens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter (fun m =>
    ∃ Q : List V, IsSimplePath G Q ∧ (∀ x ∈ Q, x ∈ H) ∧ Q.length = m)
  have hP_in_lens : P.length ∈ PathLens := mem_filter.mpr ⟨mem_range.mpr (by
    have := List.Nodup.length_le_card hP.2.1; omega), P, hP,
    fun x hx => hPsubH (List.mem_toFinset.mpr hx), rfl⟩
  let qlen := PathLens.max' ⟨P.length, hP_in_lens⟩
  obtain ⟨Q, hQ, hQH, hQlen⟩ := (mem_filter.mp (Finset.max'_mem PathLens ⟨P.length, hP_in_lens⟩)).2
  have hP_le_Q : P.length ≤ Q.length := by
    rw [hQlen]; exact Finset.le_max' PathLens P.length hP_in_lens
  have hQmax : ∀ R : List V, IsSimplePath G R → (∀ x ∈ R, x ∈ H) → R.length ≤ Q.length := by
    intro R hR hRH
    rw [hQlen]
    exact Finset.le_max' PathLens R.length (mem_filter.mpr ⟨mem_range.mpr (by
      have := List.Nodup.length_le_card hR.2.1; omega), R, hR, hRH, rfl⟩)
  have hQout : ∀ x ∈ Q, x ∉ C := fun x hx => ((mem_filter.mp (hQH x hx)).2).1
  have hQsubH : Q.toFinset ⊆ H := fun x hx => hQH x (List.mem_toFinset.mp hx)
  have hQ_le_H : Q.length ≤ H.card := by
    rw [← List.toFinset_card_of_nodup hQ.2.1]
    exact card_le_card hQsubH
  have hcard_sum : c + H.card ≤ Fintype.card V := by
    have := card_le_univ (Cset ∪ H)
    rw [card_union_of_disjoint hdisjHC.symm, hCset_card] at this
    exact this
  let p := Q.length - 1
  have hp1 : 1 ≤ p := by omega
  have hQlen_eq : Q.length = p + 1 := by omega
  -- Case 1: 2 * K - 5 ≤ p ⇒ K ≤ H.card ⇒ Menger-via-Hall gives c ≥ 3 * K ⇒ |V| ≥ 5 * K - 4!
  by_cases hbig : 2 * K - 5 ≤ p
  · right
    have hHge : K ≤ H.card := by omega
    have hCgeK : K ≤ Cset.card := by rw [hCset_card]; omega
    obtain ⟨M, partner, hMsub, hMcard, hMprop, hMinj⟩ :=
      exists_kappa_disjoint_edges_of_component hG H Cset hdisjHC hHclosed hHge hCgeK
    -- Map M to cycle indices
    let Midx : Finset (Fin c) := univ.filter (fun i : Fin c => C[i.val]'i.isLt ∈ M)
    have hMidx_card : Midx.card = M.card := by
      refine Finset.card_bij (fun i _ => C[i.val]'i.isLt) ?_ ?_ ?_
      · intro i hi; exact (mem_filter.mp hi).2
      · intro i1 _ i2 _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hMsub hx))
        exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    let L := Midx.sort (· ≤ ·)
    have hLlen : L.length = M.card := by rw [Finset.length_sort, hMidx_card]
    have hLnodup : L.Nodup := Finset.sort_nodup _ _
    have hLmem : ∀ x, x ∈ L ↔ x ∈ Midx := fun x => Finset.mem_sort _
    have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hLinc : ∀ r : ℕ, (h : r + 1 < L.length) → (L[r]'(by omega)).val < (L[r + 1]'h).val := by
      intro r hr
      have hle : L[r]'(by omega) ≤ L[r + 1]'hr := List.pairwise_iff_getElem.mp hLsorted r (r + 1) (by omega) hr (by omega)
      have hne : L[r]'(by omega) ≠ L[r + 1]'hr := fun e => by
        have := (List.Nodup.getElem_inj_iff hLnodup).mp e; omega
      exact lt_of_le_of_ne hle (fun e => hne (Fin.ext e))
    have hL2 : 2 ≤ L.length := by omega
    have hgap3 : ∀ r : Fin L.length, 3 ≤ sortedGap c L r := by
      intro r
      obtain ⟨hd1, hdc, hmod⟩ := sortedGap_props c L hL2 hLinc r
      let a := L[r.val]'r.isLt
      let b := L[(r.val + 1) % L.length]'(Nat.mod_lt _ (by omega))
      have haM : C[a.val]'a.isLt ∈ M := (mem_filter.mp ((hLmem a).mp (List.getElem_mem r.isLt))).2
      have hbM : C[b.val]'b.isLt ∈ M :=
        (mem_filter.mp ((hLmem b).mp (List.getElem_mem (Nat.mod_lt _ (by omega))))).2
      have hab_ne : C[a.val]'a.isLt ≠ C[b.val]'b.isLt := by
        intro e
        have hidx_eq : a.val = b.val := (List.Nodup.getElem_inj_iff hC.2.1).mp e
        have hfin_eq : a = b := Fin.ext hidx_eq
        have hr_eq : r.val = (r.val + 1) % L.length := (List.Nodup.getElem_inj_iff hLnodup).mp hfin_eq
        by_cases hlast : r.val + 1 < L.length
        · rw [Nat.mod_eq_of_lt hlast] at hr_eq; omega
        · have hre : r.val = L.length - 1 := by have := r.isLt; omega
          rw [hre, Nat.sub_add_cancel (by omega), Nat.mod_self] at hr_eq; omega
      let h1 := partner (C[a.val]'a.isLt)
      let h2 := partner (C[b.val]'b.isLt)
      have hh1 := hMprop _ haM
      have hh2 := hMprop _ hbM
      have hh_ne : h1 ≠ h2 := fun e => hab_ne (hMinj _ haM _ hbM e)
      obtain ⟨hh1out, hreach1⟩ := (mem_filter.mp hh1.1).2
      obtain ⟨hh2out, hreach2⟩ := (mem_filter.mp hh2.1).2
      have hreach12 : Gout.Reachable ⟨h1, hh1out⟩ ⟨h2, hh2out⟩ := hreach1.symm.trans hreach2
      obtain ⟨w⟩ := hreach12
      let wp := w.toPath
      let R : List V := wp.1.support.map Subtype.val
      have hRne : R ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [R, List.length_map, List.length_nil] at this
        exact Walk.support_ne_nil wp.1 (List.length_eq_zero_iff.mp this)
      have hRnodup : R.Nodup := wp.2.support_nodup.map Subtype.val_injective
      have hRchain : R.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro j hj
        have hj' : j + 1 < wp.1.support.length := by simpa [R] using hj
        have hch : wp.1.support.IsChain Gout.Adj := wp.1.isChain_adj_support
        have hadj : G.Adj (wp.1.support[j]'(by omega)).val (wp.1.support[j + 1]'hj').val :=
          isChain_adj_getElem hch hj'
        simpa [R] using hadj
      have hRhead : R.head hRne = h1 := by
        dsimp only [R]
        rw [List.head_map, Walk.head_support]
      have hRlast : R.getLast hRne = h2 := by
        dsimp only [R]
        rw [List.getLast_map, Walk.getLast_support]
      have hR2 : 2 ≤ R.length := by
        by_contra hlt
        have hlen1 : R.length = 1 := by
          have : 0 < R.length := List.length_pos_iff.mpr hRne
          omega
        have hhl : R.head hRne = R.getLast hRne := by
          rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
        rw [hRhead, hRlast] at hhl
        exact hh_ne hhl
      have hRout : ∀ x ∈ R, x ∉ C := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.property
      have hgap := cyc_gap_ge_of_external_path C hC hCmax a.val (sortedGap c L r) a.isLt hd1 hdc
        R ⟨hRne, hRnodup, hRchain⟩ hRout (by rw [hRhead]; exact hh1.2.symm)
        (by rw [hRlast]
            have hCb : C[(a.val + sortedGap c L r) % c]'(Nat.mod_lt _ (by omega)) = C[b.val]'b.isLt := by
              congr 1
            rw [hCb]; exact hh2.2)
      omega
    have hsum := sortedGap_sum_eq c L (by omega) hLinc
    have hge : 3 * L.length ≤ c := by
      have := Finset.sum_le_sum (s := (univ : Finset (Fin L.length))) (fun r _ => hgap3 r)
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
    omega
  -- Case 2: 1 ≤ p ≤ 2 * K - 6!
  push Not at hbig
  left
  let u0 := Q[0]'(by omega)
  let up := Q[p]'(by omega)
  have hu0_head : Q.head hQ.1 = u0 := List.head_eq_getElem_zero hQ.1
  have hup_last : Q.getLast hQ.1 = up := List.getLast_eq_getElem hQ.1
  have hu0H : u0 ∈ H := hQH u0 (List.getElem_mem (by omega))
  have hupH : up ∈ H := hQH up (List.getElem_mem (by omega))
  -- Neighbors of u0 and up inside H must lie on Q (by maximality of Q in H)
  have hu0_nb_in_Q : ∀ x ∈ G.neighborFinset u0, x ∈ H → x ∈ Q := by
    intro x hx hxH
    by_contra hxQ
    have hxu : G.Adj x u0 := ((G.mem_neighborFinset u0 x).mp hx).symm
    have hR : IsSimplePath G (x :: Q) := by
      refine ⟨List.cons_ne_nil x Q, List.nodup_cons.mpr ⟨hxQ, hQ.2.1⟩, ?_⟩
      cases hQeq : Q with
      | nil => exact (hQ.1 hQeq).elim
      | cons a t =>
        have ha : a = u0 := by rw [← hu0_head]; simp [hQeq]
        rw [List.isChain_cons_cons]
        exact ⟨ha.symm ▸ hxu, hQeq ▸ hQ.2.2⟩
    have := hQmax (x :: Q) hR (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hyQ
      · exact hxH
      · exact hQH y hyQ)
    simp at this
  have hup_nb_in_Q : ∀ x ∈ G.neighborFinset up, x ∈ H → x ∈ Q := by
    intro x hx hxH
    by_contra hxQ
    have hux : G.Adj up x := (G.mem_neighborFinset up x).mp hx
    have hR : IsSimplePath G (Q ++ [x]) := by
      refine ⟨List.append_ne_nil_of_left_ne_nil hQ.1 [x],
        List.nodup_append.mpr ⟨hQ.2.1, List.nodup_singleton x, fun a ha b hb e =>
          hxQ (by simp at hb; subst hb; exact e ▸ ha)⟩, ?_⟩
      exact isChain_append_of_adj hQ.2.2 (List.isChain_singleton x) hQ.1 (List.cons_ne_nil x [])
        (by rw [hup_last]; exact hux)
    have := hQmax (Q ++ [x]) hR (fun y hy => by
      rcases List.mem_append.mp hy with hyQ | hyx
      · exact hQH y hyQ
      · simp at hyx; subst hyx; exact hxH)
    simp at this
  -- Triangle-freeness bounds d_H(u0) and d_H(up) by (p + 1) / 2
  have hu0_degH : 2 * (G.neighborFinset u0 ∩ H).card ≤ p + p % 2 := by
    let idx : Finset (Fin p) := univ.filter (fun i : Fin p => G.Adj u0 (Q[i.val + 1]'(by omega)))
    let idxOf : (x : V) → x ∈ G.neighborFinset u0 ∩ H → ℕ := fun x hx =>
      (List.mem_iff_getElem.mp (hu0_nb_in_Q x (mem_inter.mp hx).1 (mem_inter.mp hx).2)).choose
    have hidxOf_lt : ∀ x hx, idxOf x hx < p + 1 := fun x hx =>
      hQlen_eq ▸ (List.mem_iff_getElem.mp (hu0_nb_in_Q x (mem_inter.mp hx).1 (mem_inter.mp hx).2)).choose_spec.1
    have hidxOf_val : ∀ x hx, Q[idxOf x hx]'(by have := hidxOf_lt x hx; omega) = x := fun x hx =>
      (List.mem_iff_getElem.mp (hu0_nb_in_Q x (mem_inter.mp hx).1 (mem_inter.mp hx).2)).choose_spec.2
    have hidxOf_ne0 : ∀ x hx, idxOf x hx ≠ 0 := by
      intro x hx h0
      have hx0 : x = u0 := by rw [← hidxOf_val x hx]; congr 1
      exact ((G.mem_neighborFinset u0 x).mp (mem_inter.mp hx).1).ne hx0.symm
    have hcard_eq : (G.neighborFinset u0 ∩ H).card = idx.card := by
      refine Finset.card_bij (fun x hx => ⟨idxOf x hx - 1, by
        have := hidxOf_lt x hx; have := hidxOf_ne0 x hx; omega⟩) ?_ ?_ ?_
      · intro x hx
        have hlt := hidxOf_lt x hx
        have hne0 := hidxOf_ne0 x hx
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hEq : Q[idxOf x hx - 1 + 1]'(by omega) = x := by
          have : idxOf x hx - 1 + 1 = idxOf x hx := by omega
          simpa [this] using hidxOf_val x hx
        rw [hEq]; exact (G.mem_neighborFinset u0 x).mp (mem_inter.mp hx).1
      · intro x1 hx1 x2 hx2 heq
        have hval_eq : idxOf x1 hx1 - 1 = idxOf x2 hx2 - 1 := congrArg Fin.val heq
        have hne1 := hidxOf_ne0 x1 hx1
        have hne2 := hidxOf_ne0 x2 hx2
        have hceq : idxOf x1 hx1 = idxOf x2 hx2 := by omega
        rw [← hidxOf_val x1 hx1, ← hidxOf_val x2 hx2]
        congr 1
      · intro i hi
        have hadj : G.Adj u0 (Q[i.val + 1]'(by omega)) := (mem_filter.mp hi).2
        have hxmem : Q[i.val + 1]'(by omega) ∈ G.neighborFinset u0 ∩ H :=
          mem_inter.mpr ⟨(G.mem_neighborFinset u0 _).mpr hadj, hQH _ (List.getElem_mem (by omega))⟩
        refine ⟨Q[i.val + 1]'(by omega), hxmem, ?_⟩
        apply Fin.ext
        have hidx_eq : idxOf (Q[i.val + 1]'(by omega)) hxmem = i.val + 1 :=
          (List.Nodup.getElem_inj_iff hQ.2.1).mp (hidxOf_val _ hxmem)
        dsimp only
        omega
    rw [hcard_eq]
    apply no_consec_card_le_sharp p idx
    intro a b hab ⟨ha, hb⟩
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hstep : G.Adj (Q[a.val + 1]'(by omega)) (Q[b.val + 1]'(by omega)) := by
      have hEq : b.val + 1 = (a.val + 1) + 1 := by omega
      have h1 := isChain_adj_getElem hQ.2.2 (i := a.val + 1) (by omega)
      simpa [hEq] using h1
    exact isIndepSet_neighborSet_of_triangleFree G htri u0 ha' hb' hstep.ne hstep
  have hup_degH : 2 * (G.neighborFinset up ∩ H).card ≤ p + p % 2 := by
    let idx : Finset (Fin p) := univ.filter (fun i : Fin p => G.Adj up (Q[i.val]'(by omega)))
    have hcard_eq : (G.neighborFinset up ∩ H).card = idx.card := by
      refine Finset.card_bij (fun x hx => ⟨?_, ?_⟩) ?_ ?_ ?_
      · exact (List.mem_iff_getElem.mp (hup_nb_in_Q x (mem_inter.mp hx).1 (mem_inter.mp hx).2)).choose
      · have hxQ := hup_nb_in_Q x (mem_inter.mp hx).1 (mem_inter.mp hx).2
        have hj := (List.mem_iff_getElem.mp hxQ).choose_spec.1
        have hval := (List.mem_iff_getElem.mp hxQ).choose_spec.2
        have hnep : (List.mem_iff_getElem.mp hxQ).choose ≠ p := by
          intro hp'
          have hxp : x = up := by rw [← hval]; congr 1
          exact ((G.mem_neighborFinset up x).mp (mem_inter.mp hx).1).ne hxp.symm
        omega
      · intro x hx
        have hxQ := hup_nb_in_Q x (mem_inter.mp hx).1 (mem_inter.mp hx).2
        have hval := (List.mem_iff_getElem.mp hxQ).choose_spec.2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hval]; exact (G.mem_neighborFinset up x).mp (mem_inter.mp hx).1
      · intro x1 hx1 x2 hx2 heq
        have hceq := congrArg Fin.val heq
        rw [← (List.mem_iff_getElem.mp (hup_nb_in_Q x1 (mem_inter.mp hx1).1 (mem_inter.mp hx1).2)).choose_spec.2,
            ← (List.mem_iff_getElem.mp (hup_nb_in_Q x2 (mem_inter.mp hx2).1 (mem_inter.mp hx2).2)).choose_spec.2]
        congr 1
      · intro i hi
        have hadj : G.Adj up (Q[i.val]'(by omega)) := (mem_filter.mp hi).2
        refine ⟨Q[i.val]'(by omega),
          mem_inter.mpr ⟨(G.mem_neighborFinset up _).mpr hadj, hQH _ (List.getElem_mem (by omega))⟩, ?_⟩
        apply Fin.ext
        have hspec := (List.mem_iff_getElem.mp (hup_nb_in_Q (Q[i.val]'(by omega))
          ((G.mem_neighborFinset up _).mpr hadj) (hQH _ (List.getElem_mem (by omega))))).choose_spec
        exact (List.Nodup.getElem_inj_iff hQ.2.1).mp hspec.2
    rw [hcard_eq]
    apply no_consec_card_le_sharp p idx
    intro a b hab ⟨ha, hb⟩
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hstep : G.Adj (Q[a.val]'(by omega)) (Q[b.val]'(by omega)) := by
      have h1 := isChain_adj_getElem hQ.2.2 (i := a.val) (by omega)
      simpa [hab] using h1
    exact isIndepSet_neighborSet_of_triangleFree G htri up ha' hb' hstep.ne hstep
  -- Neighbors of u0 and up on C
  let A : Finset (Fin c) := univ.filter (fun i : Fin c => G.Adj u0 (C[i.val]'i.isLt))
  let B : Finset (Fin c) := univ.filter (fun i : Fin c => G.Adj up (C[i.val]'i.isLt))
  have hdeg_split (u : V) (huH : u ∈ H) :
      (G.neighborFinset u).card = (G.neighborFinset u ∩ H).card + (G.neighborFinset u ∩ Cset).card := by
    have hun : G.neighborFinset u = (G.neighborFinset u ∩ H) ∪ (G.neighborFinset u ∩ Cset) := by
      ext x
      simp only [mem_union, mem_inter, G.mem_neighborFinset]
      exact ⟨fun hadj => (hHclosed u huH x hadj).imp (fun h => ⟨hadj, h⟩) (fun h => ⟨hadj, h⟩),
        fun h => h.elim And.left And.left⟩
    have hcard := congrArg Finset.card hun
    rwa [card_union_of_disjoint (hdisjHC.mono inter_subset_right inter_subset_right)] at hcard
  have hA_card_eq : A.card = (G.neighborFinset u0 ∩ Cset).card := by
    refine Finset.card_bij (fun i _ => C[i.val]'i.isLt) ?_ ?_ ?_
    · intro i hi
      exact mem_inter.mpr ⟨(G.mem_neighborFinset u0 _).mpr (mem_filter.mp hi).2,
        List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩
    · intro i1 _ i2 _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_inter.mp hx).2)
      exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, (G.mem_neighborFinset u0 _).mp (mem_inter.mp hx).1⟩, rfl⟩
  have hB_card_eq : B.card = (G.neighborFinset up ∩ Cset).card := by
    refine Finset.card_bij (fun i _ => C[i.val]'i.isLt) ?_ ?_ ?_
    · intro i hi
      exact mem_inter.mpr ⟨(G.mem_neighborFinset up _).mpr (mem_filter.mp hi).2,
        List.mem_toFinset.mpr (List.getElem_mem i.isLt)⟩
    · intro i1 _ i2 _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_inter.mp hx).2)
      exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, (G.mem_neighborFinset up _).mp (mem_inter.mp hx).1⟩, rfl⟩
  let hlf := (p + 1) / 2
  have hhlf_le : hlf ≤ K - 3 := by omega
  have hA_ge : K - hlf ≤ A.card := by
    have := hdeg u0; have := hdeg_split u0 hu0H; omega
  have hB_ge : K - hlf ≤ B.card := by
    have := hdeg up; have := hdeg_split up hupH; omega
  have hA_ge3 : 3 ≤ A.card := by omega
  have hB_ge3 : 3 ≤ B.card := by omega
  let S := A ∪ B
  let M := A ∩ B
  have hS_card : S.card + M.card = A.card + B.card := card_union_add_card_inter A B
  let L := S.sort (· ≤ ·)
  have hLlen : L.length = S.card := Finset.length_sort _
  have hLnodup : L.Nodup := Finset.sort_nodup _ _
  have hLmem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort _
  have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hLinc : ∀ r : ℕ, (h : r + 1 < L.length) → (L[r]'(by omega)).val < (L[r + 1]'h).val := by
    intro r hr
    have hle : L[r]'(by omega) ≤ L[r + 1]'hr := List.pairwise_iff_getElem.mp hLsorted r (r + 1) (by omega) hr (by omega)
    have hne : L[r]'(by omega) ≠ L[r + 1]'hr := fun e => by
      have := (List.Nodup.getElem_inj_iff hLnodup).mp e; omega
    exact lt_of_le_of_ne hle (fun e => hne (Fin.ext e))
  have hL3 : 3 ≤ L.length := by
    have : A.card ≤ S.card := card_le_card subset_union_left
    omega
  have hL2 : 2 ≤ L.length := by omega
  -- Gap lower bounds on L: every gap is ≥ 2; cross (A, B) or (B, A) gap is ≥ p + 2!
  have hgap_cross : ∀ r : Fin L.length,
      let a := L[r.val]'r.isLt
      let b := L[(r.val + 1) % L.length]'(Nat.mod_lt _ (by omega))
      ((a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A)) → p + 2 ≤ sortedGap c L r := by
    intro r a b hcross
    obtain ⟨hd1, hdc, hmod⟩ := sortedGap_props c L hL2 hLinc r
    have hCb : C[(a.val + sortedGap c L r) % c]'(Nat.mod_lt _ (by omega)) = C[b.val]'b.isLt := by
      congr 1
    rcases hcross with ⟨haA, hbB⟩ | ⟨haB, hbA⟩
    · have hgap := cyc_gap_ge_of_external_path C hC hCmax a.val (sortedGap c L r) a.isLt hd1 hdc
        Q hQ hQout (by rw [hu0_head]; exact ((mem_filter.mp haA).2).symm)
        (by rw [hup_last, hCb]; exact (mem_filter.mp hbB).2)
      omega
    · have hQr : IsSimplePath G Q.reverse :=
        ⟨List.reverse_ne_nil_iff.mpr hQ.1, List.nodup_reverse.mpr hQ.2.1, isChain_reverse hQ.2.2⟩
      have hQrout : ∀ x ∈ Q.reverse, x ∉ C := fun x hx => hQout x (List.mem_reverse.mp hx)
      have hgap := cyc_gap_ge_of_external_path C hC hCmax a.val (sortedGap c L r) a.isLt hd1 hdc
        Q.reverse hQr hQrout
        (by rw [List.head_reverse, hup_last]; exact ((mem_filter.mp haB).2).symm)
        (by rw [List.getLast_reverse, hu0_head, hCb]; exact (mem_filter.mp hbA).2)
      rw [List.length_reverse] at hgap
      omega
  have hgap2 : ∀ r : Fin L.length, 2 ≤ sortedGap c L r := by
    intro r
    obtain ⟨hd1, hdc, hmod⟩ := sortedGap_props c L hL2 hLinc r
    let a := L[r.val]'r.isLt
    let b := L[(r.val + 1) % L.length]'(Nat.mod_lt _ (by omega))
    have haS : a ∈ S := (hLmem a).mp (List.getElem_mem r.isLt)
    have hbS : b ∈ S := (hLmem b).mp (List.getElem_mem (Nat.mod_lt _ (by omega)))
    have hCb : C[(a.val + sortedGap c L r) % c]'(Nat.mod_lt _ (by omega)) = C[b.val]'b.isLt := by
      congr 1
    rcases mem_union.mp haS with haA | haB
    · rcases mem_union.mp hbS with hbA | hbB
      · have h1 := cyc_gap_ge_of_external_path C hC hCmax a.val (sortedGap c L r) a.isLt hd1 hdc
          [u0] ⟨by simp, by simp, by simp⟩ (fun x hx => by simp at hx; subst hx; exact hQout u0 (List.getElem_mem (by omega)))
          (by simpa using ((mem_filter.mp haA).2).symm)
          (by dsimp only [List.getLast_singleton]; rw [hCb]; exact (mem_filter.mp hbA).2)
        simpa using h1
      · have := hgap_cross r (Or.inl ⟨haA, hbB⟩); omega
    · rcases mem_union.mp hbS with hbA | hbB
      · have := hgap_cross r (Or.inr ⟨haB, hbA⟩); omega
      · have h1 := cyc_gap_ge_of_external_path C hC hCmax a.val (sortedGap c L r) a.isLt hd1 hdc
          [up] ⟨by simp, by simp, by simp⟩ (fun x hx => by simp at hx; subst hx; exact hQout up (List.getElem_mem (by omega)))
          (by simpa using ((mem_filter.mp haB).2).symm)
          (by dsimp only [List.getLast_singleton]; rw [hCb]; exact (mem_filter.mp hbB).2)
        simpa using h1
  have hsum_gaps := sortedGap_sum_eq c L (by omega) hLinc
  -- Helper: if T is a set of indices with gap ≥ p + 2, then 2 * S.card + p * T.card ≤ c
  have hsum_long : ∀ T : Finset (Fin L.length), (∀ r ∈ T, p + 2 ≤ sortedGap c L r) →
      2 * S.card + p * T.card ≤ c := by
    intro T hT
    have hlb : ∀ r : Fin L.length, (2 + if r ∈ T then p else 0) ≤ sortedGap c L r := by
      intro r
      split_ifs with hr
      · have := hT r hr; omega
      · exact hgap2 r
    have hle := Finset.sum_le_sum (s := (univ : Finset (Fin L.length))) (fun r _ => hlb r)
    rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul] at hle
    have hfilt : (univ.filter (fun r => r ∈ T)) = T := by ext r; simp
    rw [hfilt, hsum_gaps] at hle
    have hLlen_eq : L.length = S.card := hLlen
    have : 2 * L.length = L.length * 2 := mul_comm _ _
    have : p * T.card = T.card * p := mul_comm _ _
    omega
  -- Split by whether M = ∅, M ≠ ∅ ∧ S ≠ M, or S = M
  by_cases hM0 : M.card = 0
  · -- Subcase 2a: M = ∅ (A and B disjoint, both nonempty)
    have hMempty : M = ∅ := card_eq_zero.mp hM0
    have hdisjAB : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hMempty
    obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B.card)
    obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.mp ((hLmem a0).mpr (mem_union_left B ha0))
    obtain ⟨ib, hib, hb_eq⟩ := List.mem_iff_getElem.mp ((hLmem b0).mpr (mem_union_right A hb0))
    have hP_AB := cyc_transition_exists (k := L.length) (by omega)
      (fun r => L[r.val]'r.isLt ∈ A)
      ⟨⟨ia, hia⟩, by simpa [ha_eq] using ha0⟩
      ⟨⟨ib, hib⟩, fun h => Finset.disjoint_left.mp hdisjAB (by simpa [hb_eq] using h) hb0⟩
    have hP_BA := cyc_transition_exists (k := L.length) (by omega)
      (fun r => L[r.val]'r.isLt ∉ A)
      ⟨⟨ib, hib⟩, fun h => Finset.disjoint_left.mp hdisjAB (by simpa [hb_eq] using h) hb0⟩
      ⟨⟨ia, hia⟩, by simp [ha_eq, ha0]⟩
    obtain ⟨r1, hr1A, hr1nA⟩ := hP_AB
    obtain ⟨r2, hr2nA, hr2nnA⟩ := hP_BA
    have hr2A : L[(r2.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈ A := by
      by_contra h; exact hr2nnA h
    have hr12_ne : r1 ≠ r2 := fun e => hr2nA (e ▸ hr1A)
    have hr1B : L[(r1.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈ B := by
      rcases mem_union.mp ((hLmem _).mp (List.getElem_mem (Nat.mod_lt _ (by omega)))) with h | h
      · exact (hr1nA h).elim
      · exact h
    have hr2B : L[r2.val]'r2.isLt ∈ B := by
      rcases mem_union.mp ((hLmem _).mp (List.getElem_mem r2.isLt)) with h | h
      · exact (hr2nA h).elim
      · exact h
    have hT := hsum_long {r1, r2} (fun r hr => by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with h | h
      · rw [h]; exact hgap_cross r1 (Or.inl ⟨hr1A, hr1B⟩)
      · rw [h]; exact hgap_cross r2 (Or.inr ⟨hr2B, hr2A⟩))
    rw [card_pair hr12_ne] at hT
    omega
  · -- M ≠ ∅ ⇒ p ≥ 2 (since p = 1 ⇒ G.Adj u0 up ⇒ A ∩ B = ∅ by triangle-free!)
    have hMpos : 1 ≤ M.card := by omega
    have hp2 : 2 ≤ p := by
      by_contra hlt
      have hp1_eq : p = 1 := by omega
      have hadj01 : G.Adj u0 up := by
        have h1 := isChain_adj_getElem hQ.2.2 (i := 0) (by omega)
        simpa [u0, up, hp1_eq] using h1
      obtain ⟨i0, hi0⟩ := card_pos.mp hMpos
      have h1 := (mem_filter.mp (mem_inter.mp hi0).1).2
      have h2 := (mem_filter.mp (mem_inter.mp hi0).2).2
      exact isIndepSet_neighborSet_of_triangleFree G htri (C[i0.val]'i0.isLt)
        h1.symm h2.symm hadj01.ne hadj01
    by_cases hSM : S = M
    · -- Subcase 2c: S = M (so A = B = M)
      have hM_all : ∀ r : Fin L.length, p + 2 ≤ sortedGap c L r := by
        intro r
        have haM : L[r.val]'r.isLt ∈ M := hSM ▸ (hLmem _).mp (List.getElem_mem r.isLt)
        have hbM : L[(r.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈ M :=
          hSM ▸ (hLmem _).mp (List.getElem_mem (Nat.mod_lt _ (by omega)))
        exact hgap_cross r (Or.inl ⟨(mem_inter.mp haM).1, (mem_inter.mp hbM).2⟩)
      have hc_ge : (p + 2) * M.card ≤ c := by
        have hT := hsum_long univ (fun r _ => hM_all r)
        rw [card_univ, Fintype.card_fin, hLlen, hSM] at hT
        nlinarith
      have hM_ge : K - hlf ≤ M.card := by
        have : A ⊆ M := by rw [← hSM]; exact subset_union_left
        have := card_le_card this; omega
      by_cases hp4 : 4 ≤ p
      · -- p ≥ 4: (p + 2) * (K - hlf) + (p + 1) ≥ 4 * K + p - 3 ≥ 4 * K + 1!
        have hmul : (p + 2) * (K - hlf) ≤ c := le_trans (Nat.mul_le_mul_left _ hM_ge) hc_ge
        have hkey : 4 * K ≤ (p + 2) * (K - hlf) + 4 := subcase2c_quad_bound K p hK5 hp4 hbig
        omega
      · -- p ∈ {2, 3}: if H.card ≥ p + 2 we win immediately; if H.card = p + 1 use u1 = Q[1]!
        have hp23 : p = 2 ∨ p = 3 := by omega
        by_cases hHbig : p + 2 ≤ H.card
        · have hmul : (p + 2) * (K - hlf) ≤ c := le_trans (Nat.mul_le_mul_left _ hM_ge) hc_ge
          rcases hp23 with hp2' | hp3'
          · rw [hp2'] at hmul; have hhlf2 : hlf = 1 := by dsimp only [hlf]; omega
            rw [hhlf2] at hmul; omega
          · rw [hp3'] at hmul; have hhlf3 : hlf = 2 := by dsimp only [hlf]; omega
            rw [hhlf3] at hmul; omega
        · have hHcard : H.card = p + 1 := by omega
          have hHeqQ : Q.toFinset = H :=
            eq_of_subset_of_card_le hQsubH (by rw [List.toFinset_card_of_nodup hQ.2.1]; omega)
          let u1 := Q[1]'(by omega)
          have hu1H : u1 ∈ H := hQH u1 (List.getElem_mem (by omega))
          have hadj01 : G.Adj u0 u1 := isChain_adj_getElem hQ.2.2 (i := 0) (by omega)
          have hadj12 : G.Adj u1 (Q[2]'(by omega)) := isChain_adj_getElem hQ.2.2 (i := 1) (by omega)
          -- d_H(u1) ≤ 2 (only u0 and Q[2]; cannot hit Q[3] when p = 3 by triangle-freeness!)
          have hu1_degH : (G.neighborFinset u1 ∩ H).card ≤ 2 := by
            have hsub : G.neighborFinset u1 ∩ H ⊆ {u0, Q[2]'(by omega)} := by
              intro x hx
              have hxQ : x ∈ Q := List.mem_toFinset.mp (hHeqQ.symm ▸ (mem_inter.mp hx).2)
              have hadj1x : G.Adj u1 x := (G.mem_neighborFinset u1 x).mp (mem_inter.mp hx).1
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxQ
              have hj0 : j = 0 ∨ j = 2 := by
                by_contra hne
                push Not at hne
                have hj1 : j ≠ 1 := fun e => hadj1x.ne (by subst e; rfl)
                have hj3 : j = 3 ∧ p = 3 := by omega
                have h23 : G.Adj (Q[2]'(by omega)) (Q[3]'(by omega)) :=
                  isChain_adj_getElem hQ.2.2 (i := 2) (by omega)
                have h13 : G.Adj u1 (Q[3]'(by omega)) := by
                  have hEq : Q[j]'hj = Q[3]'(by omega) := by congr 1; exact hj3.1
                  exact hEq ▸ hadj1x
                exact isIndepSet_neighborSet_of_triangleFree G htri u1 hadj12 h13 h23.ne h23
              rcases hj0 with rfl | rfl
              · exact mem_insert_self u0 _
              · exact mem_insert_of_mem (mem_singleton_self _)
            exact le_trans (card_le_card hsub) (card_le_two)
          have hu1_degC : 1 ≤ (G.neighborFinset u1 ∩ Cset).card := by
            have := hdeg u1; have := hdeg_split u1 hu1H; omega
          obtain ⟨zV, hzV⟩ := card_pos.mp hu1_degC
          have hadj1z : G.Adj u1 zV := (G.mem_neighborFinset u1 zV).mp (mem_inter.mp hzV).1
          obtain ⟨jz, hjz, hzV_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_inter.mp hzV).2)
          let z : Fin c := ⟨jz, hjz⟩
          have hz_not_L : z ∉ L := by
            intro hzL
            have hzA : z ∈ A := (mem_inter.mp (hSM ▸ (hLmem z).mp hzL)).1
            have hadj0z : G.Adj u0 zV := by rw [← hzV_eq]; exact (mem_filter.mp hzA).2
            exact isIndepSet_neighborSet_of_triangleFree G htri zV hadj0z.symm hadj1z.symm hadj01.ne hadj01
          obtain ⟨r0, d1, d2, hd1_1, hd1_c, hd2_1, hd2_c, hd_sum, hmod1, hmod2⟩ :=
            sortedGap_split_by_point c L hL2 hLinc z hz_not_L
          let a0 := L[r0.val]'r0.isLt
          let b0 := L[(r0.val + 1) % L.length]'(Nat.mod_lt _ (by omega))
          have ha0M : a0 ∈ M := hSM ▸ (hLmem a0).mp (List.getElem_mem r0.isLt)
          have hb0M : b0 ∈ M := hSM ▸ (hLmem b0).mp (List.getElem_mem (Nat.mod_lt _ (by omega)))
          have hCz : C[(a0.val + d1) % c]'(Nat.mod_lt _ (by omega)) = zV := by
            rw [← hzV_eq]; congr 1
          have hCb0 : C[(z.val + d2) % c]'(Nat.mod_lt _ (by omega)) = C[b0.val]'b0.isLt := by
            congr 1
          -- Show d1 ≥ p + 1 and d2 ≥ p + 1 using subpaths of Q
          have hd1_ge : p + 1 ≤ d1 := by
            rcases hp23 with hp2' | hp3'
            · -- p = 2: path [u0, u1] of length 2 from a0 ∈ A to z ~ u1
              have hP01 : IsSimplePath G [u0, u1] :=
                ⟨by simp, by simp [hadj01.ne], by simp [hadj01]⟩
              have hP01out : ∀ x ∈ ([u0, u1] : List V), x ∉ C := by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hQout u0 (List.getElem_mem (by omega))
                · exact hQout u1 (List.getElem_mem (by omega))
              have hg := cyc_gap_ge_of_external_path C hC hCmax a0.val d1 a0.isLt hd1_1 hd1_c
                [u0, u1] hP01 hP01out
                (by simpa using ((mem_filter.mp (mem_inter.mp ha0M).1).2).symm)
                (by change G.Adj u1 (C[(a0.val + d1) % c]'(Nat.mod_lt _ (by omega))); rw [hCz]; exact hadj1z)
              simpa [hp2'] using hg
            · -- p = 3: path [up, Q[2], u1] of length 3 from a0 ∈ B to z ~ u1
              let u2 := Q[2]'(by omega)
              have h23 : G.Adj up u2 := by
                have h1 := isChain_adj_getElem hQ.2.2 (i := 2) (by omega)
                have hup3 : up = Q[3]'(by omega) := by dsimp only [up]; congr 1
                rw [hup3]; exact h1.symm
              have h21 : G.Adj u2 u1 := hadj12.symm
              have hne_31 : up ≠ u1 := by
                intro e
                have hup3 : up = Q[3]'(by omega) := by dsimp only [up]; congr 1
                rw [hup3] at e
                have := (List.Nodup.getElem_inj_iff hQ.2.1).mp e; omega
              have hP321 : IsSimplePath G [up, u2, u1] :=
                ⟨by simp, by simp [h23.ne, hne_31, h21.ne], by simp [h23, h21]⟩
              have hP321out : ∀ x ∈ ([up, u2, u1] : List V), x ∉ C := by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl
                · exact hQout up (List.getElem_mem (by omega))
                · exact hQout u2 (List.getElem_mem (by omega))
                · exact hQout u1 (List.getElem_mem (by omega))
              have hg := cyc_gap_ge_of_external_path C hC hCmax a0.val d1 a0.isLt hd1_1 hd1_c
                [up, u2, u1] hP321 hP321out
                (by simpa using ((mem_filter.mp (mem_inter.mp ha0M).2).2).symm)
                (by change G.Adj u1 (C[(a0.val + d1) % c]'(Nat.mod_lt _ (by omega))); rw [hCz]; exact hadj1z)
              simpa [hp3'] using hg
          have hd2_ge : p + 1 ≤ d2 := by
            rcases hp23 with hp2' | hp3'
            · -- p = 2: path [u1, up] of length 2 from z ~ u1 to b0 ∈ B
              have h1p : G.Adj u1 up := by
                have hup2 : up = Q[2]'(by omega) := by dsimp only [up]; congr 1
                rw [hup2]; exact hadj12
              have hP12 : IsSimplePath G [u1, up] :=
                ⟨by simp, by simp [h1p.ne], by simp [h1p]⟩
              have hP12out : ∀ x ∈ ([u1, up] : List V), x ∉ C := by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hQout u1 (List.getElem_mem (by omega))
                · exact hQout up (List.getElem_mem (by omega))
              have hg := cyc_gap_ge_of_external_path C hC hCmax z.val d2 z.isLt hd2_1 hd2_c
                [u1, up] hP12 hP12out
                (by simpa [z, hzV_eq] using hadj1z.symm)
                (by change G.Adj up (C[(z.val + d2) % c]'(Nat.mod_lt _ (by omega))); rw [hCb0]; exact (mem_filter.mp (mem_inter.mp hb0M).2).2)
              simpa [hp2'] using hg
            · -- p = 3: path [u1, Q[2], up] of length 3 from z ~ u1 to b0 ∈ B
              let u2 := Q[2]'(by omega)
              have h12 : G.Adj u1 u2 := hadj12
              have h23 : G.Adj u2 up := by
                have h1 := isChain_adj_getElem hQ.2.2 (i := 2) (by omega)
                have hup3 : up = Q[3]'(by omega) := by dsimp only [up]; congr 1
                rw [hup3]; exact h1
              have hne_13 : u1 ≠ up := by
                intro e
                have hup3 : up = Q[3]'(by omega) := by dsimp only [up]; congr 1
                rw [hup3] at e
                have := (List.Nodup.getElem_inj_iff hQ.2.1).mp e; omega
              have hP123 : IsSimplePath G [u1, u2, up] :=
                ⟨by simp, by simp [h12.ne, hne_13, h23.ne], by simp [h12, h23]⟩
              have hP123out : ∀ x ∈ ([u1, u2, up] : List V), x ∉ C := by
                intro x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl
                · exact hQout u1 (List.getElem_mem (by omega))
                · exact hQout u2 (List.getElem_mem (by omega))
                · exact hQout up (List.getElem_mem (by omega))
              have hg := cyc_gap_ge_of_external_path C hC hCmax z.val d2 z.isLt hd2_1 hd2_c
                [u1, u2, up] hP123 hP123out
                (by simpa [z, hzV_eq] using hadj1z.symm)
                (by change G.Adj up (C[(z.val + d2) % c]'(Nat.mod_lt _ (by omega))); rw [hCb0]; exact (mem_filter.mp (mem_inter.mp hb0M).2).2)
              simpa [hp3'] using hg
          have hr0_ge : 2 * p + 2 ≤ sortedGap c L r0 := by omega
          have hlb : ∀ r : Fin L.length, ((p + 2) + if r = r0 then p else 0) ≤ sortedGap c L r := by
            intro r
            split_ifs with hr
            · subst hr; omega
            · exact hM_all r
          have hle := Finset.sum_le_sum (s := (univ : Finset (Fin L.length))) (fun r _ => hlb r)
          rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
            Finset.sum_ite_eq', if_pos (mem_univ r0), hsum_gaps] at hle
          have hmul : (p + 2) * (K - hlf) + p ≤ c := by
            have hLM : L.length = M.card := by rw [hLlen, hSM]
            have hcomm : L.length * (p + 2) = (p + 2) * M.card := by rw [hLM, mul_comm]
            have := Nat.mul_le_mul_left (p + 2) hM_ge
            omega
          rcases hp23 with hp2' | hp3'
          · rw [hp2'] at hmul; have hhlf2 : hlf = 1 := by dsimp only [hlf]; omega
            rw [hhlf2] at hmul; omega
          · rw [hp3'] at hmul; have hhlf3 : hlf = 2 := by dsimp only [hlf]; omega
            rw [hhlf3] at hmul; omega
    · -- Subcase 2b: M ≠ ∅ and S ≠ M ⇒ at least M.card + 1 long gaps!
      have hMsubS : M ⊆ S := inter_subset_left.trans subset_union_left
      have hS_not_M : ∃ x ∈ S, x ∉ M := by
        by_contra hall; push Not at hall
        exact hSM (Subset.antisymm hall hMsubS)
      obtain ⟨x0, hx0S, hx0nM⟩ := hS_not_M
      obtain ⟨m0, hm0M⟩ := card_pos.mp hMpos
      obtain ⟨ix, hix, hx_eq⟩ := List.mem_iff_getElem.mp ((hLmem x0).mpr hx0S)
      obtain ⟨im, him, hm_eq⟩ := List.mem_iff_getElem.mp ((hLmem m0).mpr (hMsubS hm0M))
      obtain ⟨r0, hr0nM, hr0nnM⟩ := cyc_transition_exists (k := L.length) (by omega)
        (fun r => L[r.val]'r.isLt ∉ M)
        ⟨⟨ix, hix⟩, by simpa [hx_eq] using hx0nM⟩
        ⟨⟨im, him⟩, by simp [hm_eq, hm0M]⟩
      have hr0_next_M : L[(r0.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈ M := by
        by_contra h; exact hr0nnM h
      let TM : Finset (Fin L.length) := univ.filter (fun r => L[r.val]'r.isLt ∈ M)
      have hTM_card : TM.card = M.card := by
        refine Finset.card_bij (fun r _ => L[r.val]'r.isLt) ?_ ?_ ?_
        · intro r hr; exact (mem_filter.mp hr).2
        · intro r1 _ r2 _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hLnodup).mp heq)
        · intro m hm
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hLmem m).mpr (hMsubS hm))
          exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
      have hr0_not_TM : r0 ∉ TM := fun h => hr0nM (mem_filter.mp h).2
      have hT := hsum_long (insert r0 TM) (fun r hr => by
        rcases mem_insert.mp hr with h | hrTM
        · rw [h]
          have haS : L[r0.val]'r0.isLt ∈ S := (hLmem _).mp (List.getElem_mem r0.isLt)
          rcases mem_union.mp haS with haA | haB
          · exact hgap_cross r0 (Or.inl ⟨haA, (mem_inter.mp hr0_next_M).2⟩)
          · exact hgap_cross r0 (Or.inr ⟨haB, (mem_inter.mp hr0_next_M).1⟩)
        · have haM : L[r.val]'r.isLt ∈ M := (mem_filter.mp hrTM).2
          have hbS : L[(r.val + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈ S :=
            (hLmem _).mp (List.getElem_mem (Nat.mod_lt _ (by omega)))
          rcases mem_union.mp hbS with hbA | hbB
          · exact hgap_cross r (Or.inr ⟨(mem_inter.mp haM).2, hbA⟩)
          · exact hgap_cross r (Or.inl ⟨(mem_inter.mp haM).1, hbB⟩))
      rw [card_insert_of_notMem hr0_not_TM, hTM_card] at hT
      -- 2 * S.card + p * (M.card + 1) ≤ c and S.card + M.card = A.card + B.card
      -- ⇒ 2 * (A.card + B.card) + (p - 2) * M.card + p ≤ c
      -- Since M.card ≥ 1 and p ≥ 2: (p - 2) * M.card ≥ p - 2!
      have hpm : p - 2 ≤ (p - 2) * M.card := Nat.le_mul_of_pos_right (p - 2) hMpos
      have hc_lb : 2 * (A.card + B.card) + 2 * p - 2 ≤ c := by
        have : 2 * (S.card + M.card) + (p - 2) * M.card + p = 2 * S.card + p * (M.card + 1) := by
          zify [show 2 ≤ p by omega]; ring
        omega
      -- 4 * K - 4 * hlf + 2 * p - 2 ≤ c and p + 1 ≤ H.card
      -- Check parity of p:
      -- If p even: 2 * hlf = p ⇒ 4 * K + p - 1 ≤ |V| (≥ 4 * K and ≥ 4 * K + p - 3!)
      -- If p odd (≥ 3): 2 * hlf = p + 1 ⇒ 4 * K + p - 3 ≤ |V| (≥ 4 * K since p ≥ 3!)
      have h2hlf_cases : (p % 2 = 0 ∧ 2 * hlf = p) ∨ (p % 2 = 1 ∧ 3 ≤ p ∧ 2 * hlf = p + 1) := by
        dsimp only [hlf]; omega
      rcases h2hlf_cases with ⟨_, h2e⟩ | ⟨_, hp3, h2o⟩
      · omega
      · omega

/- ### Exported corollaries: dominating longest cycle up to `4 * κ - 1` and component path bound -/

private theorem dominating_longest_cycle_of_card_le_four_mul_sub_one_aux [DecidableRel G.Adj]
    (hG : G.Connected) (htri : G.CliqueFree 3)
    (hK5 : 5 ≤ vertexConnectivity G)
    (hn : Fintype.card V ≤ 4 * vertexConnectivity G - 1)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length) :
    ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v := by
  intro u v huC hvC huv
  have hP : IsSimplePath G [u, v] := ⟨by simp, by simp [huv.ne], by simp [huv]⟩
  have hPout : ∀ x ∈ ([u, v] : List V), x ∉ C := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  have hbd := longest_path_component_card_bound_aux hG htri hK5 C hC hCge hCmax [u, v] hP (by simp) hPout
  rcases hbd with ⟨h1, _⟩ | h2 <;> omega

private theorem component_longest_path_le_of_compact_aux [DecidableRel G.Adj]
    (hG : G.Connected) (htri : G.CliqueFree 3)
    (hK5 : 5 ≤ vertexConnectivity G)
    (hn : Fintype.card V ≤ 5 * (vertexConnectivity G - 1))
    (C : List V) (hC : IsSimpleCycle G C)
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (P : List V) (hP : IsSimplePath G P) (hP2 : 2 ≤ P.length)
    (hPout : ∀ x ∈ P, x ∉ C) :
    4 * vertexConnectivity G + P.length ≤ Fintype.card V + 4 := by
  have hbd := longest_path_component_card_bound_aux hG htri hK5 C hC hCge hCmax P hP hP2 hPout
  rcases hbd with ⟨_, h1⟩ | h2
  · exact h1
  · omega

omit [Fintype V] [DecidableEq V] in
private theorem walk_of_chain_aux : ∀ (a : V) (t : List V),
    (a :: t).IsChain G.Adj →
    ∃ p : G.Walk a ((a :: t).getLast (List.cons_ne_nil a t)), p.support = a :: t
  | a, [], _ => ⟨Walk.nil, rfl⟩
  | a, b :: t, hch => by
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
    have hch' : (b :: t).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
    obtain ⟨p, hp⟩ := walk_of_chain_aux b t hch'
    refine ⟨Walk.cons hab (p.copy rfl (List.getLast_cons (List.cons_ne_nil b t)).symm), ?_⟩
    rw [Walk.support_cons, Walk.support_copy, hp]

omit [Fintype V] [DecidableEq V] in
private theorem walk_of_chain : ∀ (L : List V) (hne : L ≠ []),
    L.IsChain G.Adj →
    ∃ p : G.Walk (L.head hne) (L.getLast hne), p.support = L
  | [], hne, _ => (hne rfl).elim
  | a :: t, _, hch => walk_of_chain_aux a t hch

private theorem hamiltonian_of_list_chain (L : List V)
    (hL : IsSimplePath G L) (hlen : L.length = Fintype.card V) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨hne, hnodup, hch⟩ := hL
  obtain ⟨p, hp⟩ := walk_of_chain L hne hch
  refine ⟨L.head hne, L.getLast hne, p, fun v => ?_⟩
  rw [hp]
  have hmem : v ∈ L := by
    have hsub : L.toFinset ⊆ univ := subset_univ _
    have hcard : L.toFinset.card = (univ : Finset V).card := by
      rw [List.toFinset_card_of_nodup hnodup, hlen, card_univ]
    have heq : L.toFinset = univ := eq_of_subset_of_card_le hsub (by omega)
    exact List.mem_toFinset.mp (heq.symm ▸ mem_univ v)
  exact List.count_eq_one_of_mem hnodup hmem

/- ### Existence of a longest cycle of length `≥ 2κ` -/

private theorem exists_cycle_ge_two_mul_deg [DecidableRel G.Adj]
    (hG : G.Connected) (htri : G.CliqueFree 3)
    (hdeg : ∀ v : V, 2 ≤ (G.neighborFinset v).card) :
    ∃ C : List V, IsSimpleCycle G C ∧ ∀ v : V, (G.neighborFinset v).card * 2 ≤ C.length ∨
      ∃ u : V, (G.neighborFinset u).card * 2 ≤ C.length := by
  classical
  obtain ⟨v0⟩ := hG.nonempty
  have hex : ∃ L : List V, IsSimplePath G L := ⟨[v0], by simp [IsSimplePath]⟩
  have hbd : ∀ L : List V, IsSimplePath G L → L.length ≤ Fintype.card V := fun L hL => by
    have := List.Nodup.length_le_card hL.2.1; exact this
  -- Choose a longest simple path L
  let S_len : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter (fun m =>
    ∃ L : List V, IsSimplePath G L ∧ L.length = m)
  have hS_ne : S_len.Nonempty := ⟨1, mem_filter.mpr ⟨mem_range.mpr (by
    have := Fintype.card_pos_iff.mpr hG.nonempty; omega), [v0], by simp [IsSimplePath], rfl⟩⟩
  let m := S_len.max' hS_ne
  obtain ⟨L, hL, hLlen⟩ := (mem_filter.mp (Finset.max'_mem S_len hS_ne)).2
  have hLmax : ∀ Q : List V, IsSimplePath G Q → Q.length ≤ L.length := fun Q hQ => by
    rw [hLlen]
    exact Finset.le_max' S_len Q.length (mem_filter.mpr ⟨mem_range.mpr (by have := hbd Q hQ; omega), Q, hQ, rfl⟩)
  let u := L.head hL.1
  have hu_nb_in_L : ∀ x ∈ G.neighborFinset u, x ∈ L := by
    intro x hx
    by_contra hxL
    have hxu : G.Adj x u := ((G.mem_neighborFinset u x).mp hx).symm
    have hQ : IsSimplePath G (x :: L) := by
      refine ⟨List.cons_ne_nil x L, List.nodup_cons.mpr ⟨hxL, hL.2.1⟩, ?_⟩
      cases hLeq : L with
      | nil => exact (hL.1 hLeq).elim
      | cons a t =>
        have ha : a = u := by simp [u, hLeq]
        rw [List.isChain_cons_cons]
        exact ⟨ha.symm ▸ hxu, hLeq ▸ hL.2.2⟩
    have := hLmax (x :: L) hQ
    simp at this
  -- Map each neighbor of u to its index in L
  let idxSet : Finset ℕ := (Finset.range L.length).filter (fun i =>
    ∃ hi : i < L.length, G.Adj u L[i])
  have hidx_card : idxSet.card = (G.neighborFinset u).card := by
    refine Finset.card_bij (fun i hi => L[i]'((mem_filter.mp hi).2.choose)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hLt, hadj⟩ := (mem_filter.mp hi).2
      exact (G.mem_neighborFinset u _).mpr hadj
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < L.length := mem_range.mp (mem_filter.mp hi₁).1
      have h2 : i₂ < L.length := mem_range.mp (mem_filter.mp hi₂).1
      exact (List.Nodup.getElem_inj_iff hL.2.1).mp heq
    · intro x hx
      have hxL := hu_nb_in_L x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxL
      exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hi, (G.mem_neighborFinset u _).mp hx⟩, rfl⟩
  have hidx_pos : ∀ i ∈ idxSet, 1 ≤ i := by
    intro i hi
    obtain ⟨hLt, hadj⟩ := (mem_filter.mp hi).2
    by_contra! h0
    have hi0 : i = 0 := by omega
    subst hi0
    have h0eq : L[0] = u := (List.head_eq_getElem_zero hL.1).symm
    exact hadj.ne h0eq.symm
  have hidx_noconsec : ∀ i ∈ idxSet, i + 1 ∉ idxSet := by
    intro i hi hi1
    obtain ⟨hLt, hadj1⟩ := (mem_filter.mp hi).2
    obtain ⟨hLt2, hadj2⟩ := (mem_filter.mp hi1).2
    have hstep : G.Adj L[i] L[i + 1] := isChain_adj_getElem hL.2.2 hLt2
    exact isIndepSet_neighborSet_of_triangleFree G htri u hadj1 hadj2 hstep.ne hstep
  have hidx_ne : idxSet.Nonempty := by
    rw [← card_pos, hidx_card]; have := hdeg u; omega
  let jmax := idxSet.max' hidx_ne
  have hjmax_mem : jmax ∈ idxSet := Finset.max'_mem idxSet hidx_ne
  obtain ⟨hjmax_lt, hjmax_adj⟩ := (mem_filter.mp hjmax_mem).2
  -- Show 2 * idxSet.card - 1 ≤ jmax via disjoint pairs {i, i+1} inside [1, jmax+1]
  have hjmax_ge : 2 * idxSet.card ≤ jmax + 1 := by
    let pairs : Finset ℕ := idxSet ∪ idxSet.image (· + 1)
    have hdisj : Disjoint idxSet (idxSet.image (· + 1)) := by
      apply Finset.disjoint_left.mpr
      intro x hx1 hx2
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx2
      exact hidx_noconsec y hy hx1
    have hsub : pairs ⊆ (Finset.Icc 1 (jmax + 1)) := by
      intro x hx
      rcases mem_union.mp hx with hx1 | hx2
      · exact mem_Icc.mpr ⟨hidx_pos x hx1, by have := Finset.le_max' idxSet x hx1; omega⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx2
        exact mem_Icc.mpr ⟨by have := hidx_pos y hy; omega, by have := Finset.le_max' idxSet y hy; omega⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (fun _ _ h => by omega),
      Nat.card_Icc] at hc
    omega
  -- Now C = L.take (jmax + 1) is a simple cycle of length jmax + 1 ≥ 2 * deg(u)!
  let C := L.take (jmax + 1)
  have hClen : C.length = jmax + 1 := List.length_take_of_le (by omega)
  have hCge3 : 3 ≤ C.length := by have := hdeg u; omega
  have hCne : C ≠ [] := by intro h; rw [h] at hCge3; simp at hCge3
  have hCnodup : C.Nodup := hL.2.1.sublist (List.take_sublist _ _)
  have hCchain : C.IsChain G.Adj := hL.2.2.take (jmax + 1)
  have hChead : C.head hCne = u := by
    rw [List.head_eq_getElem_zero, List.getElem_take, ← List.head_eq_getElem_zero hL.1]
  have hClast : C.getLast hCne = L[jmax] := by
    rw [List.getLast_eq_getElem]
    simp only [C, hClen, Nat.add_sub_cancel, List.getElem_take]
  refine ⟨C, ⟨hCge3, hCnodup, hCchain, hCne, ?_⟩, fun _ => Or.inr ⟨u, by omega⟩⟩
  rw [hClast, hChead]
  exact hjmax_adj.symm


/-- `z` is an interior vertex of `L` whose immediate predecessor and successor on `L` both lie in `S`. -/
private def IsInteriorNeighborsIn (L : List V) (z : V) (S : Finset V) : Prop :=
  ∃ (p : ℕ) (hp0 : 0 < p) (hp1 : p + 1 < L.length),
    L[p]'(by omega) = z ∧ L[p - 1]'(by omega) ∈ S ∧ L[p + 1]'hp1 ∈ S

omit [Fintype V] [DecidableEq V] in
private theorem isInterior_reverse {L : List V} {z : V} {S : Finset V}
    (h : IsInteriorNeighborsIn L z S) : IsInteriorNeighborsIn L.reverse z S := by
  obtain ⟨p, hp0, hp1, hzp, hprev, hnext⟩ := h
  have hrev_len : L.reverse.length = L.length := List.length_reverse
  refine ⟨L.length - 1 - p, by omega, by omega, ?_, ?_, ?_⟩
  · rw [List.getElem_reverse]
    have heq : L.length - 1 - (L.length - 1 - p) = p := by omega
    simpa [heq] using hzp
  · rw [List.getElem_reverse]
    have heq : L.length - 1 - (L.length - 1 - p - 1) = p + 1 := by omega
    simpa [heq] using hnext
  · rw [List.getElem_reverse]
    have heq : L.length - 1 - (L.length - 1 - p + 1) = p - 1 := by omega
    simpa [heq] using hprev

omit [Fintype V] [DecidableEq V] in
private theorem isInterior_append_left {P Q : List V} {z : V} {S : Finset V}
    (h : IsInteriorNeighborsIn P z S) : IsInteriorNeighborsIn (P ++ Q) z S := by
  obtain ⟨p, hp0, hp1, hzp, hprev, hnext⟩ := h
  refine ⟨p, hp0, by simp; omega, ?_, ?_, ?_⟩
  · rw [List.getElem_append_left (by omega)]; exact hzp
  · rw [List.getElem_append_left (by omega)]; exact hprev
  · rw [List.getElem_append_left (by omega)]; exact hnext

omit [Fintype V] [DecidableEq V] in
private theorem isInterior_append_right {P Q : List V} {z : V} {S : Finset V}
    (h : IsInteriorNeighborsIn Q z S) : IsInteriorNeighborsIn (P ++ Q) z S := by
  obtain ⟨p, hp0, hp1, hzp, hprev, hnext⟩ := h
  have hlen_app : (P ++ Q).length = P.length + Q.length := List.length_append
  refine ⟨P.length + p, by omega, by omega, ?_, ?_, ?_⟩
  · rw [List.getElem_append_right (by omega)]; simpa using hzp
  · rw [List.getElem_append_right (by omega)]
    have heq : P.length + p - 1 - P.length = p - 1 := by omega
    simpa [heq] using hprev
  · rw [List.getElem_append_right (by omega)]
    have heq : P.length + p + 1 - P.length = p + 1 := by omega
    simpa [heq] using hnext

omit [Fintype V] [DecidableEq V] in
private theorem isInterior_of_split {L : List V} {q : ℕ} (hq : q < L.length)
    {z : V} {S : Finset V}
    (h : IsInteriorNeighborsIn L z S)
    (hz_ne : z ≠ L[q])
    (hz_prev : q = 0 ∨ z ≠ L[q - 1]'(by omega))
    (hz_next : ∀ hq1 : q + 1 < L.length, z ≠ L[q + 1]'hq1) :
    IsInteriorNeighborsIn (L.take q) z S ∨ IsInteriorNeighborsIn (L.drop (q + 1)) z S := by
  obtain ⟨p, hp0, hp1, hzp, hprev, hnext⟩ := h
  have hpq : p ≠ q := fun e => hz_ne (hzp.symm.trans (by congr 1))
  by_cases hlt : p < q
  · left
    have hp1q : p + 1 < q := by
      by_contra! hge
      have hpq1 : p = q - 1 := by omega
      rcases hz_prev with rfl | hne
      · omega
      · exact hne (hzp.symm.trans (by congr 1))
    refine ⟨p, hp0, by rw [List.length_take]; omega, ?_, ?_, ?_⟩
    · rw [List.getElem_take]; exact hzp
    · rw [List.getElem_take]; exact hprev
    · rw [List.getElem_take]; exact hnext
  · right
    have hgt : q + 1 < p := by
      by_contra! hle
      have hpq1 : p = q + 1 := by omega
      exact hz_next (by omega) (hzp.symm.trans (by congr 1))
    refine ⟨p - (q + 1), by omega, by rw [List.length_drop]; omega, ?_, ?_, ?_⟩
    · rw [List.getElem_drop]; have heq : q + 1 + (p - (q + 1)) = p := by omega
      simpa [heq] using hzp
    · rw [List.getElem_drop]; have heq : q + 1 + (p - (q + 1) - 1) = p - 1 := by omega
      simpa [heq] using hprev
    · rw [List.getElem_drop]; have heq : q + 1 + (p - (q + 1) + 1) = p + 1 := by omega
      simpa [heq] using hnext

omit [Fintype V] in
/-- Master Woodall Hopping Lemma on a simple path `L` (`w ∉ L`).
If `Y 0 = {w}`, `X (j+1) = N_L(Y j)` (more generally `X (j+1) ⊆ N(Y j)` and `N_L(Y j) ⊆ X (j+1)`),
every `y ∈ Y j \ {w}` (`j < k`) is an interior vertex of `L` whose both immediate `L`-neighbors lie in `X j`,
`Y j` and `X j` are monotone, `Disjoint (Y j) (X k)` for `j < k`, and both endpoints of `L` lie in `X k`,
then `G` has a simple cycle of length `L.length + 1`. -/
private theorem woodall_hopping_path
    (w : V) (X Y : ℕ → Finset V)
    (hY0 : Y 0 = {w})
    (hY_mono : ∀ j, Y j ⊆ Y (j + 1))
    (hX_mono : ∀ j, X j ⊆ X (j + 1))
    (hX_adj : ∀ j, ∀ x ∈ X (j + 1), ∃ y ∈ Y j, G.Adj y x)
    (hY_nb : ∀ j, ∀ y ∈ Y j, ∀ x : V, G.Adj y x → x ∈ X (j + 1)) :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (L : List V) (hL : IsSimplePath G L), 2 ≤ L.length → w ∉ L →
      (∀ j, j < k → ∀ y ∈ Y j, y = w ∨ IsInteriorNeighborsIn L y (X j)) →
      (∀ j, j < k → Disjoint (Y j) (X k)) →
      L.head hL.1 ∈ X k →
      L.getLast hL.1 ∈ X k →
      ∃ D : List V, IsSimpleCycle G D ∧ D.length = L.length + 1 ∧ ∀ z ∈ D, z = w ∨ z ∈ L := by
  have hY_le : ∀ {a b}, a ≤ b → Y a ⊆ Y b := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih => exact ih.trans (hY_mono m)
  have hX_le : ∀ {a b}, a ≤ b → X a ⊆ X b := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih => exact ih.trans (hX_mono m)
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ L hL hL2 hwL hY_int hYX_disj hhead hlast
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨y1, hy1, hadj1⟩ := hX_adj 0 _ hhead
      obtain ⟨y2, hy2, hadj2⟩ := hX_adj 0 _ hlast
      rw [hY0, mem_singleton] at hy1 hy2
      subst y1; subst y2
      let D := w :: L
      have hDne : D ≠ [] := List.cons_ne_nil w L
      have hDnodup : D.Nodup := List.nodup_cons.mpr ⟨hwL, hL.2.1⟩
      have hDchain : D.IsChain G.Adj := by
        dsimp only [D]
        cases hLeq : L with
        | nil => exact (hL.1 hLeq).elim
        | cons a t =>
          rw [List.isChain_cons_cons]
          have ha : a = L.head hL.1 := by simp [hLeq]
          exact ⟨ha ▸ hadj1, hLeq ▸ hL.2.2⟩
      have hDlast : D.getLast hDne = L.getLast hL.1 := by
        simp [D, List.getLast_cons hL.1]
      refine ⟨D, ⟨by simp [D]; omega, hDnodup, hDchain, hDne, ?_⟩, by simp [D], fun z hz => by
        simpa [D] using hz⟩
      rw [hDlast]; simp only [D, List.head_cons]; exact hadj2.symm
    · have hk1 : 1 ≤ k := by omega
      have hdisj_prev : ∀ j, j < k → Disjoint (Y j) (X k) := fun j hj =>
        (hYX_disj j (by omega)).mono_right (hX_mono k)
      -- Helper: if x ∉ X k and x ∈ X (k+1), we get y ∈ Y k \ Y (k-1) with y ≠ w and interior pos p
      have hnew_parent : ∀ x ∈ X (k + 1), x ∉ X k →
          ∃ (y : V) (p : ℕ) (hp0 : 0 < p) (hp1 : p + 1 < L.length), y ∈ Y k ∧ (∀ j, j < k → y ∉ Y j) ∧
            G.Adj y x ∧ L[p]'(by omega) = y ∧ L[p - 1]'(by omega) ∈ X k ∧ L[p + 1]'hp1 ∈ X k := by
        intro x hx hx_not
        obtain ⟨y, hy, hyx⟩ := hX_adj k x hx
        have hy_not_lt : ∀ j, j < k → y ∉ Y j := by
          intro j hj hyj
          exact hx_not (hX_le (by omega) (hY_nb j y hyj x hyx))
        have hyw : y ≠ w := fun e => hy_not_lt 0 hk1 (by rw [hY0]; exact mem_singleton.mpr e)
        rcases hY_int k (by omega) y hy with rfl | ⟨p, hp0, hp1, hpy, hprev, hnext⟩
        · exact (hyw rfl).elim
        · exact ⟨y, p, hp0, hp1, hy, hy_not_lt, hyx, hpy, hprev, hnext⟩
      -- Helper: Rewiring 1 (when head ∈ X k, last ∉ X k)
      have hrewire_right : ∀ (P : List V) (hP : IsSimplePath G P) (hP2 : 2 ≤ P.length) (hwP : w ∉ P),
          (∀ j, j < k + 1 → ∀ y ∈ Y j, y = w ∨ IsInteriorNeighborsIn P y (X j)) →
          P.head hP.1 ∈ X k → P.getLast hP.1 ∈ X (k + 1) → P.getLast hP.1 ∉ X k →
          ∃ D : List V, IsSimpleCycle G D ∧ D.length = P.length + 1 ∧ ∀ z ∈ D, z = w ∨ z ∈ P := by
        intro P hP hP2 hwP hPY hPh hPl hPl_not
        obtain ⟨y, hy, hyx⟩ := hX_adj k _ hPl
        have hy_not_lt : ∀ j, j < k → y ∉ Y j := fun j hj hyj =>
          hPl_not (hX_le (by omega) (hY_nb j y hyj _ hyx))
        have hyw : y ≠ w := fun e => hy_not_lt 0 hk1 (by rw [hY0]; exact mem_singleton.mpr e)
        obtain ⟨p, hp0, hp1, hpy, hprev, hnext⟩ :
            ∃ (p : ℕ) (hp0 : 0 < p) (hp1 : p + 1 < P.length),
              P[p]'(by omega) = y ∧ P[p - 1]'(by omega) ∈ X k ∧ P[p + 1]'hp1 ∈ X k := by
          rcases hPY k (by omega) y hy with rfl | h
          · exact (hyw rfl).elim
          · exact h
        let A := P.take (p + 1)
        let B := (P.drop (p + 1)).reverse
        let P' := A ++ B
        have hAne : A ≠ [] := by
          intro h; have := congrArg List.length h; simp only [A, List.length_take, List.length_nil] at this; omega
        have hBne : B ≠ [] := by
          intro h; have := congrArg List.length h; simp [B] at this; omega
        have hAlen : A.length = p + 1 := List.length_take_of_le (by omega)
        have hBlen : B.length = P.length - (p + 1) := by simp [B]
        have hP'len : P'.length = P.length := by simp [P', hAlen, hBlen]; omega
        have hP'mem : ∀ z, z ∈ P' ↔ z ∈ P := by
          intro z
          simp only [P', A, B, List.mem_append, List.mem_reverse]
          rw [← List.mem_append, List.take_append_drop]
        have hP'nodup : P'.Nodup := by
          have hAB : (P.take (p + 1) ++ P.drop (p + 1)).Nodup := by
            rw [List.take_append_drop]; exact hP.2.1
          rw [List.nodup_append] at hAB ⊢
          refine ⟨hAB.1, List.nodup_reverse.mpr hAB.2.1, fun a ha b hb =>
            hAB.2.2 a ha b (List.mem_reverse.mp hb)⟩
        have hAchain : A.IsChain G.Adj := hP.2.2.take (p + 1)
        have hBchain : B.IsChain G.Adj := isChain_reverse (hP.2.2.drop (p + 1))
        have hAlast : A.getLast hAne = y := by
          rw [List.getLast_eq_getElem]; simp [A, hAlen, hpy]
        have hBhead : B.head hBne = P.getLast hP.1 := by
          rw [List.head_reverse]
          simp [List.getLast_drop]
        have hP'chain : P'.IsChain G.Adj :=
          isChain_append_of_adj hAchain hBchain hAne hBne (by rw [hAlast, hBhead]; exact hyx)
        have hP'ne : P' ≠ [] := by intro h; rw [h] at hP'len; simp at hP'len; omega
        have hP'head : P'.head hP'ne = P.head hP.1 := by
          rw [List.head_append_of_ne_nil hAne, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          simp [A]
        have hP'last : P'.getLast hP'ne = P[p + 1] := by
          rw [List.getLast_append_of_ne_nil _ hBne, List.getLast_reverse]
          rw [List.head_eq_getElem_zero]; simp
        have hP'Y : ∀ j, j < k → ∀ z ∈ Y j, z = w ∨ IsInteriorNeighborsIn P' z (X j) := by
          intro j hj z hz
          rcases hPY j (by omega) z hz with rfl | hzi
          · exact Or.inl rfl
          · right
            have hz_ne_y : z ≠ P[p] := fun e => hy_not_lt j hj (hpy ▸ e ▸ hz)
            have hz_ne_prev : z ≠ P[p - 1] := fun e =>
              Finset.disjoint_left.mp (hdisj_prev j hj) hz (e ▸ hprev)
            have hz_ne_next : z ≠ P[p + 1] := fun e =>
              Finset.disjoint_left.mp (hdisj_prev j hj) hz (e ▸ hnext)
            rcases isInterior_of_split (by omega : p < P.length) hzi hz_ne_y
                (Or.inr hz_ne_prev) (fun _ => hz_ne_next) with hL1 | hL2
            · -- z is interior to P.take p, which is a prefix of A = P.take (p + 1)
              have hAeq : A = P.take p ++ [P[p]] := List.take_succ_eq_append_getElem (by omega)
              exact isInterior_append_left (hAeq ▸ isInterior_append_left hL1)
            · exact isInterior_append_right (isInterior_reverse hL2)
        have hres := ih hk1 P' ⟨hP'ne, hP'nodup, hP'chain⟩ (by omega)
          (fun h => hwP ((hP'mem w).mp h)) hP'Y hdisj_prev
          (by rw [hP'head]; exact hPh) (by rw [hP'last]; exact hnext)
        obtain ⟨D, hD, hDlen, hDmem⟩ := hres
        exact ⟨D, hD, by omega, fun z hz => (hDmem z hz).imp_right (hP'mem z).mp⟩
      by_cases h1 : L.head hL.1 ∈ X k
      · by_cases h2 : L.getLast hL.1 ∈ X k
        · exact ih hk1 L hL hL2 hwL (fun j hj => hY_int j (by omega)) hdisj_prev h1 h2
        · exact hrewire_right L hL hL2 hwL hY_int h1 hlast h2
      · by_cases h2 : L.getLast hL.1 ∈ X k
        · -- Reverse L and apply hrewire_right!
          have hLrev : IsSimplePath G L.reverse :=
            ⟨List.reverse_ne_nil_iff.mpr hL.1, List.nodup_reverse.mpr hL.2.1, isChain_reverse hL.2.2⟩
          have hres := hrewire_right L.reverse hLrev (by simp; omega)
            (by simpa using hwL)
            (fun j hj y hy => (hY_int j hj y hy).imp_right isInterior_reverse)
            (by rw [List.head_reverse]; exact h2)
            (by rw [List.getLast_reverse]; exact hhead)
            (by rw [List.getLast_reverse]; exact h1)
          obtain ⟨D, hD, hDlen, hDmem⟩ := hres
          exact ⟨D, hD, by simpa using hDlen, fun z hz => (hDmem z hz).imp_right List.mem_reverse.mp⟩
        · -- BOTH endpoints are in X (k + 1) \ X k!
          obtain ⟨y1, p1, hp1_0, hp1_1, hy1, hy1_not, hadj1, hp1_eq, hp1_prev, hp1_next⟩ :=
            hnew_parent _ hhead h1
          obtain ⟨y2, p2, hp2_0, hp2_1, hy2, hy2_not, hadj2, hp2_eq, hp2_prev, hp2_next⟩ :=
            hnew_parent _ hlast h2
          by_cases hp12 : p1 = p2
          · -- Same interior vertex y1 = y2!
            -- L' = (L.take p1).reverse ++ [y1] ++ (L.drop (p1 + 1)).reverse
            have hy12 : y1 = y2 := hp1_eq.symm.trans (hp12 ▸ hp2_eq)
            let A := (L.take p1).reverse
            let B := (L.drop (p1 + 1)).reverse
            let L' := A ++ [y1] ++ B
            have hAne : A ≠ [] := by
              intro h; have := congrArg List.length h
              simp only [A, List.length_reverse, List.length_take, List.length_nil] at this; omega
            have hBne : B ≠ [] := by
              intro h; have := congrArg List.length h
              simp only [B, List.length_reverse, List.length_drop, List.length_nil] at this; omega
            have hLsplit : L = L.take p1 ++ [y1] ++ L.drop (p1 + 1) := by
              rw [← hp1_eq, ← List.take_succ_eq_append_getElem (by omega), List.take_append_drop]
            have hL'len : L'.length = L.length := by
              have hc := congrArg List.length hLsplit
              simp only [L', A, B, List.length_append, List.length_reverse, List.length_singleton] at hc ⊢
              omega
            have hL'mem : ∀ z, z ∈ L' ↔ z ∈ L := by
              intro z
              conv_rhs => rw [hLsplit]
              simp [L', A, B]
            have hL'nodup : L'.Nodup := by
              have hn := hL.2.1
              rw [hLsplit, List.nodup_append, List.nodup_append] at hn
              rcases hn with ⟨⟨hnt, hns, hd1⟩, hnd, hd2⟩
              rw [List.nodup_append, List.nodup_append]
              refine ⟨⟨List.nodup_reverse.mpr hnt, hns, fun a ha b hb =>
                hd1 a (List.mem_reverse.mp ha) b hb⟩,
                List.nodup_reverse.mpr hnd, fun a ha b hb => ?_⟩
              simp only [List.mem_append, A, List.mem_reverse] at ha
              exact hd2 a (by simpa [List.mem_append] using ha) b (List.mem_reverse.mp hb)
            have hAchain : A.IsChain G.Adj := isChain_reverse (hL.2.2.take p1)
            have hBchain : B.IsChain G.Adj := isChain_reverse (hL.2.2.drop (p1 + 1))
            have hAlast : A.getLast hAne = L.head hL.1 := by
              rw [List.getLast_reverse, List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp
            have hBhead : B.head hBne = L.getLast hL.1 := by
              rw [List.head_reverse]; simp [List.getLast_drop]
            have hL'chain : L'.IsChain G.Adj := by
              have h1' : (A ++ [y1]).IsChain G.Adj :=
                isChain_append_of_adj hAchain (by simp) hAne (by simp) (by
                  rw [hAlast]; exact hadj1.symm)
              apply isChain_append_of_adj h1' hBchain (by simp) hBne
              rw [List.getLast_append_singleton, hBhead, hy12]; exact hadj2
            have hL'ne : L' ≠ [] := by simp [L']
            have hL'head : L'.head hL'ne = L[p1 - 1] := by
              rw [List.head_eq_getElem_zero]
              have hAlen : A.length = p1 := by simp [A]; omega
              have h1' : (A ++ [y1]).length = p1 + 1 := by simp [hAlen]
              dsimp only [L']
              rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
              simp [A, List.length_take_of_le (by omega : p1 ≤ L.length)]
            have hL'last : L'.getLast hL'ne = L[p1 + 1] := by
              rw [List.getLast_append_of_ne_nil _ hBne, List.getLast_reverse,
                List.head_eq_getElem_zero]; simp
            have hL'Y : ∀ j, j < k → ∀ z ∈ Y j, z = w ∨ IsInteriorNeighborsIn L' z (X j) := by
              intro j hj z hz
              rcases hY_int j (by omega) z hz with rfl | hzi
              · exact Or.inl rfl
              · right
                have hz_ne_y : z ≠ L[p1] := fun e => hy1_not j hj (hp1_eq ▸ e ▸ hz)
                have hz_ne_prev : z ≠ L[p1 - 1] := fun e =>
                  Finset.disjoint_left.mp (hdisj_prev j hj) hz (e ▸ hp1_prev)
                have hz_ne_next : z ≠ L[p1 + 1] := fun e =>
                  Finset.disjoint_left.mp (hdisj_prev j hj) hz (e ▸ hp1_next)
                rcases isInterior_of_split (by omega : p1 < L.length) hzi hz_ne_y
                    (Or.inr hz_ne_prev) (fun _ => hz_ne_next) with h1' | h2'
                · exact isInterior_append_left (isInterior_append_left (isInterior_reverse h1'))
                · exact isInterior_append_right (isInterior_reverse h2')
            have hres := ih hk1 L' ⟨hL'ne, hL'nodup, hL'chain⟩ (by omega)
              (fun h => hwL ((hL'mem w).mp h)) hL'Y hdisj_prev
              (by rw [hL'head]; exact hp1_prev) (by rw [hL'last]; exact hp1_next)
            obtain ⟨D, hD, hDlen, hDmem⟩ := hres
            exact ⟨D, hD, by omega, fun z hz => (hDmem z hz).imp_right (hL'mem z).mp⟩
          · -- Distinct interior vertices p1 ≠ p2!
            -- First prove p1 + 1 ≠ p2 and p2 + 1 ≠ p1 (since y1, y2 ∈ Y k and their neighbors are in X k, disjoint from Y k? Wait: we only have Disjoint (Y j) (X k) for j < k, what if p2 = p1 + 1?!)
            -- CHECK: if p2 = p1 + 1, then y2 = L[p1 + 1] ∈ X k AND y1 = L[p2 - 1] ∈ X k!
            -- Wait: if p2 = p1 + 1, then y1 ~ y2 AND y2 ~ L.getLast AND y1 ~ L.head!
            -- Look at L' = (L.take p1).reverse ++ [y1, y2] ++ (L.drop (p2 + 1)).reverse!!
            -- Check endpoints: L[p1 - 1] ∈ X k and L[p2 + 1] ∈ X k!
            -- Even simpler: let q1 = min p1 p2, q2 = max p1 p2; then q1 < q2!
            -- Split L into 3 pieces: P1 = L.take q1, P2 = (L.drop (q1 + 1)).take (q2 - q1 - 1), P3 = L.drop (q2 + 1)!
            -- Notice P2 MAY BE EMPTY (when q2 = q1 + 1)! Check our rewirings when P2 = []!
            -- Case p1 < p2: L' = P1.reverse ++ [y1] ++ P2 ++ [y2] ++ P3.reverse!
            --   When P2 = [] (p2 = p1 + 1): L' = P1.reverse ++ [y1, y2] ++ P3.reverse!
            --   Edge y1 — y2 is ALREADY an edge of L (since p2 = p1 + 1)! IT STILL WORKS EVEN WHEN P2 = []!!
            -- Case p2 < p1: L' = P1.reverse ++ [y1] ++ P3 ++ [y2] ++ P2!
            --   When P2 = [] (p1 = p2 + 1): L' = P1.reverse ++ [y1] ++ P3 ++ [y2]!
            --   Endpoints are L[p2 - 1] ∈ X k and y2 = L[p1 - 1] ∈ X k!! IT STILL WORKS EVEN WHEN P2 = []!!
            by_cases hlt : p1 < p2
            · -- Case p1 < p2: L' = (L.take p1).reverse ++ ((L.drop p1).take (p2 - p1 + 1)) ++ (L.drop (p2 + 1)).reverse
              -- Wait: (L.drop p1).take (p2 - p1 + 1) = [y1] ++ P2 ++ [y2]!
              -- It is ALWAYS nonempty (length = p2 - p1 + 1 ≥ 2), head = y1, last = y2, IsChain G.Adj!
              let A := (L.take p1).reverse
              let M := (L.drop p1).take (p2 - p1 + 1)
              let B := (L.drop (p2 + 1)).reverse
              let L' := A ++ M ++ B
              have hAne : A ≠ [] := by
                intro h; have := congrArg List.length h
                simp only [A, List.length_reverse, List.length_take, List.length_nil] at this; omega
              have hMlen : M.length = p2 - p1 + 1 := by
                simp only [M, List.length_take, List.length_drop]; omega
              have hMne : M ≠ [] := by intro h; rw [h] at hMlen; simp at hMlen
              have hBne : B ≠ [] := by
                intro h; have := congrArg List.length h
                simp only [B, List.length_reverse, List.length_drop, List.length_nil] at this; omega
              have hLsplit : L = L.take p1 ++ M ++ L.drop (p2 + 1) := by
                have h1' : M ++ L.drop (p2 + 1) = L.drop p1 := by
                  have hdrop : L.drop (p2 + 1) = (L.drop p1).drop (p2 - p1 + 1) := by
                    rw [List.drop_drop]; congr 1; omega
                  rw [hdrop, List.take_append_drop]
                rw [List.append_assoc, h1', List.take_append_drop]
              have hL'len : L'.length = L.length := by
                have hc := congrArg List.length hLsplit
                simp only [L', A, B, List.length_append, List.length_reverse] at hc ⊢; omega
              have hL'mem : ∀ z, z ∈ L' ↔ z ∈ L := by
                intro z
                conv_rhs => rw [hLsplit]
                simp [L', A, B]
              have hL'nodup : L'.Nodup := by
                have hn := hL.2.1
                rw [hLsplit, List.nodup_append, List.nodup_append] at hn
                rcases hn with ⟨⟨hnt, hnm, hd1⟩, hnd, hd2⟩
                rw [List.nodup_append, List.nodup_append]
                refine ⟨⟨List.nodup_reverse.mpr hnt, hnm, fun a ha b hb =>
                  hd1 a (List.mem_reverse.mp ha) b hb⟩,
                  List.nodup_reverse.mpr hnd, fun a ha b hb => ?_⟩
                simp only [List.mem_append, A, List.mem_reverse] at ha
                exact hd2 a (by simpa [List.mem_append] using ha) b (List.mem_reverse.mp hb)
              have hAchain : A.IsChain G.Adj := isChain_reverse (hL.2.2.take p1)
              have hMchain : M.IsChain G.Adj := (hL.2.2.drop p1).take (p2 - p1 + 1)
              have hBchain : B.IsChain G.Adj := isChain_reverse (hL.2.2.drop (p2 + 1))
              have hAlast : A.getLast hAne = L.head hL.1 := by
                rw [List.getLast_reverse, List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp
              have hMhead : M.head hMne = y1 := by
                rw [List.head_eq_getElem_zero]; simp [M, hp1_eq]
              have hMlast : M.getLast hMne = y2 := by
                rw [List.getLast_eq_getElem]
                have hget : M[M.length - 1]'(by omega) = L[p1 + (M.length - 1)]'(by omega) := by
                  simp [M]
                rw [hget]; have : p1 + (M.length - 1) = p2 := by omega
                simpa [this] using hp2_eq
              have hBhead : B.head hBne = L.getLast hL.1 := by
                rw [List.head_reverse]; simp [List.getLast_drop]
              have hL'chain : L'.IsChain G.Adj := by
                have hAM : (A ++ M).IsChain G.Adj :=
                  isChain_append_of_adj hAchain hMchain hAne hMne (by rw [hAlast, hMhead]; exact hadj1.symm)
                exact isChain_append_of_adj hAM hBchain (by simp [hAne]) hBne
                  (by rw [List.getLast_append_of_ne_nil _ hMne, hMlast, hBhead]; exact hadj2)
              have hL'ne : L' ≠ [] := by simp [L', hAne]
              have hL'head : L'.head hL'ne = L[p1 - 1] := by
                rw [List.head_eq_getElem_zero]
                have hAlen : A.length = p1 := by simp [A]; omega
                have h1' : (A ++ M).length = p1 + M.length := by simp [hAlen]
                dsimp only [L']
                rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
                simp [A, List.length_take_of_le (by omega : p1 ≤ L.length)]
              have hL'last : L'.getLast hL'ne = L[p2 + 1] := by
                rw [List.getLast_append_of_ne_nil _ hBne, List.getLast_reverse,
                  List.head_eq_getElem_zero]; simp
              have hL'Y : ∀ j, j < k → ∀ z ∈ Y j, z = w ∨ IsInteriorNeighborsIn L' z (X j) := by
                intro j hj z hz
                rcases hY_int j (by omega) z hz with rfl | hzi
                · exact Or.inl rfl
                · right
                  obtain ⟨p, hp0, hp1', hzp, hprev, hnext⟩ := hzi
                  have hne_p1 : p ≠ p1 := fun e => hy1_not j hj (hp1_eq ▸ e ▸ hzp ▸ hz)
                  have hne_p2 : p ≠ p2 := fun e => hy2_not j hj (hp2_eq ▸ e ▸ hzp ▸ hz)
                  have hne_p1m : p ≠ p1 - 1 := fun e =>
                    Finset.disjoint_left.mp (hdisj_prev j hj) hz (hzp ▸ e ▸ hp1_prev)
                  have hne_p1p : p ≠ p1 + 1 := fun e =>
                    Finset.disjoint_left.mp (hdisj_prev j hj) hz (hzp ▸ e ▸ hp1_next)
                  have hne_p2m : p ≠ p2 - 1 := fun e =>
                    Finset.disjoint_left.mp (hdisj_prev j hj) hz (hzp ▸ e ▸ hp2_prev)
                  have hne_p2p : p ≠ p2 + 1 := fun e =>
                    Finset.disjoint_left.mp (hdisj_prev j hj) hz (hzp ▸ e ▸ hp2_next)
                  by_cases hA : p < p1
                  · have hAi : IsInteriorNeighborsIn (L.take p1) z (X j) :=
                      ⟨p, hp0, by rw [List.length_take]; omega, by simpa using hzp,
                       by simpa using hprev, by simpa using hnext⟩
                    exact isInterior_append_left (isInterior_append_left (isInterior_reverse hAi))
                  · by_cases hM : p < p2
                    · have hMi : IsInteriorNeighborsIn M z (X j) := by
                        refine ⟨p - p1, by omega, by omega, ?_, ?_, ?_⟩
                        · simp only [M, List.getElem_take, List.getElem_drop]
                          have : p1 + (p - p1) = p := by omega
                          simpa [this] using hzp
                        · simp only [M, List.getElem_take, List.getElem_drop]
                          have : p1 + (p - p1 - 1) = p - 1 := by omega
                          simpa [this] using hprev
                        · simp only [M, List.getElem_take, List.getElem_drop]
                          have : p1 + (p - p1 + 1) = p + 1 := by omega
                          simpa [this] using hnext
                      exact isInterior_append_left (isInterior_append_right hMi)
                    · have hBi : IsInteriorNeighborsIn (L.drop (p2 + 1)) z (X j) := by
                        refine ⟨p - (p2 + 1), by omega, by simp; omega, ?_, ?_, ?_⟩
                        · simp only [List.getElem_drop]
                          have : p2 + 1 + (p - (p2 + 1)) = p := by omega
                          simpa [this] using hzp
                        · simp only [List.getElem_drop]
                          have : p2 + 1 + (p - (p2 + 1) - 1) = p - 1 := by omega
                          simpa [this] using hprev
                        · simp only [List.getElem_drop]
                          have : p2 + 1 + (p - (p2 + 1) + 1) = p + 1 := by omega
                          simpa [this] using hnext
                      exact isInterior_append_right (isInterior_reverse hBi)
              have hres := ih hk1 L' ⟨hL'ne, hL'nodup, hL'chain⟩ (by omega)
                (fun h => hwL ((hL'mem w).mp h)) hL'Y hdisj_prev
                (by rw [hL'head]; exact hp1_prev) (by rw [hL'last]; exact hp2_next)
              obtain ⟨D, hD, hDlen, hDmem⟩ := hres
              exact ⟨D, hD, by omega, fun z hz => (hDmem z hz).imp_right (hL'mem z).mp⟩
            · -- Case p2 < p1: L' = (L.take p2).reverse ++ (L.drop p1) ++ ((L.drop p2).take (p1 - p2))
              -- Check: (L.take p2).reverse has head = L[p2 - 1] ∈ X k, last = L[0]
              --        L.drop p1 has head = L[p1] = y1 (adj to L[0]!), last = L.getLast
              --        (L.drop p2).take (p1 - p2) has head = L[p2] = y2 (adj to L.getLast!), last = L[p1 - 1] ∈ X k!
              have hgt : p2 < p1 := by omega
              let A := (L.take p2).reverse
              let C3 := L.drop p1
              let M := (L.drop p2).take (p1 - p2)
              let L' := A ++ C3 ++ M
              have hAne : A ≠ [] := by
                intro h; have := congrArg List.length h
                simp only [A, List.length_reverse, List.length_take, List.length_nil] at this; omega
              have hC3len : C3.length = L.length - p1 := List.length_drop
              have hC3ne : C3 ≠ [] := by intro h; rw [h] at hC3len; simp at hC3len; omega
              have hMlen : M.length = p1 - p2 := by simp [M]; omega
              have hMne : M ≠ [] := by intro h; rw [h] at hMlen; simp at hMlen; omega
              have hLsplit : L = L.take p2 ++ M ++ C3 := by
                have h1' : M ++ C3 = L.drop p2 := by
                  have hd : C3 = (L.drop p2).drop (p1 - p2) := by
                    simp only [C3, List.drop_drop]; congr 1; omega
                  rw [hd, List.take_append_drop]
                rw [List.append_assoc, h1', List.take_append_drop]
              have hL'len : L'.length = L.length := by
                have hc := congrArg List.length hLsplit
                simp only [L', A, List.length_append, List.length_reverse] at hc ⊢; omega
              have hL'mem : ∀ z, z ∈ L' ↔ z ∈ L := by
                intro z
                conv_rhs => rw [hLsplit]
                simp only [L', A, List.mem_append, List.mem_reverse]
                tauto
              have hL'nodup : L'.Nodup := by
                have hn := hL.2.1
                rw [hLsplit, List.nodup_append, List.nodup_append] at hn
                rcases hn with ⟨⟨hnt, hnm, hd1⟩, hnc, hd2⟩
                rw [List.nodup_append, List.nodup_append]
                refine ⟨⟨List.nodup_reverse.mpr hnt, hnc, fun a ha b hb =>
                  hd2 a (List.mem_append_left M (List.mem_reverse.mp ha)) b hb⟩,
                  hnm, fun a ha b hb => ?_⟩
                rcases List.mem_append.mp ha with haA | haC3
                · exact hd1 a (List.mem_reverse.mp haA) b hb
                · exact (hd2 b (List.mem_append_right _ hb) a haC3).symm
              have hAchain : A.IsChain G.Adj := isChain_reverse (hL.2.2.take p2)
              have hC3chain : C3.IsChain G.Adj := hL.2.2.drop p1
              have hMchain : M.IsChain G.Adj := (hL.2.2.drop p2).take (p1 - p2)
              have hAlast : A.getLast hAne = L.head hL.1 := by
                rw [List.getLast_reverse, List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp
              have hC3head : C3.head hC3ne = y1 := by
                rw [List.head_eq_getElem_zero]; simp [C3, hp1_eq]
              have hC3last : C3.getLast hC3ne = L.getLast hL.1 := by
                simp [C3, List.getLast_drop]
              have hMhead : M.head hMne = y2 := by
                rw [List.head_eq_getElem_zero]; simp [M, hp2_eq]
              have hMlast : M.getLast hMne = L[p1 - 1] := by
                rw [List.getLast_eq_getElem]
                have hget : M[M.length - 1]'(by omega) = L[p2 + (M.length - 1)]'(by omega) := by
                  simp [M]
                rw [hget]; congr 1; omega
              have hL'chain : L'.IsChain G.Adj := by
                have hAC : (A ++ C3).IsChain G.Adj :=
                  isChain_append_of_adj hAchain hC3chain hAne hC3ne (by rw [hAlast, hC3head]; exact hadj1.symm)
                exact isChain_append_of_adj hAC hMchain (by simp [hAne]) hMne
                  (by rw [List.getLast_append_of_ne_nil _ hC3ne, hC3last, hMhead]; exact hadj2.symm)
              have hL'ne : L' ≠ [] := by simp [L', hAne]
              have hL'head : L'.head hL'ne = L[p2 - 1] := by
                rw [List.head_eq_getElem_zero]
                have hAlen : A.length = p2 := by simp [A]; omega
                have h1' : (A ++ C3).length = p2 + C3.length := by simp [hAlen]
                dsimp only [L']
                rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
                simp [A, List.length_take_of_le (by omega : p2 ≤ L.length)]
              have hL'last : L'.getLast hL'ne = L[p1 - 1] := by
                rw [List.getLast_append_of_ne_nil _ hMne, hMlast]
              have hL'Y : ∀ j, j < k → ∀ z ∈ Y j, z = w ∨ IsInteriorNeighborsIn L' z (X j) := by
                intro j hj z hz
                rcases hY_int j (by omega) z hz with rfl | hzi
                · exact Or.inl rfl
                · right
                  obtain ⟨p, hp0, hp1', hzp, hprev, hnext⟩ := hzi
                  have hne_p1 : p ≠ p1 := fun e => hy1_not j hj (hp1_eq ▸ e ▸ hzp ▸ hz)
                  have hne_p2 : p ≠ p2 := fun e => hy2_not j hj (hp2_eq ▸ e ▸ hzp ▸ hz)
                  have hne_p1m : p ≠ p1 - 1 := fun e =>
                    Finset.disjoint_left.mp (hdisj_prev j hj) hz (hzp ▸ e ▸ hp1_prev)
                  have hne_p1p : p ≠ p1 + 1 := fun e =>
                    Finset.disjoint_left.mp (hdisj_prev j hj) hz (hzp ▸ e ▸ hp1_next)
                  have hne_p2m : p ≠ p2 - 1 := fun e =>
                    Finset.disjoint_left.mp (hdisj_prev j hj) hz (hzp ▸ e ▸ hp2_prev)
                  have hne_p2p : p ≠ p2 + 1 := fun e =>
                    Finset.disjoint_left.mp (hdisj_prev j hj) hz (hzp ▸ e ▸ hp2_next)
                  by_cases hA : p < p2
                  · have hAi : IsInteriorNeighborsIn (L.take p2) z (X j) :=
                      ⟨p, hp0, by rw [List.length_take]; omega, by simpa using hzp,
                       by simpa using hprev, by simpa using hnext⟩
                    exact isInterior_append_left (isInterior_append_left (isInterior_reverse hAi))
                  · by_cases hM : p < p1
                    · have hMi : IsInteriorNeighborsIn M z (X j) := by
                        refine ⟨p - p2, by omega, by omega, ?_, ?_, ?_⟩
                        · simp only [M, List.getElem_take, List.getElem_drop]
                          have : p2 + (p - p2) = p := by omega
                          simpa [this] using hzp
                        · simp only [M, List.getElem_take, List.getElem_drop]
                          have : p2 + (p - p2 - 1) = p - 1 := by omega
                          simpa [this] using hprev
                        · simp only [M, List.getElem_take, List.getElem_drop]
                          have : p2 + (p - p2 + 1) = p + 1 := by omega
                          simpa [this] using hnext
                      exact isInterior_append_right hMi
                    · have hCi : IsInteriorNeighborsIn C3 z (X j) := by
                        refine ⟨p - p1, by omega, by simp [C3]; omega, ?_, ?_, ?_⟩
                        · simp only [C3, List.getElem_drop]
                          have : p1 + (p - p1) = p := by omega
                          simpa [this] using hzp
                        · simp only [C3, List.getElem_drop]
                          have : p1 + (p - p1 - 1) = p - 1 := by omega
                          simpa [this] using hprev
                        · simp only [C3, List.getElem_drop]
                          have : p1 + (p - p1 + 1) = p + 1 := by omega
                          simpa [this] using hnext
                      exact isInterior_append_left (isInterior_append_right hCi)
              have hres := ih hk1 L' ⟨hL'ne, hL'nodup, hL'chain⟩ (by omega)
                (fun h => hwL ((hL'mem w).mp h)) hL'Y hdisj_prev
                (by rw [hL'head]; exact hp2_prev) (by rw [hL'last]; exact hp1_prev)
              obtain ⟨D, hD, hDlen, hDmem⟩ := hres
              exact ⟨D, hD, by omega, fun z hz => (hDmem z hz).imp_right (hL'mem z).mp⟩


/- ### Cyclic rotation helpers and Woodall fixed-point corollaries -/


private def cycPrev (c i : ℕ) : ℕ := (i + c - 1) % c
private def cycNext (c i : ℕ) : ℕ := (i + 1) % c

private lemma cycPrev_lt {c i : ℕ} (hc : 0 < c) : cycPrev c i < c := Nat.mod_lt _ hc
private lemma cycNext_lt {c i : ℕ} (hc : 0 < c) : cycNext c i < c := Nat.mod_lt _ hc

private lemma cycPrev_cycNext {c i : ℕ} (hc : 1 ≤ c) (hi : i < c) :
    cycPrev c (cycNext c i) = i := by
  unfold cycPrev cycNext
  by_cases h : i + 1 < c
  · rw [Nat.mod_eq_of_lt h]
    have : i + 1 + c - 1 = i + c := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have : i + 1 = c := by omega
    rw [this, Nat.mod_self]
    have h2 : 0 + c - 1 = i := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma cycNext_cycPrev {c i : ℕ} (hc : 1 ≤ c) (hi : i < c) :
    cycNext c (cycPrev c i) = i := by
  unfold cycPrev cycNext
  by_cases h : i = 0
  · subst h
    have : 0 + c - 1 = c - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega : c - 1 < c)]
    have h2 : c - 1 + 1 = c := by omega
    rw [h2, Nat.mod_self]
  · have : i + c - 1 = (i - 1) + c := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < c)]
    have h2 : i - 1 + 1 = i := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma cycNext_ne_self {c i : ℕ} (hc : 2 ≤ c) (hi : i < c) : cycNext c i ≠ i := by
  unfold cycNext
  by_cases h : i + 1 < c
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = c := by omega
    rw [this, Nat.mod_self]; omega

private lemma cycNext_inj {c i j : ℕ} (hc : 1 ≤ c) (hi : i < c) (hj : j < c)
    (h : cycNext c i = cycNext c j) : i = j := by
  have h1 := cycPrev_cycNext hc hi
  have h2 := cycPrev_cycNext hc hj
  rw [← h1, ← h2, h]

private lemma cycPrev_inj {c i j : ℕ} (hc : 1 ≤ c) (hi : i < c) (hj : j < c)
    (h : cycPrev c i = cycPrev c j) : i = j := by
  have h1 := cycNext_cycPrev hc hi
  have h2 := cycNext_cycPrev hc hj
  rw [← h1, ← h2, h]

private lemma cycSub_add {c p q : ℕ} (hp : p < c) (hq : q < c) :
    (p + (q + c - p) % c) % c = q := by
  by_cases hle : p ≤ q
  · have hmod : (q + c - p) % c = q - p := by
      have : q + c - p = (q - p) + c := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have : p + (q - p) = q := by omega
    rw [this, Nat.mod_eq_of_lt hq]
  · have hmod : (q + c - p) % c = q + c - p := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : p + (q + c - p) = q + c := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

private lemma cycAdd_pred {c i m p : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) (hp : p < c)
    (him : (i + m) % c = p) : (i + (m - 1)) % c = cycPrev c p := by
  apply cycNext_inj hc (Nat.mod_lt _ (by omega)) (cycPrev_lt (by omega))
  rw [cycNext_cycPrev hc hp]
  unfold cycNext
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : i + (m - 1) + 1 = i + m := by omega
  rw [this, him]

private lemma cycAdd_succ {c i m p : ℕ} (hp : p < c)
    (him : (i + m) % c = p) : (i + (m + 1)) % c = cycNext c p := by
  unfold cycNext
  calc (i + (m + 1)) % c = ((i + m) % c + 1 % c) % c := by
        rw [← Nat.add_mod, Nat.add_assoc]
    _ = (p % c + 1 % c) % c := by rw [him, Nat.mod_eq_of_lt hp]
    _ = (p + 1) % c := (Nat.add_mod p 1 c).symm

private def cycleArc (C : List V) (i : ℕ) : List V := C.drop i ++ C.take i

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_length {C : List V} {i : ℕ} (hi : i ≤ C.length) :
    (cycleArc C i).length = C.length := by
  simp only [cycleArc, List.length_append, List.length_drop, List.length_take]
  omega

omit [Fintype V] [DecidableEq V] in
private lemma mem_cycleArc {C : List V} {i : ℕ} {z : V} :
    z ∈ cycleArc C i ↔ z ∈ C := by
  simp only [cycleArc, List.mem_append]
  constructor
  · rintro (h | h)
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro h
    rw [← List.take_append_drop i C, List.mem_append] at h
    exact h.symm

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_nodup {C : List V} (hnd : C.Nodup) (i : ℕ) :
    (cycleArc C i).Nodup := by
  have h1 : (C.take i ++ C.drop i).Nodup := by rw [List.take_append_drop]; exact hnd
  rw [List.nodup_append] at h1
  rw [cycleArc, List.nodup_append]
  exact ⟨h1.2.1, h1.1, fun a ha b hb => (h1.2.2 b hb a ha).symm⟩

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_isSimplePath {C : List V} (hC : IsSimpleCycle G C) {i : ℕ}
    (hi : i < C.length) : IsSimplePath G (cycleArc C i) := by
  have hlen : (cycleArc C i).length = C.length := cycleArc_length (by omega)
  have hne : cycleArc C i ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  refine ⟨hne, cycleArc_nodup hC.2.1 i, ?_⟩
  by_cases hi0 : i = 0
  · subst hi0; simp [cycleArc]; exact hC.2.2.1
  · have hdne : C.drop i ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this; omega
    have htne : C.take i ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this; omega
    apply isChain_append_of_adj (hC.2.2.1.drop i) (hC.2.2.1.take i) hdne htne
    have h1 : (C.drop i).getLast hdne = C.getLast hC.2.2.2.1 := by simp [List.getLast_drop]
    have h2 : (C.take i).head htne = C.head hC.2.2.2.1 := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp
    rw [h1, h2]; exact hC.2.2.2.2

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_getElem {C : List V} {i m : ℕ} (hi : i < C.length) (hm : m < C.length) :
    (cycleArc C i)[m]'(by rw [cycleArc_length (by omega)]; exact hm) =
      C[(i + m) % C.length]'(Nat.mod_lt _ (by omega)) := by
  simp only [cycleArc]
  by_cases h : m < C.length - i
  · rw [List.getElem_append_left (by simp only [List.length_drop]; omega), List.getElem_drop]
    congr 1; rw [Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem_append_right (by simp only [List.length_drop]; omega), List.getElem_take]
    congr 1
    rw [List.length_drop]
    have heq : i + m = (m - (C.length - i)) + C.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_head {C : List V} {i : ℕ} (hi : i < C.length) (hne : cycleArc C i ≠ []) :
    (cycleArc C i).head hne = C[i]'hi := by
  rw [List.head_eq_getElem_zero, cycleArc_getElem hi (by omega)]
  congr 1; simp [Nat.mod_eq_of_lt hi]

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_getLast {C : List V} {i : ℕ} (hi : i < C.length) (hne : cycleArc C i ≠ []) :
    (cycleArc C i).getLast hne = C[cycPrev C.length i]'(cycPrev_lt (by omega)) := by
  rw [List.getLast_eq_getElem]
  have hlen : (cycleArc C i).length = C.length := cycleArc_length (by omega)
  have hget : (cycleArc C i)[(cycleArc C i).length - 1]'(by omega) =
      (cycleArc C i)[C.length - 1]'(by omega) := by congr 1; omega
  rw [hget, cycleArc_getElem hi (by omega)]
  congr 1; unfold cycPrev; congr 1; omega

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_isInterior {C : List V} {i p : ℕ} {z : V} {S : Finset V}
    (hc : 3 ≤ C.length) (hi : i < C.length) (hp : p < C.length)
    (hpi : p ≠ i) (hpprev : p ≠ cycPrev C.length i)
    (hzp : C[p]'hp = z)
    (hprev : C[cycPrev C.length p]'(cycPrev_lt (by omega)) ∈ S)
    (hnext : C[cycNext C.length p]'(cycNext_lt (by omega)) ∈ S) :
    IsInteriorNeighborsIn (cycleArc C i) z S := by
  let m := (p + C.length - i) % C.length
  have hmlt : m < C.length := Nat.mod_lt _ (by omega)
  have him : (i + m) % C.length = p := cycSub_add hi hp
  have hm0 : 0 < m := by
    by_contra! h0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, add_zero, Nat.mod_eq_of_lt hi] at him
    exact hpi him.symm
  have hm1 : m + 1 < C.length := by
    by_contra! hge
    have hm_eq : m = C.length - 1 := by omega
    rw [hm_eq] at him
    have : (i + (C.length - 1)) % C.length = cycPrev C.length i := by unfold cycPrev; congr 1; omega
    rw [this] at him
    exact hpprev him.symm
  have hlen : (cycleArc C i).length = C.length := cycleArc_length (by omega)
  refine ⟨m, hm0, by omega, ?_, ?_, ?_⟩
  · rw [cycleArc_getElem hi hmlt]; simpa [him] using hzp
  · rw [cycleArc_getElem hi (by omega)]
    have h1 : (i + (m - 1)) % C.length = cycPrev C.length p := cycAdd_pred (by omega) (by omega) hp him
    simpa [h1] using hprev
  · rw [cycleArc_getElem hi (by omega)]
    have h1 : (i + (m + 1)) % C.length = cycNext C.length p := cycAdd_succ hp him
    simpa [h1] using hnext

private def woodallY (G : SimpleGraph V) [DecidableRel G.Adj] (C : List V) (w : V) : ℕ → Finset V
  | 0 => {w}
  | j + 1 =>
    let Xj := (woodallY G C w j).biUnion (fun y => G.neighborFinset y)
    woodallY G C w j ∪
      ((Finset.univ : Finset (Fin C.length)).filter (fun i =>
        C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ Xj ∧
        C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ Xj)).image
        (fun i => C[i.val]'i.isLt)

private def woodallX (G : SimpleGraph V) [DecidableRel G.Adj] (C : List V) (w : V) : ℕ → Finset V
  | 0 => ∅
  | j + 1 => (woodallY G C w j).biUnion (fun y => G.neighborFinset y)

private lemma woodallY_mono [DecidableRel G.Adj] (C : List V) (w : V) (j : ℕ) :
    woodallY G C w j ⊆ woodallY G C w (j + 1) := subset_union_left

private lemma woodallY_le [DecidableRel G.Adj] (C : List V) (w : V) {a b : ℕ} (hab : a ≤ b) :
    woodallY G C w a ⊆ woodallY G C w b := by
  induction hab with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans (woodallY_mono C w m)

private lemma woodallX_mono [DecidableRel G.Adj] (C : List V) (w : V) (j : ℕ) :
    woodallX G C w j ⊆ woodallX G C w (j + 1) := by
  cases j with
  | zero => exact empty_subset _
  | succ k => exact biUnion_subset_biUnion_of_subset_left _ (woodallY_mono C w k)

private lemma woodallX_le [DecidableRel G.Adj] (C : List V) (w : V) {a b : ℕ} (hab : a ≤ b) :
    woodallX G C w a ⊆ woodallX G C w b := by
  induction hab with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans (woodallX_mono C w m)

private lemma mem_woodallX_succ [DecidableRel G.Adj] (C : List V) (w : V) (j : ℕ) (x : V) :
    x ∈ woodallX G C w (j + 1) ↔ ∃ y ∈ woodallY G C w j, G.Adj y x := by
  simp only [woodallX, mem_biUnion, G.mem_neighborFinset]

private lemma woodallY_char [DecidableRel G.Adj] (C : List V) (w : V) :
    ∀ j, ∀ y ∈ woodallY G C w j, y = w ∨
      ∃ i : Fin C.length, C[i.val]'i.isLt = y ∧
        C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ woodallX G C w j ∧
        C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ woodallX G C w j := by
  intro j
  induction j with
  | zero => intro y hy; exact Or.inl (mem_singleton.mp hy)
  | succ j ih =>
    intro y hy
    rcases mem_union.mp hy with hy' | hynew
    · rcases ih y hy' with rfl | ⟨i, hi, hp, hn⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, woodallX_mono C w j hp, woodallX_mono C w j hn⟩
    · obtain ⟨i, hi, hiy⟩ := mem_image.mp hynew
      have hfilt := (mem_filter.mp hi).2
      exact Or.inr ⟨i, hiy, hfilt.1, hfilt.2⟩

private lemma woodall_two_piece_cycle [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C) (w : V) (hw : w ∉ C)
    (k : ℕ) (hk : 1 ≤ k)
    (hdisj : ∀ j, j < k → Disjoint (woodallY G C w j) (woodallX G C w k))
    (p q : ℕ) (hp : p < C.length) (hq : q < C.length)
    (hpq : p ≠ q) (hqnext : q ≠ cycNext C.length p) (hpnext : p ≠ cycNext C.length q)
    (hadj : G.Adj (C[p]'hp) (C[q]'hq))
    (hprev_p : C[cycPrev C.length p]'(cycPrev_lt (by omega)) ∈ woodallX G C w k)
    (hprev_q : C[cycPrev C.length q]'(cycPrev_lt (by omega)) ∈ woodallX G C w k)
    (hp_notY : ∀ j, j < k → C[p]'hp ∉ woodallY G C w j)
    (hq_notY : ∀ j, j < k → C[q]'hq ∉ woodallY G C w j) :
    ∃ D : List V, IsSimpleCycle G D ∧ D.length = C.length + 1 := by
  have hc3 : 3 ≤ C.length := hC.1
  let L0 := cycleArc C p
  have hL0path : IsSimplePath G L0 := cycleArc_isSimplePath hC hp
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  let m := (q + C.length - p) % C.length
  have hmlt : m < C.length := Nat.mod_lt _ (by omega)
  have hpm : (p + m) % C.length = q := cycSub_add hp hq
  have hm_ge2 : 2 ≤ m := by
    by_contra! hlt
    have hcase : m = 0 ∨ m = 1 := by omega
    rcases hcase with h0 | h1
    · rw [h0, add_zero, Nat.mod_eq_of_lt hp] at hpm; exact hpq hpm
    · rw [h1] at hpm; exact hqnext hpm.symm
  have hm_le : m + 2 ≤ C.length := by
    by_contra! hgt
    have hm_eq : m = C.length - 1 := by omega
    rw [hm_eq] at hpm
    have h1 : (p + (C.length - 1)) % C.length = cycPrev C.length p := by unfold cycPrev; congr 1; omega
    rw [h1] at hpm
    have h2 : cycNext C.length q = p := by rw [← hpm, cycNext_cycPrev (by omega) hp]
    exact hpnext h2.symm
  let P := L0.take m
  let Q := L0.drop m
  let L' := P.reverse ++ Q
  have hPlen : P.length = m := List.length_take_of_le (by omega)
  have hQlen : Q.length = C.length - m := by simp [Q, hL0len]
  have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen; omega
  have hQne : Q ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen; omega
  have hL'len : L'.length = C.length := by simp [L', hPlen, hQlen]; omega
  have hL'ne : L' ≠ [] := by intro h; rw [h] at hL'len; simp at hL'len; omega
  have hL'mem : ∀ z, z ∈ L' ↔ z ∈ C := by
    intro z
    simp only [L', P, Q, List.mem_append, List.mem_reverse]
    rw [← List.mem_append, List.take_append_drop]
    exact mem_cycleArc
  have hL'nodup : L'.Nodup := by
    have hn : (P ++ Q).Nodup := by rw [List.take_append_drop]; exact hL0path.2.1
    rw [List.nodup_append] at hn
    rw [List.nodup_append]
    exact ⟨List.nodup_reverse.mpr hn.1, hn.2.1, fun a ha b hb =>
      hn.2.2 a (List.mem_reverse.mp ha) b hb⟩
  have hPrev_last : P.reverse.getLast (List.reverse_ne_nil_iff.mpr hPne) = C[p]'hp := by
    rw [List.getLast_reverse, List.head_eq_getElem_zero]
    simp only [P, List.getElem_take]
    rw [cycleArc_getElem hp (by omega)]; congr 1; simp [Nat.mod_eq_of_lt hp]
  have hQhead : Q.head hQne = C[q]'hq := by
    rw [List.head_eq_getElem_zero]; simp only [Q, List.getElem_drop, add_zero]
    rw [cycleArc_getElem hp hmlt]; congr 1
  have hL'chain : L'.IsChain G.Adj := by
    apply isChain_append_of_adj (isChain_reverse (hL0path.2.2.take m)) (hL0path.2.2.drop m)
      (List.reverse_ne_nil_iff.mpr hPne) hQne
    rw [hPrev_last, hQhead]; exact hadj
  have hL0_m1 : L0[m - 1]'(by omega) = C[cycPrev C.length q]'(cycPrev_lt (by omega)) := by
    rw [cycleArc_getElem hp (by omega)]
    congr 1; exact cycAdd_pred (by omega) (by omega) hq hpm
  have hL'head : L'.head hL'ne = C[cycPrev C.length q]'(cycPrev_lt (by omega)) := by
    rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hPne), List.head_reverse,
      List.getLast_eq_getElem]
    have hget : P[P.length - 1]'(by omega) = L0[m - 1]'(by omega) := by
      have h1 : P[P.length - 1]'(by omega) = P[m - 1]'(by omega) := by congr 1; omega
      rw [h1]; simp only [P, List.getElem_take]
    rw [hget, hL0_m1]
  have hL'last : L'.getLast hL'ne = C[cycPrev C.length p]'(cycPrev_lt (by omega)) := by
    rw [List.getLast_append_of_ne_nil _ hQne]
    simp only [Q, List.getLast_drop]
    exact cycleArc_getLast hp hL0path.1
  have hYint : ∀ j, j < k → ∀ z ∈ woodallY G C w j,
      z = w ∨ IsInteriorNeighborsIn L' z (woodallX G C w j) := by
    intro j hj z hz
    rcases woodallY_char C w j z hz with rfl | ⟨idx, hidx, hidx_p, hidx_n⟩
    · exact Or.inl rfl
    · right
      have hne_p : idx.val ≠ p := fun e => hp_notY j hj (by subst e; exact hidx ▸ hz)
      have hne_q : idx.val ≠ q := fun e => hq_notY j hj (by subst e; exact hidx ▸ hz)
      have hne_pp : idx.val ≠ cycPrev C.length p := fun e =>
        Finset.disjoint_left.mp (hdisj j hj) hz (hidx ▸ (by simpa [e] using hprev_p))
      have hne_qp : idx.val ≠ cycPrev C.length q := fun e =>
        Finset.disjoint_left.mp (hdisj j hj) hz (hidx ▸ (by simpa [e] using hprev_q))
      have hL0i := cycleArc_isInterior hc3 hp idx.isLt hne_p hne_pp hidx hidx_p hidx_n
      obtain ⟨r, hr0, hr1, hzr, hrp, hrn⟩ := hL0i
      have hr_ne_m : r ≠ m := by
        intro e; subst e
        have h1 : L0[m]'(by omega) = C[q]'hq := by rw [cycleArc_getElem hp hmlt]; congr 1
        have h2 : C[q]'hq = C[idx.val]'idx.isLt := h1.symm.trans (hzr.trans hidx.symm)
        exact hne_q ((List.Nodup.getElem_inj_iff hC.2.1).mp h2).symm
      have hr_ne_m1 : r ≠ m - 1 := by
        intro e; subst e
        have h2 : C[cycPrev C.length q]'(cycPrev_lt (by omega)) = C[idx.val]'idx.isLt :=
          hL0_m1.symm.trans (hzr.trans hidx.symm)
        exact hne_qp ((List.Nodup.getElem_inj_iff hC.2.1).mp h2).symm
      by_cases hlt : r < m
      · have hPi : IsInteriorNeighborsIn P z (woodallX G C w j) :=
          ⟨r, hr0, by omega, by simpa [P] using hzr,
           by simpa [P] using hrp, by simpa [P] using hrn⟩
        exact isInterior_append_left (isInterior_reverse hPi)
      · have hQi : IsInteriorNeighborsIn Q z (woodallX G C w j) := by
          have hr1' : r + 1 < C.length := hL0len ▸ hr1
          refine ⟨r - m, by omega, by rw [hQlen]; omega, ?_, ?_, ?_⟩
          · simp only [Q, List.getElem_drop]
            have : m + (r - m) = r := by omega
            simpa [this] using hzr
          · simp only [Q, List.getElem_drop]
            have : m + (r - m - 1) = r - 1 := by omega
            simpa [this] using hrp
          · simp only [Q, List.getElem_drop]
            have : m + (r - m + 1) = r + 1 := by omega
            simpa [this] using hrn
        exact isInterior_append_right hQi
  have hres := woodall_hopping_path w (woodallX G C w) (woodallY G C w) rfl
    (woodallY_mono C w) (woodallX_mono C w)
    (fun j x hx => (mem_woodallX_succ C w j x).mp hx)
    (fun j y hy x hadj' => (mem_woodallX_succ C w j x).mpr ⟨y, hy, hadj'⟩)
    k hk L' ⟨hL'ne, hL'nodup, hL'chain⟩ (by omega) (fun h => hw ((hL'mem w).mp h))
    hYint hdisj (by rw [hL'head]; exact hprev_q) (by rw [hL'last]; exact hprev_p)
  obtain ⟨D, hD, hDlen, _⟩ := hres
  exact ⟨D, hD, by omega⟩

private lemma woodall_no_consec_of_disj [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (k : ℕ) (hk1 : 1 ≤ k)
    (hdisj : ∀ j, j < k → Disjoint (woodallY G C w j) (woodallX G C w k)) :
    ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ woodallX G C w k ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ woodallX G C w k) := by
  have hc3 : 3 ≤ C.length := hC.1
  intro i ⟨hi1, hi2⟩
  let inext := cycNext C.length i.val
  have hinext : inext < C.length := cycNext_lt (by omega)
  let L := cycleArc C inext
  have hLpath := cycleArc_isSimplePath hC hinext
  have hLlen : L.length = C.length := cycleArc_length (by omega)
  have hLhead : L.head hLpath.1 = C[inext]'hinext := cycleArc_head hinext hLpath.1
  have hLlast : L.getLast hLpath.1 = C[i.val]'i.isLt := by
    rw [cycleArc_getLast hinext hLpath.1]
    congr 1; exact cycPrev_cycNext (by omega) i.isLt
  have hYint : ∀ j, j < k → ∀ z ∈ woodallY G C w j,
      z = w ∨ IsInteriorNeighborsIn L z (woodallX G C w j) := by
    intro j hj z hz
    rcases woodallY_char C w j z hz with rfl | ⟨idx, hidx, hidx_p, hidx_n⟩
    · exact Or.inl rfl
    · right
      have hne1 : idx.val ≠ inext := fun e =>
        Finset.disjoint_left.mp (hdisj j hj) hz (hidx ▸ (by simpa [e] using hi2))
      have hne2 : idx.val ≠ cycPrev C.length inext := by
        rw [cycPrev_cycNext (by omega) i.isLt]
        exact fun e => Finset.disjoint_left.mp (hdisj j hj) hz (hidx ▸ (by simpa [e] using hi1))
      exact cycleArc_isInterior hc3 hinext idx.isLt hne1 hne2 hidx hidx_p hidx_n
  obtain ⟨D, hD, hDlen, _⟩ := woodall_hopping_path w (woodallX G C w) (woodallY G C w) rfl
    (woodallY_mono C w) (woodallX_mono C w)
    (fun j x hx => (mem_woodallX_succ C w j x).mp hx)
    (fun j y hy x hadj => (mem_woodallX_succ C w j x).mpr ⟨y, hy, hadj⟩)
    k hk1 L hLpath (by omega) (fun h => hw (mem_cycleArc.mp h)) hYint hdisj
    (by rw [hLhead]; exact hi2) (by rw [hLlast]; exact hi1)
  have := hCmax D hD; omega

private lemma woodall_delete_y_cycle [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C) (w : V) (hw : w ∉ C)
    (j0 : ℕ) (hj0 : 1 ≤ j0)
    (hbj : ∀ j, j < j0 → Disjoint (woodallY G C w j) (woodallX G C w j0))
    (p : Fin C.length) (y : V) (hp_eq : C[p.val]'p.isLt = y)
    (hp_prev : C[cycPrev C.length p.val]'(cycPrev_lt (by have := p.isLt; omega)) ∈ woodallX G C w j0)
    (hp_next : C[cycNext C.length p.val]'(cycNext_lt (by have := p.isLt; omega)) ∈ woodallX G C w j0)
    (hj0_min : ∀ j, j < j0 → y ∉ woodallY G C w j) :
    ∃ D : List V, IsSimpleCycle G D ∧ D.length = C.length ∧ y ∉ D ∧
      ∀ z ∈ D, z = w ∨ z ∈ C := by
  have hc3 : 3 ≤ C.length := hC.1
  let pnext := cycNext C.length p.val
  have hpnext : pnext < C.length := cycNext_lt (by omega)
  let L0 := cycleArc C pnext
  let L := L0.dropLast
  have hL0path := cycleArc_isSimplePath hC hpnext
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  have hLlen : L.length = C.length - 1 := by simp [L, hL0len]
  have hLne : L ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen; omega
  have hLeq : L = L0.take (C.length - 1) := by dsimp only [L]; rw [List.dropLast_eq_take, hL0len]
  have hLpath : IsSimplePath G L :=
    ⟨hLne, hLeq ▸ hL0path.2.1.take, hLeq ▸ hL0path.2.2.take (C.length - 1)⟩
  have hLlast_L0 : L0[C.length - 1]'(by omega) = y := by
    rw [cycleArc_getElem hpnext (by omega)]
    have heq : (pnext + (C.length - 1)) % C.length = p.val := by
      have := cycPrev_cycNext (c := C.length) (i := p.val) (by omega) p.isLt
      unfold cycPrev at this
      have h1 : pnext + (C.length - 1) = pnext + C.length - 1 := by omega
      rw [h1, this]
    simpa [heq] using hp_eq
  have hy_notL : y ∉ L := by
    intro hyL
    rw [hLeq] at hyL
    have hnod : L0.Nodup := hL0path.2.1
    have hsp : L0 = L0.take (C.length - 1) ++ [L0[C.length - 1]'(by omega)] := by
      have h1 := List.take_succ_eq_append_getElem (l := L0) (i := C.length - 1) (by omega)
      have h2 : C.length - 1 + 1 = L0.length := by omega
      rw [h2, List.take_length] at h1; exact h1
    rw [hsp, List.nodup_append] at hnod
    exact hnod.2.2 y hyL y (by simp [hLlast_L0]) rfl
  have hLsubC : ∀ z ∈ L, z ∈ C := fun z hz =>
    mem_cycleArc.mp (List.mem_of_mem_take (hLeq ▸ hz))
  have hLhead : L.head hLne = C[pnext]'hpnext := by
    rw [List.head_eq_getElem_zero]
    have h1 : L[0]'(by omega) = (L0.take (C.length - 1))[0]'(by rw [← hLeq]; omega) := by
      simp only [hLeq]
    rw [h1, List.getElem_take, cycleArc_getElem hpnext (by omega)]
    congr 1; simp [Nat.mod_eq_of_lt hpnext]
  have hL0_c2 : L0[C.length - 2]'(by omega) = C[cycPrev C.length p.val]'(cycPrev_lt (by omega)) := by
    rw [cycleArc_getElem hpnext (by omega)]
    congr 1
    have h1 : (pnext + (C.length - 1)) % C.length = p.val := by
      have hprev := cycPrev_cycNext (c := C.length) (i := p.val) (by omega) p.isLt
      unfold cycPrev at hprev
      have h2 : pnext + (C.length - 1) = pnext + C.length - 1 := by omega
      rw [h2, hprev]
    have h2 : C.length - 2 = (C.length - 1) - 1 := by omega
    rw [h2]
    exact cycAdd_pred (by omega) (by omega) p.isLt h1
  have hLlast : L.getLast hLne = C[cycPrev C.length p.val]'(cycPrev_lt (by omega)) := by
    rw [List.getLast_eq_getElem]
    have h1 : L[L.length - 1]'(by omega) = (L0.take (C.length - 1))[C.length - 2]'(by rw [← hLeq]; omega) := by
      have ha : L[L.length - 1]'(by omega) = L[C.length - 2]'(by omega) := by congr 1; omega
      rw [ha]; simp only [hLeq]
    rw [h1, List.getElem_take, hL0_c2]
  have hYint : ∀ j, j < j0 → ∀ z ∈ woodallY G C w j,
      z = w ∨ IsInteriorNeighborsIn L z (woodallX G C w j) := by
    intro j hj z hz
    rcases woodallY_char C w j z hz with rfl | ⟨idx, hidx, hidx_p, hidx_n⟩
    · exact Or.inl rfl
    · right
      have hne_p : idx.val ≠ p.val := fun e => hj0_min j hj (by subst hp_eq; exact (by simpa [e] using hidx) ▸ hz)
      have hne_next : idx.val ≠ pnext := fun e =>
        Finset.disjoint_left.mp (hbj j hj) hz (hidx ▸ (by simpa [e] using hp_next))
      have hne_prev : idx.val ≠ cycPrev C.length p.val := fun e =>
        Finset.disjoint_left.mp (hbj j hj) hz (hidx ▸ (by simpa [e] using hp_prev))
      have hne_last : idx.val ≠ cycPrev C.length pnext := by
        rwa [cycPrev_cycNext (by omega) p.isLt]
      obtain ⟨r, hr0, hr1, hzr, hrp, hrn⟩ :=
        cycleArc_isInterior hc3 hpnext idx.isLt hne_next hne_last hidx hidx_p hidx_n
      have hr_ne : r ≠ C.length - 2 := by
        intro e; subst e
        have h2 : C[cycPrev C.length p.val]'(cycPrev_lt (by omega)) = C[idx.val]'idx.isLt :=
          hL0_c2.symm.trans (hzr.trans hidx.symm)
        exact hne_prev ((List.Nodup.getElem_inj_iff hC.2.1).mp h2).symm
      have hr1' : r + 1 < C.length := hL0len ▸ hr1
      refine ⟨r, hr0, by rw [hLlen]; omega, ?_, ?_, ?_⟩
      · simp only [hLeq, List.getElem_take]; exact hzr
      · simp only [hLeq, List.getElem_take]; exact hrp
      · simp only [hLeq, List.getElem_take]; exact hrn
  obtain ⟨D, hD, hDlen, hDmem⟩ := woodall_hopping_path w (woodallX G C w) (woodallY G C w) rfl
    (woodallY_mono C w) (woodallX_mono C w)
    (fun j x' hx' => (mem_woodallX_succ C w j x').mp hx')
    (fun j y' hy' x' hadj => (mem_woodallX_succ C w j x').mpr ⟨y', hy', hadj⟩)
    j0 hj0 L hLpath (by omega) (fun h => hw (hLsubC w h)) hYint hbj
    (by rw [hLhead]; exact hp_next) (by rw [hLlast]; exact hp_prev)
  have hyw : y ≠ w := fun e => hw (e ▸ hp_eq ▸ List.getElem_mem p.isLt)
  refine ⟨D, hD, by omega, fun hyD => ?_, fun z hz => (hDmem z hz).imp_right (hLsubC z)⟩
  rcases hDmem y hyD with rfl | hyL
  · exact hyw rfl
  · exact hy_notL hyL


private lemma woodall_inv_of_dom [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (hdom_all : ∀ D : List V, IsSimpleCycle G D → D.length = C.length →
      ∀ u v : V, u ∉ D → v ∉ D → ¬ G.Adj u v)
    (w : V) (hw : w ∉ C) :
    ∀ k, 1 ≤ k →
      woodallX G C w k ⊆ C.toFinset ∧
      (∀ j, j < k → Disjoint (woodallY G C w j) (woodallX G C w k)) ∧
      (∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ woodallX G C w k ∧
        C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ woodallX G C w k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have ha1 : woodallX G C w 1 ⊆ C.toFinset := by
        intro x hx
        obtain ⟨y, hy, hyx⟩ := (mem_woodallX_succ C w 0 x).mp hx
        have hyw : y = w := mem_singleton.mp hy
        subst y
        rw [List.mem_toFinset]
        by_contra hxC
        exact hdom_all C hC rfl w x hw hxC hyx
      have hb1 : ∀ j, j < 1 → Disjoint (woodallY G C w j) (woodallX G C w 1) := by
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        rw [Finset.disjoint_left]
        intro y hy hyX
        have hyw : y = w := mem_singleton.mp hy
        subst y
        exact hw (List.mem_toFinset.mp (ha1 hyX))
      exact ⟨ha1, hb1, woodall_no_consec_of_disj C hC hCmax w hw 1 le_rfl hb1⟩
    · let m := k - 1
      have hm1 : 1 ≤ m := by omega
      have hmk : k = m + 1 := by omega
      obtain ⟨_, hbm, hcm⟩ := ih m (by omega) hm1
      have ha_k : woodallX G C w k ⊆ C.toFinset := by
        intro x hx
        rw [List.mem_toFinset]
        by_contra hxC
        rw [hmk] at hx
        obtain ⟨y, hy, hyx⟩ := (mem_woodallX_succ C w m x).mp hx
        by_cases hyw : y = w
        · subst y; exact hdom_all C hC rfl w x hw hxC hyx
        · have hex : ∃ j0, y ∈ woodallY G C w j0 := ⟨m, hy⟩
          classical
          let j0 := Nat.find hex
          have hj0_mem : y ∈ woodallY G C w j0 := Nat.find_spec hex
          have hj0_le : j0 ≤ m := Nat.find_min' hex hy
          have hj0_pos : 1 ≤ j0 := by
            by_contra! h0
            have : j0 = 0 := by omega
            rw [this] at hj0_mem
            exact hyw (mem_singleton.mp hj0_mem)
          have hj0_min : ∀ j, j < j0 → y ∉ woodallY G C w j := fun j hj => Nat.find_min hex hj
          obtain ⟨_, hbj, hcj⟩ := ih j0 (by omega) hj0_pos
          rcases woodallY_char C w j0 y hj0_mem with rfl | ⟨p, hp_eq, hp_prev, hp_next⟩
          · exact (hyw rfl).elim
          · obtain ⟨D, hD, hDlen, hyD, hDsub⟩ :=
              woodall_delete_y_cycle C hC w hw j0 hj0_pos hbj p y hp_eq hp_prev hp_next hj0_min
            have hxw : x ≠ w := by
              intro h; subst x
              have hyX1 : y ∈ woodallX G C w 1 :=
                (mem_woodallX_succ C w 0 y).mpr ⟨w, mem_singleton_self w, hyx.symm⟩
              exact hcj p ⟨hp_eq.symm ▸ woodallX_le C w hj0_pos hyX1, hp_next⟩
            have hxD : x ∉ D := fun h => by
              rcases hDsub x h with rfl | hxC'
              · exact hxw rfl
              · exact hxC hxC'
            exact hdom_all D hD hDlen y x hyD hxD hyx
      have hb_k : ∀ j, j < k → Disjoint (woodallY G C w j) (woodallX G C w k) := by
        intro j hj
        rw [Finset.disjoint_left]
        intro y1 hy1 hy1X
        rw [hmk] at hy1X
        obtain ⟨y2, hy2, hy21⟩ := (mem_woodallX_succ C w m y1).mp hy1X
        have hy1_w : y1 ≠ w := fun e => hw (List.mem_toFinset.mp (ha_k (hmk ▸ (e ▸ hy1X))))
        rcases woodallY_char C w j y1 hy1 with rfl | ⟨p, hp_eq, hp_prev, hp_next⟩
        · exact (hy1_w rfl).elim
        · have hy2_w : y2 ≠ w := by
            intro e; subst y2
            have h1 : y1 ∈ woodallX G C w 1 :=
              (mem_woodallX_succ C w 0 y1).mpr ⟨w, mem_singleton_self w, hy21⟩
            exact hcm p ⟨hp_eq.symm ▸ woodallX_le C w hm1 h1, woodallX_le C w (by omega) hp_next⟩
          rcases woodallY_char C w m y2 hy2 with rfl | ⟨q, hq_eq, hq_prev, hq_next⟩
          · exact (hy2_w rfl).elim
          · have hy1_not_lt : ∀ r, r < m → y1 ∉ woodallY G C w r := by
              intro r hr hy1r
              have h2 : y2 ∈ woodallX G C w m :=
                woodallX_le C w (by omega) ((mem_woodallX_succ C w r y2).mpr ⟨y1, hy1r, hy21.symm⟩)
              exact hcm q ⟨hq_eq.symm ▸ h2, hq_next⟩
            have hy2_not_lt : ∀ r, r < m → y2 ∉ woodallY G C w r := by
              intro r hr hy2r
              have h1 : y1 ∈ woodallX G C w m :=
                woodallX_le C w (by omega) ((mem_woodallX_succ C w r y1).mpr ⟨y2, hy2r, hy21⟩)
              exact hcm p ⟨hp_eq.symm ▸ h1, woodallX_le C w (by omega) hp_next⟩
            have hpq : p.val ≠ q.val := fun e => by
              have : y1 = y2 := hp_eq.symm.trans ((by congr 1 : C[p.val]'p.isLt = C[q.val]'q.isLt).trans hq_eq)
              exact hy21.ne this.symm
            have hqnext : q.val ≠ cycNext C.length p.val := fun e => by
              have h1 : C[q.val]'q.isLt ∈ woodallX G C w m := by
                have := woodallX_le C w (by omega : j ≤ m) hp_next
                simpa [e] using this
              exact hcm q ⟨h1, hq_next⟩
            have hpnext : p.val ≠ cycNext C.length q.val := fun e => by
              have h1 : C[p.val]'p.isLt ∈ woodallX G C w m := by simpa [e] using hq_next
              exact hcm p ⟨h1, woodallX_le C w (by omega : j ≤ m) hp_next⟩
            obtain ⟨D, hD, hDlen⟩ := woodall_two_piece_cycle C hC w hw m hm1 hbm
              p.val q.val p.isLt q.isLt hpq hqnext hpnext (by rw [hp_eq, hq_eq]; exact hy21.symm)
              (woodallX_le C w (by omega : j ≤ m) hp_prev) hq_prev
              (fun r hr => by rw [hp_eq]; exact hy1_not_lt r hr)
              (fun r hr => by rw [hq_eq]; exact hy2_not_lt r hr)
            have := hCmax D hD; omega
      exact ⟨ha_k, hb_k, woodall_no_consec_of_disj C hC hCmax w hw k hk1 hb_k⟩


private lemma exists_fixed_point_finset (f : ℕ → Finset V) (hmono : ∀ j, f j ⊆ f (j + 1)) :
    ∃ k ≤ Fintype.card V, f (k + 1) = f k := by
  by_contra! hall
  have hlt : ∀ j ≤ Fintype.card V + 1, j ≤ (f j).card := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have hss : f j ⊂ f (j + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hmono j, (hall j (by omega)).symm⟩
      have hcard := card_lt_card hss
      have := ih (by omega)
      omega
  have h1 := hlt (Fintype.card V + 1) le_rfl
  have h2 := card_le_univ (f (Fintype.card V + 1))
  omega

private lemma woodall_W2a_aux [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C) (k0 : ℕ)
    (hYXdisj : ∀ j, j < k0 + 1 → Disjoint (woodallY G C w j) (woodallX G C w (k0 + 1)))
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ woodallX G C w (k0 + 1) ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ woodallX G C w (k0 + 1)))
    (hNsub : ∀ y ∈ woodallY G C w k0, G.neighborFinset y ⊆ woodallX G C w (k0 + 1))
    (i j : Fin C.length) (hij : i ≠ j)
    (hiX : C[i.val]'i.isLt ∈ woodallX G C w (k0 + 1))
    (hjX : C[j.val]'j.isLt ∈ woodallX G C w (k0 + 1)) :
    ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
            (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))) := by
  have hc3 : 3 ≤ C.length := hC.1
  intro hadj
  let p := cycNext C.length i.val
  let q := cycNext C.length j.val
  have hp : p < C.length := cycNext_lt (by omega)
  have hq : q < C.length := cycNext_lt (by omega)
  have hpq : p ≠ q := fun e => hij (Fin.ext (cycNext_inj (by omega) i.isLt j.isLt e))
  have hqnext : q ≠ cycNext C.length p := fun e => by
    have h1 : j.val = p := cycNext_inj (by omega) j.isLt hp e
    exact hW1b i ⟨hiX, by simpa [p, ← h1] using hjX⟩
  have hpnext : p ≠ cycNext C.length q := fun e => by
    have h1 : i.val = q := cycNext_inj (by omega) i.isLt hq e
    exact hW1b j ⟨hjX, by simpa [q, ← h1] using hiX⟩
  have hp_notY : ∀ r, r < k0 + 1 → C[p]'hp ∉ woodallY G C w r := fun r hr hpY =>
    hW1b j ⟨hjX, hNsub _ (woodallY_le C w (by omega) hpY) ((G.mem_neighborFinset _ _).mpr hadj)⟩
  have hq_notY : ∀ r, r < k0 + 1 → C[q]'hq ∉ woodallY G C w r := fun r hr hqY =>
    hW1b i ⟨hiX, hNsub _ (woodallY_le C w (by omega) hqY) ((G.mem_neighborFinset _ _).mpr hadj.symm)⟩
  obtain ⟨D, hD, hDlen⟩ := woodall_two_piece_cycle C hC w hw (k0 + 1) (by omega) hYXdisj
    p q hp hq hpq hqnext hpnext hadj
    (by simpa [p, cycPrev_cycNext (by omega) i.isLt] using hiX)
    (by simpa [q, cycPrev_cycNext (by omega) j.isLt] using hjX)
    hp_notY hq_notY
  have := hCmax D hD; omega

private lemma woodall_W2b_aux [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C) (k0 : ℕ)
    (hYXdisj : ∀ j, j < k0 + 1 → Disjoint (woodallY G C w j) (woodallX G C w (k0 + 1)))
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ woodallX G C w (k0 + 1) ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ woodallX G C w (k0 + 1)))
    (hNsub : ∀ y ∈ woodallY G C w k0, G.neighborFinset y ⊆ woodallX G C w (k0 + 1))
    (i j : Fin C.length) (hij : i ≠ j)
    (hiX : C[i.val]'i.isLt ∈ woodallX G C w (k0 + 1))
    (hjX : C[j.val]'j.isLt ∈ woodallX G C w (k0 + 1)) :
    ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
            (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))) := by
  have hc3 : 3 ≤ C.length := hC.1
  intro hadj
  let p := cycPrev C.length i.val
  let q := cycPrev C.length j.val
  have hp : p < C.length := cycPrev_lt (by omega)
  have hq : q < C.length := cycPrev_lt (by omega)
  have hp_notY : ∀ r, r < k0 + 1 → C[p]'hp ∉ woodallY G C w r := fun r hr hpY =>
    hW1b ⟨q, hq⟩ ⟨hNsub _ (woodallY_le C w (by omega) hpY) ((G.mem_neighborFinset _ _).mpr hadj),
      by simpa [q, cycNext_cycPrev (by omega) j.isLt] using hjX⟩
  have hq_notY : ∀ r, r < k0 + 1 → C[q]'hq ∉ woodallY G C w r := fun r hr hqY =>
    hW1b ⟨p, hp⟩ ⟨hNsub _ (woodallY_le C w (by omega) hqY) ((G.mem_neighborFinset _ _).mpr hadj.symm),
      by simpa [p, cycNext_cycPrev (by omega) i.isLt] using hiX⟩
  let L0 := cycleArc C i.val
  have hL0path := cycleArc_isSimplePath hC i.isLt
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  let m := (j.val + C.length - i.val) % C.length
  have hmlt : m < C.length := Nat.mod_lt _ (by omega)
  have him : (i.val + m) % C.length = j.val := cycSub_add i.isLt j.isLt
  have hm_ge2 : 2 ≤ m := by
    by_contra! hlt
    have hcase : m = 0 ∨ m = 1 := by omega
    rcases hcase with h0 | h1
    · rw [h0, add_zero, Nat.mod_eq_of_lt i.isLt] at him; exact hij (Fin.ext him)
    · rw [h1] at him; exact hW1b i ⟨hiX, by simpa [cycNext, him] using hjX⟩
  have hm_le : m + 2 ≤ C.length := by
    by_contra! hgt
    have hm_eq : m = C.length - 1 := by omega
    rw [hm_eq] at him
    have h1 : (i.val + (C.length - 1)) % C.length = p := by unfold p cycPrev; congr 1; omega
    rw [h1] at him
    have hnextj : cycNext C.length j.val = i.val := by
      rw [← him]; exact cycNext_cycPrev (by omega) i.isLt
    exact hW1b j ⟨hjX, by simpa [hnextj] using hiX⟩
  let P := L0.take m
  let Q := L0.drop m
  let L' := P ++ Q.reverse
  have hPlen : P.length = m := List.length_take_of_le (by omega)
  have hQlen : Q.length = C.length - m := by simp [Q, hL0len]
  have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen; omega
  have hQne : Q ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen; omega
  have hL'len : L'.length = C.length := by simp [L', hPlen, hQlen]; omega
  have hL'ne : L' ≠ [] := by intro h; rw [h] at hL'len; simp at hL'len; omega
  have hL'mem : ∀ z, z ∈ L' ↔ z ∈ C := by
    intro z; simp only [L', P, Q, List.mem_append, List.mem_reverse]
    rw [← List.mem_append, List.take_append_drop]; exact mem_cycleArc
  have hL'nodup : L'.Nodup := by
    have hn' : (P ++ Q).Nodup := by rw [List.take_append_drop]; exact hL0path.2.1
    rw [List.nodup_append] at hn' ⊢
    exact ⟨hn'.1, List.nodup_reverse.mpr hn'.2.1, fun a ha b hb =>
      hn'.2.2 a ha b (List.mem_reverse.mp hb)⟩
  have hL0_m1 : L0[m - 1]'(by omega) = C[q]'hq := by
    rw [cycleArc_getElem i.isLt (by omega)]; congr 1
    exact cycAdd_pred (by omega) (by omega) j.isLt him
  have hPlast : P.getLast hPne = C[q]'hq := by
    rw [List.getLast_eq_getElem]
    have h1 : P[P.length - 1]'(by omega) = L0[m - 1]'(by omega) := by
      have ha : P[P.length - 1]'(by omega) = P[m - 1]'(by omega) := by congr 1; omega
      rw [ha]; simp only [P, List.getElem_take]
    rw [h1, hL0_m1]
  have hQrev_head : Q.reverse.head (List.reverse_ne_nil_iff.mpr hQne) = C[p]'hp := by
    rw [List.head_reverse]; simp only [Q, List.getLast_drop]
    exact cycleArc_getLast i.isLt hL0path.1
  have hL'chain : L'.IsChain G.Adj := by
    apply isChain_append_of_adj (hL0path.2.2.take m) (isChain_reverse (hL0path.2.2.drop m))
      hPne (List.reverse_ne_nil_iff.mpr hQne)
    rw [hPlast, hQrev_head]; exact hadj.symm
  have hL'head : L'.head hL'ne = C[i.val]'i.isLt := by
    rw [List.head_append_of_ne_nil hPne, List.head_eq_getElem_zero]
    simp only [P, List.getElem_take]
    rw [cycleArc_getElem i.isLt (by omega)]; congr 1; simp [Nat.mod_eq_of_lt i.isLt]
  have hL'last : L'.getLast hL'ne = C[j.val]'j.isLt := by
    rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hQne), List.getLast_reverse,
      List.head_eq_getElem_zero]
    simp only [Q, List.getElem_drop, add_zero]
    rw [cycleArc_getElem i.isLt hmlt]; congr 1
  have hYint : ∀ r, r < k0 + 1 → ∀ z ∈ woodallY G C w r,
      z = w ∨ IsInteriorNeighborsIn L' z (woodallX G C w r) := by
    intro r hr z hz
    rcases woodallY_char C w r z hz with rfl | ⟨idx, hidx, hidx_p, hidx_n⟩
    · exact Or.inl rfl
    · right
      have hne_i : idx.val ≠ i.val := fun e =>
        Finset.disjoint_left.mp (hYXdisj r hr) hz (hidx ▸ (by simpa [e] using hiX))
      have hne_j : idx.val ≠ j.val := fun e =>
        Finset.disjoint_left.mp (hYXdisj r hr) hz (hidx ▸ (by simpa [e] using hjX))
      have hne_p : idx.val ≠ p := fun e => hp_notY r hr ((by congr 1; exact e.symm : C[p]'hp = C[idx.val]'idx.isLt).trans hidx ▸ hz)
      have hne_q : idx.val ≠ q := fun e => hq_notY r hr ((by congr 1; exact e.symm : C[q]'hq = C[idx.val]'idx.isLt).trans hidx ▸ hz)
      obtain ⟨t, ht0, ht1, hzt, htp, htn⟩ :=
        cycleArc_isInterior hc3 i.isLt idx.isLt hne_i hne_p hidx hidx_p hidx_n
      have ht_ne_m : t ≠ m := by
        intro e; subst e
        have h1 : L0[m]'(by omega) = C[j.val]'j.isLt := by rw [cycleArc_getElem i.isLt hmlt]; congr 1
        have h2 : C[j.val]'j.isLt = C[idx.val]'idx.isLt := h1.symm.trans (hzt.trans hidx.symm)
        exact hne_j ((List.Nodup.getElem_inj_iff hC.2.1).mp h2).symm
      have ht_ne_m1 : t ≠ m - 1 := by
        intro e; subst e
        have h2 : C[q]'hq = C[idx.val]'idx.isLt := hL0_m1.symm.trans (hzt.trans hidx.symm)
        exact hne_q ((List.Nodup.getElem_inj_iff hC.2.1).mp h2).symm
      by_cases hlt : t < m
      · exact isInterior_append_left ⟨t, ht0, by omega, by simpa [P] using hzt,
          by simpa [P] using htp, by simpa [P] using htn⟩
      · have hQi : IsInteriorNeighborsIn Q z (woodallX G C w r) := by
          have ht1' : t + 1 < C.length := hL0len ▸ ht1
          refine ⟨t - m, by omega, by rw [hQlen]; omega, ?_, ?_, ?_⟩
          · simp only [Q, List.getElem_drop]
            have : m + (t - m) = t := by omega
            simpa [this] using hzt
          · simp only [Q, List.getElem_drop]
            have : m + (t - m - 1) = t - 1 := by omega
            simpa [this] using htp
          · simp only [Q, List.getElem_drop]
            have : m + (t - m + 1) = t + 1 := by omega
            simpa [this] using htn
        exact isInterior_append_right (isInterior_reverse hQi)
  obtain ⟨D, hD, hDlen, _⟩ := woodall_hopping_path w (woodallX G C w) (woodallY G C w) rfl
    (woodallY_mono C w) (woodallX_mono C w)
    (fun r x hx => (mem_woodallX_succ C w r x).mp hx)
    (fun r y hy x hadj' => (mem_woodallX_succ C w r x).mpr ⟨y, hy, hadj'⟩)
    (k0 + 1) (by omega) L' ⟨hL'ne, hL'nodup, hL'chain⟩ (by omega) (fun h => hw ((hL'mem w).mp h))
    hYint hYXdisj (by rw [hL'head]; exact hiX) (by rw [hL'last]; exact hjX)
  have := hCmax D hD; omega

private lemma woodall_W2c_next_aux [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C) (k0 : ℕ)
    (hXsub : woodallX G C w (k0 + 1) ⊆ C.toFinset)
    (hYXdisj : ∀ j, j < k0 + 1 → Disjoint (woodallY G C w j) (woodallX G C w (k0 + 1)))
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ woodallX G C w (k0 + 1) ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ woodallX G C w (k0 + 1)))
    (hNsub : ∀ y ∈ woodallY G C w k0, G.neighborFinset y ⊆ woodallX G C w (k0 + 1))
    (w' : V) (hw'C : w' ∉ C) (hw'w : w' ≠ w)
    (i j : Fin C.length) (hij : i ≠ j)
    (hiX : C[i.val]'i.isLt ∈ woodallX G C w (k0 + 1))
    (hjX : C[j.val]'j.isLt ∈ woodallX G C w (k0 + 1)) :
    ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
       G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega)))) := by
  have hc3 : 3 ≤ C.length := hC.1
  rintro ⟨ha1, ha2⟩
  let p := cycNext C.length i.val
  let q := cycNext C.length j.val
  have hp : p < C.length := cycNext_lt (by omega)
  have hq : q < C.length := cycNext_lt (by omega)
  have hpq : p ≠ q := fun e => hij (Fin.ext (cycNext_inj (by omega) i.isLt j.isLt e))
  have hp_notY : ∀ r, r < k0 + 1 → C[p]'hp ∉ woodallY G C w r := fun r hr hpY =>
    hw'C (List.mem_toFinset.mp (hXsub (hNsub _ (woodallY_le C w (by omega) hpY)
      ((G.mem_neighborFinset _ _).mpr ha1.symm))))
  have hq_notY : ∀ r, r < k0 + 1 → C[q]'hq ∉ woodallY G C w r := fun r hr hqY =>
    hw'C (List.mem_toFinset.mp (hXsub (hNsub _ (woodallY_le C w (by omega) hqY)
      ((G.mem_neighborFinset _ _).mpr ha2.symm))))
  let L0 := cycleArc C p
  have hL0path := cycleArc_isSimplePath hC hp
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  let m := (q + C.length - p) % C.length
  have hmlt : m < C.length := Nat.mod_lt _ (by omega)
  have hpm : (p + m) % C.length = q := cycSub_add hp hq
  have hm_ge2 : 2 ≤ m := by
    by_contra! hlt
    have hcase : m = 0 ∨ m = 1 := by omega
    rcases hcase with h0 | h1
    · rw [h0, add_zero, Nat.mod_eq_of_lt hp] at hpm; exact hpq hpm
    · rw [h1] at hpm
      have h1' : j.val = p := cycNext_inj (by omega) j.isLt hp hpm.symm
      exact hW1b i ⟨hiX, by simpa [p, ← h1'] using hjX⟩
  have hm_le : m + 2 ≤ C.length := by
    by_contra! hgt
    have hm_eq : m = C.length - 1 := by omega
    rw [hm_eq] at hpm
    have h1 : (p + (C.length - 1)) % C.length = i.val := by
      have := cycPrev_cycNext (c := C.length) (i := i.val) (by omega) i.isLt
      unfold cycPrev at this; have h2 : p + (C.length - 1) = p + C.length - 1 := by omega
      rw [h2, this]
    rw [h1] at hpm
    exact hW1b j ⟨hjX, by simpa [q, hpm] using hiX⟩
  let P := L0.take m
  let Q := L0.drop m
  let L' := P.reverse ++ [w'] ++ Q
  have hPlen : P.length = m := List.length_take_of_le (by omega)
  have hQlen : Q.length = C.length - m := by simp [Q, hL0len]
  have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen; omega
  have hQne : Q ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen; omega
  have hL'len : L'.length = C.length + 1 := by simp [L', hPlen, hQlen]; omega
  have hL'ne : L' ≠ [] := by simp [L']
  have hL'mem : ∀ z, z ∈ L' ↔ z = w' ∨ z ∈ C := by
    intro z
    have hPQ : z ∈ P ∨ z ∈ Q ↔ z ∈ C := by
      rw [← List.mem_append, List.take_append_drop]; exact mem_cycleArc
    simp only [L', List.mem_append, List.mem_reverse, List.mem_singleton]
    rw [← hPQ]
    exact ⟨by rintro ((h | h) | h); exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
           by rintro (h | h | h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h⟩
  have hL'nodup : L'.Nodup := by
    have hn' : (P ++ Q).Nodup := by rw [List.take_append_drop]; exact hL0path.2.1
    rw [List.nodup_append] at hn'
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨List.nodup_reverse.mpr hn'.1, List.nodup_singleton w', fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; intro e; subst e
      exact hw'C (mem_cycleArc.mp (List.mem_of_mem_take (List.mem_reverse.mp ha)))⟩,
      hn'.2.1, fun a ha b hb => ?_⟩
    rcases List.mem_append.mp ha with haP | haw'
    · exact hn'.2.2 a (List.mem_reverse.mp haP) b hb
    · rw [List.mem_singleton.mp haw']; intro e; subst e
      exact hw'C (mem_cycleArc.mp (List.mem_of_mem_drop hb))
  have hPrev_last : P.reverse.getLast (List.reverse_ne_nil_iff.mpr hPne) = C[p]'hp := by
    rw [List.getLast_reverse, List.head_eq_getElem_zero]; simp only [P, List.getElem_take]
    rw [cycleArc_getElem hp (by omega)]; congr 1; simp [Nat.mod_eq_of_lt hp]
  have hQhead : Q.head hQne = C[q]'hq := by
    rw [List.head_eq_getElem_zero]; simp only [Q, List.getElem_drop, add_zero]
    rw [cycleArc_getElem hp hmlt]; congr 1
  have hL'chain : L'.IsChain G.Adj := by
    have h1' : (P.reverse ++ [w']).IsChain G.Adj :=
      isChain_append_of_adj (isChain_reverse (hL0path.2.2.take m)) (by simp)
        (List.reverse_ne_nil_iff.mpr hPne) (by simp) (by rw [hPrev_last]; exact ha1.symm)
    apply isChain_append_of_adj h1' (hL0path.2.2.drop m) (by simp) hQne
    rw [List.getLast_append_singleton, hQhead]; exact ha2
  have hL0_m1 : L0[m - 1]'(by omega) = C[j.val]'j.isLt := by
    rw [cycleArc_getElem hp (by omega)]; congr 1
    have h1 := cycAdd_pred (by omega) (by omega) hq hpm
    rwa [cycPrev_cycNext (by omega) j.isLt] at h1
  have hL'head : L'.head hL'ne = C[j.val]'j.isLt := by
    rw [List.head_eq_getElem_zero]
    have h1' : (P.reverse ++ [w']).length = m + 1 := by simp [hPlen]
    dsimp only [L']
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp [hPlen]; omega)]
    rw [List.getElem_reverse]; simp only [P, List.getElem_take]
    have hget : L0[P.length - 1 - 0]'(by omega) = L0[m - 1]'(by omega) := by congr 1; omega
    rw [hget, hL0_m1]
  have hL'last : L'.getLast hL'ne = C[i.val]'i.isLt := by
    rw [List.getLast_append_of_ne_nil _ hQne]; simp only [Q, List.getLast_drop]
    rw [cycleArc_getLast hp hL0path.1]; congr 1; exact cycPrev_cycNext (by omega) i.isLt
  have hYint : ∀ r, r < k0 + 1 → ∀ z ∈ woodallY G C w r,
      z = w ∨ IsInteriorNeighborsIn L' z (woodallX G C w r) := by
    intro r hr z hz
    rcases woodallY_char C w r z hz with rfl | ⟨idx, hidx, hidx_p, hidx_n⟩
    · exact Or.inl rfl
    · right
      have hne_p : idx.val ≠ p := fun e => hp_notY r hr ((by congr 1; exact e.symm : C[p]'hp = C[idx.val]'idx.isLt).trans hidx ▸ hz)
      have hne_q : idx.val ≠ q := fun e => hq_notY r hr ((by congr 1; exact e.symm : C[q]'hq = C[idx.val]'idx.isLt).trans hidx ▸ hz)
      have hne_i : idx.val ≠ cycPrev C.length p := by
        rw [cycPrev_cycNext (by omega) i.isLt]
        exact fun e => Finset.disjoint_left.mp (hYXdisj r hr) hz (hidx ▸ (by simpa [e] using hiX))
      have hne_j : idx.val ≠ j.val := fun e =>
        Finset.disjoint_left.mp (hYXdisj r hr) hz (hidx ▸ (by simpa [e] using hjX))
      obtain ⟨t, ht0, ht1, hzt, htp, htn⟩ :=
        cycleArc_isInterior hc3 hp idx.isLt hne_p hne_i hidx hidx_p hidx_n
      have ht_ne_m : t ≠ m := by
        intro e; subst e
        have h1 : L0[m]'(by omega) = C[q]'hq := by rw [cycleArc_getElem hp hmlt]; congr 1
        have h2 : C[q]'hq = C[idx.val]'idx.isLt := h1.symm.trans (hzt.trans hidx.symm)
        exact hne_q ((List.Nodup.getElem_inj_iff hC.2.1).mp h2).symm
      have ht_ne_m1 : t ≠ m - 1 := by
        intro e; subst e
        have h2 : C[j.val]'j.isLt = C[idx.val]'idx.isLt := hL0_m1.symm.trans (hzt.trans hidx.symm)
        exact hne_j ((List.Nodup.getElem_inj_iff hC.2.1).mp h2).symm
      by_cases hlt : t < m
      · exact isInterior_append_left (isInterior_append_left (isInterior_reverse
          ⟨t, ht0, by omega, by simpa [P] using hzt, by simpa [P] using htp, by simpa [P] using htn⟩))
      · have hQi : IsInteriorNeighborsIn Q z (woodallX G C w r) := by
          have ht1' : t + 1 < C.length := hL0len ▸ ht1
          refine ⟨t - m, by omega, by rw [hQlen]; omega, ?_, ?_, ?_⟩
          · simp only [Q, List.getElem_drop]
            have : m + (t - m) = t := by omega
            simpa [this] using hzt
          · simp only [Q, List.getElem_drop]
            have : m + (t - m - 1) = t - 1 := by omega
            simpa [this] using htp
          · simp only [Q, List.getElem_drop]
            have : m + (t - m + 1) = t + 1 := by omega
            simpa [this] using htn
        exact isInterior_append_right hQi
  obtain ⟨D, hD, hDlen, _⟩ := woodall_hopping_path w (woodallX G C w) (woodallY G C w) rfl
    (woodallY_mono C w) (woodallX_mono C w)
    (fun r x hx => (mem_woodallX_succ C w r x).mp hx)
    (fun r y hy x hadj' => (mem_woodallX_succ C w r x).mpr ⟨y, hy, hadj'⟩)
    (k0 + 1) (by omega) L' ⟨hL'ne, hL'nodup, hL'chain⟩ (by omega)
    (fun h => by rcases (hL'mem w).mp h with h1 | h2; exact hw'w h1.symm; exact hw h2)
    hYint hYXdisj (by rw [hL'head]; exact hjX) (by rw [hL'last]; exact hiX)
  have := hCmax D hD; omega

private lemma woodall_W2c_prev_aux [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C) (k0 : ℕ)
    (hXsub : woodallX G C w (k0 + 1) ⊆ C.toFinset)
    (hYXdisj : ∀ j, j < k0 + 1 → Disjoint (woodallY G C w j) (woodallX G C w (k0 + 1)))
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ woodallX G C w (k0 + 1) ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ woodallX G C w (k0 + 1)))
    (hNsub : ∀ y ∈ woodallY G C w k0, G.neighborFinset y ⊆ woodallX G C w (k0 + 1))
    (w' : V) (hw'C : w' ∉ C) (hw'w : w' ≠ w)
    (i j : Fin C.length) (hij : i ≠ j)
    (hiX : C[i.val]'i.isLt ∈ woodallX G C w (k0 + 1))
    (hjX : C[j.val]'j.isLt ∈ woodallX G C w (k0 + 1)) :
    ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
       G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega)))) := by
  have hc3 : 3 ≤ C.length := hC.1
  rintro ⟨ha1, ha2⟩
  let p := cycPrev C.length i.val
  let q := cycPrev C.length j.val
  have hp : p < C.length := cycPrev_lt (by omega)
  have hq : q < C.length := cycPrev_lt (by omega)
  have hp_notY : ∀ r, r < k0 + 1 → C[p]'hp ∉ woodallY G C w r := fun r hr hpY =>
    hw'C (List.mem_toFinset.mp (hXsub (hNsub _ (woodallY_le C w (by omega) hpY)
      ((G.mem_neighborFinset _ _).mpr ha1.symm))))
  have hq_notY : ∀ r, r < k0 + 1 → C[q]'hq ∉ woodallY G C w r := fun r hr hqY =>
    hw'C (List.mem_toFinset.mp (hXsub (hNsub _ (woodallY_le C w (by omega) hqY)
      ((G.mem_neighborFinset _ _).mpr ha2.symm))))
  let L0 := cycleArc C i.val
  have hL0path := cycleArc_isSimplePath hC i.isLt
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  let m := (j.val + C.length - i.val) % C.length
  have hmlt : m < C.length := Nat.mod_lt _ (by omega)
  have him : (i.val + m) % C.length = j.val := cycSub_add i.isLt j.isLt
  have hm_ge2 : 2 ≤ m := by
    by_contra! hlt
    have hcase : m = 0 ∨ m = 1 := by omega
    rcases hcase with h0 | h1
    · rw [h0, add_zero, Nat.mod_eq_of_lt i.isLt] at him; exact hij (Fin.ext him)
    · rw [h1] at him; exact hW1b i ⟨hiX, by simpa [cycNext, him] using hjX⟩
  have hm_le : m + 2 ≤ C.length := by
    by_contra! hgt
    have hm_eq : m = C.length - 1 := by omega
    rw [hm_eq] at him
    have h1 : (i.val + (C.length - 1)) % C.length = p := by unfold p cycPrev; congr 1; omega
    rw [h1] at him
    have hnextj : cycNext C.length j.val = i.val := by
      rw [← him]; exact cycNext_cycPrev (by omega) i.isLt
    exact hW1b j ⟨hjX, by simpa [hnextj] using hiX⟩
  let P := L0.take m
  let Q := L0.drop m
  let L' := P ++ [w'] ++ Q.reverse
  have hPlen : P.length = m := List.length_take_of_le (by omega)
  have hQlen : Q.length = C.length - m := by simp [Q, hL0len]
  have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen; omega
  have hQne : Q ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen; omega
  have hL'len : L'.length = C.length + 1 := by simp [L', hPlen, hQlen]; omega
  have hL'ne : L' ≠ [] := by simp [L']
  have hL'mem : ∀ z, z ∈ L' ↔ z = w' ∨ z ∈ C := by
    intro z
    have hPQ : z ∈ P ∨ z ∈ Q ↔ z ∈ C := by
      rw [← List.mem_append, List.take_append_drop]; exact mem_cycleArc
    simp only [L', List.mem_append, List.mem_reverse, List.mem_singleton]
    rw [← hPQ]
    exact ⟨by rintro ((h | h) | h); exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
           by rintro (h | h | h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr h⟩
  have hL'nodup : L'.Nodup := by
    have hn' : (P ++ Q).Nodup := by rw [List.take_append_drop]; exact hL0path.2.1
    rw [List.nodup_append] at hn'
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hn'.1, List.nodup_singleton w', fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; intro e; subst e
      exact hw'C (mem_cycleArc.mp (List.mem_of_mem_take ha))⟩,
      List.nodup_reverse.mpr hn'.2.1, fun a ha b hb => ?_⟩
    rcases List.mem_append.mp ha with haP | haw'
    · exact hn'.2.2 a haP b (List.mem_reverse.mp hb)
    · rw [List.mem_singleton.mp haw']; intro e; subst e
      exact hw'C (mem_cycleArc.mp (List.mem_of_mem_drop (List.mem_reverse.mp hb)))
  have hL0_m1 : L0[m - 1]'(by omega) = C[q]'hq := by
    rw [cycleArc_getElem i.isLt (by omega)]; congr 1
    exact cycAdd_pred (by omega) (by omega) j.isLt him
  have hPlast : P.getLast hPne = C[q]'hq := by
    rw [List.getLast_eq_getElem]
    have h1 : P[P.length - 1]'(by omega) = L0[m - 1]'(by omega) := by
      have ha : P[P.length - 1]'(by omega) = P[m - 1]'(by omega) := by congr 1; omega
      rw [ha]; simp only [P, List.getElem_take]
    rw [h1, hL0_m1]
  have hQrev_head : Q.reverse.head (List.reverse_ne_nil_iff.mpr hQne) = C[p]'hp := by
    rw [List.head_reverse]; simp only [Q, List.getLast_drop]
    exact cycleArc_getLast i.isLt hL0path.1
  have hL'chain : L'.IsChain G.Adj := by
    have h1' : (P ++ [w']).IsChain G.Adj :=
      isChain_append_of_adj (hL0path.2.2.take m) (by simp) hPne (by simp)
        (by rw [hPlast]; exact ha2.symm)
    apply isChain_append_of_adj h1' (isChain_reverse (hL0path.2.2.drop m)) (by simp)
      (List.reverse_ne_nil_iff.mpr hQne)
    rw [List.getLast_append_singleton, hQrev_head]; exact ha1
  have hL'head : L'.head hL'ne = C[i.val]'i.isLt := by
    rw [List.head_eq_getElem_zero]
    have h1' : (P ++ [w']).length = m + 1 := by simp [hPlen]
    dsimp only [L']
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    simp only [P, List.getElem_take]
    rw [cycleArc_getElem i.isLt (by omega)]; congr 1; simp [Nat.mod_eq_of_lt i.isLt]
  have hL'last : L'.getLast hL'ne = C[j.val]'j.isLt := by
    rw [List.getLast_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hQne), List.getLast_reverse,
      List.head_eq_getElem_zero]
    simp only [Q, List.getElem_drop, add_zero]
    rw [cycleArc_getElem i.isLt hmlt]; congr 1
  have hYint : ∀ r, r < k0 + 1 → ∀ z ∈ woodallY G C w r,
      z = w ∨ IsInteriorNeighborsIn L' z (woodallX G C w r) := by
    intro r hr z hz
    rcases woodallY_char C w r z hz with rfl | ⟨idx, hidx, hidx_p, hidx_n⟩
    · exact Or.inl rfl
    · right
      have hne_i : idx.val ≠ i.val := fun e =>
        Finset.disjoint_left.mp (hYXdisj r hr) hz (hidx ▸ (by simpa [e] using hiX))
      have hne_j : idx.val ≠ j.val := fun e =>
        Finset.disjoint_left.mp (hYXdisj r hr) hz (hidx ▸ (by simpa [e] using hjX))
      have hne_p : idx.val ≠ p := fun e => hp_notY r hr ((by congr 1; exact e.symm : C[p]'hp = C[idx.val]'idx.isLt).trans hidx ▸ hz)
      have hne_q : idx.val ≠ q := fun e => hq_notY r hr ((by congr 1; exact e.symm : C[q]'hq = C[idx.val]'idx.isLt).trans hidx ▸ hz)
      obtain ⟨t, ht0, ht1, hzt, htp, htn⟩ :=
        cycleArc_isInterior hc3 i.isLt idx.isLt hne_i hne_p hidx hidx_p hidx_n
      have ht_ne_m : t ≠ m := by
        intro e; subst e
        have h1 : L0[m]'(by omega) = C[j.val]'j.isLt := by rw [cycleArc_getElem i.isLt hmlt]; congr 1
        have h2 : C[j.val]'j.isLt = C[idx.val]'idx.isLt := h1.symm.trans (hzt.trans hidx.symm)
        exact hne_j ((List.Nodup.getElem_inj_iff hC.2.1).mp h2).symm
      have ht_ne_m1 : t ≠ m - 1 := by
        intro e; subst e
        have h2 : C[q]'hq = C[idx.val]'idx.isLt := hL0_m1.symm.trans (hzt.trans hidx.symm)
        exact hne_q ((List.Nodup.getElem_inj_iff hC.2.1).mp h2).symm
      by_cases hlt : t < m
      · exact isInterior_append_left (isInterior_append_left
          ⟨t, ht0, by omega, by simpa [P] using hzt, by simpa [P] using htp, by simpa [P] using htn⟩)
      · have hQi : IsInteriorNeighborsIn Q z (woodallX G C w r) := by
          have ht1' : t + 1 < C.length := hL0len ▸ ht1
          refine ⟨t - m, by omega, by rw [hQlen]; omega, ?_, ?_, ?_⟩
          · simp only [Q, List.getElem_drop]
            have : m + (t - m) = t := by omega
            simpa [this] using hzt
          · simp only [Q, List.getElem_drop]
            have : m + (t - m - 1) = t - 1 := by omega
            simpa [this] using htp
          · simp only [Q, List.getElem_drop]
            have : m + (t - m + 1) = t + 1 := by omega
            simpa [this] using htn
        exact isInterior_append_right (isInterior_reverse hQi)
  obtain ⟨D, hD, hDlen, _⟩ := woodall_hopping_path w (woodallX G C w) (woodallY G C w) rfl
    (woodallY_mono C w) (woodallX_mono C w)
    (fun r x hx => (mem_woodallX_succ C w r x).mp hx)
    (fun r y hy x hadj' => (mem_woodallX_succ C w r x).mpr ⟨y, hy, hadj'⟩)
    (k0 + 1) (by omega) L' ⟨hL'ne, hL'nodup, hL'chain⟩ (by omega)
    (fun h => by rcases (hL'mem w).mp h with h1 | h2; exact hw'w h1.symm; exact hw h2)
    hYint hYXdisj (by rw [hL'head]; exact hiX) (by rw [hL'last]; exact hjX)
  have := hCmax D hD; omega

private lemma woodall_W3_aux [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C) (k0 : ℕ)
    (hYXdisj : ∀ j, j < k0 + 1 → Disjoint (woodallY G C w j) (woodallX G C w (k0 + 1)))
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ (woodallY G C w k0).erase w ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ woodallX G C w (k0 + 1) ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ woodallX G C w (k0 + 1))
    (i1 : Fin C.length) (len m : ℕ) (hlen2 : 2 ≤ len) (hlm : len + 1 < m) (hmc : m + 1 < C.length)
    (hx1 : C[i1.val]'i1.isLt ∈ woodallX G C w (k0 + 1))
    (hx2 : C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ woodallX G C w (k0 + 1))
    (hseg_noX : ∀ s, 1 ≤ s → s ≤ len →
      C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ woodallX G C w (k0 + 1))
    (hm_not : C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉
      woodallX G C w (k0 + 1) ∪ (woodallY G C w k0).erase w)
    (hm1_not : C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉
      woodallX G C w (k0 + 1) ∪ (woodallY G C w k0).erase w) :
    ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
             (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
       G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
             (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
    ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
             (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
       G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
             (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) := by
  have hc3 : 3 ≤ C.length := hC.1
  let X := woodallX G C w (k0 + 1)
  let Y := (woodallY G C w k0).erase w
  have hdisjXY : Disjoint X Y := ((hYXdisj k0 (by omega)).mono_left (erase_subset w _)).symm
  let L0 := cycleArc C i1.val
  have hL0path := cycleArc_isSimplePath hC i1.isLt
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  let Slist := (L0.drop 1).take len
  let R1 := (L0.drop (len + 1)).take (m - len)
  let R2tail := L0.drop (m + 1)
  let R2 := R2tail ++ [L0[0]'(by omega)]
  have hSlen : Slist.length = len := by simp [Slist, hL0len]; omega
  have hR1len : R1.length = m - len := by simp [R1, hL0len]; omega
  have hR2tlen : R2tail.length = C.length - (m + 1) := by simp [R2tail, hL0len]
  have hR2len : R2.length = C.length - m := by simp [R2, hR2tlen]; omega
  have hSne : Slist ≠ [] := by intro h; rw [h] at hSlen; simp at hSlen; omega
  have hR1ne : R1 ≠ [] := by intro h; rw [h] at hR1len; simp at hR1len; omega
  have hR2tne : R2tail ≠ [] := by intro h; rw [h] at hR2tlen; simp at hR2tlen; omega
  have hR2ne : R2 ≠ [] := by simp [R2]
  have hL0split : L0 = [L0[0]'(by omega)] ++ Slist ++ R1 ++ R2tail := by
    have h1 : R1 ++ R2tail = L0.drop (len + 1) := by
      have hd : R2tail = (L0.drop (len + 1)).drop (m - len) := by
        simp only [R2tail, List.drop_drop]; congr 1; omega
      rw [hd, List.take_append_drop]
    have h2 : Slist ++ (R1 ++ R2tail) = L0.drop 1 := by
      rw [h1]
      have hd : L0.drop (len + 1) = (L0.drop 1).drop len := by
        rw [List.drop_drop]; congr 1; omega
      rw [hd, List.take_append_drop]
    have h3 : [L0[0]'(by omega)] = L0.take 1 := by
      have := List.take_succ_eq_append_getElem (l := L0) (i := 0) (by omega)
      simpa using this.symm
    rw [List.append_assoc, List.append_assoc, h2, h3, List.take_append_drop]
  have hR2chain : R2.IsChain G.Adj := by
    apply isChain_append_of_adj (hL0path.2.2.drop (m + 1)) (by simp) hR2tne (by simp)
    have h1 : R2tail.getLast hR2tne = L0.getLast hL0path.1 := by simp [R2tail, List.getLast_drop]
    rw [h1, cycleArc_getLast i1.isLt hL0path.1, List.head_singleton, cycleArc_getElem i1.isLt (by omega)]
    have h2 : (i1.val + 0) % C.length = i1.val := by simp [Nat.mod_eq_of_lt i1.isLt]
    have h3 := isSimpleCycle_adj_mod hC (cycPrev C.length i1.val)
    have hmod_prev : cycPrev C.length i1.val % C.length = cycPrev C.length i1.val :=
      Nat.mod_eq_of_lt (cycPrev_lt (by omega))
    have h4 : (cycPrev C.length i1.val + 1) % C.length = i1.val := cycNext_cycPrev (by omega) i1.isLt
    simpa [h2, hmod_prev, h4, Nat.mod_eq_of_lt i1.isLt] using h3
  have hkill : ∀ (Smid : List V), Smid.length = len → (∀ z, z ∈ Smid ↔ z ∈ Slist) →
      Smid.Nodup → Smid.IsChain G.Adj →
      ∀ (hSmne : Smid ≠ []),
      G.Adj (R1.getLast hR1ne) (Smid.head hSmne) →
      G.Adj (Smid.getLast hSmne) (R2.head hR2ne) → False := by
    intro Smid hSmlen hSmmem hSmnod hSmch hSmne hadj1 hadj2
    let L' := R1 ++ Smid ++ R2
    have hL'len : L'.length = C.length := by simp [L', hR1len, hSmlen, hR2len]; omega
    have hL'ne : L' ≠ [] := by simp [L', hR1ne]
    have hL'mem : ∀ z, z ∈ L' ↔ z ∈ C := by
      intro z
      have h1 : z ∈ L0 ↔ z ∈ C := mem_cycleArc
      rw [← h1]
      conv_rhs => rw [hL0split]
      simp only [L', R2, List.mem_append, hSmmem]
      exact ⟨by rintro ((h | h) | (h | h)); exact Or.inl (Or.inr h); exact Or.inl (Or.inl (Or.inr h)); exact Or.inr h; exact Or.inl (Or.inl (Or.inl h)),
             by rintro (((h | h) | h) | h); exact Or.inr (Or.inr h); exact Or.inl (Or.inr h); exact Or.inl (Or.inl h); exact Or.inr (Or.inl h)⟩
    have hL'nodup : L'.Nodup := by
      have hn' : L0.Nodup := hL0path.2.1
      rw [hL0split, List.nodup_append, List.nodup_append, List.nodup_append] at hn'
      rcases hn' with ⟨⟨⟨h0, hS, hd0S⟩, hR1n, hd0SR1⟩, hR2tn, hdrest⟩
      have hR2n : R2.Nodup := by
        rw [List.nodup_append]
        refine ⟨hR2tn, h0, fun a ha b hb => (hdrest b (List.mem_append_left _ (List.mem_append_left _ hb)) a ha).symm⟩
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hR1n, hSmnod, fun a ha b hb =>
        (hd0SR1 b (List.mem_append_right _ ((hSmmem b).mp hb)) a ha).symm⟩,
        hR2n, fun a ha b hb => ?_⟩
      rcases List.mem_append.mp ha with haR1 | haSm <;> rcases List.mem_append.mp hb with hbR2t | hb0
      · exact hdrest a (List.mem_append_right _ haR1) b hbR2t
      · exact (hd0SR1 b (List.mem_append_left _ hb0) a haR1).symm
      · exact hdrest a (List.mem_append_left _ (List.mem_append_right _ ((hSmmem a).mp haSm))) b hbR2t
      · exact (hd0S b hb0 a ((hSmmem a).mp haSm)).symm
    have hL'chain : L'.IsChain G.Adj := by
      have h1' : (R1 ++ Smid).IsChain G.Adj :=
        isChain_append_of_adj ((hL0path.2.2.drop (len + 1)).take (m - len)) hSmch hR1ne hSmne hadj1
      apply isChain_append_of_adj h1' hR2chain (by simp [hR1ne]) hR2ne
      rw [List.getLast_append_of_ne_nil _ hSmne]; exact hadj2
    have hL'head : L'.head hL'ne = C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
      rw [List.head_eq_getElem_zero]
      have h1' : (R1 ++ Smid).length = R1.length + Smid.length := List.length_append
      dsimp only [L']
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      simp only [R1, List.getElem_take, List.getElem_drop, add_zero]
      rw [cycleArc_getElem i1.isLt (by omega)]; simp [Nat.add_assoc]
    have hL'last : L'.getLast hL'ne = C[i1.val]'i1.isLt := by
      rw [List.getLast_append_of_ne_nil _ hR2ne, List.getLast_append_singleton,
        cycleArc_getElem i1.isLt (by omega)]
      congr 1; simp [Nat.mod_eq_of_lt i1.isLt]
    have hYint : ∀ r, r < k0 + 1 → ∀ z ∈ woodallY G C w r,
        z = w ∨ IsInteriorNeighborsIn L' z (woodallX G C w r) := by
      intro r hr z hz
      rcases woodallY_char C w r z hz with rfl | ⟨idx, hidx, hidx_p, hidx_n⟩
      · exact Or.inl rfl
      · right
        have hzY : z ∈ Y := mem_erase.mpr ⟨fun e => hw (e ▸ hidx ▸ List.getElem_mem idx.isLt),
          woodallY_le C w (by omega) hz⟩
        let t := (idx.val + C.length - i1.val) % C.length
        have htlt : t < C.length := Nat.mod_lt _ (by omega)
        have hit : (i1.val + t) % C.length = idx.val := cycSub_add i1.isLt idx.isLt
        have ht_gt_len : len + 1 < t := by
          by_contra! hle
          by_cases ht0 : t = 0
          · rw [ht0, add_zero, Nat.mod_eq_of_lt i1.isLt] at hit
            exact Finset.disjoint_left.mp hdisjXY (by simpa [hit, hidx] using hx1) hzY
          · by_cases heq : t = len + 1
            · rw [heq] at hit
              have h1 : (i1.val + len + 1) % C.length = idx.val := by
                have : i1.val + (len + 1) = i1.val + len + 1 := by omega
                rwa [← this]
              exact Finset.disjoint_left.mp hdisjXY (by simpa [h1, hidx] using hx2) hzY
            · have hboth := (hYiff idx).mp (hidx ▸ hzY)
              by_cases ht1' : t = 1
              · have hn2 : cycNext C.length idx.val = (i1.val + 2) % C.length := by
                  have := cycAdd_succ idx.isLt (by rwa [ht1'] at hit)
                  simpa using this.symm
                exact hseg_noX 2 (by omega) hlen2 (by simpa [hn2] using hboth.2)
              · have hp2 : cycPrev C.length idx.val = (i1.val + (t - 1)) % C.length :=
                  (cycAdd_pred (by omega) (by omega) idx.isLt hit).symm
                exact hseg_noX (t - 1) (by omega) (by omega) (by simpa [hp2] using hboth.1)
        have ht_ne_m : t ≠ m := fun e => hm_not (mem_union_right X (by
          rw [e] at hit; simpa [Y, hit, hidx] using hzY))
        have ht_ne_m1 : t ≠ m + 1 := fun e => hm1_not (mem_union_right X (by
          have h1 : (i1.val + m + 1) % C.length = idx.val := by
            have : i1.val + (m + 1) = i1.val + m + 1 := by omega
            rw [← this, ← e, hit]
          simpa [Y, h1, hidx] using hzY))
        have hL0t : L0[t]'(by omega) = z := by rw [cycleArc_getElem i1.isLt htlt]; simpa [hit] using hidx
        have hL0tm : L0[t - 1]'(by omega) ∈ woodallX G C w r := by
          rw [cycleArc_getElem i1.isLt (by omega)]
          have h1 := cycAdd_pred (by omega) (by omega) idx.isLt hit
          simpa [h1] using hidx_p
        have hL0tp : (if h : t + 1 < C.length then L0[t + 1]'(by omega) else L0[0]'(by omega)) ∈ woodallX G C w r := by
          split_ifs with h
          · rw [cycleArc_getElem i1.isLt h]
            have h1 := cycAdd_succ idx.isLt hit
            simpa [h1] using hidx_n
          · have ht_last : t = C.length - 1 := by omega
            rw [cycleArc_getElem i1.isLt (by omega)]
            have h1 : (i1.val + 0) % C.length = cycNext C.length idx.val := by
              have h2 := cycAdd_succ idx.isLt hit
              rw [← h2, ht_last]
              have : i1.val + (C.length - 1 + 1) = i1.val + C.length := by omega
              rw [this, Nat.add_mod_right, add_zero]
            have hget : C[(i1.val + 0) % C.length]'(Nat.mod_lt _ (by omega)) =
                C[cycNext C.length idx.val]'(cycNext_lt (by omega)) := by congr 1
            rw [hget]; exact hidx_n
        by_cases hlt : t < m
        · have hR1i : IsInteriorNeighborsIn R1 z (woodallX G C w r) := by
            refine ⟨t - (len + 1), by omega, by rw [hR1len]; omega, ?_, ?_, ?_⟩
            · simp only [R1, List.getElem_take, List.getElem_drop]
              have : len + 1 + (t - (len + 1)) = t := by omega
              simpa [this] using hL0t
            · simp only [R1, List.getElem_take, List.getElem_drop]
              have : len + 1 + (t - (len + 1) - 1) = t - 1 := by omega
              simpa [this] using hL0tm
            · simp only [R1, List.getElem_take, List.getElem_drop]
              have : len + 1 + (t - (len + 1) + 1) = t + 1 := by omega
              have htp' : L0[t + 1]'(by omega) ∈ woodallX G C w r := by
                simpa [dif_pos (by omega : t + 1 < C.length)] using hL0tp
              simpa [this] using htp'
          exact isInterior_append_left (isInterior_append_left hR1i)
        · have hR2i : IsInteriorNeighborsIn R2 z (woodallX G C w r) := by
            refine ⟨t - (m + 1), by omega, by rw [hR2len]; omega, ?_, ?_, ?_⟩
            · dsimp only [R2]
              rw [List.getElem_append_left (by omega)]
              simp only [R2tail, List.getElem_drop]
              have : m + 1 + (t - (m + 1)) = t := by omega
              simpa [this] using hL0t
            · dsimp only [R2]
              rw [List.getElem_append_left (by omega)]
              simp only [R2tail, List.getElem_drop]
              have : m + 1 + (t - (m + 1) - 1) = t - 1 := by omega
              simpa [this] using hL0tm
            · dsimp only [R2]
              by_cases htc : t + 1 < C.length
              · rw [List.getElem_append_left (by omega)]
                simp only [R2tail, List.getElem_drop]
                have : m + 1 + (t - (m + 1) + 1) = t + 1 := by omega
                have htp' : L0[t + 1]'(by omega) ∈ woodallX G C w r := by
                  simpa [dif_pos htc] using hL0tp
                simpa [this] using htp'
              · rw [List.getElem_append_right (by omega)]
                have hidx0 : t - (m + 1) + 1 - R2tail.length = 0 := by omega
                simp only [hidx0, List.getElem_singleton]
                simpa [dif_neg htc] using hL0tp
          exact isInterior_append_right hR2i
    obtain ⟨D, hD, hDlen, _⟩ := woodall_hopping_path w (woodallX G C w) (woodallY G C w) rfl
      (woodallY_mono C w) (woodallX_mono C w)
      (fun r x hx => (mem_woodallX_succ C w r x).mp hx)
      (fun r y hy x hadj' => (mem_woodallX_succ C w r x).mpr ⟨y, hy, hadj'⟩)
      (k0 + 1) (by omega) L' ⟨hL'ne, hL'nodup, hL'chain⟩ (by omega) (fun h => hw ((hL'mem w).mp h))
      hYint hYXdisj (by rw [hL'head]; exact hx2) (by rw [hL'last]; exact hx1)
    have := hCmax D hD; omega
  have hR1last : R1.getLast hR1ne = C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getLast_eq_getElem]
    have h1 : R1[R1.length - 1]'(by omega) = L0[m]'(by omega) := by
      have ha : R1[R1.length - 1]'(by omega) = R1[m - len - 1]'(by rw [hR1len]; omega) := by congr 1; omega
      rw [ha]; simp only [R1, List.getElem_take, List.getElem_drop]; congr 1; omega
    rw [h1, cycleArc_getElem i1.isLt (by omega)]
  have hR2head : R2.head hR2ne = C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.head_append_of_ne_nil hR2tne, List.head_eq_getElem_zero]
    simp only [R2tail, List.getElem_drop, add_zero]
    rw [cycleArc_getElem i1.isLt (by omega)]; simp [Nat.add_assoc]
  have hShead : Slist.head hSne = C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.head_eq_getElem_zero]; simp only [Slist, List.getElem_take, List.getElem_drop, add_zero]
    rw [cycleArc_getElem i1.isLt (by omega)]
  have hSlast : Slist.getLast hSne = C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getLast_eq_getElem]
    have h1 : Slist[Slist.length - 1]'(by omega) = L0[len]'(by omega) := by
      have ha : Slist[Slist.length - 1]'(by omega) = Slist[len - 1]'(by rw [hSlen]; omega) := by congr 1; omega
      rw [ha]; simp only [Slist, List.getElem_take, List.getElem_drop]; congr 1; omega
    rw [h1, cycleArc_getElem i1.isLt (by omega)]
  have hSnod : Slist.Nodup := (hL0path.2.1.drop).take
  have hSch : Slist.IsChain G.Adj := (hL0path.2.2.drop 1).take len
  constructor
  · rintro ⟨ha1, ha2⟩
    exact hkill Slist hSlen (fun _ => Iff.rfl) hSnod hSch hSne
      (by rw [hR1last, hShead]; exact ha1.symm) (by rw [hSlast, hR2head]; exact ha2)
  · rintro ⟨ha1, ha2⟩
    exact hkill Slist.reverse (by simp [hSlen]) (fun _ => List.mem_reverse)
      (List.nodup_reverse.mpr hSnod) (isChain_reverse hSch) (List.reverse_ne_nil_iff.mpr hSne)
      (by rw [hR1last, List.head_reverse, hSlast]; exact ha1.symm)
      (by rw [List.getLast_reverse, hShead, hR2head]; exact ha2)


/- ### Open-path Woodall Hopping Lemma (keeps `L.head` fixed, adds `w` at the `X`-end) -/

omit [Fintype V] in
private theorem woodall_hopping_open_path
    (w : V) (X Y : ℕ → Finset V)
    (hY0 : Y 0 = {w})
    (_hY_mono : ∀ j, Y j ⊆ Y (j + 1))
    (hX_mono : ∀ j, X j ⊆ X (j + 1))
    (hX_adj : ∀ j, ∀ x ∈ X (j + 1), ∃ y ∈ Y j, G.Adj y x)
    (hY_nb : ∀ j, ∀ y ∈ Y j, ∀ x : V, G.Adj y x → x ∈ X (j + 1)) :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (L : List V) (hL : IsSimplePath G L), 2 ≤ L.length → w ∉ L →
      (∀ j, j < k → ∀ y ∈ Y j, y = w ∨ IsInteriorNeighborsIn L y (X j)) →
      (∀ j, j < k → Disjoint (Y j) (X k)) →
      L.getLast hL.1 ∈ X k →
      ∃ (P : List V) (hP : IsSimplePath G P),
        P.length = L.length + 1 ∧ P.head hP.1 = L.head hL.1 ∧ ∀ z ∈ P, z = w ∨ z ∈ L := by
  have hX_le : ∀ {a b}, a ≤ b → X a ⊆ X b := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih => exact ih.trans (hX_mono m)
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ L hL hL2 hwL hY_int hYX_disj hlast
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨y, hy, hadj⟩ := hX_adj 0 _ hlast
      rw [hY0, mem_singleton] at hy
      subst y
      let P := L ++ [w]
      have hPne : P ≠ [] := List.append_ne_nil_of_left_ne_nil hL.1 [w]
      have hPnodup : P.Nodup :=
        List.nodup_append.mpr ⟨hL.2.1, List.nodup_singleton w, fun a ha b hb e =>
          hwL (by simp at hb; subst hb; exact e ▸ ha)⟩
      have hPchain : P.IsChain G.Adj :=
        isChain_append_of_adj hL.2.2 (List.isChain_singleton w) hL.1 (List.cons_ne_nil w []) hadj.symm
      refine ⟨P, ⟨hPne, hPnodup, hPchain⟩, by simp [P], List.head_append_of_ne_nil hL.1, fun z hz => ?_⟩
      simp only [P, List.mem_append, List.mem_singleton] at hz
      exact hz.symm
    · have hk1 : 1 ≤ k := by omega
      have hdisj_prev : ∀ j, j < k → Disjoint (Y j) (X k) := fun j hj =>
        (hYX_disj j (by omega)).mono_right (hX_mono k)
      by_cases h2 : L.getLast hL.1 ∈ X k
      · exact ih hk1 L hL hL2 hwL (fun j hj => hY_int j (by omega)) hdisj_prev h2
      · obtain ⟨y, hy, hyx⟩ := hX_adj k _ hlast
        have hy_not_lt : ∀ j, j < k → y ∉ Y j := fun j hj hyj =>
          h2 (hX_le (by omega) (hY_nb j y hyj _ hyx))
        have hyw : y ≠ w := fun e => hy_not_lt 0 hk1 (by rw [hY0]; exact mem_singleton.mpr e)
        obtain ⟨p, hp0, hp1, hpy, hprev, hnext⟩ :
            ∃ (p : ℕ) (hp0 : 0 < p) (hp1 : p + 1 < L.length),
              L[p]'(by omega) = y ∧ L[p - 1]'(by omega) ∈ X k ∧ L[p + 1]'hp1 ∈ X k := by
          rcases hY_int k (by omega) y hy with rfl | h
          · exact (hyw rfl).elim
          · exact h
        let A := L.take (p + 1)
        let B := (L.drop (p + 1)).reverse
        let L' := A ++ B
        have hAne : A ≠ [] := by
          intro h; have := congrArg List.length h; simp only [A, List.length_take, List.length_nil] at this; omega
        have hBne : B ≠ [] := by
          intro h; have := congrArg List.length h; simp [B] at this; omega
        have hAlen : A.length = p + 1 := List.length_take_of_le (by omega)
        have hBlen : B.length = L.length - (p + 1) := by simp [B]
        have hL'len : L'.length = L.length := by simp [L', hAlen, hBlen]; omega
        have hL'mem : ∀ z, z ∈ L' ↔ z ∈ L := by
          intro z
          simp only [L', A, B, List.mem_append, List.mem_reverse]
          rw [← List.mem_append, List.take_append_drop]
        have hL'nodup : L'.Nodup := by
          have hAB : (L.take (p + 1) ++ L.drop (p + 1)).Nodup := by
            rw [List.take_append_drop]; exact hL.2.1
          rw [List.nodup_append] at hAB ⊢
          refine ⟨hAB.1, List.nodup_reverse.mpr hAB.2.1, fun a ha b hb =>
            hAB.2.2 a ha b (List.mem_reverse.mp hb)⟩
        have hAchain : A.IsChain G.Adj := hL.2.2.take (p + 1)
        have hBchain : B.IsChain G.Adj := isChain_reverse (hL.2.2.drop (p + 1))
        have hAlast : A.getLast hAne = y := by
          rw [List.getLast_eq_getElem]; simp [A, hAlen, hpy]
        have hBhead : B.head hBne = L.getLast hL.1 := by
          rw [List.head_reverse]; simp [List.getLast_drop]
        have hL'chain : L'.IsChain G.Adj :=
          isChain_append_of_adj hAchain hBchain hAne hBne (by rw [hAlast, hBhead]; exact hyx)
        have hL'ne : L' ≠ [] := by intro h; rw [h] at hL'len; simp at hL'len; omega
        have hL'head : L'.head hL'ne = L.head hL.1 := by
          rw [List.head_append_of_ne_nil hAne, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          simp [A]
        have hL'last : L'.getLast hL'ne = L[p + 1] := by
          rw [List.getLast_append_of_ne_nil hL'ne hBne, List.getLast_reverse]
          rw [List.head_eq_getElem_zero]; simp
        have hL'Y : ∀ j, j < k → ∀ z ∈ Y j, z = w ∨ IsInteriorNeighborsIn L' z (X j) := by
          intro j hj z hz
          rcases hY_int j (by omega) z hz with rfl | hzi
          · exact Or.inl rfl
          · right
            have hz_ne_y : z ≠ L[p] := fun e => hy_not_lt j hj (hpy ▸ e ▸ hz)
            have hz_ne_prev : z ≠ L[p - 1] := fun e =>
              Finset.disjoint_left.mp (hdisj_prev j hj) hz (e ▸ hprev)
            have hz_ne_next : z ≠ L[p + 1] := fun e =>
              Finset.disjoint_left.mp (hdisj_prev j hj) hz (e ▸ hnext)
            rcases isInterior_of_split (by omega : p < L.length) hzi hz_ne_y
                (Or.inr hz_ne_prev) (fun _ => hz_ne_next) with hL1 | hL2
            · have hAeq : A = L.take p ++ [L[p]] := List.take_succ_eq_append_getElem (by omega)
              exact isInterior_append_left (hAeq ▸ isInterior_append_left hL1)
            · exact isInterior_append_right (isInterior_reverse hL2)
        obtain ⟨P, hP, hPlen, hPhead, hPmem⟩ := ih hk1 L' ⟨hL'ne, hL'nodup, hL'chain⟩ (by omega)
          (fun h => hwL ((hL'mem w).mp h)) hL'Y hdisj_prev (by rw [hL'last]; exact hnext)
        exact ⟨P, hP, by omega, hPhead.trans hL'head, fun z hz => (hPmem z hz).imp_right (hL'mem z).mp⟩

private lemma woodall_open_path_next_aux [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (w : V) (hw : w ∉ C) (k0 : ℕ)
    (hYXdisj : ∀ j, j < k0 + 1 → Disjoint (woodallY G C w j) (woodallX G C w (k0 + 1)))
    (i : Fin C.length)
    (hiX : C[i.val]'i.isLt ∈ woodallX G C w (k0 + 1))
    (hinext_notY : C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∉ woodallY G C w k0) :
    ∃ (P : List V) (hP : IsSimplePath G P),
      P.length = C.length + 1 ∧
      P.head hP.1 = C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∧
      ∀ z ∈ P, z = w ∨ z ∈ C := by
  have hc3 : 3 ≤ C.length := hC.1
  let inext := cycNext C.length i.val
  have hinext : inext < C.length := cycNext_lt (by omega)
  let L := cycleArc C inext
  have hLpath := cycleArc_isSimplePath hC hinext
  have hLlen : L.length = C.length := cycleArc_length (by omega)
  have hLhead : L.head hLpath.1 = C[inext]'hinext := cycleArc_head hinext hLpath.1
  have hLlast : L.getLast hLpath.1 = C[i.val]'i.isLt := by
    rw [cycleArc_getLast hinext hLpath.1]
    congr 1; exact cycPrev_cycNext (by omega) i.isLt
  have hYint : ∀ j, j < k0 + 1 → ∀ z ∈ woodallY G C w j,
      z = w ∨ IsInteriorNeighborsIn L z (woodallX G C w j) := by
    intro j hj z hz
    rcases woodallY_char C w j z hz with rfl | ⟨idx, hidx, hidx_p, hidx_n⟩
    · exact Or.inl rfl
    · right
      have hne1 : idx.val ≠ inext := fun e => by
        have h1 : C[inext]'hinext = z :=
          (by congr 1; exact e.symm : C[inext]'hinext = C[idx.val]'idx.isLt).trans hidx
        exact hinext_notY (woodallY_le C w (by omega) (h1.symm ▸ hz))
      have hne2 : idx.val ≠ cycPrev C.length inext := by
        rw [cycPrev_cycNext (by omega) i.isLt]
        exact fun e => Finset.disjoint_left.mp (hYXdisj j hj) hz (hidx ▸ (by simpa [e] using hiX))
      exact cycleArc_isInterior hc3 hinext idx.isLt hne1 hne2 hidx hidx_p hidx_n
  obtain ⟨P, hP, hPlen, hPhead, hPmem⟩ := woodall_hopping_open_path w (woodallX G C w) (woodallY G C w) rfl
    (woodallY_mono C w) (woodallX_mono C w)
    (fun j x hx => (mem_woodallX_succ C w j x).mp hx)
    (fun j y hy x hadj => (mem_woodallX_succ C w j x).mpr ⟨y, hy, hadj⟩)
    (k0 + 1) (by omega) L hLpath (by omega) (fun h => hw (mem_cycleArc.mp h)) hYint hYXdisj
    (by rw [hLlast]; exact hiX)
  exact ⟨P, hP, by omega, hPhead.trans hLhead, fun z hz => (hPmem z hz).imp_right mem_cycleArc.mp⟩

private lemma woodall_open_path_prev_aux [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (w : V) (hw : w ∉ C) (k0 : ℕ)
    (hYXdisj : ∀ j, j < k0 + 1 → Disjoint (woodallY G C w j) (woodallX G C w (k0 + 1)))
    (i : Fin C.length)
    (hiX : C[i.val]'i.isLt ∈ woodallX G C w (k0 + 1))
    (hiprev_notY : C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∉ woodallY G C w k0) :
    ∃ (P : List V) (hP : IsSimplePath G P),
      P.length = C.length + 1 ∧
      P.head hP.1 = C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∧
      ∀ z ∈ P, z = w ∨ z ∈ C := by
  have hc3 : 3 ≤ C.length := hC.1
  let L0 := cycleArc C i.val
  have hL0path := cycleArc_isSimplePath hC i.isLt
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  let L := L0.reverse
  have hLne : L ≠ [] := List.reverse_ne_nil_iff.mpr hL0path.1
  have hLpath : IsSimplePath G L := ⟨hLne, List.nodup_reverse.mpr hL0path.2.1, isChain_reverse hL0path.2.2⟩
  have hLlen : L.length = C.length := by simp [L, hL0len]
  have hLhead : L.head hLpath.1 = C[cycPrev C.length i.val]'(cycPrev_lt (by omega)) := by
    rw [List.head_reverse]; exact cycleArc_getLast i.isLt hL0path.1
  have hLlast : L.getLast hLpath.1 = C[i.val]'i.isLt := by
    rw [List.getLast_reverse]; exact cycleArc_head i.isLt hL0path.1
  have hYint : ∀ j, j < k0 + 1 → ∀ z ∈ woodallY G C w j,
      z = w ∨ IsInteriorNeighborsIn L z (woodallX G C w j) := by
    intro j hj z hz
    rcases woodallY_char C w j z hz with rfl | ⟨idx, hidx, hidx_p, hidx_n⟩
    · exact Or.inl rfl
    · right
      have hne1 : idx.val ≠ i.val := fun e =>
        Finset.disjoint_left.mp (hYXdisj j hj) hz (hidx ▸ (by simpa [e] using hiX))
      have hne2 : idx.val ≠ cycPrev C.length i.val := fun e => by
        have hlt_c : 0 < C.length := by omega
        have h1 : C[cycPrev C.length i.val]'(cycPrev_lt hlt_c) = z :=
          (by congr 1; exact e.symm : C[cycPrev C.length i.val]'(cycPrev_lt hlt_c) = C[idx.val]'idx.isLt).trans hidx
        exact hiprev_notY (woodallY_le C w (by omega) (h1.symm ▸ hz))
      exact isInterior_reverse (cycleArc_isInterior hc3 i.isLt idx.isLt hne1 hne2 hidx hidx_p hidx_n)
  obtain ⟨P, hP, hPlen, hPhead, hPmem⟩ := woodall_hopping_open_path w (woodallX G C w) (woodallY G C w) rfl
    (woodallY_mono C w) (woodallX_mono C w)
    (fun j x hx => (mem_woodallX_succ C w j x).mp hx)
    (fun j y hy x hadj => (mem_woodallX_succ C w j x).mpr ⟨y, hy, hadj⟩)
    (k0 + 1) (by omega) L hLpath (by omega) (fun h => hw (mem_cycleArc.mp (List.mem_reverse.mp h))) hYint hYXdisj
    (by rw [hLlast]; exact hiX)
  exact ⟨P, hP, by omega, hPhead.trans hLhead,
    fun z hz => (hPmem z hz).imp_right (fun h => mem_cycleArc.mp (List.mem_reverse.mp h))⟩

/-- Complete Woodall fixed-point structure `(X, Y)` around a longest cycle `C` and external vertex `w ∉ C`
in any dominating regime (e.g. `|V| ≤ 4 * κ - 1`), delivering all six Woodall corollaries
`(W1a), (W1b), (W2a), (W2b), (W2c), (W3)` plus the open-path hopping extensions to `X^+ \ Y` and `X^- \ Y`. -/
private theorem woodall_fixed_point_properties_of_dom_aux [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (hdom_all : ∀ D : List V, IsSimpleCycle G D → D.length = C.length →
      ∀ u v : V, u ∉ D → v ∉ D → ¬ G.Adj u v)
    (w : V) (hw : w ∉ C) :
    ∃ (X Y : Finset V),
      X ⊆ C.toFinset ∧ Y ⊆ C.toFinset ∧ Disjoint X Y ∧ w ∉ X ∧ w ∉ Y ∧
      (∀ y ∈ insert w Y, G.neighborFinset y ⊆ X) ∧
      (∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
        C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
        C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X) ∧
      (∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
        C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
                (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega)))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
                (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega)))) ∧
      (∀ w' : V, w' ∉ C → w' ≠ w →
        (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
          ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
             G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
        (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
          ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
             G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega)))))) ∧
      (∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
        C[i1.val]'i1.isLt ∈ X →
        C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ X →
        (∀ s, 1 ≤ s → s ≤ len →
          C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X) →
        C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
        C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
        ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
                 (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
           G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
                 (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
        ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
                 (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
           G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
                 (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))))) ∧
      (∀ i : Fin C.length, C[i.val]'i.isLt ∈ X →
        (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∉ Y →
          ∃ (P : List V) (hP : IsSimplePath G P),
            P.length = C.length + 1 ∧
            P.head hP.1 = C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∧
            ∀ z ∈ P, z = w ∨ z ∈ C) ∧
        (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∉ Y →
          ∃ (P : List V) (hP : IsSimplePath G P),
            P.length = C.length + 1 ∧
            P.head hP.1 = C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∧
            ∀ z ∈ P, z = w ∨ z ∈ C)) := by
  obtain ⟨k0, _, hfix⟩ := exists_fixed_point_finset (woodallY G C w) (woodallY_mono C w)
  let X := woodallX G C w (k0 + 1)
  let Y := (woodallY G C w k0).erase w
  obtain ⟨hXsub, hYXdisj, hW1b⟩ := woodall_inv_of_dom C hC hCmax hdom_all w hw (k0 + 1) (by omega)
  have hwY0 : w ∈ woodallY G C w k0 := woodallY_le C w (Nat.zero_le k0) (mem_singleton_self w)
  have hYins : insert w Y = woodallY G C w k0 := insert_erase hwY0
  have hYsub : Y ⊆ C.toFinset := by
    intro y hy
    rcases woodallY_char C w k0 y (mem_erase.mp hy).2 with rfl | ⟨i, hi, _, _⟩
    · exact ((mem_erase.mp hy).1 rfl).elim
    · rw [List.mem_toFinset, ← hi]; exact List.getElem_mem i.isLt
  have hdisjXY : Disjoint X Y := ((hYXdisj k0 (by omega)).mono_left (erase_subset w _)).symm
  have hwX : w ∉ X := fun h => hw (List.mem_toFinset.mp (hXsub h))
  have hwY : w ∉ Y := notMem_erase w _
  have hNsub0 : ∀ y ∈ woodallY G C w k0, G.neighborFinset y ⊆ X := fun y hy x hx =>
    (mem_woodallX_succ C w k0 x).mpr ⟨y, hy, (G.mem_neighborFinset y x).mp hx⟩
  have hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X := fun y hy => hNsub0 y (hYins ▸ hy)
  have hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X := by
    intro i
    constructor
    · intro hiY
      rcases woodallY_char C w k0 _ (mem_erase.mp hiY).2 with heq | ⟨j, hj, hp, hn'⟩
      · exact (hw (heq ▸ List.getElem_mem i.isLt)).elim
      · have hij : j.val = i.val := (List.Nodup.getElem_inj_iff hC.2.1).mp hj
        exact ⟨woodallX_mono C w k0 (by simpa [hij] using hp),
               woodallX_mono C w k0 (by simpa [hij] using hn')⟩
    · rintro ⟨hp, hn'⟩
      have hmem : C[i.val]'i.isLt ∈ woodallY G C w (k0 + 1) :=
        mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hp, hn'⟩, rfl⟩)
      rw [hfix] at hmem
      exact mem_erase.mpr ⟨fun e => hw (e ▸ List.getElem_mem i.isLt), hmem⟩
  refine ⟨X, Y, hXsub, hYsub, hdisjXY, hwX, hwY, hNsub, hYiff, hW1b,
    fun i j hij hiX hjX => woodall_W2a_aux C hC hCmax w hw k0 hYXdisj hW1b hNsub0 i j hij hiX hjX,
    fun i j hij hiX hjX => woodall_W2b_aux C hC hCmax w hw k0 hYXdisj hW1b hNsub0 i j hij hiX hjX,
    fun w' hw'C hw'w =>
      ⟨fun i j hij hiX hjX => woodall_W2c_next_aux C hC hCmax w hw k0 hXsub hYXdisj hW1b hNsub0 w' hw'C hw'w i j hij hiX hjX,
       fun i j hij hiX hjX => woodall_W2c_prev_aux C hC hCmax w hw k0 hXsub hYXdisj hW1b hNsub0 w' hw'C hw'w i j hij hiX hjX⟩,
    fun i1 len m hlen2 hlm hmc hx1 hx2 hseg hm hm1 =>
      woodall_W3_aux C hC hCmax w hw k0 hYXdisj hYiff i1 len m hlen2 hlm hmc hx1 hx2 hseg hm hm1,
    fun i hiX =>
      ⟨fun hnotY => woodall_open_path_next_aux C hC w hw k0 hYXdisj i hiX
         (fun hmem => hnotY (mem_erase.mpr ⟨fun e => hw (e ▸ List.getElem_mem _), hmem⟩)),
       fun hnotY => woodall_open_path_prev_aux C hC w hw k0 hYXdisj i hiX
         (fun hmem => hnotY (mem_erase.mpr ⟨fun e => hw (e ▸ List.getElem_mem _), hmem⟩))⟩⟩


private theorem mantel_triangleFree [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (S : Finset V) :
    2 * ∑ u ∈ S, (G.neighborFinset u ∩ S).card ≤ S.card * S.card := by
  let d : V → ℕ := fun u => (G.neighborFinset u ∩ S).card
  have hpair : ∀ u ∈ S, ∀ v ∈ G.neighborFinset u ∩ S, d u + d v ≤ S.card := by
    intro u _ v hv
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (mem_inter.mp hv).1
    have hdisj : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset v ∩ S) := by
      rw [Finset.disjoint_left]
      intro z hzu hzv
      have huz := (G.mem_neighborFinset u z).mp (mem_inter.mp hzu).1
      have hvz := (G.mem_neighborFinset v z).mp (mem_inter.mp hzv).1
      exact isIndepSet_neighborSet_of_triangleFree G htri u huv huz hvz.ne hvz
    have hsub : (G.neighborFinset u ∩ S) ∪ (G.neighborFinset v ∩ S) ⊆ S :=
      union_subset inter_subset_right inter_subset_right
    have hc := card_le_card hsub
    rwa [card_union_of_disjoint hdisj] at hc
  have hsum_le : ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (d u + d v) ≤
      S.card * ∑ u ∈ S, d u := by
    calc ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (d u + d v)
        ≤ ∑ u ∈ S, ∑ _v ∈ G.neighborFinset u ∩ S, S.card :=
          sum_le_sum fun u hu => sum_le_sum fun v hv => hpair u hu v hv
      _ = ∑ u ∈ S, d u * S.card := by
          refine sum_congr rfl fun u _ => ?_
          rw [sum_const, smul_eq_mul]
      _ = S.card * ∑ u ∈ S, d u := by
          rw [mul_sum]; refine sum_congr rfl fun u _ => mul_comm _ _
  have hleft1 : ∑ u ∈ S, ∑ _v ∈ G.neighborFinset u ∩ S, d u = ∑ u ∈ S, d u * d u := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_const, smul_eq_mul]
  have hleft2 : ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, d v = ∑ u ∈ S, d u * d u := by
    have h1 : ∀ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, d v =
        ∑ v ∈ S, if G.Adj u v then d v else 0 := by
      intro u _
      rw [← sum_filter]
      congr 1; ext v
      simp [mem_inter, G.mem_neighborFinset, and_comm]
    rw [sum_congr rfl h1, Finset.sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have h2 : (∑ u ∈ S, if G.Adj u v then d v else 0) =
        ∑ _u ∈ G.neighborFinset v ∩ S, d v := by
      rw [← sum_filter]
      congr 1; ext u
      simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [h2, sum_const, smul_eq_mul]
  have hsq_le : 2 * ∑ u ∈ S, d u * d u ≤ S.card * ∑ u ∈ S, d u := by
    have hsplit : ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (d u + d v) =
        (∑ u ∈ S, ∑ _v ∈ G.neighborFinset u ∩ S, d u) +
        (∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, d v) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_add_distrib
    omega
  have hcsZ : (∑ u ∈ S, (d u : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (d u : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ u ∈ S, ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ u ∈ S, ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
        2 * ((S.card : ℤ) * ∑ u ∈ S, (d u : ℤ) ^ 2 - (∑ u ∈ S, (d u : ℤ)) ^ 2) := by
      have h1 : ∀ u ∈ S, ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
          (S.card : ℤ) * (d u : ℤ) ^ 2 - 2 * (d u : ℤ) * (∑ v ∈ S, (d v : ℤ)) +
          ∑ v ∈ S, (d v : ℤ) ^ 2 := by
        intro u _
        calc ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2
            = ∑ v ∈ S, ((d u : ℤ) ^ 2 - 2 * (d u : ℤ) * (d v : ℤ) + (d v : ℤ) ^ 2) :=
              sum_congr rfl fun v _ => by ring
          _ = (∑ _v ∈ S, (d u : ℤ) ^ 2) - (∑ v ∈ S, 2 * (d u : ℤ) * (d v : ℤ)) +
              (∑ v ∈ S, (d v : ℤ) ^ 2) := by rw [sum_add_distrib, sum_sub_distrib]
          _ = (S.card : ℤ) * (d u : ℤ) ^ 2 - 2 * (d u : ℤ) * (∑ v ∈ S, (d v : ℤ)) +
              ∑ v ∈ S, (d v : ℤ) ^ 2 := by rw [sum_const, nsmul_eq_mul, ← mul_sum]
      rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum,
        sum_const, nsmul_eq_mul]; ring
    linarith
  have hsqZ : 2 * ∑ u ∈ S, (d u : ℤ) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (d u : ℤ) := by
    have h1 : ∑ u ∈ S, (d u : ℤ) ^ 2 = ((∑ u ∈ S, d u * d u : ℕ) : ℤ) := by
      push_cast; exact sum_congr rfl fun u _ => sq _
    have h2 : ∑ u ∈ S, (d u : ℤ) = ((∑ u ∈ S, d u : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, h2]; exact_mod_cast hsq_le
  have hsumZ : (0 : ℤ) ≤ ∑ u ∈ S, (d u : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hcardZ : (0 : ℤ) ≤ (S.card : ℤ) := Int.natCast_nonneg _
  have hgoalZ : 2 * ∑ u ∈ S, (d u : ℤ) ≤ (S.card : ℤ) * (S.card : ℤ) := by
    by_cases hz : ∑ u ∈ S, (d u : ℤ) = 0
    · rw [hz]; nlinarith
    · have hpos : 0 < ∑ u ∈ S, (d u : ℤ) := lt_of_le_of_ne hsumZ (Ne.symm hz)
      have hmul : 2 * (∑ u ∈ S, (d u : ℤ)) ^ 2 ≤
          ((S.card : ℤ) * (S.card : ℤ)) * ∑ u ∈ S, (d u : ℤ) := by nlinarith
      nlinarith
  have hcast : ∑ u ∈ S, (d u : ℤ) = ((∑ u ∈ S, d u : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast] at hgoalZ
  exact_mod_cast hgoalZ


private lemma two_le_seg_count_of_one_tough [DecidableRel G.Adj]
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (X Y S : Finset V) (w : V)
    (hXne : X.Nonempty) (hdisjXY : Disjoint X Y) (hdisjXS : Disjoint X S)
    (hdisjYS : Disjoint Y S) (hwX : w ∉ X) (hwY : w ∉ Y) (hwS : w ∉ S)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hScard_pos : Y.card < X.card → S.Nonempty)
    (hqle : Y.card ≤ X.card) :
    Y.card + 2 ≤ X.card := by
  by_contra! hgt
  let H := G.induce ((X : Set V)ᶜ)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hisol : ∀ y ∈ insert w Y, ∀ (hy : y ∈ ((X : Set V)ᶜ)) (z : ↥((X : Set V)ᶜ)),
      H.Reachable ⟨y, hy⟩ z → z.val = y := by
    intro y hyY hyX z hreach
    have hrt := (H.reachable_iff_reflTransGen ⟨y, hyX⟩ z).mp hreach
    clear hreach
    induction hrt with
    | refl => rfl
    | @tail a b _ hab ih =>
      have hadj : G.Adj y b.val := ih ▸ hab
      have hbX : b.val ∈ X := hNsub y hyY ((G.mem_neighborFinset y b.val).mpr hadj)
      exact (b.property hbX).elim
  have hcomp_le : Fintype.card H.ConnectedComponent ≤ X.card := by
    have := htough X hXne
    rwa [Nat.card_eq_fintype_card] at this
  by_cases hqk : Y.card = X.card
  · let T := insert w Y
    have hTsub : ∀ z ∈ T, z ∈ ((X : Set V)ᶜ) := fun z hz => by
      simp only [Set.mem_compl_iff, mem_coe]
      rcases mem_insert.mp hz with rfl | hzY
      · exact hwX
      · exact fun h => Finset.disjoint_left.mp hdisjXY h hzY
    let f : T → H.ConnectedComponent := fun z => H.connectedComponentMk ⟨z.val, hTsub z.val z.property⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (hisol a.val a.property (hTsub a.val a.property)
        ⟨b.val, hTsub b.val b.property⟩ (ConnectedComponent.eq.mp hab)).symm
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, card_insert_of_notMem hwY] at hle
    omega
  · have hq1 : Y.card + 1 = X.card := by omega
    obtain ⟨s0, hs0⟩ := hScard_pos (by omega)
    let T := insert s0 (insert w Y)
    have hs0_not : s0 ∉ insert w Y := by
      simp only [mem_insert, not_or]
      exact ⟨fun e => hwS (e ▸ hs0), fun h => Finset.disjoint_left.mp hdisjYS h hs0⟩
    have hTsub : ∀ z ∈ T, z ∈ ((X : Set V)ᶜ) := fun z hz => by
      simp only [Set.mem_compl_iff, mem_coe]
      rcases mem_insert.mp hz with rfl | hz2
      · exact fun h => Finset.disjoint_left.mp hdisjXS h hs0
      · rcases mem_insert.mp hz2 with rfl | hzY
        · exact hwX
        · exact fun h => Finset.disjoint_left.mp hdisjXY h hzY
    let f : T → H.ConnectedComponent := fun z => H.connectedComponentMk ⟨z.val, hTsub z.val z.property⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      have hreach := ConnectedComponent.eq.mp hab
      rcases mem_insert.mp a.property with ha0 | haY
      · rcases mem_insert.mp b.property with hb0 | hbY
        · exact Subtype.ext (ha0.trans hb0.symm)
        · exact Subtype.ext (hisol b.val hbY (hTsub b.val b.property)
            ⟨a.val, hTsub a.val a.property⟩ hreach.symm)
      · exact Subtype.ext (hisol a.val haY (hTsub a.val a.property)
          ⟨b.val, hTsub b.val b.property⟩ hreach).symm
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, card_insert_of_notMem hs0_not, card_insert_of_notMem hwY] at hle
    omega

private lemma double_star_cross_XS [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (X Y S : Finset V) (w : V)
    (hdisjXY : Disjoint X Y) (hdisjXS : Disjoint X S) (hdisjYS : Disjoint Y S)
    (hwX : w ∉ X) (hwS : w ∉ S)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (x u : V) (hx : x ∈ X) (hu : u ∈ S) (hxu : G.Adj x u) :
    (G.neighborFinset x ∩ insert w Y).card ≤ (G.neighborFinset u ∩ X).card := by
  let A := G.neighborFinset x ∩ insert w Y
  let B := G.neighborFinset u \ X
  have hAi : G.IsIndepSet (A : Set V) := by
    intro a ha b hb _ hab
    have haY : a ∈ insert w Y := (mem_inter.mp (mem_coe.mp ha)).2
    have hbY : b ∈ insert w Y := (mem_inter.mp (mem_coe.mp hb)).2
    have hbX : b ∈ X := hNsub a haY ((G.mem_neighborFinset a b).mpr hab)
    rcases mem_insert.mp hbY with rfl | hbY'
    · exact hwX hbX
    · exact Finset.disjoint_left.mp hdisjXY hbX hbY'
  have hBi : G.IsIndepSet (B : Set V) := by
    intro a ha b hb hne
    exact isIndepSet_neighborSet_of_triangleFree G htri u
      ((G.mem_neighborFinset u a).mp (mem_sdiff.mp (mem_coe.mp ha)).1)
      ((G.mem_neighborFinset u b).mp (mem_sdiff.mp (mem_coe.mp hb)).1) hne
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ ¬ G.Adj a b := by
    intro a ha b hb
    have haY : a ∈ insert w Y := (mem_inter.mp ha).2
    have hbnotX : b ∉ X := (mem_sdiff.mp hb).2
    have hne : a ≠ b := by
      intro e; subst e
      have huX : u ∈ X := hNsub a haY ((G.mem_neighborFinset a u).mpr
        ((G.mem_neighborFinset u a).mp (mem_sdiff.mp hb).1).symm)
      exact Finset.disjoint_left.mp hdisjXS huX hu
    have hnadj : ¬ G.Adj a b := fun hab => hbnotX (hNsub a haY ((G.mem_neighborFinset a b).mpr hab))
    exact ⟨hne, hnadj⟩
  have hAs : ∀ a ∈ A, G.Adj x a ∧ ¬ G.Adj u a := by
    intro a ha
    have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (mem_inter.mp ha).1
    have haY : a ∈ insert w Y := (mem_inter.mp ha).2
    exact ⟨hxa, fun hua => Finset.disjoint_left.mp hdisjXS
      (hNsub a haY ((G.mem_neighborFinset a u).mpr hua.symm)) hu⟩
  have hBt : ∀ b ∈ B, G.Adj u b ∧ ¬ G.Adj x b := by
    intro b hb
    have hub : G.Adj u b := (G.mem_neighborFinset u b).mp (mem_sdiff.mp hb).1
    exact ⟨hub, fun hxb => isIndepSet_neighborSet_of_triangleFree G htri x hxu hxb hub.ne hub⟩
  have huA : u ∉ A := fun h => by
    rcases mem_insert.mp (mem_inter.mp h).2 with rfl | huY
    · exact hwS hu
    · exact Finset.disjoint_left.mp hdisjYS huY hu
  have hxB : x ∉ B := fun h => (mem_sdiff.mp h).2 hx
  have hds := double_star_bound x u hxu A B hAi hBi hAB hAs hBt huA hxB
  dsimp only [A] at hds
  have hdeg_u : vertexConnectivity G ≤ (G.neighborFinset u).card := connectivity_le_neighbor_card u
  have hsplit : (G.neighborFinset u ∩ X).card + B.card = (G.neighborFinset u).card :=
    card_inter_add_card_sdiff (G.neighborFinset u) X
  omega

private noncomputable def arcLen (C : List V) (X : Finset V) (i : Fin C.length) : ℕ := by
  classical
  exact if h : ∃ s, 1 ≤ s ∧ s < C.length ∧
      C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X
    then Nat.find h else 1

private noncomputable def segLen (C : List V) (X : Finset V) (i : Fin C.length) : ℕ :=
  arcLen C X i - 1

private noncomputable def nextX (C : List V) (X : Finset V) (i : Fin C.length) : Fin C.length :=
  ⟨(i.val + arcLen C X i) % C.length, Nat.mod_lt _ (by have := i.isLt; omega)⟩

private noncomputable def openArc (C : List V) (X : Finset V) (i : Fin C.length) : Finset V :=
  (Finset.Icc 1 (segLen C X i)).image
    (fun s => C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)))

private def segL (C : List V) (i : Fin C.length) : V :=
  C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))

private noncomputable def segR (C : List V) (X : Finset V) (i : Fin C.length) : V :=
  C[(i.val + segLen C X i) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega))

omit [Fintype V] in
private lemma arcLen_spec {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) (i : Fin C.length) :
    1 ≤ arcLen C X i ∧ arcLen C X i < C.length ∧
      C[(i.val + arcLen C X i) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X ∧
      ∀ s, 1 ≤ s → s < arcLen C X i →
        C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ X := by
  classical
  have hex : ∃ s, 1 ≤ s ∧ s < C.length ∧
      C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X := by
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    obtain ⟨x, hxX, hne⟩ : ∃ x ∈ X, x ≠ C[i.val]'i.isLt := by
      by_cases h1 : x1 = C[i.val]'i.isLt
      · exact ⟨x2, hx2, fun e => hx12 (h1.trans e.symm)⟩
      · exact ⟨x1, hx1, h1⟩
    have hxC : x ∈ C := List.mem_toFinset.mp (hXsub hxX)
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hxC
    let s := (j + C.length - i.val) % C.length
    have hs_lt : s < C.length := Nat.mod_lt _ (by have := i.isLt; omega)
    have his : (i.val + s) % C.length = j := cycSub_add i.isLt hj
    have hs1 : 1 ≤ s := by
      by_contra! hs0
      have hs0' : s = 0 := by omega
      rw [hs0', add_zero, Nat.mod_eq_of_lt i.isLt] at his
      exact hne (hjx ▸ (by congr 1; exact his.symm))
    exact ⟨s, hs1, hs_lt, by simpa [his, hjx] using hxX⟩
  have hdef : arcLen C X i = Nat.find hex := by
    unfold arcLen; exact dif_pos hex
  rw [hdef]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, fun s hs1 hslt hsX => ?_⟩
  exact Nat.find_min hex hslt ⟨hs1, by omega, hsX⟩

omit [Fintype V] in
private lemma two_le_arcLen {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW1b : ∀ j : Fin C.length, ¬ (C[j.val]'j.isLt ∈ X ∧
      C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega)) ∈ X))
    (i : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) :
    2 ≤ arcLen C X i := by
  obtain ⟨h1, _, hmem, _⟩ := arcLen_spec hXsub hX2 i
  by_contra! hlt
  have heq : arcLen C X i = 1 := by omega
  rw [heq] at hmem
  exact hW1b i ⟨hiX, hmem⟩

omit [Fintype V] in
private lemma openArc_card {C : List V} {X : Finset V} (hnd : C.Nodup)
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) (i : Fin C.length) :
    (openArc C X i).card = segLen C X i := by
  obtain ⟨h1, hlt, _, _⟩ := arcLen_spec hXsub hX2 i
  unfold openArc
  rw [card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro s1 hs1 s2 hs2 heq
    have hs1' := mem_Icc.mp (mem_coe.mp hs1)
    have hs2' := mem_Icc.mp (mem_coe.mp hs2)
    have hmod := (List.Nodup.getElem_inj_iff hnd).mp heq
    have hsub1 : (i.val + s1) % C.length = (i.val + s2) % C.length := hmod
    have hlt1 : s1 < C.length := by unfold segLen at hs1'; omega
    have hlt2 : s2 < C.length := by unfold segLen at hs2'; omega
    have hcancel : ∀ a b, a < C.length → b < C.length →
        (i.val + a) % C.length = (i.val + b) % C.length → a = b := by
      intro a b ha hb hab
      have h1' : (i.val + a + (C.length - i.val)) % C.length = a := by
        have : i.val + a + (C.length - i.val) = a + C.length := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      have h2' : (i.val + b + (C.length - i.val)) % C.length = b := by
        have : i.val + b + (C.length - i.val) = b + C.length := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      rw [← h1', ← h2', Nat.add_mod (i.val + a), Nat.add_mod (i.val + b), hab]
    exact hcancel s1 s2 hlt1 hlt2 hsub1

omit [Fintype V] in
private lemma openArc_disjoint_X {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) (i : Fin C.length) :
    Disjoint (openArc C X i) X := by
  obtain ⟨h1, _, _, hmin⟩ := arcLen_spec hXsub hX2 i
  rw [Finset.disjoint_left]
  intro z hz
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
  have hs' := mem_Icc.mp hs
  exact hmin s hs'.1 (by unfold segLen at hs'; omega)

omit [Fintype V] in
private lemma openArc_disjoint_openArc {C : List V} {X : Finset V} (hnd : C.Nodup)
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    {i j : Fin C.length} (hiX : C[i.val]'i.isLt ∈ X) (hjX : C[j.val]'j.isLt ∈ X) (hij : i ≠ j) :
    Disjoint (openArc C X i) (openArc C X j) := by
  obtain ⟨h1i, hlti, _, hmini⟩ := arcLen_spec hXsub hX2 i
  obtain ⟨h1j, hltj, _, hminj⟩ := arcLen_spec hXsub hX2 j
  rw [Finset.disjoint_left]
  intro z hzi hzj
  obtain ⟨s1, hs1, rfl⟩ := mem_image.mp hzi
  obtain ⟨s2, hs2, heq⟩ := mem_image.mp hzj
  have hs1' := mem_Icc.mp hs1
  have hs2' := mem_Icc.mp hs2
  have hmod : (j.val + s2) % C.length = (i.val + s1) % C.length :=
    (List.Nodup.getElem_inj_iff hnd).mp heq
  have hlt1 : s1 < arcLen C X i := by unfold segLen at hs1'; omega
  have hlt2 : s2 < arcLen C X j := by unfold segLen at hs2'; omega
  by_cases hle : s1 ≤ s2
  · by_cases heq_s : s1 = s2
    · subst heq_s
      have h1' : (j.val + s1 + (C.length - s1)) % C.length = j.val := by
        have : j.val + s1 + (C.length - s1) = j.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have h2' : (i.val + s1 + (C.length - s1)) % C.length = i.val := by
        have : i.val + s1 + (C.length - s1) = i.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have hij' : j.val = i.val := by
        rw [← h1', ← h2', Nat.add_mod (j.val + s1), Nat.add_mod (i.val + s1), hmod]
      exact hij (Fin.ext hij'.symm)
    · -- s1 < s2: then (j + (s2 - s1)) % C.length = i ∈ X, contradicting hminj!
      have hstep : (j.val + (s2 - s1)) % C.length = i.val := by
        have h1' : (j.val + (s2 - s1) + s1) % C.length = (i.val + s1) % C.length := by
          have : j.val + (s2 - s1) + s1 = j.val + s2 := by omega
          rw [this, hmod]
        have h2' : ((j.val + (s2 - s1)) % C.length + s1) % C.length = (i.val + s1) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1'
        have h3' : ((j.val + (s2 - s1)) % C.length + s1 + (C.length - s1)) % C.length =
            (j.val + (s2 - s1)) % C.length := by
          have : (j.val + (s2 - s1)) % C.length + s1 + (C.length - s1) =
              (j.val + (s2 - s1)) % C.length + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))]
        have h4' : (i.val + s1 + (C.length - s1)) % C.length = i.val := by
          have : i.val + s1 + (C.length - s1) = i.val + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        rw [← h3', ← h4', Nat.add_mod ((j.val + (s2 - s1)) % C.length + s1),
          Nat.add_mod (i.val + s1), h2']
      exact hminj (s2 - s1) (by omega) (by omega) (by simpa [hstep] using hiX)
  · -- s2 < s1: then (i + (s1 - s2)) % C.length = j ∈ X, contradicting hmini!
    have hstep : (i.val + (s1 - s2)) % C.length = j.val := by
      have h1' : (i.val + (s1 - s2) + s2) % C.length = (j.val + s2) % C.length := by
        have : i.val + (s1 - s2) + s2 = i.val + s1 := by omega
        rw [this, hmod]
      have h2' : ((i.val + (s1 - s2)) % C.length + s2) % C.length = (j.val + s2) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1'
      have h3' : ((i.val + (s1 - s2)) % C.length + s2 + (C.length - s2)) % C.length =
          (i.val + (s1 - s2)) % C.length := by
        have : (i.val + (s1 - s2)) % C.length + s2 + (C.length - s2) =
            (i.val + (s1 - s2)) % C.length + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))]
      have h4' : (j.val + s2 + (C.length - s2)) % C.length = j.val := by
        have : j.val + s2 + (C.length - s2) = j.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [← h3', ← h4', Nat.add_mod ((i.val + (s1 - s2)) % C.length + s2),
        Nat.add_mod (j.val + s2), h2']
    exact hmini (s1 - s2) (by omega) (by omega) (by simpa [hstep] using hjX)

omit [Fintype V] in
private lemma nextX_injOn {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) :
    Set.InjOn (nextX C X) (↑((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)) : Set (Fin C.length)) := by
  intro i hi j hj heq
  have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_coe.mp hi)).2
  have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_coe.mp hj)).2
  obtain ⟨h1i, hlti, _, hmini⟩ := arcLen_spec hXsub hX2 i
  obtain ⟨h1j, hltj, _, hminj⟩ := arcLen_spec hXsub hX2 j
  have hmod : (i.val + arcLen C X i) % C.length = (j.val + arcLen C X j) % C.length :=
    congrArg Fin.val heq
  by_cases hlt : arcLen C X i < arcLen C X j
  · have hstep : (j.val + (arcLen C X j - arcLen C X i)) % C.length = i.val := by
      have h1' : ((j.val + (arcLen C X j - arcLen C X i)) % C.length + arcLen C X i) % C.length =
          (i.val + arcLen C X i) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j.val + (arcLen C X j - arcLen C X i) + arcLen C X i = j.val + arcLen C X j := by omega
        rw [this, hmod]
      have h3' : ((j.val + (arcLen C X j - arcLen C X i)) % C.length + arcLen C X i +
          (C.length - arcLen C X i)) % C.length = (j.val + (arcLen C X j - arcLen C X i)) % C.length := by
        have : (j.val + (arcLen C X j - arcLen C X i)) % C.length + arcLen C X i + (C.length - arcLen C X i) =
            (j.val + (arcLen C X j - arcLen C X i)) % C.length + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))]
      have h4' : (i.val + arcLen C X i + (C.length - arcLen C X i)) % C.length = i.val := by
        have : i.val + arcLen C X i + (C.length - arcLen C X i) = i.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [← h3', ← h4', Nat.add_mod ((j.val + (arcLen C X j - arcLen C X i)) % C.length + arcLen C X i),
        Nat.add_mod (i.val + arcLen C X i), h1']
    exact (hminj (arcLen C X j - arcLen C X i) (by omega) (by omega) (by simpa [hstep] using hiX)).elim
  · by_cases hgt : arcLen C X j < arcLen C X i
    · have hstep : (i.val + (arcLen C X i - arcLen C X j)) % C.length = j.val := by
        have h1' : ((i.val + (arcLen C X i - arcLen C X j)) % C.length + arcLen C X j) % C.length =
            (j.val + arcLen C X j) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i.val + (arcLen C X i - arcLen C X j) + arcLen C X j = i.val + arcLen C X i := by omega
          rw [this, hmod]
        have h3' : ((i.val + (arcLen C X i - arcLen C X j)) % C.length + arcLen C X j +
            (C.length - arcLen C X j)) % C.length = (i.val + (arcLen C X i - arcLen C X j)) % C.length := by
          have : (i.val + (arcLen C X i - arcLen C X j)) % C.length + arcLen C X j + (C.length - arcLen C X j) =
              (i.val + (arcLen C X i - arcLen C X j)) % C.length + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))]
        have h4' : (j.val + arcLen C X j + (C.length - arcLen C X j)) % C.length = j.val := by
          have : j.val + arcLen C X j + (C.length - arcLen C X j) = j.val + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        rw [← h3', ← h4', Nat.add_mod ((i.val + (arcLen C X i - arcLen C X j)) % C.length + arcLen C X j),
          Nat.add_mod (j.val + arcLen C X j), h1']
      exact (hmini (arcLen C X i - arcLen C X j) (by omega) (by omega) (by simpa [hstep] using hjX)).elim
    · have heq_len : arcLen C X i = arcLen C X j := by omega
      rw [heq_len] at hmod
      have h1' : (i.val + arcLen C X j + (C.length - arcLen C X j)) % C.length = i.val := by
        have : i.val + arcLen C X j + (C.length - arcLen C X j) = i.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have h2' : (j.val + arcLen C X j + (C.length - arcLen C X j)) % C.length = j.val := by
        have : j.val + arcLen C X j + (C.length - arcLen C X j) = j.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact Fin.ext (by rw [← h1', ← h2', Nat.add_mod (i.val + arcLen C X j),
        Nat.add_mod (j.val + arcLen C X j), hmod])

omit [Fintype V] in
private lemma sdiff_X_eq_biUnion_openArc {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) :
    C.toFinset \ X = ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).biUnion
      (openArc C X) := by
  classical
  ext z
  simp only [mem_sdiff, List.mem_toFinset, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hzC, hznotX⟩
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hzC
    have hex_back : ∃ s, 1 ≤ s ∧ s < C.length ∧
        C[(p + C.length - s) % C.length]'(Nat.mod_lt _ (by omega)) ∈ X := by
      have h1 : 0 < X.card := by omega
      obtain ⟨x, hxX⟩ := Finset.card_pos.mp h1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hXsub hxX))
      let s := (p + C.length - i) % C.length
      have hs_lt : s < C.length := Nat.mod_lt _ (by omega)
      have his : (i + s) % C.length = p := cycSub_add hi hp
      have hs1 : 1 ≤ s := by
        by_contra! hs0
        have hs0' : s = 0 := by omega
        rw [hs0', add_zero, Nat.mod_eq_of_lt hi] at his
        exact hznotX (by simpa [his] using hxX)
      have hback : (p + C.length - s) % C.length = i := by
        have h1' : ((p + C.length - s) % C.length + s) % C.length = (i + s) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : p + C.length - s + s = p + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp, his]
        have h3' : ((p + C.length - s) % C.length + s + (C.length - s)) % C.length =
            (p + C.length - s) % C.length := by
          have : (p + C.length - s) % C.length + s + (C.length - s) =
              (p + C.length - s) % C.length + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
        have h4' : (i + s + (C.length - s)) % C.length = i := by
          have : i + s + (C.length - s) = i + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        rw [← h3', ← h4', Nat.add_mod ((p + C.length - s) % C.length + s),
          Nat.add_mod (i + s), h1']
      exact ⟨s, hs1, hs_lt, by simpa [hback] using hxX⟩
    let s := Nat.find hex_back
    have hs_spec := Nat.find_spec hex_back
    let i : Fin C.length := ⟨(p + C.length - s) % C.length, Nat.mod_lt _ (by omega)⟩
    have his : (i.val + s) % C.length = p := by
      dsimp only [i]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : p + C.length - s + s = p + C.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    have hs_lt_arc : s < arcLen C X i := by
      obtain ⟨_, _, hmem, _⟩ := arcLen_spec hXsub hX2 i
      by_contra! hle
      have hlt_or_eq : arcLen C X i < s ∨ arcLen C X i = s := by omega
      rcases hlt_or_eq with hlt | heq
      · have hdiff : (p + C.length - (s - arcLen C X i)) % C.length =
            (i.val + arcLen C X i) % C.length := by
          have h1' : (p + C.length - (s - arcLen C X i)) % C.length =
              ((i.val + s) % C.length + C.length - (s - arcLen C X i)) % C.length := by rw [his]
          rw [h1']
          have h2' : (i.val + s) % C.length + C.length - (s - arcLen C X i) =
              (i.val + s) % C.length + (C.length - (s - arcLen C X i)) := by omega
          rw [h2', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h3' : i.val + s + (C.length - (s - arcLen C X i)) =
              (i.val + arcLen C X i) + C.length := by omega
          rw [h3', Nat.add_mod_right]
        exact Nat.find_min hex_back (by omega : s - arcLen C X i < s)
          ⟨by omega, by omega, by simpa [hdiff] using hmem⟩
      · have hget : C[(i.val + arcLen C X i) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) =
            C[p]'hp := by congr 1; rw [heq, his]
        exact hznotX (hget ▸ hmem)
    refine ⟨i, hs_spec.2.2, mem_image.mpr ⟨s, mem_Icc.mpr ⟨hs_spec.1, by unfold segLen; omega⟩, ?_⟩⟩
    congr 1
  · rintro ⟨i, _, hz⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    exact ⟨List.getElem_mem _, fun hx => Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 i) hz hx⟩

omit [Fintype V] in
private lemma seg_partition_summary [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C) (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (_hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)) :
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_Y := IX.filter (fun i => segLen C X i = 1)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let S := C.toFinset \ (X ∪ Y)
    IX.card = X.card ∧
    IX_Y.card = Y.card ∧
    IX_S.card + Y.card = X.card ∧
    S = IX_S.biUnion (openArc C X) ∧
    S.card = ∑ i ∈ IX_S, segLen C X i ∧
    (∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
      segL C i ≠ segR C X i ∧
      G.Adj (C[i.val]'i.isLt) (segL C i) ∧
      G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i)) := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_Y := IX.filter (fun i => segLen C X i = 1)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  have hIX_card : IX.card = X.card := by
    have hbij : IX.image (fun i : Fin C.length => C[i.val]'i.isLt) = X := by
      ext x
      simp only [mem_image, IX, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hXsub hx))
        exact ⟨⟨idx, hidx⟩, hx, rfl⟩
    rw [← hbij, card_image_of_injective _ (fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))]
  have hseg_ge1 : ∀ i ∈ IX, 1 ≤ segLen C X i := fun i hi => by
    have := two_le_arcLen hXsub hX2 hW1b i (mem_filter.mp hi).2
    unfold segLen; omega
  have hseg1_iff : ∀ i ∈ IX, segLen C X i = 1 ↔ segL C i ∈ Y := by
    intro i hi
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp hi).2
    obtain ⟨h1, hlt, hmem, hmin⟩ := arcLen_spec hXsub hX2 i
    have h2 : 2 ≤ arcLen C X i := two_le_arcLen hXsub hX2 hW1b i hiX
    let p : Fin C.length := ⟨cycNext C.length i.val, cycNext_lt (by omega)⟩
    have hp_prev : cycPrev C.length p.val = i.val := cycPrev_cycNext (by omega) i.isLt
    have hp_next : cycNext C.length p.val = (i.val + 2) % C.length := by
      unfold p cycNext; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    constructor
    · intro hlen1
      have harc2 : arcLen C X i = 2 := by unfold segLen at hlen1; omega
      rw [harc2] at hmem
      exact (hYiff p).mpr ⟨by simpa [hp_prev] using hiX, by simpa [hp_next] using hmem⟩
    · intro hpY
      have hboth := (hYiff p).mp hpY
      have h2X : C[(i.val + 2) % C.length]'(Nat.mod_lt _ (by omega)) ∈ X := by
        simpa [hp_next] using hboth.2
      have hle2 : arcLen C X i ≤ 2 := by
        by_contra! hgt2
        exact hmin 2 (by omega) hgt2 h2X
      unfold segLen; omega
  have hIX_Y_card : IX_Y.card = Y.card := by
    have hbij : IX_Y.image (segL C) = Y := by
      ext y
      simp only [mem_image, IX_Y, mem_filter]
      constructor
      · rintro ⟨i, ⟨hiIX, hlen1⟩, rfl⟩
        exact (hseg1_iff i hiIX).mp hlen1
      · intro hyY
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hYsub hyY))
        have hboth := (hYiff ⟨idx, hidx⟩).mp hyY
        let i : Fin C.length := ⟨cycPrev C.length idx, cycPrev_lt (by omega)⟩
        have hiIX : i ∈ IX := mem_filter.mpr ⟨mem_univ i, hboth.1⟩
        have hsegL_eq : segL C i = C[idx]'hidx := by
          unfold segL; congr 1; exact cycNext_cycPrev (by omega) hidx
        exact ⟨i, ⟨hiIX, (hseg1_iff i hiIX).mpr (hsegL_eq.symm ▸ hyY)⟩, hsegL_eq⟩
    rw [← hbij, card_image_of_injective _ (fun a b h => by
      have h1 := (List.Nodup.getElem_inj_iff hC.2.1).mp h
      exact Fin.ext (cycNext_inj (by omega) a.isLt b.isLt h1))]
  have hIX_part : IX_Y ∪ IX_S = IX ∧ Disjoint IX_Y IX_S := by
    constructor
    · ext i
      simp only [mem_union, IX_Y, IX_S, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi
        have := hseg_ge1 i hi
        by_cases h1 : segLen C X i = 1
        · exact Or.inl ⟨hi, h1⟩
        · exact Or.inr ⟨hi, by omega⟩
    · rw [Finset.disjoint_left]
      intro i h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
  have hIX_sum : IX_S.card + Y.card = X.card := by
    have := card_union_of_disjoint hIX_part.2
    rw [hIX_part.1, hIX_card, hIX_Y_card] at this
    omega
  have hopen_disj_Y : ∀ i ∈ IX_S, Disjoint (openArc C X i) Y := by
    intro i hi
    have hiIX : i ∈ IX := (mem_filter.mp hi).1
    have hlen2 : 2 ≤ segLen C X i := (mem_filter.mp hi).2
    obtain ⟨_, hlt, _, hmin⟩ := arcLen_spec hXsub hX2 i
    rw [Finset.disjoint_left]
    intro z hz hzY
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    have hs' := mem_Icc.mp hs
    let p : Fin C.length := ⟨(i.val + s) % C.length, Nat.mod_lt _ (by omega)⟩
    have hboth := (hYiff p).mp hzY
    by_cases hs1 : s = 1
    · have hn : cycNext C.length p.val = (i.val + 2) % C.length := by
        have := cycAdd_succ p.isLt (show (i.val + s) % C.length = p.val from rfl)
        rw [hs1] at this; exact this.symm
      exact hmin 2 (by omega) (by unfold segLen at hlen2; omega) (by simpa [hn] using hboth.2)
    · have hp' : cycPrev C.length p.val = (i.val + (s - 1)) % C.length :=
        (cycAdd_pred (by omega) (by omega) p.isLt rfl).symm
      exact hmin (s - 1) (by omega) (by unfold segLen at hs'; omega) (by simpa [hp'] using hboth.1)
  have hopen_eq_Y : ∀ i ∈ IX_Y, openArc C X i = {segL C i} := by
    intro i hi
    have hlen1 : segLen C X i = 1 := (mem_filter.mp hi).2
    ext z
    simp only [openArc, hlen1, Finset.Icc_self, image_singleton, mem_singleton, segL, cycNext]
  have hS_eq : S = IX_S.biUnion (openArc C X) := by
    ext z
    constructor
    · intro hzS
      have hzC : z ∈ C.toFinset := (mem_sdiff.mp hzS).1
      have hznotXY : z ∉ X ∪ Y := (mem_sdiff.mp hzS).2
      have hznotX : z ∉ X := fun h => hznotXY (mem_union_left Y h)
      have hznotY : z ∉ Y := fun h => hznotXY (mem_union_right X h)
      have hmem : z ∈ C.toFinset \ X := mem_sdiff.mpr ⟨hzC, hznotX⟩
      rw [sdiff_X_eq_biUnion_openArc hXsub hX2] at hmem
      obtain ⟨i, hiIX, hzi⟩ := mem_biUnion.mp hmem
      have hlen_ne1 : segLen C X i ≠ 1 := by
        intro h1
        have hiY : i ∈ IX_Y := mem_filter.mpr ⟨hiIX, h1⟩
        rw [hopen_eq_Y i hiY, mem_singleton] at hzi
        exact hznotY (hzi ▸ (hseg1_iff i hiIX).mp h1)
      have hge1 := hseg_ge1 i hiIX
      exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hiIX, by omega⟩, hzi⟩
    · intro hz
      obtain ⟨i, hiS, hzi⟩ := mem_biUnion.mp hz
      have hiIX : i ∈ IX := (mem_filter.mp hiS).1
      have hzCX : z ∈ C.toFinset \ X := by
        rw [sdiff_X_eq_biUnion_openArc hXsub hX2]
        exact mem_biUnion.mpr ⟨i, hiIX, hzi⟩
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hzCX).1, fun h => ?_⟩
      rcases mem_union.mp h with hX | hY
      · exact (mem_sdiff.mp hzCX).2 hX
      · exact Finset.disjoint_left.mp (hopen_disj_Y i hiS) hzi hY
  have hpair_disj : (IX_S : Set (Fin C.length)).PairwiseDisjoint (openArc C X) := by
    intro i hi j hj hij
    exact openArc_disjoint_openArc hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp (mem_coe.mp hi)).1).2
      (mem_filter.mp (mem_filter.mp (mem_coe.mp hj)).1).2 hij
  have hS_card : S.card = ∑ i ∈ IX_S, segLen C X i := by
    rw [hS_eq, card_biUnion hpair_disj]
    exact sum_congr rfl fun i _ => openArc_card hC.2.1 hXsub hX2 i
  have hends : ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
      segL C i ≠ segR C X i ∧
      G.Adj (C[i.val]'i.isLt) (segL C i) ∧
      G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) := by
    intro i hi
    have hlen2 : 2 ≤ segLen C X i := (mem_filter.mp hi).2
    obtain ⟨h1, hlt, _, _⟩ := arcLen_spec hXsub hX2 i
    have hLmem : segL C i ∈ openArc C X i :=
      mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    have hRmem : segR C X i ∈ openArc C X i :=
      mem_image.mpr ⟨segLen C X i, mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
    have hne : segL C i ≠ segR C X i := by
      intro heq
      have hmod := (List.Nodup.getElem_inj_iff hC.2.1).mp heq
      have h1' : (i.val + 1 + (C.length - i.val)) % C.length = 1 := by
        have : i.val + 1 + (C.length - i.val) = 1 + C.length := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2' : (i.val + segLen C X i + (C.length - i.val)) % C.length = segLen C X i := by
        have : i.val + segLen C X i + (C.length - i.val) = segLen C X i + C.length := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold segLen; omega)]
      have hmod' : (i.val + 1) % C.length = (i.val + segLen C X i) % C.length := by
        simpa [segL, segR, cycNext] using hmod
      have h3 : 1 = segLen C X i := by
        rw [← h1', ← h2', Nat.add_mod (i.val + 1), Nat.add_mod (i.val + segLen C X i), hmod']
      omega
    have hadjL : G.Adj (C[i.val]'i.isLt) (segL C i) := by
      have hstep := isSimpleCycle_adj_mod hC i.val
      simpa [segL, cycNext, Nat.mod_eq_of_lt i.isLt] using hstep
    have hadjR : G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) := by
      have hstep := isSimpleCycle_adj_mod hC ((i.val + segLen C X i) % C.length)
      have hmod0 : (i.val + segLen C X i) % C.length % C.length = (i.val + segLen C X i) % C.length :=
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      have hnext_eq : ((i.val + segLen C X i) % C.length + 1) % C.length = (nextX C X i).val := by
        unfold nextX segLen
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have hstep' : G.Adj (segR C X i) (C[(nextX C X i).val]'(nextX C X i).isLt) := by
        simpa [segR, hmod0, hnext_eq] using hstep
      exact hstep'.symm
    exact ⟨hLmem, hRmem, hne, hadjL, hadjR⟩
  exact ⟨hIX_card, hIX_Y_card, hIX_sum, hS_eq, hS_card, hends⟩


private lemma size2_seg3_ends_of_card2 [DecidableRel G.Adj]
    (C : List V) (hc3 : 3 ≤ C.length) (X : Finset V) (a0 b0 : V)
    (j : Fin C.length) (hj3 : segLen C X j = 3)
    (hdisj_ab : Disjoint (G.neighborFinset a0) (G.neighborFinset b0))
    (hcard2 : (G.neighborFinset a0 ∩ openArc C X j).card +
        (G.neighborFinset b0 ∩ openArc C X j).card = 2)
    (hno_consec : ∀ a b : Fin (segLen C X j), a.val + 1 = b.val →
      ¬ (C[(j.val + a.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
          G.neighborFinset a0 ∪ G.neighborFinset b0 ∧
         C[(j.val + b.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
          G.neighborFinset a0 ∪ G.neighborFinset b0)) :
    (G.Adj a0 (segL C j) ∨ G.Adj b0 (segL C j)) ∧
    (G.Adj a0 (segR C X j) ∨ G.Adj b0 (segR C X j)) := by
  have hsum2 : ((G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j)).card = 2 := by
    rw [card_union_of_disjoint (hdisj_ab.mono inter_subset_left inter_subset_left)]; exact hcard2
  let v0 := C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
  let v1 := C[(j.val + 2) % C.length]'(Nat.mod_lt _ (by omega))
  let v2 := C[(j.val + 3) % C.length]'(Nat.mod_lt _ (by omega))
  have hopen3 : openArc C X j = {v0, v1, v2} := by
    ext z; simp only [openArc, hj3, mem_image, mem_Icc, mem_insert, mem_singleton, v0, v1, v2]
    constructor
    · rintro ⟨s, ⟨hs1, hs3⟩, rfl⟩
      have hc : s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases hc with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨2, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨3, ⟨by omega, le_rfl⟩, rfl⟩
  have hmid_not : v1 ∉ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
    intro hv1
    have hv0_not : v0 ∉ G.neighborFinset a0 ∪ G.neighborFinset b0 := fun hv0 =>
      hno_consec ⟨0, by omega⟩ ⟨1, by omega⟩ rfl ⟨hv0, hv1⟩
    have hv2_not : v2 ∉ G.neighborFinset a0 ∪ G.neighborFinset b0 := fun hv2 =>
      hno_consec ⟨1, by omega⟩ ⟨2, by omega⟩ rfl ⟨hv1, hv2⟩
    have hsub1 : (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) ⊆ {v1} := by
      intro z hz
      have hnb : z ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
        rcases mem_union.mp hz with h | h
        · exact mem_union_left _ (mem_inter.mp h).1
        · exact mem_union_right _ (mem_inter.mp h).1
      have ho : z ∈ openArc C X j := by
        rcases mem_union.mp hz with h | h <;> exact (mem_inter.mp h).2
      rw [hopen3] at ho
      rcases mem_insert.mp ho with rfl | ho2
      · exact (hv0_not hnb).elim
      · rcases mem_insert.mp ho2 with rfl | ho3
        · exact mem_singleton_self _
        · rw [mem_singleton.mp ho3] at hnb; exact (hv2_not hnb).elim
    have := card_le_card hsub1; rw [hsum2, card_singleton] at this; omega
  have hsub02 : (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) ⊆ {v0, v2} := by
    intro z hz
    have hnb : z ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
      rcases mem_union.mp hz with h | h
      · exact mem_union_left _ (mem_inter.mp h).1
      · exact mem_union_right _ (mem_inter.mp h).1
    have ho : z ∈ openArc C X j := by
      rcases mem_union.mp hz with h | h <;> exact (mem_inter.mp h).2
    rw [hopen3] at ho
    rcases mem_insert.mp ho with rfl | ho2
    · exact mem_insert_self _ _
    · rcases mem_insert.mp ho2 with rfl | ho3
      · exact (hmid_not hnb).elim
      · exact mem_insert_of_mem ho3
  have heq02 : (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) = {v0, v2} :=
    eq_of_subset_of_card_le hsub02 (by rw [hsum2]; exact card_le_two)
  have hv0_in : v0 ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
    have h1 : v0 ∈ (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) :=
      heq02.symm ▸ mem_insert_self v0 {v2}
    rcases mem_union.mp h1 with h | h
    · exact mem_union_left _ (mem_inter.mp h).1
    · exact mem_union_right _ (mem_inter.mp h).1
  have hv2_in : v2 ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
    have h1 : v2 ∈ (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) :=
      heq02.symm ▸ mem_insert_of_mem (mem_singleton_self v2)
    rcases mem_union.mp h1 with h | h
    · exact mem_union_left _ (mem_inter.mp h).1
    · exact mem_union_right _ (mem_inter.mp h).1
  constructor
  · rcases mem_union.mp hv0_in with h | h
    · exact Or.inl ((G.mem_neighborFinset a0 _).mp h)
    · exact Or.inr ((G.mem_neighborFinset b0 _).mp h)
  · rcases mem_union.mp hv2_in with h | h
    · exact Or.inl (by simpa [segR, hj3] using (G.mem_neighborFinset a0 _).mp h)
    · exact Or.inr (by simpa [segR, hj3] using (G.mem_neighborFinset b0 _).mp h)

private lemma size2_kill_seg3 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hNw : G.neighborFinset w = X)
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (i0 j : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hjX : C[j.val]'j.isLt ∈ X)
    (hi0_len : segLen C X i0 = 2) (hj_len : segLen C X j = 3)
    (hX_part : ∀ x ∈ X, (G.Adj (segL C i0) x ∨ G.Adj (segR C X i0) x) ∧
      ¬ (G.Adj (segL C i0) x ∧ G.Adj (segR C X i0) x))
    (hj_ends : (G.Adj (segL C i0) (segL C j) ∨ G.Adj (segR C X i0) (segL C j)) ∧
      (G.Adj (segL C i0) (segR C X j) ∨ G.Adj (segR C X i0) (segR C X j))) :
    False := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  have hij : i0 ≠ j := fun e => by subst e; omega
  let a0 := segL C i0
  let b0 := segR C X i0
  let aj := segL C j
  let mj := C[(j.val + 2) % C.length]'(Nat.mod_lt _ (by omega))
  let bj := segR C X j
  have hna0_aj : ¬ G.Adj a0 aj := hW2a i0 j hij hi0X hjX
  have hnb0_bj : ¬ G.Adj b0 bj := by
    let n0 := nextX C X i0
    let nj := nextX C X j
    have hn0X : C[n0.val]'n0.isLt ∈ X := (arcLen_spec hXsub hX2 i0).2.2.1
    have hnjX : C[nj.val]'nj.isLt ∈ X := (arcLen_spec hXsub hX2 j).2.2.1
    have hn_ne : n0 ≠ nj := fun e => hij (nextX_injOn hXsub hX2
      (mem_filter.mpr ⟨mem_univ i0, hi0X⟩) (mem_filter.mpr ⟨mem_univ j, hjX⟩) e)
    have hprev0 : cycPrev C.length n0.val = (i0.val + segLen C X i0) % C.length := by
      have harc3 : arcLen C X i0 = 3 := by unfold segLen at hi0_len; omega
      have h1 := cycAdd_pred (by omega) (by omega : 1 ≤ arcLen C X i0) n0.isLt rfl
      simpa [segLen] using h1.symm
    have hprevj : cycPrev C.length nj.val = (j.val + segLen C X j) % C.length := by
      have harc4 : arcLen C X j = 4 := by unfold segLen at hj_len; omega
      have h1 := cycAdd_pred (by omega) (by omega : 1 ≤ arcLen C X j) nj.isLt rfl
      simpa [segLen] using h1.symm
    have := hW2b n0 nj hn_ne hn0X hnjX
    simpa [b0, bj, segR, hprev0, hprevj] using this
  have hb0_aj : G.Adj b0 aj := hj_ends.1.resolve_left hna0_aj
  have ha0_bj : G.Adj a0 bj := hj_ends.2.resolve_right hnb0_bj
  let u := C[j.val]'j.isLt
  let v := C[(nextX C X j).val]'(nextX C X j).isLt
  let x1 := C[i0.val]'i0.isLt
  let x2 := C[(nextX C X i0).val]'(nextX C X i0).isLt
  have hvX : v ∈ X := (arcLen_spec hXsub hX2 j).2.2.1
  have hx2X : x2 ∈ X := (arcLen_spec hXsub hX2 i0).2.2.1
  have hu_aj : G.Adj u aj := by
    have hstep := isSimpleCycle_adj_mod hC j.val
    simpa [u, aj, segL, cycNext, Nat.mod_eq_of_lt j.isLt] using hstep
  have hv_bj : G.Adj v bj := by
    have hstep := isSimpleCycle_adj_mod hC ((j.val + segLen C X j) % C.length)
    have hmod0 : (j.val + segLen C X j) % C.length % C.length = (j.val + segLen C X j) % C.length :=
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    have h1j : 1 ≤ arcLen C X j := (arcLen_spec hXsub hX2 j).1
    have hnext_eq : ((j.val + segLen C X j) % C.length + 1) % C.length = (nextX C X j).val := by
      dsimp only [nextX]; unfold segLen; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    have hstep' : G.Adj bj v := by simpa [v, bj, segR, hmod0, hnext_eq] using hstep
    exact hstep'.symm
  have hu_a0 : G.Adj u a0 := by
    have hnu_b0 : ¬ G.Adj b0 u := fun h =>
      isIndepSet_neighborSet_of_triangleFree G htri aj hu_aj.symm hb0_aj.symm h.ne.symm h.symm
    exact ((hX_part u hjX).1.resolve_right hnu_b0).symm
  have hv_b0 : G.Adj v b0 := by
    have hnv_a0 : ¬ G.Adj a0 v := fun h =>
      isIndepSet_neighborSet_of_triangleFree G htri bj hv_bj.symm ha0_bj.symm h.ne.symm h.symm
    exact ((hX_part v hvX).1.resolve_left hnv_a0).symm
  have hw_x1 : G.Adj w x1 := (G.mem_neighborFinset w x1).mp (hNw.symm ▸ hi0X)
  have hw_x2 : G.Adj w x2 := (G.mem_neighborFinset w x2).mp (hNw.symm ▸ hx2X)
  have haj_mj : G.Adj aj mj := by
    have hstep := isSimpleCycle_adj_mod hC ((j.val + 1) % C.length)
    have h1 : (j.val + 1) % C.length % C.length = (j.val + 1) % C.length := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    have h2 : ((j.val + 1) % C.length + 1) % C.length = (j.val + 2) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [aj, segL, cycNext, mj, h1, h2] using hstep
  have hmj_bj : G.Adj mj bj := by
    have hstep := isSimpleCycle_adj_mod hC ((j.val + 2) % C.length)
    have h1 : (j.val + 2) % C.length % C.length = (j.val + 2) % C.length := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    have h2 : ((j.val + 2) % C.length + 1) % C.length = (j.val + segLen C X j) % C.length := by
      rw [hj_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [mj, bj, segR, h1, h2] using hstep
  -- Cycle surgery on L0 = cycleArc C (cycNext C.length i0.val)
  let s0 := cycNext C.length i0.val
  have hs0 : s0 < C.length := cycNext_lt (by omega)
  let L0 := cycleArc C s0
  have hL0path := cycleArc_isSimplePath hC hs0
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  let p := (cycNext C.length j.val + C.length - s0) % C.length
  have hplt : p < C.length := Nat.mod_lt _ (by omega)
  have hsp : (s0 + p) % C.length = cycNext C.length j.val := cycSub_add hs0 (cycNext_lt (by omega))
  have harc3 : arcLen C X i0 = 3 := by unfold segLen at hi0_len; omega
  have harc4 : arcLen C X j = 4 := by unfold segLen at hj_len; omega
  have hL0_0 : L0[0]'(by omega) = a0 := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1; simp [s0, Nat.mod_eq_of_lt hs0]
  have hL0_1 : L0[1]'(by omega) = b0 := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    unfold s0 cycNext; rw [hi0_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_2 : L0[2]'(by omega) = x2 := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    dsimp only [s0, cycNext, nextX]; rw [harc3, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_last : L0[C.length - 1]'(by omega) = x1 := by
    have h1 := cycleArc_getLast hs0 hL0path.1
    rw [List.getLast_eq_getElem] at h1
    have h2 : L0[L0.length - 1]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
    rw [← h2, h1]; congr 1; exact cycPrev_cycNext (by omega) i0.isLt
  have hL0_p : L0[p]'(by omega) = aj := by
    rw [cycleArc_getElem hs0 hplt]; congr 1
  have hp_ge3 : 3 ≤ p := by
    by_contra! hlt
    have hdisj_ij := openArc_disjoint_openArc hC.2.1 hXsub hX2 hi0X hjX hij
    have haj_open : aj ∈ openArc C X j := mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    have hcase : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases hcase with h0 | h1 | h2
    · have hp0 : L0[p]'(by omega) = L0[0]'(by omega) := by congr 1
      have heq : aj = a0 := hL0_p.symm.trans (hp0.trans hL0_0)
      have ha0_open : a0 ∈ openArc C X i0 := mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      exact Finset.disjoint_left.mp hdisj_ij ha0_open (heq ▸ haj_open)
    · have hp1 : L0[p]'(by omega) = L0[1]'(by omega) := by congr 1
      have heq : aj = b0 := hL0_p.symm.trans (hp1.trans hL0_1)
      have hb0_open : b0 ∈ openArc C X i0 :=
        mem_image.mpr ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [b0, segR, hi0_len]⟩
      exact Finset.disjoint_left.mp hdisj_ij hb0_open (heq ▸ haj_open)
    · have hp2 : L0[p]'(by omega) = L0[2]'(by omega) := by congr 1
      have heq : aj = x2 := hL0_p.symm.trans (hp2.trans hL0_2)
      exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 j) haj_open (heq ▸ hx2X)
  have hp_lt3 : p + 3 < C.length := by
    by_contra! hge
    have hopen_disj := openArc_disjoint_X hXsub hX2 j
    have hcase : p = C.length - 1 ∨ p = C.length - 2 ∨ p = C.length - 3 := by omega
    rcases hcase with h1 | h2 | h3
    · have hp1 : L0[p]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1
      have heq : aj = x1 := hL0_p.symm.trans (hp1.trans hL0_last)
      have haj_open : aj ∈ openArc C X j := mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      exact Finset.disjoint_left.mp hopen_disj haj_open (heq ▸ hi0X)
    · have hmj_eq : L0[p + 1]'(by omega) = mj := by
        rw [cycleArc_getElem hs0 (by omega)]; congr 1
        have h' := cycAdd_succ (cycNext_lt (by omega)) hsp
        unfold cycNext at h'; rw [Nat.add_mod ((j.val + 1) % C.length), Nat.mod_mod, ← Nat.add_mod] at h'; exact h'
      have hp1 : L0[p + 1]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
      have heq : mj = x1 := hmj_eq.symm.trans (hp1.trans hL0_last)
      have hmj_open : mj ∈ openArc C X j := mem_image.mpr ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      exact Finset.disjoint_left.mp hopen_disj hmj_open (heq ▸ hi0X)
    · have hbj_eq : L0[p + 2]'(by omega) = bj := by
        rw [cycleArc_getElem hs0 (by omega)]; congr 1
        have h' : (s0 + (p + 2)) % C.length = ((s0 + p) % C.length + 2) % C.length := by
          rw [Nat.add_mod ((s0 + p) % C.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [h', hsp]; unfold cycNext; rw [hj_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hp2 : L0[p + 2]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
      have heq : bj = x1 := hbj_eq.symm.trans (hp2.trans hL0_last)
      have hbj_open : bj ∈ openArc C X j :=
        mem_image.mpr ⟨3, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [bj, segR, hj_len]⟩
      exact Finset.disjoint_left.mp hopen_disj hbj_open (heq ▸ hi0X)
  have hL0_pm1 : L0[p - 1]'(by omega) = u := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    have h1 := cycAdd_pred (by omega) (by omega) (cycNext_lt (by omega)) hsp
    rwa [cycPrev_cycNext (by omega) j.isLt] at h1
  have hL0_p1 : L0[p + 1]'(by omega) = mj := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    have h1 := cycAdd_succ (cycNext_lt (by omega)) hsp
    unfold cycNext at h1; rw [Nat.add_mod ((j.val + 1) % C.length), Nat.mod_mod, ← Nat.add_mod] at h1; exact h1
  have hL0_p2 : L0[p + 2]'(by omega) = bj := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    have h' : (s0 + (p + 2)) % C.length = ((s0 + p) % C.length + 2) % C.length := by
      rw [Nat.add_mod ((s0 + p) % C.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [h', hsp]; unfold cycNext; rw [hj_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_p3 : L0[p + 3]'(by omega) = v := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    have h' : (s0 + (p + 3)) % C.length = ((s0 + p) % C.length + 3) % C.length := by
      rw [Nat.add_mod ((s0 + p) % C.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [h', hsp]; dsimp only [cycNext, nextX]; rw [harc4, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  let P1 := (L0.drop 2).take (p - 2)
  let P2 := L0.drop (p + 3)
  have hP1len : P1.length = p - 2 := by simp [P1, hL0len]; omega
  have hP2len : P2.length = C.length - (p + 3) := by simp [P2, hL0len]
  have hP1ne : P1 ≠ [] := by intro h; rw [h] at hP1len; simp at hP1len; omega
  have hP2ne : P2 ≠ [] := by intro h; rw [h] at hP2len; simp at hP2len; omega
  have hL0split : L0 = [a0, b0] ++ P1 ++ [aj, mj, bj] ++ P2 := by
    have htake2 : L0.take 2 = [a0, b0] := by
      have h1 := List.take_succ_eq_append_getElem (l := L0) (i := 1) (by omega)
      have h0 := List.take_succ_eq_append_getElem (l := L0) (i := 0) (by omega)
      simp only [List.take_zero, List.nil_append] at h0
      rw [h1, h0, hL0_0, hL0_1]; rfl
    have htake3 : (L0.drop p).take 3 = [aj, mj, bj] := by
      have h2 := List.take_succ_eq_append_getElem (l := L0.drop p) (i := 2) (by simp [hL0len]; omega)
      have h1 := List.take_succ_eq_append_getElem (l := L0.drop p) (i := 1) (by simp [hL0len]; omega)
      have h0 := List.take_succ_eq_append_getElem (l := L0.drop p) (i := 0) (by simp [hL0len]; omega)
      simp only [List.take_zero, List.nil_append, List.getElem_drop, add_zero] at h0 h1 h2
      rw [h2, h1, h0, hL0_p, hL0_p1, hL0_p2]; rfl
    have hmid : [aj, mj, bj] ++ P2 = L0.drop p := by
      have hd : P2 = (L0.drop p).drop 3 := by simp only [P2, List.drop_drop]
      rw [← htake3, hd, List.take_append_drop]
    have hmid2 : P1 ++ ([aj, mj, bj] ++ P2) = L0.drop 2 := by
      rw [hmid]
      have hd : L0.drop p = (L0.drop 2).drop (p - 2) := by rw [List.drop_drop]; congr 1; omega
      rw [hd, List.take_append_drop]
    rw [List.append_assoc, List.append_assoc, hmid2, ← htake2, List.take_append_drop]
  let D := [w] ++ P1 ++ [a0, bj, mj, aj, b0] ++ P2
  have hDlen : D.length = C.length + 1 := by simp [D, hP1len, hP2len]; omega
  have hDne : D ≠ [] := by simp [D]
  have hDnodup : D.Nodup := by
    have hn : L0.Nodup := hL0path.2.1
    rw [hL0split, List.nodup_append, List.nodup_append, List.nodup_append] at hn
    rcases hn with ⟨⟨⟨hab_nd, hP1_nd, hd_ab_P1⟩, h3_nd, hd_abP1_3⟩, hP2_nd, hd_rest_P2⟩
    have hw_notL0 : w ∉ L0 := fun h => hw (mem_cycleArc.mp h)
    rw [hL0split] at hw_notL0
    have h5_nd : ([a0, bj, mj, aj, b0] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hab_nd h3_nd ⊢
      have hd_a0_3 : ∀ z ∈ ([aj, mj, bj] : List V), a0 ≠ z := fun z hz =>
        hd_abP1_3 a0 (List.mem_append_left _ (by simp)) z hz
      have hd_b0_3 : ∀ z ∈ ([aj, mj, bj] : List V), b0 ≠ z := fun z hz =>
        hd_abP1_3 b0 (List.mem_append_left _ (by simp)) z hz
      refine ⟨⟨hd_a0_3 bj (by simp), hd_a0_3 mj (by simp), hd_a0_3 aj (by simp), hab_nd⟩,
        ⟨Ne.symm h3_nd.2, Ne.symm h3_nd.1.2, (hd_b0_3 bj (by simp)).symm⟩,
        ⟨Ne.symm h3_nd.1.1, (hd_b0_3 mj (by simp)).symm⟩, (hd_b0_3 aj (by simp)).symm⟩
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨List.nodup_singleton w, hP1_nd, fun a ha b hb => by
      rw [List.mem_singleton.mp ha]; intro e; subst e
      exact hw_notL0 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)))⟩,
      h5_nd, fun a ha b hb => ?_⟩, hP2_nd, fun a ha b hb => ?_⟩
    · rcases List.mem_append.mp ha with haw | haP1
      · rw [List.mem_singleton.mp haw]; intro e; subst e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact hw_notL0 (by simp)
        · exact hw_notL0 (by simp)
        · exact hw_notL0 (by simp)
        · exact hw_notL0 (by simp)
        · exact hw_notL0 (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact (hd_ab_P1 a0 (by simp) a haP1).symm
        · exact hd_abP1_3 a (List.mem_append_right _ haP1) bj (by simp)
        · exact hd_abP1_3 a (List.mem_append_right _ haP1) mj (by simp)
        · exact hd_abP1_3 a (List.mem_append_right _ haP1) aj (by simp)
        · exact (hd_ab_P1 b0 (by simp) a haP1).symm
    · rcases List.mem_append.mp ha with ha1 | ha5
      · rcases List.mem_append.mp ha1 with haw | haP1
        · rw [List.mem_singleton.mp haw]; intro e; subst e
          exact hw_notL0 (List.mem_append_right _ hb)
        · exact hd_rest_P2 a (List.mem_append_left _ (List.mem_append_right _ haP1)) b hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha5
        rcases ha5 with rfl | rfl | rfl | rfl | rfl
        · exact hd_rest_P2 a0 (by simp) b hb
        · exact hd_rest_P2 bj (by simp) b hb
        · exact hd_rest_P2 mj (by simp) b hb
        · exact hd_rest_P2 aj (by simp) b hb
        · exact hd_rest_P2 b0 (by simp) b hb
  have hP1head : P1.head hP1ne = x2 := by
    rw [List.head_eq_getElem_zero]; simp only [P1, List.getElem_take, List.getElem_drop, add_zero]; exact hL0_2
  have hP1last : P1.getLast hP1ne = u := by
    rw [List.getLast_eq_getElem]
    have ha : P1[P1.length - 1]'(by omega) = P1[p - 2 - 1]'(by rw [hP1len]; omega) := by congr 1; omega
    rw [ha]; simp only [P1, List.getElem_take, List.getElem_drop]
    have hb : L0[2 + (p - 2 - 1)]'(by omega) = L0[p - 1]'(by omega) := by congr 1; omega
    rw [hb, hL0_pm1]
  have hP2head : P2.head hP2ne = v := by
    rw [List.head_eq_getElem_zero]; simp only [P2, List.getElem_drop, add_zero]; exact hL0_p3
  have hP2last : P2.getLast hP2ne = x1 := by
    simp only [P2, List.getLast_drop]
    rw [List.getLast_eq_getElem]
    have hb : L0[L0.length - 1]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
    rw [hb, hL0_last]
  have hDchain : D.IsChain G.Adj := by
    have h1 : ([w] ++ P1).IsChain G.Adj :=
      isChain_append_of_adj (by simp) ((hL0path.2.2.drop 2).take (p - 2)) (by simp) hP1ne
        (by rw [List.getLast_singleton, hP1head]; exact hw_x2)
    have h5ch : ([a0, bj, mj, aj, b0] : List V).IsChain G.Adj := by
      simp [List.isChain_cons_cons, ha0_bj, hmj_bj.symm, haj_mj.symm, hb0_aj.symm]
    have h2 : ([w] ++ P1 ++ [a0, bj, mj, aj, b0]).IsChain G.Adj :=
      isChain_append_of_adj h1 h5ch (by simp) (by simp)
        (by rw [List.getLast_append_of_ne_nil _ hP1ne, hP1last, List.head_cons]; exact hu_a0)
    exact isChain_append_of_adj h2 (hL0path.2.2.drop (p + 3)) (by simp) hP2ne
      (by rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons (by simp),
        List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_cons (by simp),
        List.getLast_singleton, hP2head]; exact hv_b0.symm)
  have hDhead : D.head hDne = w := by simp [D]
  have hDlast : D.getLast hDne = x1 := by
    rw [List.getLast_append_of_ne_nil _ hP2ne, hP2last]
  have hDcyc : IsSimpleCycle G D :=
    ⟨by omega, hDnodup, hDchain, hDne, by rw [hDlast, hDhead]; exact hw_x1.symm⟩
  have := hCmax D hDcyc
  omega


/- ### Reusable Double-Star, `X`-degree balance, `(W2c)` endpoint bound, and `r_2 = 0` at `3κ + 1` -/

private lemma eXS_add_eXW_le [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (C : List V) (hC : IsSimpleCycle G C) (w : V) (hw : w ∉ C)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hX2 : 2 ≤ X.card) :
    let K := vertexConnectivity G
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let S := C.toFinset \ (X ∪ Y)
    let W' := (univ \ C.toFinset).erase w
    (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + (∑ w' ∈ W', (G.neighborFinset w' ∩ X).card) ≤
      IX_S.card * K + (X.card - K) := by
  classical
  let K := vertexConnectivity G
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W' := (univ \ C.toFinset).erase w
  obtain ⟨_, _, hIX_sum, _, _, _⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hswap (A : Finset V) : ∑ u ∈ A, (G.neighborFinset u ∩ X).card =
      ∑ x ∈ X, (G.neighborFinset x ∩ A).card := by
    have h1 : ∀ u ∈ A, (G.neighborFinset u ∩ X).card = ∑ x ∈ X, if G.Adj u x then 1 else 0 := by
      intro u _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ x ∈ X, (G.neighborFinset x ∩ A).card = ∑ u ∈ A, if G.Adj u x then 1 else 0 := by
      intro x _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun x hx => (h2 x hx).symm]
  have hXY_sum : (Y.card + 1) * K ≤ ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card := by
    rw [← hswap (insert w Y)]
    calc (Y.card + 1) * K = ∑ _y ∈ insert w Y, K := by
          rw [sum_const, smul_eq_mul, card_insert_of_notMem hwY]
      _ ≤ ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := sum_le_sum fun y hy => by
          rw [inter_eq_left.mpr (hNsub y hy)]; exact connectivity_le_neighbor_card y
  have hX_total : (∑ x ∈ X, (G.neighborFinset x ∩ S).card) +
      (∑ x ∈ X, (G.neighborFinset x ∩ W').card) +
      (∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card) ≤ X.card * (K + 1) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc ∑ x ∈ X, ((G.neighborFinset x ∩ S).card + (G.neighborFinset x ∩ W').card +
            (G.neighborFinset x ∩ insert w Y).card)
        ≤ ∑ x ∈ X, (G.neighborFinset x).card := sum_le_sum fun x _ => by
          have hd1 : Disjoint (G.neighborFinset x ∩ S) (G.neighborFinset x ∩ W') :=
            (Finset.disjoint_left.mpr fun z hzS hzW =>
              (mem_sdiff.mp (mem_erase.mp hzW).2).2 (mem_sdiff.mp hzS).1).mono
              inter_subset_right inter_subset_right
          have hd2 : Disjoint ((G.neighborFinset x ∩ S) ∪ (G.neighborFinset x ∩ W'))
              (G.neighborFinset x ∩ insert w Y) := by
            rw [Finset.disjoint_union_left]
            refine ⟨(Finset.disjoint_left.mpr fun z hzS hzY => ?_).mono inter_subset_right inter_subset_right,
              (Finset.disjoint_left.mpr fun z hzW hzY => ?_).mono inter_subset_right inter_subset_right⟩
            · rcases mem_insert.mp hzY with rfl | hzY'
              · exact hw (List.mem_toFinset.mp (mem_sdiff.mp hzS).1)
              · exact (mem_sdiff.mp hzS).2 (mem_union_right X hzY')
            · rcases mem_insert.mp hzY with rfl | hzY'
              · exact (mem_erase.mp hzW).1 rfl
              · exact (mem_sdiff.mp (mem_erase.mp hzW).2).2 (hYsub hzY')
          have hsub : (G.neighborFinset x ∩ S) ∪ (G.neighborFinset x ∩ W') ∪
              (G.neighborFinset x ∩ insert w Y) ⊆ G.neighborFinset x :=
            union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
          have hc := card_le_card hsub
          rwa [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc
      _ ≤ ∑ _x ∈ X, (K + 1) := sum_le_sum fun x _ => neighbor_card_le_connectivity_add_one htri ht x
      _ = X.card * (K + 1) := by rw [sum_const, smul_eq_mul]
  dsimp only
  change (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + (∑ w' ∈ W', (G.neighborFinset w' ∩ X).card) ≤
    IX_S.card * K + (X.card - K)
  rw [hswap S, hswap W']
  have hmul : X.card * (K + 1) = IX_S.card * K + (Y.card + 1) * K + (X.card - K) := by
    zify [hK_le_X]; rw [← hIX_sum]; push_cast; ring
  omega

private lemma double_star_eXS_bound [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (C : List V) (hC : IsSimpleCycle G C) (w : V) (hw : w ∉ C)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hX2 : 2 ≤ X.card) :
    let K := vertexConnectivity G
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let S := C.toFinset \ (X ∪ Y)
    2 * (Y.card + 1) * IX_S.card ≤
      (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + 2 * (Y.card + 1) * (X.card - K) := by
  classical
  let K := vertexConnectivity G
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  obtain ⟨_, _, hIX_sum, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS =>
    (mem_sdiff.mp hS).2 (mem_union_left Y hx)
  have hdisjYS : Disjoint Y S := Finset.disjoint_left.mpr fun y hy hS =>
    (mem_sdiff.mp hS).2 (mem_union_right X hy)
  have hwS : w ∉ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)
  have hswapY : ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
      ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := by
    have h1 : ∀ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
        ∑ y ∈ insert w Y, if G.Adj x y then 1 else 0 := by
      intro x _; rw [← card_filter]; congr 1; ext y; simp [mem_inter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ y ∈ insert w Y, (G.neighborFinset y ∩ X).card =
        ∑ x ∈ X, if G.Adj x y then 1 else 0 := by
      intro y _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun y hy => (h2 y hy).symm]
  have hXY_sum : (Y.card + 1) * K ≤ ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card := by
    rw [hswapY]
    calc (Y.card + 1) * K = ∑ _y ∈ insert w Y, K := by
          rw [sum_const, smul_eq_mul, card_insert_of_notMem hwY]
      _ ≤ ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := sum_le_sum fun y hy => by
          rw [inter_eq_left.mpr (hNsub y hy)]; exact connectivity_le_neighbor_card y
  have hsub_lb : ∀ T : Finset V, T ⊆ X → T.card = IX_S.card →
      (Y.card + 1) * IX_S.card ≤
        (∑ x ∈ T, (G.neighborFinset x ∩ insert w Y).card) + (Y.card + 1) * (X.card - K) := by
    intro T hTX hTc
    have hsplit : ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
        (∑ x ∈ T, (G.neighborFinset x ∩ insert w Y).card) +
        (∑ x ∈ X \ T, (G.neighborFinset x ∩ insert w Y).card) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hTX]
    have hrest : ∑ x ∈ X \ T, (G.neighborFinset x ∩ insert w Y).card ≤ Y.card * (Y.card + 1) := by
      calc ∑ x ∈ X \ T, (G.neighborFinset x ∩ insert w Y).card
          ≤ ∑ _x ∈ X \ T, (Y.card + 1) := sum_le_sum fun x _ => by
            have := card_le_card (inter_subset_right (s₁ := G.neighborFinset x) (s₂ := insert w Y))
            rwa [card_insert_of_notMem hwY] at this
        _ = (X \ T).card * (Y.card + 1) := by rw [sum_const, smul_eq_mul]
        _ = Y.card * (Y.card + 1) := by rw [card_sdiff_of_subset hTX, hTc]; congr 1; omega
    have hmul : (Y.card + 1) * IX_S.card + Y.card * (Y.card + 1) =
        (Y.card + 1) * K + (Y.card + 1) * (X.card - K) := by
      zify [hK_le_X]; rw [← hIX_sum]; push_cast; ring
    omega
  let TL : Finset V := IX_S.image (fun i => C[i.val]'i.isLt)
  let TR : Finset V := IX_S.image (fun i => C[(nextX C X i).val]'(nextX C X i).isLt)
  have hTL_sub : TL ⊆ X := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp (mem_filter.mp hi).1).2
  have hTR_sub : TR ⊆ X := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (arcLen_spec hXsub hX2 i).2.2.1
  have hTL_card : TL.card = IX_S.card :=
    card_image_of_injOn fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  have hTR_card : TR.card = IX_S.card :=
    card_image_of_injOn fun a ha b hb heq =>
      nextX_injOn hXsub hX2 (mem_filter.mp ha).1 (mem_filter.mp hb).1
        (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq))
  have hTL_le : ∑ x ∈ TL, (G.neighborFinset x ∩ insert w Y).card ≤
      ∑ i ∈ IX_S, (G.neighborFinset (segL C i) ∩ X).card := by
    rw [sum_image (fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))]
    exact sum_le_sum fun i hi => double_star_cross_XS htri ht X Y S w hdisjXY hdisjXS hdisjYS hwX hwS hNsub
      _ _ (mem_filter.mp (mem_filter.mp hi).1).2 (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩) (hends i hi).2.2.2.1
  have hTR_le : ∑ x ∈ TR, (G.neighborFinset x ∩ insert w Y).card ≤
      ∑ i ∈ IX_S, (G.neighborFinset (segR C X i) ∩ X).card := by
    rw [sum_image (fun a ha b hb heq => nextX_injOn hXsub hX2
      (mem_filter.mp ha).1 (mem_filter.mp hb).1 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)))]
    exact sum_le_sum fun i hi => double_star_cross_XS htri ht X Y S w hdisjXY hdisjXS hdisjYS hwX hwS hNsub
      _ _ (arcLen_spec hXsub hX2 i).2.2.1 (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).2.1⟩) (hends i hi).2.2.2.2
  have hends_sum_le : ∑ i ∈ IX_S, (G.neighborFinset (segL C i) ∩ X).card +
      ∑ i ∈ IX_S, (G.neighborFinset (segR C X i) ∩ X).card ≤
      ∑ u ∈ S, (G.neighborFinset u ∩ X).card := by
    let LS := IX_S.image (segL C)
    let RS := IX_S.image (segR C X)
    have hL_inj : Set.InjOn (segL C) (IX_S : Set (Fin C.length)) := fun a _ b _ h =>
      Fin.ext (cycNext_inj (by have := hC.1; omega) a.isLt b.isLt ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
    have hR_inj : Set.InjOn (segR C X) (IX_S : Set (Fin C.length)) := by
      intro a ha b hb heq
      by_contra hne
      have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
        (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hne
      exact Finset.disjoint_left.mp hd (hends a ha).2.1 (heq ▸ (hends b hb).2.1)
    have hLR_disj : Disjoint LS RS := by
      rw [Finset.disjoint_left]
      intro z hL hR
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hL
      obtain ⟨b, hb, heq⟩ := mem_image.mp hR
      by_cases hab : a = b
      · subst hab; exact (hends a ha).2.2.1 heq.symm
      · have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
          (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hab
        exact Finset.disjoint_left.mp hd (hends a ha).1 (heq ▸ (hends b hb).2.1)
    have hLR_sub : LS ∪ RS ⊆ S := union_subset
      (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩)
      (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).2.1⟩)
    have hsumL : ∑ u ∈ LS, (G.neighborFinset u ∩ X).card =
        ∑ i ∈ IX_S, (G.neighborFinset (segL C i) ∩ X).card := sum_image hL_inj
    have hsumR : ∑ u ∈ RS, (G.neighborFinset u ∩ X).card =
        ∑ i ∈ IX_S, (G.neighborFinset (segR C X i) ∩ X).card := sum_image hR_inj
    rw [← hsumL, ← hsumR, ← sum_union hLR_disj]
    exact sum_le_sum_of_subset hLR_sub
  dsimp only
  change 2 * (Y.card + 1) * IX_S.card ≤
    (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + 2 * (Y.card + 1) * (X.card - K)
  have h1 := hsub_lb TL hTL_sub hTL_card
  have h2 := hsub_lb TR hTR_sub hTR_card
  have hm1 : 2 * ((Y.card + 1) * IX_S.card) = 2 * (Y.card + 1) * IX_S.card := by ring
  have hm2 : 2 * ((Y.card + 1) * (X.card - K)) = 2 * (Y.card + 1) * (X.card - K) := by ring
  linarith

private lemma w'_hits_at_most_two_ends [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C) (w : V)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2c : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega)))))) :
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let S := C.toFinset \ (X ∪ Y)
    let W' := (univ \ C.toFinset).erase w
    (∀ w' ∈ W', (IX_S.filter (fun i => G.Adj w' (segL C i))).card ≤ 1 ∧
      (IX_S.filter (fun i => G.Adj w' (segR C X i))).card ≤ 1) ∧
    (∀ w' ∈ W', (G.neighborFinset w' ∩ S).card ≤ 2 + (S.card - 2 * IX_S.card)) := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W' := (univ \ C.toFinset).erase w
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hsegR_prev : ∀ i ∈ IX_S,
      segR C X i = C[cycPrev C.length (nextX C X i).val]'(cycPrev_lt (by omega)) := by
    intro i hi
    have harc := (arcLen_spec hXsub hX2 i).1
    dsimp only [segR, segLen, nextX]
    congr 1
    exact cycAdd_pred (c := C.length) (i := i.val) (by omega) harc (Nat.mod_lt _ (by omega)) rfl
  have hper : ∀ w' ∈ W', (IX_S.filter (fun i => G.Adj w' (segL C i))).card ≤ 1 ∧
      (IX_S.filter (fun i => G.Adj w' (segR C X i))).card ≤ 1 := by
    intro w' hw'
    have hw'ne : w' ≠ w := (mem_erase.mp hw').1
    have hw'C : w' ∉ C := by
      have h := (mem_sdiff.mp (mem_erase.mp hw').2).2; simpa using h
    obtain ⟨hnext, hprev⟩ := hW2c w' hw'C hw'ne
    constructor
    · rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have haS := (mem_filter.mp ha).1
      have hbS := (mem_filter.mp hb).1
      exact hnext a b hab (mem_filter.mp (mem_filter.mp haS).1).2
        (mem_filter.mp (mem_filter.mp hbS).1).2 ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
    · rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have haS := (mem_filter.mp ha).1
      have hbS := (mem_filter.mp hb).1
      have hne_nx : nextX C X a ≠ nextX C X b := fun e =>
        hab (nextX_injOn hXsub hX2 (mem_filter.mp haS).1 (mem_filter.mp hbS).1 e)
      have haR : G.Adj w' (C[cycPrev C.length (nextX C X a).val]'(cycPrev_lt (by omega))) := by
        rw [← hsegR_prev a haS]; exact (mem_filter.mp ha).2
      have hbR : G.Adj w' (C[cycPrev C.length (nextX C X b).val]'(cycPrev_lt (by omega))) := by
        rw [← hsegR_prev b hbS]; exact (mem_filter.mp hb).2
      exact hprev (nextX C X a) (nextX C X b) hne_nx
        (arcLen_spec hXsub hX2 a).2.2.1 (arcLen_spec hXsub hX2 b).2.2.1 ⟨haR, hbR⟩
  refine ⟨hper, fun w' hw' => ?_⟩
  let LS := IX_S.image (segL C)
  let RS := IX_S.image (segR C X)
  have hL_inj : Set.InjOn (segL C) (IX_S : Set (Fin C.length)) := fun a _ b _ h =>
    Fin.ext (cycNext_inj (by omega) a.isLt b.isLt ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  have hR_inj : Set.InjOn (segR C X) (IX_S : Set (Fin C.length)) := by
    intro a ha b hb heq
    by_contra hne
    have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
      (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hne
    exact Finset.disjoint_left.mp hd (hends a ha).2.1 (heq ▸ (hends b hb).2.1)
  have hLR_disj : Disjoint LS RS := by
    rw [Finset.disjoint_left]
    intro z hL hR
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hL
    obtain ⟨b, hb, heq⟩ := mem_image.mp hR
    by_cases hab : a = b
    · subst hab; exact (hends a ha).2.2.1 heq.symm
    · have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hab
      exact Finset.disjoint_left.mp hd (hends a ha).1 (heq ▸ (hends b hb).2.1)
  have hLR_sub : LS ∪ RS ⊆ S := union_subset
    (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩)
    (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).2.1⟩)
  have hLR_card : (LS ∪ RS).card = 2 * IX_S.card := by
    rw [card_union_of_disjoint hLR_disj, card_image_of_injOn hL_inj, card_image_of_injOn hR_inj]; omega
  have hsub_nb : G.neighborFinset w' ∩ S ⊆
      (G.neighborFinset w' ∩ LS) ∪ (G.neighborFinset w' ∩ RS) ∪ (S \ (LS ∪ RS)) := by
    intro z hz
    have h1 := (mem_inter.mp hz).1
    have h2 := (mem_inter.mp hz).2
    by_cases hzL : z ∈ LS
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1, hzL⟩))
    · by_cases hzR : z ∈ RS
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h1, hzR⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h2, by simp [hzL, hzR]⟩)
  have hL_le : (G.neighborFinset w' ∩ LS).card ≤ 1 := by
    have hsub : G.neighborFinset w' ∩ LS ⊆ (IX_S.filter (fun i => G.Adj w' (segL C i))).image (segL C) := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_inter.mp hz).2
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, (G.mem_neighborFinset w' _).mp (mem_inter.mp hz).1⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (hper w' hw').1)
  have hR_le : (G.neighborFinset w' ∩ RS).card ≤ 1 := by
    have hsub : G.neighborFinset w' ∩ RS ⊆ (IX_S.filter (fun i => G.Adj w' (segR C X i))).image (segR C X) := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_inter.mp hz).2
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, (G.mem_neighborFinset w' _).mp (mem_inter.mp hz).1⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (hper w' hw').2)
  have hc := card_le_card hsub_nb
  have hu1 := card_union_le ((G.neighborFinset w' ∩ LS) ∪ (G.neighborFinset w' ∩ RS)) (S \ (LS ∪ RS))
  have hu2 := card_union_le (G.neighborFinset w' ∩ LS) (G.neighborFinset w' ∩ RS)
  rw [card_sdiff_of_subset hLR_sub, hLR_card] at hu1
  change (G.neighborFinset w' ∩ S).card ≤ 2 + (S.card - 2 * IX_S.card)
  omega

private lemma r2_zero_arith_3k1 (K k q r s t : ℕ)
    (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k)
    (ht : 2 ≤ t) (hs : 3 * r ≤ s) (hn : k + q + s + t ≤ 3 * K + 1)
    (hDS : 2 * (q + 1) * r ≤ r * K + (k - K) + 2 * (q + 1) * (k - K))
    (hMantel : 2 * K * s ≤ 2 * r * K + 2 * (k - K) + s * s + (t - 1) * (s + r)) :
    False := by
  set d : ℤ := (k : ℤ) - (K : ℤ)
  set B : ℤ := (s : ℤ) - 3 * (r : ℤ)
  set t' : ℤ := (t : ℤ) - 1
  set A : ℤ := (K : ℤ) - 2 * (r : ℤ) - 2 * d - t'
  have hd0 : 0 ≤ d := by omega
  have hB0 : 0 ≤ B := by omega
  have ht'1 : 1 ≤ t' := by omega
  have hBA : B ≤ A := by omega
  have hA0 : 0 ≤ A := le_trans hB0 hBA
  have hqZ : (q : ℤ) = (r : ℤ) + 3 * d + A + t' := by omega
  have hKZ : (K : ℤ) = 2 * (r : ℤ) + 2 * d + A + t' := by omega
  have hsZ : (s : ℤ) = 3 * (r : ℤ) + B := by omega
  have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤
      (r : ℤ) * (K : ℤ) + d + 2 * ((q : ℤ) + 1) * d := by
    have h2 : (2 * (q + 1) * r : ℤ) ≤ (r * K + (k - K) + 2 * (q + 1) * (k - K) : ℤ) := by
      exact_mod_cast hDS
    have hsub : ((k - K : ℕ) : ℤ) = d := by omega
    simpa [hsub] using h2
  have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d + (s : ℤ) * (s : ℤ) + t' * ((s : ℤ) + (r : ℤ)) := by
    have h3 : ((2 * K * s : ℕ) : ℤ) ≤
        ((2 * r * K + 2 * (k - K) + s * s + (t - 1) * (s + r) : ℕ) : ℤ) := by exact_mod_cast hMantel
    push_cast at h3
    have hsub1 : ((k - K : ℕ) : ℤ) = d := by omega
    have hsub2 : ((t - 1 : ℕ) : ℤ) = t' := by omega
    rw [hsub1, hsub2] at h3
    exact h3
  have hid1 : 2 * ((q : ℤ) + 1) * (r : ℤ) - ((r : ℤ) * (K : ℤ) + d + 2 * ((q : ℤ) + 1) * d) =
      ((r : ℤ) - 2 * d) * (A + t') + 2 * d * (r : ℤ) + 2 * (r : ℤ) - (6 * d * d + 3 * d) := by
    rw [hqZ, hKZ]; ring
  have h1 : ((r : ℤ) - 2 * d) * (A + t') + 2 * d * (r : ℤ) + 2 * (r : ℤ) ≤
      6 * d * d + 3 * d := by linarith
  have hd1 : 1 ≤ d := by
    by_contra! hdle
    have hd0' : d = 0 := by omega
    rw [hd0'] at h1
    have : 0 < (r : ℤ) * (A + t') := mul_pos (by linarith) (by linarith)
    linarith
  have hr_lt : (r : ℤ) < 3 * d := by
    by_contra! hrge
    have hmul1 : d * (1 : ℤ) ≤ ((r : ℤ) - 2 * d) * (A + t') :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hmul2 : 2 * d * (3 * d) ≤ 2 * d * (r : ℤ) :=
      mul_le_mul_of_nonneg_left hrge (by linarith)
    linarith
  have hid2 : (2 * (r : ℤ) * (K : ℤ) + 2 * d + (s : ℤ) * (s : ℤ) + t' * ((s : ℤ) + (r : ℤ))) -
      2 * (K : ℤ) * (s : ℤ) =
      ((r : ℤ) * (r : ℤ) + 2 * d) - 8 * d * (r : ℤ) -
      2 * (r : ℤ) * (2 * A - B) - B * (2 * A - B) - 4 * d * B - t' * B := by
    rw [hKZ, hsZ]; ring
  have h2AB : 0 ≤ 2 * A - B := by linarith
  have hmul1 : 0 ≤ (r : ℤ) * (2 * A - B) := mul_nonneg (by linarith) h2AB
  have hmul2 : 0 ≤ B * (2 * A - B) := mul_nonneg hB0 h2AB
  have hmul3 : 0 ≤ d * B := mul_nonneg hd0 hB0
  have hmul4 : 0 ≤ t' * B := mul_nonneg (by linarith) hB0
  have h3 : 8 * d * (r : ℤ) ≤ (r : ℤ) * (r : ℤ) + 2 * d := by linarith
  have hsq : (r : ℤ) * (r : ℤ) ≤ (r : ℤ) * (3 * d) :=
    mul_le_mul_of_nonneg_left (le_of_lt hr_lt) (by linarith)
  have h2d : 2 * d ≤ (r : ℤ) * d := mul_le_mul_of_nonneg_right hrZ hd0
  have hpos : 0 < d * (r : ℤ) := mul_pos (by linarith) (by linarith)
  linarith

private theorem exists_size2_segment_3k1 [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (hn : Fintype.card V ≤ 3 * vertexConnectivity G + 1)
    (C : List V) (hC : IsSimpleCycle G C) (w : V) (hw : w ∉ C)
    (ht2 : 2 ≤ (univ \ C.toFinset).card)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)) :
    ∃ i : Fin C.length, C[i.val]'i.isLt ∈ X ∧ segLen C X i = 2 := by
  classical
  let K := vertexConnectivity G
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hX2 : 2 ≤ X.card := by omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W := univ \ C.toFinset
  let W' := W.erase w
  obtain ⟨_, _, hIX_sum, hS_eq, hS_card, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_card
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS =>
    (mem_sdiff.mp hS).2 (mem_union_left Y hx)
  have hdisjYS : Disjoint Y S := Finset.disjoint_left.mpr fun y hy hS =>
    (mem_sdiff.mp hS).2 (mem_union_right X hy)
  have hwS : w ∉ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)
  have hr2 : 2 ≤ IX_S.card := by
    have hq2 := two_le_seg_count_of_one_tough htough X Y S w (Finset.card_pos.mp (by omega))
      hdisjXY hdisjXS hdisjYS hwX hwY hwS hNsub (fun hlt => by
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < IX_S.card)
        exact ⟨segL C j, hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hj, (hends j hj).1⟩⟩) (by omega)
    omega
  have hcard_all : X.card + Y.card + S.card + W.card = Fintype.card V := by
    have h1 : S.card + (X ∪ Y).card = C.toFinset.card :=
      card_sdiff_add_card_eq_card (union_subset hXsub hYsub)
    have h2 : W.card + C.toFinset.card = (univ : Finset V).card :=
      card_sdiff_add_card_eq_card (subset_univ C.toFinset)
    rw [card_union_of_disjoint hdisjXY] at h1
    rw [card_univ] at h2
    omega
  have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simpa using hw⟩
  have hW'_card : W'.card = W.card - 1 := card_erase_of_mem hwW
  let eXS := ∑ u ∈ S, (G.neighborFinset u ∩ X).card
  have heXS_ub : eXS ≤ IX_S.card * K + (X.card - K) := by
    have h := eXS_add_eXW_le htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
    change eXS + (∑ w' ∈ W', (G.neighborFinset w' ∩ X).card) ≤ IX_S.card * K + (X.card - K) at h
    omega
  have hDS_raw := double_star_eXS_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
  change 2 * (Y.card + 1) * IX_S.card ≤ eXS + 2 * (Y.card + 1) * (X.card - K) at hDS_raw
  have hDS : 2 * (Y.card + 1) * IX_S.card ≤
      IX_S.card * K + (X.card - K) + 2 * (Y.card + 1) * (X.card - K) := by omega
  -- Mantel + External bound on S
  have hExt : 2 * ∑ w' ∈ W', (G.neighborFinset w' ∩ S).card ≤ W'.card * (S.card + IX_S.card) := by
    have hper : ∀ w' ∈ W', 2 * (G.neighborFinset w' ∩ S).card ≤ S.card + IX_S.card := by
      intro w' _
      have hdisj_arcs : (IX_S : Set (Fin C.length)).PairwiseDisjoint (fun i => G.neighborFinset w' ∩ openArc C X i) := by
        intro a ha b hb hab
        exact (openArc_disjoint_openArc hC.2.1 hXsub hX2
          (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
          (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hab).mono inter_subset_right inter_subset_right
      have hbi : G.neighborFinset w' ∩ S = IX_S.biUnion (fun i => G.neighborFinset w' ∩ openArc C X i) := by
        rw [hS_eq, inter_biUnion]
      rw [hbi, card_biUnion hdisj_arcs, mul_sum, hS_card]
      calc ∑ i ∈ IX_S, 2 * (G.neighborFinset w' ∩ openArc C X i).card
          ≤ ∑ i ∈ IX_S, (segLen C X i + 1) := sum_le_sum fun i hi => by
            let L := segLen C X i
            let f : Fin L → V := fun s => C[(i.val + s.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega))
            let A : Finset (Fin L) := univ.filter (fun s => f s ∈ G.neighborFinset w')
            have hcardA : (G.neighborFinset w' ∩ openArc C X i).card ≤ A.card := by
              have hsub : G.neighborFinset w' ∩ openArc C X i ⊆ A.image f := by
                intro z hz
                obtain ⟨s, hs, rfl⟩ := mem_image.mp (mem_inter.mp hz).2
                have hs' := mem_Icc.mp hs
                refine mem_image.mpr ⟨⟨s - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
                · have : i.val + (s - 1) + 1 = i.val + s := by omega
                  simpa [f, this] using (mem_inter.mp hz).1
                · have : i.val + (s - 1) + 1 = i.val + s := by omega
                  simp [f, this]
              exact (card_le_card hsub).trans card_image_le
            have hno : ∀ a b : Fin L, a.val + 1 = b.val → ¬ (a ∈ A ∧ b ∈ A) := by
              intro a b hab ⟨ha, hb⟩
              have hadj1 : G.Adj w' (f a) := (G.mem_neighborFinset w' _).mp (mem_filter.mp ha).2
              have hadj2 : G.Adj w' (f b) := (G.mem_neighborFinset w' _).mp (mem_filter.mp hb).2
              have hadj_ab : G.Adj (f a) (f b) := by
                have hstep := isSimpleCycle_adj_mod hC ((i.val + a.val + 1) % C.length)
                have hmod0 : (i.val + a.val + 1) % C.length % C.length = (i.val + a.val + 1) % C.length :=
                  Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))
                have hmod : ((i.val + a.val + 1) % C.length + 1) % C.length = (i.val + b.val + 1) % C.length := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
                simpa [f, hmod0, hmod] using hstep
              exact isIndepSet_neighborSet_of_triangleFree G htri w' hadj1 hadj2 hadj_ab.ne hadj_ab
            have hsharp := no_consec_card_le_sharp L A hno
            have : L % 2 ≤ 1 := by omega
            omega
        _ = (∑ i ∈ IX_S, segLen C X i) + IX_S.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    rw [mul_sum]
    calc ∑ w' ∈ W', 2 * (G.neighborFinset w' ∩ S).card
        ≤ ∑ _w' ∈ W', (S.card + IX_S.card) := sum_le_sum hper
      _ = W'.card * (S.card + IX_S.card) := by rw [sum_const, smul_eq_mul]
  have hS_deg_split : K * S.card ≤ eXS + ∑ u ∈ S, (G.neighborFinset u ∩ S).card +
      ∑ w' ∈ W', (G.neighborFinset w' ∩ S).card := by
    have hswapW : ∑ w' ∈ W', (G.neighborFinset w' ∩ S).card =
        ∑ u ∈ S, (G.neighborFinset u ∩ W').card := by
      have h1 : ∀ w' ∈ W', (G.neighborFinset w' ∩ S).card = ∑ u ∈ S, if G.Adj w' u then 1 else 0 := by
        intro w' _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ u ∈ S, (G.neighborFinset u ∩ W').card = ∑ w' ∈ W', if G.Adj w' u then 1 else 0 := by
        intro u _; rw [← card_filter]; congr 1; ext w'; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun u hu => (h2 u hu).symm]
    rw [hswapW]
    dsimp only [eXS]
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc K * S.card = ∑ _u ∈ S, K := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S, (G.neighborFinset u).card := sum_le_sum fun u _ => connectivity_le_neighbor_card u
      _ ≤ ∑ u ∈ S, ((G.neighborFinset u ∩ X).card + (G.neighborFinset u ∩ S).card +
            (G.neighborFinset u ∩ W').card) := sum_le_sum fun u hu => by
          have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S) ∪
              (G.neighborFinset u ∩ W') := by
            intro z hz
            have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
            by_cases hzC : z ∈ C.toFinset
            · by_cases hzX : z ∈ X
              · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩))
              · by_cases hzY : z ∈ Y
                · exact (Finset.disjoint_left.mp hdisjXS
                    (hNsub z (mem_insert_of_mem hzY) ((G.mem_neighborFinset z u).mpr huz.symm)) hu).elim
                · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz,
                    mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩⟩))
            · have hzw : z ≠ w := fun e => Finset.disjoint_left.mp hdisjXS
                (hNsub w (mem_insert_self w Y) ((G.mem_neighborFinset w u).mpr (e ▸ huz.symm))) hu
              exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_erase.mpr ⟨hzw, mem_sdiff.mpr ⟨mem_univ z, hzC⟩⟩⟩)
          have h1 := card_le_card hsub
          have h2 := card_union_le ((G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S)) (G.neighborFinset u ∩ W')
          have h3 := card_union_le (G.neighborFinset u ∩ X) (G.neighborFinset u ∩ S)
          omega
  have hMantel_raw := mantel_triangleFree htri S
  have hMantel : 2 * K * S.card ≤ 2 * IX_S.card * K + 2 * (X.card - K) + S.card * S.card +
      (W.card - 1) * (S.card + IX_S.card) := by
    rw [← hW'_card]
    have hm1 : 2 * (K * S.card) = 2 * K * S.card := by ring
    have hm2 : 2 * (IX_S.card * K) = 2 * IX_S.card * K := by ring
    linarith
  by_contra! hall
  have h3r : 3 * IX_S.card ≤ S.card := by
    rw [hS_card]
    calc 3 * IX_S.card = ∑ _i ∈ IX_S, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ IX_S, segLen C X i := sum_le_sum fun i hi => by
          have h2 : 2 ≤ segLen C X i := (mem_filter.mp hi).2
          have hne2 : segLen C X i ≠ 2 := hall i (mem_filter.mp (mem_filter.mp hi).1).2
          omega
  exact r2_zero_arith_3k1 K X.card Y.card IX_S.card S.card W.card
    hK_le_X hr2 hIX_sum ht2 h3r (by omega) hDS hMantel

/- ### General size-2 segment balance (works for any `|V|`, no `3 * κ` cap!) -/

private lemma size2_seg_balance [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C) (w : V) (hw : w ∉ C)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (_hwX : w ∉ X) (_hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW3 : ∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
      C[i1.val]'i1.isLt ∈ X →
      C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ X →
      (∀ s, 1 ≤ s → s ≤ len →
        C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X) →
      C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
      ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))))
    (i0 : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hi0_len : segLen C X i0 = 2) :
    let K := vertexConnectivity G
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let W' := (univ \ C.toFinset).erase w
    let a0 := segL C i0
    let b0 := segR C X i0
    Disjoint (G.neighborFinset a0) (G.neighborFinset b0) ∧
    (G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card ≤ X.card ∧
    (G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card ≤ W'.card ∧
    (∀ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) ≤
        segLen C X j + segLen C X j % 2 ∧
      (2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) =
          segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
        (G.Adj a0 (segL C j) ∨ G.Adj b0 (segL C j)) ∧
        (G.Adj a0 (segR C X j) ∨ G.Adj b0 (segR C X j)))) ∧
    4 * K ≤ 2 * ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card) +
      2 * ((G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card) + 4 +
      ∑ j ∈ IX_S.erase i0,
        2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) ∧
    2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) =
      2 * (Fintype.card V - X.card) := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let K := vertexConnectivity G
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hX2 : 2 ≤ X.card := by omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W := univ \ C.toFinset
  let W' := W.erase w
  let a0 := segL C i0
  let b0 := segR C X i0
  obtain ⟨_, _, hIX_sum, hS_eq, hS_card, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_card
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hi0S : i0 ∈ IX_S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i0, hi0X⟩, by omega⟩
  have ha0b0 : G.Adj a0 b0 := by
    have hstep := isSimpleCycle_adj_mod hC (cycNext C.length i0.val)
    have h1 : cycNext C.length i0.val % C.length = cycNext C.length i0.val :=
      Nat.mod_eq_of_lt (cycNext_lt (by omega))
    have h2 : (cycNext C.length i0.val + 1) % C.length = (i0.val + segLen C X i0) % C.length := by
      rw [hi0_len]; unfold cycNext; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [a0, b0, segL, segR, h1, h2] using hstep
  have hdisj_ab : Disjoint (G.neighborFinset a0) (G.neighborFinset b0) := by
    rw [Finset.disjoint_left]
    intro z hza hzb
    exact isIndepSet_neighborSet_of_triangleFree G htri a0 ha0b0
      ((G.mem_neighborFinset a0 z).mp hza)
      ((G.mem_neighborFinset b0 z).mp hzb).ne ((G.mem_neighborFinset b0 z).mp hzb)
  have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS =>
    (mem_sdiff.mp hS).2 (mem_union_left Y hx)
  have ha0S : a0 ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨i0, hi0S, (hends i0 hi0S).1⟩
  have hb0S : b0 ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨i0, hi0S, (hends i0 hi0S).2.1⟩
  have hopen_i0 : openArc C X i0 = {a0, b0} := by
    ext z
    simp only [openArc, hi0_len, mem_image, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      have hcase : s = 1 ∨ s = 2 := by omega
      rcases hcase with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp [b0, segR, hi0_len])
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨2, ⟨by omega, le_rfl⟩, by simp [b0, segR, hi0_len]⟩
  have hdisj_ab_Y : ∀ z ∈ insert w Y, z ∉ G.neighborFinset a0 ∧ z ∉ G.neighborFinset b0 := by
    intro z hz
    constructor <;> intro h
    · exact Finset.disjoint_left.mp hdisjXS
        (hNsub z hz ((G.mem_neighborFinset z a0).mpr ((G.mem_neighborFinset a0 z).mp h).symm)) ha0S
    · exact Finset.disjoint_left.mp hdisjXS
        (hNsub z hz ((G.mem_neighborFinset z b0).mpr ((G.mem_neighborFinset b0 z).mp h).symm)) hb0S
  have hno_consec_j : ∀ j ∈ IX_S.erase i0,
      ∀ a b : Fin (segLen C X j), a.val + 1 = b.val →
        ¬ (C[(j.val + a.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
            G.neighborFinset a0 ∪ G.neighborFinset b0 ∧
           C[(j.val + b.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
            G.neighborFinset a0 ∪ G.neighborFinset b0) := by
    intro j hj a b hab ⟨hfa, hfb⟩
    have hjne : j ≠ i0 := (mem_erase.mp hj).1
    have hjS : j ∈ IX_S := (mem_erase.mp hj).2
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    let fa := C[(j.val + a.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    let fb := C[(j.val + b.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    have hadj_ab : G.Adj fa fb := by
      have hstep := isSimpleCycle_adj_mod hC ((j.val + a.val + 1) % C.length)
      have h1 : (j.val + a.val + 1) % C.length % C.length = (j.val + a.val + 1) % C.length :=
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      have h2 : ((j.val + a.val + 1) % C.length + 1) % C.length = (j.val + b.val + 1) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      simpa [fa, fb, h1, h2] using hstep
    have hW3_prep : ∀ (m : ℕ), m = ((j.val + a.val + 1) % C.length + C.length - i0.val) % C.length →
        2 + 1 < m ∧ m + 1 < C.length ∧
        (i0.val + m) % C.length = (j.val + a.val + 1) % C.length ∧
        (i0.val + m + 1) % C.length = (j.val + b.val + 1) % C.length ∧
        C[(i0.val + m) % C.length]'(Nat.mod_lt _ (by omega)) ∉ X ∪ Y ∧
        C[(i0.val + m + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∉ X ∪ Y := by
      intro m hm
      have hmlt : m < C.length := hm ▸ Nat.mod_lt _ (by omega)
      have him : (i0.val + m) % C.length = (j.val + a.val + 1) % C.length :=
        hm ▸ cycSub_add i0.isLt (Nat.mod_lt _ (by omega))
      have him1 : (i0.val + m + 1) % C.length = (j.val + b.val + 1) % C.length := by
        have h1 := cycAdd_succ (Nat.mod_lt _ (by omega)) him
        have h2 : i0.val + m + 1 = i0.val + (m + 1) := by omega
        rw [h2, h1]; unfold cycNext
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have hfa_open : fa ∈ openArc C X j :=
        mem_image.mpr ⟨a.val + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [fa, Nat.add_assoc]⟩
      have hfb_open : fb ∈ openArc C X j :=
        mem_image.mpr ⟨b.val + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [fb, Nat.add_assoc]⟩
      have hfa_S : fa ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, hfa_open⟩
      have hfb_S : fb ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, hfb_open⟩
      obtain ⟨_, _, hnextX, _⟩ := arcLen_spec hXsub hX2 i0
      have harc3 : arcLen C X i0 = 3 := by unfold segLen at hi0_len; omega
      have h3m : 2 + 1 < m := by
        by_contra! hle
        have hdisj_ij := openArc_disjoint_openArc hC.2.1 hXsub hX2 hi0X hjX hjne.symm
        have hcase : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hcase with h0 | h1 | h2 | h3
        · rw [h0, add_zero, Nat.mod_eq_of_lt i0.isLt] at him
          exact (mem_sdiff.mp hfa_S).2 (mem_union_left Y (by simpa [fa, ← him] using hi0X))
        · exact Finset.disjoint_left.mp hdisj_ij
            (mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩) (by simpa [fa, ← him, h1] using hfa_open)
        · exact Finset.disjoint_left.mp hdisj_ij
            (mem_image.mpr ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩) (by simpa [fa, ← him, h2] using hfa_open)
        · rw [h3] at him
          exact (mem_sdiff.mp hfa_S).2 (mem_union_left Y (by simpa [fa, ← him, ← harc3] using hnextX))
      have hmc : m + 1 < C.length := by
        by_contra! hge
        have hm_last : m = C.length - 1 := by omega
        have h0 : (i0.val + m + 1) % C.length = i0.val := by
          have : i0.val + m + 1 = i0.val + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
        rw [h0] at him1
        exact (mem_sdiff.mp hfb_S).2 (mem_union_left Y (by simpa [fb, ← him1] using hi0X))
      exact ⟨h3m, hmc, him, him1, by simpa [fa, him] using (mem_sdiff.mp hfa_S).2,
        by simpa [fb, him1] using (mem_sdiff.mp hfb_S).2⟩
    rcases mem_union.mp hfa with ha1 | ha2 <;> rcases mem_union.mp hfb with hb1 | hb2
    · exact isIndepSet_neighborSet_of_triangleFree G htri a0
        ((G.mem_neighborFinset a0 _).mp ha1) ((G.mem_neighborFinset a0 _).mp hb1) hadj_ab.ne hadj_ab
    · let m := ((j.val + a.val + 1) % C.length + C.length - i0.val) % C.length
      obtain ⟨h3m, hmc, him, him1, hm_not, hm1_not⟩ := hW3_prep m rfl
      obtain ⟨_, _, hnextX, hmin_i0⟩ := arcLen_spec hXsub hX2 i0
      have harc3 : arcLen C X i0 = 3 := by unfold segLen at hi0_len; omega
      have hW3' := hW3 i0 2 m le_rfl h3m hmc hi0X (by simpa [harc3] using hnextX)
        (fun s hs1 hs2 => hmin_i0 s hs1 (by omega)) hm_not hm1_not
      exact hW3'.1 ⟨by simpa [a0, segL, cycNext, him] using (G.mem_neighborFinset a0 _).mp ha1,
        by simpa [b0, segR, hi0_len, him1] using (G.mem_neighborFinset b0 _).mp hb2⟩
    · let m := ((j.val + a.val + 1) % C.length + C.length - i0.val) % C.length
      obtain ⟨h3m, hmc, him, him1, hm_not, hm1_not⟩ := hW3_prep m rfl
      obtain ⟨_, _, hnextX, hmin_i0⟩ := arcLen_spec hXsub hX2 i0
      have harc3 : arcLen C X i0 = 3 := by unfold segLen at hi0_len; omega
      have hW3' := hW3 i0 2 m le_rfl h3m hmc hi0X (by simpa [harc3] using hnextX)
        (fun s hs1 hs2 => hmin_i0 s hs1 (by omega)) hm_not hm1_not
      exact hW3'.2 ⟨by simpa [b0, segR, hi0_len, him] using (G.mem_neighborFinset b0 _).mp ha2,
        by simpa [a0, segL, cycNext, him1] using (G.mem_neighborFinset a0 _).mp hb1⟩
    · exact isIndepSet_neighborSet_of_triangleFree G htri b0
        ((G.mem_neighborFinset b0 _).mp ha2) ((G.mem_neighborFinset b0 _).mp hb2) hadj_ab.ne hadj_ab
  have hper_j : ∀ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) ≤
        segLen C X j + segLen C X j % 2 := by
    intro j hj
    let L := segLen C X j
    let f : Fin L → V := fun s => C[(j.val + s.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    let A : Finset (Fin L) := univ.filter (fun s => f s ∈ G.neighborFinset a0 ∪ G.neighborFinset b0)
    have hcard_le : (G.neighborFinset a0 ∩ openArc C X j).card +
        (G.neighborFinset b0 ∩ openArc C X j).card ≤ A.card := by
      have hd : Disjoint (G.neighborFinset a0 ∩ openArc C X j) (G.neighborFinset b0 ∩ openArc C X j) :=
        hdisj_ab.mono inter_subset_left inter_subset_left
      rw [← card_union_of_disjoint hd]
      have hsub : (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) ⊆ A.image f := by
        intro z hz
        have hopen : z ∈ openArc C X j := by
          rcases mem_union.mp hz with h | h <;> exact (mem_inter.mp h).2
        have hnb : z ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
          rcases mem_union.mp hz with h | h
          · exact mem_union_left _ (mem_inter.mp h).1
          · exact mem_union_right _ (mem_inter.mp h).1
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hopen
        have hs' := mem_Icc.mp hs
        refine mem_image.mpr ⟨⟨s - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · have : j.val + (s - 1) + 1 = j.val + s := by omega
          simpa [f, this] using hnb
        · have : j.val + (s - 1) + 1 = j.val + s := by omega
          simp [f, this]
      exact (card_le_card hsub).trans card_image_le
    have hsharp := no_consec_card_le_sharp L A (fun a b hab ⟨ha, hb⟩ =>
      hno_consec_j j hj a b hab ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
    omega
  have hdeg_split : ∀ u ∈ ({a0, b0} : Finset V),
      (G.neighborFinset u).card =
        (G.neighborFinset u ∩ X).card + (G.neighborFinset u ∩ W').card +
        (G.neighborFinset u ∩ openArc C X i0).card +
        ∑ j ∈ IX_S.erase i0, (G.neighborFinset u ∩ openArc C X j).card := by
    intro u hu
    have hu_notY : ∀ z ∈ insert w Y, z ∉ G.neighborFinset u := by
      rcases mem_insert.mp hu with rfl | hu2
      · exact fun z hz => (hdisj_ab_Y z hz).1
      · rw [mem_singleton.mp hu2]; exact fun z hz => (hdisj_ab_Y z hz).2
    have hdisj_arcs : (IX_S.erase i0 : Set (Fin C.length)).PairwiseDisjoint
        (fun j => G.neighborFinset u ∩ openArc C X j) := by
      intro a ha b hb hab
      exact (openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp (mem_erase.mp (mem_coe.mp ha)).2).1).2
        (mem_filter.mp (mem_filter.mp (mem_erase.mp (mem_coe.mp hb)).2).1).2 hab).mono
        inter_subset_right inter_subset_right
    let Srest := (IX_S.erase i0).biUnion (openArc C X)
    have hrest_card : (G.neighborFinset u ∩ Srest).card =
        ∑ j ∈ IX_S.erase i0, (G.neighborFinset u ∩ openArc C X j).card := by
      have : G.neighborFinset u ∩ Srest =
          (IX_S.erase i0).biUnion (fun j => G.neighborFinset u ∩ openArc C X j) := inter_biUnion _ _ _
      rw [this, card_biUnion hdisj_arcs]
    rw [← hrest_card]
    have hU : G.neighborFinset u =
        (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ W') ∪
        (G.neighborFinset u ∩ openArc C X i0) ∪ (G.neighborFinset u ∩ Srest) := by
      ext z
      simp only [mem_union, mem_inter]
      constructor
      · intro hz
        by_cases hzC : z ∈ C.toFinset
        · by_cases hzX : z ∈ X
          · exact Or.inl (Or.inl (Or.inl ⟨hz, hzX⟩))
          · by_cases hzY : z ∈ Y
            · exact (hu_notY z (mem_insert_of_mem hzY) hz).elim
            · have hzS : z ∈ S := mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩
              rw [hS_eq] at hzS
              obtain ⟨j, hjS, hzj⟩ := mem_biUnion.mp hzS
              by_cases hji : j = i0
              · subst hji; exact Or.inl (Or.inr ⟨hz, hzj⟩)
              · exact Or.inr ⟨hz, mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hji, hjS⟩, hzj⟩⟩
        · have hzw : z ≠ w := fun e => hu_notY w (mem_insert_self w Y) (e ▸ hz)
          exact Or.inl (Or.inl (Or.inr ⟨hz, mem_erase.mpr ⟨hzw, mem_sdiff.mpr ⟨mem_univ z, hzC⟩⟩⟩))
      · rintro (((h | h) | h) | h) <;> exact h.1
    have hd1 : Disjoint (G.neighborFinset u ∩ X) (G.neighborFinset u ∩ W') :=
      (Finset.disjoint_left.mpr fun z hzX hzW =>
        (mem_sdiff.mp (mem_erase.mp hzW).2).2 (hXsub hzX)).mono inter_subset_right inter_subset_right
    have hd2 : Disjoint ((G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ W'))
        (G.neighborFinset u ∩ openArc C X i0) := by
      rw [Finset.disjoint_union_left]
      exact ⟨(openArc_disjoint_X hXsub hX2 i0).symm.mono inter_subset_right inter_subset_right,
        (Finset.disjoint_left.mpr fun z hzW hzO =>
          (mem_sdiff.mp (mem_erase.mp hzW).2).2 (mem_sdiff.mp (hS_eq.symm ▸ mem_biUnion.mpr ⟨i0, hi0S, hzO⟩)).1).mono
          inter_subset_right inter_subset_right⟩
    have hd3 : Disjoint ((G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ W') ∪
        (G.neighborFinset u ∩ openArc C X i0)) (G.neighborFinset u ∩ Srest) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact (Finset.disjoint_left.mpr fun z hzX hzR => by
          obtain ⟨j, _, hzj⟩ := mem_biUnion.mp hzR
          exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 j) hzj hzX).mono
          inter_subset_right inter_subset_right
      · exact (Finset.disjoint_left.mpr fun z hzW hzR => by
          obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hzR
          exact (mem_sdiff.mp (mem_erase.mp hzW).2).2
            (mem_sdiff.mp (hS_eq.symm ▸ mem_biUnion.mpr ⟨j, (mem_erase.mp hj).2, hzj⟩)).1).mono
          inter_subset_right inter_subset_right
      · exact (Finset.disjoint_left.mpr fun z hzO hzR => by
          obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hzR
          have hjne : j ≠ i0 := (mem_erase.mp hj).1
          have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_erase.mp hj).2).1).2
          exact Finset.disjoint_left.mp (openArc_disjoint_openArc hC.2.1 hXsub hX2 hi0X hjX hjne.symm) hzO hzj).mono
          inter_subset_right inter_subset_right
    conv_lhs => rw [hU]
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hi0_nb_a : (G.neighborFinset a0 ∩ openArc C X i0).card = 1 := by
    have heq : G.neighborFinset a0 ∩ openArc C X i0 = {b0} := by
      ext z; rw [hopen_i0]; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, rfl | rfl⟩; exact (h1.ne rfl).elim; rfl
      · rintro rfl; exact ⟨ha0b0, Or.inr rfl⟩
    rw [heq, card_singleton]
  have hi0_nb_b : (G.neighborFinset b0 ∩ openArc C X i0).card = 1 := by
    have heq : G.neighborFinset b0 ∩ openArc C X i0 = {a0} := by
      ext z; rw [hopen_i0]; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, rfl | rfl⟩; rfl; exact (h1.ne rfl).elim
      · rintro rfl; exact ⟨ha0b0.symm, Or.inl rfl⟩
    rw [heq, card_singleton]
  have hX_le : (G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card ≤ X.card := by
    rw [← card_union_of_disjoint (hdisj_ab.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hW'_le : (G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card ≤ W'.card := by
    rw [← card_union_of_disjoint (hdisj_ab.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hsum_2L : ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) + 2 * (IX_S.card - 1) =
      2 * (S.card - 2) := by
    have h1 : ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) + 2) =
        ∑ j ∈ IX_S.erase i0, (2 * segLen C X j) :=
      sum_congr rfl fun j hj => by
        have h2 : 2 ≤ segLen C X j := (mem_filter.mp (mem_erase.mp hj).2).2; omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem hi0S] at h1
    have h2 : ∑ j ∈ IX_S.erase i0, (2 * segLen C X j) = 2 * ∑ j ∈ IX_S.erase i0, segLen C X j := by
      rw [mul_sum]
    have h3 : (∑ j ∈ IX_S.erase i0, segLen C X j) + segLen C X i0 = S.card := by
      rw [hS_card, add_comm]; exact add_sum_erase _ _ hi0S
    rw [hi0_len] at h3
    omega
  have hcard_all : X.card + Y.card + S.card + W.card = Fintype.card V := by
    have h1 : S.card + (X ∪ Y).card = C.toFinset.card :=
      card_sdiff_add_card_eq_card (union_subset hXsub hYsub)
    have h2 : W.card + C.toFinset.card = (univ : Finset V).card :=
      card_sdiff_add_card_eq_card (subset_univ C.toFinset)
    rw [card_union_of_disjoint hdisjXY] at h1
    rw [card_univ] at h2
    omega
  have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simpa using hw⟩
  have hW'_card : W'.card + 1 = W.card := by
    have h1 : W'.card = W.card - 1 := card_erase_of_mem hwW
    have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨w, hwW⟩
    omega
  have hda : K ≤ (G.neighborFinset a0).card := connectivity_le_neighbor_card a0
  have hdb : K ≤ (G.neighborFinset b0).card := connectivity_le_neighbor_card b0
  have hsplit_a := hdeg_split a0 (mem_insert_self a0 {b0})
  have hsplit_b := hdeg_split b0 (mem_insert_of_mem (mem_singleton_self b0))
  rw [hi0_nb_a] at hsplit_a
  rw [hi0_nb_b] at hsplit_b
  have hsum_ab_rest : 2 * ((∑ j ∈ IX_S.erase i0, (G.neighborFinset a0 ∩ openArc C X j).card) +
      (∑ j ∈ IX_S.erase i0, (G.neighborFinset b0 ∩ openArc C X j).card)) =
      ∑ j ∈ IX_S.erase i0, 2 * ((G.neighborFinset a0 ∩ openArc C X j).card +
        (G.neighborFinset b0 ∩ openArc C X j).card) := by
    rw [← sum_add_distrib, mul_sum]
  have hIX_S_pos : 1 ≤ IX_S.card := Finset.card_pos.mpr ⟨i0, hi0S⟩
  have hS_ge2 : 2 ≤ S.card := by
    have := add_sum_erase IX_S (segLen C X) hi0S
    rw [← hS_card, hi0_len] at this; omega
  have h4K : 4 * K ≤ 2 * ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card) +
      2 * ((G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card) + 4 +
      ∑ j ∈ IX_S.erase i0,
        2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) := by
    linarith
  have htot : 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) =
      2 * (Fintype.card V - X.card) := by omega
  dsimp only
  refine ⟨hdisj_ab, hX_le, hW'_le, fun j hj => ⟨hper_j j hj, fun heq hj3 =>
    size2_seg3_ends_of_card2 C hc3 X a0 b0 j hj3 hdisj_ab (by
      have heq' : 2 * ((G.neighborFinset a0 ∩ openArc C X j).card +
          (G.neighborFinset b0 ∩ openArc C X j).card) = segLen C X j + segLen C X j % 2 := heq
      omega) (hno_consec_j j hj)⟩,
    h4K, htot⟩

/- ### Subcase A (`t = 2`) and Subcase B (`t ≥ 3`) for `|V| = 3 * κ + 1` -/

private lemma three_mul_add_one_kill_t2 [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : Fintype.card V = 3 * vertexConnectivity G + 1)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (hdom_all : ∀ D : List V, IsSimpleCycle G D → D.length = C.length →
      ∀ u v : V, u ∉ D → v ∉ D → ¬ G.Adj u v)
    (w : V) (hw : w ∉ C) (ht_eq2 : (univ \ C.toFinset).card = 2)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (hW3 : ∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
      C[i1.val]'i1.isLt ∈ X →
      C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ X →
      (∀ s, 1 ≤ s → s ≤ len →
        C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X) →
      C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
      ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))))
    (hOpen : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ X →
      (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∉ Y →
        ∃ (P : List V) (hP : IsSimplePath G P),
          P.length = C.length + 1 ∧
          P.head hP.1 = C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∧
          ∀ z ∈ P, z = w ∨ z ∈ C) ∧
      (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∉ Y →
        ∃ (P : List V) (hP : IsSimplePath G P),
          P.length = C.length + 1 ∧
          P.head hP.1 = C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∧
          ∀ z ∈ P, z = w ∨ z ∈ C))
    (i0 : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hi0_len : segLen C X i0 = 2) :
    False := by
  classical
  let K := vertexConnectivity G
  have hc3 : 3 ≤ C.length := hC.1
  have hdeg : ∀ v : V, K ≤ (G.neighborFinset v).card := fun v => connectivity_le_neighbor_card v
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hX2 : 2 ≤ X.card := by omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W := univ \ C.toFinset
  let W' := W.erase w
  have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simpa using hw⟩
  change W.card = 2 at ht_eq2
  have hWcard : W.card + C.length = Fintype.card V := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ C.toFinset)
    rw [List.toFinset_card_of_nodup hC.2.1, card_univ] at h1
    exact h1
  have hW'_card : W'.card + 1 = W.card := by
    have h1 : W'.card = W.card - 1 := card_erase_of_mem hwW; omega
  obtain ⟨_, _, hIX_sum, hS_eq, hS_card, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_card
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hdisjYS : Disjoint Y S := Finset.disjoint_left.mpr fun y hy hS =>
    (mem_sdiff.mp hS).2 (mem_union_right X hy)
  have hwS : w ∉ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)
  have hcard_all : X.card + Y.card + S.card + W.card = 3 * K + 1 := by
    have h1 : S.card + (X ∪ Y).card = C.toFinset.card :=
      card_sdiff_add_card_eq_card (union_subset hXsub hYsub)
    have h2 : W.card + C.toFinset.card = (univ : Finset V).card :=
      card_sdiff_add_card_eq_card (subset_univ C.toFinset)
    rw [card_union_of_disjoint hdisjXY] at h1
    rw [card_univ] at h2
    omega
  have hi0S : i0 ∈ IX_S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i0, hi0X⟩, by omega⟩
  obtain ⟨hdisj_ab0, hX_le0, _, hper_j0, h4K_le0, htot_eq0⟩ :=
    size2_seg_balance hK5 htri C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3
      i0 hi0X hi0_len
  change ∀ j ∈ IX_S.erase i0,
    2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) ≤
      segLen C X j + segLen C X j % 2 ∧
    (2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) =
        segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
      (G.Adj (segL C i0) (segL C j) ∨ G.Adj (segR C X i0) (segL C j)) ∧
      (G.Adj (segL C i0) (segR C X j) ∨ G.Adj (segR C X i0) (segR C X j))) at hper_j0
  change 4 * K ≤ 2 * ((G.neighborFinset (segL C i0) ∩ X).card + (G.neighborFinset (segR C X i0) ∩ X).card) +
    2 * ((G.neighborFinset (segL C i0) ∩ W').card + (G.neighborFinset (segR C X i0) ∩ W').card) + 4 +
    ∑ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) at h4K_le0
  change 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) =
    2 * (Fintype.card V - X.card) at htot_eq0
  have hrest_le0 : ∑ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
           (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) ≤
      ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) :=
    sum_le_sum fun j hj => by
      have h1 := (hper_j0 j hj).1
      have h2 : 2 ≤ segLen C X j := (mem_filter.mp (mem_erase.mp hj).2).2
      omega
  have hno_w2_end : ∀ w2 ∈ W', ∀ j ∈ IX_S, ¬ G.Adj w2 (segL C j) ∧ ¬ G.Adj w2 (segR C X j) := by
    intro w2 hw2 j hj
    have hw2ne : w2 ≠ w := (mem_erase.mp hw2).1
    have hw2C : w2 ∉ C := by have := (mem_sdiff.mp (mem_erase.mp hw2).2).2; simpa using this
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hj).1).2
    have hsegL_notY : segL C j ∉ Y := fun hY =>
      Finset.disjoint_left.mp hdisjYS hY (hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hj, (hends j hj).1⟩)
    have hsegR_notY : segR C X j ∉ Y := fun hY =>
      Finset.disjoint_left.mp hdisjYS hY (hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hj, (hends j hj).2.1⟩)
    have hsegR_prev : segR C X j = C[cycPrev C.length (nextX C X j).val]'(cycPrev_lt (by omega)) := by
      have harc := (arcLen_spec hXsub hX2 j).1
      dsimp only [segR, segLen, nextX]
      congr 1
      exact cycAdd_pred (c := C.length) (i := j.val) (by omega) harc (Nat.mod_lt _ (by omega)) rfl
    constructor
    · intro hadj
      obtain ⟨P, hP, hPlen, hPhead, hPmem⟩ := (hOpen j hjX).1 hsegL_notY
      have hw2P : w2 ∉ P := fun h => by
        rcases hPmem w2 h with rfl | hC'
        · exact hw2ne rfl
        · exact hw2C hC'
      have hPchain : (w2 :: P).IsChain G.Adj := by
        cases hPeq : P with
        | nil => exact (hP.1 hPeq).elim
        | cons a t =>
          have ha : a = segL C j := by dsimp only [segL]; rw [← hPhead]; simp [hPeq]
          rw [List.isChain_cons_cons]
          exact ⟨ha.symm ▸ hadj, hPeq ▸ hP.2.2⟩
      exact hnoHam (hamiltonian_of_list_chain (w2 :: P)
        ⟨List.cons_ne_nil w2 P, List.nodup_cons.mpr ⟨hw2P, hP.2.1⟩, hPchain⟩
        (by simp [hPlen]; omega))
    · intro hadj
      have hnxX : C[(nextX C X j).val]'(nextX C X j).isLt ∈ X := (arcLen_spec hXsub hX2 j).2.2.1
      obtain ⟨P, hP, hPlen, hPhead, hPmem⟩ := (hOpen (nextX C X j) hnxX).2 (hsegR_prev ▸ hsegR_notY)
      have hw2P : w2 ∉ P := fun h => by
        rcases hPmem w2 h with rfl | hC'
        · exact hw2ne rfl
        · exact hw2C hC'
      have hPchain : (w2 :: P).IsChain G.Adj := by
        cases hPeq : P with
        | nil => exact (hP.1 hPeq).elim
        | cons a t =>
          have ha : a = segR C X j := by rw [hsegR_prev, ← hPhead]; simp [hPeq]
          rw [List.isChain_cons_cons]
          exact ⟨ha.symm ▸ hadj, hPeq ▸ hP.2.2⟩
      exact hnoHam (hamiltonian_of_list_chain (w2 :: P)
        ⟨List.cons_ne_nil w2 P, List.nodup_cons.mpr ⟨hw2P, hP.2.1⟩, hPchain⟩
        (by simp [hPlen]; omega))
  have hW'_zero0 : (G.neighborFinset (segL C i0) ∩ W').card +
      (G.neighborFinset (segR C X i0) ∩ W').card = 0 := by
    have h1 : G.neighborFinset (segL C i0) ∩ W' = ∅ := by
      ext z; simp only [mem_inter, G.mem_neighborFinset, notMem_empty, iff_false]
      rintro ⟨hadj, hzW'⟩; exact (hno_w2_end z hzW' i0 hi0S).1 hadj.symm
    have h2 : G.neighborFinset (segR C X i0) ∩ W' = ∅ := by
      ext z; simp only [mem_inter, G.mem_neighborFinset, notMem_empty, iff_false]
      rintro ⟨hadj, hzW'⟩; exact (hno_w2_end z hzW' i0 hi0S).2 hadj.symm
    rw [h1, h2]; simp
  have hX_eq_K : X.card = K := by omega
  have hNw : G.neighborFinset w = X :=
    eq_of_subset_of_card_le (hNsub w (mem_insert_self w Y)) (by have := hdeg w; omega)
  have hX_eq0 : (G.neighborFinset (segL C i0) ∩ X).card +
      (G.neighborFinset (segR C X i0) ∩ X).card = X.card := by omega
  have hX_part0 : ∀ x ∈ X, (G.Adj (segL C i0) x ∨ G.Adj (segR C X i0) x) ∧
      ¬ (G.Adj (segL C i0) x ∧ G.Adj (segR C X i0) x) := by
    have hunion : (G.neighborFinset (segL C i0) ∩ X) ∪ (G.neighborFinset (segR C X i0) ∩ X) = X :=
      eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
        (by rw [card_union_of_disjoint (hdisj_ab0.mono inter_subset_left inter_subset_left), hX_eq0])
    intro x hx
    refine ⟨?_, fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hdisj_ab0
      ((G.mem_neighborFinset _ x).mpr h1) ((G.mem_neighborFinset _ x).mpr h2)⟩
    rcases mem_union.mp (hunion.symm ▸ hx) with h | h
    · exact Or.inl ((G.mem_neighborFinset _ x).mp (mem_inter.mp h).1)
    · exact Or.inr ((G.mem_neighborFinset _ x).mp (mem_inter.mp h).1)
  have hrest_eq0 : ∑ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
           (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) =
      ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) := by omega
  have hall2 : ∀ j ∈ IX_S, segLen C X j = 2 := by
    intro j hj
    by_cases hji : j = i0
    · subst hji; exact hi0_len
    · have hj_er : j ∈ IX_S.erase i0 := mem_erase.mpr ⟨hji, hj⟩
      have hper_eq := (sum_eq_sum_iff_of_le (fun j' hj' => by
        have h1 := (hper_j0 j' hj').1
        have h2 : 2 ≤ segLen C X j' := (mem_filter.mp (mem_erase.mp hj').2).2; omega)).mp hrest_eq0 j hj_er
      have hj2 : 2 ≤ segLen C X j := (mem_filter.mp hj).2
      have hj_mod := (hper_j0 j hj_er).1
      have hj23 : segLen C X j = 2 ∨ segLen C X j = 3 := by omega
      rcases hj23 with h2 | h3
      · exact h2
      · exfalso
        have hend3 := (hper_j0 j hj_er).2 (by omega) h3
        exact size2_kill_seg3 htri C hC hCmax w hw X hXsub hX2 hNw hW2a hW2b i0 j hi0X
          (mem_filter.mp (mem_filter.mp hj).1).2 hi0_len h3 hX_part0 hend3
  have hS_2r : S.card = 2 * IX_S.card := by
    rw [hS_card]
    calc ∑ j ∈ IX_S, segLen C X j = ∑ _j ∈ IX_S, 2 := sum_congr rfl fun j hj => hall2 j hj
      _ = 2 * IX_S.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hr_eq : IX_S.card = K - 1 := by omega
  have hY_eq1 : Y.card = 1 := by omega
  obtain ⟨w2, hw2W'⟩ := Finset.card_pos.mp (by omega : 0 < W'.card)
  have hw2ne : w2 ≠ w := (mem_erase.mp hw2W').1
  have hw2C : w2 ∉ C := by have := (mem_sdiff.mp (mem_erase.mp hw2W').2).2; simpa using this
  have hw2_sub_X : G.neighborFinset w2 ⊆ X := by
    intro z hz
    have hadj := (G.mem_neighborFinset w2 z).mp hz
    by_cases hzC : z ∈ C.toFinset
    · by_cases hzX : z ∈ X
      · exact hzX
      · by_cases hzY : z ∈ Y
        · exfalso
          exact hw2C (List.mem_toFinset.mp (hXsub (hNsub z (mem_insert_of_mem hzY)
            ((G.mem_neighborFinset z w2).mpr hadj.symm))))
        · exfalso
          have hzS : z ∈ S := mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩
          rw [hS_eq] at hzS
          obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hzS
          have hj2 := hall2 j hj
          obtain ⟨s, hs, rfl⟩ := mem_image.mp hzj
          have hs' := mem_Icc.mp hs
          have hsc : s = 1 ∨ s = 2 := by omega
          rcases hsc with rfl | rfl
          · exact (hno_w2_end w2 hw2W' j hj).1 (by simpa [segL, cycNext] using hadj)
          · exact (hno_w2_end w2 hw2W' j hj).2 (by simpa [segR, hj2] using hadj)
    · exfalso
      have hzC' : z ∉ C := by simpa using hzC
      exact hdom_all C hC rfl w2 z hw2C hzC' hadj
  have hNw2 : G.neighborFinset w2 = X :=
    eq_of_subset_of_card_le hw2_sub_X (by have := hdeg w2; omega)
  obtain ⟨y0, hy0Y⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  have hNy0 : G.neighborFinset y0 = X :=
    eq_of_subset_of_card_le (hNsub y0 (mem_insert_of_mem hy0Y)) (by have := hdeg y0; omega)
  have heXS_le : ∑ u ∈ S, (G.neighborFinset u ∩ X).card ≤ K * (K - 2) := by
    have hswap : ∑ u ∈ S, (G.neighborFinset u ∩ X).card = ∑ x ∈ X, (G.neighborFinset x ∩ S).card := by
      have h1 : ∀ u ∈ S, (G.neighborFinset u ∩ X).card = ∑ x ∈ X, if G.Adj u x then 1 else 0 := by
        intro u _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ x ∈ X, (G.neighborFinset x ∩ S).card = ∑ u ∈ S, if G.Adj u x then 1 else 0 := by
        intro x _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun x hx => (h2 x hx).symm]
    rw [hswap]
    have h3_card : ({w, w2, y0} : Finset V).card = 3 := by
      have hy0w : y0 ≠ w := fun e => hwY (e ▸ hy0Y)
      have hy0w2 : y0 ≠ w2 := fun e => hw2C (List.mem_toFinset.mp (hYsub (e ▸ hy0Y)))
      rw [card_insert_of_notMem (by simp [hw2ne.symm, hy0w.symm]), card_pair hy0w2.symm]
    refine (sum_le_sum fun x hx => ?_).trans_eq (by rw [sum_const, smul_eq_mul, hX_eq_K])
    have h3sub : ({w, w2, y0} : Finset V) ⊆ G.neighborFinset x := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rw [G.mem_neighborFinset]
      rcases hz with h | h | h
      · rw [h]; exact ((G.mem_neighborFinset w x).mp (hNw.symm ▸ hx)).symm
      · rw [h]; exact ((G.mem_neighborFinset w2 x).mp (hNw2.symm ▸ hx)).symm
      · rw [h]; exact ((G.mem_neighborFinset y0 x).mp (hNy0.symm ▸ hx)).symm
    have hdisj3 : Disjoint (G.neighborFinset x ∩ S) ({w, w2, y0} : Finset V) := by
      rw [Finset.disjoint_left]
      intro z hzS hz3
      have hzS' := (mem_inter.mp hzS).2
      simp only [mem_insert, mem_singleton] at hz3
      rcases hz3 with h | h | h
      · rw [h] at hzS'; exact hwS hzS'
      · rw [h] at hzS'; exact hw2C (List.mem_toFinset.mp (mem_sdiff.mp hzS').1)
      · rw [h] at hzS'; exact Finset.disjoint_left.mp hdisjYS hy0Y hzS'
    have hc := card_le_card (union_subset (inter_subset_left (s₂ := S)) h3sub)
    rw [card_union_of_disjoint hdisj3, h3_card] at hc
    have hdegx : (G.neighborFinset x).card ≤ K + 1 := neighbor_card_le_connectivity_add_one htri ht x
    omega
  have heXS_ge : (K - 1) * K ≤ ∑ u ∈ S, (G.neighborFinset u ∩ X).card := by
    have hdisj_arcs : (IX_S : Set (Fin C.length)).PairwiseDisjoint (openArc C X) := fun a ha b hb hab =>
      openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
        (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hab
    rw [hS_eq, sum_biUnion hdisj_arcs]
    calc (K - 1) * K = ∑ _j ∈ IX_S, K := by rw [sum_const, smul_eq_mul, hr_eq]
      _ ≤ ∑ j ∈ IX_S, ∑ u ∈ openArc C X j, (G.neighborFinset u ∩ X).card := sum_le_sum fun j hj => by
          have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hj).1).2
          have hj2 := hall2 j hj
          obtain ⟨_, _, _, hper_j, h4K_j, htot_j⟩ :=
            size2_seg_balance hK5 htri C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3
              j hjX hj2
          change 4 * K ≤ 2 * ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card) +
            2 * ((G.neighborFinset (segL C j) ∩ W').card + (G.neighborFinset (segR C X j) ∩ W').card) + 4 +
            ∑ j' ∈ IX_S.erase j,
              2 * ((G.neighborFinset (segL C j) ∩ openArc C X j').card + (G.neighborFinset (segR C X j) ∩ openArc C X j').card) at h4K_j
          change 2 * X.card + 2 * W'.card + 4 + ∑ j' ∈ IX_S.erase j, (2 * segLen C X j' - 2) =
            2 * (Fintype.card V - X.card) at htot_j
          have hW'_zero_j : (G.neighborFinset (segL C j) ∩ W').card +
              (G.neighborFinset (segR C X j) ∩ W').card = 0 := by
            have h1 : G.neighborFinset (segL C j) ∩ W' = ∅ := by
              ext z; simp only [mem_inter, G.mem_neighborFinset, notMem_empty, iff_false]
              rintro ⟨hadj, hzW'⟩; exact (hno_w2_end z hzW' j hj).1 hadj.symm
            have h2 : G.neighborFinset (segR C X j) ∩ W' = ∅ := by
              ext z; simp only [mem_inter, G.mem_neighborFinset, notMem_empty, iff_false]
              rintro ⟨hadj, hzW'⟩; exact (hno_w2_end z hzW' j hj).2 hadj.symm
            rw [h1, h2]; simp
          have hrest_j : ∑ j' ∈ IX_S.erase j,
              2 * ((G.neighborFinset (segL C j) ∩ openArc C X j').card +
                   (G.neighborFinset (segR C X j) ∩ openArc C X j').card) ≤
              ∑ j' ∈ IX_S.erase j, (2 * segLen C X j' - 2) :=
            sum_le_sum fun j' hj' => by
              have h1 := (hper_j j' hj').1
              have h2 : 2 ≤ segLen C X j' := (mem_filter.mp (mem_erase.mp hj').2).2; omega
          have hopen_j : openArc C X j = {segL C j, segR C X j} := by
            ext z; simp only [openArc, hj2, mem_image, mem_Icc, mem_insert, mem_singleton]
            constructor
            · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
              have hsc : s = 1 ∨ s = 2 := by omega
              rcases hsc with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (by simp [segR, hj2])
            · rintro (rfl | rfl)
              · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
              · exact ⟨2, ⟨by omega, le_rfl⟩, by simp [segR, hj2]⟩
          rw [hopen_j, sum_pair (hends j hj).2.2.1]
          omega
  have hmul_lt : K * (K - 2) < (K - 1) * K := by
    calc K * (K - 2) = (K - 2) * K := mul_comm _ _
      _ < (K - 1) * K := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

private lemma k1_ds_arith (K' r' : ℕ) (hr3' : 3 ≤ r') (h2r' : 2 * r' + 2 ≤ K') :
    r' * K' + 1 < 2 * (K' + 2 - r') * (r' - 1) := by
  zify [show r' ≤ K' + 2 by omega, show 1 ≤ r' by omega]
  nlinarith

private lemma three_mul_add_one_kill_t_ge_3 [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (hn : Fintype.card V = 3 * vertexConnectivity G + 1)
    (C : List V) (hC : IsSimpleCycle G C)
    (hdom_all : ∀ D : List V, IsSimpleCycle G D → D.length = C.length →
      ∀ u v : V, u ∉ D → v ∉ D → ¬ G.Adj u v)
    (w : V) (hw : w ∉ C) (ht3 : 3 ≤ (univ \ C.toFinset).card)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2c : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))))
    (hW3 : ∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
      C[i1.val]'i1.isLt ∈ X →
      C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ X →
      (∀ s, 1 ≤ s → s ≤ len →
        C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X) →
      C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
      ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))))
    (i0 : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hi0_len : segLen C X i0 = 2) :
    False := by
  classical
  let K := vertexConnectivity G
  have hdeg : ∀ v : V, K ≤ (G.neighborFinset v).card := fun v => connectivity_le_neighbor_card v
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hX2 : 2 ≤ X.card := by omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W := univ \ C.toFinset
  let W' := W.erase w
  have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simpa using hw⟩
  change 3 ≤ W.card at ht3
  have hW'_card : W'.card + 1 = W.card := by
    have h1 : W'.card = W.card - 1 := card_erase_of_mem hwW; omega
  obtain ⟨_, _, hIX_sum, hS_eq, hS_card, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_card
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS =>
    (mem_sdiff.mp hS).2 (mem_union_left Y hx)
  have hdisjYS : Disjoint Y S := Finset.disjoint_left.mpr fun y hy hS =>
    (mem_sdiff.mp hS).2 (mem_union_right X hy)
  have hwS : w ∉ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)
  have hr2 : 2 ≤ IX_S.card := by
    have hq2 := two_le_seg_count_of_one_tough htough X Y S w (Finset.card_pos.mp (by omega))
      hdisjXY hdisjXS hdisjYS hwX hwY hwS hNsub (fun hlt => by
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < IX_S.card)
        exact ⟨segL C j, hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hj, (hends j hj).1⟩⟩) (by omega)
    omega
  have hcard_all : X.card + Y.card + S.card + W.card = 3 * K + 1 := by
    have h1 : S.card + (X ∪ Y).card = C.toFinset.card :=
      card_sdiff_add_card_eq_card (union_subset hXsub hYsub)
    have h2 : W.card + C.toFinset.card = (univ : Finset V).card :=
      card_sdiff_add_card_eq_card (subset_univ C.toFinset)
    rw [card_union_of_disjoint hdisjXY] at h1
    rw [card_univ] at h2
    omega
  have hi0S : i0 ∈ IX_S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i0, hi0X⟩, by omega⟩
  obtain ⟨_, hX_le0, hW'_le0, hper_j0, h4K_le0, htot_eq0⟩ :=
    size2_seg_balance hK5 htri C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3
      i0 hi0X hi0_len
  change (G.neighborFinset (segL C i0) ∩ W').card +
    (G.neighborFinset (segR C X i0) ∩ W').card ≤ W'.card at hW'_le0
  change ∀ j ∈ IX_S.erase i0,
    2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) ≤
      segLen C X j + segLen C X j % 2 ∧
    (2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) =
        segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
      (G.Adj (segL C i0) (segL C j) ∨ G.Adj (segR C X i0) (segL C j)) ∧
      (G.Adj (segL C i0) (segR C X j) ∨ G.Adj (segR C X i0) (segR C X j))) at hper_j0
  change 4 * K ≤ 2 * ((G.neighborFinset (segL C i0) ∩ X).card + (G.neighborFinset (segR C X i0) ∩ X).card) +
    2 * ((G.neighborFinset (segL C i0) ∩ W').card + (G.neighborFinset (segR C X i0) ∩ W').card) + 4 +
    ∑ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) at h4K_le0
  change 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) =
    2 * (Fintype.card V - X.card) at htot_eq0
  have hrest_le0 : ∑ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
           (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) ≤
      ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) :=
    sum_le_sum fun j hj => by
      have h1 := (hper_j0 j hj).1
      have h2 : 2 ≤ segLen C X j := (mem_filter.mp (mem_erase.mp hj).2).2
      omega
  have hX_le_K1 : X.card ≤ K + 1 := by omega
  obtain ⟨hW2c_per, hW2c_S⟩ := w'_hits_at_most_two_ends C hC w X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2c
  change ∀ w' ∈ W', (IX_S.filter (fun i => G.Adj w' (segL C i))).card ≤ 1 ∧
    (IX_S.filter (fun i => G.Adj w' (segR C X i))).card ≤ 1 at hW2c_per
  change ∀ w' ∈ W', (G.neighborFinset w' ∩ S).card ≤ 2 + (S.card - 2 * IX_S.card) at hW2c_S
  let R2 := IX_S.filter (fun i => segLen C X i = 2)
  have hR2_W'_ub : ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card +
      (G.neighborFinset (segR C X i) ∩ W').card) ≤ 2 * W'.card := by
    have hswapL : ∑ i ∈ R2, (G.neighborFinset (segL C i) ∩ W').card =
        ∑ w' ∈ W', (R2.filter (fun i => G.Adj w' (segL C i))).card := by
      have h1 : ∀ i ∈ R2, (G.neighborFinset (segL C i) ∩ W').card =
          ∑ w' ∈ W', if G.Adj w' (segL C i) then 1 else 0 := by
        intro i _; rw [← card_filter]; congr 1; ext w'
        simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h2 : ∀ w' ∈ W', (R2.filter (fun i => G.Adj w' (segL C i))).card =
          ∑ i ∈ R2, if G.Adj w' (segL C i) then 1 else 0 := by
        intro w' _; rw [card_filter]
      rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun w' hw' => (h2 w' hw').symm]
    have hswapR : ∑ i ∈ R2, (G.neighborFinset (segR C X i) ∩ W').card =
        ∑ w' ∈ W', (R2.filter (fun i => G.Adj w' (segR C X i))).card := by
      have h1 : ∀ i ∈ R2, (G.neighborFinset (segR C X i) ∩ W').card =
          ∑ w' ∈ W', if G.Adj w' (segR C X i) then 1 else 0 := by
        intro i _; rw [← card_filter]; congr 1; ext w'
        simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      have h2 : ∀ w' ∈ W', (R2.filter (fun i => G.Adj w' (segR C X i))).card =
          ∑ i ∈ R2, if G.Adj w' (segR C X i) then 1 else 0 := by
        intro w' _; rw [card_filter]
      rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun w' hw' => (h2 w' hw').symm]
    rw [sum_add_distrib, hswapL, hswapR, ← sum_add_distrib]
    refine (sum_le_sum fun w' hw' => ?_).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])
    have hR2sub : R2 ⊆ IX_S := filter_subset _ _
    have hL := (card_le_card (filter_subset_filter (fun i => G.Adj w' (segL C i)) hR2sub)).trans (hW2c_per w' hw').1
    have hR := (card_le_card (filter_subset_filter (fun i => G.Adj w' (segR C X i)) hR2sub)).trans (hW2c_per w' hw').2
    omega
  have heXS_eXW := eXS_add_eXW_le htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
  have hDS := double_star_eXS_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
  change (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + (∑ w' ∈ W', (G.neighborFinset w' ∩ X).card) ≤
    IX_S.card * K + (X.card - K) at heXS_eXW
  change 2 * (Y.card + 1) * IX_S.card ≤
    (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + 2 * (Y.card + 1) * (X.card - K) at hDS
  have hw'_deg_split : ∀ w' ∈ W', K ≤ (G.neighborFinset w' ∩ X).card + (G.neighborFinset w' ∩ S).card := by
    intro w' hw'
    have hw'C : w' ∉ C := by have := (mem_sdiff.mp (mem_erase.mp hw').2).2; simpa using this
    have hsub : G.neighborFinset w' ⊆ (G.neighborFinset w' ∩ X) ∪ (G.neighborFinset w' ∩ S) := by
      intro z hz
      have hadj := (G.mem_neighborFinset w' z).mp hz
      by_cases hzC : z ∈ C.toFinset
      · by_cases hzX : z ∈ X
        · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩)
        · by_cases hzY : z ∈ Y
          · exfalso
            exact hw'C (List.mem_toFinset.mp (hXsub (hNsub z (mem_insert_of_mem hzY)
              ((G.mem_neighborFinset z w').mpr hadj.symm))))
          · exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩⟩)
      · exfalso
        have hzC' : z ∉ C := by simpa using hzC
        exact hdom_all C hC rfl w' z hw'C hzC' hadj
    have hc := card_le_card hsub
    have hu := card_union_le (G.neighborFinset w' ∩ X) (G.neighborFinset w' ∩ S)
    have := hdeg w'
    omega
  have hS_ge : 3 * IX_S.card ≤ S.card + R2.card := by
    have h1 : ∀ j ∈ IX_S, 3 ≤ segLen C X j + (if segLen C X j = 2 then 1 else 0) := by
      intro j hj
      have h2 : 2 ≤ segLen C X j := (mem_filter.mp hj).2
      split_ifs <;> omega
    have h2 := sum_le_sum h1
    rw [sum_const, smul_eq_mul, sum_add_distrib, ← hS_card, sum_ite, sum_const_zero, add_zero,
      sum_const, smul_eq_mul, mul_one] at h2
    change IX_S.card * 3 ≤ S.card + R2.card at h2
    omega
  by_cases hXK1 : X.card = K + 1
  · -- SUBCASE B1: t ≥ 3, X.card = K + 1! Zero slack on EVERY size-2 segment!
    have hW'_each_R2 : ∀ i ∈ R2, (G.neighborFinset (segL C i) ∩ W').card +
        (G.neighborFinset (segR C X i) ∩ W').card = W'.card := by
      intro i hi
      have hiS := (mem_filter.mp hi).1
      have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
      have hi2 : segLen C X i = 2 := (mem_filter.mp hi).2
      obtain ⟨_, hX_i, hW'_i, hper_i, h4K_i, htot_i⟩ :=
        size2_seg_balance hK5 htri C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3
          i hiX hi2
      change (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card ≤ W'.card at hW'_i
      change 4 * K ≤ 2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
        2 * ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) + 4 +
        ∑ j ∈ IX_S.erase i,
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) at h4K_i
      change 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) =
        2 * (Fintype.card V - X.card) at htot_i
      have hrest_i : ∑ j ∈ IX_S.erase i,
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
          ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) :=
        sum_le_sum fun j hj => by
          have h1 := (hper_i j hj).1
          have h2 : 2 ≤ segLen C X j := (mem_filter.mp (mem_erase.mp hj).2).2; omega
      omega
    have hR2_le2 : R2.card ≤ 2 := by
      have hsum : R2.card * W'.card = ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card +
          (G.neighborFinset (segR C X i) ∩ W').card) := by
        rw [sum_congr rfl hW'_each_R2, sum_const, smul_eq_mul]
      have : R2.card * W'.card ≤ 2 * W'.card := hsum ▸ hR2_W'_ub
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have hS_le : S.card + R2.card ≤ 3 * IX_S.card := by
      have hrest_eq0 : ∑ j ∈ IX_S.erase i0,
          2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) =
          ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) := by omega
      have hle3 : ∀ j ∈ IX_S, segLen C X j ≤ 3 := by
        intro j hj
        by_cases hji : j = i0
        · subst hji; omega
        · have hj_er := mem_erase.mpr ⟨hji, hj⟩
          have hper_eq := (sum_eq_sum_iff_of_le (fun j' hj' => by
            have h1 := (hper_j0 j' hj').1
            have h2 : 2 ≤ segLen C X j' := (mem_filter.mp (mem_erase.mp hj').2).2; omega)).mp hrest_eq0 j hj_er
          have hj_mod := (hper_j0 j hj_er).1
          have hj2 : 2 ≤ segLen C X j := (mem_filter.mp hj).2
          omega
      have h1 : ∀ j ∈ IX_S, segLen C X j + (if segLen C X j = 2 then 1 else 0) ≤ 3 := by
        intro j hj; have := hle3 j hj; split_ifs <;> omega
      have h2 := sum_le_sum h1
      rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite, sum_const_zero, add_zero,
        sum_const, smul_eq_mul, mul_one, ← hS_card] at h2
      change S.card + R2.card ≤ IX_S.card * 3 at h2
      omega
    -- Exact equality S.card + R2.card = 3 * IX_S.card ⇒ 2 * IX_S.card = K - 1 + R2.card - W.card ≤ K - 2!
    have h2r_le : 2 * IX_S.card ≤ K - 2 := by omega
    have hr_eq2 : IX_S.card = 2 := by
      by_contra hne2
      have hr3 : 3 ≤ IX_S.card := by omega
      have hDS_k1 : 2 * (Y.card + 1) * IX_S.card ≤ IX_S.card * K + 1 + 2 * (Y.card + 1) := by
        have : X.card - K = 1 := by omega
        rw [this, mul_one] at hDS; omega
      have hmul1 : 2 * (Y.card + 1) * (IX_S.card - 1) ≤ IX_S.card * K + 1 := by
        have hsub : 2 * (Y.card + 1) * (IX_S.card - 1) + 2 * (Y.card + 1) = 2 * (Y.card + 1) * IX_S.card := by
          have : IX_S.card = (IX_S.card - 1) + 1 := by omega
          conv_rhs => rw [this]
          ring
        omega
      have hgt := k1_ds_arith K IX_S.card hr3 (by omega)
      have hyeq : Y.card + 1 = K + 2 - IX_S.card := by omega
      rw [hyeq] at hmul1
      omega
    have heXW_le1 : ∑ w' ∈ W', (G.neighborFinset w' ∩ X).card ≤ 1 := by
      have hq_eq : Y.card = K - 1 := by omega
      have h1 : X.card - K = 1 := by omega
      rw [h1, mul_one, hr_eq2, hq_eq] at hDS
      rw [h1, hr_eq2] at heXS_eXW
      omega
    have hex_w'0 : ∃ w' ∈ W', (G.neighborFinset w' ∩ X).card = 0 := by
      by_contra! hpos
      have hge : W'.card ≤ ∑ w' ∈ W', (G.neighborFinset w' ∩ X).card := by
        calc W'.card = ∑ _w' ∈ W', 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ w' ∈ W', (G.neighborFinset w' ∩ X).card := sum_le_sum fun w' hw' => by
            have := hpos w' hw'; omega
      omega
    obtain ⟨w', hw', hw'X0⟩ := hex_w'0
    have hw'S_geK : K ≤ (G.neighborFinset w' ∩ S).card := by
      have := hw'_deg_split w' hw'; omega
    have hw'S_ub := hW2c_S w' hw'
    have hR2_pos : 1 ≤ R2.card := Finset.card_pos.mpr ⟨i0, mem_filter.mpr ⟨hi0S, hi0_len⟩⟩
    omega
  · -- SUBCASE B2: t ≥ 3, X.card = K! Total slack ≤ 2!
    have hX_eq_K : X.card = K := by omega
    have hW'_each_R2 : ∀ i ∈ R2, W'.card - 1 ≤ (G.neighborFinset (segL C i) ∩ W').card +
        (G.neighborFinset (segR C X i) ∩ W').card := by
      intro i hi
      have hiS := (mem_filter.mp hi).1
      have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
      have hi2 : segLen C X i = 2 := (mem_filter.mp hi).2
      obtain ⟨_, hX_i, _, hper_i, h4K_i, htot_i⟩ :=
        size2_seg_balance hK5 htri C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3
          i hiX hi2
      change 4 * K ≤ 2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
        2 * ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) + 4 +
        ∑ j ∈ IX_S.erase i,
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) at h4K_i
      change 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) =
        2 * (Fintype.card V - X.card) at htot_i
      have hrest_i : ∑ j ∈ IX_S.erase i,
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
          ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) :=
        sum_le_sum fun j hj => by
          have h1 := (hper_i j hj).1
          have h2 : 2 ≤ segLen C X j := (mem_filter.mp (mem_erase.mp hj).2).2; omega
      omega
    have hR2_mul : R2.card * (W'.card - 1) ≤ 2 * W'.card := by
      calc R2.card * (W'.card - 1) = ∑ _i ∈ R2, (W'.card - 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card +
              (G.neighborFinset (segR C X i) ∩ W').card) := sum_le_sum hW'_each_R2
        _ ≤ 2 * W'.card := hR2_W'_ub
    have hDS_K : 2 * (Y.card + 1) * IX_S.card ≤ IX_S.card * K := by
      have : X.card - K = 0 := by omega
      rw [this, mul_zero, add_zero] at hDS
      rw [this, add_zero] at heXS_eXW
      omega
    have h2r_ge : K + 2 ≤ 2 * IX_S.card := by
      have h1 : 2 * (Y.card + 1) ≤ K := by
        have : (2 * (Y.card + 1)) * IX_S.card ≤ K * IX_S.card := by linarith
        exact Nat.le_of_mul_le_mul_right this (by omega)
      omega
    have hR2_ge : W.card + 1 ≤ R2.card := by omega
    have ht_eq3 : W.card = 3 := by
      have h1 : (W.card + 1) * (W.card - 2) ≤ 2 * (W.card - 1) := by
        have hle1 : (W.card + 1) * (W'.card - 1) ≤ R2.card * (W'.card - 1) :=
          Nat.mul_le_mul_right _ hR2_ge
        have hW'1 : W'.card - 1 = W.card - 2 := by omega
        rw [hW'1] at hle1 hR2_mul
        omega
      by_contra hne3
      have ht4 : 4 ≤ W.card := by omega
      have hge : 5 * (W.card - 2) ≤ (W.card + 1) * (W.card - 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hR2_eq4 : R2.card = 4 := by
      have hW'2 : W'.card = 2 := by omega
      rw [hW'2] at hR2_mul
      omega
    have h2r_eq : 2 * IX_S.card = K + 2 := by omega
    have heXW_zero : ∑ w' ∈ W', (G.neighborFinset w' ∩ X).card = 0 := by
      have h1 : X.card - K = 0 := by omega
      rw [h1, mul_zero, add_zero] at hDS
      rw [h1, add_zero] at heXS_eXW
      have h2 : 2 * (Y.card + 1) = K := by omega
      have h3 : 2 * (Y.card + 1) * IX_S.card = IX_S.card * K := by rw [h2, mul_comm]
      omega
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < W'.card)
    have hw'X0 : (G.neighborFinset w' ∩ X).card = 0 := by
      have hle := Finset.single_le_sum (f := fun z => (G.neighborFinset z ∩ X).card)
        (fun _ _ => Nat.zero_le _) hw'
      omega
    have hw'S_geK : K ≤ (G.neighborFinset w' ∩ S).card := by
      have := hw'_deg_split w' hw'; omega
    have hw'S_ub := hW2c_S w' hw'
    omega

/- ### Main traceability theorem for `|V| = 3 * κ + 1` (all `κ ≥ 5`) -/

private theorem hamiltonian_path_of_card_eq_three_mul_add_one_of_dom_aux
    (hG : G.Connected) (hK5 : 5 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (htri : G.CliqueFree 3)
    (hn : Fintype.card V = 3 * vertexConnectivity G + 1)
    (hdom_gen : ∀ C : List V, IsSimpleCycle G C → 2 * vertexConnectivity G ≤ C.length →
      (∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length) →
      ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let K := vertexConnectivity G
  have hdeg : ∀ v : V, K ≤ (G.neighborFinset v).card := fun v => connectivity_le_neighbor_card v
  have hex_c : ∃ C : List V, IsSimpleCycle G C ∧ 2 * K ≤ C.length := by
    obtain ⟨C, hC, hge⟩ := exists_cycle_ge_two_mul_deg hG htri (fun v => by have := hdeg v; omega)
    obtain ⟨v0⟩ : Nonempty V := hG.nonempty
    rcases hge v0 with h | ⟨u, hu⟩
    · have := hdeg v0; exact ⟨C, hC, by omega⟩
    · have := hdeg u; exact ⟨C, hC, by omega⟩
  have hlen_le_n : ∀ D : List V, IsSimpleCycle G D → D.length ≤ Fintype.card V := fun D hD => by
    have h1 := List.toFinset_card_of_nodup hD.2.1
    have h2 := card_le_univ D.toFinset
    omega
  let Slen : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun m => ∃ D : List V, IsSimpleCycle G D ∧ D.length = m)
  have hSlen_ne : Slen.Nonempty := by
    obtain ⟨C0, hC0, _⟩ := hex_c
    exact ⟨C0.length, mem_filter.mpr ⟨mem_range.mpr (by have := hlen_le_n C0 hC0; omega), C0, hC0, rfl⟩⟩
  obtain ⟨C, hC, hClen⟩ := (mem_filter.mp (Finset.max'_mem Slen hSlen_ne)).2
  have hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length := by
    intro D hD
    rw [hClen]
    exact Finset.le_max' Slen D.length
      (mem_filter.mpr ⟨mem_range.mpr (by have := hlen_le_n D hD; omega), D, hD, rfl⟩)
  have hCge : 2 * K ≤ C.length := by
    obtain ⟨C0, hC0, h0⟩ := hex_c
    have := hCmax C0 hC0
    omega
  let W : Finset V := univ \ C.toFinset
  have hWcard : W.card + C.length = Fintype.card V := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ C.toFinset)
    rw [List.toFinset_card_of_nodup hC.2.1, card_univ] at h1
    exact h1
  have hdom_all : ∀ D : List V, IsSimpleCycle G D → D.length = C.length →
      ∀ u v : V, u ∉ D → v ∉ D → ¬ G.Adj u v := fun D hD hDlen =>
    hdom_gen D hD (by omega) (fun D' hD' => by have := hCmax D' hD'; omega)
  by_cases ht0 : W.card = 0
  · exact hamiltonian_of_list_chain C ⟨hC.2.2.2.1, hC.2.1, hC.2.2.1⟩ (by omega)
  by_cases ht1 : W.card = 1
  · obtain ⟨w, hwW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    have hwC : w ∉ C := by have h := (mem_sdiff.mp hwW).2; simpa using h
    have hw_nb_pos : 0 < (G.neighborFinset w).card := by have := hdeg w; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hw_nb_pos
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp hu
    have huC : u ∈ C := by
      by_contra huC'
      exact hdom_all C hC rfl w u hwC huC' hwu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huC
    let L := cycleArc C i
    have hLpath := cycleArc_isSimplePath hC hi
    have hLlen : L.length = C.length := cycleArc_length (by omega)
    have hLhead : L.head hLpath.1 = C[i]'hi := cycleArc_head hi hLpath.1
    have hwL : w ∉ L := fun h => hwC (mem_cycleArc.mp h)
    have hPchain : (w :: L).IsChain G.Adj := by
      cases hLeq : L with
      | nil => exact (hLpath.1 hLeq).elim
      | cons a t =>
        have ha : a = C[i]'hi := by rw [← hLhead]; simp [hLeq]
        rw [List.isChain_cons_cons]
        exact ⟨ha.symm ▸ hwu, hLeq ▸ hLpath.2.2⟩
    exact hamiltonian_of_list_chain (w :: L)
      ⟨List.cons_ne_nil w L, List.nodup_cons.mpr ⟨hwL, hLpath.2.1⟩, hPchain⟩
      (by simp [hLlen]; omega)
  by_contra hnoHam
  have ht2 : 2 ≤ W.card := by omega
  obtain ⟨w, hwW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  have hw : w ∉ C := by have := (mem_sdiff.mp hwW).2; simpa using this
  obtain ⟨X, Y, hXsub, hYsub, hdisjXY, hwX, hwY, hNsub, hYiff, hW1b, hW2a, hW2b, hW2c, hW3, hOpen⟩ :=
    woodall_fixed_point_properties_of_dom_aux C hC hCmax hdom_all w hw
  obtain ⟨i0, hi0X, hi0_len⟩ :=
    exists_size2_segment_3k1 hK5 htri ht htough (by omega) C hC w hw ht2 X Y hXsub hYsub hdisjXY
      hwX hwY hNsub hYiff hW1b
  by_cases ht_eq2 : W.card = 2
  · exact three_mul_add_one_kill_t2 hK5 htri ht hn C hC hCmax hdom_all w hw ht_eq2 hnoHam
      X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW2a hW2b hW3 hOpen i0 hi0X hi0_len
  · have ht3 : 3 ≤ (univ \ C.toFinset).card := by change 3 ≤ W.card; omega
    exact three_mul_add_one_kill_t_ge_3 hK5 htri ht htough hn C hC hdom_all w hw ht3
      X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW2c hW3 i0 hi0X hi0_len

/-- Exported dominating longest cycle theorem up to `|V| ≤ 4 * κ(G) - 1`. -/
theorem dominating_longest_cycle_of_card_le_four_mul_sub_one [DecidableRel G.Adj]
    (hG : G.Connected) (htri : G.CliqueFree 3)
    (hK5 : 5 ≤ vertexConnectivity G)
    (hn : Fintype.card V ≤ 4 * vertexConnectivity G - 1)
    (C : List V)
    (hC : 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧ ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h))
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length) :
    ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v :=
  dominating_longest_cycle_of_card_le_four_mul_sub_one_aux hG htri hK5 hn C hC hCge hCmax

/-- Exported component longest-path bound across `|V| ≤ 5 * (κ(G) - 1)`. -/
theorem component_longest_path_le_of_compact [DecidableRel G.Adj]
    (hG : G.Connected) (htri : G.CliqueFree 3)
    (hK5 : 5 ≤ vertexConnectivity G)
    (hn : Fintype.card V ≤ 5 * (vertexConnectivity G - 1))
    (C : List V)
    (hC : 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧ ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h))
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length)
    (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj) (hP2 : 2 ≤ P.length)
    (hPout : ∀ x ∈ P, x ∉ C) :
    4 * vertexConnectivity G + P.length ≤ Fintype.card V + 4 :=
  component_longest_path_le_of_compact_aux hG htri hK5 hn C hC hCge hCmax P hP hP2 hPout

/-- Exported Woodall fixed-point structure `(X, Y)` around any dominating longest cycle `C`
and external vertex `w ∉ C`, delivering `(W1a), (W1b), (W2a), (W2b), (W2c), (W3)` plus open-path
hopping extensions to `X^+ \ Y` and `X^- \ Y`. -/
theorem woodall_fixed_point_properties_of_dom [DecidableRel G.Adj]
    (C : List V)
    (hC : 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧ ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h))
    (hCmax : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length)
    (hdom_all : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length = C.length → ∀ u v : V, u ∉ D → v ∉ D → ¬ G.Adj u v)
    (w : V) (hw : w ∉ C) :
    ∃ (X Y : Finset V),
      X ⊆ C.toFinset ∧ Y ⊆ C.toFinset ∧ Disjoint X Y ∧ w ∉ X ∧ w ∉ Y ∧
      (∀ y ∈ insert w Y, G.neighborFinset y ⊆ X) ∧
      (∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
        C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X ∧
        C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X) ∧
      (∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
        C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X)) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ G.Adj (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)))
                (C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by have := j.isLt; omega)))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ G.Adj (C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)))
                (C[(j.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := j.isLt; omega)))) ∧
      (∀ w' : V, w' ∉ C → w' ≠ w →
        (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
          ¬ (G.Adj w' (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega))) ∧
             G.Adj w' (C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by have := j.isLt; omega))))) ∧
        (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
          ¬ (G.Adj w' (C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega))) ∧
             G.Adj w' (C[(j.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := j.isLt; omega)))))) ∧
      (∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
        C[i1.val]'i1.isLt ∈ X →
        C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ X →
        (∀ s, 1 ≤ s → s ≤ len →
          C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X) →
        C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
        C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
        ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
                 (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
           G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
                 (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
        ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
                 (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
           G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
                 (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))))) ∧
      (∀ i : Fin C.length, C[i.val]'i.isLt ∈ X →
        (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ Y →
          ∃ (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj),
            P.length = C.length + 1 ∧
            P.head hP.1 = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∧
            ∀ z ∈ P, z = w ∨ z ∈ C) ∧
        (C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ Y →
          ∃ (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj),
            P.length = C.length + 1 ∧
            P.head hP.1 = C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∧
            ∀ z ∈ P, z = w ∨ z ∈ C)) :=
  woodall_fixed_point_properties_of_dom_aux C hC hCmax hdom_all w hw

/-- Every connected, 1-tough, triangle-free graph `G` with `5 ≤ κ(G)`, `tree(G) - 2 ≤ κ(G)`,
and `|V| = 3 * κ(G) + 1` has a Hamiltonian path. -/
theorem hamiltonian_path_of_card_eq_three_mul_add_one
    (hG : G.Connected) (hK5 : 5 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (htri : G.CliqueFree 3)
    (hn : Fintype.card V = 3 * vertexConnectivity G + 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  exact hamiltonian_path_of_card_eq_three_mul_add_one_of_dom_aux hG hK5 ht htough htri hn
    (fun C hC hCge hCmax =>
      dominating_longest_cycle_of_card_le_four_mul_sub_one_aux hG htri hK5 (by omega) C hC hCge hCmax)

private theorem exists_longest_cycle_ge_two_mul_connectivity [DecidableRel G.Adj]
    (hG : G.Connected) (htri : G.CliqueFree 3) (hK2 : 2 ≤ vertexConnectivity G) :
    ∃ C : List V, IsSimpleCycle G C ∧ 2 * vertexConnectivity G ≤ C.length ∧
      ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length := by
  classical
  let K := vertexConnectivity G
  have hdeg : ∀ v : V, K ≤ (G.neighborFinset v).card := fun v => connectivity_le_neighbor_card v
  have hex_c : ∃ C : List V, IsSimpleCycle G C ∧ 2 * K ≤ C.length := by
    obtain ⟨C, hC, hge⟩ := exists_cycle_ge_two_mul_deg hG htri (fun v => by have := hdeg v; omega)
    obtain ⟨v0⟩ : Nonempty V := hG.nonempty
    rcases hge v0 with h | ⟨u, hu⟩
    · have := hdeg v0; exact ⟨C, hC, by omega⟩
    · have := hdeg u; exact ⟨C, hC, by omega⟩
  have hlen_le_n : ∀ D : List V, IsSimpleCycle G D → D.length ≤ Fintype.card V := fun D hD => by
    have h1 := List.toFinset_card_of_nodup hD.2.1
    have h2 := card_le_univ D.toFinset
    omega
  let Slen : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun m => ∃ D : List V, IsSimpleCycle G D ∧ D.length = m)
  have hSlen_ne : Slen.Nonempty := by
    obtain ⟨C0, hC0, _⟩ := hex_c
    exact ⟨C0.length, mem_filter.mpr ⟨mem_range.mpr (by have := hlen_le_n C0 hC0; omega), C0, hC0, rfl⟩⟩
  obtain ⟨C, hC, hClen⟩ := (mem_filter.mp (Finset.max'_mem Slen hSlen_ne)).2
  have hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length := by
    intro D hD
    rw [hClen]
    exact Finset.le_max' Slen D.length
      (mem_filter.mpr ⟨mem_range.mpr (by have := hlen_le_n D hD; omega), D, hD, rfl⟩)
  have hCge : 2 * K ≤ C.length := by
    obtain ⟨C0, hC0, h0⟩ := hex_c
    have := hCmax C0 hC0
    omega
  exact ⟨C, hC, hCge, hCmax⟩

end

/-- The dominating sparse 1-tough compact regime (`5 ≤ κ`, `3 * κ + 2 ≤ |V| ≤ 4 * κ - 1`),
equipped with a dominating longest simple cycle of length `≥ 2 * κ`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 5 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ u v : V, G.dist u v ≤ 3) →
    (2 * vertexConnectivity G + 1) * G.indepNum + 2 * vertexConnectivity G + 1 ≤
      Fintype.card V * (vertexConnectivity G + 1) →
    3 * vertexConnectivity G + 2 ≤ Fintype.card V →
    Fintype.card V ≤ 4 * vertexConnectivity G - 1 →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)))) →
    (∃ C : List V, 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
      (∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h)) ∧
      2 * vertexConnectivity G ≤ C.length ∧
      (∀ D : List V, 3 ≤ D.length → D.Nodup → D.IsChain G.Adj →
        (∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) → D.length ≤ C.length) ∧
      ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The ultra-sparse 1-tough compact regime (`5 ≤ κ`, `4 * κ ≤ |V| ≤ 5 * (κ - 1)`),
equipped with a longest simple cycle of length `≥ 2 * κ` and the component longest-path bound
`4 * κ + P.length ≤ |V| + 4`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 5 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ u v : V, G.dist u v ≤ 3) →
    (2 * vertexConnectivity G + 1) * G.indepNum + 2 * vertexConnectivity G + 1 ≤
      Fintype.card V * (vertexConnectivity G + 1) →
    4 * vertexConnectivity G ≤ Fintype.card V →
    Fintype.card V ≤ 5 * (vertexConnectivity G - 1) →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)))) →
    (∃ C : List V, 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
      (∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h)) ∧
      2 * vertexConnectivity G ≤ C.length ∧
      (∀ D : List V, 3 ≤ D.length → D.Nodup → D.IsChain G.Adj →
        (∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) → D.length ≤ C.length) ∧
      ∀ P : List V, P ≠ [] → P.Nodup → P.IsChain G.Adj → 2 ≤ P.length → (∀ x ∈ P, x ∉ C) →
        4 * vertexConnectivity G + P.length ≤ Fintype.card V + 4) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro hdom_sparse hultra_sparse V _ _ G hG hGc hk5 halpha ht htough hbi htri hdiam hds hlo hhi hc5
  by_cases h3k1 : Fintype.card V = 3 * vertexConnectivity G + 1
  · exact hamiltonian_path_of_card_eq_three_mul_add_one hG hk5 ht htough htri h3k1
  · obtain ⟨C, hC, hCge, hCmax⟩ :=
      exists_longest_cycle_ge_two_mul_connectivity hG htri (by omega)
    by_cases h4k : Fintype.card V ≤ 4 * vertexConnectivity G - 1
    · have hdom := dominating_longest_cycle_of_card_le_four_mul_sub_one_aux hG htri hk5 h4k C hC hCge hCmax
      exact hdom_sparse G hG hGc hk5 halpha ht htough hbi htri hdiam hds (by omega) h4k hc5
        ⟨C, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hCge,
          fun D hD1 hD2 hD3 hD4 => hCmax D ⟨hD1, hD2, hD3, hD4⟩, hdom⟩
    · have h4k_ge : 4 * vertexConnectivity G ≤ Fintype.card V := by omega
      have hpath := component_longest_path_le_of_compact_aux hG htri hk5 hhi C hC hCge hCmax
      exact hultra_sparse G hG hGc hk5 halpha ht htough hbi htri hdiam hds h4k_ge hhi hc5
        ⟨C, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hCge,
          fun D hD1 hD2 hD3 hD4 => hCmax D ⟨hD1, hD2, hD3, hD4⟩,
          fun P hP1 hP2 hP3 hP4 hP5 => hpath P ⟨hP1, hP2, hP3⟩ hP4 hP5⟩

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

