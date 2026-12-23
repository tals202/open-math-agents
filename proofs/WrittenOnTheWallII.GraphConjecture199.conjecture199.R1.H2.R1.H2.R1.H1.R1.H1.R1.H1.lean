-- Credit: @tals202
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-
# Proof of the Dense 1-Tough Compact Regime (`H1`) of Conjecture 199

We prove that every connected, 1-tough, triangle-free graph `G` with `5 ≤ κ(G)`,
`largestInducedTreeSize G - 2 ≤ κ(G)`, and `|V| ≤ 3 * κ(G)` has a Hamiltonian path
(in fact, a Hamiltonian cycle).
-/

namespace OMA.H1DenseProof

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/- ### Basic connectivity / degree / tree helpers -/

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | @tail a b _ he ih =>
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

omit [Fintype V] [DecidableEq V] in
private theorem singleton_tree (v : V) : (G.induce ({v} : Set V)).IsTree := by
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem star_isTree (v : V) (S : Finset V)
    (hSi : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hadj : ∀ x ∈ S, G.Adj v x) :
    (G.induce (↑(insert v S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty =>
    have hs : (↑(insert v (∅ : Finset V)) : Set V) = {v} := by ext y; simp
    rw [hs]; exact singleton_tree (G := G) v
  | @insert a S ha ih =>
    have hSi' : (S : Set V).Pairwise (fun x y => ¬ G.Adj x y) :=
      hSi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have hT := ih hSi' (fun x hx => hadj x (mem_insert_of_mem hx))
    have hav : G.Adj a v := (hadj a (mem_insert_self a S)).symm
    have ha_not : a ∉ insert v S := by
      simp only [mem_insert, not_or]
      exact ⟨hav.ne, ha⟩
    have hv_mem : v ∈ insert v S := mem_insert_self v S
    have hnew := hT.induce_insert_of_unique_adj ha_not hv_mem hav (by
      intro y hy hay
      rcases mem_insert.mp hy with rfl | hyS
      · rfl
      · exact (hSi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [insert_comm]

private theorem neighbor_card_le_connectivity_add_one [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (v : V) :
    (G.neighborFinset v).card ≤ vertexConnectivity G + 1 := by
  have hS : (↑(G.neighborFinset v) : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by
    intro a ha b hb hne
    exact isIndepSet_neighborSet_of_triangleFree G htri v
      ((G.mem_neighborFinset v a).mp ha) ((G.mem_neighborFinset v b).mp hb) hne
  have hT := star_isTree v (G.neighborFinset v) hS (fun x hx => (G.mem_neighborFinset v x).mp hx)
  have hcard := card_le_largestInducedTreeSize hT
  have hv : v ∉ G.neighborFinset v := by simp
  rw [card_insert_of_notMem hv] at hcard
  omega

private theorem double_star_bound (u v : V) (huv : G.Adj u v)
    (S T : Finset V)
    (hSi : G.IsIndepSet (S : Set V)) (hTi : G.IsIndepSet (T : Set V))
    (hST : ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ G.Adj x y)
    (hs : ∀ x ∈ S, G.Adj u x ∧ ¬ G.Adj v x)
    (ht' : ∀ y ∈ T, G.Adj v y ∧ ¬ G.Adj u y)
    (hSv : v ∉ S) (hTu : u ∉ T) :
    S.card + T.card + 2 ≤ largestInducedTreeSize G := by
  have hSu : u ∉ S := fun h => (hs u h).1.ne rfl
  have hTv : v ∉ T := fun h => (ht' v h).1.ne rfl
  have hstar := star_isTree u S hSi (fun x hx => (hs x hx).1)
  have hTv' : (G.induce (↑(insert v (insert u S)) : Set V)).IsTree := by
    apply hstar.induce_insert_of_unique_adj (by simp [huv.ne.symm, hSv]) (mem_insert_self u S) huv.symm
    intro y hy hvy
    rcases mem_insert.mp hy with rfl | hyS
    · rfl
    · exact ((hs y hyS).2 hvy).elim
  have hadd : ∀ A : Finset V, A ⊆ T →
      (G.induce (↑(A ∪ insert v (insert u S)) : Set V)).IsTree := by
    intro A hAT
    induction A using Finset.induction_on with
    | empty => rw [Finset.empty_union]; exact hTv'
    | @insert a A ha ih =>
      have hAT' : A ⊆ T := (subset_insert a A).trans hAT
      have hT_prev := ih hAT'
      have haT : a ∈ T := hAT (mem_insert_self a A)
      have ha_not : a ∉ A ∪ insert v (insert u S) := by
        simp only [mem_union, mem_insert, not_or]
        exact ⟨ha, (ht' a haT).1.ne.symm, fun e => hTu (e ▸ haT), fun haS => (hST a haS a haT).1 rfl⟩
      have hv_mem : v ∈ A ∪ insert v (insert u S) := mem_union_right _ (mem_insert_self v _)
      have hnew := hT_prev.induce_insert_of_unique_adj ha_not hv_mem (ht' a haT).1.symm (by
        intro y hy hay
        rcases mem_union.mp hy with hyA | hyrest
        · exact (hTi haT (hAT' hyA) hay.ne hay).elim
        · rcases mem_insert.mp hyrest with rfl | hyuS
          · rfl
          · rcases mem_insert.mp hyuS with rfl | hyS
            · exact ((ht' a haT).2 hay.symm).elim
            · exact ((hST y hyS a haT).2 hay.symm).elim)
      rwa [← insert_union] at hnew
  have htree := hadd T Subset.rfl
  have hcard := card_le_largestInducedTreeSize htree
  have hdisj : Disjoint T (insert v (insert u S)) := by
    apply Finset.disjoint_left.mpr
    intro a haT ha2
    simp only [mem_insert] at ha2
    rcases ha2 with rfl | rfl | haS
    · exact hTv haT
    · exact hTu haT
    · exact (hST a haS a haT).1 rfl
  rw [card_union_of_disjoint hdisj, card_insert_of_notMem (by simp [huv.ne.symm, hSv]),
    card_insert_of_notMem hSu] at hcard
  omega

/- ### Simple paths and simple cycles as lists -/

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

/- ### Cycle gap counting: any two adjacent vertices outside a longest cycle force small `c` -/

private theorem dominating_of_longest_cycle [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (K : ℕ) (hK : 3 ≤ K) (hdeg : ∀ v : V, K ≤ (G.neighborFinset v).card)
    (hn : Fintype.card V ≤ 3 * K)
    (C : List V) (hC : IsSimpleCycle G C) (hCge : 2 * K ≤ C.length)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length) :
    ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v := by
  intro u v huC hvC huv
  let c := C.length
  have hc3 : 3 ≤ c := hC.1
  let Cset : Finset V := C.toFinset
  have hCset_card : Cset.card = c := List.toFinset_card_of_nodup hC.2.1
  have hout_card : (Csetᶜ : Finset V).card = Fintype.card V - c := by
    rw [card_compl, hCset_card]
  have hNu_disj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply Finset.disjoint_left.mpr; intro x h1 h2
    exact isIndepSet_neighborSet_of_triangleFree G htri x
      ((G.mem_neighborFinset u x).mp h1).symm ((G.mem_neighborFinset v x).mp h2).symm huv.ne huv
  have hout_sum : (G.neighborFinset u ∩ Csetᶜ).card + (G.neighborFinset v ∩ Csetᶜ).card ≤ Fintype.card V - c := by
    have hsub : (G.neighborFinset u ∩ Csetᶜ) ∪ (G.neighborFinset v ∩ Csetᶜ) ⊆ Csetᶜ :=
      union_subset inter_subset_right inter_subset_right
    have hc := card_le_card hsub
    rw [card_union_of_disjoint (hNu_disj.mono inter_subset_left inter_subset_left), hout_card] at hc
    exact hc
  have hsplit (z : V) : (G.neighborFinset z).card =
      (G.neighborFinset z ∩ Cset).card + (G.neighborFinset z ∩ Csetᶜ).card := by
    have hdisj : Disjoint (G.neighborFinset z ∩ Cset) (G.neighborFinset z ∩ Csetᶜ) :=
      disjoint_compl_right.mono inter_subset_right inter_subset_right
    have hun : G.neighborFinset z = (G.neighborFinset z ∩ Cset) ∪ (G.neighborFinset z ∩ Csetᶜ) := by
      ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
    have hc := congrArg Finset.card hun
    rwa [card_union_of_disjoint hdisj] at hc
  have hdC_pos (z : V) (hz : z ∉ C) : 1 ≤ (G.neighborFinset z ∩ Cset).card := by
    have hz_out : z ∈ Csetᶜ := mem_compl.mpr (by simpa [Cset] using hz)
    have hsub : G.neighborFinset z ∩ Csetᶜ ⊆ (Csetᶜ).erase z := fun x hx =>
      mem_erase.mpr ⟨((G.mem_neighborFinset z x).mp (mem_inter.mp hx).1).ne.symm, (mem_inter.mp hx).2⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem hz_out, hout_card] at hc
    have := hsplit z; have := hdeg z; omega
  have hdC_sum : 2 * K - (Fintype.card V - c) ≤
      (G.neighborFinset u ∩ Cset).card + (G.neighborFinset v ∩ Cset).card := by
    have := hsplit u; have := hsplit v; have := hdeg u; have := hdeg v; omega
  -- Helper: given an index i where C[i] ~ a and C[(i+1)%c] ~ b with {a, b} = {u, v}, we get a (c+2)-cycle!
  have hno_dist1 : ∀ (i : ℕ) (hi : i < c) (a b : V),
      a ∉ C → b ∉ C → G.Adj a b → G.Adj a C[i] →
      G.Adj b (C[(i + 1) % c]'(Nat.mod_lt _ (by omega))) → False := by
    intro i hi a b haC hbC hab ha1 hb2
    -- Rotate C so C' starts at (i+1)%c and ends at i, then append [a, b]!
    let C' := C.rotate (i + 1)
    have hC'len : C'.length = c := List.length_rotate (l := C) (n := i + 1)
    have hC'nodup : C'.Nodup := List.nodup_rotate.mpr hC.2.1
    have hC'ne : C' ≠ [] := by intro h; rw [h] at hC'len; simp at hC'len; omega
    have hC'mem : ∀ x, x ∈ C' ↔ x ∈ C := fun x => List.mem_rotate
    have hC'get : ∀ j (hj : j < c), C'[j]'(by omega) = C[(j + (i + 1)) % c]'(Nat.mod_lt _ (by omega)) := by
      intro j hj
      dsimp only [C']
      exact List.getElem_rotate (l := C) (n := i + 1) (k := j) (h := by rw [List.length_rotate]; exact hj)
    have hC'chain : C'.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      rw [hC'get j (by omega), hC'get (j + 1) (by omega)]
      have heq : (j + 1 + (i + 1)) % c = (j + (i + 1) + 1) % c := by congr 1; omega
      simpa [heq] using isSimpleCycle_adj_mod hC (j + (i + 1))
    have hC'head : C'.head hC'ne = C[(i + 1) % c]'(Nat.mod_lt _ (by omega)) := by
      rw [List.head_eq_getElem_zero, hC'get 0 (by omega)]; simp
    have hC'last : C'.getLast hC'ne = C[i] := by
      rw [List.getLast_eq_getElem]
      have hidx : C'.length - 1 = c - 1 := by omega
      have hmod : (c - 1 + (i + 1)) % c = i := by
        have : c - 1 + (i + 1) = i + c := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      simpa [hidx, hmod] using hC'get (c - 1) (by omega)
    let D := C' ++ [a, b]
    have hDne : D ≠ [] := by simp [D]
    have hDnodup : D.Nodup := by
      rw [List.nodup_append]
      refine ⟨hC'nodup, by simp [hab.ne], fun x hx y hy => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact fun e => haC ((hC'mem _).mp (e ▸ hx))
      · exact fun e => hbC ((hC'mem _).mp (e ▸ hx))
    have hDchain : D.IsChain G.Adj := by
      apply isChain_append_of_adj hC'chain (by simp [hab]) hC'ne (by simp)
      rw [hC'last]; exact ha1.symm
    have hDlast : D.getLast hDne = b := by simp [D]
    have hDhead : D.head hDne = C'.head hC'ne := by
      simp [D, List.head_append_of_ne_nil hC'ne]
    have hDcyc : IsSimpleCycle G D := ⟨by simp [D, hC'len]; omega, hDnodup, hDchain, hDne, by
      rw [hDlast, hDhead, hC'head]; exact hb2⟩
    have := hCmax D hDcyc
    simp [D, hC'len, c] at this
  -- Similarly, no distance 2 between u and v on C (else (c+1)-cycle)!
  have hno_dist2 : ∀ (i : ℕ) (hi : i < c) (a b : V),
      a ∉ C → b ∉ C → G.Adj a b → G.Adj a C[i] →
      G.Adj b (C[(i + 2) % c]'(Nat.mod_lt _ (by omega))) → False := by
    intro i hi a b haC hbC hab ha1 hb2
    -- Rotate C by (i + 2), take (c - 1) elements: starts at (i+2)%c, ends at i, drops (i+1)%c!
    let C' := (C.rotate (i + 2)).take (c - 1)
    have hC'len : C'.length = c - 1 := by
      rw [List.length_take, List.length_rotate]; omega
    have hC'nodup : C'.Nodup := (List.nodup_rotate.mpr hC.2.1).sublist (List.take_sublist _ _)
    have hC'ne : C' ≠ [] := by intro h; rw [h] at hC'len; simp at hC'len; omega
    have hC'mem : ∀ x, x ∈ C' → x ∈ C := fun x hx =>
      List.mem_rotate.mp (List.mem_of_mem_take hx)
    have hC'get : ∀ j (hj : j < c - 1), C'[j]'(by omega) = C[(j + (i + 2)) % c]'(Nat.mod_lt _ (by omega)) := by
      intro j hj
      rw [List.getElem_take, List.getElem_rotate]
    have hC'chain : C'.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      rw [hC'get j (by omega), hC'get (j + 1) (by omega)]
      have heq : (j + 1 + (i + 2)) % c = (j + (i + 2) + 1) % c := by congr 1; omega
      simpa [heq] using isSimpleCycle_adj_mod hC (j + (i + 2))
    have hC'head : C'.head hC'ne = C[(i + 2) % c]'(Nat.mod_lt _ (by omega)) := by
      rw [List.head_eq_getElem_zero, hC'get 0 (by omega)]; simp
    have hC'last : C'.getLast hC'ne = C[i] := by
      rw [List.getLast_eq_getElem]
      have hidx : C'.length - 1 = c - 2 := by omega
      have hmod : (c - 2 + (i + 2)) % c = i := by
        have : c - 2 + (i + 2) = i + c := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      simpa [hidx, hmod] using hC'get (c - 2) (by omega)
    let D := C' ++ [a, b]
    have hDne : D ≠ [] := by simp [D]
    have hDnodup : D.Nodup := by
      rw [List.nodup_append]
      refine ⟨hC'nodup, by simp [hab.ne], fun x hx y hy => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact fun e => haC (hC'mem _ (e ▸ hx))
      · exact fun e => hbC (hC'mem _ (e ▸ hx))
    have hDchain : D.IsChain G.Adj := by
      apply isChain_append_of_adj hC'chain (by simp [hab]) hC'ne (by simp)
      rw [hC'last]; exact ha1.symm
    have hDlast : D.getLast hDne = b := by simp [D]
    have hDhead : D.head hDne = C'.head hC'ne := by
      simp [D, List.head_append_of_ne_nil hC'ne]
    have hDcyc : IsSimpleCycle G D := ⟨by simp [D, hC'len]; omega, hDnodup, hDchain, hDne, by
      rw [hDlast, hDhead, hC'head]; exact hb2⟩
    have := hCmax D hDcyc
    simp [D, hC'len, c] at this; omega
  -- Now count indices on C: Iu = {i < c | u ~ C[i]}, Iv = {i < c | v ~ C[i]}
  let Iu : Finset ℕ := (Finset.range c).filter (fun i => ∃ hi : i < c, G.Adj u C[i])
  let Iv : Finset ℕ := (Finset.range c).filter (fun i => ∃ hi : i < c, G.Adj v C[i])
  have hIu_card : Iu.card = (G.neighborFinset u ∩ Cset).card := by
    refine Finset.card_bij (fun i hi => C[i]'((mem_filter.mp hi).2.choose)) ?_ ?_ ?_
    · intro i hi; obtain ⟨hi', ha⟩ := (mem_filter.mp hi).2
      exact mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr ha, List.mem_toFinset.mpr (List.getElem_mem hi')⟩
    · intro i₁ h1 i₂ h2 heq
      exact (List.Nodup.getElem_inj_iff hC.2.1).mp heq
    · intro x hx
      have hxC : x ∈ C := List.mem_toFinset.mp (mem_inter.mp hx).2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxC
      exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hi, (G.mem_neighborFinset u _).mp (mem_inter.mp hx).1⟩, rfl⟩
  have hIv_card : Iv.card = (G.neighborFinset v ∩ Cset).card := by
    refine Finset.card_bij (fun i hi => C[i]'((mem_filter.mp hi).2.choose)) ?_ ?_ ?_
    · intro i hi; obtain ⟨hi', ha⟩ := (mem_filter.mp hi).2
      exact mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr ha, List.mem_toFinset.mpr (List.getElem_mem hi')⟩
    · intro i₁ h1 i₂ h2 heq
      exact (List.Nodup.getElem_inj_iff hC.2.1).mp heq
    · intro x hx
      have hxC : x ∈ C := List.mem_toFinset.mp (mem_inter.mp hx).2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxC
      exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hi, (G.mem_neighborFinset v _).mp (mem_inter.mp hx).1⟩, rfl⟩
  have hIuv_disj : Disjoint Iu Iv := by
    apply Finset.disjoint_left.mpr; intro i h1 h2
    obtain ⟨hi1, ha1⟩ := (mem_filter.mp h1).2; obtain ⟨_, ha2⟩ := (mem_filter.mp h2).2
    exact isIndepSet_neighborSet_of_triangleFree G htri C[i] ha1.symm ha2.symm huv.ne huv
  let Iuv := Iu ∪ Iv
  have hIuv_sub : Iuv ⊆ Finset.range c := union_subset (filter_subset _ _) (filter_subset _ _)
  have hIuv_card : Iuv.card = Iu.card + Iv.card := card_union_of_disjoint hIuv_disj
  have hstep_not_in : ∀ i ∈ Iuv, (i + 1) % c ∉ Iuv := by
    intro i hi h1
    rcases mem_union.mp hi with hiU | hiV <;> rcases mem_union.mp h1 with h1U | h1V
    · obtain ⟨hi', ha1⟩ := (mem_filter.mp hiU).2; obtain ⟨_, ha2⟩ := (mem_filter.mp h1U).2
      have hst : G.Adj C[i] (C[(i + 1) % c]'(Nat.mod_lt _ (by omega))) := by
        have h := isSimpleCycle_adj_mod hC i
        have hi_mod : i % C.length = i := Nat.mod_eq_of_lt hi'
        simpa [c, hi_mod] using h
      exact isIndepSet_neighborSet_of_triangleFree G htri u ha1 ha2 hst.ne hst
    · obtain ⟨hi', ha1⟩ := (mem_filter.mp hiU).2; obtain ⟨_, ha2⟩ := (mem_filter.mp h1V).2
      exact hno_dist1 i hi' u v huC hvC huv ha1 ha2
    · obtain ⟨hi', ha1⟩ := (mem_filter.mp hiV).2; obtain ⟨_, ha2⟩ := (mem_filter.mp h1U).2
      exact hno_dist1 i hi' v u hvC huC huv.symm ha1 ha2
    · obtain ⟨hi', ha1⟩ := (mem_filter.mp hiV).2; obtain ⟨_, ha2⟩ := (mem_filter.mp h1V).2
      have hst : G.Adj C[i] (C[(i + 1) % c]'(Nat.mod_lt _ (by omega))) := by
        have h := isSimpleCycle_adj_mod hC i
        have hi_mod : i % C.length = i := Nat.mod_eq_of_lt hi'
        simpa [c, hi_mod] using h
      exact isIndepSet_neighborSet_of_triangleFree G htri v ha1 ha2 hst.ne hst
  -- Find two extra empty slots (one after a U->V transition and one after a V->U transition)!
  -- Specifically: every i in Iuv maps to (i+1)%c outside Iuv; we need 2 MORE elements of range c outside Iuv ∪ Iuv^+!
  let Iuv_plus : Finset ℕ := Iuv.image (fun i => (i + 1) % c)
  have hplus_card : Iuv_plus.card = Iuv.card := by
    apply card_image_of_injOn
    intro a ha b hb heq
    have ha' : a < c := mem_range.mp (hIuv_sub ha)
    have hb' : b < c := mem_range.mp (hIuv_sub hb)
    have hsub : ∀ x < c, ((x + 1) % c + (c - 1)) % c = x := by
      intro x hx
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : x + 1 + (c - 1) = x + c := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    dsimp only at heq
    rw [← hsub a ha', ← hsub b hb', heq]
  have hplus_disj : Disjoint Iuv Iuv_plus := by
    apply Finset.disjoint_left.mpr; intro x hx1 hx2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx2
    exact hstep_not_in i hi hx1
  -- Show there exist at least 2 distinct elements in (range c) \ (Iuv ∪ Iuv_plus):
  -- For any i ∈ Iu whose next Iuv-element is in Iv, (i+2)%c is outside Iuv ∪ Iuv_plus!
  -- Let next_gap(i) = smallest d ≥ 1 such that (i + d) % c ∈ Iuv.
  -- Since Iu and Iv are both nonempty, there exists i1 ∈ Iu with next in Iv, and i2 ∈ Iv with next in Iu!
  have hIu_ne : Iu.Nonempty := by rw [← card_pos, hIu_card]; exact hdC_pos u huC
  have hIv_ne : Iv.Nonempty := by rw [← card_pos, hIv_card]; exact hdC_pos v hvC
  -- Existence of a U->V transition: start at u0 ∈ Iu and step by next element in Iuv until hitting Iv!
  have hex_trans : ∀ (A B : Finset ℕ), A.Nonempty → B.Nonempty →
      A ∪ B = Iuv → Disjoint A B →
      ∃ i ∈ A, ∃ d : ℕ, 1 ≤ d ∧ d < c ∧ (i + d) % c ∈ B ∧
        ∀ m, 1 ≤ m → m < d → (i + m) % c ∉ Iuv := by
    intro A B hAne hBne hAB hABd
    obtain ⟨b0, hb0⟩ := hBne
    -- For each a ∈ A, let dist_to_B(a) = min {d ≥ 1 | (a + d) % c ∈ B} (≤ c - 1 since b0 ∈ B)
    have hex_d : ∀ a ∈ A, ∃ d, 1 ≤ d ∧ d < c ∧ (a + d) % c ∈ B := by
      intro a ha
      have ha' : a < c := mem_range.mp (hIuv_sub (hAB ▸ mem_union_left B ha))
      have hb' : b0 < c := mem_range.mp (hIuv_sub (hAB ▸ mem_union_right A hb0))
      have hne : a ≠ b0 := fun e => Finset.disjoint_left.mp hABd ha (e ▸ hb0)
      by_cases hlt : a < b0
      · exact ⟨b0 - a, by omega, by omega, by rwa [Nat.add_sub_cancel' (by omega), Nat.mod_eq_of_lt hb']⟩
      · refine ⟨c + b0 - a, by omega, by omega, ?_⟩
        have heq : a + (c + b0 - a) = b0 + c := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hb']; exact hb0
    -- Take (a, d) with minimal d among all a ∈ A!
    let Dset : Finset ℕ := (Finset.range c).filter (fun d => 1 ≤ d ∧ ∃ a ∈ A, (a + d) % c ∈ B)
    have hDne : Dset.Nonempty := by
      obtain ⟨a0, ha0⟩ := hAne
      obtain ⟨d0, hd1, hdc, hdb⟩ := hex_d a0 ha0
      exact ⟨d0, mem_filter.mpr ⟨mem_range.mpr hdc, hd1, a0, ha0, hdb⟩⟩
    let dmin := Dset.min' hDne
    have hdmin_mem := Finset.min'_mem Dset hDne
    have hdmin_lt : dmin < c := mem_range.mp (mem_filter.mp hdmin_mem).1
    have hdmin_ge1 : 1 ≤ dmin := (mem_filter.mp hdmin_mem).2.1
    obtain ⟨a, haA, hab⟩ := (mem_filter.mp hdmin_mem).2.2
    refine ⟨a, haA, dmin, hdmin_ge1, hdmin_lt, hab, fun m hm1 hmd hm_in => ?_⟩
    rcases mem_union.mp (hAB.symm ▸ hm_in) with hmA | hmB
    · have hlt_d : dmin - m < dmin := by omega
      have hmem' : dmin - m ∈ Dset := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, (a + m) % c, hmA, ?_⟩
        have heq : ((a + m) % c + (dmin - m)) % c = (a + dmin) % c := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        rwa [heq]
      exact absurd (Finset.min'_le Dset (dmin - m) hmem') (by omega)
    · have hmem' : m ∈ Dset := mem_filter.mpr ⟨mem_range.mpr (by omega), hm1, a, haA, hmB⟩
      exact absurd (Finset.min'_le Dset m hmem') (by omega)
  obtain ⟨i1, hi1U, d1, hd1_1, hd1_lt, h1B, h1mid⟩ :=
    hex_trans Iu Iv hIu_ne hIv_ne rfl hIuv_disj
  obtain ⟨i2, hi2V, d2, hd2_1, hd2_lt, h2A, h2mid⟩ :=
    hex_trans Iv Iu hIv_ne hIu_ne (union_comm Iv Iu) hIuv_disj.symm
  have hd1_ge3 : 3 ≤ d1 := by
    by_contra! hlt3
    have hi1' : i1 < c := mem_range.mp (hIuv_sub (mem_union_left Iv hi1U))
    obtain ⟨_, ha1⟩ := (mem_filter.mp hi1U).2
    obtain ⟨_, hb1⟩ := (mem_filter.mp h1B).2
    have hcase : d1 = 1 ∨ d1 = 2 := by omega
    rcases hcase with rfl | rfl
    · exact hno_dist1 i1 hi1' u v huC hvC huv ha1 hb1
    · exact hno_dist2 i1 hi1' u v huC hvC huv ha1 hb1
  have hd2_ge3 : 3 ≤ d2 := by
    by_contra! hlt3
    have hi2' : i2 < c := mem_range.mp (hIuv_sub (mem_union_right Iu hi2V))
    obtain ⟨_, ha2⟩ := (mem_filter.mp hi2V).2
    obtain ⟨_, hb2⟩ := (mem_filter.mp h2A).2
    have hcase : d2 = 1 ∨ d2 = 2 := by omega
    rcases hcase with rfl | rfl
    · exact hno_dist1 i2 hi2' v u hvC huC huv.symm ha2 hb2
    · exact hno_dist2 i2 hi2' v u hvC huC huv.symm ha2 hb2
  let e1 := (i1 + 2) % c
  let e2 := (i2 + 2) % c
  have he1_not : e1 ∉ Iuv ∪ Iuv_plus := by
    intro h
    rcases mem_union.mp h with h1 | h2
    · exact h1mid 2 (by omega) (by omega) h1
    · obtain ⟨j, hj, hjeq⟩ := mem_image.mp h2
      have hj_eq : j = (i1 + 1) % c := by
        have hj' : j < c := mem_range.mp (hIuv_sub hj)
        have h1' : (i1 + 1) % c < c := Nat.mod_lt _ (by omega)
        have hmod : ((i1 + 1) % c + 1) % c = e1 := by
          dsimp [e1]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq2 : (j + 1) % c = ((i1 + 1) % c + 1) % c := hjeq.trans hmod.symm
        by_cases ha : j + 1 < c <;> by_cases hb : (i1 + 1) % c + 1 < c
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq2; omega
        · have : (i1 + 1) % c + 1 = c := by omega
          rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at heq2; omega
        · have : j + 1 = c := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at heq2; omega
        · omega
      exact h1mid 1 (by omega) (by omega) (hj_eq ▸ hj)
  have he2_not : e2 ∉ Iuv ∪ Iuv_plus := by
    intro h
    rcases mem_union.mp h with h1 | h2
    · exact h2mid 2 (by omega) (by omega) h1
    · obtain ⟨j, hj, hjeq⟩ := mem_image.mp h2
      have hj_eq : j = (i2 + 1) % c := by
        have hj' : j < c := mem_range.mp (hIuv_sub hj)
        have h2' : (i2 + 1) % c < c := Nat.mod_lt _ (by omega)
        have hmod : ((i2 + 1) % c + 1) % c = e2 := by
          dsimp [e2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq2 : (j + 1) % c = ((i2 + 1) % c + 1) % c := hjeq.trans hmod.symm
        by_cases ha : j + 1 < c <;> by_cases hb : (i2 + 1) % c + 1 < c
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq2; omega
        · have : (i2 + 1) % c + 1 = c := by omega
          rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at heq2; omega
        · have : j + 1 = c := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at heq2; omega
        · omega
      exact h2mid 1 (by omega) (by omega) (hj_eq ▸ hj)
  have he12_ne : e1 ≠ e2 := by
    intro heq
    have hi1' : i1 < c := mem_range.mp (hIuv_sub (mem_union_left Iv hi1U))
    have hi2' : i2 < c := mem_range.mp (hIuv_sub (mem_union_right Iu hi2V))
    have hi12 : i1 = i2 := by
      have h1 : (i1 + 2) % c = (i2 + 2) % c := heq
      have hsub1 : ((i1 + 2) % c + (c - 2)) % c = i1 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i1 + 2 + (c - 2) = i1 + c := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi1']
      have hsub2 : ((i2 + 2) % c + (c - 2)) % c = i2 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : i2 + 2 + (c - 2) = i2 + c := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi2']
      rw [← hsub1, ← hsub2, h1]
    exact Finset.disjoint_left.mp hIuv_disj hi1U (hi12 ▸ hi2V)
  have hsub_all : insert e1 (insert e2 (Iuv ∪ Iuv_plus)) ⊆ Finset.range c := by
    refine insert_subset (mem_range.mpr (Nat.mod_lt _ (by omega)))
      (insert_subset (mem_range.mpr (Nat.mod_lt _ (by omega)))
        (union_subset hIuv_sub (fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact mem_range.mpr (Nat.mod_lt _ (by omega)))))
  have hcard_all := card_le_card hsub_all
  rw [card_insert_of_notMem (by simp [he12_ne, he1_not]),
    card_insert_of_notMem he2_not, card_union_of_disjoint hplus_disj,
    hplus_card, card_range] at hcard_all
  have hc_len_eq : C.length = c := rfl
  have hc_le_n : c ≤ Fintype.card V := hCset_card ▸ card_le_univ Cset
  omega

/- ### Master Woodall Hopping Lemma on a simple path `L` -/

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

private lemma woodall_inv [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (K : ℕ) (hK : 3 ≤ K) (hdeg : ∀ v : V, K ≤ (G.neighborFinset v).card)
    (hn : Fintype.card V ≤ 3 * K)
    (C : List V) (hC : IsSimpleCycle G C) (hCge : 2 * K ≤ C.length)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C) :
    ∀ k, 1 ≤ k →
      woodallX G C w k ⊆ C.toFinset ∧
      (∀ j, j < k → Disjoint (woodallY G C w j) (woodallX G C w k)) ∧
      (∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ woodallX G C w k ∧
        C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ woodallX G C w k)) := by
  have hdom_all : ∀ D : List V, IsSimpleCycle G D → D.length = C.length →
      ∀ u v : V, u ∉ D → v ∉ D → ¬ G.Adj u v := fun D hD hDlen =>
    dominating_of_longest_cycle htri K hK hdeg hn D hD (by omega)
      (fun D' hD' => by have := hCmax D' hD'; omega)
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

/-- Complete Woodall fixed-point structure `(X, Y)` around a longest cycle `C` and external vertex `w ∉ C`,
delivering all six Woodall corollaries `(W1a), (W1b), (W2a), (W2b), (W2c), (W3)`. -/
private theorem woodall_fixed_point_properties [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (K : ℕ) (hK : 3 ≤ K) (hdeg : ∀ v : V, K ≤ (G.neighborFinset v).card)
    (hn : Fintype.card V ≤ 3 * K)
    (C : List V) (hC : IsSimpleCycle G C) (hCge : 2 * K ≤ C.length)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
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
                 (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))))) := by
  obtain ⟨k0, _, hfix⟩ := exists_fixed_point_finset (woodallY G C w) (woodallY_mono C w)
  let X := woodallX G C w (k0 + 1)
  let Y := (woodallY G C w k0).erase w
  obtain ⟨hXsub, hYXdisj, hW1b⟩ := woodall_inv htri K hK hdeg hn C hC hCge hCmax w hw (k0 + 1) (by omega)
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
      woodall_W3_aux C hC hCmax w hw k0 hYXdisj hYiff i1 len m hlen2 hlm hmc hx1 hx2 hseg hm hm1⟩

/- ### Helper inequalities: no-consecutive bound, Mantel's theorem, and `r_2 = 0` arithmetic -/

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

private lemma r2_zero_arith (K k q r s t : ℕ)
    (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k)
    (ht : 1 ≤ t) (hs : 3 * r ≤ s) (hn : k + q + s + t ≤ 3 * K)
    (hDS : 2 * (q + 1) * r ≤ r * K + (k - K) + 2 * (q + 1) * (k - K))
    (hMantel : 2 * K * s ≤ 2 * r * K + 2 * (k - K) + s * s + (t - 1) * (s + r)) :
    False := by
  set d : ℤ := (k : ℤ) - (K : ℤ)
  set B : ℤ := (s : ℤ) - 3 * (r : ℤ)
  set A : ℤ := (K : ℤ) - 2 * (r : ℤ) - 2 * d - (t : ℤ)
  have hd0 : 0 ≤ d := by omega
  have hB0 : 0 ≤ B := by omega
  have hBA : B ≤ A := by omega
  have hA0 : 0 ≤ A := le_trans hB0 hBA
  have hqZ : (q : ℤ) = (r : ℤ) + 3 * d + A + (t : ℤ) := by omega
  have hKZ : (K : ℤ) = 2 * (r : ℤ) + 2 * d + A + (t : ℤ) := by omega
  have hsZ : (s : ℤ) = 3 * (r : ℤ) + B := by omega
  have hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have htZ : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤
      (r : ℤ) * (K : ℤ) + d + 2 * ((q : ℤ) + 1) * d := by
    have h2 : (2 * (q + 1) * r : ℤ) ≤ (r * K + (k - K) + 2 * (q + 1) * (k - K) : ℤ) := by
      exact_mod_cast hDS
    have hsub : ((k - K : ℕ) : ℤ) = d := by omega
    simpa [hsub] using h2
  have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d + (s : ℤ) * (s : ℤ) + ((t : ℤ) - 1) * ((s : ℤ) + (r : ℤ)) := by
    have h3 : (2 * K * s : ℤ) ≤
        (2 * r * K + 2 * (k - K) + s * s + (t - 1) * (s + r) : ℤ) := by exact_mod_cast hMantel
    have hsub1 : ((k - K : ℕ) : ℤ) = d := by omega
    have hsub2 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    simpa [hsub1, hsub2] using h3
  have hid1 : 2 * ((q : ℤ) + 1) * (r : ℤ) - ((r : ℤ) * (K : ℤ) + d + 2 * ((q : ℤ) + 1) * d) =
      ((r : ℤ) - 2 * d) * (A + (t : ℤ)) + 2 * d * (r : ℤ) + 2 * (r : ℤ) - (6 * d * d + 3 * d) := by
    rw [hqZ, hKZ]; ring
  have h1 : ((r : ℤ) - 2 * d) * (A + (t : ℤ)) + 2 * d * (r : ℤ) + 2 * (r : ℤ) ≤
      6 * d * d + 3 * d := by linarith
  have hd1 : 1 ≤ d := by
    by_contra! hdle
    have hd0' : d = 0 := by omega
    rw [hd0'] at h1
    have : 0 < (r : ℤ) * (A + (t : ℤ)) := mul_pos (by linarith) (by linarith)
    linarith
  have hr_lt : (r : ℤ) < 3 * d := by
    by_contra! hrge
    have hmul1 : d * (1 : ℤ) ≤ ((r : ℤ) - 2 * d) * (A + (t : ℤ)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hmul2 : 2 * d * (3 * d) ≤ 2 * d * (r : ℤ) :=
      mul_le_mul_of_nonneg_left hrge (by linarith)
    linarith
  have hid2 : (2 * (r : ℤ) * (K : ℤ) + 2 * d + (s : ℤ) * (s : ℤ) + ((t : ℤ) - 1) * ((s : ℤ) + (r : ℤ))) -
      2 * (K : ℤ) * (s : ℤ) =
      ((r : ℤ) * (r : ℤ) + 2 * d) - (8 * d * (r : ℤ) + 4 * (r : ℤ)) -
      2 * (r : ℤ) * (2 * A - B) - B * (2 * A - B) - 4 * d * B - (t : ℤ) * B - B := by
    rw [hKZ, hsZ]; ring
  have h2AB : 0 ≤ 2 * A - B := by linarith
  have hmul1 : 0 ≤ (r : ℤ) * (2 * A - B) := mul_nonneg (by linarith) h2AB
  have hmul2 : 0 ≤ B * (2 * A - B) := mul_nonneg hB0 h2AB
  have hmul3 : 0 ≤ d * B := mul_nonneg hd0 hB0
  have hmul4 : 0 ≤ (t : ℤ) * B := mul_nonneg (by linarith) hB0
  have h3 : 8 * d * (r : ℤ) + 4 * (r : ℤ) ≤ (r : ℤ) * (r : ℤ) + 2 * d := by linarith
  have hsq : (r : ℤ) * (r : ℤ) ≤ (r : ℤ) * (3 * d) :=
    mul_le_mul_of_nonneg_left (le_of_lt hr_lt) (by linarith)
  have h2d : 2 * d ≤ (r : ℤ) * d := mul_le_mul_of_nonneg_right hrZ hd0
  linarith

/- ### Segment decomposition around `(C, X, Y)` and elimination of `r_2(X) = 0` -/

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

private theorem exists_size2_segment [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (hn : Fintype.card V ≤ 3 * vertexConnectivity G)
    (C : List V) (hC : IsSimpleCycle G C) (w : V) (hw : w ∉ C)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)) :
    ∃ i0 : Fin C.length, C[i0.val]'i0.isLt ∈ X ∧ segLen C X i0 = 2 := by
  classical
  let K := vertexConnectivity G
  have hK_le_X : K ≤ X.card := by
    calc K ≤ (G.neighborFinset w).card := connectivity_le_neighbor_card w
      _ ≤ X.card := card_le_card (hNsub w (mem_insert_self w Y))
  have hX2 : 2 ≤ X.card := by omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W := univ \ C.toFinset
  let W' := W.erase w
  obtain ⟨hIX_card, _, hIX_sum, hS_eq, hS_card, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX.card = X.card at hIX_card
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
        have hpos : 0 < IX_S.card := by omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        exact ⟨segL C i, hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩⟩) (by omega)
    omega
  have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simpa using hw⟩
  have ht1 : 1 ≤ W.card := Finset.card_pos.mpr ⟨w, hwW⟩
  have hW'_card : W'.card = W.card - 1 := card_erase_of_mem hwW
  have hcard_all : X.card + Y.card + S.card + W.card = Fintype.card V := by
    have h1 : S.card + (X ∪ Y).card = C.toFinset.card :=
      card_sdiff_add_card_eq_card (union_subset hXsub hYsub)
    have h2 : W.card + C.toFinset.card = (univ : Finset V).card :=
      card_sdiff_add_card_eq_card (subset_univ C.toFinset)
    rw [card_union_of_disjoint hdisjXY] at h1
    rw [card_univ] at h2
    omega
  -- Edge count eXS = ∑ u ∈ S, d_X(u) = ∑ x ∈ X, d_S(x)
  let eXS := ∑ u ∈ S, (G.neighborFinset u ∩ X).card
  have heXS_swap : eXS = ∑ x ∈ X, (G.neighborFinset x ∩ S).card := by
    have h1 : ∀ u ∈ S, (G.neighborFinset u ∩ X).card = ∑ x ∈ X, if G.Adj u x then 1 else 0 := by
      intro u _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ x ∈ X, (G.neighborFinset x ∩ S).card = ∑ u ∈ S, if G.Adj u x then 1 else 0 := by
      intro x _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    dsimp only [eXS]
    rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun x hx => (h2 x hx).symm]
  have heXY_lb : (Y.card + 1) * K ≤ ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card := by
    have hswap : ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
        ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := by
      have h1 : ∀ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
          ∑ y ∈ insert w Y, if G.Adj x y then 1 else 0 := by
        intro x _; rw [← card_filter]; congr 1; ext y; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ y ∈ insert w Y, (G.neighborFinset y ∩ X).card =
          ∑ x ∈ X, if G.Adj x y then 1 else 0 := by
        intro y _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun y hy => (h2 y hy).symm]
    rw [hswap]
    calc (Y.card + 1) * K = (insert w Y).card * K := by rw [card_insert_of_notMem hwY]
      _ = ∑ _y ∈ insert w Y, K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := sum_le_sum fun y hy => by
          rw [inter_eq_left.mpr (hNsub y hy)]; exact connectivity_le_neighbor_card y
  have heXS_ub : eXS ≤ IX_S.card * K + (X.card - K) := by
    have htot : ∑ x ∈ X, (G.neighborFinset x ∩ S).card +
        ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card ≤ X.card * (K + 1) := by
      rw [← sum_add_distrib]
      calc ∑ x ∈ X, ((G.neighborFinset x ∩ S).card + (G.neighborFinset x ∩ insert w Y).card)
          ≤ ∑ x ∈ X, (G.neighborFinset x).card := sum_le_sum fun x _ => by
            have hd : Disjoint (G.neighborFinset x ∩ S) (G.neighborFinset x ∩ insert w Y) := by
              rw [Finset.disjoint_left]
              intro z h1 h2
              rcases mem_insert.mp (mem_inter.mp h2).2 with rfl | hzY
              · exact hwS (mem_inter.mp h1).2
              · exact Finset.disjoint_left.mp hdisjYS hzY (mem_inter.mp h1).2
            rw [← card_union_of_disjoint hd]
            exact card_le_card (union_subset inter_subset_left inter_subset_left)
        _ ≤ ∑ _x ∈ X, (K + 1) := sum_le_sum fun x _ => neighbor_card_le_connectivity_add_one htri ht x
        _ = X.card * (K + 1) := by rw [sum_const, smul_eq_mul]
    rw [heXS_swap]
    have hmul : X.card * (K + 1) = (Y.card + 1) * K + IX_S.card * K + (X.card - K) := by
      have h1 : (IX_S.card + Y.card) * K = X.card * K := by rw [hIX_sum]
      have h2 : X.card * (K + 1) = X.card * K + X.card := by ring
      have h3 : (Y.card + 1) * K + IX_S.card * K = (IX_S.card + Y.card) * K + K := by ring
      omega
    omega
  -- Double-star lower bound on eXS via L_seg and R_seg
  have hsub_lb : ∀ T : Finset V, T ⊆ X → T.card = IX_S.card →
      (Y.card + 1) * IX_S.card ≤
        (∑ x ∈ T, (G.neighborFinset x ∩ insert w Y).card) + (Y.card + 1) * (X.card - K) := by
    intro T hTX hTcard
    have hswap : ∑ x ∈ T, (G.neighborFinset x ∩ insert w Y).card =
        ∑ y ∈ insert w Y, (G.neighborFinset y ∩ T).card := by
      have h1 : ∀ x ∈ T, (G.neighborFinset x ∩ insert w Y).card =
          ∑ y ∈ insert w Y, if G.Adj x y then 1 else 0 := by
        intro x _; rw [← card_filter]; congr 1; ext y; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ y ∈ insert w Y, (G.neighborFinset y ∩ T).card =
          ∑ x ∈ T, if G.Adj x y then 1 else 0 := by
        intro y _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun y hy => (h2 y hy).symm]
    rw [hswap]
    have h1 : ∀ y ∈ insert w Y, IX_S.card ≤ (G.neighborFinset y ∩ T).card + (X.card - K) := by
      intro y hy
      have hny : G.neighborFinset y ⊆ X := hNsub y hy
      have hdeg_y : K ≤ (G.neighborFinset y).card := connectivity_le_neighbor_card y
      have hsplit : (G.neighborFinset y ∩ T).card + (G.neighborFinset y \ T).card = (G.neighborFinset y).card :=
        card_inter_add_card_sdiff _ _
      have hsdiff_le : (G.neighborFinset y \ T).card ≤ (X \ T).card :=
        card_le_card (sdiff_subset_sdiff hny Subset.rfl)
      have hXT : (X \ T).card + T.card = X.card := card_sdiff_add_card_eq_card hTX
      omega
    have hsum := sum_le_sum h1
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, card_insert_of_notMem hwY] at hsum
    exact hsum
  let TL := IX_S.image (fun i : Fin C.length => C[i.val]'i.isLt)
  let TR := IX_S.image (fun i : Fin C.length => C[(nextX C X i).val]'(nextX C X i).isLt)
  have hTL_sub : TL ⊆ X := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp (mem_filter.mp hi).1).2
  have hTR_sub : TR ⊆ X := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (arcLen_spec hXsub hX2 i).2.2.1
  have hTL_card : TL.card = IX_S.card :=
    card_image_of_injective _ (fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  have hTR_card : TR.card = IX_S.card := by
    apply card_image_of_injOn
    intro a ha b hb heq
    have h1 := Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)
    exact nextX_injOn hXsub hX2 (mem_filter.mp (mem_coe.mp ha)).1 (mem_filter.mp (mem_coe.mp hb)).1 h1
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
      ∑ i ∈ IX_S, (G.neighborFinset (segR C X i) ∩ X).card ≤ eXS := by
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
  have hDS : 2 * (Y.card + 1) * IX_S.card ≤
      IX_S.card * K + (X.card - K) + 2 * (Y.card + 1) * (X.card - K) := by
    have h1 := hsub_lb TL hTL_sub hTL_card
    have h2 := hsub_lb TR hTR_sub hTR_card
    have hm1 : 2 * ((Y.card + 1) * IX_S.card) = 2 * (Y.card + 1) * IX_S.card := by ring
    have hm2 : 2 * ((Y.card + 1) * (X.card - K)) = 2 * (Y.card + 1) * (X.card - K) := by ring
    linarith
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
  exact r2_zero_arith K X.card Y.card IX_S.card S.card W.card
    hK_le_X hr2 hIX_sum ht1 h3r (by omega) hDS hMantel


/- ### Case `r_2(X) ≥ 1`: size-2 segment tightness, elimination of size-3 segments, `t ≥ 2`, and tournament -/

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

private lemma size2_seg_tightness [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (hn : Fintype.card V ≤ 3 * vertexConnectivity G)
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
    X.card = K ∧
    G.neighborFinset w = X ∧
    Fintype.card V = 3 * K ∧
    (G.neighborFinset a0).card = K ∧
    (G.neighborFinset b0).card = K ∧
    (∀ x ∈ X, (G.Adj a0 x ∨ G.Adj b0 x) ∧ ¬ (G.Adj a0 x ∧ G.Adj b0 x)) ∧
    (∀ w' ∈ W', (G.Adj w' a0 ∨ G.Adj w' b0) ∧ ¬ (G.Adj w' a0 ∧ G.Adj w' b0)) ∧
    (∀ j ∈ IX_S.erase i0, (segLen C X j = 2 ∨ segLen C X j = 3) ∧
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) =
        segLen C X j + segLen C X j % 2 ∧
      (segLen C X j = 3 →
        (G.Adj a0 (segL C j) ∨ G.Adj b0 (segL C j)) ∧
        (G.Adj a0 (segR C X j) ∨ G.Adj b0 (segR C X j)))) := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let K := vertexConnectivity G
  change Fintype.card V ≤ 3 * K at hn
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
  -- Helper: no two consecutive vertices of openArc C X j are adjacent to {a0, b0}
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
  -- Split deg(a0) + deg(b0)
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
  have hrest_sum_le1 : ∑ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) ≤
      ∑ j ∈ IX_S.erase i0, (segLen C X j + segLen C X j % 2) :=
    sum_le_sum hper_j
  have hrest_sum_le2 : ∑ j ∈ IX_S.erase i0, (segLen C X j + segLen C X j % 2) ≤
      ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) :=
    sum_le_sum fun j hj => by
      have h2 : 2 ≤ segLen C X j := (mem_filter.mp (mem_erase.mp hj).2).2
      omega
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
  have h2_ab : 4 * K ≤ 2 * X.card + 2 * W'.card + 4 +
      ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) := by linarith
  have hbound : 2 * X.card + 2 * W'.card + 4 +
      ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) ≤ 2 * (Fintype.card V - X.card) := by omega
  have hX_eq_K : X.card = K := by omega
  have hN_eq_X : G.neighborFinset w = X :=
    eq_of_subset_of_card_le (hNsub w (mem_insert_self w Y)) (by
      have : K ≤ (G.neighborFinset w).card := connectivity_le_neighbor_card w
      omega)
  have hn_eq : Fintype.card V = 3 * K := by omega
  have hsum_2L_eq : 2 * X.card + 2 * W'.card + 4 +
      ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) = 4 * K := by omega
  have hda_eq : (G.neighborFinset a0).card = K := by linarith
  have hdb_eq : (G.neighborFinset b0).card = K := by linarith
  have hX_eq : (G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card = X.card := by linarith
  have hW'_eq : (G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card = W'.card := by linarith
  have hrest_eq1 : ∑ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) =
      ∑ j ∈ IX_S.erase i0, (segLen C X j + segLen C X j % 2) := by linarith
  have hrest_eq2 : ∑ j ∈ IX_S.erase i0, (segLen C X j + segLen C X j % 2) =
      ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) := by linarith
  have hX_part : ∀ x ∈ X, (G.Adj a0 x ∨ G.Adj b0 x) ∧ ¬ (G.Adj a0 x ∧ G.Adj b0 x) := by
    have hunion : (G.neighborFinset a0 ∩ X) ∪ (G.neighborFinset b0 ∩ X) = X :=
      eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
        (by rw [card_union_of_disjoint (hdisj_ab.mono inter_subset_left inter_subset_left), hX_eq])
    intro x hx
    refine ⟨?_, fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hdisj_ab
      ((G.mem_neighborFinset a0 x).mpr h1) ((G.mem_neighborFinset b0 x).mpr h2)⟩
    rcases mem_union.mp (hunion.symm ▸ hx) with h | h
    · exact Or.inl ((G.mem_neighborFinset a0 x).mp (mem_inter.mp h).1)
    · exact Or.inr ((G.mem_neighborFinset b0 x).mp (mem_inter.mp h).1)
  have hW'_part : ∀ w' ∈ W', (G.Adj w' a0 ∨ G.Adj w' b0) ∧ ¬ (G.Adj w' a0 ∧ G.Adj w' b0) := by
    have hunion : (G.neighborFinset a0 ∩ W') ∪ (G.neighborFinset b0 ∩ W') = W' :=
      eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
        (by rw [card_union_of_disjoint (hdisj_ab.mono inter_subset_left inter_subset_left), hW'_eq])
    intro w' hw'
    refine ⟨?_, fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hdisj_ab
      ((G.mem_neighborFinset a0 w').mpr h1.symm) ((G.mem_neighborFinset b0 w').mpr h2.symm)⟩
    rcases mem_union.mp (hunion.symm ▸ hw') with h | h
    · exact Or.inl ((G.mem_neighborFinset a0 w').mp (mem_inter.mp h).1).symm
    · exact Or.inr ((G.mem_neighborFinset b0 w').mp (mem_inter.mp h).1).symm
  have hj_tight : ∀ j ∈ IX_S.erase i0, (segLen C X j = 2 ∨ segLen C X j = 3) ∧
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) =
        segLen C X j + segLen C X j % 2 ∧
      (segLen C X j = 3 →
        (G.Adj a0 (segL C j) ∨ G.Adj b0 (segL C j)) ∧
        (G.Adj a0 (segR C X j) ∨ G.Adj b0 (segR C X j))) := by
    intro j hj
    have heq1 := (sum_eq_sum_iff_of_le hper_j).mp hrest_eq1 j hj
    have heq2 := (sum_eq_sum_iff_of_le (fun j' hj' => by
      have h2 : 2 ≤ segLen C X j' := (mem_filter.mp (mem_erase.mp hj').2).2; omega)).mp hrest_eq2 j hj
    have h2 : 2 ≤ segLen C X j := (mem_filter.mp (mem_erase.mp hj).2).2
    refine ⟨by omega, heq1, fun hj3 =>
      size2_seg3_ends_of_card2 C hc3 X a0 b0 j hj3 hdisj_ab (by omega) (hno_consec_j j hj)⟩
  exact ⟨hX_eq_K, hN_eq_X, hn_eq, hda_eq, hdb_eq, hX_part, hW'_part, hj_tight⟩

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

private lemma size2_kill_t_ge_2 [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (C : List V) (hC : IsSimpleCycle G C) (w : V) (hw : w ∉ C)
    (hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v)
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
    (hX_eq_K : X.card = vertexConnectivity G)
    (hn_eq : Fintype.card V = 3 * vertexConnectivity G)
    (hr2 : 2 ≤ (((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i)).card)
    (hall2 : ∀ i ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i), segLen C X i = 2)
    (hX_part_all : ∀ i ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i), ∀ x ∈ X,
      (G.Adj (segL C i) x ∨ G.Adj (segR C X i) x) ∧ ¬ (G.Adj (segL C i) x ∧ G.Adj (segR C X i) x))
    (hW'_part_all : ∀ i ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i), ∀ w' ∈ (univ \ C.toFinset).erase w,
      (G.Adj w' (segL C i) ∨ G.Adj w' (segR C X i)) ∧ ¬ (G.Adj w' (segL C i) ∧ G.Adj w' (segR C X i))) :
    (univ \ C.toFinset).erase w = ∅ := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let K := vertexConnectivity G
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
  change 2 ≤ IX_S.card at hr2
  change ∀ i ∈ IX_S, segLen C X i = 2 at hall2
  change ∀ i ∈ IX_S, ∀ x ∈ X, (G.Adj (segL C i) x ∨ G.Adj (segR C X i) x) ∧
    ¬ (G.Adj (segL C i) x ∧ G.Adj (segR C X i) x) at hX_part_all
  change ∀ i ∈ IX_S, ∀ w' ∈ W', (G.Adj w' (segL C i) ∨ G.Adj w' (segR C X i)) ∧
    ¬ (G.Adj w' (segL C i) ∧ G.Adj w' (segR C X i)) at hW'_part_all
  by_contra hne
  obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hw0_ne : w0 ≠ w := (mem_erase.mp hw0).1
  have hw0C : w0 ∉ C := by
    have := (mem_sdiff.mp (mem_erase.mp hw0).2).2
    simpa using this
  let Lhit := IX_S.filter (fun i => G.Adj w0 (segL C i))
  let Rhit := IX_S.filter (fun i => G.Adj w0 (segR C X i))
  have hLhit_le : Lhit.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hj).1).1).2
    exact (hW2c w0 hw0C hw0_ne).1 i j hij hiX hjX ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  have hRhit_le : Rhit.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have hiS : i ∈ IX_S := (mem_filter.mp hi).1
    have hjS : j ∈ IX_S := (mem_filter.mp hj).1
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    let ni := nextX C X i
    let nj := nextX C X j
    have hniX : C[ni.val]'ni.isLt ∈ X := (arcLen_spec hXsub hX2 i).2.2.1
    have hnjX : C[nj.val]'nj.isLt ∈ X := (arcLen_spec hXsub hX2 j).2.2.1
    have hne_n : ni ≠ nj := fun e => hij (nextX_injOn hXsub hX2
      (mem_filter.mpr ⟨mem_univ i, hiX⟩) (mem_filter.mpr ⟨mem_univ j, hjX⟩) e)
    have hpi : cycPrev C.length ni.val = (i.val + segLen C X i) % C.length := by
      have h1 : 1 ≤ arcLen C X i := (arcLen_spec hXsub hX2 i).1
      simpa [segLen] using (cycAdd_pred (by omega) h1 ni.isLt rfl).symm
    have hpj : cycPrev C.length nj.val = (j.val + segLen C X j) % C.length := by
      have h1 : 1 ≤ arcLen C X j := (arcLen_spec hXsub hX2 j).1
      simpa [segLen] using (cycAdd_pred (by omega) h1 nj.isLt rfl).symm
    exact (hW2c w0 hw0C hw0_ne).2 ni nj hne_n hniX hnjX
      ⟨by simpa [segR, hpi] using (mem_filter.mp hi).2, by simpa [segR, hpj] using (mem_filter.mp hj).2⟩
  have hIX_sub : IX_S ⊆ Lhit ∪ Rhit := by
    intro i hi
    rcases (hW'_part_all i hi w0 hw0).1 with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hi, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, h2⟩)
  have hr_eq2 : IX_S.card = 2 := by
    have := (card_le_card hIX_sub).trans (card_union_le Lhit Rhit)
    omega
  have hS_eq4 : S.card = 4 := by
    rw [hS_card]
    calc ∑ i ∈ IX_S, segLen C X i = ∑ _i ∈ IX_S, 2 := sum_congr rfl fun i hi => hall2 i hi
      _ = IX_S.card * 2 := by rw [sum_const, smul_eq_mul]
      _ = 4 := by omega
  have hcard_all : X.card + Y.card + S.card + W.card = Fintype.card V := by
    have h1 : S.card + (X ∪ Y).card = C.toFinset.card :=
      card_sdiff_add_card_eq_card (union_subset hXsub hYsub)
    have h2 : W.card + C.toFinset.card = (univ : Finset V).card :=
      card_sdiff_add_card_eq_card (subset_univ C.toFinset)
    rw [card_union_of_disjoint hdisjXY] at h1
    rw [card_univ] at h2
    omega
  have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simpa using hw⟩
  change X.card = K at hX_eq_K
  change Fintype.card V = 3 * K at hn_eq
  have hY_eq : Y.card = K - 2 := by omega
  have hW'_eq : W'.card = K - 3 := by
    have h1 : W'.card = W.card - 1 := card_erase_of_mem hwW
    omega
  -- Count edges incident to X from insert w Y, S, and W'
  have he1 : (K - 1) * K ≤ ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card := by
    have hswap : ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
        ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := by
      have h1 : ∀ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
          ∑ y ∈ insert w Y, if G.Adj x y then 1 else 0 := by
        intro x _; rw [← card_filter]; congr 1; ext y; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ y ∈ insert w Y, (G.neighborFinset y ∩ X).card =
          ∑ x ∈ X, if G.Adj x y then 1 else 0 := by
        intro y _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun y hy => (h2 y hy).symm]
    rw [hswap]
    calc (K - 1) * K = (insert w Y).card * K := by rw [card_insert_of_notMem hwY]; congr 1; omega
      _ = ∑ _y ∈ insert w Y, K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := sum_le_sum fun y hy => by
          rw [inter_eq_left.mpr (hNsub y hy)]; exact connectivity_le_neighbor_card y
  have he2 : ∑ x ∈ X, (G.neighborFinset x ∩ S).card = 2 * K := by
    have hopen2 : ∀ i ∈ IX_S, openArc C X i = {segL C i, segR C X i} := by
      intro i hi
      have hlen2 := hall2 i hi
      ext z; simp only [openArc, hlen2, mem_image, mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        have hc : s = 1 ∨ s = 2 := by omega
        rcases hc with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by simp [segR, hlen2])
      · rintro (rfl | rfl)
        · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
        · exact ⟨2, ⟨by omega, le_rfl⟩, by simp [segR, hlen2]⟩
    have hper_x : ∀ x ∈ X, (G.neighborFinset x ∩ S).card = 2 := by
      intro x hx
      have hdisj_arcs : (IX_S : Set (Fin C.length)).PairwiseDisjoint (fun i => G.neighborFinset x ∩ openArc C X i) := by
        intro a ha b hb hab
        exact (openArc_disjoint_openArc hC.2.1 hXsub hX2
          (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
          (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hab).mono inter_subset_right inter_subset_right
      have hbi : G.neighborFinset x ∩ S = IX_S.biUnion (fun i => G.neighborFinset x ∩ openArc C X i) := by
        rw [hS_eq, inter_biUnion]
      rw [hbi, card_biUnion hdisj_arcs]
      calc ∑ i ∈ IX_S, (G.neighborFinset x ∩ openArc C X i).card
          = ∑ _i ∈ IX_S, 1 := sum_congr rfl fun i hi => by
            rw [hopen2 i hi]
            rcases hX_part_all i hi x hx with ⟨h1 | h2, hnb⟩
            · have heq : G.neighborFinset x ∩ {segL C i, segR C X i} = {segL C i} := by
                ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
                constructor
                · rintro ⟨hz, rfl | rfl⟩; rfl; exact (hnb ⟨h1, hz.symm⟩).elim
                · rintro rfl; exact ⟨h1.symm, Or.inl rfl⟩
              rw [heq, card_singleton]
            · have heq : G.neighborFinset x ∩ {segL C i, segR C X i} = {segR C X i} := by
                ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
                constructor
                · rintro ⟨hz, rfl | rfl⟩; exact (hnb ⟨hz.symm, h2⟩).elim; rfl
                · rintro rfl; exact ⟨h2.symm, Or.inr rfl⟩
              rw [heq, card_singleton]
        _ = IX_S.card := by simp
        _ = 2 := hr_eq2
    calc ∑ x ∈ X, (G.neighborFinset x ∩ S).card = ∑ _x ∈ X, 2 := sum_congr rfl hper_x
      _ = X.card * 2 := by rw [sum_const, smul_eq_mul]
      _ = 2 * K := by omega
  have he3 : (K - 3) * (K - 2) ≤ ∑ x ∈ X, (G.neighborFinset x ∩ W').card := by
    have hswap : ∑ x ∈ X, (G.neighborFinset x ∩ W').card =
        ∑ w' ∈ W', (G.neighborFinset w' ∩ X).card := by
      have h1 : ∀ x ∈ X, (G.neighborFinset x ∩ W').card = ∑ w' ∈ W', if G.Adj x w' then 1 else 0 := by
        intro x _; rw [← card_filter]; congr 1; ext w'; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ w' ∈ W', (G.neighborFinset w' ∩ X).card = ∑ x ∈ X, if G.Adj x w' then 1 else 0 := by
        intro w' _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun w' hw' => (h2 w' hw').symm]
    rw [hswap]
    have hper_w' : ∀ w' ∈ W', K - 2 ≤ (G.neighborFinset w' ∩ X).card := by
      intro w' hw'
      have hw'C : w' ∉ C := by have := (mem_sdiff.mp (mem_erase.mp hw').2).2; simpa using this
      have hsub : G.neighborFinset w' ⊆ (G.neighborFinset w' ∩ X) ∪ (G.neighborFinset w' ∩ S) := by
        intro z hz
        have hadj := (G.mem_neighborFinset w' z).mp hz
        have hzC : z ∈ C.toFinset := by
          rw [List.mem_toFinset]; by_contra hznotC; exact hdom w' z hw'C hznotC hadj
        by_cases hzX : z ∈ X
        · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩)
        · by_cases hzY : z ∈ Y
          · exact (hw'C (List.mem_toFinset.mp (hXsub (hNsub z (mem_insert_of_mem hzY)
              ((G.mem_neighborFinset z w').mpr hadj.symm))))).elim
          · exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩⟩)
      have hS_cnt : (G.neighborFinset w' ∩ S).card = 2 := by
        have hdisj_arcs : (IX_S : Set (Fin C.length)).PairwiseDisjoint (fun i => G.neighborFinset w' ∩ openArc C X i) := by
          intro a ha b hb hab
          exact (openArc_disjoint_openArc hC.2.1 hXsub hX2
            (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
            (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hab).mono inter_subset_right inter_subset_right
        have hbi : G.neighborFinset w' ∩ S = IX_S.biUnion (fun i => G.neighborFinset w' ∩ openArc C X i) := by
          rw [hS_eq, inter_biUnion]
        rw [hbi, card_biUnion hdisj_arcs]
        calc ∑ i ∈ IX_S, (G.neighborFinset w' ∩ openArc C X i).card
            = ∑ _i ∈ IX_S, 1 := sum_congr rfl fun i hi => by
              have hlen2 := hall2 i hi
              have hopen2 : openArc C X i = {segL C i, segR C X i} := by
                ext z; simp only [openArc, hlen2, mem_image, mem_Icc, mem_insert, mem_singleton]
                constructor
                · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
                  have hc : s = 1 ∨ s = 2 := by omega
                  rcases hc with rfl | rfl; exact Or.inl rfl; exact Or.inr (by simp [segR, hlen2])
                · rintro (rfl | rfl)
                  exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩; exact ⟨2, ⟨by omega, le_rfl⟩, by simp [segR, hlen2]⟩
              rw [hopen2]
              rcases hW'_part_all i hi w' hw' with ⟨h1 | h2, hnb⟩
              · have heq : G.neighborFinset w' ∩ {segL C i, segR C X i} = {segL C i} := by
                  ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨hz, rfl | rfl⟩; rfl; exact (hnb ⟨h1, hz⟩).elim
                  · rintro rfl; exact ⟨h1, Or.inl rfl⟩
                rw [heq, card_singleton]
              · have heq : G.neighborFinset w' ∩ {segL C i, segR C X i} = {segR C X i} := by
                  ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨hz, rfl | rfl⟩; exact (hnb ⟨hz, h2⟩).elim; rfl
                  · rintro rfl; exact ⟨h2, Or.inr rfl⟩
                rw [heq, card_singleton]
          _ = IX_S.card := by simp
          _ = 2 := hr_eq2
      have hdeg := connectivity_le_neighbor_card (G := G) w'
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      omega
    calc (K - 3) * (K - 2) = W'.card * (K - 2) := by rw [hW'_eq]
      _ = ∑ _w' ∈ W', (K - 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ w' ∈ W', (G.neighborFinset w' ∩ X).card := sum_le_sum hper_w'
  have htot : ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card +
      ∑ x ∈ X, (G.neighborFinset x ∩ S).card +
      ∑ x ∈ X, (G.neighborFinset x ∩ W').card ≤ K * (K + 1) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc ∑ x ∈ X, ((G.neighborFinset x ∩ insert w Y).card + (G.neighborFinset x ∩ S).card +
          (G.neighborFinset x ∩ W').card)
        ≤ ∑ x ∈ X, (G.neighborFinset x).card := sum_le_sum fun x _ => by
          have hd1 : Disjoint (G.neighborFinset x ∩ insert w Y) (G.neighborFinset x ∩ S) :=
            (Finset.disjoint_left.mpr fun z hzY hzS => by
              rcases mem_insert.mp hzY with rfl | hzY'
              · exact hw (List.mem_toFinset.mp (mem_sdiff.mp hzS).1)
              · exact (mem_sdiff.mp hzS).2 (mem_union_right X hzY')).mono inter_subset_right inter_subset_right
          have hd2 : Disjoint ((G.neighborFinset x ∩ insert w Y) ∪ (G.neighborFinset x ∩ S))
              (G.neighborFinset x ∩ W') := by
            rw [Finset.disjoint_union_left]
            exact ⟨(Finset.disjoint_left.mpr fun z hzY hzW => by
              rcases mem_insert.mp hzY with rfl | hzY'
              · exact (mem_erase.mp hzW).1 rfl
              · exact (mem_sdiff.mp (mem_erase.mp hzW).2).2 (hYsub hzY')).mono inter_subset_right inter_subset_right,
              (Finset.disjoint_left.mpr fun z hzS hzW =>
                (mem_sdiff.mp (mem_erase.mp hzW).2).2 (mem_sdiff.mp hzS).1).mono inter_subset_right inter_subset_right⟩
          rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2]
          exact card_le_card (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left)
      _ ≤ ∑ _x ∈ X, (K + 1) := sum_le_sum fun x _ => neighbor_card_le_connectivity_add_one htri ht x
      _ = X.card * (K + 1) := by rw [sum_const, smul_eq_mul]
      _ = K * (K + 1) := by rw [hX_eq_K]
  have hKZ : (5 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK5
  have hcomb : ((K - 1 : ℕ) : ℤ) * (K : ℤ) + 2 * (K : ℤ) + ((K - 3 : ℕ) : ℤ) * ((K - 2 : ℕ) : ℤ) ≤
      (K : ℤ) * ((K : ℤ) + 1) := by exact_mod_cast (show (K - 1) * K + 2 * K + (K - 3) * (K - 2) ≤ K * (K + 1) by omega)
  have hs1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
  have hs2 : ((K - 2 : ℕ) : ℤ) = (K : ℤ) - 2 := by omega
  have hs3 : ((K - 3 : ℕ) : ℤ) = (K : ℤ) - 3 := by omega
  rw [hs1, hs2, hs3] at hcomb
  nlinarith

omit [Fintype V] in
private lemma size2_tourn_surgery
    (C : List V)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (L0 : List V) (hL0path : IsSimplePath G L0) (hL0len : L0.length = C.length)
    (hL0mem : ∀ z ∈ L0, z ∈ C)
    (a1 b1 a2 b2 a3 b3 uA vA uB vB x1 x2 : V)
    (q1 q2 : ℕ) (hq1 : 3 ≤ q1) (hq12 : q1 + 3 ≤ q2) (hq2 : q2 + 2 < C.length)
    (hL0_0 : L0[0]'(by rw [hL0len]; omega) = a1)
    (hL0_1 : L0[1]'(by rw [hL0len]; omega) = b1)
    (hL0_2 : L0[2]'(by rw [hL0len]; omega) = x2)
    (hL0_last : L0[C.length - 1]'(by rw [hL0len]; omega) = x1)
    (huA : L0[q1]'(by rw [hL0len]; omega) = uA)
    (hvA : L0[q1 + 1]'(by rw [hL0len]; omega) = vA)
    (huB : L0[q2]'(by rw [hL0len]; omega) = uB)
    (hvB : L0[q2 + 1]'(by rw [hL0len]; omega) = vB)
    (hset : ({uA, vA, uB, vB} : Finset V) = {a2, b2, a3, b3})
    (h6_nd : ([a3, b1, a1, b2, a2, b3] : List V).Nodup)
    (hw_x1 : G.Adj w x1) (hw_x2 : G.Adj w x2)
    (ha3_b1 : G.Adj a3 b1) (hb1_a1 : G.Adj b1 a1) (ha1_b2 : G.Adj a1 b2) (ha2_b3 : G.Adj a2 b3)
    (hE1 : G.Adj (L0[q1 - 1]'(by rw [hL0len]; omega)) a3)
    (hE2 : G.Adj b2 (L0[q1 + 2]'(by rw [hL0len]; omega)))
    (hE3 : G.Adj (L0[q2 - 1]'(by rw [hL0len]; omega)) a2)
    (hE4 : G.Adj b3 (L0[q2 + 2]'(by rw [hL0len]; omega))) :
    False := by
  let P1 := (L0.drop 2).take (q1 - 2)
  let P2 := (L0.drop (q1 + 2)).take (q2 - (q1 + 2))
  let P3 := L0.drop (q2 + 2)
  have hP1len : P1.length = q1 - 2 := by simp only [P1, List.length_take, List.length_drop, hL0len]; omega
  have hP2len : P2.length = q2 - (q1 + 2) := by simp only [P2, List.length_take, List.length_drop, hL0len]; omega
  have hP3len : P3.length = C.length - (q2 + 2) := by simp only [P3, List.length_drop, hL0len]
  have hP1ne : P1 ≠ [] := by intro h; rw [h] at hP1len; simp only [List.length_nil] at hP1len; omega
  have hP2ne : P2 ≠ [] := by intro h; rw [h] at hP2len; simp only [List.length_nil] at hP2len; omega
  have hP3ne : P3 ≠ [] := by intro h; rw [h] at hP3len; simp only [List.length_nil] at hP3len; omega
  have hL0split : L0 = [a1, b1] ++ P1 ++ [uA, vA] ++ P2 ++ [uB, vB] ++ P3 := by
    have ht0 : L0.take 2 = [a1, b1] := by
      have h1 := List.take_succ_eq_append_getElem (l := L0) (i := 1) (by rw [hL0len]; omega)
      have h0 := List.take_succ_eq_append_getElem (l := L0) (i := 0) (by rw [hL0len]; omega)
      simp only [List.take_zero, List.nil_append] at h0
      rw [h1, h0, hL0_0, hL0_1]; rfl
    have htA : (L0.drop q1).take 2 = [uA, vA] := by
      have h1 := List.take_succ_eq_append_getElem (l := L0.drop q1) (i := 1) (by simp only [List.length_drop, hL0len]; omega)
      have h0 := List.take_succ_eq_append_getElem (l := L0.drop q1) (i := 0) (by simp only [List.length_drop, hL0len]; omega)
      simp only [List.take_zero, List.nil_append, List.getElem_drop, add_zero] at h0 h1
      rw [h1, h0, huA, hvA]; rfl
    have htB : (L0.drop q2).take 2 = [uB, vB] := by
      have h1 := List.take_succ_eq_append_getElem (l := L0.drop q2) (i := 1) (by simp only [List.length_drop, hL0len]; omega)
      have h0 := List.take_succ_eq_append_getElem (l := L0.drop q2) (i := 0) (by simp only [List.length_drop, hL0len]; omega)
      simp only [List.take_zero, List.nil_append, List.getElem_drop, add_zero] at h0 h1
      rw [h1, h0, huB, hvB]; rfl
    have hstep1 : [uB, vB] ++ P3 = L0.drop q2 := by
      have hd : P3 = (L0.drop q2).drop 2 := by simp only [P3, List.drop_drop]
      rw [← htB, hd, List.take_append_drop]
    have hstep2 : P2 ++ ([uB, vB] ++ P3) = L0.drop (q1 + 2) := by
      rw [hstep1]
      have hd : L0.drop q2 = (L0.drop (q1 + 2)).drop (q2 - (q1 + 2)) := by rw [List.drop_drop]; congr 1; omega
      rw [hd, List.take_append_drop]
    have hstep3 : [uA, vA] ++ (P2 ++ ([uB, vB] ++ P3)) = L0.drop q1 := by
      rw [hstep2]
      have hd : L0.drop (q1 + 2) = (L0.drop q1).drop 2 := by rw [List.drop_drop]
      rw [← htA, hd, List.take_append_drop]
    have hstep4 : P1 ++ ([uA, vA] ++ (P2 ++ ([uB, vB] ++ P3))) = L0.drop 2 := by
      rw [hstep3]
      have hd : L0.drop q1 = (L0.drop 2).drop (q1 - 2) := by rw [List.drop_drop]; congr 1; omega
      rw [hd, List.take_append_drop]
    simp only [List.append_assoc]
    rw [hstep4, ← ht0, List.take_append_drop]
  let D := [w] ++ P1 ++ [a3, b1, a1, b2] ++ P2 ++ [a2, b3] ++ P3
  have hDlen : D.length = C.length + 1 := by
    simp only [D, List.length_append, List.length_cons, List.length_nil, hP1len, hP2len, hP3len]; omega
  have hDne : D ≠ [] := by intro h; rw [h] at hDlen; simp at hDlen
  have h6_mem : ∀ z, z ∈ ([a1, b1] : List V) ∨ z ∈ ([uA, vA] : List V) ∨ z ∈ ([uB, vB] : List V) ↔
      z ∈ ({a1, b1, a2, b2, a3, b3} : Finset V) := by
    intro z
    have h4 : z ∈ ([uA, vA] : List V) ∨ z ∈ ([uB, vB] : List V) ↔ z ∈ ({a2, b2, a3, b3} : Finset V) := by
      rw [← hset]; simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton, or_assoc]
    constructor
    · rintro (h | h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp
      · have hz4 := h4.mp h
        simp only [mem_insert, mem_singleton] at hz4 ⊢
        exact Or.inr (Or.inr hz4)
    · intro hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | hz4
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (h4.mpr (by simpa [mem_insert, mem_singleton] using hz4))
  have hDnodup : D.Nodup := by
    have hn : L0.Nodup := hL0path.2.1
    rw [hL0split, List.nodup_append, List.nodup_append, List.nodup_append,
      List.nodup_append, List.nodup_append] at hn
    rcases hn with ⟨⟨⟨⟨⟨h1_nd, hP1_nd, hd1⟩, hA_nd, hd2⟩, hP2_nd, hd3⟩, hB_nd, hd4⟩, hP3_nd, hd5⟩
    have hw_notL0 : w ∉ L0 := fun h => hw (hL0mem w h)
    rw [hL0split] at hw_notL0
    have h6_disj_P1 : ∀ z ∈ ({a1, b1, a2, b2, a3, b3} : Finset V), ∀ x ∈ P1, z ≠ x := by
      intro z hz x hx
      rcases (h6_mem z).mpr hz with h1 | h2 | h3
      · exact hd1 z h1 x hx
      · exact (hd2 x (List.mem_append_right _ hx) z h2).symm
      · exact (hd4 x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) z h3).symm
    have h6_disj_P2 : ∀ z ∈ ({a1, b1, a2, b2, a3, b3} : Finset V), ∀ x ∈ P2, z ≠ x := by
      intro z hz x hx
      rcases (h6_mem z).mpr hz with h1 | h2 | h3
      · exact hd3 z (List.mem_append_left _ (List.mem_append_left _ h1)) x hx
      · exact hd3 z (List.mem_append_right _ h2) x hx
      · exact (hd4 x (List.mem_append_right _ hx) z h3).symm
    have h6_disj_P3 : ∀ z ∈ ({a1, b1, a2, b2, a3, b3} : Finset V), ∀ x ∈ P3, z ≠ x := by
      intro z hz x hx
      rcases (h6_mem z).mpr hz with h1 | h2 | h3
      · exact hd5 z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1)))) x hx
      · exact hd5 z (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h2))) x hx
      · exact hd5 z (List.mem_append_right _ h3) x hx
    have hw_disj_6 : ∀ z ∈ ({a1, b1, a2, b2, a3, b3} : Finset V), w ≠ z := by
      intro z hz e; subst z
      rcases (h6_mem w).mpr hz with h1 | h2 | h3
      · exact hw_notL0 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1)))))
      · exact hw_notL0 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h2))))
      · exact hw_notL0 (List.mem_append_left _ (List.mem_append_right _ h3))
    have h4_nd : ([a3, b1, a1, b2] : List V).Nodup :=
      ((List.nodup_append (l₁ := [a3, b1, a1, b2]) (l₂ := [a2, b3])).mp h6_nd).1
    have h2_nd : ([a2, b3] : List V).Nodup :=
      ((List.nodup_append (l₁ := [a3, b1, a1, b2]) (l₂ := [a2, b3])).mp h6_nd).2.1
    have h42_disj : ∀ a ∈ ([a3, b1, a1, b2] : List V), ∀ b ∈ ([a2, b3] : List V), a ≠ b :=
      ((List.nodup_append (l₁ := [a3, b1, a1, b2]) (l₂ := [a2, b3])).mp h6_nd).2.2
    have h4_sub : ∀ z ∈ ([a3, b1, a1, b2] : List V), z ∈ ({a1, b1, a2, b2, a3, b3} : Finset V) := by
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp
    have h2_sub : ∀ z ∈ ([a2, b3] : List V), z ∈ ({a1, b1, a2, b2, a3, b3} : Finset V) := by
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨⟨⟨List.nodup_singleton w, hP1_nd, fun a ha b hb => by
      rw [List.mem_singleton.mp ha]; intro e; subst b; exact hw_notL0 (by simp [hb])⟩,
      h4_nd, fun a ha b hb => ?_⟩, hP2_nd, fun a ha b hb => ?_⟩, h2_nd, fun a ha b hb => ?_⟩,
      hP3_nd, fun a ha b hb => ?_⟩
    · rcases List.mem_append.mp ha with haw | haP1
      · rw [List.mem_singleton.mp haw]; exact hw_disj_6 b (h4_sub b hb)
      · exact (h6_disj_P1 b (h4_sub b hb) a haP1).symm
    · rcases List.mem_append.mp ha with ha1 | ha4
      · rcases List.mem_append.mp ha1 with haw | haP1
        · rw [List.mem_singleton.mp haw]; intro e; subst b; exact hw_notL0 (by simp [hb])
        · exact hd3 a (List.mem_append_left _ (List.mem_append_right _ haP1)) b hb
      · exact h6_disj_P2 a (h4_sub a ha4) b hb
    · rcases List.mem_append.mp ha with ha1 | haP2
      · rcases List.mem_append.mp ha1 with ha1' | ha4
        · rcases List.mem_append.mp ha1' with haw | haP1
          · rw [List.mem_singleton.mp haw]; exact hw_disj_6 b (h2_sub b hb)
          · exact (h6_disj_P1 b (h2_sub b hb) a haP1).symm
        · exact h42_disj a ha4 b hb
      · exact (h6_disj_P2 b (h2_sub b hb) a haP2).symm
    · rcases List.mem_append.mp ha with ha1 | ha2
      · rcases List.mem_append.mp ha1 with ha1' | haP2
        · rcases List.mem_append.mp ha1' with ha1'' | ha4
          · rcases List.mem_append.mp ha1'' with haw | haP1
            · rw [List.mem_singleton.mp haw]; intro e; subst b; exact hw_notL0 (by simp [hb])
            · exact hd5 a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ haP1)))) b hb
          · exact h6_disj_P3 a (h4_sub a ha4) b hb
        · exact hd5 a (List.mem_append_left _ (List.mem_append_right _ haP2)) b hb
      · exact h6_disj_P3 a (h2_sub a ha2) b hb
  have hP1head : P1.head hP1ne = x2 := by
    rw [List.head_eq_getElem_zero]; simp only [P1, List.getElem_take, List.getElem_drop, add_zero]; exact hL0_2
  have hP1last : P1.getLast hP1ne = L0[q1 - 1]'(by rw [hL0len]; omega) := by
    rw [List.getLast_eq_getElem]
    have ha : P1[P1.length - 1]'(by omega) = P1[q1 - 2 - 1]'(by rw [hP1len]; omega) := by congr 1; omega
    rw [ha]; simp only [P1, List.getElem_take, List.getElem_drop]; congr 1; omega
  have hP2head : P2.head hP2ne = L0[q1 + 2]'(by rw [hL0len]; omega) := by
    rw [List.head_eq_getElem_zero]; simp only [P2, List.getElem_take, List.getElem_drop, add_zero]
  have hP2last : P2.getLast hP2ne = L0[q2 - 1]'(by rw [hL0len]; omega) := by
    rw [List.getLast_eq_getElem]
    have ha : P2[P2.length - 1]'(by omega) = P2[q2 - (q1 + 2) - 1]'(by rw [hP2len]; omega) := by congr 1; omega
    rw [ha]; simp only [P2, List.getElem_take, List.getElem_drop]; congr 1; omega
  have hP3head : P3.head hP3ne = L0[q2 + 2]'(by rw [hL0len]; omega) := by
    rw [List.head_eq_getElem_zero]; simp only [P3, List.getElem_drop, add_zero]
  have hP3last : P3.getLast hP3ne = x1 := by
    simp only [P3, List.getLast_drop]
    rw [List.getLast_eq_getElem]
    have hb : L0[L0.length - 1]'(by omega) = L0[C.length - 1]'(by rw [hL0len]; omega) := by congr 1; omega
    rw [hb, hL0_last]
  have hDchain : D.IsChain G.Adj := by
    have hc1 : ([w] ++ P1).IsChain G.Adj :=
      isChain_append_of_adj (by simp) ((hL0path.2.2.drop 2).take (q1 - 2)) (by simp) hP1ne
        (by rw [List.getLast_singleton, hP1head]; exact hw_x2)
    have hc4 : ([a3, b1, a1, b2] : List V).IsChain G.Adj := by
      simp [List.isChain_cons_cons, ha3_b1, hb1_a1, ha1_b2]
    have hc2 : ([w] ++ P1 ++ [a3, b1, a1, b2]).IsChain G.Adj :=
      isChain_append_of_adj hc1 hc4 (by simp) (by simp)
        (by rw [List.getLast_append_of_ne_nil _ hP1ne, hP1last, List.head_cons]; exact hE1)
    have hc3' : ([w] ++ P1 ++ [a3, b1, a1, b2] ++ P2).IsChain G.Adj :=
      isChain_append_of_adj hc2 ((hL0path.2.2.drop (q1 + 2)).take (q2 - (q1 + 2))) (by simp) hP2ne
        (by rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons (by simp),
          List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_singleton, hP2head]; exact hE2)
    have hc2' : ([a2, b3] : List V).IsChain G.Adj := by simp [List.isChain_cons_cons, ha2_b3]
    have hc4' : ([w] ++ P1 ++ [a3, b1, a1, b2] ++ P2 ++ [a2, b3]).IsChain G.Adj :=
      isChain_append_of_adj hc3' hc2' (by simp) (by simp)
        (by rw [List.getLast_append_of_ne_nil _ hP2ne, hP2last, List.head_cons]; exact hE3)
    exact isChain_append_of_adj hc4' (hL0path.2.2.drop (q2 + 2)) (by simp) hP3ne
      (by rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons (by simp),
        List.getLast_singleton, hP3head]; exact hE4)
  have hDhead : D.head hDne = w := by simp [D]
  have hDlast : D.getLast hDne = x1 := by
    rw [List.getLast_append_of_ne_nil _ hP3ne, hP3last]
  have hDcyc : IsSimpleCycle G D :=
    ⟨by omega, hDnodup, hDchain, hDne, by rw [hDlast, hDhead]; exact hw_x1.symm⟩
  have := hCmax D hDcyc
  omega

private lemma size2_tourn_kill_3cycle [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hNw : G.neighborFinset w = X)
    (hall2 : ∀ i ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i), segLen C X i = 2)
    (hends : ∀ i ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i),
      segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
      segL C i ≠ segR C X i ∧
      G.Adj (C[i.val]'i.isLt) (segL C i) ∧
      G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i))
    (i1 i2 i3 : Fin C.length)
    (hi1S : i1 ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i))
    (hi2S : i2 ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i))
    (hi3S : i3 ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i))
    (h12 : i1 ≠ i2) (h23 : i2 ≠ i3) (h13 : i1 ≠ i3)
    (hseg1 : G.Adj (segL C i1) (segR C X i1))
    (ha1_b2 : G.Adj (segL C i1) (segR C X i2))
    (ha2_b3 : G.Adj (segL C i2) (segR C X i3))
    (ha3_b1 : G.Adj (segL C i3) (segR C X i1))
    (hNX_L12 : G.neighborFinset (segL C i1) ∩ X = G.neighborFinset (segL C i2) ∩ X)
    (hNX_R12 : G.neighborFinset (segR C X i1) ∩ X = G.neighborFinset (segR C X i2) ∩ X)
    (hNX_L23 : G.neighborFinset (segL C i2) ∩ X = G.neighborFinset (segL C i3) ∩ X)
    (hNX_R23 : G.neighborFinset (segR C X i2) ∩ X = G.neighborFinset (segR C X i3) ∩ X) :
    False := by
  have hc3 : 3 ≤ C.length := hC.1
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let a1 := segL C i1; let b1 := segR C X i1
  let a2 := segL C i2; let b2 := segR C X i2
  let a3 := segL C i3; let b3 := segR C X i3
  let s0 := cycNext C.length i1.val
  have hs0 : s0 < C.length := cycNext_lt (by omega)
  let L0 := cycleArc C s0
  have hL0path := cycleArc_isSimplePath hC hs0
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  have hlen1 := hall2 i1 hi1S
  have harc1 : arcLen C X i1 = 3 := by unfold segLen at hlen1; omega
  have hL0_0 : L0[0]'(by rw [hL0len]; omega) = a1 := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1; simp [s0, Nat.mod_eq_of_lt hs0]
  have hL0_1 : L0[1]'(by rw [hL0len]; omega) = b1 := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    dsimp only [s0, cycNext]; rw [hlen1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_2 : L0[2]'(by rw [hL0len]; omega) = C[(nextX C X i1).val]'(nextX C X i1).isLt := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    dsimp only [s0, cycNext, nextX]; rw [harc1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_last : L0[C.length - 1]'(by rw [hL0len]; omega) = C[i1.val]'i1.isLt := by
    have h1 := cycleArc_getLast hs0 hL0path.1
    rw [List.getLast_eq_getElem] at h1
    have h2 : L0[L0.length - 1]'(by omega) = L0[C.length - 1]'(by rw [hL0len]; omega) := by congr 1; omega
    rw [← h2, h1]; congr 1; exact cycPrev_cycNext (by omega) i1.isLt
  have hpos_info : ∀ j ∈ IX_S, j ≠ i1 →
      let pj := (cycNext C.length j.val + C.length - s0) % C.length
      3 ≤ pj ∧ pj + 2 < C.length ∧
      L0[pj]'(by rw [hL0len]; exact Nat.mod_lt _ (by omega)) = segL C j ∧
      L0[(pj + 1) % C.length]'(by rw [hL0len]; exact Nat.mod_lt _ (by omega)) = segR C X j ∧
      L0[pj - 1]'(by rw [hL0len]; have := Nat.mod_lt (cycNext C.length j.val + C.length - s0) (by omega : 0 < C.length); omega) = C[j.val]'j.isLt ∧
      L0[(pj + 2) % C.length]'(by rw [hL0len]; exact Nat.mod_lt _ (by omega)) = C[(nextX C X j).val]'(nextX C X j).isLt := by
    intro j hjS hj1
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    have hi1X : C[i1.val]'i1.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi1S).1).2
    have hlenj := hall2 j hjS
    have harcj : arcLen C X j = 3 := by unfold segLen at hlenj; omega
    let pj := (cycNext C.length j.val + C.length - s0) % C.length
    have hpjlt : pj < C.length := Nat.mod_lt _ (by omega)
    have hspj : (s0 + pj) % C.length = cycNext C.length j.val := cycSub_add hs0 (cycNext_lt (by omega))
    have hL0_pj : L0[pj]'(by rw [hL0len]; exact hpjlt) = segL C j := by rw [cycleArc_getElem hs0 hpjlt]; congr 1
    have hge3 : 3 ≤ pj := by
      by_contra! hlt
      have hdisj := openArc_disjoint_openArc hC.2.1 hXsub hX2 hi1X hjX hj1.symm
      have hc : pj = 0 ∨ pj = 1 ∨ pj = 2 := by omega
      rcases hc with h0 | h1 | h2
      · have heq : segL C j = segL C i1 := hL0_pj.symm.trans ((by congr 1 : L0[pj]'_ = L0[0]'_).trans hL0_0)
        exact Finset.disjoint_left.mp hdisj (hends i1 hi1S).1 (heq ▸ (hends j hjS).1)
      · have heq : segL C j = segR C X i1 := hL0_pj.symm.trans ((by congr 1 : L0[pj]'_ = L0[1]'_).trans hL0_1)
        exact Finset.disjoint_left.mp hdisj (hends i1 hi1S).2.1 (heq ▸ (hends j hjS).1)
      · have heq : segL C j = C[(nextX C X i1).val]'(nextX C X i1).isLt :=
          hL0_pj.symm.trans ((by congr 1 : L0[pj]'_ = L0[2]'_).trans hL0_2)
        exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 j) (hends j hjS).1
          (heq ▸ (arcLen_spec hXsub hX2 i1).2.2.1)
    have hL0_pj1_mod : L0[(pj + 1) % C.length]'(by rw [hL0len]; exact Nat.mod_lt _ (by omega)) = segR C X j := by
      rw [cycleArc_getElem hs0 (Nat.mod_lt _ (by omega))]; congr 1
      have h' := cycAdd_succ (cycNext_lt (by omega)) hspj
      dsimp only [cycNext] at h'
      rw [Nat.add_mod ((j.val + 1) % C.length), Nat.mod_mod, ← Nat.add_mod] at h'
      rw [Nat.add_mod s0, Nat.mod_mod, ← Nat.add_mod, hlenj]; exact h'
    have hlt2 : pj + 2 < C.length := by
      by_contra! hge
      have hc : pj = C.length - 1 ∨ pj = C.length - 2 := by omega
      rcases hc with h1 | h2
      · have heq : segL C j = C[i1.val]'i1.isLt :=
          hL0_pj.symm.trans ((by congr 1 : L0[pj]'_ = L0[C.length - 1]'_).trans hL0_last)
        exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 j) (hends j hjS).1 (heq ▸ hi1X)
      · have hmod_last : (pj + 1) % C.length = C.length - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have heq : segR C X j = C[i1.val]'i1.isLt :=
          hL0_pj1_mod.symm.trans ((by congr 1 : L0[(pj + 1) % C.length]'_ = L0[C.length - 1]'_).trans hL0_last)
        exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 j) (hends j hjS).2.1 (heq ▸ hi1X)
    have hL0_pjm1 : L0[pj - 1]'(by rw [hL0len]; omega) = C[j.val]'j.isLt := by
      rw [cycleArc_getElem hs0 (by omega)]; congr 1
      have h' := cycAdd_pred (by omega) (by omega) (cycNext_lt (by omega)) hspj
      rwa [cycPrev_cycNext (by omega) j.isLt] at h'
    have hL0_pj2_mod : L0[(pj + 2) % C.length]'(by rw [hL0len]; exact Nat.mod_lt _ (by omega)) =
        C[(nextX C X j).val]'(nextX C X j).isLt := by
      rw [cycleArc_getElem hs0 (Nat.mod_lt _ (by omega))]; congr 1
      have h' : (s0 + (pj + 2) % C.length) % C.length = ((s0 + pj) % C.length + 2) % C.length := by
        rw [Nat.add_mod s0, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((s0 + pj) % C.length),
          Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [h', hspj]; dsimp only [cycNext, nextX]; rw [harcj, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact ⟨hge3, hlt2, hL0_pj, hL0_pj1_mod, hL0_pjm1, hL0_pj2_mod⟩
  let p2 := (cycNext C.length i2.val + C.length - s0) % C.length
  let p3 := (cycNext C.length i3.val + C.length - s0) % C.length
  obtain ⟨hp2_3, hp2_c, hL0_p2, hL0_p21m, hL0_p2m, hL0_p22m⟩ := hpos_info i2 hi2S h12.symm
  obtain ⟨hp3_3, hp3_c, hL0_p3, hL0_p31m, hL0_p3m, hL0_p32m⟩ := hpos_info i3 hi3S h13.symm
  have hL0_p21 : L0[p2 + 1]'(by rw [hL0len]; omega) = b2 := by
    have hm : (p2 + 1) % C.length = p2 + 1 := Nat.mod_eq_of_lt (by omega)
    exact ((by congr 1; exact hm.symm : L0[p2 + 1]'_ = L0[(p2 + 1) % C.length]'_).trans hL0_p21m)
  have hL0_p22 : L0[p2 + 2]'(by rw [hL0len]; omega) = C[(nextX C X i2).val]'(nextX C X i2).isLt := by
    have hm : (p2 + 2) % C.length = p2 + 2 := Nat.mod_eq_of_lt (by omega)
    exact ((by congr 1; exact hm.symm : L0[p2 + 2]'_ = L0[(p2 + 2) % C.length]'_).trans hL0_p22m)
  have hL0_p31 : L0[p3 + 1]'(by rw [hL0len]; omega) = b3 := by
    have hm : (p3 + 1) % C.length = p3 + 1 := Nat.mod_eq_of_lt (by omega)
    exact ((by congr 1; exact hm.symm : L0[p3 + 1]'_ = L0[(p3 + 1) % C.length]'_).trans hL0_p31m)
  have hL0_p32 : L0[p3 + 2]'(by rw [hL0len]; omega) = C[(nextX C X i3).val]'(nextX C X i3).isLt := by
    have hm : (p3 + 2) % C.length = p3 + 2 := Nat.mod_eq_of_lt (by omega)
    exact ((by congr 1; exact hm.symm : L0[p3 + 2]'_ = L0[(p3 + 2) % C.length]'_).trans hL0_p32m)
  have hsep : p2 + 3 ≤ p3 ∨ p3 + 3 ≤ p2 := by
    have hi2X : C[i2.val]'i2.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi2S).1).2
    have hi3X : C[i3.val]'i3.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi3S).1).2
    have hdisj23 := openArc_disjoint_openArc hC.2.1 hXsub hX2 hi2X hi3X h23
    by_cases hlt : p2 ≤ p3
    · left; by_contra! hgt
      have hc : p3 = p2 ∨ p3 = p2 + 1 ∨ p3 = p2 + 2 := by omega
      rcases hc with h0 | h1 | h2
      · have heq : segL C i3 = segL C i2 := hL0_p3.symm.trans ((by congr 1 : L0[p3]'_ = L0[p2]'_).trans hL0_p2)
        exact Finset.disjoint_left.mp hdisj23 (hends i2 hi2S).1 (heq ▸ (hends i3 hi3S).1)
      · have heq : segL C i3 = segR C X i2 := hL0_p3.symm.trans ((by congr 1 : L0[p3]'_ = L0[p2 + 1]'_).trans hL0_p21)
        exact Finset.disjoint_left.mp hdisj23 (hends i2 hi2S).2.1 (heq ▸ (hends i3 hi3S).1)
      · have heq : segL C i3 = C[(nextX C X i2).val]'(nextX C X i2).isLt :=
          hL0_p3.symm.trans ((by congr 1 : L0[p3]'_ = L0[p2 + 2]'_).trans hL0_p22)
        exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 i3) (hends i3 hi3S).1
          (heq ▸ (arcLen_spec hXsub hX2 i2).2.2.1)
    · right; by_contra! hgt
      have hc : p2 = p3 + 1 ∨ p2 = p3 + 2 := by omega
      rcases hc with h1 | h2
      · have heq : segL C i2 = segR C X i3 := hL0_p2.symm.trans ((by congr 1 : L0[p2]'_ = L0[p3 + 1]'_).trans hL0_p31)
        exact Finset.disjoint_left.mp hdisj23 (heq ▸ (hends i2 hi2S).1) (hends i3 hi3S).2.1
      · have heq : segL C i2 = C[(nextX C X i3).val]'(nextX C X i3).isLt :=
          hL0_p2.symm.trans ((by congr 1 : L0[p2]'_ = L0[p3 + 2]'_).trans hL0_p32)
        exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 i2) (hends i2 hi2S).1
          (heq ▸ (arcLen_spec hXsub hX2 i3).2.2.1)
  have h6_nd : ([a3, b1, a1, b2, a2, b3] : List V).Nodup := by
    have hdisj12 := openArc_disjoint_openArc hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp hi1S).1).2 (mem_filter.mp (mem_filter.mp hi2S).1).2 h12
    have hdisj13 := openArc_disjoint_openArc hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp hi1S).1).2 (mem_filter.mp (mem_filter.mp hi3S).1).2 h13
    have hdisj23 := openArc_disjoint_openArc hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp hi2S).1).2 (mem_filter.mp (mem_filter.mp hi3S).1).2 h23
    have hne1 : a1 ≠ b1 := (hends i1 hi1S).2.2.1
    have hne2 : a2 ≠ b2 := (hends i2 hi2S).2.2.1
    have hne3 : a3 ≠ b3 := (hends i3 hi3S).2.2.1
    have hne_of_d : ∀ {x y : V} {S1 S2 : Finset V}, Disjoint S1 S2 → x ∈ S1 → y ∈ S2 → x ≠ y :=
      fun hd hx hy e => Finset.disjoint_left.mp hd hx (e ▸ hy)
    have ha1o := (hends i1 hi1S).1; have hb1o := (hends i1 hi1S).2.1
    have ha2o := (hends i2 hi2S).1; have hb2o := (hends i2 hi2S).2.1
    have ha3o := (hends i3 hi3S).1; have hb3o := (hends i3 hi3S).2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hne_of_d hdisj13.symm ha3o hb1o, hne_of_d hdisj13.symm ha3o ha1o,
            hne_of_d hdisj23.symm ha3o hb2o, hne_of_d hdisj23.symm ha3o ha2o, hne3⟩,
           ⟨hne1.symm, hne_of_d hdisj12 hb1o hb2o, hne_of_d hdisj12 hb1o ha2o, hne_of_d hdisj13 hb1o hb3o⟩,
           ⟨hne_of_d hdisj12 ha1o hb2o, hne_of_d hdisj12 ha1o ha2o, hne_of_d hdisj13 ha1o hb3o⟩,
           ⟨hne2.symm, hne_of_d hdisj23 hb2o hb3o⟩,
           hne_of_d hdisj23 ha2o hb3o⟩
  have hw_x1 : G.Adj w (C[i1.val]'i1.isLt) :=
    (G.mem_neighborFinset w _).mp (hNw.symm ▸ (mem_filter.mp (mem_filter.mp hi1S).1).2)
  have hw_x2 : G.Adj w (C[(nextX C X i1).val]'(nextX C X i1).isLt) :=
    (G.mem_neighborFinset w _).mp (hNw.symm ▸ (arcLen_spec hXsub hX2 i1).2.2.1)
  have hadj_x_a : ∀ j ∈ IX_S, ∀ k ∈ ({i1, i2, i3} : Finset (Fin C.length)),
      j ∈ ({i1, i2, i3} : Finset (Fin C.length)) →
      G.Adj (C[j.val]'j.isLt) (segL C k) := by
    intro j hjS k hk hj123
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    have hmem : C[j.val]'j.isLt ∈ G.neighborFinset (segL C j) ∩ X :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hends j hjS).2.2.2.1.symm, hjX⟩
    have heq_j : G.neighborFinset (segL C j) ∩ X = G.neighborFinset (segL C k) ∩ X := by
      simp only [mem_insert, mem_singleton] at hj123 hk
      rcases hj123 with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
      · rfl
      · exact hNX_L12
      · exact hNX_L12.trans hNX_L23
      · exact hNX_L12.symm
      · rfl
      · exact hNX_L23
      · exact (hNX_L12.trans hNX_L23).symm
      · exact hNX_L23.symm
      · rfl
    rw [heq_j] at hmem
    exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp hmem).1).symm
  have hadj_b_x : ∀ j ∈ IX_S, ∀ k ∈ ({i1, i2, i3} : Finset (Fin C.length)),
      j ∈ ({i1, i2, i3} : Finset (Fin C.length)) →
      G.Adj (segR C X k) (C[(nextX C X j).val]'(nextX C X j).isLt) := by
    intro j hjS k hk hj123
    have hnxX : C[(nextX C X j).val]'(nextX C X j).isLt ∈ X := (arcLen_spec hXsub hX2 j).2.2.1
    have hmem : C[(nextX C X j).val]'(nextX C X j).isLt ∈ G.neighborFinset (segR C X j) ∩ X :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hends j hjS).2.2.2.2.symm, hnxX⟩
    have heq_j : G.neighborFinset (segR C X j) ∩ X = G.neighborFinset (segR C X k) ∩ X := by
      simp only [mem_insert, mem_singleton] at hj123 hk
      rcases hj123 with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
      · rfl
      · exact hNX_R12
      · exact hNX_R12.trans hNX_R23
      · exact hNX_R12.symm
      · rfl
      · exact hNX_R23
      · exact (hNX_R12.trans hNX_R23).symm
      · exact hNX_R23.symm
      · rfl
    rw [heq_j] at hmem
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hmem).1
  rcases hsep with h23_ord | h32_ord
  · exact size2_tourn_surgery C hCmax w hw L0 hL0path hL0len (fun _ hz => mem_cycleArc.mp hz)
      a1 b1 a2 b2 a3 b3 a2 b2 a3 b3 (C[i1.val]'i1.isLt) (C[(nextX C X i1).val]'(nextX C X i1).isLt)
      p2 p3 hp2_3 h23_ord hp3_c hL0_0 hL0_1 hL0_2 hL0_last hL0_p2 hL0_p21 hL0_p3 hL0_p31 rfl h6_nd
      hw_x1 hw_x2 ha3_b1 hseg1.symm ha1_b2 ha2_b3
      (hL0_p2m.symm ▸ hadj_x_a i2 hi2S i3 (by simp) (by simp))
      (hL0_p22.symm ▸ hadj_b_x i2 hi2S i2 (by simp) (by simp))
      (hL0_p3m.symm ▸ hadj_x_a i3 hi3S i2 (by simp) (by simp))
      (hL0_p32.symm ▸ hadj_b_x i3 hi3S i3 (by simp) (by simp))
  · exact size2_tourn_surgery C hCmax w hw L0 hL0path hL0len (fun _ hz => mem_cycleArc.mp hz)
      a1 b1 a2 b2 a3 b3 a3 b3 a2 b2 (C[i1.val]'i1.isLt) (C[(nextX C X i1).val]'(nextX C X i1).isLt)
      p3 p2 hp3_3 h32_ord hp2_c hL0_0 hL0_1 hL0_2 hL0_last hL0_p3 hL0_p31 hL0_p2 hL0_p21
      (by ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) h6_nd
      hw_x1 hw_x2 ha3_b1 hseg1.symm ha1_b2 ha2_b3
      (hL0_p3m.symm ▸ hadj_x_a i3 hi3S i3 (by simp) (by simp))
      (hL0_p32.symm ▸ hadj_b_x i3 hi3S i2 (by simp) (by simp))
      (hL0_p2m.symm ▸ hadj_x_a i2 hi2S i2 (by simp) (by simp))
      (hL0_p22.symm ▸ hadj_b_x i2 hi2S i3 (by simp) (by simp))

private lemma size2_kill_tournament [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (_hwX : w ∉ X) (hwY : w ∉ Y)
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
    (hX_eq_K : X.card = vertexConnectivity G)
    (hNw : G.neighborFinset w = X)
    (hn_eq : Fintype.card V = 3 * vertexConnectivity G)
    (hW'_empty : (univ \ C.toFinset).erase w = ∅)
    (hall2 : ∀ i ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i), segLen C X i = 2)
    (hdeg_all : ∀ i ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i),
      (G.neighborFinset (segL C i)).card = vertexConnectivity G ∧
      (G.neighborFinset (segR C X i)).card = vertexConnectivity G)
    (hX_part_all : ∀ i ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i), ∀ x ∈ X,
      (G.Adj (segL C i) x ∨ G.Adj (segR C X i) x) ∧ ¬ (G.Adj (segL C i) x ∧ G.Adj (segR C X i) x))
    (hpair_all : ∀ i ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i),
      ∀ j ∈ (((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
        (fun i => 2 ≤ segLen C X i)).erase i,
      (G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card = 1) :
    False := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let K := vertexConnectivity G
  have hX2 : 2 ≤ X.card := by omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W := univ \ C.toFinset
  obtain ⟨_, _, hIX_sum, hS_eq, hS_card, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_card
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simpa using hw⟩
  have hW_eq : W = {w} := by
    ext z; constructor
    · intro hz; by_contra hne
      have hne' : z ≠ w := fun e => hne (mem_singleton.mpr e)
      exact absurd (mem_erase.mpr ⟨hne', hz⟩) (by rw [hW'_empty]; exact notMem_empty z)
    · intro hz; rw [mem_singleton.mp hz]; exact hwW
  have hW_card : W.card = 1 := by rw [hW_eq, card_singleton]
  have hS_eq2r : S.card = 2 * IX_S.card := by
    rw [hS_card]
    calc ∑ i ∈ IX_S, segLen C X i = ∑ _i ∈ IX_S, 2 := sum_congr rfl fun i hi => hall2 i hi
      _ = IX_S.card * 2 := by rw [sum_const, smul_eq_mul]
      _ = 2 * IX_S.card := mul_comm _ _
  have hcard_all : X.card + Y.card + S.card + W.card = Fintype.card V := by
    have h1 : S.card + (X ∪ Y).card = C.toFinset.card :=
      card_sdiff_add_card_eq_card (union_subset hXsub hYsub)
    have h2 : W.card + C.toFinset.card = (univ : Finset V).card :=
      card_sdiff_add_card_eq_card (subset_univ C.toFinset)
    rw [card_union_of_disjoint hdisjXY] at h1
    rw [card_univ] at h2
    omega
  have hY_card1 : Y.card = 1 := by omega
  have hr_ge4 : 4 ≤ IX_S.card := by omega
  obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hY_card1
  have hy0_mem : y0 ∈ Y := hy0_eq.symm ▸ mem_singleton_self y0
  have hNy0 : G.neighborFinset y0 = X :=
    eq_of_subset_of_card_le (hNsub y0 (mem_insert_of_mem hy0_mem)) (by
      have : K ≤ (G.neighborFinset y0).card := connectivity_le_neighbor_card y0
      omega)
  have hopen2 : ∀ i ∈ IX_S, openArc C X i = {segL C i, segR C X i} := by
    intro i hi; have hlen2 := hall2 i hi
    ext z; simp only [openArc, hlen2, mem_image, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      have hc : s = 1 ∨ s = 2 := by omega
      rcases hc with rfl | rfl; exact Or.inl rfl; exact Or.inr (by simp [segR, hlen2])
    · rintro (rfl | rfl)
      exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩; exact ⟨2, ⟨by omega, le_rfl⟩, by simp [segR, hlen2]⟩
  have hseg_adj : ∀ i ∈ IX_S, G.Adj (segL C i) (segR C X i) := by
    intro i hi; have hlen2 := hall2 i hi
    have hstep := isSimpleCycle_adj_mod hC (cycNext C.length i.val)
    have h1 : cycNext C.length i.val % C.length = cycNext C.length i.val := Nat.mod_eq_of_lt (cycNext_lt (by omega))
    have h2 : (cycNext C.length i.val + 1) % C.length = (i.val + segLen C X i) % C.length := by
      rw [hlen2]; unfold cycNext; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [segL, segR, h1, h2] using hstep
  have hno_LL : ∀ i ∈ IX_S, ∀ j ∈ IX_S, i ≠ j → ¬ G.Adj (segL C i) (segL C j) := fun i hi j hj hij =>
    hW2a i j hij (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp (mem_filter.mp hj).1).2
  have hno_RR : ∀ i ∈ IX_S, ∀ j ∈ IX_S, i ≠ j → ¬ G.Adj (segR C X i) (segR C X j) := by
    intro i hi j hj hij
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi).1).2
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hj).1).2
    let ni := nextX C X i
    let nj := nextX C X j
    have hne : ni ≠ nj := fun e => hij (nextX_injOn hXsub hX2
      (mem_filter.mpr ⟨mem_univ i, hiX⟩) (mem_filter.mpr ⟨mem_univ j, hjX⟩) e)
    have hpi : cycPrev C.length ni.val = (i.val + segLen C X i) % C.length := by
      have h1 := (arcLen_spec hXsub hX2 i).1
      simpa [segLen] using (cycAdd_pred (by omega) h1 ni.isLt rfl).symm
    have hpj : cycPrev C.length nj.val = (j.val + segLen C X j) % C.length := by
      have h1 := (arcLen_spec hXsub hX2 j).1
      simpa [segLen] using (cycAdd_pred (by omega) h1 nj.isLt rfl).symm
    simpa [segR, hpi, hpj] using hW2b ni nj hne (arcLen_spec hXsub hX2 i).2.2.1 (arcLen_spec hXsub hX2 j).2.2.1
  -- Tournament property: for distinct i, j ∈ IX_S, exactly one of a_i ~ b_j or b_i ~ a_j holds
  have htourn : ∀ i ∈ IX_S, ∀ j ∈ IX_S, i ≠ j →
      (G.Adj (segL C i) (segR C X j) ∨ G.Adj (segR C X i) (segL C j)) ∧
      ¬ (G.Adj (segL C i) (segR C X j) ∧ G.Adj (segR C X i) (segL C j)) := by
    intro i hi j hj hij
    have h1 := hpair_all i hi j (mem_erase.mpr ⟨hij.symm, hj⟩)
    have hna : G.neighborFinset (segL C i) ∩ openArc C X j =
        if G.Adj (segL C i) (segR C X j) then {segR C X j} else ∅ := by
      rw [hopen2 j hj]; split_ifs with h
      · ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl⟩; exact (hno_LL i hi j hj hij hz).elim; rfl
        · rintro rfl; exact ⟨h, Or.inr rfl⟩
      · ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨hz, rfl | rfl⟩; exact hno_LL i hi j hj hij hz; exact h hz
    have hnb : G.neighborFinset (segR C X i) ∩ openArc C X j =
        if G.Adj (segR C X i) (segL C j) then {segL C j} else ∅ := by
      rw [hopen2 j hj]; split_ifs with h
      · ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl⟩; rfl; exact (hno_RR i hi j hj hij hz).elim
        · rintro rfl; exact ⟨h, Or.inl rfl⟩
      · ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨hz, rfl | rfl⟩; exact h hz; exact hno_RR i hi j hj hij hz
    rw [hna, hnb] at h1
    by_cases hL : G.Adj (segL C i) (segR C X j) <;> by_cases hR : G.Adj (segR C X i) (segL C j)
    · simp [hL, hR] at h1
    · exact ⟨Or.inl hL, fun ⟨_, hr⟩ => hR hr⟩
    · exact ⟨Or.inr hR, fun ⟨hl, _⟩ => hL hl⟩
    · simp [hL, hR] at h1
  let outNbr : Fin C.length → Finset (Fin C.length) :=
    fun i => IX_S.filter (fun j => j ≠ i ∧ G.Adj (segL C i) (segR C X j))
  have hout_deg : ∀ i ∈ IX_S, (G.neighborFinset (segL C i) ∩ X).card + 1 + (outNbr i).card = K := by
    intro i hi
    let a := segL C i
    let b := segR C X i
    have hdeg := (hdeg_all i hi).1
    have hR_img : (outNbr i).image (segR C X) = G.neighborFinset a ∩ ((IX_S.erase i).biUnion (openArc C X)) := by
      ext z; simp only [mem_image, outNbr, mem_filter, mem_inter, G.mem_neighborFinset, mem_biUnion, mem_erase]
      constructor
      · rintro ⟨j, ⟨hjS, hji, haj⟩, rfl⟩
        exact ⟨haj, j, ⟨hji, hjS⟩, (hends j hjS).2.1⟩
      · rintro ⟨haz, j, ⟨hji, hjS⟩, hzj⟩
        rw [hopen2 j hjS, mem_insert, mem_singleton] at hzj
        rcases hzj with rfl | rfl
        · exact (hno_LL i hi j hjS hji.symm haz).elim
        · exact ⟨j, ⟨hjS, hji, haz⟩, rfl⟩
    have hR_inj : Set.InjOn (segR C X) (outNbr i : Set (Fin C.length)) := by
      intro u hu v hv heq
      by_contra huv
      have huS : u ∈ IX_S := (mem_filter.mp (mem_coe.mp hu)).1
      have hvS : v ∈ IX_S := (mem_filter.mp (mem_coe.mp hv)).1
      exact Finset.disjoint_left.mp (openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp huS).1).2 (mem_filter.mp (mem_filter.mp hvS).1).2 huv)
        (hends u huS).2.1 (heq ▸ (hends v hvS).2.1)
    have hR_card : (outNbr i).card = (G.neighborFinset a ∩ ((IX_S.erase i).biUnion (openArc C X))).card := by
      rw [← hR_img, card_image_of_injOn hR_inj]
    have hpart : G.neighborFinset a = (G.neighborFinset a ∩ X) ∪ {b} ∪
        (G.neighborFinset a ∩ ((IX_S.erase i).biUnion (openArc C X))) := by
      ext z; simp only [mem_union, mem_inter, mem_singleton]
      constructor
      · intro hz
        have haz := (G.mem_neighborFinset a z).mp hz
        by_cases hzC : z ∈ C.toFinset
        · by_cases hzX : z ∈ X
          · exact Or.inl (Or.inl ⟨hz, hzX⟩)
          · by_cases hzY : z ∈ Y
            · have haX : a ∈ X := hNsub z (mem_insert_of_mem hzY) ((G.mem_neighborFinset z a).mpr haz.symm)
              exact (Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 i) (hends i hi).1 haX).elim
            · have hzS : z ∈ S := mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩
              rw [hS_eq] at hzS
              obtain ⟨j, hjS, hzj⟩ := mem_biUnion.mp hzS
              by_cases hji : j = i
              · subst j; rw [hopen2 i hi, mem_insert, mem_singleton] at hzj
                rcases hzj with rfl | rfl; exact (haz.ne rfl).elim; exact Or.inl (Or.inr rfl)
              · exact Or.inr ⟨hz, mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hji, hjS⟩, hzj⟩⟩
        · have hzw : z = w := mem_singleton.mp (hW_eq ▸ mem_sdiff.mpr ⟨mem_univ z, hzC⟩)
          subst z
          have haX : a ∈ X := hNsub w (mem_insert_self w Y) ((G.mem_neighborFinset w a).mpr haz.symm)
          exact (Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 i) (hends i hi).1 haX).elim
      · rintro ((⟨hz, _⟩ | rfl) | ⟨hz, _⟩)
        · exact hz
        · exact (G.mem_neighborFinset a b).mpr (hseg_adj i hi)
        · exact hz
    have hd1 : Disjoint (G.neighborFinset a ∩ X) {b} := by
      rw [Finset.disjoint_singleton_right]
      intro h; exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 i) (hends i hi).2.1 (mem_inter.mp h).2
    have hd2 : Disjoint ((G.neighborFinset a ∩ X) ∪ {b})
        (G.neighborFinset a ∩ ((IX_S.erase i).biUnion (openArc C X))) := by
      rw [Finset.disjoint_union_left]
      refine ⟨(Finset.disjoint_left.mpr fun z hzX hzR => by
        obtain ⟨j, _, hzj⟩ := mem_biUnion.mp hzR
        exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 j) hzj hzX).mono inter_subset_right inter_subset_right,
        Finset.disjoint_singleton_left.mpr fun h => by
          obtain ⟨j, hj, hbj⟩ := mem_biUnion.mp (mem_inter.mp h).2
          have hji : j ≠ i := (mem_erase.mp hj).1
          have hjS : j ∈ IX_S := (mem_erase.mp hj).2
          exact Finset.disjoint_left.mp (openArc_disjoint_openArc hC.2.1 hXsub hX2
            (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp (mem_filter.mp hjS).1).2 hji.symm)
            (hends i hi).2.1 hbj⟩
    have hc := congrArg Finset.card hpart
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton, ← hR_card, hdeg] at hc
    dsimp only [a, K]; exact hc.symm
  -- Monotonicity along tournament edges: j ∈ outNbr i → N_X(a_i) ⊆ N_X(a_j) and d⁺(j) ≤ d⁺(i)
  have hmono : ∀ i ∈ IX_S, ∀ j ∈ outNbr i,
      G.neighborFinset (segL C i) ∩ X ⊆ G.neighborFinset (segL C j) ∩ X ∧
      G.neighborFinset (segR C X j) ∩ X ⊆ G.neighborFinset (segR C X i) ∩ X ∧
      (outNbr j).card ≤ (outNbr i).card := by
    intro i hi j hj
    have hjS : j ∈ IX_S := (mem_filter.mp hj).1
    have hadj : G.Adj (segL C i) (segR C X j) := (mem_filter.mp hj).2.2
    have hRsub : G.neighborFinset (segR C X j) ∩ X ⊆ G.neighborFinset (segR C X i) ∩ X := by
      intro x hx
      have hxX : x ∈ X := (mem_inter.mp hx).2
      have hbx : G.Adj (segR C X j) x := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
      have hna : ¬ G.Adj (segL C i) x := fun hax =>
        isIndepSet_neighborSet_of_triangleFree G htri (segR C X j) hadj.symm hbx hax.ne hax
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((hX_part_all i hi x hxX).1.resolve_left hna), hxX⟩
    have hLsub : G.neighborFinset (segL C i) ∩ X ⊆ G.neighborFinset (segL C j) ∩ X := by
      intro x hx
      have hxX : x ∈ X := (mem_inter.mp hx).2
      have hax : G.Adj (segL C i) x := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
      have hnb : ¬ G.Adj (segR C X j) x := fun hbx =>
        isIndepSet_neighborSet_of_triangleFree G htri (segL C i) hadj hax hbx.ne hbx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((hX_part_all j hjS x hxX).1.resolve_right hnb), hxX⟩
    have hdi := hout_deg i hi
    have hdj := hout_deg j hjS
    have hle := card_le_card hLsub
    exact ⟨hLsub, hRsub, by omega⟩
  have hIX_S_ne : IX_S.Nonempty := Finset.card_pos.mp (by omega)
  let degImg := IX_S.image (fun i => (outNbr i).card)
  let dmin := degImg.min' (hIX_S_ne.image _)
  let Tmin := IX_S.filter (fun i => (outNbr i).card = dmin)
  have hTmin_ne : Tmin.Nonempty := by
    obtain ⟨i, hi, hdi⟩ := mem_image.mp (Finset.min'_mem degImg (hIX_S_ne.image _))
    exact ⟨i, mem_filter.mpr ⟨hi, hdi⟩⟩
  have hdmin_le : ∀ i ∈ IX_S, dmin ≤ (outNbr i).card := fun i hi =>
    Finset.min'_le degImg _ (mem_image.mpr ⟨i, hi, rfl⟩)
  by_cases hd0 : dmin = 0
  · -- Sink case: d⁺(i0) = 0 ⇒ insert (segL i0) (insert x0 (N(x0))) is a (K + 3)-tree!
    obtain ⟨i0, hi0T⟩ := hTmin_ne
    have hi0S : i0 ∈ IX_S := (mem_filter.mp hi0T).1
    have hout0 : (outNbr i0).card = 0 := hd0 ▸ (mem_filter.mp hi0T).2
    let x0 := C[(nextX C X i0).val]'(nextX C X i0).isLt
    have hx0X : x0 ∈ X := (arcLen_spec hXsub hX2 i0).2.2.1
    have hx0_deg : (G.neighborFinset x0).card = K + 1 := by
      have hopen_hit : ∀ j ∈ IX_S, (G.neighborFinset x0 ∩ openArc C X j).card = 1 := by
        intro j hj; rw [hopen2 j hj]
        rcases hX_part_all j hj x0 hx0X with ⟨h1 | h2, hnb⟩
        · have heq : G.neighborFinset x0 ∩ {segL C j, segR C X j} = {segL C j} := by
            ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hz, rfl | rfl⟩; rfl; exact (hnb ⟨h1, hz.symm⟩).elim
            · rintro rfl; exact ⟨h1.symm, Or.inl rfl⟩
          rw [heq, card_singleton]
        · have heq : G.neighborFinset x0 ∩ {segL C j, segR C X j} = {segR C X j} := by
            ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hz, rfl | rfl⟩; exact (hnb ⟨hz.symm, h2⟩).elim; rfl
            · rintro rfl; exact ⟨h2.symm, Or.inr rfl⟩
          rw [heq, card_singleton]
      have hS_cnt : (G.neighborFinset x0 ∩ S).card = K - 1 := by
        have hdisj_arcs : (IX_S : Set (Fin C.length)).PairwiseDisjoint (fun j => G.neighborFinset x0 ∩ openArc C X j) := by
          intro a ha b hb hab
          exact (openArc_disjoint_openArc hC.2.1 hXsub hX2
            (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
            (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hab).mono inter_subset_right inter_subset_right
        have hbi : G.neighborFinset x0 ∩ S = IX_S.biUnion (fun j => G.neighborFinset x0 ∩ openArc C X j) := by
          rw [hS_eq, inter_biUnion]
        rw [hbi, card_biUnion hdisj_arcs]
        calc ∑ j ∈ IX_S, (G.neighborFinset x0 ∩ openArc C X j).card
            = ∑ _j ∈ IX_S, 1 := sum_congr rfl hopen_hit
          _ = IX_S.card := by simp
          _ = K - 1 := by omega
      have hsub : insert w (insert y0 (G.neighborFinset x0 ∩ S)) ⊆ G.neighborFinset x0 := by
        refine insert_subset ((G.mem_neighborFinset x0 w).mpr ((G.mem_neighborFinset w x0).mp (hNw.symm ▸ hx0X)).symm)
          (insert_subset ((G.mem_neighborFinset x0 y0).mpr ((G.mem_neighborFinset y0 x0).mp (hNy0.symm ▸ hx0X)).symm)
            inter_subset_left)
      have hwy0 : w ≠ y0 := fun e => hwY (e ▸ hy0_mem)
      have hwS : w ∉ G.neighborFinset x0 ∩ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp (mem_inter.mp h).2).1)
      have hy0S : y0 ∉ G.neighborFinset x0 ∩ S := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_union_right X hy0_mem)
      have hlb := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hwy0, hwS]), card_insert_of_notMem hy0S, hS_cnt] at hlb
      have hub := neighbor_card_le_connectivity_add_one htri ht x0
      omega
    -- Build induced tree insert (segL i0) (insert x0 (G.neighborFinset x0)) of size K + 3!
    have hstar := star_isTree x0 (G.neighborFinset x0)
      (fun a ha b hb hne => isIndepSet_neighborSet_of_triangleFree G htri x0
        ((G.mem_neighborFinset x0 a).mp ha) ((G.mem_neighborFinset x0 b).mp hb) hne)
      (fun z hz => (G.mem_neighborFinset x0 z).mp hz)
    have ha0_not_x0 : segL C i0 ≠ x0 := fun e =>
      Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 i0) (hends i0 hi0S).1 (e ▸ hx0X)
    have hx0_b0 : G.Adj x0 (segR C X i0) := (hends i0 hi0S).2.2.2.2
    have ha0_b0 : G.Adj (segL C i0) (segR C X i0) := hseg_adj i0 hi0S
    have ha0_not_Nx0 : segL C i0 ∉ G.neighborFinset x0 := fun h =>
      isIndepSet_neighborSet_of_triangleFree G htri (segR C X i0) hx0_b0.symm ha0_b0.symm
        ((G.mem_neighborFinset x0 _).mp h).ne ((G.mem_neighborFinset x0 _).mp h)
    have htree := hstar.induce_insert_of_unique_adj (by simp [ha0_not_x0, ha0_not_Nx0])
      (mem_insert_of_mem ((G.mem_neighborFinset x0 _).mpr hx0_b0)) ha0_b0 (by
        intro z hz ha0z
        rcases mem_insert.mp hz with rfl | hzN
        · exact (ha0_not_Nx0 ((G.mem_neighborFinset x0 _).mpr ha0z.symm)).elim
        · have hx0z := (G.mem_neighborFinset x0 z).mp hzN
          by_cases hzC : z ∈ C.toFinset
          · by_cases hzX : z ∈ X
            · exact (isIndepSet_neighborSet_of_triangleFree G htri w
                ((G.mem_neighborFinset w x0).mp (hNw.symm ▸ hx0X))
                ((G.mem_neighborFinset w z).mp (hNw.symm ▸ hzX)) hx0z.ne hx0z).elim
            · by_cases hzY : z ∈ Y
              · exact (Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 i0) (hends i0 hi0S).1
                  (hNsub z (mem_insert_of_mem hzY) ((G.mem_neighborFinset z _).mpr ha0z.symm))).elim
              · have hzS : z ∈ S := mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩
                rw [hS_eq] at hzS
                obtain ⟨j, hjS, hzj⟩ := mem_biUnion.mp hzS
                rw [hopen2 j hjS, mem_insert, mem_singleton] at hzj
                rcases hzj with rfl | rfl
                · by_cases hji : j = i0
                  · subst hji; exact (ha0z.ne rfl).elim
                  · exact (hno_LL i0 hi0S j hjS (Ne.symm hji) ha0z).elim
                · by_cases hji : j = i0
                  · subst hji; rfl
                  · have hjout : j ∈ outNbr i0 := mem_filter.mpr ⟨hjS, hji, ha0z⟩
                    have hpos : 0 < (outNbr i0).card := Finset.card_pos.mpr ⟨j, hjout⟩
                    omega
          · have hzw : z = w := mem_singleton.mp (hW_eq ▸ mem_sdiff.mpr ⟨mem_univ z, hzC⟩)
            subst z
            exact (Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 i0) (hends i0 hi0S).1
              (hNsub w (mem_insert_self w Y) ((G.mem_neighborFinset w _).mpr ha0z.symm))).elim)
    have hcard := card_le_largestInducedTreeSize htree
    rw [card_insert_of_notMem (by simp [ha0_not_x0, ha0_not_Nx0]),
      card_insert_of_notMem (by simp), hx0_deg] at hcard
    omega
  · -- Regular closed sub-tournament Tmin with dmin ≥ 1: find directed 3-cycle and build (c + 1)-cycle!
    have hd1 : 1 ≤ dmin := by omega
    have hTmin_closed : ∀ i ∈ Tmin, ∀ j ∈ outNbr i, j ∈ Tmin ∧
        G.neighborFinset (segL C i) ∩ X = G.neighborFinset (segL C j) ∩ X ∧
        G.neighborFinset (segR C X i) ∩ X = G.neighborFinset (segR C X j) ∩ X := by
      intro i hi j hj
      have hiS : i ∈ IX_S := (mem_filter.mp hi).1
      have hdi : (outNbr i).card = dmin := (mem_filter.mp hi).2
      have hjS : j ∈ IX_S := (mem_filter.mp hj).1
      obtain ⟨hLsub, hRsub, hle⟩ := hmono i hiS j hj
      have hdj : (outNbr j).card = dmin := by have := hdmin_le j hjS; omega
      have hLeq : G.neighborFinset (segL C i) ∩ X = G.neighborFinset (segL C j) ∩ X :=
        eq_of_subset_of_card_le hLsub (by
          have := hout_deg i hiS; have := hout_deg j hjS; omega)
      have hReq : G.neighborFinset (segR C X i) ∩ X = G.neighborFinset (segR C X j) ∩ X := by
        ext x; constructor <;> intro hx
        · have hxX : x ∈ X := (mem_inter.mp hx).2
          have hna : x ∉ G.neighborFinset (segL C i) ∩ X := fun h =>
            (hX_part_all i hiS x hxX).2 ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp h).1,
              (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩
          rw [hLeq] at hna
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            ((hX_part_all j hjS x hxX).1.resolve_left fun h => hna (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, hxX⟩)), hxX⟩
        · exact hRsub hx
      exact ⟨mem_filter.mpr ⟨hjS, hdj⟩, hLeq, hReq⟩
    obtain ⟨i1, hi1T⟩ := hTmin_ne
    have hi1S : i1 ∈ IX_S := (mem_filter.mp hi1T).1
    let O := outNbr i1
    have hOcard : O.card = dmin := (mem_filter.mp hi1T).2
    have hOsub : O ⊆ Tmin := fun j hj => (hTmin_closed i1 hi1T j hj).1
    -- Some i2 ∈ O has an out-neighbor i3 ∉ O
    have hex_out : ∃ i2 ∈ O, ∃ i3 ∈ outNbr i2, i3 ∉ O := by
      by_contra! hall
      have hsum_all : ∑ u ∈ O, (outNbr u ∩ O).card = dmin * dmin := by
        calc ∑ u ∈ O, (outNbr u ∩ O).card
            = ∑ u ∈ O, (outNbr u).card := sum_congr rfl fun u hu => by
                rw [inter_eq_left.mpr (hall u hu)]
          _ = ∑ _u ∈ O, dmin := sum_congr rfl fun u hu => (mem_filter.mp (hOsub hu)).2
          _ = dmin * dmin := by rw [sum_const, smul_eq_mul, hOcard]
      -- Double-count ordered distinct pairs in O
      have hdouble : 2 * ∑ u ∈ O, (outNbr u ∩ O).card = O.card * (O.card - 1) := by
        have h1 : ∀ u ∈ O, (outNbr u ∩ O).card = ∑ v ∈ O, if v ≠ u ∧ G.Adj (segL C u) (segR C X v) then 1 else 0 := by
          intro u _; rw [← card_filter]; congr 1; ext v
          simp only [mem_inter, outNbr, mem_filter]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨(mem_filter.mp (hOsub h3)).1, h2⟩, h3⟩⟩
        have h2 : ∑ u ∈ O, (outNbr u ∩ O).card =
            ∑ u ∈ O, ∑ v ∈ O, if u ≠ v ∧ G.Adj (segL C v) (segR C X u) then 1 else 0 := by
          rw [sum_congr rfl h1, Finset.sum_comm]
        have h3 : 2 * ∑ u ∈ O, (outNbr u ∩ O).card =
            ∑ u ∈ O, ∑ v ∈ O, ((if v ≠ u ∧ G.Adj (segL C u) (segR C X v) then 1 else 0) +
              (if u ≠ v ∧ G.Adj (segL C v) (segR C X u) then 1 else 0)) := by
          have hadd : (∑ u ∈ O, ∑ v ∈ O, if v ≠ u ∧ G.Adj (segL C u) (segR C X v) then 1 else 0) +
              (∑ u ∈ O, ∑ v ∈ O, if u ≠ v ∧ G.Adj (segL C v) (segR C X u) then 1 else 0) =
              ∑ u ∈ O, ∑ v ∈ O, ((if v ≠ u ∧ G.Adj (segL C u) (segR C X v) then 1 else 0) +
                (if u ≠ v ∧ G.Adj (segL C v) (segR C X u) then 1 else 0)) := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun u _ => (sum_add_distrib).symm
          have ha := sum_congr rfl h1
          omega
        rw [h3]
        have hpair_one : ∀ u ∈ O, ∑ v ∈ O, ((if v ≠ u ∧ G.Adj (segL C u) (segR C X v) then 1 else 0) +
            (if u ≠ v ∧ G.Adj (segL C v) (segR C X u) then 1 else 0)) = O.card - 1 := by
          intro u hu
          have hrewrite : ∀ v ∈ O, ((if v ≠ u ∧ G.Adj (segL C u) (segR C X v) then 1 else 0) +
              (if u ≠ v ∧ G.Adj (segL C v) (segR C X u) then 1 else 0)) = if v = u then 0 else 1 := by
            intro v hv
            by_cases hvu : v = u
            · subst hvu; simp
            · have huv : u ≠ v := Ne.symm hvu
              have huS : u ∈ IX_S := (mem_filter.mp (hOsub hu)).1
              have hvS : v ∈ IX_S := (mem_filter.mp (hOsub hv)).1
              rcases htourn u huS v hvS huv with ⟨hL | hR, hnb⟩
              · have hno : ¬ G.Adj (segL C v) (segR C X u) := fun h => hnb ⟨hL, h.symm⟩
                simp [hvu, huv, hL, hno]
              · have hno : ¬ G.Adj (segL C u) (segR C X v) := fun h => hnb ⟨h, hR⟩
                simp [hvu, huv, hR.symm, hno]
          rw [sum_congr rfl hrewrite, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one]
          have hfilt : O.filter (fun v => ¬ v = u) = O.erase u := by
            ext v; simp [mem_filter, mem_erase, and_comm]
          rw [hfilt, card_erase_of_mem hu]
        rw [sum_congr rfl hpair_one, sum_const, smul_eq_mul]
      rw [hsum_all, hOcard] at hdouble
      have hmul : dmin * (dmin - 1) ≤ dmin * dmin := Nat.mul_le_mul_left dmin (Nat.sub_le dmin 1)
      have hpos : 0 < dmin * dmin := Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨i2, hi2O, i3, hi3_out, hi3_notO⟩ := hex_out
    have hi2T : i2 ∈ Tmin := hOsub hi2O
    have hi2S : i2 ∈ IX_S := (mem_filter.mp hi2T).1
    have hi3T : i3 ∈ Tmin := (hTmin_closed i2 hi2T i3 hi3_out).1
    have hi3S : i3 ∈ IX_S := (mem_filter.mp hi3T).1
    have h12 : i1 ≠ i2 := (mem_filter.mp hi2O).2.1.symm
    have h23 : i2 ≠ i3 := (mem_filter.mp hi3_out).2.1.symm
    have h13 : i1 ≠ i3 := by
      intro e; subst e
      exact (htourn i1 hi1S i2 hi2S h12).2 ⟨(mem_filter.mp hi2O).2.2, (mem_filter.mp hi3_out).2.2.symm⟩
    have ha1_b2 : G.Adj (segL C i1) (segR C X i2) := (mem_filter.mp hi2O).2.2
    have ha2_b3 : G.Adj (segL C i2) (segR C X i3) := (mem_filter.mp hi3_out).2.2
    have ha3_b1 : G.Adj (segL C i3) (segR C X i1) := by
      have hnot : ¬ G.Adj (segL C i1) (segR C X i3) := fun h =>
        hi3_notO (mem_filter.mpr ⟨hi3S, h13.symm, h⟩)
      exact ((htourn i1 hi1S i3 hi3S h13).1.resolve_left hnot).symm
    have hNX_L12 : G.neighborFinset (segL C i1) ∩ X = G.neighborFinset (segL C i2) ∩ X :=
      (hTmin_closed i1 hi1T i2 hi2O).2.1
    have hNX_R12 : G.neighborFinset (segR C X i1) ∩ X = G.neighborFinset (segR C X i2) ∩ X :=
      (hTmin_closed i1 hi1T i2 hi2O).2.2
    have hNX_L23 : G.neighborFinset (segL C i2) ∩ X = G.neighborFinset (segL C i3) ∩ X :=
      (hTmin_closed i2 hi2T i3 hi3_out).2.1
    have hNX_R23 : G.neighborFinset (segR C X i2) ∩ X = G.neighborFinset (segR C X i3) ∩ X :=
      (hTmin_closed i2 hi2T i3 hi3_out).2.2
    exact size2_tourn_kill_3cycle C hC hCmax w hw X hXsub hX2 hNw hall2 hends
      i1 i2 i3 hi1S hi2S hi3S h12 h23 h13 (hseg_adj i1 hi1S) ha1_b2 ha2_b3 ha3_b1
      hNX_L12 hNX_R12 hNX_L23 hNX_R23

/-- Main theorem for the dense 1-tough compact regime `H1`:
every connected, 1-tough, triangle-free graph `G` with `5 ≤ κ(G)`, `tree(G) - 2 ≤ κ(G)`,
and `|V| ≤ 3 * κ(G)` has a Hamiltonian path (in fact, a Hamiltonian cycle). -/
theorem hamiltonian_path_of_dense_one_tough
    (hG : G.Connected) (hK5 : 5 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (htri : G.CliqueFree 3)
    (hn : Fintype.card V ≤ 3 * vertexConnectivity G) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let K := vertexConnectivity G
  have hdeg : ∀ v : V, K ≤ (G.neighborFinset v).card := fun v => connectivity_le_neighbor_card v
  -- Step 1: Take a longest simple cycle C (which has length ≥ 2 * K)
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
  let cmax := Slen.max' hSlen_ne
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
  -- If C already spans V, we immediately get a Hamiltonian path!
  by_cases hspan : C.length = Fintype.card V
  · exact hamiltonian_of_list_chain C ⟨hC.2.2.2.1, hC.2.1, hC.2.2.1⟩ hspan
  · -- Otherwise, pick w ∉ C and derive a contradiction!
    exfalso
    have hlt : C.toFinset.card < (univ : Finset V).card := by
      rw [List.toFinset_card_of_nodup hC.2.1, card_univ]
      have := hlen_le_n C hC
      omega
    have hss : C.toFinset ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun e => by
      rw [e] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨w, _, hw_not⟩ := Finset.exists_of_ssubset hss
    have hw : w ∉ C := by simpa using hw_not
    have hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v :=
      dominating_of_longest_cycle htri K (by omega) hdeg hn C hC hCge hCmax
    obtain ⟨X, Y, hXsub, hYsub, hdisjXY, hwX, hwY, hNsub, hYiff, hW1b, hW2a, hW2b, hW2c, hW3⟩ :=
      woodall_fixed_point_properties htri K (by omega) hdeg hn C hC hCge hCmax w hw
    obtain ⟨i0, hi0X, hi0_len⟩ :=
      exists_size2_segment hK5 htri ht htough hn C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b
    obtain ⟨hX_eq_K, hNw, hn_eq, _, _, hX_part0, _, hj_tight0⟩ :=
      size2_seg_tightness hK5 htri hn C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3 i0 hi0X hi0_len
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    have hX2 : 2 ≤ X.card := by omega
    -- Eliminate all size-3 segments, so every segment in IX_S has size 2!
    have hall2 : ∀ j ∈ IX_S, segLen C X j = 2 := by
      intro j hj
      by_cases hji : j = i0
      · subst hji; exact hi0_len
      · have hj_er : j ∈ IX_S.erase i0 := mem_erase.mpr ⟨hji, hj⟩
        obtain ⟨h23, _, h3ends⟩ := hj_tight0 j hj_er
        rcases h23 with h2 | h3
        · exact h2
        · exfalso
          exact size2_kill_seg3 htri C hC hCmax w hw X hXsub hX2 hNw hW2a hW2b i0 j hi0X
            (mem_filter.mp (mem_filter.mp hj).1).2 hi0_len h3 hX_part0 (h3ends h3)
    -- Apply size2_seg_tightness to EVERY segment i ∈ IX_S!
    have ht_all : ∀ i ∈ IX_S,
        (G.neighborFinset (segL C i)).card = K ∧
        (G.neighborFinset (segR C X i)).card = K ∧
        (∀ x ∈ X, (G.Adj (segL C i) x ∨ G.Adj (segR C X i) x) ∧ ¬ (G.Adj (segL C i) x ∧ G.Adj (segR C X i) x)) ∧
        (∀ w' ∈ (univ \ C.toFinset).erase w,
          (G.Adj w' (segL C i) ∨ G.Adj w' (segR C X i)) ∧ ¬ (G.Adj w' (segL C i) ∧ G.Adj w' (segR C X i))) ∧
        (∀ j ∈ IX_S.erase i,
          (G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card = 1) := by
      intro i hi
      have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi).1).2
      have hlen2 := hall2 i hi
      obtain ⟨_, _, _, hda, hdb, hXp, hWp, hjt⟩ :=
        size2_seg_tightness hK5 htri hn C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3 i hiX hlen2
      refine ⟨hda, hdb, hXp, hWp, fun j hj => ?_⟩
      have h2 := (hjt j hj).2.1
      have hj2 := hall2 j (mem_erase.mp hj).2
      rw [hj2] at h2; omega
    -- Check 2 ≤ IX_S.card via 1-toughness
    obtain ⟨_, _, hIX_sum, hS_eq, _, hends⟩ :=
      seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
    change IX_S.card + Y.card = X.card at hIX_sum
    have hr2 : 2 ≤ IX_S.card := by
      let S := C.toFinset \ (X ∪ Y)
      change S = IX_S.biUnion (openArc C X) at hS_eq
      have hq2 := two_le_seg_count_of_one_tough htough X Y S w (Finset.card_pos.mp (by omega))
        hdisjXY (Finset.disjoint_left.mpr fun x hx hS => (mem_sdiff.mp hS).2 (mem_union_left Y hx))
        (Finset.disjoint_left.mpr fun y hy hS => (mem_sdiff.mp hS).2 (mem_union_right X hy))
        hwX hwY (fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)) hNsub
        (fun hlt => by
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < IX_S.card)
          exact ⟨segL C j, hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hj, (hends j hj).1⟩⟩) (by omega)
      omega
    -- Kill t ≥ 2 (forces W' = ∅)!
    have hW'_empty : (univ \ C.toFinset).erase w = ∅ :=
      size2_kill_t_ge_2 hK5 htri ht C hC w hw hdom X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW2c
        hX_eq_K hn_eq hr2 hall2 (fun i hi => (ht_all i hi).2.2.1) (fun i hi => (ht_all i hi).2.2.2.1)
    -- Kill t = 1 via tournament elimination!
    exact size2_kill_tournament hK5 htri ht C hC hCmax w hw X Y hXsub hYsub hdisjXY hwX hwY
      hNsub hYiff hW1b hW2a hW2b hX_eq_K hNw hn_eq hW'_empty hall2
      (fun i hi => ⟨(ht_all i hi).1, (ht_all i hi).2.1⟩)
      (fun i hi => (ht_all i hi).2.2.1)
      (fun i hi => (ht_all i hi).2.2.2.2)


end

end OMA.H1DenseProof

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V _ _ G hG _ hK5 _ ht htough _ htri _ _ _ hn _ _
  exact OMA.H1DenseProof.hamiltonian_path_of_dense_one_tough hG hK5 ht htough htri hn
