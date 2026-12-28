-- Credit: @tals202
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction of the Dominating Sparse 1-Tough Regime (`H2.R1.H1`) of Conjecture 199

This reduction advances the dominating sparse 1-tough compact regime
`3 * κ + 2 ≤ |V| ≤ 4 * κ - 1` (`5 ≤ κ`) in four ways:

1. **Universal size-2 segment existence up to `3 * κ + 4`**: proves that every dominating
   longest cycle with `|V| ≤ 3 * κ + 4` and `5 ≤ κ` has a length-2 Woodall segment (`r_2 ≥ 1`).
2. **General `t`-Insertion cycle surgery and Gallai-Hasse-Roy-Vitaver + Turan**: proves
   `gallai_roy_coloring` and `turan_nonedge_count`, together with general `t`-insertion
   Hamiltonian path surgery on disjoint length-2 segments.
3. **Complete traceability for `|V| = 3 * κ + 2` (all `κ ≥ 5`)**: exports
   `hamiltonian_path_of_card_eq_three_mul_add_two_of_dom`.
4. **Asymptotic traceability for `|V| = 3 * κ + 3` (`κ ≥ 26`) and `|V| = 3 * κ + 4` (`κ ≥ 41`)**:
   exports `hamiltonian_path_of_card_eq_three_mul_add_three_of_dom_large` and
   `hamiltonian_path_of_card_eq_three_mul_add_four_of_dom_large`, splitting `H2.R1.H1` into:
   - `H1`: The finite residual of the `r_2 ≥ 1` boundary
     `((|V| = 3 * κ + 3 ∧ κ ≤ 25) ∨ (|V| = 3 * κ + 4 ∧ κ ≤ 40))`.
   - `H2`: The high dominating sparse regime `3 * κ + 5 ≤ |V| ≤ 4 * κ - 1` (`κ ≥ 6`).
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph Finset
open scoped BigOperators
open WrittenOnTheWallII.GraphConjecture199
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}


omit [Fintype V] [DecidableEq V] in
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

-- SHARED_BASICS_END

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


/- ### Generalized `size2_kill_seg3` (only requires `C[i0], C[nextX i0] ∈ N(w)` and `C[j], C[nextX j]` hit by `{a0, b0}`) -/

omit [Fintype V] in
private lemma size2_kill_seg3_gen [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (i0 j : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hjX : C[j.val]'j.isLt ∈ X)
    (hi0_len : segLen C X i0 = 2) (hj_len : segLen C X j = 3)
    (hw_x1 : G.Adj w (C[i0.val]'i0.isLt))
    (hw_x2 : G.Adj w (C[(nextX C X i0).val]'(nextX C X i0).isLt))
    (hu_hit : G.Adj (segL C i0) (C[j.val]'j.isLt) ∨ G.Adj (segR C X i0) (C[j.val]'j.isLt))
    (hv_hit : G.Adj (segL C i0) (C[(nextX C X j).val]'(nextX C X j).isLt) ∨
      G.Adj (segR C X i0) (C[(nextX C X j).val]'(nextX C X j).isLt))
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
    exact (hu_hit.resolve_right hnu_b0).symm
  have hv_b0 : G.Adj v b0 := by
    have hnv_a0 : ¬ G.Adj a0 v := fun h =>
      isIndepSet_neighborSet_of_triangleFree G htri bj hv_bj.symm ha0_bj.symm h.ne.symm h.symm
    exact (hv_hit.resolve_left hnv_a0).symm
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

/- ### `r_2 = 0` impossibility for ALL `|V| ≤ 3 * κ + 4` and ALL `κ ≥ 5` -/

private lemma r2_zero_arith_3k4 (K k q r s t eXS eXW eWS b : ℕ)
    (hK5 : 5 ≤ K) (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k)
    (ht : 2 ≤ t) (hs : 3 * r ≤ s) (hn : k + q + s + t ≤ 3 * K + 4)
    (hb : (t = 2 ∧ b = 0) ∨ (3 ≤ t ∧ b = 2))
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + b))
    (hMantel : 2 * K * s ≤ 2 * eXS + s * s + 2 * eWS) :
    False := by
  set d : ℤ := (k : ℤ) - (K : ℤ)
  set B : ℤ := (s : ℤ) - 3 * (r : ℤ)
  set t' : ℤ := (t : ℤ) - 1
  set c : ℤ := (k : ℤ) + (q : ℤ) + (s : ℤ) + (t : ℤ) - 3 * (K : ℤ)
  have hd0 : 0 ≤ d := by omega
  have hB0 : 0 ≤ B := by omega
  have ht'1 : 1 ≤ t' := by omega
  have hc4 : c ≤ 4 := by omega
  have hr2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hKZ : (K : ℤ) = 2 * (r : ℤ) + 2 * d + B + t' + 1 - c := by omega
  have hqZ : (q : ℤ) = (r : ℤ) + 3 * d + B + t' + 1 - c := by omega
  have hsZ : (s : ℤ) = 3 * (r : ℤ) + B := by omega
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
    have h1 : ((eXS + eXW : ℕ) : ℤ) ≤ ((r * K + (k - K) : ℕ) : ℤ) := by exact_mod_cast heX_ub
    push_cast at h1; have hsub : ((k - K : ℕ) : ℤ) = d := by omega
    rw [hsub] at h1; exact h1
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) + 2 * ((q : ℤ) + 1) * d := by
    have h1 : ((2 * (q + 1) * r : ℕ) : ℤ) ≤ ((eXS + 2 * (q + 1) * (k - K) : ℕ) : ℤ) := by exact_mod_cast hDS
    push_cast at h1; have hsub : ((k - K : ℕ) : ℤ) = d := by omega
    rw [hsub] at h1; exact h1
  have heW_lbZ : t' * (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by
    have h1 : (((t - 1) * K : ℕ) : ℤ) ≤ ((eXW + eWS : ℕ) : ℤ) := by exact_mod_cast heW_lb
    push_cast at h1; have hsub : ((t - 1 : ℕ) : ℤ) = t' := by omega
    rw [hsub] at h1; exact h1
  have heWS_ubZ : (eWS : ℤ) ≤ t' * ((r : ℤ) + B + (b : ℤ)) := by
    have h1 : ((eWS : ℕ) : ℤ) ≤ (((t - 1) * (s - 2 * r + b) : ℕ) : ℤ) := by exact_mod_cast heWS_ub
    push_cast at h1
    have hsub1 : ((t - 1 : ℕ) : ℤ) = t' := by omega
    have hsub2 : ((s - 2 * r : ℕ) : ℤ) = (r : ℤ) + B := by omega
    rw [hsub1, hsub2] at h1; exact h1
  have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) * (s : ℤ) + 2 * (eWS : ℤ) := by
    have h1 : ((2 * K * s : ℕ) : ℤ) ≤ ((2 * eXS + s * s + 2 * eWS : ℕ) : ℤ) := by exact_mod_cast hMantel
    push_cast at h1; exact h1
  have heXW_lb1 : t' * ((r : ℤ) + 2 * d + t' + 1 - c - (b : ℤ)) ≤ (eXW : ℤ) := by
    have : t' * ((r : ℤ) + 2 * d + t' + 1 - c - (b : ℤ)) = t' * (K : ℤ) - t' * ((r : ℤ) + B + (b : ℤ)) := by
      rw [hKZ]; ring
    linarith
  have hH1 : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by linarith
  have hid1 : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) - ((r : ℤ) * (K : ℤ) + d) =
      ((r : ℤ) - 2 * d) * (B + t' + 1 - c) + 2 * d * (r : ℤ) - 6 * d * d + 2 * (r : ℤ) - 3 * d := by
    rw [hqZ, hKZ]; ring
  have hH1' : ((r : ℤ) - 2 * d) * (B + t' + 1 - c) + 2 * d * (r : ℤ) - 6 * d * d +
      2 * (r : ℤ) - 3 * d + (eXW : ℤ) ≤ 0 := by linarith
  have hd2 : 2 ≤ d := by
    by_contra! hdlt
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with hd0' | hd1'
    · rw [hd0'] at hH1' heXW_lb1 hKZ
      have heXW0 : (0 : ℤ) ≤ (eXW : ℤ) := Nat.cast_nonneg eXW
      rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [ht'1'] at hH1' heXW_lb1 hKZ
        rw [hb0Z] at heXW_lb1
        have h1 : (r : ℤ) * (B + 4 - c) + (eXW : ℤ) ≤ 0 := by linarith
        have hB4 : 0 ≤ B + 4 - c := by omega
        have hB40 : B + 4 - c = 0 := by
          by_contra hne
          have hge1 : 1 ≤ B + 4 - c := by omega
          have hmul : (r : ℤ) * 1 ≤ (r : ℤ) * (B + 4 - c) :=
            mul_le_mul_of_nonneg_left hge1 (by linarith)
          linarith
        have hB0' : B = 0 := by omega
        have hc4' : c = 4 := by omega
        rw [hB40, mul_zero, zero_add] at h1
        rw [hB0'] at hKZ
        rw [hc4'] at heXW_lb1 hKZ
        have hrle2 : (r : ℤ) ≤ 2 := by linarith only [h1, heXW_lb1]
        have hKle2 : (K : ℤ) ≤ 2 := by linarith
        have hK5Z : (5 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK5
        linarith
      · have ht'2 : 2 ≤ t' := by omega
        have hpos : 1 ≤ B + t' + 3 - c := by omega
        have hmul : (r : ℤ) * 1 ≤ (r : ℤ) * (B + t' + 3 - c) :=
          mul_le_mul_of_nonneg_left hpos (by linarith)
        have hring : (r : ℤ) * (B + t' + 1 - c) + 2 * (r : ℤ) = (r : ℤ) * (B + t' + 3 - c) := by ring
        linarith
    · rw [hd1'] at hH1' heXW_lb1
      rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [ht'1'] at hH1' heXW_lb1
        rw [hb0Z] at heXW_lb1
        have h1 : ((r : ℤ) - 2) * (-2) ≤ ((r : ℤ) - 2) * (B + 2 - c) :=
          mul_le_mul_of_nonneg_left (by omega) (by linarith)
        linarith
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        rw [hb2Z] at heXW_lb1
        have h1 : ((r : ℤ) - 2) * (-1) ≤ ((r : ℤ) - 2) * (B + t' + 1 - c) :=
          mul_le_mul_of_nonneg_left (by omega) (by linarith)
        have h2 : 2 * ((r : ℤ) - 1) ≤ t' * ((r : ℤ) + 2 + t' + 1 - c - 2) :=
          mul_le_mul ht'2 (by omega) (by linarith) (by linarith)
        linarith
  have hr_lt : (r : ℤ) < 3 * d := by
    by_contra! hrge
    rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
    · have ht'1' : t' = 1 := by omega
      have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
      rw [ht'1'] at hH1' heXW_lb1
      rw [hb0Z] at heXW_lb1
      have h1 : ((r : ℤ) - 2 * d) * (-2) ≤ ((r : ℤ) - 2 * d) * (B + 2 - c) :=
        mul_le_mul_of_nonneg_left (by omega) (by linarith)
      have h2 : (2 * d) * (3 * d) ≤ (2 * d) * (r : ℤ) :=
        mul_le_mul_of_nonneg_left hrge (by linarith)
      linarith
    · have ht'2 : 2 ≤ t' := by omega
      have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
      rw [hb2Z] at heXW_lb1
      have h1 : ((r : ℤ) - 2 * d) * (-1) ≤ ((r : ℤ) - 2 * d) * (B + t' + 1 - c) :=
        mul_le_mul_of_nonneg_left (by omega) (by linarith)
      have h2 : (2 * d) * (3 * d) ≤ (2 * d) * (r : ℤ) :=
        mul_le_mul_of_nonneg_left hrge (by linarith)
      have h3 : 2 * ((r : ℤ) + 2 * d - 3) ≤ t' * ((r : ℤ) + 2 * d + t' + 1 - c - 2) :=
        mul_le_mul ht'2 (by omega) (by linarith) (by linarith)
      linarith
  have hM1 : 2 * (K : ℤ) * (s : ℤ) - 2 * (r : ℤ) * (K : ℤ) - 2 * d - (s : ℤ) * (s : ℤ) +
      2 * (eXW : ℤ) - 2 * (eWS : ℤ) ≤ 0 := by linarith
  have hM2 : 2 * t' * (K : ℤ) - 4 * t' * ((r : ℤ) + B + (b : ℤ)) ≤ 2 * (eXW : ℤ) - 2 * (eWS : ℤ) := by
    linarith
  have hid2 : 2 * (K : ℤ) * (s : ℤ) - 2 * (r : ℤ) * (K : ℤ) - 2 * d - (s : ℤ) * (s : ℤ) +
      (2 * t' * (K : ℤ) - 4 * t' * ((r : ℤ) + B + (b : ℤ))) =
      (-(r : ℤ) * (r : ℤ) + 8 * (r : ℤ) * d + 4 * (1 - c) * (r : ℤ) - 2 * d) +
      B * (B + 2 * (r : ℤ) + 4 * d + 2 * (1 - c)) +
      2 * t' * (t' + 2 * (r : ℤ) + 2 * d + 1 - c - 2 * (b : ℤ)) := by
    rw [hKZ, hsZ]; ring
  have hBterm : 0 ≤ B * (B + 2 * (r : ℤ) + 4 * d + 2 * (1 - c)) :=
    mul_nonneg hB0 (by linarith)
  have htterm : 4 * (r : ℤ) + 4 * d - 4 ≤
      2 * t' * (t' + 2 * (r : ℤ) + 2 * d + 1 - c - 2 * (b : ℤ)) := by
    rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
    · have ht'1' : t' = 1 := by omega
      have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
      rw [ht'1', hb0Z]; linarith
    · have ht'2 : 2 ≤ t' := by omega
      have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
      rw [hb2Z]
      have h1 : 4 * (2 * (r : ℤ) + 2 * d - 5) ≤ 2 * t' * (t' + 2 * (r : ℤ) + 2 * d + 1 - c - 2 * 2) :=
        mul_le_mul (by linarith only [ht'2]) (by linarith only [ht'2, hc4]) (by linarith only [hr2, hd2]) (by linarith only [ht'2])
      linarith only [h1, hr2, hd2]
  have hsq : (r : ℤ) * (r : ℤ) ≤ (r : ℤ) * (3 * d - 1) :=
    mul_le_mul_of_nonneg_left (by omega) (by linarith only [hr2])
  have hc_r : (-12 : ℤ) * (r : ℤ) ≤ 4 * (1 - c) * (r : ℤ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hc4]) (by linarith only [hr2])
  have hrd_lb : 10 * (r : ℤ) ≤ 5 * (r : ℤ) * d := by
    have : (5 * (r : ℤ)) * 2 ≤ (5 * (r : ℤ)) * d :=
      mul_le_mul_of_nonneg_left hd2 (by linarith only [hr2])
    linarith only [this]
  linarith only [hM1, hM2, hid2, hBterm, htterm, hsq, hc_r, hrd_lb, hr2, hd2]

private theorem exists_size2_segment_of_dom_le_three_mul_add_four [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (hn : Fintype.card V ≤ 3 * vertexConnectivity G + 4)
    (C : List V) (hC : IsSimpleCycle G C)
    (hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v)
    (w : V) (hw : w ∉ C)
    (ht2 : 2 ≤ (univ \ C.toFinset).card)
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
    (hW2c : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))))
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
          ∀ z ∈ P, z = w ∨ z ∈ C)) :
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
  change 2 ≤ W.card at ht2
  have hW'_card : W'.card = W.card - 1 := card_erase_of_mem hwW
  let eXS := ∑ u ∈ S, (G.neighborFinset u ∩ X).card
  let eXW := ∑ w' ∈ W', (G.neighborFinset w' ∩ X).card
  let eWS := ∑ w' ∈ W', (G.neighborFinset w' ∩ S).card
  have heX_ub : eXS + eXW ≤ IX_S.card * K + (X.card - K) := by
    have h := eXS_add_eXW_le htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
    simpa [K, IX, IX_S, S, W, W', eXS, eXW] using h
  have hDS : 2 * (Y.card + 1) * IX_S.card ≤ eXS + 2 * (Y.card + 1) * (X.card - K) := by
    have h := double_star_eXS_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
    simpa [K, IX, IX_S, S, eXS] using h
  have heW_lb : (W.card - 1) * K ≤ eXW + eWS := by
    rw [← hW'_card]
    dsimp only [eXW, eWS]
    rw [← sum_add_distrib]
    calc W'.card * K = ∑ _w' ∈ W', K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ w' ∈ W', (G.neighborFinset w').card := sum_le_sum fun w' _ => connectivity_le_neighbor_card w'
      _ ≤ ∑ w' ∈ W', ((G.neighborFinset w' ∩ X).card + (G.neighborFinset w' ∩ S).card) := sum_le_sum fun w' hw' => by
          have hw'notC : w' ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hw').2).2 (List.mem_toFinset.mpr h)
          have hsub : G.neighborFinset w' ⊆ (G.neighborFinset w' ∩ X) ∪ (G.neighborFinset w' ∩ S) := by
            intro z hz
            have hadj : G.Adj w' z := (G.mem_neighborFinset w' z).mp hz
            have hzC : z ∈ C.toFinset := by
              by_contra hznotC
              exact hdom w' z hw'notC (fun h => hznotC (List.mem_toFinset.mpr h)) hadj
            by_cases hzX : z ∈ X
            · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩)
            · have hznotY : z ∉ Y := fun hzY =>
                hw'notC (List.mem_toFinset.mp (hXsub (hNsub z (mem_insert_of_mem hzY) ((G.mem_neighborFinset z w').mpr hadj.symm))))
              exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hznotY]⟩⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
  have hMantel : 2 * K * S.card ≤ 2 * eXS + S.card * S.card + 2 * eWS := by
    have hswapW : eWS = ∑ u ∈ S, (G.neighborFinset u ∩ W').card := by
      dsimp only [eWS]
      have h1 : ∀ w' ∈ W', (G.neighborFinset w' ∩ S).card = ∑ u ∈ S, if G.Adj w' u then 1 else 0 := by
        intro w' _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ u ∈ S, (G.neighborFinset u ∩ W').card = ∑ w' ∈ W', if G.Adj w' u then 1 else 0 := by
        intro u _; rw [← card_filter]; congr 1; ext w'; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun u hu => (h2 u hu).symm]
    have hS_deg_split : K * S.card ≤ eXS + ∑ u ∈ S, (G.neighborFinset u ∩ S).card + eWS := by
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
    have hM := mantel_triangleFree htri S
    have hm1 : 2 * (K * S.card) = 2 * K * S.card := by ring
    linarith
  by_contra! hall
  have h3r : 3 * IX_S.card ≤ S.card := by
    rw [hS_card]
    calc 3 * IX_S.card = ∑ _i ∈ IX_S, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ IX_S, segLen C X i := sum_le_sum fun i hi => by
          have h2 : 2 ≤ segLen C X i := (mem_filter.mp hi).2
          have hne2 : segLen C X i ≠ 2 := hall i (mem_filter.mp (mem_filter.mp hi).1).2
          omega
  by_cases ht_eq2 : W.card = 2
  · have hW'_one : W'.card = 1 := by omega
    obtain ⟨w2, hW'_eq⟩ := card_eq_one.mp hW'_one
    have hw2W' : w2 ∈ W' := hW'_eq.symm ▸ mem_singleton_self w2
    have hw2_notC : w2 ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hw2W').2).2 (List.mem_toFinset.mpr h)
    have hw2_ne_w : w2 ≠ w := (mem_erase.mp hw2W').1
    have hWcard : W.card + C.length = Fintype.card V := by
      have h1 := card_sdiff_add_card_eq_card (subset_univ C.toFinset)
      rw [List.toFinset_card_of_nodup hC.2.1, card_univ] at h1
      exact h1
    let Ends := IX_S.image (segL C) ∪ IX_S.image (segR C X)
    have hEnds_sub : Ends ⊆ S := union_subset
      (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩)
      (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).2.1⟩)
    have hEnds_card : Ends.card = 2 * IX_S.card := by
      have hL_inj : Set.InjOn (segL C) (IX_S : Set (Fin C.length)) := fun a _ b _ h =>
        Fin.ext (cycNext_inj (by have := hC.1; omega) a.isLt b.isLt ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
      have hR_inj : Set.InjOn (segR C X) (IX_S : Set (Fin C.length)) := by
        intro a ha b hb heq; by_contra hne
        have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
          (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
          (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hne
        exact Finset.disjoint_left.mp hd (hends a ha).2.1 (heq ▸ (hends b hb).2.1)
      have hLR_disj : Disjoint (IX_S.image (segL C)) (IX_S.image (segR C X)) := by
        rw [Finset.disjoint_left]; intro z hL hR
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hL; obtain ⟨b, hb, heq⟩ := mem_image.mp hR
        by_cases hab : a = b
        · subst hab; exact (hends a ha).2.2.1 heq.symm
        · have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
            (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hab
          exact Finset.disjoint_left.mp hd (hends a ha).1 (heq ▸ (hends b hb).2.1)
      rw [card_union_of_disjoint hLR_disj, card_image_of_injOn hL_inj, card_image_of_injOn hR_inj]; omega
    have hw2_no_ends : Disjoint (G.neighborFinset w2) Ends := by
      rw [Finset.disjoint_left]; intro z hz hE
      have hadj : G.Adj w2 z := (G.mem_neighborFinset w2 z).mp hz
      rcases mem_union.mp hE with hL | hR
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hL
        have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi).1).2
        have hnotY : segL C i ∉ Y := fun hY =>
          Finset.disjoint_left.mp hdisjYS hY (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩)
        obtain ⟨P, hP, hPlen, hPhead, hPmem⟩ := (hOpen i hiX).1 hnotY
        have hw2_notP : w2 ∉ P := fun h => (hPmem w2 h).elim hw2_ne_w hw2_notC
        have hQnd : (w2 :: P).Nodup := List.nodup_cons.mpr ⟨hw2_notP, hP.2.1⟩
        have hQchain : (w2 :: P).IsChain G.Adj :=
          List.isChain_cons.mpr ⟨fun a ha => by
            have : a = P.head hP.1 := by cases P with | nil => exact (hP.1 rfl).elim | cons hd tl => simp at ha; exact ha.symm
            rw [this, hPhead]; exact hadj, hP.2.2⟩
        exact hnoHam (hamiltonian_of_list_chain (w2 :: P) ⟨List.cons_ne_nil _ _, hQnd, hQchain⟩ (by simp [hPlen]; omega))
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hR
        let ni := nextX C X i
        have hniX : C[ni.val]'ni.isLt ∈ X := (arcLen_spec hXsub hX2 i).2.2.1
        have hprev : cycPrev C.length ni.val = (i.val + segLen C X i) % C.length := by
          have h1 := cycAdd_pred (by have := hC.1; omega) (arcLen_spec hXsub hX2 i).1 ni.isLt rfl
          simpa [segLen] using h1.symm
        have hsegR_eq : segR C X i = C[cycPrev C.length ni.val]'(cycPrev_lt (by have := hC.1; omega)) := by
          dsimp only [segR]; congr 1; exact hprev.symm
        have hnotY : C[cycPrev C.length ni.val]'(cycPrev_lt (by have := hC.1; omega)) ∉ Y := fun hY =>
          Finset.disjoint_left.mp hdisjYS hY (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, hsegR_eq ▸ (hends i hi).2.1⟩)
        obtain ⟨P, hP, hPlen, hPhead, hPmem⟩ := (hOpen ni hniX).2 hnotY
        have hw2_notP : w2 ∉ P := fun h => (hPmem w2 h).elim hw2_ne_w hw2_notC
        have hQnd : (w2 :: P).Nodup := List.nodup_cons.mpr ⟨hw2_notP, hP.2.1⟩
        have hQchain : (w2 :: P).IsChain G.Adj :=
          List.isChain_cons.mpr ⟨fun a ha => by
            have : a = P.head hP.1 := by cases P with | nil => exact (hP.1 rfl).elim | cons hd tl => simp at ha; exact ha.symm
            rw [this, hPhead, ← hsegR_eq]; exact hadj, hP.2.2⟩
        exact hnoHam (hamiltonian_of_list_chain (w2 :: P) ⟨List.cons_ne_nil _ _, hQnd, hQchain⟩ (by simp [hPlen]; omega))
    have heWS_ub : eWS ≤ (W.card - 1) * (S.card - 2 * IX_S.card + 0) := by
      have hsub : G.neighborFinset w2 ∩ S ⊆ S \ Ends := by
        intro z hz; exact mem_sdiff.mpr ⟨(mem_inter.mp hz).2, Finset.disjoint_left.mp hw2_no_ends (mem_inter.mp hz).1⟩
      have hc := (card_le_card hsub).trans_eq (card_sdiff_of_subset hEnds_sub)
      rw [hEnds_card] at hc
      dsimp only [eWS]; rw [hW'_eq, sum_singleton, ht_eq2]; omega
    exact r2_zero_arith_3k4 K X.card Y.card IX_S.card S.card W.card eXS eXW eWS 0
      hK5 hK_le_X hr2 hIX_sum ht2 h3r (by omega) (Or.inl ⟨ht_eq2, rfl⟩) heX_ub hDS heW_lb heWS_ub hMantel
  · have ht3 : 3 ≤ W.card := by omega
    have heWS_ub : eWS ≤ (W.card - 1) * (S.card - 2 * IX_S.card + 2) := by
      rw [← hW'_card]
      calc eWS = ∑ w' ∈ W', (G.neighborFinset w' ∩ S).card := rfl
        _ ≤ ∑ _w' ∈ W', (S.card - 2 * IX_S.card + 2) := sum_le_sum fun w' hw' => by
            have h1 := (w'_hits_at_most_two_ends C hC w X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2c).2 w' hw'
            change (G.neighborFinset w' ∩ S).card ≤ 2 + (S.card - 2 * IX_S.card) at h1
            omega
        _ = W'.card * (S.card - 2 * IX_S.card + 2) := by rw [sum_const, smul_eq_mul]
    exact r2_zero_arith_3k4 K X.card Y.card IX_S.card S.card W.card eXS eXW eWS 2
      hK5 hK_le_X hr2 hIX_sum ht2 h3r (by omega) (Or.inr ⟨ht3, rfl⟩) heX_ub hDS heW_lb heWS_ub hMantel

/- ### Exact auto-loss, Pigeonhole W'-slack, Non-R2 Double-Star, and `R_3` count -/

omit [Fintype V] in
private lemma size2_seg_auto_loss_bounds [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (i0 : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hi0_len : segLen C X i0 = 2) :
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let R2 := IX_S.filter (fun i => segLen C X i = 2)
    let R4 := IX_S.filter (fun i => 4 ≤ segLen C X i)
    let S := C.toFinset \ (X ∪ Y)
    let autoLoss := ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
    S.card + R2.card ≤ 3 * IX_S.card + autoLoss ∧
    2 * R4.card ≤ autoLoss ∧
    Even autoLoss := by
  classical
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let R2 := IX_S.filter (fun i => segLen C X i = 2)
  let R4 := IX_S.filter (fun i => 4 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  obtain ⟨_, _, _, _, hS_card, _⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_card
  have hi0S : i0 ∈ IX_S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i0, hi0X⟩, by omega⟩
  have hterm_even : ∀ j ∈ IX_S, Even ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) := by
    intro j hj
    have h2 : 2 ≤ segLen C X j := (mem_filter.mp hj).2
    refine ⟨(segLen C X j - 2) / 2, ?_⟩
    omega
  have hi0_term : (2 * segLen C X i0 - 2) - (segLen C X i0 + segLen C X i0 % 2) = 0 := by
    rw [hi0_len]
  have hsum_eq : ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) =
      ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) := by
    have h := add_sum_erase IX_S (fun j => (2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) hi0S
    rw [hi0_term, zero_add] at h
    exact h
  dsimp only
  change S.card + R2.card ≤ 3 * IX_S.card +
    ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) ∧
    2 * R4.card ≤ ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) ∧
    Even (∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)))
  rw [hsum_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hS_card]
    have hR2_eq : R2.card = ∑ j ∈ IX_S, if segLen C X j = 2 then 1 else 0 := by
      rw [← card_filter]
    rw [hR2_eq, ← sum_add_distrib]
    have h3 : 3 * IX_S.card = ∑ _j ∈ IX_S, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [h3, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have h2 : 2 ≤ segLen C X j := (mem_filter.mp hj).2
    by_cases hlen2 : segLen C X j = 2
    · rw [if_pos hlen2, hlen2]
    · rw [if_neg hlen2]; omega
  · have hsub : R4 ⊆ IX_S := filter_subset _ _
    calc 2 * R4.card = ∑ _j ∈ R4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ R4, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) := sum_le_sum fun j hj => by
          have h4 : 4 ≤ segLen C X j := (mem_filter.mp hj).2; omega
      _ ≤ ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) :=
          sum_le_sum_of_subset hsub
  · refine Finset.even_sum _ fun j hj => hterm_even j hj

private lemma non_r2_double_star_bound [DecidableRel G.Adj]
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
    (hX2 : 2 ≤ X.card)
    (U : Finset (Fin C.length))
    (hUsub : U ⊆ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter (fun i => 2 ≤ segLen C X i)) :
    let K := vertexConnectivity G
    let SU := U.biUnion (openArc C X)
    2 * U.card ≤ (∑ u ∈ SU, (G.neighborFinset u ∩ X).card) ∧
    2 * (Y.card + 1) * U.card ≤
      (∑ u ∈ SU, (G.neighborFinset u ∩ X).card) + 2 * (Y.card + 1) * (X.card - K) := by
  classical
  let K := vertexConnectivity G
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let SU := U.biUnion (openArc C X)
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS =>
    (mem_sdiff.mp hS).2 (mem_union_left Y hx)
  have hdisjYS : Disjoint Y S := Finset.disjoint_left.mpr fun y hy hS =>
    (mem_sdiff.mp hS).2 (mem_union_right X hy)
  have hwS : w ∉ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)
  have hends_sum_le : ∑ i ∈ U, (G.neighborFinset (segL C i) ∩ X).card +
      ∑ i ∈ U, (G.neighborFinset (segR C X i) ∩ X).card ≤
      ∑ u ∈ SU, (G.neighborFinset u ∩ X).card := by
    let LS := U.image (segL C)
    let RS := U.image (segR C X)
    have hL_inj : Set.InjOn (segL C) (U : Set (Fin C.length)) := fun a _ b _ h =>
      Fin.ext (cycNext_inj (by have := hC.1; omega) a.isLt b.isLt ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
    have hR_inj : Set.InjOn (segR C X) (U : Set (Fin C.length)) := by
      intro a ha b hb heq; by_contra hne
      have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp (hUsub (mem_coe.mp ha))).1).2
        (mem_filter.mp (mem_filter.mp (hUsub (mem_coe.mp hb))).1).2 hne
      exact Finset.disjoint_left.mp hd (hends a (hUsub (mem_coe.mp ha))).2.1 (heq ▸ (hends b (hUsub (mem_coe.mp hb))).2.1)
    have hLR_disj : Disjoint LS RS := by
      rw [Finset.disjoint_left]; intro z hL hR
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hL; obtain ⟨b, hb, heq⟩ := mem_image.mp hR
      by_cases hab : a = b
      · subst hab; exact (hends a (hUsub ha)).2.2.1 heq.symm
      · have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
          (mem_filter.mp (mem_filter.mp (hUsub ha)).1).2 (mem_filter.mp (mem_filter.mp (hUsub hb)).1).2 hab
        exact Finset.disjoint_left.mp hd (hends a (hUsub ha)).1 (heq ▸ (hends b (hUsub hb)).2.1)
    have hLR_sub : LS ∪ RS ⊆ SU := union_subset
      (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact mem_biUnion.mpr ⟨i, hi, (hends i (hUsub hi)).1⟩)
      (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact mem_biUnion.mpr ⟨i, hi, (hends i (hUsub hi)).2.1⟩)
    have hsumL : ∑ u ∈ LS, (G.neighborFinset u ∩ X).card =
        ∑ i ∈ U, (G.neighborFinset (segL C i) ∩ X).card := sum_image hL_inj
    have hsumR : ∑ u ∈ RS, (G.neighborFinset u ∩ X).card =
        ∑ i ∈ U, (G.neighborFinset (segR C X i) ∩ X).card := sum_image hR_inj
    rw [← hsumL, ← hsumR, ← sum_union hLR_disj]
    exact sum_le_sum_of_subset hLR_sub
  refine ⟨?_, ?_⟩
  · have hL1 : U.card ≤ ∑ i ∈ U, (G.neighborFinset (segL C i) ∩ X).card := by
      calc U.card = ∑ _i ∈ U, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ U, (G.neighborFinset (segL C i) ∩ X).card := sum_le_sum fun i hi =>
            card_pos.mpr ⟨C[i.val]'i.isLt, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hends i (hUsub hi)).2.2.2.1.symm,
              (mem_filter.mp (mem_filter.mp (hUsub hi)).1).2⟩⟩
    have hR1 : U.card ≤ ∑ i ∈ U, (G.neighborFinset (segR C X i) ∩ X).card := by
      calc U.card = ∑ _i ∈ U, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ U, (G.neighborFinset (segR C X i) ∩ X).card := sum_le_sum fun i hi =>
            card_pos.mpr ⟨C[(nextX C X i).val]'(nextX C X i).isLt,
              mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hends i (hUsub hi)).2.2.2.2.symm,
                (arcLen_spec hXsub hX2 i).2.2.1⟩⟩
    change 2 * U.card ≤ ∑ u ∈ SU, (G.neighborFinset u ∩ X).card
    omega
  · have hsub_lb : ∀ T : Finset V, T ⊆ X → T.card = U.card →
        (Y.card + 1) * U.card ≤ (∑ x ∈ T, (G.neighborFinset x ∩ insert w Y).card) +
          (Y.card + 1) * (X.card - K) := by
      intro T hTX hTc
      have hswapT : ∑ x ∈ T, (G.neighborFinset x ∩ insert w Y).card =
          ∑ y ∈ insert w Y, (G.neighborFinset y ∩ T).card := by
        have h1 : ∀ x ∈ T, (G.neighborFinset x ∩ insert w Y).card = ∑ y ∈ insert w Y, if G.Adj x y then 1 else 0 := by
          intro x _; rw [← card_filter]; congr 1; ext y; simp [mem_inter, G.mem_neighborFinset, and_comm]
        have h2 : ∀ y ∈ insert w Y, (G.neighborFinset y ∩ T).card = ∑ x ∈ T, if G.Adj x y then 1 else 0 := by
          intro y _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
        rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun y hy => (h2 y hy).symm]
      rw [hswapT]
      have hper : ∀ y ∈ insert w Y, U.card ≤ (G.neighborFinset y ∩ T).card + (X.card - K) := by
        intro y hy
        have hsub : G.neighborFinset y ⊆ (G.neighborFinset y ∩ T) ∪ (X \ T) := by
          intro x hx
          by_cases hxT : x ∈ T
          · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxT⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hNsub y hy hx, hxT⟩)
        have h1 := (connectivity_le_neighbor_card y).trans ((card_le_card hsub).trans (card_union_le _ _))
        rw [card_sdiff_of_subset hTX, hTc] at h1
        have hUX : U.card ≤ X.card := by rw [← hTc]; exact card_le_card hTX
        omega
      calc (Y.card + 1) * U.card = ∑ _y ∈ insert w Y, U.card := by
            rw [sum_const, smul_eq_mul, card_insert_of_notMem hwY]
        _ ≤ ∑ y ∈ insert w Y, ((G.neighborFinset y ∩ T).card + (X.card - K)) := sum_le_sum hper
        _ = (∑ y ∈ insert w Y, (G.neighborFinset y ∩ T).card) + (Y.card + 1) * (X.card - K) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, card_insert_of_notMem hwY]
    let TL : Finset V := U.image (fun i => C[i.val]'i.isLt)
    let TR : Finset V := U.image (fun i => C[(nextX C X i).val]'(nextX C X i).isLt)
    have hTL_sub : TL ⊆ X := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp (mem_filter.mp (hUsub hi)).1).2
    have hTR_sub : TR ⊆ X := fun x hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (arcLen_spec hXsub hX2 i).2.2.1
    have hTL_card : TL.card = U.card :=
      card_image_of_injOn fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
    have hTR_card : TR.card = U.card :=
      card_image_of_injOn fun a ha b hb heq =>
        nextX_injOn hXsub hX2 (mem_filter.mp (hUsub ha)).1 (mem_filter.mp (hUsub hb)).1
          (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq))
    have hTL_le : ∑ x ∈ TL, (G.neighborFinset x ∩ insert w Y).card ≤
        ∑ i ∈ U, (G.neighborFinset (segL C i) ∩ X).card := by
      rw [sum_image (fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))]
      exact sum_le_sum fun i hi => double_star_cross_XS htri ht X Y S w hdisjXY hdisjXS hdisjYS hwX hwS hNsub
        _ _ (mem_filter.mp (mem_filter.mp (hUsub hi)).1).2
        (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hUsub hi, (hends i (hUsub hi)).1⟩) (hends i (hUsub hi)).2.2.2.1
    have hTR_le : ∑ x ∈ TR, (G.neighborFinset x ∩ insert w Y).card ≤
        ∑ i ∈ U, (G.neighborFinset (segR C X i) ∩ X).card := by
      rw [sum_image (fun a ha b hb heq => nextX_injOn hXsub hX2
        (mem_filter.mp (hUsub ha)).1 (mem_filter.mp (hUsub hb)).1 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)))]
      exact sum_le_sum fun i hi => double_star_cross_XS htri ht X Y S w hdisjXY hdisjXS hdisjYS hwX hwS hNsub
        _ _ (arcLen_spec hXsub hX2 i).2.2.1
        (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hUsub hi, (hends i (hUsub hi)).2.1⟩) (hends i (hUsub hi)).2.2.2.2
    have h1 := hsub_lb TL hTL_sub hTL_card
    have h2 := hsub_lb TR hTR_sub hTR_card
    change 2 * (Y.card + 1) * U.card ≤
      (∑ u ∈ SU, (G.neighborFinset u ∩ X).card) + 2 * (Y.card + 1) * (X.card - K)
    linarith

private lemma pigeonhole_finset_min {α : Type*} [DecidableEq α] (U : Finset α) (hU : U.Nonempty) (f : α → ℕ) :
    ∃ x ∈ U, U.card * f x ≤ ∑ y ∈ U, f y := by
  obtain ⟨x, hxU, hxmin⟩ := Finset.exists_min_image U f hU
  refine ⟨x, hxU, ?_⟩
  calc U.card * f x = ∑ _y ∈ U, f x := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ U, f y := sum_le_sum hxmin

/- ### Generalized `R_3` count bound on any `i0 ∈ good_R2` -/

private lemma size2_good_seg3_count [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset)
    (hX2 : 2 ≤ X.card)
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (i0 : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hi0_len : segLen C X i0 = 2)
    (hw_x1 : G.Adj w (C[i0.val]'i0.isLt))
    (hw_x2 : G.Adj w (C[(nextX C X i0).val]'(nextX C X i0).isLt))
    (hbal_seg : ∀ j ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter (fun i => 2 ≤ segLen C X i) |>.erase i0,
      2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) ≤
        segLen C X j + segLen C X j % 2 ∧
      (2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) =
          segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
        (G.Adj (segL C i0) (segL C j) ∨ G.Adj (segR C X i0) (segL C j)) ∧
        (G.Adj (segL C i0) (segR C X j) ∨ G.Adj (segR C X i0) (segR C X j))))
    (hdisj_ab : Disjoint (G.neighborFinset (segL C i0)) (G.neighborFinset (segR C X i0))) :
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let R3 := IX_S.filter (fun i => segLen C X i = 3)
    let a0 := segL C i0
    let b0 := segR C X i0
    let mX := X.card - ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card)
    let r3Loss := ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card))
    2 * R3.card ≤ 4 * mX + r3Loss := by
  classical
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let R3 := IX_S.filter (fun i => segLen C X i = 3)
  let a0 := segL C i0
  let b0 := segR C X i0
  let M := X \ ((G.neighborFinset a0 ∩ X) ∪ (G.neighborFinset b0 ∩ X))
  have hM_card : M.card = X.card - ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card) := by
    have hsub : (G.neighborFinset a0 ∩ X) ∪ (G.neighborFinset b0 ∩ X) ⊆ X :=
      union_subset inter_subset_right inter_subset_right
    have hd : Disjoint (G.neighborFinset a0 ∩ X) (G.neighborFinset b0 ∩ X) :=
      hdisj_ab.mono inter_subset_left inter_subset_left
    rw [card_sdiff_of_subset hsub, card_union_of_disjoint hd]
  let R3_bad := R3.filter (fun j => C[j.val]'j.isLt ∈ M ∨ C[(nextX C X j).val]'(nextX C X j).isLt ∈ M)
  let R3_good := R3.filter (fun j => ¬ (C[j.val]'j.isLt ∈ M ∨ C[(nextX C X j).val]'(nextX C X j).isLt ∈ M))
  have hR3_split : R3_bad.card + R3_good.card = R3.card :=
    Finset.card_filter_add_card_filter_not (s := R3)
      (p := fun j => C[j.val]'j.isLt ∈ M ∨ C[(nextX C X j).val]'(nextX C X j).isLt ∈ M)
  have hbad_le : R3_bad.card ≤ 2 * M.card := by
    let BL := R3.filter (fun j => C[j.val]'j.isLt ∈ M)
    let BR := R3.filter (fun j => C[(nextX C X j).val]'(nextX C X j).isLt ∈ M)
    have hsub : R3_bad ⊆ BL ∪ BR := fun j hj => by
      rcases (mem_filter.mp hj).2 with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hj).1, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hj).1, h2⟩)
    have hBL : BL.card ≤ M.card := by
      have hinj : Set.InjOn (fun j : Fin C.length => C[j.val]'j.isLt) (BL : Set (Fin C.length)) :=
        fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
      have himg : BL.image (fun j : Fin C.length => C[j.val]'j.isLt) ⊆ M := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hj).2
      rw [← card_image_of_injOn hinj]; exact card_le_card himg
    have hBR : BR.card ≤ M.card := by
      have hinj : Set.InjOn (fun j : Fin C.length => C[(nextX C X j).val]'(nextX C X j).isLt) (BR : Set (Fin C.length)) :=
        fun a ha b hb heq => nextX_injOn hXsub hX2
          (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
          (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
          (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq))
      have himg : BR.image (fun j : Fin C.length => C[(nextX C X j).val]'(nextX C X j).isLt) ⊆ M := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hj).2
      rw [← card_image_of_injOn hinj]; exact card_le_card himg
    exact (card_le_card hsub).trans ((card_union_le BL BR).trans (by omega))
  have hgood_loss : 2 * R3_good.card ≤ ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card)) := by
    calc 2 * R3_good.card = ∑ _j ∈ R3_good, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ R3_good, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card)) := by
          refine sum_le_sum fun j hj => ?_
          have hjR3 : j ∈ R3 := (mem_filter.mp hj).1
          have hjS : j ∈ IX_S := (mem_filter.mp hjR3).1
          have hj3 : segLen C X j = 3 := (mem_filter.mp hjR3).2
          have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
          have hjne : j ≠ i0 := fun e => by subst e; omega
          have hbal := hbal_seg j (mem_erase.mpr ⟨hjne, hjS⟩)
          have hnotM := (mem_filter.mp hj).2
          have hu_notM : C[j.val]'j.isLt ∉ M := fun h => hnotM (Or.inl h)
          have hv_notM : C[(nextX C X j).val]'(nextX C X j).isLt ∉ M := fun h => hnotM (Or.inr h)
          have hu_hit : G.Adj a0 (C[j.val]'j.isLt) ∨ G.Adj b0 (C[j.val]'j.isLt) := by
            by_contra hnone
            exact hu_notM (mem_sdiff.mpr ⟨hjX, by simp [G.mem_neighborFinset, not_or.mp hnone]⟩)
          have hv_hit : G.Adj a0 (C[(nextX C X j).val]'(nextX C X j).isLt) ∨
              G.Adj b0 (C[(nextX C X j).val]'(nextX C X j).isLt) := by
            by_contra hnone
            exact hv_notM (mem_sdiff.mpr ⟨(arcLen_spec hXsub hX2 j).2.2.1,
              by simp [G.mem_neighborFinset, not_or.mp hnone]⟩)
          have hne_eq : 2 * ((G.neighborFinset a0 ∩ openArc C X j).card +
              (G.neighborFinset b0 ∩ openArc C X j).card) ≠ segLen C X j + segLen C X j % 2 := fun heq =>
            size2_kill_seg3_gen htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i0 j hi0X hjX hi0_len hj3
              hw_x1 hw_x2 hu_hit hv_hit (hbal.2 heq hj3)
          have hle : 2 * ((G.neighborFinset a0 ∩ openArc C X j).card +
              (G.neighborFinset b0 ∩ openArc C X j).card) ≤ segLen C X j + segLen C X j % 2 := hbal.1
          rw [hj3] at hle hne_eq ⊢
          omega
      _ ≤ ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card)) :=
          sum_le_sum_of_subset (filter_subset _ _)
  dsimp only
  change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card)) +
    ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card))
  omega

/- ### 1. Core Cycle Surgery Engine: `cycle_replace_pair` -/

omit [Fintype V] [DecidableEq V] in
/-- Consecutive directed edge along a simple cycle `D`. -/
private def IsCycleEdge (D : List V) (u v : V) : Prop :=
  ∃ idx : Fin D.length, D[idx.val]'idx.isLt = u ∧
    D[(idx.val + 1) % D.length]'(Nat.mod_lt _ (by have := idx.isLt; omega)) = v

omit [Fintype V] [DecidableEq V] in
/-- Replace a consecutive pair `a -> b` on a simple cycle `D` (of length `≥ 4`) by an external
vertex `w ∉ D` adjacent to both the predecessor of `a` and the successor of `b` on `D`.
Every consecutive directed edge `u -> v` of `D` disjoint from `{a, b}` is preserved in `D'`. -/
private lemma cycle_replace_pair
    (D : List V) (hD : IsSimpleCycle G D) (hD4 : 4 ≤ D.length)
    (k : ℕ) (hk : k < D.length) (w : V) (hw : w ∉ D)
    (hadj_prev : G.Adj (D[(k + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega))) w)
    (hadj_next : G.Adj w (D[(k + 2) % D.length]'(Nat.mod_lt _ (by omega)))) :
    let a := D[k]'hk
    let b := D[(k + 1) % D.length]'(Nat.mod_lt _ (by omega))
    ∃ D' : List V,
      IsSimpleCycle G D' ∧
      D'.length = D.length - 1 ∧
      (∀ z : V, z ∈ D' ↔ z = w ∨ (z ∈ D ∧ z ≠ a ∧ z ≠ b)) ∧
      (∀ u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b → IsCycleEdge D u v → IsCycleEdge D' u v) := by
  classical
  let a := D[k]'hk
  let b := D[(k + 1) % D.length]'(Nat.mod_lt _ (by omega))
  let A := cycleArc D k
  have hApath : IsSimplePath G A := cycleArc_isSimplePath hD hk
  have hAlen : A.length = D.length := cycleArc_length (by omega)
  have hA0 : A[0]'(by omega) = a := by
    rw [cycleArc_getElem hk (by omega)]; simp [a, Nat.mod_eq_of_lt hk]
  have hA1 : A[1]'(by omega) = b := by
    rw [cycleArc_getElem hk (by omega)]
  let R := A.drop 2
  have hRlen : R.length = D.length - 2 := by simp [R, hAlen]
  have hRne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen; omega
  have hRnd : R.Nodup := hApath.2.1.drop
  have hRchain : R.IsChain G.Adj := hApath.2.2.drop 2
  have hw_notR : w ∉ R := fun h => hw (mem_cycleArc.mp (List.mem_of_mem_drop h))
  let D' := w :: R
  have hD'len : D'.length = D.length - 1 := by simp [D', hRlen]; omega
  have hD'nd : D'.Nodup := List.nodup_cons.mpr ⟨hw_notR, hRnd⟩
  have hR0 : R[0]'(by omega) = D[(k + 2) % D.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [R, List.getElem_drop, Nat.add_zero]
    rw [cycleArc_getElem hk (by omega)]
  have hRlast : R.getLast hRne = D[(k + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getLast_eq_getElem]
    simp only [R, List.getElem_drop, hRlen]
    have hidx : 2 + (D.length - 2 - 1) = D.length - 1 := by omega
    have h1 : A[2 + (D.length - 2 - 1)]'(by omega) = A[D.length - 1]'(by omega) := by congr 1
    rw [h1, cycleArc_getElem hk (by omega)]
    congr 1; rw [show k + (D.length - 1) = k + D.length - 1 by omega]
  have hD'chain : D'.IsChain G.Adj := by
    refine List.isChain_cons.mpr ⟨fun x hx => ?_, hRchain⟩
    have hx0 : x = R[0]'(by omega) := by
      rw [← List.head_eq_getElem_zero hRne]
      rw [List.head?_eq_some_head hRne] at hx
      exact (Option.some.inj hx).symm
    rw [hx0, hR0]; exact hadj_next
  have hD'last : G.Adj (D'.getLast (List.cons_ne_nil w R)) (D'.head (List.cons_ne_nil w R)) := by
    have hgl : D'.getLast (List.cons_ne_nil w R) = R.getLast hRne := List.getLast_cons hRne
    rw [hgl, hRlast]; exact hadj_prev
  have hD'cyc : IsSimpleCycle G D' := ⟨by omega, hD'nd, hD'chain, List.cons_ne_nil w R, hD'last⟩
  have hA_split : A = [a, b] ++ R := by
    have h1 := List.take_append_drop 2 A
    have ht2 : A.take 2 = [a, b] := by
      apply List.ext_getElem
      · simp [hAlen]; omega
      · intro i hi1 hi2
        have hi_lt2 : i < 2 := by simp at hi2; omega
        have hcases : i = 0 ∨ i = 1 := by omega
        rcases hcases with rfl | rfl
        · simp [hA0]
        · simp [hA1]
    rw [ht2] at h1; exact h1.symm
  have hmem : ∀ z : V, z ∈ D' ↔ z = w ∨ (z ∈ D ∧ z ≠ a ∧ z ≠ b) := by
    intro z
    simp only [D', List.mem_cons]
    constructor
    · rintro (rfl | hzR)
      · exact Or.inl rfl
      · refine Or.inr ⟨mem_cycleArc.mp (List.mem_of_mem_drop hzR), ?_, ?_⟩
        · intro hza; subst hza
          have hnd2 : ([a, b] ++ R).Nodup := hA_split ▸ hApath.2.1
          exact (List.nodup_cons.mp hnd2).1 (List.mem_cons_of_mem b hzR)
        · intro hzb; subst hzb
          have hnd2 : ([a, b] ++ R).Nodup := hA_split ▸ hApath.2.1
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1 hzR
    · rintro (rfl | ⟨hzD, hza, hzb⟩)
      · exact Or.inl rfl
      · right
        have hzA : z ∈ A := mem_cycleArc.mpr hzD
        rw [hA_split] at hzA
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hzA
        rcases hzA with rfl | rfl | hzR
        · exact (hza rfl).elim
        · exact (hzb rfl).elim
        · exact hzR
  have hedge : ∀ u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b → IsCycleEdge D u v → IsCycleEdge D' u v := by
    intro u v hua hub hva hvb ⟨idx, hdu, hdv⟩
    let m := (idx.val + D.length - k) % D.length
    have hm_lt : m < D.length := Nat.mod_lt _ (by omega)
    have hkm : (k + m) % D.length = idx.val := by
      dsimp only [m]
      by_cases hle : k ≤ idx.val
      · have h1 : (idx.val + D.length - k) % D.length = idx.val - k := by
          rw [show idx.val + D.length - k = (idx.val - k) + D.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show k + (idx.val - k) = idx.val by omega, Nat.mod_eq_of_lt idx.isLt]
      · have h1 : (idx.val + D.length - k) % D.length = idx.val + D.length - k :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1, show k + (idx.val + D.length - k) = idx.val + D.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
    have hAu : A[m]'(by omega) = u := by
      rw [cycleArc_getElem hk hm_lt]; simpa [hkm] using hdu
    have hAv : A[(m + 1) % D.length]'(by rw [hAlen]; exact Nat.mod_lt _ (by omega)) = v := by
      rw [cycleArc_getElem hk (Nat.mod_lt _ (by omega))]
      have h1 : (k + (m + 1) % D.length) % D.length = (idx.val + 1) % D.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k + (m + 1) = (k + m) + 1 by omega,
            Nat.add_mod, hkm, ← Nat.mod_eq_of_lt idx.isLt, ← Nat.add_mod, Nat.mod_eq_of_lt idx.isLt]
      simpa [h1] using hdv
    have hm_ge2 : 2 ≤ m := by
      by_contra! hm2
      have hcases : m = 0 ∨ m = 1 := by omega
      rcases hcases with hm0 | hm1
      · simp only [hm0] at hAu; exact hua (hAu.symm.trans hA0)
      · simp only [hm1] at hAu; exact hub (hAu.symm.trans hA1)
    have hm_lt_last : m + 1 < D.length := by
      by_contra! hge
      have hmeq : m = D.length - 1 := by omega
      have hmod0 : (m + 1) % D.length = 0 := by
        rw [show m + 1 = D.length by omega, Nat.mod_self]
      simp only [hmod0] at hAv
      exact hva (hAv.symm.trans hA0)
    refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
    · dsimp only [D']
      have hget : (w :: R)[m - 1]'(by rw [List.length_cons, hRlen]; omega) =
          (w :: R)[(m - 2) + 1]'(by rw [List.length_cons, hRlen]; omega) := by congr 1; omega
      rw [hget, List.getElem_cons_succ]
      simp only [R, List.getElem_drop]
      have hidx : 2 + (m - 2) = m := by omega
      simpa [hidx] using hAu
    · have hmod_m : (m - 1 + 1) % D'.length = m := by
        rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod_m]
      dsimp only [D']
      have hget : (w :: R)[m]'(by rw [List.length_cons, hRlen]; omega) =
          (w :: R)[(m - 1) + 1]'(by rw [List.length_cons, hRlen]; omega) := by congr 1; omega
      rw [hget, List.getElem_cons_succ]
      simp only [R, List.getElem_drop]
      have hidx : 2 + (m - 1) = m + 1 := by omega
      have hmod_v : (m + 1) % D.length = m + 1 := Nat.mod_eq_of_lt hm_lt_last
      simp only [hmod_v] at hAv
      simpa [hidx] using hAv
  exact ⟨D', hD'cyc, hD'len, hmem, hedge⟩

/- ### 2. Cut a simple cycle at a directed edge `u -> v` into a simple path from `v` to `u` or `u` to `v` -/

omit [Fintype V] [DecidableEq V] in
private lemma cycle_cut_path_fwd
    (D : List V) (hD : IsSimpleCycle G D) {u v : V} (he : IsCycleEdge D u v) :
    ∃ (P : List V) (hP : IsSimplePath G P), P.length = D.length ∧
      P.head hP.1 = v ∧ P.getLast hP.1 = u ∧ ∀ z, z ∈ P ↔ z ∈ D := by
  obtain ⟨idx, hdu, hdv⟩ := he
  have hD3 : 3 ≤ D.length := hD.1
  let j := (idx.val + 1) % D.length
  have hj : j < D.length := Nat.mod_lt _ (by omega)
  let P := cycleArc D j
  have hP : IsSimplePath G P := cycleArc_isSimplePath hD hj
  have hPlen : P.length = D.length := cycleArc_length (by omega)
  refine ⟨P, hP, hPlen, ?_, ?_, fun z => mem_cycleArc⟩
  · rw [List.head_eq_getElem_zero, cycleArc_getElem hj (by omega)]
    simpa [j, Nat.add_zero, Nat.mod_eq_of_lt hj] using hdv
  · rw [List.getLast_eq_getElem]
    have hget : P[P.length - 1]'(by omega) = P[D.length - 1]'(by omega) := by congr 1; omega
    rw [hget, cycleArc_getElem hj (by omega)]
    have hmod : (j + (D.length - 1)) % D.length = idx.val := by
      dsimp only [j]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show idx.val + 1 + (D.length - 1) = idx.val + D.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
    simpa [hmod] using hdu

omit [Fintype V] [DecidableEq V] in
private lemma cycle_cut_path_rev
    (D : List V) (hD : IsSimpleCycle G D) {u v : V} (he : IsCycleEdge D u v) :
    ∃ (P : List V) (hP : IsSimplePath G P), P.length = D.length ∧
      P.head hP.1 = u ∧ P.getLast hP.1 = v ∧ ∀ z, z ∈ P ↔ z ∈ D := by
  obtain ⟨Q, hQ, hQlen, hQhead, hQlast, hQmem⟩ := cycle_cut_path_fwd D hD he
  have hRne : Q.reverse ≠ [] := by simp [hQ.1]
  have hR : IsSimplePath G Q.reverse := ⟨hRne, List.nodup_reverse.mpr hQ.2.1, isChain_reverse hQ.2.2⟩
  refine ⟨Q.reverse, hR, by simp [hQlen], ?_, ?_, fun z => by simp [hQmem]⟩
  · rw [List.head_reverse]; exact hQlast
  · rw [List.getLast_reverse]; exact hQhead

/- ### 3. Iterated Cycle Replacement (`cycle_replace_many`) -/

/-- A size-2 replacement instruction: replace consecutive `a -> b` (with cycle neighbors `x1 -> a`
and `b -> x2`) by external vertex `w`. -/
private structure SegReplace (V : Type) where
  x1 : V
  a : V
  b : V
  x2 : V
  w : V

omit [Fintype V] [DecidableEq V] in
private lemma cycle_replace_pair_by_edges
    (D : List V) (hD : IsSimpleCycle G D) (hD4 : 4 ≤ D.length)
    (r : SegReplace V) (hw : r.w ∉ D)
    (he1 : IsCycleEdge D r.x1 r.a) (he2 : IsCycleEdge D r.a r.b) (he3 : IsCycleEdge D r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2) :
    ∃ D' : List V,
      IsSimpleCycle G D' ∧
      D'.length = D.length - 1 ∧
      (∀ z : V, z ∈ D' ↔ z = r.w ∨ (z ∈ D ∧ z ≠ r.a ∧ z ≠ r.b)) ∧
      (∀ u v : V, u ≠ r.a → u ≠ r.b → v ≠ r.a → v ≠ r.b → IsCycleEdge D u v → IsCycleEdge D' u v) := by
  obtain ⟨k, hka, hkb⟩ := he2
  obtain ⟨k1, hk1x, hk1a⟩ := he1
  obtain ⟨k3, hk3b, hk3x⟩ := he3
  have hD3 : 3 ≤ D.length := hD.1
  have hk1_next : (k1.val + 1) % D.length = k.val :=
    (List.Nodup.getElem_inj_iff hD.2.1).mp (hk1a.trans hka.symm)
  have hk_prev : (k.val + D.length - 1) % D.length = k1.val := by
    rw [← hk1_next]
    by_cases hlast : k1.val + 1 < D.length
    · rw [Nat.mod_eq_of_lt hlast, show k1.val + 1 + D.length - 1 = k1.val + D.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
    · have hk1eq : k1.val = D.length - 1 := by omega
      rw [show k1.val + 1 = D.length by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega)]; exact hk1eq.symm
  have hk3_eq : k3.val = (k.val + 1) % D.length :=
    (List.Nodup.getElem_inj_iff hD.2.1).mp (hk3b.trans hkb.symm)
  have hk_next2 : (k.val + 2) % D.length = (k3.val + 1) % D.length := by
    rw [hk3_eq]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hadj_prev : G.Adj (D[(k.val + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega))) r.w := by
    have heq : D[(k.val + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega)) = r.x1 := by
      simpa [hk_prev] using hk1x
    rw [heq]; exact hadj1
  have hadj_next : G.Adj r.w (D[(k.val + 2) % D.length]'(Nat.mod_lt _ (by omega))) := by
    have heq : D[(k.val + 2) % D.length]'(Nat.mod_lt _ (by omega)) = r.x2 := by
      simpa [hk_next2] using hk3x
    rw [heq]; exact hadj2
  have hrep := cycle_replace_pair D hD hD4 k.val k.isLt r.w hw hadj_prev hadj_next
  simpa [hka, hkb] using hrep

omit [Fintype V] [DecidableEq V] in
/-- Iteratively replace a list `rs` of pairwise-disjoint size-2 segments on a simple cycle `C`
by distinct external vertices `r.w ∉ C`. -/
private lemma cycle_replace_many :
    ∀ (rs : List (SegReplace V)) (C : List V),
      IsSimpleCycle G C →
      rs.length + 3 ≤ C.length →
      (rs.map (·.w)).Nodup →
      (∀ r ∈ rs, r.w ∉ C) →
      (∀ r ∈ rs, IsCycleEdge C r.x1 r.a ∧ IsCycleEdge C r.a r.b ∧ IsCycleEdge C r.b r.x2 ∧
        G.Adj r.x1 r.w ∧ G.Adj r.w r.x2) →
      (∀ r1 ∈ rs, ∀ r2 ∈ rs, r1 ≠ r2 →
        r1.a ≠ r2.a ∧ r1.a ≠ r2.b ∧ r1.b ≠ r2.a ∧ r1.b ≠ r2.b ∧
        r1.x1 ≠ r2.a ∧ r1.x1 ≠ r2.b ∧ r1.x2 ≠ r2.a ∧ r1.x2 ≠ r2.b) →
      rs.Nodup →
      ∃ D : List V,
        IsSimpleCycle G D ∧
        D.length = C.length - rs.length ∧
        (∀ z : V, z ∈ D ↔ (∃ r ∈ rs, z = r.w) ∨ (z ∈ C ∧ ∀ r ∈ rs, z ≠ r.a ∧ z ≠ r.b)) ∧
        (∀ u v : V, (∀ r ∈ rs, u ≠ r.a ∧ u ≠ r.b ∧ v ≠ r.a ∧ v ≠ r.b) →
          IsCycleEdge C u v → IsCycleEdge D u v) := by
  intro rs
  induction rs with
  | nil =>
    intro C hC _ _ _ _ _ _
    exact ⟨C, hC, by simp, fun z => by simp, fun _ _ _ h => h⟩
  | cons r0 tl ih =>
    intro C hC hlen hndW hWout hEdges hDisj hndRs
    have hr0_not_tl : r0 ∉ tl := (List.nodup_cons.mp hndRs).1
    have htl_nd : tl.Nodup := (List.nodup_cons.mp hndRs).2
    have hC4 : 4 ≤ C.length := by simp at hlen; omega
    have hE0 := hEdges r0 (List.mem_cons_self ..)
    obtain ⟨C1, hC1, hC1len, hC1mem, hC1edge⟩ :=
      cycle_replace_pair_by_edges C hC hC4 r0 (hWout r0 (List.mem_cons_self ..))
        hE0.1 hE0.2.1 hE0.2.2.1 hE0.2.2.2.1 hE0.2.2.2.2
    have htl_ndW : (tl.map (·.w)).Nodup := (List.nodup_cons.mp hndW).2
    have hr0w_not_tlW : r0.w ∉ tl.map (·.w) := (List.nodup_cons.mp hndW).1
    have htl_Wout : ∀ r ∈ tl, r.w ∉ C1 := by
      intro r hr hw1
      rcases (hC1mem r.w).mp hw1 with hEq | ⟨hInC, _, _⟩
      · exact hr0w_not_tlW (List.mem_map.mpr ⟨r, hr, hEq⟩)
      · exact hWout r (List.mem_cons_of_mem r0 hr) hInC
    have htl_Edges : ∀ r ∈ tl, IsCycleEdge C1 r.x1 r.a ∧ IsCycleEdge C1 r.a r.b ∧
        IsCycleEdge C1 r.b r.x2 ∧ G.Adj r.x1 r.w ∧ G.Adj r.w r.x2 := by
      intro r hr
      have hne : r ≠ r0 := fun e => hr0_not_tl (e ▸ hr)
      have hd := hDisj r (List.mem_cons_of_mem r0 hr) r0 (List.mem_cons_self ..) hne
      have hEr := hEdges r (List.mem_cons_of_mem r0 hr)
      exact ⟨hC1edge _ _ hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.1 hd.2.1 hEr.1,
             hC1edge _ _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hEr.2.1,
             hC1edge _ _ hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2 hEr.2.2.1,
             hEr.2.2.2.1, hEr.2.2.2.2⟩
    have htl_Disj : ∀ r1 ∈ tl, ∀ r2 ∈ tl, r1 ≠ r2 →
        r1.a ≠ r2.a ∧ r1.a ≠ r2.b ∧ r1.b ≠ r2.a ∧ r1.b ≠ r2.b ∧
        r1.x1 ≠ r2.a ∧ r1.x1 ≠ r2.b ∧ r1.x2 ≠ r2.a ∧ r1.x2 ≠ r2.b :=
      fun r1 h1 r2 h2 => hDisj r1 (List.mem_cons_of_mem r0 h1) r2 (List.mem_cons_of_mem r0 h2)
    obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
      ih C1 hC1 (by simp at hlen; omega) htl_ndW htl_Wout htl_Edges htl_Disj htl_nd
    refine ⟨D, hD, by simp at hDlen ⊢; omega, ?_, ?_⟩
    · intro z
      rw [hDmem z]
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨hz1, hnot_tl⟩)
        · exact Or.inl ⟨r, List.mem_cons_of_mem r0 hr, rfl⟩
        · rcases (hC1mem z).mp hz1 with rfl | ⟨hzC, hza0, hzb0⟩
          · exact Or.inl ⟨r0, List.mem_cons_self .., rfl⟩
          · refine Or.inr ⟨hzC, fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hza0, hzb0⟩
            · exact hnot_tl r hr'
      · rintro (⟨r, hr, rfl⟩ | ⟨hzC, hnot_all⟩)
        · rcases List.mem_cons.mp hr with hEq | hr'
          · right
            rw [hEq]
            refine ⟨(hC1mem r0.w).mpr (Or.inl rfl), fun r' hr' => ?_⟩
            have hEr' := hEdges r' (List.mem_cons_of_mem r0 hr')
            have ha_inC : r'.a ∈ C := by
              obtain ⟨idx, h1, _⟩ := hEr'.2.1; rw [← h1]; exact List.getElem_mem _
            have hb_inC : r'.b ∈ C := by
              obtain ⟨idx, _, h2⟩ := hEr'.2.1; rw [← h2]; exact List.getElem_mem _
            exact ⟨fun h => hWout r0 (List.mem_cons_self ..) (h ▸ ha_inC),
                   fun h => hWout r0 (List.mem_cons_self ..) (h ▸ hb_inC)⟩
          · exact Or.inl ⟨r, hr', rfl⟩
        · right
          have h0 := hnot_all r0 (List.mem_cons_self ..)
          exact ⟨(hC1mem z).mpr (Or.inr ⟨hzC, h0.1, h0.2⟩), fun r hr => hnot_all r (List.mem_cons_of_mem r0 hr)⟩
    · intro u v huv he
      have h0 := huv r0 (List.mem_cons_self ..)
      exact hDedge u v (fun r hr => huv r (List.mem_cons_of_mem r0 hr))
        (hC1edge u v h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 he)

/- ### 4. General `t`-Insertion Surgery: No Directed Path of `t` Size-2 Segments -/

omit [Fintype V] [DecidableEq V] in
/-- Build the alternating chain `[b_1, a_1, b_2, a_2, ..., b_m, a_m]` from a list of pairs `(a_k, b_k)`
with `G.Adj a_k b_k` and cross-edges `G.Adj a_k b_{k+1}`. -/
private lemma seg_chain_build :
    ∀ (ps : List (V × V)) (hne : ps ≠ []),
      (∀ p ∈ ps, G.Adj p.1 p.2) →
      ps.IsChain (fun p q => G.Adj p.1 q.2) →
      (ps.map Prod.fst).Nodup →
      (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2) →
      ∃ (L : List V) (hL : IsSimplePath G L),
        L.length = 2 * ps.length ∧
        L.head hL.1 = (ps.head hne).2 ∧
        L.getLast hL.1 = (ps.getLast hne).1 ∧
        ∀ z : V, z ∈ L ↔ ∃ p ∈ ps, z = p.1 ∨ z = p.2 := by
  intro ps
  induction ps with
  | nil => intro h; exact (h rfl).elim
  | cons p0 tl ih =>
    intro hne hadj_in hchain hnd1 hnd2 hdisj12
    have hp0 := hadj_in p0 (List.mem_cons_self ..)
    have hp0_ne : p0.1 ≠ p0.2 := hdisj12 p0 (List.mem_cons_self ..) p0 (List.mem_cons_self ..)
    cases tl with
    | nil =>
      have hnd : ([p0.2, p0.1] : List V).Nodup := by simp [Ne.symm hp0_ne]
      have hch : ([p0.2, p0.1] : List V).IsChain G.Adj := by
        simp [List.isChain_cons_cons, hp0.symm]
      refine ⟨[p0.2, p0.1], ⟨by simp, hnd, hch⟩, by simp, by simp, by simp,
        fun z => by simp [or_comm]⟩
    | cons p1 tl' =>
      have htl_ne : p1 :: tl' ≠ [] := List.cons_ne_nil p1 tl'
      obtain ⟨L1, hL1, hL1len, hL1head, hL1last, hL1mem⟩ :=
        ih htl_ne
          (fun p hp => hadj_in p (List.mem_cons_of_mem p0 hp))
          (List.isChain_cons_cons.mp hchain).2
          (List.nodup_cons.mp hnd1).2
          (List.nodup_cons.mp hnd2).2
          (fun p hp q hq => hdisj12 p (List.mem_cons_of_mem p0 hp) q (List.mem_cons_of_mem p0 hq))
      let L := [p0.2, p0.1] ++ L1
      have hp01_notL1 : p0.1 ∉ L1 := by
        intro hmem
        obtain ⟨q, hq, hEq | hEq⟩ := (hL1mem p0.1).mp hmem
        · exact (List.nodup_cons.mp hnd1).1 (List.mem_map.mpr ⟨q, hq, hEq.symm⟩)
        · exact hdisj12 p0 (List.mem_cons_self ..) q (List.mem_cons_of_mem p0 hq) hEq
      have hp02_notL1 : p0.2 ∉ L1 := by
        intro hmem
        obtain ⟨q, hq, hEq | hEq⟩ := (hL1mem p0.2).mp hmem
        · exact hdisj12 q (List.mem_cons_of_mem p0 hq) p0 (List.mem_cons_self ..) hEq.symm
        · exact (List.nodup_cons.mp hnd2).1 (List.mem_map.mpr ⟨q, hq, hEq.symm⟩)
      have hLnd : L.Nodup := by
        dsimp only [L]
        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hp0_ne.symm, hp02_notL1⟩, hp01_notL1, hL1.2.1⟩
      have hLch : L.IsChain G.Adj := by
        have h2ch : ([p0.2, p0.1] : List V).IsChain G.Adj := by
          simp [List.isChain_cons_cons, hp0.symm]
        have hcross : G.Adj p0.1 p1.2 := (List.isChain_cons_cons.mp hchain).1
        exact isChain_append_of_adj h2ch hL1.2.2 (by simp) hL1.1 (by
          rw [List.getLast_cons (by simp), List.getLast_singleton, hL1head]; exact hcross)
      refine ⟨L, ⟨by simp [L], hLnd, hLch⟩, by simp [L, hL1len]; omega, by simp [L], ?_, ?_⟩
      · dsimp only [L]
        rw [List.getLast_append_of_ne_nil _ hL1.1, hL1last]
        exact congrArg Prod.fst (List.getLast_cons htl_ne).symm
      · intro z
        simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hL1mem]
        constructor
        · rintro ((rfl | rfl) | ⟨q, hq, hq'⟩)
          · exact ⟨p0, Or.inl rfl, Or.inr rfl⟩
          · exact ⟨p0, Or.inl rfl, Or.inl rfl⟩
          · exact ⟨q, Or.inr hq, hq'⟩
        · rintro ⟨q, hq | hqtl, hq'⟩
          · subst hq; exact Or.inl hq'.symm
          · exact Or.inr ⟨q, hqtl, hq'⟩

/-- Universal `t`-Insertion Hamiltonian Path Theorem:
Suppose `C` is a simple cycle with `C.length + rs.length + 1 = Fintype.card V`,
`rs` is a non-empty list of disjoint size-2 segment replacements (with distinct external vertices `r.w ∉ C`),
`wLast ∉ C` is an external vertex distinct from all `r.w`, and `(uLast, vLast)` is a cycle edge of `C`
disjoint from all replaced pairs `{r.a, r.b}` with `G.Adj vLast wLast`, and the cross-edges
`a_1 ~ b_2 ~ ... ~ a_m ~ uLast` hold. Then `G` has a Hamiltonian path!
(This covers BOTH `t = 2` Double-Insertion for arbitrary segment `j ≠ i`, AND general `t`-Insertion
for `t - 1` size-2 segments in `R_2`!) -/
private lemma general_t_insertion_hamiltonian
    (C : List V) (hC : IsSimpleCycle G C)
    (rs : List (SegReplace V)) (hrs_ne : rs ≠ [])
    (wLast : V) (hwLast_notC : wLast ∉ C) (hwLast_notW : ∀ r ∈ rs, wLast ≠ r.w)
    (hcard : C.length + rs.length + 1 = Fintype.card V)
    (hClen : rs.length + 3 ≤ C.length)
    (hndW : (rs.map (·.w)).Nodup)
    (hWout : ∀ r ∈ rs, r.w ∉ C)
    (hEdges : ∀ r ∈ rs, IsCycleEdge C r.x1 r.a ∧ IsCycleEdge C r.a r.b ∧ IsCycleEdge C r.b r.x2 ∧
      G.Adj r.x1 r.w ∧ G.Adj r.w r.x2)
    (hDisj : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1 ≠ r2 →
      r1.a ≠ r2.a ∧ r1.a ≠ r2.b ∧ r1.b ≠ r2.a ∧ r1.b ≠ r2.b ∧
      r1.x1 ≠ r2.a ∧ r1.x1 ≠ r2.b ∧ r1.x2 ≠ r2.a ∧ r1.x2 ≠ r2.b)
    (hndRs : rs.Nodup)
    (uLast vLast : V) (heLast : IsCycleEdge C uLast vLast)
    (hLast_disj : ∀ r ∈ rs, uLast ≠ r.a ∧ uLast ≠ r.b ∧ vLast ≠ r.a ∧ vLast ≠ r.b)
    (hLast_w : G.Adj vLast wLast)
    (hChain : rs.IsChain (fun r1 r2 => G.Adj r1.a r2.b))
    (hCrossLast : G.Adj (rs.getLast hrs_ne).a uLast) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    cycle_replace_many rs C hC hClen hndW hWout hEdges hDisj hndRs
  have heD : IsCycleEdge D uLast vLast := hDedge uLast vLast hLast_disj heLast
  obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_rev D hD heD
  let ps : List (V × V) := rs.map (fun r => (r.a, r.b))
  have hps_ne : ps ≠ [] := by simp [ps, hrs_ne]
  have hps_adj : ∀ p ∈ ps, G.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨idx, h1, h2⟩ := (hEdges r hr).2.1
    have := isSimpleCycle_adj_mod hC idx.val
    simpa [Nat.mod_eq_of_lt idx.isLt, h1, h2] using this
  have hps_chain : ps.IsChain (fun p q => G.Adj p.1 q.2) := by
    dsimp only [ps]
    rw [List.isChain_map]
    exact hChain
  have hps_nd1 : (ps.map Prod.fst).Nodup := by
    have hmap : ps.map Prod.fst = rs.map (·.a) := by simp [ps, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_map_iff_inj_on hndRs]
    intro r1 h1 r2 h2 heq
    by_contra hne
    exact (hDisj r1 h1 r2 h2 hne).1 heq
  have hps_nd2 : (ps.map Prod.snd).Nodup := by
    have hmap : ps.map Prod.snd = rs.map (·.b) := by simp [ps, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_map_iff_inj_on hndRs]
    intro r1 h1 r2 h2 heq
    by_contra hne
    exact (hDisj r1 h1 r2 h2 hne).2.2.2.1 heq
  have hps_disj12 : ∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2 := by
    intro p hp q hq
    obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hq
    by_cases h12 : r1 = r2
    · subst h12
      exact (hps_adj (r1.a, r1.b) (List.mem_map.mpr ⟨r1, hr1, rfl⟩)).ne
    · exact (hDisj r1 hr1 r2 hr2 h12).2.1
  obtain ⟨L, hL, hLlen, _, hLlast, hLmem⟩ :=
    seg_chain_build ps hps_ne hps_adj hps_chain hps_nd1 hps_nd2 hps_disj12
  have hLlast_eq : L.getLast hL.1 = (rs.getLast hrs_ne).a := by
    rw [hLlast]
    dsimp only [ps]
    rw [List.getLast_map]
  have hL_disj_P : ∀ z, z ∈ L → z ∉ P := by
    intro z hzL hzP
    obtain ⟨p, hp, hzp⟩ := (hLmem z).mp hzL
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    have hzD : z ∈ D := (hPmem z).mp hzP
    rcases (hDmem z).mp hzD with ⟨r', hr', rfl⟩ | ⟨_, hnot_ab⟩
    · have hzC : r'.w ∈ C := by
        rcases hzp with h1 | h2
        · obtain ⟨idx, ha, _⟩ := (hEdges r hr).2.1; rw [h1, ← ha]; exact List.getElem_mem _
        · obtain ⟨idx, _, hb⟩ := (hEdges r hr).2.1; rw [h2, ← hb]; exact List.getElem_mem _
      exact hWout r' hr' hzC
    · exact hzp.elim (hnot_ab r hr).1 (hnot_ab r hr).2
  have hwLast_notP : wLast ∉ P := by
    intro hmem
    rcases (hDmem wLast).mp ((hPmem wLast).mp hmem) with ⟨r, hr, hEq⟩ | ⟨hInC, _⟩
    · exact hwLast_notW r hr hEq
    · exact hwLast_notC hInC
  have hwLast_notL : wLast ∉ L := by
    intro hmem
    obtain ⟨p, hp, hzp⟩ := (hLmem wLast).mp hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    rcases hzp with h1 | h2
    · obtain ⟨idx, ha, _⟩ := (hEdges r hr).2.1; exact hwLast_notC (h1 ▸ ha ▸ List.getElem_mem _)
    · obtain ⟨idx, _, hb⟩ := (hEdges r hr).2.1; exact hwLast_notC (h2 ▸ hb ▸ List.getElem_mem _)
  let H := L ++ P ++ [wLast]
  have hLP_nd : (L ++ P).Nodup :=
    List.nodup_append.mpr ⟨hL.2.1, hP.2.1, fun z hzL y hyP heq => hL_disj_P z hzL (heq ▸ hyP)⟩
  have hH_nd : H.Nodup :=
    List.nodup_append.mpr ⟨hLP_nd, List.nodup_singleton wLast, fun z hzLP y hyw heq => by
      simp only [List.mem_singleton] at hyw; subst hyw; subst heq
      exact (List.mem_append.mp hzLP).elim hwLast_notL hwLast_notP⟩
  have hLP_ch : (L ++ P).IsChain G.Adj :=
    isChain_append_of_adj hL.2.2 hP.2.2 hL.1 hP.1 (by rw [hLlast_eq, hPhead]; exact hCrossLast)
  have hH_ch : H.IsChain G.Adj :=
    isChain_append_of_adj hLP_ch (List.isChain_singleton wLast) (by simp [hL.1]) (by simp)
      (by rw [List.getLast_append_of_ne_nil _ hP.1, hPlast, List.head_singleton]; exact hLast_w)
  have hH_len : H.length = Fintype.card V := by
    simp only [H, List.length_append, List.length_singleton, hLlen, hPlen, hDlen, ps, List.length_map]
    omega
  exact hamiltonian_of_list_chain H ⟨by simp [H], hH_nd, hH_ch⟩ hH_len

/-- Reverse-orientation `t = 2` Double-Insertion: if `r` replaces `seg_i = [a_i, b_i]` by `w`,
`uLast -> vLast` is a cycle edge disjoint from `{a_i, b_i}` (e.g. `C[j] -> a_j`),
`G.Adj b_i vLast` and `G.Adj uLast w2`, then `G` has a Hamiltonian path! -/
private lemma t2_double_insertion_rev_hamiltonian
    (C : List V) (hC : IsSimpleCycle G C)
    (r : SegReplace V) (w2 : V)
    (hcard : C.length + 2 = Fintype.card V) (hC4 : 4 ≤ C.length)
    (hw : r.w ∉ C) (hw2 : w2 ∉ C) (hw2_ne : w2 ≠ r.w)
    (he1 : IsCycleEdge C r.x1 r.a) (he2 : IsCycleEdge C r.a r.b) (he3 : IsCycleEdge C r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2)
    (uLast vLast : V) (heLast : IsCycleEdge C uLast vLast)
    (hu_a : uLast ≠ r.a) (hu_b : uLast ≠ r.b) (hv_a : vLast ≠ r.a) (hv_b : vLast ≠ r.b)
    (hcross : G.Adj r.b vLast) (hw2_u : G.Adj uLast w2) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    cycle_replace_pair_by_edges C hC hC4 r hw he1 he2 he3 hadj1 hadj2
  have heD : IsCycleEdge D uLast vLast := hDedge uLast vLast hu_a hu_b hv_a hv_b heLast
  obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_fwd D hD heD
  have hab : G.Adj r.a r.b := by
    obtain ⟨idx, h1, h2⟩ := he2
    have := isSimpleCycle_adj_mod hC idx.val
    simpa [Nat.mod_eq_of_lt idx.isLt, h1, h2] using this
  have ha_inC : r.a ∈ C := by obtain ⟨idx, h1, _⟩ := he2; rw [← h1]; exact List.getElem_mem _
  have hb_inC : r.b ∈ C := by obtain ⟨idx, _, h2⟩ := he2; rw [← h2]; exact List.getElem_mem _
  have ha_notP : r.a ∉ P := fun h => by
    rcases (hDmem r.a).mp ((hPmem r.a).mp h) with hEq | ⟨_, hne, _⟩
    · exact hw (hEq ▸ ha_inC)
    · exact hne rfl
  have hb_notP : r.b ∉ P := fun h => by
    rcases (hDmem r.b).mp ((hPmem r.b).mp h) with hEq | ⟨_, _, hne⟩
    · exact hw (hEq ▸ hb_inC)
    · exact hne rfl
  have hw2_notP : w2 ∉ P := fun h => by
    rcases (hDmem w2).mp ((hPmem w2).mp h) with hEq | ⟨hInC, _, _⟩
    · exact hw2_ne hEq
    · exact hw2 hInC
  have hH_nd : ([r.a, r.b] ++ P ++ [w2]).Nodup := by
    have h1 : ([r.a, r.b] ++ P).Nodup := by
      simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hab.ne, ha_notP⟩, hb_notP, hP.2.1⟩
    refine List.nodup_append.mpr ⟨h1, List.nodup_singleton w2, fun z hz1 y hyw heq => ?_⟩
    simp only [List.mem_singleton] at hyw; subst hyw; subst heq
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hz1
    rcases hz1 with h1 | h2 | h3
    · exact hw2 (h1 ▸ ha_inC)
    · exact hw2 (h2 ▸ hb_inC)
    · exact hw2_notP h3
  have h1ch : ([r.a, r.b] ++ P).IsChain G.Adj :=
    isChain_append_of_adj (by simp [List.isChain_cons_cons, hab]) hP.2.2 (by simp) hP.1
      (by rw [List.getLast_cons (by simp), List.getLast_singleton, hPhead]; exact hcross)
  have hH_ch : ([r.a, r.b] ++ P ++ [w2]).IsChain G.Adj :=
    isChain_append_of_adj h1ch (List.isChain_singleton w2) (by simp) (by simp)
      (by rw [List.getLast_append_of_ne_nil _ hP.1, hPlast, List.head_singleton]; exact hw2_u)
  have hH_len : ([r.a, r.b] ++ P ++ [w2]).length = Fintype.card V := by
    simp only [List.length_append, List.length_cons, List.length_nil, hPlen, hDlen]; omega
  exact hamiltonian_of_list_chain ([r.a, r.b] ++ P ++ [w2]) ⟨by simp, hH_nd, hH_ch⟩ hH_len

/- ### 5. Gallai-Hasse-Roy-Vitaver Coloring + Cauchy-Schwarz Turan Non-Edge Bound -/

/-- Auxiliary: if `A` is acyclic (`¬ TransGen A u u`) and `insert (u, v) A` has a directed cycle
`TransGen (insert (u, v) A) z z`, then `ReflTransGen A v u`. -/
private lemma transGen_insert_cycle_gives_path {α : Type*} [DecidableEq α]
    (A : Finset (α × α)) (hacyc : ∀ x, ¬ Relation.TransGen (fun a b => (a, b) ∈ A) x x)
    (u v : α) (hcyc : ∃ z, Relation.TransGen (fun a b => (a, b) ∈ insert (u, v) A) z z) :
    Relation.ReflTransGen (fun a b => (a, b) ∈ A) v u := by
  let R := fun a b : α => (a, b) ∈ A
  let R' := fun a b : α => (a, b) ∈ insert (u, v) A
  have hdecomp : ∀ x y, Relation.TransGen R' x y →
      Relation.TransGen R x y ∨
        (Relation.ReflTransGen R x u ∧ Relation.ReflTransGen R v y) := by
    intro x y hxy
    induction hxy with
    | single h =>
      rcases mem_insert.mp h with heq | hA
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · exact Or.inl (Relation.TransGen.single hA)
    | tail _ hstep ih =>
      rcases mem_insert.mp hstep with heq | hA
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rcases ih with hR | ⟨hxu, _⟩
        · exact Or.inr ⟨Relation.TransGen.to_reflTransGen hR, Relation.ReflTransGen.refl⟩
        · exact Or.inr ⟨hxu, Relation.ReflTransGen.refl⟩
      · rcases ih with hR | ⟨hxu, hvy⟩
        · exact Or.inl (Relation.TransGen.tail hR hA)
        · exact Or.inr ⟨hxu, Relation.ReflTransGen.tail hvy hA⟩
  obtain ⟨z, hzz⟩ := hcyc
  rcases hdecomp z z hzz with hR | ⟨hzu, hvz⟩
  · exact (hacyc z hR).elim
  · exact hvz.trans hzu

/-- Every non-empty chain in an acyclic relation is automatically `Nodup`. -/
private lemma chain_nodup_of_acyclic {α : Type*} (R : α → α → Prop)
    (hacyc : ∀ x, ¬ Relation.TransGen R x x) :
    ∀ L : List α, L.IsChain R → L.Nodup := by
  have hreach : ∀ (L : List α) (h : L.IsChain R) (i j : ℕ) (hi : i < j) (hj : j < L.length),
      Relation.TransGen R (L[i]'(by omega)) (L[j]'hj) := by
    intro L h i j
    induction j generalizing i with
    | zero => intro hi; omega
    | succ j ih =>
      intro hi hj
      have hstep : R (L[j]'(by omega)) (L[j + 1]'hj) := List.isChain_iff_getElem.mp h j hj
      by_cases hij : i = j
      · subst hij; exact Relation.TransGen.single hstep
      · exact Relation.TransGen.tail (ih i (by omega) (by omega)) hstep
  intro L hL
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hreach L hL i j hlt hj
    rw [heq] at this
    exact hacyc _ this
  · have := hreach L hL j i hgt hi
    rw [heq] at this
    exact hacyc _ this

/-- Extract a non-empty `R`-chain from `ReflTransGen R x y`. -/
private lemma chain_of_reflTransGen {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) :
    ∃ L : List α, ∃ hne : L ≠ [], L.IsChain R ∧ L.head hne = x ∧ L.getLast hne = y := by
  induction h with
  | refl => exact ⟨[x], by simp, List.isChain_singleton x, rfl, rfl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨L, hne, hch, hhd, hlast⟩ := ih
    refine ⟨L ++ [c], by simp, ?_, ?_, by simp⟩
    · refine hch.append (List.isChain_singleton c) fun p hp q hq => ?_
      have hp' : p = L.getLast hne := by
        rw [List.getLast?_eq_some_getLast hne] at hp; exact Option.some.inj hp.symm
      have hq' : q = c := by simp at hq; exact hq.symm
      rw [hp', hq', hlast]; exact hstep
    · rw [List.head_append_of_ne_nil hne, hhd]

/-- Gallai-Hasse-Roy-Vitaver Theorem (finite directed graph version):
If `D` is an irreflexive relation on `B : Finset α` with NO simple directed path on `c + 1` vertices
(where `1 ≤ c`), then there exists a proper `c`-coloring `f : α → Fin c` of `D` on `B`. -/
theorem gallai_roy_coloring {α : Type*} [DecidableEq α]
    (B : Finset α) (D : α → α → Prop)
    (hirr : ∀ u ∈ B, ¬ D u u)
    (c : ℕ) (hc : 1 ≤ c)
    (hnoPath : ∀ L : List α, L.Nodup → (∀ u ∈ L, u ∈ B) → L.IsChain D → L.length ≤ c) :
    ∃ f : α → Fin c, ∀ u ∈ B, ∀ v ∈ B, D u v → f u ≠ f v := by
  classical
  let E : Finset (α × α) := (B ×ˢ B).filter (fun p => D p.1 p.2)
  let Acyc : Finset (Finset (α × α)) := E.powerset.filter
    (fun A => ∀ x : α, ¬ Relation.TransGen (fun a b => (a, b) ∈ A) x x)
  have hAcyc_ne : Acyc.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset E), by
    intro x hx
    cases hx with
    | single h => exact notMem_empty _ h
    | tail _ h => exact notMem_empty _ h⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image Acyc Finset.card hAcyc_ne
  have hA_sub : A ⊆ E := mem_powerset.mp (mem_filter.mp hA_mem).1
  have hA_acyc : ∀ x : α, ¬ Relation.TransGen (fun a b => (a, b) ∈ A) x x :=
    (mem_filter.mp hA_mem).2
  let RA := fun a b : α => (a, b) ∈ A
  have hRA_D : ∀ a b, RA a b → a ∈ B ∧ b ∈ B ∧ D a b := fun a b h => by
    have hE := mem_filter.mp (hA_sub h)
    exact ⟨(mem_product.mp hE.1).1, (mem_product.mp hE.1).2, hE.2⟩
  have hchain_le : ∀ L : List α, L ≠ [] → (∀ u ∈ L, u ∈ B) → L.IsChain RA → L.length ≤ c := by
    intro L _ hLB hLch
    have hnd : L.Nodup := chain_nodup_of_acyclic RA hA_acyc L hLch
    have hDch : L.IsChain D := hLch.imp fun a b h => (hRA_D a b h).2.2
    exact hnoPath L hnd hLB hDch
  -- For each u ∈ B, define dp(u) = max length of an RA-chain in B ending at u (in [1..c]).
  let dpSet (u : α) : Finset ℕ := (Finset.range (c + 1)).filter
    (fun m => ∃ (L : List α) (hne : L ≠ []), (∀ x ∈ L, x ∈ B) ∧ L.IsChain RA ∧ L.getLast hne = u ∧ L.length = m)
  have hdp_ne : ∀ u ∈ B, (dpSet u).Nonempty := fun u hu =>
    ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega), [u], by simp, fun x hx => by simp at hx; exact hx ▸ hu,
      List.isChain_singleton u, rfl, rfl⟩⟩
  let dp (u : α) : ℕ := if h : u ∈ B then (dpSet u).max' (hdp_ne u h) else 1
  have hdp_ge1 : ∀ u ∈ B, 1 ≤ dp u := fun u hu => by
    dsimp only [dp]; rw [dif_pos hu]
    exact Finset.le_max' (dpSet u) 1 (mem_filter.mpr ⟨mem_range.mpr (by omega), [u], by simp,
      fun x hx => by simp at hx; exact hx ▸ hu, List.isChain_singleton u, rfl, rfl⟩)
  have hdp_le : ∀ u ∈ B, dp u ≤ c := fun u hu => by
    dsimp only [dp]; rw [dif_pos hu]
    have hm := mem_range.mp (mem_filter.mp (Finset.max'_mem (dpSet u) (hdp_ne u hu))).1
    omega
  have hdp_wit : ∀ u ∈ B, ∃ (L : List α) (hne : L ≠ []),
      (∀ x ∈ L, x ∈ B) ∧ L.IsChain RA ∧ L.getLast hne = u ∧ L.length = dp u := fun u hu => by
    have hm := (mem_filter.mp (Finset.max'_mem (dpSet u) (hdp_ne u hu))).2
    simpa [dp, dif_pos hu] using hm
  have hdp_ub : ∀ u ∈ B, ∀ (L : List α) (hne : L ≠ []),
      (∀ x ∈ L, x ∈ B) → L.IsChain RA → L.getLast hne = u → L.length ≤ dp u := by
    intro u hu L hne hLB hLch hLlast
    have hle : L.length ≤ c := hchain_le L hne hLB hLch
    dsimp only [dp]; rw [dif_pos hu]
    exact Finset.le_max' (dpSet u) L.length (mem_filter.mpr ⟨mem_range.mpr (by omega), L, hne, hLB, hLch, hLlast, rfl⟩)
  have hdp_lt_of_RA : ∀ u v, u ∈ B → v ∈ B → RA u v → dp u < dp v := by
    intro u v hu hv huv
    obtain ⟨L, hne, hLB, hLch, hLlast, hLlen⟩ := hdp_wit u hu
    have hch' : (L ++ [v]).IsChain RA :=
      hLch.append (List.isChain_singleton v) fun p hp q hq => by
        have hp' : p = u := by
          rw [List.getLast?_eq_some_getLast hne, hLlast] at hp; exact Option.some.inj hp.symm
        have hq' : q = v := by simp at hq; exact hq.symm
        rw [hp', hq']; exact huv
    have hB' : ∀ x ∈ L ++ [v], x ∈ B := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hLB x h
      · simp at h; exact h ▸ hv
    have hub := hdp_ub v hv (L ++ [v]) (by simp) hB' hch' (by simp)
    simp only [List.length_append, List.length_singleton, hLlen] at hub
    omega
  have hdp_le_of_rtg : ∀ u v, u ∈ B → v ∈ B → Relation.ReflTransGen RA u v → dp u ≤ dp v := by
    intro u v hu hv hrt
    induction hrt with
    | refl => exact le_rfl
    | @tail b c h1 hstep ih =>
      have hbB : b ∈ B := (hRA_D b c hstep).1
      exact (ih hbB).trans (le_of_lt (hdp_lt_of_RA b c hbB hv hstep))
  refine ⟨fun u => if h : u ∈ B then ⟨dp u - 1, by have := hdp_ge1 u h; have := hdp_le u h; omega⟩
      else ⟨0, by omega⟩, ?_⟩
  intro u hu v hv huv
  simp only [dif_pos hu, dif_pos hv]
  intro hfin
  have hdp_eq : dp u = dp v := by
    simp only [Fin.mk.injEq] at hfin
    have := hdp_ge1 u hu; have := hdp_ge1 v hv; omega
  by_cases hAuv : (u, v) ∈ A
  · exact absurd hdp_eq (ne_of_lt (hdp_lt_of_RA u v hu hv hAuv))
  · have hEuv : (u, v) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, huv⟩
    have hnotAcyc : ¬ ∀ x : α, ¬ Relation.TransGen (fun a b => (a, b) ∈ insert (u, v) A) x x := by
      intro hok
      have hins_mem : insert (u, v) A ∈ Acyc :=
        mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hEuv hA_sub), hok⟩
      have hcard_le := hA_max (insert (u, v) A) hins_mem
      rw [card_insert_of_notMem hAuv] at hcard_le
      omega
    push Not at hnotAcyc
    have hrt : Relation.ReflTransGen RA v u := transGen_insert_cycle_gives_path A hA_acyc u v hnotAcyc
    have huv_ne : v ≠ u := fun e => hirr u hu (e ▸ huv)
    cases hrt with
    | refl => exact huv_ne rfl
    | @tail w _ hvw hwu =>
      have hwB : w ∈ B := (hRA_D w u hwu).1
      have h1 : dp v ≤ dp w := hdp_le_of_rtg v w hv hwB hvw
      have h2 : dp w < dp u := hdp_lt_of_RA w u hwB hu hwu
      omega

/-- Cauchy-Schwarz Turan Non-Edge Lower Bound:
If `D` on `B : Finset α` admits a proper `c`-coloring (`1 ≤ c`), then the number of ordered
distinct non-adjacent pairs `(u, v) ∈ B ×ˢ B` (`u ≠ v ∧ ¬ D u v ∧ ¬ D v u`) satisfies
`B.card * B.card ≤ c * NonEdges.card + c * B.card`. -/
theorem turan_nonedge_count {α : Type*} [DecidableEq α]
    (B : Finset α) (D : α → α → Prop) [DecidableRel D] (c : ℕ)
    (f : α → Fin c) (hf : ∀ u ∈ B, ∀ v ∈ B, D u v → f u ≠ f v) :
    let NonEdges := (B ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ D p.1 p.2 ∧ ¬ D p.2 p.1)
    B.card * B.card ≤ c * NonEdges.card + c * B.card := by
  classical
  let NonEdges := (B ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ D p.1 p.2 ∧ ¬ D p.2 p.1)
  let P : Fin c → Finset α := fun r => B.filter (fun u => f u = r)
  have hsum_card : ∑ r : Fin c, (P r).card = B.card := by
    have hbi : B = (univ : Finset (Fin c)).biUnion P := by
      ext u; simp [P]
    have hdisj : ((univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint P := by
      intro r1 _ r2 _ hne
      change Disjoint (P r1) (P r2)
      rw [Finset.disjoint_left]; intro u h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    conv_rhs => rw [hbi, card_biUnion hdisj]
  have hcs : B.card ^ 2 ≤ c * ∑ r : Fin c, (P r).card ^ 2 := by
    have hZ : ((B.card : ℤ) ^ 2) ≤ (c : ℤ) * ∑ r : Fin c, ((P r).card : ℤ) ^ 2 := by
      have h0 : (0 : ℤ) ≤ ∑ r : Fin c, ∑ s : Fin c, (((P r).card : ℤ) - ((P s).card : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => sq_nonneg _
      have hexp : ∑ r : Fin c, ∑ s : Fin c, (((P r).card : ℤ) - ((P s).card : ℤ)) ^ 2 =
          2 * ((c : ℤ) * ∑ r : Fin c, ((P r).card : ℤ) ^ 2) - 2 * ((∑ r : Fin c, ((P r).card : ℤ)) ^ 2) := by
        have h1 : ∀ r : Fin c, ∑ s : Fin c, (((P r).card : ℤ) - ((P s).card : ℤ)) ^ 2 =
            (c : ℤ) * ((P r).card : ℤ) ^ 2 - 2 * ((P r).card : ℤ) * (∑ s : Fin c, ((P s).card : ℤ)) +
            ∑ s : Fin c, ((P s).card : ℤ) ^ 2 := by
          intro r
          have hsub : ∀ s : Fin c, (((P r).card : ℤ) - ((P s).card : ℤ)) ^ 2 =
              ((P r).card : ℤ) ^ 2 - 2 * ((P r).card : ℤ) * ((P s).card : ℤ) + ((P s).card : ℤ) ^ 2 := fun s => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have h2 : ∑ x : Fin c, 2 * ((P x).card : ℤ) = 2 * ∑ x : Fin c, ((P x).card : ℤ) :=
          (Finset.mul_sum ..).symm
        rw [h2]; ring
      have hsumZ : (∑ r : Fin c, ((P r).card : ℤ)) = (B.card : ℤ) := by exact_mod_cast hsum_card
      rw [hsumZ] at hexp
      linarith
    exact_mod_cast hZ
  have hoff_sub : (univ : Finset (Fin c)).biUnion (fun r => (P r).offDiag) ⊆ NonEdges := by
    intro p hp
    obtain ⟨r, _, hpr⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hpr
    have huB : p.1 ∈ B := (mem_filter.mp h1).1
    have hvB : p.2 ∈ B := (mem_filter.mp h2).1
    have hfu : f p.1 = r := (mem_filter.mp h1).2
    have hfv : f p.2 = r := (mem_filter.mp h2).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨huB, hvB⟩, hne, ?_, ?_⟩
    · intro hd; exact hf p.1 huB p.2 hvB hd (hfu.trans hfv.symm)
    · intro hd; exact hf p.2 hvB p.1 huB hd (hfv.trans hfu.symm)
  have hoff_disj : ((univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint (fun r => (P r).offDiag) := by
    intro r1 _ r2 _ hne
    change Disjoint ((P r1).offDiag) ((P r2).offDiag)
    rw [Finset.disjoint_left]; intro p h1 h2
    exact hne ((mem_filter.mp (mem_offDiag.mp h1).1).2.symm.trans (mem_filter.mp (mem_offDiag.mp h2).1).2)
  have hne_lb : ∑ r : Fin c, ((P r).card * (P r).card - (P r).card) ≤ NonEdges.card := by
    have h1 := card_le_card hoff_sub
    rw [card_biUnion hoff_disj] at h1
    simpa only [Finset.offDiag_card] using h1
  have hsum_sq : ∑ r : Fin c, (P r).card ^ 2 =
      (∑ r : Fin c, ((P r).card * (P r).card - (P r).card)) + B.card := by
    rw [← hsum_card, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    have hle : (P r).card ≤ (P r).card * (P r).card := Nat.le_mul_self _
    rw [sq]; omega
  have hmul : c * ∑ r : Fin c, (P r).card ^ 2 ≤ c * NonEdges.card + c * B.card := by
    rw [hsum_sq, mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c hne_lb) _
  dsimp only
  change B.card * B.card ≤ c * NonEdges.card + c * B.card
  rw [← sq]
  exact hcs.trans hmul


/-- Branch A of `r2_le_2d_kill_arith`: `3 * d ≤ r`. -/
private lemma r2_le_2d_kill_A
    (K c k q r s t r2 eXS eXW eWS b autoLoss : ℕ)
    (hc_K : (c = 2 ∧ 5 ≤ K) ∨ (c = 3 ∧ 10 ≤ K) ∨ (c = 4 ∧ 22 ≤ K))
    (hKk : K ≤ k) (hrq : r + q = k) (ht : 2 ≤ t)
    (hr2_pos : 1 ≤ r2) (hr2_le_2d : r2 ≤ 2 * (k - K))
    (hn : k + q + s + t = 3 * K + c)
    (hs_lb : 3 * r ≤ s + r2)
    (hb : (t = 2 ∧ b = 0) ∨ (3 ≤ t ∧ b = 2))
    (hslack : autoLoss + 2 * (k - K) + (if t = 2 then 2 else 0) ≤ 2 * c)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + b))
    (hr3d : 3 * ((k : ℤ) - (K : ℤ)) ≤ (r : ℤ)) :
    False := by
  set d : ℤ := (k : ℤ) - (K : ℤ)
  set t' : ℤ := (t : ℤ) - 1
  have hd1 : 1 ≤ d := by omega
  have hd_le_c : d ≤ (c : ℤ) := by by_cases ht2 : t = 2 <;> simp [ht2] at hslack <;> omega
  have hs_eq : (s : ℤ) = (K : ℤ) + (r : ℤ) + (c : ℤ) - 2 * d - (t' + 1) := by omega
  have hq_eq : (q : ℤ) = (K : ℤ) + d - (r : ℤ) := by omega
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
    have h1 : ((eXS + eXW : ℕ) : ℤ) ≤ ((r * K + (k - K) : ℕ) : ℤ) := by exact_mod_cast heX_ub
    push_cast at h1; rw [show ((k - K : ℕ) : ℤ) = d by omega] at h1; exact h1
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) + 2 * ((q : ℤ) + 1) * d := by
    have h1 : ((2 * (q + 1) * r : ℕ) : ℤ) ≤ ((eXS + 2 * (q + 1) * (k - K) : ℕ) : ℤ) := by exact_mod_cast hDS
    push_cast at h1; rw [show ((k - K : ℕ) : ℤ) = d by omega] at h1; exact h1
  have heW_lbZ : t' * (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by
    have h1 : (((t - 1) * K : ℕ) : ℤ) ≤ ((eXW + eWS : ℕ) : ℤ) := by exact_mod_cast heW_lb
    push_cast at h1; rw [show ((t - 1 : ℕ) : ℤ) = t' by omega] at h1; exact h1
  have heWS_ubZ : (eWS : ℤ) ≤ t' * ((s : ℤ) - 2 * (r : ℤ) + (b : ℤ)) := by
    have h1 : ((eWS : ℕ) : ℤ) ≤ (((t - 1) * (s - 2 * r + b) : ℕ) : ℤ) := by exact_mod_cast heWS_ub
    push_cast at h1
    rw [show ((t - 1 : ℕ) : ℤ) = t' by omega, show ((s - 2 * r : ℕ) : ℤ) = (s : ℤ) - 2 * (r : ℤ) by omega] at h1
    exact h1
  have hal_bound : (autoLoss : ℤ) + 2 * d + (if t = 2 then 2 else 0) ≤ 2 * (c : ℤ) := by
    by_cases ht2 : t = 2 <;> simp [ht2] at hslack ⊢ <;> omega
  have hH1 : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
    linarith only [heX_ubZ, hDSZ]
  have heXW_lb : t' * ((r : ℤ) + 2 * d + t' + 1 - (c : ℤ) - (b : ℤ)) ≤ (eXW : ℤ) := by
    have h1 : t' * ((K : ℤ) - ((s : ℤ) - 2 * (r : ℤ) + (b : ℤ))) ≤ (eXW : ℤ) := by
      linarith only [heW_lbZ, heWS_ubZ]
    have h2 : (K : ℤ) - ((s : ℤ) - 2 * (r : ℤ) + (b : ℤ)) =
        (r : ℤ) + 2 * d + t' + 1 - (c : ℤ) - (b : ℤ) := by rw [hs_eq]; ring
    rw [h2] at h1; exact h1
  set B : ℤ := (s : ℤ) - (3 * (r : ℤ) - 2 * d)
  have hB0 : 0 ≤ B := by omega
  have hKZ : (K : ℤ) = 2 * (r : ℤ) + B + t' + 1 - (c : ℤ) := by omega
  have hqZ : (q : ℤ) = (r : ℤ) + d + B + t' + 1 - (c : ℤ) := by omega
  have hA : ((r : ℤ) - 2 * d) * (B + t' + 1 - (c : ℤ)) - 2 * d * d + 2 * (r : ℤ) - 3 * d +
      t' * ((r : ℤ) + 2 * d + t' + 1 - (c : ℤ) - (b : ℤ)) ≤ 0 := by
    have hid1 : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) - ((r : ℤ) * (K : ℤ) + d) =
        ((r : ℤ) - 2 * d) * (B + t' + 1 - (c : ℤ)) - 2 * d * d + 2 * (r : ℤ) - 3 * d := by
      rw [hqZ, hKZ]; ring
    linarith only [hH1, hid1, heXW_lb]
  rcases hc_K with ⟨rfl, _⟩ | ⟨rfl, hK10⟩ | ⟨rfl, hK22⟩
  · push_cast at hA hKZ
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with hd' | hd'
    · rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [hd', ht'1', hb0Z] at hA; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d]
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        rw [hd', hb2Z] at hA; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d, ht'2]
    · have ht3 : 3 ≤ t := by
        by_contra! h
        have ht2 : t = 2 := by omega
        simp [ht2] at hal_bound; omega
      have hb2 : b = 2 := by rcases hb with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
      have ht'2 : 2 ≤ t' := by omega
      have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
      rw [hd', hb2Z] at hA; rw [hd'] at hr3d
      nlinarith only [hA, hB0, hr3d, ht'2]
  · push_cast at hA hKZ
    have hK_lb : (10 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK10
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd_cases with hd' | hd' | hd'
    · rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [hd', ht'1', hb0Z] at hA; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d]
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        rw [hd', hb2Z] at hA; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d, ht'2]
    · rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [hd', ht'1', hb0Z] at hA; rw [ht'1'] at hKZ; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d, hKZ, hK_lb]
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        rw [hd', hb2Z] at hA; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d, ht'2]
    · have ht3 : 3 ≤ t := by
        by_contra! h
        have ht2 : t = 2 := by omega
        simp [ht2] at hal_bound; omega
      have hb2 : b = 2 := by rcases hb with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
      have ht'2 : 2 ≤ t' := by omega
      have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
      rw [hd', hb2Z] at hA; rw [hd'] at hr3d
      nlinarith only [hA, hB0, hr3d, ht'2]
  · push_cast at hA hKZ
    have hK_lb : (22 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK22
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd_cases with hd' | hd' | hd' | hd'
    · rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [hd', ht'1', hb0Z] at hA; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d]
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        rw [hd', hb2Z] at hA; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d, ht'2]
    · rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [hd', ht'1', hb0Z] at hA; rw [ht'1'] at hKZ; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d, hKZ, hK_lb]
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        rw [hd', hb2Z] at hA; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d, ht'2]
    · rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [hd', ht'1', hb0Z] at hA; rw [ht'1'] at hKZ; rw [hd'] at hr3d
        have hB_lb : 24 - 2 * (r : ℤ) ≤ B := by linarith only [hKZ, hK_lb]
        by_cases hr12 : 12 ≤ (r : ℤ)
        · nlinarith only [hA, hB0, hr12]
        · have hr_vals : (r : ℤ) = 9 ∨ (r : ℤ) = 10 ∨ (r : ℤ) = 11 := by omega
          rcases hr_vals with hr' | hr' | hr' <;>
            (rw [hr'] at hA hB_lb; nlinarith only [hA, hB0, hB_lb])
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        rw [hd', hb2Z] at hA; rw [hd'] at hr3d
        nlinarith only [hA, hB0, hr3d, ht'2]
    · have ht3 : 3 ≤ t := by
        by_contra! h
        have ht2 : t = 2 := by omega
        simp [ht2] at hal_bound; omega
      have hb2 : b = 2 := by rcases hb with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
      have ht'2 : 2 ≤ t' := by omega
      have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
      rw [hd', hb2Z] at hA; rw [hd'] at hr3d
      nlinarith only [hA, hB0, hr3d, ht'2]

/-- Branch B of `r2_le_2d_kill_arith`: `r < 3 * d`. -/
private lemma r2_le_2d_kill_B
    (K c k q r s t r2 eXS eXW eWS b autoLoss : ℕ)
    (hc_K : (c = 2 ∧ 5 ≤ K) ∨ (c = 3 ∧ 10 ≤ K) ∨ (c = 4 ∧ 22 ≤ K))
    (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k) (ht : 2 ≤ t)
    (hr2_pos : 1 ≤ r2) (hr2_le_r : r2 ≤ r) (hr2_le_2d : r2 ≤ 2 * (k - K))
    (hn : k + q + s + t = 3 * K + c)
    (hs_lb : 3 * r ≤ s + r2)
    (hb : (t = 2 ∧ b = 0) ∨ (3 ≤ t ∧ b = 2))
    (hslack : autoLoss + 2 * (k - K) + (if t = 2 then 2 else 0) ≤ 2 * c)
    (hauto : s + r2 ≤ 3 * r + autoLoss)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + b))
    (hMantel : 2 * K * s ≤ 2 * eXS + s * s + 2 * eWS)
    (hr_lt : (r : ℤ) < 3 * ((k : ℤ) - (K : ℤ))) :
    False := by
  set d : ℤ := (k : ℤ) - (K : ℤ)
  set t' : ℤ := (t : ℤ) - 1
  have hd1 : 1 ≤ d := by omega
  have hd_le_c : d ≤ (c : ℤ) := by by_cases ht2 : t = 2 <;> simp [ht2] at hslack <;> omega
  have hr2Z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hs_ge_2rZ : 2 * (r : ℤ) ≤ (s : ℤ) := by omega
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
    have h1 : ((eXS + eXW : ℕ) : ℤ) ≤ ((r * K + (k - K) : ℕ) : ℤ) := by exact_mod_cast heX_ub
    push_cast at h1; rw [show ((k - K : ℕ) : ℤ) = d by omega] at h1; exact h1
  have heW_lbZ : t' * (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by
    have h1 : (((t - 1) * K : ℕ) : ℤ) ≤ ((eXW + eWS : ℕ) : ℤ) := by exact_mod_cast heW_lb
    push_cast at h1; rw [show ((t - 1 : ℕ) : ℤ) = t' by omega] at h1; exact h1
  have heWS_ubZ : (eWS : ℤ) ≤ t' * ((s : ℤ) - 2 * (r : ℤ) + (b : ℤ)) := by
    have h1 : ((eWS : ℕ) : ℤ) ≤ (((t - 1) * (s - 2 * r + b) : ℕ) : ℤ) := by exact_mod_cast heWS_ub
    push_cast at h1
    rw [show ((t - 1 : ℕ) : ℤ) = t' by omega, show ((s - 2 * r : ℕ) : ℤ) = (s : ℤ) - 2 * (r : ℤ) by omega] at h1
    exact h1
  have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) * (s : ℤ) + 2 * (eWS : ℤ) := by
    have h1 : ((2 * K * s : ℕ) : ℤ) ≤ ((2 * eXS + s * s + 2 * eWS : ℕ) : ℤ) := by exact_mod_cast hMantel
    push_cast at h1; exact h1
  have hal_bound : (autoLoss : ℤ) + 2 * d + (if t = 2 then 2 else 0) ≤ 2 * (c : ℤ) := by
    by_cases ht2 : t = 2 <;> simp [ht2] at hslack ⊢ <;> omega
  have hr_le : (r : ℤ) ≤ 3 * d - 1 := by omega
  have hs_le : (s : ℤ) ≤ 3 * (r : ℤ) + (autoLoss : ℤ) - 1 := by omega
  have hK_from_s : (K : ℤ) = (s : ℤ) - (r : ℤ) + 2 * d + t' + 1 - (c : ℤ) := by omega
  have hB : ((s : ℤ) - 2 * (r : ℤ)) ^ 2 + 2 * (2 * d + 1 - (c : ℤ)) * ((s : ℤ) - (r : ℤ)) -
      2 * (r : ℤ) * (r : ℤ) - 2 * d +
      2 * t' * (t' + 2 * (r : ℤ) + 2 * d + 1 - (c : ℤ) - 2 * (b : ℤ)) ≤ 0 := by
    have hM1 : 2 * (K : ℤ) * (s : ℤ) - 2 * (r : ℤ) * (K : ℤ) - 2 * d - (s : ℤ) * (s : ℤ) +
        2 * (eXW : ℤ) - 2 * (eWS : ℤ) ≤ 0 := by linarith only [heX_ubZ, hMantelZ]
    have hM2 : 2 * t' * (K : ℤ) - 4 * t' * ((s : ℤ) - 2 * (r : ℤ) + (b : ℤ)) ≤
        2 * (eXW : ℤ) - 2 * (eWS : ℤ) := by linarith only [heW_lbZ, heWS_ubZ]
    have hid2 : 2 * (K : ℤ) * (s : ℤ) - 2 * (r : ℤ) * (K : ℤ) - 2 * d - (s : ℤ) * (s : ℤ) +
        (2 * t' * (K : ℤ) - 4 * t' * ((s : ℤ) - 2 * (r : ℤ) + (b : ℤ))) =
        ((s : ℤ) - 2 * (r : ℤ)) ^ 2 + 2 * (2 * d + 1 - (c : ℤ)) * ((s : ℤ) - (r : ℤ)) -
        2 * (r : ℤ) * (r : ℤ) - 2 * d +
        2 * t' * (t' + 2 * (r : ℤ) + 2 * d + 1 - (c : ℤ) - 2 * (b : ℤ)) := by
      rw [hK_from_s]; ring
    linarith only [hM1, hM2, hid2]
  rcases hc_K with ⟨rfl, hK5⟩ | ⟨rfl, hK10⟩ | ⟨rfl, hK22⟩
  · push_cast at hB hK_from_s
    have hK_lb : (5 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK5
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with hd1' | hd2'
    · have hr_eq : (r : ℤ) = 2 := by omega
      rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [hd1', hr_eq, ht'1', hb0Z] at hB
        nlinarith only [hB, hs_ge_2rZ, hr_eq]
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        rw [hd1', hr_eq, hb2Z] at hB
        nlinarith only [hB, hs_ge_2rZ, hr_eq, ht'2]
    · have ht3 : 3 ≤ t := by
        by_contra! h
        have ht2 : t = 2 := by omega
        simp [ht2] at hal_bound; omega
      have hb2 : b = 2 := by rcases hb with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
      have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
      have ht'2 : 2 ≤ t' := by omega
      have hr_le5 : (r : ℤ) ≤ 5 := by omega
      rw [hd2', hb2Z] at hB
      nlinarith only [hB, hr2Z, hr_le5, hs_ge_2rZ, ht'2]
  · push_cast at hB hK_from_s
    have hK_lb : (10 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK10
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd_cases with hd1' | hd2' | hd3'
    · have hr_eq : (r : ℤ) = 2 := by omega
      rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hal2 : (autoLoss : ℤ) ≤ 2 := by simp [ht2] at hal_bound; omega
        rw [hd1', hr_eq, ht'1'] at hK_from_s; omega
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        have hal4 : (autoLoss : ℤ) ≤ 4 := by simp [show t ≠ 2 by omega] at hal_bound; omega
        have hs_le9 : (s : ℤ) ≤ 9 := by omega
        rw [hd1', hr_eq] at hK_from_s; rw [hd1', hr_eq, hb2Z] at hB
        nlinarith only [hB, hK_from_s, hs_ge_2rZ, hr_eq, hs_le9, ht'2, hK_lb]
    · rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        have hal0 : (autoLoss : ℤ) = 0 := by simp [ht2] at hal_bound; omega
        have hr_le5 : (r : ℤ) ≤ 5 := by omega
        have hs_le3r : (s : ℤ) ≤ 3 * (r : ℤ) - 1 := by omega
        rw [hd2', ht'1'] at hK_from_s; rw [hd2', ht'1', hb0Z] at hB
        nlinarith only [hB, hK_from_s, hr2Z, hr_le5, hs_ge_2rZ, hs_le3r, hK_lb]
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        have hr_le5 : (r : ℤ) ≤ 5 := by omega
        rw [hd2', hb2Z] at hB
        nlinarith only [hB, hr2Z, hr_le5, hs_ge_2rZ, ht'2]
    · have ht3 : 3 ≤ t := by
        by_contra! h
        have ht2 : t = 2 := by omega
        simp [ht2] at hal_bound; omega
      have hb2 : b = 2 := by rcases hb with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
      have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
      have ht'2 : 2 ≤ t' := by omega
      have hr_le8 : (r : ℤ) ≤ 8 := by omega
      rw [hd3', hb2Z] at hB
      nlinarith only [hB, hr2Z, hr_le8, hs_ge_2rZ, ht'2]
  · push_cast at hB hK_from_s
    have hK_lb : (22 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK22
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd_cases with hd1' | hd2' | hd3' | hd4'
    · have hr_eq : (r : ℤ) = 2 := by omega
      rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hal4 : (autoLoss : ℤ) ≤ 4 := by simp [ht2] at hal_bound; omega
        rw [hd1', hr_eq, ht'1'] at hK_from_s; omega
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        have hal6 : (autoLoss : ℤ) ≤ 6 := by simp [show t ≠ 2 by omega] at hal_bound; omega
        have hs_le11 : (s : ℤ) ≤ 11 := by omega
        rw [hd1', hr_eq] at hK_from_s; rw [hd1', hr_eq, hb2Z] at hB
        nlinarith only [hB, hK_from_s, hs_ge_2rZ, hr_eq, hs_le11, ht'2, hK_lb]
    · rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hal2 : (autoLoss : ℤ) ≤ 2 := by simp [ht2] at hal_bound; omega
        have hr_le5 : (r : ℤ) ≤ 5 := by omega
        rw [hd2', ht'1'] at hK_from_s; omega
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        have hal4 : (autoLoss : ℤ) ≤ 4 := by simp [show t ≠ 2 by omega] at hal_bound; omega
        have hr_le5 : (r : ℤ) ≤ 5 := by omega
        have hs_le : (s : ℤ) ≤ 3 * (r : ℤ) + 3 := by omega
        rw [hd2'] at hK_from_s; rw [hd2', hb2Z] at hB
        nlinarith only [hB, hK_from_s, hr2Z, hr_le5, hs_ge_2rZ, hs_le, ht'2, hK_lb]
    · rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        have hal0 : (autoLoss : ℤ) = 0 := by simp [ht2] at hal_bound; omega
        have hr_le8 : (r : ℤ) ≤ 8 := by omega
        have hs_le : (s : ℤ) ≤ 3 * (r : ℤ) - 1 := by omega
        rw [hd3', ht'1'] at hK_from_s; rw [hd3', ht'1', hb0Z] at hB
        nlinarith only [hB, hK_from_s, hr2Z, hr_le8, hs_ge_2rZ, hs_le, hK_lb]
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        have hal2 : (autoLoss : ℤ) ≤ 2 := by simp [show t ≠ 2 by omega] at hal_bound; omega
        have hr_le8 : (r : ℤ) ≤ 8 := by omega
        have hs_le : (s : ℤ) ≤ 3 * (r : ℤ) + 1 := by omega
        rw [hd3'] at hK_from_s; rw [hd3', hb2Z] at hB
        nlinarith only [hB, hK_from_s, hr2Z, hr_le8, hs_ge_2rZ, hs_le, ht'2, hK_lb]
    · have ht3 : 3 ≤ t := by
        by_contra! h
        have ht2 : t = 2 := by omega
        simp [ht2] at hal_bound; omega
      have hb2 : b = 2 := by rcases hb with ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
      have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
      have ht'2 : 2 ≤ t' := by omega
      have hal0 : (autoLoss : ℤ) = 0 := by simp [show t ≠ 2 by omega] at hal_bound; omega
      have hr_le11 : (r : ℤ) ≤ 11 := by omega
      have hs_le : (s : ℤ) ≤ 3 * (r : ℤ) - 1 := by omega
      rw [hd4'] at hK_from_s; rw [hd4', hb2Z] at hB
      nlinarith only [hB, hK_from_s, hr2Z, hr_le11, hs_ge_2rZ, hs_le, ht'2, hK_lb]

/-- Pure arithmetic kill for `r_2 ≤ 2 * d` when `|V| = 3 * K + c`, `c ∈ {2, 3, 4}`, and
`(c = 2 ∧ 5 ≤ K) ∨ (c = 3 ∧ 10 ≤ K) ∨ (c = 4 ∧ 22 ≤ K)`. -/
private lemma r2_le_2d_kill_arith
    (K c k q r s t r2 eXS eXW eWS b autoLoss : ℕ)
    (hc_K : (c = 2 ∧ 5 ≤ K) ∨ (c = 3 ∧ 10 ≤ K) ∨ (c = 4 ∧ 22 ≤ K))
    (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k) (ht : 2 ≤ t)
    (hr2_pos : 1 ≤ r2) (hr2_le_r : r2 ≤ r) (hr2_le_2d : r2 ≤ 2 * (k - K))
    (hn : k + q + s + t = 3 * K + c)
    (hs_lb : 3 * r ≤ s + r2)
    (hb : (t = 2 ∧ b = 0) ∨ (3 ≤ t ∧ b = 2))
    (hslack : autoLoss + 2 * (k - K) + (if t = 2 then 2 else 0) ≤ 2 * c)
    (hauto : s + r2 ≤ 3 * r + autoLoss)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + b))
    (hMantel : 2 * K * s ≤ 2 * eXS + s * s + 2 * eWS) :
    False := by
  by_cases hr3d : 3 * ((k : ℤ) - (K : ℤ)) ≤ (r : ℤ)
  · exact r2_le_2d_kill_A K c k q r s t r2 eXS eXW eWS b autoLoss hc_K hKk hrq ht hr2_pos
      hr2_le_2d hn hs_lb hb hslack heX_ub hDS heW_lb heWS_ub hr3d
  · exact r2_le_2d_kill_B K c k q r s t r2 eXS eXW eWS b autoLoss hc_K hKk hr hrq ht hr2_pos
      hr2_le_r hr2_le_2d hn hs_lb hb hslack hauto heX_ub heW_lb heWS_ub hMantel (by omega)

/-- Pure arithmetic kill for `c = 2` (`|V| = 3 * K + 2`, ALL `K ≥ 5`) whenever
`t ≥ 3` OR `(t = 2 ∧ d ≥ 1)`, given `r_2 > 2 * d`. -/
private lemma c2_non_t2d0_arith
    (K k q r s t r2 eXS eXS2 eXW eWS eWS2 b wTerm slack autoLoss minDw minDwG : ℕ)
    (hK5 : 5 ≤ K) (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k) (ht : 2 ≤ t)
    (hnot_t2d0 : ¬ (t = 2 ∧ k = K))
    (hr2_gt_2d : 2 * (k - K) < r2) (hr2_le_r : r2 ≤ r)
    (hn : k + q + s + t = 3 * K + 2)
    (hs_lb : 3 * r ≤ s + r2)
    (hb : (t = 2 ∧ b = 0 ∧ wTerm = 0 ∧ slack + 2 * (k - K) = 2 ∧ eWS2 = 0) ∨
          (3 ≤ t ∧ b = 2 ∧ wTerm = t - 1 ∧ slack + 2 * (k - K) = 4 ∧ eWS2 ≤ 2 * (t - 1) ∧ eWS2 ≤ r2 * (t - 1)))
    (hslack_ge : autoLoss + 2 * (wTerm - minDw) ≤ slack)
    (hpig : r2 * minDw ≤ eWS2)
    (hpig_g : (r2 - 2 * (k - K)) * minDwG ≤ eWS2)
    (hminDw_le : minDw ≤ wTerm) (hminDwG_le : minDwG ≤ wTerm)
    (hrem_g : autoLoss + 2 * (wTerm - minDwG) ≤ slack)
    (hauto : s + r2 ≤ 3 * r + autoLoss)
    (hr_r2_ub : 2 * (r - r2) + autoLoss + 4 * (wTerm - minDwG) ≤ 2 * slack)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (hJoint : 2 * r2 * k + 2 * r2 * wTerm + r2 * autoLoss ≤ 2 * eXS2 + 2 * eWS2 + r2 * slack)
    (hNonR2_a : eXS2 + 2 * (r - r2) ≤ eXS)
    (hNonR2_b : eXS2 + 2 * (q + 1) * (r - r2) ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + b)) :
    False := by
  have hs_ge_2r : 2 * r ≤ s := by omega
  rcases hb with ⟨ht2, hb0, hw0, hsl, heWS2_0⟩ | ⟨ht3, hb2, hwt, hsl, heWS2_2t, heWS2_rt⟩
  · have hd1 : k - K = 1 := by omega
    have hsl0 : slack = 0 := by omega
    have hal0 : autoLoss = 0 := by omega
    have hr_eq : r = r2 := by omega
    rw [hw0, hsl0, hal0, heWS2_0] at hJoint
    have hk_eq : k = K + 1 := by omega
    rw [hk_eq] at hJoint
    have heXS2_le : eXS2 ≤ r2 * K + 1 := by rw [hr_eq] at heX_ub; omega
    nlinarith only [hJoint, heXS2_le, hr, hr_eq]
  · have ht1_pos : 2 ≤ t - 1 := by omega
    have hd_cases : k - K = 2 ∨ k - K = 1 ∨ k - K = 0 := by omega
    rcases hd_cases with hd2 | hd1 | hd0
    · have hmin_eq : minDw = t - 1 := by omega
      rw [hmin_eq] at hpig
      have hr2_ge5 : 5 ≤ r2 := by omega
      nlinarith only [hpig, heWS2_2t, hr2_ge5, ht1_pos]
    · have hsl2 : slack = 2 := by omega
      have hr2_ge3 : 3 ≤ r2 := by omega
      have hmin_ge : t - 2 ≤ minDw := by omega
      have h1 : r2 * (t - 2) ≤ 2 * (t - 1) := (Nat.mul_le_mul_left r2 hmin_ge).trans (hpig.trans heWS2_2t)
      have ht_rel : t - 1 = (t - 2) + 1 := by omega
      have h1' : r2 * (t - 2) ≤ 2 * ((t - 2) + 1) := by rw [← ht_rel]; exact h1
      have ht2_le2 : t - 2 ≤ 2 := by nlinarith only [h1', hr2_ge3]
      have ht_cases : t = 3 ∨ t = 4 := by omega
      rcases ht_cases with ht_3 | ht_4
      · have hr2_le4 : r2 ≤ 4 := by rw [ht_3] at h1; norm_num at h1; omega
        have hk_eq : k = K + 1 := by omega
        have heXW_lb : 2 * (r + 1) ≤ eXW := by
          rw [ht_3] at heW_lb heWS_ub; rw [hb2] at heWS_ub; norm_num at heW_lb heWS_ub; omega
        have hJ : r2 * (K + 2) ≤ eXS2 + 4 := by
          rw [hk_eq, hwt, ht_3, hsl2] at hJoint
          have heq : 2 * r2 * (K + 1) + 2 * r2 * (3 - 1) = 2 * (r2 * (K + 2)) + r2 * 2 := by ring
          have : eWS2 ≤ 4 := by omega
          omega
        have hr_cases : r = r2 ∨ r = r2 + 1 ∨ r = r2 + 2 := by omega
        rcases hr_cases with hreq | hr1 | hr2'
        · rw [hreq] at heX_ub heXW_lb
          have : eXS2 + eXW ≤ r2 * K + 1 := by omega
          nlinarith only [hJ, this, heXW_lb, hr2_ge3]
        · have hr_vals : r = 4 ∨ r = 5 := by omega
          have hDS1 : 2 * (q + 1) * (r - 1) + eXW ≤ r * K + 1 := by
            rw [hd1] at hDS heX_ub
            have hmul : 2 * (q + 1) * (r - 1) + 2 * (q + 1) * 1 = 2 * (q + 1) * r := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            omega
          rcases hr_vals with rfl | rfl <;>
            (norm_num at hDS1; nlinarith only [hDS1, heXW_lb, hrq, hk_eq, hK5])
        · have hr_vals : r = 5 ∨ r = 6 := by omega
          have hDS1 : 2 * (q + 1) * (r - 1) + eXW ≤ r * K + 1 := by
            rw [hd1] at hDS heX_ub
            have hmul : 2 * (q + 1) * (r - 1) + 2 * (q + 1) * 1 = 2 * (q + 1) * r := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            omega
          rcases hr_vals with rfl | rfl
          · norm_num at hDS1; nlinarith only [hDS1, heXW_lb, hrq, hk_eq, hK5]
          · have hK_ge : 11 ≤ K := by omega
            norm_num at hDS1; nlinarith only [hDS1, heXW_lb, hrq, hk_eq, hK_ge]
      · have hr2_eq3 : r2 = 3 := by rw [ht_4] at h1; norm_num at h1; omega
        have hk_eq : k = K + 1 := by omega
        have heXW_lb : 3 * (r + 2) ≤ eXW := by
          rw [ht_4] at heW_lb heWS_ub; rw [hb2] at heWS_ub; norm_num at heW_lb heWS_ub; omega
        have hr_vals : r = 3 ∨ r = 4 ∨ r = 5 := by omega
        have hDS1 : 2 * (q + 1) * (r - 1) + eXW ≤ r * K + 1 := by
          rw [hd1] at hDS heX_ub
          have hmul : 2 * (q + 1) * (r - 1) + 2 * (q + 1) * 1 = 2 * (q + 1) * r := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        rcases hr_vals with rfl | rfl | rfl <;>
          (norm_num at hDS1 heXW_lb; nlinarith only [hDS1, heXW_lb, hrq, hk_eq, hK5])
    · have hk_eq : k = K := by omega
      have hsl4 : slack = 4 := by omega
      have hDS0 : 2 * (q + 1) * r + eXW ≤ r * K := by
        rw [hd0] at hDS heX_ub; simp only [mul_zero, add_zero] at hDS heX_ub; omega
      by_cases hr2_le2 : r2 ≤ 2
      · have hK_lt : K + 2 ≤ 2 * r := by nlinarith only [hDS0, hrq, hk_eq, hr]
        omega
      · have hr2_ge3 : 3 ≤ r2 := by omega
        have hmin_ge : t - 3 ≤ minDw := by omega
        have h1 : r2 * (t - 3) ≤ 2 * (t - 1) := (Nat.mul_le_mul_left r2 hmin_ge).trans (hpig.trans heWS2_2t)
        have ht_rel : t - 1 = (t - 3) + 2 := by omega
        have h1' : r2 * (t - 3) ≤ 2 * ((t - 3) + 2) := by rw [← ht_rel]; exact h1
        have ht3_le4 : t - 3 ≤ 4 := by nlinarith only [h1', hr2_ge3]
        have ht_le7 : t ≤ 7 := by omega
        by_cases ht_eq3 : t = 3
        · have hminG_le1 : minDwG ≤ 1 := by
            rw [show r2 - 2 * (k - K) = r2 by omega] at hpig_g
            have : eWS2 ≤ 4 := by omega
            nlinarith only [hpig_g, this, hr2_ge3]
          have heXW_lb : 2 * (r - 1) ≤ eXW := by
            rw [ht_eq3] at heW_lb heWS_ub; rw [hb2] at heWS_ub; norm_num at heW_lb heWS_ub; omega
          have hJ : r2 * K ≤ eXS2 + 4 := by
            rw [hk_eq, hwt, ht_eq3, hsl4] at hJoint
            have heq : 2 * r2 * K + 2 * r2 * (3 - 1) = 2 * (r2 * K) + r2 * 4 := by ring
            have : eWS2 ≤ 4 := by omega
            omega
          have hcases : r = r2 ∨ r = r2 + 1 ∨ r = r2 + 2 := by omega
          rcases hcases with hreq | hr1 | hr2'
          · rw [hreq] at heX_ub heXW_lb
            have hr2_rel : r2 = (r2 - 1) + 1 := by omega
            have he_ub : eXS2 + eXW ≤ r2 * K := by omega
            have hr3 : r2 = 3 := by nlinarith only [hJ, he_ub, heXW_lb, hr2_ge3, hr2_rel]
            rw [hreq] at hDS0 hrq
            rw [hr3] at hDS0 heXW_lb hrq
            norm_num at heXW_lb
            nlinarith only [hDS0, heXW_lb, hrq, hk_eq, hK5]
          · have hNR : eXS2 + 2 * (q + 1) ≤ eXS := by
              rw [hd0, hr1, show r2 + 1 - r2 = 1 by omega] at hNonR2_b; omega
            rw [hr1] at heX_ub heXW_lb hrq
            have hmul : (r2 + 1) * K = r2 * K + K := by ring
            have he_ub : eXS + eXW ≤ r2 * K + K := by omega
            rw [show r2 + 1 - 1 = r2 by omega] at heXW_lb
            have hK_le4 : K ≤ 4 := by nlinarith only [hJ, hNR, he_ub, heXW_lb, hrq, hk_eq]
            omega
          · have hminG1 : minDwG = 1 := by omega
            have hr2_le4 : r2 ≤ 4 := by
              rw [show r2 - 2 * (k - K) = r2 by omega, hminG1] at hpig_g; omega
            have hNR : eXS2 + 4 * (q + 1) ≤ eXS := by
              rw [hd0, hr2', show r2 + 2 - r2 = 2 by omega] at hNonR2_b; omega
            rw [hr2'] at heX_ub heXW_lb hrq
            have hmul : (r2 + 2) * K = r2 * K + 2 * K := by ring
            have he_ub : eXS + eXW ≤ r2 * K + 2 * K := by omega
            rw [show r2 + 2 - 1 = r2 + 1 by omega] at heXW_lb
            have hq_le1 : q ≤ 1 := by nlinarith only [hJ, hNR, he_ub, heXW_lb, hrq, hk_eq]
            omega
        · have ht_cases : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
          rcases ht_cases with rfl | rfl | rfl | rfl
          · norm_num at h1 heWS2_2t hwt
            have hr2_le6 : r2 ≤ 6 := by omega
            have hr_le6 : r ≤ 6 := by
              by_cases hm2 : 2 ≤ minDwG
              · rw [show r2 - 2 * (k - K) = r2 by omega] at hpig_g
                have hmin_eq2 : minDwG = 2 := by nlinarith only [hpig_g, heWS2_2t, hm2, hr2_ge3]
                have hr2_eq3 : r2 = 3 := by nlinarith only [hpig_g, heWS2_2t, hmin_eq2, hr2_ge3]
                omega
              · omega
            have heXW_lb : 3 * r ≤ eXW := by rw [hb2] at heWS_ub; norm_num at heW_lb heWS_ub; omega
            have hK_le : K + 5 ≤ 2 * r := by nlinarith only [hDS0, heXW_lb, hrq, hk_eq, hr]
            omega
          · norm_num at h1 heWS2_2t hwt
            have hr2_le4 : r2 ≤ 4 := by omega
            have hr_le4 : r ≤ 4 := by
              rw [show r2 - 2 * (k - K) = r2 by omega] at hpig_g
              have : minDwG ≤ 2 := by nlinarith only [hpig_g, heWS2_2t, hr2_ge3]
              omega
            have heXW_lb : 4 * (r + 1) ≤ eXW := by rw [hb2] at heWS_ub; norm_num at heW_lb heWS_ub; omega
            nlinarith only [hDS0, heXW_lb, hrq, hk_eq, hr, hr_le4, hK5]
          · norm_num at h1 heWS2_2t hwt
            have hr2_eq3 : r2 = 3 := by omega
            have hr_eq3 : r = 3 := by rw [show r2 - 2 * (k - K) = 3 by omega] at hpig_g; omega
            nlinarith only [hDS0, hrq, hk_eq, hr_eq3, hK5]
          · norm_num at h1 heWS2_2t hwt
            have hr2_eq3 : r2 = 3 := by omega
            have hr_eq3 : r = 3 := by rw [show r2 - 2 * (k - K) = 3 by omega] at hpig_g; omega
            nlinarith only [hDS0, hrq, hk_eq, hr_eq3, hK5]

/-- Helper for `c = 3, K ≥ 26, t = 3`. -/
private lemma c3_large_t3_arith
    (K k q r s r2 eXS eXS2 eXW eWS eWS2 eWS2B slack autoLoss minDwG mB : ℕ)
    (hK26 : 26 ≤ K) (hKk : K ≤ k) (hrq : r + q = k)
    (hr2_le_r : r2 ≤ r)
    (hn : k + q + s + 3 = 3 * K + 3)
    (hs_lb : 3 * r ≤ s + r2)
    (hsl : slack + 2 * (k - K) = 6)
    (heWS2_4 : eWS2 ≤ 4)
    (hg5 : 5 ≤ r2 - 2 * (k - K))
    (hpig_g : (r2 - 2 * (k - K)) * minDwG ≤ eWS2)
    (hrem_g : autoLoss + 2 * (2 - minDwG) ≤ slack)
    (hauto : s + r2 ≤ 3 * r + autoLoss)
    (hauto_even : Even autoLoss)
    (hr_r2_ub : 2 * (r - r2) + autoLoss + 4 * (2 - minDwG) ≤ 2 * slack)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hJoint : 2 * r2 * k + 2 * r2 * 2 + r2 * autoLoss ≤ 2 * eXS2 + 2 * eWS2 + r2 * slack)
    (hNonR2_b : eXS2 + 2 * (q + 1) * (r - r2) ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : 2 * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ 2 * (s - 2 * r + 2))
    (heWS2B_1 : eWS2B ≤ eWS2)
    (hmB_lb : r2 ≤ mB + 2 * (k - K) + 2 * (2 * k - eXW))
    (hGRT : 2 * (2 * mB * 2 + mB * autoLoss) + 2 * mB * mB ≤
      4 * eWS2B + 2 * mB * (slack + 2)) :
    False := by
  have hs_ge_2r : 2 * r ≤ s := by omega
  have h5 : 5 * minDwG ≤ 4 := (Nat.mul_le_mul_right minDwG hg5).trans (hpig_g.trans heWS2_4)
  have hminG0 : minDwG = 0 := by omega
  have hmissW : 2 * k - eXW ≤ 2 * (k - K) + 2 * (s - 2 * r + 2) := by omega
  have hd_cases : k = K ∨ k = K + 1 := by omega
  rcases hd_cases with hk0 | hk1
  · obtain ⟨a, ha⟩ := hauto_even
    have hal_cases : autoLoss = 0 ∨ autoLoss = 2 := by omega
    rcases hal_cases with hal | hal
    · have hmB5 : mB ≤ 5 := by
        rw [hal, show slack = 6 by omega] at hGRT; nlinarith only [hGRT, heWS2B_1, heWS2_4]
      omega
    · by_cases hrr2 : r = r2
      · have hmB4 : mB ≤ 4 := by
          rw [hal, show slack = 6 by omega] at hGRT; nlinarith only [hGRT, heWS2B_1, heWS2_4]
        omega
      · have hrr2_1 : r = r2 + 1 := by omega
        have hJ2 : r2 * K ≤ eXS2 + 4 := by
          rw [hk0, hal, show slack = 6 by omega] at hJoint
          have heq : 2 * r2 * K + 2 * r2 * 2 + r2 * 2 = 2 * (r2 * K) + r2 * 6 := by ring
          omega
        have hNR : eXS2 + 2 * (q + 1) ≤ eXS := by
          rw [hk0, Nat.sub_self, hrr2_1, show r2 + 1 - r2 = 1 by omega] at hNonR2_b; omega
        have heXW_lb : 2 * K ≤ eXW + 2 * (s - 2 * r + 2) := by omega
        have hmul : r * K = r2 * K + K := by rw [hrr2_1, Nat.add_mul, Nat.one_mul]
        rw [hk0, Nat.sub_self] at heX_ub; omega
  · have hal0 : autoLoss = 0 := by omega
    have hrr2 : r = r2 := by omega
    have hmB4 : mB ≤ 4 := by
      rw [hal0, show slack = 4 by omega] at hGRT; nlinarith only [hGRT, heWS2B_1, heWS2_4]
    omega

/-- Helper for `c = 3, K ≥ 26, t ∈ {4, 5, 6}`. -/
private lemma c3_large_t456_arith
    (K k q r s t r2 eXS eXS2 eXW eWS eWS2 slack autoLoss minDwG : ℕ)
    (hK26 : 26 ≤ K) (hKk : K ≤ k) (hrq : r + q = k)
    (ht_cases : t = 4 ∨ t = 5 ∨ t = 6)
    (hr2_le_r : r2 ≤ r)
    (hn : k + q + s + t = 3 * K + 3)
    (hs_lb : 3 * r ≤ s + r2)
    (hsl : slack + 2 * (k - K) = 6)
    (heWS2_2t : eWS2 ≤ 2 * (t - 1))
    (hg5 : 5 ≤ r2 - 2 * (k - K))
    (hpig_g : (r2 - 2 * (k - K)) * minDwG ≤ eWS2)
    (hrem_g : autoLoss + 2 * ((t - 1) - minDwG) ≤ slack)
    (hauto : s + r2 ≤ 3 * r + autoLoss)
    (hr_r2_ub : 2 * (r - r2) + autoLoss + 4 * ((t - 1) - minDwG) ≤ 2 * slack)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hJoint : 2 * r2 * k + 2 * r2 * (t - 1) + r2 * autoLoss ≤ 2 * eXS2 + 2 * eWS2 + r2 * slack)
    (hNonR2_a : eXS2 + 2 * (r - r2) ≤ eXS)
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + 2)) :
    False := by
  have hs_ge_2r : 2 * r ≤ s := by omega
  have h5 : 5 * minDwG ≤ 2 * (t - 1) :=
    (Nat.mul_le_mul_right minDwG hg5).trans (hpig_g.trans heWS2_2t)
  rcases ht_cases with rfl | rfl | rfl
  · norm_num at h5 heWS2_2t heW_lb heWS_ub hrem_g hr_r2_ub hJoint
    have hminG_le1 : minDwG ≤ 1 := by omega
    have hrr2_le2 : r - r2 ≤ 2 := by omega
    have hs2r_le4 : s - 2 * r ≤ 4 := by omega
    have hJ : r2 * K ≤ eXS2 + 6 := by
      have h1 : 2 * (r2 * K) ≤ 2 * r2 * k := by
        have : 2 * (r2 * K) = 2 * r2 * K := by ring
        rw [this]; exact Nat.mul_le_mul_left (2 * r2) hKk
      have h2 : r2 * slack ≤ r2 * 6 := Nat.mul_le_mul_left r2 (by omega)
      have heq : 2 * r2 * 3 = r2 * 6 := by ring
      omega
    have heXW_lb : 3 * K ≤ eXW + 3 * (s - 2 * r + 2) := by omega
    have hmul : r * K = r2 * K + (r - r2) * K := by rw [← Nat.add_mul, Nat.add_sub_of_le hr2_le_r]
    have hmul2 : (r - r2) * K ≤ 2 * K := Nat.mul_le_mul_right K hrr2_le2
    omega
  · norm_num at h5 heWS2_2t heW_lb heWS_ub hrem_g hr_r2_ub hJoint
    have hminG_le1 : minDwG ≤ 1 := by omega
    have hk0 : k = K := by omega
    have hrr2 : r = r2 := by omega
    have hs2r : s = 2 * r := by omega
    have hJ : r2 * K ≤ eXS2 + 8 := by
      rw [hk0, show slack = 6 by omega] at hJoint
      have heq : 2 * r2 * K + 2 * r2 * 4 = 2 * (r2 * K) + r2 * 6 + r2 * 2 := by ring
      omega
    have heXW_lb : 4 * K ≤ eXW + 8 := by rw [hs2r] at heWS_ub; omega
    rw [hrr2] at heX_ub; omega
  · norm_num at h5 heWS2_2t heW_lb heWS_ub hrem_g hr_r2_ub hJoint
    have hminG_le2 : minDwG ≤ 2 := by omega
    have hk0 : k = K := by omega
    have hrr2 : r = r2 := by omega
    have hs2r : s = 2 * r := by omega
    have hJ : r2 * K ≤ eXS2 + 10 := by
      rw [hk0, show slack = 6 by omega] at hJoint
      have heq : 2 * r2 * K + 2 * r2 * 5 = 2 * (r2 * K) + r2 * 6 + r2 * 4 := by ring
      omega
    have heXW_lb : 5 * K ≤ eXW + 10 := by rw [hs2r] at heWS_ub; omega
    rw [hrr2] at heX_ub; omega

/-- Pure arithmetic kill for `c = 3` (`|V| = 3 * K + 3`, ALL `K ≥ 26`) given `r_2 > 2 * d`. -/
private lemma c3_large_grt_arith
    (K k q r s t r2 eXS eXS2 eXW eWS eWS2 eWS2B b wTerm slack autoLoss minDw minDwG mB : ℕ)
    (hK26 : 26 ≤ K) (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k) (ht : 2 ≤ t)
    (hr2_gt_2d : 2 * (k - K) < r2) (hr2_le_r : r2 ≤ r)
    (hn : k + q + s + t = 3 * K + 3)
    (hs_lb : 3 * r ≤ s + r2)
    (hb : (t = 2 ∧ b = 0 ∧ wTerm = 0 ∧ slack + 2 * (k - K) = 4 ∧ eWS2 = 0) ∨
          (3 ≤ t ∧ b = 2 ∧ wTerm = t - 1 ∧ slack + 2 * (k - K) = 6 ∧ eWS2 ≤ 2 * (t - 1) ∧ eWS2 ≤ r2 * (t - 1)))
    (hslack_ge : autoLoss + 2 * (wTerm - minDw) ≤ slack)
    (hpig : r2 * minDw ≤ eWS2)
    (hpig_g : (r2 - 2 * (k - K)) * minDwG ≤ eWS2)
    (hminDw_le : minDw ≤ wTerm) (hminDwG_le : minDwG ≤ wTerm)
    (hrem_g : autoLoss + 2 * (wTerm - minDwG) ≤ slack)
    (hauto : s + r2 ≤ 3 * r + autoLoss)
    (hauto_even : Even autoLoss)
    (hr_r2_ub : 2 * (r - r2) + autoLoss + 4 * (wTerm - minDwG) ≤ 2 * slack)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (hJoint : 2 * r2 * k + 2 * r2 * wTerm + r2 * autoLoss ≤ 2 * eXS2 + 2 * eWS2 + r2 * slack)
    (hNonR2_a : eXS2 + 2 * (r - r2) ≤ eXS)
    (hNonR2_b : eXS2 + 2 * (q + 1) * (r - r2) ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + b))
    (heWS2B_1 : eWS2B ≤ eWS2)
    (hmB_lb : r2 ≤ mB + 2 * (k - K) + 2 * ((t - 1) * k - eXW))
    (hGRT : (t - 1) * (2 * mB * wTerm + mB * autoLoss) + 2 * mB * mB ≤
      2 * (t - 1) * eWS2B + (t - 1) * mB * (slack + 2)) :
    False := by
  have hs_ge_2r : 2 * r ≤ s := by omega
  by_cases hg4 : r2 - 2 * (k - K) ≤ 4
  · by_cases hd3 : k - K = 3
    · rcases hb with ⟨_, _, _, hsl, _⟩ | ⟨ht3, _, hwt, hsl, heWS2_2t, _⟩
      · omega
      · have hmin_eq : minDw = t - 1 := by omega
        have ht1 : 2 ≤ t - 1 := by omega
        have hr2_ge7 : 7 ≤ r2 := by omega
        rw [hmin_eq] at hpig
        nlinarith only [hpig, heWS2_2t, ht1, hr2_ge7]
    · have hr_ub : r ≤ 10 := by rcases hb with ⟨_, _, _, hsl, _⟩ | ⟨_, _, _, hsl, _, _⟩ <;> omega
      have hDS0 : 2 * (q + 1) * (r - (k - K)) ≤ r * K + (k - K) := by
        have h1 : 2 * (q + 1) * r ≤ r * K + (k - K) + 2 * (q + 1) * (k - K) := by omega
        have h2 : 2 * (q + 1) * (r - (k - K)) + 2 * (q + 1) * (k - K) = 2 * (q + 1) * r := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      have hd_cases : k = K ∨ k = K + 1 ∨ k = K + 2 := by
        rcases hb with ⟨_, _, _, hsl, _⟩ | ⟨_, _, _, hsl, _, _⟩ <;> omega
      rcases hd_cases with hk0 | hk1 | hk2
      · rw [hk0, Nat.sub_self, Nat.sub_zero, Nat.add_zero] at hDS0
        nlinarith only [hDS0, hrq, hk0, hr, hr_ub, hK26]
      · have hr_lb : 3 ≤ r := by omega
        have hr_rel : r = (r - 1) + 1 := by omega
        rw [hk1, show K + 1 - K = 1 by omega] at hDS0
        nlinarith only [hDS0, hrq, hk1, hr_lb, hr_ub, hr_rel, hK26]
      · have hr_lb : 5 ≤ r := by omega
        have hr_rel : r = (r - 2) + 2 := by omega
        rw [hk2, show K + 2 - K = 2 by omega] at hDS0
        nlinarith only [hDS0, hrq, hk2, hr_lb, hr_ub, hr_rel, hK26]
  · have hg5 : 5 ≤ r2 - 2 * (k - K) := by omega
    have hmissW : (t - 1) * k - eXW ≤ (t - 1) * (k - K) + (t - 1) * (s - 2 * r + b) := by
      have h1 : (t - 1) * k = (t - 1) * K + (t - 1) * (k - K) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hKk]
      omega
    rcases hb with ⟨ht2, hb0, hw0, hsl, heWS2_0⟩ | ⟨ht3, hb2, hwt, hsl, heWS2_2t, _⟩
    · have hmB_ub : 2 * mB + autoLoss ≤ slack + 2 := by
        have he0 : eWS2B = 0 := by omega
        rw [ht2, hw0, he0] at hGRT
        norm_num at hGRT
        by_cases hm0 : mB = 0
        · subst hm0; omega
        · have hm1 : 1 ≤ mB := by omega
          nlinarith only [hGRT, hm1]
      rw [ht2, hb0] at hmissW; rw [ht2] at hmB_lb
      norm_num at hmissW hmB_lb; omega
    · have h5 : 5 * minDwG ≤ 2 * (t - 1) :=
        (Nat.mul_le_mul_right minDwG hg5).trans (hpig_g.trans heWS2_2t)
      have ht_cases : t = 3 ∨ (t = 4 ∨ t = 5 ∨ t = 6) := by omega
      rcases ht_cases with rfl | ht456
      · norm_num at hwt heWS2_2t heW_lb heWS_ub hmB_lb hGRT
        rw [hwt] at hrem_g hr_r2_ub hJoint hGRT; rw [hb2] at heWS_ub
        exact c3_large_t3_arith K k q r s r2 eXS eXS2 eXW eWS eWS2 eWS2B slack autoLoss minDwG mB
          hK26 hKk hrq hr2_le_r hn hs_lb hsl heWS2_2t hg5 hpig_g hrem_g hauto hauto_even hr_r2_ub
          heX_ub hJoint hNonR2_b heW_lb heWS_ub heWS2B_1 hmB_lb hGRT
      · rw [hwt] at hrem_g hr_r2_ub hJoint; rw [hb2] at heWS_ub
        exact c3_large_t456_arith K k q r s t r2 eXS eXS2 eXW eWS eWS2 slack autoLoss minDwG
          hK26 hKk hrq ht456 hr2_le_r hn hs_lb hsl heWS2_2t hg5 hpig_g hrem_g hauto hr_r2_ub
          heX_ub hJoint hNonR2_a heW_lb heWS_ub

/-- Helper for `c = 4, K ≥ 41, t = 3`. -/
private lemma c4_large_t3_arith
    (K k q r s r2 eXS eXS2 eXW eWS eWS2 eWS2B slack autoLoss minDwG mB : ℕ)
    (hK41 : 41 ≤ K) (hKk : K ≤ k) (hrq : r + q = k)
    (hr2_le_r : r2 ≤ r)
    (hn : k + q + s + 3 = 3 * K + 4)
    (hs_lb : 3 * r ≤ s + r2)
    (hsl : slack + 2 * (k - K) = 8)
    (heWS2_4 : eWS2 ≤ 4)
    (hg5 : 5 ≤ r2 - 2 * (k - K))
    (hpig_g : (r2 - 2 * (k - K)) * minDwG ≤ eWS2)
    (hrem_g : autoLoss + 2 * (2 - minDwG) ≤ slack)
    (hauto : s + r2 ≤ 3 * r + autoLoss)
    (hauto_even : Even autoLoss)
    (hr_r2_ub : 2 * (r - r2) + autoLoss + 4 * (2 - minDwG) ≤ 2 * slack)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hJoint : 2 * r2 * k + 2 * r2 * 2 + r2 * autoLoss ≤ 2 * eXS2 + 2 * eWS2 + r2 * slack)
    (hNonR2_a : eXS2 + 2 * (r - r2) ≤ eXS)
    (hNonR2_b : eXS2 + 2 * (q + 1) * (r - r2) ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : 2 * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ 2 * (s - 2 * r + 2))
    (heWS2B_1 : eWS2B ≤ eWS2)
    (hmB_lb : r2 ≤ mB + 2 * (k - K) + 2 * (2 * k - eXW))
    (hGRT : 2 * (2 * mB * 2 + mB * autoLoss) + 2 * mB * mB ≤
      4 * eWS2B + 2 * mB * (slack + 2)) :
    False := by
  have hs_ge_2r : 2 * r ≤ s := by omega
  have h5 : 5 * minDwG ≤ 4 := (Nat.mul_le_mul_right minDwG hg5).trans (hpig_g.trans heWS2_4)
  have hminG0 : minDwG = 0 := by omega
  have hmissW : 2 * k - eXW ≤ 2 * (k - K) + 2 * (s - 2 * r + 2) := by omega
  have hd_cases : k = K ∨ k = K + 1 ∨ k = K + 2 := by omega
  rcases hd_cases with hk0 | hk1 | hk2
  · obtain ⟨a, ha⟩ := hauto_even
    have hal_cases : autoLoss = 0 ∨ autoLoss = 2 ∨ autoLoss = 4 := by omega
    rcases hal_cases with hal | hal | hal
    · have hmB7 : mB ≤ 7 := by
        rw [hal, show slack = 8 by omega] at hGRT; nlinarith only [hGRT, heWS2B_1, heWS2_4]
      omega
    · have hmB5 : mB ≤ 5 := by
        rw [hal, show slack = 8 by omega] at hGRT; nlinarith only [hGRT, heWS2B_1, heWS2_4]
      omega
    · by_cases hs4 : s - 2 * r ≤ 4
      · have hmB4 : mB ≤ 4 := by
          rw [hal, show slack = 8 by omega] at hGRT; nlinarith only [hGRT, heWS2B_1, heWS2_4]
        omega
      · have hJ : r2 * K ≤ eXS2 + 4 := by
          rw [hk0, hal, show slack = 8 by omega] at hJoint
          have heq : 2 * r2 * K + 2 * r2 * 2 + r2 * 4 = 2 * (r2 * K) + r2 * 8 := by ring
          omega
        have heXW_lb : 2 * K ≤ eXW + 2 * (s - 2 * r + 2) := by omega
        have hmul : r * K = r2 * K + (r - r2) * K := by rw [← Nat.add_mul, Nat.add_sub_of_le hr2_le_r]
        by_cases hrr2_2 : r - r2 = 2
        · have hNR : eXS2 + 4 * (q + 1) ≤ eXS := by
            rw [hk0, Nat.sub_self, hrr2_2] at hNonR2_b; omega
          rw [hk0, Nat.sub_self] at heX_ub; rw [hrr2_2] at hmul; omega
        · have hrr2_le1 : r - r2 ≤ 1 := by omega
          have hmul1 : (r - r2) * K ≤ K := by nlinarith only [hrr2_le1]
          rw [hk0, Nat.sub_self] at heX_ub; omega
  · obtain ⟨a, ha⟩ := hauto_even
    have hal_cases : autoLoss = 0 ∨ autoLoss = 2 := by omega
    rcases hal_cases with hal | hal
    · have hmB5 : mB ≤ 5 := by
        rw [hal, show slack = 6 by omega] at hGRT; nlinarith only [hGRT, heWS2B_1, heWS2_4]
      omega
    · have hmB4 : mB ≤ 4 := by
        rw [hal, show slack = 6 by omega] at hGRT; nlinarith only [hGRT, heWS2B_1, heWS2_4]
      omega
  · have hmB4 : mB ≤ 4 := by
      rw [show autoLoss = 0 by omega, show slack = 4 by omega] at hGRT
      nlinarith only [hGRT, heWS2B_1, heWS2_4]
    omega

/-- Helper for `c = 4, K ≥ 41, t = 4`. -/
private lemma c4_large_t4_arith
    (K k q r s r2 eXS eXS2 eXW eWS eWS2 eWS2B slack autoLoss minDwG mB : ℕ)
    (hK41 : 41 ≤ K) (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k)
    (hr2_le_r : r2 ≤ r)
    (hn : k + q + s + 4 = 3 * K + 4)
    (hs_lb : 3 * r ≤ s + r2)
    (hsl : slack + 2 * (k - K) = 8)
    (heWS2_6 : eWS2 ≤ 6)
    (hg5 : 5 ≤ r2 - 2 * (k - K))
    (hpig_g : (r2 - 2 * (k - K)) * minDwG ≤ eWS2)
    (hrem_g : autoLoss + 2 * (3 - minDwG) ≤ slack)
    (hauto : s + r2 ≤ 3 * r + autoLoss)
    (hauto_even : Even autoLoss)
    (hr_r2_ub : 2 * (r - r2) + autoLoss + 4 * (3 - minDwG) ≤ 2 * slack)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (hJoint : 2 * r2 * k + 2 * r2 * 3 + r2 * autoLoss ≤ 2 * eXS2 + 2 * eWS2 + r2 * slack)
    (hNonR2_a : eXS2 + 2 * (r - r2) ≤ eXS)
    (heW_lb : 3 * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ 3 * (s - 2 * r + 2))
    (heWS2B_1 : eWS2B ≤ eWS2)
    (hmB_lb : r2 ≤ mB + 2 * (k - K) + 2 * (3 * k - eXW))
    (hGRT : 3 * (2 * mB * 3 + mB * autoLoss) + 2 * mB * mB ≤
      6 * eWS2B + 3 * mB * (slack + 2)) :
    False := by
  have hs_ge_2r : 2 * r ≤ s := by omega
  have h5 : 5 * minDwG ≤ 6 := (Nat.mul_le_mul_right minDwG hg5).trans (hpig_g.trans heWS2_6)
  have hminG_le1 : minDwG ≤ 1 := by omega
  have hmissW : 3 * k - eXW ≤ 3 * (k - K) + 3 * (s - 2 * r + 2) := by omega
  have hd_cases : k = K ∨ k = K + 1 ∨ k = K + 2 := by omega
  rcases hd_cases with hk0 | hk1 | hk2
  · by_cases hr2_ge7 : 7 ≤ r2
    · have hminG0 : minDwG = 0 := by
        rw [show r2 - 2 * (k - K) = r2 by omega] at hpig_g; nlinarith only [hpig_g, heWS2_6, hr2_ge7]
      obtain ⟨a, ha⟩ := hauto_even
      have hal_cases : autoLoss = 0 ∨ autoLoss = 2 := by omega
      rcases hal_cases with hal | hal
      · have hmB8 : mB ≤ 8 := by
          rw [hal, show slack = 8 by omega] at hGRT; nlinarith only [hGRT, heWS2B_1, heWS2_6]
        omega
      · have hmB6 : mB ≤ 6 := by
          rw [hal, show slack = 8 by omega] at hGRT; nlinarith only [hGRT, heWS2B_1, heWS2_6]
        omega
    · have hr_le10 : r ≤ 10 := by omega
      have hDS0 : 2 * (q + 1) * r ≤ r * K := by
        rw [hk0, Nat.sub_self] at hDS heX_ub; simp only [mul_zero, add_zero] at hDS heX_ub; omega
      nlinarith only [hDS0, hrq, hk0, hr, hr_le10, hK41]
  · have hJ : r2 * K ≤ eXS2 + 6 := by
      rw [hk1, show slack = 6 by omega] at hJoint
      have heq : 2 * r2 * (K + 1) + 2 * r2 * 3 = 2 * (r2 * K) + r2 * 6 + r2 * 2 := by ring
      omega
    have heXW_lb : 3 * K ≤ eXW + 3 * (s - 2 * r + 2) := by omega
    have hrr2_le2 : r - r2 ≤ 2 := by omega
    have hmul : r * K = r2 * K + (r - r2) * K := by rw [← Nat.add_mul, Nat.add_sub_of_le hr2_le_r]
    have hmul2 : (r - r2) * K ≤ 2 * K := Nat.mul_le_mul_right K hrr2_le2
    omega
  · have hJ : r2 * K ≤ eXS2 + 6 := by
      rw [hk2, show slack = 4 by omega] at hJoint
      have heq : 2 * r2 * (K + 2) + 2 * r2 * 3 = 2 * (r2 * K) + r2 * 4 + r2 * 6 := by ring
      omega
    have heXW_lb : 3 * K ≤ eXW + 6 := by
      have : s = 2 * r := by omega
      rw [this] at heWS_ub; omega
    have hrr2 : r = r2 := by omega
    rw [hrr2] at heX_ub; omega

/-- Helper for `c = 4, K ≥ 41, t ∈ {5, 6, 7}`. -/
private lemma c4_large_t567_arith
    (K k q r s t r2 eXS eXS2 eXW eWS eWS2 slack autoLoss minDwG : ℕ)
    (hK41 : 41 ≤ K) (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k)
    (ht_cases : t = 5 ∨ t = 6 ∨ t = 7)
    (hr2_le_r : r2 ≤ r)
    (hn : k + q + s + t = 3 * K + 4)
    (hs_lb : 3 * r ≤ s + r2)
    (hsl : slack + 2 * (k - K) = 8)
    (heWS2_2t : eWS2 ≤ 2 * (t - 1))
    (hg5 : 5 ≤ r2 - 2 * (k - K))
    (hpig_g : (r2 - 2 * (k - K)) * minDwG ≤ eWS2)
    (hrem_g : autoLoss + 2 * ((t - 1) - minDwG) ≤ slack)
    (hauto : s + r2 ≤ 3 * r + autoLoss)
    (hr_r2_ub : 2 * (r - r2) + autoLoss + 4 * ((t - 1) - minDwG) ≤ 2 * slack)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (hJoint : 2 * r2 * k + 2 * r2 * (t - 1) + r2 * autoLoss ≤ 2 * eXS2 + 2 * eWS2 + r2 * slack)
    (hNonR2_a : eXS2 + 2 * (r - r2) ≤ eXS)
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + 2)) :
    False := by
  have hs_ge_2r : 2 * r ≤ s := by omega
  have h5 : 5 * minDwG ≤ 2 * (t - 1) :=
    (Nat.mul_le_mul_right minDwG hg5).trans (hpig_g.trans heWS2_2t)
  rcases ht_cases with rfl | rfl | rfl
  · norm_num at h5 heWS2_2t heW_lb heWS_ub hrem_g hr_r2_ub hJoint
    have hminG_le1 : minDwG ≤ 1 := by omega
    by_cases hg9 : 9 ≤ r2 - 2 * (k - K)
    · have hminG0 : minDwG = 0 := by nlinarith only [hpig_g, heWS2_2t, hg9]
      have hk0 : k = K := by omega
      have hrr2 : r = r2 := by omega
      have hs2r : s = 2 * r := by omega
      have hJ : r2 * K ≤ eXS2 + 8 := by
        rw [hk0, show slack = 8 by omega] at hJoint
        have heq : 2 * r2 * K + 2 * r2 * 4 = 2 * (r2 * K) + r2 * 8 := by ring
        omega
      have heXW_lb : 4 * K ≤ eXW + 8 := by rw [hs2r] at heWS_ub; omega
      rw [hrr2] at heX_ub; omega
    · have hr_le12 : r ≤ 12 := by omega
      have hDS0 : 2 * (q + 1) * (r - (k - K)) ≤ r * K + (k - K) := by
        have h1 : 2 * (q + 1) * r ≤ r * K + (k - K) + 2 * (q + 1) * (k - K) := by omega
        have h2 : 2 * (q + 1) * (r - (k - K)) + 2 * (q + 1) * (k - K) = 2 * (q + 1) * r := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      have hd_cases : k = K ∨ k = K + 1 := by omega
      rcases hd_cases with hk0 | hk1
      · rw [hk0, Nat.sub_self, Nat.sub_zero, Nat.add_zero] at hDS0
        nlinarith only [hDS0, hrq, hk0, hr, hr_le12, hK41]
      · have hr_lb : 3 ≤ r := by omega
        have hr_rel : r = (r - 1) + 1 := by omega
        rw [hk1, show K + 1 - K = 1 by omega] at hDS0
        nlinarith only [hDS0, hrq, hk1, hr_lb, hr_le12, hr_rel, hK41]
  · norm_num at h5 heWS2_2t heW_lb heWS_ub hrem_g hr_r2_ub hJoint
    have hminG_le2 : minDwG ≤ 2 := by omega
    by_cases hg6 : 6 ≤ r2 - 2 * (k - K)
    · have hminG1 : minDwG ≤ 1 := by nlinarith only [hpig_g, heWS2_2t, hg6]
      have hk0 : k = K := by omega
      have hrr2 : r = r2 := by omega
      have hs2r : s = 2 * r := by omega
      have hJ : r2 * K ≤ eXS2 + 10 := by
        rw [hk0, show slack = 8 by omega] at hJoint
        have heq : 2 * r2 * K + 2 * r2 * 5 = 2 * (r2 * K) + r2 * 8 + r2 * 2 := by ring
        omega
      have heXW_lb : 5 * K ≤ eXW + 10 := by rw [hs2r] at heWS_ub; omega
      rw [hrr2] at heX_ub; omega
    · have hr_le9 : r ≤ 9 := by omega
      have hDS0 : 2 * (q + 1) * (r - (k - K)) ≤ r * K + (k - K) := by
        have h1 : 2 * (q + 1) * r ≤ r * K + (k - K) + 2 * (q + 1) * (k - K) := by omega
        have h2 : 2 * (q + 1) * (r - (k - K)) + 2 * (q + 1) * (k - K) = 2 * (q + 1) * r := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      have hd_cases : k = K ∨ k = K + 1 := by omega
      rcases hd_cases with hk0 | hk1
      · rw [hk0, Nat.sub_self, Nat.sub_zero, Nat.add_zero] at hDS0
        nlinarith only [hDS0, hrq, hk0, hr, hr_le9, hK41]
      · have hr_lb : 3 ≤ r := by omega
        have hr_rel : r = (r - 1) + 1 := by omega
        rw [hk1, show K + 1 - K = 1 by omega] at hDS0
        nlinarith only [hDS0, hrq, hk1, hr_lb, hr_le9, hr_rel, hK41]
  · norm_num at h5 heWS2_2t heW_lb heWS_ub hrem_g hr_r2_ub hJoint
    have hminG_le2 : minDwG ≤ 2 := by omega
    have hk0 : k = K := by omega
    have hrr2 : r = r2 := by omega
    have hs2r : s = 2 * r := by omega
    have hJ : r2 * K ≤ eXS2 + 12 := by
      rw [hk0, show slack = 8 by omega] at hJoint
      have heq : 2 * r2 * K + 2 * r2 * 6 = 2 * (r2 * K) + r2 * 8 + r2 * 4 := by ring
      omega
    have heXW_lb : 6 * K ≤ eXW + 12 := by rw [hs2r] at heWS_ub; omega
    rw [hrr2] at heX_ub; omega

/-- Pure arithmetic kill for `c = 4` (`|V| = 3 * K + 4`, ALL `K ≥ 41`) given `r_2 > 2 * d`. -/
private lemma c4_large_grt_arith
    (K k q r s t r2 eXS eXS2 eXW eWS eWS2 eWS2B b wTerm slack autoLoss minDw minDwG mB : ℕ)
    (hK41 : 41 ≤ K) (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k) (ht : 2 ≤ t)
    (hr2_gt_2d : 2 * (k - K) < r2) (hr2_le_r : r2 ≤ r)
    (hn : k + q + s + t = 3 * K + 4)
    (hs_lb : 3 * r ≤ s + r2)
    (hb : (t = 2 ∧ b = 0 ∧ wTerm = 0 ∧ slack + 2 * (k - K) = 6 ∧ eWS2 = 0) ∨
          (3 ≤ t ∧ b = 2 ∧ wTerm = t - 1 ∧ slack + 2 * (k - K) = 8 ∧ eWS2 ≤ 2 * (t - 1) ∧ eWS2 ≤ r2 * (t - 1)))
    (hslack_ge : autoLoss + 2 * (wTerm - minDw) ≤ slack)
    (hpig : r2 * minDw ≤ eWS2)
    (hpig_g : (r2 - 2 * (k - K)) * minDwG ≤ eWS2)
    (hminDw_le : minDw ≤ wTerm) (hminDwG_le : minDwG ≤ wTerm)
    (hrem_g : autoLoss + 2 * (wTerm - minDwG) ≤ slack)
    (hauto : s + r2 ≤ 3 * r + autoLoss)
    (hauto_even : Even autoLoss)
    (hr_r2_ub : 2 * (r - r2) + autoLoss + 4 * (wTerm - minDwG) ≤ 2 * slack)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (hJoint : 2 * r2 * k + 2 * r2 * wTerm + r2 * autoLoss ≤ 2 * eXS2 + 2 * eWS2 + r2 * slack)
    (hNonR2_a : eXS2 + 2 * (r - r2) ≤ eXS)
    (hNonR2_b : eXS2 + 2 * (q + 1) * (r - r2) ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + b))
    (heWS2B_1 : eWS2B ≤ eWS2)
    (hmB_lb : r2 ≤ mB + 2 * (k - K) + 2 * ((t - 1) * k - eXW))
    (hGRT : (t - 1) * (2 * mB * wTerm + mB * autoLoss) + 2 * mB * mB ≤
      2 * (t - 1) * eWS2B + (t - 1) * mB * (slack + 2)) :
    False := by
  have hs_ge_2r : 2 * r ≤ s := by omega
  by_cases hg4 : r2 - 2 * (k - K) ≤ 4
  · by_cases hd4 : k - K = 4
    · rcases hb with ⟨_, _, _, hsl, _⟩ | ⟨ht3, _, hwt, hsl, heWS2_2t, _⟩
      · omega
      · have hmin_eq : minDw = t - 1 := by omega
        have ht1 : 2 ≤ t - 1 := by omega
        have hr2_ge9 : 9 ≤ r2 := by omega
        rw [hmin_eq] at hpig
        nlinarith only [hpig, heWS2_2t, ht1, hr2_ge9]
    · have hr_ub : r ≤ 12 := by rcases hb with ⟨_, _, _, hsl, _⟩ | ⟨_, _, _, hsl, _, _⟩ <;> omega
      have hDS0 : 2 * (q + 1) * (r - (k - K)) ≤ r * K + (k - K) := by
        have h1 : 2 * (q + 1) * r ≤ r * K + (k - K) + 2 * (q + 1) * (k - K) := by omega
        have h2 : 2 * (q + 1) * (r - (k - K)) + 2 * (q + 1) * (k - K) = 2 * (q + 1) * r := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      have hd_cases : k = K ∨ k = K + 1 ∨ k = K + 2 ∨ k = K + 3 := by
        rcases hb with ⟨_, _, _, hsl, _⟩ | ⟨_, _, _, hsl, _, _⟩ <;> omega
      rcases hd_cases with hk0 | hk1 | hk2 | hk3
      · rw [hk0, Nat.sub_self, Nat.sub_zero, Nat.add_zero] at hDS0
        nlinarith only [hDS0, hrq, hk0, hr, hr_ub, hK41]
      · have hr_lb : 3 ≤ r := by omega
        have hr_rel : r = (r - 1) + 1 := by omega
        rw [hk1, show K + 1 - K = 1 by omega] at hDS0
        nlinarith only [hDS0, hrq, hk1, hr_lb, hr_ub, hr_rel, hK41]
      · have hr_lb : 5 ≤ r := by omega
        have hr_rel : r = (r - 2) + 2 := by omega
        rw [hk2, show K + 2 - K = 2 by omega] at hDS0
        nlinarith only [hDS0, hrq, hk2, hr_lb, hr_ub, hr_rel, hK41]
      · have hr_lb : 7 ≤ r := by omega
        have hr_rel : r = (r - 3) + 3 := by omega
        rw [hk3, show K + 3 - K = 3 by omega] at hDS0
        nlinarith only [hDS0, hrq, hk3, hr_lb, hr_ub, hr_rel, hK41]
  · have hg5 : 5 ≤ r2 - 2 * (k - K) := by omega
    have hmissW : (t - 1) * k - eXW ≤ (t - 1) * (k - K) + (t - 1) * (s - 2 * r + b) := by
      have h1 : (t - 1) * k = (t - 1) * K + (t - 1) * (k - K) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hKk]
      omega
    rcases hb with ⟨ht2, hb0, hw0, hsl, heWS2_0⟩ | ⟨ht3, hb2, hwt, hsl, heWS2_2t, _⟩
    · have hmB_ub : 2 * mB + autoLoss ≤ slack + 2 := by
        have he0 : eWS2B = 0 := by omega
        rw [ht2, hw0, he0] at hGRT
        norm_num at hGRT
        by_cases hm0 : mB = 0
        · subst hm0; omega
        · have hm1 : 1 ≤ mB := by omega
          nlinarith only [hGRT, hm1]
      rw [ht2, hb0] at hmissW; rw [ht2] at hmB_lb
      norm_num at hmissW hmB_lb; omega
    · have h5 : 5 * minDwG ≤ 2 * (t - 1) :=
        (Nat.mul_le_mul_right minDwG hg5).trans (hpig_g.trans heWS2_2t)
      have ht_cases : t = 3 ∨ t = 4 ∨ (t = 5 ∨ t = 6 ∨ t = 7) := by omega
      rcases ht_cases with rfl | rfl | ht567
      · norm_num at hwt heWS2_2t heW_lb heWS_ub hmB_lb hGRT
        rw [hwt] at hrem_g hr_r2_ub hJoint hGRT; rw [hb2] at heWS_ub
        exact c4_large_t3_arith K k q r s r2 eXS eXS2 eXW eWS eWS2 eWS2B slack autoLoss minDwG mB
          hK41 hKk hrq hr2_le_r hn hs_lb hsl heWS2_2t hg5 hpig_g hrem_g hauto hauto_even hr_r2_ub
          heX_ub hJoint hNonR2_a hNonR2_b heW_lb heWS_ub heWS2B_1 hmB_lb hGRT
      · norm_num at hwt heWS2_2t heW_lb heWS_ub hmB_lb hGRT
        rw [hwt] at hrem_g hr_r2_ub hJoint hGRT; rw [hb2] at heWS_ub
        exact c4_large_t4_arith K k q r s r2 eXS eXS2 eXW eWS eWS2 eWS2B slack autoLoss minDwG mB
          hK41 hKk hr hrq hr2_le_r hn hs_lb hsl heWS2_2t hg5 hpig_g hrem_g hauto hauto_even hr_r2_ub
          heX_ub hDS hJoint hNonR2_a heW_lb heWS_ub heWS2B_1 hmB_lb hGRT
      · rw [hwt] at hrem_g hr_r2_ub hJoint; rw [hb2] at heWS_ub
        exact c4_large_t567_arith K k q r s t r2 eXS eXS2 eXW eWS eWS2 slack autoLoss minDwG
          hK41 hKk hr hrq ht567 hr2_le_r hn hs_lb hsl heWS2_2t hg5 hpig_g hrem_g hauto hr_r2_ub
          heX_ub hDS hJoint hNonR2_a heW_lb heWS_ub

/- ### 5. Bridge between Segment Partition, Double-Insertion, and Gallai-Roy-Turan -/

omit [Fintype V] in
private lemma seg_isCycleEdges
    (C : List V) (hC : IsSimpleCycle G C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (i : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) :
    IsCycleEdge C (C[i.val]'i.isLt) (segL C i) ∧
    IsCycleEdge C (segR C X i) (C[(nextX C X i).val]'(nextX C X i).isLt) ∧
    (segLen C X i = 2 → IsCycleEdge C (segL C i) (segR C X i)) := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  have h2a : 2 ≤ arcLen C X i := two_le_arcLen hXsub hX2 hW1b i hiX
  refine ⟨⟨i, rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨⟨(i.val + segLen C X i) % C.length, Nat.mod_lt _ hc0⟩, rfl, ?_⟩
    dsimp only [nextX]
    congr 1
    rw [Nat.mod_add_mod]
    have hadd : segLen C X i + 1 = arcLen C X i := by unfold segLen; omega
    rw [Nat.add_assoc, hadd]
  · intro hlen2
    refine ⟨⟨(i.val + 1) % C.length, Nat.mod_lt _ hc0⟩, rfl, ?_⟩
    dsimp only [segR]
    congr 1
    rw [Nat.mod_add_mod, hlen2]

omit [Fintype V] in
private lemma seg_disjoint_of_ne
    (C : List V) (hC : IsSimpleCycle G C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (i1 i2 : Fin C.length) (hi1X : C[i1.val]'i1.isLt ∈ X) (hi2X : C[i2.val]'i2.isLt ∈ X)
    (h1 : 2 ≤ segLen C X i1) (h2 : 2 ≤ segLen C X i2) (hne : i1 ≠ i2) :
    segL C i1 ≠ segL C i2 ∧ segL C i1 ≠ segR C X i2 ∧
    segR C X i1 ≠ segL C i2 ∧ segR C X i1 ≠ segR C X i2 ∧
    C[i1.val]'i1.isLt ≠ segL C i2 ∧ C[i1.val]'i1.isLt ≠ segR C X i2 ∧
    C[(nextX C X i1).val]'(nextX C X i1).isLt ≠ segL C i2 ∧
    C[(nextX C X i1).val]'(nextX C X i1).isLt ≠ segR C X i2 := by
  have hd_arc := openArc_disjoint_openArc hC.2.1 hXsub hX2 hi1X hi2X hne
  have hd_X := openArc_disjoint_X hXsub hX2 i2
  have hL1 : segL C i1 ∈ openArc C X i1 :=
    mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hR1 : segR C X i1 ∈ openArc C X i1 :=
    mem_image.mpr ⟨segLen C X i1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hL2 : segL C i2 ∈ openArc C X i2 :=
    mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hR2 : segR C X i2 ∈ openArc C X i2 :=
    mem_image.mpr ⟨segLen C X i2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hnx1X : C[(nextX C X i1).val]'(nextX C X i1).isLt ∈ X := (arcLen_spec hXsub hX2 i1).2.2.1
  exact ⟨
    fun e => Finset.disjoint_left.mp hd_arc hL1 (e ▸ hL2),
    fun e => Finset.disjoint_left.mp hd_arc hL1 (e ▸ hR2),
    fun e => Finset.disjoint_left.mp hd_arc hR1 (e ▸ hL2),
    fun e => Finset.disjoint_left.mp hd_arc hR1 (e ▸ hR2),
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hL2) hi1X,
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hR2) hi1X,
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hL2) hnx1X,
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hR2) hnx1X⟩

private lemma t2_double_insertion_no_cross
    (C : List V) (hC : IsSimpleCycle G C)
    (w w2 : V) (hw : w ∉ C) (hw2 : w2 ∉ C) (hw_ne : w2 ≠ w)
    (hcard : C.length + 2 = Fintype.card V) (hC4 : 4 ≤ C.length)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (i j : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) (hjX : C[j.val]'j.isLt ∈ X)
    (hi_len : segLen C X i = 2) (hj_len : 2 ≤ segLen C X j) (hij : i ≠ j)
    (hw_i1 : G.Adj w (C[i.val]'i.isLt))
    (hw_i2 : G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt)) :
    (G.Adj w2 (C[(nextX C X j).val]'(nextX C X j).isLt) → ¬ G.Adj (segL C i) (segR C X j)) ∧
    (G.Adj w2 (C[j.val]'j.isLt) → ¬ G.Adj (segR C X i) (segL C j)) := by
  let r : SegReplace V :=
    { x1 := C[i.val]'i.isLt, a := segL C i, b := segR C X i,
      x2 := C[(nextX C X i).val]'(nextX C X i).isLt, w := w }
  obtain ⟨he1, he3, he2_imp⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i hiX
  have he2 := he2_imp hi_len
  obtain ⟨hej1, hej3, _⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b j hjX
  have hdisj := seg_disjoint_of_ne C hC X hXsub hX2 j i hjX hiX hj_len (by omega) hij.symm
  refine ⟨fun hw2_j hcross => hnoHam ?_, fun hw2_j hcross => hnoHam ?_⟩
  · exact general_t_insertion_hamiltonian C hC [r] (by simp) w2 hw2
      (fun r' hr' => by simp only [List.mem_singleton] at hr'; subst hr'; exact hw_ne)
      (by simp; omega) (by simp; omega) (by simp)
      (fun r' hr' => by simp only [List.mem_singleton] at hr'; subst hr'; exact hw)
      (fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact ⟨he1, he2, he3, hw_i1.symm, hw_i2⟩)
      (fun r1 h1 r2 h2 hne => by
        simp only [List.mem_singleton] at h1 h2; exact (hne (h1.trans h2.symm)).elim)
      (List.nodup_singleton r)
      (segR C X j) (C[(nextX C X j).val]'(nextX C X j).isLt) hej3
      (fun r' hr' => by
        simp only [List.mem_singleton] at hr'; subst hr'
        exact ⟨hdisj.2.2.1, hdisj.2.2.2.1, hdisj.2.2.2.2.2.2.1, hdisj.2.2.2.2.2.2.2⟩)
      hw2_j.symm (List.isChain_singleton r) (by simpa [r] using hcross)
  · exact t2_double_insertion_rev_hamiltonian C hC r w2 hcard hC4 hw hw2 hw_ne
      he1 he2 he3 hw_i1.symm hw_i2
      (C[j.val]'j.isLt) (segL C j) hej1
      hdisj.2.2.2.2.1 hdisj.2.2.2.2.2.1 hdisj.1 hdisj.2.1 hcross hw2_j.symm

private lemma t2_no_w2_seg_ends [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (w w2 : V) (hw2 : w2 ∉ C) (hw_ne : w2 ≠ w)
    (hcard : C.length + 2 = Fintype.card V)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hHop : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ X →
      (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ Y →
        ∃ (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj),
          P.length = C.length + 1 ∧
          P.head hP.1 = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∧
          ∀ z ∈ P, z = w ∨ z ∈ C) ∧
      (C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ Y →
        ∃ (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj),
          P.length = C.length + 1 ∧
          P.head hP.1 = C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∧
          ∀ z ∈ P, z = w ∨ z ∈ C))
    (i : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) (hi2 : 2 ≤ segLen C X i) :
    ¬ G.Adj w2 (segL C i) ∧ ¬ G.Adj w2 (segR C X i) := by
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  have hiS : i ∈ ((univ : Finset (Fin C.length)).filter (fun j => C[j.val]'j.isLt ∈ X)).filter
      (fun j => 2 ≤ segLen C X j) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i, hiX⟩, hi2⟩
  have hL_inS : segL C i ∈ C.toFinset \ (X ∪ Y) := hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hiS, (hends i hiS).1⟩
  have hR_inS : segR C X i ∈ C.toFinset \ (X ∪ Y) := hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hiS, (hends i hiS).2.1⟩
  have hL_notY : segL C i ∉ Y := fun h => (mem_sdiff.mp hL_inS).2 (mem_union_right X h)
  have hR_notY : segR C X i ∉ Y := fun h => (mem_sdiff.mp hR_inS).2 (mem_union_right X h)
  have hkill : ∀ u : V, G.Adj w2 u →
      (∃ (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj),
        P.length = C.length + 1 ∧ P.head hP.1 = u ∧ ∀ z ∈ P, z = w ∨ z ∈ C) → False := by
    intro u hadj ⟨P, hP, hPlen, hPhd, hPmem⟩
    have hw2_notP : w2 ∉ P := fun h => (hPmem w2 h).elim hw_ne hw2
    have hch : (w2 :: P).IsChain G.Adj := List.isChain_cons.mpr ⟨fun x hx => by
      have hx' : x = P.head hP.1 := by
        rw [List.head?_eq_some_head hP.1] at hx; exact (Option.some.inj hx).symm
      rw [hx', hPhd]; exact hadj, hP.2.2⟩
    exact hnoHam (hamiltonian_of_list_chain (w2 :: P)
      ⟨List.cons_ne_nil w2 P, List.nodup_cons.mpr ⟨hw2_notP, hP.2.1⟩, hch⟩ (by simp [hPlen, hcard]))
  refine ⟨fun hadj => hkill (segL C i) hadj ((hHop i hiX).1 hL_notY), fun hadj => ?_⟩
  have hnxX : C[(nextX C X i).val]'(nextX C X i).isLt ∈ X := (arcLen_spec hXsub hX2 i).2.2.1
  have hR_eq : segR C X i =
      C[((nextX C X i).val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) := by
    dsimp only [segR, nextX]
    congr 1
    have h2a : 2 ≤ arcLen C X i := two_le_arcLen hXsub hX2 hW1b i hiX
    have hlt : arcLen C X i < C.length := (arcLen_spec hXsub hX2 i).2.1
    have hprev := cycPrev_cycNext (c := C.length) (i := (i.val + segLen C X i) % C.length)
      (by have := hC.1; omega) (Nat.mod_lt _ (by have := hC.1; omega))
    unfold cycPrev cycNext at hprev
    have hadd : segLen C X i + 1 = arcLen C X i := by unfold segLen; omega
    have hmod : ((i.val + segLen C X i) % C.length + 1) % C.length = (i.val + arcLen C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
    rw [hmod] at hprev
    exact hprev.symm
  rw [hR_eq] at hR_notY hadj
  exact hkill _ hadj ((hHop (nextX C X i) hnxX).2 hR_notY)

/-- General `t`-Insertion + Gallai-Hasse-Roy-Vitaver + Turan bound on the fully-dominated
subset `B ⊆ R_2`. -/
private lemma general_t_insertion_grt_bound [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (w : V) (hw : w ∉ C)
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
    (c wTerm slack : ℕ)
    (hcard_c : Fintype.card V = 3 * vertexConnectivity G + c)
    (ht2 : 2 ≤ (univ \ C.toFinset).card)
    (hws : ((univ \ C.toFinset).card = 2 ∧ wTerm = 0 ∧ slack + 2 * (X.card - vertexConnectivity G) = 2 * c - 2) ∨
           (3 ≤ (univ \ C.toFinset).card ∧ wTerm = (univ \ C.toFinset).card - 1 ∧
             slack + 2 * (X.card - vertexConnectivity G) = 2 * c))
    (ht2_eWS2 : (univ \ C.toFinset).card = 2 →
      ∀ i ∈ ((univ : Finset (Fin C.length)).filter (fun j => C[j.val]'j.isLt ∈ X)).filter
        (fun j => 2 ≤ segLen C X j) |>.filter (fun j => segLen C X j = 2),
      (G.neighborFinset (segL C i) ∩ ((univ \ C.toFinset).erase w)).card +
      (G.neighborFinset (segR C X i) ∩ ((univ \ C.toFinset).erase w)).card = 0) :
    let K := vertexConnectivity G
    let W := univ \ C.toFinset
    let W' := W.erase w
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let R2 := IX_S.filter (fun i => segLen C X i = 2)
    let B := R2.filter (fun i => ∀ u ∈ W,
      G.Adj u (C[i.val]'i.isLt) ∧ G.Adj u (C[(nextX C X i).val]'(nextX C X i).isLt))
    let eXW := ∑ u ∈ W', (G.neighborFinset u ∩ X).card
    let eWS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)
    let eWS2B := ∑ i ∈ B, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)
    let autoLoss := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
    eWS2B ≤ eWS2 ∧
    R2.card ≤ B.card + 2 * (X.card - K) + 2 * ((W.card - 1) * X.card - eXW) ∧
    (W.card - 1) * (2 * B.card * wTerm + B.card * autoLoss) + 2 * B.card * B.card ≤
      2 * (W.card - 1) * eWS2B + (W.card - 1) * B.card * (slack + 2) := by
  classical
  let K := vertexConnectivity G
  let W := univ \ C.toFinset
  let W' := W.erase w
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let R2 := IX_S.filter (fun i => segLen C X i = 2)
  let B := R2.filter (fun i => ∀ u ∈ W,
    G.Adj u (C[i.val]'i.isLt) ∧ G.Adj u (C[(nextX C X i).val]'(nextX C X i).isLt))
  let eXW := ∑ u ∈ W', (G.neighborFinset u ∩ X).card
  let eWS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)
  let eWS2B := ∑ i ∈ B, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)
  let autoLoss := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
  change 2 ≤ W.card at ht2
  change (W.card = 2 ∧ wTerm = 0 ∧ slack + 2 * (X.card - K) = 2 * c - 2) ∨
    (3 ≤ W.card ∧ wTerm = W.card - 1 ∧ slack + 2 * (X.card - K) = 2 * c) at hws
  change W.card = 2 → ∀ i ∈ R2,
    (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card = 0 at ht2_eWS2
  change Fintype.card V = 3 * K + c at hcard_c
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hX2 : 2 ≤ X.card := by omega
  have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simpa [List.mem_toFinset] using hw⟩
  have hW'_card : W'.card = W.card - 1 := card_erase_of_mem hwW
  have hCW_card : C.length + W.card = Fintype.card V := by
    have h1 : C.toFinset.card + W.card = Fintype.card V := by
      have hsub : C.toFinset ⊆ (univ : Finset V) := subset_univ _
      rw [card_sdiff_of_subset hsub, card_univ]
      have := card_le_univ C.toFinset
      omega
    rwa [List.toFinset_card_of_nodup hC.2.1] at h1
  have heWS2B_le : eWS2B ≤ eWS2 := sum_le_sum_of_subset (filter_subset _ _)
  -- 1. Bound `R2.card - B.card` by missing edges from `W` to `X`.
  have hmB_lb : R2.card ≤ B.card + 2 * (X.card - K) + 2 * ((W.card - 1) * X.card - eXW) := by
    have hper_u : ∀ u : V, (R2.filter (fun i => ¬ G.Adj u (C[i.val]'i.isLt) ∨
        ¬ G.Adj u (C[(nextX C X i).val]'(nextX C X i).isLt))).card ≤
        2 * (X.card - (G.neighborFinset u ∩ X).card) := by
      intro u
      let Mu := X \ (G.neighborFinset u ∩ X)
      have hMu_card : Mu.card = X.card - (G.neighborFinset u ∩ X).card :=
        card_sdiff_of_subset inter_subset_right
      let BL := R2.filter (fun i => C[i.val]'i.isLt ∈ Mu)
      let BR := R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ Mu)
      have hsub : R2.filter (fun i => ¬ G.Adj u (C[i.val]'i.isLt) ∨
          ¬ G.Adj u (C[(nextX C X i).val]'(nextX C X i).isLt)) ⊆ BL ∪ BR := by
        intro i hi
        have hiR2 : i ∈ R2 := (mem_filter.mp hi).1
        have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2
        have hnxX : C[(nextX C X i).val]'(nextX C X i).isLt ∈ X := (arcLen_spec hXsub hX2 i).2.2.1
        rcases (mem_filter.mp hi).2 with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr ⟨hiX, by simp [G.mem_neighborFinset, h1]⟩⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr ⟨hnxX, by simp [G.mem_neighborFinset, h2]⟩⟩)
      have hBL : BL.card ≤ Mu.card := by
        have hinj : Set.InjOn (fun i : Fin C.length => C[i.val]'i.isLt) (BL : Set (Fin C.length)) :=
          fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
        rw [← card_image_of_injOn hinj]
        exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
      have hBR : BR.card ≤ Mu.card := by
        have hinj : Set.InjOn (fun i : Fin C.length => C[(nextX C X i).val]'(nextX C X i).isLt)
            (BR : Set (Fin C.length)) := fun a ha b hb h =>
          nextX_injOn hXsub hX2 (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
            (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
            (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
        rw [← card_image_of_injOn hinj]
        exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
      exact (card_le_card hsub).trans ((card_union_le BL BR).trans (by omega))
    have hcov : R2 \ B ⊆ W.biUnion (fun u => R2.filter (fun i =>
        ¬ G.Adj u (C[i.val]'i.isLt) ∨ ¬ G.Adj u (C[(nextX C X i).val]'(nextX C X i).isLt))) := by
      intro i hi
      have hiR2 : i ∈ R2 := (mem_sdiff.mp hi).1
      have hnotB : ¬ ∀ u ∈ W, G.Adj u (C[i.val]'i.isLt) ∧ G.Adj u (C[(nextX C X i).val]'(nextX C X i).isLt) :=
        fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiR2, h⟩)
      push Not at hnotB
      obtain ⟨u, huW, hmiss⟩ := hnotB
      refine mem_biUnion.mpr ⟨u, huW, mem_filter.mpr ⟨hiR2, ?_⟩⟩
      by_cases h1 : G.Adj u (C[i.val]'i.isLt)
      · exact Or.inr (hmiss h1)
      · exact Or.inl h1
    have hcard_diff : (R2 \ B).card ≤ ∑ u ∈ W, 2 * (X.card - (G.neighborFinset u ∩ X).card) :=
      (card_le_card hcov).trans ((card_biUnion_le).trans (sum_le_sum fun u _ => hper_u u))
    have hW_split : ∑ u ∈ W, 2 * (X.card - (G.neighborFinset u ∩ X).card) =
        2 * (X.card - (G.neighborFinset w ∩ X).card) +
        ∑ u ∈ W', 2 * (X.card - (G.neighborFinset u ∩ X).card) :=
      (add_sum_erase W (fun u => 2 * (X.card - (G.neighborFinset u ∩ X).card)) hwW).symm
    have hw_term : X.card - (G.neighborFinset w ∩ X).card ≤ X.card - K := by
      have h1 : G.neighborFinset w ∩ X = G.neighborFinset w :=
        inter_eq_left.mpr (hNsub w (mem_insert_self w Y))
      rw [h1]
      have := connectivity_le_neighbor_card (G := G) w
      omega
    have hW'_sum : ∑ u ∈ W', (X.card - (G.neighborFinset u ∩ X).card) = (W.card - 1) * X.card - eXW := by
      have hadd : (∑ u ∈ W', (X.card - (G.neighborFinset u ∩ X).card)) + eXW = (W.card - 1) * X.card := by
        dsimp only [eXW]
        rw [← sum_add_distrib]
        calc ∑ u ∈ W', (X.card - (G.neighborFinset u ∩ X).card + (G.neighborFinset u ∩ X).card)
            = ∑ _u ∈ W', X.card := sum_congr rfl fun u _ =>
                Nat.sub_add_cancel (card_le_card inter_subset_right)
          _ = W'.card * X.card := by rw [sum_const, smul_eq_mul]
          _ = (W.card - 1) * X.card := by rw [hW'_card]
      omega
    have hBsub : B ⊆ R2 := filter_subset _ _
    have hdiff_eq : (R2 \ B).card = R2.card - B.card := card_sdiff_of_subset hBsub
    have hB_le : B.card ≤ R2.card := card_le_card hBsub
    rw [hdiff_eq, hW_split, ← mul_sum, hW'_sum] at hcard_diff
    omega
  -- 2. Define directed graph `D` on `B` and show NO directed path on `W.card` vertices.
  let D : Fin C.length → Fin C.length → Prop := fun i j => i ≠ j ∧ G.Adj (segL C i) (segR C X j)
  have hirr : ∀ i ∈ B, ¬ D i i := fun i _ h => h.1 rfl
  have hnoPath : ∀ L : List (Fin C.length), L.Nodup → (∀ i ∈ L, i ∈ B) → L.IsChain D → L.length ≤ W.card - 1 := by
    intro L hLnd hLB hLch
    by_contra! hgt
    let L' := L.take W.card
    have hL'len : L'.length = W.card := List.length_take_of_le (by omega)
    have hL'nd : L'.Nodup := hLnd.take
    have hL'B : ∀ i ∈ L', i ∈ B := fun i hi => hLB i (List.mem_of_mem_take hi)
    have hL'ch : L'.IsChain D := hLch.take W.card
    have hL'ne : L' ≠ [] := by intro h; rw [h] at hL'len; simp at hL'len; omega
    let Linit := L'.dropLast
    let iLast := L'.getLast hL'ne
    have hL'eq : L' = Linit ++ [iLast] := (List.dropLast_append_getLast hL'ne).symm
    have hLinit_len : Linit.length = W.card - 1 := by simp [Linit, hL'len]
    have hLinit_ne : Linit ≠ [] := by intro h; rw [h] at hLinit_len; simp at hLinit_len; omega
    let wList := W.toList
    have hwList_len : wList.length = W.card := length_toList W
    have hwList_nd : wList.Nodup := nodup_toList W
    have hwList_ne : wList ≠ [] := by intro h; rw [h] at hwList_len; simp at hwList_len; omega
    let wInit := wList.dropLast
    let wLast := wList.getLast hwList_ne
    have hwList_eq : wList = wInit ++ [wLast] := (List.dropLast_append_getLast hwList_ne).symm
    have hwInit_len : wInit.length = W.card - 1 := by simp [wInit, hwList_len]
    let pairs := Linit.zip wInit
    have hpairs_len : pairs.length = W.card - 1 := by simp [pairs, hLinit_len, hwInit_len]
    let mkR : Fin C.length × V → SegReplace V := fun p =>
      { x1 := C[p.1.val]'p.1.isLt, a := segL C p.1, b := segR C X p.1,
        x2 := C[(nextX C X p.1).val]'(nextX C X p.1).isLt, w := p.2 }
    let rs : List (SegReplace V) := pairs.map mkR
    have hrs_len : rs.length = W.card - 1 := by simp [rs, hpairs_len]
    have hrs_ne : rs ≠ [] := by intro h; rw [h] at hrs_len; simp at hrs_len; omega
    have hpairs_fst : pairs.map Prod.fst = Linit := List.map_fst_zip (by omega)
    have hpairs_snd : pairs.map Prod.snd = wInit := List.map_snd_zip (by omega)
    have hLinit_nd : Linit.Nodup := by
      rw [hL'eq] at hL'nd; exact (List.nodup_append.mp hL'nd).1
    have hwInit_nd : wInit.Nodup := by
      rw [hwList_eq] at hwList_nd; exact (List.nodup_append.mp hwList_nd).1
    have hwLast_notInit : wLast ∉ wInit := by
      rw [hwList_eq] at hwList_nd
      intro hmem
      exact (List.nodup_append.mp hwList_nd).2.2 wLast hmem wLast (List.mem_singleton_self _) rfl
    have hiLast_notInit : iLast ∉ Linit := by
      rw [hL'eq] at hL'nd
      intro hmem
      exact (List.nodup_append.mp hL'nd).2.2 iLast hmem iLast (List.mem_singleton_self _) rfl
    have hWmem_of_wList : ∀ u ∈ wList, u ∈ W := fun u hu => mem_toList.mp hu
    have hwLast_W : wLast ∈ W := hWmem_of_wList wLast (List.getLast_mem hwList_ne)
    have hiLast_B : iLast ∈ B := hL'B iLast (List.getLast_mem hL'ne)
    have hClen_ge : rs.length + 3 ≤ C.length := by
      have hL'sub : L'.toFinset ⊆ R2 := fun i hi =>
        (mem_filter.mp (hL'B i (List.mem_toFinset.mp hi))).1
      have hR2_ge : W.card ≤ R2.card := by
        rw [← hL'len, ← List.toFinset_card_of_nodup hL'nd]; exact card_le_card hL'sub
      obtain ⟨hIX_c, _, _, _, hS_c, _⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
      change IX.card = X.card at hIX_c
      change (C.toFinset \ (X ∪ Y)).card = ∑ i ∈ IX_S, segLen C X i at hS_c
      have hS_ge : 2 * R2.card ≤ (C.toFinset \ (X ∪ Y)).card := by
        rw [hS_c]
        calc 2 * R2.card = ∑ _i ∈ R2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ R2, segLen C X i := sum_le_sum fun i hi => by rw [(mem_filter.mp hi).2]
          _ ≤ ∑ i ∈ IX_S, segLen C X i := sum_le_sum_of_subset (filter_subset _ _)
      have hR2_le_X : R2.card ≤ X.card := by
        rw [← hIX_c]; exact card_le_card ((filter_subset _ _).trans (filter_subset _ _))
      have hX_S_le : X.card + (C.toFinset \ (X ∪ Y)).card ≤ C.length := by
        have hdisj : Disjoint X (C.toFinset \ (X ∪ Y)) := Finset.disjoint_left.mpr fun x hx hS =>
          (mem_sdiff.mp hS).2 (mem_union_left Y hx)
        have hsub : X ∪ (C.toFinset \ (X ∪ Y)) ⊆ C.toFinset := union_subset hXsub sdiff_subset
        have hle := card_le_card hsub
        rw [card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hC.2.1] at hle
        exact hle
      omega
    have hrs_ndW : (rs.map (·.w)).Nodup := by
      have hmap : rs.map (·.w) = wInit := by
        dsimp only [rs, mkR]; rw [List.map_map]; exact hpairs_snd
      rw [hmap]; exact hwInit_nd
    have hrs_nd : rs.Nodup := List.Nodup.of_map (·.w) hrs_ndW
    have hpairs_in : ∀ p ∈ pairs, p.1 ∈ Linit ∧ p.2 ∈ wInit := fun p hp =>
      ⟨hpairs_fst ▸ List.mem_map_of_mem hp, hpairs_snd ▸ List.mem_map_of_mem hp⟩
    have hLinit_B : ∀ i ∈ Linit, i ∈ B := fun i hi =>
      hL'B i (hL'eq.symm ▸ List.mem_append_left [iLast] hi)
    have hwInit_W : ∀ u ∈ wInit, u ∈ W := fun u hu =>
      hWmem_of_wList u (hwList_eq.symm ▸ List.mem_append_left [wLast] hu)
    have hrs_chain : rs.IsChain (fun r1 r2 => G.Adj r1.a r2.b) := by
      have h1 : Linit.IsChain D := by
        rw [hL'eq] at hL'ch
        have : Linit = (Linit ++ [iLast]).take Linit.length := by simp
        rw [this]; exact hL'ch.take Linit.length
      have h2 : pairs.IsChain (fun p1 p2 => D p1.1 p2.1) := by
        rw [← List.isChain_map (f := Prod.fst), hpairs_fst]; exact h1
      dsimp only [rs]
      rw [List.isChain_map]
      exact h2.imp fun p1 p2 hp => hp.2
    have hrs_last : G.Adj (rs.getLast hrs_ne).a (segR C X iLast) := by
      have hpairs_ne : pairs ≠ [] := by intro h; rw [h] at hpairs_len; simp at hpairs_len; omega
      have hgl : (rs.getLast hrs_ne).a = segL C (pairs.getLast hpairs_ne).1 := by
        dsimp only [rs]; rw [List.getLast_map]
      have hfst_gl : (pairs.getLast hpairs_ne).1 = Linit.getLast hLinit_ne := by
        have := List.getLast_map (f := Prod.fst) (l := pairs) (by simp [hpairs_ne])
        simpa [hpairs_fst] using this.symm
      rw [hgl, hfst_gl]
      rw [hL'eq] at hL'ch
      have hrel := List.isChain_append.mp hL'ch
      have hstep := hrel.2.2 (Linit.getLast hLinit_ne) (List.getLast?_eq_some_getLast hLinit_ne)
        iLast rfl
      exact hstep.2
    have hiLast_R2 : iLast ∈ R2 := (mem_filter.mp hiLast_B).1
    have hiLast_X : C[iLast.val]'iLast.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hiLast_R2).1).1).2
    have hiLast_2 : segLen C X iLast = 2 := (mem_filter.mp hiLast_R2).2
    obtain ⟨_, heLast, _⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b iLast hiLast_X
    exact hnoHam (general_t_insertion_hamiltonian C hC rs hrs_ne wLast
      (fun h => (mem_sdiff.mp hwLast_W).2 (List.mem_toFinset.mpr h))
      (fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact fun e => hwLast_notInit (e ▸ (hpairs_in p hp).2))
      (by omega) hClen_ge hrs_ndW
      (fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact fun h => (mem_sdiff.mp (hwInit_W p.2 (hpairs_in p hp).2)).2 (List.mem_toFinset.mpr h))
      (fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        have hpB := hLinit_B p.1 (hpairs_in p hp).1
        have hpR2 := (mem_filter.mp hpB).1
        have hpX : C[p.1.val]'p.1.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hpR2).1).1).2
        have hp2 : segLen C X p.1 = 2 := (mem_filter.mp hpR2).2
        obtain ⟨he1, he3, he2_imp⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b p.1 hpX
        have hadj := (mem_filter.mp hpB).2 p.2 (hwInit_W p.2 (hpairs_in p hp).2)
        exact ⟨he1, he2_imp hp2, he3, hadj.1.symm, hadj.2⟩)
      (fun r1 hr1 r2 hr2 hne => by
        obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hr1
        obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp hr2
        have hp12_ne : p1.1 ≠ p2.1 := by
          intro heq
          have hp_eq : p1 = p2 := by
            have hidx : ∀ (l : List (Fin C.length × V)), (l.map Prod.fst).Nodup →
                ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
              intro l hlnd a ha b hb hab
              obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
              obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
              have hfin : ia = ib := by
                have hinj := List.nodup_iff_injective_getElem.mp hlnd
                exact Fin.mk.inj (@hinj ⟨ia, by simp [hia]⟩ ⟨ib, by simp [hib]⟩ (by simpa using hab))
              subst hfin; rfl
            exact hidx pairs (hpairs_fst ▸ hLinit_nd) p1 hp1 p2 hp2 heq
          exact hne (congrArg mkR hp_eq)
        have hp1R2 := (mem_filter.mp (hLinit_B p1.1 (hpairs_in p1 hp1).1)).1
        have hp2R2 := (mem_filter.mp (hLinit_B p2.1 (hpairs_in p2 hp2).1)).1
        exact seg_disjoint_of_ne C hC X hXsub hX2 p1.1 p2.1
          (mem_filter.mp (mem_filter.mp (mem_filter.mp hp1R2).1).1).2
          (mem_filter.mp (mem_filter.mp (mem_filter.mp hp2R2).1).1).2
          (by rw [(mem_filter.mp hp1R2).2]) (by rw [(mem_filter.mp hp2R2).2]) hp12_ne)
      hrs_nd (segR C X iLast) (C[(nextX C X iLast).val]'(nextX C X iLast).isLt) heLast
      (fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        have hp_ne : iLast ≠ p.1 := fun e => hiLast_notInit (e ▸ (hpairs_in p hp).1)
        have hpR2 := (mem_filter.mp (hLinit_B p.1 (hpairs_in p hp).1)).1
        have hd := seg_disjoint_of_ne C hC X hXsub hX2 iLast p.1 hiLast_X
          (mem_filter.mp (mem_filter.mp (mem_filter.mp hpR2).1).1).2
          (by rw [hiLast_2]) (by rw [(mem_filter.mp hpR2).2]) hp_ne
        exact ⟨hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2⟩)
      ((mem_filter.mp hiLast_B).2 wLast hwLast_W).2.symm hrs_chain hrs_last)
  -- 3. Apply Gallai-Hasse-Roy-Vitaver + Turan on `B` with `c = W.card - 1`.
  obtain ⟨f, hf⟩ := gallai_roy_coloring B D hirr (W.card - 1) (by omega) hnoPath
  let NonEdges := (B ×ˢ B).filter (fun p => p.1 ≠ p.2 ∧ ¬ D p.1 p.2 ∧ ¬ D p.2 p.1)
  have hturan : B.card * B.card ≤ (W.card - 1) * NonEdges.card + (W.card - 1) * B.card :=
    turan_nonedge_count B D (W.card - 1) f hf
  -- 4. Sum `size2_seg_balance` over `i ∈ B` and compare with `2 * NonEdges.card`.
  have hsegR_eq_prev : ∀ i ∈ IX_S, segR C X i =
      C[cycPrev C.length (nextX C X i).val]'(cycPrev_lt (by have := hC.1; omega)) := by
    intro i hi
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi).1).2
    have h2a : 2 ≤ arcLen C X i := two_le_arcLen hXsub hX2 hW1b i hiX
    dsimp only [segR, nextX]
    congr 1
    have hprev := cycPrev_cycNext (c := C.length) (i := (i.val + segLen C X i) % C.length)
      (by have := hC.1; omega) (Nat.mod_lt _ (by have := hC.1; omega))
    unfold cycNext at hprev
    have hadd : segLen C X i + 1 = arcLen C X i := by unfold segLen; omega
    have hmod : ((i.val + segLen C X i) % C.length + 1) % C.length = (i.val + arcLen C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
    rw [hmod] at hprev; exact hprev.symm
  have hnonedge_zero : ∀ p ∈ NonEdges,
      (G.neighborFinset (segL C p.1) ∩ openArc C X p.2).card +
      (G.neighborFinset (segR C X p.1) ∩ openArc C X p.2).card = 0 := by
    intro p hp
    obtain ⟨hpBB, hne, hnd1, hnd2⟩ := mem_filter.mp hp
    have hiR2 : p.1 ∈ R2 := (mem_filter.mp (mem_product.mp hpBB).1).1
    have hjR2 : p.2 ∈ R2 := (mem_filter.mp (mem_product.mp hpBB).2).1
    have hiS : p.1 ∈ IX_S := (mem_filter.mp hiR2).1
    have hjS : p.2 ∈ IX_S := (mem_filter.mp hjR2).1
    have hiX : C[p.1.val]'p.1.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
    have hjX : C[p.2.val]'p.2.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    have hj2 : segLen C X p.2 = 2 := (mem_filter.mp hjR2).2
    have harc_eq : openArc C X p.2 = {segL C p.2, segR C X p.2} := by
      ext z; simp only [openArc, hj2, mem_image, Finset.mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        have hs : s = 1 ∨ s = 2 := by omega
        rcases hs with rfl | rfl
        · left; rfl
        · right; simp [segR, hj2]
      · rintro (rfl | rfl)
        · exact ⟨1, ⟨by omega, by omega⟩, rfl⟩
        · exact ⟨2, ⟨by omega, by omega⟩, by simp [segR, hj2]⟩
    have hno_aa : ¬ G.Adj (segL C p.1) (segL C p.2) := hW2a p.1 p.2 hne hiX hjX
    have hno_bb : ¬ G.Adj (segR C X p.1) (segR C X p.2) := by
      rw [hsegR_eq_prev p.1 hiS, hsegR_eq_prev p.2 hjS]
      have hnx_ne : nextX C X p.1 ≠ nextX C X p.2 := fun e =>
        hne (nextX_injOn hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e)
      exact hW2b (nextX C X p.1) (nextX C X p.2) hnx_ne
        (arcLen_spec hXsub hX2 p.1).2.2.1 (arcLen_spec hXsub hX2 p.2).2.2.1
    have hno_ab : ¬ G.Adj (segL C p.1) (segR C X p.2) := fun h => hnd1 ⟨hne, h⟩
    have hno_ba : ¬ G.Adj (segR C X p.1) (segL C p.2) := fun h => hnd2 ⟨hne.symm, h.symm⟩
    rw [harc_eq]
    have h1 : G.neighborFinset (segL C p.1) ∩ {segL C p.2, segR C X p.2} = ∅ := by
      ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hadj, rfl | rfl⟩ <;> [exact hno_aa hadj; exact hno_ab hadj]
    have h2 : G.neighborFinset (segR C X p.1) ∩ {segL C p.2, segR C X p.2} = ∅ := by
      ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hadj, rfl | rfl⟩ <;> [exact hno_ba hadj; exact hno_bb hadj]
    rw [h1, h2]; simp
  let SlossB : Fin C.length → ℕ := fun i =>
    ∑ j ∈ B.erase i, ((segLen C X j + segLen C X j % 2) -
      2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
           (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
  have hNE_le_Sloss : 2 * NonEdges.card ≤ ∑ i ∈ B, SlossB i := by
    have hfib : NonEdges.card = ∑ i ∈ B, (B.filter (fun j => i ≠ j ∧ ¬ D i j ∧ ¬ D j i)).card := by
      have hbi : NonEdges = B.biUnion (fun i =>
          (B.filter (fun j => i ≠ j ∧ ¬ D i j ∧ ¬ D j i)).image (fun j => (i, j))) := by
        ext ⟨i, j⟩
        simp only [NonEdges, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, hj⟩, h⟩; exact ⟨i, hi, j, ⟨hj, h⟩, rfl, rfl⟩
        · rintro ⟨i', hi', j', ⟨hj', h⟩, rfl, rfl⟩; exact ⟨⟨hi', hj'⟩, h⟩
      have hdisj : (B : Set (Fin C.length)).PairwiseDisjoint (fun i =>
          (B.filter (fun j => i ≠ j ∧ ¬ D i j ∧ ¬ D j i)).image (fun j => (i, j))) := by
        intro i1 _ i2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
      rw [hbi, card_biUnion hdisj]
      refine sum_congr rfl fun i _ => card_image_of_injOn fun a _ b _ h => congrArg Prod.snd h
    rw [hfib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    let Bi := B.filter (fun j => i ≠ j ∧ ¬ D i j ∧ ¬ D j i)
    have hBi_sub : Bi ⊆ B.erase i := fun j hj => by
      have hm := mem_filter.mp hj; exact mem_erase.mpr ⟨hm.2.1.symm, hm.1⟩
    calc 2 * Bi.card = ∑ _j ∈ Bi, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Bi, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
          refine sum_le_sum fun j hj => ?_
          have hm := mem_filter.mp hj
          have hj2 : segLen C X j = 2 := (mem_filter.mp (mem_filter.mp hm.1).1).2
          have h0 := hnonedge_zero (i, j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi, hm.1⟩, hm.2⟩)
          dsimp only at h0; rw [h0, hj2]
      _ ≤ SlossB i := sum_le_sum_of_subset hBi_sub
  have hper_B : ∀ i ∈ B, 2 * wTerm + autoLoss + SlossB i ≤
      2 * ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) + slack := by
    intro i hi
    have hiR2 : i ∈ R2 := (mem_filter.mp hi).1
    have hiS : i ∈ IX_S := (mem_filter.mp hiR2).1
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
    have hi2 : segLen C X i = 2 := (mem_filter.mp hiR2).2
    obtain ⟨_, hXub, _, hseg_ub, h4K, htot⟩ :=
      size2_seg_balance hK5 htri C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3 i hiX hi2
    change 4 * K ≤ 2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
      2 * ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) + 4 +
      ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card) at h4K
    change 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) =
      2 * (Fintype.card V - X.card) at htot
    change ∀ j ∈ IX_S.erase i, _ at hseg_ub
    have hauto_erase : ∑ j ∈ IX_S.erase i, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) = autoLoss := by
      have h := add_sum_erase IX_S (fun j => (2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) hiS
      have h0 : (2 * segLen C X i - 2) - (segLen C X i + segLen C X i % 2) = 0 := by rw [hi2]
      rw [h0, zero_add] at h; exact h
    have hsplit1 : ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) =
        autoLoss + ∑ j ∈ IX_S.erase i, (segLen C X j + segLen C X j % 2) := by
      rw [← hauto_erase, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have h2 : 2 ≤ segLen C X j := (mem_filter.mp (mem_erase.mp hj).2).2
      omega
    have hsplit2 : SlossB i +
        ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
        ∑ j ∈ IX_S.erase i, (segLen C X j + segLen C X j % 2) := by
      have hB_sub_S : B.erase i ⊆ IX_S.erase i := Finset.erase_subset_erase i
        ((filter_subset _ _).trans (filter_subset _ _))
      have h1 : SlossB i ≤ ∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := sum_le_sum_of_subset hB_sub_S
      have h2 : (∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
          ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
          ∑ j ∈ IX_S.erase i, (segLen C X j + segLen C X j % 2) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j hj => Nat.sub_add_cancel (hseg_ub j hj).1
      omega
    have hXleV : X.card ≤ Fintype.card V := by
      rw [← card_univ]; exact card_le_univ X
    rcases hws with ⟨hW2, hwt0, hsl⟩ | ⟨hW3', hwt, hsl⟩
    · have hdw0 := ht2_eWS2 hW2 i hiR2
      have hW'1 : W'.card = 1 := by omega
      omega
    · omega
  have hsum_B : 2 * B.card * wTerm + B.card * autoLoss + ∑ i ∈ B, SlossB i ≤
      2 * eWS2B + B.card * slack := by
    have h1 := sum_le_sum hper_B
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const, sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_sum] at h1
    dsimp only [eWS2B]
    have hmul : B.card * (2 * wTerm) = 2 * B.card * wTerm := by ring
    linarith only [h1, hmul]
  have hcomb : 2 * B.card * wTerm + B.card * autoLoss + 2 * NonEdges.card ≤ 2 * eWS2B + B.card * slack := by
    omega
  have hmul1 : (W.card - 1) * (2 * B.card * wTerm + B.card * autoLoss + 2 * NonEdges.card) ≤
      (W.card - 1) * (2 * eWS2B + B.card * slack) := Nat.mul_le_mul_left (W.card - 1) hcomb
  have hgrt : (W.card - 1) * (2 * B.card * wTerm + B.card * autoLoss) + 2 * B.card * B.card ≤
      2 * (W.card - 1) * eWS2B + (W.card - 1) * B.card * (slack + 2) := by
    have h2t : 2 * (B.card * B.card) ≤ 2 * ((W.card - 1) * NonEdges.card + (W.card - 1) * B.card) :=
      Nat.mul_le_mul_left 2 hturan
    linarith only [hmul1, h2t]
  exact ⟨heWS2B_le, hmB_lb, hgrt⟩

/-- Complete closed-form kill for `|V| = 3 * K + 2`, `t = 2`, `d = 0` (`X.card = K`), all `K ≥ 5`. -/
private lemma c2_t2_d0_kill [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (w : V) (hw : w ∉ C)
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
    (hHop : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ X →
      (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ Y →
        ∃ (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj),
          P.length = C.length + 1 ∧
          P.head hP.1 = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∧
          ∀ z ∈ P, z = w ∨ z ∈ C) ∧
      (C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ Y →
        ∃ (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj),
          P.length = C.length + 1 ∧
          P.head hP.1 = C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∧
          ∀ z ∈ P, z = w ∨ z ∈ C))
    (hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v)
    (hcard : Fintype.card V = 3 * vertexConnectivity G + 2)
    (hW2 : (univ \ C.toFinset).card = 2)
    (hXk : X.card = vertexConnectivity G)
    (hR2_ne : (((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i) |>.filter (fun i => segLen C X i = 2)).Nonempty) :
    False := by
  classical
  let K := vertexConnectivity G
  let W := univ \ C.toFinset
  let W' := W.erase w
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let R2 := IX_S.filter (fun i => segLen C X i = 2)
  let R3 := IX_S.filter (fun i => segLen C X i = 3)
  let R4 := IX_S.filter (fun i => 4 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  have hX2 : 2 ≤ X.card := by omega
  change W.card = 2 at hW2
  change X.card = K at hXk
  change Fintype.card V = 3 * K + 2 at hcard
  change R2.Nonempty at hR2_ne
  change 5 ≤ K at hK5
  have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simpa [List.mem_toFinset] using hw⟩
  have hW'1 : W'.card = 1 := by rw [card_erase_of_mem hwW, hW2]
  obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp hW'1
  have hw2_mem : w2 ∈ W' := hw2_eq.symm ▸ mem_singleton_self w2
  have hw2_ne : w2 ≠ w := (mem_erase.mp hw2_mem).1
  have hw2_notC : w2 ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hw2_mem).2).2 (List.mem_toFinset.mpr h)
  have hC_len : C.length + 2 = Fintype.card V := by
    have h1 : C.toFinset.card + W.card = Fintype.card V := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      have := card_le_univ C.toFinset; omega
    rw [List.toFinset_card_of_nodup hC.2.1, hW2] at h1; exact h1
  have hC4 : 4 ≤ C.length := by omega
  have hw_allX : ∀ x ∈ X, G.Adj w x := by
    have hsub : G.neighborFinset w ⊆ X := hNsub w (mem_insert_self w Y)
    have hge : X.card ≤ (G.neighborFinset w).card := by rw [hXk]; exact connectivity_le_neighbor_card w
    have heq : G.neighborFinset w = X := eq_of_subset_of_card_le hsub hge
    intro x hx; exact (G.mem_neighborFinset w x).mp (heq ▸ hx)
  obtain ⟨hIX_c, _, hIX_sum, hS_eq, hS_c, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX.card = X.card at hIX_c
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_c
  change ∀ i ∈ IX_S, _ at hends
  have hC_part : X.card + Y.card + S.card = C.length := by
    have hXY_sub : X ∪ Y ⊆ C.toFinset := union_subset hXsub hYsub
    have h1 : (X ∪ Y).card + S.card = C.toFinset.card := by
      rw [card_sdiff_of_subset hXY_sub]; exact Nat.add_sub_of_le (card_le_card hXY_sub)
    rw [card_union_of_disjoint hdisjXY, List.toFinset_card_of_nodup hC.2.1] at h1; exact h1
  have hIX_split : R2.card + R3.card + R4.card = IX_S.card := by
    have h23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun i h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h234 : Disjoint (R2 ∪ R3) R4 := Finset.disjoint_left.mpr fun i h1 h2 => by
      have h4 := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
    have hunion : (R2 ∪ R3) ∪ R4 = IX_S := by
      ext i; simp only [R2, R3, R4, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hi; have h2 : 2 ≤ segLen C X i := (mem_filter.mp hi).2
        by_cases h2' : segLen C X i = 2
        · exact Or.inl (Or.inl ⟨hi, h2'⟩)
        · by_cases h3' : segLen C X i = 3
          · exact Or.inl (Or.inr ⟨hi, h3'⟩)
          · exact Or.inr ⟨hi, by omega⟩
    rw [← card_union_of_disjoint h23, ← card_union_of_disjoint h234, hunion]
  -- `w2` has no neighbors in `Y ∪ W` and no neighbors among `segL/segR` of `IX_S`.
  have hw2_noY : Disjoint (G.neighborFinset w2) Y := Finset.disjoint_left.mpr fun y h1 h2 =>
    hw2_notC (List.mem_toFinset.mp (hXsub (hNsub y (mem_insert_of_mem h2)
      ((G.mem_neighborFinset y w2).mpr ((G.mem_neighborFinset w2 y).mp h1).symm))))
  have hw2_noW : Disjoint (G.neighborFinset w2) W := Finset.disjoint_left.mpr fun u h1 h2 =>
    hdom w2 u hw2_notC (fun h => (mem_sdiff.mp h2).2 (List.mem_toFinset.mpr h)) ((G.mem_neighborFinset w2 u).mp h1)
  have hw2_S_ub : (G.neighborFinset w2 ∩ S).card ≤ S.card - 2 * IX_S.card := by
    have hS_disj : (IX_S : Set (Fin C.length)).PairwiseDisjoint (openArc C X) := fun a ha b hb hne =>
      openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hne
    have hsub : G.neighborFinset w2 ∩ S ⊆ IX_S.biUnion (fun i => (openArc C X i).erase (segL C i) |>.erase (segR C X i)) := by
      intro z hz
      obtain ⟨hzw2, hzS⟩ := mem_inter.mp hz
      obtain ⟨i, hiS, hzi⟩ := mem_biUnion.mp (hS_eq ▸ hzS)
      have hno := t2_no_w2_seg_ends C hC w w2 hw2_notC hw2_ne hC_len hnoHam X Y hXsub hYsub hdisjXY
        hX2 hYiff hW1b hHop i (mem_filter.mp (mem_filter.mp hiS).1).2 (mem_filter.mp hiS).2
      have hneL : z ≠ segL C i := fun e => hno.1 (e ▸ (G.mem_neighborFinset w2 z).mp hzw2)
      have hneR : z ≠ segR C X i := fun e => hno.2 (e ▸ (G.mem_neighborFinset w2 z).mp hzw2)
      exact mem_biUnion.mpr ⟨i, hiS, mem_erase.mpr ⟨hneR, mem_erase.mpr ⟨hneL, hzi⟩⟩⟩
    calc (G.neighborFinset w2 ∩ S).card
        ≤ ∑ i ∈ IX_S, ((openArc C X i).erase (segL C i) |>.erase (segR C X i)).card :=
            (card_le_card hsub).trans card_biUnion_le
      _ = ∑ i ∈ IX_S, (segLen C X i - 2) := by
          refine sum_congr rfl fun i hiS => ?_
          have hL := (hends i hiS).1
          have hR := (hends i hiS).2.1
          have hLR := (hends i hiS).2.2.1
          rw [card_erase_of_mem (mem_erase.mpr ⟨hLR.symm, hR⟩), card_erase_of_mem hL,
            openArc_card hC.2.1 hXsub hX2 i]; omega
      _ = S.card - 2 * IX_S.card := by
          have hadd : (∑ i ∈ IX_S, (segLen C X i - 2)) + 2 * IX_S.card = S.card := by
            rw [hS_c, show 2 * IX_S.card = ∑ _i ∈ IX_S, 2 by rw [sum_const, smul_eq_mul, mul_comm], ← sum_add_distrib]
            exact sum_congr rfl fun i hiS => Nat.sub_add_cancel (mem_filter.mp hiS).2
          omega
  have hw2_X_lb : K ≤ (G.neighborFinset w2 ∩ X).card + (S.card - 2 * IX_S.card) := by
    have hsub : G.neighborFinset w2 ⊆ (G.neighborFinset w2 ∩ X) ∪ (G.neighborFinset w2 ∩ S) := by
      intro z hz
      by_cases hzC : z ∈ C.toFinset
      · by_cases hzX : z ∈ X
        · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩)
        · have hznotY : z ∉ Y := fun h => Finset.disjoint_left.mp hw2_noY hz h
          exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hznotY]⟩⟩)
      · exact (Finset.disjoint_left.mp hw2_noW hz (mem_sdiff.mpr ⟨mem_univ z, hzC⟩)).elim
    have h1 := (connectivity_le_neighbor_card w2).trans ((card_le_card hsub).trans (card_union_le _ _))
    omega
  -- Common `eXS + eXW ≤ r * K` bound and `eXS = eXS2 + eXS_U` split.
  have heX_ub : (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + (G.neighborFinset w2 ∩ X).card ≤ IX_S.card * K := by
    have h := eXS_add_eXW_le htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
    change (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + (∑ u ∈ W', (G.neighborFinset u ∩ X).card) ≤
      IX_S.card * K + (X.card - K) at h
    have hW'sum : ∑ u ∈ W', (G.neighborFinset u ∩ X).card = (G.neighborFinset w2 ∩ X).card := by
      rw [hw2_eq, sum_singleton]
    have h0 : X.card - K = 0 := by omega
    rw [hW'sum, h0, add_zero] at h; exact h
  let autoLoss := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
  -- Per-segment balance for EVERY `i ∈ R2` (since `w` hits all of `X` and `w2` hits neither `segL`/`segR`).
  have hbal_R2 : ∀ i ∈ R2,
      let a0 := segL C i
      let b0 := segR C X i
      let mX := X.card - ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card)
      let Sloss := ∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card))
      2 * mX + autoLoss + Sloss ≤ 2 ∧
      (G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card ≤ X.card ∧
      Disjoint (G.neighborFinset a0) (G.neighborFinset b0) ∧
      (∀ j ∈ IX_S.erase i,
        2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) ≤
          segLen C X j + segLen C X j % 2 ∧
        (2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) =
            segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
          (G.Adj a0 (segL C j) ∨ G.Adj b0 (segL C j)) ∧
          (G.Adj a0 (segR C X j) ∨ G.Adj b0 (segR C X j)))) := by
    intro i hiR2
    have hiS : i ∈ IX_S := (mem_filter.mp hiR2).1
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
    have hi2 : segLen C X i = 2 := (mem_filter.mp hiR2).2
    obtain ⟨hdisj_ab, hXub, _, hseg_ub, h4K, htot⟩ :=
      size2_seg_balance hK5 htri C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3 i hiX hi2
    change 4 * K ≤ 2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
      2 * ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) + 4 +
      ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card) at h4K
    change 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) =
      2 * (Fintype.card V - X.card) at htot
    change ∀ j ∈ IX_S.erase i, _ at hseg_ub
    have hno := t2_no_w2_seg_ends C hC w w2 hw2_notC hw2_ne hC_len hnoHam X Y hXsub hYsub hdisjXY
      hX2 hYiff hW1b hHop i hiX (by omega)
    have hW'0 : (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card = 0 := by
      rw [hw2_eq]
      have h1 : G.neighborFinset (segL C i) ∩ {w2} = ∅ := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_singleton, notMem_empty, iff_false]
        rintro ⟨ha, rfl⟩; exact hno.1 ha.symm
      have h2 : G.neighborFinset (segR C X i) ∩ {w2} = ∅ := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_singleton, notMem_empty, iff_false]
        rintro ⟨ha, rfl⟩; exact hno.2 ha.symm
      rw [h1, h2]; simp
    have hauto_erase : ∑ j ∈ IX_S.erase i, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) = autoLoss := by
      have h := add_sum_erase IX_S (fun j => (2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) hiS
      have h0 : (2 * segLen C X i - 2) - (segLen C X i + segLen C X i % 2) = 0 := by rw [hi2]
      rw [h0, zero_add] at h; exact h
    have hsplit1 : ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) =
        autoLoss + ∑ j ∈ IX_S.erase i, (segLen C X j + segLen C X j % 2) := by
      rw [← hauto_erase, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => by have := (mem_filter.mp (mem_erase.mp hj).2).2; omega
    have hsplit2 : (∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
        ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
        ∑ j ∈ IX_S.erase i, (segLen C X j + segLen C X j % 2) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => Nat.sub_add_cancel (hseg_ub j hj).1
    exact ⟨by omega, hXub, hdisj_ab, hseg_ub⟩
  -- Helper: `eXS` decomposition into `R2` and `U = IX_S \ R2`.
  let U := IX_S \ R2
  have heXS_split : ∑ u ∈ S, (G.neighborFinset u ∩ X).card =
      (∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      ∑ u ∈ U.biUnion (openArc C X), (G.neighborFinset u ∩ X).card := by
    have hS_disj : (IX_S : Set (Fin C.length)).PairwiseDisjoint (openArc C X) := fun a ha b hb hne =>
      openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hne
    have hU_disj : Disjoint R2 U := disjoint_sdiff_self_right
    have hU_union : R2 ∪ U = IX_S := union_sdiff_of_subset (filter_subset _ _)
    rw [hS_eq, sum_biUnion hS_disj, ← hU_union, sum_union hU_disj,
      sum_biUnion (hS_disj.subset (by rw [← hU_union]; exact subset_union_right))]
    congr 1
    refine sum_congr rfl fun i hiR2 => ?_
    have hi2 : segLen C X i = 2 := (mem_filter.mp hiR2).2
    have hLR : segL C i ≠ segR C X i := (hends i (mem_filter.mp hiR2).1).2.2.1
    have harc : openArc C X i = {segL C i, segR C X i} := by
      ext z; simp only [openArc, hi2, mem_image, Finset.mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
        rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl <;> [left; right] <;> simp [segL, segR, cycNext, hi2]
      · rintro (rfl | rfl)
        · exact ⟨1, ⟨by omega, by omega⟩, rfl⟩
        · exact ⟨2, ⟨by omega, by omega⟩, by simp [segR, hi2]⟩
    rw [harc, sum_pair hLR]
  have hnonR2 := non_r2_double_star_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY
    hNsub hYiff hW1b hX2 U sdiff_subset
  have hnonR2_b : 2 * (Y.card + 1) * U.card ≤ ∑ u ∈ U.biUnion (openArc C X), (G.neighborFinset u ∩ X).card := by
    have h : 2 * (Y.card + 1) * U.card ≤
        (∑ u ∈ U.biUnion (openArc C X), (G.neighborFinset u ∩ X).card) + 2 * (Y.card + 1) * (X.card - K) := hnonR2.2
    rw [show X.card - K = 0 by omega, mul_zero, add_zero] at h; exact h
  have hsegR_eq_prev : ∀ i ∈ IX_S, segR C X i =
      C[cycPrev C.length (nextX C X i).val]'(cycPrev_lt (by have := hC.1; omega)) := by
    intro i hi
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi).1).2
    have h2a : 2 ≤ arcLen C X i := two_le_arcLen hXsub hX2 hW1b i hiX
    dsimp only [segR, nextX]; congr 1
    have hprev := cycPrev_cycNext (c := C.length) (i := (i.val + segLen C X i) % C.length)
      (by have := hC.1; omega) (Nat.mod_lt _ (by have := hC.1; omega))
    unfold cycNext at hprev
    have hadd : segLen C X i + 1 = arcLen C X i := by unfold segLen; omega
    have hmod : ((i.val + segLen C X i) % C.length + 1) % C.length = (i.val + arcLen C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
    rw [hmod] at hprev; exact hprev.symm
  -- Helper: if `j ∈ R3` has an endpoint in `N(w2)`, then `j` loses `≥ 2` in `Sloss(i)` for every `i ∈ R2`.
  have hr3_hit_loss : ∀ i ∈ R2, ∀ j ∈ R3,
      (G.Adj w2 (C[j.val]'j.isLt) ∨ G.Adj w2 (C[(nextX C X j).val]'(nextX C X j).isLt)) →
      2 ≤ (segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
             (G.neighborFinset (segR C X i) ∩ openArc C X j).card) := by
    intro i hiR2 j hjR3 hhit
    have hiS := (mem_filter.mp hiR2).1
    have hjS := (mem_filter.mp hjR3).1
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    have hi2 : segLen C X i = 2 := (mem_filter.mp hiR2).2
    have hj3 : segLen C X j = 3 := (mem_filter.mp hjR3).2
    have hij : i ≠ j := fun e => by subst e; omega
    have hdi := t2_double_insertion_no_cross C hC w w2 hw hw2_notC hw2_ne hC_len hC4 hnoHam
      X hXsub hX2 hW1b i j hiX hjX hi2 (by omega) hij (hw_allX _ hiX) (hw_allX _ (arcLen_spec hXsub hX2 i).2.2.1)
    have hbal_j := (hbal_R2 i hiR2).2.2.2 j (mem_erase.mpr ⟨hij.symm, hjS⟩)
    have hne_eq : 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≠ segLen C X j + segLen C X j % 2 := by
      intro heq
      have hlr := hbal_j.2 heq hj3
      rcases hhit with hL | hR
      · rcases hlr.1 with h1 | h2
        · exact hW2a i j hij hiX hjX h1
        · exact hdi.2 hL h2
      · rcases hlr.2 with h1 | h2
        · exact hdi.1 hR h1
        · rw [hsegR_eq_prev i hiS, hsegR_eq_prev j hjS] at h2
          exact hW2b (nextX C X i) (nextX C X j)
            (fun e => hij (nextX_injOn hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e))
            (arcLen_spec hXsub hX2 i).2.2.1 (arcLen_spec hXsub hX2 j).2.2.1 h2
    have hle := hbal_j.1
    rw [hj3] at hle hne_eq ⊢; omega
  -- Helper: if `j ∈ R2.erase i` has BOTH endpoints in `N(w2)`, then `j` loses `2` in `Sloss(i)`.
  have hr2_hit_loss : ∀ i ∈ R2, ∀ j ∈ R2.erase i,
      G.Adj w2 (C[j.val]'j.isLt) → G.Adj w2 (C[(nextX C X j).val]'(nextX C X j).isLt) →
      2 ≤ (segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
             (G.neighborFinset (segR C X i) ∩ openArc C X j).card) := by
    intro i hiR2 j hjE hL hR
    have hji : j ≠ i := (mem_erase.mp hjE).1
    have hjR2 : j ∈ R2 := (mem_erase.mp hjE).2
    have hiS := (mem_filter.mp hiR2).1
    have hjS := (mem_filter.mp hjR2).1
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    have hi2 : segLen C X i = 2 := (mem_filter.mp hiR2).2
    have hj2 : segLen C X j = 2 := (mem_filter.mp hjR2).2
    have hdi := t2_double_insertion_no_cross C hC w w2 hw hw2_notC hw2_ne hC_len hC4 hnoHam
      X hXsub hX2 hW1b i j hiX hjX hi2 (by omega) hji.symm (hw_allX _ hiX) (hw_allX _ (arcLen_spec hXsub hX2 i).2.2.1)
    have harc : openArc C X j = {segL C j, segR C X j} := by
      ext z; simp only [openArc, hj2, mem_image, Finset.mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
        rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl <;> [left; right] <;> simp [segL, segR, cycNext, hj2]
      · rintro (rfl | rfl)
        · exact ⟨1, ⟨by omega, by omega⟩, rfl⟩
        · exact ⟨2, ⟨by omega, by omega⟩, by simp [segR, hj2]⟩
    have hno_aa : ¬ G.Adj (segL C i) (segL C j) := hW2a i j hji.symm hiX hjX
    have hno_bb : ¬ G.Adj (segR C X i) (segR C X j) := by
      rw [hsegR_eq_prev i hiS, hsegR_eq_prev j hjS]
      exact hW2b (nextX C X i) (nextX C X j)
        (fun e => hji.symm (nextX_injOn hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e))
        (arcLen_spec hXsub hX2 i).2.2.1 (arcLen_spec hXsub hX2 j).2.2.1
    have hno_ab : ¬ G.Adj (segL C i) (segR C X j) := hdi.1 hR
    have hno_ba : ¬ G.Adj (segR C X i) (segL C j) := hdi.2 hL
    rw [harc]
    have h1 : G.neighborFinset (segL C i) ∩ {segL C j, segR C X j} = ∅ := by
      ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨ha, rfl | rfl⟩ <;> [exact hno_aa ha; exact hno_ab ha]
    have h2 : G.neighborFinset (segR C X i) ∩ {segL C j, segR C X j} = ∅ := by
      ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨ha, rfl | rfl⟩ <;> [exact hno_ba ha; exact hno_bb ha]
    rw [h1, h2, hj2]; norm_num
  -- Split on `R4.Nonempty` vs `R4 = ∅`.
  obtain ⟨i0, hi0R2⟩ := hR2_ne
  have hi0S := (mem_filter.mp hi0R2).1
  have hi0X : C[i0.val]'i0.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi0S).1).2
  have hi02 : segLen C X i0 = 2 := (mem_filter.mp hi0R2).2
  have hal_bounds := size2_seg_auto_loss_bounds C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b i0 hi0X hi02
  have hauto_erase0 : ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) = autoLoss := by
    have h := add_sum_erase IX_S (fun j => (2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) hi0S
    have h0 : (2 * segLen C X i0 - 2) - (segLen C X i0 + segLen C X i0 % 2) = 0 := by rw [hi02]
    rw [h0, zero_add] at h; exact h
  have h2R4_le : 2 * R4.card ≤ autoLoss := by
    have h : 2 * R4.card ≤ ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) :=
      hal_bounds.2.1
    rw [hauto_erase0] at h; exact h
  by_cases hR4_pos : 1 ≤ R4.card
  · have hal_ge2 : 2 ≤ autoLoss := by omega
    have hR4_eq1 : R4.card = 1 := by have := (hbal_R2 i0 hi0R2).1; omega
    have hR3_0 : R3.card = 0 := by
      have h3 : 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C i0) ∩ X).card + (G.neighborFinset (segR C X i0) ∩ X).card)) +
          ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) :=
        size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i0 hi0X hi02
          (hw_allX _ hi0X) (hw_allX _ (arcLen_spec hXsub hX2 i0).2.2.1)
          (hbal_R2 i0 hi0R2).2.2.2 (hbal_R2 i0 hi0R2).2.2.1
      have hbal0 := (hbal_R2 i0 hi0R2).1
      have hR3_sub : R3 ⊆ IX_S.erase i0 := fun j hj => mem_erase.mpr
        ⟨fun e => by subst e; have := (mem_filter.mp hj).2; omega, (mem_filter.mp hj).1⟩
      have hle_loss : ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) ≤
          ∑ j ∈ IX_S.erase i0, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) := sum_le_sum_of_subset hR3_sub
      omega
    have heXS2_eq : ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) =
        R2.card * K := by
      calc ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)
          = ∑ _i ∈ R2, K := sum_congr rfl fun i hi => by have := (hbal_R2 i hi).1; have := (hbal_R2 i hi).2.1; omega
        _ = R2.card * K := by rw [sum_const, smul_eq_mul]
    have hU1 : U.card = 1 := by
      have hsub : R2 ⊆ IX_S := filter_subset _ _
      dsimp only [U]; rw [card_sdiff_of_subset hsub]; omega
    have hmul : IX_S.card * K = R2.card * K + K := by
      have : IX_S.card = R2.card + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [heXS_split, heXS2_eq] at heX_ub
    rw [hU1, mul_one] at hnonR2_b
    omega
  · have hR4_0 : R4.card = 0 := by omega
    have hS_eq_23 : S.card = 2 * IX_S.card + R3.card := by
      have hS_R : S.card = ∑ i ∈ IX_S, segLen C X i := hS_c
      have hsub23 : R2 ∪ R3 = IX_S := by
        ext i; simp only [R2, R3, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hi; have h2 : 2 ≤ segLen C X i := (mem_filter.mp hi).2
          have hlt4 : segLen C X i < 4 := by
            by_contra! hge4
            have : i ∈ R4 := mem_filter.mpr ⟨hi, hge4⟩
            have := Finset.card_pos.mpr ⟨i, this⟩; omega
          by_cases h2' : segLen C X i = 2 <;> [exact Or.inl ⟨hi, h2'⟩; exact Or.inr ⟨hi, by omega⟩]
      have h23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [hS_R, ← hsub23, sum_union h23, card_union_of_disjoint h23]
      have hsum2 : ∑ i ∈ R2, segLen C X i = 2 * R2.card := by
        calc ∑ i ∈ R2, segLen C X i = ∑ _i ∈ R2, 2 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
          _ = 2 * R2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsum3 : ∑ i ∈ R3, segLen C X i = 3 * R3.card := by
        calc ∑ i ∈ R3, segLen C X i = ∑ _i ∈ R3, 3 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
          _ = 3 * R3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [hsum2, hsum3]; omega
    have hR3_le2 : R3.card ≤ 2 := by
      have h3 : 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C i0) ∩ X).card + (G.neighborFinset (segR C X i0) ∩ X).card)) +
          ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) :=
        size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i0 hi0X hi02
          (hw_allX _ hi0X) (hw_allX _ (arcLen_spec hXsub hX2 i0).2.2.1)
          (hbal_R2 i0 hi0R2).2.2.2 (hbal_R2 i0 hi0R2).2.2.1
      have hbal0 := (hbal_R2 i0 hi0R2).1
      have hR3_sub : R3 ⊆ IX_S.erase i0 := fun j hj => mem_erase.mpr
        ⟨fun e => by subst e; have := (mem_filter.mp hj).2; omega, (mem_filter.mp hj).1⟩
      have hle_loss : ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) ≤
          ∑ j ∈ IX_S.erase i0, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) := sum_le_sum_of_subset hR3_sub
      omega
    have hR3_cases : R3.card = 0 ∨ R3.card = 1 ∨ R3.card = 2 := by omega
    rcases hR3_cases with hR3_0 | hR3_1 | hR3_2
    · -- Subcase 2a: `R3 = ∅`, so `S.card = 2r`, `w2` hits ALL of `X`, and `R2.card = K ≥ 5`.
      have hw2_allX : ∀ x ∈ X, G.Adj w2 x := by
        have hsub : G.neighborFinset w2 ∩ X ⊆ X := inter_subset_right
        have heq : G.neighborFinset w2 ∩ X = X := eq_of_subset_of_card_le hsub (by omega)
        intro x hx; exact (G.mem_neighborFinset w2 x).mp (mem_inter.mp (heq ▸ hx)).1
      have hR2_ge5 : 5 ≤ R2.card := by omega
      have hloss : 2 * (R2.erase i0).card ≤ ∑ j ∈ IX_S.erase i0, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) := by
        calc 2 * (R2.erase i0).card = ∑ _j ∈ R2.erase i0, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ R2.erase i0, ((segLen C X j + segLen C X j % 2) -
                2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
                     (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) :=
              sum_le_sum fun j hj => hr2_hit_loss i0 hi0R2 j hj
                (hw2_allX _ (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_erase.mp hj).2).1).1).2)
                (hw2_allX _ (arcLen_spec hXsub hX2 j).2.2.1)
          _ ≤ _ := sum_le_sum_of_subset (Finset.erase_subset_erase i0 (filter_subset _ _))
      have hcard_e : (R2.erase i0).card = R2.card - 1 := card_erase_of_mem hi0R2
      have hbal0 := (hbal_R2 i0 hi0R2).1
      omega
    · -- Subcase 2b: `R3 = {j0}`, `|X \ N(w2)| ≤ 1`, so `w2` hits an endpoint of `j0`, forcing `mX(i) = 0` ∀ `i ∈ R2`.
      obtain ⟨j0, hj0_eq⟩ := card_eq_one.mp hR3_1
      have hj0R3 : j0 ∈ R3 := hj0_eq.symm ▸ mem_singleton_self j0
      have hj0S : j0 ∈ IX_S := (mem_filter.mp hj0R3).1
      have hj0X : C[j0.val]'j0.isLt ∈ X := (mem_filter.mp (mem_filter.mp hj0S).1).2
      have hj0nxX : C[(nextX C X j0).val]'(nextX C X j0).isLt ∈ X := (arcLen_spec hXsub hX2 j0).2.2.1
      have hj0_ne_nx : C[j0.val]'j0.isLt ≠ C[(nextX C X j0).val]'(nextX C X j0).isLt := by
        intro heq
        have hval := (List.Nodup.getElem_inj_iff hC.2.1).mp heq
        have hlt := (arcLen_spec hXsub hX2 j0).2.1
        have hpos := (arcLen_spec hXsub hX2 j0).1
        dsimp only [nextX] at hval
        have h1 : (j0.val + arcLen C X j0) % C.length = j0.val := hval.symm
        by_cases hlt' : j0.val + arcLen C X j0 < C.length
        · rw [Nat.mod_eq_of_lt hlt'] at h1; omega
        · have hmod : (j0.val + arcLen C X j0) % C.length = j0.val + arcLen C X j0 - C.length := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at h1; omega
      have hj0_hit : G.Adj w2 (C[j0.val]'j0.isLt) ∨ G.Adj w2 (C[(nextX C X j0).val]'(nextX C X j0).isLt) := by
        by_contra hnone
        push Not at hnone
        have hsub : {C[j0.val]'j0.isLt, C[(nextX C X j0).val]'(nextX C X j0).isLt} ⊆ X \ (G.neighborFinset w2 ∩ X) := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_sdiff.mpr ⟨hj0X, by simp [G.mem_neighborFinset, hnone.1]⟩
          · exact mem_sdiff.mpr ⟨hj0nxX, by simp [G.mem_neighborFinset, hnone.2]⟩
        have hc2 := card_le_card hsub
        rw [card_pair hj0_ne_nx, card_sdiff_of_subset inter_subset_right] at hc2
        omega
      have heXS2_eq : ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) =
          R2.card * K := by
        calc ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)
            = ∑ _i ∈ R2, K := sum_congr rfl fun i hi => by
                have hloss_j0 := hr3_hit_loss i hi j0 hj0R3 hj0_hit
                have hj0_in : j0 ∈ IX_S.erase i := mem_erase.mpr
                  ⟨fun e => by subst e; have := (mem_filter.mp hi).2; have := (mem_filter.mp hj0R3).2; omega, hj0S⟩
                have hle_sl := Finset.single_le_sum (f := fun j => (segLen C X j + segLen C X j % 2) -
                    2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                         (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
                  (fun _ _ => Nat.zero_le _) hj0_in
                have hbal := (hbal_R2 i hi).1
                have hXub := (hbal_R2 i hi).2.1
                omega
          _ = R2.card * K := by rw [sum_const, smul_eq_mul]
      have hU1 : U.card = 1 := by
        have hsub : R2 ⊆ IX_S := filter_subset _ _
        dsimp only [U]; rw [card_sdiff_of_subset hsub]; omega
      have hmul : IX_S.card * K = R2.card * K + K := by
        have : IX_S.card = R2.card + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      rw [heXS_split, heXS2_eq] at heX_ub
      rw [hU1, mul_one] at hnonR2_b
      omega
    · -- Subcase 2c: `R3.card = 2`, `Y.card = 2`, `|X \ N(w2)| ≤ 2`.
      have hR2_exact : ∀ i ∈ R2,
          (G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card = K - 1 ∧
          ∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) = 0 := by
        intro i hi
        have hiS := (mem_filter.mp hi).1
        have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
        have hi2 : segLen C X i = 2 := (mem_filter.mp hi).2
        have h3 : 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
            ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
              2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                   (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) :=
          size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i hiX hi2
            (hw_allX _ hiX) (hw_allX _ (arcLen_spec hXsub hX2 i).2.2.1)
            (hbal_R2 i hi).2.2.2 (hbal_R2 i hi).2.2.1
        have hbal := (hbal_R2 i hi).1
        have hXub := (hbal_R2 i hi).2.1
        have hR3_sub : R3 ⊆ IX_S.erase i := fun j hj => mem_erase.mpr
          ⟨fun e => by subst e; have := (mem_filter.mp hj).2; omega, (mem_filter.mp hj).1⟩
        have hle_loss : ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
              2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                   (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) ≤
            ∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
              2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                   (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := sum_le_sum_of_subset hR3_sub
        omega
      by_cases hR2_1 : R2.card = 1
      · have hU2 : U.card = 2 := by
          have hsub : R2 ⊆ IX_S := filter_subset _ _
          dsimp only [U]; rw [card_sdiff_of_subset hsub]; omega
        have heXS2_eq : ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) =
            K - 1 := by
          obtain ⟨i1, hi1⟩ := card_eq_one.mp hR2_1
          rw [hi1, sum_singleton]
          exact (hR2_exact i1 (hi1.symm ▸ mem_singleton_self i1)).1
        have hK_eq5 : K = 5 := by omega
        have hIX3 : IX_S.card = 3 := by omega
        rw [heXS_split, heXS2_eq, hIX3, hK_eq5] at heX_ub
        rw [hU2] at hnonR2_b
        omega
      · have hR2_ge2 : 2 ≤ R2.card := by
          have := Finset.card_pos.mpr ⟨i0, hi0R2⟩; omega
        obtain ⟨j0, hj0E⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hi0R2]; omega : 0 < (R2.erase i0).card)
        have hS0 := (hR2_exact i0 hi0R2).2
        let Miss := X \ (G.neighborFinset w2 ∩ X)
        have hMiss_le2 : Miss.card ≤ 2 := by rw [card_sdiff_of_subset inter_subset_right]; omega
        let UL := R3.image (fun j => C[j.val]'j.isLt)
        let UR := R3.image (fun j => C[(nextX C X j).val]'(nextX C X j).isLt)
        have hUL_sub : UL ⊆ Miss := by
          intro x hx
          obtain ⟨j, hjR3, rfl⟩ := mem_image.mp hx
          have hjS := (mem_filter.mp hjR3).1
          have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
          refine mem_sdiff.mpr ⟨hjX, fun hmem => ?_⟩
          have hadj : G.Adj w2 (C[j.val]'j.isLt) := (G.mem_neighborFinset w2 _).mp (mem_inter.mp hmem).1
          have hloss := hr3_hit_loss i0 hi0R2 j hjR3 (Or.inl hadj)
          have hj_in : j ∈ IX_S.erase i0 := mem_erase.mpr
            ⟨fun e => by subst e; have := (mem_filter.mp hjR3).2; omega, hjS⟩
          have hle_sl := Finset.single_le_sum (f := fun j => (segLen C X j + segLen C X j % 2) -
              2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
                   (G.neighborFinset (segR C X i0) ∩ openArc C X j).card))
            (fun _ _ => Nat.zero_le _) hj_in
          omega
        have hUR_sub : UR ⊆ Miss := by
          intro x hx
          obtain ⟨j, hjR3, rfl⟩ := mem_image.mp hx
          have hjS := (mem_filter.mp hjR3).1
          have hnxX : C[(nextX C X j).val]'(nextX C X j).isLt ∈ X := (arcLen_spec hXsub hX2 j).2.2.1
          refine mem_sdiff.mpr ⟨hnxX, fun hmem => ?_⟩
          have hadj : G.Adj w2 (C[(nextX C X j).val]'(nextX C X j).isLt) :=
            (G.mem_neighborFinset w2 _).mp (mem_inter.mp hmem).1
          have hloss := hr3_hit_loss i0 hi0R2 j hjR3 (Or.inr hadj)
          have hj_in : j ∈ IX_S.erase i0 := mem_erase.mpr
            ⟨fun e => by subst e; have := (mem_filter.mp hjR3).2; omega, hjS⟩
          have hle_sl := Finset.single_le_sum (f := fun j => (segLen C X j + segLen C X j % 2) -
              2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
                   (G.neighborFinset (segR C X i0) ∩ openArc C X j).card))
            (fun _ _ => Nat.zero_le _) hj_in
          omega
        have hUL_card : UL.card = 2 := by
          rw [card_image_of_injOn (fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)), hR3_2]
        have hUR_card : UR.card = 2 := by
          rw [card_image_of_injOn (fun a ha b hb h => nextX_injOn hXsub hX2
            (mem_filter.mp (mem_filter.mp ha).1).1 (mem_filter.mp (mem_filter.mp hb).1).1
            (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))), hR3_2]
        have hUL_eq : UL = Miss := eq_of_subset_of_card_le hUL_sub (by omega)
        have hUR_eq : UR = Miss := eq_of_subset_of_card_le hUR_sub (by omega)
        have hj0R2 : j0 ∈ R2 := (mem_erase.mp hj0E).2
        have hj0S : j0 ∈ IX_S := (mem_filter.mp hj0R2).1
        have hj0X : C[j0.val]'j0.isLt ∈ X := (mem_filter.mp (mem_filter.mp hj0S).1).2
        have hj0nxX : C[(nextX C X j0).val]'(nextX C X j0).isLt ∈ X := (arcLen_spec hXsub hX2 j0).2.2.1
        have hw2_j0L : G.Adj w2 (C[j0.val]'j0.isLt) := by
          by_contra hno
          have hmem : C[j0.val]'j0.isLt ∈ UL := hUL_eq.symm ▸ mem_sdiff.mpr ⟨hj0X, by simp [G.mem_neighborFinset, hno]⟩
          obtain ⟨j', hj'R3, heq⟩ := mem_image.mp hmem
          have : j' = j0 := Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)
          subst this; have := (mem_filter.mp hj'R3).2; have := (mem_filter.mp hj0R2).2; omega
        have hw2_j0R : G.Adj w2 (C[(nextX C X j0).val]'(nextX C X j0).isLt) := by
          by_contra hno
          have hmem : C[(nextX C X j0).val]'(nextX C X j0).isLt ∈ UR :=
            hUR_eq.symm ▸ mem_sdiff.mpr ⟨hj0nxX, by simp [G.mem_neighborFinset, hno]⟩
          obtain ⟨j', hj'R3, heq⟩ := mem_image.mp hmem
          have : j' = j0 := nextX_injOn hXsub hX2 (mem_filter.mp (mem_filter.mp hj'R3).1).1
            (mem_filter.mp hj0S).1 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq))
          subst this; have := (mem_filter.mp hj'R3).2; have := (mem_filter.mp hj0R2).2; omega
        have hloss := hr2_hit_loss i0 hi0R2 j0 hj0E hw2_j0L hw2_j0R
        have hj0_in : j0 ∈ IX_S.erase i0 := Finset.erase_subset_erase i0 (filter_subset _ _) hj0E
        have hle_sl := Finset.single_le_sum (f := fun j => (segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i0) ∩ openArc C X j).card))
          (fun _ _ => Nat.zero_le _) hj0_in
        omega

/-- Helper: Mantel degree-sum bound on `S = C \ (X ∪ Y)` for a dominating longest cycle. -/
private lemma mantel_S_bound [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (w : V)
    (X Y : Finset V) (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X) :
    let K := vertexConnectivity G
    let S := C.toFinset \ (X ∪ Y)
    let W' := (univ \ C.toFinset).erase w
    2 * K * S.card ≤ 2 * (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + S.card * S.card +
      2 * (∑ u ∈ W', (G.neighborFinset u ∩ S).card) := by
  classical
  let K := vertexConnectivity G
  let S := C.toFinset \ (X ∪ Y)
  let W' := (univ \ C.toFinset).erase w
  have hm := mantel_triangleFree htri S
  have hswap : ∑ u ∈ S, (G.neighborFinset u ∩ W').card = ∑ x ∈ W', (G.neighborFinset x ∩ S).card := by
    have h1 : ∀ u ∈ S, (G.neighborFinset u ∩ W').card = ∑ x ∈ W', if G.Adj u x then 1 else 0 := by
      intro u _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ x ∈ W', (G.neighborFinset x ∩ S).card = ∑ u ∈ S, if G.Adj u x then 1 else 0 := by
      intro x _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun x hx => (h2 x hx).symm]
  have hsum_deg : ∑ u ∈ S, (G.neighborFinset u).card ≤
      (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + (∑ u ∈ S, (G.neighborFinset u ∩ S).card) +
      (∑ x ∈ W', (G.neighborFinset x ∩ S).card) := by
    rw [← hswap, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u huS => ?_
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S) ∪ (G.neighborFinset u ∩ W') := by
      intro z hz
      by_cases hzC : z ∈ C.toFinset
      · by_cases hzX : z ∈ X
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩))
        · have hznotY : z ∉ Y := fun hy =>
            (mem_sdiff.mp huS).2 (mem_union_left Y (hNsub z (mem_insert_of_mem hy)
              ((G.mem_neighborFinset z u).mpr ((G.mem_neighborFinset u z).mp hz).symm)))
          exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hznotY]⟩⟩))
      · have hz_ne_w : z ≠ w := fun e => by
          rw [e] at hz
          exact (mem_sdiff.mp huS).2 (mem_union_left Y (hNsub w (mem_insert_self w Y)
            ((G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp hz).symm)))
        exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_erase.mpr ⟨hz_ne_w, mem_sdiff.mpr ⟨mem_univ z, hzC⟩⟩⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hKS : S.card * K ≤ ∑ u ∈ S, (G.neighborFinset u).card := by
    calc S.card * K = ∑ _u ∈ S, K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ S, (G.neighborFinset u).card := sum_le_sum fun u _ => connectivity_le_neighbor_card (G := G) u
  linarith only [hm, hsum_deg, hKS]

/-- Helper: `eWS2 ≤ 2 * W'.card` from Woodall `(W2')`. -/
private lemma eWS2_le_two_mul_W' [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C) (w : V)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2' : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega)))))) :
    let W' := (univ \ C.toFinset).erase w
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let R2 := IX_S.filter (fun i => segLen C X i = 2)
    ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) ≤
      2 * W'.card := by
  classical
  let W' := (univ \ C.toFinset).erase w
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let R2 := IX_S.filter (fun i => segLen C X i = 2)
  obtain ⟨_, _, _, _, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change ∀ i ∈ IX_S, _ at hends
  have hL_inj : Set.InjOn (segL C) (R2 : Set (Fin C.length)) := fun a _ b _ h =>
    Fin.ext (cycNext_inj (by have := hC.1; omega) a.isLt b.isLt ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  have hR_inj : Set.InjOn (segR C X) (R2 : Set (Fin C.length)) := fun a ha b hb h => by
    by_contra hne
    have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).2 hne
    exact Finset.disjoint_left.mp hd (hends a (mem_filter.mp ha).1).2.1 (h ▸ (hends b (mem_filter.mp hb).1).2.1)
  have hsumL : ∑ i ∈ R2, (G.neighborFinset (segL C i) ∩ W').card =
      ∑ u ∈ W', (G.neighborFinset u ∩ R2.image (segL C)).card := by
    rw [← sum_image (f := fun z => (G.neighborFinset z ∩ W').card) hL_inj]
    have h1 : ∀ z ∈ R2.image (segL C), (G.neighborFinset z ∩ W').card = ∑ u ∈ W', if G.Adj z u then 1 else 0 := by
      intro z _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ u ∈ W', (G.neighborFinset u ∩ R2.image (segL C)).card =
        ∑ z ∈ R2.image (segL C), if G.Adj z u then 1 else 0 := by
      intro u _; rw [← card_filter]; congr 1; ext z; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun u hu => (h2 u hu).symm]
  have hsumR : ∑ i ∈ R2, (G.neighborFinset (segR C X i) ∩ W').card =
      ∑ u ∈ W', (G.neighborFinset u ∩ R2.image (segR C X)).card := by
    rw [← sum_image (f := fun z => (G.neighborFinset z ∩ W').card) hR_inj]
    have h1 : ∀ z ∈ R2.image (segR C X), (G.neighborFinset z ∩ W').card = ∑ u ∈ W', if G.Adj z u then 1 else 0 := by
      intro z _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ u ∈ W', (G.neighborFinset u ∩ R2.image (segR C X)).card =
        ∑ z ∈ R2.image (segR C X), if G.Adj z u then 1 else 0 := by
      intro u _; rw [← card_filter]; congr 1; ext z; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun u hu => (h2 u hu).symm]
  dsimp only
  change ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) ≤
    2 * W'.card
  rw [sum_add_distrib, hsumL, hsumR, ← sum_add_distrib]
  calc ∑ u ∈ W', ((G.neighborFinset u ∩ R2.image (segL C)).card + (G.neighborFinset u ∩ R2.image (segR C X)).card)
      ≤ ∑ _u ∈ W', 2 := sum_le_sum fun u hu => by
          have hu_notC : u ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hu).2).2 (List.mem_toFinset.mpr h)
          have hu_ne : u ≠ w := (mem_erase.mp hu).1
          have hL1 : (G.neighborFinset u ∩ R2.image (segL C)).card ≤ 1 := by
            refine card_le_one.mpr fun a ha b hb => ?_
            obtain ⟨ia, hia, rfl⟩ := mem_image.mp (mem_inter.mp ha).2
            obtain ⟨ib, hib, rfl⟩ := mem_image.mp (mem_inter.mp hb).2
            by_contra hne
            have hab : ia ≠ ib := fun e => hne (congrArg (segL C) e)
            exact (hW2' u hu_notC hu_ne).1 ia ib hab
              (mem_filter.mp (mem_filter.mp (mem_filter.mp hia).1).1).2
              (mem_filter.mp (mem_filter.mp (mem_filter.mp hib).1).1).2
              ⟨(G.mem_neighborFinset u _).mp (mem_inter.mp ha).1, (G.mem_neighborFinset u _).mp (mem_inter.mp hb).1⟩
          have hR1 : (G.neighborFinset u ∩ R2.image (segR C X)).card ≤ 1 := by
            refine card_le_one.mpr fun a ha b hb => ?_
            obtain ⟨ia, hia, rfl⟩ := mem_image.mp (mem_inter.mp ha).2
            obtain ⟨ib, hib, rfl⟩ := mem_image.mp (mem_inter.mp hb).2
            by_contra hne
            have hab : ia ≠ ib := fun e => hne (congrArg (segR C X) e)
            have hprev_eq : ∀ i ∈ IX_S, segR C X i =
                C[cycPrev C.length (nextX C X i).val]'(cycPrev_lt (by have := hC.1; omega)) := by
              intro i hi
              have h2a := two_le_arcLen hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hi).1).2
              dsimp only [segR, nextX]; congr 1
              have hp := cycPrev_cycNext (c := C.length) (i := (i.val + segLen C X i) % C.length)
                (by have := hC.1; omega) (Nat.mod_lt _ (by have := hC.1; omega))
              unfold cycNext at hp
              have hadd : segLen C X i + 1 = arcLen C X i := by unfold segLen; omega
              have hmod : ((i.val + segLen C X i) % C.length + 1) % C.length = (i.val + arcLen C X i) % C.length := by
                rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
              rw [hmod] at hp; exact hp.symm
            have ha' := (G.mem_neighborFinset u _).mp (mem_inter.mp ha).1
            have hb' := (G.mem_neighborFinset u _).mp (mem_inter.mp hb).1
            rw [hprev_eq ia (mem_filter.mp hia).1] at ha'
            rw [hprev_eq ib (mem_filter.mp hib).1] at hb'
            exact (hW2' u hu_notC hu_ne).2 (nextX C X ia) (nextX C X ib)
              (fun e => hab (nextX_injOn hXsub hX2 (mem_filter.mp (mem_filter.mp hia).1).1
                (mem_filter.mp (mem_filter.mp hib).1).1 e))
              (arcLen_spec hXsub hX2 ia).2.2.1 (arcLen_spec hXsub hX2 ib).2.2.1 ⟨ha', hb'⟩
          omega
    _ = 2 * W'.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Master Woodall + GRT traceability theorem for `|V| = 3 * κ + c` with
`(c = 2 ∧ 5 ≤ κ) ∨ (c = 3 ∧ 26 ≤ κ) ∨ (c = 4 ∧ 41 ≤ κ)`. -/
private lemma dom_sparse_3k_plus_c_hamiltonian [DecidableRel G.Adj]
    (hG : G.Connected) (hK5 : 5 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (htri : G.CliqueFree 3)
    (c : ℕ)
    (hc_K : (c = 2 ∧ 5 ≤ vertexConnectivity G) ∨
            (c = 3 ∧ 26 ≤ vertexConnectivity G) ∨
            (c = 4 ∧ 41 ≤ vertexConnectivity G))
    (hcard : Fintype.card V = 3 * vertexConnectivity G + c)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_contra hnoHam
  let K := vertexConnectivity G
  have h4k_sub1 : Fintype.card V ≤ 4 * K - 1 := by
    rcases hc_K with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  have hdom_all : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length = C.length → ∀ u v : V, u ∉ D → v ∉ D → ¬ G.Adj u v := by
    intro D hD hDlen
    exact OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.dominating_longest_cycle_of_card_le_four_mul_sub_one
      hG htri hK5 h4k_sub1 D hD (by omega) (fun E hE => (hCmax E hE).trans (by omega))
  let W := univ \ C.toFinset
  have hCW_card : C.length + W.card = Fintype.card V := by
    have h1 : C.toFinset.card + W.card = Fintype.card V := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      have := card_le_univ C.toFinset; omega
    rwa [List.toFinset_card_of_nodup hC.2.1] at h1
  have hW_ge2 : 2 ≤ W.card := by
    by_contra! hlt
    by_cases hW0 : W.card = 0
    · exact hnoHam (hamiltonian_of_list_chain C ⟨by intro h; rw [h] at hC; exact absurd hC.1 (by simp), hC.2.1, hC.2.2.1⟩ (by omega))
    · have hW1 : W.card = 1 := by omega
      obtain ⟨w0, hw0_eq⟩ := card_eq_one.mp hW1
      have hw0_notC : w0 ∉ C := fun h => by
        have hm : w0 ∈ W := hw0_eq.symm ▸ mem_singleton_self w0
        exact (mem_sdiff.mp hm).2 (List.mem_toFinset.mpr h)
      have hdeg : 0 < (G.neighborFinset w0).card :=
        lt_of_lt_of_le (by omega) (connectivity_le_neighbor_card w0)
      obtain ⟨x, hxN⟩ := Finset.card_pos.mp hdeg
      have hxC : x ∈ C := by
        by_contra hxnotC
        have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_univ x, by simpa [List.mem_toFinset] using hxnotC⟩
        rw [hw0_eq, mem_singleton] at hxW
        exact G.loopless.irrefl w0 (hxW ▸ (G.mem_neighborFinset w0 x).mp hxN)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxC
      let A := cycleArc C idx
      have hAp := cycleArc_isSimplePath hC hidx
      have hAlen : A.length = C.length := cycleArc_length (by omega)
      have hw0_notA : w0 ∉ A := fun h => hw0_notC (mem_cycleArc.mp h)
      have hch : (w0 :: A).IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
        have hy' : y = A.head hAp.1 := by rw [List.head?_eq_some_head hAp.1] at hy; exact (Option.some.inj hy).symm
        rw [hy', cycleArc_head hidx hAp.1]; exact (G.mem_neighborFinset w0 _).mp hxN, hAp.2.2⟩
      exact hnoHam (hamiltonian_of_list_chain (w0 :: A)
        ⟨List.cons_ne_nil w0 A, List.nodup_cons.mpr ⟨hw0_notA, hAp.2.1⟩, hch⟩ (by simp [hAlen]; omega))
  obtain ⟨w, hwW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  have hw : w ∉ C := fun h => (mem_sdiff.mp hwW).2 (List.mem_toFinset.mpr h)
  have hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v := hdom_all C hC rfl
  obtain ⟨X, Y, hXsub, hYsub, hdisjXY, hwX, hwY, hNsub, hYiff, hW1b, hW2a, hW2b, hW2', hW3, hHop⟩ :=
    OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.woodall_fixed_point_properties_of_dom
      C hC hCmax hdom_all w hw
  have hR2_ex := exists_size2_segment_of_dom_le_three_mul_add_four hK5 htri ht htough
    (by rcases hc_K with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) C hC hdom w hw hW_ge2 hnoHam
    X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW2' hHop
  let W' := W.erase w
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let R2 := IX_S.filter (fun i => segLen C X i = 2)
  let R3 := IX_S.filter (fun i => segLen C X i = 3)
  let R4 := IX_S.filter (fun i => 4 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  have hR2_ne : R2.Nonempty := by
    obtain ⟨i0, hi0X, hi02⟩ := hR2_ex
    exact ⟨i0, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i0, hi0X⟩, by omega⟩, hi02⟩⟩
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hX2 : 2 ≤ X.card := by omega
  obtain ⟨hIX_c, _, hIX_sum, hS_eq, hS_c, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX.card = X.card at hIX_c
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_c
  change ∀ i ∈ IX_S, _ at hends
  have hr2 : 2 ≤ IX_S.card := by
    have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS => (mem_sdiff.mp hS).2 (mem_union_left Y hx)
    have hdisjYS : Disjoint Y S := Finset.disjoint_left.mpr fun y hy hS => (mem_sdiff.mp hS).2 (mem_union_right X hy)
    have hwS : w ∉ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)
    have hSne : S.Nonempty := by
      obtain ⟨i0, hi0R2⟩ := id hR2_ne
      exact ⟨segL C i0, hS_eq.symm ▸ mem_biUnion.mpr ⟨i0, (mem_filter.mp hi0R2).1, (hends i0 (mem_filter.mp hi0R2).1).1⟩⟩
    have h2 := two_le_seg_count_of_one_tough htough X Y S w (Finset.card_pos.mp (by omega))
      hdisjXY hdisjXS hdisjYS hwX hwY hwS hNsub (fun _ => hSne) (by omega)
    omega
  have hC_part : X.card + Y.card + S.card = C.length := by
    have hXY_sub : X ∪ Y ⊆ C.toFinset := union_subset hXsub hYsub
    have h1 : (X ∪ Y).card + S.card = C.toFinset.card := by
      rw [card_sdiff_of_subset hXY_sub]; exact Nat.add_sub_of_le (card_le_card hXY_sub)
    rw [card_union_of_disjoint hdisjXY, List.toFinset_card_of_nodup hC.2.1] at h1; exact h1
  have hn : X.card + Y.card + S.card + W.card = 3 * K + c := by omega
  have hs_lb : 3 * IX_S.card ≤ S.card + R2.card := by
    rw [hS_c]
    have hR2_eq : R2.card = ∑ j ∈ IX_S, if segLen C X j = 2 then 1 else 0 := by rw [← card_filter]
    rw [hR2_eq, ← sum_add_distrib]
    calc 3 * IX_S.card = ∑ _j ∈ IX_S, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ IX_S, (segLen C X j + if segLen C X j = 2 then 1 else 0) := sum_le_sum fun j hj => by
          have h2 := (mem_filter.mp hj).2
          by_cases h2' : segLen C X j = 2
          · rw [if_pos h2', h2']
          · rw [if_neg h2']; omega
  let eXS := ∑ u ∈ S, (G.neighborFinset u ∩ X).card
  let eXW := ∑ u ∈ W', (G.neighborFinset u ∩ X).card
  let eWS := ∑ u ∈ W', (G.neighborFinset u ∩ S).card
  let eXS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)
  let eWS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)
  let autoLoss := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
  have heX_ub : eXS + eXW ≤ IX_S.card * K + (X.card - K) :=
    eXS_add_eXW_le htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
  have hDS : 2 * (Y.card + 1) * IX_S.card ≤ eXS + 2 * (Y.card + 1) * (X.card - K) :=
    double_star_eXS_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
  have hW'_card : W'.card = W.card - 1 := card_erase_of_mem hwW
  have heW_lb : (W.card - 1) * K ≤ eXW + eWS := by
    rw [← hW'_card]
    calc W'.card * K = ∑ _u ∈ W', K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ W', ((G.neighborFinset u ∩ X).card + (G.neighborFinset u ∩ S).card) := sum_le_sum fun u hu => by
          have hu_notC : u ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hu).2).2 (List.mem_toFinset.mpr h)
          have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S) := by
            intro z hz
            by_cases hzC : z ∈ C.toFinset
            · by_cases hzX : z ∈ X
              · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩)
              · have hznotY : z ∉ Y := fun hy =>
                  hu_notC (List.mem_toFinset.mp (hXsub (hNsub z (mem_insert_of_mem hy)
                    ((G.mem_neighborFinset z u).mpr ((G.mem_neighborFinset u z).mp hz).symm))))
                exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hznotY]⟩⟩)
            · exact (hdom u z hu_notC (fun h => hzC (List.mem_toFinset.mpr h)) ((G.mem_neighborFinset u z).mp hz)).elim
          exact (connectivity_le_neighbor_card u).trans ((card_le_card hsub).trans (card_union_le _ _))
      _ = eXW + eWS := sum_add_distrib
  have hMantel : 2 * K * S.card ≤ 2 * eXS + S.card * S.card + 2 * eWS :=
    mantel_S_bound htri C w X Y hNsub
  -- Auto-loss bounds (from any `i0 ∈ R2`).
  obtain ⟨i0, hi0R2⟩ := id hR2_ne
  have hi0S := (mem_filter.mp hi0R2).1
  have hi0X : C[i0.val]'i0.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi0S).1).2
  have hi02 : segLen C X i0 = 2 := (mem_filter.mp hi0R2).2
  have hal_raw := size2_seg_auto_loss_bounds C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b i0 hi0X hi02
  have hauto_erase0 : ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) = autoLoss := by
    have h := add_sum_erase IX_S (fun j => (2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) hi0S
    have h0 : (2 * segLen C X i0 - 2) - (segLen C X i0 + segLen C X i0 % 2) = 0 := by rw [hi02]
    rw [h0, zero_add] at h; exact h
  have hauto : S.card + R2.card ≤ 3 * IX_S.card + autoLoss := by
    have h : S.card + R2.card ≤ 3 * IX_S.card +
        ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) := hal_raw.1
    rw [hauto_erase0] at h; exact h
  have h2R4_le : 2 * R4.card ≤ autoLoss := by
    have h : 2 * R4.card ≤
        ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) := hal_raw.2.1
    rw [hauto_erase0] at h; exact h
  have hauto_even : Even autoLoss := by
    have h : Even (∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))) := hal_raw.2.2
    rw [hauto_erase0] at h; exact h
  -- `t = 2` vs `t ≥ 3` parameters (`b, wTerm, slack`) and `eWS` / `eWS2` bounds.
  have ht2_zero : W.card = 2 → ∀ i ∈ R2,
      (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card = 0 := by
    intro hW2 i hiR2
    have hW'1 : W'.card = 1 := by omega
    obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp hW'1
    have hw2_mem : w2 ∈ W' := hw2_eq.symm ▸ mem_singleton_self w2
    have hno := t2_no_w2_seg_ends C hC w w2
      (fun h => (mem_sdiff.mp (mem_erase.mp hw2_mem).2).2 (List.mem_toFinset.mpr h))
      (mem_erase.mp hw2_mem).1 (by omega) hnoHam X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hHop i
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2 (by rw [(mem_filter.mp hiR2).2])
    rw [hw2_eq]
    have h1 : G.neighborFinset (segL C i) ∩ {w2} = ∅ := by
      ext z; simp only [mem_inter, G.mem_neighborFinset, mem_singleton, notMem_empty, iff_false]
      rintro ⟨ha, rfl⟩; exact hno.1 ha.symm
    have h2 : G.neighborFinset (segR C X i) ∩ {w2} = ∅ := by
      ext z; simp only [mem_inter, G.mem_neighborFinset, mem_singleton, notMem_empty, iff_false]
      rintro ⟨ha, rfl⟩; exact hno.2 ha.symm
    rw [h1, h2]; simp
  have heWS_t2 : W.card = 2 → eWS ≤ S.card - 2 * IX_S.card := by
    intro hW2
    have hW'1 : W'.card = 1 := by omega
    obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp hW'1
    have hw2_mem : w2 ∈ W' := hw2_eq.symm ▸ mem_singleton_self w2
    rw [show eWS = (G.neighborFinset w2 ∩ S).card by dsimp only [eWS]; rw [hw2_eq, sum_singleton]]
    have hsub : G.neighborFinset w2 ∩ S ⊆ IX_S.biUnion (fun i => (openArc C X i).erase (segL C i) |>.erase (segR C X i)) := by
      intro z hz
      obtain ⟨hzw2, hzS⟩ := mem_inter.mp hz
      obtain ⟨i, hiS, hzi⟩ := mem_biUnion.mp (hS_eq ▸ hzS)
      have hno := t2_no_w2_seg_ends C hC w w2
        (fun h => (mem_sdiff.mp (mem_erase.mp hw2_mem).2).2 (List.mem_toFinset.mpr h))
        (mem_erase.mp hw2_mem).1 (by omega) hnoHam X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hHop i
        (mem_filter.mp (mem_filter.mp hiS).1).2 (mem_filter.mp hiS).2
      exact mem_biUnion.mpr ⟨i, hiS, mem_erase.mpr ⟨fun e => hno.2 (e ▸ (G.mem_neighborFinset w2 z).mp hzw2),
        mem_erase.mpr ⟨fun e => hno.1 (e ▸ (G.mem_neighborFinset w2 z).mp hzw2), hzi⟩⟩⟩
    calc (G.neighborFinset w2 ∩ S).card
        ≤ ∑ i ∈ IX_S, ((openArc C X i).erase (segL C i) |>.erase (segR C X i)).card :=
            (card_le_card hsub).trans card_biUnion_le
      _ = ∑ i ∈ IX_S, (segLen C X i - 2) := sum_congr rfl fun i hiS => by
          rw [card_erase_of_mem (mem_erase.mpr ⟨(hends i hiS).2.2.1.symm, (hends i hiS).2.1⟩),
            card_erase_of_mem (hends i hiS).1, openArc_card hC.2.1 hXsub hX2 i]; omega
      _ = S.card - 2 * IX_S.card := by
          have hadd : (∑ i ∈ IX_S, (segLen C X i - 2)) + 2 * IX_S.card = S.card := by
            rw [hS_c, show 2 * IX_S.card = ∑ _i ∈ IX_S, 2 by rw [sum_const, smul_eq_mul, mul_comm], ← sum_add_distrib]
            exact sum_congr rfl fun i hiS => Nat.sub_add_cancel (mem_filter.mp hiS).2
          omega
  have heWS_t3 : eWS ≤ (W.card - 1) * (S.card - 2 * IX_S.card + 2) := by
    rw [← hW'_card]
    calc eWS = ∑ u ∈ W', (G.neighborFinset u ∩ S).card := rfl
      _ ≤ ∑ _u ∈ W', (S.card - 2 * IX_S.card + 2) := sum_le_sum fun u hu => by
          have h : (G.neighborFinset u ∩ S).card ≤ 2 + (S.card - 2 * IX_S.card) :=
            (w'_hits_at_most_two_ends C hC w X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2').2 u hu
          omega
      _ = W'.card * (S.card - 2 * IX_S.card + 2) := by rw [sum_const, smul_eq_mul]
  have heWS2_ub_2t : eWS2 ≤ 2 * (W.card - 1) := by
    rw [← hW'_card]
    exact eWS2_le_two_mul_W' C hC w X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2'
  -- Universal per-segment slack inequality on every `i ∈ R2`.
  have hbal_every_R2 : ∀ i ∈ R2,
      2 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      2 * (W'.card - ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)) +
      autoLoss +
      (∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
             (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
      2 * (X.card - K) ≤ 2 * c ∧
      (G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card ≤ X.card ∧
      (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card ≤ W'.card ∧
      Disjoint (G.neighborFinset (segL C i)) (G.neighborFinset (segR C X i)) ∧
      (∀ j ∈ IX_S.erase i,
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
          segLen C X j + segLen C X j % 2 ∧
        (2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
            segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
          (G.Adj (segL C i) (segL C j) ∨ G.Adj (segR C X i) (segL C j)) ∧
          (G.Adj (segL C i) (segR C X j) ∨ G.Adj (segR C X i) (segR C X j)))) := by
    intro i hiR2
    have hiS := (mem_filter.mp hiR2).1
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
    have hi2 : segLen C X i = 2 := (mem_filter.mp hiR2).2
    obtain ⟨hdisj_ab, hXub, hWub, hseg_ub, h4K, htot⟩ :=
      size2_seg_balance hK5 htri C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3 i hiX hi2
    change 4 * K ≤ 2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
      2 * ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) + 4 +
      ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card) at h4K
    change 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) =
      2 * (Fintype.card V - X.card) at htot
    change ∀ j ∈ IX_S.erase i, _ at hseg_ub
    change (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card ≤ W'.card at hWub
    have hauto_erase : ∑ j ∈ IX_S.erase i, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) = autoLoss := by
      have h := add_sum_erase IX_S (fun j => (2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) hiS
      have h0 : (2 * segLen C X i - 2) - (segLen C X i + segLen C X i % 2) = 0 := by rw [hi2]
      rw [h0, zero_add] at h; exact h
    have hsplit1 : ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) =
        autoLoss + ∑ j ∈ IX_S.erase i, (segLen C X j + segLen C X j % 2) := by
      rw [← hauto_erase, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => by have := (mem_filter.mp (mem_erase.mp hj).2).2; omega
    have hsplit2 : (∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
        ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
        ∑ j ∈ IX_S.erase i, (segLen C X j + segLen C X j % 2) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => Nat.sub_add_cancel (hseg_ub j hj).1
    have hXleV : X.card ≤ Fintype.card V := by rw [← card_univ]; exact card_le_univ X
    exact ⟨by omega, hXub, hWub, hdisj_ab, hseg_ub⟩
  -- Define `b, wTerm, slack` uniformly across `t = 2` and `t ≥ 3`.
  let b : ℕ := if W.card = 2 then 0 else 2
  let wTerm : ℕ := if W.card = 2 then 0 else W.card - 1
  have hslack_raw : autoLoss + 2 * (X.card - K) + (if W.card = 2 then 2 else 0) ≤ 2 * c := by
    have h0 := (hbal_every_R2 i0 hi0R2).1
    by_cases hW2 : W.card = 2
    · have hdw0 := ht2_zero hW2 i0 hi0R2
      have hW'1 : W'.card = 1 := by omega
      simp only [if_pos hW2]; omega
    · simp only [if_neg hW2]; omega
  let slack : ℕ := 2 * c - 2 * (X.card - K) - (if W.card = 2 then 2 else 0)
  have hb_base : (W.card = 2 ∧ b = 0) ∨ (3 ≤ W.card ∧ b = 2) := by
    by_cases hW2 : W.card = 2
    · exact Or.inl ⟨hW2, by simp [b, hW2]⟩
    · exact Or.inr ⟨by omega, by simp [b, hW2]⟩
  have heWS_ub : eWS ≤ (W.card - 1) * (S.card - 2 * IX_S.card + b) := by
    by_cases hW2 : W.card = 2
    · have h := heWS_t2 hW2; simp [b, hW2]; omega
    · simp [b, hW2]; exact heWS_t3
  -- Branch 1: `R2.card ≤ 2 * (X.card - K)`.
  by_cases hr2_small : R2.card ≤ 2 * (X.card - K)
  · have hc_K_weak : (c = 2 ∧ 5 ≤ K) ∨ (c = 3 ∧ 10 ≤ K) ∨ (c = 4 ∧ 22 ≤ K) := by
      rcases hc_K with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
    exact r2_le_2d_kill_arith K c X.card Y.card IX_S.card S.card W.card R2.card
      eXS eXW eWS b autoLoss hc_K_weak hK_le_X hr2 hIX_sum hW_ge2
      (Finset.card_pos.mpr hR2_ne) (card_le_card (filter_subset _ _)) hr2_small
      hn hs_lb hb_base hslack_raw hauto heX_ub hDS heW_lb heWS_ub hMantel
  -- Branch 2: `2 * (X.card - K) < R2.card`.
  have hr2_gt_2d : 2 * (X.card - K) < R2.card := by omega
  -- Special fast-path: `c = 2, t = 2, d = 0`.
  by_cases hc2_t2d0 : c = 2 ∧ W.card = 2 ∧ X.card = K
  · exact c2_t2_d0_kill hK5 htri ht C hC hCmax hnoHam w hw X Y hXsub hYsub hdisjXY hwX hwY
      hNsub hYiff hW1b hW2a hW2b hW3 hHop hdom (by rw [hc2_t2d0.1] at hcard; exact hcard)
      hc2_t2d0.2.1 hc2_t2d0.2.2 hR2_ne
  -- Common `good_R2`, `minDw`, `minDwG`, `hJoint`, `hNonR2_a`, `hNonR2_b` bounds.
  have hbal_sl : ∀ i ∈ R2,
      2 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      2 * (wTerm - ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)) +
      autoLoss +
      (∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
             (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤ slack ∧
      (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card ≤ wTerm := by
    intro i hiR2
    have h0 := hbal_every_R2 i hiR2
    by_cases hW2 : W.card = 2
    · have hdw0 := ht2_zero hW2 i hiR2
      have hW'1 : W'.card = 1 := by omega
      dsimp only [wTerm, slack]; simp only [if_pos hW2]
      exact ⟨by omega, by omega⟩
    · dsimp only [wTerm, slack]; simp only [if_neg hW2]
      exact ⟨by omega, by omega⟩
  obtain ⟨iMin, hiMinR2, hmin_pig⟩ := pigeonhole_finset_min R2 hR2_ne
    (fun i => (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)
  let minDw := (G.neighborFinset (segL C iMin) ∩ W').card + (G.neighborFinset (segR C X iMin) ∩ W').card
  have hminDw_le : minDw ≤ wTerm := (hbal_sl iMin hiMinR2).2
  have hslack_ge : autoLoss + 2 * (wTerm - minDw) ≤ slack := by have := (hbal_sl iMin hiMinR2).1; omega
  let goodR2 := R2.filter (fun i => G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt))
  have hgoodR2_card : R2.card - 2 * (X.card - K) ≤ goodR2.card := by
    let Mw := X \ G.neighborFinset w
    have hMw_card : Mw.card ≤ X.card - K := by
      rw [card_sdiff_of_subset (hNsub w (mem_insert_self w Y))]
      have := connectivity_le_neighbor_card (G := G) w; omega
    let BL := R2.filter (fun i => C[i.val]'i.isLt ∈ Mw)
    let BR := R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ Mw)
    have hsub : R2 \ goodR2 ⊆ BL ∪ BR := by
      intro i hi
      have hiR2 := (mem_sdiff.mp hi).1
      have hiX := (mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2
      have hnxX := (arcLen_spec hXsub hX2 i).2.2.1
      have hnot : ¬ (G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt)) :=
        fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiR2, h⟩)
      by_cases h1 : G.Adj w (C[i.val]'i.isLt)
      · exact mem_union_right _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr ⟨hnxX, fun h => hnot ⟨h1, (G.mem_neighborFinset w _).mp h⟩⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr ⟨hiX, fun h => h1 ((G.mem_neighborFinset w _).mp h)⟩⟩)
    have hBL : BL.card ≤ Mw.card := by
      rw [← card_image_of_injOn (fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))]
      exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    have hBR : BR.card ≤ Mw.card := by
      rw [← card_image_of_injOn (fun a ha b hb h => nextX_injOn hXsub hX2
        (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
        (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)))]
      exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    have hdiff : (R2 \ goodR2).card ≤ 2 * Mw.card :=
      (card_le_card hsub).trans ((card_union_le BL BR).trans (by omega))
    have hgsub : goodR2 ⊆ R2 := filter_subset _ _
    rw [card_sdiff_of_subset hgsub] at hdiff
    have hle := card_le_card hgsub
    omega
  have hgoodR2_ne : goodR2.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨iG, hiG_mem, hiG_pig⟩ := pigeonhole_finset_min goodR2 hgoodR2_ne
    (fun i => (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)
  let minDwG := (G.neighborFinset (segL C iG) ∩ W').card + (G.neighborFinset (segR C X iG) ∩ W').card
  have hiG_R2 : iG ∈ R2 := (mem_filter.mp hiG_mem).1
  have hpig_g : (R2.card - 2 * (X.card - K)) * minDwG ≤ eWS2 :=
    (Nat.mul_le_mul_right minDwG hgoodR2_card).trans
      (hiG_pig.trans (sum_le_sum_of_subset (filter_subset _ _)))
  have hminDwG_le : minDwG ≤ wTerm := (hbal_sl iG hiG_R2).2
  have hrem_g : autoLoss + 2 * (wTerm - minDwG) ≤ slack := by have := (hbal_sl iG hiG_R2).1; omega
  have hr_r2_ub : 2 * (IX_S.card - R2.card) + autoLoss + 4 * (wTerm - minDwG) ≤ 2 * slack := by
    have hIX_split : R2.card + R3.card + R4.card = IX_S.card := by
      have h23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have h234 : Disjoint (R2 ∪ R3) R4 := Finset.disjoint_left.mpr fun i h1 h2 => by
        have h4 := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
      have hunion : (R2 ∪ R3) ∪ R4 = IX_S := by
        ext i; simp only [R2, R3, R4, mem_union, mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hi; have h2 := (mem_filter.mp hi).2
          by_cases h2' : segLen C X i = 2
          · exact Or.inl (Or.inl ⟨hi, h2'⟩)
          · by_cases h3' : segLen C X i = 3
            · exact Or.inl (Or.inr ⟨hi, h3'⟩)
            · exact Or.inr ⟨hi, by omega⟩
      rw [← card_union_of_disjoint h23, ← card_union_of_disjoint h234, hunion]
    have hiG_S := (mem_filter.mp hiG_R2).1
    have hiG_X := (mem_filter.mp (mem_filter.mp hiG_S).1).2
    have hiG_2 := (mem_filter.mp hiG_R2).2
    have h3 : 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C iG) ∩ X).card + (G.neighborFinset (segR C X iG) ∩ X).card)) +
        ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C iG) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X iG) ∩ openArc C X j).card)) :=
      size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b iG hiG_X hiG_2
        (mem_filter.mp hiG_mem).2.1 (mem_filter.mp hiG_mem).2.2
        (hbal_every_R2 iG hiG_R2).2.2.2.2 (hbal_every_R2 iG hiG_R2).2.2.2.1
    have hR3_sub : R3 ⊆ IX_S.erase iG := fun j hj => mem_erase.mpr
      ⟨fun e => by subst e; have := (mem_filter.mp hj).2; omega, (mem_filter.mp hj).1⟩
    have hle_loss : ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C iG) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X iG) ∩ openArc C X j).card)) ≤
        ∑ j ∈ IX_S.erase iG, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C iG) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X iG) ∩ openArc C X j).card)) := sum_le_sum_of_subset hR3_sub
    have hbalG := (hbal_sl iG hiG_R2).1
    omega
  have hJoint : 2 * R2.card * X.card + 2 * R2.card * wTerm + R2.card * autoLoss ≤
      2 * eXS2 + 2 * eWS2 + R2.card * slack := by
    have hper : ∀ i ∈ R2, 2 * X.card + 2 * wTerm + autoLoss ≤
        2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
        2 * ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) + slack := by
      intro i hi
      have h1 := (hbal_sl i hi).1
      have h2 := (hbal_sl i hi).2
      have h3 := (hbal_every_R2 i hi).2.1
      omega
    have hsum := sum_le_sum hper
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_const, sum_const, sum_const, sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_sum, ← mul_sum] at hsum
    dsimp only [eXS2, eWS2]
    have hm1 : R2.card * (2 * X.card) = 2 * R2.card * X.card := by ring
    have hm2 : R2.card * (2 * wTerm) = 2 * R2.card * wTerm := by ring
    linarith only [hsum, hm1, hm2]
  let U := IX_S \ R2
  have hU_card : U.card = IX_S.card - R2.card := card_sdiff_of_subset (filter_subset _ _)
  have heXS_split : eXS = eXS2 + ∑ u ∈ U.biUnion (openArc C X), (G.neighborFinset u ∩ X).card := by
    have hS_disj : (IX_S : Set (Fin C.length)).PairwiseDisjoint (openArc C X) := fun a ha b hb hne =>
      openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hne
    have hU_disj : Disjoint R2 U := disjoint_sdiff_self_right
    have hU_union : R2 ∪ U = IX_S := union_sdiff_of_subset (filter_subset _ _)
    dsimp only [eXS, eXS2]
    rw [hS_eq, sum_biUnion hS_disj, ← hU_union, sum_union hU_disj,
      sum_biUnion (hS_disj.subset (by rw [← hU_union]; exact subset_union_right))]
    congr 1
    refine sum_congr rfl fun i hiR2 => ?_
    have hi2 : segLen C X i = 2 := (mem_filter.mp hiR2).2
    have hLR : segL C i ≠ segR C X i := (hends i (mem_filter.mp hiR2).1).2.2.1
    have harc : openArc C X i = {segL C i, segR C X i} := by
      ext z; simp only [openArc, hi2, mem_image, Finset.mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
        rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl <;> [left; right] <;> simp [segL, segR, cycNext, hi2]
      · rintro (rfl | rfl)
        · exact ⟨1, ⟨by omega, by omega⟩, rfl⟩
        · exact ⟨2, ⟨by omega, by omega⟩, by simp [segR, hi2]⟩
    rw [harc, sum_pair hLR]
  have hnonR2 := non_r2_double_star_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY
    hNsub hYiff hW1b hX2 U sdiff_subset
  have hNonR2_a : eXS2 + 2 * (IX_S.card - R2.card) ≤ eXS := by
    have h1 : 2 * U.card ≤ ∑ u ∈ U.biUnion (openArc C X), (G.neighborFinset u ∩ X).card := hnonR2.1
    rw [heXS_split, ← hU_card]; linarith only [h1]
  have hNonR2_b : eXS2 + 2 * (Y.card + 1) * (IX_S.card - R2.card) ≤ eXS + 2 * (Y.card + 1) * (X.card - K) := by
    have h2 : 2 * (Y.card + 1) * U.card ≤
        (∑ u ∈ U.biUnion (openArc C X), (G.neighborFinset u ∩ X).card) + 2 * (Y.card + 1) * (X.card - K) := hnonR2.2
    rw [heXS_split, ← hU_card]; linarith only [h2]
  have heWS2_rt : eWS2 ≤ R2.card * (W.card - 1) := by
    calc eWS2 ≤ ∑ _i ∈ R2, W'.card := sum_le_sum fun i hi => (hbal_every_R2 i hi).2.2.1
      _ = R2.card * (W.card - 1) := by rw [sum_const, smul_eq_mul, hW'_card]
  have hb_full : (W.card = 2 ∧ b = 0 ∧ wTerm = 0 ∧ slack + 2 * (X.card - K) = 2 * c - 2 ∧ eWS2 = 0) ∨
      (3 ≤ W.card ∧ b = 2 ∧ wTerm = W.card - 1 ∧ slack + 2 * (X.card - K) = 2 * c ∧
        eWS2 ≤ 2 * (W.card - 1) ∧ eWS2 ≤ R2.card * (W.card - 1)) := by
    by_cases hW2 : W.card = 2
    · refine Or.inl ⟨hW2, by simp [b, hW2], by simp [wTerm, hW2], ?_, ?_⟩
      · dsimp only [slack]; simp only [if_pos hW2]; simp only [if_pos hW2] at hslack_raw; omega
      · dsimp only [eWS2]; exact sum_eq_zero fun i hi => ht2_zero hW2 i hi
    · refine Or.inr ⟨by omega, by simp [b, hW2], by simp [wTerm, hW2], ?_, heWS2_ub_2t, heWS2_rt⟩
      dsimp only [slack]; simp only [if_neg hW2]; simp only [if_neg hW2] at hslack_raw; omega
  have hws_grt : (W.card = 2 ∧ wTerm = 0 ∧ slack + 2 * (X.card - K) = 2 * c - 2) ∨
      (3 ≤ W.card ∧ wTerm = W.card - 1 ∧ slack + 2 * (X.card - K) = 2 * c) := by
    rcases hb_full with ⟨h1, _, h2, h3, _⟩ | ⟨h1, _, h2, h3, _, _⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  rcases hc_K with ⟨rfl, hK5'⟩ | ⟨rfl, hK26⟩ | ⟨rfl, hK41⟩
  · exact c2_non_t2d0_arith K X.card Y.card IX_S.card S.card W.card R2.card
      eXS eXS2 eXW eWS eWS2 b wTerm slack autoLoss minDw minDwG
      hK5' hK_le_X hr2 hIX_sum hW_ge2 (fun ⟨h1, h2⟩ => hc2_t2d0 ⟨rfl, h1, h2⟩)
      hr2_gt_2d (card_le_card (filter_subset _ _)) hn hs_lb hb_full
      hslack_ge hmin_pig hpig_g hminDw_le hminDwG_le hrem_g hauto hr_r2_ub
      heX_ub hDS hJoint hNonR2_a hNonR2_b heW_lb heWS_ub
  · obtain ⟨heWS2B_1, hmB_lb, hGRT⟩ := general_t_insertion_grt_bound hK5 htri C hC hnoHam w hw
      X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW2a hW2b hW3 3 wTerm slack hcard hW_ge2
      hws_grt ht2_zero
    exact c3_large_grt_arith K X.card Y.card IX_S.card S.card W.card R2.card
      eXS eXS2 eXW eWS eWS2 _ b wTerm slack autoLoss minDw minDwG _
      hK26 hK_le_X hr2 hIX_sum hW_ge2 hr2_gt_2d (card_le_card (filter_subset _ _))
      hn hs_lb hb_full hslack_ge hmin_pig hpig_g hminDw_le hminDwG_le hrem_g hauto hauto_even
      hr_r2_ub heX_ub hDS hJoint hNonR2_a hNonR2_b heW_lb heWS_ub heWS2B_1 hmB_lb hGRT
  · obtain ⟨heWS2B_1, hmB_lb, hGRT⟩ := general_t_insertion_grt_bound hK5 htri C hC hnoHam w hw
      X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW2a hW2b hW3 4 wTerm slack hcard hW_ge2
      hws_grt ht2_zero
    exact c4_large_grt_arith K X.card Y.card IX_S.card S.card W.card R2.card
      eXS eXS2 eXW eWS eWS2 _ b wTerm slack autoLoss minDw minDwG _
      hK41 hK_le_X hr2 hIX_sum hW_ge2 hr2_gt_2d (card_le_card (filter_subset _ _))
      hn hs_lb hb_full hslack_ge hmin_pig hpig_g hminDw_le hminDwG_le hrem_g hauto hauto_even
      hr_r2_ub heX_ub hDS hJoint hNonR2_a hNonR2_b heW_lb heWS_ub heWS2B_1 hmB_lb hGRT



/-- Every connected, 1-tough, triangle-free graph `G` with `5 ≤ κ(G)`, `tree(G) - 2 ≤ κ(G)`,
`|V| = 3 * κ(G) + 2`, and a longest cycle of length `≥ 2 * κ(G)` has a Hamiltonian path. -/
theorem hamiltonian_path_of_card_eq_three_mul_add_two_of_dom [DecidableRel G.Adj]
    (hG : G.Connected) (hK5 : 5 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = 3 * vertexConnectivity G + 2)
    (C : List V)
    (hC : 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧ ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h))
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian :=
  dom_sparse_3k_plus_c_hamiltonian hG hK5 ht htough htri 2 (Or.inl ⟨rfl, hK5⟩) hcard C hC hCge hCmax

/-- Every connected, 1-tough, triangle-free graph `G` with `26 ≤ κ(G)`, `tree(G) - 2 ≤ κ(G)`,
`|V| = 3 * κ(G) + 3`, and a longest cycle of length `≥ 2 * κ(G)` has a Hamiltonian path. -/
theorem hamiltonian_path_of_card_eq_three_mul_add_three_of_dom_large [DecidableRel G.Adj]
    (hG : G.Connected) (hK26 : 26 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = 3 * vertexConnectivity G + 3)
    (C : List V)
    (hC : 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧ ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h))
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian :=
  dom_sparse_3k_plus_c_hamiltonian hG (by omega) ht htough htri 3 (Or.inr (Or.inl ⟨rfl, hK26⟩))
    hcard C hC hCge hCmax

/-- Every connected, 1-tough, triangle-free graph `G` with `41 ≤ κ(G)`, `tree(G) - 2 ≤ κ(G)`,
`|V| = 3 * κ(G) + 4`, and a longest cycle of length `≥ 2 * κ(G)` has a Hamiltonian path. -/
theorem hamiltonian_path_of_card_eq_three_mul_add_four_of_dom_large [DecidableRel G.Adj]
    (hG : G.Connected) (hK41 : 41 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = 3 * vertexConnectivity G + 4)
    (C : List V)
    (hC : 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧ ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h))
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian :=
  dom_sparse_3k_plus_c_hamiltonian hG (by omega) ht htough htri 4 (Or.inr (Or.inr ⟨rfl, hK41⟩))
    hcard C hC hCge hCmax

end

/-- Finite residual of the `r_2 ≥ 1` boundary in the dominating sparse 1-tough regime:
`(|V| = 3 * κ + 3 ∧ 5 ≤ κ ≤ 25) ∨ (|V| = 3 * κ + 4 ∧ 5 ≤ κ ≤ 40)`,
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
    ((Fintype.card V = 3 * vertexConnectivity G + 3 ∧ vertexConnectivity G ≤ 25) ∨
     (Fintype.card V = 3 * vertexConnectivity G + 4 ∧ vertexConnectivity G ≤ 40)) →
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

/-- High dominating sparse 1-tough compact regime (`6 ≤ κ`, `3 * κ + 5 ≤ |V| ≤ 4 * κ - 1`),
equipped with a dominating longest simple cycle of length `≥ 2 * κ`. -/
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
    3 * vertexConnectivity G + 5 ≤ Fintype.card V →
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

theorem main : H1 → H2 →
    OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro hfin hhigh V _ _ G hG hGc hk5 halpha ht htough hbi htri hdiam hds hlo hhi hc5 hCex
  obtain ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩ := hCex
  have hCmax' : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length := fun D hD => hCmax D hD.1 hD.2.1 hD.2.2.1 hD.2.2.2
  by_cases h3k2 : Fintype.card V = 3 * vertexConnectivity G + 2
  · exact hamiltonian_path_of_card_eq_three_mul_add_two_of_dom hG hk5 ht htough htri h3k2
      C ⟨hC1, hC2, hC3, hC4⟩ hCge hCmax'
  · by_cases h3k3 : Fintype.card V = 3 * vertexConnectivity G + 3
    · by_cases hk26 : 26 ≤ vertexConnectivity G
      · exact hamiltonian_path_of_card_eq_three_mul_add_three_of_dom_large hG hk26 ht htough htri h3k3
          C ⟨hC1, hC2, hC3, hC4⟩ hCge hCmax'
      · exact hfin G hG hGc hk5 halpha ht htough hbi htri hdiam hds
          (Or.inl ⟨h3k3, by omega⟩) hc5 ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩
    · by_cases h3k4 : Fintype.card V = 3 * vertexConnectivity G + 4
      · by_cases hk41 : 41 ≤ vertexConnectivity G
        · exact hamiltonian_path_of_card_eq_three_mul_add_four_of_dom_large hG hk41 ht htough htri h3k4
            C ⟨hC1, hC2, hC3, hC4⟩ hCge hCmax'
        · exact hfin G hG hGc hk5 halpha ht htough hbi htri hdiam hds
            (Or.inr ⟨h3k4, by omega⟩) hc5 ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩
      · exact hhigh G hG hGc hk5 halpha ht htough hbi htri hdiam hds (by omega) hhi hc5
          ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
