import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2

/-! A maximum-degree split for the 25-vertex triangle-free cut bound. -/

namespace Erdos23HighDegree

open Finset SimpleGraph
open scoped Classical

-- The large-independent-set argument and its counting lemmas are adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cecfaa30a3a051bed13c56bb1654a58f893f4778/reductions/Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R3.lean (via LTS Wiki)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem num_twelve : ∀ (e : Fin 67) (h : Fin 13) (K : Fin 67),
    26 ≤ e.val → K.val ≤ e.val → K.val ≤ h.val * (12-h.val) →
    4*(e.val-K.val) ≤ (12-h.val)^2 →
    12*e.val+13*min K.val (h.val*(12-h.val)-K.val) <
      312+K.val^2 / max 1 h.val+(2*e.val-K.val)^2/max 1 (12-h.val) := by
  decide +kernel

private theorem turan_small : ∀ t : Fin 13,
    4 * ((t.val^2-(t.val%2)^2)*(2-1)/(2*2)+(t.val%2).choose 2) ≤ t.val^2 := by
  decide +kernel

open scoped Classical in
private theorem indep_degree_internal_exact {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (tf : B.CliqueFree 3) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) (small : Iᶜ.card ≤ 12) :
    let K := ∑ i ∈ I, B.degree i
    B.edgeFinset.card = K + (B.induce (Iᶜ : Finset V)).edgeFinset.card ∧
      4*(B.edgeFinset.card-K) ≤ Iᶜ.card^2 := by
  classical
  let H := B.between (I : Set V) (Iᶜ : Finset V)
  have disj : Disjoint (I : Set V) (Iᶜ : Finset V) := by
    rw [Finset.coe_compl]; exact disjoint_compl_right
  have hb : H.IsBipartiteWith I (Iᶜ : Finset V) := between_isBipartiteWith disj
  have hs : H ≤ B := between_le
  have same (x : V) (hx : x ∈ I) : H.degree x = B.degree x := by
    rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [mem_neighborFinset]
    exact ⟨fun h => hs h,fun h => ⟨h,Or.inl ⟨hx,mem_compl.mpr (fun hy => ind x hx y hy h)⟩⟩⟩
  have kept : (∑ x ∈ I, B.degree x) = H.edgeFinset.card := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hb]
    exact sum_congr rfl (fun x h => (same x h).symm)
  let T := Iᶜ
  let D := B.induce (T : Set V)
  have omitted : B.edgeFinset \ H.edgeFinset ⊆
      D.edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨xy,nh⟩ := mem_sdiff.mp he
      have adj : B.Adj x y := by simpa using xy
      have notBetween : ¬H.Adj x y := by simpa using nh
      have xt : x ∈ T := by
        apply mem_compl.mpr
        intro xi
        exact notBetween ⟨adj,Or.inl ⟨xi, mem_compl.mpr (fun yi => ind x xi y yi adj)⟩⟩
      have yt : y ∈ T := by
        apply mem_compl.mpr
        intro yi
        exact notBetween ⟨adj,Or.inr ⟨mem_compl.mpr (fun xi => ind x xi y yi adj),yi⟩⟩
      refine mem_map.mpr ⟨s(⟨x,xt⟩, ⟨y,yt⟩), ?_, by simp⟩
      exact mem_edgeFinset.mpr (show D.Adj ⟨x,xt⟩ ⟨y,yt⟩ from adj)
  have dc : D.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have dt := dc.card_edgeFinset_le (r:=2)
  have cardT : Fintype.card ↑(↑T : Set V) = T.card := by simp
  dsimp only at dt
  rw [cardT] at dt
  have numer : 4*((T.card^2-(T.card%2)^2)*(2-1)/(2*2)+(T.card%2).choose 2) ≤ T.card^2 :=
    turan_small ⟨T.card,by change Iᶜ.card < 13; omega⟩
  have all : B.edgeFinset \ H.edgeFinset =
      D.edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    refine le_antisymm omitted ?_
    intro z hz
    obtain ⟨e, he, rfl⟩ := mem_map.mp hz
    induction e using Sym2.ind with
    | h x y =>
      have xy : D.Adj x y := mem_edgeFinset.mp he
      apply mem_sdiff.mpr
      refine ⟨mem_edgeFinset.mpr (show B.Adj x y from xy), ?_⟩
      intro hx
      rcases (mem_edgeFinset.mp hx : H.Adj x y).2 with h | h
      · exact mem_compl.mp x.property h.1
      · exact mem_compl.mp y.property h.2
  have size := congrArg Finset.card all
  rw [card_map] at size
  change (B.edgeFinset \ H.edgeFinset).card = D.edgeFinset.card at size
  have part : (B.edgeFinset \ H.edgeFinset).card + H.edgeFinset.card = B.edgeFinset.card :=
    card_sdiff_add_card_eq_card (edgeFinset_mono hs)
  dsimp only
  rw [kept]
  change B.edgeFinset.card = H.edgeFinset.card + D.edgeFinset.card ∧ _
  refine ⟨by omega, ?_⟩
  have count : B.edgeFinset.card - H.edgeFinset.card = D.edgeFinset.card := by omega
  rw [count]
  exact (Nat.mul_le_mul_left 4 dt).trans numer

private theorem indep_degree_internal {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (tf : B.CliqueFree 3) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) (small : Iᶜ.card ≤ 12) :
    let K := ∑ i ∈ I, B.degree i
    K ≤ B.edgeFinset.card ∧ 4*(B.edgeFinset.card-K) ≤ Iᶜ.card^2 := by
  dsimp only
  obtain ⟨h, hb⟩ := indep_degree_internal_exact B tf I ind small
  exact ⟨by omega, hb⟩

open scoped Classical in
/-- For each independent neighbour set in a twelve-vertex core, sum the losses
from uniformly chosen neighbourhood cuts. The sum of degree squares counts
the retained core edges over all twelve choices. -/
theorem twelve_independent_bound {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (order : Fintype.card V = 12) (tf : B.CliqueFree 3)
    (many : 26 ≤ B.edgeFinset.card) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) :
    let k (x : V) := (I.filter (B.Adj x)).card
    12*B.edgeFinset.card + 13*(∑ x, min (k x) (I.card-k x)) <
      312+(∑ x, B.degree x ^ 2) := by
  classical
  let I' := Iᶜ
  let k (x : V) := (I.filter (B.Adj x)).card
  let K := ∑ i ∈ I, B.degree i
  let e := B.edgeFinset.card
  let s₁ := ∑ i ∈ I, B.degree i ^ 2
  let s₂ := ∑ i ∈ I', B.degree i ^ 2
  have partI : I.card + I'.card = 12 := by
    have bound := card_le_univ I
    rw [order] at bound
    simp only [I',card_compl,order]
    omega
  have cardI : I.card ≤ 12 := by omega
  have cardT : I'.card ≤ 12 := by omega
  have Tdef : I'.card = 12-I.card := by omega
  obtain ⟨Ke,em⟩ := indep_degree_internal B tf I ind cardT
  change K ≤ e at Ke
  change 4*(e-K) ≤ I'.card^2 at em
  have total : (∑ x, k x) = K := by
    simp only [k,card_filter,K]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← B.card_neighborFinset_eq_degree, B.neighborFinset_eq_filter, card_filter]
    exact sum_congr rfl (fun x _ => by simp only [adj_comm])
  have zeroI (x : V) (hx : x ∈ I) : k x = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr (ind x hx)
  have kt : (∑ x ∈ I', k x) = K := by
    have q := sum_add_sum_compl I k
    have z : (∑ x ∈ I, k x) = 0 := sum_eq_zero zeroI
    change _ + (∑ x ∈ I', k x) = _ at q
    omega
  have k_le (x : V) : k x ≤ I.card := card_filter_le _ _
  have capacity : K ≤ I.card*I'.card := by
    have q := sum_le_sum (s:=I') (fun x _ => k_le x)
    simpa [kt,Nat.mul_comm] using q
  have total_min : (∑ x, min (k x) (I.card-k x)) ≤ min K (I.card*I'.card-K) := by
    have L := sum_le_sum (s:=univ) (fun x _ => min_le_left (k x) (I.card-k x))
    rw [total] at L
    apply le_min L
    have z : (∑ x ∈ I, min (k x) (I.card-k x)) = 0 :=
      sum_eq_zero (fun x hx => by simp [zeroI x hx])
    have q := sum_add_sum_compl I (fun x => min (k x) (I.card-k x))
    change _ + (∑ x ∈ I', _) = _ at q
    have R := sum_le_sum (s:=I') (fun x _ => min_le_right (k x) (I.card-k x))
    have ksum : (∑ x ∈ I', ((I.card-k x)+k x)) = I'.card*I.card := by
      calc
        _ = ∑ _x ∈ I', I.card := sum_congr rfl (fun x _ => Nat.sub_add_cancel (k_le x))
        _ = _ := by simp
    rw [sum_add_distrib,kt,Nat.mul_comm] at ksum
    omega
  have ds := sum_add_sum_compl I (fun x => B.degree x)
  rw [B.sum_degrees_eq_twice_card_edges] at ds
  change K+(∑ x ∈ I', B.degree x)=2*e at ds
  have dT : (∑ x ∈ I', B.degree x) = 2*e-K := by omega
  have sqs := sum_add_sum_compl I (fun x => B.degree x ^ 2)
  change s₁+s₂ = _ at sqs
  have c₁ := sq_sum_le_card_mul_sum_sq (s:=I) (f:=fun x => B.degree x)
  have c₂ := sq_sum_le_card_mul_sum_sq (s:=I') (f:=fun x => B.degree x)
  rw [dT] at c₂
  change K^2 ≤ I.card*s₁ at c₁
  change _ ≤ I'.card*s₂ at c₂
  have divide (z h s : ℕ) (p : z ≤ h*s) : z / max 1 h ≤ s := by
    calc
      _ ≤ (max 1 h*s)/(max 1 h) := Nat.div_le_div_right (p.trans (Nat.mul_le_mul_right s (le_max_right 1 h)))
      _ = s := Nat.mul_div_cancel_left s (by positivity)
  have b₁ := divide _ _ _ c₁
  have b₂ := divide _ _ _ c₂
  have emax := B.card_edgeFinset_le_card_choose_two
  rw [order,show (12:ℕ).choose 2 = 66 by decide] at emax
  have ee : e < 67 := by change B.edgeFinset.card < 67; omega
  have num := num_twelve ⟨e,ee⟩ ⟨I.card,by omega⟩ ⟨K,by omega⟩ many Ke
    (Tdef ▸ capacity) (Tdef ▸ em)
  dsimp only at num
  rw [← Tdef] at num
  change 12*e+13*(∑ x, min (k x) (I.card-k x)) < _
  omega

open scoped Classical in
private theorem ordered_edges {V : Type*} [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj] :
    (∑ x, ∑ y, if B.Adj x y then 1 else 0) = 2*B.edgeFinset.card := by
  classical
  rw [← B.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  simp [← B.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.sum_boole]

lemma even_cost (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) :
    2 ∣ ∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0 := by
  classical
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ f i = f j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  exact ⟨M.edgeFinset.card, ordered_edges M⟩

open scoped Classical in
private theorem sum_innerLoss {V : Type*} [Fintype V] (B : SimpleGraph V) (tf : B.CliqueFree 3) :
    (∑ r, (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0)) + 2*(∑ x, B.degree x^2) = Fintype.card V*(2*B.edgeFinset.card) := by
  classical
  let leg (r x y : V) : ℕ := if B.Adj x y ∧ B.Adj r x then 1 else 0
  have point (r x y : V) :
      (if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then 1 else 0) + leg r x y + leg r y x =
      (if B.Adj x y then 1 else 0) := by
    have no : ¬(B.Adj x y ∧ B.Adj r x ∧ B.Adj r y) := fun ⟨xy,rx,ry⟩ =>
      tf {r,x,y} (is3Clique_triple_iff.mpr ⟨rx,ry,xy⟩)
    by_cases xy : B.Adj x y <;> by_cases rx : B.Adj r x <;> by_cases ry : B.Adj r y <;>
      simp_all [leg, adj_comm]
  have once (r : V) : (∑ x,∑ y, leg r x y) = ∑ x ∈ B.neighborFinset r, B.degree x := by
    rw [neighborFinset_eq_filter,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases rx : B.Adj r x
    · simp [leg,rx,← B.card_neighborFinset_eq_degree,neighborFinset_eq_filter,Finset.sum_boole]
    · simp [leg,rx]
  have byRoot (r : V) : (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0) + 2*(∑ x ∈ B.neighborFinset r, B.degree x) = 2*B.edgeFinset.card := by
    have e := ordered_edges B
    have sums := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ =>
      sum_congr (s₁:=(univ : Finset V)) rfl (fun y _ => point r x y))
    simp only [sum_add_distrib] at sums
    have swap : (∑ x,∑ y,leg r y x) = ∑ x,∑ y,leg r x y := sum_comm
    rw [swap,once] at sums
    change _ + _ + _ = _ at sums
    omega
  have transposed : (∑ r,∑ x ∈ B.neighborFinset r, B.degree x) = ∑ x, B.degree x^2 := by
    simp_rw [neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter,sum_const,smul_eq_mul,sq]
    congr 1
    rw [← B.card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    congr 1
    ext y
    simp [adj_comm]
  have total := sum_congr (s₁:=(univ : Finset V)) rfl (fun r _ => byRoot r)
  simp only [sum_add_distrib,← mul_sum,transposed,sum_const,card_univ,smul_eq_mul] at total
  rw [total]
  ring


private theorem extend_independent (G : SimpleGraph (Fin 25)) (A : Finset (Fin 25))
    (ind : ∀ a ∈ A, ∀ a' ∈ A, ¬ G.Adj a a') :
    let U := Aᶜ
    let B : SimpleGraph U := G.induce (U : Set (Fin 25))
    let I (a : A) : Finset U := univ.filter fun u => G.Adj (a : Fin 25) (u : Fin 25)
    ∀ (b : U → Bool),
      (∑ u : U,∑ z : U, if B.Adj u z ∧ b u = b z then 1 else 0) +
        2*(∑ a : A, min (((I a).filter (fun u => b u = true)).card)
          ((I a).card-((I a).filter (fun u => b u = true)).card)) < 52 →
      ∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then (1:ℕ) else 0) ≤ 50 := by
  classical
  dsimp only
  intro b bound
  let U := Aᶜ
  let B : SimpleGraph U := G.induce (U : Set (Fin 25))
  let I (a : A) : Finset U := univ.filter fun u => G.Adj (a : Fin 25) (u : Fin 25)
  have splitSum (w : Fin 25 → ℕ) :
      (∑ x, w x) = (∑ a : A,w a)+(∑ u : U,w u) := by
    rw [Finset.sum_coe_sort,Finset.sum_coe_sort]
    exact (sum_add_sum_compl A w).symm
  let k (a : A) := ((I a).filter (fun u => b u = true)).card
  let choice (a : A) := decide (k a ≤ (I a).card-k a)
  let col (x : Fin 25) := if ha : x ∈ A then choice ⟨x,ha⟩
    else b ⟨x,mem_compl.mpr ha⟩
  let f (x y : Fin 25) : ℕ := if G.Adj x y ∧ col x = col y then 1 else 0
  have ca (a : A) : col a = choice a := by simp [col,a.property]
  have cu (u : U) : col u = b u := by simp [col,mem_compl.mp u.property]
  have sym (x y : Fin 25) : f x y = f y x := by simp [f,adj_comm,eq_comm]
  have uu (u z : U) : f u z = (if B.Adj u z ∧ b u = b z then 1 else 0) := by
    simp [f,cu,B]
  have aa (a a' : A) : f a a' = 0 := by
    simp [f,ind a a.property a' a'.property]
  have red (a : A) : (∑ u : U, if G.Adj (a:Fin 25) (u:Fin 25) ∧ b u = true then 1 else 0) = k a := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext u
    simp [I]
  have blue (a : A) : (∑ u : U, if G.Adj (a:Fin 25) (u:Fin 25) ∧ b u = false then 1 else 0) =
      (I a).card-k a := by
    have q := Finset.card_filter_add_card_filter_not (fun u : U => b u = true) (s:=I a)
    have q' : (∑ u : U, if G.Adj (a:Fin 25) (u:Fin 25) ∧ b u = false then 1 else 0) =
        ((I a).filter (fun u => ¬b u = true)).card := by
      rw [← card_filter]
      apply congrArg Finset.card
      ext u
      simp [I]
    change k a + ((I a).filter (fun u => ¬b u = true)).card = (I a).card at q
    exact q'.trans (by rw [← q, Nat.add_sub_cancel_left])
  have towards (a : A) : (∑ u : U, f a u) = min (k a) ((I a).card-k a) := by
    by_cases pick : k a ≤ (I a).card-k a
    · have colA : choice a = true := by simp [choice,pick]
      simpa [f,ca,cu,colA,eq_comm (a:=true),min_eq_left pick] using red a
    · have colA : choice a = false := by simp [choice,pick]
      simpa [f,ca,cu,colA,eq_comm (a:=false),min_eq_right (by omega : (I a).card-k a ≤ k a)]
        using blue a
  have atA (a : A) : (∑ x, f a x) = ∑ u : U, f a u := by
    rw [splitSum]; simp [aa]
  have atU (u : U) : (∑ x, f u x) = (∑ a : A, f a u) + ∑ z : U, f u z := by
    rw [splitSum]
    exact congrArg (fun t : ℕ => t + ∑ z : U, f u z) (sum_congr rfl (fun a _ => sym u a))
  refine ⟨col,?_⟩
  have ev := even_cost G col
  change 2 ∣ ∑ x,∑ y,f x y at ev
  change (∑ x,∑ y,f x y) ≤ 50
  suffices h : (∑ x,∑ y,f x y) < 52 by omega
  rw [splitSum (fun x => ∑ y, f x y)]
  simp_rw [atA,atU]
  rw [sum_add_distrib,show (∑ u : U,∑ a : A,f a u) = ∑ a : A,∑ u : U,f a u from sum_comm]
  simp_rw [towards,uu]
  change (∑ u : U,∑ z : U, if B.Adj u z ∧ b u = b z then 1 else 0) +
    2*(∑ a : A,min (k a) ((I a).card-k a)) < 52 at bound
  omega

open scoped Classical in
/-- A triangle-free graph on 25 vertices with an independent set of at least 13
vertices admits a bipartite spanning subgraph after at most 25 deletions. -/
theorem cut_of_large_independent (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (S : Finset (Fin 25)) (size : 13 ≤ S.card)
    (ind : ∀ a ∈ S, ∀ a' ∈ S, ¬ G.Adj a a') :
    ∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then (1:ℕ) else 0) ≤ 50 := by
  classical
  obtain ⟨A,sub,order⟩ := exists_subset_card_eq size
  let U := Aᶜ
  let B : SimpleGraph U := G.induce (U : Set (Fin 25))
  let I (a : A) : Finset U := univ.filter fun u => G.Adj (a : Fin 25) (u : Fin 25)
  have aorder : Fintype.card A = 13 := by rwa [Fintype.card_coe]
  have uorder : Fintype.card U = 12 := by simp [U,order]
  have tfB : B.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have indI (a : A) (x : U) (hx : x ∈ I a) (y : U) (hy : y ∈ I a) : ¬ B.Adj x y :=
    fun xy => tf {(a:Fin 25),(x:Fin 25),(y:Fin 25)}
      (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,xy⟩)
  have extend := extend_independent G A (fun x hx y hy => ind x (sub hx) y (sub hy))
  by_cases many : 26 ≤ B.edgeFinset.card
  · let k (a : A) (r : U) := ((I a).filter (B.Adj r)).card
    let loss (a : A) (r : U) := min (k a r) ((I a).card-k a r)
    have single (a : A) : 12*B.edgeFinset.card+13*(∑ r,loss a r) < 312+(∑ x, B.degree x^2) :=
      twelve_independent_bound (V:=U) B uorder tfB many (I a) (indI a)
    have total := sum_le_sum (s:=(univ : Finset A)) (fun a _ =>
      show (12*B.edgeFinset.card + 13*(∑ r,loss a r))+1 ≤ _ from single a)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,aorder,smul_eq_mul] at total
    have core : (∑ r : U,(∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0))+2*(∑ x : U,B.degree x^2) =
        12*(2*B.edgeFinset.card) := by
      have q := sum_innerLoss (V:=U) B tfB
      rw [uorder] at q
      convert! q using 1
    have someRoot : ∃ r, (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0)+2*(∑ a,loss a r) < 52 := by
      by_contra! bad
      have no := sum_le_sum (s:=(univ : Finset U)) (fun r _ => bad r)
      simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,uorder,smul_eq_mul] at no
      rw [show (∑ r,∑ a, loss a r) = ∑ a,∑ r, loss a r from sum_comm] at no
      omega
    obtain ⟨r,hr⟩ := someRoot
    apply extend (fun u => decide (B.Adj r u))
    convert! hr using 1
    simp only [loss,k,decide_eq_decide,decide_eq_true_eq]
    rfl
  · apply extend (fun _ => true)
    simp only [and_true,filter_true,Nat.sub_self,Nat.min_zero,sum_const_zero,mul_zero,add_zero]
    calc
      _ = 2*B.edgeFinset.card := ordered_edges (V:=U) B
      _ < 52 := by omega

open scoped Classical in
theorem degree_at_least_thirteen (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (p : Fin 25) (big : 13 ≤ G.degree p) :
    ∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then (1:ℕ) else 0) ≤ 50 := by
  classical
  apply cut_of_large_independent G tf (G.neighborFinset p)
  · simpa only [card_neighborFinset_eq_degree] using big
  · intro a ha a' ha' h
    exact tf {p,a,a'} (is3Clique_triple_iff.mpr ⟨(mem_neighborFinset _ _ _).mp ha,
      (mem_neighborFinset _ _ _).mp ha',h⟩)

private def cutCeil (n d : ℕ) : ℕ := (n + max 1 d - 1) / max 1 d

private theorem cutCeil_le (n d s : ℕ) (h : n ≤ d*s) : cutCeil n d ≤ s := by
  have hd : 0 < max 1 d := by omega
  have h' := Nat.le_trans h (Nat.mul_le_mul_right s (Nat.le_max_right 1 d))
  unfold cutCeil
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.mul_comm s]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem ceilCertificate : ∀ (e : Fin 37) (i : Fin 13) (K : Fin 37),
    26 ≤ e.val → K.val ≤ e.val → K.val ≤ i.val * (12-i.val) →
    4*(e.val-K.val) ≤ (12-i.val)^2 →
    let t := 12-i.val
    let δ := if i.val % 2 = 1 ∧ K.val < e.val then 1 else 0
    let L := min K.val (min ((i.val+1)*t-K.val-2*δ) (((i.val+1)/2)*t-δ))
    12*e.val+12*L < 312+cutCeil (K.val^2) i.val+cutCeil ((2*e.val-K.val)^2) t ∨
      (i.val = 5 ∧ ((e.val = 26 ∧ (K.val = 20 ∨ K.val = 21)) ∨
        (e.val = 27 ∧ K.val = 20))) := by
  decide +kernel

private theorem sum_bound_with_one {V : Type*} [DecidableEq V]
    (T : Finset V) (f : V → ℕ) {v : V} (hv : v ∈ T) (m : ℕ)
    (h : ∀ w ∈ T, f w ≤ m) :
    (∑ w ∈ T, f w) + m ≤ T.card*m + f v := by
  have b := Finset.sum_le_sum (s := T.erase v) (fun w hw => h w (mem_of_mem_erase hw))
  rw [Finset.sum_const, nsmul_eq_mul] at b
  change (∑ r ∈ T.erase v, f r) ≤ (T.erase v).card*m at b
  rw [card_erase_of_mem hv, Nat.sub_mul, one_mul] at b
  rw [← Finset.sum_erase_add T f hv]
  have hc : 1 ≤ T.card := card_pos.mpr ⟨v,hv⟩
  have hm := Nat.mul_le_mul_right m hc
  simp only [one_mul] at hm
  omega

private theorem sum_bound_with_two {V : Type*} [DecidableEq V]
    (T : Finset V) (f : V → ℕ) {u v : V} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v)
    (m : ℕ) (h : ∀ w ∈ T, f w ≤ m) :
    (∑ w ∈ T, f w) + 2*m ≤ T.card*m + f u + f v := by
  have hv' : v ∈ T.erase u := mem_erase.mpr ⟨Ne.symm huv,hv⟩
  have b := sum_bound_with_one (T.erase u) f hv' m (fun w hw => h w (mem_of_mem_erase hw))
  rw [card_erase_of_mem hu, Nat.sub_mul, one_mul] at b
  have hc : 1 ≤ T.card := card_pos.mpr ⟨u,hu⟩
  have hm := Nat.mul_le_mul_right m hc
  simp only [one_mul] at hm
  rw [← Finset.sum_erase_add T f hu]
  omega

set_option maxHeartbeats 800000 in
private theorem degree_from_split {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (I : Finset V) (v : ↥(Iᶜ : Finset V)) :
    B.degree v = (I.filter (B.Adj v)).card +
      (B.induce (Iᶜ : Finset V)).degree v := by
  classical
  rw [← B.card_neighborFinset_eq_degree, ← (B.induce _).card_neighborFinset_eq_degree]
  have q := Finset.sum_add_sum_compl I (fun w => if B.Adj v w then (1:ℕ) else 0)
  rw [← card_filter, ← card_filter, ← card_filter, ← neighborFinset_eq_filter] at q
  rw [← q]
  congr 1
  let T := Iᶜ
  let D := B.induce (T : Set V)
  change _ = (D.neighborFinset v).card
  symm
  let incl : T ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← card_map incl]
  congr 1
  ext w
  constructor
  · intro hw
    obtain ⟨y, hy, hwy⟩ := mem_map.mp hw
    rw [← hwy]
    have h : D.Adj v y := (mem_neighborFinset D v y).mp hy
    exact mem_filter.mpr ⟨y.property, h⟩
  · intro hw
    obtain ⟨ht,ha⟩ := mem_filter.mp hw
    exact mem_map.mpr ⟨⟨w,ht⟩,(mem_neighborFinset D v ⟨w,ht⟩).mpr ha,rfl⟩

private theorem degree_of_star {V : Type*} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) (v : V) (star : ∀ {x y}, D.Adj x y → x = v ∨ y = v) :
    D.degree v = D.edgeFinset.card := by
  classical
  rw [← D.card_incidenceFinset_eq_degree, D.incidenceFinset_eq_filter]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    obtain h | h := star (D.mem_edgeFinset.mp he)
    · change x = v at h
      subst x
      exact Sym2.mem_mk_left v y
    · change y = v at h
      subst y
      exact Sym2.mem_mk_right x v

set_option maxHeartbeats 2000000 in
/-- The extra neighbor of each extension vertex has the fixed false color.
The only tight configurations in the scalar estimate force a star outside
the independent neighbor set. -/
private theorem twelve_with_extra {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (ord : Fintype.card V = 12) (tf : B.CliqueFree 3)
    (many : 26 ≤ B.edgeFinset.card) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) :
    let k (v : V) := (I.filter (B.Adj v)).card
    12*B.edgeFinset.card + 12*(∑ v, min (k v) (I.card+1-k v)) <
      312+(∑ v, B.degree v ^ 2) := by
  classical
  dsimp only
  let T := Iᶜ
  let D := B.induce (T : Set V)
  let e := B.edgeFinset.card
  let K := ∑ x ∈ I, B.degree x
  let i := I.card
  let t := T.card
  let k (v : V) := (I.filter (B.Adj v)).card
  let l (v : V) := min (k v) (i + 1 - k v)
  let L := ∑ v ∈ T, l v
  let s₁ := ∑ v ∈ I, B.degree v ^ 2
  let s₂ := ∑ v ∈ T, B.degree v ^ 2
  have ti : t = 12-i := by simp [t,T,i,Finset.card_compl,ord]
  have ile : i ≤ 12 := by simpa [i,ord] using I.card_le_univ
  have tle : t ≤ 12 := by omega
  have edges := indep_degree_internal_exact B tf I ind (show Iᶜ.card ≤ 12 from tle)
  change e = K + D.edgeFinset.card ∧ 4*(e-K) ≤ t^2 at edges
  have edgeEq := edges.1
  have Ke : K ≤ e := by omega
  have emax := tf.card_edgeFinset_le (r := 2)
  dsimp only at emax
  rw [ord] at emax
  have e36 : e < 37 := by
    change B.edgeFinset.card < 37
    norm_num at emax ⊢
    omega
  have k_le (v : V) : k v ≤ i := card_filter_le _ _
  have ki (v : V) (hv : v ∈ I) : k v = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr (ind v hv)
  have kt : (∑ v ∈ T, k v) = K := by
    have q := sum_add_sum_compl I k
    rw [sum_eq_zero ki, zero_add] at q
    change _ = (∑ v, k v) at q
    rw [q]
    simp only [k,card_filter,K]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [← B.card_neighborFinset_eq_degree, B.neighborFinset_eq_filter, card_filter]
    exact sum_congr rfl (fun v _ => by simp only [adj_comm])
  have capacity : K ≤ i*t := by
    have h := sum_le_sum (s:=T) (fun v _ => k_le v)
    simpa [kt,Finset.sum_const,nsmul_eq_mul,t,Nat.mul_comm] using h
  have ltV : (∑ v, l v) = L := by
    have q := sum_add_sum_compl I l
    have z : (∑ v ∈ I, l v) = 0 :=
      sum_eq_zero (fun v hv => by simp [l,ki v hv])
    simpa [z,L,T] using q.symm
  have ds := sum_add_sum_compl I (fun v => B.degree v)
  rw [B.sum_degrees_eq_twice_card_edges] at ds
  change K+(∑ v ∈ T, B.degree v)=2*e at ds
  have degrees : (∑ v ∈ T, B.degree v) = 2*e-K := by omega
  have sqs : s₁ + s₂ = (∑ v, B.degree v^2) :=
    sum_add_sum_compl I (fun v => B.degree v ^ 2)
  have b₁ : cutCeil (K^2) i ≤ s₁ := cutCeil_le _ _ _
    (sq_sum_le_card_mul_sum_sq (s:=I) (f:=fun v => B.degree v))
  have b₂ : cutCeil ((2*e-K)^2) t ≤ s₂ := by
    apply cutCeil_le
    rw [← degrees]
    exact sq_sum_le_card_mul_sum_sq (s:=T) (f:=fun v => B.degree v)
  have ll (v : V) : l v ≤ k v := min_le_left _ _
  have lr (v : V) : k v + l v ≤ i+1 := by
    have h := min_le_right (k v) (i+1-k v)
    have h' := k_le v
    dsimp only [l]
    omega
  have avg (v : V) : l v ≤ (i+1)/2 := by
    have h := ll v
    have h' := lr v
    omega
  have sumLL : L ≤ K := by
    rw [← kt]
    exact sum_le_sum (fun v _ => ll v)
  have sumLR : K+L ≤ (i+1)*t := by
    have h := sum_le_sum (s:=T) (fun v _ => lr v)
    rw [Finset.sum_add_distrib,kt,Finset.sum_const,nsmul_eq_mul] at h
    change K+L ≤ t*(i+1) at h
    rwa [Nat.mul_comm] at h
  have sumAvg : L ≤ ((i+1)/2)*t := by
    have h := sum_le_sum (s:=T) (fun v _ => avg v)
    rw [Finset.sum_const,nsmul_eq_mul] at h
    change L ≤ t*((i+1)/2) at h
    rwa [Nat.mul_comm] at h
  have disjoint_neigh {u v : V} (h : B.Adj u v) : k u + k v ≤ i := by
    have d : Disjoint (I.filter (B.Adj u)) (I.filter (B.Adj v)) := by
      refine Finset.disjoint_left.mpr ?_
      intro w hw hw'
      exact tf {u,v,w} (is3Clique_triple_iff.mpr ⟨h,(mem_filter.mp hw).2,(mem_filter.mp hw').2⟩)
    rw [show k u + k v = _ from (card_union_of_disjoint d).symm]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have small (hodd : i % 2 = 1) (hm : K < e) : ∃ v ∈ T, k v < (i+1)/2 := by
    have hn : D.edgeFinset.Nonempty := card_pos.mp (by omega)
    obtain ⟨uv,huv⟩ := hn
    induction uv using Sym2.ind with
    | h u v =>
      have h : B.Adj u v := mem_edgeFinset.mp huv
      have hh := disjoint_neigh h
      by_cases hku : k u < (i+1)/2
      · exact ⟨u,u.property,hku⟩
      · exact ⟨v,v.property,by omega⟩
  let δ := if i % 2 = 1 ∧ K < e then 1 else 0
  have sharpen : K+L+2*δ ≤ (i+1)*t ∧ L+δ ≤ ((i+1)/2)*t := by
    by_cases h : i % 2 = 1 ∧ K < e
    · have hδ : δ = 1 := if_pos h
      obtain ⟨v,hv,hk⟩ := small h.1 h.2
      have h₀ := ll v
      have h₁ := sum_bound_with_one T (fun r => k r + l r) hv (i+1) (fun r _ => lr r)
      have h₂ := sum_bound_with_one T l hv ((i+1)/2) (fun r _ => avg r)
      rw [sum_add_distrib,kt,Nat.mul_comm t (i+1)] at h₁
      change K+L+(i+1) ≤ _ at h₁
      rw [Nat.mul_comm t ((i+1)/2)] at h₂
      change L+_ ≤ _ at h₂
      rw [hδ]
      constructor <;> omega
    · simpa [δ,h] using And.intro sumLR sumAvg
  have lmax : L ≤ min K (min ((i+1)*t-K-2*δ) (((i+1)/2)*t-δ)) := by
    exact le_min sumLL (le_min (by omega) (by omega))
  change 12*e + 12*(∑ v, l v) < 312 + (∑ v, B.degree v ^ 2)
  rw [ltV,← sqs,← Nat.add_assoc]
  have cert := ceilCertificate ⟨e,e36⟩ ⟨i,by omega⟩ ⟨K,by omega⟩
    many Ke (by simpa only [ti] using capacity) (by simpa only [ti] using edges.2)
  dsimp only at cert
  rw [← ti] at cert
  change 12*e+12*min K (min ((i+1)*t-K-2*δ) (((i+1)/2)*t-δ)) <
    312+cutCeil (K^2) i+cutCeil ((2*e-K)^2) t ∨ _ at cert
  rcases cert with h | ⟨hi,hcases⟩
  · omega
  have ht : t = 7 := by simpa only [hi] using ti
  have oddi : i % 2 = 1 := by omega
  have hEK : K < e := by omega
  obtain ⟨v,hv,hvk⟩ := small oddi hEK
  have hvk2 : k v ≤ 2 := by omega
  have hlv := ll v
  have δone : δ = 1 := if_pos ⟨oddi,hEK⟩
  have L18a : L ≤ 18 → K = 20 → 12*e+12*L < 312+s₁+s₂ := by
    intro h hK
    rcases hcases with ⟨he,_⟩ | ⟨he,_⟩ <;>
      simp only [hK,he,hi,ht] at b₁ b₂ <;>
      norm_num [cutCeil] at b₁ b₂ <;> omega
  have L18 : L ≤ 18 → K = 21 → 12*e+12*L < 312+s₁+s₂ := by
    intro h hK
    have he : e = 26 := by omega
    simp only [hK,he,hi,ht] at b₁ b₂
    norm_num [cutCeil] at b₁ b₂
    omega
  by_cases hstop : (L ≤ 18 ∧ K = 20) ∨ (L ≤ 18 ∧ K = 21)
  · rcases hstop with ⟨hl,hk⟩ | ⟨hl,hk⟩
    · exact L18a hl hk
    · exact L18 hl hk
  have minBig : 39 ≤ K+L := by omega
  have eqk : k v = 2 := by
    have h := sum_bound_with_one T (fun r => k r + l r) hv (i+1) (fun r _ => lr r)
    rw [Finset.sum_add_distrib,kt] at h
    change K+L+(i+1) ≤ t*(i+1) + (k v+l v) at h
    rw [hi,ht] at h
    omega
  have high (w : V) (hw : w ∈ T) (hwv : w ≠ v) : 3 ≤ k w := by
    by_contra! hsmall
    have h := sum_bound_with_two T (fun r => k r + l r) hv hw (Ne.symm hwv)
      (i+1) (fun r _ => lr r)
    rw [Finset.sum_add_distrib,kt] at h
    change K+L+2*(i+1) ≤ t*(i+1) + (k v+l v) + (k w+l w) at h
    rw [hi,ht] at h
    change K+L+2*6 ≤ 7*6+(k v+l v)+(k w+l w) at h
    have q := ll w
    omega
  let v' : T := ⟨v,hv⟩
  have star : ∀ {u w : T}, D.Adj u w → u = v' ∨ w = v' := by
    intro u w hw
    by_contra! h
    have hu := high u u.property (fun e => h.1 (Subtype.ext e))
    have hw' := high w w.property (fun e => h.2 (Subtype.ext e))
    have hh := disjoint_neigh (show B.Adj u w from hw)
    omega
  have degD := degree_of_star D v' star
  have vdeg := degree_from_split B I v'
  change B.degree v = k v + D.degree v' at vdeg
  have capD : D.degree v' ≤ 6 := by
    have h := D.degree_lt_card_verts v'
    have hcard : Fintype.card T = 7 := by simpa [t] using ht
    change D.degree v' < Fintype.card ↥T at h
    rw [hcard] at h
    omega
  have hdEq : e = K + D.degree v' := edgeEq.trans (congrArg (K + ·) degD.symm)
  have he : e = 26 := by omega
  have vexact : B.degree v = 28-K := by omega
  have erased : (T.erase v).card = 6 := by
    rw [card_erase_of_mem hv]
    change t-1 = 6
    omega
  have de : (∑ r ∈ T.erase v, B.degree r) = 24 := by
    have hh := sum_erase_add T (fun r => B.degree r) hv
    omega
  have sqe := sq_sum_le_card_mul_sum_sq (s := T.erase v) (f := fun r => B.degree r)
  rw [erased,de] at sqe
  have sqes := sum_erase_add T (fun r => B.degree r ^ 2) hv
  change _ + B.degree v ^ 2 = s₂ at sqes
  have Lbound : L ≤ 20 := by
    rw [hi,ht,δone] at sharpen
    omega
  by_cases hK : K = 21
  · have Lbound' : L ≤ 19 := by
      rw [hK,hi,ht,δone] at sharpen
      omega
    have hdegree : B.degree v = 7 := by omega
    rw [hdegree] at sqes
    rw [hK,hi] at b₁
    norm_num [cutCeil] at b₁ sqe sqes
    omega
  · have hK' : K = 20 := by omega
    have hlowTotal : (∑ r ∈ T.erase v, k r) = 18 := by
      have hh := sum_erase_add T k hv
      omega
    have exactHigh (r : V) (hr : r ∈ T) (hn : r ≠ v) : k r = 3 := by
      have hmem : r ∈ T.erase v := mem_erase.mpr ⟨hn,hr⟩
      have hh := sum_bound_with_one (T.erase v) (fun r => i-k r) hmem 2
        (fun w hw => by
          have hk := high w (mem_of_mem_erase hw) (ne_of_mem_erase hw)
          omega)
      have sums : (∑ w ∈ T.erase v, ((i-k w)+k w)) = 30 := by
        calc
          _ = ∑ _w ∈ T.erase v, i := sum_congr rfl (fun w _ => Nat.sub_add_cancel (k_le w))
          _ = _ := by simp [erased,hi]
      rw [sum_add_distrib, hlowTotal] at sums
      rw [erased] at hh
      have hk := k_le r
      have hk' := high r hr hn
      omega
    have neighV : (I.filter (B.Adj v)).Nonempty := card_pos.mp (by change 0 < k v; omega)
    obtain ⟨a,ha⟩ := neighV
    obtain ⟨hai,hva⟩ := mem_filter.mp ha
    have only (w : V) (h : B.Adj a w) : w = v := by
      by_contra hne
      have hwt : w ∈ T := mem_compl.mpr (fun hw => ind a hai w hw h)
      have hwk := exactHigh w hwt hne
      have d : Disjoint (I.filter (B.Adj w)) (I.filter (B.Adj v)) := by
        have hstar : B.Adj v w := by
          have hfull : D.neighborFinset v' = (univ : Finset T).erase v' := by
            refine eq_of_subset_of_card_le ?_ ?_
            · intro y hy
              exact mem_erase.mpr ⟨((mem_neighborFinset D v' y).mp hy).ne',mem_univ _⟩
            · have dv : D.degree v' = 6 := by omega
              have hc : Fintype.card T = 7 := by simpa [t] using ht
              simpa [card_erase_of_mem, card_neighborFinset_eq_degree, dv] using ht.le
          have hm : (⟨w,hwt⟩ : T) ∈ (univ : Finset T).erase v' := by
            exact mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h),mem_univ _⟩
          rw [← hfull] at hm
          exact (mem_neighborFinset D v' ⟨w,hwt⟩).mp hm
        refine Finset.disjoint_left.mpr ?_
        intro z hz hz'
        exact tf {v,w,z} (is3Clique_triple_iff.mpr ⟨hstar,(mem_filter.mp hz').2,(mem_filter.mp hz).2⟩)
      exact Finset.disjoint_left.mp d (mem_filter.mpr ⟨hai,h.symm⟩) ha
    have adeg : B.degree a = 1 := by
      rw [← B.card_neighborFinset_eq_degree]
      have h : B.neighborFinset a = {v} := by
        ext w
        simp only [mem_neighborFinset,mem_singleton]
        exact ⟨only w,fun e => e.symm ▸ hva.symm⟩
      rw [h,card_singleton]
    have ae : (I.erase a).card = 4 := by
      rw [card_erase_of_mem hai]
      change i-1 = 4
      omega
    have ase := sum_erase_add I (fun r => B.degree r) hai
    change _ + B.degree a = K at ase
    have as' : (∑ r ∈ I.erase a, B.degree r) = 19 := by omega
    have sqae := sq_sum_le_card_mul_sum_sq (s := I.erase a) (f := fun r => B.degree r)
    rw [ae,as'] at sqae
    have sqas := sum_erase_add I (fun r => B.degree r^2) hai
    change _ + B.degree a ^ 2 = s₁ at sqas
    rw [adeg] at sqas
    have hdegree : B.degree v = 8 := by omega
    rw [hdegree] at sqes
    norm_num at sqe sqes sqae sqas
    omega
set_option maxHeartbeats 2000000 in
/-- Removing the center of the distinguished cut leaves a twelve-vertex graph.
Fix the center's color and extend whichever neighborhood cut pays less. -/
theorem degree_twelve_cut (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (x : Fin 25) (dx : G.degree x = 12) :
    ∃ f : Fin 25 → Bool, (∑ u,∑ v, if G.Adj u v ∧ f u=f v then (1:ℕ) else 0) ≤ 50 := by
  classical
  let A := G.neighborFinset x
  let U := Aᶜ
  let z : U := ⟨x, by simp [U,A]⟩
  let V := {u : U // u ≠ z}
  let D : SimpleGraph U := G.induce (U : Set (Fin 25))
  let B : SimpleGraph V := D.induce {u | u ≠ z}
  let I₀ (a : A) : Finset U := univ.filter (fun u => G.Adj (a : Fin 25) (u : Fin 25))
  let I (a : A) : Finset V := univ.filter (fun v => G.Adj (a : Fin 25) (v.val : Fin 25))
  have cardA : A.card = 12 := (G.card_neighborFinset_eq_degree x).trans dx
  have aorder : Fintype.card A = 12 := by simpa using cardA
  have uorder : Fintype.card U = 13 := by simp [U,cardA]
  have vorder : Fintype.card V = 12 := by
    have q := Fintype.card_congr (Equiv.optionSubtypeNe z)
    simp only [Fintype.card_option,uorder] at q
    change Fintype.card V + 1 = 13 at q
    omega
  have indA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b := by
    intro a ha b hb ab
    exact tf {x,a,b} (is3Clique_triple_iff.mpr
      ⟨(mem_neighborFinset _ _ _).mp ha,(mem_neighborFinset _ _ _).mp hb,ab⟩)
  have iso (u : U) : ¬ D.Adj z u := by
    intro h
    exact mem_compl.mp u.property ((mem_neighborFinset _ _ _).mpr h)
  have tfD : D.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have tfB : B.CliqueFree 3 := tfD.comap (Embedding.induce _).isContained
  have indI (a : A) : ∀ u ∈ I a, ∀ v ∈ I a, ¬ B.Adj u v := by
    intro u hu v hv h
    exact tf {(a:Fin 25),(u.val:Fin 25),(v.val:Fin 25)}
      (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,h⟩)
  have splitU (f : U → ℕ) : (∑ u, f u) = f z + ∑ v : V, f v.val := by
    exact Fintype.sum_eq_add_sum_subtype_ne f z
  have extend (b : V → Bool)
      (budget : (∑ u : V,∑ v : V, if B.Adj u v ∧ b u = b v then 1 else 0) +
        2*(∑ a : A, min (((I a).filter (fun u => b u = true)).card)
          ((I a).card+1-((I a).filter (fun u => b u = true)).card)) < 52) :
      ∃ f : Fin 25 → Bool, (∑ u,∑ v, if G.Adj u v ∧ f u=f v then (1:ℕ) else 0) ≤ 50 := by
    let c (u : U) : Bool := if hu : u = z then false else b ⟨u,hu⟩
    have cz : c z = false := by simp [c]
    have cb (u : V) : c u.val = b u := by simp [c,u.property]
    have internal :
        (∑ u : U,∑ v : U, if D.Adj u v ∧ c u = c v then (1:ℕ) else 0) =
        (∑ u : V,∑ v : V, if B.Adj u v ∧ b u = b v then (1:ℕ) else 0) := by
      rw [splitU]
      simp only [iso, false_and, if_false, sum_const_zero, zero_add]
      apply sum_congr rfl
      intro u _
      rw [splitU]
      have h : ¬ D.Adj u.val z := fun a => iso u a.symm
      simp only [h, false_and, if_false, zero_add, cb]
      rfl
    have icard (a : A) : (I₀ a).card = (I a).card+1 := by
      have ha : G.Adj (a : Fin 25) x := ((mem_neighborFinset _ _ _).mp a.property).symm
      simp only [I₀, I, card_filter]
      rw [splitU]
      simp only [z,ha,if_true]
      exact Nat.add_comm _ _
    have red (a : A) :
        ((I₀ a).filter (fun u => c u = true)).card = ((I a).filter (fun u => b u = true)).card := by
      simp only [I₀,I,filter_filter,card_filter]
      rw [splitU]
      simp only [cz, Bool.false_eq_true, and_false, if_false, zero_add, cb]
    apply extend_independent G A indA c
    change (∑ u : U,∑ v : U, if D.Adj u v ∧ c u = c v then 1 else 0) +
      2*(∑ a : A, min (((I₀ a).filter (fun u => c u = true)).card)
        ((I₀ a).card-((I₀ a).filter (fun u => c u = true)).card)) < 52
    simpa only [internal,red,icard] using budget
  by_cases many : 26 ≤ B.edgeFinset.card
  · let k (a : A) (r : V) := ((I a).filter (B.Adj r)).card
    let loss (a : A) (r : V) := min (k a r) ((I a).card+1-k a r)
    have single (a : A) :
        12*B.edgeFinset.card+12*(∑ r,loss a r) < 312+(∑ v, B.degree v^2) :=
      twelve_with_extra B vorder tfB many (I a) (indI a)
    have total := sum_le_sum (s := (univ : Finset A)) (fun a _ =>
      show (12*B.edgeFinset.card+12*(∑ r,loss a r))+1 ≤ _ from single a)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,aorder,smul_eq_mul] at total
    have core : (∑ r : V,(∑ u, ∑ v, if B.Adj u v ∧ (B.Adj r u ↔ B.Adj r v) then (1:ℕ) else 0)) +
        2*(∑ v : V,B.degree v^2) = 12*(2*B.edgeFinset.card) := by
      have q := sum_innerLoss B tfB
      rw [vorder] at q
      convert! q using 1
    have good : ∃ r : V, (∑ u, ∑ v, if B.Adj u v ∧ (B.Adj r u ↔ B.Adj r v) then (1:ℕ) else 0) +
        2*(∑ a,loss a r) < 52 := by
      by_contra! h
      have no := sum_le_sum (s := (univ : Finset V)) (fun r _ => h r)
      simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,vorder,smul_eq_mul] at no
      rw [show (∑ r,∑ a, loss a r) = ∑ a,∑ r, loss a r from sum_comm] at no
      omega
    obtain ⟨r, hr⟩ := good
    apply extend (fun u => decide (B.Adj r u))
    convert! hr using 1
    simp only [loss,k,decide_eq_decide,decide_eq_true_eq]
  · apply extend (fun _ => false)
    simp only [and_true, Bool.false_eq_true, filter_false, card_empty, Nat.sub_zero,
      Nat.zero_min, sum_const_zero, mul_zero, add_zero]
    rw [ordered_edges]
    omega

end Erdos23HighDegree

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2.H1 := by
  classical
  intro G x tf h _
  by_cases high : 13 ≤ G.degree x
  · exact Erdos23HighDegree.degree_at_least_thirteen G tf x high
  · exact Erdos23HighDegree.degree_twelve_cut G tf x (by omega)
