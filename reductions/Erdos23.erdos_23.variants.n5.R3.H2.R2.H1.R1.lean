import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2
import Mathlib

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R2.H1.R1 of step Erdos23.erdos_23.variants.n5.R3.H2.R2.H1
-- Credit: @lastguru-net

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H1_R1

open Finset SimpleGraph
open scoped BigOperators Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ceb4efe646a2c0ba72f1531b8bfef8e7ca05f8ac/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R3.H1.R2.H2.R2.lean#L363-L411 (via LTS Wiki)
private theorem neighborhood_loss
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (tri : G.CliqueFree 3) (v : V) :
    let W := (insert v (G.neighborFinset v))ᶜ
    let c (i : V) := decide (G.Adj v i)
    (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)
      = 2*(G.induce (W : Set V)).edgeFinset.card := by
  classical
  intro W c
  have hw (i : V) : i ∈ W ↔ i ≠ v ∧ ¬G.Adj v i := by
    simp [W]
  have loss {i j : V} :
      (G.Adj i j ∧ c i=c j) ↔ (i ∈ W ∧ j ∈ W) ∧ G.Adj i j := by
    constructor
    · rintro ⟨ij,same⟩
      have equiv : G.Adj v i ↔ G.Adj v j := by
        by_cases vi : G.Adj v i <;> by_cases vj : G.Adj v j <;> simp_all [c]
      have ni : ¬G.Adj v i := fun vi =>
        tri _ (is3Clique_triple_iff.mpr ⟨vi,equiv.mp vi,ij⟩)
      have nj : ¬G.Adj v j := fun vj => ni (equiv.mpr vj)
      have iv : i ≠ v := fun eq => nj (eq ▸ ij)
      have jv : j ≠ v := fun eq => ni (eq ▸ ij.symm)
      exact ⟨⟨(hw i).mpr ⟨iv,ni⟩,(hw j).mpr ⟨jv,nj⟩⟩,ij⟩
    · rintro ⟨⟨hi,hj⟩,ij⟩
      refine ⟨ij,?_⟩
      simp [c,(hw i).mp hi |>.2,(hw j).mp hj |>.2]
  have restricted (i j : V) :
      (if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) =
        if i∈W then (if j∈W then (if G.Adj i j then 1 else 0) else 0) else 0 := by
    by_cases hi : i∈W <;> by_cases hj : j∈W <;> simp [loss,hi,hj]
  simp_rw [restricted]
  have restrictRow (i : V) :
      (∑ j, if i∈W then (if j∈W then (if G.Adj i j then (1:ℕ) else 0) else 0) else 0) =
        if i∈W then ∑ j∈W, if G.Adj i j then 1 else 0 else 0 := by
    by_cases hi : i ∈ W <;> simp [hi]
  simp_rw [restrictRow]
  rw [←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,univ_inter]
  let H := G.induce (W : Set V)
  have inner (i : ↥(W : Set V)) :
      (∑ j∈W,if G.Adj i.val j then (1:ℕ) else 0) = H.degree i := by
    rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
    change (∑ j,if H.Adj i j then (1:ℕ) else 0) = H.degree i
    rw [←Finset.sum_filter,←neighborFinset_eq_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one,card_neighborFinset_eq_degree]
    simp
  rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
  simp_rw [inner]
  exact H.sum_degrees_eq_twice_card_edges

/-- Work on the induced graph after removing a vertex and its neighborhood. -/
private theorem exists_cut_of_degree (G : SimpleGraph (Fin 25)) (v : Fin 25)
    (tri : G.CliqueFree 3) (large : 14 ≤ G.degree v) :
    ∃ c : Fin 25 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 50 := by
  classical
  let W := (insert v (G.neighborFinset v))ᶜ
  let H := G.induce (W : Set (Fin 25))
  have cardW : W.card ≤ 10 := by
    rw [show W = (insert v (G.neighborFinset v))ᶜ from rfl, Finset.card_compl,
      Fintype.card_fin, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      card_neighborFinset_eq_degree]
    omega
  have clean : H.CliqueFree 3 := tri.comap (Embedding.induce (W : Set (Fin 25))).isContained
  have edgeBound := CliqueFree.card_edgeFinset_le (r := 2) clean
  have hc : Fintype.card ↥(W : Set (Fin 25)) = W.card := by simp
  rw [hc] at edgeBound
  have mantel : ∀ n : ℕ, n ≤ 10 →
      (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) + (n % 2).choose 2 ≤ 25 := by
    intro n hn
    interval_cases n <;> decide
  have edges := edgeBound.trans (mantel _ cardW)
  refine ⟨fun i => decide (G.Adj v i), ?_⟩
  have loss := neighborhood_loss G tri v
  change (∑ i, ∑ j, if G.Adj i j ∧ decide (G.Adj v i) = decide (G.Adj v j)
    then (1 : ℕ) else 0) = 2 * H.edgeFinset.card at loss
  rw [loss]
  omega


/-- The closing edge of the path is the only one lost by the alternating coloring. -/
private lemma same_color_edge (k a b : Fin 5) (h : a + 1 = b ∨ b + 1 = a)
    (hc : ((a - k).val % 2 == 0) = ((b - k).val % 2 == 0)) : (a = k ∧ b = k - 1) ∨ (a = k - 1 ∧ b = k) := by
  revert k a b
  decide

private lemma cheap_pair (w : Fin 5 → ℕ) (mass : ∑ i, w i = 25) :
    ∃ k, w k * w (k - 1) ≤ 25 := by
  by_contra! h
  have pair_sum {a b : ℕ} (hab : 25 < a * b) : 11 ≤ a + b := by
    by_contra! hsmall
    have ha : a ≤ 10 := by omega
    interval_cases a <;> omega
  have h0 := pair_sum (h 0)
  have h1 := pair_sum (h 1)
  have h2 := pair_sum (h 2)
  have h3 := pair_sum (h 3)
  have h4 := pair_sum (h 4)
  change 11 ≤ w 0 + w 4 at h0
  change 11 ≤ w 1 + w 0 at h1
  change 11 ≤ w 2 + w 1 at h2
  change 11 ≤ w 3 + w 2 at h3
  change 11 ≤ w 4 + w 3 at h4
  have total : w 0 + w 1 + w 2 + w 3 + w 4 = 25 := by
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using mass
  omega

/-- Pull back a cut of the five-cycle to a graph of order 25. -/
private theorem exists_color_of_hom (G : SimpleGraph (Fin 25)) (g : Fin 25 → Fin 5)
    (hg : ∀ i j, G.Adj i j → g i + 1 = g j ∨ g j + 1 = g i) [DecidableRel G.Adj] :
    ∃ c : Fin 25 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 50 := by
  let w (a : Fin 5) := (Finset.univ.filter fun i => g i = a).card
  have mass : ∑ a, w a = 25 := by
    simpa [w] using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := g) (fun _ _ => Finset.mem_univ _)).symm
  obtain ⟨k, hk⟩ := cheap_pair w mass
  refine ⟨fun v => (((g v - k).val % 2) == 0), ?_⟩
  let rect (a b : Fin 5) (i j : Fin 25) := if g i = a ∧ g j = b then (1 : ℕ) else 0
  have rect_sum (a b : Fin 5) : (∑ i, ∑ j, rect a b i j) = w a * w b := by
    have row (i : Fin 25) : (∑ j, rect a b i j) = if g i = a then w b else 0 := by
      by_cases h : g i = a <;> simp [rect, h, w]
    simp_rw [row]
    rw [← Finset.sum_filter]
    simp [w]
  have bound : (∑ i, ∑ j, if G.Adj i j ∧ (((g i - k).val % 2) == 0) = (((g j - k).val % 2) == 0) then (1 : ℕ) else 0)
      ≤ ∑ i, ∑ j, (rect k (k - 1) i j + rect (k - 1) k i j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split
    · rename_i h
      rcases same_color_edge k (g i) (g j) (hg i j h.1) h.2 with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
        simp [rect, hi, hj]
    · exact Nat.zero_le _
  simp only [Finset.sum_add_distrib, rect_sum] at bound
  rw [Nat.mul_comm (w (k - 1)) (w k)] at bound
  change (∑ i, ∑ j, if G.Adj i j ∧ (((g i - k).val % 2) == 0) = (((g j - k).val % 2) == 0) then (1 : ℕ) else 0) ≤ 50
  omega


/-- The non-pentagon cases in maximum degree 12 where every neighborhood cut misses more than 25 edges. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) (x : Fin 25), G.CliqueFree 3 → G.degree x = 12 →
    (∀ v, G.degree v ≤ 12) →
    (¬ ∃ g : Fin 25 → Fin 5, ∀ i j, G.Adj i j → g i + 1 = g j ∨ g j + 1 = g i) →
    (∀ v : Fin 25, 50 < ∑ i, ∑ j,
      if G.Adj i j ∧ decide (G.Adj v i) = decide (G.Adj v j) then (1 : ℕ) else 0) →
    ∃ c : Fin 25 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 50

/-- The non-pentagon cases in maximum degree 13 where every neighborhood cut misses more than 25 edges. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) (x : Fin 25), G.CliqueFree 3 → G.degree x = 13 →
    (∀ v, G.degree v ≤ 13) →
    (¬ ∃ g : Fin 25 → Fin 5, ∀ i j, G.Adj i j → g i + 1 = g j ∨ g j + 1 = g i) →
    (∀ v : Fin 25, 50 < ∑ i, ∑ j,
      if G.Adj i j ∧ decide (G.Adj v i) = decide (G.Adj v j) then (1 : ℕ) else 0) →
    ∃ c : Fin 25 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 50

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2.H1 := by
  intro h12 h13 G x tri hx upper
  classical
  by_cases large : 14 ≤ G.degree x
  · exact exists_cut_of_degree G x tri large
  by_cases mapped : ∃ g : Fin 25 → Fin 5, ∀ i j, G.Adj i j →
      g i + 1 = g j ∨ g j + 1 = g i
  · obtain ⟨g, hg⟩ := mapped
    exact exists_color_of_hom G g hg
  by_cases cheap : ∃ v : Fin 25, (∑ i, ∑ j,
      if G.Adj i j ∧ decide (G.Adj v i) = decide (G.Adj v j) then (1 : ℕ) else 0) ≤ 50
  · obtain ⟨v, hv⟩ := cheap
    exact ⟨fun i => decide (G.Adj v i), hv⟩
  push Not at cheap
  by_cases e : G.degree x = 12
  · exact h12 G x tri e (fun v => (upper v).trans_eq e) mapped cheap
  · have e' : G.degree x = 13 := by omega
    exact h13 G x tri e' (fun v => (upper v).trans_eq e') mapped cheap

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H1_R1
