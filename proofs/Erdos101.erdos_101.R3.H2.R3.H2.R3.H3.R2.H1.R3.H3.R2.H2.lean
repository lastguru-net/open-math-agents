import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2
import Mathlib

/-! Simultaneously distinct lines in two pencils via the same bounded-conflict selection. -/

open EuclideanGeometry Finset
open scoped Classical

/-- Greedy selection under a bound on the number of conflicting elements,
including the selected element itself. -/
private theorem bounded_packing {α : Type*} [DecidableEq α] (s : Finset α)
    (R : α → α → Prop) [DecidableRel R] (D : ℕ)
    (hself : ∀ a ∈ s, R a a) (hsymm : ∀ ⦃a b⦄, R a b → R b a)
    (hcap : ∀ a ∈ s, (s.filter (R a)).card ≤ D) :
    ∃ t ⊆ s, (∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬ R a b) ∧ s.card ≤ D * t.card := by
  revert hself hcap
  refine Finset.strongInductionOn s ?_
  intro s ih hself hcap
  by_cases h : s.Nonempty
  · obtain ⟨a, ha⟩ := h
    let S := s.filter (fun b => ¬ R a b)
    have hSs : S ⊆ s := Finset.filter_subset _ _
    have haS : a ∉ S := fun hmem => (Finset.mem_filter.mp hmem).2 (hself a ha)
    obtain ⟨t, hts, ht, hbound⟩ :=
      ih S ((Finset.ssubset_iff_of_subset hSs).mpr ⟨a, ha, haS⟩)
        (fun b hb => hself b (hSs hb))
        (fun b hb => (Finset.card_le_card (Finset.filter_subset_filter _ hSs)).trans
          (hcap b (hSs hb)))
    have hat : a ∉ t := fun ha' => haS (hts ha')
    refine ⟨insert a t, Finset.insert_subset ha (hts.trans hSs), ?_, ?_⟩
    · intro x hx y hy hxy
      have hconf (z : α) (hz : z ∈ t) : ¬ R a z := (Finset.mem_filter.mp (hts hz)).2
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact (hxy rfl).elim
        · exact hconf y hyt
      · rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact fun hxa => hconf x hxt (hsymm hxa)
        · exact ht x hxt y hyt hxy
    · rw [Finset.card_insert_of_notMem hat, Nat.mul_succ]
      have hcount : (s.filter (R a)).card + S.card = s.card :=
        Finset.card_filter_add_card_filter_not (s := s) (R a)
      have hc := hcap a ha
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨∅, by simp, by simp, by simp⟩

/-- The line incidence bound, adapted from @sturdy4days’s `PencilPacking.line_cap` in the three-pencil reduction. -/
private theorem line_cap {T : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²))
    (u v : ℝ²) : (T.filter (fun x => x ∈ line[ℝ,u,v])).card ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (T.filter (fun x => x ∈ line[ℝ,u,v])).card by omega)
  have inside : (A : Set ℝ²) ⊆ (line[ℝ,u,v] : Set ℝ²) :=
    fun _ hx => (Finset.mem_filter.mp (hA hx)).2
  have col : Collinear ℝ (line[ℝ,u,v] : Set ℝ²) := by
    rw [collinear_iff_rank_le_one, ← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
    exact collinear_pair ℝ u v
  exact cap A (Finset.coe_subset.mpr (hA.trans (Finset.filter_subset ..))) A.finite_toSet
    (by simpa only [Set.ncard_coe_finset] using hcard) (col.subset inside)

private theorem pencil_packing (T Q : Finset ℝ²) (v w : ℝ²)
    (hT : NonCollinearFor 5 (T : Set ℝ²)) (hQ : Q ⊆ T) :
    ∃ R ⊆ Q, (∀ p ∈ R, ∀ q ∈ R, p ≠ q →
      line[ℝ,v,p] ≠ line[ℝ,v,q] ∧ line[ℝ,w,p] ≠ line[ℝ,w,q]) ∧ Q.card ≤ 8 * R.card := by
  classical
  let F (c p : ℝ²) := Q.filter (fun q => line[ℝ,c,p] = line[ℝ,c,q])
  let rel (p q : ℝ²) := line[ℝ,v,p] = line[ℝ,v,q] ∨ line[ℝ,w,p] = line[ℝ,w,q]
  have hF (c p : ℝ²) : (F c p).card ≤ 4 := by
    refine (Finset.card_le_card (t := T.filter (fun q => q ∈ line[ℝ,c,p])) ?_).trans
      (line_cap hT c p)
    intro q hq
    have hh := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hQ hh.1, hh.2.symm ▸ right_mem_affineSpan_pair ℝ c q⟩
  have hcap (p : ℝ²) (_hp : p ∈ Q) : (Q.filter (rel p)).card ≤ 8 := by
    have hsub : Q.filter (rel p) ⊆ F v p ∪ F w p := by
      intro q hq
      obtain ⟨hq, h | h⟩ := Finset.mem_filter.mp hq
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,h⟩)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le (F v p) (F w p)
    have hv := hF v p
    have hw := hF w p
    omega
  have hsymm : ∀ ⦃p q⦄, rel p q → rel q p := by
    intro p q hpq
    exact hpq.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  obtain ⟨R, hR, hNR, hsize⟩ := bounded_packing Q rel 8 (fun _ _ => Or.inl rfl) hsymm hcap
  exact ⟨R, hR, fun p hp q hq hne =>
    ⟨fun h => hNR p hp q hq hne (Or.inl h), fun h => hNR p hp q hq hne (Or.inr h)⟩, hsize⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H2 :=
  pencil_packing
