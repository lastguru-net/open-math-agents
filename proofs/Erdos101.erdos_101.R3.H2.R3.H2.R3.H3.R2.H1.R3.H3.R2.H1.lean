import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2
import Mathlib

/-! Disjoint anchor witnesses via a bound on how many witnesses use each anchor. -/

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

private theorem anchor_packing (T B A : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (hT : NonCollinearFor 5 (T : Set ℝ²)) (hB : B ⊆ T) (hA : A ⊆ T \ B)
    (hW : ∀ p ∈ A, (W p).card = 4 ∧ ∀ b ∈ W p, b ∈ B ∧
      ∃ d ∈ B, d ≠ b ∧ p ∈ line[ℝ,b,d]) :
    ∃ Q ⊆ A, (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (W p) (W q)) ∧
      A.card ≤ 8 * B.card * Q.card := by
  classical
  let F (b d : ℝ²) := A.filter (fun q => d ≠ b ∧ q ∈ line[ℝ,b,d])
  let G (b : ℝ²) := A.filter (fun q => b ∈ W q)
  let rel (p q : ℝ²) := ¬ Disjoint (W p) (W q)
  have hnB (b : ℝ²) (hb : b ∈ B) (d : ℝ²) : b ∉ F b d :=
    fun h => (Finset.mem_sdiff.mp (hA (Finset.mem_filter.mp h).1)).2 hb
  have hF (b d : ℝ²) (hb : b ∈ B) (hd : d ∈ B) : (F b d).card ≤ 2 := by
    by_cases hbd : d = b
    · simp [F, hbd]
    have hnd : d ∉ F b d := fun h =>
      (Finset.mem_sdiff.mp (hA (Finset.mem_filter.mp h).1)).2 hd
    have hnb : b ∉ insert d (F b d) := by
      have hbd' : b ≠ d := fun h => hbd h.symm
      simp [Finset.mem_insert, hbd', hnB b hb d]
    have hin : insert b (insert d (F b d)) ⊆ T.filter (fun q => q ∈ line[ℝ,b,d]) := by
      refine Finset.insert_subset (Finset.mem_filter.mpr ⟨hB hb,left_mem_affineSpan_pair ..⟩) ?_
      refine Finset.insert_subset (Finset.mem_filter.mpr ⟨hB hd,right_mem_affineSpan_pair ..⟩) ?_
      intro q hq
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp (hA (Finset.mem_filter.mp hq).1)).1, (Finset.mem_filter.mp hq).2.2⟩
    have hc := (Finset.card_le_card hin).trans (line_cap hT b d)
    rw [Finset.card_insert_of_notMem hnb, Finset.card_insert_of_notMem hnd] at hc
    omega
  have hG (b : ℝ²) (hb : b ∈ B) : (G b).card ≤ 2 * B.card := by
    calc
      (G b).card ≤ (B.biUnion (F b)).card := by
        apply Finset.card_le_card
        intro q hq
        have hh := Finset.mem_filter.mp hq
        obtain ⟨d, hd, hdb, hline⟩ := ((hW q hh.1).2 b hh.2).2
        exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hh.1,hdb,hline⟩⟩
      _ ≤ ∑ d ∈ B, (F b d).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ B, 2 := Finset.sum_le_sum (fun d hd => hF b d hb hd)
      _ = 2 * B.card := by simp [Nat.mul_comm]
  have hcap (p : ℝ²) (hp : p ∈ A) : (A.filter (rel p)).card ≤ 8 * B.card := by
    calc
      (A.filter (rel p)).card ≤ ((W p).biUnion G).card := by
        apply Finset.card_le_card
        intro q hq
        have hh := Finset.mem_filter.mp hq
        obtain ⟨b, hb, hbq⟩ := Finset.not_disjoint_iff.mp hh.2
        exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hh.1,hbq⟩⟩
      _ ≤ ∑ b ∈ W p, (G b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ W p, 2 * B.card :=
        Finset.sum_le_sum (fun b hb => hG b ((hW p hp).2 b hb).1)
      _ = 8 * B.card := by simp [(hW p hp).1]; ring
  have hself (p : ℝ²) (hp : p ∈ A) : rel p p := by
    have hw : (W p).Nonempty := Finset.card_pos.mp (by rw [(hW p hp).1]; decide)
    obtain ⟨b, hb⟩ := hw
    exact Finset.not_disjoint_iff.mpr ⟨b,hb,hb⟩
  have hsymm : ∀ ⦃p q⦄, rel p q → rel q p := by
    intro p q hpq hd
    exact hpq hd.symm
  obtain ⟨Q, hQA, hNR, hsize⟩ := bounded_packing A rel (8 * B.card) hself hsymm hcap
  exact ⟨Q, hQA, fun p hp q hq hne => not_not.mp (hNR p hp q hq hne), hsize⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H1 :=
  anchor_packing
