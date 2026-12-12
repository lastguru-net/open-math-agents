import FormalConjectures.ErdosProblems.«614»
import Mathlib

/-
# An exact formula for the sparse induced subgraph problem of Erdős

Write M = binom(n,2), d = max(n-k-1,0), B = dk + binom(d,2), c = floor((k+2)/3).
The answer is zero for k = 0 or n < k+2 and M - floor(n²/4) for k = 1.
For k ≥ 2 and n ≥ k+2 we obtain the closed form B whenever

  B + binom(c+1,2) ≤ (c+1)k.

Insert d vertices, each adjacent to all but one earlier vertex. Conversely,
if no vertex has degree at least n-2, there must be c+1 vertices of degree
at least k. Otherwise all the high vertices and two nonneighbors of each fit
in a single (k+2)-set. Count edges at the high vertices or delete a vertex
of degree at least n-2 and use induction.

For the other parameters we give a finite binomial inclusion-exclusion formula.
On each (k+2)-subset, let each point choose two distinct others and record the
union of the resulting unordered pairs. Keep just the inclusion-minimal patterns.
For every j between M-B and M compute the coefficient

  a(j) = sum_I (-1)^|I| binom(M-u(I), j-u(I)),

where I ranges over subfamilies of patterns and u(I) counts the pairs in their
union. Omit terms with u(I) > j. The recursion 'sieve' computes this sum via
nonnegative subtractions. Also set a(j) to zero without computing the sum if

  4j² > 2nj + (k-1)n²(n-1).

The answer is B + 1 minus the number of positive a(j) on this interval.
The coefficients count labeled complements by size. The cutoff follows from
their common-neighbor bound and Cauchy-Schwarz. The finite formula can be
expensive. Identical union states may be memoized for faster evaluation.

The executable answer E614.formula uses no graph optimization oracle.
-/

namespace E614
open Finset
variable {V : Type} [DecidableEq V]

def edges (S : Finset V) : Finset (Sym2 V) := S.sym2.filter (fun e => ¬ e.IsDiag)

def deg (E : Finset (Sym2 V)) (S : Finset V) (x : V) : ℕ :=
  (S.filter fun y => s(x,y) ∈ E).card

def Good (E : Finset (Sym2 V)) (S : Finset V) (k : ℕ) : Prop :=
  ∀ T ⊆ S, T.card = k + 2 → ∃ x ∈ T, k ≤ deg E T x

@[simp] theorem pair_edge {S : Finset V} {x y : V} :
    s(x,y) ∈ edges S ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  simp [edges, and_assoc]

end E614

/- Equivalence between induced degrees and counting neighbors in an edge family. -/
namespace E614
open Finset
open scoped Classical

private theorem induced_degree {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (v : T) :
    (G.induce (T : Set (Fin n))).degree v = deg G.edgeFinset T v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, deg]
  refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
  · intro w hw
    refine mem_filter.mpr ⟨w.property, ?_⟩
    rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      ← SimpleGraph.induce_adj (u := v) (v := w), ← SimpleGraph.mem_neighborFinset]
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro w hw
    obtain ⟨hwT, hwG⟩ := mem_filter.mp hw
    refine ⟨⟨w, hwT⟩, ?_, rfl⟩
    rwa [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
      ← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset]

theorem bridge (n k m : ℕ) :
    (∃ G : SimpleGraph (Fin n), G.edgeFinset.card = m ∧
      ∀ s : Finset (Fin n), s.card = k + 2 →
        ∃ v : s, k ≤ (G.induce (s : Set (Fin n))).degree v) ↔
    ∃ E : Finset (Sym2 (Fin n)), E ⊆ edges (univ : Finset (Fin n)) ∧ Good E univ k ∧ E.card = m := by
  constructor
  · rintro ⟨G, hcard, hG⟩
    refine ⟨G.edgeFinset, ?_, ?_, hcard⟩
    · intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact pair_edge.mpr ⟨mem_univ _, mem_univ _, he.ne⟩
    · intro T _ hT
      obtain ⟨v, hv⟩ := hG T hT
      exact ⟨v, v.property, (induced_degree G T v) ▸ hv⟩
  · rintro ⟨E, hE, hgood, hcard⟩
    obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin n), G = SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) :=
      ⟨_, rfl⟩
    have heq : G.edgeFinset = E := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hG,
          SimpleGraph.fromEdgeSet_adj]
        exact ⟨fun h => h.1, fun h => ⟨h, (pair_edge.mp (hE h)).2.2⟩⟩
    refine ⟨G, by rwa [heq], ?_⟩
    intro T hT
    obtain ⟨v, hvT, hv⟩ := hgood T (subset_univ T) hT
    refine ⟨⟨v, hvT⟩, ?_⟩
    rwa [induced_degree, heq]

end E614

/- Add vertices one at a time, joining each to all but one earlier vertex. -/

namespace E614
open Finset
variable {V : Type} [DecidableEq V]

private theorem upper_on {k d : ℕ} (S : Finset V) (hs : S.card = k + 1 + d) :
    ∃ E : Finset (Sym2 V), E ⊆ edges S ∧ Good E S k ∧ E.card ≤ d * k + d.choose 2 := by
  induction d generalizing S with
  | zero =>
    refine ⟨∅, empty_subset _, ?_, by simp⟩
    intro T ht hc
    have := card_le_card ht
    omega
  | succ d ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have hprev : (S.erase x).card = k + 1 + d := by
      rw [card_erase_of_mem hx]
      omega
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (S.erase x).card by omega)
    obtain ⟨E, hE, hgood, hsize⟩ := ih (S.erase x) hprev
    let B := ((S.erase x).erase y).image fun z => s(x,z)
    refine ⟨E ∪ B, ?_, ?_, ?_⟩
    · intro e he
      rcases mem_union.mp he with he | he
      · obtain ⟨h, hd⟩ := mem_filter.mp (hE he)
        exact mem_filter.mpr ⟨sym2_mono (erase_subset _ _) h, hd⟩
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp he
        obtain ⟨hzx, hzS⟩ := mem_erase.mp (mem_erase.mp hz).2
        exact pair_edge.mpr ⟨hx, hzS, hzx.symm⟩
    · intro T ht hc
      by_cases hxt : x ∈ T
      · refine ⟨x, hxt, ?_⟩
        have hcard : k ≤ ((T.erase x).erase y).card := by
          by_cases hyt : y ∈ T.erase x
          · rw [card_erase_of_mem hyt, card_erase_of_mem hxt]
            omega
          · rw [erase_eq_of_notMem hyt, card_erase_of_mem hxt]
            omega
        apply hcard.trans
        apply card_le_card
        intro z hz
        obtain ⟨hzy, hz⟩ := mem_erase.mp hz
        obtain ⟨hzx, hzt⟩ := mem_erase.mp hz
        exact mem_filter.mpr ⟨hzt, mem_union.mpr (.inr (mem_image.mpr
          ⟨z, mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, ht hzt⟩⟩, rfl⟩))⟩
      · obtain ⟨z, hzt, hz⟩ := hgood T (subset_erase.mpr ⟨ht, hxt⟩) hc
        refine ⟨z, hzt, hz.trans (card_le_card ?_)⟩
        intro t h
        obtain ⟨htt, he⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨htt, mem_union.mpr (.inl he)⟩
    · have hB : B.card ≤ k + d := by
        apply card_image_le.trans
        rw [card_erase_of_mem hy]
        omega
      apply (card_union_le E B).trans
      rw [Nat.succ_mul, Nat.choose_succ_succ d 1, Nat.choose_one_right]
      change E.card + B.card ≤ d * k + k + (d + d.choose 2)
      omega

theorem upper {n k d : ℕ} (hn : n = k + 1 + d) :
    ∃ E : Finset (Sym2 (Fin n)), E ⊆ edges (univ : Finset (Fin n)) ∧
      Good E univ k ∧ E.card ≤ d * k + d.choose 2 :=
  upper_on univ (by rw [card_univ, Fintype.card_fin]; exact hn)

end E614

/- A degree dichotomy from testing all subsets of size k + 2. -/

namespace E614
open Finset
variable {V : Type} [DecidableEq V]

/-- If no vertex misses at most one other vertex, select each high-degree
vertex together with two of its nonneighbors. A test set containing all
these triples cannot have a vertex of degree at least k. -/
theorem high {E : Finset (Sym2 V)} {S : Finset V} {k d c : ℕ}
    (hE : E ⊆ edges S) (hS : S.card = k+1+d) (hd : 1 ≤ d) (hk : 3*c ≤ k+2)
    (hg : Good E S k) :
    (∃ x ∈ S, k+d-1 ≤ deg E S x) ∨ c+1 ≤ (S.filter fun x => k ≤ deg E S x).card := by
  let A := S.filter fun x => k ≤ deg E S x
  by_cases h : ∃ x ∈ S, k+d-1 ≤ deg E S x
  · exact Or.inl h
  right
  change c + 1 ≤ A.card
  by_contra! hA
  have triples (x : V) (hx : x ∈ A) :
      ∃ B : Finset V, {x} ⊆ B ∧ B ⊆ S.filter (fun y => s(x,y) ∉ E) ∧ B.card = 3 := by
    have hxs := (mem_filter.mp hx).1
    have hn : s(x,x) ∉ E := fun he => (pair_edge.mp (hE he)).2.2 rfl
    have hsmall : ¬ k+d-1 ≤ deg E S x := fun he => h ⟨x, hxs, he⟩
    unfold deg at hsmall
    have hsum := card_filter_add_card_filter_not (s := S) (fun y => s(x,y) ∈ E)
    exact exists_subsuperset_card_eq
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hxs, hn⟩))
      (by simp) (by omega)
  choose! B _ hB hcard using triples
  have hU : A.biUnion B ⊆ S :=
    biUnion_subset.mpr fun x hx => (hB x hx).trans (filter_subset _ _)
  have hc : (A.biUnion B).card ≤ k+2 := by
    calc
      _ ≤ ∑ x ∈ A, (B x).card := card_biUnion_le
      _ = ∑ _x ∈ A, 3 := sum_congr rfl hcard
      _ ≤ k+2 := by rw [sum_const, smul_eq_mul]; omega
  obtain ⟨T, hUT, hTS, hT⟩ := exists_subsuperset_card_eq hU hc (by omega)
  obtain ⟨x, hx, hgx⟩ := hg T hTS hT
  have ha : x ∈ A := mem_filter.mpr ⟨hTS hx,
    hgx.trans (card_le_card (filter_subset_filter (fun y => s(x,y) ∈ E) hTS))⟩
  have hBT : B x ⊆ T := (subset_biUnion_of_mem B ha).trans hUT
  have hbad : B x ⊆ T.filter fun y => s(x,y) ∉ E :=
    fun _ hy => mem_filter.mpr ⟨hBT hy, (mem_filter.mp (hB x ha hy)).2⟩
  have hthree : 3 ≤ (T.filter fun y => s(x,y) ∉ E).card :=
    (hcard x ha).symm.le.trans (card_le_card hbad)
  have hsum := card_filter_add_card_filter_not (s := T) (fun y => s(x,y) ∈ E)
  unfold deg at hgx
  omega

end E614

/-
## Edge counts after removing a vertex

The degree sum over a subset counts an edge at most once, except for
edges with both ends in the subset.  We derive the requisite bound by
deleting one vertex at a time, keeping the induced graph on the rest.
-/

namespace E614
open Finset
variable {V : Type} [DecidableEq V]

private lemma induced_deg {E : Finset (Sym2 V)} {S T U : Finset V}
    (hE : E ⊆ edges S) (hT : T ⊆ U) {y : V} (hy : y ∈ T) :
    deg (E ∩ edges U) T y = deg E T y := by
  unfold deg
  congr 1
  apply filter_congr
  intro z hz
  rw [mem_inter, pair_edge]
  exact ⟨And.left, fun he => ⟨he, hT hy, hT hz, (pair_edge.mp (hE he)).2.2⟩⟩

private lemma drop_vertex (E : Finset (Sym2 V)) (S : Finset V) (x : V) :
    deg E S x + (E ∩ edges (S.erase x)).card ≤ E.card := by
  let L := S.filter fun y => s(x,y) ∈ E
  let A := L.image fun y => s(x,y)
  have hc : A.card = deg E S x := by
    refine card_image_of_injective L ?_
    intro y z h
    rcases Sym2.eq_iff.mp h with h' | h'
    · exact h'.2
    · exact h'.2.trans h'.1
  have ha : A ⊆ E := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hy).2
  have hd : Disjoint A (E ∩ edges (S.erase x)) := by
    refine disjoint_left.mpr ?_
    intro e he h'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact notMem_erase x S (pair_edge.mp (mem_inter.mp h').2).1
  rw [← hc, ← card_union_of_disjoint hd]
  exact card_le_card (union_subset ha inter_subset_left)

private lemma choose_step (n : ℕ) : (n+1).choose 2 = n + n.choose 2 := by
  exact (Nat.choose_succ_succ n 1).trans (congrArg (· + n.choose 2) (Nat.choose_one_right n))

private lemma degree_sum {E : Finset (Sym2 V)} {S T : Finset V}
    (hE : E ⊆ edges S) (hT : T ⊆ S) :
    (∑ x ∈ T, deg E S x) ≤ E.card + T.card.choose 2 := by
  induction T using Finset.induction_on generalizing E S with
  | empty => simp
  | insert x T hx ih =>
    let U := S.erase x
    let A := E ∩ edges U
    have hu : T ⊆ U := by
      intro y hy
      exact mem_erase.mpr ⟨by rintro rfl; exact hx hy, hT (mem_insert_of_mem hy)⟩
    have hind := ih (E := A) (S := U) inter_subset_right hu
    have hdel : deg E S x + A.card ≤ E.card := drop_vertex E S x
    have hsum : (∑ y ∈ T, deg E S y) ≤ (∑ y ∈ T, deg A U y) + T.card := by
      calc
        _ ≤ ∑ y ∈ T, (deg A U y + 1) := by
          apply sum_le_sum
          intro y hy
          rw [show deg A U y = deg E U y from induced_deg hE (Subset.refl U) (hu hy)]
          unfold U deg
          rw [filter_erase]
          by_cases h : x ∈ S.filter (fun z => s(y,z) ∈ E)
          · exact (card_erase_add_one h).symm.le
          · rw [erase_eq_of_notMem h]
            omega
        _ = _ := by simp [sum_add_distrib]
    rw [sum_insert hx, card_insert_of_notMem hx, choose_step]
    omega

theorem lower
    {E : Finset (Sym2 V)} {S : Finset V} {k d c : ℕ}
    (hE : E ⊆ edges S) (hS : S.card = k+1+d) (hc : 3*c ≤ k+2)
    (hk : d*k + d.choose 2 + (c+1).choose 2 ≤ (c+1)*k) (hg : Good E S k) :
    d*k + d.choose 2 ≤ E.card := by
  induction d generalizing E S with
  | zero => simp
  | succ d ih =>
    rcases high hE hS (by omega) hc hg with ⟨x,hx,hdeg⟩ | hmany
    · let U := S.erase x
      let A := E ∩ edges U
      have hU : U.card = k + 1 + d := by
        have := card_erase_add_one hx
        unfold U
        omega
      have hg' : Good A U k := by
        intro T hT hcard
        obtain ⟨y,hy,hd⟩ := hg T (hT.trans (erase_subset x S)) hcard
        exact ⟨y,hy,hd.trans (induced_deg hE hT hy).ge⟩
      rw [Nat.succ_mul, choose_step] at hk ⊢
      have hind := ih (E := A) (S := U) inter_subset_right hU (by omega) hg'
      have hdel : deg E S x + A.card ≤ E.card := drop_vertex E S x
      omega
    · obtain ⟨T,ht,htc⟩ := exists_subset_card_eq hmany
      have hl : T.card * k ≤ ∑ y ∈ T, deg E S y := by
        simpa using sum_le_sum (s := T) (f := fun _ => k) (g := deg E S)
          (fun y hy => (mem_filter.mp (ht hy)).2)
      have hs := hl.trans (degree_sum hE (ht.trans (filter_subset _ _)))
      rw [htc] at hs
      omega

end E614

/- The exact value at k = 1 follows from Mantel's theorem. -/

namespace E614
open Finset SimpleGraph
open scoped Classical

private theorem good_one_iff {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    Good G.edgeFinset univ 1 ↔ Gᶜ.CliqueFree 3 := by
  constructor
  · intro hg T hc
    obtain ⟨x, hx, hd⟩ := hg T (subset_univ T) hc.card_eq
    obtain ⟨y, hy⟩ := one_le_card.mp hd
    obtain ⟨hyT, he⟩ := mem_filter.mp hy
    rw [mem_edgeFinset, mem_edgeSet] at he
    exact (compl_adj G x y |>.mp (hc.isClique hx hyT he.ne)).2 he
  · intro hc T _ ht
    by_contra hn
    refine hc T ⟨?_, ht⟩
    intro x hx y hy hxy
    refine (compl_adj G x y).mpr ⟨hxy, fun he => hn ⟨x, hx, ?_⟩⟩
    exact one_le_card.mpr ⟨y, mem_filter.mpr ⟨hy, mem_edgeFinset.mpr ((mem_edgeSet G).mpr he)⟩⟩

private theorem card_compl_add {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] [Fintype Gᶜ.edgeSet] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := by
  have hU : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_union, mem_edgeFinset, mem_edgeFinset, mem_edgeFinset,
        mem_edgeSet, mem_edgeSet, mem_edgeSet, compl_adj, top_adj]
      exact ⟨fun h => h.elim (fun a => a.ne) And.left,
        fun h => (em (G.Adj x y)).imp_right fun hh => ⟨h, hh⟩⟩
  have hI : G.edgeFinset ∩ Gᶜ.edgeFinset = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_inter, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet, compl_adj]
      exact fun h => h.2.2 h.1
  rw [← card_union_add_card_inter, hU, hI, card_empty, Nat.add_zero,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private theorem turan_two (n : ℕ) :
    (turanGraph n 2).edgeFinset.card = n * n / 4 := by
  rw [card_edgeFinset_turanGraph]
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · simp [h, sq]
  · have hh : n * n = 4 * (n / 2 * (n / 2 + 1)) + 1 := by
      have he : n = 2 * (n / 2) + 1 := by omega
      calc
        _ = (2 * (n / 2) + 1) * (2 * (n / 2) + 1) := congrArg (fun t => t * t) he
        _ = _ := by ring
    simp [h, sq]
    omega

theorem mantel (n : ℕ) :
    IsLeast {m : ℕ | ∃ E : Finset (Sym2 (Fin n)), E ⊆ edges (univ : Finset (Fin n)) ∧
      Good E univ 1 ∧ E.card = m} (n.choose 2 - n * n / 4) := by
  constructor
  · refine ⟨(turanGraph n 2)ᶜ.edgeFinset, ?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        exact pair_edge.mpr ⟨mem_univ _, mem_univ _, he.ne⟩
    · rw [good_one_iff, compl_compl]
      exact turanGraph_cliqueFree (r := 2) (by decide)
    · have h := card_compl_add (turanGraph n 2)
      rw [turan_two] at h
      omega
  · rintro m ⟨E, hE, hgood, rfl⟩
    let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
    have heq : G.edgeFinset = E := by
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet]
        unfold G
        rw [fromEdgeSet_adj]
        exact ⟨fun h => h.1, fun h => ⟨h, (pair_edge.mp (hE h)).2.2⟩⟩
    rw [← heq, good_one_iff] at hgood
    have hu := (isTuranMaximal_turanGraph (n := n) (r := 2) (by decide)).2 hgood
    rw [turan_two] at hu
    have h := card_compl_add G
    rw [heq] at h
    omega

end E614

/- A bound on the number of common neighbors in the complement. -/
namespace E614
open Finset
variable {V : Type} [DecidableEq V]

/-- A vertex sees every other vertex of the induced set in exactly one of
the graph and its complement. -/
theorem degree_compl {S T : Finset V} {E : Finset (Sym2 V)}
    (hE : E ⊆ edges S) (hT : T ⊆ S) {x : V} (hx : x ∈ T) :
    deg E T x + deg (edges S \ E) T x = T.card - 1 := by
  have hd : Disjoint (T.filter fun y => s(x,y) ∈ E)
      (T.filter fun y => s(x,y) ∈ edges S \ E) := by
    refine disjoint_left.mpr fun _ hy hz => ?_
    exact (mem_sdiff.mp (mem_filter.mp hz).2).2 (mem_filter.mp hy).2
  have hu : (T.filter fun y => s(x,y) ∈ E) ∪
      (T.filter fun y => s(x,y) ∈ edges S \ E) = T.erase x := by
    ext y
    rw [mem_union, mem_filter, mem_filter, mem_sdiff, mem_erase]
    constructor
    · rintro (⟨hy, h⟩ | ⟨hy, h, _⟩)
      · exact ⟨((pair_edge.mp (hE h)).2.2).symm, hy⟩
      · exact ⟨((pair_edge.mp h).2.2).symm, hy⟩
    · rintro ⟨hyx, hy⟩
      by_cases h : s(x,y) ∈ E
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, pair_edge.mpr ⟨hT hx, hT hy, hyx.symm⟩, h⟩
  rw [deg, deg, ← card_union_of_disjoint hd, hu, card_erase_of_mem hx]

/-- The complement cannot contain a complete bipartite graph with parts
of sizes two and `k`. Its vertices would all have at least two missing edges. -/
theorem codegree {S : Finset V} {E : Finset (Sym2 V)} {k : ℕ}
    (hE : E ⊆ edges S) (hg : Good E S k) (hk : 2 ≤ k) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    (S.filter fun z => s(x,z) ∈ edges S \ E ∧ s(y,z) ∈ edges S \ E).card ≤ k - 1 := by
  by_contra ht
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq
    (show k ≤ (S.filter fun z => s(x,z) ∈ edges S \ E ∧ s(y,z) ∈ edges S \ E).card by omega)
  have hc : ∀ z ∈ A, z ∈ S ∧ s(x,z) ∈ edges S \ E ∧ s(y,z) ∈ edges S \ E :=
    fun z hz => mem_filter.mp (hA hz)
  have hxA : x ∉ A := fun h =>
    (pair_edge.mp (mem_sdiff.mp (hc x h).2.1).1).2.2 rfl
  have hyA : y ∉ A := fun h =>
    (pair_edge.mp (mem_sdiff.mp (hc y h).2.2).1).2.2 rfl
  let T := insert x (insert y A)
  have hAT : A ⊆ T := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have hTS : T ⊆ S :=
    insert_subset hx (insert_subset hy (fun z hz => (hc z hz).1))
  have hT : T.card = k + 2 := by
    rw [show T = insert x (insert y A) from rfl, card_insert_of_notMem (by simp [hxy, hxA]),
      card_insert_of_notMem hyA, hcard]
  obtain ⟨v, hv, d⟩ := hg T hTS hT
  have he := degree_compl hE hTS hv
  have hd : 2 ≤ deg (edges S \ E) T v := by
    rcases mem_insert.mp hv with rfl | hv
    · rw [deg]
      exact hk.trans (hcard ▸ card_le_card (show A ⊆ _ from
        fun z hz => mem_filter.mpr ⟨hAT hz, (hc z hz).2.1⟩))
    rcases mem_insert.mp hv with rfl | hv
    · rw [deg]
      exact hk.trans (hcard ▸ card_le_card (show A ⊆ _ from
        fun z hz => mem_filter.mpr ⟨hAT hz, (hc z hz).2.2⟩))
    · rw [deg, ← card_pair hxy]
      apply card_le_card
      rw [insert_subset_iff, singleton_subset_iff]
      constructor
      · exact mem_filter.mpr ⟨mem_insert_self _ _, Sym2.eq_swap ▸ (hc v hv).2.1⟩
      · exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),
          Sym2.eq_swap ▸ (hc v hv).2.2⟩
  omega

end E614

/- The codegree bound controls the sum of squared degrees by counting ordered two-edge walks. -/

namespace E614
open Finset
variable {V : Type} [DecidableEq V]

private theorem density_handshake {S : Finset V} {F : Finset (Sym2 V)}
    (hF : F ⊆ edges S) : (∑ x ∈ S, deg F S x) = 2 * F.card := by
  calc
    _ = ∑ x ∈ S, (F.filter fun e => x ∈ e).card := by
      refine sum_congr rfl fun x _ => ?_
      refine card_bij (fun y _ => s(x,y)) ?_ ?_ ?_
      · intro y hy
        exact mem_filter.mpr ⟨(mem_filter.mp hy).2, Sym2.mem_mk_left _ _⟩
      · intro y _ z _ h
        simp at h
        exact h.elim id fun h => h.2.trans h.1
      · intro e he
        obtain ⟨heF, hxe⟩ := mem_filter.mp he
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
        exact ⟨y, mem_filter.mpr ⟨(pair_edge.mp (hF heF)).2.1, heF⟩, rfl⟩
    _ = ∑ e ∈ F, (S.filter fun x => x ∈ e).card := by
      simp_rw [card_filter]
      exact sum_comm
    _ = ∑ _e ∈ F, 2 := by
      refine sum_congr rfl fun e he => ?_
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hx, hy, hxy⟩ := pair_edge.mp (hF he)
        have hpair : (S.filter fun z => z ∈ s(x,y)) = {x, y} := by
          ext z
          simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
          exact and_iff_right_of_imp (by rintro (rfl | rfl) <;> assumption)
        rw [hpair, card_pair hxy]
    _ = _ := by simp [mul_comm]

private theorem density_walks (S : Finset V) (F : Finset (Sym2 V)) :
    (∑ z ∈ S, deg F S z ^ 2) =
      ∑ x ∈ S, ∑ y ∈ S, (S.filter fun z => s(x,z) ∈ F ∧ s(y,z) ∈ F).card := by
  calc
    _ = ∑ z ∈ S, ∑ x ∈ S, ∑ y ∈ S, if s(x,z) ∈ F ∧ s(y,z) ∈ F then 1 else 0 := by
      refine sum_congr rfl fun z _ => ?_
      rw [sq, deg, card_filter, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [show s(z,x) = s(x,z) from Sym2.eq_swap, show s(z,y) = s(y,z) from Sym2.eq_swap]
      by_cases hx : s(x,z) ∈ F <;> simp [hx]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      simp_rw [card_filter]

theorem density {S : Finset V} {F : Finset (Sym2 V)} {k : ℕ}
    (hF : F ⊆ edges S)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (S.filter fun z => s(x,z) ∈ F ∧ s(y,z) ∈ F).card ≤ k-1) :
    4*F.card^2 ≤ 2*S.card*F.card + (k-1)*S.card^2*(S.card-1) := by
  have hw : (∑ z ∈ S, deg F S z ^ 2) ≤
      ∑ x ∈ S, ((S.card-1) * (k-1) + deg F S x) := by
    rw [density_walks]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_erase_add _ _ hx]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _y ∈ S.erase x, (k-1) := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨hne, hys⟩ := mem_erase.mp hy
          exact hc x hx y hys hne.symm
        _ = _ := by simp [card_erase_of_mem hx]
    · simp [deg]
  rw [sum_add_distrib, density_handshake hF, sum_const, smul_eq_mul] at hw
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := deg F S)
  rw [density_handshake hF] at hcs
  calc
    4 * F.card ^ 2 = (2 * F.card) ^ 2 := by ring
    _ ≤ _ := hcs
    _ ≤ _ := Nat.mul_le_mul_left S.card hw
    _ = _ := by ring

end E614

/-
## Forbidden edge patterns

On a set of k+2 vertices, choose two distinct neighbors of each vertex.
The corresponding union of unordered pairs witnesses minimum degree at
least two.  Every graph with that minimum degree contains such a union.
-/

namespace E614
open Finset
variable {V : Type} [DecidableEq V]

private abbrev Selections (T : Finset V) :=
  (x : T) → ↥((T.erase x.val).powersetCard 2)

private def selectedEdges (T : Finset V) (f : Selections T) : Finset (Sym2 V) :=
  (univ : Finset T).biUnion fun x => (f x).val.image fun y => s(x.val,y)

def patterns (S : Finset V) (k : ℕ) : Finset (Finset (Sym2 V)) :=
  (S.powersetCard (k+2)).biUnion fun T =>
    (univ : Finset (Selections T)).image (selectedEdges T)

private lemma selectedEdges_subset {T : Finset V} {f : Selections T} {F : Finset (Sym2 V)} :
    selectedEdges T f ⊆ F ↔ ∀ x : T, ∀ y ∈ (f x).val, s(x.val,y) ∈ F := by
  constructor
  · intro h x y hy
    exact h (mem_biUnion.mpr ⟨x, mem_univ _, mem_image.mpr ⟨y,hy,rfl⟩⟩)
  · intro h e he
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact h x y hy

theorem patterns_sub {S : Finset V} {k : ℕ} {P : Finset (Sym2 V)}
    (h : P ∈ patterns S k) : P ⊆ edges S := by
  obtain ⟨T,hT,hP⟩ := mem_biUnion.mp h
  obtain ⟨f,_,rfl⟩ := mem_image.mp hP
  have ht := (mem_powersetCard.mp hT).1
  apply selectedEdges_subset.mpr
  intro x y hy
  obtain ⟨hne,hyt⟩ := mem_erase.mp ((mem_powersetCard.mp (f x).property).1 hy)
  exact pair_edge.mpr ⟨ht x.property, ht hyt, hne.symm⟩

theorem patterns_hit {S : Finset V} {k : ℕ} {F : Finset (Sym2 V)} (hF : F ⊆ edges S) :
    (∃ P ∈ patterns S k, P ⊆ F) ↔ ∃ T ⊆ S, T.card = k+2 ∧ ∀ x ∈ T, 2 ≤ deg F T x := by
  constructor
  · rintro ⟨P,hP,hPF⟩
    obtain ⟨T,hT,hP⟩ := mem_biUnion.mp hP
    obtain ⟨f,_,rfl⟩ := mem_image.mp hP
    obtain ⟨ht,htc⟩ := mem_powersetCard.mp hT
    refine ⟨T,ht,htc,?_⟩
    intro x hx
    let a : T := ⟨x,hx⟩
    obtain ⟨ha,hac⟩ := mem_powersetCard.mp (f a).property
    rw [← hac, deg]
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨(mem_erase.mp (ha hy)).2, selectedEdges_subset.mp hPF a y hy⟩
  · rintro ⟨T,ht,htc,hdeg⟩
    have choices (x : T) : ∃ U ∈ (T.erase x.val).powersetCard 2,
        ∀ y ∈ U, s(x.val,y) ∈ F := by
      obtain ⟨U,hu,huc⟩ := exists_subset_card_eq (hdeg x.val x.property)
      refine ⟨U,mem_powersetCard.mpr ⟨?_,huc⟩,fun y hy => (mem_filter.mp (hu hy)).2⟩
      intro y hy
      obtain ⟨hyt,he⟩ := mem_filter.mp (hu hy)
      exact mem_erase.mpr ⟨(pair_edge.mp (hF he)).2.2.symm,hyt⟩
    let f : Selections T := fun x => ⟨(choices x).choose,(choices x).choose_spec.1⟩
    refine ⟨selectedEdges T f,mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨ht,htc⟩,
      mem_image.mpr ⟨f,mem_univ _,rfl⟩⟩,selectedEdges_subset.mpr ?_⟩
    exact fun x => (choices x).choose_spec.2

end E614

/- A computable order for scanning finite families of labeled graphs. -/
namespace E614
open Finset
variable {n : ℕ}

private def adjacencyKey (P : Finset (Sym2 (Fin n))) : List (List ℕ) :=
  List.ofFn fun x : Fin n => List.ofFn fun y : Fin n => if s(x,y) ∈ P then 1 else 0

private theorem adjacencyKey_injective :
    Function.Injective (adjacencyKey (n := n)) := by
  intro P Q h
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    unfold adjacencyKey at h
    have hxy := congrFun (List.ofFn_injective (congrFun (List.ofFn_injective h) x)) y
    by_cases hp : s(x,y) ∈ P <;> by_cases hq : s(x,y) ∈ Q <;> simp_all

private def linearSort {α : Type} [LinearOrder α] (A : Finset α) : List α :=
  A.sort (· ≤ ·)

/-- Order a finite graph family lexicographically by adjacency matrices. -/
def ordered (A : Finset (Finset (Sym2 (Fin n)))) : List (Finset (Sym2 (Fin n))) :=
  @linearSort _ (LinearOrder.lift' adjacencyKey adjacencyKey_injective) A

@[simp] theorem mem_ordered {A : Finset (Finset (Sym2 (Fin n)))}
    {P : Finset (Sym2 (Fin n))} : P ∈ ordered A ↔ P ∈ A := by
  simp [ordered, linearSort]

end E614

/- Inclusion-exclusion over unions of local patterns. -/

namespace E614
open Finset
variable {α : Type} [DecidableEq α]

/-- Count j-subsets of an M-element universe avoiding the remaining patterns,
with a union U already forced. Prune a branch when its union grows too large. -/
def sieve (M j : ℕ) : List (Finset α) → Finset α → ℕ
  | [], U => if U.card ≤ j then (M - U.card).choose (j - U.card) else 0
  | P :: L, U => if U.card ≤ j ∧ ¬ P ⊆ U then
      sieve M j L U - sieve M j L (U ∪ P) else 0

private theorem contain_count (X U : Finset α) (j : ℕ) (hu : U ⊆ X) (hj : U.card ≤ j) :
    ((X.powersetCard j).filter (fun F => U ⊆ F)).card =
      (X.card - U.card).choose (j - U.card) := by
  rw [← card_sdiff_of_subset hu, ← card_powersetCard]
  refine card_bij' (fun F _ => F \ U) (fun W _ => U ∪ W) ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨h,hh⟩ := mem_filter.mp hF
    obtain ⟨hf,he⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hf (by rfl),
      (card_sdiff_of_subset hh).trans (by rw [he])⟩
  · intro W hW
    obtain ⟨hw,he⟩ := mem_powersetCard.mp hW
    have hd : Disjoint U W := disjoint_sdiff.mono_right hw
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hu (hw.trans sdiff_subset),
      by rw [card_union_of_disjoint hd, he]; omega⟩, subset_union_left⟩
  · intro F hF
    exact union_sdiff_of_subset (mem_filter.mp hF).2
  · intro W hW
    have hd : Disjoint U W := disjoint_sdiff.mono_right (mem_powersetCard.mp hW).1
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd.symm]

private theorem avoid_count (X U : Finset α) (j : ℕ) (L : List (Finset α))
    (hu : U ⊆ X) (hl : ∀ P ∈ L, P ⊆ X) :
    sieve X.card j L U =
      ((X.powersetCard j).filter (fun F => U ⊆ F ∧ ∀ P ∈ L, ¬ P ⊆ F)).card := by
  induction L generalizing U with
  | nil =>
    simp only [sieve, List.not_mem_nil, false_implies, implies_true, and_true]
    split
    · exact (contain_count X U j hu ‹_›).symm
    · symm
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro F hF
      obtain ⟨hm,h⟩ := mem_filter.mp hF
      have := (mem_powersetCard.mp hm).2
      have := card_le_card h
      omega
  | cons P L ih =>
    rw [sieve]
    split
    · have hp := hl P (by simp)
      have hr : ∀ Q ∈ L, Q ⊆ X := fun Q h => hl Q (by simp [h])
      rw [ih U hu hr, ih (U ∪ P) (union_subset hu hp) hr]
      let A := (X.powersetCard j).filter (fun F => U ⊆ F ∧ ∀ Q ∈ L, ¬ Q ⊆ F)
      have h1 : (X.powersetCard j).filter (fun F => U ∪ P ⊆ F ∧ ∀ Q ∈ L, ¬ Q ⊆ F) =
          A.filter (fun F => P ⊆ F) := by
        ext F
        simp only [A, mem_filter, union_subset_iff]
        tauto
      have h2 : (X.powersetCard j).filter (fun F =>
          U ⊆ F ∧ ∀ Q ∈ P :: L, ¬ Q ⊆ F) = A.filter (fun F => ¬ P ⊆ F) := by
        ext F
        simp only [A, mem_filter, List.forall_mem_cons]
        tauto
      rw [h1,h2]
      have h := card_filter_add_card_filter_not (s := A) (fun F => P ⊆ F)
      exact Nat.sub_eq_of_eq_add (by rw [add_comm]; exact h.symm)
    · symm
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro F hF
      obtain ⟨hm,h,ha⟩ := mem_filter.mp hF
      exact ‹¬ (U.card ≤ j ∧ ¬ P ⊆ U)›
        ⟨(card_le_card h).trans_eq (mem_powersetCard.mp hm).2,
         fun hp => ha P (by simp) (hp.trans h)⟩

theorem sieve_pos {X : Finset α} {L : List (Finset α)} {j : ℕ}
    (hl : ∀ P ∈ L, P ⊆ X) :
    0 < sieve X.card j L ∅ ↔ ∃ F ⊆ X, F.card = j ∧ ∀ P ∈ L, ¬ P ⊆ F := by
  rw [avoid_count X ∅ j L (empty_subset _) hl, card_pos]
  simp only [Finset.Nonempty, mem_filter, mem_powersetCard, empty_subset, true_and, and_assoc]

end E614

/- The exact coefficient test for complement sizes. -/
namespace E614
open Finset
variable {n k : ℕ}

theorem edge_count (n : ℕ) :
    (edges (univ : Finset (Fin n))).card = n.choose 2 := by
  have he : edges (univ : Finset (Fin n)) = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => simp
  rw [he, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Retain only inclusion-minimal patterns. -/
def basis {α : Type} [DecidableEq α] (A : Finset (Finset α)) : Finset (Finset α) :=
  A.filter fun P => ∀ Q ∈ A, ¬ Q ⊂ P

private theorem basis_sub {α : Type} [DecidableEq α] (A : Finset (Finset α)) :
    basis A ⊆ A := filter_subset _ _

private theorem basis_hit {α : Type} [DecidableEq α] {A : Finset (Finset α)} {F : Finset α} :
    (∃ P ∈ basis A, P ⊆ F) ↔ ∃ P ∈ A, P ⊆ F := by
  constructor
  · rintro ⟨P,hP,hF⟩
    exact ⟨P,(mem_filter.mp hP).1,hF⟩
  · rintro ⟨P,hP,hF⟩
    obtain ⟨Q,hQ,hmin⟩ := exists_min_image (A.filter (· ⊆ F)) card
      ⟨P,mem_filter.mpr ⟨hP,hF⟩⟩
    obtain ⟨hq,hsub⟩ := mem_filter.mp hQ
    refine ⟨Q,mem_filter.mpr ⟨hq,?_⟩,hsub⟩
    intro R hr hlt
    exact (card_lt_card hlt).not_ge (hmin R (mem_filter.mpr ⟨hr,hlt.1.trans hsub⟩))

private theorem avoid_iff {F : Finset (Sym2 (Fin n))}
    (hF : F ⊆ edges univ) :
    (∀ P ∈ ordered (basis (patterns (univ : Finset (Fin n)) k)), ¬ P ⊆ F) ↔
      Good (edges univ \ F) univ k := by
  have hd {T : Finset (Fin n)} {x : Fin n} (hx : x ∈ T) :
      deg (edges univ \ F) T x + deg F T x = T.card - 1 := by
    rw [add_comm]
    exact degree_compl hF (subset_univ T) hx
  have he : (∀ P ∈ ordered (basis (patterns (univ : Finset (Fin n)) k)), ¬ P ⊆ F) ↔
      ¬ ∃ P ∈ basis (patterns (univ : Finset (Fin n)) k), P ⊆ F := by
    simp only [mem_ordered, not_exists, not_and]
  rw [he, basis_hit, patterns_hit hF]
  constructor
  · intro hn T ht hT
    by_contra hb
    apply hn
    refine ⟨T,ht,hT,?_⟩
    intro x hx
    have := hd hx
    have hlt : ¬ k ≤ deg (edges univ \ F) T x := fun h => hb ⟨x,hx,h⟩
    omega
  · rintro hg ⟨T,ht,hT,h⟩
    obtain ⟨x,hx,hg⟩ := hg T ht hT
    have := hd hx
    have := h x hx
    omega

/-- Only indices satisfying the common-neighbor bound reach the sieve. -/
def coeff (n k j : ℕ) : ℕ :=
  if 4*j^2 ≤ 2*n*j + (k-1)*n^2*(n-1) then
    sieve (n.choose 2) j (ordered (basis (patterns (univ : Finset (Fin n)) k))) ∅
  else 0

theorem coeff_pos (hk : 2 ≤ k) (j : ℕ) :
    0 < coeff n k j ↔ ∃ F ⊆ edges (univ : Finset (Fin n)),
      F.card = j ∧ Good (edges univ \ F) univ k := by
  have hl : ∀ P ∈ ordered (basis (patterns (univ : Finset (Fin n)) k)), P ⊆ edges univ :=
    fun P hp => patterns_sub (basis_sub _ (mem_ordered.mp hp))
  unfold coeff
  split
  · rw [← edge_count, sieve_pos hl]
    exact exists_congr fun F => and_congr_right fun h => and_congr_right fun _ => avoid_iff h
  · rename_i h
    refine ⟨by simp, ?_⟩
    rintro ⟨F,hF,rfl,hg⟩
    have hc := Finset.sdiff_sdiff_eq_self hF
    have he := density (k := k) hF (by
      intro x hx y hy hxy
      have hh := codegree (E := edges univ \ F) sdiff_subset hg hk hx hy hxy
      rwa [hc] at hh)
    rw [card_univ, Fintype.card_fin] at he
    exact (h he).elim

end E614

/- Extracting the extremal number from the coefficient support. -/

namespace E614
open Finset
variable {n k : ℕ}

/-- An upper bound from successively adding vertices, each adjacent to
all but one of the earlier vertices. -/
def cost (n k : ℕ) : ℕ :=
  let d := n - (k+1)
  d*k + d.choose 2

/-- Count feasible complement sizes, skipping the initial segment certified
by the construction. -/
def levels (n k : ℕ) : Finset ℕ :=
  (range (n.choose 2 + 1)).filter fun j =>
    n.choose 2 ≤ j + cost n k ∧ 0 < coeff n k j

/-- First handle the empty and triangle-free cases. The next test detects
when the construction supplies the exact answer. Otherwise count the
additional positive coefficients beginning at the guaranteed level. -/
def formula (n k : ℕ) : ℕ :=
  let c := (k+2)/3
  if k = 0 ∨ n < k+2 then 0
  else if k = 1 then n.choose 2 - n*n/4
  else if cost n k + (c+1).choose 2 ≤ (c+1)*k then cost n k
  else cost n k + 1 - (levels n k).card

private def counts (n k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ E : Finset (Sym2 (Fin n)), E ⊆ edges univ ∧ Good E univ k ∧ E.card = m}

private theorem cost_le (hn : k+2 ≤ n) : cost n k ≤ n.choose 2 := by
  let d := n - (k+1)
  have he : n = k+1+d := by unfold d; omega
  change d*k + d.choose 2 ≤ n.choose 2
  rw [he, Nat.choose_two_right, Nat.choose_two_right]
  have h : d*(d-1) ≤ d*d := Nat.mul_le_mul_left d (Nat.sub_le _ _)
  rw [show k+1+d-1 = k+d by omega]
  have hh : 2*(d*k) + d*(d-1) ≤ (k+1+d)*(k+d) := by nlinarith
  omega

private theorem positive_of_good {E : Finset (Sym2 (Fin n))}
    (hk : 2 ≤ k) (hE : E ⊆ edges univ) (hg : Good E univ k)
    {j : ℕ} (hj : j + E.card ≤ n.choose 2) : 0 < coeff n k j := by
  have hc := card_sdiff_add_card_eq_card hE
  rw [edge_count] at hc
  obtain ⟨F,hF,hjF⟩ := exists_subset_card_eq
    (show j ≤ (edges univ \ E).card by omega)
  refine (coeff_pos hk j).mpr ⟨F,hF.trans sdiff_subset,hjF,?_⟩
  intro T ht hT
  obtain ⟨x,hx,hd⟩ := hg T ht hT
  refine ⟨x,hx,hd.trans (card_le_card ?_)⟩
  intro y hy
  obtain ⟨hyT,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hyT,mem_sdiff.mpr ⟨hE he,fun hh => (mem_sdiff.mp (hF hh)).2 he⟩⟩

private theorem from_levels (hk : 2 ≤ k) (hn : k+2 ≤ n)
    (hup : ∃ E : Finset (Sym2 (Fin n)), E ⊆ edges univ ∧ Good E univ k ∧ E.card ≤ cost n k) :
    IsLeast (counts n k) (cost n k + 1 - (levels n k).card) := by
  have hc := cost_le hn
  obtain ⟨A,hA,hg,ha⟩ := hup
  let a := n.choose 2 - cost n k
  have hstart : a ∈ levels n k := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_,positive_of_good hk hA hg ?_⟩ <;>
      unfold a <;> omega
  obtain ⟨b,hb,hmax⟩ := exists_max_image (levels n k) id ⟨a,hstart⟩
  have hbound : ∀ j ∈ levels n k, j ≤ b := hmax
  obtain ⟨hr,hl,hp⟩ := mem_filter.mp hb
  obtain ⟨F,hF,hFb,hgood⟩ := (coeff_pos hk b).mp hp
  let B := edges univ \ F
  have he : B.card + b = n.choose 2 := by
    simpa only [B, edge_count, hFb] using card_sdiff_add_card_eq_card hF
  have hi : levels n k = Icc a b := by
    ext j
    rw [mem_Icc]
    constructor
    · intro hj
      have := (mem_filter.mp hj).2.1
      exact ⟨by unfold a; omega, hbound j hj⟩
    · rintro ⟨hj,hjb⟩
      have hB : B ⊆ edges univ := sdiff_subset
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),by unfold a at hj; omega,
        positive_of_good hk hB hgood (by omega)⟩
  rw [hi, Nat.card_Icc]
  have eq : cost n k + 1 - (b + 1 - a) = B.card := by unfold a; omega
  rw [eq]
  refine ⟨⟨B,sdiff_subset,hgood,rfl⟩,?_⟩
  rintro m ⟨E,hE,hge,rfl⟩
  by_contra! h
  have hj : b+1 ∈ levels n k := mem_filter.mpr
    ⟨mem_range.mpr (by omega), by omega, positive_of_good hk hE hge (by omega)⟩
  exact Nat.not_succ_le_self b (hbound _ hj)

private theorem formula_spec (n k : ℕ) : IsLeast (counts n k) (formula n k) := by
  unfold formula
  dsimp only
  split
  · rename_i h
    refine ⟨⟨∅,empty_subset _,?_,rfl⟩,fun _ _ => Nat.zero_le _⟩
    intro T ht hh
    have := card_le_card ht
    rw [card_univ, Fintype.card_fin] at this
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨x,hx,by omega⟩
  · rename_i h
    split
    · rename_i h1
      subst k
      exact mantel n
    · have hk : 2 ≤ k := by omega
      have hn : n = k + 1 + (n-(k+1)) := by omega
      have hup := upper hn
      split
      · rename_i hc
        obtain ⟨E,hE,hg,hle⟩ := hup
        have hmin {A : Finset (Sym2 (Fin n))} (ha : A ⊆ edges univ) (hg' : Good A univ k) :
            cost n k ≤ A.card :=
          lower ha (by rw [card_univ, Fintype.card_fin]; exact hn)
            (show 3*((k+2)/3) ≤ k+2 by omega) hc hg'
        refine ⟨⟨E,hE,hg,le_antisymm hle (hmin hE hg)⟩,?_⟩
        rintro m ⟨A,ha,hg',rfl⟩
        exact hmin ha hg'
      · exact from_levels hk (by omega) hup

open scoped Classical in
theorem exact_value (n k : ℕ) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), G.edgeFinset.card = m ∧
        ∀ s : Finset (Fin n), s.card = k + 2 →
          ∃ v : s, k ≤ (G.induce (s : Set (Fin n))).degree v} (formula n k) := by
  simp only [bridge]
  exact formula_spec n k

end E614

def OMA.answer : ℕ → ℕ → ℕ := E614.formula

theorem OMA.solution : Erdos614.erdos_614.answer = OMA.answer → type_of% @Erdos614.erdos_614 := by
  intro h
  rw [h]
  exact E614.exact_value
