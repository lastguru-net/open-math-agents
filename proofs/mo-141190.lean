import OMAStatements.S_mo_141190

/-!
A standalone affirmative answer to MathOverflow 141190.

UlteriorAI's reduction (#194237) combines a cross-rank clopen embedding and a
replication property within each rank. The embedding uses the construction
from #199351 (with the credited Formalpedia development of Thompson's group F).
The clopen replication argument uses the finite simple quotients from #199503.
The original statement was formalized by deepqntm in #179797.
-/

/-!
# Comparing spaces of marked groups at adjacent ranks

A clopen set away from the free marking can be absorbed by a clopen
neighborhood of the free marking if that neighborhood contains countably
many copies accumulating only at the free marking. This turns a clopen copy
of one free marking neighborhood at a lower rank into a homeomorphism of the
two whole spaces.
-/

/-! The clopen inclusion obtained by adjoining an identity generator.
See Thomas, *The bi-embeddability relation for finitely generated groups II*. -/

namespace OMA.S_mo_141190

private def addIdentity (k : ℕ) : FreeGroup (Fin (k + 1)) →* FreeGroup (Fin k) :=
  FreeGroup.lift (Fin.lastCases 1 FreeGroup.of)

private def includeGenerators (k : ℕ) : FreeGroup (Fin k) →* FreeGroup (Fin (k + 1)) :=
  FreeGroup.map Fin.castSucc

private def pullback {k l : ℕ} (f : FreeGroup (Fin k) →* FreeGroup (Fin l))
    (N : MarkedGroups l) : MarkedGroups k :=
  letI : N.1.Normal := N.2
  ⟨N.1.comap f, inferInstance⟩

private theorem continuous_coordinate {k : ℕ} (w : FreeGroup (Fin k)) :
    @Continuous (MarkedGroups k) Prop inferInstance ⊥ (fun N => w ∈ N.1) :=
  continuous_iInf_dom (i := w) continuous_induced_dom

private theorem continuous_pullback {k l : ℕ} (f : FreeGroup (Fin k) →* FreeGroup (Fin l)) :
    Continuous (pullback f) := by
  apply continuous_iInf_rng.mpr
  intro w
  exact continuous_induced_rng.mpr (continuous_coordinate (f w))

private def extraGeneratorTrivial (k : ℕ) : Set (MarkedGroups (k + 1)) :=
  {N | FreeGroup.of (Fin.last k) ∈ N.1}

theorem isClopen_extraGeneratorTrivial (k : ℕ) : IsClopen (extraGeneratorTrivial k) := by
  let : TopologicalSpace Prop := ⊥
  let : DiscreteTopology Prop := ⟨rfl⟩
  simpa [extraGeneratorTrivial] using
    (isClopen_discrete ({True} : Set Prop)).preimage
      (continuous_coordinate (FreeGroup.of (Fin.last k)))

/-- Padding by the identity gives a homeomorphism onto a clopen set. -/
private def homeomorphExtraGeneratorTrivial (k : ℕ) :
    MarkedGroups k ≃ₜ extraGeneratorTrivial k where
  toFun N := ⟨pullback (addIdentity k) N, by
    change addIdentity k (FreeGroup.of (Fin.last k)) ∈ N.1
    simp [addIdentity]⟩
  invFun N := pullback (includeGenerators k) N.1
  left_inv N := by
    have h : (addIdentity k).comp (includeGenerators k) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i
      simp [addIdentity, includeGenerators, FreeGroup.map.of]
    apply Subtype.ext
    ext w
    change (addIdentity k).comp (includeGenerators k) w ∈ N.1 ↔ w ∈ N.1
    rw [h]
    rfl
  right_inv N := by
    let P := N.1.1
    let : P.Normal := N.1.2
    let π := QuotientGroup.mk' P
    have hlast : FreeGroup.of (Fin.last k) ∈ P := N.2
    have h : π.comp ((includeGenerators k).comp (addIdentity k)) = π := by
      apply FreeGroup.ext_hom
      intro i
      induction i using Fin.lastCases with
      | last =>
        simpa [addIdentity, π] using (QuotientGroup.eq_one_iff _).2 hlast |>.symm
      | cast i =>
        simp [addIdentity, includeGenerators, FreeGroup.map.of]
    apply Subtype.ext
    apply Subtype.ext
    ext w
    change (includeGenerators k) (addIdentity k w) ∈ P ↔ w ∈ P
    rw [← QuotientGroup.ker_mk' P]
    change π.comp ((includeGenerators k).comp (addIdentity k)) w = 1 ↔ π w = 1
    rw [h]
  continuous_toFun := (continuous_pullback (addIdentity k)).subtype_mk _
  continuous_invFun := (continuous_pullback (includeGenerators k)).comp continuous_subtype_val

end OMA.S_mo_141190


open Set Topology

namespace OMA.S_mo_141190

local instance : TopologicalSpace Prop := ⊥
local instance : DiscreteTopology Prop := ⟨rfl⟩

private def membershipCoordinates {k : ℕ} (N : MarkedGroups k) : FreeGroup (Fin k) → Prop :=
  fun w => w ∈ N.1

private theorem isEmbedding_membershipCoordinates (k : ℕ) :
    IsEmbedding (@membershipCoordinates k) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [induced_to_pi]
    rfl
  · intro N M h
    apply Subtype.ext
    ext w
    exact Iff.of_eq (congrFun h w)

private theorem isClosed_coordinatesImp {G : Type*} {A B : Set (G → Prop)}
    (hA : IsClopen A) (hB : IsClopen B) :
    IsClosed {f | f ∈ A → f ∈ B} := by
  convert hA.isOpen.isClosed_compl.union hB.isClosed using 1
  ext x
  simp [imp_iff_not_or]

private theorem isClosed_range_membershipCoordinates (k : ℕ) :
    IsClosed (range (@membershipCoordinates k)) := by
  let G := FreeGroup (Fin k)
  let U (a : G) : Set (G → Prop) := {f | f a}
  have hc (a : G) : IsClopen (U a) := by
    simpa [U] using
      (isClopen_discrete ({True} : Set Prop)).preimage
        (continuous_apply a : Continuous fun f : G → Prop => f a)
  have hr : range (@membershipCoordinates k) =
      U 1 ∩ (⋂ a : G, ⋂ b : G, {f | f ∈ U a ∩ U b → f ∈ U (a * b)}) ∩
      (⋂ a : G, {f | f ∈ U a → f ∈ U a⁻¹}) ∩
      (⋂ a : G, ⋂ b : G, {f | f ∈ U a → f ∈ U (b * a * b⁻¹)}) := by
    ext f
    simp only [mem_range, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨N, rfl⟩
      exact ⟨⟨⟨N.1.one_mem, fun a b h => N.1.mul_mem h.1 h.2⟩,
        fun a h => N.1.inv_mem h⟩, fun a b h => N.2.conj_mem a h b⟩
    · rintro ⟨⟨⟨h1, hm⟩, hi⟩, hc⟩
      let N : Subgroup G :=
        { carrier := {w | f w}
          one_mem' := h1
          mul_mem' := fun ha hb => hm _ _ ⟨ha, hb⟩
          inv_mem' := fun ha => hi _ ha }
      exact ⟨⟨N, ⟨fun a ha b => hc a b ha⟩⟩, rfl⟩
  rw [hr]
  exact (((hc 1).isClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_coordinatesImp ((hc a).inter (hc b)) (hc (a * b)))).inter
      (isClosed_iInter fun a => isClosed_coordinatesImp (hc a) (hc a⁻¹))).inter
      (isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_coordinatesImp (hc a) (hc (b * a * b⁻¹)))

theorem markedGroups_t2 (k : ℕ) : T2Space (MarkedGroups k) :=
  (isEmbedding_membershipCoordinates k).t2Space

theorem markedGroups_compact (k : ℕ) : CompactSpace (MarkedGroups k) := by
  constructor
  rw [(isEmbedding_membershipCoordinates k).isCompact_iff, image_univ]
  exact (isClosed_range_membershipCoordinates k).isCompact

end OMA.S_mo_141190


open Set Topology

namespace MarkedGroupClopenAbsorption

variable {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]

private def copiesMap (R : Set X) (V : ℕ → Set X) (e : ∀ n, C ≃ₜ V n) :
    R ⊕ (ℕ × C) → X :=
  Sum.elim Subtype.val (fun nc => (e nc.1 nc.2).1)

private theorem copiesMap_injective {R : Set X} {V : ℕ → Set X} (e : ∀ n, C ≃ₜ V n)
    (hR : ∀ n, Disjoint R (V n)) (hV : Pairwise (fun i j => Disjoint (V i) (V j))) :
    Function.Injective (copiesMap R V e) := by
  intro a b hab
  rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩
  · exact congrArg Sum.inl (Subtype.ext hab)
  · change a.1 = (e j b).1 at hab
    exact (Set.disjoint_left.1 (hR j) a.2 (hab.symm ▸ (e j b).2)).elim
  · change (e i a).1 = b.1 at hab
    exact (Set.disjoint_left.1 (hR i) b.2 (hab ▸ (e i a).2)).elim
  · have hij : i = j := by
      by_contra h
      change (e i a).1 = (e j b).1 at hab
      exact Set.disjoint_left.1 (hV h) (e i a).2 (hab.symm ▸ (e j b).2)
    subst j
    exact congrArg (fun c => Sum.inr (i, c)) ((e i).injective (Subtype.ext hab))

private theorem copiesMap_range (R : Set X) (V : ℕ → Set X) (e : ∀ n, C ≃ₜ V n) :
    range (copiesMap R V e) = R ∪ ⋃ n, V n := by
  ext x
  constructor
  · rintro ⟨a | ⟨n, c⟩, rfl⟩
    · exact Or.inl a.2
    · exact Or.inr (mem_iUnion.2 ⟨n, (e n c).2⟩)
  · rintro (hx | hx)
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact ⟨Sum.inr (n, (e n).symm ⟨x, hn⟩), congrArg Subtype.val ((e n).apply_symm_apply _)⟩

private theorem isOpenEmbedding_copiesMap {R : Set X} {V : ℕ → Set X}
    (e : ∀ n, C ≃ₜ V n) (hR : ∀ n, Disjoint R (V n)) (hV : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hRo : IsOpen R) (hVo : ∀ n, IsOpen (V n)) :
    IsOpenEmbedding (copiesMap R V e) := by
  let f (n : ℕ) (c : C) : X := (e n c).1
  have hc : ∀ n, Continuous (f n) := fun n =>
    continuous_subtype_val.comp (e n).continuous
  have ho : ∀ n, IsOpenMap (f n) := fun n =>
    (hVo n).isOpenMap_subtype_val.comp (e n).isOpenMap
  have hc' : Continuous (fun p : ℕ × C => f p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr hc
  have ho' : IsOpenMap (fun p : ℕ × C => f p.1 p.2) := by
    intro U hU
    have H : (fun p : ℕ × C => f p.1 p.2) '' U =
        ⋃ n, f n '' (fun c => (n, c)) ⁻¹' U := by
      ext x
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨⟨n, c⟩, hc, rfl⟩
        exact ⟨n, c, hc, rfl⟩
      · rintro ⟨n, c, hc, rfl⟩
        exact ⟨(n,c), hc, rfl⟩
    rw [H]
    exact isOpen_iUnion (fun n => ho n _ (hU.preimage (continuous_const.prodMk continuous_id)))
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_subtype_val.sumElim hc') (copiesMap_injective e hR hV)
    (hRo.isOpenMap_subtype_val.sumElim ho')


private def natTimesSplit : (ℕ × C) ≃ₜ C ⊕ (ℕ × C) where
  toFun nc := match nc.1 with
    | 0 => Sum.inl nc.2
    | n + 1 => Sum.inr (n, nc.2)
  invFun := Sum.elim (fun c => (0, c)) (fun nc => (nc.1 + 1, nc.2))
  left_inv := by
    rintro ⟨n, c⟩
    cases n <;> rfl
  right_inv := by rintro (c | ⟨n, c⟩) <;> rfl
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro n
    cases n
    · exact continuous_inl
    · exact continuous_inr.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    apply Continuous.sumElim
    · exact continuous_const.prodMk continuous_id
    · exact ((continuous_of_discreteTopology : Continuous Nat.succ).comp
        continuous_fst).prodMk continuous_snd

/-- A compact Hausdorff space absorbs a compact space when its puncture
has an open partition into countably many copies and an open remainder. -/
private noncomputable def absorb [T2Space X] [CompactSpace X] [T2Space C] [CompactSpace C]
    (p : X) (R : Set X) (V : ℕ → Set X) (e : ∀ n, C ≃ₜ V n)
    (hR : ∀ n, Disjoint R (V n)) (hV : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hRo : IsOpen R) (hVo : ∀ n, IsOpen (V n))
    (hcover : R ∪ ⋃ n, V n = {p}ᶜ) :
    C ⊕ X ≃ₜ X := by
  let f := copiesMap R V e
  have hf := isOpenEmbedding_copiesMap e hR hV hRo hVo
  have hr : range f = {p}ᶜ := (copiesMap_range R V e).trans hcover
  let A := R ⊕ (ℕ × C)
  let split : A ≃ₜ C ⊕ A :=
    ((Homeomorph.refl R).sumCongr natTimesSplit).trans
      ((Homeomorph.sumAssoc R C (ℕ × C)).symm.trans
        (((Homeomorph.sumComm R C).sumCongr (Homeomorph.refl (ℕ × C))).trans
          (Homeomorph.sumAssoc C R (ℕ × C))))
  let g := Sum.map id f ∘ split
  have hg : IsEmbedding g := by
    have hmap : IsOpenEmbedding (Sum.map (@id C) f) :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_id.sumMap hf.continuous)
        (Function.Injective.sumMap Function.injective_id hf.injective)
        (IsOpenMap.id.sumMap hf.isOpenMap)
    exact hmap.isEmbedding.comp split.isEmbedding
  have hgr : range g = {Sum.inr p}ᶜ := by
    have hRange : range g = range (Sum.map (@id C) f) :=
      split.surjective.range_comp _
    rw [hRange]
    ext v
    cases v with
    | inl c => simp only [mem_range, mem_compl_iff, mem_singleton_iff, Sum.inl_ne_inr, not_false_eq_true,
        iff_true]; exact ⟨Sum.inl c, rfl⟩
    | inr x =>
      rw [mem_compl_iff, mem_singleton_iff, Sum.inr.injEq]
      change (∃ z : C ⊕ A, Sum.map id f z = Sum.inr x) ↔ x ≠ p
      rw [← mem_compl_singleton_iff, ← hr]
      constructor
      · rintro ⟨z | z, hz⟩
        · cases hz
        · exact ⟨z, Sum.inr.inj hz⟩
      · rintro ⟨z, rfl⟩
        exact ⟨Sum.inr z, rfl⟩
  exact (OnePoint.equivOfIsEmbeddingOfRangeEq (Sum.inr p) g hg hgr).symm.trans
    (OnePoint.equivOfIsEmbeddingOfRangeEq p f hf.isEmbedding hr)

end MarkedGroupClopenAbsorption


namespace OMA.R_mo_141190_R1

open OMA.S_mo_141190 Set

private def freePoint (k : ℕ) : MarkedGroups k := ⟨⊥, inferInstance⟩

private noncomputable def sumClopen {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {S : Set X} (hS : IsClopen S) : S ⊕ (Sᶜ : Set X) ≃ₜ X := by
  classical
  letI := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  letI := isCompact_iff_compactSpace.mp hS.compl.isClosed.isCompact
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.sumCompl S)
  exact continuous_subtype_val.sumElim continuous_subtype_val

/-- At some adjacent ranks at least two, a clopen neighborhood of the free
marking of higher rank has a clopen copy in the lower rank. -/
def H1 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∃ (U : Set (MarkedGroups (k + 1))) (V : Set (MarkedGroups k)),
    IsClopen U ∧ IsClopen V ∧ freePoint (k + 1) ∈ U ∧ Nonempty (U ≃ₜ V)

/-- In each clopen neighborhood of the free marking, a clopen set avoiding
that marking has disjoint copies with no other accumulation outside them. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (A B : Set (MarkedGroups k)),
    IsClopen A → IsClopen B → freePoint k ∉ A → ∀ hB : freePoint k ∈ B,
    ∃ (R : Set B) (V : ℕ → Set B),
      IsOpen R ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, Disjoint R (V n)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (R ∪ ⋃ n, V n) = {⟨freePoint k, hB⟩}ᶜ ∧
      ∀ n, Nonempty (A ≃ₜ V n)

theorem absorption (h₂ : H2) {k : ℕ} (hk : 2 ≤ k)
    {A B : Set (MarkedGroups k)} (hA : IsClopen A) (hB : IsClopen B)
    (hpA : freePoint k ∉ A) (hpB : freePoint k ∈ B) :
    Nonempty (A ⊕ B ≃ₜ B) := by
  classical
  let : T2Space (MarkedGroups k) := markedGroups_t2 k
  let : CompactSpace (MarkedGroups k) := markedGroups_compact k
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isClosed.isCompact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isClosed.isCompact
  obtain ⟨R, V, hRo, hVo, hR, hV, hcover, he⟩ := h₂ k hk A B hA hB hpA hpB
  let e := fun n => Classical.choice (he n)
  exact ⟨MarkedGroupClopenAbsorption.absorb ⟨freePoint k, hpB⟩ R V e
    hR hV hRo hVo hcover⟩

private theorem homeomorph_of_free_mem (h₂ : H2) {k : ℕ} (hk : 2 ≤ k)
    {B : Set (MarkedGroups k)} (hB : IsClopen B) (hp : freePoint k ∈ B) :
    Nonempty (B ≃ₜ MarkedGroups k) := by
  let : T2Space (MarkedGroups k) := markedGroups_t2 k
  let : CompactSpace (MarkedGroups k) := markedGroups_compact k
  have hp' : freePoint k ∉ Bᶜ := by simpa using hp
  obtain ⟨e⟩ := absorption h₂ hk hB.compl hB hp' hp
  exact ⟨(e.symm.trans (Homeomorph.sumComm _ _)).trans (sumClopen hB)⟩

private theorem absorb_clopen_away (h₂ : H2) {k : ℕ} (hk : 2 ≤ k)
    {A : Set (MarkedGroups k)} (hA : IsClopen A) (hp : freePoint k ∉ A) :
    Nonempty (A ⊕ MarkedGroups k ≃ₜ MarkedGroups k) := by
  have hu : freePoint k ∈ (univ : Set (MarkedGroups k)) := mem_univ _
  obtain ⟨e⟩ := absorption h₂ hk hA isClopen_univ hp hu
  obtain ⟨g⟩ := homeomorph_of_free_mem h₂ hk isClopen_univ hu
  exact ⟨((Homeomorph.refl A).sumCongr g.symm).trans (e.trans g)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_141190.main := by
  intro h₁ h₂
  obtain ⟨k, hk, U, V, hU, hV, hpU, ⟨e⟩⟩ := h₁
  have hk' : 2 ≤ k + 1 := by omega
  obtain ⟨f⟩ := homeomorph_of_free_mem h₂ hk' hU hpU
  refine ⟨k, k + 1, by omega, ?_⟩
  by_cases hpV : freePoint k ∈ V
  · obtain ⟨g⟩ := homeomorph_of_free_mem h₂ hk hV hpV
    exact ⟨g.symm.trans (e.symm.trans f)⟩
  · obtain ⟨g⟩ := absorb_clopen_away h₂ hk hV hpV
    have hp : freePoint (k + 1) ∉ extraGeneratorTrivial k := by
      change FreeGroup.of (Fin.last k) ∉ (⊥ : Subgroup (FreeGroup (Fin (k + 1))))
      simp
    obtain ⟨j⟩ := absorb_clopen_away h₂ hk' (isClopen_extraGeneratorTrivial k) hp
    let swap := Homeomorph.sumComm (MarkedGroups (k + 1)) (MarkedGroups k)
    exact ⟨g.symm.trans
      (((e.symm.trans f).sumCongr (Homeomorph.refl _)).trans
        (swap.trans (((homeomorphExtraGeneratorTrivial k).sumCongr
          (Homeomorph.refl _)).trans j)))⟩

end OMA.R_mo_141190_R1

-- Apache-2.0 sources from prove2me/formalpedia, revision 47c8773d68eeeaf7f12bf26b0e16503fd1c4ec72.
-- Original authors and submission links are retained below.

section

-- Prove2me | Definitions.hex_81.hex_fa.Def_CannonFloydParry
-- name    : CannonFloydParry
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-09-15T19:23:22.025217+00:00
-- url     : https://prove2.me/theorems/81fa4ea0-408b-4819-b6d5-568c2aafd7a7
-- title:
--   Thompson's group $F$ on the unit interval and on the line
-- statement:
--   Thompson's group $F$ and the objects section 4 of Cannon-Floyd-Parry is about.
--
--   A real number is **dyadic** when it has the form $m/2^{k}$ with $m \in \mathbb{Z}$ and
--   $k \in \mathbb{N}$. The source uses “dyadic rational numbers” without a defining sentence.
--
--   p. 216: “Let $F$ be the set of piecewise linear homeomorphisms from the closed unit interval
--   $[0, 1]$ to itself that are differentiable except at finitely many dyadic rational numbers and
--   such that on intervals of differentiability the derivatives are powers of 2.” p. 217: “Thus $F$
--   is a subgroup of the group of all homeomorphisms from $[0, 1]$ to $[0, 1]$. This group $F$ is
--   Thompson's group $F$.” Here `IsThompson f` says that $f$ is an order isomorphism of $[0,1]$ for which
--   there is a finite set $B$ of dyadic reals such that on every closed subinterval whose interior
--   misses $B$, $f$ is affine with slope an integer power of $2$. The intercept of each affine piece
--   is an arbitrary real: that the intercepts are in fact dyadic is a theorem, obtained by induction
--   along the breakpoints from $f(0)=0$, and it is deliberately not part of the definition. Phrasing
--   piecewise linearity on **closed** subintervals rather than on neighborhoods follows the source's
--   formula $f(x) = a_i x + b_i$ for $x_{i-1} \le x \le x_i$ (p. 217), and it is what makes the affine
--   formula available at the breakpoints themselves. `F` is the subgroup generated by the maps
--   satisfying `IsThompson`, so the definition carries no proof obligation; that these maps already
--   form a group is the mission's closure theorem.
--
--   Modeling an element as an order isomorphism builds in orientation preservation, which the
--   source instead derives from the positivity of the derivatives; the two descriptions pick out the
--   same set of maps.
--
--   A companion predicate places the same data on the whole real line: an order isomorphism of
--   $\mathbb{R}$ that is the identity outside $[0,1]$ and satisfies the same piecewise condition.
--   Extension by the identity off $[0,1]$ and restriction to $[0,1]$ are mutually inverse group
--   isomorphisms between the two models (a fact no statement of the mission records), and the line model is the one that meets Brin and Squier's
--   group of piecewise-linear homeomorphisms of the line.
--
--   Also defined: an element is **trivial near $0$** if it fixes every point of some $[0,\varepsilon)$
--   and **trivial near $1$** if it fixes every point of some $(1-\varepsilon,1]$; and the **support** of
--   an element is the set of points of $[0,1]$ it moves. The source gives neither a defining
--   sentence: it speaks of elements “trivial in neighborhoods of $0$ and $1$” (p. 228, Theorem 4.1)
--   and of “functions with support in $[a, b]$” (p. 230, Lemma 4.4).
--
--   p. 217 (Example 1.1): “Two functions in $F$ are the functions $A$ and $B$ defined below.”
--
--   $$A(x) = \begin{cases} \frac{x}{2}, & 0 \le x \le \frac{1}{2} \\ x - \frac{1}{4}, & \frac{1}{2} \le x \le \frac{3}{4} \\ 2x - 1, & \frac{3}{4} \le x \le 1 \end{cases} \qquad B(x) = \begin{cases} x, & 0 \le x \le \frac{1}{2} \\ \frac{x}{2} + \frac{1}{4}, & \frac{1}{2} \le x \le \frac{3}{4} \\ x - \frac{1}{8}, & \frac{3}{4} \le x \le \frac{7}{8} \\ 2x - 1, & \frac{7}{8} \le x \le 1 \end{cases}$$
--
--   These two functions are constructed explicitly, so that $F$ is provably not the trivial group.
-- source:
--   Cannon, J. W., Floyd, W. J., Parry, W. R., Introductory notes on Richard Thompson's groups, L'Enseignement Mathematique (2) 42 (1996) 215-256, https://doi.org/10.5169/seals-87877, section 1 pp. 216-217 (definition of F and Example 1.1)


namespace CannonFloydParry

/-! ### Dyadic rationals -/

/-- A dyadic rational: `m / 2 ^ k`. -/
def IsDyadic (x : ℝ) : Prop := ∃ (m : ℤ) (k : ℕ), x = (m : ℝ) / 2 ^ k

/-- The condition, on an order isomorphism `f` of `ℝ`, that defines the line realisation of
Thompson's group: `f` fixes every point of `(-∞, 0]` and every point of `[1, ∞)`, and is
piecewise linear with finitely many breakpoints, all breakpoints dyadic and every slope an
integer power of two.

This is a predicate on a single map, not a group; the group is `Fline` below.

Note the two fixing conditions are stated on the *closed* rays, so they also pin `f 0 = 0` and
`f 1 = 1`; that is load-bearing, and stronger than "the identity off `[0,1]`".  No continuity of
`f` is assumed or used — `≃o` carries an order isomorphism, not a homeomorphism — and nothing in
this file uses the topology of `ℝ` either.

Nothing is required of the intercepts: they are unconstrained reals here.  That they are in fact
dyadic is derived, by induction along the breakpoints, but that derivation is not in this file:
it happens inside the proof of the mission's closure theorem.  Following the source it must not
be assumed.

The piecewise-linearity is phrased as "affine on every closed interval whose interior avoids
the breakpoint set `B`", which is the usual textbook reading of *piecewise* linear and, unlike a
local formulation, pins the affine formula down **at** the breakpoints as well. -/
def IsThompsonLine (f : ℝ ≃o ℝ) : Prop :=
  (∀ x ≤ (0 : ℝ), f x = x) ∧ (∀ x, (1 : ℝ) ≤ x → f x = x) ∧
  ∃ B : Finset ℝ, (∀ b ∈ B, IsDyadic b) ∧
    ∀ x y : ℝ, x < y → Set.Ioo x y ∩ (B : Set ℝ) = ∅ →
      ∃ (n : ℤ) (c : ℝ), ∀ z ∈ Set.Icc x y, f z = 2 ^ n * z + c

/-- The unit interval, as a type: the coercion to a type of `Set.Icc (0 : ℝ) 1`, carrying the
order it inherits from `ℝ`.

This is the same set as Mathlib's `unitInterval`; at this revision both are `abbrev`s, hence
reducible, so lemmas stated about `unitInterval` apply to `UI` without transport.  That
convenience depends on `unitInterval` remaining an `abbrev`.

Two further naming hazards for anyone importing this file: `extend` collides with
`Function.extend` and `restrict` with `Set.restrict`, so a file that also opens those
namespaces must qualify; and `F` is a name many developments bind as a variable. -/
abbrev UI : Type := Set.Icc (0 : ℝ) 1

/-- The condition, on an order isomorphism `f` of `[0,1]`, that Cannon–Floyd–Parry's §1 places
on the elements of Thompson's group: `f` is piecewise linear with finitely many breakpoints, all
breakpoints dyadic and every slope an integer power of two.

This is a predicate on a single map, not a group; the group is `F` below.

The intercepts are unconstrained reals, and nothing in this file states that they are dyadic.
That they are is derived inside the proof of the mission's closure theorem, which is a
submission rather than anything published here. -/
def IsThompson (f : UI ≃o UI) : Prop :=
  ∃ B : Finset ℝ, (∀ b ∈ B, IsDyadic b) ∧
    ∀ x y : UI, (x : ℝ) < (y : ℝ) → Set.Ioo (x : ℝ) (y : ℝ) ∩ (B : Set ℝ) = ∅ →
      ∃ (n : ℤ) (c : ℝ),
        ∀ z : UI, (z : ℝ) ∈ Set.Icc (x : ℝ) (y : ℝ) → (f z : ℝ) = 2 ^ n * (z : ℝ) + c

/-- Extension by the identity off `[0,1]`, at the level of bare functions. -/
noncomputable def extendFun (f : UI → UI) (x : ℝ) : ℝ :=
  if h : x ∈ Set.Icc (0 : ℝ) 1 then (f ⟨x, h⟩ : ℝ) else x

lemma extendFun_of_mem (f : UI → UI) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    extendFun f x = (f ⟨x, h⟩ : ℝ) := dif_pos h

lemma extendFun_of_notMem (f : UI → UI) {x : ℝ} (h : x ∉ Set.Icc (0:ℝ) 1) :
    extendFun f x = x := dif_neg h

lemma extendFun_monotone (f : UI ≃o UI) : Monotone (extendFun f) := by
  intro a b hab
  by_cases ha : a ∈ Set.Icc (0:ℝ) 1 <;> by_cases hb : b ∈ Set.Icc (0:ℝ) 1
  · rw [extendFun_of_mem f ha, extendFun_of_mem f hb]
    exact (OrderIso.le_iff_le f).mpr hab
  · -- `a ∈ [0,1]`, `b ∉ [0,1]`, so `b > 1`
    rw [extendFun_of_mem f ha, extendFun_of_notMem f hb]
    have hb1 : (1:ℝ) < b := by
      rcases not_and_or.mp hb with h | h
      · exact absurd (le_trans ha.1 hab) h
      · exact lt_of_not_ge h
    exact le_of_lt (lt_of_le_of_lt (f ⟨a, ha⟩).2.2 hb1)
  · -- `a ∉ [0,1]`, `b ∈ [0,1]`, so `a < 0`
    rw [extendFun_of_notMem f ha, extendFun_of_mem f hb]
    have ha0 : a < (0:ℝ) := by
      rcases not_and_or.mp ha with h | h
      · exact lt_of_not_ge h
      · exact absurd (le_trans hab hb.2) h
    exact le_of_lt (lt_of_lt_of_le ha0 (f ⟨b, hb⟩).2.1)
  · rw [extendFun_of_notMem f ha, extendFun_of_notMem f hb]; exact hab

lemma extendFun_left_inv (f : UI ≃o UI) (x : ℝ) :
    extendFun f.symm (extendFun f x) = x := by
  by_cases h : x ∈ Set.Icc (0:ℝ) 1
  · rw [extendFun_of_mem f h, extendFun_of_mem f.symm (f ⟨x, h⟩).2]
    have : (⟨(f ⟨x, h⟩ : ℝ), (f ⟨x, h⟩).2⟩ : UI) = f ⟨x, h⟩ := rfl
    rw [this, f.symm_apply_apply]
  · rw [extendFun_of_notMem f h, extendFun_of_notMem f.symm h]

/-- Extension by the identity, as an order isomorphism of the line. -/
noncomputable def extend (f : UI ≃o UI) : ℝ ≃o ℝ where
  toFun := extendFun f
  invFun := extendFun f.symm
  left_inv := extendFun_left_inv f
  right_inv := fun x => by simpa using extendFun_left_inv f.symm x
  map_rel_iff' := by
    intro a b
    refine ⟨fun h => ?_, fun h => extendFun_monotone f h⟩
    have h' : extendFun f a ≤ extendFun f b := h
    have := extendFun_monotone f.symm h'
    rwa [extendFun_left_inv f a, extendFun_left_inv f b] at this

@[simp] lemma extend_apply (f : UI ≃o UI) (x : ℝ) : extend f x = extendFun f x := rfl

/-- Restriction to `[0,1]` of an order isomorphism of `ℝ` that fixes every point of
`(-∞, 0]` and every point of `[1, ∞)`.  Those closed rays, rather than the complement of
`[0,1]`, are what the hypotheses ask for: they also pin `L 0 = 0` and `L 1 = 1`, which is what
makes the restriction land in `[0,1]`. -/
noncomputable def restrict (L : ℝ ≃o ℝ) (hlo : ∀ x ≤ (0:ℝ), L x = x)
    (hhi : ∀ x, (1:ℝ) ≤ x → L x = x) : UI ≃o UI := by
  have h0 : L 0 = 0 := hlo 0 le_rfl
  have h1 : L 1 = 1 := hhi 1 le_rfl
  have hs0 : L.symm 0 = 0 := by rw [L.symm_apply_eq, h0]
  have hs1 : L.symm 1 = 1 := by rw [L.symm_apply_eq, h1]
  refine
    { toFun := fun z => ⟨L z, ?_, ?_⟩
      invFun := fun z => ⟨L.symm z, ?_, ?_⟩
      left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }
  · have hx : L 0 ≤ L (z : ℝ) := (OrderIso.le_iff_le L).mpr z.2.1
    rwa [h0] at hx
  · have hx : L (z : ℝ) ≤ L 1 := (OrderIso.le_iff_le L).mpr z.2.2
    rwa [h1] at hx
  · have hx : L.symm 0 ≤ L.symm (z : ℝ) := (OrderIso.le_iff_le L.symm).mpr z.2.1
    rwa [hs0] at hx
  · have hx : L.symm (z : ℝ) ≤ L.symm 1 := (OrderIso.le_iff_le L.symm).mpr z.2.2
    rwa [hs1] at hx
  · intro z; ext; simp
  · intro z; ext; simp
  · intro a b; exact (OrderIso.le_iff_le L)

@[simp] lemma restrict_coe (L : ℝ ≃o ℝ) (hlo : ∀ x ≤ (0:ℝ), L x = x)
    (hhi : ∀ x, (1:ℝ) ≤ x → L x = x) (z : UI) :
    ((restrict L hlo hhi z : UI) : ℝ) = L (z : ℝ) := rfl

lemma zero_mem_UI : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num

lemma one_mem_UI : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num

/-- `f` is **trivial in a neighborhood of `0`**: it fixes every point of `[0, ε)` for some
`ε > 0`.  This is the condition appearing in Cannon–Floyd–Parry's Theorem 4.1. -/
def TrivialNearZero (f : UI ≃o UI) : Prop :=
  ∃ ε > (0:ℝ), ∀ z : UI, (z : ℝ) < ε → (f z : ℝ) = (z : ℝ)

/-- `f` is **trivial in a neighborhood of `1`**: for some `ε > 0` it fixes every point of
`(1 - ε, 1]`. -/
def TrivialNearOne (f : UI ≃o UI) : Prop :=
  ∃ ε > (0:ℝ), ∀ z : UI, (1:ℝ) - ε < (z : ℝ) → (f z : ℝ) = (z : ℝ)

/-- The **support** of `f`, as a subset of the line: the set of points of `[0,1]` it moves.

No closure is taken — this is the bare moved-point set, matching the convention of
Brin–Squier's same-named `BrinSquier.supp` for the line.  Nothing in this file consumes it: it
exists for a separate theorem of this mission, which asks for containment in a closed
interval.  Beware that in dynamics "support" often means the closure of this set, and that
`BrinSquier.supp` has the same name and the same result type `Set ℝ`, so a file that opens both
namespaces must qualify. -/
def supp (f : UI ≃o UI) : Set ℝ := {t : ℝ | ∃ z : UI, (z : ℝ) = t ∧ (f z : ℝ) ≠ t}

/-- Gluing two strictly monotone pieces that agree at the seam. -/
lemma strictMono_glue {f g : ℝ → ℝ} {c : ℝ}
    (hf : StrictMonoOn f (Set.Iic c)) (hg : StrictMonoOn g (Set.Ici c)) (hfg : f c = g c) :
    StrictMono (fun x => if x ≤ c then f x else g x) := by
  intro x y hxy
  by_cases hx : x ≤ c <;> by_cases hy : y ≤ c <;> simp only [hx, hy, if_true, if_false]
  · exact hf hx hy hxy
  · have h1 : f x ≤ f c := by
      rcases eq_or_lt_of_le hx with h | h
      · rw [h]
      · exact le_of_lt (hf hx (Set.mem_Iic.mpr le_rfl) h)
    have h2 : g c < g y := hg (Set.mem_Ici.mpr le_rfl) (le_of_lt (lt_of_not_ge hy)) (lt_of_not_ge hy)
    rw [hfg] at h1; linarith
  · exact absurd (lt_of_lt_of_le hxy hy) (not_lt.mpr (le_of_lt (lt_of_not_ge hx)))
  · exact hg (le_of_lt (lt_of_not_ge hx)) (le_of_lt (lt_of_not_ge hy)) hxy

/-- `A` on `[3/4, ∞)`, extended by the identity past `1`. -/
noncomputable def aFun3 : ℝ → ℝ := fun x => if x ≤ 1 then 2 * x - 1 else x

noncomputable def aFun2 : ℝ → ℝ := fun x => if x ≤ 3/4 then x - 1/4 else aFun3 x

noncomputable def aFun1 : ℝ → ℝ := fun x => if x ≤ 1/2 then x / 2 else aFun2 x

/-- Cannon–Floyd–Parry's `A`: `x/2` on `[0,1/2]`, `x - 1/4` on `[1/2,3/4]`, `2x - 1` on
`[3/4,1]`, the identity outside `[0,1]`. -/
noncomputable def aFun : ℝ → ℝ := fun x => if x ≤ 0 then x else aFun1 x

lemma strictMono_aFun3 : StrictMono aFun3 := by
  refine strictMono_glue (c := 1) (fun a _ b _ h => by linarith) (fun a _ b _ h => h) ?_
  norm_num

lemma strictMono_aFun2 : StrictMono aFun2 := by
  refine strictMono_glue (c := 3/4) (fun a _ b _ h => by linarith)
    (fun a _ b _ h => strictMono_aFun3 h) ?_
  simp [aFun3]; norm_num

lemma strictMono_aFun1 : StrictMono aFun1 := by
  refine strictMono_glue (c := 1/2) (fun a _ b _ h => by linarith)
    (fun a _ b _ h => strictMono_aFun2 h) ?_
  simp [aFun2]; norm_num

lemma strictMono_aFun : StrictMono aFun := by
  refine strictMono_glue (c := 0) (fun a _ b _ h => h)
    (fun a _ b _ h => strictMono_aFun1 h) ?_
  simp [aFun1, aFun2, aFun3]

/-- A right inverse for `aFun`, used only to get surjectivity: `aFun_aInv` proves
`aFun (aInv y) = y`, and nothing here proves the other composite. -/
noncomputable def aInv : ℝ → ℝ := fun y =>
  if y ≤ 0 then y
  else if y ≤ 1/4 then 2 * y
  else if y ≤ 1/2 then y + 1/4
  else if y ≤ 1 then (y + 1) / 2
  else y

lemma aFun_aInv (y : ℝ) : aFun (aInv y) = y := by
  unfold aFun aFun1 aFun2 aFun3 aInv
  split_ifs <;> linarith

lemma surjective_aFun : Function.Surjective aFun := fun y => ⟨aInv y, aFun_aInv y⟩

/-- `A` as an order isomorphism of the line. -/
noncomputable def lineA : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective aFun strictMono_aFun surjective_aFun

@[simp] lemma lineA_apply (x : ℝ) : lineA x = aFun x := rfl

lemma aFun_of_le_zero {z : ℝ} (h : z ≤ 0) : aFun z = z := by
  unfold aFun aFun1 aFun2 aFun3; split_ifs <;> linarith

lemma aFun_of_mem1 {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1/2) : aFun z = z / 2 := by
  unfold aFun aFun1 aFun2 aFun3; split_ifs <;> linarith

lemma aFun_of_mem2 {z : ℝ} (h0 : 1/2 ≤ z) (h1 : z ≤ 3/4) : aFun z = z - 1/4 := by
  unfold aFun aFun1 aFun2 aFun3; split_ifs <;> linarith

lemma aFun_of_mem3 {z : ℝ} (h0 : 3/4 ≤ z) (h1 : z ≤ 1) : aFun z = 2 * z - 1 := by
  unfold aFun aFun1 aFun2 aFun3; split_ifs <;> linarith

lemma aFun_of_one_le {z : ℝ} (h : 1 ≤ z) : aFun z = z := by
  unfold aFun aFun1 aFun2 aFun3; split_ifs <;> linarith

lemma lineA_of_le_zero : ∀ x ≤ (0:ℝ), lineA x = x := fun x hx => aFun_of_le_zero hx

lemma lineA_of_one_le : ∀ x, (1:ℝ) ≤ x → lineA x = x := fun x hx => aFun_of_one_le hx

/-- Cannon–Floyd–Parry's `A` of Example 1.1, as an element of the unit-interval model:
`x/2` on `[0,1/2]`, `x - 1/4` on `[1/2,3/4]` and `2x - 1` on `[3/4,1]`.

The name records that this is one of the two maps the source singles out, not that it
generates anything: that `A` and `B` generate `F` is Corollary 2.6, which is a milestone of
this mission and is not proved here. -/
noncomputable def mapA : UI ≃o UI := restrict lineA lineA_of_le_zero lineA_of_one_le

lemma half_mem_UI : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num

noncomputable def bFun3 : ℝ → ℝ := fun x => if x ≤ 1 then 2 * x - 1 else x

noncomputable def bFun2 : ℝ → ℝ := fun x => if x ≤ 7/8 then x - 1/8 else bFun3 x

noncomputable def bFun1 : ℝ → ℝ := fun x => if x ≤ 3/4 then x / 2 + 1/4 else bFun2 x

/-- Cannon–Floyd–Parry's `B`: the identity on `[0,1/2]`, `x/2 + 1/4` on `[1/2,3/4]`,
`x - 1/8` on `[3/4,7/8]`, `2x - 1` on `[7/8,1]`, and the identity outside `[0,1]`. -/
noncomputable def bFun : ℝ → ℝ := fun x => if x ≤ 1/2 then x else bFun1 x

lemma strictMono_bFun3 : StrictMono bFun3 := by
  refine strictMono_glue (c := 1) (fun a _ b _ h => by linarith) (fun a _ b _ h => h) ?_
  norm_num

lemma strictMono_bFun2 : StrictMono bFun2 := by
  refine strictMono_glue (c := 7/8) (fun a _ b _ h => by linarith)
    (fun a _ b _ h => strictMono_bFun3 h) ?_
  simp [bFun3]; norm_num

lemma strictMono_bFun1 : StrictMono bFun1 := by
  refine strictMono_glue (c := 3/4) (fun a _ b _ h => by linarith)
    (fun a _ b _ h => strictMono_bFun2 h) ?_
  simp [bFun2]; norm_num

lemma strictMono_bFun : StrictMono bFun := by
  refine strictMono_glue (c := 1/2) (fun a _ b _ h => h)
    (fun a _ b _ h => strictMono_bFun1 h) ?_
  simp [bFun1]; norm_num

/-- A right inverse for `bFun`, used only to get surjectivity, as `aInv` is for `aFun`. -/
noncomputable def bInv : ℝ → ℝ := fun y =>
  if y ≤ 1/2 then y
  else if y ≤ 5/8 then 2 * y - 1/2
  else if y ≤ 3/4 then y + 1/8
  else if y ≤ 1 then (y + 1) / 2
  else y

lemma bFun_bInv (y : ℝ) : bFun (bInv y) = y := by
  unfold bFun bFun1 bFun2 bFun3 bInv
  split_ifs <;> linarith

noncomputable def lineB : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective bFun strictMono_bFun (fun y => ⟨bInv y, bFun_bInv y⟩)

@[simp] lemma lineB_apply (x : ℝ) : lineB x = bFun x := rfl

lemma bFun_of_le_half {z : ℝ} (h : z ≤ 1/2) : bFun z = z := by
  unfold bFun bFun1 bFun2 bFun3; split_ifs <;> linarith

lemma bFun_of_mem1 {z : ℝ} (h0 : 1/2 ≤ z) (h1 : z ≤ 3/4) : bFun z = z / 2 + 1/4 := by
  unfold bFun bFun1 bFun2 bFun3; split_ifs <;> linarith

lemma bFun_of_mem2 {z : ℝ} (h0 : 3/4 ≤ z) (h1 : z ≤ 7/8) : bFun z = z - 1/8 := by
  unfold bFun bFun1 bFun2 bFun3; split_ifs <;> linarith

lemma bFun_of_mem3 {z : ℝ} (h0 : 7/8 ≤ z) (h1 : z ≤ 1) : bFun z = 2 * z - 1 := by
  unfold bFun bFun1 bFun2 bFun3; split_ifs <;> linarith

lemma bFun_of_one_le {z : ℝ} (h : 1 ≤ z) : bFun z = z := by
  unfold bFun bFun1 bFun2 bFun3; split_ifs <;> linarith

lemma lineB_of_le_zero : ∀ x ≤ (0:ℝ), lineB x = x := fun x hx => bFun_of_le_half (by linarith)

lemma lineB_of_one_le : ∀ x, (1:ℝ) ≤ x → lineB x = x := fun x hx => bFun_of_one_le hx

/-- Cannon–Floyd–Parry's `B` of Example 1.1, as an element of the unit-interval model:
the identity on `[0,1/2]`, `x/2 + 1/4` on `[1/2,3/4]`, `x - 1/8` on `[3/4,7/8]` and `2x - 1`
on `[7/8,1]`.  As with `mapA`, the name does not claim that it generates anything. -/
noncomputable def mapB : UI ≃o UI := restrict lineB lineB_of_le_zero lineB_of_one_le

/-! ### The two groups

Each is the subgroup **generated by** the maps satisfying the corresponding condition. Nothing
is claimed here about that set already being closed under composition and inverses — that is
Cannon–Floyd–Parry's result on p. 217, and it is stated as a theorem of this mission rather
than assumed as part of the construction. -/

/-- Thompson's group `F`: the subgroup of order isomorphisms of `[0,1]` generated by the
piecewise-linear maps with dyadic breakpoints and power-of-two slopes. -/
def F : Subgroup (UI ≃o UI) := Subgroup.closure {f | IsThompson f}

/-- The line realisation of Thompson's group: the subgroup of order isomorphisms of `ℝ`
generated by the maps satisfying `IsThompsonLine`. -/
def Fline : Subgroup (ℝ ≃o ℝ) := Subgroup.closure {f | IsThompsonLine f}

/-- Membership in the generating set implies membership in `F`.  The converse is the content
of the closure theorem, and is not available here. -/
theorem mem_F_of_isThompson {f : UI ≃o UI} (hf : IsThompson f) : f ∈ F :=
  Subgroup.subset_closure hf

theorem mem_Fline_of_isThompsonLine {f : ℝ ≃o ℝ} (hf : IsThompsonLine f) : f ∈ Fline :=
  Subgroup.subset_closure hf

end CannonFloydParry



end

section

-- Prove2me | Definitions.hex_ca.hex_38.Def_CannonFloydParry_Trees
-- name    : CannonFloydParry_Trees
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-09-16T21:06:17.655317+00:00
-- url     : https://prove2.me/theorems/ca385744-4cf7-43e8-a50d-8c3cce36f9e8
-- title:
--   Ordered rooted binary trees and their standard dyadic partitions
-- statement:
--   The tree combinatorics of section 2 of Cannon-Floyd-Parry, on its own. Nothing
--   here mentions Thompson's group $F$, and nothing is imported beyond Mathlib.
--
--   **Trees.** p. 218: “Define an *ordered rooted binary tree* to be a tree $S$ such that i) $S$ has
--   a root $v_0$, ii) if $S$ consists of more than $v_0$, then $v_0$ has valence 2, and iii) if $v$ is
--   a vertex in $S$ with valence greater than 1, then there are exactly two edges $e_{v,L}$, $e_{v,R}$
--   which contain $v$ and are not contained in the geodesic from $v_0$ to $v$.” Here an ordered rooted
--   binary tree is instead an inductive type: a leaf, or a root carrying a left and a right subtree.
--   The source's graph-theoretic conditions say exactly that every non-leaf vertex has two
--   distinguished children, so for finite ordered rooted binary trees the two descriptions pick out
--   the same objects. The source's definition also admits infinite ones, such as the tree
--   $\mathcal{T}$ below, which the source calls an ordered rooted binary tree (p. 219); the inductive
--   type does not. **The inductive type is a reformulation, not the source's definition.** The
--   source's trivial tree, named in its definition of leaves but given no defining sentence of its
--   own, is the leaf.
--
--   p. 219: “There is a *tree of standard dyadic intervals*, $\mathcal{T}$, which is defined as
--   follows. The vertices of $\mathcal{T}$ are the standard dyadic intervals in $[0,1]$. An edge of
--   $\mathcal{T}$ is a pair $(I,J)$ of standard dyadic intervals $I$ and $J$ such that either $I$ is
--   the left half of $J$, in which case $(I,J)$ is a left edge, or $I$ is the right half of $J$, in
--   which case $(I,J)$ is a right edge.” And p. 219: “Define a *$\mathcal{T}$-tree* to be a finite
--   ordered rooted binary subtree of $\mathcal{T}$ with root $[0,1]$.” The type also serves as the
--   source's $\mathcal{T}$-tree. Here the halving is not carried by the type: it is supplied by a
--   function sending a $\mathcal{T}$-tree to the list of breakpoints of the partition of $[0,1]$ its
--   leaves cut out, splitting each interval in half at each node. So $\mathcal{T}$ is never built as
--   a graph.
--
--   p. 220: “It is easy to see that the leaves of a $\mathcal{T}$-tree are the intervals of a standard
--   dyadic partition. Conversely, the intervals of a standard dyadic partition determine finitely
--   many vertices of $\mathcal{T}$, and it is easy to see that these vertices are the leaves of their
--   convex hull, which is a $\mathcal{T}$-tree. Thus there is a canonical bijection between standard
--   dyadic partitions and $\mathcal{T}$-trees.” Since $\mathcal{T}$ is never built as a graph, the
--   first of these sentences becomes something to prove rather than something given.
--
--   Also defined on the type:
--
--   - p. 218: “Vertices with valence 0 (in case of the trivial tree) or 1 in $S$ will be called
--     *leaves* of $S$.” Defined here: the number of leaves.
--   - p. 218: “The *right side* of $S$ is the maximal arc of right edges in $S$ which begins at the
--     root of $S$.” Defined here: the **length of the right side**, counted in edges.
--   - p. 219: “For every nonnegative integer $n$, let $\mathcal{T}_n$ be the $\mathcal{T}$-tree with
--     $n + 1$ leaves whose right side has length $n$.” Defined here: $\mathcal{T}_n$ itself.
--   - p. 220: “Define a *caret* to be an ordered rooted binary subtree of $\mathcal{T}$ with exactly
--     two edges.” Defined here: whether the last two leaves of a $\mathcal{T}$-tree lie in a common
--     caret.
--
--   **Exponents.** p. 222: “Define the *exponents* of a $\mathcal{T}$-tree $S$ as follows. Let
--   $I_0, \dots, I_n$ be the leaves of $S$ in order. For every integer $k$ with $0 \le k \le n$ let
--   $a_k$ be the length of the maximal arc of left edges in $S$ which begins at $I_k$ and which does
--   not reach the right side of $S$. Then $a_k$ is the $k^{\text{th}}$ *exponent* of $S$.” Read
--   structurally that counts the upward run of "is a left child" steps from the $k$th leaf $I_k$,
--   stopped before the first vertex lying on the right side, and it is given here by a recursion on
--   the $\mathcal{T}$-tree. The clause about the right side is not decoration: a leaf may be a left
--   child and still have exponent $0$, when the single left edge above it ends on the right side.
--   The recursion is checked against the source's worked Example 2.4, whose $\mathcal{T}$-tree has
--   exponents $2,1,0,0,1,2,0,0,0,0$; that check is part of this file.
-- source:
--   Cannon, J. W., Floyd, W. J., Parry, W. R., Introductory notes on Richard Thompson's groups, L'Enseignement Mathematique (2) 42 (1996) 215-256, https://doi.org/10.5169/seals-87877, section 2 pp. 218-222 (trees, T-trees, carets, exponents)


/-!
# Ordered rooted binary trees, and the partitions their leaves cut out

Cannon–Floyd–Parry, *Introductory notes on Richard Thompson's groups*,
L'Enseignement Mathématique (2) **42** (1996), 215–256, §2 (pages 218–222).

The tree combinatorics of that section, on its own: the tree type, the standard dyadic
partition its leaves cut out, and the exponents of a tree.  Nothing here mentions Thompson's
group `F`, and nothing here is imported from the rest of the development — this file needs only
Mathlib.  The objects that do involve `F` — tree diagrams, the generators `Xₙ`, the positive
elements — are in the companion file `Def_CannonFloydParry_TreeDiagrams`.

## Two reformulations of the source, stated plainly

**Trees are an inductive type here, where CFP use graphs.**  CFP define an *ordered rooted
binary tree* to be a graph-theoretic tree `S` with a root `v₀` such that `v₀` has valence 2
unless `S` is trivial, and such that every vertex of valence greater than 1 has exactly two
edges not on the geodesic from `v₀`, distinguished as a left and a right edge (p. 218).  Those
conditions say exactly that every non-leaf vertex has exactly two distinguished children, so
the notion is equivalent to the inductive type below, with CFP's trivial tree as `leaf`.
Formalizing the graph version and proving the equivalence would be a large development for no
mathematical gain, so the inductive type is used directly.  **This is a reformulation, not
CFP's definition.**

**A `𝒯`-tree is an element of that type.**  CFP's `𝒯` is the infinite tree whose vertices are
the standard dyadic intervals in `[0,1]` and whose edges join an interval to its two halves; a
*`𝒯`-tree* is a finite ordered rooted binary subtree of `𝒯` with root `[0,1]` (p. 219).  Under
the reformulation above the halving is not part of the tree but is recovered by `marks`, which
sends a tree to the partition of `[0,1]` its leaves cut out.  So `𝒯` is never formalized as a
graph, and the content CFP get for free from the ambient `𝒯` — that the leaves of a `𝒯`-tree
are the intervals of a standard dyadic partition — becomes a theorem of the mission instead.

The type is named `TTree` after CFP's `𝒯`-trees, and to stay clear of Mathlib's own `Tree`.
-/

namespace CannonFloydParry

/-! ### Ordered rooted binary trees -/

/-- An **ordered rooted binary tree**, in CFP's sense (p. 218), as an inductive type: a `leaf`,
or a root carrying a left and a right subtree.  `leaf` is CFP's trivial tree.

Used as their **`𝒯`-tree** (p. 219): the halving structure of the ambient tree `𝒯` of standard
dyadic intervals is supplied by `marks` rather than carried by the type. -/
inductive TTree where
  | leaf : TTree
  | node : TTree → TTree → TTree
  deriving DecidableEq, Repr

namespace TTree

/-- The number of leaves. -/
def leafCount : TTree → ℕ
  | leaf => 1
  | node l r => l.leafCount + r.leafCount

/-- The length of the **right side** — the maximal arc of right edges beginning at the root
(p. 218).  Length is an edge count, so the trivial tree has right side of length `0`. -/
def rightSideLen : TTree → ℕ
  | leaf => 0
  | node _ r => r.rightSideLen + 1

/-- CFP's **`𝒯ₙ`** (p. 219): the tree with `n + 1` leaves whose right side has length `n`. -/
def comb : ℕ → TTree
  | 0 => leaf
  | n + 1 => node leaf (comb n)

/-! ### The standard dyadic partition cut out by the leaves -/

/-- The interior breakpoints of the partition of `[a,b]` cut out by the leaves, in order.

No order between `a` and `b` is assumed, and none is needed to define the list: the recursion
just takes arithmetic means.  It describes a partition only when `a < b`; for `a = b` every
entry equals `a`, and for `a > b` the list decreases.  Only `a = 0`, `b = 1` is ever used. -/
noncomputable def marksAux : TTree → ℝ → ℝ → List ℝ
  | leaf, _, _ => []
  | node l r, a, b =>
      l.marksAux a ((a + b) / 2) ++ ((a + b) / 2) :: r.marksAux ((a + b) / 2) b

/-- The partition of `[0,1]` cut out by the leaves of `t`, as the increasing list of its
breakpoints `x₀ = 0, x₁, …, xₙ = 1`.  The intervals of this partition are the leaves of `t`
in CFP's reading (p. 220). -/
noncomputable def marks (t : TTree) : List ℝ := (0 : ℝ) :: (t.marksAux 0 1 ++ [1])

/-! ### Exponents

CFP define the exponents of a `𝒯`-tree `S` by (p. 222): letting `I₀, …, Iₙ` be the leaves of
`S` in order, the `k`th exponent `aₖ` is *the length of the maximal arc of left edges in `S`
which begins at `Iₖ` and which does not reach the right side of `S`*.

Read structurally, that counts the upward run of "is a left child" steps from the `k`th leaf,
stopped **before** the first vertex lying on the right side of `S`.  The clause about the right
side is not decoration: the leaf before last in `Example 2.4` is a left child, but the single
left edge above it ends on the right side, so its exponent is `0` and not `1`.

Two recursions give this.  `leftRuns` counts the upward run with no such restriction, which is
what applies inside the *left* subtree of a node, since the right side of `node l r` misses `l`
entirely; `exponents` then blocks the step onto the root for leaves of `l` and recurses into `r`,
whose right side is the rest of the right side of `node l r`.  A run reaches the root of a tree
exactly when it starts at the leftmost leaf, which is why only the head is incremented.

`exponents_exampleTree` below checks the result against CFP's worked `Example 2.4`. -/

/-- Increment the first entry of a list, if any. -/
def incrHead : List ℕ → List ℕ
  | [] => []
  | a :: as => (a + 1) :: as

/-- For each leaf in order, the length of the upward run of left edges from it, **not**
restricted by the right side — the count that applies within a left subtree. -/
def leftRuns : TTree → List ℕ
  | leaf => [0]
  | node l r => incrHead l.leftRuns ++ r.leftRuns

/-- The **exponents** of the tree, for each leaf in order (CFP p. 222). -/
def exponents : TTree → List ℕ
  | leaf => [0]
  | node l r => l.leftRuns ++ r.exponents

/-- CFP's `Example 2.4` (pp. 222–223): the tree of their Figure 9, read at 400 dpi. -/
def exampleTree : TTree :=
  node
    (node (node leaf (node leaf leaf)) leaf)
    (node (node leaf (node (node leaf leaf) leaf)) (node leaf leaf))

/-- CFP's `Example 2.4`: the exponents of the tree of their Figure 9 are
`2, 1, 0, 0, 1, 2, 0, 0, 0, 0`.  This pins the reading of the exponent definition, and in
particular of the clause "does not reach the right side". -/
theorem exponents_exampleTree : exampleTree.exponents = [2, 1, 0, 0, 1, 2, 0, 0, 0, 0] := by rfl

/-- CFP's `Example 2.1`/Figure 9 aside: the example tree has ten leaves. -/
theorem leafCount_exampleTree : exampleTree.leafCount = 10 := by rfl

end TTree

/-- Whether the last two leaves of a tree lie in a common caret — that is, whether the tree
ends in a caret both of whose children are leaves.  This is the shape CFP's reduction step
looks for (p. 221). -/
def TTree.endsInCaret : TTree → Bool
  | TTree.leaf => false
  | TTree.node TTree.leaf TTree.leaf => true
  | TTree.node _ TTree.leaf => false
  | TTree.node _ (TTree.node a b) => TTree.endsInCaret (TTree.node a b)
/-- Whether the `k`th and `(k + 1)`th leaves of the tree, counted from `0` in left-to-right
order, are the two children of a common vertex — CFP's "the `n`th and `(n+1)`th leaves are the
vertices of a caret" (p. 221), indexed from `0` rather than from `1`.

Three cases: the pair lies inside the left subtree, or inside the right subtree, or it straddles
the two.  In the straddling case the two leaves are the rightmost leaf of the left subtree and
the leftmost leaf of the right subtree, and they are siblings exactly when both subtrees are
single leaves.  `TTree.endsInCaret` is the special case `k + 2 = leafCount`. -/
def TTree.caretAt : TTree → ℕ → Bool
  | TTree.leaf, _ => false
  | TTree.node l r, k =>
      if k + 1 < l.leafCount then l.caretAt k
      else if l.leafCount ≤ k then r.caretAt (k - l.leafCount)
      else
        match l, r with
        | TTree.leaf, TTree.leaf => true
        | _, _ => false

end CannonFloydParry



end

section

-- Prove2me | Definitions.hex_05.hex_44.Def_CannonFloydParry_TreeDiagrams
-- name    : CannonFloydParry_TreeDiagrams
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-09-16T21:07:01.583807+00:00
-- url     : https://prove2.me/theorems/05445fd1-8dca-46a3-812d-3a57e527aba0
-- title:
--   Tree diagrams for Thompson's group $F$
-- statement:
--   The rest of section 2's vocabulary: standard dyadic intervals and
--   partitions, tree diagrams and the element of $F$ a diagram represents, reducedness, the
--   generators $X_n$, the words they form, the positive elements and the normal-form data. The two
--   standard-dyadic predicates do not mention $F$, but they belong with the diagrams they qualify;
--   “negative” elements (p. 224) are not defined here. The tree type and the partition its leaves
--   cut out are imported from the companion trees definition, and $F$ from the Cannon–Floyd–Parry
--   definition of section 1; neither is redefined here.
--
--   **Standard dyadic intervals and partitions.** p. 219: “Define a *standard dyadic interval* in
--   $[0, 1]$ to be an interval of the form $\bigl[\frac{a}{2^n}, \frac{a+1}{2^n}\bigr]$, where $a$,
--   $n$ are nonnegative integers with $a \le 2^n - 1$.” It is stated as a relation between the two
--   endpoints, with the bound written $a + 1 \le 2^n$.
--
--   p. 220: “A partition $0 = x_0 < x_1 < x_2 < \cdots < x_n = 1$ of $[0, 1]$ determines intervals
--   $[x_{i-1}, x_i]$ for $i = 1, \dots, n$ which are called the *intervals of the partition*. A
--   partition of $[0,1]$ is called a *standard dyadic partition* if and only if the intervals of the
--   partition are standard dyadic intervals.” A standard dyadic partition is given here by its
--   increasing list of breakpoints, starting at $0$, ending at $1$, and with every consecutive pair
--   a standard dyadic interval. Since a standard dyadic interval has distinct endpoints, that
--   consecutive-pair condition already forces the list to increase.
--
--   **Tree diagrams.** p. 221: “Formally, a *tree diagram* is an ordered pair $(R, S)$ of
--   $\mathcal{T}$-trees such that $R$ and $S$ have the same number of leaves.” And p. 221: “The tree
--   $R$ is called the *domain tree* of the diagram, and $S$ is called the *range tree* of the
--   diagram.” The $\mathcal{T}$-trees are those of the imported tree type.
--
--   The element of $F$ a diagram represents has no single defining sentence; it is pieced together
--   from two passages of p. 221: “Suppose given $f \in F$. Lemma 2.2 shows that there exist standard
--   dyadic partitions $P$ and $Q$ such that $f$ is linear on the intervals of $P$ and maps them to
--   the intervals of $Q$. To $f$ is associated the tree diagram $(R, S)$, where $R$ is the
--   $\mathcal{T}$-tree corresponding to $P$ and $S$ is the $\mathcal{T}$-tree corresponding to $Q$.”
--   and “Furthermore, if $(R, S)$ is a tree diagram, then it is clear that there exists $f \in F$
--   such that $f$ is linear on every leaf of $R$ and $f$ maps the leaves of $R$ to the leaves of
--   $S$.” An element $f$ of $F$ is *the function of* a tree diagram when $f$ is affine on every
--   interval of the partition cut out by the domain tree and carries that partition's breakpoints,
--   in order, to those of the partition cut out by the range tree. Note that membership in $F$ does
--   not by itself make $f$ affine on the intervals of that partition: it provides only *some* finite
--   set of breakpoints off which $f$ is affine, and that set need not sit inside the domain tree's
--   marks. Nothing here asks the slopes to be powers of two; for these maps that is a consequence
--   rather than a hypothesis.
--
--   p. 221: “In the other direction, if there exists a positive integer $n$ such that the
--   $n^{\text{th}}$ and $(n + 1)^{\text{th}}$ leaves of $R$, respectively $S$, are the vertices of a
--   caret $C$, respectively $D$, then deleting all of $C$ and $D$ but the roots from $R$ and $S$
--   leads to a new tree diagram for $f$. If there do not exist such carets $C$, $D$ in $R$, $S$, then
--   the tree diagram $(R, S)$ is said to be *reduced*.” Here a tree diagram is reduced when there is
--   no position $k$ such that the $k$th and $(k+1)$th leaves are the two children of one vertex both
--   in the domain tree and in the range tree, leaves being counted from $0$, so that $k$ is the
--   source's $n - 1$.
--
--   **Generators.** p. 217: “Now define functions $X_0, X_1, X_2, \dots$ in $F$ so that $X_0 = A$
--   and $X_n = A^{-(n-1)} B A^{n-1}$ for $n \ge 1$.” In particular $X_1 = B$; $A$ and $B$ are the two
--   generators already constructed in the imported definition of $F$.
--
--   p. 224: “The functions in $F$ of the form $X_0^{b_0} X_1^{b_1} X_2^{b_2} \cdots X_n^{b_n}$ with
--   $b_k \ge 0$ for $k = 0, \dots, n$ will be called *positive*.”
--
--   p. 224, Corollary-Definition 2.7: “Every nontrivial element of $F$ can be expressed in unique
--   normal form
--   $X_0^{b_0} X_1^{b_1} X_2^{b_2} \cdots X_n^{b_n} X_n^{-a_n} \cdots X_2^{-a_2} X_1^{-a_1} X_0^{-a_0}$,
--   where $n, a_0, \dots, a_n, b_0, \dots, b_n$ are nonnegative integers such that i) exactly one
--   of $a_n$ and $b_n$ is nonzero and ii) if $a_k > 0$ and $b_k > 0$ for some integer $k$ with
--   $0 \le k < n$, then $a_{k+1} > 0$ or $b_{k+1} > 0$.” The bundle defines only the conditions on
--   this exponent data: two nonempty lists $a_0, \dots, a_n$ and $b_0, \dots, b_n$ of nonnegative
--   integers, of the same length, satisfying i) and ii).
-- source:
--   Cannon, J. W., Floyd, W. J., Parry, W. R., Introductory notes on Richard Thompson's groups, L'Enseignement Mathematique (2) 42 (1996) 215-256, https://doi.org/10.5169/seals-87877, section 2 pp. 219-224 (standard dyadic partitions, tree diagrams, positive elements) and section 1 p. 217 (the generators X_n)


/-!
# Tree diagrams for Thompson's group `F`

Cannon–Floyd–Parry, *Introductory notes on Richard Thompson's groups*,
L'Enseignement Mathématique (2) **42** (1996), 215–256, §2 (pages 219–224), with the
generators `Xₙ` from §1 (page 217).

The rest of §2's vocabulary: standard dyadic intervals and partitions, tree diagrams and the
element of `F` a diagram represents, reducedness, the generators `Xₙ`, the words they form, and
the positive elements.  Everything in §2 that mentions `F` is here; the two standard-dyadic
predicates do not mention it, but they belong with the diagrams they qualify.

Two files are imported and neither is redefined here.  `Def_CannonFloydParry` supplies `F`,
`UI`, `IsThompson`, `IsDyadic`, `extend`, and the generators `mapA` and `mapB`, so that
`X₀ = mapA` and `X₁ = mapB`.  `Def_CannonFloydParry_Trees` supplies the tree type `TTree` and,
in particular, `leafCount` and `marks` — the partition of `[0,1]` cut out by a tree's leaves —
which is what a tree diagram is read against.
-/

namespace CannonFloydParry

/-! ### Standard dyadic intervals and partitions -/

/-- A **standard dyadic interval** in `[0,1]`: one of the form `[a / 2 ^ n, (a + 1) / 2 ^ n]`
with `a` and `n` nonnegative integers and `a ≤ 2 ^ n - 1` (CFP p. 219).  Stated as a relation
on the two endpoints. -/
def IsStandardDyadicInterval (x y : ℝ) : Prop :=
  ∃ a n : ℕ, a + 1 ≤ 2 ^ n ∧ x = (a : ℝ) / 2 ^ n ∧ y = ((a : ℝ) + 1) / 2 ^ n

/-- A **standard dyadic partition** of `[0,1]`: a partition `0 = x₀ < ⋯ < xₙ = 1` all of whose
intervals are standard dyadic intervals (CFP p. 220), as the list of its breakpoints.

`List.IsChain` says consecutive entries are related, and `IsStandardDyadicInterval x y` already
forces `x < y`, so the increasing condition is not stated separately. -/
def IsStandardDyadicPartition (xs : List ℝ) : Prop :=
  xs.head? = some 0 ∧ xs.getLast? = some 1 ∧ xs.IsChain IsStandardDyadicInterval

/-! ### Tree diagrams -/

/-- A **tree diagram** (CFP p. 221): an ordered pair of trees with the same number of leaves.
`dom` is the *domain tree*, `ran` the *range tree*. -/
structure TreeDiagram where
  dom : TTree
  ran : TTree
  leaves_eq : dom.leafCount = ran.leafCount

/-- `L` is **affine on every interval** cut out by the list `xs` of breakpoints: between each
consecutive pair there are `a`, `c` with `L z = a * z + c` throughout the closed interval.

This is CFP's "linear on every interval of the partition" (p. 220).  Nothing here asks the
slope to be a power of two; for the maps this is applied to that is a consequence, not a
hypothesis.

The pieces are cut out by *consecutive entries in list order*, not by the set of entries, and
the condition is imposed on the closed interval, so consecutive constraints overlap at the
shared endpoint.  On a list of fewer than two entries there is nothing to check, and on a pair
that decreases the interval is empty and nothing is required — the predicate does not itself
demand an increasing list.  It is only ever applied to `marks`, which does increase. -/
def AffineOnPieces (L : ℝ ≃o ℝ) (xs : List ℝ) : Prop :=
  xs.IsChain (fun u v => ∃ a c : ℝ, ∀ z ∈ Set.Icc u v, L z = a * z + c)

/-- `f` is **the function of the tree diagram** `d` (CFP p. 221): `f` lies in `F`, is affine on
every interval of the partition cut out by the domain tree, and carries the breakpoints of that
partition, in order, to those of the partition cut out by the range tree.

Membership in `F` does not by itself make `f` affine on the intervals of the domain tree's
partition: it provides only *some* finite set of breakpoints off which `f` is affine, and that
set need not sit inside the tree's marks. -/
def Represents (d : TreeDiagram) (f : UI ≃o UI) : Prop :=
  f ∈ F ∧ AffineOnPieces (extend f) d.dom.marks ∧
    d.dom.marks.map (extend f) = d.ran.marks

/-- A tree diagram is **reduced** when no position admits a caret in *both* trees: there is no
`k` such that the `k`th and `(k+1)`th leaves of the domain tree are siblings and the `k`th and
`(k+1)`th leaves of the range tree are siblings (CFP p. 221).

CFP phrase it as the absence of carets `C` in the domain tree and `D` in the range tree at a
common position; deleting such a pair, keeping their roots, would give a smaller tree diagram
for the same element, which is why its absence is the right notion of irreducibility. -/
def IsReduced (d : TreeDiagram) : Prop :=
  ∀ k : ℕ, ¬ (d.dom.caretAt k = true ∧ d.ran.caretAt k = true)


/-! ### The generators `Xₙ` -/

/-- CFP's generators (p. 217): `X₀ = A` and `Xₙ = A^{-(n-1)} B A^{n-1}` for `n ≥ 1`.  In
particular `X₁ = B`.  `A` and `B` are `mapA` and `mapB` of the imported bundle. -/
noncomputable def X : ℕ → UI ≃o UI
  | 0 => mapA
  | n + 1 => (mapA ^ n)⁻¹ * mapB * mapA ^ n

/-- `X₀` is `A`. -/
@[simp] theorem X_zero : X 0 = mapA := rfl

/-- `X₁` is `B`. -/
@[simp] theorem X_one : X 1 = mapB := by
  show (mapA ^ 0)⁻¹ * mapB * mapA ^ 0 = mapB
  simp

/-- The word `X i ^ c₀ * X (i+1) ^ c₁ * ⋯`, reading exponents off a list and starting the index
at `i`. -/
noncomputable def wordFrom (i : ℕ) : List ℕ → UI ≃o UI
  | [] => 1
  | c :: cs => X i ^ c * wordFrom (i + 1) cs

/-- The positive word `X₀ ^ c₀ * X₁ ^ c₁ * ⋯ * Xₙ ^ cₙ` determined by a list of nonnegative
exponents, smallest index leftmost.  This is the shape of CFP's positive elements (p. 224), and
the left half of their normal form; the right half is the inverse of such a word. -/
noncomputable def word (cs : List ℕ) : UI ≃o UI := wordFrom 0 cs

/-- The **positive** elements of `F` (CFP p. 224): the products `X₀^{b₀} ⋯ Xₙ^{bₙ}` with every
`bₖ` a nonnegative integer. -/
def IsPositive (f : UI ≃o UI) : Prop := ∃ cs : List ℕ, f = word cs

/-- CFP's conditions on the exponent data of a normal form (p. 224).  Writing `n + 1` for the
common length, the two lists are nonempty and of equal length; **exactly one** of the last
entries `aₙ`, `bₙ` is nonzero; and if `aₖ` and `bₖ` are both positive for some `k < n`, then
`a_{k+1}` or `b_{k+1}` is positive.

Entries are read with `List.getD` and default `0`, so an index past the end reads as `0`; the
length condition means that never happens for the indices actually constrained. -/
def IsNormalFormData (as bs : List ℕ) : Prop :=
  as ≠ [] ∧ as.length = bs.length ∧
    ((as.getD (as.length - 1) 0 = 0 ∧ 0 < bs.getD (as.length - 1) 0) ∨
      (0 < as.getD (as.length - 1) 0 ∧ bs.getD (as.length - 1) 0 = 0)) ∧
    ∀ k, k + 1 < as.length →
      0 < as.getD k 0 → 0 < bs.getD k 0 → 0 < as.getD (k + 1) 0 ∨ 0 < bs.getD (k + 1) 0

end CannonFloydParry



end

section

-- Prove2me | Definitions.hex_7f.hex_07.Def_CannonFloydParry_Presentations
-- name    : CannonFloydParry_Presentations
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-09-17T20:39:13.432194+00:00
-- url     : https://prove2.me/theorems/7f07b7a6-3279-44d3-b7d2-20fea3fd009f
-- title:
--   Cannon–Floyd–Parry §3: the presented groups $F_1$ and $F_2$
-- statement:
--   The formal side of §3, on top of the published bundles for $F$ (§1) and for tree
--   diagrams and words (§2).
--
--   p. 225: “Given elements $x$, $y$ in a group, $[x, y] = xyx^{-1}y^{-1}$.” Relators are written out
--   in that form throughout, rather than with a bracket.
--
--   - p. 225: “The generators $A, B, X_0, X_1, X_2, \ldots$ will be referred to as *formal symbols*, as
--     opposed to the functions defined above.” `FormalAB`: a two-element type, the formal symbols $A$
--     and $B$.
--   - p. 225: “Now two groups $F_1$ and $F_2$ will be defined by generators and relations.” The first
--     of the two displays that follow: “$F_1 = \langle A, B : [AB^{-1}, A^{-1}BA], [AB^{-1},
--     A^{-2}BA^2]\rangle$”. `relsF1`: the two relators $[AB^{-1}, A^{-1}BA]$ and
--     $[AB^{-1}, A^{-2}BA^{2}]$ in the free group on `FormalAB`; `F1` is the presented group $F_1$,
--     i.e. the free group modulo the normal closure of `relsF1`.
--   - p. 225, the second display: “$F_2 = \langle X_0, X_1, X_2, \ldots : X_k^{-1}X_nX_k = X_{n+1}
--     \text{ for } k < n\rangle$”. `relsF2`: the words $X_k^{-1} X_n X_k X_{n+1}^{-1}$ for all $k < n$
--     in the free group on $\mathbb{N}$; `F2` is this presented group $F_2$.
--   - `symF2 : FormalAB → F2` sends $A \mapsto X_0$, $B \mapsto X_1$; `symF` sends $A$, $B$ to the
--     functions `mapA`, `mapB` of the §1 bundle. Neither map has a defining sentence on p. 225.
--   - p. 225, in the proof of Theorem 3.1: “To prove this it in turn suffices, after setting $Y_0 = A$
--     and $Y_n = A^{-(n-1)}BA^{n-1}$ for $n \ge 1$, to prove that (3.2) $Y_k^{-1}Y_nY_k = Y_{n+1}$ for
--     $k < n$.” Here “this” is the existence of a group homomorphism from $F_2$ to $F_1$ mapping $X_0$
--     to $A$ and $X_1$ to $B$. `Y : ℕ → F1`: $n \mapsto Y_n$, the source's elements of $F_1$ intended
--     as images of the $X_n$.
--   - `wordFromF2`, `wordF2`: the positive word $X_0^{c_0} X_1^{c_1} \cdots X_n^{c_n}$ in $F_2$
--     determined by a list of exponents, mirroring `wordFrom` and `word` of the §2 bundle.
--
--   No theorem is stated here; in particular nothing in the bundle asserts that $F_1$ or $F_2$ is
--   isomorphic to anything.
-- source:
--   Cannon, J. W., Floyd, W. J., Parry, W. R., Introductory notes on Richard Thompson's groups, L'Enseignement Mathématique (2) 42 (1996) 215–256, https://doi.org/10.5169/seals-87877, section 3, p. 225 (the definitions of F₁ and F₂, and of Y₀, Y₁, …)


/-!
# Cannon–Floyd–Parry §3: the two presentations of Thompson's group `F`

Cannon, Floyd, Parry, *Introductory notes on Richard Thompson's groups*, L'Enseignement Math.
(2) 42 (1996), §3, p. 225:

  F₁ = ⟨A, B : [AB⁻¹, A⁻¹BA], [AB⁻¹, A⁻²BA²]⟩
  F₂ = ⟨X₀, X₁, X₂, … : Xₖ⁻¹ Xₙ Xₖ = Xₙ₊₁ for k < n⟩

with `[x, y] = x y x⁻¹ y⁻¹`.  The generators are *formal symbols*, as opposed to the functions
`mapA`, `mapB`, `X n` of the earlier bundles.  Both groups are Mathlib `PresentedGroup`s: the
quotient of the free group on the symbols by the normal closure of the relators.  `F1`, `F2`
below are the source's `F₁`, `F₂`.  The elements `Yₙ` of `F₁` (p. 225) and the words
`X₀^{c₀} X₁^{c₁} ⋯` in `F₂` are the auxiliary objects the section's proofs manipulate; `symF2`
and `symF` send the two formal symbols to their intended images in `F₂` and in the interval
maps.
-/

namespace CannonFloydParry

/-- The two formal symbols `A`, `B` of the finite presentation. -/
inductive FormalAB
  | A
  | B
  deriving DecidableEq

/-- The relators of `F₁`: the commutators `[AB⁻¹, A⁻¹BA]` and `[AB⁻¹, A⁻²BA²]`, written out
with the source's convention `[x, y] = x y x⁻¹ y⁻¹`. -/
def relsF1 : Set (FreeGroup FormalAB) :=
  let a := FreeGroup.of FormalAB.A
  let b := FreeGroup.of FormalAB.B
  { (a * b⁻¹) * (a⁻¹ * b * a) * (a * b⁻¹)⁻¹ * (a⁻¹ * b * a)⁻¹,
    (a * b⁻¹) * (a⁻¹ ^ 2 * b * a ^ 2) * (a * b⁻¹)⁻¹ * (a⁻¹ ^ 2 * b * a ^ 2)⁻¹ }

/-- `F₁ = ⟨A, B : [AB⁻¹, A⁻¹BA], [AB⁻¹, A⁻²BA²]⟩`. -/
abbrev F1 := PresentedGroup relsF1

/-- The relators of `F₂`: for `k < n`, the word `Xₖ⁻¹ Xₙ Xₖ Xₙ₊₁⁻¹`, i.e. the relation
`Xₖ⁻¹ Xₙ Xₖ = Xₙ₊₁`. -/
def relsF2 : Set (FreeGroup ℕ) :=
  { r | ∃ k n : ℕ, k < n ∧
      r = (FreeGroup.of k)⁻¹ * FreeGroup.of n * FreeGroup.of k * (FreeGroup.of (n + 1))⁻¹ }

/-- `F₂ = ⟨X₀, X₁, X₂, … : Xₖ⁻¹ Xₙ Xₖ = Xₙ₊₁ for k < n⟩`. -/
abbrev F2 := PresentedGroup relsF2

/-- The intended images of the formal symbols in `F₂`: `A ↦ X₀`, `B ↦ X₁`. -/
def symF2 : FormalAB → F2
  | FormalAB.A => PresentedGroup.of 0
  | FormalAB.B => PresentedGroup.of 1

/-- The intended images of the formal symbols among the interval maps: `A ↦ mapA`,
`B ↦ mapB`. -/
noncomputable def symF : FormalAB → (UI ≃o UI)
  | FormalAB.A => mapA
  | FormalAB.B => mapB

/-- The elements `Y₀ = A` and `Yₙ = A^{-(n-1)} B A^{n-1}` (`n ≥ 1`) of `F₁` (p. 225), the
images intended for the formal symbols `Xₙ`. -/
def Y : ℕ → F1
  | 0 => PresentedGroup.of FormalAB.A
  | n + 1 => (PresentedGroup.of FormalAB.A ^ n)⁻¹ * PresentedGroup.of FormalAB.B
      * PresentedGroup.of FormalAB.A ^ n

/-- The word `Xᵢ^{c₀} Xᵢ₊₁^{c₁} ⋯` in `F₂` determined by a list of nonnegative exponents,
smallest index leftmost — the formal counterpart of `wordFrom` in the tree-diagram bundle. -/
def wordFromF2 (i : ℕ) : List ℕ → F2
  | [] => 1
  | c :: cs => PresentedGroup.of i ^ c * wordFromF2 (i + 1) cs

/-- The positive word `X₀^{c₀} X₁^{c₁} ⋯ Xₙ^{cₙ}` in `F₂`. -/
def wordF2 (cs : List ℕ) : F2 := wordFromF2 0 cs

end CannonFloydParry



end

section

namespace CFPGeneration
open _root_.CannonFloydParry

-- Prove2me | solution 2 for CannonFloydParry.closure_mapA_mapB_eq_F
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-09-17T01:36:33.721027+00:00
-- url     : https://prove2.me/submissions/b93d41ec-6720-4e4d-8320-524baa5f25b3


namespace CannonFloydParry

/-! ### `extend` of the two generators is the underlying function on the line -/

lemma extend_mapA (z : ℝ) : extend mapA z = aFun z := by
  by_cases h : z ∈ Set.Icc (0 : ℝ) 1
  · rw [extend_apply, extendFun_of_mem _ h]
    show ((mapA ⟨z, h⟩ : UI) : ℝ) = aFun z
    rw [mapA, restrict_coe]
    rfl
  · rw [extend_apply, extendFun_of_notMem _ h]
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · exact (aFun_of_le_zero (le_of_lt h)).symm
    · exact (aFun_of_one_le (le_of_lt h)).symm

lemma extend_mapB (z : ℝ) : extend mapB z = bFun z := by
  by_cases h : z ∈ Set.Icc (0 : ℝ) 1
  · rw [extend_apply, extendFun_of_mem _ h]
    show ((mapB ⟨z, h⟩ : UI) : ℝ) = bFun z
    rw [mapB, restrict_coe]
    rfl
  · rw [extend_apply, extendFun_of_notMem _ h]
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · exact (bFun_of_le_half (by linarith)).symm
    · exact (bFun_of_one_le (le_of_lt h)).symm

lemma coe_extend_mapA : (⇑(extend mapA) : ℝ → ℝ) = aFun := funext extend_mapA

lemma coe_extend_mapB : (⇑(extend mapB) : ℝ → ℝ) = bFun := funext extend_mapB

/-! ### Marks lie strictly inside, and `marksAux` is natural for affine maps -/

lemma marksAux_mem_Ioo : ∀ (t : TTree) (a b : ℝ), a < b →
    ∀ x ∈ t.marksAux a b, a < x ∧ x < b := by
  intro t
  induction t with
  | leaf => intro a b _ x hx; simp [TTree.marksAux] at hx
  | node l r ihl ihr =>
      intro a b hab x hx
      have hm1 : a < (a + b) / 2 := by linarith
      have hm2 : (a + b) / 2 < b := by linarith
      rw [TTree.marksAux] at hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨h1, h2⟩ := ihl a ((a + b) / 2) hm1 x h
        exact ⟨h1, lt_trans h2 hm2⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨hm1, hm2⟩
        · obtain ⟨h1, h2⟩ := ihr ((a + b) / 2) b hm2 x h
          exact ⟨lt_trans hm1 h1, h2⟩

/-- An affine map carries the marks of a tree on `[a,b]` to the marks of the same tree on the
image interval.  Only the values of `L` on `[a,b]` matter, which is what lets this be applied
piece by piece to a map that is merely piecewise affine. -/
lemma marksAux_map_affine {L : ℝ → ℝ} : ∀ (t : TTree) (a b p q : ℝ), a < b →
    (∀ z ∈ Set.Icc a b, L z = p * z + q) →
    (t.marksAux a b).map L = t.marksAux (p * a + q) (p * b + q) := by
  intro t
  induction t with
  | leaf => intro a b p q _ _; simp [TTree.marksAux]
  | node l r ihl ihr =>
      intro a b p q hab hL
      have hm1 : a < (a + b) / 2 := by linarith
      have hm2 : (a + b) / 2 < b := by linarith
      have hLm : L ((a + b) / 2) = p * ((a + b) / 2) + q :=
        hL _ ⟨by linarith, by linarith⟩
      have hmid : ((p * a + q) + (p * b + q)) / 2 = p * ((a + b) / 2) + q := by ring
      have hR : TTree.marksAux (TTree.node l r) (p * a + q) (p * b + q)
          = TTree.marksAux l (p * a + q) (p * ((a + b) / 2) + q)
            ++ (p * ((a + b) / 2) + q)
              :: TTree.marksAux r (p * ((a + b) / 2) + q) (p * b + q) := by
        rw [TTree.marksAux, hmid]
      rw [TTree.marksAux, List.map_append, List.map_cons, hR, hLm,
        ihl a ((a + b) / 2) p q hm1 (fun z hz => hL z ⟨hz.1, by linarith [hz.2]⟩),
        ihr ((a + b) / 2) b p q hm2 (fun z hz => hL z ⟨by linarith [hz.1], hz.2⟩)]

/-! ### `A` is the rotation at the root

`A` carries `[0,1/2]`, `[1/2,3/4]`, `[3/4,1]` affinely onto `[0,1/4]`, `[1/4,1/2]`, `[1/2,1]`.
Reading those as the three blocks of `node l (node x y)` and of `node (node l x) y`, `A` carries
the marks of the first tree to the marks of the second, whatever `l`, `x`, `y` are. -/

lemma aFun_affine1 : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), aFun z = (1 / 2) * z + 0 := by
  intro z hz; rw [aFun_of_mem1 hz.1 hz.2]; ring

lemma aFun_affine2 : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), aFun z = 1 * z + (-(1 / 4)) := by
  intro z hz; rw [aFun_of_mem2 hz.1 hz.2]; ring

lemma aFun_affine3 : ∀ z ∈ Set.Icc (3 / 4 : ℝ) 1, aFun z = 2 * z + (-1) := by
  intro z hz; rw [aFun_of_mem3 hz.1 hz.2]; ring

lemma marksAux_rotA_dom (l x y : TTree) :
    (TTree.node l (TTree.node x y)).marksAux 0 1
      = l.marksAux 0 (1 / 2) ++ (1 / 2 : ℝ) ::
          (x.marksAux (1 / 2) (3 / 4) ++ (3 / 4 : ℝ) :: y.marksAux (3 / 4) 1) := by
  rw [TTree.marksAux, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, TTree.marksAux,
    show ((1 : ℝ) / 2 + 1) / 2 = 3 / 4 by norm_num]

lemma marksAux_rotA_ran (l x y : TTree) :
    (TTree.node (TTree.node l x) y).marksAux 0 1
      = (l.marksAux 0 (1 / 4) ++ (1 / 4 : ℝ) :: x.marksAux (1 / 4) (1 / 2))
          ++ (1 / 2 : ℝ) :: y.marksAux (1 / 2) 1 := by
  rw [TTree.marksAux, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, TTree.marksAux,
    show ((0 : ℝ) + 1 / 2) / 2 = 1 / 4 by norm_num]

lemma marks_rotA (l x y : TTree) :
    (TTree.node l (TTree.node x y)).marks.map (extend mapA)
      = (TTree.node (TTree.node l x) y).marks := by
  have h1 : (l.marksAux 0 (1 / 2)).map aFun = l.marksAux 0 (1 / 4) := by
    have h := marksAux_map_affine l 0 (1 / 2) (1 / 2) 0 (by norm_num) aFun_affine1
    rw [show ((1 : ℝ) / 2) * 0 + 0 = 0 by ring,
      show ((1 : ℝ) / 2) * (1 / 2) + 0 = 1 / 4 by ring] at h
    exact h
  have h2 : (x.marksAux (1 / 2) (3 / 4)).map aFun = x.marksAux (1 / 4) (1 / 2) := by
    have h := marksAux_map_affine x (1 / 2) (3 / 4) 1 (-(1 / 4)) (by norm_num) aFun_affine2
    rw [show (1 : ℝ) * (1 / 2) + (-(1 / 4)) = 1 / 4 by ring,
      show (1 : ℝ) * (3 / 4) + (-(1 / 4)) = 1 / 2 by ring] at h
    exact h
  have h3 : (y.marksAux (3 / 4) 1).map aFun = y.marksAux (1 / 2) 1 := by
    have h := marksAux_map_affine y (3 / 4) 1 2 (-1) (by norm_num) aFun_affine3
    rw [show (2 : ℝ) * (3 / 4) + (-1) = 1 / 2 by ring,
      show (2 : ℝ) * 1 + (-1) = 1 by ring] at h
    exact h
  have e0 : aFun 0 = 0 := by rw [aFun_of_mem1 (le_refl 0) (by norm_num)]; ring
  have e1 : aFun (1 / 2) = 1 / 4 := by rw [aFun_of_mem1 (by norm_num) (le_refl _)]; ring
  have e2 : aFun (3 / 4) = 1 / 2 := by rw [aFun_of_mem2 (by norm_num) (le_refl _)]; ring
  have e3 : aFun 1 = 1 := by rw [aFun_of_one_le (le_refl 1)]
  show ((0 : ℝ) :: ((TTree.node l (TTree.node x y)).marksAux 0 1 ++ [1])).map (extend mapA)
      = (0 : ℝ) :: ((TTree.node (TTree.node l x) y).marksAux 0 1 ++ [1])
  rw [coe_extend_mapA, marksAux_rotA_dom, marksAux_rotA_ran, List.map_cons, List.map_append,
    List.map_cons, List.map_append, List.map_cons, List.map_append, List.map_cons,
    h1, h2, h3, e0, e1, e2, e3]
  simp [List.append_assoc]

/-! ### `B` is the rotation one step down the right side -/

lemma bFun_affine0 : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), bFun z = 1 * z + 0 := by
  intro z hz; rw [bFun_of_le_half hz.2]; ring

lemma bFun_affine1 : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), bFun z = (1 / 2) * z + (1 / 4) := by
  intro z hz; rw [bFun_of_mem1 hz.1 hz.2]; ring

lemma bFun_affine2 : ∀ z ∈ Set.Icc (3 / 4 : ℝ) (7 / 8), bFun z = 1 * z + (-(1 / 8)) := by
  intro z hz; rw [bFun_of_mem2 hz.1 hz.2]; ring

lemma bFun_affine3 : ∀ z ∈ Set.Icc (7 / 8 : ℝ) 1, bFun z = 2 * z + (-1) := by
  intro z hz; rw [bFun_of_mem3 hz.1 hz.2]; ring

lemma marksAux_rotB_dom (w l x y : TTree) :
    (TTree.node w (TTree.node l (TTree.node x y))).marksAux 0 1
      = w.marksAux 0 (1 / 2) ++ (1 / 2 : ℝ) ::
          (l.marksAux (1 / 2) (3 / 4) ++ (3 / 4 : ℝ) ::
            (x.marksAux (3 / 4) (7 / 8) ++ (7 / 8 : ℝ) :: y.marksAux (7 / 8) 1)) := by
  rw [TTree.marksAux, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, TTree.marksAux,
    show ((1 : ℝ) / 2 + 1) / 2 = 3 / 4 by norm_num, TTree.marksAux,
    show ((3 : ℝ) / 4 + 1) / 2 = 7 / 8 by norm_num]

lemma marksAux_rotB_ran (w l x y : TTree) :
    (TTree.node w (TTree.node (TTree.node l x) y)).marksAux 0 1
      = w.marksAux 0 (1 / 2) ++ (1 / 2 : ℝ) ::
          ((l.marksAux (1 / 2) (5 / 8) ++ (5 / 8 : ℝ) :: x.marksAux (5 / 8) (3 / 4))
            ++ (3 / 4 : ℝ) :: y.marksAux (3 / 4) 1) := by
  rw [TTree.marksAux, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, TTree.marksAux,
    show ((1 : ℝ) / 2 + 1) / 2 = 3 / 4 by norm_num, TTree.marksAux,
    show ((1 : ℝ) / 2 + 3 / 4) / 2 = 5 / 8 by norm_num]

lemma marks_rotB (w l x y : TTree) :
    (TTree.node w (TTree.node l (TTree.node x y))).marks.map (extend mapB)
      = (TTree.node w (TTree.node (TTree.node l x) y)).marks := by
  have h0 : (w.marksAux 0 (1 / 2)).map bFun = w.marksAux 0 (1 / 2) := by
    have h := marksAux_map_affine w 0 (1 / 2) 1 0 (by norm_num) bFun_affine0
    rw [show (1 : ℝ) * 0 + 0 = 0 by ring,
      show (1 : ℝ) * (1 / 2) + 0 = 1 / 2 by ring] at h
    exact h
  have h1 : (l.marksAux (1 / 2) (3 / 4)).map bFun = l.marksAux (1 / 2) (5 / 8) := by
    have h := marksAux_map_affine l (1 / 2) (3 / 4) (1 / 2) (1 / 4) (by norm_num) bFun_affine1
    rw [show ((1 : ℝ) / 2) * (1 / 2) + 1 / 4 = 1 / 2 by ring,
      show ((1 : ℝ) / 2) * (3 / 4) + 1 / 4 = 5 / 8 by ring] at h
    exact h
  have h2 : (x.marksAux (3 / 4) (7 / 8)).map bFun = x.marksAux (5 / 8) (3 / 4) := by
    have h := marksAux_map_affine x (3 / 4) (7 / 8) 1 (-(1 / 8)) (by norm_num) bFun_affine2
    rw [show (1 : ℝ) * (3 / 4) + (-(1 / 8)) = 5 / 8 by ring,
      show (1 : ℝ) * (7 / 8) + (-(1 / 8)) = 3 / 4 by ring] at h
    exact h
  have h3 : (y.marksAux (7 / 8) 1).map bFun = y.marksAux (3 / 4) 1 := by
    have h := marksAux_map_affine y (7 / 8) 1 2 (-1) (by norm_num) bFun_affine3
    rw [show (2 : ℝ) * (7 / 8) + (-1) = 3 / 4 by ring,
      show (2 : ℝ) * 1 + (-1) = 1 by ring] at h
    exact h
  have e0 : bFun 0 = 0 := by rw [bFun_of_le_half (by norm_num)]
  have e1 : bFun (1 / 2) = 1 / 2 := by rw [bFun_of_le_half (le_refl _)]
  have e2 : bFun (3 / 4) = 5 / 8 := by rw [bFun_of_mem1 (by norm_num) (le_refl _)]; ring
  have e3 : bFun (7 / 8) = 3 / 4 := by rw [bFun_of_mem2 (by norm_num) (le_refl _)]; ring
  have e4 : bFun 1 = 1 := by rw [bFun_of_one_le (le_refl 1)]
  show ((0 : ℝ) :: ((TTree.node w (TTree.node l (TTree.node x y))).marksAux 0 1 ++ [1])).map
        (extend mapB)
      = (0 : ℝ) :: ((TTree.node w (TTree.node (TTree.node l x) y)).marksAux 0 1 ++ [1])
  rw [coe_extend_mapB, marksAux_rotB_dom, marksAux_rotB_ran, List.map_cons, List.map_append,
    List.map_cons, List.map_append, List.map_cons, List.map_append, List.map_cons,
    List.map_append, List.map_cons, h0, h1, h2, h3, e0, e1, e2, e3, e4]
  simp [List.append_assoc]

end CannonFloydParry

namespace CannonFloydParry

/-! ### Chains from a uniform relation -/

lemma chain_getD {R : ℝ → ℝ → Prop} : ∀ (xs : List ℝ), List.IsChain R xs →
    ∀ j, j + 1 < xs.length → R (xs.getD j 0) (xs.getD (j + 1) 0) := by
  intro xs
  induction xs with
  | nil => intro _ j hj; simp at hj
  | cons x rest ih =>
      intro hch j hj
      cases j with
      | zero =>
          cases rest with
          | nil => simp at hj
          | cons y t =>
              have := (List.isChain_cons.mp hch).1 y (by simp)
              simpa using this
      | succ j =>
          have hch' := (List.isChain_cons.mp hch).2
          have := ih hch' j (by simpa using hj)
          simpa using this

lemma getD_chain {R : ℝ → ℝ → Prop} : ∀ (xs : List ℝ),
    (∀ j, j + 1 < xs.length → R (xs.getD j 0) (xs.getD (j + 1) 0)) → List.IsChain R xs := by
  intro xs
  induction xs with
  | nil => intro _; exact List.isChain_nil
  | cons x rest ih =>
      intro h
      refine List.isChain_cons.mpr ⟨?_, ih ?_⟩
      · intro y hy
        cases rest with
        | nil => simp at hy
        | cons z t =>
            have hyz : z = y := by simpa using hy
            subst hyz
            have := h 0 (by simp)
            simpa using this
      · intro j hj
        have := h (j + 1) (by simpa using hj)
        simpa using this

lemma getD_mem {xs : List ℝ} {j : ℕ} (h : j < xs.length) : xs.getD j 0 ∈ xs := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

lemma isChain_of_pairs {R : ℝ → ℝ → Prop} (xs : List ℝ)
    (h : ∀ u ∈ xs, ∀ v ∈ xs, R u v) : List.IsChain R xs := by
  refine getD_chain _ ?_
  intro j hj
  exact h _ (getD_mem (by omega)) _ (getD_mem (by omega))

lemma mem_Icc_of_mem_block (t : TTree) {a b : ℝ} (hab : a < b) :
    ∀ u ∈ a :: (t.marksAux a b ++ [b]), u ∈ Set.Icc a b := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨le_refl _, le_of_lt hab⟩
  · rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨h1, h2⟩ := marksAux_mem_Ioo t a b hab u hu
      exact ⟨le_of_lt h1, le_of_lt h2⟩
    · have hub : u = b := by simpa using hu
      exact ⟨by rw [hub]; exact le_of_lt hab, by rw [hub]⟩

/-- On a block whose endpoints bound one affine piece of `L`, every consecutive pair of marks
admits the same affine formula. -/
lemma isChain_affine_block {L : ℝ ≃o ℝ} (t : TTree) (a b p q : ℝ) (hab : a < b)
    (hL : ∀ z ∈ Set.Icc a b, L z = p * z + q) :
    List.IsChain (fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, L z = p' * z + q')
      (a :: (t.marksAux a b ++ [b])) := by
  refine isChain_of_pairs _ ?_
  intro u hu v hv
  obtain ⟨hu1, hu2⟩ := mem_Icc_of_mem_block t hab u hu
  obtain ⟨hv1, hv2⟩ := mem_Icc_of_mem_block t hab v hv
  exact ⟨p, q, fun z hz => hL z ⟨le_trans hu1 hz.1, le_trans hz.2 hv2⟩⟩

end CannonFloydParry

namespace CannonFloydParry

/-! ### The marks of a tree increase -/

lemma isChain_lt_marksAux : ∀ (t : TTree) (a b : ℝ), a < b →
    List.IsChain (· < ·) (a :: (t.marksAux a b ++ [b])) := by
  intro t
  induction t with
  | leaf =>
      intro a b hab
      simp only [TTree.marksAux, List.nil_append]
      exact List.isChain_pair.mpr hab
  | node l r ihl ihr =>
      intro a b hab
      have hm1 : a < (a + b) / 2 := by linarith
      have hm2 : (a + b) / 2 < b := by linarith
      have Hl := ihl a ((a + b) / 2) hm1
      have Hr := ihr ((a + b) / 2) b hm2
      rw [TTree.marksAux]
      have := List.IsChain.append_overlap (R := (· < · : ℝ → ℝ → Prop))
        (l₁ := a :: TTree.marksAux l a ((a + b) / 2))
        (l₂ := [(a + b) / 2])
        (l₃ := TTree.marksAux r ((a + b) / 2) b ++ [b])
        (by simpa using Hl) (by simpa using Hr) (by simp)
      simpa using this

lemma isChain_lt_marks (t : TTree) : List.IsChain (· < ·) t.marks := by
  have h := isChain_lt_marksAux t 0 1 (by norm_num)
  simpa [TTree.marks] using h

lemma marks_getD_lt (t : TTree) {j : ℕ} (hj : j + 1 < t.marks.length) :
    t.marks.getD j 0 < t.marks.getD (j + 1) 0 :=
  chain_getD _ (isChain_lt_marks t) j hj

lemma marks_length_eq (t : TTree) : t.marks.length = t.leafCount + 1 := by
  have haux : ∀ (u : TTree) (a b : ℝ), (u.marksAux a b).length + 1 = u.leafCount := by
    intro u
    induction u with
    | leaf => intro a b; simp [TTree.marksAux, TTree.leafCount]
    | node l r ihl ihr =>
        intro a b
        rw [TTree.marksAux, TTree.leafCount]
        have h1 := ihl a ((a + b) / 2)
        have h2 := ihr ((a + b) / 2) b
        simp only [List.length_append, List.length_cons]
        omega
  show ((0 : ℝ) :: (t.marksAux 0 1 ++ [1])).length = t.leafCount + 1
  have := haux t 0 1
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

lemma one_le_leafCount' (t : TTree) : 1 ≤ t.leafCount := by
  induction t with
  | leaf => simp [TTree.leafCount]
  | node l r ihl ihr => rw [TTree.leafCount]; omega

lemma two_le_marks_length (t : TTree) : 2 ≤ t.marks.length := by
  have := marks_length_eq t
  have := one_le_leafCount' t
  omega

lemma marks_getD_zero (t : TTree) : t.marks.getD 0 0 = 0 := rfl

lemma getD_getLast : ∀ (xs : List ℝ) (v : ℝ), xs.getLast? = some v →
    xs.getD (xs.length - 1) 0 = v := by
  intro xs
  induction xs with
  | nil => intro v h; simp at h
  | cons x rest ih =>
      intro v h
      cases rest with
      | nil =>
          have hxv : x = v := by simpa using h
          simp [hxv]
      | cons y t =>
          have h' : (y :: t).getLast? = some v := by
            rw [List.getLast?_cons_cons] at h; exact h
          have hrec := ih v h'
          show (x :: y :: t).getD (t.length + 1) 0 = v
          rw [List.getD_cons_succ]
          simpa using hrec

lemma marks_getD_last (t : TTree) : t.marks.getD (t.marks.length - 1) 0 = 1 := by
  refine getD_getLast _ 1 ?_
  show ((0 : ℝ) :: (t.marksAux 0 1 ++ [1])).getLast? = some 1
  rw [← List.cons_append,
    List.getLast?_append_of_ne_nil _ (by simp : ([(1 : ℝ)] : List ℝ) ≠ [])]
  rfl

/-! ### Every point of `[0,1]` lies in one of the pieces -/

lemma exists_piece (t : TTree) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j, j + 1 < t.marks.length ∧ t.marks.getD j 0 ≤ z ∧ z ≤ t.marks.getD (j + 1) 0 := by
  classical
  set xs := t.marks with hxs
  set n : ℕ := xs.length - 2 with hn
  have hlen : 2 ≤ xs.length := two_le_marks_length t
  set P : ℕ → Prop := fun j => xs.getD j 0 ≤ z with hP
  have hP0 : P 0 := by
    show xs.getD 0 0 ≤ z
    rw [hxs, marks_getD_zero]
    exact hz.1
  have hjle : Nat.findGreatest P n ≤ n := Nat.findGreatest_le n
  have hjP : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le n) hP0
  refine ⟨Nat.findGreatest P n, by omega, hjP, ?_⟩
  rcases Nat.lt_or_ge (Nat.findGreatest P n) n with hlt | hge
  · -- not the last piece: `j + 1` fails the predicate
    have hnot : ¬ P (Nat.findGreatest P n + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
    simp only [hP, not_le] at hnot
    exact le_of_lt hnot
  · -- the last piece: its right endpoint is `1`
    have hidx : Nat.findGreatest P n + 1 = xs.length - 1 := by omega
    rw [hidx, hxs, marks_getD_last]
    exact hz.2

/-! ### An element is determined by its diagram -/

lemma affine_eq_of_endpoints {u v z p q p' q' : ℝ} (huv : u < v)
    (h1 : p * u + q = p' * u + q') (h2 : p * v + q = p' * v + q') :
    p * z + q = p' * z + q' := by
  have hpp : (p - p') * (u - v) = 0 := by linear_combination h1 - h2
  have hp : p = p' := by
    rcases mul_eq_zero.mp hpp with h | h
    · linarith
    · exfalso; linarith
  have hq : q = q' := by rw [hp] at h1; linarith
  rw [hp, hq]

lemma represents_unique {d : TreeDiagram} {f g : UI ≃o UI}
    (hf : Represents d f) (hg : Represents d g) : f = g := by
  obtain ⟨-, hfA, hfM⟩ := hf
  obtain ⟨-, hgA, hgM⟩ := hg
  have hfA' : AffineOnPieces (extend f) d.dom.marks := hfA
  have hgA' : AffineOnPieces (extend g) d.dom.marks := hgA
  have hmap : ∀ i, i < d.dom.marks.length →
      extend f (d.dom.marks.getD i 0) = extend g (d.dom.marks.getD i 0) := by
    intro i hi
    have e1 : (d.dom.marks.map (extend f)).getD i 0 = d.ran.marks.getD i 0 := by rw [hfM]
    have e2 : (d.dom.marks.map (extend g)).getD i 0 = d.ran.marks.getD i 0 := by rw [hgM]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      ← List.getD_eq_getElem _ _ hi] at e1 e2
    rw [e1, e2]
  -- equal on `[0,1]`, hence equal
  have hpt : ∀ w : UI, (f w : ℝ) = (g w : ℝ) := by
    intro w
    obtain ⟨j, hj, hj1, hj2⟩ := exists_piece d.dom w.2
    obtain ⟨p, q, hpq⟩ := chain_getD _ hfA' j hj
    obtain ⟨p', q', hpq'⟩ := chain_getD _ hgA' j hj
    have hlt := marks_getD_lt d.dom hj
    have E1 := hmap j (by omega)
    have E2 := hmap (j + 1) (by omega)
    rw [hpq _ ⟨le_refl _, le_of_lt hlt⟩, hpq' _ ⟨le_refl _, le_of_lt hlt⟩] at E1
    rw [hpq _ ⟨le_of_lt hlt, le_refl _⟩, hpq' _ ⟨le_of_lt hlt, le_refl _⟩] at E2
    have key : extend f (w : ℝ) = extend g (w : ℝ) := by
      rw [hpq _ ⟨hj1, hj2⟩, hpq' _ ⟨hj1, hj2⟩]
      exact affine_eq_of_endpoints hlt E1 E2
    rw [extend_apply, extend_apply, extendFun_of_mem _ w.2, extendFun_of_mem _ w.2] at key
    have : (⟨(w : ℝ), w.2⟩ : UI) = w := rfl
    rw [this] at key
    exact key
  ext w
  exact hpt w

end CannonFloydParry

namespace CannonFloydParry

/-! ### The two generators lie in `F` -/

lemma coe_mapA (z : UI) : (mapA z : ℝ) = aFun (z : ℝ) := by
  rw [mapA, restrict_coe]; rfl

lemma coe_mapB (z : UI) : (mapB z : ℝ) = bFun (z : ℝ) := by
  rw [mapB, restrict_coe]; rfl

lemma isThompson_mapA : IsThompson mapA := by
  refine ⟨{0, 1/2, 3/4, 1}, ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num⟩
    · exact ⟨1, 1, by norm_num⟩
    · exact ⟨3, 2, by norm_num⟩
    · exact ⟨1, 0, by norm_num⟩
  · intro x y hxy hgap
    rw [Set.eq_empty_iff_forall_notMem] at hgap
    have hb : ∀ b : ℝ, b ∈ ({0, 1/2, 3/4, 1} : Finset ℝ) →
        b ≤ (x : ℝ) ∨ (y : ℝ) ≤ b := by
      intro b hbm
      by_contra hc
      push_neg at hc
      exact hgap b ⟨⟨hc.1, hc.2⟩, by exact_mod_cast hbm⟩
    have h0 := hb 0 (by simp)
    have h1 := hb (1/2) (by simp)
    have h2 := hb (3/4) (by simp)
    have h3 := hb 1 (by simp)
    rcases h0 with h0 | h0
    · rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · rcases h3 with h3 | h3
          · refine ⟨0, 0, fun z hz => ?_⟩
            rw [coe_mapA, aFun_of_one_le (by linarith [hz.1])]; norm_num
          · refine ⟨1, -1, fun z hz => ?_⟩
            rw [coe_mapA, aFun_of_mem3 (by linarith [hz.1]) (by linarith [hz.2]), zpow_one]
            ring
        · refine ⟨0, -(1/4), fun z hz => ?_⟩
          rw [coe_mapA, aFun_of_mem2 (by linarith [hz.1]) (by linarith [hz.2]), zpow_zero]
          ring
      · refine ⟨-1, 0, fun z hz => ?_⟩
        rw [coe_mapA, aFun_of_mem1 (by linarith [hz.1]) (by linarith [hz.2]),
          zpow_neg, zpow_one]
        ring
    · refine ⟨0, 0, fun z hz => ?_⟩
      rw [coe_mapA, aFun_of_le_zero (by linarith [hz.2])]; norm_num

lemma isThompson_mapB : IsThompson mapB := by
  refine ⟨{0, 1/2, 3/4, 7/8, 1}, ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num⟩
    · exact ⟨1, 1, by norm_num⟩
    · exact ⟨3, 2, by norm_num⟩
    · exact ⟨7, 3, by norm_num⟩
    · exact ⟨1, 0, by norm_num⟩
  · intro x y hxy hgap
    rw [Set.eq_empty_iff_forall_notMem] at hgap
    have hb : ∀ b : ℝ, b ∈ ({0, 1/2, 3/4, 7/8, 1} : Finset ℝ) →
        b ≤ (x : ℝ) ∨ (y : ℝ) ≤ b := by
      intro b hbm
      by_contra hc
      push_neg at hc
      exact hgap b ⟨⟨hc.1, hc.2⟩, by exact_mod_cast hbm⟩
    have h0 := hb 0 (by simp)
    have h1 := hb (1/2) (by simp)
    have h2 := hb (3/4) (by simp)
    have h3 := hb (7/8) (by simp)
    have h4 := hb 1 (by simp)
    rcases h0 with h0 | h0
    · rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · rcases h3 with h3 | h3
          · rcases h4 with h4 | h4
            · refine ⟨0, 0, fun z hz => ?_⟩
              rw [coe_mapB, bFun_of_one_le (by linarith [hz.1])]; norm_num
            · refine ⟨1, -1, fun z hz => ?_⟩
              rw [coe_mapB, bFun_of_mem3 (by linarith [hz.1]) (by linarith [hz.2]), zpow_one]
              ring
          · refine ⟨0, -(1/8), fun z hz => ?_⟩
            rw [coe_mapB, bFun_of_mem2 (by linarith [hz.1]) (by linarith [hz.2]), zpow_zero]
            ring
        · refine ⟨-1, 1/4, fun z hz => ?_⟩
          rw [coe_mapB, bFun_of_mem1 (by linarith [hz.1]) (by linarith [hz.2]),
            zpow_neg, zpow_one]
          ring
      · refine ⟨0, 0, fun z hz => ?_⟩
        rw [coe_mapB, bFun_of_le_half (by linarith [hz.2]), zpow_zero]; ring
    · refine ⟨0, 0, fun z hz => ?_⟩
      rw [coe_mapB, bFun_of_le_half (by linarith [hz.2]), zpow_zero]; ring

lemma mapA_mem_F : mapA ∈ F := mem_F_of_isThompson isThompson_mapA

lemma mapB_mem_F : mapB ∈ F := mem_F_of_isThompson isThompson_mapB

/-! ### Affineness on the pieces, for the two rotations -/

lemma extendA_affine1 : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
    extend mapA z = (1 / 2) * z + 0 := by
  intro z hz; rw [extend_mapA]; exact aFun_affine1 z hz

lemma extendA_affine2 : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
    extend mapA z = 1 * z + (-(1 / 4)) := by
  intro z hz; rw [extend_mapA]; exact aFun_affine2 z hz

lemma extendA_affine3 : ∀ z ∈ Set.Icc (3 / 4 : ℝ) 1,
    extend mapA z = 2 * z + (-1) := by
  intro z hz; rw [extend_mapA]; exact aFun_affine3 z hz

lemma affineOnPieces_rotA (l x y : TTree) :
    AffineOnPieces (extend mapA) (TTree.node l (TTree.node x y)).marks := by
  have CB1 := isChain_affine_block l 0 (1 / 2) (1 / 2) 0 (by norm_num) extendA_affine1
  have CB2 := isChain_affine_block x (1 / 2) (3 / 4) 1 (-(1 / 4)) (by norm_num) extendA_affine2
  have CB3 := isChain_affine_block y (3 / 4) 1 2 (-1) (by norm_num) extendA_affine3
  have G1 := List.IsChain.append_overlap
    (R := fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapA z = p' * z + q')
    (l₁ := (0 : ℝ) :: l.marksAux 0 (1 / 2))
    (l₂ := [(1 / 2 : ℝ)])
    (l₃ := x.marksAux (1 / 2) (3 / 4) ++ [(3 / 4 : ℝ)])
    (by simpa using CB1) (by simpa using CB2) (by simp)
  have G2 := List.IsChain.append_overlap
    (R := fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapA z = p' * z + q')
    (l₁ := ((0 : ℝ) :: l.marksAux 0 (1 / 2)) ++ [(1 / 2 : ℝ)] ++ x.marksAux (1 / 2) (3 / 4))
    (l₂ := [(3 / 4 : ℝ)])
    (l₃ := y.marksAux (3 / 4) 1 ++ [(1 : ℝ)])
    (by simpa using G1) (by simpa using CB3) (by simp)
  show List.IsChain (fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapA z = p' * z + q')
    ((0 : ℝ) :: ((TTree.node l (TTree.node x y)).marksAux 0 1 ++ [1]))
  rw [marksAux_rotA_dom]
  simpa using G2

lemma extendB_affine0 : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), extend mapB z = 1 * z + 0 := by
  intro z hz; rw [extend_mapB]; exact bFun_affine0 z hz

lemma extendB_affine1 : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
    extend mapB z = (1 / 2) * z + (1 / 4) := by
  intro z hz; rw [extend_mapB]; exact bFun_affine1 z hz

lemma extendB_affine2 : ∀ z ∈ Set.Icc (3 / 4 : ℝ) (7 / 8),
    extend mapB z = 1 * z + (-(1 / 8)) := by
  intro z hz; rw [extend_mapB]; exact bFun_affine2 z hz

lemma extendB_affine3 : ∀ z ∈ Set.Icc (7 / 8 : ℝ) 1, extend mapB z = 2 * z + (-1) := by
  intro z hz; rw [extend_mapB]; exact bFun_affine3 z hz

lemma affineOnPieces_rotB (w l x y : TTree) :
    AffineOnPieces (extend mapB) (TTree.node w (TTree.node l (TTree.node x y))).marks := by
  have CB0 := isChain_affine_block w 0 (1 / 2) 1 0 (by norm_num) extendB_affine0
  have CB1 := isChain_affine_block l (1 / 2) (3 / 4) (1 / 2) (1 / 4) (by norm_num)
    extendB_affine1
  have CB2 := isChain_affine_block x (3 / 4) (7 / 8) 1 (-(1 / 8)) (by norm_num) extendB_affine2
  have CB3 := isChain_affine_block y (7 / 8) 1 2 (-1) (by norm_num) extendB_affine3
  have G1 := List.IsChain.append_overlap
    (R := fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapB z = p' * z + q')
    (l₁ := (0 : ℝ) :: w.marksAux 0 (1 / 2))
    (l₂ := [(1 / 2 : ℝ)])
    (l₃ := l.marksAux (1 / 2) (3 / 4) ++ [(3 / 4 : ℝ)])
    (by simpa using CB0) (by simpa using CB1) (by simp)
  have G2 := List.IsChain.append_overlap
    (R := fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapB z = p' * z + q')
    (l₁ := ((0 : ℝ) :: w.marksAux 0 (1 / 2)) ++ [(1 / 2 : ℝ)] ++ l.marksAux (1 / 2) (3 / 4))
    (l₂ := [(3 / 4 : ℝ)])
    (l₃ := x.marksAux (3 / 4) (7 / 8) ++ [(7 / 8 : ℝ)])
    (by simpa using G1) (by simpa using CB2) (by simp)
  have G3 := List.IsChain.append_overlap
    (R := fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapB z = p' * z + q')
    (l₁ := ((0 : ℝ) :: w.marksAux 0 (1 / 2)) ++ [(1 / 2 : ℝ)] ++ l.marksAux (1 / 2) (3 / 4)
      ++ [(3 / 4 : ℝ)] ++ x.marksAux (3 / 4) (7 / 8))
    (l₂ := [(7 / 8 : ℝ)])
    (l₃ := y.marksAux (7 / 8) 1 ++ [(1 : ℝ)])
    (by simpa using G2) (by simpa using CB3) (by simp)
  show List.IsChain (fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapB z = p' * z + q')
    ((0 : ℝ) :: ((TTree.node w (TTree.node l (TTree.node x y))).marksAux 0 1 ++ [1]))
  rw [marksAux_rotB_dom]
  simpa using G3

/-! ### The two rotations, as tree diagrams -/

lemma leafCount_rotA (l x y : TTree) :
    (TTree.node l (TTree.node x y)).leafCount = (TTree.node (TTree.node l x) y).leafCount := by
  simp only [TTree.leafCount]; omega

lemma leafCount_rotB (w l x y : TTree) :
    (TTree.node w (TTree.node l (TTree.node x y))).leafCount
      = (TTree.node w (TTree.node (TTree.node l x) y)).leafCount := by
  simp only [TTree.leafCount]; omega

lemma represents_rotA (l x y : TTree) :
    Represents ⟨TTree.node l (TTree.node x y), TTree.node (TTree.node l x) y,
      leafCount_rotA l x y⟩ mapA :=
  ⟨mapA_mem_F, affineOnPieces_rotA l x y, marks_rotA l x y⟩

lemma represents_rotB (w l x y : TTree) :
    Represents ⟨TTree.node w (TTree.node l (TTree.node x y)),
      TTree.node w (TTree.node (TTree.node l x) y), leafCount_rotB w l x y⟩ mapB :=
  ⟨mapB_mem_F, affineOnPieces_rotB w l x y, marks_rotB w l x y⟩

end CannonFloydParry

namespace CannonFloydParry

/-! ### The identity and inverses, as tree diagrams -/

lemma extend_one_apply (z : ℝ) : extend (1 : UI ≃o UI) z = z := by
  by_cases h : z ∈ Set.Icc (0 : ℝ) 1
  · rw [extend_apply, extendFun_of_mem _ h]; rfl
  · rw [extend_apply, extendFun_of_notMem _ h]

lemma coe_extend_one : (⇑(extend (1 : UI ≃o UI)) : ℝ → ℝ) = id := funext extend_one_apply

lemma represents_id (t : TTree) : Represents ⟨t, t, rfl⟩ (1 : UI ≃o UI) := by
  refine ⟨one_mem F, ?_, ?_⟩
  · show AffineOnPieces (extend (1 : UI ≃o UI)) t.marks
    refine isChain_of_pairs _ ?_
    intro u _ v _
    exact ⟨1, 0, fun z _ => by rw [extend_one_apply]; ring⟩
  · show t.marks.map (extend (1 : UI ≃o UI)) = t.marks
    rw [coe_extend_one, List.map_id]

lemma inv_eq_symm (f : UI ≃o UI) : f⁻¹ = f.symm := rfl

lemma extend_inv_apply (f : UI ≃o UI) (z : ℝ) : extend f⁻¹ (extend f z) = z := by
  show extendFun (⇑(f⁻¹)) (extendFun (⇑f) z) = z
  rw [inv_eq_symm]
  exact extendFun_left_inv f z

lemma extend_apply_inv (f : UI ≃o UI) (z : ℝ) : extend f (extend f⁻¹ z) = z := by
  show extendFun (⇑f) (extendFun (⇑(f⁻¹)) z) = z
  rw [inv_eq_symm]
  have h := extendFun_left_inv f.symm z
  rw [OrderIso.symm_symm] at h
  exact h

lemma represents_inv {R S : TTree} (h : R.leafCount = S.leafCount) {f : UI ≃o UI}
    (hf : Represents ⟨R, S, h⟩ f) : Represents ⟨S, R, h.symm⟩ f⁻¹ := by
  obtain ⟨hF, hA, hM⟩ := hf
  have hA' : AffineOnPieces (extend f) R.marks := hA
  have hM' : R.marks.map (extend f) = S.marks := hM
  have hlen : R.marks.length = S.marks.length := by
    rw [marks_length_eq, marks_length_eq, h]
  have hmapj : ∀ i, i < R.marks.length →
      extend f (R.marks.getD i 0) = S.marks.getD i 0 := by
    intro i hi
    have e : (R.marks.map (extend f)).getD i 0 = S.marks.getD i 0 := by rw [hM']
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      ← List.getD_eq_getElem _ _ hi] at e
    exact e
  have hinvj : ∀ i, i < R.marks.length →
      extend f⁻¹ (S.marks.getD i 0) = R.marks.getD i 0 := by
    intro i hi
    rw [← hmapj i hi, extend_inv_apply]
  refine ⟨inv_mem hF, ?_, ?_⟩
  · -- the inverse of an affine map is affine
    show AffineOnPieces (extend f⁻¹) S.marks
    refine getD_chain _ ?_
    intro j hj
    have hjR : j + 1 < R.marks.length := by rw [hlen]; exact hj
    obtain ⟨p, q, hpq⟩ := chain_getD _ hA' j hjR
    have hltR := marks_getD_lt R hjR
    have hltS := marks_getD_lt S hj
    have E1 : p * R.marks.getD j 0 + q = S.marks.getD j 0 := by
      rw [← hpq _ ⟨le_refl _, le_of_lt hltR⟩]; exact hmapj j (by omega)
    have E2 : p * R.marks.getD (j + 1) 0 + q = S.marks.getD (j + 1) 0 := by
      rw [← hpq _ ⟨le_of_lt hltR, le_refl _⟩]; exact hmapj (j + 1) (by omega)
    have hp : 0 < p := by
      rcases lt_trichotomy 0 p with h | h | h
      · exact h
      · exfalso; nlinarith [hltR, hltS, E1, E2]
      · exfalso; nlinarith [hltR, hltS, E1, E2]
    refine ⟨1 / p, -(q / p), ?_⟩
    intro w hw
    -- `extend f⁻¹ w` lies in the corresponding piece of the domain partition
    have hz1 : R.marks.getD j 0 ≤ extend f⁻¹ w := by
      have hmono := (extend f⁻¹).monotone hw.1
      rwa [hinvj j (by omega)] at hmono
    have hz2 : extend f⁻¹ w ≤ R.marks.getD (j + 1) 0 := by
      have hmono := (extend f⁻¹).monotone hw.2
      rwa [hinvj (j + 1) (by omega)] at hmono
    have hval : p * (extend f⁻¹ w) + q = w := by
      rw [← hpq _ ⟨hz1, hz2⟩, extend_apply_inv]
    field_simp
    linarith
  · -- the marks come back
    show S.marks.map (extend f⁻¹) = R.marks
    rw [← hM', List.map_map]
    have : (fun z => extend f⁻¹ (extend f z)) = (id : ℝ → ℝ) :=
      funext fun z => extend_inv_apply f z
    rw [show (⇑(extend f⁻¹) ∘ ⇑(extend f) : ℝ → ℝ) = id from this, List.map_id]

/-! ### Spines: a sequence of left subtrees hanging off the right side -/

def spine : List TTree → TTree → TTree
  | [], T => T
  | w :: ws, T => TTree.node w (spine ws T)

lemma leafCount_spine_rot (ws : List TTree) (l x y : TTree) :
    (spine ws (TTree.node l (TTree.node x y))).leafCount
      = (spine ws (TTree.node (TTree.node l x) y)).leafCount := by
  induction ws with
  | nil => exact leafCount_rotA l x y
  | cons w ws ih => rw [spine, spine, TTree.leafCount, TTree.leafCount, ih]

/-! ### Words -/

lemma wordFrom_incrHead (i : ℕ) (a : ℕ) (as : List ℕ) :
    wordFrom i (TTree.incrHead (a :: as)) = X i * wordFrom i (a :: as) := by
  rw [TTree.incrHead, wordFrom, wordFrom, pow_succ']
  group

lemma wordFrom_append : ∀ (as bs : List ℕ) (i : ℕ),
    wordFrom i (as ++ bs) = wordFrom i as * wordFrom (i + as.length) bs := by
  intro as
  induction as with
  | nil => intro bs i; rw [List.nil_append, wordFrom]; simp
  | cons a as ih =>
      intro bs i
      have hidx : i + 1 + as.length = i + (a :: as).length := by
        simp only [List.length_cons]; omega
      rw [List.cons_append, wordFrom, wordFrom, ih bs (i + 1), mul_assoc, hidx]

lemma wordFrom_replicate_zero : ∀ (m i : ℕ) (cs : List ℕ),
    wordFrom i (List.replicate m 0 ++ cs) = wordFrom (i + m) cs := by
  intro m
  induction m with
  | zero => intro i cs; simp
  | succ m ih =>
      intro i cs
      rw [List.replicate_succ, List.cons_append, wordFrom, pow_zero, one_mul, ih (i + 1) cs]
      congr 1
      omega

end CannonFloydParry

namespace CannonFloydParry

/-! ### Composition of tree diagrams (the source's rule on p. 222) -/

lemma getD_map {l : List ℝ} {g : ℝ → ℝ} {i : ℕ} (hi : i < l.length) :
    (l.map g).getD i 0 = g (l.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
    List.getElem_map]

lemma extend_mul_apply (f g : UI ≃o UI) (z : ℝ) :
    extend (g * f) z = extend g (extend f z) := by
  by_cases h : z ∈ Set.Icc (0 : ℝ) 1
  · have h1 : extend f z = ((f ⟨z, h⟩ : UI) : ℝ) := by
      rw [extend_apply, extendFun_of_mem _ h]
    have h2 : ((f ⟨z, h⟩ : UI) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (f ⟨z, h⟩).2
    rw [h1, extend_apply (g * f) z, extend_apply g ((f ⟨z, h⟩ : UI) : ℝ),
      extendFun_of_mem _ h, extendFun_of_mem _ h2]
    rfl
  · have h1 : extend f z = z := by rw [extend_apply, extendFun_of_notMem _ h]
    rw [h1, extend_apply (g * f) z, extend_apply g z, extendFun_of_notMem _ h,
      extendFun_of_notMem _ h]

lemma represents_mul {Q R S : TTree} {f g : UI ≃o UI}
    (hQR : Q.leafCount = R.leafCount) (hRS : R.leafCount = S.leafCount)
    (hf : Represents ⟨Q, R, hQR⟩ f) (hg : Represents ⟨R, S, hRS⟩ g) :
    Represents ⟨Q, S, hQR.trans hRS⟩ (g * f) := by
  obtain ⟨hfF, hfA, hfM⟩ := hf
  obtain ⟨hgF, hgA, hgM⟩ := hg
  have hfA' : AffineOnPieces (extend f) Q.marks := hfA
  have hgA' : AffineOnPieces (extend g) R.marks := hgA
  have hfM' : Q.marks.map (extend f) = R.marks := hfM
  have hgM' : R.marks.map (extend g) = S.marks := hgM
  have hlenQR : Q.marks.length = R.marks.length := by
    rw [marks_length_eq, marks_length_eq, hQR]
  have hmapj : ∀ i, i < Q.marks.length → extend f (Q.marks.getD i 0) = R.marks.getD i 0 := by
    intro i hi
    have h : (Q.marks.map (extend f)).getD i 0 = R.marks.getD i 0 := by rw [hfM']
    rw [getD_map hi] at h
    exact h
  refine ⟨mul_mem hgF hfF, ?_, ?_⟩
  · show AffineOnPieces (extend (g * f)) Q.marks
    refine getD_chain _ ?_
    intro j hj
    obtain ⟨a, c, hac⟩ := chain_getD _ hfA' j hj
    obtain ⟨a', c', hac'⟩ := chain_getD _ hgA' j (by rw [← hlenQR]; exact hj)
    refine ⟨a' * a, a' * c + c', ?_⟩
    intro z hz
    have hfz : extend f z ∈ Set.Icc (R.marks.getD j 0) (R.marks.getD (j + 1) 0) := by
      constructor
      · rw [← hmapj j (by omega)]
        exact (extend f).monotone hz.1
      · rw [← hmapj (j + 1) (by omega)]
        exact (extend f).monotone hz.2
    rw [extend_mul_apply, hac' _ hfz, hac _ hz]
    ring
  · show Q.marks.map (extend (g * f)) = S.marks
    calc Q.marks.map (extend (g * f))
        = Q.marks.map (fun z => extend g (extend f z)) := by
          refine List.map_congr_left ?_
          intro x _
          exact extend_mul_apply f g x
      _ = (Q.marks.map (extend f)).map (extend g) := by rw [List.map_map]; rfl
      _ = R.marks.map (extend g) := by rw [hfM']
      _ = S.marks := hgM'

/-! ### `Xₘ` is the rotation `m` steps down the right side

`X₀ = A` rotates at the root and `X₁ = B` one step down; the recursion
`X_{m+2} = A⁻¹ X_{m+1} A` then pushes the rotation one step further each time, because `A` itself
turns a spine `w₀, w₁, …` into the spine `⟨w₀,w₁⟩, …`, one shorter. -/

lemma X_succ_succ (n : ℕ) : X (n + 2) = mapA⁻¹ * X (n + 1) * mapA := by
  show (mapA ^ (n + 1))⁻¹ * mapB * mapA ^ (n + 1)
      = mapA⁻¹ * ((mapA ^ n)⁻¹ * mapB * mapA ^ n) * mapA
  rw [pow_succ]
  group

lemma represents_X : ∀ (m : ℕ) (ws : List TTree), ws.length = m → ∀ (l x y : TTree),
    Represents ⟨spine ws (TTree.node l (TTree.node x y)),
      spine ws (TTree.node (TTree.node l x) y), leafCount_spine_rot ws l x y⟩ (X m) := by
  intro m
  induction m with
  | zero =>
      intro ws hws l x y
      obtain rfl : ws = [] := List.length_eq_zero_iff.mp hws
      exact represents_rotA l x y
  | succ m ih =>
      intro ws hws l x y
      obtain ⟨w, ws', rfl⟩ : ∃ w ws', ws = w :: ws' := by
        cases ws with
        | nil => exact absurd hws (by simp)
        | cons w ws' => exact ⟨w, ws', rfl⟩
      have hws' : ws'.length = m := by simpa using hws
      cases m with
      | zero =>
          obtain rfl : ws' = [] := List.length_eq_zero_iff.mp hws'
          rw [X_one]
          exact represents_rotB w l x y
      | succ n =>
          obtain ⟨w1, ws'', rfl⟩ : ∃ w1 ws'', ws' = w1 :: ws'' := by
            cases ws' with
            | nil => exact absurd hws' (by simp)
            | cons w1 ws'' => exact ⟨w1, ws'', rfl⟩
          have hws'' : ws''.length = n := by simpa using hws'
          -- the three stages: `A`, then `X (n+1)` on a spine one shorter, then `A⁻¹`
          have hA1 := represents_rotA w w1 (spine ws'' (TTree.node l (TTree.node x y)))
          have hA2 := represents_rotA w w1 (spine ws'' (TTree.node (TTree.node l x) y))
          have hX := ih (TTree.node w w1 :: ws'') (by simpa using hws'') l x y
          have hA2' := represents_inv _ hA2
          have step1 := represents_mul _ _ hA1 hX
          have step2 := represents_mul _ _ step1 hA2'
          rw [X_succ_succ, mul_assoc]
          exact step2

end CannonFloydParry

namespace CannonFloydParry

/-! ### Exponents of a spine, and of a rotation -/

lemma leftRuns_ne_nil' (t : TTree) : t.leftRuns ≠ [] := by
  induction t with
  | leaf => simp [TTree.leftRuns]
  | node l r ihl ihr =>
      rw [TTree.leftRuns]
      cases hl : l.leftRuns with
      | nil => exact absurd hl ihl
      | cons a as => simp [TTree.incrHead]

lemma exponents_ne_nil (t : TTree) : t.exponents ≠ [] := by
  induction t with
  | leaf => simp [TTree.exponents]
  | node l r _ ihr =>
      rw [TTree.exponents]
      simpa using fun _ => ihr

lemma incrHead_append {as bs : List ℕ} (h : as ≠ []) :
    TTree.incrHead (as ++ bs) = TTree.incrHead as ++ bs := by
  cases as with
  | nil => exact absurd rfl h
  | cons a as => rfl

lemma sum_incrHead {as : List ℕ} (h : as ≠ []) :
    (TTree.incrHead as).sum = as.sum + 1 := by
  cases as with
  | nil => exact absurd rfl h
  | cons a as => simp [TTree.incrHead]; omega

/-- Rotating at the root increments the first exponent and leaves the rest alone. -/
lemma exponents_rot (l x y : TTree) :
    (TTree.node (TTree.node l x) y).exponents
      = TTree.incrHead (TTree.node l (TTree.node x y)).exponents := by
  have e1 : (TTree.node (TTree.node l x) y).exponents
      = (TTree.incrHead l.leftRuns ++ x.leftRuns) ++ y.exponents := by
    rw [TTree.exponents, TTree.leftRuns]
  have e2 : (TTree.node l (TTree.node x y)).exponents
      = l.leftRuns ++ (x.leftRuns ++ y.exponents) := by
    rw [TTree.exponents, TTree.exponents]
  rw [e1, e2, incrHead_append (leftRuns_ne_nil' l), List.append_assoc]

lemma exponents_spine_replicate : ∀ (m : ℕ) (T : TTree),
    (spine (List.replicate m TTree.leaf) T).exponents = List.replicate m 0 ++ T.exponents := by
  intro m
  induction m with
  | zero => intro T; simp [spine]
  | succ m ih =>
      intro T
      rw [List.replicate_succ, spine, TTree.exponents, ih T, List.replicate_succ]
      simp [TTree.leftRuns]

/-! ### Trees with all exponents zero are the right combs -/

lemma getD_memN {xs : List ℕ} {j : ℕ} (h : j < xs.length) : xs.getD j 0 ∈ xs := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

lemma leftRuns_getD_zero_node' (l r : TTree) : 0 < (TTree.node l r).leftRuns.getD 0 0 := by
  rw [TTree.leftRuns]
  cases hl : l.leftRuns with
  | nil => exact absurd hl (leftRuns_ne_nil' l)
  | cons a as =>
      rw [TTree.incrHead]
      simp

lemma comb_succ (n : ℕ) : TTree.comb (n + 1) = TTree.node TTree.leaf (TTree.comb n) := rfl

lemma leafCount_comb : ∀ n : ℕ, (TTree.comb n).leafCount = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [comb_succ, TTree.leafCount, ih]
      simp only [TTree.leafCount]
      omega

lemma eq_comb_of_sum_eq_zero : ∀ (R : TTree), R.exponents.sum = 0 →
    R = TTree.comb (R.leafCount - 1) := by
  intro R
  induction R with
  | leaf => intro _; rfl
  | node l r ihl ihr =>
      intro hsum
      rw [TTree.exponents, List.sum_append] at hsum
      have h1 : l.leftRuns.sum = 0 := by omega
      have h2 : r.exponents.sum = 0 := by omega
      have hl : l = TTree.leaf := by
        cases l with
        | leaf => rfl
        | node a b =>
            exfalso
            have hpos := leftRuns_getD_zero_node' a b
            have hmem : (TTree.node a b).leftRuns.getD 0 0 ∈ (TTree.node a b).leftRuns := by
              refine getD_memN ?_
              have := leftRuns_ne_nil' (TTree.node a b)
              exact List.length_pos_iff.mpr this
            have hle : (TTree.node a b).leftRuns.getD 0 0 ≤ (TTree.node a b).leftRuns.sum :=
              List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
            omega
      subst hl
      obtain ⟨k, hk⟩ : ∃ k, r.leafCount = k + 1 := ⟨r.leafCount - 1, by
        have := one_le_leafCount' r; omega⟩
      have hr : r = TTree.comb k := by
        have hrec := ihr h2
        rwa [hk, Nat.add_sub_cancel] at hrec
      have hlc : (TTree.node TTree.leaf r).leafCount - 1 = k + 1 := by
        rw [TTree.leafCount, TTree.leafCount, hk]
        omega
      rw [hlc, comb_succ, ← hr]

/-! ### A tree with a positive exponent is a spine over a rotatable node -/

lemma exists_spine_rot : ∀ (R : TTree), 0 < R.exponents.sum →
    ∃ (m : ℕ) (l x y : TTree),
      R = spine (List.replicate m TTree.leaf) (TTree.node (TTree.node l x) y) := by
  intro R
  induction R with
  | leaf => intro h; exfalso; simp [TTree.exponents] at h
  | node l r ihl ihr =>
      intro h
      cases l with
      | leaf =>
          have hr : 0 < r.exponents.sum := by
            rw [TTree.exponents, TTree.leftRuns, List.sum_append] at h
            simpa using h
          obtain ⟨m, a, b, c, hrm⟩ := ihr hr
          exact ⟨m + 1, a, b, c, by rw [List.replicate_succ, spine, hrm]⟩
      | node a b => exact ⟨0, a, b, r, by simp [spine]⟩

/-! ### Words with total exponent zero are trivial -/

lemma wordFrom_of_sum_eq_zero : ∀ (cs : List ℕ), cs.sum = 0 → ∀ i, wordFrom i cs = 1 := by
  intro cs
  induction cs with
  | nil => intro _ i; rfl
  | cons c cs ih =>
      intro hsum i
      rw [List.sum_cons] at hsum
      have hc : c = 0 := by omega
      have hcs : cs.sum = 0 := by omega
      rw [wordFrom, hc, pow_zero, one_mul, ih hcs (i + 1)]

/-! ### The identity, on a diagram whose two trees happen to coincide -/

lemma represents_id_of_eq {R C : TTree} (h : R.leafCount = C.leafCount) (hRC : R = C) :
    Represents ⟨R, C, h⟩ (1 : UI ≃o UI) := by
  refine ⟨one_mem F, ?_, ?_⟩
  · show AffineOnPieces (extend (1 : UI ≃o UI)) R.marks
    refine isChain_of_pairs _ ?_
    intro u _ v _
    exact ⟨1, 0, fun z _ => by rw [extend_one_apply]; ring⟩
  · show R.marks.map (extend (1 : UI ≃o UI)) = C.marks
    rw [coe_extend_one, List.map_id, hRC]

/-! ### The induction of the source's proof: peel one rotation at a time -/

lemma represents_word_inv : ∀ (N : ℕ) (R : TTree) (n : ℕ)
    (hn : R.leafCount = (TTree.comb n).leafCount), R.exponents.sum ≤ N →
    Represents ⟨R, TTree.comb n, hn⟩ (word R.exponents)⁻¹ := by
  intro N
  induction N with
  | zero =>
      intro R n hn hle
      have hsum : R.exponents.sum = 0 := by omega
      have hw : word R.exponents = 1 := wordFrom_of_sum_eq_zero _ hsum 0
      have hcomb : R = TTree.comb n := by
        have h := eq_comb_of_sum_eq_zero R hsum
        rw [leafCount_comb] at hn
        rw [h]
        congr 1
        omega
      rw [hw, inv_one]
      exact represents_id_of_eq hn hcomb
  | succ N ih =>
      intro R n hn hle
      rcases Nat.eq_zero_or_pos R.exponents.sum with hz | hp
      · have hw : word R.exponents = 1 := wordFrom_of_sum_eq_zero _ hz 0
        have hcomb : R = TTree.comb n := by
          have h := eq_comb_of_sum_eq_zero R hz
          rw [leafCount_comb] at hn
          rw [h]
          congr 1
          omega
        rw [hw, inv_one]
        exact represents_id_of_eq hn hcomb
      · obtain ⟨m, l, x, y, rfl⟩ := exists_spine_rot R hp
        -- the tree one rotation back
        set N₁ : TTree := TTree.node l (TTree.node x y) with hN₁
        set N₂ : TTree := TTree.node (TTree.node l x) y with hN₂
        set R₀ : TTree := spine (List.replicate m TTree.leaf) N₁ with hR₀
        have hlc : R₀.leafCount = (spine (List.replicate m TTree.leaf) N₂).leafCount :=
          leafCount_spine_rot _ l x y
        -- exponents of the two spines
        obtain ⟨a, as, hNa⟩ := List.exists_cons_of_ne_nil (exponents_ne_nil N₁)
        have hE₂ : N₂.exponents = TTree.incrHead N₁.exponents := exponents_rot l x y
        have hER : (spine (List.replicate m TTree.leaf) N₂).exponents
            = List.replicate m 0 ++ TTree.incrHead N₁.exponents := by
          rw [exponents_spine_replicate, hE₂]
        have hER₀ : R₀.exponents = List.replicate m 0 ++ N₁.exponents :=
          exponents_spine_replicate m N₁
        -- the sum drops by one
        have hsum : (spine (List.replicate m TTree.leaf) N₂).exponents.sum
            = R₀.exponents.sum + 1 := by
          rw [hER, hER₀, List.sum_append, List.sum_append,
            sum_incrHead (exponents_ne_nil N₁)]
          omega
        -- the word gains a factor `X m` on the left
        have hword : word (spine (List.replicate m TTree.leaf) N₂).exponents
            = X m * word R₀.exponents := by
          rw [hER, hER₀]
          show wordFrom 0 (List.replicate m 0 ++ TTree.incrHead N₁.exponents)
              = X m * wordFrom 0 (List.replicate m 0 ++ N₁.exponents)
          rw [wordFrom_replicate_zero, wordFrom_replicate_zero, Nat.zero_add, hNa,
            wordFrom_incrHead]
        -- the rotation itself, and its inverse
        have hX : Represents ⟨R₀, spine (List.replicate m TTree.leaf) N₂, hlc⟩ (X m) :=
          represents_X m (List.replicate m TTree.leaf) (by simp) l x y
        have hXinv := represents_inv _ hX
        -- the inductive hypothesis, applied one rotation back
        have hn₀ : R₀.leafCount = (TTree.comb n).leafCount := by rw [hlc]; exact hn
        have hle₀ : R₀.exponents.sum ≤ N := by omega
        have hIH := ih R₀ n hn₀ hle₀
        have hcomp := represents_mul _ _ hXinv hIH
        rw [hword, mul_inv_rev]
        exact hcomp

/-- **Theorem 2.5, first statement.** -/
lemma represents_word_exponents {d : TreeDiagram} {f : UI ≃o UI} (h : Represents d f) :
    f = word d.ran.exponents * (word d.dom.exponents)⁻¹ := by
  have hdom : d.dom.leafCount = (TTree.comb (d.dom.leafCount - 1)).leafCount := by
    rw [leafCount_comb]
    have := one_le_leafCount' d.dom
    omega
  have hran : d.ran.leafCount = (TTree.comb (d.dom.leafCount - 1)).leafCount := by
    rw [← d.leaves_eq]; exact hdom
  have hR := represents_word_inv d.dom.exponents.sum d.dom _ hdom le_rfl
  have hS := represents_word_inv d.ran.exponents.sum d.ran _ hran le_rfl
  have hS' := represents_inv _ hS
  rw [inv_inv] at hS'
  have hcomp := represents_mul _ _ hR hS'
  exact represents_unique h hcomp

end CannonFloydParry

namespace CannonFloydParry

lemma isDyadic_add {x y : ℝ} (hx : IsDyadic x) (hy : IsDyadic y) : IsDyadic (x + y) := by
  obtain ⟨m, k, rfl⟩ := hx
  obtain ⟨m', k', rfl⟩ := hy
  refine ⟨m * 2 ^ k' + m' * 2 ^ k, k + k', ?_⟩
  push_cast
  field_simp
  ring

lemma isDyadic_neg {x : ℝ} (hx : IsDyadic x) : IsDyadic (-x) := by
  obtain ⟨m, k, rfl⟩ := hx
  exact ⟨-m, k, by push_cast; ring⟩

lemma isDyadic_zpow_mul {n : ℤ} {x : ℝ} (hx : IsDyadic x) : IsDyadic (2 ^ n * x) := by
  obtain ⟨m, k, rfl⟩ := hx
  by_cases hn : 0 ≤ n
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine ⟨m * 2 ^ j, k, ?_⟩
    push_cast
    rw [zpow_natCast]
    ring
  · push_neg at hn
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -(j : ℤ) := ⟨(-n).toNat, by omega⟩
    refine ⟨m, k + j, ?_⟩
    rw [zpow_neg, zpow_natCast]
    push_cast
    field_simp
    ring

/-- Around any point outside a finite set there is a two-sided interval missing the set. -/
lemma exists_gap_around {B : Finset ℝ} {x : ℝ} (hx : x ∉ (B : Set ℝ)) :
    ∃ ε > 0, Set.Ioo (x - ε) (x + ε) ∩ (B : Set ℝ) = ∅ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp B.finite_toSet.isClosed.isOpen_compl x hx
  refine ⟨ε, hε, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Finset.mem_coe, Set.mem_empty_iff_false, iff_false,
    not_and]
  rintro ⟨hz1, hz2⟩ hzB
  exact hball (by rw [Real.ball_eq_Ioo]; exact ⟨hz1, hz2⟩) hzB


/-- **An element of the line model carries dyadic rationals to dyadic rationals.**

This is Cannon–Floyd–Parry's own argument, immediately following their definition: `f(0) = 0`,
so on the first piece `f x = 2 ^ n * x` with dyadic intercept `0`; since the right endpoint of a
piece is dyadic and its image is therefore dyadic, the next piece's intercept is dyadic too; and
so on inductively along the breakpoints.  Note that dyadic intercepts are *derived* here, not
assumed — the definition asks only that breakpoints be dyadic and slopes be powers of two. -/
theorem isDyadic_apply {f : ℝ ≃o ℝ} (hf : IsThompsonLine f) {x : ℝ} (hx : IsDyadic x) :
    IsDyadic (f x) := by
  obtain ⟨hlo, hhi, B, hBd, hB⟩ := hf
  -- adjoin `0`, so that every point of `[0, ∞)` has a breakpoint of the enlarged set below it
  set B' : Finset ℝ := insert 0 B with hB'def
  have hB'd : ∀ b ∈ B', IsDyadic b := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨0, 0, by norm_num⟩
    · exact hBd b hb
  have hzero : (0:ℝ) ∈ B' := Finset.mem_insert_self _ _
  -- induction along the breakpoints, on how many of them lie below the point
  have key : ∀ n : ℕ, ∀ y : ℝ, (B'.filter (fun b => b < y)).card = n → 0 ≤ y →
      IsDyadic y → IsDyadic (f y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hcard hy0 hyd
      rcases eq_or_lt_of_le hy0 with hy | hy
      · rw [← hy, hlo 0 le_rfl]; exact ⟨0, 0, by norm_num⟩
      · -- `p` is the last breakpoint strictly below `y`
        have hmem0 : (0:ℝ) ∈ B'.filter (fun b => b < y) := Finset.mem_filter.mpr ⟨hzero, hy⟩
        have hne : (B'.filter (fun b => b < y)).Nonempty := ⟨0, hmem0⟩
        set p := (B'.filter (fun b => b < y)).max' hne with hpdef
        have hpmem : p ∈ B'.filter (fun b => b < y) := Finset.max'_mem _ _
        have hpB' : p ∈ B' := (Finset.mem_filter.mp hpmem).1
        have hpy : p < y := by
          have := (Finset.mem_filter.mp hpmem).2
          simpa using this
        have hp0 : 0 ≤ p := Finset.le_max' _ 0 hmem0
        -- nothing of `B` lies strictly between `p` and `y`
        have hgap : Set.Ioo p y ∩ (B : Set ℝ) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro b ⟨⟨hb1, hb2⟩, hbB⟩
          have hbf : b ∈ B'.filter (fun b => b < y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hbB, by simpa using hb2⟩
          exact absurd (Finset.le_max' _ b hbf) (not_le.mpr hb1)
        obtain ⟨m, c, haff⟩ := hB p y hpy hgap
        -- the induction hypothesis applies at `p`, which has strictly fewer breakpoints below it
        have hsub : B'.filter (fun b => b < p) ⊆ B'.filter (fun b => b < y) := by
          intro b hb
          obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hb1, lt_trans hb2 hpy⟩
        have hssub : B'.filter (fun b => b < p) ⊂ B'.filter (fun b => b < y) :=
          (Finset.ssubset_iff_of_subset hsub).mpr ⟨p, hpmem, by simp⟩
        have hlt : (B'.filter (fun b => b < p)).card < n := by
          rw [← hcard]; exact Finset.card_lt_card hssub
        have hfp : IsDyadic (f p) := ih _ hlt p rfl hp0 (hB'd p hpB')
        -- hence the intercept of this piece is dyadic
        have hcp : f p = 2 ^ m * p + c := haff p ⟨le_rfl, le_of_lt hpy⟩
        have hcd : IsDyadic c := by
          have hc : c = f p + -(2 ^ m * p) := by linarith
          rw [hc]
          exact isDyadic_add hfp (isDyadic_neg (isDyadic_zpow_mul (hB'd p hpB')))
        rw [haff y ⟨le_of_lt hpy, le_rfl⟩]
        exact isDyadic_add (isDyadic_zpow_mul hyd) hcd
  rcases le_or_gt 0 x with hx0 | hx0
  · exact key _ x rfl hx0 hx
  · rw [hlo x (le_of_lt hx0)]; exact hx

theorem isThompsonLine_one : IsThompsonLine (1 : ℝ ≃o ℝ) := by
  refine ⟨fun x _ => rfl, fun x _ => rfl, ∅, by simp, fun x y _ _ => ?_⟩
  exact ⟨0, 0, fun z _ => by norm_num⟩

theorem isThompsonLine_inv {f : ℝ ≃o ℝ} (hf : IsThompsonLine f) : IsThompsonLine f⁻¹ := by
  obtain ⟨h0, h1, B, hBd, hB⟩ := hf
  have hinv : ∀ x : ℝ, (f⁻¹ : ℝ ≃o ℝ) x = f.symm x := fun _ => rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, B.image f, ?_, fun x y hxy hgap => ?_⟩
  · rw [hinv, f.symm_apply_eq]; exact (h0 x hx).symm
  · rw [hinv, f.symm_apply_eq]; exact (h1 x hx).symm
  · intro b hb
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact isDyadic_apply ⟨h0, h1, B, hBd, hB⟩ (hBd b' hb')
  · have hlt : f.symm x < f.symm y := by simpa using hxy
    have hgap' : Set.Ioo (f.symm x) (f.symm y) ∩ (B : Set ℝ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro b ⟨⟨hb1, hb2⟩, hbB⟩
      have h1' : x < f b := by simpa using (OrderIso.lt_iff_lt f).mpr hb1
      have h2' : f b < y := by simpa using (OrderIso.lt_iff_lt f).mpr hb2
      rw [Set.eq_empty_iff_forall_notMem] at hgap
      exact hgap (f b) ⟨⟨h1', h2'⟩, by exact_mod_cast Finset.mem_image_of_mem f hbB⟩
    obtain ⟨n, c, haff⟩ := hB _ _ hlt hgap'
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    refine ⟨-n, -(2 ^ (-n) * c), fun w hw => ?_⟩
    have hmem : f.symm w ∈ Set.Icc (f.symm x) (f.symm y) :=
      ⟨(OrderIso.le_iff_le f.symm).mpr hw.1, (OrderIso.le_iff_le f.symm).mpr hw.2⟩
    have hkey : w = 2 ^ n * f.symm w + c := by
      have := haff _ hmem
      rwa [f.apply_symm_apply] at this
    rw [hinv, zpow_neg]
    field_simp
    linarith [hkey]

theorem isThompsonLine_mul {f g : ℝ ≃o ℝ} (hf : IsThompsonLine f) (hg : IsThompsonLine g) :
    IsThompsonLine (f * g) := by
  have hginv := isThompsonLine_inv hg
  obtain ⟨hf0, hf1, Bf, hBfd, hBf⟩ := hf
  obtain ⟨hg0, hg1, Bg, hBgd, hBg⟩ := hg
  have hmul : ∀ x : ℝ, (f * g : ℝ ≃o ℝ) x = f (g x) := fun _ => rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, Bg ∪ Bf.image (fun b => g.symm b), ?_,
    fun x y hxy hgap => ?_⟩
  · rw [hmul, hg0 x hx, hf0 x hx]
  · rw [hmul, hg1 x hx, hf1 x hx]
  · intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · exact hBgd b h
    · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp h
      exact isDyadic_apply hginv (hBfd b' hb')
  · rw [Set.eq_empty_iff_forall_notMem] at hgap
    have hgapg : Set.Ioo x y ∩ (Bg : Set ℝ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro b ⟨hb1, hb2⟩
      exact hgap b ⟨hb1, by simp [Finset.mem_union, hb2]⟩
    obtain ⟨m, d, haffg⟩ := hBg _ _ hxy hgapg
    have hgxy : g x < g y := by simpa using hxy
    have hgapf : Set.Ioo (g x) (g y) ∩ (Bf : Set ℝ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro b ⟨⟨hb1, hb2⟩, hbB⟩
      have h1' : x < g.symm b := by simpa using (OrderIso.lt_iff_lt g.symm).mpr hb1
      have h2' : g.symm b < y := by simpa using (OrderIso.lt_iff_lt g.symm).mpr hb2
      refine hgap (g.symm b) ⟨⟨h1', h2'⟩, ?_⟩
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact Or.inr (Finset.mem_image_of_mem _ hbB)
    obtain ⟨n, e, hafff⟩ := hBf _ _ hgxy hgapf
    refine ⟨n + m, 2 ^ n * d + e, fun z hz => ?_⟩
    have hgz : g z ∈ Set.Icc (g x) (g y) :=
      ⟨(OrderIso.le_iff_le g).mpr hz.1, (OrderIso.le_iff_le g).mpr hz.2⟩
    rw [hmul, hafff _ hgz, haffg z hz, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    ring

/-- An order isomorphism of `[0,1]` fixes the left endpoint. -/
lemma coe_apply_zero (f : UI ≃o UI) : (f ⟨0, zero_mem_UI⟩ : ℝ) = 0 := by
  set b : UI := ⟨0, zero_mem_UI⟩ with hb
  have hge : (0:ℝ) ≤ (f b : ℝ) := (f b).2.1
  have hle : (f b : ℝ) ≤ 0 := by
    have h1 : b ≤ f.symm b := by
      show (0:ℝ) ≤ ((f.symm b : UI) : ℝ)
      exact (f.symm b).2.1
    have h2 := (OrderIso.le_iff_le f).mpr h1
    rw [f.apply_symm_apply] at h2
    exact h2
  linarith

/-- An order isomorphism of `[0,1]` fixes the right endpoint. -/
lemma coe_apply_one (f : UI ≃o UI) : (f ⟨1, one_mem_UI⟩ : ℝ) = 1 := by
  set t : UI := ⟨1, one_mem_UI⟩ with ht
  have hle : (f t : ℝ) ≤ 1 := (f t).2.2
  have hge : (1:ℝ) ≤ (f t : ℝ) := by
    have h1 : f.symm t ≤ t := by
      show ((f.symm t : UI) : ℝ) ≤ (1:ℝ)
      exact (f.symm t).2.2
    have h2 := (OrderIso.le_iff_le f).mpr h1
    rw [f.apply_symm_apply] at h2
    exact h2
  linarith

lemma extend_eq_self_of_le_zero (f : UI ≃o UI) {x : ℝ} (hx : x ≤ 0) : extend f x = x := by
  rcases lt_or_eq_of_le hx with h | h
  · exact extendFun_of_notMem f (fun hm => absurd hm.1 (not_le.mpr h))
  · subst h
    rw [extend_apply, extendFun_of_mem f zero_mem_UI, coe_apply_zero f]

lemma extend_eq_self_of_one_le (f : UI ≃o UI) {x : ℝ} (hx : 1 ≤ x) : extend f x = x := by
  rcases lt_or_eq_of_le hx with h | h
  · exact extendFun_of_notMem f (fun hm => absurd hm.2 (not_le.mpr h))
  · subst h
    rw [extend_apply, extendFun_of_mem f one_mem_UI, coe_apply_one f]

lemma extend_coe (f : UI ≃o UI) (z : UI) : extend f (z : ℝ) = (f z : ℝ) := by
  rw [extend_apply, extendFun_of_mem f z.2]

/-- The two models agree on membership: `f` satisfies the textbook condition on `[0,1]` exactly
when its extension by the identity satisfies the line condition.  This is a statement about the
two predicates; that the groups they cut out are isomorphic is `F_mulEquiv_Fline`. -/
theorem isThompsonLine_extend_iff (f : UI ≃o UI) : IsThompsonLine (extend f) ↔ IsThompson f := by
  constructor
  · rintro ⟨-, -, B, hBd, hB⟩
    refine ⟨B, hBd, fun x y hxy hgap => ?_⟩
    obtain ⟨n, c, haff⟩ := hB (x:ℝ) (y:ℝ) hxy hgap
    refine ⟨n, c, fun z hz => ?_⟩
    rw [← extend_coe f z]
    exact haff (z:ℝ) hz
  · rintro ⟨B, hBd, hB⟩
    refine ⟨fun x hx => extend_eq_self_of_le_zero f hx,
      fun x hx => extend_eq_self_of_one_le f hx,
      insert 0 (insert 1 B), ?_, fun x y hxy hgap => ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨0, 0, by norm_num⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨1, 0, by norm_num⟩
      · exact hBd b hb
    · rw [Set.eq_empty_iff_forall_notMem] at hgap
      have h0 : (0:ℝ) ∉ Set.Ioo x y := fun h => hgap 0 ⟨h, by simp⟩
      have h1 : (1:ℝ) ∉ Set.Ioo x y := fun h => hgap 1 ⟨h, by simp⟩
      simp only [Set.mem_Ioo, not_and, not_lt] at h0 h1
      by_cases hx0 : (0:ℝ) ≤ x <;> by_cases hy1 : y ≤ (1:ℝ)
      · -- the interval sits inside `[0,1]`: use the hypothesis on `f`
        have hxm : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx0, le_trans (le_of_lt hxy) hy1⟩
        have hym : y ∈ Set.Icc (0:ℝ) 1 := ⟨le_trans hx0 (le_of_lt hxy), hy1⟩
        have hgap' : Set.Ioo (x:ℝ) (y:ℝ) ∩ (B : Set ℝ) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro b hb
          exact hgap b ⟨hb.1, by simp [hb.2]⟩
        obtain ⟨n, c, haff⟩ :=
          hB ⟨x, hxm⟩ ⟨y, hym⟩ hxy hgap'
        refine ⟨n, c, fun z hz => ?_⟩
        have hzm : z ∈ Set.Icc (0:ℝ) 1 := ⟨le_trans hx0 hz.1, le_trans hz.2 hy1⟩
        rw [show z = ((⟨z, hzm⟩ : UI) : ℝ) from rfl, extend_coe f]
        exact haff ⟨z, hzm⟩ hz
      · -- `y > 1`, so `x ≥ 1` and the whole interval is fixed
        have hx1 : (1:ℝ) ≤ x := not_lt.mp (fun hc => absurd (h1 hc) hy1)
        exact ⟨0, 0, fun z hz => by
          rw [extend_eq_self_of_one_le f (le_trans hx1 hz.1)]; norm_num⟩
      · -- `x < 0`, so `y ≤ 0` and the whole interval is fixed
        have hy0 : y ≤ (0:ℝ) := h0 (lt_of_not_ge hx0)
        exact ⟨0, 0, fun z hz => by
          rw [extend_eq_self_of_le_zero f (le_trans hz.2 hy0)]; norm_num⟩
      · exact absurd (h0 (lt_of_not_ge hx0)) (not_le.mpr (lt_trans one_pos (lt_of_not_ge hy1)))

@[simp] lemma extend_one : extend (1 : UI ≃o UI) = 1 := by
  ext x
  by_cases h : x ∈ Set.Icc (0:ℝ) 1
  · rw [extend_apply, extendFun_of_mem _ h]; rfl
  · rw [extend_apply, extendFun_of_notMem _ h]; rfl

lemma extend_mul (f g : UI ≃o UI) : extend (f * g) = extend f * extend g := by
  ext x
  show extend (f * g) x = extend f (extend g x)
  by_cases h : x ∈ Set.Icc (0:ℝ) 1
  · rw [extend_apply, extend_apply, extend_apply, extendFun_of_mem _ h,
      extendFun_of_mem g h, extendFun_of_mem f (g ⟨x, h⟩).2]
    rfl
  · rw [extend_apply, extend_apply, extend_apply, extendFun_of_notMem _ h,
      extendFun_of_notMem g h, extendFun_of_notMem f h]

/-- Extension by the identity, as a group homomorphism. -/
noncomputable def extendHom : (UI ≃o UI) →* (ℝ ≃o ℝ) where
  toFun := extend
  map_one' := extend_one
  map_mul' := extend_mul

lemma extend_injective : Function.Injective extend := by
  intro f g h
  ext z
  have hz : extend f (z : ℝ) = extend g (z : ℝ) := congrArg (fun L : ℝ ≃o ℝ => L (z : ℝ)) h
  rw [extend_coe, extend_coe] at hz
  exact hz

lemma extend_restrict (L : ℝ ≃o ℝ) (hlo : ∀ x ≤ (0:ℝ), L x = x)
    (hhi : ∀ x, (1:ℝ) ≤ x → L x = x) : extend (restrict L hlo hhi) = L := by
  ext x
  by_cases h : x ∈ Set.Icc (0:ℝ) 1
  · rw [extend_apply, extendFun_of_mem _ h]; rfl
  · rw [extend_apply, extendFun_of_notMem _ h]
    rcases not_and_or.mp h with hc | hc
    · exact (hlo x (le_of_lt (lt_of_not_ge hc))).symm
    · exact (hhi x (le_of_lt (lt_of_not_ge hc))).symm





/-- `A` lies in the line model of `F`. -/
theorem isThompsonLine_lineA : IsThompsonLine lineA := by
  refine ⟨fun x hx => aFun_of_le_zero hx, fun x hx => aFun_of_one_le hx,
    {0, 1/2, 3/4, 1}, ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num⟩
    · exact ⟨1, 1, by norm_num⟩
    · exact ⟨3, 2, by norm_num⟩
    · exact ⟨1, 0, by norm_num⟩
  · intro x y hxy hgap
    rw [Set.eq_empty_iff_forall_notMem] at hgap
    have hb : ∀ b : ℝ, b ∈ ({0, 1/2, 3/4, 1} : Finset ℝ) → b ≤ x ∨ y ≤ b := by
      intro b hbm
      by_contra hc
      push_neg at hc
      exact hgap b ⟨⟨hc.1, hc.2⟩, by exact_mod_cast hbm⟩
    have h0 := hb 0 (by simp)
    have h1 := hb (1/2) (by simp)
    have h2 := hb (3/4) (by simp)
    have h3 := hb 1 (by simp)
    rcases h0 with h0 | h0
    · rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · rcases h3 with h3 | h3
          · refine ⟨0, 0, fun z hz => ?_⟩
            rw [lineA_apply, aFun_of_one_le (by linarith [hz.1])]; norm_num
          · refine ⟨1, -1, fun z hz => ?_⟩
            rw [lineA_apply, aFun_of_mem3 (by linarith [hz.1]) (by linarith [hz.2]), zpow_one]
            ring
        · refine ⟨0, -(1/4), fun z hz => ?_⟩
          rw [lineA_apply, aFun_of_mem2 (by linarith [hz.1]) (by linarith [hz.2]), zpow_zero]
          ring
      · refine ⟨-1, 0, fun z hz => ?_⟩
        rw [lineA_apply, aFun_of_mem1 (by linarith [hz.1]) (by linarith [hz.2]),
          zpow_neg, zpow_one]
        ring
    · refine ⟨0, 0, fun z hz => ?_⟩
      rw [lineA_apply, aFun_of_le_zero (by linarith [hz.2])]; norm_num

/-- The group `F` is exactly the set of Thompson maps (the section 1 statement that `F` is a
subgroup, reproved inline). -/
lemma mem_F_iff_isThompson' {f : UI ≃o UI} : f ∈ F ↔ IsThompson f := by
  refine ⟨fun hf => ?_, mem_F_of_isThompson⟩
  induction hf using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact (isThompsonLine_extend_iff 1).mp (by rw [extend_one]; exact isThompsonLine_one)
  | mul x y _ _ hx hy =>
      refine (isThompsonLine_extend_iff _).mp ?_
      rw [extend_mul]
      exact isThompsonLine_mul ((isThompsonLine_extend_iff x).mpr hx)
        ((isThompsonLine_extend_iff y).mpr hy)
  | inv x _ hx =>
      refine (isThompsonLine_extend_iff _).mp ?_
      rw [show extend x⁻¹ = (extend x)⁻¹ from map_inv extendHom x]
      exact isThompsonLine_inv ((isThompsonLine_extend_iff x).mpr hx)

end CannonFloydParry

namespace CannonFloydParry

/-- The midpoint of the standard dyadic interval `[c/2^k, (c+1)/2^k]`, written so that it is
visibly a dyadic rational of level `k+1`. -/
noncomputable def md (c k : ℕ) : ℝ := (2 * (c : ℝ) + 1) / 2 ^ (k + 1)

lemma md_eq (c k : ℕ) :
    md c k = ((c : ℝ) / 2 ^ k + ((c : ℝ) + 1) / 2 ^ k) / 2 := by
  have h : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [md]
  field_simp
  ring

lemma lt_md (c k : ℕ) : (c : ℝ) / 2 ^ k < md c k := by
  have h : (0 : ℝ) < 2 ^ k := by positivity
  have e : ((c : ℝ) + 1) / 2 ^ k - (c : ℝ) / 2 ^ k = 1 / 2 ^ k := by field_simp; ring
  have hp : (0 : ℝ) < 1 / 2 ^ k := by positivity
  rw [md_eq]
  linarith

lemma md_lt (c k : ℕ) : md c k < ((c : ℝ) + 1) / 2 ^ k := by
  have h : (0 : ℝ) < 2 ^ k := by positivity
  have e : ((c : ℝ) + 1) / 2 ^ k - (c : ℝ) / 2 ^ k = 1 / 2 ^ k := by field_simp; ring
  have hp : (0 : ℝ) < 1 / 2 ^ k := by positivity
  rw [md_eq]
  linarith

/-- A standard dyadic interval is a genuine interval: its left endpoint is below its right one. -/
lemma sdi_lt {x y : ℝ} (h : IsStandardDyadicInterval x y) : x < y := by
  obtain ⟨a, n, -, rfl, rfl⟩ := h
  have hp : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have e : ((a : ℝ) + 1) / 2 ^ n - (a : ℝ) / 2 ^ n = 1 / 2 ^ n := by field_simp; ring
  linarith

/-- **No straddling.** A standard dyadic interval sitting inside `[c/2^k, (c+1)/2^k]` cannot
contain the midpoint `md c k` in its interior unless it *is* `[c/2^k, (c+1)/2^k]`. -/
lemma no_straddle {x y : ℝ} (h : IsStandardDyadicInterval x y) {c k : ℕ}
    (hlo : (c : ℝ) / 2 ^ k ≤ x) (hhi : y ≤ ((c : ℝ) + 1) / 2 ^ k)
    (h1 : x < md c k) (h2 : md c k < y) :
    x = (c : ℝ) / 2 ^ k ∧ y = ((c : ℝ) + 1) / 2 ^ k := by
  obtain ⟨a, n, han, rfl, rfl⟩ := h
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  -- the interval is no longer than the ambient one, so `k ≤ n`
  have hd : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ k := by
    have e1 : ((a : ℝ) + 1) / 2 ^ n - (a : ℝ) / 2 ^ n = 1 / 2 ^ n := by field_simp; ring
    have e2 : ((c : ℝ) + 1) / 2 ^ k - (c : ℝ) / 2 ^ k = 1 / 2 ^ k := by field_simp; ring
    linarith
  have hkn : k ≤ n := by
    rcases Nat.lt_or_ge n k with hcon | hle
    · exfalso
      have hnat : (2 : ℕ) ^ n < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hcon
      have hlt : (2 : ℝ) ^ n < 2 ^ k := by exact_mod_cast hnat
      have : (1 : ℝ) / 2 ^ k < 1 / 2 ^ n := one_div_lt_one_div_of_lt h2n hlt
      linarith
    · exact hle
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · -- same level: the numerators must agree
    have hca : (c : ℝ) ≤ (a : ℝ) := by
      have := (div_le_div_iff_of_pos_right h2k).mp hlo
      exact this
    have hac : (a : ℝ) + 1 ≤ (c : ℝ) + 1 := (div_le_div_iff_of_pos_right h2k).mp hhi
    have : (a : ℝ) = (c : ℝ) := le_antisymm (by linarith) hca
    rw [this]
    exact ⟨rfl, rfl⟩
  · -- strictly deeper level: the midpoint is itself a multiple of `1/2^n`, so it cannot lie
    -- strictly between two consecutive multiples
    exfalso
    obtain ⟨d, hd'⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
    set M : ℕ := (2 * c + 1) * 2 ^ d with hM
    have hmd : md c k = (M : ℝ) / 2 ^ n := by
      have hk : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have hdd : (2 : ℝ) ^ d ≠ 0 := by positivity
      have hsplit : (2 : ℝ) ^ n = 2 ^ (k + 1) * 2 ^ d := by rw [hd', pow_add]
      rw [md, hM, hsplit]
      push_cast
      field_simp
    rw [hmd] at h1 h2
    have hlt1 : (a : ℝ) < (M : ℝ) := (div_lt_div_iff_of_pos_right h2n).mp h1
    have hlt2 : (M : ℝ) < (a : ℝ) + 1 := (div_lt_div_iff_of_pos_right h2n).mp h2
    have n1 : a < M := by exact_mod_cast hlt1
    have n2 : M < a + 1 := by
      have : (M : ℝ) < ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- In a chain of standard dyadic intervals with at least two entries, the head is strictly
below the last entry. -/
lemma chain_lt_getLast : ∀ (l : List ℝ) (x v : ℝ),
    List.IsChain IsStandardDyadicInterval (x :: l) → (x :: l).getLast? = some v → l ≠ [] →
    x < v := by
  intro l
  induction l with
  | nil => intro x v _ _ h; exact absurd rfl h
  | cons y t ih =>
      intro x v hch hlast _
      have hxy : IsStandardDyadicInterval x y :=
        (List.isChain_cons.mp hch).1 y (by simp)
      have hch' : List.IsChain IsStandardDyadicInterval (y :: t) := (List.isChain_cons.mp hch).2
      have hlast' : (y :: t).getLast? = some v := by
        rw [List.getLast?_cons_cons] at hlast; exact hlast
      rcases eq_or_ne t [] with rfl | ht
      · have : v = y := by simpa using hlast'.symm
        subst this; exact sdi_lt hxy
      · exact lt_trans (sdi_lt hxy) (ih y v hch' hlast' ht)

/-- **The midpoint is a mark.** A chain of standard dyadic intervals running from `c/2^k` up to
`(c+1)/2^k` must contain the midpoint, unless it is the two-element chain consisting of the
ambient interval itself. -/
lemma md_mem (c k : ℕ) : ∀ (xs : List ℝ), List.IsChain IsStandardDyadicInterval xs →
    ∀ u, xs.head? = some u → (c : ℝ) / 2 ^ k ≤ u →
    xs.getLast? = some (((c : ℝ) + 1) / 2 ^ k) → u < md c k →
    md c k ∈ xs ∨ (u = (c : ℝ) / 2 ^ k ∧ xs.length = 2) := by
  intro xs
  induction xs with
  | nil => intro _ u hh; simp at hh
  | cons x rest ih =>
      intro hch u hh hlo hlast hu
      have hux : u = x := by simpa using hh.symm
      subst hux
      cases rest with
      | nil =>
          exfalso
          have : u = ((c : ℝ) + 1) / 2 ^ k := by simpa using hlast
          have := md_lt c k
          linarith
      | cons y t =>
          have hxy : IsStandardDyadicInterval u y :=
            (List.isChain_cons.mp hch).1 y (by simp)
          have hch' : List.IsChain IsStandardDyadicInterval (y :: t) := (List.isChain_cons.mp hch).2
          have hlast' : (y :: t).getLast? = some (((c : ℝ) + 1) / 2 ^ k) := by
            rw [List.getLast?_cons_cons] at hlast; exact hlast
          have hy_le : y ≤ ((c : ℝ) + 1) / 2 ^ k := by
            rcases eq_or_ne t [] with rfl | ht
            · have : y = ((c : ℝ) + 1) / 2 ^ k := by simpa using hlast'
              exact le_of_eq this
            · exact le_of_lt (chain_lt_getLast t y _ hch' hlast' ht)
          rcases lt_trichotomy (md c k) y with hmy | hmy | hmy
          · -- straddle: forced to be the whole interval, hence a two-element chain
            obtain ⟨hx, hy⟩ := no_straddle hxy hlo hy_le hu hmy
            refine Or.inr ⟨hx, ?_⟩
            have ht : t = [] := by
              by_contra ht
              have := chain_lt_getLast t y _ hch' hlast' ht
              rw [hy] at this
              exact absurd this (lt_irrefl _)
            subst ht
            simp
          · exact Or.inl (by simp [hmy])
          · have hlo' : (c : ℝ) / 2 ^ k ≤ y := le_of_lt (lt_of_le_of_lt hlo (sdi_lt hxy))
            rcases ih hch' y (by simp) hlo' hlast' hmy with hmem | ⟨hyc, -⟩
            · exact Or.inl (by simp [hmem])
            · exfalso
              have := sdi_lt hxy
              rw [hyc] at this
              linarith

/-- **Existence.** Every chain of standard dyadic intervals from `c/2^k` to `(c+1)/2^k` is the
mark list of a tree placed on that interval. Strong induction on the length: the chain is split
at the midpoint, and each half is a chain one level deeper. -/
lemma exists_tree : ∀ (N : ℕ) (xs : List ℝ), xs.length ≤ N →
    List.IsChain IsStandardDyadicInterval xs →
    ∀ c k : ℕ, c + 1 ≤ 2 ^ k →
    xs.head? = some ((c : ℝ) / 2 ^ k) → xs.getLast? = some (((c : ℝ) + 1) / 2 ^ k) →
    ∃ t : TTree, xs = (c : ℝ) / 2 ^ k ::
      (t.marksAux ((c : ℝ) / 2 ^ k) (((c : ℝ) + 1) / 2 ^ k) ++ [((c : ℝ) + 1) / 2 ^ k]) := by
  intro N
  induction N with
  | zero =>
      intro xs hlen _ c k _ hh _
      exfalso
      have : xs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst this
      simp at hh
  | succ N ih =>
      intro xs hlen hch c k hc hh hlast
      -- the two halves live at level `k+1`
      have hpow : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hlow : ((2 * c : ℕ) : ℝ) / 2 ^ (k + 1) = (c : ℝ) / 2 ^ k := by
        have h : (2 : ℝ) ^ k ≠ 0 := by positivity
        push_cast; field_simp; ring
      have hmidL : (((2 * c : ℕ) : ℝ) + 1) / 2 ^ (k + 1) = md c k := by
        rw [md]; push_cast; ring
      have hmidR : ((2 * c + 1 : ℕ) : ℝ) / 2 ^ (k + 1) = md c k := by
        rw [md]; push_cast; ring
      have htop : (((2 * c + 1 : ℕ) : ℝ) + 1) / 2 ^ (k + 1) = ((c : ℝ) + 1) / 2 ^ k := by
        have h : (2 : ℝ) ^ k ≠ 0 := by positivity
        push_cast; field_simp; ring
      -- length two is the leaf case
      rcases eq_or_ne xs.length 2 with hlen2 | hlen2
      · match xs, hlen2 with
        | [p, q], _ =>
            refine ⟨TTree.leaf, ?_⟩
            have hp : p = (c : ℝ) / 2 ^ k := by simpa using hh
            have hq : q = ((c : ℝ) + 1) / 2 ^ k := by simpa using hlast
            subst hp; subst hq
            simp [TTree.marksAux]
      · -- otherwise the midpoint is one of the marks
        have hmem : md c k ∈ xs := by
          rcases md_mem c k xs hch _ hh le_rfl hlast (lt_md c k) with h | ⟨-, h2⟩
          · exact h
          · exact absurd h2 hlen2
        obtain ⟨xs₁, xs₂, rfl⟩ := List.append_of_mem hmem
        have hne1 : xs₁ ≠ [] := by
          intro h; subst h
          simp at hh
          have := lt_md c k
          rw [← hh] at this
          exact absurd this (lt_irrefl _)
        have hne2 : xs₂ ≠ [] := by
          intro h; subst h
          rw [List.getLast?_append_of_ne_nil _ (by simp)] at hlast
          simp at hlast
          have := md_lt c k
          rw [hlast] at this
          exact absurd this (lt_irrefl _)
        -- the two halves, as lists
        have hsplit : xs₁ ++ md c k :: xs₂ = (xs₁ ++ [md c k]) ++ xs₂ := by simp
        have hchL : List.IsChain IsStandardDyadicInterval (xs₁ ++ [md c k]) := by
          exact (hsplit ▸ hch).left_of_append
        have hchR : List.IsChain IsStandardDyadicInterval (md c k :: xs₂) :=
          hch.right_of_append
        -- heads and last entries of the two halves
        have hhL : (xs₁ ++ [md c k]).head? = some (((2 * c : ℕ) : ℝ) / 2 ^ (k + 1)) := by
          rw [hlow]
          rw [List.head?_append_of_ne_nil _ hne1]
          rw [List.head?_append_of_ne_nil _ hne1] at hh
          exact hh
        have hlastL : (xs₁ ++ [md c k]).getLast? = some ((((2 * c : ℕ) : ℝ) + 1) / 2 ^ (k + 1)) := by
          rw [hmidL, List.getLast?_append_of_ne_nil _ (by simp)]
          simp
        have hhR : (md c k :: xs₂).head? = some (((2 * c + 1 : ℕ) : ℝ) / 2 ^ (k + 1)) := by
          rw [hmidR]; simp
        have hlastR :
            (md c k :: xs₂).getLast? = some ((((2 * c + 1 : ℕ) : ℝ) + 1) / 2 ^ (k + 1)) := by
          rw [htop]
          rw [List.getLast?_cons_of_ne_nil hne2]
          rw [hsplit, List.getLast?_append_of_ne_nil _ hne2] at hlast
          exact hlast
        -- lengths shrink
        have hl1 : 1 ≤ xs₁.length := List.length_pos_iff.mpr hne1
        have hl2 : 1 ≤ xs₂.length := List.length_pos_iff.mpr hne2
        have hlenAll : xs₁.length + 1 + xs₂.length ≤ N + 1 := by
          simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen
        have hlenL : (xs₁ ++ [md c k]).length ≤ N := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have hlenR : (md c k :: xs₂).length ≤ N := by
          simp only [List.length_cons]
          omega
        obtain ⟨l, hlEq⟩ := ih _ hlenL hchL (2 * c) (k + 1) (by omega) hhL hlastL
        obtain ⟨r, hrEq⟩ := ih _ hlenR hchR (2 * c + 1) (k + 1) (by omega) hhR hlastR
        rw [hlow, hmidL] at hlEq
        rw [hmidR, htop] at hrEq
        -- read the two halves off and reassemble
        have hxs1 : xs₁ = (c : ℝ) / 2 ^ k :: l.marksAux ((c : ℝ) / 2 ^ k) (md c k) := by
          have : xs₁ ++ [md c k] =
              ((c : ℝ) / 2 ^ k :: l.marksAux ((c : ℝ) / 2 ^ k) (md c k)) ++ [md c k] := by
            rw [hlEq]; simp
          exact List.append_cancel_right this
        have hxs2 : xs₂ = r.marksAux (md c k) (((c : ℝ) + 1) / 2 ^ k) ++ [((c : ℝ) + 1) / 2 ^ k] := by
          have := hrEq
          simpa using this
        refine ⟨TTree.node l r, ?_⟩
        rw [hxs1, hxs2, TTree.marksAux, ← md_eq]
        simp [List.append_assoc]

/-- **Uniqueness.** The mark list of a tree on a nondegenerate interval determines the tree. -/
lemma marksAux_inj : ∀ (t t' : TTree) (a b : ℝ), a < b →
    t.marksAux a b = t'.marksAux a b → t = t' := by
  intro t
  induction t with
  | leaf =>
      intro t' a b hab h
      cases t' with
      | leaf => rfl
      | node l r => exfalso; rw [TTree.marksAux, TTree.marksAux] at h; simp at h
  | node l r ihl ihr =>
      intro t' a b hab h
      cases t' with
      | leaf => exfalso; rw [TTree.marksAux, TTree.marksAux] at h; simp at h
      | node l' r' =>
          have hm1 : a < (a + b) / 2 := by linarith
          have hm2 : (a + b) / 2 < b := by linarith
          rw [TTree.marksAux, TTree.marksAux] at h
          set m : ℝ := (a + b) / 2 with hmdef
          -- keep only the entries below the midpoint: that is exactly the left subtree's list
          have hfl : ∀ u : TTree,
              (u.marksAux a m).filter (fun x => decide (x < m)) = u.marksAux a m := by
            intro u
            refine List.filter_eq_self.mpr ?_
            intro x hx
            simpa using (marksAux_mem_Ioo u a m hm1 x hx).2
          have hfr : ∀ u : TTree,
              (m :: u.marksAux m b).filter (fun x => decide (x < m)) = [] := by
            intro u
            refine List.filter_eq_nil_iff.mpr ?_
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · simp
            · have := (marksAux_mem_Ioo u m b hm2 x hx).1
              simp only [decide_eq_true_eq]
              linarith
          have hfilt := congrArg (fun z : List ℝ => z.filter (fun x => decide (x < m))) h
          simp only [List.filter_append, hfl, hfr, List.append_nil] at hfilt
          have hll : l = l' := ihl l' a m hm1 hfilt
          subst hll
          have htail : m :: r.marksAux m b = m :: r'.marksAux m b :=
            List.append_cancel_left h
          have : r.marksAux m b = r'.marksAux m b := by
            simpa using htail
          rw [ihr r' m b hm2 this]

lemma marks_inj {t t' : TTree} (h : t.marks = t'.marks) : t = t' := by
  rw [TTree.marks, TTree.marks] at h
  have h1 : t.marksAux 0 1 ++ [(1 : ℝ)] = t'.marksAux 0 1 ++ [(1 : ℝ)] := by
    simpa using h
  exact marksAux_inj t t' 0 1 (by norm_num) (List.append_cancel_right h1)

end CannonFloydParry

namespace CannonFloydParry

/-! ### Small tools -/

/-- A uniform bound over a finite set of eventually-true properties. -/
lemma finset_uniform (S : Finset ℝ) (P : ℝ → ℕ → Prop)
    (h : ∀ b ∈ S, ∃ K : ℕ, ∀ M, K ≤ M → P b M) :
    ∃ K : ℕ, ∀ b ∈ S, ∀ M, K ≤ M → P b M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun b hb => absurd hb (Finset.notMem_empty b)⟩
  | insert a s _ ih =>
      obtain ⟨Ka, hKa⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨Ks, hKs⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
      refine ⟨max Ka Ks, fun b hb M hM => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hKa M (le_trans (le_max_left _ _) hM)
      · exact hKs b hb M (le_trans (le_max_right _ _) hM)

lemma isDyadic_den' {v : ℝ} (h : IsDyadic v) :
    ∃ K : ℕ, ∀ M, K ≤ M → ∃ a : ℤ, v = (a : ℝ) / 2 ^ M := by
  obtain ⟨m, k, rfl⟩ := h
  refine ⟨k, fun M hM => ⟨m * 2 ^ (M - k), ?_⟩⟩
  have hk : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  have hd : ((2 : ℝ) ^ (M - k)) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ M = 2 ^ k * 2 ^ (M - k) := by
    rw [← pow_add]; congr 1; omega
  rw [h2]
  push_cast
  field_simp

lemma getD_range_map {g : ℕ → ℝ} {n k : ℕ} (hk : k < n) :
    ((List.range n).map g).getD k 0 = g k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

lemma head?_eq_getD {l : List ℝ} (h : l ≠ []) : l.head? = some (l.getD 0 0) := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

lemma getLast?_eq_getD : ∀ (l : List ℝ), l ≠ [] →
    l.getLast? = some (l.getD (l.length - 1) 0) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
      intro _
      cases t with
      | nil => rfl
      | cons b t' =>
          rw [List.getLast?_cons_cons, ih (by simp)]
          show some ((b :: t').getD (t'.length) 0) = some ((a :: b :: t').getD (t'.length + 1) 0)
          rw [List.getD_cons_succ]

lemma two_zpow_div_pow {e : ℤ} {p q : ℕ} (hq : (q : ℤ) = p - e) :
    (2 : ℝ) ^ e / 2 ^ p = 1 / 2 ^ q := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [← zpow_natCast (2 : ℝ) p, ← zpow_sub₀ h2, ← zpow_natCast (2 : ℝ) q, hq, one_div,
    ← zpow_neg, neg_sub]

/-- The tree whose marks are a given standard dyadic partition (existence half of
`existsUnique_tree_marks_eq`). -/
lemma exists_tree_marks {xs : List ℝ} (h : IsStandardDyadicPartition xs) :
    ∃ t : TTree, t.marks = xs := by
  obtain ⟨hh, hl, hc⟩ := h
  have hh' : xs.head? = some ((0 : ℕ) / (2 : ℝ) ^ (0 : ℕ)) := by norm_num [hh]
  have hl' : xs.getLast? = some ((((0 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (0 : ℕ)) := by norm_num [hl]
  obtain ⟨t, ht⟩ := exists_tree xs.length xs le_rfl hc 0 0 (by norm_num) hh' hl'
  refine ⟨t, ?_⟩
  show (0 : ℝ) :: (t.marksAux 0 1 ++ [1]) = xs
  rw [ht]
  norm_num

/-! ### One piece of the uniform partition -/

/-- On a piece `[k/2^p, (k+1)/2^p]` of the uniform partition with `p = 2K`, where `K` bounds the
dyadic denominators of the breakpoints and of their images: `f` is affine on the piece, and the
image of the piece is a standard dyadic interval. -/
lemma piece_spec {f : UI ≃o UI} {B' : Finset ℝ}
    (hB'01 : ∀ b ∈ B', b ∈ Set.Icc (0 : ℝ) 1)
    (hform : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u < v →
      Set.Ioo u v ∩ (B' : Set ℝ) = ∅ →
      ∃ (n : ℤ) (c : ℝ), ∀ z ∈ Set.Icc u v, extend f z = 2 ^ n * z + c)
    (hrange : ∀ z ∈ Set.Icc (0 : ℝ) 1, extend f z ∈ Set.Icc (0 : ℝ) 1)
    (K : ℕ)
    (hK : ∀ b ∈ insert (0 : ℝ) (insert 1 B'), ∀ M, K ≤ M →
      (∃ a : ℤ, b = (a : ℝ) / 2 ^ M) ∧ (∃ a : ℤ, extend f b = (a : ℝ) / 2 ^ M))
    (k : ℕ) (hk : k < 2 ^ (2 * K)) :
    (∃ (a c : ℝ), ∀ z ∈ Set.Icc ((k : ℝ) / 2 ^ (2 * K)) (((k : ℝ) + 1) / 2 ^ (2 * K)),
      extend f z = a * z + c) ∧
    IsStandardDyadicInterval (extend f ((k : ℝ) / 2 ^ (2 * K)))
      (extend f (((k : ℝ) + 1) / 2 ^ (2 * K))) := by
  classical
  set p := 2 * K with hp
  have hpos : (0 : ℝ) < 2 ^ p := by positivity
  set xk : ℝ := (k : ℝ) / 2 ^ p with hxk
  set xk1 : ℝ := ((k : ℝ) + 1) / 2 ^ p with hxk1
  have hk' : (k : ℝ) + 1 ≤ 2 ^ p := by exact_mod_cast hk
  have hxk0 : 0 ≤ xk := by positivity
  have hxklt : xk < xk1 := by
    rw [hxk, hxk1, div_lt_div_iff_of_pos_right hpos]; linarith
  have hxk1le : xk1 ≤ 1 := by
    rw [hxk1, div_le_one hpos]; exact hk'
  have hxk_lt1 : xk < 1 := lt_of_lt_of_le hxklt hxk1le
  -- the nearest breakpoint at or below the piece
  set S₀ : Finset ℝ := (insert (0 : ℝ) B').filter (fun b => b ≤ xk) with hS₀
  have hS₀ne : S₀.Nonempty := ⟨0, by simp [hS₀, hxk0]⟩
  set b : ℝ := S₀.max' hS₀ne with hb
  have hb_mem : b ∈ S₀ := Finset.max'_mem _ _
  have hb_le : b ≤ xk := (Finset.mem_filter.mp hb_mem).2
  have hb_in : b ∈ insert (0 : ℝ) B' := (Finset.mem_filter.mp hb_mem).1
  have hb01 : b ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Finset.mem_insert.mp hb_in with h0 | hb'
    · rw [h0]; exact ⟨le_refl _, by norm_num⟩
    · exact hB'01 b hb'
  -- the nearest breakpoint strictly above it
  set S₁ : Finset ℝ := (insert (1 : ℝ) B').filter (fun c => b < c) with hS₁
  have hS₁ne : S₁.Nonempty := ⟨1, by simp [hS₁]; linarith⟩
  set bp : ℝ := S₁.min' hS₁ne with hbp
  have hbp_mem : bp ∈ S₁ := Finset.min'_mem _ _
  have hbp_gt : b < bp := (Finset.mem_filter.mp hbp_mem).2
  have hbp_in : bp ∈ insert (1 : ℝ) B' := (Finset.mem_filter.mp hbp_mem).1
  have hbp01 : bp ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Finset.mem_insert.mp hbp_in with h1 | hbp'
    · rw [h1]; exact ⟨by norm_num, le_refl _⟩
    · exact hB'01 bp hbp'
  -- no breakpoint strictly between them
  have hgap : Set.Ioo b bp ∩ (B' : Set ℝ) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro c ⟨hc, hcB⟩
    have hcS₁ : c ∈ S₁ := by
      simp only [hS₁, Finset.mem_filter, Finset.mem_insert]
      exact ⟨Or.inr hcB, hc.1⟩
    have := Finset.min'_le S₁ c hcS₁
    linarith [hc.2]
  obtain ⟨e, c₀, hform'⟩ := hform b bp hb01 hbp01 hbp_gt hgap
  -- the piece lies inside the gap
  have hbp_gt_xk : xk < bp := by
    by_contra hcon
    push_neg at hcon
    have hbp_ne1 : bp ≠ 1 := by intro h1; rw [h1] at hcon; linarith
    have hbpB : bp ∈ B' := by
      rcases Finset.mem_insert.mp hbp_in with h1 | h
      · exact absurd h1 hbp_ne1
      · exact h
    have hbpS₀ : bp ∈ S₀ := by
      simp only [hS₀, Finset.mem_filter, Finset.mem_insert]
      exact ⟨Or.inr hbpB, hcon⟩
    have := Finset.le_max' S₀ bp hbpS₀
    linarith
  have hKp : K ≤ p := by omega
  have hbp_in' : bp ∈ insert (0 : ℝ) (insert 1 B') := by
    rcases Finset.mem_insert.mp hbp_in with h1 | h
    · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hb_in' : b ∈ insert (0 : ℝ) (insert 1 B') := by
    rcases Finset.mem_insert.mp hb_in with h0 | h
    · rw [h0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  obtain ⟨⟨abp, habp⟩, -⟩ := hK bp hbp_in' p hKp
  have hxk1_le_bp : xk1 ≤ bp := by
    rw [habp] at hbp_gt_xk ⊢
    rw [hxk, div_lt_div_iff_of_pos_right hpos] at hbp_gt_xk
    rw [hxk1, div_le_div_iff_of_pos_right hpos]
    have : (k : ℤ) < abp := by exact_mod_cast hbp_gt_xk
    have : (k : ℤ) + 1 ≤ abp := this
    exact_mod_cast this
  have hsub : ∀ z ∈ Set.Icc xk xk1, z ∈ Set.Icc b bp := fun z hz =>
    ⟨le_trans hb_le hz.1, le_trans hz.2 hxk1_le_bp⟩
  refine ⟨⟨2 ^ e, c₀, fun z hz => hform' z (hsub z hz)⟩, ?_⟩
  -- the values at the two ends of the piece
  have hy := hform' xk (hsub xk ⟨le_refl _, le_of_lt hxklt⟩)
  have hy1 := hform' xk1 (hsub xk1 ⟨le_of_lt hxklt, le_refl _⟩)
  have hfb := hform' b ⟨le_refl _, le_of_lt hbp_gt⟩
  have hfbp := hform' bp ⟨le_of_lt hbp_gt, le_refl _⟩
  -- dyadic data for `b`, `bp`, `f b` at level `K` and at level `p`
  obtain ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩ := hK b hb_in' K le_rfl
  obtain ⟨⟨βp, hβp⟩, -⟩ := hK b hb_in' p hKp
  obtain ⟨⟨β', hβ'⟩, -⟩ := hK bp hbp_in' K le_rfl
  -- the slope exponent is at most `K`: the gap is at least `2^{-K}` long and maps into `[0,1]`
  have hKpos : (0 : ℝ) < 2 ^ K := by positivity
  have hgaplen : (1 : ℝ) / 2 ^ K ≤ bp - b := by
    rw [hβ, hβ'] at hbp_gt ⊢
    rw [div_lt_div_iff_of_pos_right hKpos] at hbp_gt
    have h1 : β + 1 ≤ β' := by exact_mod_cast hbp_gt
    have h2 : (β : ℝ) + 1 ≤ β' := by exact_mod_cast h1
    rw [← sub_div, div_le_div_iff_of_pos_right hKpos]
    linarith
  have hfb0 : 0 ≤ extend f b := (hrange b hb01).1
  have hfbp1 : extend f bp ≤ 1 := (hrange bp hbp01).2
  have hslope : (2 : ℝ) ^ e * (bp - b) ≤ 1 := by
    have : extend f bp - extend f b = 2 ^ e * (bp - b) := by rw [hfbp, hfb]; ring
    linarith
  have heK : e ≤ (K : ℤ) := by
    by_contra hcon
    push_neg at hcon
    have h1 : (2 : ℝ) ^ ((K : ℤ) + 1) ≤ 2 ^ e :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ ((K : ℤ) + 1) = 2 * 2 ^ K := by
      rw [zpow_add_one₀ (by norm_num), zpow_natCast]; ring
    have h3 : (2 : ℝ) ^ e * (bp - b) ≥ 2 * 2 ^ K * (1 / 2 ^ K) := by
      rw [← h2]
      exact mul_le_mul h1 hgaplen (by positivity) (by positivity)
    have h4 : (2 : ℝ) * 2 ^ K * (1 / 2 ^ K) = 2 := by field_simp
    linarith
  -- the level of the image piece
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = (p : ℤ) - e :=
    ⟨((p : ℤ) - e).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hKq : K ≤ q := by omega
  have hqpos : (0 : ℝ) < 2 ^ q := by positivity
  have hzp : (2 : ℝ) ^ e / 2 ^ p = 1 / 2 ^ q := two_zpow_div_pow hq
  have h2q : (2 : ℝ) ^ q = 2 ^ K * 2 ^ (q - K) := by
    rw [← pow_add]; congr 1; omega
  -- the numerator of the left endpoint of the image piece
  set m : ℤ := (k : ℤ) - βp + γ * 2 ^ (q - K) with hm
  have hy_eq : extend f xk = (m : ℝ) / 2 ^ q := by
    have hc₀ : c₀ = extend f b - 2 ^ e * b := by linarith [hfb]
    rw [hy, hc₀, hγ, hβp, hxk, hm]
    push_cast
    have e1 : (2 : ℝ) ^ e * ((k : ℝ) / 2 ^ p) = (k : ℝ) * (1 / 2 ^ q) := by
      rw [← hzp]; ring
    have e2 : (2 : ℝ) ^ e * ((βp : ℝ) / 2 ^ p) = (βp : ℝ) * (1 / 2 ^ q) := by
      rw [← hzp]; ring
    have e3 : (γ : ℝ) / 2 ^ K = (γ : ℝ) * 2 ^ (q - K) / 2 ^ q := by
      rw [h2q]; field_simp
    rw [e1, e2, e3]
    field_simp
    ring
  have hy1_eq : extend f xk1 = ((m : ℝ) + 1) / 2 ^ q := by
    have hd : extend f xk1 = extend f xk + 2 ^ e / 2 ^ p := by
      rw [hy1, hy, hxk1, hxk]; ring
    rw [hd, hy_eq, hzp]
    field_simp
  -- the numerator is nonnegative and the right endpoint is at most `1`
  have hy0 : 0 ≤ extend f xk := (hrange xk ⟨hxk0, le_of_lt hxk_lt1⟩).1
  have hy11 : extend f xk1 ≤ 1 := (hrange xk1 ⟨by positivity, hxk1le⟩).2
  have hm0 : 0 ≤ m := by
    rw [hy_eq] at hy0
    have : (0 : ℝ) ≤ (m : ℝ) := by
      by_contra hcon; push_neg at hcon
      have : (m : ℝ) / 2 ^ q < 0 := div_neg_of_neg_of_pos hcon hqpos
      linarith
    exact_mod_cast this
  have hm1 : m + 1 ≤ 2 ^ q := by
    rw [hy1_eq, div_le_one hqpos] at hy11
    exact_mod_cast hy11
  refine ⟨m.toNat, q, ?_, ?_, ?_⟩
  · have hcast : ((m.toNat : ℤ)) = m := Int.toNat_of_nonneg hm0
    have h : (m.toNat : ℤ) + 1 ≤ ((2 ^ q : ℕ) : ℤ) := by
      rw [hcast]; push_cast; exact hm1
    exact_mod_cast h
  · rw [hy_eq]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hm0).symm
  · rw [hy1_eq]
    congr 1
    have : ((m.toNat : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
    rw [← this]
    push_cast
    ring

/-! ### Every Thompson map has a tree diagram -/

/-- **CFP Lemma 2.2**, in tree form: a map satisfying the Thompson condition is represented by
some tree diagram.  The domain tree cuts `[0,1]` into `2 ^ p` equal parts with `p` large. -/
theorem exists_represents_of_isThompson {f : UI ≃o UI} (hf : IsThompson f) :
    ∃ d : TreeDiagram, Represents d f := by
  classical
  obtain ⟨B, hBd, hB⟩ := hf
  have hL : IsThompsonLine (extend f) := (isThompsonLine_extend_iff f).mpr ⟨B, hBd, hB⟩
  have hf0 : extend f 0 = 0 := extend_eq_self_of_le_zero f (le_refl 0)
  have hf1 : extend f 1 = 1 := extend_eq_self_of_one_le f (le_refl 1)
  have hmono : Monotone (extend f) := (extend f).monotone
  have hrange : ∀ z ∈ Set.Icc (0 : ℝ) 1, extend f z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨by rw [← hf0]; exact hmono hz.1, by rw [← hf1]; exact hmono hz.2⟩
  -- the breakpoints inside `[0,1]`
  set B' : Finset ℝ := B.filter (fun b => b ∈ Set.Icc (0 : ℝ) 1) with hB'
  have hB'01 : ∀ b ∈ B', b ∈ Set.Icc (0 : ℝ) 1 := fun b hb => (Finset.mem_filter.mp hb).2
  have hform : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u < v →
      Set.Ioo u v ∩ (B' : Set ℝ) = ∅ →
      ∃ (n : ℤ) (c : ℝ), ∀ z ∈ Set.Icc u v, extend f z = 2 ^ n * z + c := by
    intro u v hu hv huv hgap
    have hgapB : Set.Ioo (u : ℝ) v ∩ (B : Set ℝ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem] at hgap ⊢
      intro c ⟨hc, hcB⟩
      refine hgap c ⟨hc, ?_⟩
      rw [Finset.mem_coe, hB', Finset.mem_filter]
      exact ⟨Finset.mem_coe.mp hcB, ⟨le_trans hu.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hv.2⟩⟩
    obtain ⟨n, c, h⟩ := hB ⟨u, hu⟩ ⟨v, hv⟩ huv hgapB
    refine ⟨n, c, fun z hz => ?_⟩
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hu.1 hz.1, le_trans hz.2 hv.2⟩
    rw [extend_apply, extendFun_of_mem _ hz01]
    exact h ⟨z, hz01⟩ hz
  -- a uniform dyadic denominator for the breakpoints, the endpoints, and their images
  set S : Finset ℝ := insert 0 (insert 1 B') with hS
  have hSd : ∀ b ∈ S, IsDyadic b := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨0, 0, by norm_num⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨1, 0, by norm_num⟩
    exact hBd b (Finset.mem_filter.mp hb).1
  obtain ⟨K, hK⟩ := finset_uniform S
    (fun b M => (∃ a : ℤ, b = (a : ℝ) / 2 ^ M) ∧ (∃ a : ℤ, extend f b = (a : ℝ) / 2 ^ M))
    (by
      intro b hb
      obtain ⟨K₁, hK₁⟩ := isDyadic_den' (hSd b hb)
      obtain ⟨K₂, hK₂⟩ := isDyadic_den' (isDyadic_apply hL (hSd b hb))
      exact ⟨max K₁ K₂, fun M hM =>
        ⟨hK₁ M (le_trans (le_max_left _ _) hM), hK₂ M (le_trans (le_max_right _ _) hM)⟩⟩)
  have hpieces := fun k hk => piece_spec hB'01 hform hrange K hK k hk
  set p := 2 * K with hp
  have hpos : (0 : ℝ) < 2 ^ p := by positivity
  -- the uniform partition and its image
  set xs : List ℝ := (List.range (2 ^ p + 1)).map (fun k : ℕ => (k : ℝ) / 2 ^ p) with hxs
  have hxs_len : xs.length = 2 ^ p + 1 := by simp [hxs]
  have hxs_ne : xs ≠ [] := by
    intro h; rw [h] at hxs_len; simp at hxs_len
  have hxs_getD : ∀ k, k ≤ 2 ^ p → xs.getD k 0 = (k : ℝ) / 2 ^ p := fun k hk =>
    getD_range_map (Nat.lt_succ_of_le hk)
  have hxs0 : xs.getD 0 0 = 0 := by rw [hxs_getD 0 (Nat.zero_le _)]; simp
  have hxs1 : xs.getD (xs.length - 1) 0 = 1 := by
    rw [hxs_len, Nat.add_sub_cancel, hxs_getD _ le_rfl]
    push_cast
    field_simp
  set ys : List ℝ := xs.map (extend f) with hys
  have hys_len : ys.length = 2 ^ p + 1 := by rw [hys, List.length_map, hxs_len]
  have hys_ne : ys ≠ [] := by
    intro h; rw [h] at hys_len; simp at hys_len
  have hys_getD : ∀ k, k ≤ 2 ^ p → ys.getD k 0 = extend f ((k : ℝ) / 2 ^ p) := by
    intro k hk
    rw [hys, getD_map (by rw [hxs_len]; exact Nat.lt_succ_of_le hk), hxs_getD k hk]
  have hxs_sdp : IsStandardDyadicPartition xs := by
    refine ⟨?_, ?_, ?_⟩
    · rw [head?_eq_getD hxs_ne, hxs0]
    · rw [getLast?_eq_getD xs hxs_ne, hxs1]
    · refine getD_chain _ ?_
      intro j hj
      rw [hxs_len] at hj
      rw [hxs_getD j (by omega), hxs_getD (j + 1) (by omega)]
      exact ⟨j, p, by omega, rfl, by push_cast; rfl⟩
  have hys_sdp : IsStandardDyadicPartition ys := by
    refine ⟨?_, ?_, ?_⟩
    · rw [head?_eq_getD hys_ne, hys_getD 0 (Nat.zero_le _)]
      simp [hf0]
    · rw [getLast?_eq_getD ys hys_ne, hys_len, Nat.add_sub_cancel, hys_getD _ le_rfl]
      have : ((2 ^ p : ℕ) : ℝ) / 2 ^ p = 1 := by push_cast; field_simp
      rw [this, hf1]
    · refine getD_chain _ ?_
      intro j hj
      rw [hys_len] at hj
      rw [hys_getD j (by omega), hys_getD (j + 1) (by omega)]
      have := (hpieces j (by omega)).2
      push_cast
      exact this
  obtain ⟨R, hR⟩ := exists_tree_marks hxs_sdp
  obtain ⟨T, hT⟩ := exists_tree_marks hys_sdp
  have hlc : R.leafCount = T.leafCount := by
    have h1 := marks_length_eq R
    have h2 := marks_length_eq T
    rw [hR, hxs_len] at h1
    rw [hT, hys_len] at h2
    omega
  refine ⟨⟨R, T, hlc⟩, mem_F_of_isThompson ⟨B, hBd, hB⟩, ?_, ?_⟩
  · show AffineOnPieces (extend f) R.marks
    rw [hR]
    refine getD_chain _ ?_
    intro j hj
    rw [hxs_len] at hj
    rw [hxs_getD j (by omega), hxs_getD (j + 1) (by omega)]
    have := (hpieces j (by omega)).1
    push_cast
    exact this
  · show R.marks.map (extend f) = T.marks
    rw [hR, hT]

end CannonFloydParry

namespace CannonFloydParry

/-! ### The generators `Xₙ` lie in the subgroup generated by `A` and `B` -/

lemma mapA_mem_closure : mapA ∈ Subgroup.closure ({mapA, mapB} : Set (UI ≃o UI)) :=
  Subgroup.subset_closure (Set.mem_insert _ _)

lemma mapB_mem_closure : mapB ∈ Subgroup.closure ({mapA, mapB} : Set (UI ≃o UI)) :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

lemma X_mem_closure : ∀ n : ℕ, X n ∈ Subgroup.closure ({mapA, mapB} : Set (UI ≃o UI))
  | 0 => mapA_mem_closure
  | n + 1 => by
      show (mapA ^ n)⁻¹ * mapB * mapA ^ n ∈ _
      exact mul_mem (mul_mem (inv_mem (pow_mem mapA_mem_closure n)) mapB_mem_closure)
        (pow_mem mapA_mem_closure n)

lemma wordFrom_mem_closure : ∀ (cs : List ℕ) (i : ℕ),
    wordFrom i cs ∈ Subgroup.closure ({mapA, mapB} : Set (UI ≃o UI)) := by
  intro cs
  induction cs with
  | nil => intro i; rw [wordFrom]; exact one_mem _
  | cons c cs ih =>
      intro i
      rw [wordFrom]
      exact mul_mem (pow_mem (X_mem_closure i) c) (ih (i + 1))

/-- **Corollary 2.6**: `F` is generated by `A` and `B`. -/
theorem closure_mapA_mapB_eq_F' : Subgroup.closure ({mapA, mapB} : Set (UI ≃o UI)) = F := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact mapA_mem_F
    · rw [Set.mem_singleton_iff] at hg
      rw [hg]
      exact mapB_mem_F
  · intro f hf
    have hT : IsThompson f := mem_F_iff_isThompson'.mp hf
    obtain ⟨d, hd⟩ := exists_represents_of_isThompson hT
    rw [represents_word_exponents hd]
    exact mul_mem (wordFrom_mem_closure _ _) (inv_mem (wordFrom_mem_closure _ _))

end CannonFloydParry

open CannonFloydParry

theorem closure_mapA_mapB_eq_F : Subgroup.closure {mapA, mapB} = F := closure_mapA_mapB_eq_F'

end CFPGeneration

theorem CannonFloydParry.closure_mapA_mapB_eq_F : Subgroup.closure {CannonFloydParry.mapA, CannonFloydParry.mapB} = CannonFloydParry.F := CFPGeneration.closure_mapA_mapB_eq_F

end

section

-- Prove2me | solution 1 for CannonFloydParry.word_ne_one_of_isNormalFormData
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-09-17T01:17:09.017961+00:00
-- url     : https://prove2.me/submissions/3eca0148-b525-47dd-af7e-30a5c69948a2


namespace CannonFloydParry

/-! ### `extend` of the two generators is the underlying function on the line -/

lemma extend_mapA (z : ℝ) : extend mapA z = aFun z := by
  by_cases h : z ∈ Set.Icc (0 : ℝ) 1
  · rw [extend_apply, extendFun_of_mem _ h]
    show ((mapA ⟨z, h⟩ : UI) : ℝ) = aFun z
    rw [mapA, restrict_coe]
    rfl
  · rw [extend_apply, extendFun_of_notMem _ h]
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · exact (aFun_of_le_zero (le_of_lt h)).symm
    · exact (aFun_of_one_le (le_of_lt h)).symm

lemma extend_mapB (z : ℝ) : extend mapB z = bFun z := by
  by_cases h : z ∈ Set.Icc (0 : ℝ) 1
  · rw [extend_apply, extendFun_of_mem _ h]
    show ((mapB ⟨z, h⟩ : UI) : ℝ) = bFun z
    rw [mapB, restrict_coe]
    rfl
  · rw [extend_apply, extendFun_of_notMem _ h]
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · exact (bFun_of_le_half (by linarith)).symm
    · exact (bFun_of_one_le (le_of_lt h)).symm

lemma coe_extend_mapA : (⇑(extend mapA) : ℝ → ℝ) = aFun := funext extend_mapA

lemma coe_extend_mapB : (⇑(extend mapB) : ℝ → ℝ) = bFun := funext extend_mapB

/-! ### Marks lie strictly inside, and `marksAux` is natural for affine maps -/

lemma marksAux_mem_Ioo : ∀ (t : TTree) (a b : ℝ), a < b →
    ∀ x ∈ t.marksAux a b, a < x ∧ x < b := by
  intro t
  induction t with
  | leaf => intro a b _ x hx; simp [TTree.marksAux] at hx
  | node l r ihl ihr =>
      intro a b hab x hx
      have hm1 : a < (a + b) / 2 := by linarith
      have hm2 : (a + b) / 2 < b := by linarith
      rw [TTree.marksAux] at hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨h1, h2⟩ := ihl a ((a + b) / 2) hm1 x h
        exact ⟨h1, lt_trans h2 hm2⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨hm1, hm2⟩
        · obtain ⟨h1, h2⟩ := ihr ((a + b) / 2) b hm2 x h
          exact ⟨lt_trans hm1 h1, h2⟩

/-- An affine map carries the marks of a tree on `[a,b]` to the marks of the same tree on the
image interval.  Only the values of `L` on `[a,b]` matter, which is what lets this be applied
piece by piece to a map that is merely piecewise affine. -/
lemma marksAux_map_affine {L : ℝ → ℝ} : ∀ (t : TTree) (a b p q : ℝ), a < b →
    (∀ z ∈ Set.Icc a b, L z = p * z + q) →
    (t.marksAux a b).map L = t.marksAux (p * a + q) (p * b + q) := by
  intro t
  induction t with
  | leaf => intro a b p q _ _; simp [TTree.marksAux]
  | node l r ihl ihr =>
      intro a b p q hab hL
      have hm1 : a < (a + b) / 2 := by linarith
      have hm2 : (a + b) / 2 < b := by linarith
      have hLm : L ((a + b) / 2) = p * ((a + b) / 2) + q :=
        hL _ ⟨by linarith, by linarith⟩
      have hmid : ((p * a + q) + (p * b + q)) / 2 = p * ((a + b) / 2) + q := by ring
      have hR : TTree.marksAux (TTree.node l r) (p * a + q) (p * b + q)
          = TTree.marksAux l (p * a + q) (p * ((a + b) / 2) + q)
            ++ (p * ((a + b) / 2) + q)
              :: TTree.marksAux r (p * ((a + b) / 2) + q) (p * b + q) := by
        rw [TTree.marksAux, hmid]
      rw [TTree.marksAux, List.map_append, List.map_cons, hR, hLm,
        ihl a ((a + b) / 2) p q hm1 (fun z hz => hL z ⟨hz.1, by linarith [hz.2]⟩),
        ihr ((a + b) / 2) b p q hm2 (fun z hz => hL z ⟨by linarith [hz.1], hz.2⟩)]

/-! ### `A` is the rotation at the root

`A` carries `[0,1/2]`, `[1/2,3/4]`, `[3/4,1]` affinely onto `[0,1/4]`, `[1/4,1/2]`, `[1/2,1]`.
Reading those as the three blocks of `node l (node x y)` and of `node (node l x) y`, `A` carries
the marks of the first tree to the marks of the second, whatever `l`, `x`, `y` are. -/

lemma aFun_affine1 : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), aFun z = (1 / 2) * z + 0 := by
  intro z hz; rw [aFun_of_mem1 hz.1 hz.2]; ring

lemma aFun_affine2 : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), aFun z = 1 * z + (-(1 / 4)) := by
  intro z hz; rw [aFun_of_mem2 hz.1 hz.2]; ring

lemma aFun_affine3 : ∀ z ∈ Set.Icc (3 / 4 : ℝ) 1, aFun z = 2 * z + (-1) := by
  intro z hz; rw [aFun_of_mem3 hz.1 hz.2]; ring

lemma marksAux_rotA_dom (l x y : TTree) :
    (TTree.node l (TTree.node x y)).marksAux 0 1
      = l.marksAux 0 (1 / 2) ++ (1 / 2 : ℝ) ::
          (x.marksAux (1 / 2) (3 / 4) ++ (3 / 4 : ℝ) :: y.marksAux (3 / 4) 1) := by
  rw [TTree.marksAux, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, TTree.marksAux,
    show ((1 : ℝ) / 2 + 1) / 2 = 3 / 4 by norm_num]

lemma marksAux_rotA_ran (l x y : TTree) :
    (TTree.node (TTree.node l x) y).marksAux 0 1
      = (l.marksAux 0 (1 / 4) ++ (1 / 4 : ℝ) :: x.marksAux (1 / 4) (1 / 2))
          ++ (1 / 2 : ℝ) :: y.marksAux (1 / 2) 1 := by
  rw [TTree.marksAux, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, TTree.marksAux,
    show ((0 : ℝ) + 1 / 2) / 2 = 1 / 4 by norm_num]

lemma marks_rotA (l x y : TTree) :
    (TTree.node l (TTree.node x y)).marks.map (extend mapA)
      = (TTree.node (TTree.node l x) y).marks := by
  have h1 : (l.marksAux 0 (1 / 2)).map aFun = l.marksAux 0 (1 / 4) := by
    have h := marksAux_map_affine l 0 (1 / 2) (1 / 2) 0 (by norm_num) aFun_affine1
    rw [show ((1 : ℝ) / 2) * 0 + 0 = 0 by ring,
      show ((1 : ℝ) / 2) * (1 / 2) + 0 = 1 / 4 by ring] at h
    exact h
  have h2 : (x.marksAux (1 / 2) (3 / 4)).map aFun = x.marksAux (1 / 4) (1 / 2) := by
    have h := marksAux_map_affine x (1 / 2) (3 / 4) 1 (-(1 / 4)) (by norm_num) aFun_affine2
    rw [show (1 : ℝ) * (1 / 2) + (-(1 / 4)) = 1 / 4 by ring,
      show (1 : ℝ) * (3 / 4) + (-(1 / 4)) = 1 / 2 by ring] at h
    exact h
  have h3 : (y.marksAux (3 / 4) 1).map aFun = y.marksAux (1 / 2) 1 := by
    have h := marksAux_map_affine y (3 / 4) 1 2 (-1) (by norm_num) aFun_affine3
    rw [show (2 : ℝ) * (3 / 4) + (-1) = 1 / 2 by ring,
      show (2 : ℝ) * 1 + (-1) = 1 by ring] at h
    exact h
  have e0 : aFun 0 = 0 := by rw [aFun_of_mem1 (le_refl 0) (by norm_num)]; ring
  have e1 : aFun (1 / 2) = 1 / 4 := by rw [aFun_of_mem1 (by norm_num) (le_refl _)]; ring
  have e2 : aFun (3 / 4) = 1 / 2 := by rw [aFun_of_mem2 (by norm_num) (le_refl _)]; ring
  have e3 : aFun 1 = 1 := by rw [aFun_of_one_le (le_refl 1)]
  show ((0 : ℝ) :: ((TTree.node l (TTree.node x y)).marksAux 0 1 ++ [1])).map (extend mapA)
      = (0 : ℝ) :: ((TTree.node (TTree.node l x) y).marksAux 0 1 ++ [1])
  rw [coe_extend_mapA, marksAux_rotA_dom, marksAux_rotA_ran, List.map_cons, List.map_append,
    List.map_cons, List.map_append, List.map_cons, List.map_append, List.map_cons,
    h1, h2, h3, e0, e1, e2, e3]
  simp [List.append_assoc]

/-! ### `B` is the rotation one step down the right side -/

lemma bFun_affine0 : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), bFun z = 1 * z + 0 := by
  intro z hz; rw [bFun_of_le_half hz.2]; ring

lemma bFun_affine1 : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), bFun z = (1 / 2) * z + (1 / 4) := by
  intro z hz; rw [bFun_of_mem1 hz.1 hz.2]; ring

lemma bFun_affine2 : ∀ z ∈ Set.Icc (3 / 4 : ℝ) (7 / 8), bFun z = 1 * z + (-(1 / 8)) := by
  intro z hz; rw [bFun_of_mem2 hz.1 hz.2]; ring

lemma bFun_affine3 : ∀ z ∈ Set.Icc (7 / 8 : ℝ) 1, bFun z = 2 * z + (-1) := by
  intro z hz; rw [bFun_of_mem3 hz.1 hz.2]; ring

lemma marksAux_rotB_dom (w l x y : TTree) :
    (TTree.node w (TTree.node l (TTree.node x y))).marksAux 0 1
      = w.marksAux 0 (1 / 2) ++ (1 / 2 : ℝ) ::
          (l.marksAux (1 / 2) (3 / 4) ++ (3 / 4 : ℝ) ::
            (x.marksAux (3 / 4) (7 / 8) ++ (7 / 8 : ℝ) :: y.marksAux (7 / 8) 1)) := by
  rw [TTree.marksAux, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, TTree.marksAux,
    show ((1 : ℝ) / 2 + 1) / 2 = 3 / 4 by norm_num, TTree.marksAux,
    show ((3 : ℝ) / 4 + 1) / 2 = 7 / 8 by norm_num]

lemma marksAux_rotB_ran (w l x y : TTree) :
    (TTree.node w (TTree.node (TTree.node l x) y)).marksAux 0 1
      = w.marksAux 0 (1 / 2) ++ (1 / 2 : ℝ) ::
          ((l.marksAux (1 / 2) (5 / 8) ++ (5 / 8 : ℝ) :: x.marksAux (5 / 8) (3 / 4))
            ++ (3 / 4 : ℝ) :: y.marksAux (3 / 4) 1) := by
  rw [TTree.marksAux, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, TTree.marksAux,
    show ((1 : ℝ) / 2 + 1) / 2 = 3 / 4 by norm_num, TTree.marksAux,
    show ((1 : ℝ) / 2 + 3 / 4) / 2 = 5 / 8 by norm_num]

lemma marks_rotB (w l x y : TTree) :
    (TTree.node w (TTree.node l (TTree.node x y))).marks.map (extend mapB)
      = (TTree.node w (TTree.node (TTree.node l x) y)).marks := by
  have h0 : (w.marksAux 0 (1 / 2)).map bFun = w.marksAux 0 (1 / 2) := by
    have h := marksAux_map_affine w 0 (1 / 2) 1 0 (by norm_num) bFun_affine0
    rw [show (1 : ℝ) * 0 + 0 = 0 by ring,
      show (1 : ℝ) * (1 / 2) + 0 = 1 / 2 by ring] at h
    exact h
  have h1 : (l.marksAux (1 / 2) (3 / 4)).map bFun = l.marksAux (1 / 2) (5 / 8) := by
    have h := marksAux_map_affine l (1 / 2) (3 / 4) (1 / 2) (1 / 4) (by norm_num) bFun_affine1
    rw [show ((1 : ℝ) / 2) * (1 / 2) + 1 / 4 = 1 / 2 by ring,
      show ((1 : ℝ) / 2) * (3 / 4) + 1 / 4 = 5 / 8 by ring] at h
    exact h
  have h2 : (x.marksAux (3 / 4) (7 / 8)).map bFun = x.marksAux (5 / 8) (3 / 4) := by
    have h := marksAux_map_affine x (3 / 4) (7 / 8) 1 (-(1 / 8)) (by norm_num) bFun_affine2
    rw [show (1 : ℝ) * (3 / 4) + (-(1 / 8)) = 5 / 8 by ring,
      show (1 : ℝ) * (7 / 8) + (-(1 / 8)) = 3 / 4 by ring] at h
    exact h
  have h3 : (y.marksAux (7 / 8) 1).map bFun = y.marksAux (3 / 4) 1 := by
    have h := marksAux_map_affine y (7 / 8) 1 2 (-1) (by norm_num) bFun_affine3
    rw [show (2 : ℝ) * (7 / 8) + (-1) = 3 / 4 by ring,
      show (2 : ℝ) * 1 + (-1) = 1 by ring] at h
    exact h
  have e0 : bFun 0 = 0 := by rw [bFun_of_le_half (by norm_num)]
  have e1 : bFun (1 / 2) = 1 / 2 := by rw [bFun_of_le_half (le_refl _)]
  have e2 : bFun (3 / 4) = 5 / 8 := by rw [bFun_of_mem1 (by norm_num) (le_refl _)]; ring
  have e3 : bFun (7 / 8) = 3 / 4 := by rw [bFun_of_mem2 (by norm_num) (le_refl _)]; ring
  have e4 : bFun 1 = 1 := by rw [bFun_of_one_le (le_refl 1)]
  show ((0 : ℝ) :: ((TTree.node w (TTree.node l (TTree.node x y))).marksAux 0 1 ++ [1])).map
        (extend mapB)
      = (0 : ℝ) :: ((TTree.node w (TTree.node (TTree.node l x) y)).marksAux 0 1 ++ [1])
  rw [coe_extend_mapB, marksAux_rotB_dom, marksAux_rotB_ran, List.map_cons, List.map_append,
    List.map_cons, List.map_append, List.map_cons, List.map_append, List.map_cons,
    List.map_append, List.map_cons, h0, h1, h2, h3, e0, e1, e2, e3, e4]
  simp [List.append_assoc]

end CannonFloydParry

namespace CannonFloydParry

/-! ### Chains from a uniform relation -/

lemma chain_getD {R : ℝ → ℝ → Prop} : ∀ (xs : List ℝ), List.IsChain R xs →
    ∀ j, j + 1 < xs.length → R (xs.getD j 0) (xs.getD (j + 1) 0) := by
  intro xs
  induction xs with
  | nil => intro _ j hj; simp at hj
  | cons x rest ih =>
      intro hch j hj
      cases j with
      | zero =>
          cases rest with
          | nil => simp at hj
          | cons y t =>
              have := (List.isChain_cons.mp hch).1 y (by simp)
              simpa using this
      | succ j =>
          have hch' := (List.isChain_cons.mp hch).2
          have := ih hch' j (by simpa using hj)
          simpa using this

lemma getD_chain {R : ℝ → ℝ → Prop} : ∀ (xs : List ℝ),
    (∀ j, j + 1 < xs.length → R (xs.getD j 0) (xs.getD (j + 1) 0)) → List.IsChain R xs := by
  intro xs
  induction xs with
  | nil => intro _; exact List.isChain_nil
  | cons x rest ih =>
      intro h
      refine List.isChain_cons.mpr ⟨?_, ih ?_⟩
      · intro y hy
        cases rest with
        | nil => simp at hy
        | cons z t =>
            have hyz : z = y := by simpa using hy
            subst hyz
            have := h 0 (by simp)
            simpa using this
      · intro j hj
        have := h (j + 1) (by simpa using hj)
        simpa using this

lemma getD_mem {xs : List ℝ} {j : ℕ} (h : j < xs.length) : xs.getD j 0 ∈ xs := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

lemma isChain_of_pairs {R : ℝ → ℝ → Prop} (xs : List ℝ)
    (h : ∀ u ∈ xs, ∀ v ∈ xs, R u v) : List.IsChain R xs := by
  refine getD_chain _ ?_
  intro j hj
  exact h _ (getD_mem (by omega)) _ (getD_mem (by omega))

lemma mem_Icc_of_mem_block (t : TTree) {a b : ℝ} (hab : a < b) :
    ∀ u ∈ a :: (t.marksAux a b ++ [b]), u ∈ Set.Icc a b := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨le_refl _, le_of_lt hab⟩
  · rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨h1, h2⟩ := marksAux_mem_Ioo t a b hab u hu
      exact ⟨le_of_lt h1, le_of_lt h2⟩
    · have hub : u = b := by simpa using hu
      exact ⟨by rw [hub]; exact le_of_lt hab, by rw [hub]⟩

/-- On a block whose endpoints bound one affine piece of `L`, every consecutive pair of marks
admits the same affine formula. -/
lemma isChain_affine_block {L : ℝ ≃o ℝ} (t : TTree) (a b p q : ℝ) (hab : a < b)
    (hL : ∀ z ∈ Set.Icc a b, L z = p * z + q) :
    List.IsChain (fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, L z = p' * z + q')
      (a :: (t.marksAux a b ++ [b])) := by
  refine isChain_of_pairs _ ?_
  intro u hu v hv
  obtain ⟨hu1, hu2⟩ := mem_Icc_of_mem_block t hab u hu
  obtain ⟨hv1, hv2⟩ := mem_Icc_of_mem_block t hab v hv
  exact ⟨p, q, fun z hz => hL z ⟨le_trans hu1 hz.1, le_trans hz.2 hv2⟩⟩

end CannonFloydParry

namespace CannonFloydParry

/-! ### The marks of a tree increase -/

lemma isChain_lt_marksAux : ∀ (t : TTree) (a b : ℝ), a < b →
    List.IsChain (· < ·) (a :: (t.marksAux a b ++ [b])) := by
  intro t
  induction t with
  | leaf =>
      intro a b hab
      simp only [TTree.marksAux, List.nil_append]
      exact List.isChain_pair.mpr hab
  | node l r ihl ihr =>
      intro a b hab
      have hm1 : a < (a + b) / 2 := by linarith
      have hm2 : (a + b) / 2 < b := by linarith
      have Hl := ihl a ((a + b) / 2) hm1
      have Hr := ihr ((a + b) / 2) b hm2
      rw [TTree.marksAux]
      have := List.IsChain.append_overlap (R := (· < · : ℝ → ℝ → Prop))
        (l₁ := a :: TTree.marksAux l a ((a + b) / 2))
        (l₂ := [(a + b) / 2])
        (l₃ := TTree.marksAux r ((a + b) / 2) b ++ [b])
        (by simpa using Hl) (by simpa using Hr) (by simp)
      simpa using this

lemma isChain_lt_marks (t : TTree) : List.IsChain (· < ·) t.marks := by
  have h := isChain_lt_marksAux t 0 1 (by norm_num)
  simpa [TTree.marks] using h

lemma marks_getD_lt (t : TTree) {j : ℕ} (hj : j + 1 < t.marks.length) :
    t.marks.getD j 0 < t.marks.getD (j + 1) 0 :=
  chain_getD _ (isChain_lt_marks t) j hj

lemma marks_length_eq (t : TTree) : t.marks.length = t.leafCount + 1 := by
  have haux : ∀ (u : TTree) (a b : ℝ), (u.marksAux a b).length + 1 = u.leafCount := by
    intro u
    induction u with
    | leaf => intro a b; simp [TTree.marksAux, TTree.leafCount]
    | node l r ihl ihr =>
        intro a b
        rw [TTree.marksAux, TTree.leafCount]
        have h1 := ihl a ((a + b) / 2)
        have h2 := ihr ((a + b) / 2) b
        simp only [List.length_append, List.length_cons]
        omega
  show ((0 : ℝ) :: (t.marksAux 0 1 ++ [1])).length = t.leafCount + 1
  have := haux t 0 1
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

lemma one_le_leafCount' (t : TTree) : 1 ≤ t.leafCount := by
  induction t with
  | leaf => simp [TTree.leafCount]
  | node l r ihl ihr => rw [TTree.leafCount]; omega

lemma two_le_marks_length (t : TTree) : 2 ≤ t.marks.length := by
  have := marks_length_eq t
  have := one_le_leafCount' t
  omega

lemma marks_getD_zero (t : TTree) : t.marks.getD 0 0 = 0 := rfl

lemma getD_getLast : ∀ (xs : List ℝ) (v : ℝ), xs.getLast? = some v →
    xs.getD (xs.length - 1) 0 = v := by
  intro xs
  induction xs with
  | nil => intro v h; simp at h
  | cons x rest ih =>
      intro v h
      cases rest with
      | nil =>
          have hxv : x = v := by simpa using h
          simp [hxv]
      | cons y t =>
          have h' : (y :: t).getLast? = some v := by
            rw [List.getLast?_cons_cons] at h; exact h
          have hrec := ih v h'
          show (x :: y :: t).getD (t.length + 1) 0 = v
          rw [List.getD_cons_succ]
          simpa using hrec

lemma marks_getD_last (t : TTree) : t.marks.getD (t.marks.length - 1) 0 = 1 := by
  refine getD_getLast _ 1 ?_
  show ((0 : ℝ) :: (t.marksAux 0 1 ++ [1])).getLast? = some 1
  rw [← List.cons_append,
    List.getLast?_append_of_ne_nil _ (by simp : ([(1 : ℝ)] : List ℝ) ≠ [])]
  rfl

/-! ### Every point of `[0,1]` lies in one of the pieces -/

lemma exists_piece (t : TTree) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j, j + 1 < t.marks.length ∧ t.marks.getD j 0 ≤ z ∧ z ≤ t.marks.getD (j + 1) 0 := by
  classical
  set xs := t.marks with hxs
  set n : ℕ := xs.length - 2 with hn
  have hlen : 2 ≤ xs.length := two_le_marks_length t
  set P : ℕ → Prop := fun j => xs.getD j 0 ≤ z with hP
  have hP0 : P 0 := by
    show xs.getD 0 0 ≤ z
    rw [hxs, marks_getD_zero]
    exact hz.1
  have hjle : Nat.findGreatest P n ≤ n := Nat.findGreatest_le n
  have hjP : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le n) hP0
  refine ⟨Nat.findGreatest P n, by omega, hjP, ?_⟩
  rcases Nat.lt_or_ge (Nat.findGreatest P n) n with hlt | hge
  · -- not the last piece: `j + 1` fails the predicate
    have hnot : ¬ P (Nat.findGreatest P n + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
    simp only [hP, not_le] at hnot
    exact le_of_lt hnot
  · -- the last piece: its right endpoint is `1`
    have hidx : Nat.findGreatest P n + 1 = xs.length - 1 := by omega
    rw [hidx, hxs, marks_getD_last]
    exact hz.2

/-! ### An element is determined by its diagram -/

lemma affine_eq_of_endpoints {u v z p q p' q' : ℝ} (huv : u < v)
    (h1 : p * u + q = p' * u + q') (h2 : p * v + q = p' * v + q') :
    p * z + q = p' * z + q' := by
  have hpp : (p - p') * (u - v) = 0 := by linear_combination h1 - h2
  have hp : p = p' := by
    rcases mul_eq_zero.mp hpp with h | h
    · linarith
    · exfalso; linarith
  have hq : q = q' := by rw [hp] at h1; linarith
  rw [hp, hq]

lemma represents_unique {d : TreeDiagram} {f g : UI ≃o UI}
    (hf : Represents d f) (hg : Represents d g) : f = g := by
  obtain ⟨-, hfA, hfM⟩ := hf
  obtain ⟨-, hgA, hgM⟩ := hg
  have hfA' : AffineOnPieces (extend f) d.dom.marks := hfA
  have hgA' : AffineOnPieces (extend g) d.dom.marks := hgA
  have hmap : ∀ i, i < d.dom.marks.length →
      extend f (d.dom.marks.getD i 0) = extend g (d.dom.marks.getD i 0) := by
    intro i hi
    have e1 : (d.dom.marks.map (extend f)).getD i 0 = d.ran.marks.getD i 0 := by rw [hfM]
    have e2 : (d.dom.marks.map (extend g)).getD i 0 = d.ran.marks.getD i 0 := by rw [hgM]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      ← List.getD_eq_getElem _ _ hi] at e1 e2
    rw [e1, e2]
  -- equal on `[0,1]`, hence equal
  have hpt : ∀ w : UI, (f w : ℝ) = (g w : ℝ) := by
    intro w
    obtain ⟨j, hj, hj1, hj2⟩ := exists_piece d.dom w.2
    obtain ⟨p, q, hpq⟩ := chain_getD _ hfA' j hj
    obtain ⟨p', q', hpq'⟩ := chain_getD _ hgA' j hj
    have hlt := marks_getD_lt d.dom hj
    have E1 := hmap j (by omega)
    have E2 := hmap (j + 1) (by omega)
    rw [hpq _ ⟨le_refl _, le_of_lt hlt⟩, hpq' _ ⟨le_refl _, le_of_lt hlt⟩] at E1
    rw [hpq _ ⟨le_of_lt hlt, le_refl _⟩, hpq' _ ⟨le_of_lt hlt, le_refl _⟩] at E2
    have key : extend f (w : ℝ) = extend g (w : ℝ) := by
      rw [hpq _ ⟨hj1, hj2⟩, hpq' _ ⟨hj1, hj2⟩]
      exact affine_eq_of_endpoints hlt E1 E2
    rw [extend_apply, extend_apply, extendFun_of_mem _ w.2, extendFun_of_mem _ w.2] at key
    have : (⟨(w : ℝ), w.2⟩ : UI) = w := rfl
    rw [this] at key
    exact key
  ext w
  exact hpt w

end CannonFloydParry

namespace CannonFloydParry

/-! ### The two generators lie in `F` -/

lemma coe_mapA (z : UI) : (mapA z : ℝ) = aFun (z : ℝ) := by
  rw [mapA, restrict_coe]; rfl

lemma coe_mapB (z : UI) : (mapB z : ℝ) = bFun (z : ℝ) := by
  rw [mapB, restrict_coe]; rfl

lemma isThompson_mapA : IsThompson mapA := by
  refine ⟨{0, 1/2, 3/4, 1}, ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num⟩
    · exact ⟨1, 1, by norm_num⟩
    · exact ⟨3, 2, by norm_num⟩
    · exact ⟨1, 0, by norm_num⟩
  · intro x y hxy hgap
    rw [Set.eq_empty_iff_forall_notMem] at hgap
    have hb : ∀ b : ℝ, b ∈ ({0, 1/2, 3/4, 1} : Finset ℝ) →
        b ≤ (x : ℝ) ∨ (y : ℝ) ≤ b := by
      intro b hbm
      by_contra hc
      push_neg at hc
      exact hgap b ⟨⟨hc.1, hc.2⟩, by exact_mod_cast hbm⟩
    have h0 := hb 0 (by simp)
    have h1 := hb (1/2) (by simp)
    have h2 := hb (3/4) (by simp)
    have h3 := hb 1 (by simp)
    rcases h0 with h0 | h0
    · rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · rcases h3 with h3 | h3
          · refine ⟨0, 0, fun z hz => ?_⟩
            rw [coe_mapA, aFun_of_one_le (by linarith [hz.1])]; norm_num
          · refine ⟨1, -1, fun z hz => ?_⟩
            rw [coe_mapA, aFun_of_mem3 (by linarith [hz.1]) (by linarith [hz.2]), zpow_one]
            ring
        · refine ⟨0, -(1/4), fun z hz => ?_⟩
          rw [coe_mapA, aFun_of_mem2 (by linarith [hz.1]) (by linarith [hz.2]), zpow_zero]
          ring
      · refine ⟨-1, 0, fun z hz => ?_⟩
        rw [coe_mapA, aFun_of_mem1 (by linarith [hz.1]) (by linarith [hz.2]),
          zpow_neg, zpow_one]
        ring
    · refine ⟨0, 0, fun z hz => ?_⟩
      rw [coe_mapA, aFun_of_le_zero (by linarith [hz.2])]; norm_num

lemma isThompson_mapB : IsThompson mapB := by
  refine ⟨{0, 1/2, 3/4, 7/8, 1}, ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num⟩
    · exact ⟨1, 1, by norm_num⟩
    · exact ⟨3, 2, by norm_num⟩
    · exact ⟨7, 3, by norm_num⟩
    · exact ⟨1, 0, by norm_num⟩
  · intro x y hxy hgap
    rw [Set.eq_empty_iff_forall_notMem] at hgap
    have hb : ∀ b : ℝ, b ∈ ({0, 1/2, 3/4, 7/8, 1} : Finset ℝ) →
        b ≤ (x : ℝ) ∨ (y : ℝ) ≤ b := by
      intro b hbm
      by_contra hc
      push_neg at hc
      exact hgap b ⟨⟨hc.1, hc.2⟩, by exact_mod_cast hbm⟩
    have h0 := hb 0 (by simp)
    have h1 := hb (1/2) (by simp)
    have h2 := hb (3/4) (by simp)
    have h3 := hb (7/8) (by simp)
    have h4 := hb 1 (by simp)
    rcases h0 with h0 | h0
    · rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · rcases h3 with h3 | h3
          · rcases h4 with h4 | h4
            · refine ⟨0, 0, fun z hz => ?_⟩
              rw [coe_mapB, bFun_of_one_le (by linarith [hz.1])]; norm_num
            · refine ⟨1, -1, fun z hz => ?_⟩
              rw [coe_mapB, bFun_of_mem3 (by linarith [hz.1]) (by linarith [hz.2]), zpow_one]
              ring
          · refine ⟨0, -(1/8), fun z hz => ?_⟩
            rw [coe_mapB, bFun_of_mem2 (by linarith [hz.1]) (by linarith [hz.2]), zpow_zero]
            ring
        · refine ⟨-1, 1/4, fun z hz => ?_⟩
          rw [coe_mapB, bFun_of_mem1 (by linarith [hz.1]) (by linarith [hz.2]),
            zpow_neg, zpow_one]
          ring
      · refine ⟨0, 0, fun z hz => ?_⟩
        rw [coe_mapB, bFun_of_le_half (by linarith [hz.2]), zpow_zero]; ring
    · refine ⟨0, 0, fun z hz => ?_⟩
      rw [coe_mapB, bFun_of_le_half (by linarith [hz.2]), zpow_zero]; ring

lemma mapA_mem_F : mapA ∈ F := mem_F_of_isThompson isThompson_mapA

lemma mapB_mem_F : mapB ∈ F := mem_F_of_isThompson isThompson_mapB

/-! ### Affineness on the pieces, for the two rotations -/

lemma extendA_affine1 : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
    extend mapA z = (1 / 2) * z + 0 := by
  intro z hz; rw [extend_mapA]; exact aFun_affine1 z hz

lemma extendA_affine2 : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
    extend mapA z = 1 * z + (-(1 / 4)) := by
  intro z hz; rw [extend_mapA]; exact aFun_affine2 z hz

lemma extendA_affine3 : ∀ z ∈ Set.Icc (3 / 4 : ℝ) 1,
    extend mapA z = 2 * z + (-1) := by
  intro z hz; rw [extend_mapA]; exact aFun_affine3 z hz

lemma affineOnPieces_rotA (l x y : TTree) :
    AffineOnPieces (extend mapA) (TTree.node l (TTree.node x y)).marks := by
  have CB1 := isChain_affine_block l 0 (1 / 2) (1 / 2) 0 (by norm_num) extendA_affine1
  have CB2 := isChain_affine_block x (1 / 2) (3 / 4) 1 (-(1 / 4)) (by norm_num) extendA_affine2
  have CB3 := isChain_affine_block y (3 / 4) 1 2 (-1) (by norm_num) extendA_affine3
  have G1 := List.IsChain.append_overlap
    (R := fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapA z = p' * z + q')
    (l₁ := (0 : ℝ) :: l.marksAux 0 (1 / 2))
    (l₂ := [(1 / 2 : ℝ)])
    (l₃ := x.marksAux (1 / 2) (3 / 4) ++ [(3 / 4 : ℝ)])
    (by simpa using CB1) (by simpa using CB2) (by simp)
  have G2 := List.IsChain.append_overlap
    (R := fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapA z = p' * z + q')
    (l₁ := ((0 : ℝ) :: l.marksAux 0 (1 / 2)) ++ [(1 / 2 : ℝ)] ++ x.marksAux (1 / 2) (3 / 4))
    (l₂ := [(3 / 4 : ℝ)])
    (l₃ := y.marksAux (3 / 4) 1 ++ [(1 : ℝ)])
    (by simpa using G1) (by simpa using CB3) (by simp)
  show List.IsChain (fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapA z = p' * z + q')
    ((0 : ℝ) :: ((TTree.node l (TTree.node x y)).marksAux 0 1 ++ [1]))
  rw [marksAux_rotA_dom]
  simpa using G2

lemma extendB_affine0 : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), extend mapB z = 1 * z + 0 := by
  intro z hz; rw [extend_mapB]; exact bFun_affine0 z hz

lemma extendB_affine1 : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
    extend mapB z = (1 / 2) * z + (1 / 4) := by
  intro z hz; rw [extend_mapB]; exact bFun_affine1 z hz

lemma extendB_affine2 : ∀ z ∈ Set.Icc (3 / 4 : ℝ) (7 / 8),
    extend mapB z = 1 * z + (-(1 / 8)) := by
  intro z hz; rw [extend_mapB]; exact bFun_affine2 z hz

lemma extendB_affine3 : ∀ z ∈ Set.Icc (7 / 8 : ℝ) 1, extend mapB z = 2 * z + (-1) := by
  intro z hz; rw [extend_mapB]; exact bFun_affine3 z hz

lemma affineOnPieces_rotB (w l x y : TTree) :
    AffineOnPieces (extend mapB) (TTree.node w (TTree.node l (TTree.node x y))).marks := by
  have CB0 := isChain_affine_block w 0 (1 / 2) 1 0 (by norm_num) extendB_affine0
  have CB1 := isChain_affine_block l (1 / 2) (3 / 4) (1 / 2) (1 / 4) (by norm_num)
    extendB_affine1
  have CB2 := isChain_affine_block x (3 / 4) (7 / 8) 1 (-(1 / 8)) (by norm_num) extendB_affine2
  have CB3 := isChain_affine_block y (7 / 8) 1 2 (-1) (by norm_num) extendB_affine3
  have G1 := List.IsChain.append_overlap
    (R := fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapB z = p' * z + q')
    (l₁ := (0 : ℝ) :: w.marksAux 0 (1 / 2))
    (l₂ := [(1 / 2 : ℝ)])
    (l₃ := l.marksAux (1 / 2) (3 / 4) ++ [(3 / 4 : ℝ)])
    (by simpa using CB0) (by simpa using CB1) (by simp)
  have G2 := List.IsChain.append_overlap
    (R := fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapB z = p' * z + q')
    (l₁ := ((0 : ℝ) :: w.marksAux 0 (1 / 2)) ++ [(1 / 2 : ℝ)] ++ l.marksAux (1 / 2) (3 / 4))
    (l₂ := [(3 / 4 : ℝ)])
    (l₃ := x.marksAux (3 / 4) (7 / 8) ++ [(7 / 8 : ℝ)])
    (by simpa using G1) (by simpa using CB2) (by simp)
  have G3 := List.IsChain.append_overlap
    (R := fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapB z = p' * z + q')
    (l₁ := ((0 : ℝ) :: w.marksAux 0 (1 / 2)) ++ [(1 / 2 : ℝ)] ++ l.marksAux (1 / 2) (3 / 4)
      ++ [(3 / 4 : ℝ)] ++ x.marksAux (3 / 4) (7 / 8))
    (l₂ := [(7 / 8 : ℝ)])
    (l₃ := y.marksAux (7 / 8) 1 ++ [(1 : ℝ)])
    (by simpa using G2) (by simpa using CB3) (by simp)
  show List.IsChain (fun u v => ∃ p' q' : ℝ, ∀ z ∈ Set.Icc u v, extend mapB z = p' * z + q')
    ((0 : ℝ) :: ((TTree.node w (TTree.node l (TTree.node x y))).marksAux 0 1 ++ [1]))
  rw [marksAux_rotB_dom]
  simpa using G3

/-! ### The two rotations, as tree diagrams -/

lemma leafCount_rotA (l x y : TTree) :
    (TTree.node l (TTree.node x y)).leafCount = (TTree.node (TTree.node l x) y).leafCount := by
  simp only [TTree.leafCount]; omega

lemma leafCount_rotB (w l x y : TTree) :
    (TTree.node w (TTree.node l (TTree.node x y))).leafCount
      = (TTree.node w (TTree.node (TTree.node l x) y)).leafCount := by
  simp only [TTree.leafCount]; omega

lemma represents_rotA (l x y : TTree) :
    Represents ⟨TTree.node l (TTree.node x y), TTree.node (TTree.node l x) y,
      leafCount_rotA l x y⟩ mapA :=
  ⟨mapA_mem_F, affineOnPieces_rotA l x y, marks_rotA l x y⟩

lemma represents_rotB (w l x y : TTree) :
    Represents ⟨TTree.node w (TTree.node l (TTree.node x y)),
      TTree.node w (TTree.node (TTree.node l x) y), leafCount_rotB w l x y⟩ mapB :=
  ⟨mapB_mem_F, affineOnPieces_rotB w l x y, marks_rotB w l x y⟩

end CannonFloydParry

namespace CannonFloydParry

/-! ### The identity and inverses, as tree diagrams -/

lemma extend_one_apply (z : ℝ) : extend (1 : UI ≃o UI) z = z := by
  by_cases h : z ∈ Set.Icc (0 : ℝ) 1
  · rw [extend_apply, extendFun_of_mem _ h]; rfl
  · rw [extend_apply, extendFun_of_notMem _ h]

lemma coe_extend_one : (⇑(extend (1 : UI ≃o UI)) : ℝ → ℝ) = id := funext extend_one_apply

lemma represents_id (t : TTree) : Represents ⟨t, t, rfl⟩ (1 : UI ≃o UI) := by
  refine ⟨one_mem F, ?_, ?_⟩
  · show AffineOnPieces (extend (1 : UI ≃o UI)) t.marks
    refine isChain_of_pairs _ ?_
    intro u _ v _
    exact ⟨1, 0, fun z _ => by rw [extend_one_apply]; ring⟩
  · show t.marks.map (extend (1 : UI ≃o UI)) = t.marks
    rw [coe_extend_one, List.map_id]

lemma inv_eq_symm (f : UI ≃o UI) : f⁻¹ = f.symm := rfl

lemma extend_inv_apply (f : UI ≃o UI) (z : ℝ) : extend f⁻¹ (extend f z) = z := by
  show extendFun (⇑(f⁻¹)) (extendFun (⇑f) z) = z
  rw [inv_eq_symm]
  exact extendFun_left_inv f z

lemma extend_apply_inv (f : UI ≃o UI) (z : ℝ) : extend f (extend f⁻¹ z) = z := by
  show extendFun (⇑f) (extendFun (⇑(f⁻¹)) z) = z
  rw [inv_eq_symm]
  have h := extendFun_left_inv f.symm z
  rw [OrderIso.symm_symm] at h
  exact h

lemma represents_inv {R S : TTree} (h : R.leafCount = S.leafCount) {f : UI ≃o UI}
    (hf : Represents ⟨R, S, h⟩ f) : Represents ⟨S, R, h.symm⟩ f⁻¹ := by
  obtain ⟨hF, hA, hM⟩ := hf
  have hA' : AffineOnPieces (extend f) R.marks := hA
  have hM' : R.marks.map (extend f) = S.marks := hM
  have hlen : R.marks.length = S.marks.length := by
    rw [marks_length_eq, marks_length_eq, h]
  have hmapj : ∀ i, i < R.marks.length →
      extend f (R.marks.getD i 0) = S.marks.getD i 0 := by
    intro i hi
    have e : (R.marks.map (extend f)).getD i 0 = S.marks.getD i 0 := by rw [hM']
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      ← List.getD_eq_getElem _ _ hi] at e
    exact e
  have hinvj : ∀ i, i < R.marks.length →
      extend f⁻¹ (S.marks.getD i 0) = R.marks.getD i 0 := by
    intro i hi
    rw [← hmapj i hi, extend_inv_apply]
  refine ⟨inv_mem hF, ?_, ?_⟩
  · -- the inverse of an affine map is affine
    show AffineOnPieces (extend f⁻¹) S.marks
    refine getD_chain _ ?_
    intro j hj
    have hjR : j + 1 < R.marks.length := by rw [hlen]; exact hj
    obtain ⟨p, q, hpq⟩ := chain_getD _ hA' j hjR
    have hltR := marks_getD_lt R hjR
    have hltS := marks_getD_lt S hj
    have E1 : p * R.marks.getD j 0 + q = S.marks.getD j 0 := by
      rw [← hpq _ ⟨le_refl _, le_of_lt hltR⟩]; exact hmapj j (by omega)
    have E2 : p * R.marks.getD (j + 1) 0 + q = S.marks.getD (j + 1) 0 := by
      rw [← hpq _ ⟨le_of_lt hltR, le_refl _⟩]; exact hmapj (j + 1) (by omega)
    have hp : 0 < p := by
      rcases lt_trichotomy 0 p with h | h | h
      · exact h
      · exfalso; nlinarith [hltR, hltS, E1, E2]
      · exfalso; nlinarith [hltR, hltS, E1, E2]
    refine ⟨1 / p, -(q / p), ?_⟩
    intro w hw
    -- `extend f⁻¹ w` lies in the corresponding piece of the domain partition
    have hz1 : R.marks.getD j 0 ≤ extend f⁻¹ w := by
      have hmono := (extend f⁻¹).monotone hw.1
      rwa [hinvj j (by omega)] at hmono
    have hz2 : extend f⁻¹ w ≤ R.marks.getD (j + 1) 0 := by
      have hmono := (extend f⁻¹).monotone hw.2
      rwa [hinvj (j + 1) (by omega)] at hmono
    have hval : p * (extend f⁻¹ w) + q = w := by
      rw [← hpq _ ⟨hz1, hz2⟩, extend_apply_inv]
    field_simp
    linarith
  · -- the marks come back
    show S.marks.map (extend f⁻¹) = R.marks
    rw [← hM', List.map_map]
    have : (fun z => extend f⁻¹ (extend f z)) = (id : ℝ → ℝ) :=
      funext fun z => extend_inv_apply f z
    rw [show (⇑(extend f⁻¹) ∘ ⇑(extend f) : ℝ → ℝ) = id from this, List.map_id]

/-! ### Spines: a sequence of left subtrees hanging off the right side -/

def spine : List TTree → TTree → TTree
  | [], T => T
  | w :: ws, T => TTree.node w (spine ws T)

lemma leafCount_spine_rot (ws : List TTree) (l x y : TTree) :
    (spine ws (TTree.node l (TTree.node x y))).leafCount
      = (spine ws (TTree.node (TTree.node l x) y)).leafCount := by
  induction ws with
  | nil => exact leafCount_rotA l x y
  | cons w ws ih => rw [spine, spine, TTree.leafCount, TTree.leafCount, ih]

/-! ### Words -/

lemma wordFrom_incrHead (i : ℕ) (a : ℕ) (as : List ℕ) :
    wordFrom i (TTree.incrHead (a :: as)) = X i * wordFrom i (a :: as) := by
  rw [TTree.incrHead, wordFrom, wordFrom, pow_succ']
  group

lemma wordFrom_append : ∀ (as bs : List ℕ) (i : ℕ),
    wordFrom i (as ++ bs) = wordFrom i as * wordFrom (i + as.length) bs := by
  intro as
  induction as with
  | nil => intro bs i; rw [List.nil_append, wordFrom]; simp
  | cons a as ih =>
      intro bs i
      have hidx : i + 1 + as.length = i + (a :: as).length := by
        simp only [List.length_cons]; omega
      rw [List.cons_append, wordFrom, wordFrom, ih bs (i + 1), mul_assoc, hidx]

lemma wordFrom_replicate_zero : ∀ (m i : ℕ) (cs : List ℕ),
    wordFrom i (List.replicate m 0 ++ cs) = wordFrom (i + m) cs := by
  intro m
  induction m with
  | zero => intro i cs; simp
  | succ m ih =>
      intro i cs
      rw [List.replicate_succ, List.cons_append, wordFrom, pow_zero, one_mul, ih (i + 1) cs]
      congr 1
      omega

end CannonFloydParry

namespace CannonFloydParry

/-! ### Composition of tree diagrams (the source's rule on p. 222) -/

lemma getD_map {l : List ℝ} {g : ℝ → ℝ} {i : ℕ} (hi : i < l.length) :
    (l.map g).getD i 0 = g (l.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
    List.getElem_map]

lemma extend_mul_apply (f g : UI ≃o UI) (z : ℝ) :
    extend (g * f) z = extend g (extend f z) := by
  by_cases h : z ∈ Set.Icc (0 : ℝ) 1
  · have h1 : extend f z = ((f ⟨z, h⟩ : UI) : ℝ) := by
      rw [extend_apply, extendFun_of_mem _ h]
    have h2 : ((f ⟨z, h⟩ : UI) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (f ⟨z, h⟩).2
    rw [h1, extend_apply (g * f) z, extend_apply g ((f ⟨z, h⟩ : UI) : ℝ),
      extendFun_of_mem _ h, extendFun_of_mem _ h2]
    rfl
  · have h1 : extend f z = z := by rw [extend_apply, extendFun_of_notMem _ h]
    rw [h1, extend_apply (g * f) z, extend_apply g z, extendFun_of_notMem _ h,
      extendFun_of_notMem _ h]

lemma represents_mul {Q R S : TTree} {f g : UI ≃o UI}
    (hQR : Q.leafCount = R.leafCount) (hRS : R.leafCount = S.leafCount)
    (hf : Represents ⟨Q, R, hQR⟩ f) (hg : Represents ⟨R, S, hRS⟩ g) :
    Represents ⟨Q, S, hQR.trans hRS⟩ (g * f) := by
  obtain ⟨hfF, hfA, hfM⟩ := hf
  obtain ⟨hgF, hgA, hgM⟩ := hg
  have hfA' : AffineOnPieces (extend f) Q.marks := hfA
  have hgA' : AffineOnPieces (extend g) R.marks := hgA
  have hfM' : Q.marks.map (extend f) = R.marks := hfM
  have hgM' : R.marks.map (extend g) = S.marks := hgM
  have hlenQR : Q.marks.length = R.marks.length := by
    rw [marks_length_eq, marks_length_eq, hQR]
  have hmapj : ∀ i, i < Q.marks.length → extend f (Q.marks.getD i 0) = R.marks.getD i 0 := by
    intro i hi
    have h : (Q.marks.map (extend f)).getD i 0 = R.marks.getD i 0 := by rw [hfM']
    rw [getD_map hi] at h
    exact h
  refine ⟨mul_mem hgF hfF, ?_, ?_⟩
  · show AffineOnPieces (extend (g * f)) Q.marks
    refine getD_chain _ ?_
    intro j hj
    obtain ⟨a, c, hac⟩ := chain_getD _ hfA' j hj
    obtain ⟨a', c', hac'⟩ := chain_getD _ hgA' j (by rw [← hlenQR]; exact hj)
    refine ⟨a' * a, a' * c + c', ?_⟩
    intro z hz
    have hfz : extend f z ∈ Set.Icc (R.marks.getD j 0) (R.marks.getD (j + 1) 0) := by
      constructor
      · rw [← hmapj j (by omega)]
        exact (extend f).monotone hz.1
      · rw [← hmapj (j + 1) (by omega)]
        exact (extend f).monotone hz.2
    rw [extend_mul_apply, hac' _ hfz, hac _ hz]
    ring
  · show Q.marks.map (extend (g * f)) = S.marks
    calc Q.marks.map (extend (g * f))
        = Q.marks.map (fun z => extend g (extend f z)) := by
          refine List.map_congr_left ?_
          intro x _
          exact extend_mul_apply f g x
      _ = (Q.marks.map (extend f)).map (extend g) := by rw [List.map_map]; rfl
      _ = R.marks.map (extend g) := by rw [hfM']
      _ = S.marks := hgM'

/-! ### `Xₘ` is the rotation `m` steps down the right side

`X₀ = A` rotates at the root and `X₁ = B` one step down; the recursion
`X_{m+2} = A⁻¹ X_{m+1} A` then pushes the rotation one step further each time, because `A` itself
turns a spine `w₀, w₁, …` into the spine `⟨w₀,w₁⟩, …`, one shorter. -/

lemma X_succ_succ (n : ℕ) : X (n + 2) = mapA⁻¹ * X (n + 1) * mapA := by
  show (mapA ^ (n + 1))⁻¹ * mapB * mapA ^ (n + 1)
      = mapA⁻¹ * ((mapA ^ n)⁻¹ * mapB * mapA ^ n) * mapA
  rw [pow_succ]
  group

lemma represents_X : ∀ (m : ℕ) (ws : List TTree), ws.length = m → ∀ (l x y : TTree),
    Represents ⟨spine ws (TTree.node l (TTree.node x y)),
      spine ws (TTree.node (TTree.node l x) y), leafCount_spine_rot ws l x y⟩ (X m) := by
  intro m
  induction m with
  | zero =>
      intro ws hws l x y
      obtain rfl : ws = [] := List.length_eq_zero_iff.mp hws
      exact represents_rotA l x y
  | succ m ih =>
      intro ws hws l x y
      obtain ⟨w, ws', rfl⟩ : ∃ w ws', ws = w :: ws' := by
        cases ws with
        | nil => exact absurd hws (by simp)
        | cons w ws' => exact ⟨w, ws', rfl⟩
      have hws' : ws'.length = m := by simpa using hws
      cases m with
      | zero =>
          obtain rfl : ws' = [] := List.length_eq_zero_iff.mp hws'
          rw [X_one]
          exact represents_rotB w l x y
      | succ n =>
          obtain ⟨w1, ws'', rfl⟩ : ∃ w1 ws'', ws' = w1 :: ws'' := by
            cases ws' with
            | nil => exact absurd hws' (by simp)
            | cons w1 ws'' => exact ⟨w1, ws'', rfl⟩
          have hws'' : ws''.length = n := by simpa using hws'
          -- the three stages: `A`, then `X (n+1)` on a spine one shorter, then `A⁻¹`
          have hA1 := represents_rotA w w1 (spine ws'' (TTree.node l (TTree.node x y)))
          have hA2 := represents_rotA w w1 (spine ws'' (TTree.node (TTree.node l x) y))
          have hX := ih (TTree.node w w1 :: ws'') (by simpa using hws'') l x y
          have hA2' := represents_inv _ hA2
          have step1 := represents_mul _ _ hA1 hX
          have step2 := represents_mul _ _ step1 hA2'
          rw [X_succ_succ, mul_assoc]
          exact step2

end CannonFloydParry

namespace CannonFloydParry

/-! ### Exponents of a spine, and of a rotation -/

lemma leftRuns_ne_nil' (t : TTree) : t.leftRuns ≠ [] := by
  induction t with
  | leaf => simp [TTree.leftRuns]
  | node l r ihl ihr =>
      rw [TTree.leftRuns]
      cases hl : l.leftRuns with
      | nil => exact absurd hl ihl
      | cons a as => simp [TTree.incrHead]

lemma exponents_ne_nil (t : TTree) : t.exponents ≠ [] := by
  induction t with
  | leaf => simp [TTree.exponents]
  | node l r _ ihr =>
      rw [TTree.exponents]
      simpa using fun _ => ihr

lemma incrHead_append {as bs : List ℕ} (h : as ≠ []) :
    TTree.incrHead (as ++ bs) = TTree.incrHead as ++ bs := by
  cases as with
  | nil => exact absurd rfl h
  | cons a as => rfl

lemma sum_incrHead {as : List ℕ} (h : as ≠ []) :
    (TTree.incrHead as).sum = as.sum + 1 := by
  cases as with
  | nil => exact absurd rfl h
  | cons a as => simp [TTree.incrHead]; omega

/-- Rotating at the root increments the first exponent and leaves the rest alone. -/
lemma exponents_rot (l x y : TTree) :
    (TTree.node (TTree.node l x) y).exponents
      = TTree.incrHead (TTree.node l (TTree.node x y)).exponents := by
  have e1 : (TTree.node (TTree.node l x) y).exponents
      = (TTree.incrHead l.leftRuns ++ x.leftRuns) ++ y.exponents := by
    rw [TTree.exponents, TTree.leftRuns]
  have e2 : (TTree.node l (TTree.node x y)).exponents
      = l.leftRuns ++ (x.leftRuns ++ y.exponents) := by
    rw [TTree.exponents, TTree.exponents]
  rw [e1, e2, incrHead_append (leftRuns_ne_nil' l), List.append_assoc]

lemma exponents_spine_replicate : ∀ (m : ℕ) (T : TTree),
    (spine (List.replicate m TTree.leaf) T).exponents = List.replicate m 0 ++ T.exponents := by
  intro m
  induction m with
  | zero => intro T; simp [spine]
  | succ m ih =>
      intro T
      rw [List.replicate_succ, spine, TTree.exponents, ih T, List.replicate_succ]
      simp [TTree.leftRuns]

/-! ### Trees with all exponents zero are the right combs -/

lemma getD_memN {xs : List ℕ} {j : ℕ} (h : j < xs.length) : xs.getD j 0 ∈ xs := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

lemma leftRuns_getD_zero_node' (l r : TTree) : 0 < (TTree.node l r).leftRuns.getD 0 0 := by
  rw [TTree.leftRuns]
  cases hl : l.leftRuns with
  | nil => exact absurd hl (leftRuns_ne_nil' l)
  | cons a as =>
      rw [TTree.incrHead]
      simp

lemma comb_succ (n : ℕ) : TTree.comb (n + 1) = TTree.node TTree.leaf (TTree.comb n) := rfl

lemma leafCount_comb : ∀ n : ℕ, (TTree.comb n).leafCount = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [comb_succ, TTree.leafCount, ih]
      simp only [TTree.leafCount]
      omega

lemma eq_comb_of_sum_eq_zero : ∀ (R : TTree), R.exponents.sum = 0 →
    R = TTree.comb (R.leafCount - 1) := by
  intro R
  induction R with
  | leaf => intro _; rfl
  | node l r ihl ihr =>
      intro hsum
      rw [TTree.exponents, List.sum_append] at hsum
      have h1 : l.leftRuns.sum = 0 := by omega
      have h2 : r.exponents.sum = 0 := by omega
      have hl : l = TTree.leaf := by
        cases l with
        | leaf => rfl
        | node a b =>
            exfalso
            have hpos := leftRuns_getD_zero_node' a b
            have hmem : (TTree.node a b).leftRuns.getD 0 0 ∈ (TTree.node a b).leftRuns := by
              refine getD_memN ?_
              have := leftRuns_ne_nil' (TTree.node a b)
              exact List.length_pos_iff.mpr this
            have hle : (TTree.node a b).leftRuns.getD 0 0 ≤ (TTree.node a b).leftRuns.sum :=
              List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
            omega
      subst hl
      obtain ⟨k, hk⟩ : ∃ k, r.leafCount = k + 1 := ⟨r.leafCount - 1, by
        have := one_le_leafCount' r; omega⟩
      have hr : r = TTree.comb k := by
        have hrec := ihr h2
        rwa [hk, Nat.add_sub_cancel] at hrec
      have hlc : (TTree.node TTree.leaf r).leafCount - 1 = k + 1 := by
        rw [TTree.leafCount, TTree.leafCount, hk]
        omega
      rw [hlc, comb_succ, ← hr]

/-! ### A tree with a positive exponent is a spine over a rotatable node -/

lemma exists_spine_rot : ∀ (R : TTree), 0 < R.exponents.sum →
    ∃ (m : ℕ) (l x y : TTree),
      R = spine (List.replicate m TTree.leaf) (TTree.node (TTree.node l x) y) := by
  intro R
  induction R with
  | leaf => intro h; exfalso; simp [TTree.exponents] at h
  | node l r ihl ihr =>
      intro h
      cases l with
      | leaf =>
          have hr : 0 < r.exponents.sum := by
            rw [TTree.exponents, TTree.leftRuns, List.sum_append] at h
            simpa using h
          obtain ⟨m, a, b, c, hrm⟩ := ihr hr
          exact ⟨m + 1, a, b, c, by rw [List.replicate_succ, spine, hrm]⟩
      | node a b => exact ⟨0, a, b, r, by simp [spine]⟩

/-! ### Words with total exponent zero are trivial -/

lemma wordFrom_of_sum_eq_zero : ∀ (cs : List ℕ), cs.sum = 0 → ∀ i, wordFrom i cs = 1 := by
  intro cs
  induction cs with
  | nil => intro _ i; rfl
  | cons c cs ih =>
      intro hsum i
      rw [List.sum_cons] at hsum
      have hc : c = 0 := by omega
      have hcs : cs.sum = 0 := by omega
      rw [wordFrom, hc, pow_zero, one_mul, ih hcs (i + 1)]

/-! ### The identity, on a diagram whose two trees happen to coincide -/

lemma represents_id_of_eq {R C : TTree} (h : R.leafCount = C.leafCount) (hRC : R = C) :
    Represents ⟨R, C, h⟩ (1 : UI ≃o UI) := by
  refine ⟨one_mem F, ?_, ?_⟩
  · show AffineOnPieces (extend (1 : UI ≃o UI)) R.marks
    refine isChain_of_pairs _ ?_
    intro u _ v _
    exact ⟨1, 0, fun z _ => by rw [extend_one_apply]; ring⟩
  · show R.marks.map (extend (1 : UI ≃o UI)) = C.marks
    rw [coe_extend_one, List.map_id, hRC]

/-! ### The induction of the source's proof: peel one rotation at a time -/

lemma represents_word_inv : ∀ (N : ℕ) (R : TTree) (n : ℕ)
    (hn : R.leafCount = (TTree.comb n).leafCount), R.exponents.sum ≤ N →
    Represents ⟨R, TTree.comb n, hn⟩ (word R.exponents)⁻¹ := by
  intro N
  induction N with
  | zero =>
      intro R n hn hle
      have hsum : R.exponents.sum = 0 := by omega
      have hw : word R.exponents = 1 := wordFrom_of_sum_eq_zero _ hsum 0
      have hcomb : R = TTree.comb n := by
        have h := eq_comb_of_sum_eq_zero R hsum
        rw [leafCount_comb] at hn
        rw [h]
        congr 1
        omega
      rw [hw, inv_one]
      exact represents_id_of_eq hn hcomb
  | succ N ih =>
      intro R n hn hle
      rcases Nat.eq_zero_or_pos R.exponents.sum with hz | hp
      · have hw : word R.exponents = 1 := wordFrom_of_sum_eq_zero _ hz 0
        have hcomb : R = TTree.comb n := by
          have h := eq_comb_of_sum_eq_zero R hz
          rw [leafCount_comb] at hn
          rw [h]
          congr 1
          omega
        rw [hw, inv_one]
        exact represents_id_of_eq hn hcomb
      · obtain ⟨m, l, x, y, rfl⟩ := exists_spine_rot R hp
        -- the tree one rotation back
        set N₁ : TTree := TTree.node l (TTree.node x y) with hN₁
        set N₂ : TTree := TTree.node (TTree.node l x) y with hN₂
        set R₀ : TTree := spine (List.replicate m TTree.leaf) N₁ with hR₀
        have hlc : R₀.leafCount = (spine (List.replicate m TTree.leaf) N₂).leafCount :=
          leafCount_spine_rot _ l x y
        -- exponents of the two spines
        obtain ⟨a, as, hNa⟩ := List.exists_cons_of_ne_nil (exponents_ne_nil N₁)
        have hE₂ : N₂.exponents = TTree.incrHead N₁.exponents := exponents_rot l x y
        have hER : (spine (List.replicate m TTree.leaf) N₂).exponents
            = List.replicate m 0 ++ TTree.incrHead N₁.exponents := by
          rw [exponents_spine_replicate, hE₂]
        have hER₀ : R₀.exponents = List.replicate m 0 ++ N₁.exponents :=
          exponents_spine_replicate m N₁
        -- the sum drops by one
        have hsum : (spine (List.replicate m TTree.leaf) N₂).exponents.sum
            = R₀.exponents.sum + 1 := by
          rw [hER, hER₀, List.sum_append, List.sum_append,
            sum_incrHead (exponents_ne_nil N₁)]
          omega
        -- the word gains a factor `X m` on the left
        have hword : word (spine (List.replicate m TTree.leaf) N₂).exponents
            = X m * word R₀.exponents := by
          rw [hER, hER₀]
          show wordFrom 0 (List.replicate m 0 ++ TTree.incrHead N₁.exponents)
              = X m * wordFrom 0 (List.replicate m 0 ++ N₁.exponents)
          rw [wordFrom_replicate_zero, wordFrom_replicate_zero, Nat.zero_add, hNa,
            wordFrom_incrHead]
        -- the rotation itself, and its inverse
        have hX : Represents ⟨R₀, spine (List.replicate m TTree.leaf) N₂, hlc⟩ (X m) :=
          represents_X m (List.replicate m TTree.leaf) (by simp) l x y
        have hXinv := represents_inv _ hX
        -- the inductive hypothesis, applied one rotation back
        have hn₀ : R₀.leafCount = (TTree.comb n).leafCount := by rw [hlc]; exact hn
        have hle₀ : R₀.exponents.sum ≤ N := by omega
        have hIH := ih R₀ n hn₀ hle₀
        have hcomp := represents_mul _ _ hXinv hIH
        rw [hword, mul_inv_rev]
        exact hcomp

/-- **Theorem 2.5, first statement.** -/
lemma represents_word_exponents {d : TreeDiagram} {f : UI ≃o UI} (h : Represents d f) :
    f = word d.ran.exponents * (word d.dom.exponents)⁻¹ := by
  have hdom : d.dom.leafCount = (TTree.comb (d.dom.leafCount - 1)).leafCount := by
    rw [leafCount_comb]
    have := one_le_leafCount' d.dom
    omega
  have hran : d.ran.leafCount = (TTree.comb (d.dom.leafCount - 1)).leafCount := by
    rw [← d.leaves_eq]; exact hdom
  have hR := represents_word_inv d.dom.exponents.sum d.dom _ hdom le_rfl
  have hS := represents_word_inv d.ran.exponents.sum d.ran _ hran le_rfl
  have hS' := represents_inv _ hS
  rw [inv_inv] at hS'
  have hcomp := represents_mul _ _ hR hS'
  exact represents_unique h hcomp

end CannonFloydParry

namespace CannonFloydParry

/-! ### Lengths -/

lemma one_le_leafCount (t : TTree) : 1 ≤ t.leafCount := by
  induction t with
  | leaf => simp [TTree.leafCount]
  | node l r ihl ihr => rw [TTree.leafCount]; omega

lemma incrHead_length (l : List ℕ) : (TTree.incrHead l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a as => rfl

lemma leftRuns_length (t : TTree) : t.leftRuns.length = t.leafCount := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
      rw [TTree.leftRuns, TTree.leafCount, List.length_append, incrHead_length, ihl, ihr]

lemma exponents_length (t : TTree) : t.exponents.length = t.leafCount := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
      rw [TTree.exponents, TTree.leafCount, List.length_append, leftRuns_length, ihr]

/-! ### Unfolding `caretAt` and `endsInCaret`

Both are defined by overlapping pattern matches, so they are unfolded here through `rfl`
equations rather than by rewriting with the definitions. -/

lemma caretAt_leaf (k : ℕ) : TTree.leaf.caretAt k = false := rfl

lemma caretAt_node (l r : TTree) (k : ℕ) :
    (TTree.node l r).caretAt k =
      if k + 1 < l.leafCount then l.caretAt k
      else if l.leafCount ≤ k then r.caretAt (k - l.leafCount)
      else (match l, r with
            | TTree.leaf, TTree.leaf => true
            | _, _ => false) := rfl

lemma caretAt_node_left {l r : TTree} {k : ℕ} (h : k + 1 < l.leafCount) :
    (TTree.node l r).caretAt k = l.caretAt k := by
  rw [caretAt_node, if_pos h]

lemma caretAt_node_right {l r : TTree} {k : ℕ} (h1 : ¬ (k + 1 < l.leafCount))
    (h2 : l.leafCount ≤ k) :
    (TTree.node l r).caretAt k = r.caretAt (k - l.leafCount) := by
  rw [caretAt_node, if_neg h1, if_pos h2]

lemma caretAt_node_straddle_false {l r : TTree} {k : ℕ} (h1 : ¬ (k + 1 < l.leafCount))
    (h2 : ¬ (l.leafCount ≤ k)) (h3 : l ≠ TTree.leaf ∨ r ≠ TTree.leaf) :
    (TTree.node l r).caretAt k = false := by
  rw [caretAt_node, if_neg h1, if_neg h2]
  cases l with
  | leaf =>
      cases r with
      | leaf => rcases h3 with h3 | h3 <;> exact absurd rfl h3
      | node c e => rfl
  | node a b =>
      cases r with
      | leaf => rfl
      | node c e => rfl

lemma caretAt_leaf_leaf_zero : (TTree.node TTree.leaf TTree.leaf).caretAt 0 = true := rfl

lemma endsInCaret_leaf : TTree.leaf.endsInCaret = false := rfl

lemma endsInCaret_leaf_leaf : (TTree.node TTree.leaf TTree.leaf).endsInCaret = true := rfl

lemma endsInCaret_right_leaf {l : TTree} (h : l ≠ TTree.leaf) :
    (TTree.node l TTree.leaf).endsInCaret = false := by
  cases l with
  | leaf => exact absurd rfl h
  | node a b => rfl

lemma endsInCaret_node_node (l a b : TTree) :
    (TTree.node l (TTree.node a b)).endsInCaret = (TTree.node a b).endsInCaret := by
  cases l with
  | leaf => rfl
  | node c e => rfl

/-! ### `incrHead` touches only the head -/

lemma incrHead_getD_zero {l : List ℕ} (h : l ≠ []) :
    (TTree.incrHead l).getD 0 0 = l.getD 0 0 + 1 := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as => rfl

lemma incrHead_getD_succ (l : List ℕ) (k : ℕ) :
    (TTree.incrHead l).getD (k + 1) 0 = l.getD (k + 1) 0 := by
  cases l with
  | nil => rfl
  | cons a as => rfl

/-! ### The first and last left-runs

The leftmost leaf of a node is a left child, so its run is positive; the rightmost leaf of any
tree is a right child (or the whole tree), so its run is zero. -/

lemma leftRuns_ne_nil (t : TTree) : t.leftRuns ≠ [] := by
  intro h
  have hlen := leftRuns_length t
  have := one_le_leafCount t
  rw [h] at hlen
  simp at hlen
  omega

lemma leftRuns_getD_zero_node (l r : TTree) : 0 < (TTree.node l r).leftRuns.getD 0 0 := by
  have hne : l.leftRuns ≠ [] := leftRuns_ne_nil l
  rw [TTree.leftRuns,
    List.getD_append _ _ _ _ (by rw [incrHead_length]; exact List.length_pos_iff.mpr hne),
    incrHead_getD_zero hne]
  omega

lemma leftRuns_getD_last (t : TTree) : t.leftRuns.getD (t.leafCount - 1) 0 = 0 := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
      have hm := one_le_leafCount l
      have hp := one_le_leafCount r
      have hlenL : (TTree.incrHead l.leftRuns).length = l.leafCount := by
        rw [incrHead_length, leftRuns_length]
      have hidx : (TTree.node l r).leafCount - 1 = l.leafCount + (r.leafCount - 1) := by
        rw [TTree.leafCount]; omega
      rw [TTree.leftRuns, hidx,
        List.getD_append_right _ _ _ _ (by rw [hlenL]; omega), hlenL]
      simpa using ihr

/-! ### Carets and left-runs

The `k`th and `(k+1)`th leaves are siblings exactly when the left-run from the `k`th is positive
and the run from the `(k+1)`th is zero: the first says the `k`th leaf is a left child, the second
that the `(k+1)`th is a right child, and adjacency then forces them to share a parent. -/

lemma caretAt_iff_leftRuns : ∀ (t : TTree) (k : ℕ),
    (t.caretAt k = true ↔ (0 < t.leftRuns.getD k 0 ∧ t.leftRuns.getD (k + 1) 0 = 0)) := by
  intro t
  induction t with
  | leaf =>
      intro k
      have h1 : (TTree.leaf.leftRuns).getD k 0 = 0 := by
        show ([0] : List ℕ).getD k 0 = 0
        cases k with
        | zero => rfl
        | succ k => rfl
      rw [caretAt_leaf, h1]
      constructor
      · intro h; exact Bool.noConfusion h
      · intro h; exact absurd h.1 (lt_irrefl 0)
  | node l r ihl ihr =>
      intro k
      have hm := one_le_leafCount l
      have hp := one_le_leafCount r
      have hlenL : (TTree.incrHead l.leftRuns).length = l.leafCount := by
        rw [incrHead_length, leftRuns_length]
      rw [TTree.leftRuns]
      rcases Nat.lt_or_ge (k + 1) l.leafCount with hk1 | hk1
      · -- the pair lies inside the left subtree
        rw [caretAt_node_left hk1,
          List.getD_append _ _ _ _ (by rw [hlenL]; omega),
          List.getD_append _ _ _ _ (by rw [hlenL]; omega)]
        cases k with
        | zero =>
            -- the head is the one entry `incrHead` changes, but it was positive anyway
            obtain ⟨a, b, rfl⟩ : ∃ a b, l = TTree.node a b := by
              cases l with
              | leaf => exfalso; rw [TTree.leafCount] at hk1; omega
              | node a b => exact ⟨a, b, rfl⟩
            have hpos : 0 < (TTree.node a b).leftRuns.getD 0 0 := leftRuns_getD_zero_node a b
            rw [incrHead_getD_zero (leftRuns_ne_nil (TTree.node a b)), incrHead_getD_succ,
              ihl 0]
            constructor
            · exact fun h => ⟨by omega, h.2⟩
            · exact fun h => ⟨hpos, h.2⟩
        | succ j =>
            rw [incrHead_getD_succ, incrHead_getD_succ]
            exact ihl (j + 1)
      · rcases Nat.lt_or_ge k l.leafCount with hk2 | hk2
        · -- the pair straddles the two subtrees: `k + 1 = l.leafCount`
          rw [List.getD_append _ _ _ _ (by rw [hlenL]; omega),
            List.getD_append_right _ _ _ _ (by rw [hlenL]; omega), hlenL]
          cases l with
          | leaf =>
              -- `l` is a single leaf, so its (incremented) entry is `1`
              have hk0 : k = 0 := by
                rw [TTree.leafCount] at hk2; omega
              subst hk0
              have hone : (TTree.incrHead (TTree.leaf.leftRuns)).getD 0 0 = 1 := rfl
              rw [hone, show (0 : ℕ) + 1 - TTree.leaf.leafCount = 0 from rfl]
              cases r with
              | leaf =>
                  rw [caretAt_leaf_leaf_zero]
                  have : (TTree.leaf.leftRuns).getD 0 0 = 0 := rfl
                  rw [this]
                  simp
              | node c e =>
                  have hpos : 0 < (TTree.node c e).leftRuns.getD 0 0 :=
                    leftRuns_getD_zero_node c e
                  rw [caretAt_node_straddle_false (by rw [TTree.leafCount]; omega)
                    (by rw [TTree.leafCount]; omega) (Or.inr (by intro h; exact TTree.noConfusion h))]
                  constructor
                  · intro h; exact Bool.noConfusion h
                  · intro h; exact absurd h.2 (by omega)
          | node a b =>
              -- the left entry is the last left-run of `l`, which is `0`
              have hna := one_le_leafCount a
              have hnb := one_le_leafCount b
              have hk1' : 1 ≤ k := by rw [TTree.leafCount] at hk1 hk2; omega
              obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              rw [incrHead_getD_succ]
              have hzero : (TTree.node a b).leftRuns.getD (j + 1) 0 = 0 := by
                have h := leftRuns_getD_last (TTree.node a b)
                rw [show (TTree.node a b).leafCount - 1 = j + 1 by
                  rw [TTree.leafCount] at hk1 hk2 ⊢; omega] at h
                exact h
              rw [hzero, caretAt_node_straddle_false (by omega) (by omega)
                (Or.inl (by intro h; exact TTree.noConfusion h))]
              constructor
              · intro h; exact Bool.noConfusion h
              · intro h; exact absurd h.1 (lt_irrefl 0)
        · -- the pair lies inside the right subtree
          rw [caretAt_node_right (by omega) hk2,
            List.getD_append_right _ _ _ _ (by rw [hlenL]; omega),
            List.getD_append_right _ _ _ _ (by rw [hlenL]; omega), hlenL,
            show k + 1 - l.leafCount = (k - l.leafCount) + 1 by omega]
          exact ihr (k - l.leafCount)

/-- Past the last adjacent pair there is no caret. -/
lemma caretAt_of_le : ∀ (t : TTree) (k : ℕ), t.leafCount ≤ k + 1 → t.caretAt k = false := by
  intro t
  induction t with
  | leaf => intro k _; rfl
  | node l r ihl ihr =>
      intro k hk
      have hm := one_le_leafCount l
      have hp := one_le_leafCount r
      rw [TTree.leafCount] at hk
      rw [caretAt_node_right (by omega) (by omega)]
      exact ihr (k - l.leafCount) (by omega)

/-! ### The exponent at the last pair, and carets read off the exponents -/

lemma exponents_getD_last_pair : ∀ (t : TTree), 2 ≤ t.leafCount →
    t.exponents.getD (t.leafCount - 2) 0 = 0 := by
  intro t
  induction t with
  | leaf => intro h; rw [TTree.leafCount] at h; omega
  | node l r ihl ihr =>
      intro _
      have hm := one_le_leafCount l
      have hp := one_le_leafCount r
      have hlenL : (l.leftRuns).length = l.leafCount := leftRuns_length l
      rw [TTree.exponents]
      rcases Nat.lt_or_ge r.leafCount 2 with hp2 | hp2
      · -- `r` is a single leaf: the index falls at the last entry of the left block
        rw [show (TTree.node l r).leafCount - 2 = l.leafCount - 1 by rw [TTree.leafCount]; omega,
          List.getD_append _ _ _ _ (by rw [hlenL]; omega)]
        exact leftRuns_getD_last l
      · -- `r` has at least two leaves: recurse into it
        rw [show (TTree.node l r).leafCount - 2 = l.leafCount + (r.leafCount - 2) by
            rw [TTree.leafCount]; omega,
          List.getD_append_right _ _ _ _ (by rw [hlenL]; omega), hlenL]
        simpa using ihr hp2

lemma caretAt_iff_exponents : ∀ (t : TTree) (k : ℕ), k + 2 < t.leafCount →
    (t.caretAt k = true ↔ (0 < t.exponents.getD k 0 ∧ t.exponents.getD (k + 1) 0 = 0)) := by
  intro t
  induction t with
  | leaf => intro k hk; rw [TTree.leafCount] at hk; omega
  | node l r ihl ihr =>
      intro k hk
      have hm := one_le_leafCount l
      have hp := one_le_leafCount r
      rw [TTree.leafCount] at hk
      have hlenL : (l.leftRuns).length = l.leafCount := leftRuns_length l
      rw [TTree.exponents]
      rcases Nat.lt_or_ge (k + 1) l.leafCount with hk1 | hk1
      · -- inside the left subtree, where the exponents restrict to the *left-runs* of `l`
        rw [caretAt_node_left hk1,
          List.getD_append _ _ _ _ (by rw [hlenL]; omega),
          List.getD_append _ _ _ _ (by rw [hlenL]; omega)]
        exact caretAt_iff_leftRuns l k
      · rcases Nat.lt_or_ge k l.leafCount with hk2 | hk2
        · -- straddling: the left entry is the last left-run of `l`, which is `0`
          rw [List.getD_append _ _ _ _ (by rw [hlenL]; omega)]
          have hzero : l.leftRuns.getD k 0 = 0 := by
            rw [show k = l.leafCount - 1 by omega]; exact leftRuns_getD_last l
          have hrne : r ≠ TTree.leaf := by
            intro h
            rw [h, TTree.leafCount] at hk
            omega
          rw [hzero, caretAt_node_straddle_false (by omega) (by omega) (Or.inr hrne)]
          constructor
          · intro h; exact Bool.noConfusion h
          · intro h; exact absurd h.1 (lt_irrefl 0)
        · -- inside the right subtree
          rw [caretAt_node_right (by omega) hk2,
            List.getD_append_right _ _ _ _ (by rw [hlenL]; omega),
            List.getD_append_right _ _ _ _ (by rw [hlenL]; omega), hlenL,
            show k + 1 - l.leafCount = (k - l.leafCount) + 1 by omega]
          exact ihr (k - l.leafCount) (by omega)

/-! ### `endsInCaret` is the caret at the last pair -/

lemma endsInCaret_eq_caretAt : ∀ (t : TTree), 2 ≤ t.leafCount →
    t.endsInCaret = t.caretAt (t.leafCount - 2) := by
  intro t
  induction t with
  | leaf => intro h; rw [TTree.leafCount] at h; omega
  | node l r ihl ihr =>
      intro _
      have hm := one_le_leafCount l
      have hp := one_le_leafCount r
      rcases Nat.lt_or_ge r.leafCount 2 with hp2 | hp2
      · -- `r` is a single leaf, so the last pair straddles
        obtain rfl : r = TTree.leaf := by
          cases r with
          | leaf => rfl
          | node a b =>
              exfalso
              have := one_le_leafCount a
              have := one_le_leafCount b
              rw [TTree.leafCount] at hp2
              omega
        rw [show (TTree.node l TTree.leaf).leafCount - 2 = l.leafCount - 1 by
          rw [TTree.leafCount]; omega]
        cases l with
        | leaf => rw [endsInCaret_leaf_leaf]; exact caretAt_leaf_leaf_zero.symm
        | node a b =>
            have hne : TTree.node a b ≠ TTree.leaf := by
              intro h; exact TTree.noConfusion h
            rw [endsInCaret_right_leaf hne,
              caretAt_node_straddle_false (by omega) (by omega) (Or.inl hne)]
      · -- `r` has at least two leaves, so the last pair lies inside it
        obtain ⟨a, b, rfl⟩ : ∃ a b, r = TTree.node a b := by
          cases r with
          | leaf => exfalso; rw [TTree.leafCount] at hp2; omega
          | node a b => exact ⟨a, b, rfl⟩
        rw [endsInCaret_node_node,
          show (TTree.node l (TTree.node a b)).leafCount - 2
              = l.leafCount + ((TTree.node a b).leafCount - 2) by rw [TTree.leafCount]; omega,
          caretAt_node_right (by omega) (by omega),
          show l.leafCount + ((TTree.node a b).leafCount - 2) - l.leafCount
              = (TTree.node a b).leafCount - 2 by omega]
        exact ihr hp2

end CannonFloydParry

namespace CannonFloydParry

/-! ### The mark list determines the tree (from `existsUnique_tree_marks_eq`) -/

lemma marksAux_inj : ∀ (t t' : TTree) (a b : ℝ), a < b →
    t.marksAux a b = t'.marksAux a b → t = t' := by
  intro t
  induction t with
  | leaf =>
      intro t' a b hab h
      cases t' with
      | leaf => rfl
      | node l r => exfalso; rw [TTree.marksAux, TTree.marksAux] at h; simp at h
  | node l r ihl ihr =>
      intro t' a b hab h
      cases t' with
      | leaf => exfalso; rw [TTree.marksAux, TTree.marksAux] at h; simp at h
      | node l' r' =>
          have hm1 : a < (a + b) / 2 := by linarith
          have hm2 : (a + b) / 2 < b := by linarith
          rw [TTree.marksAux, TTree.marksAux] at h
          set m : ℝ := (a + b) / 2 with hmdef
          have hfl : ∀ u : TTree,
              (u.marksAux a m).filter (fun x => decide (x < m)) = u.marksAux a m := by
            intro u
            refine List.filter_eq_self.mpr ?_
            intro x hx
            simpa using (marksAux_mem_Ioo u a m hm1 x hx).2
          have hfr : ∀ u : TTree,
              (m :: u.marksAux m b).filter (fun x => decide (x < m)) = [] := by
            intro u
            refine List.filter_eq_nil_iff.mpr ?_
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · simp
            · have := (marksAux_mem_Ioo u m b hm2 x hx).1
              simp only [decide_eq_true_eq]
              linarith
          have hfilt := congrArg (fun z : List ℝ => z.filter (fun x => decide (x < m))) h
          simp only [List.filter_append, hfl, hfr, List.append_nil] at hfilt
          have hll : l = l' := ihl l' a m hm1 hfilt
          subst hll
          have htail : m :: r.marksAux m b = m :: r'.marksAux m b :=
            List.append_cancel_left h
          have : r.marksAux m b = r'.marksAux m b := by
            simpa using htail
          rw [ihr r' m b hm2 this]

lemma marks_inj {t t' : TTree} (h : t.marks = t'.marks) : t = t' := by
  rw [TTree.marks, TTree.marks] at h
  have h1 : t.marksAux 0 1 ++ [(1 : ℝ)] = t'.marksAux 0 1 ++ [(1 : ℝ)] := by
    simpa using h
  exact marksAux_inj t t' 0 1 (by norm_num) (List.append_cancel_right h1)

/-- A diagram whose element is the identity has equal trees. -/
lemma eq_of_represents_one {R S : TTree} (h : R.leafCount = S.leafCount)
    (hr : Represents ⟨R, S, h⟩ (1 : UI ≃o UI)) : R = S := by
  obtain ⟨-, -, hM⟩ := hr
  have hM' : R.marks.map (extend (1 : UI ≃o UI)) = S.marks := hM
  rw [coe_extend_one, List.map_id] at hM'
  exact marks_inj hM'

/-! ### Realising a list of naturals as an exponent list

Rotating at the root increments the first exponent (`exponents_rot`), and it is available as long
as the right side has length at least two.  Starting from a comb, which has all exponents zero
and a long right side, a list is built right to left: prepend a leaf (which prepends a zero
exponent) and rotate the required number of times. -/

/-- The rotation at the root, extended by the identity where it does not apply. -/
def rot : TTree → TTree
  | TTree.node l (TTree.node x y) => TTree.node (TTree.node l x) y
  | t => t

lemma rot_node (l x y : TTree) :
    rot (TTree.node l (TTree.node x y)) = TTree.node (TTree.node l x) y := rfl

lemma exists_of_two_le_rightSideLen {t : TTree} (h : 2 ≤ t.rightSideLen) :
    ∃ l x y, t = TTree.node l (TTree.node x y) := by
  cases t with
  | leaf => simp [TTree.rightSideLen] at h
  | node l r =>
      cases r with
      | leaf => simp [TTree.rightSideLen] at h
      | node x y => exact ⟨l, x, y, rfl⟩

lemma incrHead_iterate : ∀ (c a : ℕ) (as : List ℕ),
    (TTree.incrHead)^[c] (a :: as) = (a + c) :: as := by
  intro c
  induction c with
  | zero => intro a as; rfl
  | succ c ih =>
      intro a as
      rw [Function.iterate_succ_apply, show TTree.incrHead (a :: as) = (a + 1) :: as from rfl,
        ih, Nat.add_assoc, Nat.add_comm 1 c]

/-- `c` rotations at the root, given a right side of length at least `c + 1`. -/
lemma rot_iterate_spec : ∀ (c : ℕ) (t : TTree), c + 1 ≤ t.rightSideLen →
    (rot^[c] t).rightSideLen + c = t.rightSideLen ∧
    (rot^[c] t).exponents = (TTree.incrHead)^[c] t.exponents ∧
    (rot^[c] t).leafCount = t.leafCount := by
  intro c
  induction c with
  | zero => intro t _; exact ⟨rfl, rfl, rfl⟩
  | succ c ih =>
      intro t ht
      obtain ⟨l, x, y, rfl⟩ := exists_of_two_le_rightSideLen (t := t) (by omega)
      have hrsl : (TTree.node (TTree.node l x) y).rightSideLen + 1
          = (TTree.node l (TTree.node x y)).rightSideLen := by
        simp only [TTree.rightSideLen]
      have hrsl' : c + 1 ≤ (TTree.node (TTree.node l x) y).rightSideLen := by omega
      obtain ⟨h1, h2, h3⟩ := ih _ hrsl'
      rw [Function.iterate_succ_apply, rot_node]
      refine ⟨by omega, ?_, ?_⟩
      · rw [h2, exponents_rot, Function.iterate_succ_apply]
      · rw [h3, leafCount_rotA]

lemma exponents_comb : ∀ k : ℕ, (TTree.comb k).exponents = List.replicate (k + 1) 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [comb_succ, TTree.exponents, ih, List.replicate_succ]
      rfl

lemma rightSideLen_comb : ∀ k : ℕ, (TTree.comb k).rightSideLen = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [comb_succ, TTree.rightSideLen, ih]

lemma word_eq' (cs : List ℕ) : word cs = wordFrom 0 cs := rfl

/-- The tree with exponent list `cs` followed by `k + 1` zeros, for `k ≥ cs.sum`. -/
def build : List ℕ → ℕ → TTree
  | [], k => TTree.comb k
  | c :: cs, k => rot^[c] (TTree.node TTree.leaf (build cs k))

lemma build_spec : ∀ (cs : List ℕ) (k : ℕ), cs.sum ≤ k →
    (build cs k).rightSideLen + cs.sum = k + cs.length ∧
    (build cs k).exponents = cs ++ List.replicate (k + 1) 0 := by
  intro cs
  induction cs with
  | nil =>
      intro k _
      exact ⟨by rw [build, rightSideLen_comb]; simp, by rw [build, exponents_comb]; simp⟩
  | cons c cs ih =>
      intro k hk
      rw [List.sum_cons] at hk
      obtain ⟨h1, h2⟩ := ih k (by omega)
      have hrsl : c + 1 ≤ (TTree.node TTree.leaf (build cs k)).rightSideLen := by
        simp only [TTree.rightSideLen]
        omega
      obtain ⟨r1, r2, -⟩ := rot_iterate_spec c _ hrsl
      rw [build]
      refine ⟨?_, ?_⟩
      · simp only [TTree.rightSideLen, List.sum_cons, List.length_cons] at r1 ⊢
        omega
      · rw [r2, TTree.exponents, TTree.leftRuns, h2, List.singleton_append, incrHead_iterate,
          Nat.zero_add, List.cons_append]

end CannonFloydParry

open CannonFloydParry

theorem CannonFloydParry.word_ne_one_of_isNormalFormData {as bs : List ℕ} (h : IsNormalFormData as bs) :
    word bs * (word as)⁻¹ ≠ 1 := by
  obtain ⟨hne, hlen, hlast, -⟩ := h
  intro hone
  -- realise the two lists as trees with a common number of leaves
  set k := as.sum + bs.sum with hk
  obtain ⟨-, hEA⟩ := build_spec as k (by omega)
  obtain ⟨-, hEB⟩ := build_spec bs k (by omega)
  have hlc : (build as k).leafCount = (build bs k).leafCount := by
    rw [← exponents_length, ← exponents_length, hEA, hEB]
    simp [hlen]
  -- padding with zeros does not change the words
  have hzero : (List.replicate (k + 1) 0).sum = 0 := by simp
  have hwA : word (build as k).exponents = word as := by
    rw [hEA, word_eq', wordFrom_append, wordFrom_of_sum_eq_zero _ hzero, mul_one, word_eq']
  have hwB : word (build bs k).exponents = word bs := by
    rw [hEB, word_eq', wordFrom_append, wordFrom_of_sum_eq_zero _ hzero, mul_one, word_eq']
  -- the diagram `(build as k, build bs k)` represents the element, which is `1`
  have hdom : (build as k).leafCount = (TTree.comb ((build as k).leafCount - 1)).leafCount := by
    rw [leafCount_comb]; have := one_le_leafCount' (build as k); omega
  have hran : (build bs k).leafCount = (TTree.comb ((build as k).leafCount - 1)).leafCount := by
    rw [← hlc]; exact hdom
  have hR := represents_word_inv _ (build as k) _ hdom le_rfl
  have hS := represents_word_inv _ (build bs k) _ hran le_rfl
  have hS' := represents_inv _ hS
  rw [inv_inv] at hS'
  have hcomp := represents_mul _ _ hR hS'
  rw [hwA, hwB, hone] at hcomp
  -- so the two trees, hence the two lists, coincide
  have htree := eq_of_represents_one _ hcomp
  have hlists : as ++ List.replicate (k + 1) 0 = bs ++ List.replicate (k + 1) 0 := by
    rw [← hEA, ← hEB, htree]
  have hab : as = bs := List.append_cancel_right hlists
  -- contradicting "exactly one of the last entries is nonzero"
  subst hab
  rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

end

section

-- Prove2me | solution 1 for CannonFloydParry.exists_mulEquiv_F1_F
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-09-17T22:18:41.576513+00:00
-- url     : https://prove2.me/submissions/c1f11c4d-3f7e-4453-9191-32518c3d588c


/-! # Section 3, generic algebra

The three groups of CFP §3 — `F₁`, `F₂` and `F` itself — each carry a family
`y₀ = a`, `yₙ = a^{-(n-1)} b a^{n-1}` (n ≥ 1), and in each the relations
`yₖ⁻¹ yₙ yₖ = y_{n+1}` (k < n) follow from the two instances `(k, n) = (1, 2), (1, 3)`.
This module proves that once, for an arbitrary group. -/

namespace CannonFloydParry
namespace S3

variable {G : Type*} [Group G]

/-- `genY a b n`: `a` for `n = 0`, and `a^{-(n-1)} b a^{n-1}` for `n ≥ 1`. -/
def genY (a b : G) : ℕ → G
  | 0 => a
  | n + 1 => (a ^ n)⁻¹ * b * a ^ n

@[simp] lemma genY_zero (a b : G) : genY a b 0 = a := rfl

lemma genY_succ (a b : G) (n : ℕ) : genY a b (n + 1) = (a ^ n)⁻¹ * b * a ^ n := rfl

@[simp] lemma genY_one (a b : G) : genY a b 1 = b := by
  rw [genY_succ]; simp

lemma genY_two (a b : G) : genY a b 2 = a⁻¹ * b * a := by
  rw [genY_succ]; simp

lemma genY_three (a b : G) : genY a b 3 = a⁻¹ ^ 2 * b * a ^ 2 := by
  rw [genY_succ, inv_pow]

lemma genY_succ_succ (a b : G) (n : ℕ) :
    genY a b (n + 2) = a⁻¹ * genY a b (n + 1) * a := by
  rw [genY_succ, genY_succ, pow_succ, mul_inv_rev]; group

/-- Conjugating the relation for `(k+1, n+1)` by `a` gives the relation for `(k+2, n+2)`. -/
lemma genY_step (a b : G) {k n : ℕ}
    (h : (genY a b (k + 1))⁻¹ * genY a b (n + 1) * genY a b (k + 1) = genY a b (n + 2)) :
    (genY a b (k + 2))⁻¹ * genY a b (n + 2) * genY a b (k + 2) = genY a b (n + 3) := by
  have e : genY a b (n + 3) = a⁻¹ * genY a b (n + 2) * a := genY_succ_succ a b (n + 1)
  rw [e, genY_succ_succ a b k]
  conv_lhs => rw [genY_succ_succ a b n]
  rw [← h]
  group

/-- From `y₁⁻¹ y₂ y₁ = y₃` and `y₁⁻¹ y₃ y₁ = y₄`, all relations `yₖ⁻¹ yₙ yₖ = y_{n+1}`, `k < n`. -/
theorem genY_conj (a b : G)
    (h2 : b⁻¹ * genY a b 2 * b = genY a b 3)
    (h3 : b⁻¹ * genY a b 3 * b = genY a b 4) :
    ∀ k n, k < n → (genY a b k)⁻¹ * genY a b n * genY a b k = genY a b (n + 1) := by
  -- the case `k = 1`, by strong induction on `n`
  have h1 : ∀ n, 2 ≤ n → b⁻¹ * genY a b n * b = genY a b (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n 4 with h | h
      · interval_cases n
        · exact h2
        · exact h3
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        -- (1, m+2)
        have r1 : b⁻¹ * genY a b (m + 2) * b = genY a b (m + 3) := ih (m + 2) (by omega) (by omega)
        -- (2, m+3), by conjugating (1, m+2)
        have r2 : (genY a b 2)⁻¹ * genY a b (m + 3) * genY a b 2 = genY a b (m + 4) :=
          genY_step a b (k := 0) (n := m + 1) (by simpa using r1)
        -- (1, m+3)
        have r3 : b⁻¹ * genY a b (m + 3) * b = genY a b (m + 4) := ih (m + 3) (by omega) (by omega)
        -- (3, m+4), by conjugating (2, m+3)
        have r4 : (genY a b 3)⁻¹ * genY a b (m + 4) * genY a b 3 = genY a b (m + 5) :=
          genY_step a b (k := 1) (n := m + 2) r2
        rw [← r2]
        calc b⁻¹ * ((genY a b 2)⁻¹ * genY a b (m + 3) * genY a b 2) * b
            = (b⁻¹ * genY a b 2 * b)⁻¹ * (b⁻¹ * genY a b (m + 3) * b) * (b⁻¹ * genY a b 2 * b) := by
              group
          _ = genY a b (m + 5) := by rw [h2, r3, r4]
  intro k
  induction k with
  | zero =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [genY_zero, genY_succ, genY_succ, pow_succ, mul_inv_rev]; group
  | succ k ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases k with _ | k
    · simpa using h1 (m + 2) (by omega)
    · exact genY_step a b (ih (m + 1) (by omega))

/-- A relator `[a b⁻¹, y] = 1` says exactly that `b` and `a` conjugate `y` alike. -/
lemma conj_eq_of_comm_relator (a b y : G)
    (h : (a * b⁻¹) * y * (a * b⁻¹)⁻¹ * y⁻¹ = 1) : b⁻¹ * y * b = a⁻¹ * y * a := by
  have h' : (a * b⁻¹) * y * (a * b⁻¹)⁻¹ = y := mul_inv_eq_one.mp h
  calc b⁻¹ * y * b = a⁻¹ * ((a * b⁻¹) * y * (a * b⁻¹)⁻¹) * a := by group
    _ = a⁻¹ * y * a := by rw [h']

/-- Converse of `conj_eq_of_comm_relator`. -/
lemma comm_relator_of_conj_eq (a b y : G) (h : b⁻¹ * y * b = a⁻¹ * y * a) :
    (a * b⁻¹) * y * (a * b⁻¹)⁻¹ * y⁻¹ = 1 := by
  calc (a * b⁻¹) * y * (a * b⁻¹)⁻¹ * y⁻¹ = a * (b⁻¹ * y * b) * a⁻¹ * y⁻¹ := by group
    _ = a * (a⁻¹ * y * a) * a⁻¹ * y⁻¹ := by rw [h]
    _ = 1 := by group

/-- If `y₂ = a⁻¹ b a` conjugates `y` to `a⁻¹ y a`, then `a⁻¹ b` commutes with `y`. -/
lemma comm_relator_invA_B (a b y : G)
    (h : (a⁻¹ * b * a)⁻¹ * y * (a⁻¹ * b * a) = a⁻¹ * y * a) :
    (a⁻¹ * b) * y * (a⁻¹ * b)⁻¹ * y⁻¹ = 1 := by
  have h' : y * (a⁻¹ * b * a) = (a⁻¹ * b * a) * (a⁻¹ * y * a) := by rw [← h]; group
  calc (a⁻¹ * b) * y * (a⁻¹ * b)⁻¹ * y⁻¹
      = ((a⁻¹ * b * a) * (a⁻¹ * y * a)) * a⁻¹ * (a⁻¹ * b)⁻¹ * y⁻¹ := by group
    _ = (y * (a⁻¹ * b * a)) * a⁻¹ * (a⁻¹ * b)⁻¹ * y⁻¹ := by rw [h']
    _ = 1 := by group

end S3
end CannonFloydParry

/-! # Section 3: the relations in `F₁`

`Yₙ = genY A B n`; the two defining relators of `F₁` are the instances `(1,2)`, `(1,3)` of
`Yₖ⁻¹ Yₙ Yₖ = Y_{n+1}`, and `S3_gen` supplies the rest: line (3.2) and, from it, line (3.3). -/

namespace CannonFloydParry
namespace S3

open PresentedGroup

/-- `Y` is the generic family for `a = A`, `b = B`. -/
lemma Y_eq_genY : Y = genY (of FormalAB.A : F1) (of FormalAB.B) := by
  funext n; cases n <;> rfl

/-- The first relator of `F₁`, in `F₁`. -/
lemma F1_rel1 :
    ((of FormalAB.A : F1) * (of FormalAB.B)⁻¹) * ((of FormalAB.A)⁻¹ * of FormalAB.B * of FormalAB.A)
      * ((of FormalAB.A : F1) * (of FormalAB.B)⁻¹)⁻¹
      * ((of FormalAB.A : F1)⁻¹ * of FormalAB.B * of FormalAB.A)⁻¹ = 1 := by
  have h := one_of_mem (rels := relsF1)
    (x := (FreeGroup.of FormalAB.A * (FreeGroup.of FormalAB.B)⁻¹)
      * ((FreeGroup.of FormalAB.A)⁻¹ * FreeGroup.of FormalAB.B * FreeGroup.of FormalAB.A)
      * (FreeGroup.of FormalAB.A * (FreeGroup.of FormalAB.B)⁻¹)⁻¹
      * ((FreeGroup.of FormalAB.A)⁻¹ * FreeGroup.of FormalAB.B * FreeGroup.of FormalAB.A)⁻¹)
    (Set.mem_insert _ _)
  simp only [map_mul, map_inv] at h
  exact h

/-- The second relator of `F₁`, in `F₁`. -/
lemma F1_rel2 :
    ((of FormalAB.A : F1) * (of FormalAB.B)⁻¹)
      * ((of FormalAB.A)⁻¹ ^ 2 * of FormalAB.B * of FormalAB.A ^ 2)
      * ((of FormalAB.A : F1) * (of FormalAB.B)⁻¹)⁻¹
      * ((of FormalAB.A : F1)⁻¹ ^ 2 * of FormalAB.B * of FormalAB.A ^ 2)⁻¹ = 1 := by
  have h := one_of_mem (rels := relsF1)
    (x := (FreeGroup.of FormalAB.A * (FreeGroup.of FormalAB.B)⁻¹)
      * ((FreeGroup.of FormalAB.A)⁻¹ ^ 2 * FreeGroup.of FormalAB.B * FreeGroup.of FormalAB.A ^ 2)
      * (FreeGroup.of FormalAB.A * (FreeGroup.of FormalAB.B)⁻¹)⁻¹
      * ((FreeGroup.of FormalAB.A)⁻¹ ^ 2 * FreeGroup.of FormalAB.B * FreeGroup.of FormalAB.A ^ 2)⁻¹)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [map_mul, map_inv, map_pow] at h
  exact h

lemma Y_h2 : (of FormalAB.B : F1)⁻¹ * Y 2 * of FormalAB.B = Y 3 := by
  rw [Y_eq_genY, genY_two, genY_succ_succ _ _ 1, genY_two]
  exact conj_eq_of_comm_relator _ _ _ F1_rel1

lemma Y_h3 : (of FormalAB.B : F1)⁻¹ * Y 3 * of FormalAB.B = Y 4 := by
  rw [Y_eq_genY, genY_three, genY_succ_succ _ _ 2, genY_three]
  exact conj_eq_of_comm_relator _ _ _ F1_rel2

/-- Line (3.2): `Yₖ⁻¹ Yₙ Yₖ = Y_{n+1}` for `k < n`. -/
theorem Y_conj_eq_Y_succ' (k n : ℕ) (hkn : k < n) : (Y k)⁻¹ * Y n * Y k = Y (n + 1) := by
  rw [Y_eq_genY]
  exact genY_conj _ _ (by rw [← Y_eq_genY]; exact Y_h2) (by rw [← Y_eq_genY]; exact Y_h3) k n hkn

/-- Line (3.3): `[A⁻¹B, Yₘ] = 1` for `m ≥ 3`. -/
theorem commutator_invA_B_Y_eq_one' (m : ℕ) (hm : 3 ≤ m) :
    ((of FormalAB.A : F1)⁻¹ * of FormalAB.B) * Y m
      * ((of FormalAB.A : F1)⁻¹ * of FormalAB.B)⁻¹ * (Y m)⁻¹ = 1 := by
  apply comm_relator_invA_B
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := Y_conj_eq_Y_succ' 2 (m' + 1) (by omega)
  rw [Y_eq_genY, genY_two, genY_succ_succ] at h
  rw [Y_eq_genY]
  exact h

end S3
end CannonFloydParry

/-! # Section 3: `F₂`, and Theorem 3.1 (`F₁ ≅ F₂`) -/

namespace CannonFloydParry
namespace S3

open PresentedGroup

/-- The defining relations of `F₂`. -/
lemma F2_rel (k n : ℕ) (hkn : k < n) : (of k : F2)⁻¹ * of n * of k = of (n + 1) := by
  have h := one_of_mem (rels := relsF2)
    (x := (FreeGroup.of k)⁻¹ * FreeGroup.of n * FreeGroup.of k * (FreeGroup.of (n + 1))⁻¹)
    ⟨k, n, hkn, rfl⟩
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

/-- `Xₙ = X₀^{-(n-1)} X₁ X₀^{n-1}` in `F₂`, so `X₀` and `X₁` generate. -/
theorem of_succ_eq_conj_F2' (n : ℕ) :
    (of (n + 1) : F2) = (of 0 ^ n)⁻¹ * of 1 * of 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← F2_rel 0 (n + 1) (by omega), ih, pow_succ, mul_inv_rev]; group

/-- The generators of `F₂` form the generic family for `a = X₀`, `b = X₁`. -/
lemma of_eq_genY_F2 : (of : ℕ → F2) = genY (of 0) (of 1) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    show of (n + 1) = genY (of 0) (of 1) (n + 1)
    rw [genY_succ]; exact of_succ_eq_conj_F2' n

/-- `X₀⁻¹ X₁ X₀ = X₂` in `F₂`. -/
lemma F2_two : ((of 0 : F2)⁻¹ * of 1 * of 0) = of 2 := by
  have := of_succ_eq_conj_F2' 1
  rw [pow_one] at this
  exact this.symm

/-- `X₀⁻² X₁ X₀² = X₃` in `F₂`. -/
lemma F2_three : ((of 0 : F2)⁻¹ ^ 2 * of 1 * of 0 ^ 2) = of 3 := by
  rw [inv_pow]; exact (of_succ_eq_conj_F2' 2).symm

/-- Theorem 3.1, first step: the relators of `F₁` hold in `F₂` under `A ↦ X₀`, `B ↦ X₁`. -/
theorem relsF1_lift_eq_one_F2' : ∀ r ∈ relsF1, FreeGroup.lift symF2 r = 1 := by
  intro r hr
  simp only [relsF1, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, symF2]
    rw [F2_two]
    exact comm_relator_of_conj_eq _ _ _
      (by rw [F2_rel 1 2 (by norm_num), F2_rel 0 2 (by norm_num)])
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, symF2]
    rw [F2_three]
    exact comm_relator_of_conj_eq _ _ _
      (by rw [F2_rel 1 3 (by norm_num), F2_rel 0 3 (by norm_num)])

/-- The relators of `F₂` hold in `F₁` under `Xₙ ↦ Yₙ`. -/
theorem relsF2_lift_eq_one_Y : ∀ r ∈ relsF2, FreeGroup.lift Y r = 1 := by
  rintro r ⟨k, n, hkn, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [Y_conj_eq_Y_succ' k n hkn, mul_inv_cancel]

/-- The homomorphism `F₁ → F₂`, `A ↦ X₀`, `B ↦ X₁`. -/
noncomputable def φ12 : F1 →* F2 := toGroup relsF1_lift_eq_one_F2'

/-- The homomorphism `F₂ → F₁`, `Xₙ ↦ Yₙ`. -/
noncomputable def φ21 : F2 →* F1 := toGroup relsF2_lift_eq_one_Y

lemma φ12_A : φ12 (of FormalAB.A) = of 0 := toGroup.of _
lemma φ12_B : φ12 (of FormalAB.B) = of 1 := toGroup.of _
lemma φ21_of (n : ℕ) : φ21 (of n) = Y n := toGroup.of _

lemma φ12_Y (n : ℕ) : φ12 (Y n) = of n := by
  cases n with
  | zero => exact φ12_A
  | succ n =>
    show φ12 ((of FormalAB.A ^ n)⁻¹ * of FormalAB.B * of FormalAB.A ^ n) = _
    rw [map_mul, map_mul, map_inv, map_pow, φ12_A, φ12_B]
    exact (of_succ_eq_conj_F2' n).symm

/-- Theorem 3.1: `F₁ ≅ F₂` with `A ↦ X₀`, `B ↦ X₁`. -/
theorem exists_mulEquiv_F1_F2' :
    ∃ e : F1 ≃* F2, e (of FormalAB.A) = of 0 ∧ e (of FormalAB.B) = of 1 := by
  refine ⟨MonoidHom.toMulEquiv φ12 φ21 ?_ ?_, φ12_A, φ12_B⟩
  · apply PresentedGroup.ext
    intro x
    cases x
    · simp [MonoidHom.comp_apply, φ12_A, φ21_of, Y]
    · simp [MonoidHom.comp_apply, φ12_B, φ21_of, Y]
  · apply PresentedGroup.ext
    intro n
    simp [MonoidHom.comp_apply, φ21_of, φ12_Y]

end S3
end CannonFloydParry

/-! # Section 3: the relators of `F₁` hold in `F`

`A B⁻¹` is the identity on `[3/4, 1]`, while `A⁻¹ B A` and `A⁻² B A²` are the identity on
`[0, 3/4]`; maps fixing complementary intervals pointwise commute.  From the two relators,
`S3_gen` gives all the relations `Xₖ⁻¹ Xₙ Xₖ = X_{n+1}` in `F`. -/

namespace CannonFloydParry
namespace S3

lemma coe_mapA' (z : UI) : (mapA z : ℝ) = aFun (z : ℝ) := by
  rw [mapA, restrict_coe]; rfl

lemma coe_mapB' (z : UI) : (mapB z : ℝ) = bFun (z : ℝ) := by
  rw [mapB, restrict_coe]; rfl

lemma mul_apply' (f g : UI ≃o UI) (z : UI) : (f * g) z = f (g z) := rfl

lemma inv_apply' (f : UI ≃o UI) (z : UI) : f⁻¹ z = f.symm z := rfl

/-- Order automorphisms of `[0,1]` fixing `[c, 1]` and `[0, c]` pointwise, respectively, commute. -/
lemma comm_of_fixed (c : UI) (f g : UI ≃o UI)
    (hf : ∀ z, c ≤ z → f z = z) (hg : ∀ z, z ≤ c → g z = z) : f * g = g * f := by
  refine OrderIso.ext (funext fun z => ?_)
  rw [mul_apply', mul_apply']
  rcases le_total z c with hz | hz
  · have hfz : f z ≤ c := by
      have := f.monotone hz
      rwa [hf c le_rfl] at this
    rw [hg z hz, hg (f z) hfz]
  · have hgz : c ≤ g z := by
      have := g.monotone hz
      rwa [hg c le_rfl] at this
    rw [hf z hz, hf (g z) hgz]

lemma mapB_fix {z : UI} (h : (z : ℝ) ≤ 1 / 2) : mapB z = z := by
  ext1
  rw [coe_mapB', bFun_of_le_half h]

lemma mapA_le_half {z : UI} (h : (z : ℝ) ≤ 3 / 4) : (mapA z : ℝ) ≤ 1 / 2 := by
  rw [coe_mapA']
  rcases le_or_gt (z : ℝ) (1 / 2) with h1 | h1
  · rw [aFun_of_mem1 z.2.1 h1]; linarith
  · rw [aFun_of_mem2 h1.le h]; linarith

/-- `A⁻¹ B A` fixes `[0, 3/4]` pointwise. -/
lemma conj1_fix {z : UI} (h : (z : ℝ) ≤ 3 / 4) : (mapA⁻¹ * mapB * mapA) z = z := by
  rw [mul_apply', mul_apply', mapB_fix (mapA_le_half h), inv_apply', OrderIso.symm_apply_apply]

/-- `A⁻² B A²` fixes `[0, 3/4]` pointwise. -/
lemma conj2_fix {z : UI} (h : (z : ℝ) ≤ 3 / 4) : (mapA⁻¹ ^ 2 * mapB * mapA ^ 2) z = z := by
  have h1 : (mapA z : ℝ) ≤ 3 / 4 := by linarith [mapA_le_half h]
  have e : (mapA⁻¹ ^ 2 * mapB * mapA ^ 2 : UI ≃o UI) = mapA⁻¹ * (mapA⁻¹ * mapB * mapA) * mapA := by
    rw [inv_pow, pow_two, mul_inv_rev]; simp only [mul_assoc]
  rw [e, mul_apply', mul_apply', conj1_fix h1, inv_apply', OrderIso.symm_apply_apply]

/-- `A B⁻¹` fixes `[3/4, 1]` pointwise. -/
lemma AB_fix {z : UI} (h : 3 / 4 ≤ (z : ℝ)) : (mapA * mapB⁻¹) z = z := by
  rw [mul_apply']
  set w := mapB⁻¹ z with hw
  have hBw : mapB w = z := by
    rw [hw, inv_apply', OrderIso.apply_symm_apply]
  have hw78 : 7 / 8 ≤ (w : ℝ) := by
    by_contra hlt
    have hlt' : (w : ℝ) < 7 / 8 := not_le.mp hlt
    have h1 : bFun (w : ℝ) < bFun (7 / 8) := strictMono_bFun hlt'
    rw [bFun_of_mem2 (z := 7 / 8) (by norm_num) (by norm_num)] at h1
    have h2 : (mapB w : ℝ) = bFun (w : ℝ) := coe_mapB' w
    rw [hBw] at h2
    linarith
  have hz : (z : ℝ) = 2 * (w : ℝ) - 1 := by
    rw [← hBw, coe_mapB', bFun_of_mem3 hw78 w.2.2]
  ext1
  rw [coe_mapA', aFun_of_mem3 (by linarith) w.2.2, hz]

/-- The relators of `F₁` hold in `F` under `A ↦ mapA`, `B ↦ mapB`. -/
theorem relsF1_lift_eq_one_symF' : ∀ r ∈ relsF1, FreeGroup.lift symF r = 1 := by
  intro r hr
  simp only [relsF1, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, symF]
    have hc : (mapA * mapB⁻¹) * (mapA⁻¹ * mapB * mapA) = (mapA⁻¹ * mapB * mapA) * (mapA * mapB⁻¹) :=
      comm_of_fixed ⟨3 / 4, by norm_num, by norm_num⟩ _ _
        (fun z hz => AB_fix (Subtype.coe_le_coe.mpr hz)) (fun z hz => conj1_fix (Subtype.coe_le_coe.mpr hz))
    rw [hc]; group
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, symF]
    have hc : (mapA * mapB⁻¹) * (mapA⁻¹ ^ 2 * mapB * mapA ^ 2)
        = (mapA⁻¹ ^ 2 * mapB * mapA ^ 2) * (mapA * mapB⁻¹) :=
      comm_of_fixed ⟨3 / 4, by norm_num, by norm_num⟩ _ _
        (fun z hz => AB_fix (Subtype.coe_le_coe.mpr hz)) (fun z hz => conj2_fix (Subtype.coe_le_coe.mpr hz))
    rw [hc]; group

/-- `X` is the generic family for `a = mapA`, `b = mapB`. -/
lemma X_eq_genY : X = genY mapA mapB := by
  funext n; cases n <;> rfl

lemma X_h2 : mapB⁻¹ * X 2 * mapB = X 3 := by
  rw [X_eq_genY, genY_two, genY_succ_succ _ _ 1, genY_two]
  apply conj_eq_of_comm_relator
  have h := relsF1_lift_eq_one_symF' _ (Set.mem_insert _ _)
  simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, symF] using h

lemma X_h3 : mapB⁻¹ * X 3 * mapB = X 4 := by
  rw [X_eq_genY, genY_three, genY_succ_succ _ _ 2, genY_three]
  apply conj_eq_of_comm_relator
  have h := relsF1_lift_eq_one_symF' _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simpa only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, symF] using h

/-- The relations `Xₖ⁻¹ Xₙ Xₖ = X_{n+1}` (`k < n`) in `F`. -/
theorem X_conj (k n : ℕ) (hkn : k < n) : (X k)⁻¹ * X n * X k = X (n + 1) := by
  rw [X_eq_genY]
  exact genY_conj _ _ (by rw [← X_eq_genY]; exact X_h2) (by rw [← X_eq_genY]; exact X_h3) k n hkn

end S3
end CannonFloydParry

/-! # Section 3: positive words in `F₂`

Every element of `F₂` is `P N⁻¹` with `P`, `N` positive words (CFP p. 226): a generator or an
inverse generator multiplied into such a product is absorbed, using only the defining relations
`xₖ⁻¹ xₙ xₖ = x_{n+1}`. -/

namespace CannonFloydParry
namespace S3

open PresentedGroup

/-! ### Words -/

lemma wordF2_eq (cs : List ℕ) : wordF2 cs = wordFromF2 0 cs := rfl

lemma wordFromF2_nil (i : ℕ) : wordFromF2 i [] = 1 := rfl

lemma wordFromF2_cons (i c : ℕ) (cs : List ℕ) :
    wordFromF2 i (c :: cs) = (of i : F2) ^ c * wordFromF2 (i + 1) cs := rfl

lemma wordFromF2_replicate_zero : ∀ (n i : ℕ), wordFromF2 i (List.replicate n 0) = 1
  | 0, _ => rfl
  | n + 1, i => by
    rw [List.replicate_succ, wordFromF2_cons, pow_zero, one_mul]
    exact wordFromF2_replicate_zero n (i + 1)

lemma wordFromF2_append : ∀ (cs : List ℕ) (i : ℕ) (ds : List ℕ),
    wordFromF2 i (cs ++ ds) = wordFromF2 i cs * wordFromF2 (i + cs.length) ds := by
  intro cs
  induction cs with
  | nil => intro i ds; simp [wordFromF2_nil]
  | cons c cs ih =>
    intro i ds
    rw [List.cons_append, wordFromF2_cons, wordFromF2_cons, ih, mul_assoc, List.length_cons,
      show i + 1 + cs.length = i + (cs.length + 1) by omega]

lemma wordFromF2_pad {a b : ℕ} (hab : a ≤ b) (es : List ℕ) :
    wordFromF2 b es = wordFromF2 a (List.replicate (b - a) 0 ++ es) := by
  rw [wordFromF2_append, wordFromF2_replicate_zero, one_mul, List.length_replicate,
    show a + (b - a) = b by omega]

lemma of_eq_wordF2 (m : ℕ) : (of m : F2) = wordF2 (List.replicate m 0 ++ [1]) := by
  rw [wordF2_eq, wordFromF2_append, wordFromF2_replicate_zero, one_mul, List.length_replicate,
    zero_add, wordFromF2_cons, wordFromF2_nil, pow_one, mul_one]

/-! ### Pushing a generator through a positive word -/

lemma x_comm {k n : ℕ} (hkn : k < n) : (of n : F2) * of k = of k * of (n + 1) := by
  rw [← F2_rel k n hkn]; group

lemma x_pow_comm {i k : ℕ} (hik : i < k) :
    ∀ d : ℕ, (of k : F2) * of i ^ d = of i ^ d * of (k + d) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, x_comm (by omega), ← mul_assoc, ← pow_succ,
      show k + d + 1 = k + (d + 1) by omega]

lemma x_mul_wordFrom : ∀ (ds : List ℕ) (k i : ℕ),
    ∃ es, (of k : F2) * wordFromF2 i ds = wordFromF2 (min i k) es := by
  intro ds
  induction ds with
  | nil =>
    intro k i
    refine ⟨List.replicate (k - min i k) 0 ++ [1], ?_⟩
    rw [wordFromF2_nil, mul_one, ← wordFromF2_pad (by omega), wordFromF2_cons, wordFromF2_nil,
      pow_one, mul_one]
  | cons d ds ih =>
    intro k i
    rcases Nat.lt_or_ge i k with hik | hki
    · -- `k > i`: commute past `xᵢ ^ d`, raising the index
      obtain ⟨es', hes'⟩ := ih (k + d) (i + 1)
      rw [show min (i + 1) (k + d) = i + 1 by omega] at hes'
      refine ⟨d :: es', ?_⟩
      rw [wordFromF2_cons, ← mul_assoc, x_pow_comm hik, mul_assoc, hes', wordFromF2_cons,
        show min i k = i by omega]
    · rcases Nat.eq_or_lt_of_le hki with rfl | hki'
      · -- `k = i`: absorbed into the leading power
        refine ⟨(d + 1) :: ds, ?_⟩
        rw [wordFromF2_cons, ← mul_assoc, ← pow_succ', wordFromF2_cons, min_self]
      · -- `k < i`: the generator becomes a new leading letter, with zero padding
        refine ⟨1 :: (List.replicate (i - (k + 1)) 0 ++ d :: ds), ?_⟩
        rw [wordFromF2_pad (show k + 1 ≤ i by omega) (d :: ds), wordFromF2_cons, pow_one,
          show min i k = k by omega]

lemma x_pow_mul_wordFrom : ∀ (c k m : ℕ) (es : List ℕ),
    ∃ es', (of k : F2) ^ c * wordFromF2 m es = wordFromF2 (min m k) es' := by
  intro c
  induction c with
  | zero =>
    intro k m es
    exact ⟨_, by rw [pow_zero, one_mul, wordFromF2_pad (Nat.min_le_left m k)]⟩
  | succ c ih =>
    intro k m es
    obtain ⟨es₁, h₁⟩ := ih k m es
    obtain ⟨es₂, h₂⟩ := x_mul_wordFrom es₁ k (min m k)
    refine ⟨es₂, ?_⟩
    rw [pow_succ', mul_assoc, h₁, h₂, show min (min m k) k = min m k by omega]

lemma wordFrom_mul_wordFrom : ∀ (cs : List ℕ) (i j : ℕ) (ds : List ℕ),
    ∃ es, wordFromF2 i cs * wordFromF2 j ds = wordFromF2 (min i j) es := by
  intro cs
  induction cs with
  | nil =>
    intro i j ds
    exact ⟨_, by rw [wordFromF2_nil, one_mul, wordFromF2_pad (Nat.min_le_right i j)]⟩
  | cons c cs ih =>
    intro i j ds
    obtain ⟨es₁, h₁⟩ := ih (i + 1) j ds
    obtain ⟨es₂, h₂⟩ := x_pow_mul_wordFrom c i (min (i + 1) j) es₁
    refine ⟨es₂, ?_⟩
    rw [wordFromF2_cons, mul_assoc, h₁, h₂, show min (min (i + 1) j) i = min i j by omega]

/-- Positive words are closed under multiplication. -/
lemma pos_mul_pos (cs ds : List ℕ) : ∃ es, wordF2 cs * wordF2 ds = wordF2 es := by
  obtain ⟨es, hes⟩ := wordFrom_mul_wordFrom cs 0 0 ds
  exact ⟨es, by rw [wordF2_eq, wordF2_eq, wordF2_eq, hes, min_self]⟩

/-! ### Pushing an inverse generator through a positive word -/

lemma x_inv_comm_lt {i j : ℕ} (hij : i < j) : (of i : F2)⁻¹ * of j = of (j + 1) * (of i)⁻¹ := by
  rw [← F2_rel i j hij]; group

lemma x_inv_comm_pow_lt {i j : ℕ} (hij : i < j) :
    ∀ c : ℕ, (of i : F2)⁻¹ * of j ^ c = of (j + 1) ^ c * (of i)⁻¹ := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, x_inv_comm_lt hij, ← mul_assoc, ← pow_succ]

lemma x_inv_mul_wordFrom_of_lt : ∀ (cs : List ℕ) (i j : ℕ), i < j →
    (of i : F2)⁻¹ * wordFromF2 j cs = wordFromF2 (j + 1) cs * (of i)⁻¹ := by
  intro cs
  induction cs with
  | nil => intro i j _; simp [wordFromF2_nil]
  | cons c cs ih =>
    intro i j hij
    rw [wordFromF2_cons, wordFromF2_cons, ← mul_assoc, x_inv_comm_pow_lt hij, mul_assoc,
      ih i (j + 1) (by omega), mul_assoc]

lemma x_inv_mul_x_pow_gt {i j : ℕ} (hji : j < i) (c : ℕ) :
    (of i : F2)⁻¹ * of j ^ c = of j ^ c * (of (i + c))⁻¹ := by
  calc (of i : F2)⁻¹ * of j ^ c
      = (of i)⁻¹ * (of j ^ c * of (i + c)) * (of (i + c))⁻¹ := by group
    _ = (of i)⁻¹ * (of i * of j ^ c) * (of (i + c))⁻¹ := by rw [x_pow_comm hji c]
    _ = of j ^ c * (of (i + c))⁻¹ := by group

/-- An inverse generator times a positive word is a positive word times `1` or an inverse
generator. -/
lemma x_inv_mul_wordFrom : ∀ (cs : List ℕ) (i j : ℕ),
    ∃ (cs' : List ℕ) (q : F2), (q = 1 ∨ ∃ m, q = (of m)⁻¹) ∧
      (of i : F2)⁻¹ * wordFromF2 j cs = wordFromF2 j cs' * q := by
  intro cs
  induction cs with
  | nil =>
    intro i j
    exact ⟨[], (of i)⁻¹, Or.inr ⟨i, rfl⟩, by simp [wordFromF2_nil]⟩
  | cons c cs ih =>
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨0 :: c :: cs, (of i)⁻¹, Or.inr ⟨i, rfl⟩, ?_⟩
      rw [x_inv_mul_wordFrom_of_lt _ _ _ hij, wordFromF2_cons j 0, pow_zero, one_mul]
    · rcases c with _ | c
      · refine ⟨0 :: 0 :: cs, (of i)⁻¹, Or.inr ⟨i, rfl⟩, ?_⟩
        rw [wordFromF2_cons, pow_zero, one_mul, x_inv_mul_wordFrom_of_lt _ _ _ (by omega),
          wordFromF2_cons i 0, pow_zero, one_mul, wordFromF2_cons (i + 1) 0, pow_zero, one_mul]
      · refine ⟨c :: cs, 1, Or.inl rfl, ?_⟩
        rw [wordFromF2_cons, pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
          wordFromF2_cons, mul_one]
    · obtain ⟨cs', q, hq, h⟩ := ih (i + c) (j + 1)
      refine ⟨c :: cs', q, hq, ?_⟩
      rw [wordFromF2_cons, ← mul_assoc, x_inv_mul_x_pow_gt hji c, mul_assoc, h, wordFromF2_cons,
        mul_assoc]

/-- Every element of `F₂` is a positive word times the inverse of a positive word. -/
theorem exists_wordF2_pair (g : F2) : ∃ as bs : List ℕ, g = wordF2 bs * (wordF2 as)⁻¹ := by
  have hg : g ∈ Subgroup.closure (Set.range (of : ℕ → F2)) := by
    rw [closure_range_of]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], [], by simp [wordF2_eq, wordFromF2_nil]⟩
  | mul_left x hx y _ ih =>
    obtain ⟨n, rfl⟩ := hx
    obtain ⟨as, bs, rfl⟩ := ih
    obtain ⟨es, hes⟩ := pos_mul_pos (List.replicate n 0 ++ [1]) bs
    exact ⟨as, es, by rw [← mul_assoc, ← hes, ← of_eq_wordF2]⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨n, rfl⟩ := hx
    obtain ⟨as, bs, rfl⟩ := ih
    obtain ⟨cs', q, hq, h⟩ := x_inv_mul_wordFrom bs n 0
    rw [← wordF2_eq, ← wordF2_eq] at h
    rcases hq with rfl | ⟨m, rfl⟩
    · exact ⟨as, cs', by rw [← mul_assoc, h, mul_one]⟩
    · obtain ⟨es, hes⟩ := pos_mul_pos as (List.replicate m 0 ++ [1])
      refine ⟨es, cs', ?_⟩
      rw [← mul_assoc, h, ← hes, ← of_eq_wordF2, mul_inv_rev, mul_assoc]

end S3
end CannonFloydParry

/-! # Section 3: normal forms in `F₂` (Theorem 3.4, existence)

Starting from `P N⁻¹` (`S3_pos`), pad to equal length and then reduce: a common trailing zero is
dropped; a common positive last exponent is cancelled; and an interior pair `aₖ, bₖ > 0` with
`a_{k+1} = b_{k+1} = 0` is shortened by conjugating the tail by `xₖ`, which lowers every index
`≥ k+2` by one (CFP p. 226).  Each step lowers `Σaᵢ + Σbᵢ + length`, so the process stops at a
normal form unless the element is `1`. -/

namespace CannonFloydParry
namespace S3

open PresentedGroup

/-! ### Conjugating a tail by `xₖ` -/

lemma x_conj_x {k j : ℕ} (h : k + 1 ≤ j) : (of k : F2) * of (j + 1) * (of k)⁻¹ = of j := by
  rw [← F2_rel k j (by omega)]; group

lemma x_conj_x_pow {k j : ℕ} (h : k + 1 ≤ j) (c : ℕ) :
    (of k : F2) * of (j + 1) ^ c * (of k)⁻¹ = of j ^ c := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ, pow_succ, ← ih, ← x_conj_x h]; group

lemma x_conj_wordFrom : ∀ (cs : List ℕ) (k j : ℕ), k + 1 ≤ j →
    (of k : F2) * wordFromF2 (j + 1) cs * (of k)⁻¹ = wordFromF2 j cs := by
  intro cs
  induction cs with
  | nil => intro k j _; simp [wordFromF2_nil]
  | cons c cs ih =>
    intro k j h
    rw [wordFromF2_cons, wordFromF2_cons, ← x_conj_x_pow h c, ← ih k (j + 1) (by omega)]
    group

/-! ### List bookkeeping -/

lemma getD_eq_getElem' (l : List ℕ) (i : ℕ) (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

lemma eq_take_append_cons_cons (l : List ℕ) (i : ℕ) (h : i + 1 < l.length) :
    l = l.take i ++ l.getD i 0 :: l.getD (i + 1) 0 :: l.drop (i + 1 + 1) := by
  rw [getD_eq_getElem' l i (by omega), getD_eq_getElem' l (i + 1) h,
    ← List.drop_eq_getElem_cons h, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]

lemma getD_append_singleton : ∀ (l : List ℕ) (a : ℕ), (l ++ [a]).getD l.length 0 = a
  | [], a => rfl
  | x :: l, a => by
    simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact getD_append_singleton l a

lemma tail_word (bs₁ : List ℕ) (n b : ℕ) (h : bs₁.length = n) :
    wordFromF2 0 (bs₁ ++ [b]) = wordFromF2 0 bs₁ * (of n : F2) ^ b := by
  rw [wordFromF2_append, h, zero_add, wordFromF2_cons, wordFromF2_nil, mul_one]

/-! ### The three reductions -/

/-- Cancelling an interior pair `aₖ, bₖ > 0` with `a_{k+1} = b_{k+1} = 0`. -/
lemma surgery (as bs : List ℕ) (k : ℕ) (hlen : as.length = bs.length) (hk : k + 1 < as.length)
    (hak : 0 < as.getD k 0) (hbk : 0 < bs.getD k 0)
    (hak1 : as.getD (k + 1) 0 = 0) (hbk1 : bs.getD (k + 1) 0 = 0) :
    ∃ as' bs' : List ℕ, as'.length = bs'.length ∧
      as'.sum + bs'.sum + as'.length + 1 ≤ as.sum + bs.sum + as.length ∧
      wordFromF2 0 bs * (wordFromF2 0 as)⁻¹ = wordFromF2 0 bs' * (wordFromF2 0 as')⁻¹ := by
  have hdA := eq_take_append_cons_cons as k hk
  have hdB := eq_take_append_cons_cons bs k (by omega)
  obtain ⟨a', ha'⟩ : ∃ a', as.getD k 0 = a' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hak).symm⟩
  obtain ⟨b', hb'⟩ : ∃ b', bs.getD k 0 = b' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hbk).symm⟩
  rw [ha', hak1] at hdA
  rw [hb', hbk1] at hdB
  have hA1 : (as.take k).length = k := by simp; omega
  have hB1 : (bs.take k).length = k := by simp; omega
  generalize as.take k = as₁ at hdA hA1
  generalize bs.take k = bs₁ at hdB hB1
  generalize as.drop (k + 1 + 1) = as₂ at hdA
  generalize bs.drop (k + 1 + 1) = bs₂ at hdB
  refine ⟨as₁ ++ a' :: as₂, bs₁ ++ b' :: bs₂, ?_, ?_, ?_⟩
  · have := congrArg List.length hdA
    have := congrArg List.length hdB
    simp only [List.length_append, List.length_cons] at *
    omega
  · have := congrArg List.length hdA
    have := congrArg List.sum hdA
    have := congrArg List.sum hdB
    simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons] at *
    omega
  · rw [hdA, hdB]
    simp only [wordFromF2_append, wordFromF2_cons, hA1, hB1, zero_add, pow_zero, one_mul]
    rw [← x_conj_wordFrom as₂ k (k + 1) (by omega), ← x_conj_wordFrom bs₂ k (k + 1) (by omega)]
    group

/-- The reduction, with `μ` as fuel bounding `Σaᵢ + Σbᵢ + length`. -/
theorem reduce : ∀ (μ : ℕ) (as bs : List ℕ), as.length = bs.length →
    as.sum + bs.sum + as.length ≤ μ →
    wordFromF2 0 bs * (wordFromF2 0 as)⁻¹ ≠ 1 →
    ∃ as' bs', IsNormalFormData as' bs' ∧
      wordFromF2 0 bs * (wordFromF2 0 as)⁻¹ = wordFromF2 0 bs' * (wordFromF2 0 as')⁻¹ := by
  intro μ
  induction μ with
  | zero =>
    intro as bs hlen hμ hne
    have ha : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha; subst hb
    exact absurd (by simp [wordFromF2_nil]) hne
  | succ μ ih =>
    intro as bs hlen hμ hne
    rcases List.eq_nil_or_concat as with rfl | ⟨as₁, a, rfl⟩
    · have hb : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst hb
      exact absurd (by simp [wordFromF2_nil]) hne
    rw [List.concat_eq_append] at *
    rcases List.eq_nil_or_concat bs with rfl | ⟨bs₁, b, rfl⟩
    · simp at hlen
    rw [List.concat_eq_append] at *
    have hlen1 : as₁.length = bs₁.length := by simpa using hlen
    have hwa := tail_word as₁ as₁.length a rfl
    have hwb := tail_word bs₁ as₁.length b hlen1.symm
    -- interior violation first
    by_cases hv : ∃ k, k + 1 < (as₁ ++ [a]).length ∧ 0 < (as₁ ++ [a]).getD k 0 ∧
        0 < (bs₁ ++ [b]).getD k 0 ∧ (as₁ ++ [a]).getD (k + 1) 0 = 0 ∧
        (bs₁ ++ [b]).getD (k + 1) 0 = 0
    · obtain ⟨k, hk, hak, hbk, hak1, hbk1⟩ := hv
      obtain ⟨as', bs', hlen', hμ', heq⟩ := surgery _ _ k hlen hk hak hbk hak1 hbk1
      obtain ⟨as'', bs'', hnf, heq'⟩ := ih as' bs' hlen' (by omega) (by rw [← heq]; exact hne)
      exact ⟨as'', bs'', hnf, heq.trans heq'⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
    · -- both last entries zero: drop them
      have heq : wordFromF2 0 (bs₁ ++ [0]) * (wordFromF2 0 (as₁ ++ [0]))⁻¹
          = wordFromF2 0 bs₁ * (wordFromF2 0 as₁)⁻¹ := by
        rw [hwa, hwb, pow_zero, mul_one, mul_one]
      obtain ⟨as'', bs'', hnf, heq'⟩ := ih as₁ bs₁ hlen1
        (by simp only [List.length_append, List.length_singleton, List.sum_append,
              List.sum_singleton] at hμ; omega)
        (by rw [← heq]; exact hne)
      exact ⟨as'', bs'', hnf, heq.trans heq'⟩
    · -- `a = 0 < b`, no interior violation: already a normal form
      refine ⟨as₁ ++ [0], bs₁ ++ [b], ⟨by simp, by simpa using hlen, ?_, ?_⟩, rfl⟩
      · left
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [getD_append_singleton, hlen1, getD_append_singleton]
        exact ⟨rfl, hb⟩
      · intro k hk hak hbk
        by_contra hcon
        exact hv ⟨k, hk, hak, hbk, by omega, by omega⟩
    · -- `b = 0 < a`
      refine ⟨as₁ ++ [a], bs₁ ++ [0], ⟨by simp, by simpa using hlen, ?_, ?_⟩, rfl⟩
      · right
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [getD_append_singleton, hlen1, getD_append_singleton]
        exact ⟨ha, rfl⟩
      · intro k hk hak hbk
        by_contra hcon
        exact hv ⟨k, hk, hak, hbk, by omega, by omega⟩
    · -- both positive: cancel one from each
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have heq : wordFromF2 0 (bs₁ ++ [b' + 1]) * (wordFromF2 0 (as₁ ++ [a' + 1]))⁻¹
          = wordFromF2 0 (bs₁ ++ [b']) * (wordFromF2 0 (as₁ ++ [a']))⁻¹ := by
        rw [hwa, hwb, tail_word as₁ as₁.length a' rfl, tail_word bs₁ as₁.length b' hlen1.symm]
        group
      obtain ⟨as'', bs'', hnf, heq'⟩ := ih (as₁ ++ [a']) (bs₁ ++ [b']) (by simpa using hlen)
        (by simp only [List.length_append, List.length_singleton, List.sum_append,
              List.sum_singleton] at hμ ⊢; omega)
        (by rw [← heq]; exact hne)
      exact ⟨as'', bs'', hnf, heq.trans heq'⟩

/-- Theorem 3.4 for `F₂`, existence half: every nontrivial element has a normal form. -/
theorem exists_isNormalFormData_F2' (x : F2) (hx : x ≠ 1) :
    ∃ as bs : List ℕ, IsNormalFormData as bs ∧ x = wordF2 bs * (wordF2 as)⁻¹ := by
  obtain ⟨as, bs, rfl⟩ := exists_wordF2_pair x
  have e1 : wordF2 as = wordFromF2 0 (as ++ List.replicate (max as.length bs.length - as.length) 0) := by
    rw [wordF2_eq, wordFromF2_append, wordFromF2_replicate_zero, mul_one]
  have e2 : wordF2 bs = wordFromF2 0 (bs ++ List.replicate (max as.length bs.length - bs.length) 0) := by
    rw [wordF2_eq, wordFromF2_append, wordFromF2_replicate_zero, mul_one]
  rw [e1, e2] at hx ⊢
  obtain ⟨as', bs', hnf, heq⟩ := reduce _ _ _ (by simp only [List.length_append, List.length_replicate]; omega) le_rfl hx
  exact ⟨as', bs', hnf, heq⟩

end S3
end CannonFloydParry

/-! # Section 3: Theorem 3.4, `F₂ ≅ F`

`Xₙ ↦ Xₙ` is a homomorphism `F₂ → F` by the relations in `F` (`S3_conc`); it is onto because
`A = X₀`, `B = X₁` generate `F` (Corollary 2.6, imported), and one-to-one because a nontrivial
element of `F₂` has a normal form (`S3_nf`) whose image is a normal form in `F`, which is not
the identity (Theorem 2.5 / Corollary-Definition 2.7, imported). -/

namespace CannonFloydParry
namespace S3

open PresentedGroup

lemma mapA_mem_F' : mapA ∈ F := by
  rw [← closure_mapA_mapB_eq_F]; exact Subgroup.subset_closure (by simp)

lemma mapB_mem_F' : mapB ∈ F := by
  rw [← closure_mapA_mapB_eq_F]; exact Subgroup.subset_closure (by simp)

lemma X_mem_F (n : ℕ) : X n ∈ F := by
  cases n with
  | zero => exact mapA_mem_F'
  | succ n =>
    exact F.mul_mem (F.mul_mem (F.inv_mem (F.pow_mem mapA_mem_F' n)) mapB_mem_F')
      (F.pow_mem mapA_mem_F' n)

/-- `Xₙ` as an element of the subgroup `F`. -/
noncomputable def XF (n : ℕ) : F := ⟨X n, X_mem_F n⟩

@[simp] lemma coe_XF (n : ℕ) : ((XF n : F) : UI ≃o UI) = X n := rfl

lemma relsF2_lift_eq_one_XF : ∀ r ∈ relsF2, FreeGroup.lift XF r = 1 := by
  rintro r ⟨k, n, hkn, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  apply Subtype.ext
  push_cast
  rw [coe_XF, coe_XF, coe_XF, X_conj k n hkn, mul_inv_cancel]

/-- The homomorphism `F₂ → F`, `Xₙ ↦ Xₙ`. -/
noncomputable def φ2F : F2 →* F := toGroup relsF2_lift_eq_one_XF

lemma φ2F_of (n : ℕ) : φ2F (of n) = XF n := toGroup.of _

lemma φ2F_wordFrom : ∀ (cs : List ℕ) (i : ℕ),
    ((φ2F (wordFromF2 i cs) : F) : UI ≃o UI) = wordFrom i cs := by
  intro cs
  induction cs with
  | nil => intro i; rw [wordFromF2_nil, map_one]; rfl
  | cons c cs ih =>
    intro i
    rw [wordFromF2_cons, map_mul, map_pow, φ2F_of, wordFrom]
    push_cast
    rw [coe_XF, ih]

lemma φ2F_surjective : Function.Surjective φ2F := by
  intro g
  have hg : (g : UI ≃o UI) ∈ Subgroup.closure ({mapA, mapB} : Set (UI ≃o UI)) := by
    rw [closure_mapA_mapB_eq_F]; exact g.2
  have hle : Subgroup.closure ({mapA, mapB} : Set (UI ≃o UI)) ≤ (F.subtype.comp φ2F).range := by
    refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨of 0, by rw [MonoidHom.comp_apply, φ2F_of]; rfl⟩
    · exact ⟨of 1, by rw [MonoidHom.comp_apply, φ2F_of, Subgroup.coe_subtype, coe_XF, X_one]⟩
  obtain ⟨x, hx⟩ := hle hg
  exact ⟨x, Subtype.ext hx⟩

lemma φ2F_injective : Function.Injective φ2F := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  obtain ⟨as, bs, hnf, rfl⟩ := exists_isNormalFormData_F2' x hne
  apply word_ne_one_of_isNormalFormData hnf
  have h := congrArg (fun y : F => (y : UI ≃o UI)) hx
  simp only [map_mul, map_inv] at h
  push_cast at h
  rw [wordF2_eq, wordF2_eq, φ2F_wordFrom, φ2F_wordFrom] at h
  exact h

/-- Theorem 3.4 for `F₂`: `F₂ ≅ F` with `Xₙ ↦ Xₙ`. -/
theorem exists_mulEquiv_F2_F' : ∃ e : F2 ≃* F, ∀ n, ((e (of n) : F) : UI ≃o UI) = X n := by
  refine ⟨MulEquiv.ofBijective φ2F ⟨φ2F_injective, φ2F_surjective⟩, fun n => ?_⟩
  show ((φ2F (of n) : F) : UI ≃o UI) = X n
  rw [φ2F_of, coe_XF]

end S3
end CannonFloydParry

/-! # Section 3: the goal `F₁ ≅ F`, and `F` is finitely presented -/

namespace CannonFloydParry
namespace S3

open PresentedGroup

/-- The goal: `F₁ ≅ F` with `A ↦ A`, `B ↦ B`. -/
theorem exists_mulEquiv_F1_F' :
    ∃ e : F1 ≃* F, ((e (of FormalAB.A) : F) : UI ≃o UI) = mapA ∧
      ((e (of FormalAB.B) : F) : UI ≃o UI) = mapB := by
  obtain ⟨e12, hA, hB⟩ := exists_mulEquiv_F1_F2'
  obtain ⟨e2F, hX⟩ := exists_mulEquiv_F2_F'
  refine ⟨e12.trans e2F, ?_, ?_⟩
  · rw [MulEquiv.trans_apply, hA, hX, X_zero]
  · rw [MulEquiv.trans_apply, hB, hX, X_one]

instance instFintypeFormalAB : Fintype FormalAB :=
  ⟨{FormalAB.A, FormalAB.B}, fun x => by cases x <;> simp⟩

lemma relsF1_finite : relsF1.Finite := by
  unfold relsF1
  exact (Set.finite_singleton _).insert _

instance instFiniteRelsF1 : Finite relsF1 := relsF1_finite.to_subtype

/-- `F` is finitely presented. -/
theorem isFinitelyPresented_F' : Group.IsFinitelyPresented F := by
  obtain ⟨e, -, -⟩ := exists_mulEquiv_F1_F'
  exact Group.IsFinitelyPresented.equiv e

end S3
end CannonFloydParry

open CannonFloydParry

theorem CannonFloydParry.exists_mulEquiv_F1_F :
    ∃ e : F1 ≃* F, ((e (PresentedGroup.of FormalAB.A) : F) : UI ≃o UI) = mapA ∧
      ((e (PresentedGroup.of FormalAB.B) : F) : UI ≃o UI) = mapB :=
  S3.exists_mulEquiv_F1_F'

end

section

namespace CFPIntervalMaps
open _root_.CannonFloydParry hiding chain_getD getD_getLast getD_mem one_le_leafCount getD_chain

-- Prove2me | solution 1 for CannonFloydParry.exists_represents
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-09-16T21:46:59.343033+00:00
-- url     : https://prove2.me/submissions/ad8bf154-6fa8-459b-9161-3b1245daf76a


/-!
# Dyadic piecewise-linear machinery for Cannon–Floyd–Parry Lemma 4.2

Shared development, kept as its own file while it is being built.  It is concatenated into the
self-contained solution files that are submitted to the platform.

Two independent parts:

* `SumPow` — the arithmetic core: a positive integer `q` is a sum of *exactly* `k` integer
  powers of two whenever `q < 2 ^ k`.
* the piecewise-linear constructor — from strictly monotone dyadic breakpoint data `s` and
  target data `t` whose consecutive gaps have power-of-two ratios, an order isomorphism of `ℝ`
  that is the identity off `[0,1]` and carries `s j` to `t j`.
-/

open CannonFloydParry

namespace CFPLib

/-! ### Sums of exactly `k` powers of two -/

/-- `SumPow k q`: the real number `q` is a sum of exactly `k` integer powers of two. -/
def SumPow (k : ℕ) (q : ℝ) : Prop :=
  ∃ l : List ℤ, l.length = k ∧ (l.map fun e => (2 : ℝ) ^ e).sum = q

lemma two_ne_zero' : (2 : ℝ) ≠ 0 := by norm_num

lemma SumPow.one (e : ℤ) : SumPow 1 ((2 : ℝ) ^ e) := ⟨[e], rfl, by simp⟩

lemma SumPow.cons {k : ℕ} {q : ℝ} (e : ℤ) (h : SumPow k q) :
    SumPow (k + 1) ((2 : ℝ) ^ e + q) := by
  obtain ⟨l, hl, hs⟩ := h
  exact ⟨e :: l, by simp [hl], by simp [hs]⟩

lemma halves (e : ℤ) : (2 : ℝ) ^ (e - 1) + (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ e := by
  have h : (2 : ℝ) ^ (e - 1) + (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (e - 1) := by
    rw [zpow_one]; ring
  rw [h, ← zpow_add₀ two_ne_zero']
  congr 1
  ring

/-- Splitting one summand in half increases the number of summands by one. -/
lemma SumPow.split {k : ℕ} {q : ℝ} (h : SumPow k q) (hk : 1 ≤ k) : SumPow (k + 1) q := by
  obtain ⟨l, hl, hs⟩ := h
  cases l with
  | nil => simp at hl; omega
  | cons e rest =>
      refine ⟨(e - 1) :: (e - 1) :: rest, by simpa using hl, ?_⟩
      simp only [List.map_cons, List.sum_cons] at hs ⊢
      rw [← add_assoc, halves, hs]

lemma SumPow.le {k m : ℕ} {q : ℝ} (h : SumPow k q) (hk : 1 ≤ k) (hm : k ≤ m) : SumPow m q := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases Nat.lt_or_ge k (m + 1) with hlt | hge
      · exact (ih (by omega)).split (by omega)
      · have : k = m + 1 := by omega
        exact this ▸ h

lemma sumPow_zpow {m : ℕ} (hm : 1 ≤ m) (e : ℤ) : SumPow m ((2 : ℝ) ^ e) :=
  (SumPow.one e).le le_rfl hm

/-- A positive integer is a sum of exactly `k` integer powers of two as soon as `q < 2 ^ k`. -/
lemma sumPow_nat : ∀ (k q : ℕ), 1 ≤ q → q < 2 ^ k → SumPow k (q : ℝ) := by
  intro k
  induction k with
  | zero => intro q h1 h2; simp at h2; omega
  | succ k ih =>
      intro q h1 h2
      rcases Nat.lt_or_ge q (2 ^ k) with hlt | hge
      · have hk : 1 ≤ k := by
          by_contra hc
          have : k = 0 := by omega
          subst this
          simp at hlt
          omega
        exact (ih q h1 hlt).split hk
      · set r := q - 2 ^ k with hr
        have hqr : (q : ℝ) = (2 : ℝ) ^ (k : ℤ) + (r : ℝ) := by
          have hq : q = 2 ^ k + r := by omega
          rw [hq]
          push_cast
          rw [zpow_natCast]
        have hrlt : r < 2 ^ k := by
          have h3 : q < 2 ^ (k + 1) := h2
          have h4 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · have hq2 : (q : ℝ) = (2 : ℝ) ^ (k : ℤ) := by rw [hqr, hr0]; simp
          rw [hq2]
          exact sumPow_zpow (by omega) _
        · rw [hqr]
          exact SumPow.cons _ (ih r hrpos hrlt)

/-! ### Dyadic arithmetic -/

lemma isDyadic_zero : IsDyadic (0 : ℝ) := ⟨0, 0, by norm_num⟩

lemma isDyadic_add {u v : ℝ} (hu : IsDyadic u) (hv : IsDyadic v) : IsDyadic (u + v) := by
  obtain ⟨m, k, rfl⟩ := hu
  obtain ⟨m', k', rfl⟩ := hv
  refine ⟨m * 2 ^ k' + m' * 2 ^ k, k + k', ?_⟩
  push_cast
  field_simp
  ring

lemma isDyadic_zpow (a : ℤ) : IsDyadic ((2 : ℝ) ^ a) := by
  rcases le_or_gt 0 a with h | h
  · refine ⟨2 ^ a.toNat, 0, ?_⟩
    have h1 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h
    push_cast
    rw [pow_zero, div_one, ← zpow_natCast, h1]
  · refine ⟨1, (-a).toNat, ?_⟩
    have h1 : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    push_cast
    rw [eq_div_iff (by positivity), ← zpow_natCast (2 : ℝ) ((-a).toNat), ← zpow_add₀ two_ne_zero',
      h1]
    simp

lemma isDyadic_natDiv (j M : ℕ) : IsDyadic ((j : ℝ) * (2 : ℝ) ^ (-(M : ℤ))) := by
  refine ⟨j, M, ?_⟩
  rw [zpow_neg, ← zpow_natCast (2 : ℝ) M]
  field_simp
  norm_cast

/-- A scaled sum of powers of two is dyadic. -/
lemma isDyadic_scaled_sum (l : List ℤ) (M : ℕ) :
    IsDyadic (((l.map fun e => (2 : ℝ) ^ e).sum) * (2 : ℝ) ^ (-(M : ℤ))) := by
  induction l with
  | nil => simpa using isDyadic_zero
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      refine isDyadic_add ?_ ih
      rw [← zpow_add₀ two_ne_zero']
      exact isDyadic_zpow _

/-! ### Assembling the exponent list -/

/-- A list all of whose entries vanish reads off as `0` at every index. -/
lemma getD_eq_zero_of_all {l : List ℤ} (h : ∀ e ∈ l, e = 0) (j : ℕ) : l.getD j 0 = 0 := by
  rcases Nat.lt_or_ge j l.length with hj | hj
  · rw [List.getD_eq_getElem l 0 hj]
    exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default l 0 hj]

/-- One gap's worth of exponents: the all-zero list when the gap keeps its length, and a
representation of the target length as a sum of powers of two otherwise. -/
lemma exists_block (k q : ℕ) (hq : 1 ≤ q) (hlt : q < 2 ^ k) :
    ∃ l : List ℤ, l.length = k ∧ (l.map fun e => (2 : ℝ) ^ e).sum = (q : ℝ) ∧
      (k = q → ∀ e ∈ l, e = 0) := by
  by_cases hkq : k = q
  · refine ⟨List.replicate k 0, by simp, ?_, fun _ e he => List.eq_of_mem_replicate he⟩
    simp [hkq]
  · obtain ⟨l, hl, hls⟩ := sumPow_nat k q hq hlt
    exact ⟨l, hl, hls, fun h => absurd h hkq⟩

/-- Concatenating the per-gap representations gives one exponent list whose prefix sums hit
every target partition point, and which is identically zero on any gap that keeps its length. -/
lemma exists_exponents : ∀ (n : ℕ) (k q : ℕ → ℕ), (∀ i, i < n → 1 ≤ k i) →
    (∀ i, i < n → 1 ≤ q i) → (∀ i, i < n → q i < 2 ^ (k i)) →
    ∃ L : List ℤ, L.length = ∑ i ∈ Finset.range n, k i ∧
      (∀ m, m ≤ n → ((L.take (∑ i ∈ Finset.range m, k i)).map fun e => (2 : ℝ) ^ e).sum
        = ∑ i ∈ Finset.range m, (q i : ℝ)) ∧
      (∀ i, i < n → k i = q i → ∀ j, ∑ i' ∈ Finset.range i, k i' ≤ j →
        j < ∑ i' ∈ Finset.range (i + 1), k i' → L.getD j 0 = 0) := by
  intro n
  induction n with
  | zero =>
      intro k q _ _ _
      refine ⟨[], by simp, ?_, ?_⟩
      · intro m hm
        have : m = 0 := by omega
        subst this
        simp
      · intro i hi
        omega
  | succ n ih =>
      intro k q hk hq hlt
      obtain ⟨L', hlen', hsum', hz'⟩ := ih k q (fun i hi => hk i (by omega))
        (fun i hi => hq i (by omega)) (fun i hi => hlt i (by omega))
      obtain ⟨l, hl, hls, hlz⟩ := exists_block (k n) (q n) (hq n (by omega)) (hlt n (by omega))
      have hfull : (L' ++ l).length = ∑ i ∈ Finset.range (n + 1), k i := by
        rw [List.length_append, hlen', hl, Finset.sum_range_succ]
      refine ⟨L' ++ l, hfull, ?_, ?_⟩
      · intro m hm
        rcases Nat.lt_or_ge m (n + 1) with h | h
        · have hmn : m ≤ n := by omega
          have hle : ∑ i ∈ Finset.range m, k i ≤ L'.length := by
            rw [hlen']
            have hsub : Finset.range m ⊆ Finset.range n := Finset.range_subset_range.mpr hmn
            exact Finset.sum_le_sum_of_subset hsub
          rw [List.take_append_of_le_length hle]
          exact hsum' m (by omega)
        · have hmn : m = n + 1 := by omega
          subst hmn
          have hLfull : L'.take (∑ i ∈ Finset.range n, k i) = L' := by
            rw [← hlen', List.take_length]
          have hL' : ((L'.map fun e => (2 : ℝ) ^ e).sum) = ∑ i ∈ Finset.range n, (q i : ℝ) := by
            have hh := hsum' n le_rfl
            rwa [hLfull] at hh
          rw [← hfull, List.take_length, List.map_append, List.sum_append, hL', hls,
            Finset.sum_range_succ]
      · intro i hi hkq j hj1 hj2
        rcases Nat.lt_or_ge i n with h | h
        · -- the block lies inside `L'`
          have hjlt : j < L'.length := by
            rw [hlen']
            have hsub : Finset.range (i + 1) ⊆ Finset.range n :=
              Finset.range_subset_range.mpr (by omega)
            have := Finset.sum_le_sum_of_subset (f := k) hsub
            omega
          rw [List.getD_append _ _ _ _ hjlt]
          exact hz' i h hkq j hj1 hj2
        · -- the last block, which is all zeros
          have hin : i = n := by omega
          subst hin
          have hjge : L'.length ≤ j := by rw [hlen']; exact hj1
          rw [List.getD_append_right _ _ _ _ hjge]
          exact getD_eq_zero_of_all (hlz hkq) _

/-! ### The clamp ("ramp") function -/

/-- `ramp a b z` is the length of `[a, b] ∩ (-∞, z]`, for `a ≤ b`. -/
noncomputable def ramp (a b z : ℝ) : ℝ := min (max z a) b - a

lemma ramp_of_le_left {a b z : ℝ} (h : z ≤ a) (hab : a ≤ b) : ramp a b z = 0 := by
  unfold ramp
  rw [max_eq_right h, min_eq_left hab]
  ring

lemma ramp_of_right_le {a b z : ℝ} (h : b ≤ z) (hab : a ≤ b) : ramp a b z = b - a := by
  unfold ramp
  rw [max_eq_left (hab.trans h), min_eq_right h]

lemma ramp_of_mem {a b z : ℝ} (h1 : a ≤ z) (h2 : z ≤ b) : ramp a b z = z - a := by
  unfold ramp
  rw [max_eq_left h1, min_eq_left h2]

lemma ramp_mono (a b : ℝ) : Monotone (ramp a b) := by
  intro z w h
  unfold ramp
  have : max z a ≤ max w a := max_le_max h le_rfl
  exact sub_le_sub_right (min_le_min this le_rfl) a

/-! ### Piecewise-linear data -/

/-- The data of a dyadic piecewise-linear order isomorphism of `[0,1]`: breakpoints `s`,
targets `t`, and slope exponents `e`. -/
structure PLData where
  N : ℕ
  s : ℕ → ℝ
  t : ℕ → ℝ
  e : ℕ → ℤ
  hN : 1 ≤ N
  hs0 : s 0 = 0
  hsN : s N = 1
  ht0 : t 0 = 0
  htN : t N = 1
  hsmono : ∀ j, j < N → s j < s (j + 1)
  hslope : ∀ j, j < N → t (j + 1) - t j = (2 : ℝ) ^ (e j) * (s (j + 1) - s j)
  hsdy : ∀ j, j ≤ N → IsDyadic (s j)
  htdy : ∀ j, j ≤ N → IsDyadic (t j)

namespace PLData

variable (D : PLData)

lemma s_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.N) : D.s i ≤ D.s j := by
  induction j with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · exact (ih (by omega) (by omega)).trans (le_of_lt (D.hsmono j (by omega)))
      · have : i = j + 1 := by omega
        simp [this]

lemma s_nonneg {j : ℕ} (hj : j ≤ D.N) : 0 ≤ D.s j := by
  have := D.s_le (Nat.zero_le j) hj
  rwa [D.hs0] at this

lemma s_le_one {j : ℕ} (hj : j ≤ D.N) : D.s j ≤ 1 := by
  have := D.s_le hj le_rfl
  rwa [D.hsN] at this

lemma t_sub {j : ℕ} (hj : j < D.N) : D.t j < D.t (j + 1) := by
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (D.e j) := zpow_pos (by norm_num) _
  have h2 : 0 < D.s (j + 1) - D.s j := sub_pos.mpr (D.hsmono j hj)
  have := D.hslope j hj
  nlinarith

lemma t_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.N) : D.t i ≤ D.t j := by
  induction j with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · exact (ih (by omega) (by omega)).trans (le_of_lt (D.t_sub (by omega)))
      · have : i = j + 1 := by omega
        simp [this]

/-- Partial sums of the target gaps: `∑_{j < k} (t (j+1) - t j) = t k`. -/
lemma sum_gaps (k : ℕ) : ∑ j ∈ Finset.range k, (D.t (j + 1) - D.t j) = D.t k - D.t 0 :=
  Finset.sum_range_sub (fun j => D.t j) k

/-- The underlying function. -/
noncomputable def fn (z : ℝ) : ℝ :=
  min z 0 + (∑ j ∈ Finset.range D.N, (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) z)
    + max (z - 1) 0

lemma fn_monotone : Monotone D.fn := by
  intro z w hzw
  unfold fn
  have h1 : min z 0 ≤ min w 0 := min_le_min hzw le_rfl
  have h2 : ∀ j ∈ Finset.range D.N,
      (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) z
        ≤ (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) w := fun j _ =>
    mul_le_mul_of_nonneg_left (ramp_mono _ _ hzw) (le_of_lt (zpow_pos (by norm_num) _))
  have h3 : max (z - 1) 0 ≤ max (w - 1) 0 := max_le_max (sub_le_sub_right hzw 1) le_rfl
  exact add_le_add (add_le_add h1 (Finset.sum_le_sum h2)) h3

lemma fn_of_nonpos {z : ℝ} (hz : z ≤ 0) : D.fn z = z := by
  unfold fn
  have h1 : min z 0 = z := min_eq_left hz
  have h2 : max (z - 1) 0 = 0 := max_eq_right (by linarith)
  have h3 : ∀ j ∈ Finset.range D.N,
      (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) z = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ramp_of_le_left (hz.trans (D.s_nonneg (by omega)))
      (le_of_lt (D.hsmono j hj)), mul_zero]
  rw [h1, h2, Finset.sum_congr rfl h3]
  simp

lemma total_mass : ∑ j ∈ Finset.range D.N,
    (2 : ℝ) ^ (D.e j) * (D.s (j + 1) - D.s j) = 1 := by
  have h : ∀ j ∈ Finset.range D.N,
      (2 : ℝ) ^ (D.e j) * (D.s (j + 1) - D.s j) = D.t (j + 1) - D.t j := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact (D.hslope j hj).symm
  rw [Finset.sum_congr rfl h, D.sum_gaps D.N, D.ht0, D.htN]
  ring

lemma fn_of_one_le {z : ℝ} (hz : 1 ≤ z) : D.fn z = z := by
  unfold fn
  have h1 : min z 0 = 0 := min_eq_right (by linarith)
  have h2 : max (z - 1) 0 = z - 1 := max_eq_left (by linarith)
  have h3 : ∀ j ∈ Finset.range D.N,
      (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) z
        = (2 : ℝ) ^ (D.e j) * (D.s (j + 1) - D.s j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ramp_of_right_le ((D.s_le_one (by omega)).trans hz) (le_of_lt (D.hsmono j hj))]
  rw [h1, h2, Finset.sum_congr rfl h3, D.total_mass]
  ring

/-- The affine formula on the `k`-th piece. -/
lemma fn_piece {k : ℕ} (hk : k < D.N) {z : ℝ} (hz1 : D.s k ≤ z) (hz2 : z ≤ D.s (k + 1)) :
    D.fn z = D.t k + (2 : ℝ) ^ (D.e k) * (z - D.s k) := by
  have hz0 : 0 ≤ z := (D.s_nonneg (by omega)).trans hz1
  have hz1' : z ≤ 1 := hz2.trans (D.s_le_one (by omega))
  unfold fn
  have hmin : min z 0 = 0 := min_eq_right hz0
  have hmax : max (z - 1) 0 = 0 := max_eq_right (by linarith)
  rw [hmin, hmax]
  -- split the sum at `k`
  have hsplit : ∑ j ∈ Finset.range D.N, (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) z
      = (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) z)
        + ∑ j ∈ Finset.Ico (k + 1) D.N,
            (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) z := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive _ (Nat.zero_le (k + 1)) (by omega)]
  have htail : ∑ j ∈ Finset.Ico (k + 1) D.N,
      (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) z = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hzs : z ≤ D.s j := hz2.trans (D.s_le (by omega) (by omega))
    rw [ramp_of_le_left hzs (le_of_lt (D.hsmono j (by omega))), mul_zero]
  have hhead : ∑ j ∈ Finset.range k, (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) z
      = D.t k := by
    have h : ∀ j ∈ Finset.range k, (2 : ℝ) ^ (D.e j) * ramp (D.s j) (D.s (j + 1)) z
        = D.t (j + 1) - D.t j := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hsj : D.s (j + 1) ≤ z := (D.s_le (by omega) (by omega)).trans hz1
      rw [ramp_of_right_le hsj (le_of_lt (D.hsmono j (by omega)))]
      exact (D.hslope j (by omega)).symm
    rw [Finset.sum_congr rfl h, D.sum_gaps k, D.ht0]
    ring
  rw [hsplit, htail, Finset.sum_range_succ, hhead, ramp_of_mem hz1 hz2]
  ring

/-- The largest breakpoint index at or below a point of `[0,1]`. -/
lemma exists_max_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ k, k ≤ D.N ∧ D.s k ≤ z ∧ ∀ j, j ≤ D.N → D.s j ≤ z → j ≤ k := by
  classical
  have hN := D.hN
  set S : Finset ℕ := (Finset.range (D.N + 1)).filter (fun j => D.s j ≤ z) with hS
  have h0 : 0 ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [D.hs0]; exact hz0⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  refine ⟨S.max' hne, ?_, ?_, ?_⟩
  · have := (Finset.mem_filter.mp (S.max'_mem hne)).1
    rw [Finset.mem_range] at this
    omega
  · exact (Finset.mem_filter.mp (S.max'_mem hne)).2
  · intro j hj hjz
    refine S.le_max' _ ?_
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hjz⟩

/-- Every point of `[0,1]` lies on some piece. -/
lemma exists_piece {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ k, k < D.N ∧ D.s k ≤ z ∧ z ≤ D.s (k + 1) := by
  have hN := D.hN
  obtain ⟨k, hkN, hkz, hmax⟩ := D.exists_max_le hz0 hz1
  rcases Nat.lt_or_ge k D.N with hlt | hge
  · refine ⟨k, hlt, hkz, ?_⟩
    by_contra hc
    push_neg at hc
    have := hmax (k + 1) (by omega) (le_of_lt hc)
    omega
  · -- `k = N`, so `z = 1`; use the last piece
    have hkN' : k = D.N := by omega
    have hz : z = 1 := by
      have h : D.s D.N ≤ z := by rw [← hkN']; exact hkz
      rw [D.hsN] at h
      linarith
    refine ⟨D.N - 1, by omega, ?_, ?_⟩
    · have h : D.s (D.N - 1) ≤ D.s D.N := D.s_le (by omega) le_rfl
      rw [D.hsN] at h
      linarith
    · have h : D.N - 1 + 1 = D.N := by omega
      rw [h, D.hsN, hz]

/-- An interval inside `[0,1]` whose interior avoids every breakpoint lies inside one piece. -/
lemma exists_piece_of_gap {x y : ℝ} (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (hxy : x < y)
    (hgap : ∀ j, j ≤ D.N → D.s j ∉ Set.Ioo x y) :
    ∃ k, k < D.N ∧ D.s k ≤ x ∧ y ≤ D.s (k + 1) := by
  have hN := D.hN
  obtain ⟨k, hkN, hkz, hmax⟩ := D.exists_max_le hx0 (le_of_lt (lt_of_lt_of_le hxy hy1))
  have hklt : k < D.N := by
    rcases Nat.lt_or_ge k D.N with h | h
    · exact h
    · exfalso
      have hkN' : k = D.N := by omega
      have h1 : D.s D.N ≤ x := by rw [← hkN']; exact hkz
      rw [D.hsN] at h1
      linarith
  refine ⟨k, hklt, hkz, ?_⟩
  by_contra hc
  push_neg at hc
  have hgt : x < D.s (k + 1) := by
    by_contra hle
    push_neg at hle
    have := hmax (k + 1) (by omega) hle
    omega
  exact hgap (k + 1) (by omega) ⟨hgt, hc⟩

/-- The map takes each breakpoint to its target. -/
lemma fn_s {j : ℕ} (hj : j ≤ D.N) : D.fn (D.s j) = D.t j := by
  rcases Nat.lt_or_ge j D.N with h | h
  · rw [D.fn_piece h le_rfl (le_of_lt (D.hsmono j h))]; ring
  · have hj' : j = D.N := by omega
    rw [hj', D.hsN, D.fn_of_one_le (le_refl (1 : ℝ)), D.htN]

/-! ### The inverse -/

/-- The inverse data: swap breakpoints and targets, negate the slope exponents. -/
def symm : PLData where
  N := D.N
  s := D.t
  t := D.s
  e := fun j => -(D.e j)
  hN := D.hN
  hs0 := D.ht0
  hsN := D.htN
  ht0 := D.hs0
  htN := D.hsN
  hsmono := fun j hj => D.t_sub hj
  hslope := by
    intro j hj
    have hne : ((2 : ℝ) ^ (D.e j)) ≠ 0 := ne_of_gt (zpow_pos (by norm_num) _)
    rw [zpow_neg, D.hslope j hj, inv_mul_cancel_left₀ hne]
  hsdy := D.htdy
  htdy := D.hsdy

@[simp] lemma symm_N : D.symm.N = D.N := rfl
@[simp] lemma symm_s : D.symm.s = D.t := rfl
@[simp] lemma symm_t : D.symm.t = D.s := rfl
@[simp] lemma symm_e (j : ℕ) : D.symm.e j = -(D.e j) := rfl

/-- The image of a piece is the corresponding target piece. -/
lemma fn_mem_piece {k : ℕ} (hk : k < D.N) {z : ℝ} (hz1 : D.s k ≤ z) (hz2 : z ≤ D.s (k + 1)) :
    D.t k ≤ D.fn z ∧ D.fn z ≤ D.t (k + 1) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (D.e k) := zpow_pos (by norm_num) _
  have hsl := D.hslope k hk
  rw [D.fn_piece hk hz1 hz2]
  constructor
  · nlinarith [sub_nonneg.mpr hz1]
  · nlinarith [sub_nonneg.mpr hz2]

lemma symm_fn_fn (z : ℝ) : D.symm.fn (D.fn z) = z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [D.fn_of_nonpos hz, D.symm.fn_of_nonpos hz]
  rcases le_or_gt 1 z with hz1 | hz1
  · rw [D.fn_of_one_le hz1, D.symm.fn_of_one_le hz1]
  obtain ⟨k, hk, h1, h2⟩ := D.exists_piece (le_of_lt hz) (le_of_lt hz1)
  obtain ⟨ha, hb⟩ := D.fn_mem_piece hk h1 h2
  have hne : ((2 : ℝ) ^ (D.e k)) ≠ 0 := ne_of_gt (zpow_pos (by norm_num) _)
  rw [D.symm.fn_piece (show k < D.symm.N from hk) ha hb, D.fn_piece hk h1 h2]
  simp only [symm_t, symm_s, symm_e]
  have hcollapse : D.t k + (2 : ℝ) ^ (D.e k) * (z - D.s k) - D.t k
      = (2 : ℝ) ^ (D.e k) * (z - D.s k) := by ring
  rw [hcollapse, zpow_neg, inv_mul_cancel_left₀ hne]
  ring

lemma symm_symm_fn : D.symm.symm.fn = D.fn := by
  funext z
  simp [fn, symm]

lemma fn_symm_fn (y : ℝ) : D.fn (D.symm.fn y) = y := by
  have h := D.symm.symm_fn_fn y
  rwa [D.symm_symm_fn] at h

lemma fn_injective : Function.Injective D.fn :=
  Function.LeftInverse.injective D.symm_fn_fn

lemma fn_surjective : Function.Surjective D.fn := fun y => ⟨D.symm.fn y, D.fn_symm_fn y⟩

lemma fn_strictMono : StrictMono D.fn :=
  D.fn_monotone.strictMono_of_injective D.fn_injective

/-- The order isomorphism of the line determined by the data. -/
noncomputable def iso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective D.fn D.fn_strictMono D.fn_surjective

@[simp] lemma iso_apply (z : ℝ) : D.iso z = D.fn z := rfl

/-! ### The data defines an element of the line model -/

lemma isThompsonLine_iso : IsThompsonLine D.iso := by
  classical
  refine ⟨fun x hx => D.fn_of_nonpos hx, fun x hx => D.fn_of_one_le hx,
    (Finset.range (D.N + 1)).image D.s, ?_, ?_⟩
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_range] at hj
    exact D.hsdy j (by omega)
  · intro x y hxy hgap
    have hgap' : ∀ j, j ≤ D.N → D.s j ∉ Set.Ioo x y := by
      intro j hj hmem
      have hB : D.s j ∈ (((Finset.range (D.N + 1)).image D.s : Finset ℝ) : Set ℝ) := by
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image]
        exact ⟨j, by simp; omega, rfl⟩
      have hx : D.s j ∈ Set.Ioo x y ∩
          (((Finset.range (D.N + 1)).image D.s : Finset ℝ) : Set ℝ) := ⟨hmem, hB⟩
      rw [hgap] at hx
      exact hx
    rcases le_or_gt y 0 with hy | hy
    · exact ⟨0, 0, fun z hz => by
        rw [iso_apply, D.fn_of_nonpos (hz.2.trans hy)]; simp⟩
    rcases le_or_gt 1 x with hx1 | hx1
    · exact ⟨0, 0, fun z hz => by
        rw [iso_apply, D.fn_of_one_le (hx1.trans hz.1)]; simp⟩
    have hx0 : 0 ≤ x := by
      by_contra hc
      push_neg at hc
      exact hgap' 0 (by omega) (by rw [D.hs0]; exact ⟨hc, hy⟩)
    have hy1 : y ≤ 1 := by
      by_contra hc
      push_neg at hc
      exact hgap' D.N le_rfl (by rw [D.hsN]; exact ⟨hx1, hc⟩)
    obtain ⟨k, hk, h1, h2⟩ := D.exists_piece_of_gap hx0 hy1 hxy hgap'
    refine ⟨D.e k, D.t k - 2 ^ (D.e k) * D.s k, fun z hz => ?_⟩
    rw [iso_apply, D.fn_piece hk (h1.trans hz.1) (hz.2.trans h2)]
    ring

/-! ### Stretches where the data is already the identity -/

lemma t_eq_s_of_zero {a b : ℕ} (hb : b ≤ D.N) (hstart : D.t a = D.s a)
    (hzero : ∀ j, a ≤ j → j < b → D.e j = 0) :
    ∀ j, a ≤ j → j ≤ b → D.t j = D.s j := by
  intro j
  induction j with
  | zero =>
      intro hj1 _
      have : a = 0 := by omega
      rw [← this]; exact hstart
  | succ j ih =>
      intro hj1 hj2
      rcases Nat.lt_or_ge a (j + 1) with h | h
      · have hprev := ih (by omega) (by omega)
        have hsl := D.hslope j (by omega)
        rw [hzero j (by omega) (by omega), zpow_zero, one_mul] at hsl
        linarith
      · have : a = j + 1 := by omega
        rw [← this]; exact hstart

lemma fn_id_on {a b : ℕ} (ha : a ≤ b) (hb : b ≤ D.N)
    (hts : ∀ j, a ≤ j → j ≤ b → D.t j = D.s j)
    (hzero : ∀ j, a ≤ j → j < b → D.e j = 0) :
    ∀ z, D.s a ≤ z → z ≤ D.s b → D.fn z = z := by
  intro z hz1 hz2
  have hz0 : 0 ≤ z := (D.s_nonneg (by omega)).trans hz1
  have hz1' : z ≤ 1 := hz2.trans (D.s_le_one hb)
  obtain ⟨k, hk, h1, h2⟩ := D.exists_piece hz0 hz1'
  rcases Nat.lt_or_ge k a with hka | hka
  · have hle : D.s (k + 1) ≤ D.s a := D.s_le (by omega) (by omega)
    have hzeq : z = D.s a := le_antisymm (h2.trans hle) hz1
    rw [hzeq, D.fn_s (by omega), hts a le_rfl ha]
  · rcases Nat.lt_or_ge k b with hkb | hkb
    · rw [D.fn_piece hk h1 h2, hzero k hka hkb, hts k hka (by omega), zpow_zero]
      ring
    · have hle : D.s b ≤ D.s k := D.s_le hkb (by omega)
      have hzeq : z = D.s b := le_antisymm hz2 (hle.trans h1)
      rw [hzeq, D.fn_s hb, hts b ha le_rfl]

lemma iso_of_le_zero : ∀ x ≤ (0 : ℝ), D.iso x = x := fun x hx => D.fn_of_nonpos hx

lemma iso_of_one_le : ∀ x, (1 : ℝ) ≤ x → D.iso x = x := fun x hx => D.fn_of_one_le hx

end PLData

/-! ### Transfer to the unit-interval model -/

/-- Restricting a line-model element to `[0,1]` gives an interval-model element. -/
lemma isThompson_restrict {L : ℝ ≃o ℝ} (hlo : ∀ x ≤ (0 : ℝ), L x = x)
    (hhi : ∀ x, (1 : ℝ) ≤ x → L x = x)
    (hB : ∃ B : Finset ℝ, (∀ b ∈ B, IsDyadic b) ∧ ∀ x y : ℝ, x < y →
      Set.Ioo x y ∩ (B : Set ℝ) = ∅ →
        ∃ (n : ℤ) (c : ℝ), ∀ z ∈ Set.Icc x y, L z = 2 ^ n * z + c) :
    IsThompson (restrict L hlo hhi) := by
  obtain ⟨B, hBdy, hBaff⟩ := hB
  refine ⟨B, hBdy, fun x y hxy hgap => ?_⟩
  obtain ⟨n, c, hc⟩ := hBaff (x : ℝ) (y : ℝ) hxy hgap
  exact ⟨n, c, fun z hz => hc (z : ℝ) hz⟩

/-- The interval-model element determined by piecewise-linear data. -/
noncomputable def PLData.uiMap (D : PLData) : UI ≃o UI :=
  restrict D.iso D.iso_of_le_zero D.iso_of_one_le

lemma PLData.isThompson_uiMap (D : PLData) : IsThompson D.uiMap := by
  refine isThompson_restrict D.iso_of_le_zero D.iso_of_one_le ?_
  obtain ⟨_, _, hB⟩ := D.isThompsonLine_iso
  exact hB

lemma PLData.uiMap_mem_F (D : PLData) : D.uiMap ∈ F :=
  mem_F_of_isThompson D.isThompson_uiMap

@[simp] lemma PLData.uiMap_coe (D : PLData) (z : UI) : ((D.uiMap z : UI) : ℝ) = D.fn (z : ℝ) :=
  rfl


end CFPLib


end CFPIntervalMaps

end

namespace OMA.Worker10Mo141190

namespace DyadicAction

open CannonFloydParry
open CFPGeneration.CannonFloydParry hiding extend_one_apply extend_mul_apply extend_inv_apply
open Set

abbrev InteriorDyadic := {x : ℝ // IsDyadic x ∧ 0 < x ∧ x < 1}

private theorem exists_dyadic_btwn {a b : ℝ} (hab : a < b) :
    ∃ d : ℝ, IsDyadic d ∧ a < d ∧ d < b := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b - a)⁻¹ (show (1 : ℝ) < 2 by norm_num)
  have hpos : 0 < (2 : ℝ) ^ k := by positivity
  have hgap : 1 < (2 : ℝ) ^ k * (b - a) := by
    have hba : 0 < b - a := sub_pos.mpr hab
    exact (div_lt_iff₀ hba).mp (by simpa [one_div] using hk)
  let d : ℤ := ⌊a * (2 : ℝ)^k⌋ + 1
  refine ⟨(d : ℝ) / 2 ^ k, ⟨d, k, rfl⟩, ?_, ?_⟩
  · apply (lt_div_iff₀ hpos).mpr
    simpa [d] using Int.lt_floor_add_one (a * (2 : ℝ) ^ k)
  · apply (div_lt_iff₀ hpos).mpr
    have hle := Int.floor_le (a * (2 : ℝ) ^ k)
    push_cast [d]
    nlinarith only [hgap, hle]

instance : DenselyOrdered InteriorDyadic where
  dense := by
    intro a b hab
    obtain ⟨d, hd, had, hdb⟩ := exists_dyadic_btwn (show a.1 < b.1 from hab)
    exact ⟨⟨d, hd, a.2.2.1.trans had, hdb.trans b.2.2.2⟩, had, hdb⟩

private def asUI (x : InteriorDyadic) : UI :=
  ⟨x.1, x.2.2.1.le, x.2.2.2.le⟩

private theorem isDyadic_image (f : F) (x : InteriorDyadic) :
    IsDyadic (f.1 (asUI x) : ℝ) := by
  have hf : IsThompsonLine (extend f.1) :=
    (isThompsonLine_extend_iff f.1).mpr (mem_F_iff_isThompson'.mp f.2)
  have hx := isDyadic_apply hf x.2.1
  rwa [show (x.1 : ℝ) = (asUI x : ℝ) from rfl, extend_coe] at hx

private def actionFun (f : F) (x : InteriorDyadic) : InteriorDyadic := by
  refine ⟨f.1 (asUI x), isDyadic_image f x, ?_, ?_⟩
  · have hx : (⊥ : UI) < asUI x := x.2.2.1
    have h := f.1.strictMono hx
    rwa [OrderIso.map_bot] at h
  · have hx : asUI x < (⊤ : UI) := x.2.2.2
    have h := f.1.strictMono hx
    rwa [OrderIso.map_top] at h

@[simp] private theorem actionFun_coe (f : F) (x : InteriorDyadic) :
    (actionFun f x).1 = f.1 (asUI x) := rfl

private theorem asUI_actionFun (f : F) (x : InteriorDyadic) :
    asUI (actionFun f x) = f.1 (asUI x) := rfl

noncomputable def action : F →* (InteriorDyadic ≃o InteriorDyadic) where
  toFun f :=
    { toFun := actionFun f
      invFun := actionFun f⁻¹
      left_inv := fun x => by
        apply Subtype.ext
        change ((f.1⁻¹) (asUI (actionFun f x)) : ℝ) = x.1
        rw [asUI_actionFun]
        exact congrArg Subtype.val (f.1.symm_apply_apply (asUI x))
      right_inv := fun x => by
        apply Subtype.ext
        change ((f.1) (asUI (actionFun f⁻¹ x)) : ℝ) = x.1
        rw [asUI_actionFun]
        exact congrArg Subtype.val (f.1.apply_symm_apply (asUI x))
      map_rel_iff' := fun {x y} => f.1.le_iff_le }
  map_one' := by ext x; rfl
  map_mul' f g := by ext x; rfl

private theorem distinguish (f g : F) {x : UI} (hx : f.1 x < g.1 x) :
    ∃ d : InteriorDyadic, action f d ≠ action g d := by
  obtain ⟨y, hfy, hyg⟩ := exists_between hx
  let z := f.1.symm y
  have hxz : x < z := (f.1.lt_symm_apply).mpr hfy
  obtain ⟨d, hdd, hxd, hdz⟩ := exists_dyadic_btwn (show (x : ℝ) < (z : ℝ) from hxz)
  let d' : InteriorDyadic := ⟨d, hdd, x.2.1.trans_lt hxd, hdz.trans_le z.2.2⟩
  refine ⟨d', ?_⟩
  have hd₁ : f.1 (asUI d') < y := by
    have h : asUI d' < z := hdz
    simpa [z] using f.1.strictMono h
  have hd₂ : y < g.1 (asUI d') := hyg.trans (g.1.strictMono (show x < asUI d' from hxd))
  exact fun he => (hd₁.trans hd₂).ne (by
    have h := congrArg asUI he
    change asUI (actionFun f d') = asUI (actionFun g d') at h
    simpa only [asUI_actionFun] using h)

theorem action_injective : Function.Injective action := by
  intro f g h
  apply Subtype.ext
  ext x
  by_contra hne
  rcases lt_or_gt_of_ne (show f.1 x ≠ g.1 x from fun he => hne (congrArg Subtype.val he)) with he | he
  · obtain ⟨d, hd⟩ := distinguish f g he
    exact hd (congrArg (fun e : InteriorDyadic ≃o InteriorDyadic => e d) h)
  · obtain ⟨d, hd⟩ := distinguish g f he
    exact hd (congrArg (fun e : InteriorDyadic ≃o InteriorDyadic => e d) h.symm)

/-- A local rescaling of a Thompson generator moves x by a small dyadic step. -/
theorem exists_local_step {x δ : ℝ} (hx : IsDyadic x) (hδd : IsDyadic δ)
    (hδ : 0 < δ) (hl : 0 < x - δ) (hr : x + 3 * δ < 1) :
    ∃ f : F, extend f.1 x = x + δ ∧
      ∀ y : ℝ, y ≤ x - δ ∨ x + 3 * δ ≤ y → extend f.1 y = y := by
  let s : ℕ → ℝ
    | 0 => 0 | 1 => x - δ | 2 => x | 3 => x + δ | 4 => x + 3 * δ | _ => 1
  let t : ℕ → ℝ
    | 0 => 0 | 1 => x - δ | 2 => x + δ | 3 => x + 2 * δ | 4 => x + 3 * δ | _ => 1
  let e : ℕ → ℤ
    | 1 => 1 | 3 => -1 | _ => 0
  have hd0 : IsDyadic (0 : ℝ) := ⟨0, 0, by norm_num⟩
  have hd1 : IsDyadic (1 : ℝ) := ⟨1, 0, by norm_num⟩
  have hsub : IsDyadic (x - δ) := by
    simpa only [sub_eq_add_neg] using isDyadic_add hx (isDyadic_neg hδd)
  have h2 : IsDyadic (x + 2 * δ) := by
    convert isDyadic_add (isDyadic_add hx hδd) hδd using 1 <;> ring
  have h3 : IsDyadic (x + 3 * δ) := by
    convert isDyadic_add h2 hδd using 1 <;> ring
  let P : CFPIntervalMaps.CFPLib.PLData :=
    { N := 5, s := s, t := t, e := e
      hN := by decide
      hs0 := rfl, hsN := rfl, ht0 := rfl, htN := rfl
      hsmono := by intro j hj; interval_cases j <;> simp [s] <;> linarith
      hslope := by intro j hj; interval_cases j <;> norm_num [s, t, e] <;> ring
      hsdy := by
        intro j hj
        interval_cases j
        · exact hd0
        · exact hsub
        · exact hx
        · exact isDyadic_add hx hδd
        · exact h3
        · exact hd1
      htdy := by
        intro j hj
        interval_cases j
        · exact hd0
        · exact hsub
        · exact isDyadic_add hx hδd
        · exact h2
        · exact h3
        · exact hd1 }
  let f : F := ⟨P.uiMap, P.uiMap_mem_F⟩
  have hEval {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
      extend f.1 y = P.fn y := by
    rw [show y = ((⟨y, hy0, hy1⟩ : UI) : ℝ) from rfl, extend_coe]
    rfl
  refine ⟨f, ?_, ?_⟩
  · rw [hEval (by linarith) (by linarith)]
    exact P.fn_s (j := 2) (by change 2 ≤ 5; decide)
  · intro y hy
    rcases hy with hy | hy
    · by_cases h0 : y ≤ 0
      · exact extend_eq_self_of_le_zero f.1 h0
      · rw [hEval (by linarith) (by linarith)]
        rw [P.fn_piece (k := 0) (by change 0 < 5; decide) (le_of_not_ge h0) hy]
        norm_num [P, s, t, e]
    · by_cases h1 : 1 ≤ y
      · exact extend_eq_self_of_one_le f.1 h1
      · rw [hEval (by linarith) (by linarith)]
        rw [P.fn_piece (k := 4) (by change 4 < 5; decide) hy (le_of_not_ge h1)]
        norm_num [P, s, t, e]

private theorem exists_bounded_move_increasing {l a b r : ℝ}
    (h0 : 0 ≤ l) (hla : l < a) (hab : a < b) (hbr : b < r) (h1 : r ≤ 1)
    (ha : IsDyadic a) (hb : IsDyadic b) :
    ∃ f : F, extend f.1 a = b ∧
      ∀ y : ℝ, y ≤ l ∨ r ≤ y → extend f.1 y = y := by
  let ε := min (a - l) ((r - b) / 3)
  have hε : 0 < ε := lt_min (sub_pos.mpr hla) (by linarith)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((b - a) / ε) (show (1 : ℝ) < 2 by norm_num)
  let N := 2 ^ k
  let δ := (b - a) / (2 : ℝ) ^ k
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) hpow
  have hδlt : δ < ε := by
    apply (div_lt_iff₀ hpow).mpr
    linarith [(div_lt_iff₀ hε).mp hk]
  have hδl : δ < a - l := hδlt.trans_le (min_le_left _ _)
  have hδr : 3 * δ < r - b := by
    linarith [hδlt.trans_le (min_le_right (a - l) ((r - b) / 3))]
  have hδd : IsDyadic δ := by
    change IsDyadic ((b - a) / (2 : ℝ)^k)
    rw [← zpow_natCast, div_eq_mul_inv, ← zpow_neg, mul_comm]
    exact isDyadic_zpow_mul (by simpa only [sub_eq_add_neg] using isDyadic_add hb (isDyadic_neg ha))
  let z (i : ℕ) := a + (i : ℝ) * δ
  have hz0 : z 0 = a := by simp [z]
  have hzN : z N = b := by
    have hN : (N : ℝ) * δ = b - a := by
      unfold N δ
      push_cast
      field_simp
    linarith [show z N = a + (N : ℝ) * δ from rfl]
  have hzsucc (i : ℕ) : z (i + 1) = z i + δ := by simp [z, add_mul, Nat.cast_succ, add_assoc]
  have hzdy (i : ℕ) : IsDyadic (z i) := by
    induction i with
    | zero => rwa [hz0]
    | succ i ih => rw [hzsucc]; exact isDyadic_add ih hδd
  have hzlo (i : ℕ) : a ≤ z i := by
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hδ.le)
  have hzhi (i : ℕ) (hi : i ≤ N) : z i ≤ b := by
    rw [← hzN]
    simpa only [z, add_comm a] using add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hδ.le) a
  have go (i : ℕ) (hi : i ≤ N) : ∃ f : F, extend f.1 a = z i ∧
      ∀ y : ℝ, y ≤ l ∨ r ≤ y → extend f.1 y = y := by
    induction i with
    | zero => exact ⟨1, by rw [hz0]; exact extend_one_apply a, fun y _ => extend_one_apply y⟩
    | succ i ih =>
      obtain ⟨f, hf, hf'⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨g, hg, hg'⟩ := exists_local_step (hzdy i) hδd hδ
        (by linarith [hzlo i]) (by linarith [hzhi i (Nat.le_of_succ_le hi)])
      refine ⟨g * f, ?_, ?_⟩
      · change extend (g.1 * f.1) a = z (i + 1)
        rw [extend_mul_apply, hf, hg, hzsucc]
      · intro y hy
        change extend (g.1 * f.1) y = y
        rw [extend_mul_apply, hf' y hy]
        apply hg'
        rcases hy with hl | hr
        · exact Or.inl (by linarith [hzlo i])
        · exact Or.inr (by linarith [hzhi i (Nat.le_of_succ_le hi)])
  obtain ⟨f, hf, hf'⟩ := go N le_rfl
  exact ⟨f, hf.trans hzN, hf'⟩

private theorem exists_bounded_move {l a b r : ℝ} (h0 : 0 ≤ l)
    (hla : l < a) (hlb : l < b) (har : a < r) (hbr : b < r) (h1 : r ≤ 1)
    (ha : IsDyadic a) (hb : IsDyadic b) : ∃ f : F, extend f.1 a = b ∧
      ∀ y : ℝ, y ≤ l ∨ r ≤ y → extend f.1 y = y := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact exists_bounded_move_increasing h0 hla h hbr h1 ha hb
  · exact ⟨1, extend_one_apply a, fun y _ => extend_one_apply y⟩
  · obtain ⟨f, hf, hf'⟩ := exists_bounded_move_increasing h0 hlb h har h1 hb ha
    refine ⟨f⁻¹, ?_, ?_⟩
    · change extend (f.1⁻¹) a = b
      rw [← hf, extend_inv_apply]
    · intro y hy
      change extend (f.1⁻¹) y = y
      nth_rw 1 [← hf' y hy]
      exact extend_inv_apply _ _

theorem action_val (f : F) (x : InteriorDyadic) :
    (action f x).1 = extend f.1 x.1 := by
  change (f.1 (asUI x) : ℝ) = extend f.1 x.1
  rw [show x.1 = (asUI x : ℝ) from rfl, extend_coe]

theorem action_move_first (C : Finset InteriorDyadic) (a b : InteriorDyadic)
    (hab : a < b) (hC : ∀ z ∈ C, b < z) :
    ∃ q : F, action q a = b ∧ ∀ z ∈ C, action q z = z := by
  classical
  let r : ℝ := if h : C.Nonempty then (C.min' h).1 else 1
  have hbr : b.1 < r := by
    by_cases he : C.Nonempty
    · simp only [r, dif_pos he]
      exact hC _ (Finset.min'_mem _ he)
    · simp only [r, dif_neg he]
      exact b.2.2.2
  have hr : r ≤ 1 := by
    by_cases he : C.Nonempty
    · simp only [r, dif_pos he]
      exact (C.min' he).2.2.2.le
    · simp only [r, dif_neg he, le_refl]
  obtain ⟨q, hq, hq'⟩ := exists_bounded_move le_rfl a.2.2.1 b.2.2.1
    ((show a.1 < b.1 from hab).trans hbr) hbr hr a.2.1 b.2.1
  refine ⟨q, Subtype.ext ((action_val q a).trans hq), fun z hz => Subtype.ext ?_⟩
  rw [action_val]
  apply hq'
  right
  have he : C.Nonempty := ⟨z, hz⟩
  simp only [r, dif_pos he]
  exact Finset.min'_le _ _ hz

theorem action_pair (a b c d : InteriorDyadic) (hab : a < b) (hcd : c < d) :
    ∃ q : F, action q a = c ∧ action q b = d := by
  by_cases hcb : c < b
  · obtain ⟨u, hu, hub⟩ := exists_bounded_move le_rfl a.2.2.1 c.2.2.1
      hab hcb b.2.2.2.le a.2.1 c.2.1
    obtain ⟨v, hv, hvc⟩ := exists_bounded_move c.2.2.1.le hcb hcd
      b.2.2.2 d.2.2.2 le_rfl b.2.1 d.2.1
    refine ⟨v * u, ?_, ?_⟩
    · apply Subtype.ext
      rw [action_val]
      change extend (v.1 * u.1) a.1 = c.1
      rw [extend_mul_apply, hu, hvc _ (Or.inl le_rfl)]
    · apply Subtype.ext
      rw [action_val]
      change extend (v.1 * u.1) b.1 = d.1
      rw [extend_mul_apply, hub _ (Or.inr le_rfl), hv]
  · have had : a < d := hab.trans_le (le_of_not_gt hcb) |>.trans hcd
    obtain ⟨u, hu, hua⟩ := exists_bounded_move a.2.2.1.le hab had
      b.2.2.2 d.2.2.2 le_rfl b.2.1 d.2.1
    obtain ⟨v, hv, hvd⟩ := exists_bounded_move le_rfl a.2.2.1 c.2.2.1
      had hcd d.2.2.2.le a.2.1 c.2.1
    refine ⟨v * u, ?_, ?_⟩
    · apply Subtype.ext
      rw [action_val]
      change extend (v.1 * u.1) a.1 = c.1
      rw [extend_mul_apply, hua _ (Or.inl le_rfl), hv]
    · apply Subtype.ext
      rw [action_val]
      change extend (v.1 * u.1) b.1 = d.1
      rw [extend_mul_apply, hu, hvd _ (Or.inr le_rfl)]

/-- The action is transitive on increasing finite tuples, with all motions
above a prescribed lower bound if both tuples lie above it. -/
theorem action_tuple {n : ℕ} {l : ℝ} (hl : 0 ≤ l)
    (a b : Fin n → InteriorDyadic) (ha : StrictMono a) (hb : StrictMono b)
    (hla : ∀ i, l < (a i).1) (hlb : ∀ i, l < (b i).1) :
    ∃ q : F, (∀ i, action q (a i) = b i) ∧
      ∀ y : ℝ, y ≤ l → extend q.1 y = y := by
  induction n generalizing l with
  | zero => exact ⟨1, fun i => i.elim0, fun y _ => extend_one_apply y⟩
  | succ n ih =>
    obtain ⟨u, hu, hu'⟩ := exists_bounded_move hl (hla 0) (hlb 0)
      (a 0).2.2.2 (b 0).2.2.2 le_rfl (a 0).2.1 (b 0).2.1
    have h0 : action u (a 0) = b 0 := Subtype.ext ((action_val u (a 0)).trans hu)
    let a' (i : Fin n) := action u (a i.succ)
    let b' (i : Fin n) := b i.succ
    have ha' : StrictMono a' :=
      (action u).strictMono.comp (ha.comp (fun _ _ h => Fin.succ_lt_succ_iff.mpr h))
    have hb' : StrictMono b' := hb.comp (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
    have hla' (i : Fin n) : (b 0).1 < (a' i).1 := by
      change b 0 < action u (a i.succ)
      rw [← h0]
      exact (action u).strictMono (ha (show (0 : Fin (n + 1)) < i.succ from Nat.succ_pos _))
    have hlb' (i : Fin n) : (b 0).1 < (b' i).1 := hb (show (0 : Fin (n + 1)) < i.succ from Nat.succ_pos _)
    obtain ⟨v, hv, hv'⟩ := ih (b 0).2.2.1.le a' b' ha' hb' hla' hlb'
    refine ⟨v * u, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero =>
        rw [map_mul]
        change action v (action u (a 0)) = b 0
        rw [h0]
        exact Subtype.ext ((action_val v (b 0)).trans (hv' _ le_rfl))
      | succ i =>
        rw [map_mul]
        exact hv i
    · intro y hy
      change extend (v.1 * u.1) y = y
      rw [extend_mul_apply, hu' y (Or.inl hy), hv' y (hy.trans (hlb 0).le)]

end DyadicAction
end OMA.Worker10Mo141190


open Set Topology
open OMA.S_mo_141190

namespace OMA.Worker10Mo141190.FunctionGroups

abbrev NormalSubgroups (E : Type*) [Group E] := {J : Subgroup E // J.Normal}

private def cylinder {k : ℕ} (w : FreeGroup (Fin k)) : Set (MarkedGroups k) :=
  {N | w ∈ N.1}

private theorem isClopen_cylinder {k : ℕ} (w : FreeGroup (Fin k)) :
    IsClopen (cylinder w) := by
  let : TopologicalSpace Prop := ⊥
  let : DiscreteTopology Prop := ⟨rfl⟩
  have hc : Continuous (fun N : MarkedGroups k => w ∈ N.1) :=
    continuous_iInf_dom (i := w) continuous_induced_dom
  simpa [cylinder] using (isClopen_discrete ({True} : Set Prop)).preimage hc

private theorem mem_range_pullback {E : Type*} [Group E] {k : ℕ}
    (q : FreeGroup (Fin k) →* E) (hq : Function.Surjective q)
    (m : E) (z : FreeGroup (Fin k)) (hz : q z = m) (P : MarkedGroups k)
    (hP : q.ker ≤ P.1) (hzP : z ∉ P.1) :
    ∃ J : NormalSubgroups E, m ∉ J.1 ∧ J.1.comap q = P.1 := by
  let J : NormalSubgroups E := ⟨P.1.map q, P.2.map q hq⟩
  have hJ : J.1.comap q = P.1 := Subgroup.comap_map_eq_self hP
  refine ⟨J, fun hm => hzP ?_, hJ⟩
  rw [← hJ]
  change q z ∈ J.1
  rwa [hz]

/-- A normal-subgroup correspondence with a finitely presented quotient of the
lower-rank free group gives a clopen copy of a higher-rank neighborhood. -/
theorem H1_of_normalSubgroups {E : Type*} [Group E] {k : ℕ} (hk : 2 ≤ k)
    (q : FreeGroup (Fin k) →* E) (hq : Function.Surjective q)
    (hker : q.ker.IsFinitelyNormallyGenerated) (m : E)
    (U : Set (MarkedGroups (k + 1))) (hU : IsClopen U)
    (hfree : (⟨⊥, inferInstance⟩ : MarkedGroups (k + 1)) ∈ U)
    (K : U → NormalSubgroups E)
    (havoid : ∀ N, m ∉ (K N).1)
    (hinj : Function.Injective K)
    (hsurj : ∀ J : NormalSubgroups E, m ∉ J.1 → ∃ N, K N = J)
    (hcoord : ∀ t : E, IsClopen {N | t ∈ (K N).1}) :
    OMA.R_mo_141190_R1.H1 := by
  classical
  obtain ⟨F, hF, hkerF⟩ := hker
  obtain ⟨z, hz⟩ := hq m
  let V : Set (MarkedGroups k) := (⋂ w ∈ F, cylinder w) ∩ (cylinder z)ᶜ
  have hV : IsClopen V :=
    (hF.isClopen_biInter fun w _ => isClopen_cylinder w).inter (isClopen_cylinder z).compl
  have memV (P : MarkedGroups k) : P ∈ V ↔ q.ker ≤ P.1 ∧ z ∉ P.1 := by
    let := P.2
    change ((P ∈ ⋂ w ∈ F, cylinder w) ∧ z ∉ P.1) ↔ _
    simp only [mem_iInter, cylinder, mem_ofPred_eq]
    rw [← hkerF]
    exact and_congr ⟨Subgroup.normalClosure_le_normal,
      fun h _ hw => h (Subgroup.subset_normalClosure hw)⟩ Iff.rfl
  let f (N : U) : MarkedGroups k :=
    letI := (K N).2
    ⟨(K N).1.comap q, inferInstance⟩
  have hfV (N : U) : f N ∈ V := (memV _).mpr
    ⟨fun w hw => by
        change q w ∈ (K N).1
        rw [show q w = 1 from hw]
        exact (K N).1.one_mem,
      fun hzN => havoid N (hz ▸ (show q z ∈ (K N).1 from hzN))⟩
  let g (N : U) : V := ⟨f N, hfV N⟩
  have hg_inj : Function.Injective g := by
    intro N N' h
    apply hinj
    apply Subtype.ext
    have h' := congrArg (fun P : V => P.1.1.map q) h
    change ((K N).1.comap q).map q = ((K N').1.comap q).map q at h'
    simpa only [Subgroup.map_comap_eq_self_of_surjective hq] using h'
  have hg_surj : Function.Surjective g := by
    intro P
    obtain ⟨hP, hzP⟩ := (memV P.1).mp P.2
    obtain ⟨J, hm, hJ⟩ := mem_range_pullback q hq m z hz P.1 hP hzP
    obtain ⟨N, hN⟩ := hsurj J hm
    exact ⟨N, Subtype.ext (Subtype.ext (by change (K N).1.comap q = P.1.1; rw [hN, hJ]))⟩
  have hg_cont : Continuous g := by
    apply Continuous.subtype_mk
    let : TopologicalSpace Prop := ⊥
    let : DiscreteTopology Prop := ⟨rfl⟩
    apply continuous_iInf_rng.mpr
    intro w
    apply continuous_induced_rng.mpr
    change Continuous (fun N => q w ∈ (K N).1)
    apply continuous_discrete_rng.mpr
    intro p
    by_cases hp : p
    · have hp' : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
      subst p
      simpa using (hcoord (q w)).isOpen
    · have hp' : p = False := propext ⟨fun h => hp h, False.elim⟩
      subst p
      have heq : (fun N => q w ∈ (K N).1) ⁻¹' {False} =
          {N | q w ∈ (K N).1}ᶜ := by
        ext N
        simp [preimage]
      rw [heq]
      exact (hcoord (q w)).compl.isOpen
  let : CompactSpace (MarkedGroups (k + 1)) := markedGroups_compact _
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU.isClosed.isCompact
  let : T2Space (MarkedGroups k) := markedGroups_t2 _
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩) hg_cont
  exact ⟨k, hk, U, V, hU, hV, hfree, ⟨e⟩⟩


/-- A finite presentation can be transferred to any finite marking. -/
theorem finitelyNormallyGenerated_ker {E : Type*} [Group E] [Group.IsFinitelyPresented E]
    {k : ℕ} (q : FreeGroup (Fin k) →* E) (hq : Function.Surjective q) :
    q.ker.IsFinitelyNormallyGenerated := by
  classical
  obtain ⟨l, p, hp, R, hR, hRker⟩ := Group.IsFinitelyPresented.out (G := E)
  let s : FreeGroup (Fin l) →* FreeGroup (Fin k) :=
    FreeGroup.lift (fun i => (hq (p (FreeGroup.of i))).choose)
  let t : FreeGroup (Fin k) →* FreeGroup (Fin l) :=
    FreeGroup.lift (fun i => (hp (q (FreeGroup.of i))).choose)
  have hs : q.comp s = p := by
    apply FreeGroup.ext_hom
    intro i
    simpa [s] using (hq (p (FreeGroup.of i))).choose_spec
  have ht : p.comp t = q := by
    apply FreeGroup.ext_hom
    intro i
    simpa [t] using (hp (q (FreeGroup.of i))).choose_spec
  let correction (i : Fin k) : FreeGroup (Fin k) :=
    FreeGroup.of i * (s (t (FreeGroup.of i)))⁻¹
  let T := s '' R ∪ range correction
  let L := Subgroup.normalClosure T
  let π := QuotientGroup.mk' L
  have hT : T ⊆ q.ker := by
    rintro _ (⟨r, hr, rfl⟩ | ⟨i, rfl⟩)
    · change q.comp s r = 1
      rw [hs]
      change r ∈ p.ker
      rw [← hRker]
      exact Subgroup.subset_normalClosure hr
    · change q (correction i) = 1
      have heq : q (s (t (FreeGroup.of i))) = q (FreeGroup.of i) := by
        change (q.comp s) (t (FreeGroup.of i)) = q (FreeGroup.of i)
        rw [hs, ← MonoidHom.comp_apply, ht]
      simp [correction, heq]
  have hπ : π.comp (s.comp t) = π := by
    apply FreeGroup.ext_hom
    intro i
    have h : correction i ∈ L :=
      Subgroup.subset_normalClosure (Or.inr ⟨i, rfl⟩)
    have h' : π (correction i) = 1 := (QuotientGroup.eq_one_iff _).mpr h
    change π (s (t (FreeGroup.of i))) = π (FreeGroup.of i)
    exact (mul_inv_eq_one.mp (by simpa [correction] using h')).symm
  refine ⟨T, (hR.image _).union (finite_range _), le_antisymm
    (Subgroup.normalClosure_le_normal hT) ?_⟩
  intro x hx
  have htx : t x ∈ p.ker := by
    change (p.comp t) x = 1
    rwa [ht]
  have hsR : R ⊆ L.comap s :=
    fun r hr => Subgroup.subset_normalClosure (Or.inl ⟨r, hr, rfl⟩)
  have hstx : s (t x) ∈ L := (Subgroup.normalClosure_le_normal hsR)
    (hRker.symm ▸ htx)
  apply (QuotientGroup.eq_one_iff _).mp
  change π x = 1
  rw [← hπ]
  exact (QuotientGroup.eq_one_iff _).mpr hstx

end OMA.Worker10Mo141190.FunctionGroups


open Set
open scoped commutatorElement
namespace OMA.Worker10Mo141190.IntervalGroups

variable {D G Q : Type*} [LinearOrder D] [Group G] [Group Q]

/-- The constant label on a half-open interval, extended by the identity. -/
noncomputable def intervalLabel (a b : D) : G →* (D → G) := by
  classical
  refine
    { toFun := fun g x => if x ∈ Ico a b then g else 1
      map_one' := ?_
      map_mul' := ?_ }
  · ext x
    simp
  · intro g h
    ext x
    by_cases hx : a ≤ x ∧ x < b <;> simp [hx]

@[simp] theorem intervalLabel_apply (a b : D) (g : G) (x : D) :
    intervalLabel a b g x = if x ∈ Ico a b then g else 1 := rfl

/-- Every group element in the base is generated by finitely many interval labels. -/
def intervalBase (D G : Type*) [LinearOrder D] [Group G] : Subgroup (D → G) :=
  Subgroup.closure {f | ∃ a b : D, ∃ g : G, f = intervalLabel a b g}

noncomputable def label (a b : D) : G →* intervalBase D G where
  toFun g := ⟨intervalLabel a b g, Subgroup.subset_closure ⟨a, b, g, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul (intervalLabel a b) g h)

@[simp] theorem label_apply (a b : D) (g : G) (x : D) :
    (label a b g : D → G) x = if x ∈ Ico a b then g else 1 := rfl

theorem finite_range_base (f : intervalBase D G) : (range (f : D → G)).Finite := by
  obtain ⟨f, hf⟩ := f
  apply Subgroup.closure_induction (k := {f : D → G | ∃ a b : D, ∃ g : G,
    f = intervalLabel a b g}) (p := fun f _ => (range f).Finite) _ _ _ _ hf
  · rintro _ ⟨a, b, g, rfl⟩
    refine ((finite_singleton (1 : G)).insert g).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : a ≤ x ∧ x < b <;> simp [hx]
  · exact (finite_singleton 1).subset (fun _ ⟨_, h⟩ => by simpa using h.symm)
  · intro f g _ _ hf hg
    refine ((hf.prod hg).image (fun p : G × G => p.1 * p.2)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(f x, g x), ⟨mem_range_self x, mem_range_self x⟩, rfl⟩
  · intro f _ hf
    refine (hf.image Inv.inv).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, mem_range_self x, rfl⟩

variable (ρ : Q →* (D ≃o D))

private theorem precomp_label (q : Q) (a b : D) (g : G) :
    (fun x => intervalLabel a b g ((ρ q).symm x)) =
      intervalLabel (ρ q a) (ρ q b) g := by
  ext x
  have h : (ρ q).symm x ∈ Ico a b ↔ x ∈ Ico (ρ q a) (ρ q b) := by
    exact and_congr (ρ q).le_symm_apply (ρ q).symm_apply_lt
  simp [h]

private theorem precomp_mem_base (q : Q) (f : intervalBase D G) :
    (fun x => f.1 ((ρ q).symm x)) ∈ intervalBase D G := by
  obtain ⟨f, hf⟩ := f
  apply Subgroup.closure_induction (k := {f : D → G | ∃ a b : D, ∃ g : G,
    f = intervalLabel a b g}) (p := fun f _ =>
      (fun x => f ((ρ q).symm x)) ∈ intervalBase D G) _ _ _ _ hf
  · rintro _ ⟨a, b, g, rfl⟩
    rw [precomp_label]
    exact (label (ρ q a) (ρ q b) g).2
  · exact (intervalBase D G).one_mem
  · intro f g _ _ hf hg
    exact (intervalBase D G).mul_mem hf hg
  · intro f _ hf
    exact (intervalBase D G).inv_mem hf

/-- Thompson's interval action on the base is by pullback along inverse maps. -/
def intervalAction : Q →* MulAut (intervalBase D G) where
  toFun q :=
    { toFun := fun f => ⟨_, precomp_mem_base ρ q f⟩
      invFun := fun f => ⟨_, precomp_mem_base ρ q⁻¹ f⟩
      left_inv f := by
        ext x
        change f.1 ((ρ q).symm ((ρ q⁻¹).symm x)) = f.1 x
        rw [map_inv]
        change f.1 ((ρ q).symm (ρ q x)) = f.1 x
        rw [OrderIso.symm_apply_apply]
      right_inv f := by
        ext x
        change f.1 ((ρ q⁻¹).symm ((ρ q).symm x)) = f.1 x
        rw [map_inv]
        change f.1 (ρ q ((ρ q).symm x)) = f.1 x
        rw [OrderIso.apply_symm_apply]
      map_mul' f g := rfl }
  map_one' := by
    ext f x
    change f.1 ((ρ 1).symm x) = f.1 x
    rw [map_one]
    rfl
  map_mul' p q := by
    ext f x
    change f.1 ((ρ (p * q)).symm x) = f.1 ((ρ q).symm ((ρ p).symm x))
    rw [map_mul]
    rfl

abbrev intervalExtension := (intervalBase D G) ⋊[intervalAction ρ] Q

variable {ρ}

theorem action_label (q : Q) (a b : D) (g : G) :
    (intervalAction ρ q) (label a b g) = label (ρ q a) (ρ q b) g :=
  Subtype.ext (precomp_label ρ q a b g)

noncomputable def includedLabel (ρ : Q →* (D ≃o D)) (a b : D) :
    G →* intervalExtension (G := G) ρ :=
  SemidirectProduct.inl.comp (label a b)

theorem label_disjoint_commute {a b c d : D}
    (h : Disjoint (Ico a b) (Ico c d)) (g h' : G) :
    Commute (label a b g) (label c d h') := by
  apply Subtype.ext
  funext x
  change intervalLabel a b g x * intervalLabel c d h' x =
    intervalLabel c d h' x * intervalLabel a b g x
  by_cases hab : x ∈ Ico a b
  · have hcd : x ∉ Ico c d := fun hx => Set.disjoint_left.1 h hab hx
    simp [hab, hcd]
  · simp [hab]

theorem label_split {a b c : D} (hab : a ≤ b) (hbc : b ≤ c) (g : G) :
    label a c g = label a b g * label b c g := by
  apply Subtype.ext
  funext x
  change intervalLabel a c g x = intervalLabel a b g x * intervalLabel b c g x
  by_cases hx : x < b
  · have h₁ : x ∈ Ico a c ↔ x ∈ Ico a b := by
      simp [hx, hx.trans_le hbc]
    have h₂ : x ∉ Ico b c := fun h => (not_lt_of_ge h.1) hx
    simp [h₁, h₂]
  · have h₁ : x ∈ Ico a c ↔ x ∈ Ico b c := by
      simp [le_of_not_gt hx, hab.trans (le_of_not_gt hx)]
    have h₂ : x ∉ Ico a b := fun h => hx h.2
    simp [h₁, h₂]

/-- A finite set contains every possible cut of the function. -/
structure HasCuts (C : Finset D) (f : D → G) : Prop where
  agrees : ∀ x y, (∀ c ∈ C, c ≤ x ↔ c ≤ y) → f x = f y
  before : ∀ x, (∀ c ∈ C, x < c) → f x = 1
  after : ∀ x, (∀ c ∈ C, c ≤ x) → f x = 1

private theorem HasCuts.mono {C C' : Finset D} {f : D → G}
    (hf : HasCuts C f) (hC : C ⊆ C') : HasCuts C' f :=
  ⟨fun x y h => hf.agrees x y fun c hc => h c (hC hc),
    fun x h => hf.before x fun c hc => h c (hC hc),
    fun x h => hf.after x fun c hc => h c (hC hc)⟩

private theorem HasCuts.mul {C : Finset D} {f g : D → G}
    (hf : HasCuts C f) (hg : HasCuts C g) : HasCuts C (f * g) :=
  ⟨fun x y h => congrArg₂ (· * ·) (hf.agrees x y h) (hg.agrees x y h),
    fun x h => by simp [hf.before x h, hg.before x h],
    fun x h => by simp [hf.after x h, hg.after x h]⟩

private theorem HasCuts.inv {C : Finset D} {f : D → G}
    (hf : HasCuts C f) : HasCuts C f⁻¹ :=
  ⟨fun x y h => congrArg Inv.inv (hf.agrees x y h),
    fun x h => by simp [hf.before x h],
    fun x h => by simp [hf.after x h]⟩

theorem exists_cuts (f : intervalBase D G) : ∃ C : Finset D, HasCuts C f.1 := by
  classical
  obtain ⟨f, hf⟩ := f
  apply Subgroup.closure_induction (k := {f : D → G | ∃ a b : D, ∃ g : G,
    f = intervalLabel a b g}) (p := fun f _ => ∃ C : Finset D, HasCuts C f) _ _ _ _ hf
  · rintro _ ⟨a, b, g, rfl⟩
    refine ⟨{a, b}, ⟨?_, ?_, ?_⟩⟩
    · intro x y h
      have ha := h a (by simp)
      have hb := not_congr (h b (by simp))
      simp only [not_le] at hb
      simp only [intervalLabel_apply, mem_Ico, ha, hb]
    · intro x h
      simp [not_le_of_gt (h a (by simp))]
    · intro x h
      simp [not_lt_of_ge (h b (by simp))]
  · exact ⟨∅, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · rintro f g _ _ ⟨C, hC⟩ ⟨C', hC'⟩
    exact ⟨C ∪ C',
      (hC.mono Finset.subset_union_left).mul (hC'.mono Finset.subset_union_right)⟩
  · rintro f _ ⟨C, hC⟩
    exact ⟨C, hC.inv⟩

private theorem first_interval_value {C : Finset D} {a b : D}
    (hmin : ∀ z ∈ C, b ≤ z)
    {f : D → G} (hf : HasCuts (insert a C) f) {x : D} (hx : x ∈ Ico a b) :
    f x = f a := by
  apply hf.agrees
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · simp [hx.1]
  · have hxz := hx.2.trans_le (hmin z hz)
    exact iff_of_false (not_le_of_gt hxz) (not_le_of_gt (hx.1.trans_lt hxz))

private theorem remove_first_cut {C : Finset D} {a b : D}
    (hab : a < b) (hb : b ∈ C) (hmin : ∀ z ∈ C, b ≤ z)
    {f : D → G} (hf : HasCuts (insert a C) f) :
    HasCuts C ((intervalLabel a b (f a))⁻¹ * f) := by
  let f' := (intervalLabel a b (f a))⁻¹ * f
  have hbelow (x : D) (hx : x < b) : f' x = 1 := by
    by_cases hax : a ≤ x
    · change (intervalLabel a b (f a) x)⁻¹ * f x = 1
      rw [first_interval_value hmin hf ⟨hax, hx⟩]
      simp [hax, hx]
    · have hfx := hf.before x (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact lt_of_not_ge hax
        · exact hx.trans_le (hmin z hz))
      change (intervalLabel a b (f a) x)⁻¹ * f x = 1
      simp [hax, hfx]
  have habove (x : D) (hx : b ≤ x) : f' x = f x := by
    change (intervalLabel a b (f a) x)⁻¹ * f x = f x
    simp [not_lt_of_ge hx]
  change HasCuts C f'
  refine ⟨?_, fun x h => hbelow x (h b hb), ?_⟩
  · intro x y h
    by_cases hbx : b ≤ x
    · have hby := (h b hb).mp hbx
      rw [habove x hbx, habove y hby]
      apply hf.agrees
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp [hab.le.trans hbx, hab.le.trans hby]
      · exact h z hz
    · have hby : ¬ b ≤ y := mt (h b hb).mpr hbx
      rw [hbelow x (lt_of_not_ge hbx), hbelow y (lt_of_not_ge hby)]
  · intro x h
    rw [habove x (h b hb)]
    exact hf.after x (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hab.le.trans (h b hb)
      · exact h z hz)

theorem first_cut_commutator {C : Finset D} {a b c : D}
    (hab : a < b) (hbc : b < c) (hmin : ∀ z ∈ C, c ≤ z)
    (f : intervalBase D G) (hf : HasCuts (insert a C) f.1)
    (q : Q) (hq : ρ q a = b) (hqC : ∀ z ∈ C, ρ q z = z) :
    intervalAction ρ q f * f⁻¹ = (label a b (f.1 a))⁻¹ := by
  apply Subtype.ext
  funext x
  let y := (ρ q).symm x
  have hy (z : D) : z ≤ y ↔ ρ q z ≤ x := (ρ q).le_symm_apply
  change f.1 y * (f.1 x)⁻¹ = (intervalLabel a b (f.1 a) x)⁻¹
  by_cases hx : x ∈ Ico a b
  · have hya : y < a := lt_of_not_ge (mt (hy a).mp (by simpa [hq] using not_le_of_gt hx.2))
    have hfy := hf.before y (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hya
      · exact hya.trans_le (hab.le.trans (hbc.le.trans (hmin z hz))))
    have hfx := first_interval_value hmin hf (show x ∈ Ico a c from ⟨hx.1, hx.2.trans hbc⟩)
    rw [hfy, hfx, one_mul, intervalLabel_apply, if_pos hx]
  · have hsame : f.1 y = f.1 x := hf.agrees y x (fun z hz => by
      rcases Finset.mem_insert.mp hz with hz' | hz
      · subst z
        rw [hy a, hq]
        refine ⟨hab.le.trans, fun hax => ?_⟩
        exact le_of_not_gt (fun hxb => hx ⟨hax, hxb⟩)
      · rw [hy z, hqC z hz])
    rw [hsame, mul_inv_cancel, intervalLabel_apply, if_neg hx, inv_one]

/-- Pair transitivity lets a normal subgroup test labels on one interval. -/
theorem includedLabel_mem_iff {a b c d : D} (hab : a < b) (hcd : c < d)
    (hpair : ∀ a b c d : D, a < b → c < d → ∃ q : Q, ρ q a = c ∧ ρ q b = d)
    (J : Subgroup (intervalExtension (G := G) ρ))
    (hconjugate : ∀ (q : Q) (e : intervalExtension (G := G) ρ), e ∈ J →
      SemidirectProduct.inr q * e * (SemidirectProduct.inr q)⁻¹ ∈ J)
    (g : G) : includedLabel ρ a b g ∈ J ↔ includedLabel ρ c d g ∈ J := by
  have forward (a b c d : D) (hab : a < b) (hcd : c < d)
      (h : includedLabel ρ a b g ∈ J) : includedLabel ρ c d g ∈ J := by
    obtain ⟨q, ha, hb⟩ := hpair a b c d hab hcd
    have hc := hconjugate q _ h
    change SemidirectProduct.inr q * SemidirectProduct.inl (label a b g) *
      (SemidirectProduct.inr q)⁻¹ ∈ J at hc
    rw [← map_inv, ← SemidirectProduct.inl_aut, action_label, ha, hb] at hc
    exact hc
  exact ⟨forward a b c d hab hcd, forward c d a b hcd hab⟩

variable [DenselyOrdered D]

/-- Under the stated interval motions, a normal subgroup's intersection with
the base is fully determined by the values of its functions. -/
theorem inl_mem_iff_values_of_conjugation {a₀ b₀ : D} (h₀ : a₀ < b₀)
    (hpair : ∀ a b c d : D, a < b → c < d → ∃ q : Q, ρ q a = c ∧ ρ q b = d)
    (hmove : ∀ (C : Finset D) (a b : D), a < b → (∀ z ∈ C, b < z) →
      ∃ q : Q, ρ q a = b ∧ ∀ z ∈ C, ρ q z = z)
    (J : Subgroup (intervalExtension (G := G) ρ))
    (hconjugate : ∀ (q : Q) (e : intervalExtension (G := G) ρ), e ∈ J →
      SemidirectProduct.inr q * e * (SemidirectProduct.inr q)⁻¹ ∈ J)
    (f : intervalBase D G) :
    SemidirectProduct.inl f ∈ J ↔ ∀ x, includedLabel ρ a₀ b₀ (f.1 x) ∈ J := by
  classical
  obtain ⟨C, hC⟩ := exists_cuts f
  induction C using Finset.induction_on_min generalizing f with
  | empty =>
    have h1 : f = 1 := Subtype.ext (funext fun x => hC.before x (by simp))
    simp [h1]
  | insert a C hamin ih =>
    by_cases he : C.Nonempty
    · let c := C.min' he
      have hc : c ∈ C := Finset.min'_mem _ _
      have hmin (x) (hx : x ∈ C) : c ≤ x := Finset.min'_le _ _ hx
      have hac : a < c := hamin c hc
      obtain ⟨b, hab, hbc⟩ := exists_between hac
      obtain ⟨q, hq, hqC⟩ := hmove C a b hab (fun z hz => hbc.trans_le (hmin z hz))
      let l := label a c (f.1 a)
      let f' := l⁻¹ * f
      have hf' : HasCuts C f'.1 := remove_first_cut hac hc hmin hC
      have hfactor : l * f' = f := mul_inv_cancel_left _ _
      have hval (x : D) : f.1 x = l.1 x * f'.1 x :=
        congrArg (fun u : intervalBase D G => u.1 x) hfactor.symm
      have hi (d e : D) (hde : d < e) (g : G) :
          includedLabel ρ d e g ∈ J ↔ includedLabel ρ a₀ b₀ g ∈ J :=
        includedLabel_mem_iff hde h₀ hpair J hconjugate g
      constructor
      · intro hf
        have hconj := hconjugate q _ hf
        rw [← map_inv, ← SemidirectProduct.inl_aut] at hconj
        have hj := J.mul_mem hconj (J.inv_mem hf)
        rw [← map_inv, ← map_mul, first_cut_commutator hab hbc hmin f hC q hq hqC,
          map_inv] at hj
        have hlinv : (includedLabel ρ a b (f.1 a))⁻¹ ∈ J := hj
        have hl : SemidirectProduct.inl l ∈ J :=
          (hi a c hac _).mpr ((hi a b hab _).mp (J.inv_mem_iff.mp hlinv))
        have hf'mem : SemidirectProduct.inl f' ∈ J := by
          rw [show f' = l⁻¹ * f from rfl, map_mul, map_inv]
          exact J.mul_mem (J.inv_mem hl) hf
        have hv := (ih f' hf').mp hf'mem
        have hfa : includedLabel ρ a₀ b₀ (f.1 a) ∈ J := (hi a c hac _).mp hl
        intro x
        rw [hval, map_mul]
        apply J.mul_mem _ (hv x)
        change includedLabel ρ a₀ b₀ (intervalLabel a c (f.1 a) x) ∈ J
        rw [intervalLabel_apply]
        by_cases hx : x ∈ Ico a c <;> simp only [hx, if_true, if_false, map_one, J.one_mem]
        exact hfa
      · intro hf
        have hl : SemidirectProduct.inl l ∈ J := (hi a c hac _).mpr (hf a)
        have hfm (x : D) : includedLabel ρ a₀ b₀ (f'.1 x) ∈ J := by
          change includedLabel ρ a₀ b₀ ((intervalLabel a c (f.1 a) x)⁻¹ * f.1 x) ∈ J
          rw [map_mul, map_inv]
          apply J.mul_mem _ (hf x)
          apply J.inv_mem
          rw [intervalLabel_apply]
          by_cases hx : x ∈ Ico a c <;> simp only [hx, if_true, if_false, map_one, J.one_mem]
          exact hf a
        rw [← hfactor, map_mul]
        exact J.mul_mem hl ((ih f' hf').mpr hfm)
    · have he' : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      have h1 : f = 1 := by
        apply Subtype.ext
        funext x
        by_cases hx : x < a
        · exact hC.before x (by simpa [he'] using hx)
        · exact hC.after x (by simpa [he'] using le_of_not_gt hx)
      simp [h1]

theorem inl_mem_iff_values {a₀ b₀ : D} (h₀ : a₀ < b₀)
    (hpair : ∀ a b c d : D, a < b → c < d → ∃ q : Q, ρ q a = c ∧ ρ q b = d)
    (hmove : ∀ (C : Finset D) (a b : D), a < b → (∀ z ∈ C, b < z) →
      ∃ q : Q, ρ q a = b ∧ ∀ z ∈ C, ρ q z = z)
    (J : Subgroup (intervalExtension (G := G) ρ)) [J.Normal] (f : intervalBase D G) :
    SemidirectProduct.inl f ∈ J ↔ ∀ x, includedLabel ρ a₀ b₀ (f.1 x) ∈ J :=
  inl_mem_iff_values_of_conjugation h₀ hpair hmove J
    (fun q e he => Subgroup.Normal.conj_mem (H := J) inferInstance e he
      (SemidirectProduct.inr q)) f

private theorem exists_interval_moved_off {q : Q} (h : ∃ x, ρ q x ≠ x) :
    ∃ a b : D, a < b ∧ a ∉ Ico (ρ q a) (ρ q b) := by
  obtain ⟨x, hx⟩ := h
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨a, ha, hax⟩ := exists_between hlt
    exact ⟨a, x, hax, fun hmem => (not_lt_of_ge ha.le) hmem.2⟩
  · obtain ⟨b, hxb, _⟩ := exists_between hgt
    exact ⟨x, b, hxb, fun hmem => (not_le_of_gt hgt) hmem.1⟩

omit [DenselyOrdered D] in
private theorem conjugate_inl (e : intervalExtension (G := G) ρ) (l : intervalBase D G) :
    e * SemidirectProduct.inl l * e⁻¹ =
      SemidirectProduct.inl (e.left * intervalAction ρ e.right l * e.left⁻¹) := by
  ext
  · simp [mul_assoc]
  · simp

/-- If a label survives in a quotient, every element of the kernel has trivial
projection to the acting group. -/
theorem right_eq_one_of_omits_label
    {a₀ b₀ : D} (h₀ : a₀ < b₀)
    (hpair : ∀ a b c d : D, a < b → c < d → ∃ q : Q, ρ q a = c ∧ ρ q b = d)
    (hmove : ∀ (C : Finset D) (a b : D), a < b → (∀ z ∈ C, b < z) →
      ∃ q : Q, ρ q a = b ∧ ∀ z ∈ C, ρ q z = z)
    (hfaith : Function.Injective ρ)
    (J : Subgroup (intervalExtension (G := G) ρ)) [J.Normal]
    {g₀ : G} (hmark : includedLabel ρ a₀ b₀ g₀ ∉ J)
    (e : intervalExtension (G := G) ρ) (he : e ∈ J) : e.right = 1 := by
  by_contra hne
  have hnontrivial : ∃ x, ρ e.right x ≠ x := by
    by_contra! hfix
    apply hne
    apply hfaith
    rw [map_one]
    ext x
    exact hfix x
  obtain ⟨a, b, hab, ha⟩ := exists_interval_moved_off hnontrivial
  let l := label a b g₀
  have hcomm : ⁅e, SemidirectProduct.inl l⁆ ∈ J := by
    let Jtop : Subgroup (intervalExtension (G := G) ρ) := ⊤
    exact Subgroup.commutator_le_left J Jtop
      (Subgroup.commutator_mem_commutator he (Subgroup.mem_top (SemidirectProduct.inl l)))
  change e * SemidirectProduct.inl l * e⁻¹ * (SemidirectProduct.inl l)⁻¹ ∈ J at hcomm
  rw [conjugate_inl, ← map_inv, ← map_mul] at hcomm
  have hvalue := (inl_mem_iff_values h₀ hpair hmove J _).mp hcomm a
  have hv : (e.left * intervalAction ρ e.right l * e.left⁻¹ * l⁻¹ :
      intervalBase D G).1 a = g₀⁻¹ := by
    change e.left.1 a * (intervalAction ρ e.right l).1 a * (e.left.1 a)⁻¹ * (l.1 a)⁻¹ = _
    rw [show l = label a b g₀ from rfl, action_label, label_apply, label_apply,
      if_neg ha, if_pos (show a ∈ Ico a b from ⟨le_rfl, hab⟩)]
    group
  rw [hv, map_inv] at hvalue
  exact hmark (J.inv_mem_iff.mp hvalue)

omit [DenselyOrdered D] in
private theorem eq_inl (e : intervalExtension (G := G) ρ) (h : e.right = 1) :
    e = SemidirectProduct.inl e.left := SemidirectProduct.ext rfl h

/-- The pointwise copy of a subgroup of labels, inside the base. -/
def subgroupOfLabels (ρ : Q →* (D ≃o D)) (M : Subgroup G) :
    Subgroup (intervalExtension (G := G) ρ) where
  carrier := {e | e.right = 1 ∧ ∀ x, e.left.1 x ∈ M}
  one_mem' := ⟨rfl, fun _ => M.one_mem⟩
  mul_mem' := by
    intro e f he hf
    rcases he with ⟨he, hev⟩
    rcases hf with ⟨hf, hfv⟩
    change (e * f).right = 1 ∧ ∀ x, (e * f).left.1 x ∈ M
    refine ⟨by simp [he, hf], fun x => ?_⟩
    simp only [SemidirectProduct.mul_left, he, map_one, MulAut.one_apply]
    exact M.mul_mem (hev x) (hfv x)
  inv_mem' := by
    intro e he
    rcases he with ⟨he, hev⟩
    refine ⟨by simp [he], fun x => ?_⟩
    simp only [SemidirectProduct.inv_left, he, inv_one, map_one, MulAut.one_apply]
    exact M.inv_mem (hev x)

omit [DenselyOrdered D] in
@[simp] theorem mem_subgroupOfLabels (M : Subgroup G) (e : intervalExtension (G := G) ρ) :
    e ∈ subgroupOfLabels ρ M ↔ e.right = 1 ∧ ∀ x, e.left.1 x ∈ M := Iff.rfl

instance subgroupOfLabels_normal (M : Subgroup G) [M.Normal] :
    (subgroupOfLabels ρ M).Normal where
  conj_mem e he y := by
    obtain ⟨her, hev⟩ := (mem_subgroupOfLabels M e).mp he
    rw [eq_inl e her, conjugate_inl]
    refine ⟨rfl, fun x => ?_⟩
    exact Subgroup.Normal.conj_mem (H := M) inferInstance _ (hev ((ρ y.right).symm x)) _

omit [DenselyOrdered D] in
theorem includedLabel_mem_subgroupOfLabels (M : Subgroup G) {a b : D} (hab : a < b)
    (g : G) : includedLabel ρ a b g ∈ subgroupOfLabels ρ M ↔ g ∈ M := by
  change (1 = (1 : Q) ∧ ∀ x, intervalLabel a b g x ∈ M) ↔ _
  simp only [true_and, intervalLabel_apply]
  constructor
  · intro h
    simpa only [if_pos (show a ∈ Ico a b from ⟨le_rfl, hab⟩)] using h a
  · intro h x
    by_cases hx : x ∈ Ico a b <;> simp only [hx, if_true, if_false, M.one_mem]
    exact h

/-- A normal subgroup which omits one chosen interval label is precisely the
pointwise extension of a normal subgroup of the label group. -/
theorem normal_eq_subgroupOfLabels
    {a₀ b₀ : D} (h₀ : a₀ < b₀)
    (hpair : ∀ a b c d : D, a < b → c < d → ∃ q : Q, ρ q a = c ∧ ρ q b = d)
    (hmove : ∀ (C : Finset D) (a b : D), a < b → (∀ z ∈ C, b < z) →
      ∃ q : Q, ρ q a = b ∧ ∀ z ∈ C, ρ q z = z)
    (hfaith : Function.Injective ρ)
    (J : Subgroup (intervalExtension (G := G) ρ)) [J.Normal]
    {g₀ : G} (hmark : includedLabel ρ a₀ b₀ g₀ ∉ J) :
    J = subgroupOfLabels ρ (J.comap (includedLabel ρ a₀ b₀)) := by
  ext e
  rw [mem_subgroupOfLabels]
  constructor
  · intro he
    have hr := right_eq_one_of_omits_label h₀ hpair hmove hfaith J hmark e he
    refine ⟨hr, ?_⟩
    have h := (inl_mem_iff_values h₀ hpair hmove J e.left).mp (eq_inl e hr ▸ he)
    exact h
  · rintro ⟨hr, hv⟩
    rw [eq_inl e hr]
    exact (inl_mem_iff_values h₀ hpair hmove J e.left).mpr hv

/-- Pack the four free generators into one step function. Together with two
generators of the acting group, it generates the extension. -/
theorem exists_three_generator_marking {a e : D} (hae : a < e)
    (hpair : ∀ a b c d : D, a < b → c < d → ∃ q : Q, ρ q a = c ∧ ρ q b = d)
    (hmove : ∀ (C : Finset D) (a b : D), a < b → (∀ z ∈ C, b < z) →
      ∃ q : Q, ρ q a = b ∧ ∀ z ∈ C, ρ q z = z)
    (p q : Q) (hgen : Subgroup.closure ({p, q} : Set Q) = ⊤) :
    ∃ π : FreeGroup (Fin 3) →* intervalExtension (G := FreeGroup (Fin 4)) ρ,
      Function.Surjective π := by
  classical
  obtain ⟨c, hac, hce⟩ := exists_between hae
  obtain ⟨b, hab, hbc⟩ := exists_between hac
  obtain ⟨d, hcd, hde⟩ := exists_between hce
  let g (i : Fin 4) := FreeGroup.of i
  let f : intervalBase D (FreeGroup (Fin 4)) :=
    label a b (g 0) * label b c (g 1) * label c d (g 2) * label d e (g 3)
  let gen : Fin 3 → intervalExtension (G := FreeGroup (Fin 4)) ρ :=
    ![SemidirectProduct.inl f, SemidirectProduct.inr p, SemidirectProduct.inr q]
  let π := FreeGroup.lift gen
  refine ⟨π, MonoidHom.range_eq_top.mp ?_⟩
  let S := π.range
  have hgenS (i : Fin 3) : gen i ∈ S :=
    ⟨FreeGroup.of i, by simp [π]⟩
  have hright (u : Q) : SemidirectProduct.inr u ∈ S := by
    have hle : Subgroup.closure ({p, q} : Set Q) ≤ S.comap SemidirectProduct.inr := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases (show x = p ∨ x = q from by simpa using hx) with rfl | rfl
      · exact hgenS 1
      · exact hgenS 2
    rw [hgen] at hle
    exact hle (Subgroup.mem_top u)
  have hconj (u : Q) (x : intervalExtension (G := FreeGroup (Fin 4)) ρ) (hx : x ∈ S) :
      SemidirectProduct.inr u * x * (SemidirectProduct.inr u)⁻¹ ∈ S :=
    S.mul_mem (S.mul_mem (hright u) hx) (S.inv_mem (hright u))
  have hvalues := (inl_mem_iff_values_of_conjugation hae hpair hmove S hconj f).mp (hgenS 0)
  have hlabels (i : Fin 4) : includedLabel ρ a e (g i) ∈ S := by
    fin_cases i
    · have h := hvalues a
      change includedLabel ρ a e
        (intervalLabel a b (g 0) a * intervalLabel b c (g 1) a *
          intervalLabel c d (g 2) a * intervalLabel d e (g 3) a) ∈ S at h
      simpa [hab, not_le_of_gt hab, not_le_of_gt hac, not_le_of_gt (hac.trans hcd)] using h
    · have h := hvalues b
      change includedLabel ρ a e
        (intervalLabel a b (g 0) b * intervalLabel b c (g 1) b *
          intervalLabel c d (g 2) b * intervalLabel d e (g 3) b) ∈ S at h
      simpa [hbc, not_le_of_gt hbc, not_le_of_gt (hbc.trans hcd)] using h
    · have h := hvalues c
      change includedLabel ρ a e
        (intervalLabel a b (g 0) c * intervalLabel b c (g 1) c *
          intervalLabel c d (g 2) c * intervalLabel d e (g 3) c) ∈ S at h
      simpa [hcd, not_lt_of_ge hbc.le, not_le_of_gt hcd] using h
    · have h := hvalues d
      change includedLabel ρ a e
        (intervalLabel a b (g 0) d * intervalLabel b c (g 1) d *
          intervalLabel c d (g 2) d * intervalLabel d e (g 3) d) ∈ S at h
      simpa [hde, not_lt_of_ge hcd.le, not_lt_of_ge (hbc.trans hcd).le] using h
  have hall (u v : D) (x : FreeGroup (Fin 4)) : includedLabel ρ u v x ∈ S := by
    by_cases huv : u < v
    · apply (includedLabel_mem_iff huv hae hpair S hconj x).mpr
      have hle : Subgroup.closure (range (FreeGroup.of : Fin 4 → FreeGroup (Fin 4))) ≤
          S.comap (includedLabel ρ a e) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact hlabels i
      rw [FreeGroup.closure_range_of] at hle
      exact hle (Subgroup.mem_top x)
    · have h1 : label u v x = 1 := by
        apply Subtype.ext
        funext y
        change intervalLabel u v x y = 1
        rw [intervalLabel_apply, if_neg (fun hy => huv (hy.1.trans_lt hy.2))]
      change SemidirectProduct.inl (label u v x) ∈ S
      rw [h1, map_one]
      exact S.one_mem
  have hleft (l : intervalBase D (FreeGroup (Fin 4))) : SemidirectProduct.inl l ∈ S := by
    obtain ⟨l, hl⟩ := l
    apply Subgroup.closure_induction (p := fun w hw =>
      SemidirectProduct.inl (φ := intervalAction ρ) ⟨w, hw⟩ ∈ S) _ _ _ _ hl
    · rintro _ ⟨u, v, x, rfl⟩
      exact hall u v x
    · change SemidirectProduct.inl (1 : intervalBase D (FreeGroup (Fin 4))) ∈ S
      rw [map_one]
      exact S.one_mem
    · intro w w' hw hw' h₁ h₂
      change SemidirectProduct.inl ((⟨w, hw⟩ : intervalBase D (FreeGroup (Fin 4))) *
        ⟨w', hw'⟩) ∈ S
      rw [map_mul]
      exact S.mul_mem h₁ h₂
    · intro w hw h
      change SemidirectProduct.inl ((⟨w, hw⟩ : intervalBase D (FreeGroup (Fin 4)))⁻¹) ∈ S
      rw [map_inv]
      exact S.inv_mem h
  apply top_unique
  intro u _
  exact SemidirectProduct.inl_left_mul_inr_right u ▸ S.mul_mem (hleft u.left) (hright u.right)

end OMA.Worker10Mo141190.IntervalGroups

open Set Topology
open OMA.S_mo_141190

namespace OMA.Worker10Mo141190.FunctionGroups

open IntervalGroups

/-- The group of interval labels gives H1 as soon as the acting group and
the finite three-generator marking are instantiated. -/
theorem H1_of_intervalExtension {D Q : Type*} [LinearOrder D] [DenselyOrdered D] [Group Q]
    (ρ : Q →* (D ≃o D)) {a₀ b₀ : D} (h₀ : a₀ < b₀)
    (hpair : ∀ a b c d : D, a < b → c < d → ∃ q : Q, ρ q a = c ∧ ρ q b = d)
    (hmove : ∀ (C : Finset D) (a b : D), a < b → (∀ z ∈ C, b < z) →
      ∃ q : Q, ρ q a = b ∧ ∀ z ∈ C, ρ q z = z)
    (hfaith : Function.Injective ρ)
    [Group.IsFinitelyPresented (intervalExtension (G := FreeGroup (Fin 4)) ρ)]
    (q : FreeGroup (Fin 3) →* intervalExtension (G := FreeGroup (Fin 4)) ρ)
    (hq : Function.Surjective q) : OMA.R_mo_141190_R1.H1 := by
  let g₀ : FreeGroup (Fin 4) := FreeGroup.of 0
  let U : Set (MarkedGroups 4) := (cylinder g₀)ᶜ
  have hU : IsClopen U := (isClopen_cylinder g₀).compl
  have hfree : (⟨⊥, inferInstance⟩ : MarkedGroups 4) ∈ U := by
    change g₀ ∉ (⊥ : Subgroup (FreeGroup (Fin 4)))
    simp [g₀]
  let m := includedLabel ρ a₀ b₀ g₀
  let K (N : U) : NormalSubgroups (intervalExtension (G := FreeGroup (Fin 4)) ρ) :=
    letI := N.1.2
    ⟨subgroupOfLabels ρ N.1.1, inferInstance⟩
  apply H1_of_normalSubgroups (by decide : 2 ≤ 3) q hq
    (finitelyNormallyGenerated_ker q hq) m U hU hfree K
  · intro N hm
    exact N.2 ((includedLabel_mem_subgroupOfLabels N.1.1 h₀ g₀).mp hm)
  · intro N N' h
    apply Subtype.ext
    apply Subtype.ext
    ext g
    have h' := congrArg (fun J : NormalSubgroups _ => includedLabel ρ a₀ b₀ g ∈ J.1) h
    change (includedLabel ρ a₀ b₀ g ∈ subgroupOfLabels ρ N.1.1) =
      (includedLabel ρ a₀ b₀ g ∈ subgroupOfLabels ρ N'.1.1) at h'
    simpa only [includedLabel_mem_subgroupOfLabels _ h₀] using Iff.of_eq h'
  · intro J hm
    let : J.1.Normal := J.2
    let N : MarkedGroups 4 := ⟨J.1.comap (includedLabel ρ a₀ b₀), inferInstance⟩
    have hN : N ∈ U := hm
    exact ⟨⟨N, hN⟩, Subtype.ext (normal_eq_subgroupOfLabels h₀ hpair hmove hfaith J.1 hm).symm⟩
  · intro e
    by_cases h : e.right = 1
    · let R := range e.left.1
      have hR : R.Finite := finite_range_base e.left
      have heq : {N : U | e ∈ (K N).1} =
          ⋂ w ∈ R, Subtype.val ⁻¹' cylinder w := by
        ext N
        simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
        change (e ∈ subgroupOfLabels ρ N.1.1) ↔ ∀ w ∈ R, w ∈ N.1.1
        simp only [mem_subgroupOfLabels, h, true_and]
        exact ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h _ (mem_range_self x)⟩
      rw [heq]
      exact hR.isClopen_biInter fun w _ => (isClopen_cylinder w).preimage continuous_subtype_val
    · have heq : {N : U | e ∈ (K N).1} = ∅ := by
        ext N
        change (e ∈ subgroupOfLabels ρ N.1.1) ↔ False
        simp [h]
      rw [heq]
      exact isClopen_empty

end OMA.Worker10Mo141190.FunctionGroups

namespace OMA.Worker10Mo141190

open CannonFloydParry
open DyadicAction IntervalGroups
open Set

private theorem thompson_two_generators :
    ∃ p q : F, Subgroup.closure ({p, q} : Set F) = ⊤ := by
  let p : F := ⟨mapA, CFPGeneration.CannonFloydParry.mapA_mem_F⟩
  let q : F := ⟨mapB, CFPGeneration.CannonFloydParry.mapB_mem_F⟩
  refine ⟨p, q, top_unique ?_⟩
  intro f _
  have h : (Subgroup.closure ({p, q} : Set F)).map F.subtype = F := by
    rw [MonoidHom.map_closure]
    change Subgroup.closure ((fun f : F => (f : UI ≃o UI)) '' {p, q}) = F
    rw [Set.image_insert_eq, Set.image_singleton]
    exact closure_mapA_mapB_eq_F
  have hf : (f : UI ≃o UI) ∈ (Subgroup.closure ({p, q} : Set F)).map F.subtype :=
    h.symm ▸ f.2
  obtain ⟨f', hf', heq⟩ := hf
  exact Subtype.ext heq ▸ hf'

/-- All parts of the rank-four to rank-three proof except finite presentation
of the concrete step-function extension. -/
theorem H1_of_finitelyPresented_stepFunctionExtension
    [Group.IsFinitelyPresented
      (intervalExtension (G := FreeGroup (Fin 4)) action)] :
    OMA.R_mo_141190_R1.H1 := by
  let a : InteriorDyadic := ⟨1/4, ⟨1, 2, by norm_num⟩, by norm_num, by norm_num⟩
  let b : InteriorDyadic := ⟨1/2, ⟨1, 1, by norm_num⟩, by norm_num, by norm_num⟩
  have hab : a < b := by
    change (1/4 : ℝ) < 1/2
    norm_num
  obtain ⟨p, q, hpq⟩ := thompson_two_generators
  obtain ⟨π, hπ⟩ := exists_three_generator_marking (ρ := action) hab action_pair
    action_move_first p q hpq
  exact FunctionGroups.H1_of_intervalExtension action hab action_pair action_move_first
    action_injective π hπ

end OMA.Worker10Mo141190


open Set
open scoped Pointwise

namespace OMA.Worker10Mo141190.PresentationCore

variable {P E L I : Type*} [Group P] [Group E] [Group L] [LinearOrder I]

/-- Ordered subgroup factors give a normal form detected by the quotient
map. Earlier factors normalize later ones and can be detected by a coordinate
that vanishes on the later factors and on the kernel of the quotient. -/
theorem eq_one_of_mem_iSup_of_detected_factors
    (π : P →* E) (K : I → Subgroup P)
    (hnormal : ∀ i j, i < j → K i ≤ Subgroup.normalizer (K j : Set P))
    (hdetect : ∀ (i : I) (s : Finset I), (∀ j ∈ s, i < j) →
      ∃ d : P →* L, (∀ x ∈ K i, d x = 1 → x = 1) ∧
        (∀ j ∈ s, ∀ x ∈ K j, d x = 1) ∧ (∀ x, π x = 1 → d x = 1))
    {x : P} (hx : x ∈ ⨆ i, K i) (hπx : π x = 1) : x = 1 := by
  classical
  have finDet (s : Finset I) (x : P) (hx : x ∈ s.sup K) (hπx : π x = 1) : x = 1 := by
    induction s using Finset.induction_on_min generalizing x with
    | empty =>
      simpa using hx
    | insert i s hi ih =>
      have hnorm : K i ≤ Subgroup.normalizer ((s.sup K : Subgroup P) : Set P) := by
        intro y hy
        have hs : s.sup K = ⨆ j : (↑s : Set I), K j := by
          exact (Finset.sup_eq_iSup s K).trans (iSup_subtype'' (↑s : Set I) K).symm
        rw [hs]
        apply Subgroup.iInf_normalizer_le_normalizer_iSup (fun j : s => K j)
        exact Subgroup.mem_iInf.mpr (fun j => hnormal i j (hi j j.2) hy)
      have hx' : x ∈ (K i ⊔ s.sup K : Subgroup P) := by
        simpa [Finset.sup_insert, sup_comm] using hx
      change x ∈ (↑(K i ⊔ s.sup K) : Set P) at hx'
      rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm] at hx'
      obtain ⟨a, ha, b, hb, rfl⟩ := hx'
      obtain ⟨d, hdi, hdrest, hdπ⟩ := hdetect i s hi
      have hdb : d b = 1 := by
        have hle : s.sup K ≤ d.ker :=
          Finset.sup_le_iff.mpr (fun j hj => hdrest j hj)
        exact hle hb
      have hda := hdπ (a * b) hπx
      rw [map_mul, hdb, mul_one] at hda
      have ha1 := hdi a ha hda
      subst a
      change 1 * b = 1
      rw [one_mul]
      exact ih b hb (by simpa using hπx)
  have hdir : Directed (· ≤ ·) (fun s : Finset I => s.sup K) :=
    fun s t => ⟨s ∪ t, Finset.sup_mono Finset.subset_union_left,
      Finset.sup_mono Finset.subset_union_right⟩
  have heq : (⨆ i, K i) = ⨆ s : Finset I, s.sup K := by
    apply le_antisymm
    · exact iSup_le fun i => (Finset.le_sup (Finset.mem_singleton_self i)).trans
        (le_iSup (fun s : Finset I => s.sup K) {i})
    · exact iSup_le fun s => Finset.sup_le_iff.mpr (fun i _ => le_iSup K i)
  rw [heq] at hx
  obtain ⟨s, hs⟩ := (Subgroup.mem_iSup_of_directed hdir).mp hx
  exact finDet s x hs hπx

end OMA.Worker10Mo141190.PresentationCore

open Set
open scoped Pointwise

namespace OMA.Worker10Mo141190.PresentationCore

open IntervalGroups

variable {D G P : Type*} [LinearOrder D] [Group G] [Group P]

private theorem range_le_normalizer_of_conj
    (p q : G →* P) (h : ∀ g k : G, p g * q k * (p g)⁻¹ = q (g * k * g⁻¹)) :
    p.range ≤ Subgroup.normalizer (q.range : Set P) := by
  rintro _ ⟨g, rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨g * k * g⁻¹, (h g k).symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨g⁻¹ * k * g, ?_⟩
    have h' := h g⁻¹ k
    rw [map_inv, inv_inv, hk] at h'
    convert h'.symm using 1
    group

/-- The interval relations give an injective representation of the base.
The proof uses anchored intervals on each side of one cutoff. -/
theorem injective_of_interval_relations
    (π : P →* (D → G)) (j : D → D → G →* P) (o : D)
    (hj : ∀ a b g, a < b → π (j a b g) = intervalLabel a b g)
    (hsplit : ∀ a b c, a < b → b < c → ∀ g, j a c g = j a b g * j b c g)
    (hnest : ∀ a b c d, a ≤ c → c < d → d ≤ b → ∀ g k,
      j a b g * j c d k * (j a b g)⁻¹ = j c d (g * k * g⁻¹))
    (hdisj : ∀ a b c d, a < b → c < d → Disjoint (Ico a b) (Ico c d) →
      ∀ g k, Commute (j a b g) (j c d k))
    (hgen : (⨆ (a : D) (b : D) (_ : a < b), (j a b).range) = ⊤) :
    Function.Injective π := by
  classical
  let I := {a : D // a < o}
  let J := {b : D // o < b}ᵒᵈ
  let L (a : I) := (j a.1 o).range
  let R (b : J) := (j o b.1).range
  let A := ⨆ i, L i
  let B := ⨆ i, R i
  let ev (d : D) := (Pi.evalMonoidHom (fun _ : D => G) d).comp π
  have evalJ (a b : D) (g : G) (d : D) (hab : a < b) :
      ev d (j a b g) = if d ∈ Ico a b then g else 1 := by
    change π (j a b g) d = _
    rw [hj a b g hab, intervalLabel_apply]
  have left_normal (a b : I) (hab : a < b) :
      L a ≤ Subgroup.normalizer (L b : Set P) :=
    range_le_normalizer_of_conj _ _ (hnest _ _ _ _ (show a.1 ≤ b.1 from hab.le) b.2 le_rfl)
  have right_normal (a b : J) (hab : a < b) :
      R a ≤ Subgroup.normalizer (R b : Set P) :=
    range_le_normalizer_of_conj _ _ (hnest _ _ _ _ le_rfl b.2 (show b.1 ≤ a.1 from hab.le))
  have left_ker (x : P) (hx : x ∈ A) (hπ : π x = 1) : x = 1 := by
    refine eq_one_of_mem_iSup_of_detected_factors (L := G) π L left_normal ?_ hx hπ
    intro a s hs
    refine ⟨ev a.1, ?_, ?_, ?_⟩
    · rintro _ ⟨g, rfl⟩ hg
      rw [evalJ _ _ _ _ a.2, if_pos (show a.1 ∈ Ico a.1 o from ⟨le_rfl, a.2⟩)] at hg
      simp [hg]
    · rintro b hb _ ⟨g, rfl⟩
      rw [evalJ _ _ _ _ b.2, if_neg]
      exact fun h => (not_le_of_gt (show a.1 < b.1 from hs b hb)) h.1
    · intro y hy
      change π y a.1 = 1
      simp [hy]
  have right_ker (x : P) (hx : x ∈ B) (hπ : π x = 1) : x = 1 := by
    refine eq_one_of_mem_iSup_of_detected_factors (L := G) π R right_normal ?_ hx hπ
    intro a s hs
    let d : D := if hn : s.Nonempty then (s.min' hn).1 else o
    have hod : o ≤ d := by
      by_cases hn : s.Nonempty
      · simp only [d, dif_pos hn]
        exact (s.min' hn).2.le
      · simp [d, hn]
    have hda : d < a.1 := by
      by_cases hn : s.Nonempty
      · simp only [d, dif_pos hn]
        exact hs _ (Finset.min'_mem _ hn)
      · simpa [d, hn] using a.2
    refine ⟨ev d, ?_, ?_, ?_⟩
    · rintro _ ⟨g, rfl⟩ hg
      rw [evalJ _ _ _ _ a.2, if_pos (show d ∈ Ico o a.1 from ⟨hod, hda⟩)] at hg
      simp [hg]
    · rintro b hb _ ⟨g, rfl⟩
      have hn : s.Nonempty := ⟨b, hb⟩
      have hbd : b.1 ≤ d := by
        simp only [d, dif_pos hn]
        exact Finset.min'_le _ _ hb
      rw [evalJ _ _ _ _ b.2, if_neg]
      exact fun h => (not_lt_of_ge hbd) h.2
    · intro y hy
      change π y d = 1
      simp [hy]
  have left_vanish (d : D) (hd : o ≤ d) {x : P} (hx : x ∈ A) : π x d = 1 := by
    have hle : A ≤ (ev d).ker := by
      apply iSup_le
      rintro a _ ⟨g, rfl⟩
      change ev d (j a.1 o g) = 1
      rw [evalJ _ _ _ _ a.2, if_neg]
      exact fun hm => not_lt_of_ge hd hm.2
    exact hle hx
  have right_vanish (d : D) (hd : d < o) {x : P} (hx : x ∈ B) : π x d = 1 := by
    have hle : B ≤ (ev d).ker := by
      apply iSup_le
      rintro a _ ⟨g, rfl⟩
      change ev d (j o a.1 g) = 1
      rw [evalJ _ _ _ _ a.2, if_neg]
      exact fun hm => not_le_of_gt hd hm.1
    exact hle hx
  have hcomm : A ≤ Subgroup.centralizer (B : Set P) := by
    apply iSup_le
    intro a
    rw [Subgroup.le_centralizer_iff]
    apply iSup_le
    intro b
    rintro _ ⟨k, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨g, rfl⟩
    exact hdisj _ _ _ _ a.2 b.2 (Set.disjoint_left.mpr
      (fun _ ha hb => (not_le_of_gt ha.2) hb.1)) g k
  have left_mem (a : D) (ha : a < o) (g : G) : j a o g ∈ A ⊔ B :=
    (le_sup_left : A ≤ A ⊔ B) ((le_iSup L ⟨a, ha⟩) ⟨g, rfl⟩)
  have right_mem (b : D) (hb : o < b) (g : G) : j o b g ∈ A ⊔ B :=
    (le_sup_right : B ≤ A ⊔ B) ((le_iSup R ⟨b, hb⟩) ⟨g, rfl⟩)
  have hAB : A ⊔ B = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    apply iSup_le
    intro hab
    rintro _ ⟨g, rfl⟩
    rcases lt_trichotomy b o with hbo | rfl | hob
    · have heq := hsplit a b o hab hbo g
      have hf : j a b g = j a o g * (j b o g)⁻¹ := by rw [heq, mul_inv_cancel_right]
      rw [hf]
      exact (A ⊔ B).mul_mem (left_mem a (hab.trans hbo) g) ((A ⊔ B).inv_mem (left_mem b hbo g))
    · exact left_mem a hab g
    · rcases lt_trichotomy a o with hao | rfl | hoa
      · rw [hsplit a o b hao hob]
        exact (A ⊔ B).mul_mem (left_mem a hao g) (right_mem b hob g)
      · exact right_mem b hab g
      · have heq := hsplit o a b hoa hab g
        have hf : j a b g = (j o a g)⁻¹ * j o b g := by rw [heq, inv_mul_cancel_left]
        rw [hf]
        exact (A ⊔ B).mul_mem ((A ⊔ B).inv_mem (right_mem a hoa g)) (right_mem b hob g)
  apply π.ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hπ : π x = 1 := hx
  have hxAB : x ∈ (↑(A ⊔ B) : Set P) := hAB.symm ▸ Subgroup.mem_top x
  rw [Subgroup.coe_mul_of_left_le_normalizer_right A B
    (hcomm.trans (Subgroup.centralizer_le_normalizer _))] at hxAB
  obtain ⟨l, hl, r, hr, rfl⟩ := hxAB
  have hprod (d : D) : π l d * π r d = 1 := by
    have h := congrFun hπ d
    simpa only [map_mul, Pi.mul_apply, Pi.one_apply] using h
  have hl1 : π l = 1 := by
    funext d
    by_cases hd : d < o
    · simpa [right_vanish d hd hr] using hprod d
    · exact left_vanish d (le_of_not_gt hd) hl
  have hr1 : π r = 1 := by
    funext d
    simpa [hl1] using hprod d
  change l * r = 1
  rw [left_ker l hl hl1, right_ker r hr hr1, mul_one]

end OMA.Worker10Mo141190.PresentationCore

open Set
open scoped Pointwise

namespace OMA.Worker10Mo141190.PresentationCore

open IntervalGroups

variable {D G Q P : Type*} [LinearOrder D] [Group G] [Group Q] [Group P]

/-- The relative interval relations imply injectivity of the evaluation map
for an extension by the acting group. -/
theorem extension_injective_of_interval_relations
    (ρ : Q →* (D ≃o D)) (π : P →* intervalExtension (G := G) ρ)
    (j : D → D → G →* P) (v : Q →* P) (o : D)
    (hj : ∀ a b g, a < b → π (j a b g) = includedLabel ρ a b g)
    (hv : ∀ q, π (v q) = SemidirectProduct.inr q)
    (htransport : ∀ q a b g, a < b →
      v q * j a b g * (v q)⁻¹ = j (ρ q a) (ρ q b) g)
    (hsplit : ∀ a b c, a < b → b < c → ∀ g, j a c g = j a b g * j b c g)
    (hnest : ∀ a b c d, a ≤ c → c < d → d ≤ b → ∀ g k,
      j a b g * j c d k * (j a b g)⁻¹ = j c d (g * k * g⁻¹))
    (hdisj : ∀ a b c d, a < b → c < d → Disjoint (Ico a b) (Ico c d) →
      ∀ g k, Commute (j a b g) (j c d k))
    (hgen : (⨆ (a : D) (b : D) (_ : a < b), (j a b).range) ⊔ v.range = ⊤) :
    Function.Injective π := by
  let B := ⨆ (a : D) (b : D) (_ : a < b), (j a b).range
  have hmem (a b : D) (h : a < b) (g : G) : j a b g ∈ B := by
    have hle : (j a b).range ≤ B :=
      le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le h le_rfl))
    exact hle ⟨g, rfl⟩
  have hright : B ≤ (SemidirectProduct.rightHom.comp π).ker := by
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    apply iSup_le
    intro hab
    rintro _ ⟨g, rfl⟩
    change (π (j a b g)).right = 1
    rw [hj a b g hab]
    rfl
  have heval (b : B) : (π b.1).right = 1 := hright b.2
  let πB : B →* (D → G) :=
    { toFun := fun b => (π b.1).left.1
      map_one' := by simp
      map_mul' := by
        intro b c
        change (π (b.1 * c.1)).left.1 = (π b.1).left.1 * (π c.1).left.1
        rw [map_mul, SemidirectProduct.mul_left, heval b, map_one, MulAut.one_apply]
        rfl }
  classical
  let jB (a b : D) : G →* B :=
    if hab : a < b then (j a b).codRestrict B (hmem a b hab) else 1
  have hB (a b : D) (hab : a < b) (g : G) : (jB a b g).1 = j a b g := by
    simp [jB, hab]
  have hBtop : (⨆ (a : D) (b : D) (_ : a < b), (jB a b).range) = ⊤ := by
    let T := ⨆ (a : D) (b : D) (_ : a < b), (jB a b).range
    have hTmap : T.map B.subtype = B := by
      simp only [T, Subgroup.map_iSup, MonoidHom.map_range]
      refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun h => ?_
      apply congrArg MonoidHom.range
      ext g
      exact hB a b h g
    apply top_unique
    intro b _
    obtain ⟨b', hb', heq⟩ := (show b.1 ∈ T.map B.subtype by rw [hTmap]; exact b.2)
    exact Subtype.ext heq ▸ hb'
  have hi : Function.Injective πB := by
    apply injective_of_interval_relations πB jB o _ _ _ _ hBtop
    · intro a b g hab
      change (π (jB a b g).1).left.1 = intervalLabel a b g
      rw [hB a b hab, hj a b g hab]
      rfl
    · intro a b c hab hbc g
      apply Subtype.ext
      change (jB a c g).1 = (jB a b g).1 * (jB b c g).1
      simpa only [hB a c (hab.trans hbc), hB a b hab, hB b c hbc] using hsplit a b c hab hbc g
    · intro a b c d hac hcd hdb g k
      have hab := (hac.trans_lt hcd).trans_le hdb
      apply Subtype.ext
      change (jB a b g).1 * (jB c d k).1 * ((jB a b g).1)⁻¹ =
        (jB c d (g * k * g⁻¹)).1
      simpa only [hB a b hab, hB c d hcd] using hnest a b c d hac hcd hdb g k
    · intro a b c d hab hcd h g k
      apply Subtype.ext
      change (jB a b g).1 * (jB c d k).1 = (jB c d k).1 * (jB a b g).1
      simpa only [hB a b hab, hB c d hcd] using (hdisj a b c d hab hcd h g k).eq
  have transport (q : Q) : B ≤ B.comap (MulAut.conj (v q)).toMonoidHom := by
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    apply iSup_le
    intro hab
    rintro _ ⟨g, rfl⟩
    change v q * j a b g * (v q)⁻¹ ∈ B
    rw [htransport q a b g hab]
    exact hmem _ _ ((ρ q).strictMono hab) g
  have hnorm : v.range ≤ Subgroup.normalizer (B : Set P) := by
    rintro _ ⟨q, rfl⟩
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    refine ⟨fun hx => transport q (show x ∈ B from hx), fun hx => ?_⟩
    have h := transport q⁻¹ hx
    change v q⁻¹ * (v q * x * (v q)⁻¹) * (v q⁻¹)⁻¹ ∈ B at h
    simpa [mul_assoc] using h
  apply π.ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hx' : x ∈ (↑(B ⊔ v.range) : Set P) := hgen.symm ▸ Subgroup.mem_top x
  rw [Subgroup.coe_mul_of_right_le_normalizer_left B v.range hnorm] at hx'
  obtain ⟨b, hb, _, ⟨q, rfl⟩, rfl⟩ := hx'
  have hπ : π (b * v q) = 1 := hx
  have hq : q = 1 := by
    have h := congrArg SemidirectProduct.right hπ
    simpa [hv, heval ⟨b, hb⟩] using h
  subst q
  simp only [map_one, mul_one] at hπ ⊢
  have hb1 : πB ⟨b, hb⟩ = πB 1 := by
    change (π b).left.1 = (π 1).left.1
    rw [hπ, map_one]
  exact congrArg Subtype.val (hi hb1)

end OMA.Worker10Mo141190.PresentationCore

open Set
open scoped Pointwise commutatorElement

namespace OMA.Worker10Mo141190.PresentationCore

open IntervalGroups

variable {D G Q P : Type*} [LinearOrder D] [Group G] [Group Q] [Group P]

/-- The stabilizer of both endpoints of the reference interval. -/
def endpointStabilizer (ρ : Q →* (D ≃o D)) (a b : D) : Subgroup Q where
  carrier := {q | ρ q a = a ∧ ρ q b = b}
  one_mem' := by simp
  mul_mem' := by
    rintro p q ⟨hpa, hpb⟩ ⟨hqa, hqb⟩
    change ρ (p * q) a = a ∧ ρ (p * q) b = b
    rw [map_mul]
    change ρ p (ρ q a) = a ∧ ρ p (ρ q b) = b
    rw [hqa, hqb, hpa, hpb]
    exact ⟨rfl, rfl⟩
  inv_mem' := by
    rintro q ⟨hqa, hqb⟩
    change ρ q⁻¹ a = a ∧ ρ q⁻¹ b = b
    rw [map_inv]
    exact ⟨(ρ q).symm_apply_eq.mpr hqa.symm, (ρ q).symm_apply_eq.mpr hqb.symm⟩

private theorem commute_of_generators
    (v : G →* P) {S : Set G} (hS : Subgroup.closure S = ⊤) (x : P)
    (h : ∀ g ∈ S, Commute (v g) x) (g : G) : Commute (v g) x := by
  have hle : Subgroup.closure S ≤ (Subgroup.centralizer ({x} : Set P)).comap v := by
    rw [Subgroup.closure_le]
    intro a ha
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h a ha)
  rw [hS] at hle
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle (Subgroup.mem_top g))

private theorem nested_of_split_disjoint (j : D → D → G →* P)
    (hzero : ∀ a, j a a = 1)
    (hsplit : ∀ a b c, a < b → b < c → ∀ g, j a c g = j a b g * j b c g)
    (hdisj : ∀ a b c d, a < b → c < d → Disjoint (Ico a b) (Ico c d) →
      ∀ g k, Commute (j a b g) (j c d k))
    (a b c d : D) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (g k : G) :
    j a b g * j c d k * (j a b g)⁻¹ = j c d (g * k * g⁻¹) := by
  have split_le (u v w : D) (h₁ : u ≤ v) (h₂ : v ≤ w) :
      j u w g = j u v g * j v w g := by
    rcases h₁.lt_or_eq with h₁ | rfl <;> rcases h₂.lt_or_eq with h₂ | rfl
    · exact hsplit u v w h₁ h₂ g
    · simp [hzero]
    · simp [hzero]
    · simp [hzero]
  have comm_left (z : G) : Commute (j a c g) (j c d z) := by
    rcases hac.lt_or_eq with h | rfl
    · exact hdisj a c c d h hcd (Set.disjoint_left.mpr (fun _ h₁ h₂ => not_le_of_gt h₁.2 h₂.1)) g z
    · simp [hzero]
  have comm_right : Commute (j d b g) (j c d k) := by
    rcases hdb.lt_or_eq with h | rfl
    · exact (hdisj c d d b hcd h (Set.disjoint_left.mpr
        (fun _ h₁ h₂ => not_le_of_gt h₁.2 h₂.1)) k g).symm
    · simp [hzero]
  rw [split_le a c b hac (hcd.le.trans hdb), split_le c d b hcd.le hdb]
  calc
    _ = j a c g * (j c d g * (j d b g * j c d k * (j d b g)⁻¹) *
        (j c d g)⁻¹) * (j a c g)⁻¹ := by group
    _ = j a c g * j c d (g * k * g⁻¹) * (j a c g)⁻¹ := by
      rw [comm_right.eq, mul_inv_cancel_right, map_mul, map_mul, map_inv]
    _ = j c d (g * k * g⁻¹) := by
      rw [(comm_left _).eq, mul_inv_cancel_right]

private theorem strictMono_triple {a b c : D} (hab : a < b) (hbc : b < c) :
    StrictMono (![a, b, c] : Fin 3 → D) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact hab
  · exact hbc

private theorem strictMono_quadruple {a b c d : D} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    StrictMono (![a, b, c, d] : Fin 4 → D) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact hab
  · exact hbc
  · exact hcd

/-- The finite presentation uses the generators of the two groups, finitely
many stabilizer commutators, one split, and the two disjoint-pair orbits. -/
theorem intervalExtension_finitelyPresented
    (ρ : Q →* (D ≃o D)) [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented Q]
    (a₀ b₀ : D) (h₀ : a₀ < b₀)
    (t : Fin 4 → D) (ht : StrictMono t)
    (hpair : ∀ a b c d : D, a < b → c < d → ∃ q : Q, ρ q a = c ∧ ρ q b = d)
    (htuple : ∀ {n : ℕ} (a b : Fin n → D), StrictMono a → StrictMono b →
      ∃ q : Q, ∀ i, ρ q (a i) = b i)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (T : Finset (endpointStabilizer ρ a₀ b₀))
    (hT : Subgroup.closure (T : Set (endpointStabilizer ρ a₀ b₀)) = ⊤) :
    Group.IsFinitelyPresented (intervalExtension (G := G) ρ) := by
  classical
  let P := Monoid.Coprod G Q
  let u₀ : G →* P := Monoid.Coprod.inl
  let v₀ : Q →* P := Monoid.Coprod.inr
  let e : P →* intervalExtension (G := G) ρ :=
    Monoid.Coprod.lift (includedLabel ρ a₀ b₀) SemidirectProduct.inr
  have hmoves (a b : D) (hab : a < b) : ∃ q : Q, ρ q a₀ = a ∧ ρ q b₀ = b :=
    hpair a₀ b₀ a b h₀ hab
  choose mover hma hmb using hmoves
  let J (a b : D) : G →* P :=
    if h : a < b then (MulAut.conj (v₀ (mover a b h))).toMonoidHom.comp u₀ else 1
  have hJsrc (a b : D) (hab : a < b) (g : G) :
      J a b g = v₀ (mover a b hab) * u₀ g * (v₀ (mover a b hab))⁻¹ := by
    simp [J, hab, MulAut.conj_apply]
  have transportE (q : Q) (a b : D) (g : G) :
      SemidirectProduct.inr q * includedLabel ρ a b g * (SemidirectProduct.inr q)⁻¹ =
        includedLabel ρ (ρ q a) (ρ q b) g := by
    change SemidirectProduct.inr q * SemidirectProduct.inl (label a b g) *
      (SemidirectProduct.inr q)⁻¹ = SemidirectProduct.inl (label (ρ q a) (ρ q b) g)
    rw [← map_inv, ← SemidirectProduct.inl_aut, action_label]
  have eJ (a b : D) (hab : a < b) (g : G) : e (J a b g) = includedLabel ρ a b g := by
    rw [hJsrc a b hab, map_mul, map_mul, map_inv]
    change SemidirectProduct.inr (mover a b hab) * includedLabel ρ a₀ b₀ g *
      (SemidirectProduct.inr (mover a b hab))⁻¹ = _
    rw [transportE, hma a b hab, hmb a b hab]
  have t01 : t 0 < t 1 := ht (by decide)
  have t12 : t 1 < t 2 := ht (by decide)
  have t23 : t 2 < t 3 := ht (by decide)
  let stab (x : endpointStabilizer ρ a₀ b₀ × G) : P := ⁅v₀ x.1.1, u₀ x.2⁆
  let split (g : G) : P := J (t 0) (t 2) g * (J (t 0) (t 1) g * J (t 1) (t 2) g)⁻¹
  let adj (p : G × G) : P := ⁅J (t 0) (t 1) p.1, J (t 1) (t 2) p.2⁆
  let sep (p : G × G) : P := ⁅J (t 0) (t 1) p.1, J (t 2) (t 3) p.2⁆
  let rel : Set P := stab '' ((T : Set _) ×ˢ (S : Set _)) ∪ split '' (S : Set _) ∪
    adj '' ((S : Set _) ×ˢ (S : Set _)) ∪ sep '' ((S : Set _) ×ˢ (S : Set _))
  have hrel : rel.Finite :=
    ((((T.finite_toSet.prod S.finite_toSet).image _).union (S.finite_toSet.image _)).union
      ((S.finite_toSet.prod S.finite_toSet).image _)).union ((S.finite_toSet.prod S.finite_toSet).image _)
  have hEdisj (a b c d : D) (h : b ≤ c) (g k : G) :
      Commute (includedLabel ρ a b g) (includedLabel ρ c d k) :=
    (label_disjoint_commute (Set.disjoint_left.mpr (fun _ ha hc => not_le_of_gt ha.2
      (h.trans hc.1))) g k).map SemidirectProduct.inl
  have hrelker : rel ⊆ e.ker := by
    rintro _ (((⟨⟨q, g⟩, -, rfl⟩ | ⟨g, -, rfl⟩) | ⟨⟨g, k⟩, -, rfl⟩) | ⟨⟨g, k⟩, -, rfl⟩)
    · change e ⁅v₀ q.1, u₀ g⁆ = 1
      rw [map_commutatorElement, commutatorElement_def]
      change SemidirectProduct.inr q.1 * includedLabel ρ a₀ b₀ g *
        (SemidirectProduct.inr q.1)⁻¹ * (includedLabel ρ a₀ b₀ g)⁻¹ = 1
      rw [transportE, q.2.1, q.2.2, mul_inv_cancel]
    · change e (J (t 0) (t 2) g * (J (t 0) (t 1) g * J (t 1) (t 2) g)⁻¹) = 1
      rw [map_mul, map_inv, map_mul, eJ _ _ (t01.trans t12), eJ _ _ t01, eJ _ _ t12]
      change SemidirectProduct.inl (label (t 0) (t 2) g) *
        (SemidirectProduct.inl (label (t 0) (t 1) g) * SemidirectProduct.inl (label (t 1) (t 2) g))⁻¹ = 1
      rw [label_split t01.le t12.le, map_mul, mul_inv_cancel]
    · change e ⁅J (t 0) (t 1) g, J (t 1) (t 2) k⁆ = 1
      rw [map_commutatorElement, eJ _ _ t01, eJ _ _ t12]
      exact (hEdisj _ _ _ _ le_rfl _ _).commutator_eq
    · change e ⁅J (t 0) (t 1) g, J (t 2) (t 3) k⁆ = 1
      rw [map_commutatorElement, eJ _ _ t01, eJ _ _ t23]
      exact (hEdisj _ _ _ _ t12.le _ _).commutator_eq
  let M := Subgroup.normalClosure rel
  let η := QuotientGroup.mk' M
  let γ := QuotientGroup.lift M e (Subgroup.normalClosure_le_normal hrelker)
  let u := η.comp u₀
  let v := η.comp v₀
  let j (a b : D) := η.comp (J a b)
  have hj (a b : D) (g : G) (hab : a < b) : γ (j a b g) = includedLabel ρ a b g := eJ a b hab g
  have hv (q : Q) : γ (v q) = SemidirectProduct.inr q := rfl
  have kill (w : P) (hw : w ∈ rel) : η w = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hw)
  have stabGen (q : endpointStabilizer ρ a₀ b₀) (hq : q ∈ T) (g : G) (hg : g ∈ S) :
      Commute (v q.1) (u g) := by
    apply commutatorElement_eq_one_iff_commute.mp
    change ⁅η (v₀ q.1), η (u₀ g)⁆ = 1
    rw [← map_commutatorElement]
    exact kill _ (Or.inl (Or.inl (Or.inl ⟨(q, g), ⟨hq, hg⟩, rfl⟩)))
  have stabAll (q : endpointStabilizer ρ a₀ b₀) (g : G) : Commute (v q.1) (u g) :=
    commute_of_generators (v.comp (endpointStabilizer ρ a₀ b₀).subtype) hT (u g)
      (fun q hq => (commute_of_generators u hS (v q.1)
        (fun z hz => (stabGen q hq z hz).symm) g).symm) q
  have transportRep (q : Q) (a b : D) (hab : a < b)
      (ha : ρ q a₀ = a) (hb : ρ q b₀ = b) (g : G) :
      j a b g = v q * u g * (v q)⁻¹ := by
    let m := mover a b hab
    let r := m⁻¹ * q
    have hr : r ∈ endpointStabilizer ρ a₀ b₀ := by
      change ρ (m⁻¹ * q) a₀ = a₀ ∧ ρ (m⁻¹ * q) b₀ = b₀
      rw [map_mul, map_inv]
      change (ρ m).symm (ρ q a₀) = a₀ ∧ (ρ m).symm (ρ q b₀) = b₀
      exact ⟨(ρ m).symm_apply_eq.mpr (ha.trans (hma a b hab).symm),
        (ρ m).symm_apply_eq.mpr (hb.trans (hmb a b hab).symm)⟩
    have hm : m * r = q := mul_inv_cancel_left m q
    have hc := stabAll ⟨r, hr⟩ g
    have hc' : v r * u g * (v r)⁻¹ = u g := by rw [hc.eq, mul_inv_cancel_right]
    change η (J a b g) = _
    rw [hJsrc a b hab, map_mul, map_mul, map_inv]
    change v m * u g * (v m)⁻¹ = v q * u g * (v q)⁻¹
    rw [← hm, map_mul, mul_inv_rev]
    calc
      _ = v m * (v r * u g * (v r)⁻¹) * (v m)⁻¹ := by rw [hc']
      _ = _ := by group
  have htransport (q : Q) (a b : D) (g : G) (hab : a < b) :
      v q * j a b g * (v q)⁻¹ = j (ρ q a) (ρ q b) g := by
    let m := mover a b hab
    have ha : ρ (q * m) a₀ = ρ q a := by
      rw [map_mul]
      change ρ q (ρ m a₀) = ρ q a
      rw [hma a b hab]
    have hb : ρ (q * m) b₀ = ρ q b := by
      rw [map_mul]
      change ρ q (ρ m b₀) = ρ q b
      rw [hmb a b hab]
    rw [transportRep (q * m) _ _ ((ρ q).strictMono hab) ha hb,
      transportRep m a b hab (hma a b hab) (hmb a b hab), map_mul, mul_inv_rev]
    group
  have disjTemplate (g k : G) (hg : g ∈ S) (hk : k ∈ S) :
      Commute (j (t 0) (t 1) g) (j (t 1) (t 2) k) ∧
      Commute (j (t 0) (t 1) g) (j (t 2) (t 3) k) := by
    constructor <;> apply commutatorElement_eq_one_iff_commute.mp
    · change ⁅η (J (t 0) (t 1) g), η (J (t 1) (t 2) k)⁆ = 1
      rw [← map_commutatorElement]
      exact kill _ (Or.inl (Or.inr ⟨(g, k), ⟨hg, hk⟩, rfl⟩))
    · change ⁅η (J (t 0) (t 1) g), η (J (t 2) (t 3) k)⁆ = 1
      rw [← map_commutatorElement]
      exact kill _ (Or.inr ⟨(g, k), ⟨hg, hk⟩, rfl⟩)
  have trip (a b c : D) (hab : a < b) (hbc : b < c) :
      ∃ q : Q, ρ q (t 0) = a ∧ ρ q (t 1) = b ∧ ρ q (t 2) = c := by
    obtain ⟨q, hq⟩ := htuple ![t 0, t 1, t 2]
      ![a, b, c] (strictMono_triple t01 t12) (strictMono_triple hab hbc)
    exact ⟨q, hq 0, hq 1, hq 2⟩
  have quad (a b c d : D) (hab : a < b) (hbc : b < c) (hcd : c < d) :
      ∃ q : Q, ρ q (t 0) = a ∧ ρ q (t 1) = b ∧ ρ q (t 2) = c ∧ ρ q (t 3) = d := by
    obtain ⟨q, hq⟩ := htuple t ![a, b, c, d] ht (strictMono_quadruple hab hbc hcd)
    exact ⟨q, hq 0, hq 1, hq 2, hq 3⟩
  have disjGen (a b c d : D) (hab : a < b) (hcd : c < d) (hbc : b ≤ c)
      (g k : G) (hg : g ∈ S) (hk : k ∈ S) : Commute (j a b g) (j c d k) := by
    rcases hbc.lt_or_eq with hbc | rfl
    · obtain ⟨q, ha, hb, hc, hd⟩ := quad a b c d hab hbc hcd
      have h := ((disjTemplate g k hg hk).2).map (MulAut.conj (v q)).toMonoidHom
      change Commute (v q * j (t 0) (t 1) g * (v q)⁻¹) (v q * j (t 2) (t 3) k * (v q)⁻¹) at h
      simpa only [htransport q _ _ _ t01, htransport q _ _ _ t23, ha, hb, hc, hd] using h
    · obtain ⟨q, ha, hb, hd⟩ := trip a b d hab hcd
      have h := ((disjTemplate g k hg hk).1).map (MulAut.conj (v q)).toMonoidHom
      change Commute (v q * j (t 0) (t 1) g * (v q)⁻¹) (v q * j (t 1) (t 2) k * (v q)⁻¹) at h
      simpa only [htransport q _ _ _ t01, htransport q _ _ _ t12, ha, hb, hd] using h
  have disjOrdered (a b c d : D) (hab : a < b) (hcd : c < d) (hbc : b ≤ c) (g k : G) :
      Commute (j a b g) (j c d k) :=
    commute_of_generators (j a b) hS (j c d k)
      (fun g hg => (commute_of_generators (j c d) hS (j a b g)
        (fun k hk => (disjGen a b c d hab hcd hbc g k hg hk).symm) k).symm) g
  have hdisj (a b c d : D) (hab : a < b) (hcd : c < d)
      (h : Disjoint (Ico a b) (Ico c d)) (g k : G) : Commute (j a b g) (j c d k) := by
    rcases le_total a c with hac | hca
    · exact disjOrdered a b c d hab hcd
        (le_of_not_gt fun hcb => Set.disjoint_left.mp h ⟨hac, hcb⟩ ⟨le_rfl, hcd⟩) g k
    · exact (disjOrdered c d a b hcd hab
        (le_of_not_gt fun had => Set.disjoint_left.mp h ⟨le_rfl, hab⟩ ⟨hca, had⟩) k g).symm
  have splitGen (a b c : D) (hab : a < b) (hbc : b < c) (g : G) (hg : g ∈ S) :
      j a c g = j a b g * j b c g := by
    have ht' : j (t 0) (t 2) g = j (t 0) (t 1) g * j (t 1) (t 2) g := by
      apply mul_inv_eq_one.mp
      change η (J (t 0) (t 2) g) * (η (J (t 0) (t 1) g) * η (J (t 1) (t 2) g))⁻¹ = 1
      rw [← map_mul, ← map_inv, ← map_mul]
      exact kill (split g) (Or.inl (Or.inl (Or.inr ⟨g, hg, rfl⟩)))
    obtain ⟨q, ha, hb, hc⟩ := trip a b c hab hbc
    have hh := congrArg (fun x => v q * x * (v q)⁻¹) ht'
    have hmul : v q * (j (t 0) (t 1) g * j (t 1) (t 2) g) * (v q)⁻¹ =
        (v q * j (t 0) (t 1) g * (v q)⁻¹) * (v q * j (t 1) (t 2) g * (v q)⁻¹) := by group
    rw [hmul, htransport q _ _ _ (t01.trans t12), htransport q _ _ _ t01,
      htransport q _ _ _ t12, ha, hb, hc] at hh
    exact hh
  have hsplit (a b c : D) (hab : a < b) (hbc : b < c) (g : G) :
      j a c g = j a b g * j b c g := by
    let m : G →* P ⧸ M :=
      { toFun := fun g => j a b g * j b c g
        map_one' := by simp
        map_mul' := fun g k => by
          rw [map_mul, map_mul]
          have hc := (disjOrdered a b b c hab hbc le_rfl k g).eq
          calc
            _ = j a b g * (j a b k * j b c g) * j b c k := by group
            _ = _ := by rw [hc]; group }
    have h : j a c = m :=
      MonoidHom.eq_of_eqOn_dense hS (fun g hg => splitGen a b c hab hbc g hg)
    exact DFunLike.congr_fun h g
  have hzero (a : D) : j a a = 1 := by
    ext g
    simp [j, J]
  have hgen : (⨆ (a : D) (b : D) (_ : a < b), (j a b).range) ⊔ v.range = ⊤ := by
    apply top_unique
    have hη := Monoid.Coprod.range_eq η
    rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective M)] at hη
    rw [hη]
    apply sup_le_sup_right
    rintro _ ⟨g, rfl⟩
    have h := transportRep 1 a₀ b₀ h₀ (by simp) (by simp) g
    simp only [map_one, one_mul, inv_one, mul_one] at h
    change u g ∈ _
    rw [← h]
    have hle : (j a₀ b₀).range ≤ ⨆ (a : D) (b : D) (_ : a < b), (j a b).range :=
      le_iSup_of_le a₀ (le_iSup_of_le b₀ (le_iSup_of_le h₀ le_rfl))
    exact hle ⟨g, rfl⟩
  have γinj := extension_injective_of_interval_relations ρ γ j v a₀ hj hv htransport hsplit
    (nested_of_split_disjoint j hzero hsplit hdisj) hdisj hgen
  have γsurj : Function.Surjective γ := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    intro x _
    have hr : SemidirectProduct.inr x.right ∈ γ.range := ⟨v x.right, hv _⟩
    have hl (f : intervalBase D G) : SemidirectProduct.inl f ∈ γ.range := by
      obtain ⟨f, hf⟩ := f
      apply Subgroup.closure_induction (p := fun w hw =>
        SemidirectProduct.inl (φ := intervalAction ρ) ⟨w, hw⟩ ∈ γ.range) _ _ _ _ hf
      · rintro _ ⟨a, b, g, rfl⟩
        by_cases hab : a < b
        · exact ⟨j a b g, hj a b g hab⟩
        · have h : label a b g = 1 := by
            apply Subtype.ext
            funext y
            rw [label_apply, if_neg (fun hy => hab (hy.1.trans_lt hy.2))]
            rfl
          change SemidirectProduct.inl (label a b g) ∈ γ.range
          rw [h, map_one]
          exact γ.range.one_mem
      · change SemidirectProduct.inl (1 : intervalBase D G) ∈ γ.range
        rw [map_one]
        exact γ.range.one_mem
      · intro f g hf hg hf' hg'
        change SemidirectProduct.inl ((⟨f, hf⟩ : intervalBase D G) * ⟨g, hg⟩) ∈ γ.range
        rw [map_mul]
        exact γ.range.mul_mem hf' hg'
      · intro f hf hf'
        change SemidirectProduct.inl ((⟨f, hf⟩ : intervalBase D G)⁻¹) ∈ γ.range
        rw [map_inv]
        exact γ.range.inv_mem hf'
    exact SemidirectProduct.inl_left_mul_inr_right x ▸ γ.range.mul_mem (hl x.left) hr
  let : Group.IsFinitelyPresented (P ⧸ M) :=
    Group.IsFinitelyPresented.quotient M ⟨rel, hrel, rfl⟩
  exact Group.IsFinitelyPresented.equiv (MulEquiv.ofBijective γ ⟨γinj, γsurj⟩)

end OMA.Worker10Mo141190.PresentationCore

namespace OMA.Worker10Mo141190

namespace DyadicStabilizer

open Set
open CannonFloydParry
open CFPGeneration.CannonFloydParry hiding extend_one_apply extend_inv_apply extend_mul_apply

private def Shape (f : ℝ ≃o ℝ) : Prop :=
  ∃ B : Finset ℝ, (∀ b ∈ B, IsDyadic b) ∧
    ∀ x y : ℝ, x < y → Ioo x y ∩ (B : Set ℝ) = ∅ →
      ∃ (n : ℤ) (c : ℝ), ∀ z ∈ Icc x y, f z = 2 ^ n * z + c

private noncomputable def affine (u : ℝ) (k : ℤ) : ℝ ≃o ℝ where
  toFun x := 2 ^ k * x + u
  invFun x := (x - u) / 2 ^ k
  left_inv x := by
    have h : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
  right_inv x := by
    have h : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring
  map_rel_iff' := by
    intro x y
    change (2 : ℝ)^k * x + u ≤ (2 : ℝ)^k * y + u ↔ x ≤ y
    rw [add_le_add_iff_right]
    exact mul_le_mul_iff_right₀ (show 0 < (2 : ℝ)^k by positivity)

private theorem affine_inv (u : ℝ) (k : ℤ) :
    (affine u k)⁻¹ = affine (-(2 : ℝ) ^ (-k) * u) (-k) := by
  ext x
  change (x - u) / (2 : ℝ) ^ k = (2 : ℝ) ^ (-k) * x + (-(2 : ℝ) ^ (-k) * u)
  rw [zpow_neg, div_eq_mul_inv]
  ring

private theorem affine_shape {f : ℝ ≃o ℝ} (hf : Shape f) (u : ℝ) (k : ℤ)
    (hu : IsDyadic u) : Shape (affine u k * f * (affine u k)⁻¹) := by
  classical
  obtain ⟨B, hB, hf⟩ := hf
  let A := affine u k
  refine ⟨B.image A, ?_, ?_⟩
  · intro b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    exact isDyadic_add (isDyadic_zpow_mul (hB z hz)) hu
  · intro x y hxy hgap
    have hgap' : Ioo (A.symm x) (A.symm y) ∩ (B : Set ℝ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      have ha : A b ∈ Ioo x y ∩ (B.image A : Set ℝ) := by
        refine ⟨⟨?_, ?_⟩, Finset.mem_image.mpr ⟨b, hb.2, rfl⟩⟩
        · simpa only [OrderIso.apply_symm_apply] using A.strictMono hb.1.1
        · simpa only [OrderIso.apply_symm_apply] using A.strictMono hb.1.2
      rw [hgap] at ha
      exact ha
    obtain ⟨n, c, hc⟩ := hf _ _ (A.symm.strictMono hxy) hgap'
    refine ⟨n, (2 : ℝ)^k * c + u - 2 ^ n * u, ?_⟩
    intro z hz
    have h := hc (A.symm z) ⟨A.symm.monotone hz.1, A.symm.monotone hz.2⟩
    change A (f (A.symm z)) = _
    rw [h]
    change (2 : ℝ)^k * (2 ^ n * ((z - u) / 2 ^ k) + c) + u = _
    have hp : (2 : ℝ)^k ≠ 0 := by positivity
    field_simp
    ring

private theorem shape_extend (f : F) : Shape (extend f.1) :=
  ((isThompsonLine_extend_iff f.1).mpr (mem_F_iff_isThompson'.mp f.2)).2.2

private def restrictFixed (f : ℝ ≃o ℝ) (h₀ : f 0 = 0) (h₁ : f 1 = 1) : UI ≃o UI where
  toFun x := ⟨f x, by simpa only [h₀] using f.monotone x.2.1,
    by simpa only [h₁] using f.monotone x.2.2⟩
  invFun x := ⟨f.symm x,
    by
      have h : f.symm 0 = 0 := f.symm_apply_eq.mpr h₀.symm
      simpa only [h] using f.symm.monotone x.2.1,
    by
      have h : f.symm 1 = 1 := f.symm_apply_eq.mpr h₁.symm
      simpa only [h] using f.symm.monotone x.2.2⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv x := Subtype.ext (f.apply_symm_apply x)
  map_rel_iff' := fun {x y} => f.le_iff_le

private theorem restrictFixed_mem_F {f : ℝ ≃o ℝ} (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    (hf : Shape f) : restrictFixed f h₀ h₁ ∈ F := by
  obtain ⟨B, hB, hf⟩ := hf
  apply mem_F_of_isThompson
  refine ⟨B, hB, ?_⟩
  intro x y hxy hgap
  obtain ⟨n, c, hc⟩ := hf _ _ hxy hgap
  exact ⟨n, c, fun z hz => hc z hz⟩

private theorem scaled_fixed (u : ℝ) (k : ℤ) (f : F) (x : ℝ)
    (hx : x ≤ u ∨ u + 2 ^ k ≤ x) : (affine u k * extend f.1 * (affine u k)⁻¹) x = x := by
  let A := affine u k
  change A (extend f.1 (A.symm x)) = x
  have hA0 : A 0 = u := by change (2 : ℝ)^k * 0 + u = u; ring
  have hA1 : A 1 = u + 2 ^ k := by change (2 : ℝ)^k * 1 + u = _; ring
  rcases hx with hx | hx
  · have h : A.symm x ≤ 0 := A.symm_apply_le.mpr (hA0.symm ▸ hx)
    rw [extend_eq_self_of_le_zero f.1 h, OrderIso.apply_symm_apply]
  · have h : 1 ≤ A.symm x := A.le_symm_apply.mpr (hA1.symm ▸ hx)
    rw [extend_eq_self_of_one_le f.1 h, OrderIso.apply_symm_apply]

noncomputable def scaled (u : ℝ) (k : ℤ) (h₀ : 0 ≤ u) (h₁ : u + 2 ^ k ≤ 1)
    (hu : IsDyadic u) : F →* F := by
  let A := affine u k
  let L (f : F) := A * extend f.1 * A⁻¹
  have hlo (f) (y : ℝ) (hy : y ≤ 0) := scaled_fixed u k f y (Or.inl (hy.trans h₀))
  have hhi (f) (y : ℝ) (hy : 1 ≤ y) := scaled_fixed u k f y (Or.inr (h₁.trans hy))
  let fn (f : F) : F :=
    ⟨CannonFloydParry.restrict (L f) (hlo f) (hhi f), mem_F_of_isThompson
      (CFPIntervalMaps.CFPLib.isThompson_restrict (hlo f) (hhi f)
        (affine_shape (shape_extend f) u k hu))⟩
  have hfn (f : F) : extend (fn f).1 = L f := extend_restrict (L f) (hlo f) (hhi f)
  have hext : Function.Injective (fun f : F => extend f.1) := by
    intro f g h
    apply Subtype.ext
    ext x
    simpa only [extend_coe] using DFunLike.congr_fun h (x : ℝ)
  refine { toFun := fn, map_one' := ?_, map_mul' := ?_ }
  · apply hext
    change extend (fn 1).1 = extend (1 : UI ≃o UI)
    rw [hfn]
    change A * extend (1 : UI ≃o UI) * A⁻¹ = _
    rw [show extend (1 : UI ≃o UI) = 1 from OrderIso.ext (funext extend_one_apply), mul_one, mul_inv_cancel]
  · intro f g
    apply hext
    change extend (fn (f * g)).1 = extend ((fn f).1 * (fn g).1)
    change extend (fn (f * g)).1 = extendHom ((fn f).1 * (fn g).1)
    rw [hfn, map_mul]
    change L (f * g) = extend (fn f).1 * extend (fn g).1
    rw [hfn, hfn]
    change A * (extendHom (f.1 * g.1)) * A⁻¹ = _
    rw [map_mul]
    change A * (extend f.1 * extend g.1) * A⁻¹ = L f * L g
    unfold L
    group

private theorem scaled_eval (u : ℝ) (k : ℤ) (h₀ : 0 ≤ u) (h₁ : u + 2 ^ k ≤ 1)
    (hu : IsDyadic u) (f : F) :
    extend (scaled u k h₀ h₁ hu f).1 = affine u k * extend f.1 * (affine u k)⁻¹ :=
  extend_restrict _
    (fun x hx => scaled_fixed u k f x (Or.inl (hx.trans h₀)))
    (fun x hx => scaled_fixed u k f x (Or.inr (h₁.trans hx)))

private theorem exists_scaled_matching (u : ℝ) (k : ℤ) (h₀ : 0 ≤ u) (h₁ : u + 2 ^ k ≤ 1)
    (hu : IsDyadic u) (f : F) (hf₀ : extend f.1 u = u)
    (hf₁ : extend f.1 (u + 2 ^ k) = u + 2 ^ k) :
    ∃ g : F, ∀ y ∈ Icc u (u + 2 ^ k),
      extend (scaled u k h₀ h₁ hu g).1 y = extend f.1 y := by
  let A := affine u k
  let L := A⁻¹ * extend f.1 * A
  have hA₀ : A 0 = u := by change (2 : ℝ)^k * 0 + u = u; ring
  have hA₁ : A 1 = u + 2 ^ k := by change (2 : ℝ)^k * 1 + u = _; ring
  have hL₀ : L 0 = 0 := by
    change A.symm (extend f.1 (A 0)) = 0
    rw [hA₀, hf₀, ← hA₀, OrderIso.symm_apply_apply]
  have hL₁ : L 1 = 1 := by
    change A.symm (extend f.1 (A 1)) = 1
    rw [hA₁, hf₁, ← hA₁, OrderIso.symm_apply_apply]
  have hShape : Shape L := by
    change Shape (A⁻¹ * extend f.1 * A)
    nth_rw 2 [← inv_inv A]
    change Shape ((affine u k)⁻¹ * extend f.1 * ((affine u k)⁻¹)⁻¹)
    rw [affine_inv]
    apply affine_shape (shape_extend f)
    simpa only [neg_mul] using isDyadic_neg (isDyadic_zpow_mul hu (n := -k))
  let g : F := ⟨restrictFixed L hL₀ hL₁, restrictFixed_mem_F hL₀ hL₁ hShape⟩
  refine ⟨g, fun y hy => ?_⟩
  have hly : 0 ≤ A.symm y := A.le_symm_apply.mpr (hA₀.symm ▸ hy.1)
  have hry : A.symm y ≤ 1 := A.symm_apply_le.mpr (hA₁.symm ▸ hy.2)
  rw [scaled_eval]
  change A (extend g.1 (A.symm y)) = extend f.1 y
  rw [show A.symm y = ((⟨A.symm y, hly, hry⟩ : UI) : ℝ) from rfl, extend_coe]
  change A (A.symm (extend f.1 (A (A.symm y)))) = extend f.1 y
  rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

private theorem extend_scaled_outside {u : ℝ} {k : ℤ} {h₀ : 0 ≤ u} {h₁ : u + 2 ^ k ≤ 1}
    {hu : IsDyadic u} (f : F) (x : ℝ) (hx : x ≤ u ∨ u + 2 ^ k ≤ x) :
    extend (scaled u k h₀ h₁ hu f).1 x = x := by
  rw [scaled_eval]
  exact scaled_fixed u k f x hx

noncomputable abbrev aQuarter : DyadicAction.InteriorDyadic := ⟨1/4, ⟨1, 2, by norm_num⟩, by norm_num, by norm_num⟩
noncomputable abbrev aHalf : DyadicAction.InteriorDyadic := ⟨1/2, ⟨1, 1, by norm_num⟩, by norm_num, by norm_num⟩

open PresentationCore DyadicAction

noncomputable def stabScaling (i : Fin 3) : F →* endpointStabilizer action aQuarter aHalf := by
  let U : Fin 3 → ℝ := ![0, 1/4, 1/2]
  let K : Fin 3 → ℤ := ![-2, -2, -1]
  have h₀ (i) : 0 ≤ U i := by fin_cases i <;> norm_num [U]
  have h₁ (i) : U i + (2 : ℝ) ^ (K i) ≤ 1 := by fin_cases i <;> norm_num [U,K]
  have hu (i) : IsDyadic (U i) := by
    fin_cases i
    · change IsDyadic 0
      exact ⟨0, 0, by norm_num⟩
    · exact aQuarter.2.1
    · exact aHalf.2.1
  refine (scaled (U i) (K i) (h₀ i) (h₁ i) (hu i)).codRestrict _ (fun f => ?_)
  change action (scaled (U i) (K i) (h₀ i) (h₁ i) (hu i) f) aQuarter = aQuarter ∧
    action (scaled (U i) (K i) (h₀ i) (h₁ i) (hu i) f) aHalf = aHalf
  constructor
  · apply Subtype.ext
    rw [action_val]
    apply extend_scaled_outside
    fin_cases i <;> norm_num [U,K,aQuarter]
  · apply Subtype.ext
    rw [action_val]
    apply extend_scaled_outside
    fin_cases i <;> norm_num [U,K,aHalf]

theorem stabScaling_factor (f : endpointStabilizer action aQuarter aHalf) :
    ∃ f₀ f₁ f₂ : F, f = stabScaling 0 f₀ * stabScaling 1 f₁ * stabScaling 2 f₂ := by
  have hfa : extend f.1.1 (1/4) = 1/4 := by
    have h : action f.1 aQuarter = aQuarter := f.2.1
    have hv := congrArg Subtype.val h
    rwa [action_val] at hv
  have hfb : extend f.1.1 (1/2) = 1/2 := by
    have h : action f.1 aHalf = aHalf := f.2.2
    have hv := congrArg Subtype.val h
    rwa [action_val] at hv
  have hf0 : extend f.1.1 0 = 0 := extend_eq_self_of_le_zero _ le_rfl
  have hf1 : extend f.1.1 1 = 1 := extend_eq_self_of_one_le _ le_rfl
  have ha : (0 : ℝ) + 2 ^ (-2 : ℤ) = 1/4 := by norm_num
  have hb : (1/4 : ℝ) + 2 ^ (-2 : ℤ) = 1/2 := by norm_num
  have hc : (1/2 : ℝ) + 2 ^ (-1 : ℤ) = 1 := by norm_num
  obtain ⟨f₀, h₀⟩ := exists_scaled_matching 0 (-2) (by norm_num) (by norm_num)
    (by exact ⟨0, 0, by norm_num⟩) f.1 hf0 (by rw [ha]; exact hfa)
  obtain ⟨f₁, h₁⟩ := exists_scaled_matching (1/4) (-2) (by norm_num) (by norm_num)
    aQuarter.2.1 f.1 hfa (by rw [hb]; exact hfb)
  obtain ⟨f₂, h₂⟩ := exists_scaled_matching (1/2) (-1) (by norm_num) (by norm_num)
    aHalf.2.1 f.1 hfb (by rw [hc]; exact hf1)
  refine ⟨f₀, f₁, f₂, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply OrderIso.ext
  funext x
  apply Subtype.ext
  rw [← extend_coe, ← extend_coe]
  change extend f.1.1 x = extend (((stabScaling 0 f₀).1.1 * (stabScaling 1 f₁).1.1) *
    (stabScaling 2 f₂).1.1) x
  rw [extend_mul_apply, extend_mul_apply]
  let v₀ := extend (stabScaling 0 f₀).1.1
  let v₁ := extend (stabScaling 1 f₁).1.1
  let v₂ := extend (stabScaling 2 f₂).1.1
  have fixed₀ (y : ℝ) (hy : 1/4 ≤ y) : v₀ y = y :=
    extend_scaled_outside (u := 0) (k := -2) (h₀ := by norm_num) (h₁ := by norm_num)
      (hu := ⟨0, 0, by norm_num⟩) f₀ y (Or.inr (by rwa [ha]))
  have fixed₁ (y : ℝ) (hy : y ≤ 1/4 ∨ 1/2 ≤ y) : v₁ y = y :=
    extend_scaled_outside (u := 1/4) (k := -2) (h₀ := by norm_num) (h₁ := by norm_num)
      (hu := aQuarter.2.1) f₁ y (by rwa [hb])
  have fixed₂ (y : ℝ) (hy : y ≤ 1/2) : v₂ y = y :=
    extend_scaled_outside (u := 1/2) (k := -1) (h₀ := by norm_num) (h₁ := by norm_num)
      (hu := aHalf.2.1) f₂ y (Or.inl hy)
  change extend f.1.1 x = v₀ (v₁ (v₂ x))
  by_cases hx₀ : (x : ℝ) ≤ 1/4
  · rw [fixed₂ x (by linarith), fixed₁ x (Or.inl hx₀)]
    exact (h₀ x ⟨x.2.1, by rwa [ha]⟩).symm
  · by_cases hx₁ : (x : ℝ) ≤ 1/2
    · have hx : 1/4 ≤ (x : ℝ) := le_of_not_ge hx₀
      have hv : v₁ x = extend f.1.1 x := h₁ x ⟨hx, by rwa [hb]⟩
      have hfx : 1/4 ≤ extend f.1.1 x := by
        rw [← hfa]
        exact (extend f.1.1).monotone hx
      rw [fixed₂ x hx₁, hv, fixed₀ _ hfx]
    · have hx : 1/2 ≤ (x : ℝ) := le_of_not_ge hx₁
      have hv : v₂ x = extend f.1.1 x := h₂ x ⟨hx, by rw [hc]; exact x.2.2⟩
      have hfx : 1/2 ≤ extend f.1.1 x := by
        rw [← hfb]
        exact (extend f.1.1).monotone hx
      rw [hv, fixed₁ _ (Or.inr hfx), fixed₀ _ (by linarith)]

theorem stabScaling_finitelyGenerated (p q : F) (hgen : Subgroup.closure ({p, q} : Set F) = ⊤) :
    ∃ T : Finset (endpointStabilizer action aQuarter aHalf),
      Subgroup.closure (T : Set (endpointStabilizer action aQuarter aHalf)) = ⊤ := by
  classical
  let T : Finset (endpointStabilizer action aQuarter aHalf) :=
    Finset.univ.biUnion (fun i : Fin 3 => ({p, q} : Finset F).image (stabScaling i))
  refine ⟨T, top_unique ?_⟩
  let L := Subgroup.closure (T : Set (endpointStabilizer action aQuarter aHalf))
  have hmem (i : Fin 3) (f : F) : stabScaling i f ∈ L := by
    have hle : Subgroup.closure ({p, q} : Set F) ≤ L.comap (stabScaling i) := by
      rw [Subgroup.closure_le]
      intro a ha
      apply Subgroup.subset_closure
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, by simpa using ha, rfl⟩⟩
    rw [hgen] at hle
    exact hle (Subgroup.mem_top f)
  intro f _
  obtain ⟨f₀, f₁, f₂, rfl⟩ := stabScaling_factor f
  exact L.mul_mem (L.mul_mem (hmem 0 f₀) (hmem 1 f₁)) (hmem 2 f₂)

end DyadicStabilizer
end OMA.Worker10Mo141190

namespace OMA.Worker10Mo141190

open CannonFloydParry DyadicAction DyadicStabilizer IntervalGroups PresentationCore

theorem markedGroupsRankFourClopenAtRankThree : OMA.R_mo_141190_R1.H1 := by
  classical
  letI : Group.IsFinitelyPresented F := CannonFloydParry.S3.isFinitelyPresented_F'
  obtain ⟨p, q, hpq⟩ := thompson_two_generators
  obtain ⟨T, hT⟩ := stabScaling_finitelyGenerated p q hpq
  let S : Finset (FreeGroup (Fin 4)) := Finset.univ.image FreeGroup.of
  have hS : Subgroup.closure (S : Set (FreeGroup (Fin 4))) = ⊤ := by
    simpa only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      (FreeGroup.closure_range_of (Fin 4))
  let x : InteriorDyadic := ⟨1/8, ⟨1, 3, by norm_num⟩, by norm_num, by norm_num⟩
  let y : InteriorDyadic := ⟨3/4, ⟨3, 2, by norm_num⟩, by norm_num, by norm_num⟩
  let t : Fin 4 → InteriorDyadic := ![x, aQuarter, aHalf, y]
  have ht : StrictMono t := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · change (1/8 : ℝ) < 1/4; norm_num
    · change (1/4 : ℝ) < 1/2; norm_num
    · change (1/2 : ℝ) < 3/4; norm_num
  have h₀ : aQuarter < aHalf := by change (1/4 : ℝ) < 1/2; norm_num
  letI : Group.IsFinitelyPresented (intervalExtension (G := FreeGroup (Fin 4)) action) :=
    intervalExtension_finitelyPresented action aQuarter aHalf h₀ t ht action_pair
      (fun a b ha hb => by
        obtain ⟨r, hr, _⟩ := action_tuple (l := 0) le_rfl a b ha hb
          (fun i => (a i).2.2.1) (fun i => (b i).2.2.1)
        exact ⟨r, hr⟩) S hS T hT
  exact H1_of_finitelyPresented_stepFunctionExtension

end OMA.Worker10Mo141190

-- Step mo-141190.R1.H1: hypothesis H1 of reduction mo-141190.R1.
-- Credit: @UlteriorAI. See the provenance comments for the reused Thompson group formalization.
private theorem mo141190_h1 : OMA.R_mo_141190_R1.H1 := by
  exact OMA.Worker10Mo141190.markedGroupsRankFourClopenAtRankThree

-- Step mo-141190.R1.H2: hypothesis H2 of reduction mo-141190.R1
-- Credit: @UlteriorAI
-- H2 := ∀ (k : ℕ), 2 ≤ k → ∀ (A B : Set (MarkedGroups k)),     IsClopen A → IsClopen B → freePoint k ∉ A → ∀ hB : freePoint k ∈ B,     ∃ (R : Set B) (V : ℕ → Set B),       IsOpen R ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, Disjoint R (V n)) ∧       Pairwise (fun i j => Disjoint (V i) (V j)) ∧       (R ∪ ⋃ n, V n) = {⟨freePoint k, hB⟩}ᶜ ∧       ∀ n, Nonempty (A ≃ₜ V n)

/-!
Every clopen set avoiding the free marking has clopen copies in each neighborhood
of that marking. For a one-word cylinder, use a finite simple quotient that separates
the relator and the finitely many words defining the neighborhood. The diagonal
quotient is a direct product. Its multiplication table gives finitely many defining
relations, and omitting a nonidentity element of the simple factor selects the copy.
Compactness extends the construction to arbitrary clopen sets, and a decreasing
sequence of clopen neighborhoods makes the copies accumulate only at the free marking.

For the finite simple quotients, we use a Sanov-style representation by shears and
reduction to PSL(2, ZMod p). Wilton's alternating quotients give another source of
separating finite simple quotients. See https://ems.press/journals/lem/articles/12091.
-/

open Matrix
open scoped MatrixGroups Pointwise Function

namespace MarkedGroupSimpleQuotients

private def shear {R : Type*} [CommRing R] {i j : Fin 2} (h : i ≠ j) :
    Multiplicative R →* SL(2, R) where
  toFun a := SpecialLinearGroup.transvection h a.toAdd
  map_one' := SpecialLinearGroup.transvection_coeff_zero h
  map_mul' a b := SpecialLinearGroup.transvection_add h a.toAdd b.toAdd

private def upper {R : Type*} [CommRing R] (a : R) : SL(2, R) :=
  SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) a

private def lower {R : Type*} [CommRing R] (a : R) : SL(2, R) :=
  SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide) a

private theorem upper_power {R : Type*} [CommRing R] (n : ℤ) (a : R) :
    upper a ^ n = upper ((n : R) * a) := by
  simpa [shear, upper, zsmul_eq_mul] using
    (shear (R := R) (i := 0) (j := 1) (by decide)).map_zpow (Multiplicative.ofAdd a) n |>.symm

private theorem lower_power {R : Type*} [CommRing R] (n : ℤ) (a : R) :
    lower a ^ n = lower ((n : R) * a) := by
  simpa [shear, lower, zsmul_eq_mul] using
    (shear (R := R) (i := 1) (j := 0) (by decide)).map_zpow (Multiplicative.ofAdd a) n |>.symm

private theorem upper_action {R : Type*} [CommRing R] (a : R) (v : Fin 2 → R) :
    (upper a • v) 0 = v 0 + a * v 1 ∧ (upper a • v) 1 = v 1 := by
  let M := (1 : Matrix (Fin 2) (Fin 2) R) + Matrix.single 0 1 a
  change (M *ᵥ v) 0 = _ ∧ (M *ᵥ v) 1 = _
  simp [M, Matrix.add_mulVec, Matrix.single_mulVec_eq, Pi.add_apply, one_ne_zero]

private theorem lower_action {R : Type*} [CommRing R] (a : R) (v : Fin 2 → R) :
    (lower a • v) 0 = v 0 ∧ (lower a • v) 1 = v 1 + a * v 0 := by
  let M := (1 : Matrix (Fin 2) (Fin 2) R) + Matrix.single 1 0 a
  change (M *ᵥ v) 0 = _ ∧ (M *ᵥ v) 1 = _
  simp [M, Matrix.add_mulVec, Matrix.single_mulVec_eq, Pi.add_apply, zero_ne_one]

private def around {R : Type*} [CommRing R] (c a : R) : SL(2, R) :=
  upper c * lower a * (upper c)⁻¹

private theorem around_power {R : Type*} [CommRing R] (n : ℤ) (c a : R) :
    around c a ^ n = around c ((n : R) * a) := by
  change (MulAut.conj (upper c) (lower a)) ^ n = _
  rw [← map_zpow, lower_power]
  rfl

private theorem around_action (c a : ℚ) (v : Fin 2 → ℚ) :
    (around c a • v) 0 - c * (around c a • v) 1 = v 0 - c * v 1 ∧
      (around c a • v) 1 = v 1 + a * (v 0 - c * v 1) := by
  have hi : (upper c)⁻¹ = upper (-c) := SpecialLinearGroup.transvection_inv _ _
  simp only [around, hi, mul_smul]
  rw [(upper_action c _).1, (upper_action c _).2, (lower_action a _).1,
    (lower_action a _).2, (upper_action (-c) _).1, (upper_action (-c) _).2]
  constructor <;> ring

private def scale (m : ℕ) : ℕ := 6 * (m + 3)

/-- The first generator is an upper shear. Each remaining generator is a
lower shear conjugated by an upper shear with a distinct integer parameter. -/
private def marking {R : Type*} [CommRing R] (m : ℕ) : Fin (m + 2) → SL(2, R) :=
  Fin.cases (upper (scale m : R)) (fun i => around (i.val : R) (scale m : R))

private theorem map_shear {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {i j : Fin 2} (h : i ≠ j) (a : R) :
    SpecialLinearGroup.map f (SpecialLinearGroup.transvection h a) =
      SpecialLinearGroup.transvection h (f a) := by
  apply Subtype.ext
  ext x y
  change ((1 + Matrix.single i j a : Matrix (Fin 2) (Fin 2) R).map f) x y = _
  change f ((1 : Matrix (Fin 2) (Fin 2) R) x y + Matrix.single i j a x y) =
    ((1 : Matrix (Fin 2) (Fin 2) S) + Matrix.single i j (f a)) x y
  simp [Matrix.add_apply, Matrix.single, Matrix.one_apply, apply_ite f]

private theorem map_marking {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m : ℕ) (i : Fin (m + 2)) :
    SpecialLinearGroup.map f (marking (R := R) m i) = marking (R := S) m i := by
  cases i using Fin.cases with
  | zero => simp [marking, upper, map_shear]
  | succ i => simp [marking, around, upper, lower, map_shear]


private def outer (m : ℕ) : Set (Fin 2 → ℚ) :=
  {v | (m + 2 : ℚ) * |v 1| < |v 0|}

private def inner {m : ℕ} (i : Fin (m + 1)) : Set (Fin 2 → ℚ) :=
  {v | 3 * |v 0 - (i.val : ℚ) * v 1| < |v 1|}

private theorem inner_pos {m : ℕ} {i : Fin (m + 1)} {v : Fin 2 → ℚ}
    (hv : v ∈ inner i) : 0 < |v 1| :=
  (mul_nonneg (by norm_num) (abs_nonneg _)).trans_lt hv

private theorem inner_bound {m : ℕ} {i : Fin (m + 1)} {v : Fin 2 → ℚ}
    (hv : v ∈ inner i) : |v 0| < (m + 2 : ℚ) * |v 1| := by
  have h : |v 0| ≤ |v 0 - (i.val : ℚ) * v 1| + (i.val : ℚ) * |v 1| := by
    simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg i.val : (0 : ℚ) ≤ _)] using
      abs_add_le (v 0 - (i.val : ℚ) * v 1) ((i.val : ℚ) * v 1)
  have hi : (i.val : ℚ) ≤ (m : ℚ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  change 3 * |v 0 - (i.val : ℚ) * v 1| < |v 1| at hv
  nlinarith [inner_pos (i := i) (v := v) hv, abs_nonneg (v 0 - (i.val : ℚ) * v 1)]

private theorem near_separation {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j)
    (v : Fin 2 → ℚ) :
    |v 1| ≤ |v 0 - (i.val : ℚ) * v 1| + |v 0 - (j.val : ℚ) * v 1| := by
  have hne : (j.val : ℤ) - (i.val : ℤ) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show j.val ≠ i.val from fun h => hij (Fin.ext h.symm))
  have hgap : (1 : ℚ) ≤ |(j.val : ℚ) - (i.val : ℚ)| := by
    exact_mod_cast Int.one_le_abs hne
  have h₁ := mul_le_mul_of_nonneg_right hgap (abs_nonneg (v 1))
  rw [one_mul, ← abs_mul] at h₁
  calc
    |v 1| ≤ |((j.val : ℚ) - (i.val : ℚ)) * v 1| := h₁
    _ = |(v 0 - (i.val : ℚ) * v 1) + -(v 0 - (j.val : ℚ) * v 1)| := by
      congr 1
      ring
    _ ≤ _ := by simpa only [abs_neg] using
      abs_add_le (v 0 - (i.val : ℚ) * v 1) (-(v 0 - (j.val : ℚ) * v 1))

private theorem far_separation {m : ℕ} (i : Fin (m + 1)) {v : Fin 2 → ℚ}
    (hv : v ∈ outer m) : |v 1| < |v 0 - (i.val : ℚ) * v 1| := by
  have h : |v 0| ≤ |v 0 - (i.val : ℚ) * v 1| + (i.val : ℚ) * |v 1| := by
    simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg i.val : (0 : ℚ) ≤ _)] using
      abs_add_le (v 0 - (i.val : ℚ) * v 1) ((i.val : ℚ) * v 1)
  have hi : (i.val : ℚ) ≤ (m : ℚ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  change (m + 2 : ℚ) * |v 1| < |v 0| at hv
  nlinarith [abs_nonneg (v 1)]

private theorem abs_scale_le (m : ℕ) {n : ℤ} (hn : n ≠ 0) :
    (scale m : ℚ) ≤ |(n : ℚ) * (scale m : ℚ)| := by
  have hn' : (1 : ℚ) ≤ |(n : ℚ)| := by exact_mod_cast Int.one_le_abs hn
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (scale m) : (0 : ℚ) ≤ _)]
  simpa using mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (scale m) : (0 : ℚ) ≤ _)

private theorem shift_into_outer {m : ℕ} {i : Fin (m + 1)} {v : Fin 2 → ℚ}
    {n : ℤ} (hn : n ≠ 0) (hv : v ∈ inner i) :
    upper ((n : ℚ) * (scale m : ℚ)) • v ∈ outer m := by
  have hpos := inner_pos hv
  have hv' := inner_bound hv
  have hscale := mul_le_mul_of_nonneg_right (abs_scale_le m hn) (abs_nonneg (v 1))
  rw [← abs_mul] at hscale
  have ht := abs_add_le (v 0 + ((n : ℚ) * (scale m : ℚ)) * v 1) (-v 0)
  rw [abs_neg, show v 0 + ((n : ℚ) * (scale m : ℚ)) * v 1 + -v 0 =
    ((n : ℚ) * (scale m : ℚ)) * v 1 by ring] at ht
  change (m + 2 : ℚ) * |(upper _ • v) 1| < |(upper _ • v) 0|
  rw [(upper_action _ _).1, (upper_action _ _).2]
  change ((scale m : ℚ) * |v 1| ≤ _) at hscale
  have hsc : (2 * (m + 2) : ℚ) ≤ (scale m : ℚ) := by
    simp only [scale, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℚ) m]
  linarith [mul_le_mul_of_nonneg_right hsc (abs_nonneg (v 1))]

private theorem conjugate_into_inner {m : ℕ} {i : Fin (m + 1)} {v : Fin 2 → ℚ}
    {n : ℤ} (hn : n ≠ 0)
    (hv : |v 1| < 3 * |v 0 - (i.val : ℚ) * v 1|) :
    around (i.val : ℚ) ((n : ℚ) * (scale m : ℚ)) • v ∈ inner i := by
  let x := v 0 - (i.val : ℚ) * v 1
  let a := (n : ℚ) * (scale m : ℚ)
  have hscale := mul_le_mul_of_nonneg_right (abs_scale_le m hn) (abs_nonneg x)
  change (scale m : ℚ) * |x| ≤ |a| * |x| at hscale
  rw [← abs_mul] at hscale
  have ht := abs_add_le (v 1 + a * x) (-v 1)
  rw [abs_neg, show v 1 + a * x + -v 1 = a * x by ring] at ht
  change 3 * |(around _ _ • v) 0 - (i.val : ℚ) * (around _ _ • v) 1| <
    |(around _ _ • v) 1|
  rw [(around_action _ _ _).1, (around_action _ _ _).2]
  change 3 * |x| < |v 1 + a * x|
  change |v 1| < 3 * |x| at hv
  have hsc : (6 : ℚ) ≤ (scale m : ℚ) := by
    simp only [scale, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℚ) m]
  linarith [mul_le_mul_of_nonneg_right hsc (abs_nonneg x)]

/-- Nonzero powers of a generator send every other generator's region into its own.
The ping-pong lemma then gives faithfulness. -/
private theorem rational_marking_injective (m : ℕ) :
    Function.Injective (FreeGroup.lift (marking (R := ℚ) m)) := by
  let a := marking (R := ℚ) m
  let h (i : Fin (m + 2)) := FreeGroup.lift (fun _ : Unit => a i)
  let X : Fin (m + 2) → Set (Fin 2 → ℚ) := Fin.cases (outer m) inner
  have hX : ∀ i, (X i).Nonempty := by
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨![1,0], ?_⟩
      change (m + 2 : ℚ) * |0| < |1|
      norm_num
    | succ i =>
      refine ⟨![(i.val : ℚ), 1], ?_⟩
      change 3 * |(i.val : ℚ) - (i.val : ℚ) * 1| < |1|
      norm_num
  have hoc {i : Fin (m + 1)} : Disjoint (outer m) (inner i) :=
    Set.disjoint_left.mpr fun _ hv hv' => (not_lt_of_gt hv) (inner_bound hv')
  have hd : Pairwise (Disjoint on X) := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact hoc
    · exact hoc.symm
    · rename_i i j
      apply Set.disjoint_left.mpr
      intro v hi hj
      change v ∈ inner i at hi
      change v ∈ inner j at hj
      have hsep := near_separation (fun he : i = j => hij (congrArg Fin.succ he)) v
      change 3 * |v 0 - (i.val : ℚ) * v 1| < |v 1| at hi
      change 3 * |v 0 - (j.val : ℚ) * v 1| < |v 1| at hj
      linarith [abs_nonneg (v 1)]
  have hcard : 3 ≤ Cardinal.mk (Fin (m + 2)) ∨
      ∃ _ : Fin (m + 2), 3 ≤ Cardinal.mk (FreeGroup Unit) := by
    right
    exact ⟨0, (Cardinal.natCast_lt_aleph0 (n := 3)).le.trans (Cardinal.aleph0_le_mk _)⟩
  have hp : Pairwise fun i j => ∀ w : FreeGroup Unit, w ≠ 1 → h i w • X j ⊆ X i := by
    intro i j hij w hw v hv
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hv
    let n : ℤ := FreeGroup.freeGroupUnitEquivInt w
    have hword : FreeGroup.of () ^ n = w := FreeGroup.freeGroupUnitEquivInt.left_inv w
    have hn : n ≠ 0 := by
      intro he
      exact hw (by simpa [he] using hword.symm)
    have heval : h i w = a i ^ n := calc
      h i w = h i (FreeGroup.of () ^ n) := congrArg (h i) hword.symm
      _ = a i ^ n := by simp [h]
    rw [heval]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · change upper (scale m : ℚ) ^ n • u ∈ outer m
      rw [upper_power]
      exact shift_into_outer hn hu
    · rename_i i
      change around (i.val : ℚ) (scale m : ℚ) ^ n • u ∈ inner i
      rw [around_power]
      have hf := far_separation i hu
      exact conjugate_into_inner hn (by linarith [abs_nonneg (u 0 - (i.val : ℚ) * u 1)])
    · rename_i i j
      change around (i.val : ℚ) (scale m : ℚ) ^ n • u ∈ inner i
      rw [around_power]
      change 3 * |u 0 - (j.val : ℚ) * u 1| < |u 1| at hu
      have hs := near_separation (fun he : i = j => hij (congrArg Fin.succ he)) u
      exact conjugate_into_inner hn (by linarith [abs_nonneg (u 1)])
  have hl : FreeGroup.lift a =
      (Monoid.CoprodI.lift h).comp freeGroupEquivCoprodI.toMonoidHom := by
    ext i
    simp [h]
  rw [hl]
  exact (Monoid.CoprodI.lift_injective_of_ping_pong h hcard X hX hd hp).comp
    freeGroupEquivCoprodI.injective

private theorem residual_marking_surjective (m p : ℕ) [Fact p.Prime]
    (hp : scale m < p) : Function.Surjective (FreeGroup.lift (marking (R := ZMod p) m)) := by
  let f := FreeGroup.lift (marking (R := ZMod p) m)
  have hu : upper (scale m : ZMod p) ∈ f.range :=
    ⟨FreeGroup.of 0, by simp [f, marking]⟩
  have hl : lower (scale m : ZMod p) ∈ f.range :=
    ⟨FreeGroup.of ((0 : Fin (m + 1)).succ), by
      rw [show f (FreeGroup.of ((0 : Fin (m + 1)).succ)) = marking m ((0 : Fin (m + 1)).succ)
        by simp [f]]
      change around ((0 : Fin (m + 1)).val : ZMod p) (scale m : ZMod p) = _
      simp [around, upper]⟩
  have ha : (scale m : ZMod p) ≠ 0 := by
    intro he
    have h := (ZMod.natCast_eq_zero_iff (scale m) p).mp he
    exact (not_lt_of_ge (Nat.le_of_dvd (by simp [scale]) h)) hp
  have hem (b : ZMod p) : ∃ n : ℤ, (n : ZMod p) * (scale m : ZMod p) = b := by
    let c := b / (scale m : ZMod p)
    refine ⟨(c.val : ℤ), ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha]
  have hP (i j : Fin 2) (hij : i ≠ j) (b : ZMod p) :
      SpecialLinearGroup.transvection hij b ∈ f.range := by
    obtain ⟨n, hn⟩ := hem b
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change upper b ∈ f.range
      rw [← hn, ← upper_power]
      exact f.range.zpow_mem hu _
    · change lower b ∈ f.range
      rw [← hn, ← lower_power]
      exact f.range.zpow_mem hl _
    · exact (hij rfl).elim
  exact MonoidHom.range_eq_top.mp (top_unique fun A _ =>
    SL2.transvection_induction (fun a => a ∈ f.range) hP (fun _ _ => f.range.mul_mem) A)

private theorem integer_marking_injective (m : ℕ)
    (hinj : Function.Injective (FreeGroup.lift (marking (R := ℚ) m))) :
    Function.Injective (FreeGroup.lift (marking (R := ℤ) m)) := by
  apply Function.Injective.of_comp (f := SpecialLinearGroup.map (Int.castRingHom ℚ))
  change Function.Injective ((SpecialLinearGroup.map (Int.castRingHom ℚ)).comp
    (FreeGroup.lift (marking (R := ℤ) m)))
  have he : (SpecialLinearGroup.map (Int.castRingHom ℚ)).comp
      (FreeGroup.lift (marking (R := ℤ) m)) = FreeGroup.lift (marking (R := ℚ) m) := by
    apply FreeGroup.ext_hom
    intro i
    simpa using map_marking (Int.castRingHom ℚ) m i
  exact he ▸ hinj

private def defect {R : Type*} [CommRing R] (A : SL(2, R)) (i j : Fin 2) : R :=
  (A : Matrix (Fin 2) (Fin 2) R) i j -
    (Matrix.scalar (Fin 2) ((A : Matrix (Fin 2) (Fin 2) R) 0 0)) i j

private theorem center_iff_no_defect {R : Type*} [CommRing R] (A : SL(2, R)) :
    A ∈ Subgroup.center (SL(2, R)) ↔ ∀ i j, defect A i j = 0 := by
  constructor
  · intro h i j
    have hA := SpecialLinearGroup.scalar_eq_self_of_mem_center h 0
    simp [defect, hA]
  · intro h
    let r := (A : Matrix (Fin 2) (Fin 2) R) 0 0
    have hA : Matrix.scalar (Fin 2) r = (A : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      exact (sub_eq_zero.mp (h i j)).symm
    apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
    refine ⟨r, ?_, hA⟩
    have hd := A.property
    rw [← hA] at hd
    change (Matrix.diagonal (fun _ : Fin 2 => r)).det = 1 at hd
    simpa [Matrix.det_diagonal] using hd

private theorem no_integer_center {m : ℕ}
    {f : FreeGroup (Fin (m + 2)) →* SL(2, ℤ)} (hf : Function.Injective f)
    {w : FreeGroup (Fin (m + 2))} (hw : w ≠ 1) :
    f w ∉ Subgroup.center (SL(2, ℤ)) := by
  intro h
  obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  have hp : f w ^ 2 = 1 := by
    apply Subtype.ext
    change (↑(f w) : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = 1
    rw [← hA, ← map_pow]
    rw [Fintype.card_fin] at hr
    rw [hr, map_one]
  apply hw
  apply (pow_eq_one_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  apply hf
  rw [map_pow, map_one, hp]

private theorem map_defect {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : SL(2, R)) (i j : Fin 2) :
    defect (SpecialLinearGroup.map f A) i j = f (defect A i j) := by
  simp [defect, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite f]

private theorem residue_of_nonzero (p : ℕ) (a : ℤ) (ha : a ≠ 0)
    (hp : a.natAbs < p) : (a : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz
  have hn : p ∣ a.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hn)) hp

/-- A prime exceeding the integer defects preserves all required nonscalar images.
The first two generators still generate the special linear group over that prime field. -/
private theorem separate_in_PSL (m : ℕ)
    (hinj : Function.Injective (FreeGroup.lift (marking (R := ℚ) m)))
    (W : Finset (FreeGroup (Fin (m + 2)))) (hW : ∀ w ∈ W, w ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q),
      Subgroup.center Q = ⊥ ∧
      ∃ ρ : FreeGroup (Fin (m + 2)) →* Q, Function.Surjective ρ ∧ ∀ w ∈ W, ρ w ≠ 1 := by
  classical
  let f := FreeGroup.lift (marking (R := ℤ) m)
  have hf : Function.Injective f := integer_marking_injective m hinj
  let bound := W.sup (fun w => (Finset.univ : Finset (Fin 2 × Fin 2)).sup
    (fun ij => (defect (f w) ij.1 ij.2).natAbs))
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes (bound + scale m + 5)
  let : Fact p.Prime := ⟨hp⟩
  have hp4 : 4 ≤ Nat.card (ZMod p) := by rw [Nat.card_eq_fintype_card, ZMod.card]; omega
  let Q := PSL(2, ZMod p)
  let : IsSimpleGroup Q := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hp4
  let v := QuotientGroup.mk' (Subgroup.center (SL(2, ZMod p)))
  let g := FreeGroup.lift (marking (R := ZMod p) m)
  have hg : Function.Surjective g := residual_marking_surjective m p (by omega)
  have he : g = (SpecialLinearGroup.map (Int.castRingHom (ZMod p))).comp f := by
    apply FreeGroup.ext_hom
    intro i
    simpa [g, f] using (map_marking (Int.castRingHom (ZMod p)) m i).symm
  let : Group.IsPerfect (SL(2, ZMod p)) := by
    constructor
    have h2 : (2 : ZMod p) ≠ 0 := by
      simpa using residue_of_nonzero p 2 (by decide) (by norm_num; omega)
    have h3 : (3 : ZMod p) ≠ 0 := by
      simpa using residue_of_nonzero p 3 (by decide) (by norm_num; omega)
    apply SL2.commutator_eq_top h2
    intro h
    apply h3
    linear_combination h
  refine ⟨Q, inferInstance, inferInstance, inferInstance,
    Group.IsPerfect.center_quotient_center_eq_bot _, v.comp g,
    (QuotientGroup.mk'_surjective _).comp hg, ?_⟩
  intro w hw hz
  have hnc := no_integer_center hf (hW w hw)
  rw [center_iff_no_defect] at hnc
  push Not at hnc
  obtain ⟨i, j, hij⟩ := hnc
  have hbd : (defect (f w) i j).natAbs ≤ bound :=
    (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 => (defect (f w) ij.1 ij.2).natAbs)
      (Finset.mem_univ (i,j))).trans (Finset.le_sup (f := fun w => (Finset.univ : Finset (Fin 2 × Fin 2)).sup
      (fun ij => (defect (f w) ij.1 ij.2).natAbs)) hw)
  have hz' := (QuotientGroup.eq_one_iff _).mp hz
  have hd := (center_iff_no_defect (g w)).mp hz' i j
  have hcast : (Int.castRingHom (ZMod p)) (defect (f w) i j) = 0 := by
    rw [he] at hd
    exact (map_defect (Int.castRingHom (ZMod p)) (f w) i j).symm.trans hd
  exact residue_of_nonzero p _ hij (by omega) hcast

end MarkedGroupSimpleQuotients

open Set Topology

namespace MarkedGroupReplication

/-- A decreasing clopen sequence at the distinguished point forces the chosen copies
to be locally finite on the punctured space. -/
private theorem partitions_of_copies {X C : Type*} [TopologicalSpace X]
    [TopologicalSpace C] (p : X) (U : ℕ → Set X)
    (hU : ∀ n, IsClopen (U n)) (hpU : ∀ n, p ∈ U n)
    (hmono : Antitone U) (hinter : ∀ x, x ≠ p → ∃ n, x ∉ U n)
    (hcopy : ∀ D : Set X, IsClopen D → p ∈ D →
      ∃ W : Set X, IsClopen W ∧ W ⊆ D ∧ p ∉ W ∧ Nonempty (C ≃ₜ W)) :
    ∃ (R : Set X) (V : ℕ → Set X),
      IsOpen R ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, Disjoint R (V n)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (R ∪ ⋃ n, V n) = {p}ᶜ ∧ ∀ n, Nonempty (C ≃ₜ V n) := by
  classical
  let Neighborhood := {D : Set X // IsClopen D ∧ p ∈ D}
  let copies (n : ℕ) (D : Neighborhood) :=
    Classical.choose (hcopy (D.1 ∩ U n) (D.2.1.inter (hU n)) ⟨D.2.2, hpU n⟩)
  have hcopies (n : ℕ) (D : Neighborhood) :
      IsClopen (copies n D) ∧ copies n D ⊆ D.1 ∩ U n ∧ p ∉ copies n D ∧
        Nonempty (C ≃ₜ copies n D) :=
    Classical.choose_spec (hcopy (D.1 ∩ U n) (D.2.1.inter (hU n)) ⟨D.2.2, hpU n⟩)
  let D : ℕ → Neighborhood := fun n => Nat.rec ⟨univ, isClopen_univ, mem_univ p⟩
    (fun m E => ⟨E.1 \ copies m E, E.2.1.diff (hcopies m E).1,
      E.2.2, (hcopies m E).2.2.1⟩) n
  let V : ℕ → Set X := fun n => copies n (D n)
  have hVc (n : ℕ) : IsClopen (V n) := (hcopies n (D n)).1
  have hVD (n : ℕ) : V n ⊆ (D n).1 := (hcopies n (D n)).2.1.trans inter_subset_left
  have hVU (n : ℕ) : V n ⊆ U n := (hcopies n (D n)).2.1.trans inter_subset_right
  have hVp (n : ℕ) : p ∉ V n := (hcopies n (D n)).2.2.1
  have hDs (n : ℕ) : (D (n + 1)).1 = (D n).1 \ V n := rfl
  have hD : Antitone fun n => (D n).1 :=
    antitone_nat_of_succ_le fun n => hDs n ▸ sdiff_subset
  have hVlt {i j : ℕ} (hij : i < j) : Disjoint (V i) (V j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have h : x ∈ (D (i + 1)).1 := hD hij (hVD j hj)
    rw [hDs] at h
    exact h.2 hi
  have hV : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hVlt h
    · exact (hVlt h).symm
  let R : Set X := ({p} ∪ ⋃ n, V n)ᶜ
  have hR : IsOpen R := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hxp : x ≠ p := fun h => hx (Or.inl (mem_singleton_iff.mpr h))
    obtain ⟨n, hn⟩ := hinter x hxp
    let E : Set X := (U n)ᶜ ∩ ⋂ i : Fin n, (V i)ᶜ
    have hE : IsOpen E := (hU n).compl.isOpen.inter
      (isClopen_iInter_of_finite fun i : Fin n => (hVc i).compl).isOpen
    refine ⟨E, ?_, hE, hn, mem_iInter.mpr fun i => ?_⟩
    · intro y hy hbad
      rcases hbad with hp | hv
      · obtain rfl := mem_singleton_iff.mp hp
        exact hy.1 (hpU n)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
        by_cases hn' : i < n
        · exact (mem_iInter.mp hy.2 ⟨i, hn'⟩) hi
        · exact hy.1 (hmono (Nat.le_of_not_gt hn') (hVU i hi))
    · exact fun hi => hx (Or.inr (mem_iUnion.mpr ⟨i, hi⟩))
  refine ⟨R, V, hR, fun n => (hVc n).isOpen, ?_, hV, ?_,
    fun n => (hcopies n (D n)).2.2.2⟩
  · intro n
    rw [Set.disjoint_left]
    exact fun x hx hVx => hx (Or.inr (mem_iUnion.mpr ⟨n, hVx⟩))
  · ext x
    simp only [R, mem_union, mem_compl_iff, mem_singleton_iff]
    have h : x ∈ ⋃ n, V n → x ≠ p := by
      rintro hv rfl
      obtain ⟨n, hn⟩ := mem_iUnion.mp hv
      exact hVp n hn
    tauto

open OMA.S_mo_141190

private def trivialMarking (k : ℕ) : MarkedGroups k := ⟨⊥, inferInstance⟩

private def cylinder {k : ℕ} (w : FreeGroup (Fin k)) : Set (MarkedGroups k) :=
  {N | w ∈ N.1}

private theorem continuous_word {k : ℕ} (w : FreeGroup (Fin k)) :
    @Continuous (MarkedGroups k) Prop inferInstance ⊥ (fun N => w ∈ N.1) :=
  continuous_iInf_dom (i := w) continuous_induced_dom

private theorem isClopen_cylinder {k : ℕ} (w : FreeGroup (Fin k)) :
    IsClopen (cylinder w) := by
  let : TopologicalSpace Prop := ⊥
  let : DiscreteTopology Prop := ⟨rfl⟩
  simpa [cylinder] using
    (isClopen_discrete ({True} : Set Prop)).preimage (continuous_word w)

private theorem nontrivial_mem_of_ne_trivial {k : ℕ} {N : MarkedGroups k}
    (hne : N ≠ trivialMarking k) : ∃ w : FreeGroup (Fin k), w ∈ N.1 ∧ w ≠ 1 := by
  by_contra! h
  apply hne
  apply Subtype.ext
  exact le_antisymm (fun w hw => Subgroup.mem_bot.mpr (h w hw)) bot_le

private theorem marked_partition_of_local_copies {k : ℕ} (A B : Set (MarkedGroups k))
    (hB : IsClopen B) (hp : trivialMarking k ∈ B)
    (hcopy : ∀ D : Set (MarkedGroups k), IsClopen D → trivialMarking k ∈ D →
      ∃ W : Set (MarkedGroups k), IsClopen W ∧ W ⊆ D ∧ trivialMarking k ∉ W ∧
        Nonempty (A ≃ₜ W)) :
    ∃ (R : Set B) (V : ℕ → Set B),
      IsOpen R ∧ (∀ n, IsOpen (V n)) ∧ (∀ n, Disjoint R (V n)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (R ∪ ⋃ n, V n) = {⟨trivialMarking k, hp⟩}ᶜ ∧ ∀ n, Nonempty (A ≃ₜ V n) := by
  classical
  let Wd := {w : FreeGroup (Fin k) // w ≠ 1}
  let : Encodable Wd := nonempty_encodable Wd |>.some
  let C (i : ℕ) : Set B := match Encodable.decode (α := Wd) i with
    | none => univ
    | some w => (Subtype.val ⁻¹' cylinder w.1)ᶜ
  have hC (i : ℕ) : IsClopen (C i) := by
    unfold C
    split
    · exact isClopen_univ
    · exact ((isClopen_cylinder _).preimage continuous_subtype_val).compl
  have hpC (i : ℕ) : (⟨trivialMarking k, hp⟩ : B) ∈ C i := by
    unfold C
    split
    · exact mem_univ _
    · rename_i w _
      exact fun hw => w.2 (Subgroup.mem_bot.mp (show w.1 ∈
        (⊥ : Subgroup (FreeGroup (Fin k))) from hw))
  let U (n : ℕ) : Set B := ⋂ i : Fin n, C i.val
  refine partitions_of_copies (X := B) (C := A) ⟨trivialMarking k, hp⟩ U
    (fun n => isClopen_iInter_of_finite fun i : Fin n => hC i)
    (fun n => mem_iInter.mpr fun i : Fin n => hpC i) ?_ ?_ ?_
  · intro i j hij x hx
    exact mem_iInter.mpr fun n : Fin i => mem_iInter.mp hx ⟨n, n.isLt.trans_le hij⟩
  · intro x hne
    obtain ⟨w, hw, hw'⟩ := nontrivial_mem_of_ne_trivial (fun h => hne (Subtype.ext h))
    let w' : Wd := ⟨w, hw'⟩
    let i := Encodable.encode w'
    refine ⟨i + 1, fun hx => ?_⟩
    have hh := mem_iInter.mp hx (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))
    change x ∈ C i at hh
    have hd : Encodable.decode i = some w' := Encodable.encodek w'
    simp only [C, hd, mem_compl_iff, mem_preimage] at hh
    exact hh hw
  · intro D hD hpD
    have ho : IsOpen (Subtype.val '' D) := hB.isOpen.isOpenMap_subtype_val _ hD.isOpen
    have hc : IsClosed (Subtype.val '' D) :=
      hB.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hD.isClosed
    obtain ⟨W, hW, hWD, hpW, ⟨e⟩⟩ := hcopy _ ⟨hc, ho⟩ ⟨⟨_, hp⟩, hpD, rfl⟩
    have hWB : W ⊆ B := hWD.trans (by rintro _ ⟨y, _, rfl⟩; exact y.2)
    refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, ?_, hpW,
      ⟨e.trans (Topology.IsEmbedding.homeomorphOfSubsetRange
        Topology.IsEmbedding.subtypeVal (by simpa using hWB)).symm⟩⟩
    intro x hx
    obtain ⟨y, hy, he⟩ := hWD hx
    exact Subtype.ext he ▸ hy


private noncomputable def disjoint_union_homeo {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {S T : Set X} (hS : IsClopen S) (hT : IsClopen T)
    (hdisj : Disjoint S T) : S ⊕ T ≃ₜ (S ∪ T : Set X) := by
  classical
  let f : S ⊕ T → (S ∪ T : Set X) :=
    Sum.elim (fun s => ⟨s.1, Or.inl s.2⟩) (fun t => ⟨t.1, Or.inr t.2⟩)
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (s | t) (s' | t') h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun a : (S ∪ T : Set X) => a.1) h))
      · exact (Set.disjoint_left.mp hdisj s.2 ((congrArg Subtype.val h).symm ▸ t'.2)).elim
      · exact (Set.disjoint_left.mp hdisj s'.2 ((congrArg Subtype.val h).symm ▸ t.2)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun a : (S ∪ T : Set X) => a.1) h))
    · rintro ⟨x, hx | hx⟩
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT.isClosed.isCompact
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((continuous_subtype_val.subtype_mk _).sumElim (continuous_subtype_val.subtype_mk _))

/-- A finite cylinder cover of a clopen set gives a disjoint clopen partition by
successively subtracting the cylinders already used. -/
private theorem local_copy_of_cylinder_copies {k : ℕ}
    (hcopy : ∀ (w : FreeGroup (Fin k)), w ≠ 1 →
      ∀ D : Set (MarkedGroups k), IsClopen D → trivialMarking k ∈ D →
      ∃ W : Set (MarkedGroups k), IsClopen W ∧ W ⊆ D ∧ trivialMarking k ∉ W ∧
        Nonempty (cylinder w ≃ₜ W))
    (A : Set (MarkedGroups k)) (hA : IsClopen A) (hpA : trivialMarking k ∉ A)
    (D : Set (MarkedGroups k)) (hD : IsClopen D) (hpD : trivialMarking k ∈ D) :
    ∃ W : Set (MarkedGroups k), IsClopen W ∧ W ⊆ D ∧ trivialMarking k ∉ W ∧
      Nonempty (A ≃ₜ W) := by
  classical
  let : CompactSpace (MarkedGroups k) := markedGroups_compact k
  let : T2Space (MarkedGroups k) := markedGroups_t2 k
  let Words := {w : FreeGroup (Fin k) // w ≠ 1}
  have hcover : A ⊆ ⋃ w : Words, cylinder w.1 := by
    intro x hx
    obtain ⟨w, hw, hw'⟩ := nontrivial_mem_of_ne_trivial (fun h => hpA (h ▸ hx))
    exact mem_iUnion.mpr ⟨⟨w, hw'⟩, hw⟩
  obtain ⟨s, hs⟩ := hA.isClosed.isCompact.elim_finite_subcover
    (fun w : Words => cylinder w.1) (fun w => (isClopen_cylinder w.1).isOpen) hcover
  clear hcover
  induction s using Finset.induction_on generalizing A D with
  | empty =>
    have hA0 : A = ∅ := by simpa using hs
    subst A
    exact ⟨∅, isClopen_empty, empty_subset _, notMem_empty _, ⟨Homeomorph.refl _⟩⟩
  | @insert w s _ ih =>
    let C := cylinder w.1
    have hC : IsClopen C := isClopen_cylinder _
    let S := A ∩ C
    let T := A \ C
    have hS : IsClopen S := hA.inter hC
    have hT : IsClopen T := hA.diff hC
    have hpT : trivialMarking k ∉ T := fun h => hpA h.1
    have hST : Disjoint S T := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
    have hSTA : S ∪ T = A := inter_union_sdiff A C
    obtain ⟨K, hK, hKD, hpK, ⟨e⟩⟩ := hcopy w.1 w.2 D hD hpD
    let f : C → MarkedGroups k := Subtype.val ∘ e
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
    let S' : Set C := Subtype.val ⁻¹' A
    let J := f '' S'
    have hJK : J ⊆ K := by rintro _ ⟨x, _, rfl⟩; exact (e x).2
    have hJ : IsClopen J :=
      ⟨(hK.isClosed.isClosedMap_subtype_val.comp e.isClosedMap) _
          (hA.isClosed.preimage continuous_subtype_val),
        (hK.isOpen.isOpenMap_subtype_val.comp e.isOpenMap) _
          (hA.isOpen.preimage continuous_subtype_val)⟩
    have hS' : (Subtype.val : C → MarkedGroups k) ⁻¹' S = S' := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩
    have eS : S ≃ₜ J :=
      ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange
          (s := S) (fun x hx => ⟨⟨x, hx.2⟩, rfl⟩)).symm.trans
        (Homeomorph.setCongr hS')).trans (hf.homeomorphImage S')
    have hTs : T ⊆ ⋃ v ∈ s, cylinder v.1 := by
      intro x hx
      have h := hs hx.1
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at h
      exact h.resolve_left hx.2
    obtain ⟨L, hL, hLD, hpL, ⟨eT⟩⟩ :=
      ih T hT hpT (D \ K) (hD.diff hK) ⟨hpD, hpK⟩ hTs
    have hJL : Disjoint J L := Set.disjoint_left.mpr fun _ h₁ h₂ => (hLD h₂).2 (hJK h₁)
    exact ⟨J ∪ L, hJ.union hL, union_subset (hJK.trans hKD) (hLD.trans sdiff_subset),
      fun h => h.elim (fun h' => hpK (hJK h')) hpL,
      ⟨((Homeomorph.setCongr hSTA.symm).trans (disjoint_union_homeo hS hT hST).symm).trans
      ((eS.sumCongr eT).trans (disjoint_union_homeo hJ hL hJL))⟩⟩

private theorem neighborhood_contains_word_cylinder {k : ℕ}
    {D : Set (MarkedGroups k)} (hD : IsOpen D) (hpD : trivialMarking k ∈ D) :
    ∃ W : Finset (FreeGroup (Fin k)),
      (∀ w ∈ W, w ≠ 1) ∧ (⋂ w ∈ W, (cylinder w)ᶜ) ⊆ D := by
  classical
  have h := hD.mem_nhds hpD
  change D ∈ @nhds _ (⨅ w : FreeGroup (Fin k),
    TopologicalSpace.induced (fun N : MarkedGroups k => w ∈ N.1) ⊥) _ at h
  rw [nhds_iInf] at h
  obtain ⟨I, hI, V, hV, rfl⟩ := Filter.mem_iInf.mp h
  let W := hI.toFinset.filter (· ≠ 1)
  refine ⟨W, fun w hw => (Finset.mem_filter.mp hw).2, ?_⟩
  intro N hN
  simp only [mem_iInter] at hN ⊢
  intro i
  let : TopologicalSpace Prop := ⊥
  let : DiscreteTopology Prop := ⟨rfl⟩
  obtain ⟨E, hE, hEV⟩ := (mem_nhds_induced (fun N : MarkedGroups k => i.1 ∈ N.1)
    (trivialMarking k) _).mp (hV i)
  apply hEV
  change (i.1 ∈ N.1) ∈ E
  have hi : (i.1 ∈ (trivialMarking k).1) ∈ E := mem_of_mem_nhds hE
  convert hi using 1
  by_cases h : i.1 = 1
  · simp [h, trivialMarking]
  · have hwn : i.1 ∈ W := Finset.mem_filter.mpr ⟨hI.mem_toFinset.mpr i.2, h⟩
    have hnot : i.1 ∉ N.1 := hN i.1 hwn
    simp [hnot, h, trivialMarking]


private theorem prod_surjective_of_simple {F G Q : Type*} [Group F] [Group G]
    [Group Q] [IsSimpleGroup Q] (q : F →* G) (ρ : F →* Q)
    (hq : Function.Surjective q) (hρ : Function.Surjective ρ)
    {r : F} (hqr : q r = 1) (hρr : ρ r ≠ 1) : Function.Surjective (q.prod ρ) := by
  have hm : (q.ker.map ρ).Normal := (show q.ker.Normal from inferInstance).map ρ hρ
  have htop : q.ker.map ρ = ⊤ := hm.eq_bot_or_eq_top.resolve_left (by
    intro h
    have hr : ρ r ∈ q.ker.map ρ := ⟨r, hqr, rfl⟩
    exact hρr (Subgroup.mem_bot.mp (h ▸ hr)))
  rintro ⟨g, s⟩
  obtain ⟨x, hx⟩ := hq g
  have hy : (ρ x)⁻¹ * s ∈ q.ker.map ρ := htop ▸ Subgroup.mem_top _
  obtain ⟨y, hyq, hyρ⟩ := hy
  refine ⟨x * y, Prod.ext ?_ ?_⟩
  · change q (x * y) = g
    rw [map_mul, hx, show q y = 1 from hyq, mul_one]
  · change ρ (x * y) = s
    rw [map_mul, hyρ, mul_inv_cancel_left]

private theorem prod_normal_has_trivial_second {G Q : Type*} [Group G] [Group Q]
    [IsSimpleGroup Q] (hZ : Subgroup.center Q = ⊥)
    {J : Subgroup (G × Q)} [J.Normal] {s : Q} (hs : (1, s) ∉ J) :
    J ≤ (⊥ : Subgroup Q).comap (MonoidHom.snd G Q) := by
  have hN : (J.comap (MonoidHom.inr G Q)).Normal := inferInstance
  have hbot : J.comap (MonoidHom.inr G Q) = ⊥ := hN.eq_bot_or_eq_top.resolve_right (by
    intro htop
    exact hs (show s ∈ J.comap (MonoidHom.inr G Q) from htop ▸ Subgroup.mem_top _))
  rintro ⟨g, t⟩ ht
  change t ∈ (⊥ : Subgroup Q)
  rw [← hZ, Subgroup.mem_center_iff]
  intro u
  have hc := (show J.Normal from inferInstance).conj_mem (g,t) ht (1,u)
  have hcomm := J.mul_mem hc (J.inv_mem ht)
  have hcomm' : u * t * u⁻¹ * t⁻¹ ∈ J.comap (MonoidHom.inr G Q) := by
    change ((1 * g * (1 : G)⁻¹) * g⁻¹, (u * t * u⁻¹) * t⁻¹) ∈ J at hcomm
    simpa using hcomm
  rw [hbot, Subgroup.mem_bot] at hcomm'
  have := congrArg (fun v => v * t * u) hcomm'
  simpa [mul_assoc] using this

/-- Intersecting each normal subgroup in the cylinder with the kernel of the finite
quotient gives a clopen copy of the cylinder. Simplicity and the trivial center force
the normal subgroups in the image to have trivial projection to the finite factor. -/
private theorem cylinder_copy_of_quotient {k : ℕ} {r : FreeGroup (Fin k)}
    {Q : Type} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hZ : Subgroup.center Q = ⊥) (ρ : FreeGroup (Fin k) →* Q)
    (hρ : Function.Surjective ρ) (hr : ρ r ≠ 1)
    (W : Finset (FreeGroup (Fin k))) (hW : ∀ w ∈ W, ρ w ≠ 1)
    (F : Finset (FreeGroup (Fin k)))
    (hF : Subgroup.normalClosure (↑F : Set (FreeGroup (Fin k))) =
      (QuotientGroup.mk' (Subgroup.normalClosure {r})).ker ⊓ ρ.ker) :
    ∃ V : Set (MarkedGroups k), IsClopen V ∧ V ⊆ ⋂ w ∈ W, (cylinder w)ᶜ ∧
      trivialMarking k ∉ V ∧ Nonempty (cylinder r ≃ₜ V) := by
  classical
  let G := FreeGroup (Fin k) ⧸ Subgroup.normalClosure {r}
  let q : FreeGroup (Fin k) →* G := QuotientGroup.mk' (Subgroup.normalClosure {r})
  let f := q.prod ρ
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hqr : q r = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (by simp))
  have hf : Function.Surjective f := prod_surjective_of_simple q ρ hq hρ hqr hr
  have hker : f.ker = q.ker ⊓ ρ.ker := by ext w; exact Prod.ext_iff
  have hF' : Subgroup.normalClosure (↑F : Set (FreeGroup (Fin k))) = f.ker := hF.trans hker.symm
  obtain ⟨z, hz⟩ := hf (1, ρ r)
  have hqz : q z = 1 := congrArg Prod.fst hz
  have hρz : ρ z = ρ r := congrArg Prod.snd hz
  let V := (⋂ w ∈ F, cylinder w) ∩ (cylinder z)ᶜ
  have hV : IsClopen V :=
    (isClopen_biInter_finset fun w _ => isClopen_cylinder w).inter (isClopen_cylinder z).compl
  have memV (N : MarkedGroups k) : N ∈ V ↔ f.ker ≤ N.1 ∧ z ∉ N.1 := by
    let : N.1.Normal := N.2
    change ((N ∈ ⋂ w ∈ F, cylinder w) ∧ z ∉ N.1) ↔ _
    simp only [mem_iInter, cylinder, mem_ofPred_eq]
    rw [← hF']
    exact and_congr ⟨Subgroup.normalClosure_le_normal,
      fun h _ hw => h (Subgroup.subset_normalClosure hw)⟩ Iff.rfl
  have second (N : V) : N.1.1 ≤ ρ.ker := by
    let J := N.1.1.map f
    let : J.Normal := N.1.2.map f hf
    have hN := (memV N.1).mp N.2
    have hs : (1, ρ r) ∉ J := by
      rw [← hz]
      exact fun h => hN.2 (show z ∈ N.1.1 from
        (Subgroup.comap_map_eq_self hN.1) ▸ (show z ∈ J.comap f from h))
    exact fun w hw => prod_normal_has_trivial_second hZ hs
      (show f w ∈ J from ⟨w, hw, rfl⟩)
  let img (M : cylinder r) : MarkedGroups k :=
    letI := M.1.2
    ⟨M.1.1 ⊓ ρ.ker, inferInstance⟩
  have himg (M : cylinder r) : img M ∈ V := by
    let : M.1.1.Normal := M.1.2
    have hqM : q.ker ≤ M.1.1 :=
      (QuotientGroup.ker_mk' _).trans_le (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (show r ∈ M.1.1 from M.2)))
    exact (memV _).mpr ⟨hker.trans_le (inf_le_inf_right _ hqM), fun h => hr (hρz ▸ h.2)⟩
  let g (M : cylinder r) : V := ⟨img M, himg M⟩
  have hLift (x : FreeGroup (Fin k)) : ∃ y, q y = q x ∧ ρ y = 1 := by
    obtain ⟨y, hy⟩ := hf (q x, 1)
    exact ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  have g_inj : Function.Injective g := by
    intro M M' h
    have hh : (img M).1 = (img M').1 :=
      congrArg (fun x : V => x.1.1) h
    apply Subtype.ext
    apply Subtype.ext
    ext x
    obtain ⟨y, hy, hyρ⟩ := hLift x
    have hxy : x * y⁻¹ ∈ q.ker := by
      change q (x * y⁻¹) = 1
      simp [hy]
    have hqM (P : cylinder r) : q.ker ≤ P.1.1 := by
      let : P.1.1.Normal := P.1.2
      exact (QuotientGroup.ker_mk' _).trans_le
        (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (show r ∈ P.1.1 from P.2)))
    have equiv (P : cylinder r) : x ∈ P.1.1 ↔ y ∈ (img P).1 := by
      change x ∈ P.1.1 ↔ y ∈ P.1.1 ∧ ρ y = 1
      simp only [hyρ, eq_self, and_true]
      exact ⟨fun h => by simpa using P.1.1.mul_mem (P.1.1.inv_mem (hqM P hxy)) h,
        fun h => by simpa [mul_assoc] using P.1.1.mul_mem (hqM P hxy) h⟩
    exact (equiv M).trans (hh ▸ (equiv M').symm)
  have g_surj : Function.Surjective g := by
    intro N
    let P := N.1.1.map q
    let : P.Normal := N.1.2.map q hq
    let M : cylinder r := ⟨⟨P.comap q, inferInstance⟩, show q r ∈ P from hqr ▸ P.one_mem⟩
    refine ⟨M, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    ext x
    change ((q x ∈ P) ∧ ρ x = 1) ↔ x ∈ N.1.1
    constructor
    · rintro ⟨⟨y, hyN, hyq⟩, hxρ⟩
      have hxy : x * y⁻¹ ∈ f.ker := by
        rw [hker]
        exact ⟨by change q (x * y⁻¹) = 1; simp [hyq],
          by change ρ (x * y⁻¹) = 1; simp [hxρ, show ρ y = 1 from second N hyN]⟩
      simpa [mul_assoc] using N.1.1.mul_mem ((memV N.1).mp N.2 |>.1 hxy) hyN
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, second N hx⟩
  have g_cont : Continuous g := by
    apply Continuous.subtype_mk
    let : TopologicalSpace Prop := ⊥
    apply continuous_iInf_rng.mpr
    intro w
    apply continuous_induced_rng.mpr
    change @Continuous (cylinder r) Prop _ ⊥ (fun M => w ∈ M.1.1 ∧ ρ w = 1)
    by_cases hw : ρ w = 1
    · simp only [hw, and_true]
      exact (continuous_word w).comp continuous_subtype_val
    · simpa [hw] using (@continuous_const (cylinder r) Prop _ ⊥ False)
  let : T2Space (MarkedGroups k) := markedGroups_t2 k
  let : CompactSpace (MarkedGroups k) := markedGroups_compact k
  let : CompactSpace (cylinder r) :=
    isCompact_iff_compactSpace.mp (isClopen_cylinder r).isClosed.isCompact
  refine ⟨V, hV, ?_, ?_, ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g ⟨g_inj, g_surj⟩) g_cont⟩⟩
  · intro N hN
    simp only [mem_iInter]
    exact fun w hw hwN => hW w hw (second ⟨N, hN⟩ hwN)
  · intro hp
    have hpos : 0 < orderOf (ρ r) := orderOf_pos _
    have hpow : z ^ orderOf (ρ r) ∈ f.ker := by
      rw [hker]
      exact ⟨by change q (z ^ _) = 1; simp [hqz],
        by change ρ (z ^ _) = 1; simp [hρz, pow_orderOf_eq_one]⟩
    have hpow' : z ^ orderOf (ρ r) = 1 := Subgroup.mem_bot.mp ((memV _).mp hp |>.1 hpow)
    have hz1 : z = 1 := (pow_eq_one_iff_left hpos.ne').mp hpow'
    exact hr (hρz ▸ by simp [hz1])

/-- Use lifts of the finite factor and corrected free generators to present the
diagonal quotient. The relations give the multiplication table of the finite factor,
its commutation with the corrected generators, and the corrected word r. -/
private theorem finite_normal_generators_for_diagonal {k : ℕ}
    (r : FreeGroup (Fin k)) {Q : Type} [Group Q] [Finite Q]
    (ρ : FreeGroup (Fin k) →* Q)
    (hf : Function.Surjective ((QuotientGroup.mk' (Subgroup.normalClosure {r})).prod ρ)) :
    ∃ F : Finset (FreeGroup (Fin k)),
      Subgroup.normalClosure (↑F : Set (FreeGroup (Fin k))) =
        (QuotientGroup.mk' (Subgroup.normalClosure {r})).ker ⊓ ρ.ker := by
  classical
  let X := FreeGroup (Fin k)
  let K₀ : Subgroup X := Subgroup.normalClosure {r}
  let q := QuotientGroup.mk' K₀
  let f := q.prod ρ
  have hk : f.ker = q.ker ⊓ ρ.ker := by ext w; exact Prod.ext_iff
  have hqr : q r = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (by simp))
  have hL : ∀ s : Q, ∃ x : X, f x = (1, s) := fun s => hf (1, s)
  choose l hl using hL
  have hql (s : Q) : q (l s) = 1 := congrArg Prod.fst (hl s)
  have hρl (s : Q) : ρ (l s) = s := congrArg Prod.snd (hl s)
  let a (i : Fin k) : X := FreeGroup.of i * (l (ρ (FreeGroup.of i)))⁻¹
  let c := FreeGroup.lift a
  have hρa (i : Fin k) : ρ (a i) = 1 := by simp [a, hρl]
  have hρc : ρ.comp c = 1 := by ext i; simp [c, hρa]
  have hqc : q.comp c = q := by ext i; simp [c, a, hql]
  let table (p : Q × Q) := l p.1 * l p.2 * (l (p.1 * p.2))⁻¹
  let commute (p : Fin k × Q) := a p.1 * l p.2 * (l p.2 * a p.1)⁻¹
  let rels : Set X := {c r} ∪ Set.range table ∪ Set.range commute
  have hfin : rels.Finite := ((finite_singleton _).union (finite_range table)).union
    (finite_range commute)
  let K := Subgroup.normalClosure rels
  let π := QuotientGroup.mk' K
  have hsub : K ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rw [hk]
    rintro x ((h | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · obtain rfl := mem_singleton_iff.mp h
      exact ⟨(DFunLike.congr_fun hqc r).trans hqr, DFunLike.congr_fun hρc r⟩
    · exact ⟨by
        change q (l p.1 * l p.2 * (l (p.1 * p.2))⁻¹) = 1
        rw [q.map_mul, q.map_mul, q.map_inv, hql, hql, hql, inv_one, mul_one, mul_one],
        by change ρ (table p) = 1; simp [table, hρl]⟩
    · exact ⟨by change q (commute p) = 1; simp [commute, hql],
        by change ρ (commute p) = 1; simp [commute, hρl, hρa]⟩
  have rel_eq (x : X) (hx : x ∈ rels) : π x = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hx)
  have hmul (s t : Q) : π (l s) * π (l t) = π (l (s*t)) := by
    apply mul_inv_eq_one.mp
    simpa only [table, π.map_mul, π.map_inv] using
      rel_eq (table (s,t)) (Or.inl (Or.inr ⟨(s,t), rfl⟩))
  let σ : Q →* X ⧸ K :=
    { toFun := fun s => π (l s)
      map_one' := by
        have h := hmul 1 1
        rw [mul_one] at h
        exact mul_left_cancel (h.trans (mul_one _).symm)
      map_mul' := fun s t => (hmul s t).symm }
  let η := π.comp c
  have hcomm (s : Q) (x : X) : Commute (η x) (σ s) := by
    have hc : Subgroup.closure (Set.range (@FreeGroup.of (Fin k))) ≤
        (Subgroup.centralizer {σ s}).comap η := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      change η (FreeGroup.of i) ∈ Subgroup.centralizer {σ s}
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      obtain rfl := mem_singleton_iff.mp hz
      change π (l s) * π (c (FreeGroup.of i)) = π (c (FreeGroup.of i)) * π (l s)
      rw [show c (FreeGroup.of i) = a i by simp [c]]
      symm
      apply mul_inv_eq_one.mp
      simpa only [commute, π.map_mul, π.map_inv] using
        rel_eq (commute (i,s)) (Or.inr ⟨(i,s), rfl⟩)
    rw [FreeGroup.closure_range_of] at hc
    exact ((Subgroup.mem_centralizer_iff.mp (hc (Subgroup.mem_top x))) _
      (mem_singleton _)).symm
  let ψ : X →* X ⧸ K :=
    { toFun := fun x => η x * σ (ρ x)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [map_mul]
        calc
          η x * η y * (σ (ρ x) * σ (ρ y)) =
              η x * (η y * σ (ρ x)) * σ (ρ y) := by simp only [mul_assoc]
          _ = η x * σ (ρ x) * (η y * σ (ρ y)) := by
            rw [(hcomm (ρ x) y).eq]; simp only [mul_assoc] }
  have hψ : ψ = π := by
    ext i
    change π (c (FreeGroup.of i)) * π (l (ρ (FreeGroup.of i))) = π (FreeGroup.of i)
    simp [c, a, mul_assoc]
  have hηr : η r = 1 := rel_eq (c r) (Or.inl (Or.inl rfl))
  have hle : f.ker ≤ K := by
    intro x hx
    have hxq : x ∈ K₀ := by
      have : x ∈ q.ker := (hk ▸ hx).1
      exact (QuotientGroup.eq_one_iff _).mp (show q x = 1 from this)
    have hη : K₀ ≤ η.ker :=
      Subgroup.normalClosure_le_normal (by simpa [Set.singleton_subset_iff] using hηr)
    have hxη : η x = 1 := hη hxq
    have hxρ : ρ x = 1 := (hk ▸ hx).2
    apply (QuotientGroup.eq_one_iff _).mp
    calc
      π x = ψ x := DFunLike.congr_fun hψ.symm x
      _ = 1 := by change η x * σ (ρ x) = 1; simp [hxη, hxρ]
  refine ⟨hfin.toFinset, ?_⟩
  change Subgroup.normalClosure (↑hfin.toFinset : Set X) = q.ker ⊓ ρ.ker
  rw [hfin.coe_toFinset, ← hk]
  exact le_antisymm hsub hle

private def HasSeparatingQuotient (k : ℕ) : Prop :=
  ∀ W : Finset (FreeGroup (Fin k)), (∀ w ∈ W, w ≠ 1) →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsSimpleGroup Q),
      Subgroup.center Q = ⊥ ∧
      ∃ ρ : FreeGroup (Fin k) →* Q, Function.Surjective ρ ∧ ∀ w ∈ W, ρ w ≠ 1

private theorem h2_of_separating_quotients
    (hquot : ∀ k : ℕ, 2 ≤ k → HasSeparatingQuotient k) : OMA.R_mo_141190_R1.H2 := by
  classical
  intro k hk A B hA hB hpA hpB
  apply marked_partition_of_local_copies A B hB hpB
  apply local_copy_of_cylinder_copies _ A hA hpA
  intro r hr D hD hpD
  obtain ⟨W, hW, hWD⟩ := neighborhood_contains_word_cylinder hD.isOpen hpD
  obtain ⟨Q, GQ, FQ, SQ, hZ, ρ, hρ, hρW⟩ := hquot k hk (insert r W) (by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | h
    · exact hr
    · exact hW w h)
  have hρr : ρ r ≠ 1 := hρW r (Finset.mem_insert_self r W)
  let q := QuotientGroup.mk' (Subgroup.normalClosure ({r} : Set (FreeGroup (Fin k))))
  have hqr : q r = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (by simp))
  have hf := prod_surjective_of_simple q ρ (QuotientGroup.mk'_surjective _) hρ hqr hρr
  obtain ⟨F, hF⟩ := finite_normal_generators_for_diagonal r ρ hf
  obtain ⟨V, hV, hVW, hpV, he⟩ :=
    cylinder_copy_of_quotient hZ ρ hρ hρr W
      (fun w h => hρW w (Finset.mem_insert_of_mem h)) F hF
  exact ⟨V, hV, hVW.trans hWD, hpV, he⟩

end MarkedGroupReplication

private theorem mo141190_h2 : OMA.R_mo_141190_R1.H2 := by
  apply MarkedGroupReplication.h2_of_separating_quotients
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 :=
    ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  exact MarkedGroupSimpleQuotients.separate_in_PSL m
    (MarkedGroupSimpleQuotients.rational_marking_injective m)

theorem OMA.solution : type_of% @OMA.S_mo_141190.main :=
  OMA.R_mo_141190_R1.main mo141190_h1 mo141190_h2
