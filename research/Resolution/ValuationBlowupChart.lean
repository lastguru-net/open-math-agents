import research.Resolution.MonicCoverChartCover
import Mathlib.RingTheory.Valuation.ValuationRing

/-! Following a valuation through any prescribed open covering of an
actual affine blowup by standard charts. -/

noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
variable {A V : Type u} [CommRing A] [CommRing V] [IsDomain V] [ValuationRing V]

/-- A valuation lifts over the blowup of a finitely generated ideal as
soon as the ideal has nonzero image. -/
theorem valuation_lift_blowup (I : Ideal A) (T : Finset A) (gen : Ideal.span (T : Set A) = I)
    (β : A →+* V) (non : ∃ a ∈ T, β a ≠ 0) :
    ∃ l : Spec (.of V) ⟶ affineBlowUp I, l ≫ affineBlowUp.π I = Spec.map (CommRingCat.ofHom β) := by
  classical
  obtain ⟨b,hb,bn⟩ := non
  obtain ⟨a,ha,maximal⟩ := T.exists_max_image (fun i => Ideal.span {β i}) ⟨b,hb⟩
  have ma : a ∈ I := gen ▸ Ideal.subset_span ha
  have image : I.map β = Ideal.span {β a} := by
    apply le_antisymm
    · rw [← gen,Ideal.map_span,Ideal.span_le]
      rintro _ ⟨i,hi,rfl⟩
      exact maximal i hi (Ideal.mem_span_singleton_self _)
    · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem β ma)
  have nz : β a ≠ 0 := by
    intro za
    have mem := maximal b hb (Ideal.mem_span_singleton_self _)
    have h := Ideal.mem_span_singleton.mp mem
    rw [za,zero_dvd_iff] at h
    exact bn h
  let lift := affineBlowUpAlgebra.lift β ma (mem_nonZeroDivisors_of_ne_zero nz) image
  let j : I := ⟨a,ma⟩
  refine ⟨Spec.map (CommRingCat.ofHom lift) ≫ affineBlowUp.chart I j,?_⟩
  rw [Category.assoc,affineBlowUp.chart_π,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (affineBlowUpAlgebra.lift_comp_algebraMap β ma (mem_nonZeroDivisors_of_ne_zero nz) image)

/-- The image of the closed point of a valuation ring selects one
chart in any covering family. The ring map from that chart extends β. -/
theorem valuation_selects_chart {ι : Type*} (I : Ideal A) (T : Finset A)
    (gen : Ideal.span (T : Set A) = I) (β : A →+* V) (non : ∃ a ∈ T, β a ≠ 0)
    (a : ι → I) (cover : ∀ x : affineBlowUp I, ∃ j, x ∈ (affineBlowUp.chart I (a j)).opensRange) :
    ∃ j, ∃ γ : affineBlowUpAlgebra I (a j) →+* V, γ.comp (algebraMap A _) = β := by
  obtain ⟨l,over⟩ := valuation_lift_blowup I T gen β non
  obtain ⟨j,hj⟩ := cover (l (closedPoint V))
  let u := affineBlowUp.chart I (a j)
  have inc : Set.range l ⊆ Set.range u := by
    rintro _ ⟨x,rfl⟩
    exact ((specializes_closedPoint x).map l.continuous).mem_open u.opensRange.isOpen hj
  let w := IsOpenImmersion.lift u l inc
  let γ := Spec.preimage w
  have fac : CommRingCat.ofHom (algebraMap A (affineBlowUpAlgebra I (a j))) ≫ γ = CommRingCat.ofHom β := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,← affineBlowUp.chart_π,← Category.assoc]
    exact (congrArg (fun x => x ≫ affineBlowUp.π I) (IsOpenImmersion.lift_fac u l inc)).trans over
  exact ⟨j,γ.hom,congrArg CommRingCat.Hom.hom fac⟩

end Resolution
