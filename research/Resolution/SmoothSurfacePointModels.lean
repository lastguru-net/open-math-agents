import research.Resolution.RegularLocalSurfaceDomination
import research.Resolution.SmoothPullbackResolution

/-! Smooth models built by finite sequences of closed regular surface point blowups. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
universe u

/-- Blowing up closed regular surface points on a smooth variety over a
perfect field preserves smoothness along the entire sequence. -/
theorem smooth_point_blowup_sequence {k : Type u} [Field k] [PerfectField k]
    {S X Y : Scheme.{u}} [CompactSpace X] {q : X ⟶ S} {h : Y ⟶ S}
    (seq : NormalPointBlowups q h) (s : S ⟶ Spec (.of k)) (sm : Smooth (q ≫ s)) :
    CompactSpace Y ∧ Smooth (h ≫ s) := by
  induction seq with
  | start => exact ⟨inferInstance,sm⟩
  | @step B p earlier _ _ normal x closed _ dim ih =>
    let C := vanishingIdeal (⟨{x},closed⟩ : Closeds B)
    let f := blowUpπ C
    let t := (f ≫ p) ≫ s
    have := ih.1
    have bs := ih.2
    have reg := (Scheme.smooth_iff_isRegular (p ≫ s)).mp bs
    have : IsProper f := blowUp.isProper_π C
    have compact : CompactSpace (blowUp C) := QuasiCompact.compactSpace_of_compactSpace f
    have : LocallyOfFiniteType t := by dsimp only [t]; rw [Category.assoc]; infer_instance
    refine ⟨compact,(Scheme.smooth_iff_isRegular t).mpr ⟨fun z => ?_⟩⟩
    by_cases above : f z = x
    · obtain ⟨w,hw,cw⟩ := isClosed_closure.exists_closed_singleton
        (show (closure ({z} : Set (blowUp C))).Nonempty from ⟨z,subset_closure (Set.mem_singleton _)⟩)
      have zw : z ⤳ w := specializes_iff_mem_closure.mpr hw
      have wx : f w = x := (zw.map f.continuous).mem_closed closed above
      have rw' := (global_point_blowup_regular_over_center x closed dim w cw wx).1
      exact (Scheme.mem_smoothLocus_iff_isRegularAt t z).mp
        (zw.mem_open t.smoothLocus.isOpen ((Scheme.mem_smoothLocus_iff_isRegularAt t w).mpr rw'))
    · have nz : f z ∉ C.support := by
        change f z ∉ (C.support : Set B)
        rwa [coe_support_vanishingIdeal]
      have := stalkMap_isIso_off_blowup_center C z nz
      have : IsRegularLocalRing (B.presheaf.stalk (f z)) := reg.isRegularAt (f z)
      exact IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap z)).commRingCatIsoToRingEquiv

/-- A proper birational model of a smooth variety has a resolution when a
blowup supported on finitely many closed surface points dominates it. -/
theorem hasResolution_of_finite_surface_center {k : Type u} [Field k] [PerfectField k]
    {X M : Scheme.{u}} [IsIntegral X] [CompactSpace X] [IsIntegral M]
    (s : X ⟶ Spec (.of k)) [Smooth s] (f : M ⟶ X) [IsProper f]
    (bir : Scheme.BirationalOver f (𝟙 _)) (I : X.IdealSheafData) [Fintype I.support]
    (closed : ∀ y ∈ I.support, IsClosed ({y} : Set X))
    (dim : ∀ y ∈ I.support, ringKrullDim (X.presheaf.stalk y) = 2)
    (lift : blowUp I ⟶ M) (comm : (lift ≫ f) = blowUpπ I) : Scheme.HasResolution (f ≫ s) := by
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have reg := (Scheme.smooth_iff_isRegular s).mp inferInstance
  have norm (x : X) : IsIntegrallyClosed (X.presheaf.stalk x) := by
    have : IsRegularLocalRing (X.presheaf.stalk x) := reg.isRegularAt x
    exact Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing _
  obtain ⟨Y,iy,g,pg,bg,seq⟩ := dominate_model_from_finite_support_blowup norm f bir I closed
    (fun y _ => reg.isRegularAt y) dim lift comm
  have smooth := (smooth_point_blowup_sequence seq s (by simpa using (inferInstance : Smooth s))).2
  exact ⟨Y,g,iy,pg,by simpa only [Category.assoc] using smooth,bg⟩

end Resolution.Lipman
