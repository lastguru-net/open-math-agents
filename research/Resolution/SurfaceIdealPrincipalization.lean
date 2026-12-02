import research.Resolution.TotalResidualColength
import research.Resolution.NormalSurfacePoint

/-! Principalization by finitely many point blowups on a normal integral
Noetherian scheme, for ideals supported at closed regular surface points
(Stacks Project, Tag 0AHH). -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
universe u

private theorem principalize_from_chain {S : Scheme.{u}} (m : ℕ∞) :
    ∀ (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
      (q : X ⟶ S) (_ : NormalPointBlowups (𝟙 S) q)
      (_ : ∀ t : X, IsIntegrallyClosed (X.presheaf.stalk t))
      (I : X.IdealSheafData) [Fintype I.support]
      (_ : ∀ y ∈ I.support, IsClosed ({y} : Set X))
      (_ : ∀ y ∈ I.support, IsRegularLocalRing (X.presheaf.stalk y))
      (_ : ∀ y ∈ I.support, ringKrullDim (X.presheaf.stalk y) = 2)
      (_ : (∑ y : I.support, stalkColength I y.val) = m),
      ∃ (Y : Scheme.{u}) (h : Y ⟶ X), IsIntegral Y ∧ IsProper h ∧ IsDominant h ∧
        NormalPointBlowups (𝟙 S) (h ≫ q) ∧ (I.comap h).IsInvertible := by
  classical
  induction m using (wellFounded_lt (α := ℕ∞)).induction with
  | h m ih =>
    intro X _ _ _ q chain normal I _ closed reg dim size
    by_cases nonempty : Nonempty I.support
    · let x : I.support := nonempty.some
      let cx := closed x.val x.property
      let C := vanishingIdeal (⟨{x.val},cx⟩ : Closeds X)
      let p := blowUpπ C
      have := reg x.val x.property
      have dx := dim x.val x.property
      obtain ⟨integ,proper,dominant,norm⟩ := normal_surface_point_blowup normal x.val cx dx
      have : IsLocallyNoetherian (blowUp C) := LocallyOfFiniteType.isLocallyNoetherian p
      have : CompactSpace (blowUp C) := QuasiCompact.compactSpace_of_compactSpace p
      have nextChain : NormalPointBlowups (𝟙 S) (p ≫ q) := chain.step normal x.val cx dx
      obtain ⟨G,E,factor,invE,points,finite,decrease⟩ :=
        point_blowup_decreases_total_colength I closed reg dim x
      obtain ⟨Y,h,integralY,properH,dominantH,chainY,invG⟩ :=
        ih _ (decrease.trans_eq size) (blowUp C) (p ≫ q) nextChain norm G
          (fun z hz => (points z hz).1) (fun z hz => (points z hz).2.1) (fun z hz => (points z hz).2.2) rfl
      refine ⟨Y,h ≫ p,integralY,?_,?_,?_,?_⟩
      · infer_instance
      · infer_instance
      · rwa [Category.assoc]
      · rw [comap_comp,← factor,ideal_comap_product]
        exact invG.mul (invertible_comap_of_dominant h invE)
    · have empty : I.support = ⊥ := Closeds.ext (Set.eq_empty_iff_forall_notMem.mpr
        (fun y hy => nonempty ⟨⟨y,hy⟩⟩))
      have topI := (support_eq_bot_iff I).mp empty
      refine ⟨X,𝟙 X,inferInstance,inferInstance,inferInstance,?_,?_⟩
      · rwa [Category.id_comp]
      · rw [comap_id,topI]
        exact isInvertible_top

/-- An ideal supported at finitely many closed regular two-dimensional
points becomes invertible after a finite sequence of blowups at such points. -/
theorem principalize_finite_surface_ideal {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] (normal : ∀ t : X, IsIntegrallyClosed (X.presheaf.stalk t))
    (I : X.IdealSheafData) [Fintype I.support]
    (closed : ∀ y ∈ I.support, IsClosed ({y} : Set X))
    (reg : ∀ y ∈ I.support, IsRegularLocalRing (X.presheaf.stalk y))
    (dim : ∀ y ∈ I.support, ringKrullDim (X.presheaf.stalk y) = 2) :
    ∃ (Y : Scheme.{u}) (h : Y ⟶ X), IsIntegral Y ∧ IsProper h ∧ IsDominant h ∧
      NormalPointBlowups (𝟙 X) h ∧ (I.comap h).IsInvertible := by
  obtain ⟨Y,h,i,p,d,seq,invI⟩ := principalize_from_chain _ X (𝟙 X) .start normal I closed reg dim rfl
  exact ⟨Y,h,i,p,d,by simpa only [Category.comp_id] using seq,invI⟩

end Resolution.Lipman
