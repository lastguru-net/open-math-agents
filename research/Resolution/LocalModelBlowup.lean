import research.Resolution.ExtendStalkIdeal
import research.Resolution.RegularLocalSurfaceDomination

/-! A single global blowup suffices for dominating a prescribed proper birational model
of one of the local rings by normal refinements. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Scheme.IdealSheafData
universe u

/-- An ideal nonzero at one stalk of an integral scheme has dense complementary open. -/
theorem dense_compl_support_of_ne_zero_stalk {X : Scheme.{u}} [IsIntegral X]
    (I : X.IdealSheafData) (x : X) (ne : I.stalkIdeal x ≠ ⊥) : Dense (I.support.compl : Set X) := by
  let q : Spec (X.presheaf.stalk x) := ⟨⊥, Ideal.isPrime_bot⟩
  apply IsOpen.dense (Opens.isOpen _)
  refine ⟨X.fromSpecStalk x q,?_⟩
  change X.fromSpecStalk x q ∉ I.support
  intro h
  have hq : q ∈ (I.comap (X.fromSpecStalk x)).support := by rwa [support_comap]
  rw [comap_fromSpecStalk_eq_specIdealSheaf, ← SetLike.mem_coe, specIdealSheaf_support] at hq
  exact ne (bot_unique hq)

/-- Given a proper birational model of the local ring at a point, choose a single global
proper birational blowup. Every normal proper birational local model factoring through
the restriction of this blowup dominates the prescribed model. -/
theorem global_blowup_for_local_model {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [QuasiSeparatedSpace X] (x : X) {M : Scheme.{u}} [IsIntegral M]
    (q : M ⟶ Spec (X.presheaf.stalk x)) [IsProper q] (bir : Scheme.BirationalOver q (𝟙 _)) :
    ∃ (I : X.IdealSheafData) (B : Scheme.{u}) (h : B ⟶ Spec (X.presheaf.stalk x)) (g : B ⟶ blowUp I),
      IsIntegral (blowUp I) ∧ IsProper (blowUpπ I) ∧ Scheme.BirationalOver (blowUpπ I) (𝟙 _) ∧
      IsPullback g h (blowUpπ I) (X.fromSpecStalk x) ∧
      ∀ {T : Scheme.{u}} [IsIntegral T] (p : T ⟶ B) [IsProper (p ≫ h)],
        Scheme.BirationalOver (p ≫ h) (𝟙 _) → (∀ t : T, IsIntegrallyClosed (T.presheaf.stalk t)) →
        ∃ r : T ⟶ M, IsProper r ∧ Scheme.BirationalOver r (𝟙 _) ∧ (r ≫ q) = (p ≫ h) := by
  let A : Type u := X.presheaf.stalk x
  have dom : IsDomain A := inferInstanceAs (IsDomain (X.presheaf.stalk x))
  let L := FractionRing A
  let fieldL : Field L := inferInstanceAs (Field (FractionRing A))
  have alg : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  obtain ⟨v,_,hv⟩ := @genericPoint_on_birationalModel A _ dom M _ q bir L fieldL _ _
  obtain ⟨J,nonzero,_,lift⟩ := exists_ideal_dominating_proper_model (IsFractionRing.injective A L) q v hv
  let I := (specIdealSheaf J).map (X.fromSpecStalk x)
  have eq : I.stalkIdeal x = J := stalkIdeal_map_fromSpecStalk x J
  have good := integral_blowup_of_dense_complement I (dense_compl_support_of_ne_zero_stalk I x
    (eq.trans_ne nonzero))
  have := flat_fromSpecStalk x
  have isbl : IsBlowUp (I.comap (X.fromSpecStalk x)) (affineBlowupMap J) := by
    rw [comap_fromSpecStalk_eq_specIdealSheaf,eq]
    exact affineBlowupMap_isBlowUp J
  obtain ⟨g,square⟩ := (blowUp.isBlowUp I).exists_isPullback_of_flat (X.fromSpecStalk x) isbl
  refine ⟨I,_,_,g,good.1,blowUp.isProper_π I,good.2,square,?_⟩
  intro T it p pp bp normal
  obtain ⟨e,compat⟩ := exists_fraction_generic_equiv (A := A) (p ≫ affineBlowupMap J) bp L
  obtain ⟨r,_,er⟩ := lift _ e compat normal (principal_at_stalk_of_blowup J p)
  have : IsProper (r ≫ q) := er ▸ pp
  exact ⟨r,IsProper.of_comp r q,birational_over_of_composite r q bir (er ▸ bp),er⟩

end Resolution.Lipman
