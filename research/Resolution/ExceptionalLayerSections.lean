import research.Resolution.ExceptionalCotangent

/-! Identification of sections of all successive exceptional layers. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
  Scheme.IdealSheafData Opposite
universe u
variable {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A] [IsNoetherianRing A]

/-- The actual global sections of the sheaf of functions on the
(n+1)-st thickening vanishing on the n-th one give the graded piece
of the maximal ideal as an A-module. -/
theorem exceptional_layer_sections (k : Type u) [Field k] [Algebra k A] [Algebra.EssFiniteType k A]
    (dim : ringKrullDim A = 2) (rat : NormalModelH1Vanishes A) (n : ℕ) :
    let I := maximalIdeal A
    let p := affineBlowupMap I
    let J := extendedBaseIdeal p (I^(n+1))
    let j := inclusion (extendedBaseIdeal_mono p (Ideal.pow_le_pow_right (I := I) (Nat.le_succ n)))
    let K := kernel (modulePullback j (globalCoefficient J.subscheme (J.subschemeι.appTop.hom.comp (baseToGlobal p))))
    let L : Ideal (A ⧸ I^(n+1)) := (I^n).map (Ideal.Quotient.mk _)
    Nonempty (K.obj.obj (op (⊤ : J.subscheme.Opens)) ≃ₗ[A] ↥L) := by
  intro I p J j K L
  obtain ⟨e,eq,ker⟩ := rational_exceptional_graded_sections k dim rat
  let a := J.subschemeι.appTop.hom.comp (baseToGlobal p)
  obtain ⟨F,_⟩ := ideal_sections_of_quotient_presentation j a (I^(n+1)) (e (n+1)) (eq (n+1)) L (ker n)
  exact ⟨F⟩

end Resolution.Lipman
