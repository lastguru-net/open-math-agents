import research.Resolution.FactorialSurfaceModels
import research.Resolution.AffineProjectiveClosure
import research.Resolution.AffineSpaceResolution
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Resolving finite-type affine birational modifications of smooth factorial surfaces. -/
noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory
universe u

/-- A finite-type affine algebra that embeds over the base in the fraction
field of a smooth factorial surface has a resolution. The morphism to the
surface may have exceptional curves and need not be proper. -/
theorem hasResolution_affine_surface_modification {A B k : Type u} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [IsNoetherianRing A] [Field k] [PerfectField k]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] (s : Spec (.of A) ⟶ Spec (.of k))
    [Smooth s] (dim : ringKrullDim A ≤ 2) (v : B →+* FractionRing A) (inj : Function.Injective v)
    (base : v.comp (algebraMap A B) = algebraMap A (FractionRing A)) :
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ s) := by
  have : IsDomain B := inj.isDomain v
  obtain ⟨M,im,q,j,pq,oj,dj,eq⟩ := Resolution.exists_proper_compactification_over_affine A B
  let g := Spec.map (CommRingCat.ofHom v)
  have : IsDominant g := by
    constructor
    change DenseRange (PrimeSpectrum.comap v)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,(RingHom.injective_iff_ker_eq_bot _).mp inj]
    exact bot_le
  have w : ((g ≫ j) ≫ q) = Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) := by
    rw [Category.assoc,eq,← Spec.map_comp,← CommRingCat.ofHom_comp,base]
  have bir := birational_over_affine_of_fraction_point q (FractionRing A) (g ≫ j) w
  have res := hasResolution_factorial_surface_model s dim q bir
  rw [← eq,Category.assoc]
  exact Resolution.hasResolution_of_smooth_pullback k j (q ≫ s) res

/-- Every finitely generated algebra between the affine plane and its function
field, and hence every affine line cylinder on such a surface, admits a
proper smooth birational model over a perfect field. -/
theorem hasResolution_plane_modification_cylinder (k : Type u) [Field k] [PerfectField k]
    (B : Subalgebra (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)))
    (fg : B.FG) :
    let A := MvPolynomial (Fin 2) k
    let s := Spec.map (CommRingCat.ofHom (algebraMap k A))
    let t := Spec.map (CommRingCat.ofHom (algebraMap A B))
    Scheme.HasResolution ((𝔸(PUnit.{u+1}; Spec (.of B)) ↘ Spec (.of B)) ≫ t ≫ s) := by
  intro A s t
  have : Algebra.FiniteType A B := (Subalgebra.fg_iff_finiteType B).mp fg
  have sm : Smooth s := by
    rw [show s = _ from rfl,HasRingHomProperty.Spec_iff (P := @Smooth),RingHom.Smooth]
    have hs : Algebra.Smooth k A := ⟨inferInstance,inferInstance⟩
    convert! hs
    exact Algebra.algebra_ext _ _ (fun _ => rfl)
  have dim : ringKrullDim A ≤ 2 := by
    change ringKrullDim (MvPolynomial (Fin 2) k) ≤ 2
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  exact Resolution.hasResolution_affineSpace PUnit.{u+1} (t ≫ s)
    (hasResolution_affine_surface_modification s dim B.val.toRingHom Subtype.val_injective
      (RingHom.ext (fun _ => rfl)))

end Resolution.Lipman
