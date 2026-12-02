import research.Resolution.ResidualBaseChange
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.Algebra

/-! On a Noetherian affine open, the sections of an invertible ideal form a
projective module. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
universe u

private theorem projective_of_regular_generator {R : Type u} [CommRing R] (I : Ideal R) (r : R)
    (reg : r ∈ nonZeroDivisors R) (gen : I = Ideal.span {r}) : Module.Projective R I := by
  have hr : r ∈ I := gen ▸ Ideal.subset_span (Set.mem_singleton r)
  let m : R →ₗ[R] I := LinearMap.toSpanSingleton R I ⟨r,hr⟩
  have inj : Function.Injective m := by
    intro a b h
    have e : (a-b)*r = 0 := by
      rw [sub_mul,sub_eq_zero]; exact congrArg Subtype.val h
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp reg).2 _ e)
  have onto : Function.Surjective m := by
    intro s
    obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp (show s.val ∈ Ideal.span {r} from gen ▸ s.property)
    exact ⟨d,Subtype.ext (by change d*r = s.val; rw [hd,mul_comm])⟩
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective m ⟨inj,onto⟩)

theorem projective_ideal_on_affine {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (inv : I.IsInvertible) (V : X.affineOpens) : Module.Projective Γ(X,V.val) (I.ideal V) := by
  let R : Type u := Γ(X,V.val)
  let J := I.ideal V
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian V
  have : Module.FinitePresentation R J := Module.finitePresentation_of_finite R J
  apply Module.projective_of_localization_maximal' (Rₚ := fun P _ => Localization.AtPrime P)
    (Mₚ := fun P _ => J.map (algebraMap R (Localization.AtPrime P))) (fun P _ => Algebra.idealMap (Localization.AtPrime P) J)
  intro P hP
  let y : PrimeSpectrum R := ⟨P,hP.isPrime⟩
  let x := V.property.fromSpec y
  have hx : x ∈ V.val := by rw [← SetLike.mem_coe,← V.property.range_fromSpec]; exact Set.mem_range_self y
  let _ := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) P := V.property.isLocalization_stalk' y hx
  let e := IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk x) (Localization.AtPrime P)
  obtain ⟨r,reg,eq⟩ := inv.exists_mem_nonZeroDivisors_stalkIdeal_eq_span x
  rw [stalkIdeal_eq_map_germ I V hx,← TopCat.Presheaf.stalk_open_algebraMap X.presheaf ⟨x,hx⟩] at eq
  have key : e.toRingHom.comp (algebraMap R (X.presheaf.stalk x)) = algebraMap R (Localization.AtPrime P) :=
    RingHom.ext e.commutes
  have reg' : e r ∈ nonZeroDivisors (Localization.AtPrime P) := by
    rw [← MulEquivClass.map_nonZeroDivisors e]
    exact ⟨r,reg,rfl⟩
  apply projective_of_regular_generator _ (e r) reg'
  rw [← key,← Ideal.map_map,eq,Ideal.map_span,Set.image_singleton]
  rfl

end Resolution.Lipman
