import research.Resolution.FormalExceptionalConic
import research.Resolution.FormalChartResidue
import Mathlib.RingTheory.Jacobson.Ring

/-! A closed exceptional point of a formal double point has a finite residue
field, although its blowup chart need not be of finite type over the field. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries

variable (k : Type*) [Field k]
set_option backward.isDefEq.respectTransparency false

private theorem finite_of_plane_surjection {L : Type*} [Field L] (φ : k →+* L)
    (g : Plane k →+* L) (onConstants : ∀ a, g (MvPolynomial.C a) = φ a)
    (surj : Function.Surjective g) : φ.Finite := by
  let : Algebra k L := φ.toAlgebra
  let g' : Plane k →ₐ[k] L := { g with commutes' := onConstants }
  let : Algebra.FiniteType k L := Algebra.FiniteType.of_surjective g' surj
  exact finite_of_finite_type_of_isJacobsonRing k L

/-- At every closed exceptional point the residue field is generated as a
field algebra by the two direction coordinates, and is finite over the base. -/
theorem finite_exceptional_residue (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (p : Ideal (surfaceChart k F)) [p.IsMaximal] (through : surfaceChartMap k F (parameter k) ∈ p) :
    Function.Surjective ((chartValue k F p).comp (planeMap k)) ∧ (chartFieldMap k F p).Finite := by
  let D := surfaceChart k F
  let f := surfaceChartMap k F
  let t := f (parameter k)
  let π := Ideal.Quotient.mk (Ideal.span {t})
  let j := (chartValue k F p).comp (planeMap k)
  obtain ⟨E,hE⟩ := exceptional_conic_equiv k F q initial nz
  have onto : Function.Surjective j := by
    intro x
    obtain ⟨d,rfl⟩ := p.algebraMap_residueField_surjective x
    obtain ⟨b,hb⟩ := E.surjective (π d)
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective b
    have eq : π (f (planeMap k P)) = π d := (hE P).symm.trans hb
    have mem := (Ideal.span_singleton_le_iff_mem p).mpr through (Ideal.Quotient.eq.mp eq)
    refine ⟨P, ?_⟩
    change algebraMap D p.ResidueField (f (planeMap k P)) = algebraMap D p.ResidueField d
    rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
    exact mem
  exact ⟨onto,finite_of_plane_surjection k (chartFieldMap k F p) j
    (fun a => by simp [j,planeMap,fromPoly,chartFieldMap,chartValue]) onto⟩

end Resolution.Lipman.FormalPointChart
