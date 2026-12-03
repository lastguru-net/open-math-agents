import research.Resolution.ExceptionalDirection
import research.Resolution.ExceptionalResidueFinite
import Mathlib.RingTheory.AdjoinRoot

/-! Residue degree on the affine exceptional line. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries

/-- A field generated as an algebra by a root of a nonzero polynomial
has degree at most the degree of that polynomial. -/
private theorem degree_of_polynomial_surjection {k K : Type*} [Field k] [Field K] [Algebra k K]
    (x : K) (h : Polynomial k) (nz : h ≠ 0) (root : Polynomial.aeval x h = 0)
    (onto : Function.Surjective (Polynomial.aeval (R := k) x)) : Module.finrank k K ≤ h.natDegree := by
  let I := Ideal.span {h}
  let f := Ideal.Quotient.liftₐ I (Polynomial.aeval x) (by
    intro b hb
    exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (Polynomial.aeval x).toRingHom)).mpr root hb)
  have sur : Function.Surjective f := fun y => by
    obtain ⟨b,rfl⟩ := onto y
    exact ⟨Ideal.Quotient.mk I b,rfl⟩
  let : Module.Finite k (Polynomial k ⧸ I) := (AdjoinRoot.powerBasis nz).finite
  exact (LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) sur).trans_eq finrank_quotient_span_eq_natDegree

/-- At a closed point of the double exceptional line, the first ratio alone
generates the residue field. Any nonzero polynomial that vanishes there
bounds the residue degree. -/
theorem degree_on_double_exceptional_line (k : Type*) [Field k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) (p : Ideal (surfaceChart k F)) [p.IsMaximal]
    (through : surfaceChartMap k F (parameter k) ∈ p) (h : Polynomial k) (nh : h ≠ 0)
    (root : (h.map (chartFieldMap k F p)).IsRoot (chartValue k F p (ratio k 1))) :
    let φ := chartFieldMap k F p
    letI := φ.toAlgebra
    letI := φ.toAlgebra.toModule
    Module.finrank k p.ResidueField ≤ h.natDegree := by
  let K := p.ResidueField
  let φ := chartFieldMap k F p
  let : Algebra k K := φ.toAlgebra
  let : Module k K := φ.toAlgebra.toModule
  let v := chartValue k F p
  let r := v (ratio k 1)
  let q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tangent : truncTotal 3 F = q.equation := by simpa [q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by simp [q,planeConic]
  have onto := (finite_exceptional_residue k F q tangent nz p through).1
  have hy : v (ratio k 2) = 0 := exceptional_double_line_coordinate k F initial p through
  let g : Plane k →+* Polynomial k := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X,0]
  have eq : (Polynomial.aeval (R := k) r).toRingHom.comp g = v.comp (planeMap k) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g,planeMap,fromPoly,v,φ,chartValue]
      rfl
    · intro i
      fin_cases i <;> simp [g,planeMap,fromPoly,r,hy]
  have onto' : Function.Surjective (Polynomial.aeval (R := k) r) := by
    intro y
    obtain ⟨b,hb⟩ := onto y
    exact ⟨g b,(RingHom.congr_fun eq b).trans hb⟩
  apply @degree_of_polynomial_surjection k K _ _ φ.toAlgebra r h nh _ onto'
  change Polynomial.eval₂ φ r h = 0
  simpa only [Polynomial.IsRoot,Polynomial.eval_map] using root

end Resolution.Lipman.FormalPointChart
