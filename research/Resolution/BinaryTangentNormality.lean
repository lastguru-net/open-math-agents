import research.Resolution.BinaryTangentSurface
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! A nondegenerate binary quadratic relation inside a normal local domain
forces divisibility of one parameter by the other. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart.BinaryQuadratic
universe u v
open scoped Polynomial
variable {k : Type u} [Field k] (q : BinaryQuadratic k)

/-- If two elements of a normal domain satisfy a nondegenerate binary
quadratic equation over a subfield, the first is divisible by the second
whenever the second is nonzero. -/
theorem dvd_of_zero {A : Type v} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra k A]
    (nd : q.disc ≠ 0) {y z : A} (hz : z ≠ 0) (eq : q.eval y z = 0) : z ∣ y := by
  let a := algebraMap k A q.a
  let b := algebraMap k A q.b
  let c := algebraMap k A q.c
  change a*y^2+b*y*z+c*z^2 = 0 at eq
  by_cases az : q.a = 0
  · have bz : q.b ≠ 0 := by intro h; exact nd (by simp [disc,az,h])
    have u : IsUnit b := (isUnit_iff_ne_zero.mpr bz).map (algebraMap k A)
    have za : a = 0 := by simp [a,az]
    rw [za,zero_mul,zero_add] at eq
    have e : b*y+c*z = 0 := (mul_eq_zero.mp (show (b*y+c*z)*z = 0 by linear_combination eq)).resolve_right hz
    obtain ⟨v,hv⟩ := u
    refine ⟨-(↑v⁻¹ : A)*c,?_⟩
    rw [← hv] at e
    have neg : (v : A)*y = -(c*z) := eq_neg_of_add_eq_zero_left e
    calc
      y = (↑v⁻¹ : A)*((v : A)*y) := by simp [← mul_assoc]
      _ = _ := by rw [neg]; ring
  let L := FractionRing A
  let f := algebraMap A L
  have inj := IsFractionRing.injective A L
  have nz : f z ≠ 0 := fun h => hz (inj (h.trans (map_zero f).symm))
  let t := f (a*y)/f z
  have root : t^2+f b*t+f (a*c) = 0 := by
    have eqL := congrArg f eq
    simp only [map_add,map_mul,map_pow,map_zero] at eqL
    have tz : t * f z = f a * f y := (div_mul_cancel₀ (f (a*y)) nz).trans (map_mul f a y)
    have mulzero : (t^2+f b*t+f (a*c))*(f z)^2 = 0 := by
      calc
        _ = (t*f z)^2+f b*(t*f z)*f z+f (a*c)*(f z)^2 := by ring
        _ = 0 := by rw [tz,map_mul f a c]; linear_combination f a * eqL
    exact (mul_eq_zero.mp mulzero).resolve_right (pow_ne_zero 2 nz)
  have integral : IsIntegral A t := by
    refine ⟨Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C (a*c),
      (Polynomial.isMonicOfDegree_add_add_two b (a*c)).monic,?_⟩
    change Polynomial.aeval t (Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C (a*c)) = 0
    simpa only [map_add,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C] using root
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral integral
  have relation : a*y = z*r := by
    apply inj
    change f (a*y) = f (z*r)
    rw [map_mul f z r,mul_comm (f z) (f r)]
    exact ((eq_div_iff nz).mp hr).symm
  have unit : IsUnit a := (isUnit_iff_ne_zero.mpr az).map (algebraMap k A)
  obtain ⟨v,hv⟩ := unit
  refine ⟨(↑v⁻¹ : A)*r,?_⟩
  rw [← hv] at relation
  calc
    y = (↑v⁻¹ : A)*((v : A)*y) := by simp [← mul_assoc]
    _ = _ := by rw [relation]; ring

end Resolution.Lipman.FormalPointChart.BinaryQuadratic
