import research.Resolution.DoubleLineFiberSuccessor
import research.Resolution.FormalDoubleLineTermination

/-! A singular point of the exceptional double line either passes to a
nondouble conic or admits a normalized strict transform over the *original*
coefficient field, including at infinity. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

/-- A completed local ring presented by a multiplicity-two hypersurface
whose tangent conic is not a double line. -/
def HasNondoubleConicOver (K : Type u) [Field K] (L : Type u) [CommRing L] [IsLocalRing L] : Prop :=
  ∃ (H : Series K) (q : TernaryConicCoefficients K),
    Nonempty (AdicCompletion (maximalIdeal L) L ≃+* (Surface K H)) ∧
    truncTotal 3 H = q.equation ∧ planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 ∧ ¬ q.IsDoubleLine

def HasNondoubleConic (L : Type u) [CommRing L] [IsLocalRing L] : Prop :=
  ∃ (K : Type u) (_ : Field K), HasNondoubleConicOver K L

private theorem conic_nonzero {K : Type*} [Field K] {q : TernaryConicCoefficients K} (zz : q.zz = 1) :
    planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by
  intro zero
  have coeffs := planeConic_coefficients (A := (0 : K)) (B := 0) (C' := 0) (D := 0) (E := 0) (F := 0)
    (zero.trans (by simp [planeConic]))
  exact one_ne_zero (zz.symm.trans coeffs.2.2.2.2.2)

private theorem rational_successor_alternative [PerfectField k] {F : Series k} (v : Option k) (L : Type u) [CommRing L] [IsLocalRing L]
    {H : Series k} {q : TernaryConicCoefficients k}
    (presentation : Nonempty (AdicCompletion (maximalIdeal L) L ≃+* Surface k H))
    (chart : formalBlowupSubstitution k (shear k (v.getD 0) 0 (directionEquation k F v)) = X 0^2 * H)
    (tangent : truncTotal 3 H = q.equation) (yy : q.yy = 0) (yz : q.yz = 0) (zz : q.zz = 1) :
    (∃ (K : Type u) (_ : Field K), PerfectField K ∧ HasNondoubleConicOver K L) ∨ ∃ G : Series k, IsDoubleLineStep k F G v ∧ truncTotal 3 G = (MvPolynomial.X 2)^2 ∧
      Nonempty (AdicCompletion (maximalIdeal L) L ≃+* Surface k G) := by
  by_cases double : q.IsDoubleLine
  · obtain ⟨s,normalized,_,e,_,_⟩ := normalize_persistent_double_line k H q tangent yy yz zz double
    exact Or.inr ⟨shear k 0 s H,⟨H,q,s,chart,tangent,double,rfl⟩,normalized,⟨presentation.some.trans e⟩⟩
  · exact Or.inl ⟨k,inferInstance,inferInstance,H,q,presentation,tangent,conic_nonzero zz,double⟩

/-- This alternative can be iterated without extending the field along
a branch on which the double tangent persists. Each new ring is identified
with the completion of the stalk of the actual point of the full blowup. -/
theorem singular_fiber_alternative_over_perfect_field [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)]
    (p : affineBlowUp (surfaceCenterIdeal k F)) (hp : SingularOnFiber k F p) :
    let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
    (∃ (K : Type u) (_ : Field K), PerfectField K ∧ HasNondoubleConicOver K L) ∨ ∃ (v : Option k) (G : Series k),
      IsDoubleLineStep k F G v ∧ truncTotal 3 G = (MvPolynomial.X 2)^2 ∧
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface k G) := by
  by_cases first : p ∈ (coordinateChart k F 0).opensRange
  · obtain ⟨(z : PrimeSpectrum (surfaceChart k F)),rfl⟩ := first
    have mem := (over_center_on_chart _ (centerCoordinate k F 0) z).mp hp.1
    have through : surfaceChartMap k F (parameter k) ∈ z.asIdeal := by rwa [parameter,surfaceChartMap_coeff]
    obtain ⟨_,_,_,successor⟩ := singular_double_line_successor k F initial
    obtain ⟨H,q,E,_,tangent,_,_,zz,conditional⟩ := successor z through hp.2
    by_cases double : q.IsDoubleLine
    · obtain ⟨_,a,above,_,_,_⟩ := conditional double
      obtain ⟨H',q',M,chart,tan',yy',yz',zz'⟩ := next_equation_on_double_line k F initial a z above hp.2
      exact (rational_successor_alternative k (F := F) (some a) (chartStalk k F z) M chart tan' yy' yz' zz').imp_right
        (fun ⟨G,hG⟩ => ⟨some a,G,hG⟩)
    · exact Or.inl ⟨z.asIdeal.ResidueField,inferInstance,perfect_double_line_residue k F initial z through hp.2,H,q,E,tangent,conic_nonzero zz,double⟩
  · obtain ⟨z,rfl⟩ := (double_line_fiber_cover k F initial p hp.1).resolve_left first
    have above := (outside_first_chart_at_infinity k F initial z hp.1 first).1
    obtain ⟨e⟩ := second_chart_stalk_equiv k F z
    have sing : ¬ IsRegularLocalRing (chartStalk k (oppositeEquation k F) (oppositePoint k F z)) :=
      fun reg => hp.2 (IsRegularLocalRing.of_ringEquiv e.symm)
    obtain ⟨H,q,⟨E⟩,chart,tangent,yy,yz,zz⟩ := next_equation_on_double_line k _ (opposite_double_line_tangent k F initial)
      0 _ above sing
    obtain ⟨M⟩ := completion_local_equiv e
    exact (rational_successor_alternative k (F := F) none (secondChartStalk k F z) ⟨M.trans E⟩
      chart tangent yy yz zz).imp_right (fun ⟨G,hG⟩ => ⟨none,G,hG⟩)

theorem singular_fiber_leaves_or_normalizes [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)]
    (p : affineBlowUp (surfaceCenterIdeal k F)) (hp : SingularOnFiber k F p) :
    let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
    HasNondoubleConic L ∨ ∃ (v : Option k) (G : Series k),
      IsDoubleLineStep k F G v ∧ truncTotal 3 G = (MvPolynomial.X 2)^2 ∧
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface k G) := by
  exact (singular_fiber_alternative_over_perfect_field k F initial p hp).imp_left
    (fun ⟨K,hK,_,h⟩ => ⟨K,hK,h⟩)

end Resolution.Lipman.FormalPointChart
