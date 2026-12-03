import research.Resolution.ClosedDoubleLineCubic
import research.Resolution.DoubleLineFiberInfinity

/-! Singular scheme points of the full exceptional fiber of a formal
surface double point with double-line tangent. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
variable (k : Type*) [Field k]

/-- A singular point of the point blowup lying over the center. -/
def SingularOnFiber (F : Series k) (p : affineBlowUp (surfaceCenterIdeal k F)) : Prop :=
  surfaceCenterIdeal k F ≤ (affineBlowUp.π _ p).asIdeal ∧
    ¬ IsRegularLocalRing ((affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p)

private theorem first_chart_over (F : Series k) (z : PrimeSpectrum (surfaceChart k F)) :
    surfaceCenterIdeal k F ≤ (affineBlowUp.π _ (coordinateChart k F 0 z)).asIdeal ↔
      surfaceChartMap k F (parameter k) ∈ z.asIdeal := by
  rw [parameter,surfaceChartMap_coeff]
  exact over_center_on_chart _ (centerCoordinate k F 0) z

/-- The singular points on the entire exceptional fiber form a finite set of
cardinality at most three. Their degrees on the disjoint finite-coordinate
and infinite-coordinate parts of the fiber have sum at most three. -/
theorem finite_singular_double_line_fiber [PerfectField k] (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    let S := {z : PrimeSpectrum (surfaceChart k F) //
      surfaceChartMap k F (parameter k) ∈ z.asIdeal ∧ ¬ IsRegularLocalRing (chartStalk k F z)}
    let I := {z : PrimeSpectrum (secondSurfaceChart k F) //
      SingularOnFiber k F (coordinateChart k F 1 z) ∧ coordinateChart k F 1 z ∉ (coordinateChart k F 0).opensRange}
    ∃ (_ : Fintype S) (_ : Fintype I) (points : Finset (affineBlowUp (surfaceCenterIdeal k F))),
      (∀ p, p ∈ points ↔ SingularOnFiber k F p) ∧ points.card ≤ 3 ∧
      (∑ z : S, residueMapDegree (chartFieldMap k F z.val.asIdeal)) +
      (∑ z : I, residueMapDegree (chartFieldMap k (oppositeEquation k F) (oppositePoint k F z.val).asIdeal)) ≤ 3 := by
  classical
  intro S I
  let h := exceptionalCubic k F
  obtain ⟨nh,deg,criterion⟩ := singular_locus_exceptional_cubic k F initial
  change h.natDegree ≤ 3 at deg
  change h ≠ 0 at nh
  have finite := degree_sum_on_exceptional_line k F initial (Subtype.val : S → _) Subtype.val_injective
    (fun z => z.property.1) h nh (fun z => (criterion z.val z.property.1).mp z.property.2)
  let : Fintype S := finite.choose
  have count := finite.choose_spec
  have atInf (z : I) := outside_first_chart_at_infinity k F initial z.val z.property.1.1 z.property.2
  let : Subsingleton I := ⟨fun z w => Subtype.ext (infinity_point_unique k F initial _ _ (atInf z).1 (atInf w).1)⟩
  let : Fintype I := Fintype.ofFinite I
  have infCount : Fintype.card I ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have infDegree (z : I) : residueMapDegree (chartFieldMap k (oppositeEquation k F)
      (oppositePoint k F z.val).asIdeal) = 1 := by
    let φ := chartFieldMap k (oppositeEquation k F) (oppositePoint k F z.val).asIdeal
    let := φ.toAlgebra
    exact Module.finrank_of_bijective_algebraMap (atInf z).2
  have bound : h.natDegree + Fintype.card I ≤ 3 := by
    cases isEmpty_or_nonempty I with
    | inl empty =>
      have := Fintype.card_eq_zero_iff.mpr empty
      omega
    | inr inhabited =>
      let z := inhabited.some
      have sing : ¬ IsRegularLocalRing (secondChartStalk k F z.val) := z.property.1.2
      have zero := (singular_second_chart_iff k F initial z.val (atInf z).1).mp sing
      change h.coeff 3 = 0 at zero
      have ne : h.natDegree ≠ 3 := by
        intro eq
        exact Polynomial.leadingCoeff_ne_zero.mpr nh (by simpa only [Polynomial.leadingCoeff,eq] using zero)
      omega
  let a : S → affineBlowUp (surfaceCenterIdeal k F) := fun z => coordinateChart k F 0 z.val
  let b : I → affineBlowUp (surfaceCenterIdeal k F) := fun z => coordinateChart k F 1 z.val
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  refine ⟨inferInstance,inferInstance,A ∪ B,?_,?_,?_⟩
  · intro p
    simp only [A,B,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨z,rfl⟩ | ⟨z,rfl⟩)
      · exact ⟨(first_chart_over k F z.val).mpr z.property.1,z.property.2⟩
      · exact z.property.1
    · intro hp
      by_cases first : p ∈ (coordinateChart k F 0).opensRange
      · obtain ⟨z,rfl⟩ := first
        exact Or.inl ⟨⟨z,(first_chart_over k F z).mp hp.1,hp.2⟩,rfl⟩
      · obtain ⟨z,rfl⟩ := (double_line_fiber_cover k F initial p hp.1).resolve_left first
        exact Or.inr ⟨⟨z,hp,first⟩,rfl⟩
  · have ac : A.card ≤ Fintype.card S := Finset.card_image_le
    have bc : B.card ≤ Fintype.card I := Finset.card_image_le
    exact (Finset.card_union_le A B).trans ((Nat.add_le_add (ac.trans count.1) bc).trans bound)
  · simpa only [infDegree,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using
      (Nat.add_le_add_right count.2 (Fintype.card I)).trans bound

end Resolution.Lipman.FormalPointChart
