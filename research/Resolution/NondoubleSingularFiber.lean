import research.Resolution.ConicCoordinateSwap
import research.Resolution.CoordinateChartOverlap
import research.Resolution.SingularExceptionalResidue

/-! Singular points of the entire exceptional fiber when the original
tangent conic is not a double line. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k] [PerfectField k]

omit [PerfectField k] in
private theorem swapped_singular_point (F : Series k) (i : Fin 3) (z : PrimeSpectrum (coordinateChartRing k F i))
    (hp : SingularOnFiber k F (coordinateChart k F i z)) :
    surfaceChartMap k (swappedEquation k i F) (parameter k) ∈ (swappedPoint k F i z).asIdeal ∧
      ¬ IsRegularLocalRing (chartStalk k (swappedEquation k i F) (swappedPoint k F i z)) := by
  obtain ⟨e⟩ := swapped_chart_stalk_equiv k F i z
  exact ⟨through_swapped_chart k F i z hp.1,fun reg => hp.2 (IsRegularLocalRing.of_ringEquiv e.symm)⟩

/-- Every singular point on the full exceptional fiber determines a rational
radical direction. Its nonzero coordinates give precisely the charts containing
that scheme point. -/
theorem nondouble_singular_direction_on_fiber (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nd : ¬ q.IsDoubleLine)
    (p : affineBlowUp (surfaceCenterIdeal k F)) (hp : SingularOnFiber k F p) :
    ∃ w : Fin 3 → k, w ≠ 0 ∧ w ∈ q.form.radical ∧ ∀ j, p ∈ (coordinateChart k F j).opensRange ↔ w j ≠ 0 := by
  obtain ⟨i,z,rfl⟩ := exists_coordinate_chart k F p
  obtain ⟨mem,sing⟩ := swapped_singular_point k F i z hp
  have nd' := q.swapFirst_nondouble i nd
  obtain ⟨_,r,s,center,rad,_⟩ := nondouble_singular_exceptional_point k (swappedEquation k i F) (q.swapFirst i)
    (q.swapFirst_tangent i F initial) ((q.swapFirst i).planeConic_ne_zero_of_nondouble nd') nd' (swappedPoint k F i z) mem sing
  let w := TernaryConicCoefficients.swapVector i (![1,r,s] : Fin 3 → k)
  have wi : w i = 1 := by
    change (![1,r,s] : Fin 3 → k) (Equiv.swap 0 i i) = 1
    rw [Equiv.swap_apply_right]
    rfl
  exact ⟨w,fun eq => one_ne_zero (wi.symm.trans (congrFun eq i)),q.radical_of_swapFirst i _ rad,
    fun j => mem_chart_at_swapped_center k F i z r s center j⟩

/-- A good coordinate of the tangent conic selects a chart containing
every singular point on the blowup over the center. -/
theorem singular_in_good_chart (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (i : Fin 3) (good : GoodConicCoordinate q.form (LinearMap.proj i))
    (p : affineBlowUp (surfaceCenterIdeal k F)) (hp : SingularOnFiber k F p) : p ∈ (coordinateChart k F i).opensRange := by
  obtain ⟨w,nw,rad,charts⟩ := nondouble_singular_direction_on_fiber k F q initial (good_coordinate_excludes_double_line good) p hp
  exact (charts i).mpr (good_coordinate_nonzero_at_singular_vector (by simp) good nw rad)

/-- There is at most one singular scheme point on the whole exceptional
fiber of a nondouble tangent conic. -/
theorem nondouble_singular_fiber_unique (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nd : ¬ q.IsDoubleLine)
    {p y : affineBlowUp (surfaceCenterIdeal k F)} (hp : SingularOnFiber k F p) (hy : SingularOnFiber k F y) :
    p = y := by
  obtain ⟨v,nv,rv,charts⟩ := nondouble_singular_direction_on_fiber k F q initial nd p hp
  obtain ⟨i,z,hz⟩ := exists_coordinate_chart k F p
  have vi := (charts i).mp (show p ∈ (coordinateChart k F i).opensRange from ⟨z,hz⟩)
  have good := good_coordinate_of_nonzero_at_singular_vector q.form nd rv (x := LinearMap.proj i) vi
  obtain ⟨w,hw⟩ := singular_in_good_chart k F q initial i good y hy
  subst p
  subst y
  obtain ⟨mz,sz⟩ := swapped_singular_point k F i z hp
  obtain ⟨mw,sw⟩ := swapped_singular_point k F i w hy
  have nd' := q.swapFirst_nondouble i nd
  have eq := nondouble_exceptional_point_unique k _ (q.swapFirst i) (q.swapFirst_tangent i F initial)
    ((q.swapFirst i).planeConic_ne_zero_of_nondouble nd') nd' (swappedPoint k F i z) (swappedPoint k F i w) mz mw sz sw
  exact congrArg (fun v => coordinateChart k F i v) (PrimeSpectrum.comap_injective_of_surjective
    (swappedChartEquiv k F i).symm.toRingHom (swappedChartEquiv k F i).symm.surjective eq)

/-- A singular point in any chart has a quadratic strict-transform equation
over the same field, with the new first coordinate good for its tangent conic. -/
theorem nondouble_successor_on_fiber (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nd : ¬ q.IsDoubleLine)
    (p : affineBlowUp (surfaceCenterIdeal k F)) (hp : SingularOnFiber k F p) :
    let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
    ∃ (i : Fin 3) (r s : k) (H : Series k) (next : TernaryConicCoefficients k),
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series k ⧸ Ideal.span {H})) ∧
      formalBlowupSubstitution k (shear k r s (swappedEquation k i F)) = X 0^2*H ∧
      truncTotal 3 H = next.equation ∧ GoodConicCoordinate next.form (LinearMap.proj 0) := by
  obtain ⟨i,z,rfl⟩ := exists_coordinate_chart k F p
  obtain ⟨mem,sing⟩ := swapped_singular_point k F i z hp
  have nd' := q.swapFirst_nondouble i nd
  obtain ⟨r,s,H,next,_,⟨D⟩,chart,tangent,_,good⟩ := nondouble_singular_successor k _ (q.swapFirst i)
    (q.swapFirst_tangent i F initial) ((q.swapFirst i).planeConic_ne_zero_of_nondouble nd') nd' (swappedPoint k F i z) mem sing
  obtain ⟨e⟩ := swapped_chart_stalk_equiv k F i z
  obtain ⟨C⟩ := completion_local_equiv e
  exact ⟨i,r,s,H,next,⟨C.trans D⟩,chart,tangent,good⟩

end Resolution.Lipman.FormalPointChart
