import research.Resolution.SingularExceptionalResidue
import research.Resolution.FormalConicTermination

/-! Termination on the chosen affine chart of a nondouble conic. The centers
are scheme points, and only the initial equation comes with a tangent conic. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k] [PerfectField k]

/-- A chain of exceptional points in the indicated affine charts of a
normal formal surface of multiplicity two, starting with a nondouble conic,
contains a regular point. At a rational center the next equation is the
strict transform in the recentered coordinates. -/
theorem nondouble_chart_sequence_reaches_regular (F : ℕ → Series k)
    (q₀ : TernaryConicCoefficients k) (tangent₀ : truncTotal 3 (F 0) = q₀.equation)
    (nonzero₀ : planeConic q₀.xx q₀.xy q₀.xz q₀.yy q₀.yz q₀.zz ≠ 0) (nd₀ : ¬ q₀.IsDoubleLine)
    (domain : ∀ i, IsDomain (Surface k (F i))) [IsIntegrallyClosed (Surface k (F 0))]
    (z : ∀ i, PrimeSpectrum (surfaceChart k (F i)))
    (through : ∀ i, surfaceChartMap k (F i) (parameter k) ∈ (z i).asIdeal)
    (step : ∀ i r s, (z i).asIdeal.comap (surfaceChartMap k (F i)) = centerAt k r s →
      formalBlowupSubstitution k (shear k r s (F i)) = X 0^2*F (i+1)) :
    ∃ n, IsRegularLocalRing (chartStalk k (F n) (z n)) := by
  by_contra noneRegular
  have singular (i : ℕ) : ¬ IsRegularLocalRing (chartStalk k (F i) (z i)) := fun h => noneRegular ⟨i,h⟩
  have cones (n : ℕ) : ∃ q : TernaryConicCoefficients k, truncTotal 3 (F n) = q.equation ∧
      planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 ∧ ¬ q.IsDoubleLine := by
    induction n with
    | zero => exact ⟨q₀,tangent₀,nonzero₀,nd₀⟩
    | succ i ih =>
      obtain ⟨q,tangent,nz,nd⟩ := ih
      obtain ⟨r,s,H,next,center,_,eqH,tanH,nzH,good⟩ :=
        nondouble_singular_successor k (F i) q tangent nz nd (z i) (through i) (singular i)
      have uniq := (shiftedConic k q r s).exists_unique_formal_chart_transform
        (trunc_shear_of_tangent k (F i) q r s tangent)
      have eq := uniq.unique (step i r s center) eqH
      exact ⟨next,eq ▸ tanH,nzH,good_coordinate_excludes_double_line good⟩
  choose q tangent nz nd using cones
  have points (i : ℕ) : ∃ r s : k,
      (z i).asIdeal.comap (surfaceChartMap k (F i)) = centerAt k r s ∧ ![1,r,s] ∈ (q i).form.radical := by
    obtain ⟨_,r,s,above,rad,_⟩ := nondouble_singular_exceptional_point k (F i) (q i)
      (tangent i) (nz i) (nd i) (z i) (through i) (singular i)
    exact ⟨r,s,above,rad⟩
  choose r s center rad using points
  let w (i : ℕ) : Fin 3 → k := ![1,r i,s i]
  have nw (i : ℕ) : w i ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  apply no_infinite_nondouble_conic_sequence k F q w tangent nz domain (nd 0) one_ne_zero nw rad
  intro i _
  simpa [w] using step i (r i) (s i) (center i)

end Resolution.Lipman.FormalPointChart
