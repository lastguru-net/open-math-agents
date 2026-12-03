import research.Resolution.ExceptionalLinePrimes
import research.Resolution.ExceptionalResidueFinite
import research.Resolution.PolynomialResidueDegreeSum

/-! Total residue degree on the exceptional double line, over the ground
field, without choosing an algebraic closure. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries

variable (k : Type*) [Field k]

/-- A polynomial of degree d cuts out at most d exceptional points on the
line, even when counted with their actual residue degrees. -/
theorem degree_sum_on_exceptional_line (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    {ι : Type*} (z : ι → PrimeSpectrum (surfaceChart k F)) (distinct : Function.Injective z)
    (through : ∀ i, surfaceChartMap k F (parameter k) ∈ (z i).asIdeal)
    (h : Polynomial k) (nh : h ≠ 0) (killed : ∀ i, lineChartMap k F h ∈ (z i).asIdeal) :
    ∃ _ : Fintype ι, Fintype.card ι ≤ h.natDegree ∧
      ∑ i, residueMapDegree (chartFieldMap k F (z i).asIdeal) ≤ h.natDegree := by
  let D := surfaceChart k F
  let P (i : ι) := (z i).asIdeal
  let K (i : ι) := (P i).ResidueField
  let j := lineChartMap k F
  let φ (i : ι) := chartFieldMap k F (P i)
  let f (i : ι) := (algebraMap D (K i)).comp j
  have max (i : ι) : (P i).IsMaximal := by
    apply maximal_of_nonzero_line_contraction k F initial (P i) (through i)
    intro eq
    exact nh (Ideal.mem_bot.mp (eq.le (show h ∈ (P i).comap j from killed i)))
  let q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have tq : truncTotal 3 F = q.equation := by simpa [q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by simp [q,planeConic]
  have finite (i : ι) : (φ i).Finite := (finite_exceptional_residue k F q tq nz (P i) (through i)).2
  have sur (i : ι) : Function.Surjective (f i) := by
    intro x
    obtain ⟨d,rfl⟩ := (P i).algebraMap_residueField_surjective x
    obtain ⟨a,ha⟩ := polynomial_on_double_line k F initial d
    refine ⟨a,Eq.symm (sub_eq_zero.mp ?_)⟩
    change algebraMap D (K i) d - algebraMap D (K i) (j a) = 0
    rw [← map_sub,Ideal.algebraMap_residueField_eq_zero]
    exact ha (P i) (through i)
  have ker (i : ι) : RingHom.ker (f i) = (P i).comap j :=
    Ideal.ext fun x => Ideal.algebraMap_residueField_eq_zero
  have different : Function.Injective fun i => RingHom.ker (f i) := by
    intro i l eq
    have same := (ker i).symm.trans (eq.trans (ker l))
    apply distinct
    apply PrimeSpectrum.ext
    exact le_antisymm ((exceptional_line_comap_le_iff k F initial _ _ (through i) (through l)).mp same.le)
      ((exceptional_line_comap_le_iff k F initial _ _ (through l) (through i)).mp same.ge)
  apply finite_polynomial_residue_maps K φ finite f _ sur different h nh
  · intro i
    exact Ideal.algebraMap_residueField_eq_zero.mpr (killed i)
  · intro i a
    exact (RingHom.congr_fun (lineChartMap_value k F (P i)) (Polynomial.C a)).trans (by simp [φ])

end Resolution.Lipman.FormalPointChart
