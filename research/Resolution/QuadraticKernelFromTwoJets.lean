import research.Resolution.WeierstrassPrimeKernel
import research.Resolution.QuadraticHilbertPresentation
import research.Resolution.ConicCoordinateSwap
import research.Resolution.FormalDirectionalCubic
import research.Resolution.FormalDoublePointTangent

/-! Detect a hypersurface of multiplicity two on a complete normal surface
from the first two nonconstant jets. The six coordinate directions used
below work over all fields, including the field of two elements. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing MvPowerSeries FormalPointChart
universe u v
variable {k : Type u} [Field k]

private theorem direction (q : TernaryConicCoefficients k)
    (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) :
    ∃ (i : Fin 3) (r s : k), (shiftedConic k (q.swapFirst i) r s).xx ≠ 0 := by
  by_contra! h
  have a := h 0 0 0
  have b := h 1 0 0
  have c := h 2 0 0
  have d := h 0 1 0
  have e := h 0 0 1
  have f := h 1 0 1
  simp [shiftedConic,TernaryConicCoefficients.swapFirst,TernaryConicCoefficients.form,
    ternaryConic_apply] at a b c d e f
  simp [a,b,c] at d e f
  exact nz (by simp [planeConic,a,b,c,d,e,f])

private theorem axis_ne_zero (F : Series k) (q : TernaryConicCoefficients k)
    (jet : truncTotal 3 F = q.equation) (nz : q.xx ≠ 0) :
    ((finSuccEquiv k 2 F).map (residue (MvPowerSeries (Fin 2) k))) ≠ 0 := by
  let R := MvPowerSeries (Fin 2) k
  let c : R := PowerSeries.coeff 2 (finSuccEquiv k 2 F)
  have idx : (0 : Fin 2 →₀ ℕ).cons 2 = Finsupp.single (0 : Fin 3) 2 := by
    ext i
    fin_cases i <;> simp [Finsupp.cons]
    rfl
  have val : constantCoeff c = q.xx := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (PowerSeries.coeff 2 (finSuccEquiv k 2 F)) = _
    rw [coeff_coeff_finSuccEquiv,idx,coeff_first_square_of_tangent k F q jet]
  have unit : IsUnit c := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (val ▸ nz))
  intro zero
  have z := congrArg (PowerSeries.coeff (R := ResidueField R) 2) zero
  change PowerSeries.coeff 2 ((finSuccEquiv k 2 F).map (residue R)) = PowerSeries.coeff 2 0 at z
  rw [PowerSeries.coeff_map,map_zero] at z
  exact (unit.map (residue R)).ne_zero z

private theorem conic_nonzero_of_order_two (F : Series k) (ord : F.order = 2) :
    let q := quadraticPart k F
    truncTotal 3 F = q.equation ∧ planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by
  let q := quadraticPart k F
  have f2 : F ∈ maximalIdeal (Series k)^2 := by
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order,ord]; rfl
  have jet : truncTotal 3 F = q.equation := truncTotal_eq_quadraticPart k F f2
  change truncTotal 3 F = q.equation ∧ planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0
  refine ⟨jet,?_⟩
  intro zero
  obtain ⟨a,b,c,d,e,f⟩ := planeConic_coefficients
    (zero.trans (by simp [planeConic] : 0 = planeConic (0 : k) 0 0 0 0 0))
  have high := sub_truncTotal_mem_maximalIdeal_pow F 3
  rw [jet] at high
  have h : F ∈ maximalIdeal (Series k)^3 := by simpa [TernaryConicCoefficients.equation,a,b,c,d,e,f] using high
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order,ord] at h
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) h

/-- A two-dimensional domain presented by three formal variables has a
single defining equation of order two when its first jet has dimension
four and its second jet has dimension less than ten. -/
theorem quadratic_kernel_of_two_jets {B : Type v} [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra k B]
    (dim : ringKrullDim B = 2) (f : Series k →ₐ[k] B) (sur : Function.Surjective f)
    (four : Module.finrank k (B ⧸ maximalIdeal B^2) = 4) (small : Module.finrank k (B ⧸ maximalIdeal B^3) < 10) :
    ∃ F : Series k, F.order = 2 ∧ RingHom.ker f = Ideal.span {F} := by
  obtain ⟨F,kill,ord⟩ := exists_order_two_relation f sur four small
  let q := quadraticPart k F
  obtain ⟨jet,nz⟩ := conic_nonzero_of_order_two F ord
  obtain ⟨i,r,s,good⟩ := direction q nz
  let R := MvPowerSeries (Fin 2) k
  let H := (swappedEquation k i).trans (shear k r s)
  let E := (H.trans (finSuccEquiv k 2)).toRingEquiv
  let g := f.toRingHom.comp E.symm.toRingHom
  let scalar := g.comp PowerSeries.C
  let := scalar.toAlgebra
  let φ : PowerSeries R →ₐ[R] B := { g with commutes' := fun _ => rfl }
  have := FormalPointChart.isRegularLocalRing_mvPowerSeries k 2
  have : IsDomain R := Singularity.Algebra.isDomain_of_isRegularLocalRing R
  have : IsIntegrallyClosed R := Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing R
  have : IsAdicComplete (maximalIdeal R) R := by rw [maximalIdeal_eq_span_range_X]; infer_instance
  have upper : ringKrullDim R ≤ 2 := (ringKrullDim_le_spanFinrank_maximalIdeal R).trans
    (Nat.cast_le.mpr (FormalPointChart.spanFinrank_maximalIdeal_mvPowerSeries_le k 2))
  have dz : φ (E F) = 0 := (congrArg f (E.symm_apply_apply F)).trans kill
  have axis := axis_ne_zero (H F) (shiftedConic k (q.swapFirst i) r s)
    (trunc_shear_of_tangent k _ _ r s (q.swapFirst_tangent i F jet)) good
  obtain ⟨G,gen⟩ := principal_kernel_of_distinguished_relation φ (sur.comp E.symm.surjective) (E F)
    dz axis 2 upper dim.ge
  let T := E.symm G
  have copy : (RingHom.ker φ).comap E.toRingHom = RingHom.ker f := by
    ext v
    change f (E.symm (E v)) = 0 ↔ f v = 0
    rw [E.symm_apply_apply]
  have ker : RingHom.ker f = Ideal.span {T} := by
    rw [← copy,gen]
    calc
      _ = (Ideal.span {G}).map E.symm := (Ideal.map_symm E).symm
      _ = _ := by rw [Ideal.map_span,Set.image_singleton]
  have van : f T = 0 := by
    change T ∈ RingHom.ker f
    rw [ker]
    exact Ideal.mem_span_singleton_self T
  have lower := order_ge_two_of_four_first_jets f sur four van
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (ker ▸ (show F ∈ RingHom.ker f from kill))
  have upperT : T.order ≤ F.order := by rw [hb,order_mul]; exact le_self_add
  exact ⟨T,le_antisymm (upperT.trans_eq ord) lower,ker⟩

end Resolution.Lipman
