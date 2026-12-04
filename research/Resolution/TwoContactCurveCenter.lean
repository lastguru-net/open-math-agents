import research.Resolution.PolynomialContactCompletion
import research.Resolution.PersistentMixedPointCurve
import research.Resolution.TwoContactCurveImprovement
import research.Resolution.TwoDirectionPointBlowup
import research.Resolution.SmoothCoverCurveOrigin

/-! Two transverse polynomial contact equations algebraize the curve of
a persistent mixed point sequence. The original cover admits a smooth
equimultiple curve center at the origin and two monic blowup charts. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.ContactSurface IsLocalRing MvPowerSeries Matrix
open scoped Matrix
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => MvPowerSeries (Fin 3) k

/-- Two independent polynomial contacts determine the whole formal base
curve, for any smooth equimultiple formal curve cut out by two parameters. -/
theorem contact_equations_generate_curve (m : ℕ) (pos : m≠0) (g H K : A)
    (hH : H∈Ideal.derivativeIter k (m-1) (Ideal.span {g})) (hK : K∈Ideal.derivativeIter k (m-1) (Ideal.span {g}))
    (ind : linearRow (H:S) ⨯₃ linearRow (K:S)≠0) (x y : S)
    (prime : (Ideal.span {x,y}).IsPrime) (along : (g:S)∈Ideal.span {x,y}^m) :
    (Ideal.span {H,K}).map (algebraMap A S)=Ideal.span {x,y} := by
  let J := Ideal.span {x,y}
  have zero {w : S} (hw : w∈J) : constantCoeff w=0 := by
    have mem := le_maximalIdeal prime.ne_top hw
    rwa [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not] at mem
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  exact span_pair_of_independent_linear_parts x y (H:S) (K:S) (zero (Ideal.subset_span (by simp)))
    (zero (Ideal.subset_span (by simp))) (polynomial_contact_in_formal_center m pos g H J along hH)
    (polynomial_contact_in_formal_center m pos g K J along hK) ind

/-- A permissible center at the original point, certified on the actual
algebraic cover. Both generators give monic charts of its blowup and their
opens cover it. The center is smooth on a neighborhood of the point. -/
def HasTwoContactCurveBlowup (p : ℕ) (g F H K : A) : Prop :=
  let I := Ideal.span {H,K}
  let G := coverPolynomial p g F
  let π := AdjoinRoot.mk G
  let i := AdjoinRoot.of G
  ∃ d z : A, MvPolynomial.constantCoeff d≠0 ∧ HasSmoothCoverCurveOrigin p I d z G ∧
    IsMonicCurveChart p I H g F d z ∧ IsMonicCurveChart p I K g F d z ∧ ImprovesOnTwoCurveCharts p g F H K d z ∧
    let J := ordinateCurveIdeal I d z
    let dirs : Set (AdjoinRoot G) := {i H,i K}
    let U := Ideal.span (insert (π (Polynomial.C d*Polynomial.X+Polynomial.C z)) dirs)
    Polynomial.C d^p*G∈J^p ∧ J.map π=U ∧ ∀ x : AlgebraicGeometry.affineBlowUp U, ∃ v : dirs,
      x∈(AlgebraicGeometry.affineBlowUp.chart U ⟨v,Ideal.subset_span (Set.mem_insert_of_mem _ v.2)⟩).opensRange

/-- A persistent rational point path in the third chart produces an actual
permissible algebraic curve on the original hypersurface. The two polynomial
base equations may be chosen before the path and both base slopes may move. -/
theorem two_contact_curve_of_point_path [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (g F H K : A) (hH : H∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g}))
    (hK : K∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g})) (ind : linearRow (H:S) ⨯₃ linearRow (K:S)≠0)
    (a : ℕ → Fin 3 → k) (M W t : ℕ → S) (startM : M 0=(g:S)) (startW : W 0=(F:S))
    (lin : ∀ n, subst (pointVariable 2 (a n)) (M n)=X 2^(p-1)*M (n+1))
    (con : ∀ n, subst (pointVariable 2 (a n)) (W n)=X 2^p*(W (n+1)+(t n)^p-M (n+1)*t n)) :
    HasTwoContactCurveBlowup p g F H K := by
  obtain ⟨x,y,b,prime,line,order,power⟩ := persistent_mixed_point_curve p a M W t lin con
  rw [startM] at order power
  rw [startW] at power
  have hp := (Fact.out : p.Prime).one_lt
  let I := Ideal.span {H,K}
  let J := Ideal.span {x,y}
  have extI : I.map (algebraMap A S)=J := contact_equations_generate_curve (p-1) (by omega) g H K hH hK ind x y prime order
  have origin : I≤RingHom.ker MvPolynomial.constantCoeff := by
    intro w hw
    have mem := Ideal.mem_map_of_mem (algebraMap A S) hw
    rw [extI] at mem
    have m := le_maximalIdeal prime.ne_top mem
    rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not] at m
    change constantCoeff (w:S)=0 at m
    rwa [← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe] at m
  obtain ⟨q,maximal,above,reg,dim⟩ := regular_polynomial_curve_origin I origin (extI ▸ line)
  obtain ⟨d,z,unit,L,C⟩ := polynomial_mixed_ordinate_descent p I g F b (extI ▸ prime.isRadical) (extI ▸ order) (extI ▸ power)
  obtain ⟨ambient,ideal,cover⟩ := mixed_curve_blowup A p g F H K d z L C
  have nz : d≠0 := by intro eq; exact unit (eq ▸ map_zero MvPolynomial.constantCoeff)
  refine ⟨d,z,unit,smooth_cover_curve_origin I d z _ p (by omega) ambient unit q above reg dim,
    monic_curve_chart_away p I H g F d z (Ideal.subset_span (by simp)) nz L C,
    monic_curve_chart_away p I K g F d z (Ideal.subset_span (by simp)) nz L C,
    two_contact_curve_improves p g F H K d z hH hK nz L C,ambient,ideal,cover⟩

end Resolution.ArtinSchreier
