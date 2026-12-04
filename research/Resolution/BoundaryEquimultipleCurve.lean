import research.Resolution.RationalMixedCurveCenter
import research.Resolution.NormalPointSequence
import research.Resolution.CurveCenterLocalOrder

/-! The small-abscissa, gamma-one alternative in terms of actual
hypersurface equations. At height one a formally smooth equimultiple
curve exists at every sufficiently late point. At greater height the
coefficients eventually admit full exceptional divisions of any size. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.PointTransform

/-- After a formal change of parameters, the curve is given by the two
transverse base parameters and the translated ordinate. Its defining
ideal has quotient a one-variable power series ring. -/
def PointEquation.HasFormalEquimultipleCurve {p : ℕ} (s : PointEquation p) : Prop :=
  ∃ (e : MvPowerSeries (Fin 3) s.K ≃ₐ[s.K] MvPowerSeries (Fin 3) s.K) (b : MvPowerSeries (Fin 3) s.K),
    X (1:Fin 3) ∣ b ∧ HasCurveCenterOrder p 2 (e s.M) (e s.F+b^p-e s.M*b)

/-- The order along the entire curve, measured in the ambient local
ring at each prime, is exactly p. -/
theorem PointEquation.HasFormalEquimultipleCurve.local_order {p : ℕ} [Fact p.Prime] {s : PointEquation p}
    (h : s.HasFormalEquimultipleCurve) :
    ∃ (e : MvPowerSeries (Fin 3) s.K ≃ₐ[s.K] MvPowerSeries (Fin 3) s.K) (b : MvPowerSeries (Fin 3) s.K),
      X (1:Fin 3) ∣ b ∧ ∀ (P : Ideal (MvPowerSeries (Fin 3) s.K)) [P.IsPrime], X 0 ∈ P → X 2 ∈ P →
        let L := Localization.AtPrime (P.comap (Polynomial.evalRingHom 0))
        let f := algebraMap _ L (coverPolynomial p (e s.M) (e s.F+b^p-e s.M*b))
        f ∈ (IsLocalRing.maximalIdeal L)^p ∧ f ∉ (IsLocalRing.maximalIdeal L)^(p+1) := by
  obtain ⟨e,b,divides,along⟩ := h
  exact ⟨e,b,divides,fun P _ x0 x2 => along.local_order (Fact.out : p.Prime).one_lt P x0 x2⟩

namespace BoundaryPoint
variable {p : ℕ} [Fact p.Prime]

/-- Every equation on an infinite rational tail has a smooth formal
curve with constant multiplicity p, for mixed as well as pure covers. -/
theorem equimultiple_curve_of_rational_tail (s : ℕ → BoundaryPoint p) (D : ℝ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (j : ℕ)
    (two : ∀ n, (s (j+n)).three=false) (rat : ∀ n, q (j+n)=1) :
    ∀ n, (s (j+n)).equation.HasFormalEquimultipleCurve := by
  let seq n := (s (j+n)).equation
  let deg n := q (j+n)
  have line (n) : (seq n).Step (seq (n+1)) (deg n) := by
    have h := step (j+n)
    simp only [Step,(two n),show (s (j+n+1)).three=false from two (n+1),Bool.false_eq_true,if_false] at h
    exact h.2
  obtain ⟨M,F,a,eq,steps⟩ := point_equation_rational_tail seq deg line 0 (fun n _ => rat n)
  obtain ⟨b,curves⟩ := rational_mixed_curve_center p a M F steps
  intro n
  change (seq n).HasFormalEquimultipleCurve
  rw [show seq n=(seq 0).withCoefficients (M n) (F n) by simpa only [zero_add] using eq n]
  exact ⟨_,b n,curves n⟩

/-- An infinite sequence in (6.39) at gamma one yields either formal
equimultiple curves at height one, or arbitrarily high common factors in
the actual linear and constant coefficients at every sufficiently late stage. -/
theorem small_abscissa_curve_or_scalings (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets) (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N)
    (one : ∀ i, (s i).gamma D=1) (initial : (s 0).SmallAbscissa D) :
    (D=1 ∧ ∃ j, (∀ n, q (j+n)=1 ∧ (s (j+n)).equation.HasFormalEquimultipleCurve) ∧
        HasBoundaryArcDiagram s (s j).equation.K) ∨
      (1<D ∧ ∀ r : ℕ, ∃ N, ∀ i ≥ N, (r:ℝ) ≤ (s i).d ∧
        (X (1:Fin 3))^(r*(p-1)) ∣ (s i).equation.M ∧ (X (1:Fin 3))^(r*p) ∣ (s i).equation.F) := by
  obtain ⟨low,j,stable,alt⟩ := small_abscissa_residue_alternative s D q step prep offsets integral one initial
  rcases low.eq_or_lt with one|high
  · rcases alt with ⟨rat,arc⟩|⟨_,⟨a,ha⟩,_⟩
    · have curves := equimultiple_curve_of_rational_tail s D q step j (fun n => (stable n).1) rat
      exact Or.inl ⟨one.symm,j,fun n => ⟨rat n,curves n⟩,arc⟩
    rw [← one] at ha
    have eq : p=p*a+1 := by exact_mod_cast (show (p:ℝ)=p*a+1 by simpa using ha)
    have multiple : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p a)).mp (eq ▸ dvd_rfl)
    exact ((Fact.out : p.Prime).not_dvd_one multiple).elim
  · exact Or.inr ⟨high,ordinary_tail_has_scalings s D q step prep j (fun n => (stable n).1)
        (fun n => (stable n).2.1) (by exact_mod_cast high)⟩

end BoundaryPoint
end Resolution.ArtinSchreier
