import research.Resolution.RelativeMixedBlowup

/-! The two charts of the algebraic curve blowup are monic covers on
the actual principal open where the polynomial denominator is nonzero. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable AlgebraicGeometry Polynomial
universe u
/-- The base-direction chart over the principal open D(d), with its
actual divided coefficients and the two coordinate compatibilities. -/
def IsMonicCurveChart {A : Type u} [CommRing A] (p : ℕ) (I : Ideal A) (a M F d z : A) : Prop :=
  let L := Localization.Away d
  let β := algebraMap A L
  let D := affineBlowUpAlgebra (I.map β) (β a)
  let j := algebraMap L D
  let G := coverPolynomial p (β M) (β F)
  let π := AdjoinRoot.mk G
  let H := ordinateCurveIdeal (I.map β) (β d) (β z)
  let B := affineBlowUpAlgebra (H.map π) (π (C (β a)))
  let g := algebraMap (AdjoinRoot G) B
  ∃ m f : D, j (β (d^(p-1)*M))=(j (β a))^(p-1)*m ∧
    j (β (d^p*F-z^p+d^(p-1)*M*z))=(j (β a))^p*f ∧
    ∃ E : B ≃+* AdjoinRoot (coverPolynomial p m f),
      (∀ x : L, E (g (π (C x)))=AdjoinRoot.of (coverPolynomial p m f) (j x)) ∧
      E (g (π (C (β d)*X+C (β z))))=AdjoinRoot.of (coverPolynomial p m f) (j (β a))*AdjoinRoot.root (coverPolynomial p m f)

theorem monic_curve_chart_away {A : Type u} [CommRing A] [IsDomain A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (I : Ideal A) (a M F d z : A) (ha : a∈I) (hd : d≠0)
    (lin : d^(p-1)*M∈I^(p-1)) (con : d^p*F-z^p+d^(p-1)*M*z∈I^p) :
    IsMonicCurveChart p I a M F d z := by
  let L := Localization.Away d
  let β := algebraMap A L
  have inj : Function.Injective β := IsLocalization.injective L (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd))
  let : CharP L p := charP_of_injective_ringHom inj p
  have unit : IsUnit (β d) := IsLocalization.Away.algebraMap_isUnit d
  have l := Ideal.mem_map_of_mem β lin
  have c := Ideal.mem_map_of_mem β con
  rw [Ideal.map_pow] at l c
  simp only [map_add,map_sub,map_mul,map_pow] at l c
  have chart := relative_mixed_blowup_chart p (I.map β) (β a)
    (Ideal.mem_map_of_mem β ha) (β M) (β F) (β z) (β d) unit l c
  obtain ⟨m,f,hm,hf,E,coeff,ord⟩ := chart
  refine ⟨m,f,?_,?_,E,coeff,ord⟩
  · simpa only [map_mul,map_pow] using hm
  · simpa only [map_add,map_sub,map_mul,map_pow] using hf

end Resolution.ArtinSchreier
