import research.Resolution.CurveCenterLocalOrder
import research.Resolution.RationalExceptionalSpecialization

/-! The prime of the formal coordinate curve u₁=u₂=0, its quotient, and
saturation of its ordinary powers by every denominator at the generic point. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries

variable {k : Type*} [Field k]

def coordinateCurveIdeal (k : Type*) [Field k] : Ideal (MvPowerSeries (Fin 3) k) :=
  Ideal.span {X 0,X 1}

/-- Restrict a power series to the third axis. -/
def coordinateCurveRestriction (k : Type*) [Field k] : MvPowerSeries (Fin 3) k →+* PowerSeries k :=
  constantCoeff.comp collectThirdRingEquiv.toRingHom

private theorem curveIdeal_collected :
    (coordinateCurveIdeal k).map collectThirdRingEquiv.toRingHom =
      Ideal.span (Set.range (X : Fin 2 → MvPowerSeries (Fin 2) (PowerSeries k))) := by
  rw [coordinateCurveIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  have lift (i : Fin 3) := (collected_parameters (k := k)).2 i
  change Ideal.span {collectThirdRingEquiv (X 0),collectThirdRingEquiv (X 1)}=_
  rw [lift,lift]
  congr 1
  ext a
  constructor
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem coordinateCurveIdeal_pow_iff (n : ℕ) (f : MvPowerSeries (Fin 3) k) :
    f ∈ (coordinateCurveIdeal k)^n ↔ (n:ℕ∞) ≤ (collectThirdRingEquiv f).order := by
  rw [← mem_span_range_X_pow_iff_le_order,← curveIdeal_collected,← Ideal.map_pow]
  constructor
  · exact fun h => Ideal.mem_map_of_mem _ h
  · intro h
    obtain ⟨s,hs,eq⟩ := (Ideal.mem_map_iff_of_surjective _ collectThirdRingEquiv.surjective).mp h
    exact collectThirdRingEquiv.injective eq ▸ hs

theorem coordinateCurveRestriction_kernel :
    RingHom.ker (coordinateCurveRestriction k)=coordinateCurveIdeal k := by
  ext f
  change constantCoeff (collectThirdRingEquiv f)=0 ↔ _
  rw [← pow_one (coordinateCurveIdeal k),coordinateCurveIdeal_pow_iff,← mem_span_range_X_pow_iff_le_order,pow_one]
  constructor
  · exact mem_span_range_X_of_constantCoeff_eq_zero
  · have le : Ideal.span (Set.range (X : Fin 2 → MvPowerSeries (Fin 2) (PowerSeries k))) ≤ RingHom.ker constantCoeff := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact constantCoeff_X _
    exact fun h => le h

instance coordinateCurveIdeal_isPrime : (coordinateCurveIdeal k).IsPrime :=
  coordinateCurveRestriction_kernel (k := k) ▸ RingHom.ker_isPrime _

/-- The center is the formal line in the remaining parameter. -/
def coordinateCurveQuotient : (MvPowerSeries (Fin 3) k ⧸ coordinateCurveIdeal k) ≃+* PowerSeries k := by
  have onto : Function.Surjective (coordinateCurveRestriction k) := by
    intro a
    refine ⟨collectThirdRingEquiv.symm (C a),?_⟩
    change constantCoeff (collectThirdRingEquiv (collectThirdRingEquiv.symm (C a)))=a
    rw [RingEquiv.apply_symm_apply,constantCoeff_C]
  exact (Ideal.quotEquivOfEq coordinateCurveRestriction_kernel.symm).trans
    (RingHom.quotientKerEquivOfSurjective onto)

/-- Clearing a factor with nonzero constant coefficient cannot raise a
series into a higher parameter-ideal power. The coefficient ring may be
any domain. -/
private theorem cancel_transverse_factor {σ A : Type*} [Finite σ] [CommRing A] [IsDomain A]
    (a b : MvPowerSeries σ A) (unitAtGeneric : constantCoeff a≠0) (n : ℕ)
    (bound : (n:ℕ∞) ≤ (a*b).order) : (n:ℕ∞) ≤ b.order := by
  let K := FractionRing A
  let ι := algebraMap A K
  have inj : Function.Injective ι := IsFractionRing.injective A K
  let I := Ideal.span (Set.range (X : σ → MvPowerSeries σ K))
  have unit : IsUnit (map ι a) := isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_map]
    exact isUnit_iff_ne_zero.mpr (fun z => unitAtGeneric (inj (z.trans (map_zero ι).symm))))
  have mem : map ι a * map ι b ∈ I^n := by
    rw [← map_mul]
    exact (mem_span_range_X_pow_iff_le_order n _).mpr (bound.trans (le_order_map ι))
  have ord := (mem_span_range_X_pow_iff_le_order n _).mp ((I^n).unit_mul_mem_iff_mem unit |>.mp mem)
  apply le_order
  intro u lt
  have zero := coeff_of_lt_order (lt.trans_le ord)
  rw [coeff_map] at zero
  exact inj (zero.trans (map_zero ι).symm)

theorem coordinateCurveIdeal_cancel (n : ℕ) {a b : MvPowerSeries (Fin 3) k}
    (outside : a ∉ coordinateCurveIdeal k) (multiple : a*b ∈ (coordinateCurveIdeal k)^n) :
    b ∈ (coordinateCurveIdeal k)^n := by
  have nz : constantCoeff (collectThirdRingEquiv a) ≠ 0 := by
    change a ∉ RingHom.ker (coordinateCurveRestriction k)
    rwa [coordinateCurveRestriction_kernel]
  rw [coordinateCurveIdeal_pow_iff,map_mul] at multiple
  exact (coordinateCurveIdeal_pow_iff n b).mpr (cancel_transverse_factor _ _ nz n multiple)

end Resolution.ArtinSchreier
