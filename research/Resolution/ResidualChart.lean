import research.Resolution.SurfaceChartAlgebra

/-! Equality of the exceptional order on the two parameter charts, and finite
support on a chart after removing that exceptional order (Stacks 0AGT). -/
noncomputable section

namespace Resolution.Lipman

open AlgebraicGeometry ReesAlgebra IsLocalRing
universe u

variable {A : Type u} [CommRing A] {I : Ideal A}

theorem chart_coefficient_injective [IsDomain A] (a : I) (ha : a.val ≠ 0) :
    Function.Injective (coefficientToChart I a) := by
  intro r s h
  have eq := congrArg (surfaceChartEquiv a) h
  rw [surfaceChartEquiv_coeff,surfaceChartEquiv_coeff] at eq
  exact IsLocalization.injective (M := Submonoid.powers a.val) (Localization.Away a.val)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr ha)) (congrArg Subtype.val eq)

theorem isDomain_parameter_chart [IsDomain A] (a : I) (ha : a.val ≠ 0) : IsDomain (Chart I a) := by
  have := IsLocalization.Away.isDomain (Localization.Away a.val) ha
  exact (surfaceChartEquiv a).injective.isDomain (surfaceChartEquiv a).toRingHom

theorem surface_chart_noetherian [IsNoetherianRing A] (a b : I) (gen : I = Ideal.span {a.val,b.val}) :
    IsNoetherianRing (Chart I a) := by
  let g : Fin 1 → A := fun _ => b.val
  have hg (i : Fin 1) : g i ∈ I := b.property
  have gen' : I = Ideal.span (insert a.val (Set.range g)) := by simpa [g] using gen
  let f := affineBlowUpAlgebra.presentationHom a.val g hg
  let ψ : (MvPolynomial (Fin 1) A ⧸ affineBlowUpAlgebra.presentationIdeal a.val g) →+* Chart I a :=
    (surfaceChartEquiv a).symm.toRingHom.comp f.toRingHom
  apply isNoetherianRing_of_surjective _ _ ψ
  exact (surfaceChartEquiv a).symm.surjective.comp (affineBlowUpAlgebra.presentationHom_surjective a.val g hg gen')

variable [IsRegularLocalRing A]

/-- A member of a generating pair of surface parameters is nonzero. -/
theorem parameter_ne_zero (dim : ringKrullDim A = 2) (a b : maximalIdeal A)
    (gen : maximalIdeal A = Ideal.span {a.val,b.val}) : a.val ≠ 0 := by
  have reg := regular_surface_pair dim a b gen
  have inj := ((RingTheory.Sequence.isWeaklyRegular_cons_iff A a.val [b.val]).mp reg).1
  intro h
  have z : a.val • (1 : A) = a.val • (0 : A) := by simp [h]
  exact one_ne_zero (inj z)

private theorem cancel_overlap_denominators {B : Type u} [CommRing B] [IsDomain B]
    {p t x z : B} (hp : Prime p) (copr : ¬ p ∣ t) {n d : ℕ}
    (eq : (p*t)^n * x = (p*t)^d * (p^n*z)) : p^d ∣ x := by
  apply hp.pow_dvd_of_dvd_mul_left d (fun h => copr (hp.dvd_of_dvd_pow (n := n) h))
  refine ⟨t^d*z,mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) ?_⟩
  simp only [mul_pow] at eq
  linear_combination eq

/-- Divisibility of a base function by the exceptional parameter to a fixed
order is independent of which of the two generating charts is used. -/
theorem parameter_chart_order_transfer (dim : ringKrullDim A = 2) (a b : maximalIdeal A)
    (gen : maximalIdeal A = Ideal.span {a.val,b.val}) (x : A) (d : ℕ)
    (div : coefficientToChart _ a a.val ^ d ∣ coefficientToChart _ a x) :
    coefficientToChart _ b b.val ^ d ∣ coefficientToChart _ b x := by
  let m := maximalIdeal A
  let cb := coefficientToChart m b
  let t := chartRatio m b a
  have rev : m = Ideal.span {b.val,a.val} := by rw [Set.pair_comm]; exact gen
  have := Singularity.Algebra.isDomain_of_isRegularLocalRing A
  have an := parameter_ne_zero dim a b gen
  have bn := parameter_ne_zero dim b a rev
  have domain : IsDomain (Chart m b) := isDomain_parameter_chart b bn
  have nz : cb b.val ≠ 0 := (map_ne_zero_iff cb (chart_coefficient_injective b bn)).mpr bn
  obtain ⟨ρ,_,ker,coord⟩ := regular_surface_chart_residue dim b a rev
  have prime : Prime (cb b.val) :=
    (Ideal.span_singleton_prime nz).mp (ker ▸ RingHom.ker_isPrime ρ)
  have notdiv : ¬ cb b.val ∣ t := by
    intro ht
    have mem : t ∈ RingHom.ker ρ := ker.symm ▸ Ideal.mem_span_singleton.mpr ht
    exact Polynomial.X_ne_zero (coord.symm.trans (RingHom.mem_ker.mp mem))
  obtain ⟨s,hs⟩ := div
  obtain ⟨n,c,rfl⟩ := exists_chartFraction m a s
  have identity : a.val ^ n * x = a.val ^ d * c.val := by
    apply chart_coefficient_injective a an
    rw [map_mul,map_mul,map_pow,map_pow,hs,← coefficient_pow_mul_chartFraction m a n c]
    ring
  have denominator := coefficient_mul_chartRatio m b a
  have key := congrArg cb identity
  simp only [map_mul,map_pow] at key
  change cb b.val * t = cb a.val at denominator
  have num : cb c.val = (cb b.val)^n * chartFraction m b n c :=
    (coefficient_pow_mul_chartFraction m b n c).symm
  exact @cancel_overlap_denominators (Chart m b) _ domain (cb b.val) t (cb x)
    (chartFraction m b n c) prime notdiv n d
    (by simpa only [denominator,← num] using key)

/-- If the exceptional fibre on a chart is an affine line, division by the
largest possible power leaves an Artinian quotient. -/
theorem artinian_residual_chart {B k : Type u} [CommRing B] [IsNoetherianRing B] [Field k]
    (ρ : B →+* Polynomial k) (sur : Function.Surjective ρ) (t : B) (ker : RingHom.ker ρ = Ideal.span {t})
    (D : Ideal B) {d n : ℕ} (power : t^n ∈ D) (order : D ≤ Ideal.span {t^d})
    (maximal : ¬ D ≤ Ideal.span {t^(d+1)}) : IsArtinianRing (B ⧸ D.colon {t^d}) := by
  let J := D.colon {t^d}
  obtain ⟨v,hv,nv⟩ := SetLike.not_le_iff_exists.mp maximal
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (order hv)
  have zJ : z ∈ J := Submodule.mem_colon_singleton.mpr (show z * t^d ∈ D by rw [mul_comm,← hz]; exact hv)
  have nonzero : ρ z ≠ 0 := by
    intro h
    obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp (ker ▸ (show z ∈ RingHom.ker ρ from h))
    exact nv (Ideal.mem_span_singleton.mpr ⟨s,by rw [hz,hs,pow_succ,mul_assoc]⟩)
  have powJ : t^n ∈ J := Submodule.mem_colon_singleton.mpr (D.mul_mem_right _ power)
  have maxP (P : Ideal B) [P.IsPrime] (le : J ≤ P) : P.IsMaximal := by
    have leker : RingHom.ker ρ ≤ P := ker ▸ ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.IsPrime.mem_of_pow_mem inferInstance n (le powJ)))
    have := Ideal.map_isPrime_of_surjective sur leker
    have neq : P.map ρ ≠ ⊥ := by
      intro eq
      exact nonzero ((Submodule.mem_bot (Polynomial k)).mp (eq ▸ Ideal.mem_map_of_mem ρ (le zJ)))
    have := IsPrime.to_maximal_ideal neq
    have back := Ideal.comap_isMaximal_of_surjective ρ sur (K := P.map ρ)
    rwa [Ideal.comap_map_of_surjective _ sur, ← RingHom.ker_eq_comap_bot, sup_of_le_left leker] at back
  have zeroDim : Ring.KrullDimLE 0 (B ⧸ J) := Ring.krullDimLE_zero_iff.mpr (by
    intro p hp
    let f := Ideal.Quotient.mk J
    have := hp.comap f
    have hk : RingHom.ker f ≤ p.comap f := Ideal.ker_le_comap _
    have le : J ≤ p.comap f := by simpa only [f,Ideal.mk_ker] using hk
    have := maxP (p.comap f) le
    have hm := Ideal.IsMaximal.map_of_surjective_of_ker_le (f := f) Ideal.Quotient.mk_surjective hk
    rwa [Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective] at hm)
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- The residual ideal on a parameter chart: functions whose product by the
chosen exceptional factor belongs to the extended ideal. -/
abbrev residualChartIdeal (a : maximalIdeal A) (M : Ideal A) (d : ℕ) :=
  (M.map (coefficientToChart _ a)).colon {coefficientToChart _ a a.val ^ d}

theorem residual_parameter_chart_artinian (dim : ringKrullDim A = 2) (a b : maximalIdeal A)
    (gen : maximalIdeal A = Ideal.span {a.val,b.val}) (M : Ideal A) {n d : ℕ}
    (contains : maximalIdeal A ^ n ≤ M)
    (order : M.map (coefficientToChart _ a) ≤ Ideal.span {coefficientToChart _ a a.val ^ d})
    (maximal : ¬ M.map (coefficientToChart _ a) ≤ Ideal.span {coefficientToChart _ a a.val ^ (d+1)}) :
    IsArtinianRing (Chart _ a ⧸ residualChartIdeal a M d) := by
  obtain ⟨ρ,sur,ker,-⟩ := regular_surface_chart_residue dim a b gen
  have := surface_chart_noetherian a b gen
  have power := Ideal.mem_map_of_mem (coefficientToChart _ a) (contains (Ideal.pow_mem_pow a.property n))
  rw [map_pow] at power
  exact artinian_residual_chart ρ sur _ ker _ power order maximal

end Resolution.Lipman
