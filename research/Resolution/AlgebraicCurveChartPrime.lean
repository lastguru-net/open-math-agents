import research.Resolution.TranslatedCurveCenter
import research.Resolution.CurveChartFiberDescent
import research.Resolution.MixedCurveRationalPrime
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! A rational full-order candidate on the adapted chart over formal
series descends to the actual chart of the polynomial ambient space. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable AlgebraicGeometry MvPowerSeries IsLocalRing
universe u
variable {k : Type u} [Field k]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k

/-- The order-p locus in the fiber over the origin of the indicated
ambient blowup chart is contained in one rational closed point. -/
def HasSingleFullOrderPrime (p : ℕ) (H : Ideal (Polynomial Poly)) (w d : Poly) (G : Polynomial Poly) : Prop :=
  let D := affineBlowUpAlgebra H (Polynomial.C w)
  let g := algebraMap (Polynomial Poly) D
  let ε := (MvPolynomial.constantCoeff (σ := Fin 3) (R := k)).comp Polynomial.constantCoeff
  ∃ (y : D) (ρ : D →+* k), g (Polynomial.C d^p*G)=(g (Polynomial.C w))^p*y ∧ Function.Surjective ρ ∧
    (∀ x : k, ρ (g (Polynomial.C (MvPolynomial.C x)))=x) ∧ ∀ (q : Ideal D) [q.IsPrime],
      (RingHom.ker ε).map g ≤ q →
      algebraMap D (Localization.AtPrime q) y ∈ maximalIdeal (Localization.AtPrime q)^p →
      q=RingHom.ker ρ

theorem series_equiv_constant (e : Series ≃ₐ[k] Series) (x : Series) : constantCoeff (e x)=constantCoeff x := by
  let r := constantCoeff x
  have zero : ¬ IsUnit (x-C r) := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,map_sub,constantCoeff_C,sub_self]; simp
  have nz : ¬ IsUnit (e (x-C r)) := fun h => zero (by simpa using h.map e.symm.toRingHom)
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not,map_sub,show e (C r)=C r from e.commutes r,map_sub,constantCoeff_C] at nz
  exact sub_eq_zero.mp nz

/-- The two coordinate choices on the formal rectification can each
be compared with an algebraic exceptional generator up to a unit. -/
theorem algebraic_curve_chart_prime (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (e : Series ≃ₐ[k] Series) (I : Ideal Poly) (V W w d z : Poly) (t : Series)
    (i l : Fin 3) (il : i ≠ l) (hw : w∈I) (hd : MvPolynomial.constantCoeff d≠0)
    (ht : constantCoeff t=0)
    (assoc : Associated (e (w:Series)) (X l))
    (certificate : d^p*W-z^p+d^(p-1)*V*z∈I^p)
    (along : Polynomial.C d^p*coverPolynomial p V W∈(ordinateCurveIdeal I d z)^p)
    (image : I.map (e.toRingHom.comp (algebraMap Poly Series))=Ideal.span {X l,X i})
    (rad : (Ideal.span {X l,X i} : Ideal Series).IsRadical)
    (ord : (e (V:Series)).order=(p-1:ℕ))
    (linear : e (V:Series)∈(Ideal.span {X l,X i})^(p-1))
    (constant : e (W:Series)+t^p-e (V:Series)*t∈(Ideal.span {X l,X i})^p) :
    HasSingleFullOrderPrime p (ordinateCurveIdeal I d z) w d (coverPolynomial p V W) := by
  let φ := e.toRingHom.comp (algebraMap Poly Series)
  let ψ := translatedCoverMap φ t
  let J := Ideal.span {X l,X i} (α := Series)
  let H := ordinateCurveIdeal I d z
  let T := affineBlowUpAlgebra (adaptedCurveCenter k i l) (Polynomial.C (X l))
  let h := algebraMap (Polynomial Series) T
  let ε := (MvPolynomial.constantCoeff (σ := Fin 3) (R := k)).comp Polynomial.constantCoeff
  let η := (constantCoeff : Series →+* k).comp Polynomial.constantCoeff
  let κ := (Polynomial.C : Poly →+* Polynomial Poly).comp MvPolynomial.C
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  let : Module.Flat Poly Series := Module.Flat.of_linearEquiv (toAdicCompletionAlgEquiv (Fin 3) k).toLinearEquiv
  have flat : φ.Flat := (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat Poly Series)).comp
    (.of_bijective e.bijective)
  have unit : IsUnit (φ d) := by
    apply IsUnit.map e.toRingHom
    exact isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hd)
  have nz := (Fact.out : p.Prime).one_lt
  obtain ⟨eqn,center⟩ := translated_mixed_center p φ I J image rad V W d z t unit
    (Ideal.pow_le_self (by omega : p-1≠0) linear) constant certificate
  have compat : η.comp ψ=ε := by
    apply Polynomial.ringHom_ext
    · intro v
      change η (translatedCoverMap φ t (Polynomial.C v))=ε (Polynomial.C v)
      rw [translatedCoverMap_C]
      simp only [η,ε,RingHom.comp_apply,Polynomial.constantCoeff_apply,Polynomial.coeff_C_zero]
      change constantCoeff (e (v:Series))=MvPolynomial.constantCoeff v
      exact series_equiv_constant e _
    · change η (translatedCoverMap φ t Polynomial.X)=ε Polynomial.X
      rw [translatedCoverMap_X]
      simp [η,ε,ht]
  have sec : ε.comp κ=RingHom.id k := RingHom.ext fun x => by simp [ε,κ]
  have aw : Polynomial.C w∈H := (le_sup_left : I.map Polynomial.C ≤ H) (Ideal.mem_map_of_mem Polynomial.C hw)
  have bl : Polynomial.C (X l)∈adaptedCurveCenter k i l := (le_sup_left :
    J.map Polynomial.C ≤ adaptedCurveCenter k i l) (Ideal.mem_map_of_mem Polynomial.C (Ideal.subset_span (Set.mem_insert _ _)))
  have ab : Associated (ψ (Polynomial.C w)) (Polynomial.C (X l)) := by
    rw [show ψ (Polynomial.C w)=Polynomial.C (e (w:Series)) from translatedCoverMap_C φ t w]
    exact assoc.map Polynomial.C
  have sc : IsUnit (ψ (Polynomial.C d^p)) := by
    rw [map_pow,show ψ (Polynomial.C d)=Polynomial.C (φ d) from translatedCoverMap_C φ t d]
    exact (unit.map Polynomial.C).pow _
  obtain ⟨y,ρ,div,_,fixed,only⟩ := borderline_curve_chart_rational_prime p _ _ i l il ord linear constant
  apply curve_chart_descend_rational_prime ψ (translatedCoverMap_flat φ flat t) H _ aw
    (adaptedCurveCenter k i l) center _ bl ab ε η κ sec compat p _ _ sc along y ρ
  · rw [eqn]; exact div
  · intro x
    change ρ (h (translatedCoverMap φ t (Polynomial.C (MvPolynomial.C x))))=x
    rw [translatedCoverMap_C]
    change ρ (h (Polynomial.C (e ((MvPolynomial.C x : Poly):Series))))=x
    rw [MvPolynomial.coe_C,show e (C x)=C x from e.commutes x]; exact fixed x
  · intro Q _ origin high
    apply only Q _ _ high
    · rw [← Ideal.map_map]
      apply le_trans (Ideal.map_mono ?_) origin
      apply Ideal.map_le_iff_le_comap.mpr
      intro s hs
      change η (Polynomial.C s)=0
      rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not] at hs
      simpa [η] using hs
    · exact origin (Ideal.mem_map_of_mem h (show Polynomial.X∈RingHom.ker η from by simp [η,RingHom.mem_ker]))

end Resolution.ArtinSchreier
