import research.Resolution.GeometricCurveChart
import research.Resolution.AffineBlowupFlatBaseChange
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Geometric substitutions reach every prime above the origin on an
adapted curve chart, by recovering both ratio residues in the residue
field and then passing to its algebraic closure. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry MvPowerSeries PointTransform IsLocalRing
universe u v

private theorem chart_map_ext_on_generators {R K : Type*} [CommRing R] [CommRing K] (s : Set R) (a : R)
    (ρ τ : affineBlowUpAlgebra (Ideal.span s) a →+* K)
    (base : ρ.comp (algebraMap R _) = τ.comp (algebraMap R _))
    (generators : ∀ r (hr : r ∈ s), ρ (affineBlowUpAlgebra.frac (Ideal.subset_span hr)) =
      τ (affineBlowUpAlgebra.frac (Ideal.subset_span hr))) : ρ = τ := by
  let D := affineBlowUpAlgebra (Ideal.span s) a
  ext x
  obtain ⟨x,hx⟩ := x
  have mem := hx
  rw [affineBlowUpAlgebra_span_eq_adjoin] at mem
  suffices ∀ h : x ∈ D, ρ ⟨x,h⟩ = τ ⟨x,h⟩ from this hx
  clear hx
  induction mem using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨r,hr,rfl⟩ := hx
    intro h
    have eq : (⟨_,h⟩ : D) = affineBlowUpAlgebra.frac (Ideal.subset_span hr) := by
      apply Subtype.ext
      rw [affineBlowUpAlgebra.coe_frac_eq_awayFrac,awayFrac_one]
    rw [eq,generators r hr]
  | algebraMap r => exact fun _ => RingHom.congr_fun base r
  | add x y _ _ h g =>
    intro hsum
    have hx : x ∈ D := by
      rw [show D = _ from affineBlowUpAlgebra_span_eq_adjoin s a]
      assumption
    have hy : y ∈ D := by
      rw [show D = _ from affineBlowUpAlgebra_span_eq_adjoin s a]
      assumption
    change ρ ((⟨x,hx⟩ : D) + ⟨y,hy⟩) = τ ((⟨x,hx⟩ : D) + ⟨y,hy⟩)
    rw [map_add,map_add,h hx,g hy]
  | mul x y _ _ h g =>
    intro hprod
    have hx : x ∈ D := by
      rw [show D = _ from affineBlowUpAlgebra_span_eq_adjoin s a]
      assumption
    have hy : y ∈ D := by
      rw [show D = _ from affineBlowUpAlgebra_span_eq_adjoin s a]
      assumption
    change ρ ((⟨x,hx⟩ : D) * ⟨y,hy⟩) = τ ((⟨x,hx⟩ : D) * ⟨y,hy⟩)
    rw [map_mul,map_mul,h hx,g hy]

private theorem chart_frac_mul {R : Type*} [CommRing R] {a x : R} {I : Ideal R} (hx : x ∈ I) :
    affineBlowUpAlgebra.frac hx * algebraMap R (affineBlowUpAlgebra I a) a = algebraMap R _ x := by
  apply Subtype.ext
  change (algebraMap R (Localization.Away a) x * IsLocalization.Away.invSelf a) *
    algebraMap R (Localization.Away a) a = _
  rw [mul_assoc,mul_comm (IsLocalization.Away.invSelf a),IsLocalization.Away.mul_invSelf,mul_one]
  rfl

def chartValue {K : Type v} [Field K] (b : K) : Polynomial (TernarySeries K) →+* K :=
  constantCoeff.comp (Polynomial.evalRingHom (C b))

private theorem closed_substitution {k K : Type*} [Field k] [Field K] (φ : k →+* K) (i l : Fin 3)
    (v : Fin 3 → K) (b : K) (x : TernarySeries k) :
    chartValue b (curveSubstitution φ i l v (Polynomial.C x)) = φ (constantCoeff x) := by
  let μ := (chartValue b).comp ((curveSubstitution φ i l v).comp Polynomial.C)
  have diff : μ (x-C (constantCoeff x)) = 0 := by
    change chartValue b (curveSubstitution φ i l v (Polynomial.C _)) = _
    rw [curveSubstitution_C]
    change constantCoeff (Polynomial.eval (C b) (Polynomial.C _)) = _
    rw [Polynomial.eval_C]
    apply constantCoeff_subst_eq_zero (curve_hasSubst i l v)
    · intro s
      by_cases si : s = i <;> simp [centerVariable,si]
    · simp
  have cval (t : k) : μ (C t) = φ t := by
    change chartValue b (curveSubstitution φ i l v (Polynomial.C (C t))) = _
    rw [curveSubstitution_C,map_C,subst_C]
    simp [chartValue]
  rw [map_sub,cval,sub_eq_zero] at diff
  exact diff

private theorem chart_map_ext {R K : Type*} [CommRing R] [CommRing K] (I : Ideal R) (a : R)
    (s : Set R) (gen : Ideal.span s = I) (ρ τ : affineBlowUpAlgebra I a →+* K)
    (base : ρ.comp (algebraMap R _) = τ.comp (algebraMap R _))
    (agree : ∀ r (hr : r ∈ s), ρ (affineBlowUpAlgebra.frac (gen ▸ Ideal.subset_span hr)) =
      τ (affineBlowUpAlgebra.frac (gen ▸ Ideal.subset_span hr))) : ρ = τ := by
  subst I
  exact chart_map_ext_on_generators s a ρ τ base agree

private theorem chart_map_ext_three {R K : Type*} [CommRing R] [CommRing K] (I : Ideal R) (a z w : R)
    (gen : Ideal.span {z,a,w} = I) (hz : z ∈ I) (ha : a ∈ I) (hw : w ∈ I)
    (ρ τ : affineBlowUpAlgebra I a →+* K) (base : ρ.comp (algebraMap R _) = τ.comp (algebraMap R _))
    (ez : ρ (affineBlowUpAlgebra.frac hz) = τ (affineBlowUpAlgebra.frac hz))
    (ea : ρ (affineBlowUpAlgebra.frac ha) = τ (affineBlowUpAlgebra.frac ha))
    (ew : ρ (affineBlowUpAlgebra.frac hw) = τ (affineBlowUpAlgebra.frac hw)) : ρ = τ := by
  apply chart_map_ext I a {z,a,w} gen ρ τ base
  rintro _ (rfl|rfl|last)
  · exact ez
  · exact ea
  · obtain rfl := Set.mem_singleton_iff.mp last
    exact ew

private theorem chart_frac_self {R : Type*} [CommRing R] {I : Ideal R} (a : R) (ha : a ∈ I) :
    (affineBlowUpAlgebra.frac ha : affineBlowUpAlgebra I a) = 1 := by
  apply Subtype.ext
  exact IsLocalization.Away.mul_invSelf a

private theorem chart_frac_eval {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] (I : Ideal R)
    (a w : R) (hw : w ∈ I) (γ : affineBlowUpAlgebra I a →+* S) (β : R →+* S)
    (comp : γ.comp (algebraMap R _) = β) (nz : β a ≠ 0) (v : S) (eq : β w = v*β a) :
    γ (affineBlowUpAlgebra.frac hw) = v := by
  apply mul_right_cancel₀ nz
  have h := congrArg γ (chart_frac_mul (a := a) hw)
  rw [map_mul] at h
  change γ _ * (γ.comp (algebraMap R _)) a = (γ.comp (algebraMap R _)) w at h
  rw [comp] at h
  exact h.trans eq

/-- Both geometric coordinates of a point on the exceptional fiber can
be read off as residues of the two chart fractions. Every substitution
at these coordinates recovers the given field-valued point. -/
theorem curve_chart_residue {k : Type u} {K : Type v} [Field k] [Field K] (φ : k →+* K)
    (i l : Fin 3) (il : i ≠ l) (ρ : affineBlowUpAlgebra (adaptedCurveCenter k i l) (Polynomial.C (X l)) →+* K)
    (base : ∀ s : TernarySeries k, ρ (algebraMap _ _ (Polynomial.C s)) = φ (constantCoeff s))
    (origin : ρ (algebraMap (Polynomial (TernarySeries k)) _ Polynomial.X) = 0) :
    ∃ (v : Fin 3 → K) (b : K), ∀ (γ : affineBlowUpAlgebra (adaptedCurveCenter k i l) (Polynomial.C (X l)) →+* Polynomial (TernarySeries K)),
      γ.comp (algebraMap (Polynomial (TernarySeries k)) _) = curveSubstitution φ i l v →
      (chartValue b).comp γ = ρ := by
  let R := Polynomial (TernarySeries k)
  let a : R := Polynomial.C (X l)
  let w : R := Polynomial.C (X i)
  let z : R := Polynomial.X
  let I := adaptedCurveCenter k i l
  let D := affineBlowUpAlgebra I a
  let h := algebraMap R D
  have gen : Ideal.span {z,a,w} = I := (adapted_center_span i l).symm
  have az : z ∈ I := gen ▸ Ideal.subset_span (by simp)
  have aa : a ∈ I := gen ▸ Ideal.subset_span (by simp)
  have aw : w ∈ I := gen ▸ Ideal.subset_span (by simp)
  let ratio (u : R) (hu : u ∈ I) : D := affineBlowUpAlgebra.frac hu
  let v (_ : Fin 3) := ρ (ratio w aw)
  let b := ρ (ratio z az)
  refine ⟨v,b,fun γ comp => ?_⟩
  let β := curveSubstitution φ i l v
  let t : Polynomial (TernarySeries K) := Polynomial.C (X l)
  have ea : β a = t := curveSubstitution_exceptional φ i l il v
  have xn : (X l : TernarySeries K) ≠ 0 := by
    intro zero
    have h' := congrArg (coeff (Finsupp.single l 1) : TernarySeries K → K) zero
    simp at h'
  have nz : β a ≠ 0 := ea ▸ (Polynomial.C_ne_zero.mpr xn)
  have : IsDomain (TernarySeries K) := NoZeroDivisors.to_isDomain _
  have values (u : R) (hu : u ∈ I) (s : Polynomial (TernarySeries K)) (val : β u = s*t) :
      γ (ratio u hu) = s := chart_frac_eval I a u hu γ β comp nz s (ea ▸ val)
  apply chart_map_ext_three I a z w gen az aa aw
  · apply Polynomial.ringHom_ext
    · intro s
      change chartValue b ((γ.comp h) (Polynomial.C s)) = ρ (h (Polynomial.C s))
      rw [comp,base,closed_substitution]
    · change chartValue b ((γ.comp h) Polynomial.X) = ρ (h Polynomial.X)
      rw [comp,origin,curveSubstitution_X]
      simp [chartValue]
  · change chartValue b (γ (ratio z az)) = b
    rw [values z az Polynomial.X (by rw [mul_comm]; exact curveSubstitution_X _ _ _ _)]
    simp [chartValue]
  · rw [chart_frac_self a aa,map_one,map_one]
  · change chartValue b (γ (ratio w aw)) = v i
    rw [values w aw (Polynomial.C (X i+C (v i))) (by rw [curveSubstitution_transverse,map_mul])]
    simp [chartValue]

private theorem exists_algebraically_closed_residue (A : Type u) [CommRing A] (q : Ideal A) [q.IsPrime] :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (ρ : A →+* K), ∀ x, ρ x = 0 ↔ x ∈ q := by
  let ι := algebraMap q.ResidueField (AlgebraicClosure q.ResidueField)
  refine ⟨AlgebraicClosure q.ResidueField,inferInstance,inferInstance,ι.comp (algebraMap A q.ResidueField),fun x => ?_⟩
  rw [RingHom.comp_apply,_root_.map_eq_zero,Ideal.algebraMap_residueField_eq_zero]

/-- Every prime in the closed fiber is the kernel of evaluation at two
coordinates in an algebraically closed extension of the residue field. -/
theorem curve_chart_geometric_prime {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i l : Fin 3) (il : i ≠ l) :
    let R := Polynomial (TernarySeries k)
    let a : R := Polynomial.C (X l)
    let D := affineBlowUpAlgebra (adaptedCurveCenter k i l) a
    let h := algebraMap R D
    ∀ (q : Ideal D) [q.IsPrime], (maximalIdeal (TernarySeries k)).map (h.comp Polynomial.C) ≤ q →
      h Polynomial.X ∈ q →
      ∃ (K : Type u) (_ : Field K) (_ : CharP K p) (_ : IsAlgClosed K) (φ : k →+* K) (v : Fin 3 → K) (b : K),
        ∀ (γ : D →+* Polynomial (TernarySeries K)), γ.comp h=curveSubstitution φ i l v →
          RingHom.ker ((chartValue b).comp γ)=q := by
  intro R a D h q _ fiber atZ
  obtain ⟨K,field,closed,ρ,ker⟩ := exists_algebraically_closed_residue D q
  let φ := (ρ.comp h).comp (Polynomial.C.comp (C : k →+* TernarySeries k))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast φ,CharP.cast_eq_zero,map_zero])
  have lift (s : TernarySeries k) : ρ (h (Polynomial.C s)) = φ (constantCoeff s) := by
    let μ := (ρ.comp h).comp Polynomial.C
    have diff : s-C (constantCoeff s) ∈ maximalIdeal (TernarySeries k) := by
      rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,map_sub,constantCoeff_C,sub_self]
      exact not_isUnit_zero
    have z : μ (s-C (constantCoeff s)) = 0 := (ker _).mpr (fiber (Ideal.mem_map_of_mem _ diff))
    exact sub_eq_zero.mp ((map_sub μ _ _).symm.trans z)
  obtain ⟨v,b,recover⟩ := curve_chart_residue φ i l il ρ lift ((ker _).mpr atZ)
  refine ⟨K,field,inferInstance,closed,φ,v,b,fun γ comp => ?_⟩
  rw [recover γ comp]
  exact Ideal.ext fun x => ker x

theorem chartValue_ker {D K : Type*} [CommRing D] [Field K]
    (b : K) (γ : D →+* Polynomial (TernarySeries K)) :
    (LocalPolynomialOrder.center (maximalIdeal (TernarySeries K)) (C b)).comap γ =
      RingHom.ker ((chartValue b).comp γ) := by
  ext x
  change Polynomial.eval (C b) (γ x) ∈ maximalIdeal (TernarySeries K) ↔ _
  rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
  rfl

/-- Geometric substitutions detecting small order at every ordinate detect it at
all primes on the exceptional fiber of the adapted curve chart. -/
theorem curve_chart_all_primes_of_directions {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i l : Fin 3) (il : i ≠ l) :
    let R := Polynomial (TernarySeries k)
    let a : R := Polynomial.C (X l)
    let D := affineBlowUpAlgebra (adaptedCurveCenter k i l) a
    let h := algebraMap R D
    ∀ y : D, (∀ (K : Type u) [Field K] [CharP K p] [PerfectField K] (φ : k →+* K) (v : Fin 3 → K),
      ∃ γ : D →+* Polynomial (TernarySeries K), γ.comp h = curveSubstitution φ i l v ∧
        ∀ b : TernarySeries K, let Q := LocalPolynomialOrder.center (maximalIdeal (TernarySeries K)) b
          algebraMap D (Localization.AtPrime (Q.comap γ)) y ∉ maximalIdeal (Localization.AtPrime (Q.comap γ))^p) →
      ∀ (q : Ideal D) [q.IsPrime], (maximalIdeal (TernarySeries k)).map (h.comp Polynomial.C) ≤ q →
        h Polynomial.X ∈ q →
        algebraMap D (Localization.AtPrime q) y ∉ maximalIdeal (Localization.AtPrime q)^p := by
  intro R a D h y test q _ fiber atZ
  obtain ⟨K,_,_,_,φ,v,b,recover⟩ := curve_chart_geometric_prime p i l il q fiber atZ
  obtain ⟨γ,comp,small⟩ := test K φ v
  have prime := (chartValue_ker b γ).trans (recover γ comp)
  exact prime ▸ small (C b)

/-- On either base-direction chart the divided equation has order strictly
less than p at every prime above the origin, including nonclosed primes. -/
theorem improving_curve_chart_all_primes {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectField k] (f : TernarySeries k) (j : Fin 3) (e : TernarySeries k ≃ₐ[k] TernarySeries k)
    (good : ImprovingCurveCoordinates.{u,u} p f j e)
    (i l : Fin 3) (ij : i ≠ j) (lj : l ≠ j) (il : i ≠ l) :
    let R := Polynomial (TernarySeries k)
    let a : R := Polynomial.C (X l)
    let D := affineBlowUpAlgebra (adaptedCurveCenter k i l) a
    let h := algebraMap R D
    ∃ y : D, h (ArtinSchreier.coverPolynomial p 0 (prepared p (e f))) = (h a)^p*y ∧
      ∀ (q : Ideal D) [q.IsPrime], (maximalIdeal (TernarySeries k)).map (h.comp Polynomial.C) ≤ q →
        h Polynomial.X ∈ q →
        algebraMap D (Localization.AtPrime q) y ∉ maximalIdeal (Localization.AtPrime q)^p := by
  obtain ⟨y,hy,test⟩ := improving_curve_chart.{u,u} p f j e good i l ij lj il
  refine ⟨y,hy,curve_chart_all_primes_of_directions p i l il y ?_⟩
  intro K _ _ _ φ v
  obtain ⟨_,γ,comp,_,_,small⟩ := test K φ v
  exact ⟨γ,comp,small⟩

end Resolution.Inseparable
