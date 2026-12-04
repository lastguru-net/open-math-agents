import research.Resolution.MixedCurvePersistentResidue

/-! On each actual affine curve chart the full-order locus in the closed
fiber is contained in a single rational closed point when the ordinary
order of the linear coefficient is p-1. -/
noncomputable section
namespace Resolution.ArtinSchreier
open AlgebraicGeometry MvPowerSeries Resolution.Inseparable Resolution.PointTransform IsLocalRing
universe u v
variable {k : Type u} [Field k]

private theorem extend_curve_substitution {K : Type v} [Field K] (φ : k →+* K)
    (i j : Fin 3) (v : Fin 3 → k) (w : Fin 3 → K) (dir : w i=φ (v i)) :
    (Polynomial.mapRingHom (map φ)).comp (curveSubstitution (RingHom.id k) i j v)=
      curveSubstitution φ i j w := by
  apply Polynomial.ringHom_ext
  · intro s
    simp only [RingHom.comp_apply,curveSubstitution_C,Polynomial.coe_mapRingHom,Polynomial.map_C,map_id,RingHom.id_apply]
    rw [map_subst (curve_hasSubst i j v)]
    apply congrArg Polynomial.C
    congr 1
    funext t
    by_cases h : t=i
    · subst t; simp [centerVariable,dir]
    · simp [centerVariable,h]
  · simp [curveSubstitution_X]

private theorem chartValue_extend {K : Type v} [Field K] (φ : k →+* K) (b : k) :
    (chartValue (φ b)).comp (Polynomial.mapRingHom (map φ))=φ.comp (chartValue b) := by
  apply Polynomial.ringHom_ext
  · intro s
    simp [chartValue]
  · simp [chartValue]

/-- Every prime where the divided equation still has order at least p
is the kernel of one fixed surjection from the chart to the base field.
The statement includes all nonclosed primes over the origin. -/
theorem borderline_curve_chart_rational_prime (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : TernarySeries k) (i j : Fin 3) (ij : i ≠ j) (ord : M.order=(p-1:ℕ))
    (lin : M ∈ Ideal.span {X j,X i}^(p-1)) (con : F ∈ Ideal.span {X j,X i}^p) :
    let R := Polynomial (TernarySeries k)
    let a : R := Polynomial.C (X j)
    let D := affineBlowUpAlgebra (adaptedCurveCenter k i j) a
    let h := algebraMap R D
    ∃ (y : D) (ρ : D →+* k), h (coverPolynomial p M F)=(h a)^p*y ∧ Function.Surjective ρ ∧
      (∀ r : k, ρ (h (Polynomial.C (C r)))=r) ∧
      ∀ (q : Ideal D) [q.IsPrime], (maximalIdeal (TernarySeries k)).map (h.comp Polynomial.C) ≤ q →
        h Polynomial.X ∈ q →
        algebraMap D (Localization.AtPrime q) y ∈ maximalIdeal (Localization.AtPrime q)^p →
        q=RingHom.ker ρ := by
  intro R a D h
  obtain ⟨y,hy,test⟩ := mixed_curve_chart_directions.{u,u} p M F i j ij lin con
  obtain ⟨b,only⟩ := persistent_mixed_curve_residue.{u,u} p M F i j ij ord con
  let v (_ : Fin 3) := curveSlope i j (p-1) (initialPolynomial M)
  obtain ⟨_,_,γ0,_,_,comp0,_⟩ := test k (RingHom.id k) v
  let ρ := (chartValue b).comp γ0
  have fixed (r : k) : ρ (h (Polynomial.C (C r)))=r := by
    change chartValue b ((γ0.comp h) (Polynomial.C (C r)))=r
    rw [comp0,curveSubstitution_C,map_C,subst_C]
    simp [chartValue]
  refine ⟨y,ρ,hy,fun c => ⟨_,fixed c⟩,fixed,fun q _ fiber atZ high => ?_⟩
  obtain ⟨K,_,_,_,φ,w,t,recover⟩ := curve_chart_geometric_prime p i j ij q fiber atZ
  obtain ⟨m,g,γ,hm,hg,comp,val⟩ := test K φ w
  let Q := LocalPolynomialOrder.center (maximalIdeal (TernarySeries K)) (C t)
  have prime : Q.comap γ=q := (chartValue_ker t γ).trans (recover γ comp)
  have keep : algebraMap (Polynomial (TernarySeries K)) (Localization.AtPrime Q) (coverPolynomial p m g) ∈
      maximalIdeal (Localization.AtPrime Q)^p := by
    by_contra small
    rw [← val] at small
    exact not_mem_local_power_of_image γ Q y p small (prime.symm ▸ high)
  obtain ⟨dir,ordinate⟩ := only K φ w m g (C t) hm hg keep
  rw [constantCoeff_C] at ordinate
  let μ := Polynomial.mapRingHom (map (σ := Fin 3) φ)
  have natural : (μ.comp γ0).comp h=curveSubstitution φ i j w := by
    rw [RingHom.comp_assoc,comp0]
    exact extend_curve_substitution φ i j v w dir
  have ker := recover (μ.comp γ0) natural
  rw [ordinate] at ker
  have eval : (chartValue (φ b)).comp (μ.comp γ0)=φ.comp ρ := by
    rw [← RingHom.comp_assoc,chartValue_extend]; rfl
  rw [eval] at ker
  exact ker.symm.trans (Ideal.ext fun x => (map_eq_zero φ).trans Iff.rfl)

end Resolution.ArtinSchreier
