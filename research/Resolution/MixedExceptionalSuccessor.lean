import research.Resolution.PureExceptionalSuccessor
import research.Resolution.PreparedSupportingWeight

/-! Comparing consecutive mixed equations over the actual completed
exceptional line, with preparation on both sides. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k k' : Type*} [Field k] [Field k']

/-- The combined polyhedron is the convex hull of the separate
coefficient polyhedra in any exceptional-line parameter. -/
theorem pointSeries_equation_polyhedron {S : Type*} [CommRing S] [IsLocalRing S]
    (c : PowerSeries k ≃+* S) (p : ℕ) (M F : MvPowerSeries (Fin 3) k) :
    localEquationPolyhedron p (pointSeriesEquiv c M) (pointSeriesEquiv c F) = polyhedron p M F := by
  rw [localEquationPolyhedron,pointSeries_polyhedron,pointSeries_polyhedron]
  let U := polyhedron (p-1) 0 M ∪ polyhedron p 0 F
  have up (q : ℕ) (f : MvPowerSeries (Fin 3) k) : IsUpperSet (polyhedron q 0 f) :=
    fun x y le hx C cv upper lin con => upper le (hx C cv upper lin con)
  have both : IsUpperSet U := (up (p-1) M).union (up p F)
  have cv := convex_convexHull ℝ U
  have mono : IsUpperSet (convexHull ℝ U) := by
    intro x y le hx
    let t := y-x
    have result : x ∈ (fun v => t+v) ⁻¹' convexHull ℝ U := by
      apply convexHull_min _ (cv.translate_preimage_right t) hx
      intro v hv
      apply subset_convexHull ℝ U
      exact both (by intro i; change v i ≤ (y i-x i)+v i; linarith only [le i]) hv
    change y-x+x ∈ convexHull ℝ U at result
    simpa only [sub_add_cancel] using result
  apply Set.Subset.antisymm
  · intro x hx C convex upper lin con
    apply convexHull_min _ convex hx
    apply Set.union_subset
    · exact fun _ mem => mem C convex upper (by simp) lin
    · exact fun _ mem => mem C convex upper (by simp) con
  · intro x hx
    apply hx _ cv mono
    · intro a ha
      exact subset_convexHull ℝ U (Or.inl (fun _ _ _ _ inc => inc a ha))
    · intro a ha
      exact subset_convexHull ℝ U (Or.inr (fun _ _ _ _ inc => inc a ha))

/-- The exceptional chart divides the two coefficients by their respective
powers of the exceptional variable. The second coefficient may then be
translated in the new coordinates. -/
def IsMixedPointOver (p : ℕ) (M F : MvPowerSeries (Fin 3) k)
    (M' F' : MvPowerSeries (Fin 3) k') (point : Polynomial k → Prop) : Prop :=
  ∃ (g h : MvPowerSeries (Fin 2) (Polynomial k)) (P : Polynomial k) (irr : Irreducible P),
    subst exceptionalVariables M=X 1^(p-1)*g ∧ subst exceptionalVariables F=X 1^p*h ∧ point P ∧
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
    ∃ (c : PowerSeries k' ≃+* S) (t : MvPowerSeries (Fin 3) k'),
      pointSeriesEquiv c M'=φ g ∧ F'=translate p M' ((pointSeriesEquiv c).symm (φ h)) t

/-- The residue degree of the closed point driving the mixed transform. -/
def IsMixedPointSuccessor (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (degree : ℕ) : Prop :=
  IsMixedPointOver p M F M' F' (fun P => P.natDegree=degree)

theorem IsMixedPointOver.mono {p : ℕ} {M F : MvPowerSeries (Fin 3) k} {M' F' : MvPowerSeries (Fin 3) k'}
    {A B : Polynomial k → Prop} (h : IsMixedPointOver p M F M' F' A) (imp : ∀ P, A P → B P) :
    IsMixedPointOver p M F M' F' B := by
  obtain ⟨g,f,P,irr,lin,con,point,rest⟩ := h
  exact ⟨g,f,P,irr,lin,con,imp P point,rest⟩

/-- The actual prepared successor realizes a translated chart polyhedron contained
in the untranslated one, at the same closed point and for the prescribed divided coefficients. -/
theorem IsMixedPointOver.realizes_series {p : ℕ} [Fact p.Prime] [CharP k' p]
    {M F : MvPowerSeries (Fin 3) k} {M' F' : MvPowerSeries (Fin 3) k'} {point : Polynomial k → Prop}
    (step : IsMixedPointOver p M F M' F' point) (g₀ h₀ : MvPowerSeries (Fin 2) (Polynomial k))
    (lin₀ : subst exceptionalVariables M=X 1^(p-1)*g₀) (con₀ : subst exceptionalVariables F=X 1^p*h₀)
    (minimal : ∀ t, polyhedron p M' F' ⊆ polyhedron p M' (translate p M' F' t)) :
    ∃ (P : Polynomial k) (irr : Irreducible P), point P ∧
      let I := Ideal.span {P}
      letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
      let R := Localization.AtPrime I
      let S := AdicCompletion (maximalIdeal R) R
      let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
      let K := fun z : MvPowerSeries (Fin 2) S => localEquationPolyhedron p (φ g₀) (φ h₀-z^p+φ g₀*z)
      ∃ (c : PowerSeries k' ≃+* S) (z : MvPowerSeries (Fin 2) S), K z ⊆ K 0 ∧
        K z=polyhedron p M' F' ∧ pointSeriesEquiv c F'=φ h₀-z^p+φ g₀*z := by
  obtain ⟨g,h,P,irr,lin,con,atPoint,c,t,mapped,shift⟩ := step
  have xn : (X (1:Fin 2) : MvPowerSeries (Fin 2) (Polynomial k)) ≠ 0 := by
    intro zero
    have bad := congrArg (coeff (Finsupp.single (1:Fin 2) 1)) zero
    simp [coeff_X] at bad
  have geq : g₀=g := mul_left_cancel₀ (pow_ne_zero _ xn) (lin₀.symm.trans lin)
  have heq : h₀=h := mul_left_cancel₀ (pow_ne_zero _ xn) (con₀.symm.trans con)
  subst g₀; subst h₀
  let I := Ideal.span {P}
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let R := Localization.AtPrime I
  let S := AdicCompletion (maximalIdeal R) R
  let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
  let eqv := pointSeriesEquiv c
  let f := eqv.symm (φ h)
  let T (z : MvPowerSeries (Fin 2) S) := φ h-z^p+φ g*z
  let K (z) := localEquationPolyhedron p (φ g) (T z)
  have atZero : T 0=φ h := by simp [T,zero_pow (Fact.out : p.Prime).ne_zero]
  have mf : eqv M'=φ g := mapped
  have trans : F'=translate p M' f t := shift
  have lifted : eqv F'=T (eqv t) := by
    rw [trans,translate,map_add,map_sub,map_pow,map_mul,mf,show eqv f=φ h from eqv.apply_symm_apply _]
  have actual : K (eqv t)=polyhedron p M' F' := by
    dsimp only [K]; rw [← mf,← lifted]; exact pointSeries_equation_polyhedron c p M' F'
  have original : K 0=polyhedron p M' f := by
    dsimp only [K]; rw [atZero,← mf,← show eqv f=φ h from eqv.apply_symm_apply _]
    exact pointSeries_equation_polyhedron c p M' f
  have smaller : K (eqv t) ⊆ K 0 := by
    rw [actual,original]
    have incl := minimal (-t)
    rw [trans,← translate_add,add_neg_cancel] at incl
    rw [trans]
    have zero : translate p M' f 0=f := by simp [translate,zero_pow (Fact.out : p.Prime).ne_zero]
    rwa [zero] at incl
  exact ⟨P,irr,atPoint,c,eqv t,smaller,actual,lifted⟩

theorem IsMixedPointOver.realizes_coefficients {p : ℕ} [Fact p.Prime] [CharP k' p]
    {M F : MvPowerSeries (Fin 3) k} {M' F' : MvPowerSeries (Fin 3) k'} {point : Polynomial k → Prop}
    (step : IsMixedPointOver p M F M' F' point) (g₀ h₀ : MvPowerSeries (Fin 2) (Polynomial k))
    (lin₀ : subst exceptionalVariables M=X 1^(p-1)*g₀) (con₀ : subst exceptionalVariables F=X 1^p*h₀)
    (minimal : ∀ t, polyhedron p M' F' ⊆ polyhedron p M' (translate p M' F' t)) :
    ∃ (P : Polynomial k) (irr : Irreducible P), point P ∧
      let I := Ideal.span {P}
      letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
      let R := Localization.AtPrime I
      let S := AdicCompletion (maximalIdeal R) R
      let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
      let K := fun z : MvPowerSeries (Fin 2) S => localEquationPolyhedron p (φ g₀) (φ h₀-z^p+φ g₀*z)
      ∃ z, K z ⊆ K 0 ∧ K z=polyhedron p M' F' := by
  obtain ⟨P,irr,hP,_,z,smaller,actual,_⟩ := step.realizes_series g₀ h₀ lin₀ con₀ minimal
  exact ⟨P,irr,hP,z,smaller,actual⟩

/-- A comparison in the exceptional chart transfers to the next equation
whenever the coordinate there realizes the minimum over translations. -/
theorem successor_of_chart_comparison (p : ℕ) [Fact p.Prime] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsMixedPointSuccessor p M F M' F' q) (D d e e' : ℝ) (rel : ℕ → ℝ → ℝ → Prop)
    (comparison : PointChartComparedTo p M F D d e e' rel)
    (minimal : ∀ t, polyhedron p M' F' ⊆ polyhedron p M' (translate p M' F' t))
    (next : ∀ x ∈ polyhedron p M' F', D+(D+d+e-1)+e' ≤ x 0+x 1+x 2) :
    let Q := projectedRegion (polyhedron p M F) D d e
    let Q' := projectedRegion (polyhedron p M' F') D (D+d+e-1) e'
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let β := sInf (faceOrdinates Q (sInf (Prod.fst '' Q)))
    let β' := sInf (faceOrdinates Q' (sInf (Prod.fst '' Q')))
    IsLeast (Prod.fst '' Q') (B-1) ∧ rel q β β' := by
  intro Q Q' B β β'
  obtain ⟨g,h,lin,con,all⟩ := comparison
  obtain ⟨P,irr,rfl,z,smaller,actual⟩ := step.realizes_coefficients g h lin con minimal
  have low : BddBelow (faceOrdinates Q' (B-1)) := section_bddBelow_of_total D (D+d+e-1) e' (B-1) next
  have result := all P irr z smaller (by simpa only [actual] using low)
  simpa only [actual] using result

/-- The actual successor in a fixed projection satisfies the same comparison. -/
theorem successor_beta_of_chart_comparison (p : ℕ) [Fact p.Prime] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsMixedPointSuccessor p M F M' F' q) (D d e : ℝ)
    (comparison : PointChartBetaComparison p M F D d e)
    (minimal : ∀ t, polyhedron p M' F' ⊆ polyhedron p M' (translate p M' F' t))
    (next : ∀ x ∈ polyhedron p M' F', D+(D+d+e-1)+e ≤ x 0+x 1+x 2) :
    let Q := projectedRegion (polyhedron p M F) D d e
    let Q' := projectedRegion (polyhedron p M' F') D (D+d+e-1) e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let β := sInf (faceOrdinates Q (sInf (Prod.fst '' Q)))
    let β' := sInf (faceOrdinates Q' (sInf (Prod.fst '' Q')))
    IsLeast (Prod.fst '' Q') (B-1) ∧ β' ≤ β ∧ (1<q → 0 ≤ β → 1<p*e+β → β'<β) :=
  successor_of_chart_comparison p M F M' F' q step D d e e _ comparison minimal next

/-- Under the usual monomial preparation of the two equations the exact
chart identities suffice to compare beta. Containment and supporting
faces are consequences of preparation and the projection bounds. -/
theorem mixed_successor_beta (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsMixedPointSuccessor p M F M' F' q) (b b' : Fin 3 →₀ ℕ)
    (bound : ∀ a, coeff a M ≠ 0 → (p-1) • b ≤ a) (prep : IsPrepared p b F)
    (bound' : ∀ a, coeff a M' ≠ 0 → (p-1) • b' ≤ a) (vertex' : coeff ((p-1) • b') M' ≠ 0)
    (prep' : IsPrepared p b' F') (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e : ℝ) (rear : D ≤ b 0) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (offset : ∃ h : ℤ, (p:ℝ)*(d+e)=h) (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D)
    (next : ∀ x ∈ polyhedron p M' F', D+(D+d+e-1)+e ≤ x 0+x 1+x 2) :
    let Q := projectedRegion (polyhedron p M F) D d e
    let Q' := projectedRegion (polyhedron p M' F') D (D+d+e-1) e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let β := sInf (faceOrdinates Q (sInf (Prod.fst '' Q)))
    let β' := sInf (faceOrdinates Q' (sInf (Prod.fst '' Q')))
    IsLeast (Prod.fst '' Q') (B-1) ∧ β' ≤ β ∧ (1<q → 0 ≤ β → 1<p*e+β → β'<β) := by
  exact successor_beta_of_chart_comparison p M F M' F' q step D d e
    (prepared_mixed_point_beta p M F b bound prep om of' D d e rear integral offset axis total slice)
    (fun t => prepared_polyhedron_subset p M' F' t b' bound' vertex' prep') next

end Resolution.ArtinSchreier
