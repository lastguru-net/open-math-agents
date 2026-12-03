import research.Resolution.FormalDoublePointTangent
import research.Resolution.BlowupChartEquiv

/-! Recenter a rational direction [1:r:s] before a point blowup, and transport
the actual surface chart and its closed point through this coordinate change. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
set_option maxHeartbeats 450000
universe u
variable (k : Type u) [Field k]

private def shearVars (r s : k) : Fin 3 → Series k :=
  ![X 0,X 1+C r*X 0,X 2+C s*X 0]

private theorem shearHasSubst (r s : k) : HasSubst (shearVars k r s) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp [shearVars]

private def shearHom (r s : k) : Series k →ₐ[k] Series k := substAlgHom (R := k) (shearHasSubst k r s)

private theorem shearHom_X (r s : k) (i : Fin 3) : shearHom k r s (X i) = shearVars k r s i :=
  substAlgHom_X _ i

private theorem shearHom_C (r s a : k) : shearHom k r s (C a) = C a :=
  (shearHom k r s).commutes a

private theorem shear_inverse (r s : k) (F : Series k) : shearHom k (-r) (-s) (shearHom k r s F) = F := by
  have vars : (fun i => shearHom k (-r) (-s) (shearVars k r s i)) = X := by
    funext i
    fin_cases i <;> simp [shearVars,shearHom_X,shearHom_C]
  simp only [shearHom,substAlgHom_apply] at vars ⊢
  rw [subst_comp_subst_apply (shearHasSubst k r s) (shearHasSubst k (-r) (-s))]
  rw [vars,← map_algebraMap_eq_subst_X]
  simp

/-- The linear change y ↦ y + r x, z ↦ z + s x sends the selected direction
to the origin of the new exceptional chart in all characteristics. -/
def shear (r s : k) : Series k ≃ₐ[k] Series k :=
  AlgEquiv.ofAlgHom (shearHom k r s) (shearHom k (-r) (-s))
    (AlgHom.ext fun F => by simpa using shear_inverse k (-r) (-s) F)
    (AlgHom.ext fun F => shear_inverse k r s F)

theorem shear_zero (F : Series k) : shear k 0 0 F = F := by
  have vars : shearVars k 0 0 = X := by
    funext i
    fin_cases i <;> simp [shearVars]
  change shearHom k 0 0 F = F
  simp only [shearHom,substAlgHom_apply]
  rw [vars,← map_algebraMap_eq_subst_X]
  simp

@[simp] theorem shear_X (r s : k) (i : Fin 3) :
    shear k r s (X i) = ![X 0,X 1+C r*X 0,X 2+C s*X 0] i := shearHom_X k r s i

private theorem ambient_shear_exists (r s : k) : ∃ E : Ring k ≃+* Ring k, ∀ F : Series k,
    E (coeffMap k F) = coeffMap k (shear k r s F) := by
  let e : Series k ≃+* Series k := (shear k r s).toRingEquiv
  have par : e (X 0) = X 0 := (shear_X k r s 0).trans rfl
  have eq : (maximalIdeal (Series k)).map e.toRingHom = maximalIdeal (Series k) :=
    IsLocalRing.map_ringEquiv_maximalIdeal e
  exact affineBlowUpAlgebra.exists_equiv_over (a := (X 0 : Series k)) (b := X 0) e
    (variable_mem k 0) eq par

/-- The same change on the ambient blowup chart translates the ratio coordinates. -/
def ambientShear (r s : k) : Ring k ≃+* Ring k := (ambient_shear_exists k r s).choose

theorem ambientShear_coeff (r s : k) (F : Series k) :
    ambientShear k r s (coeffMap k F) = coeffMap k (shear k r s F) :=
  (ambient_shear_exists k r s).choose_spec F

@[simp] theorem ambientShear_parameter (r s : k) : ambientShear k r s (parameter k) = parameter k := by
  change ambientShear k r s (coeffMap k (X 0)) = _
  rw [ambientShear_coeff,shear_X]
  rfl

theorem ambientShear_ratio (r s : k) (i : Fin 3) :
    ambientShear k r s (ratio k i) = ratio k i + coeffMap k (C (![0,r,s] i)) := by
  apply (mul_cancel_right_mem_nonZeroDivisors (parameter_regular k)).mp
  have h := congrArg (ambientShear k r s) (parameter_mul_ratio k i)
  rw [map_mul,ambientShear_parameter,ambientShear_coeff,shear_X] at h
  rw [mul_comm _ (parameter k),mul_comm _ (parameter k),mul_add,parameter_mul_ratio]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · change parameter k * _ = coeffMap k (X 0) + parameter k * coeffMap k (C 0)
    change parameter k * _ = coeffMap k (X 0) at h
    simpa only [map_zero,mul_zero,add_zero] using h
  · change parameter k * _ = coeffMap k (X 1) + parameter k * coeffMap k (C r)
    change parameter k * _ = coeffMap k (X 1+C r*X 0) at h
    simpa only [parameter,map_add,map_mul,mul_comm (coeffMap k (C r))] using h
  · change parameter k * _ = coeffMap k (X 2) + parameter k * coeffMap k (C s)
    change parameter k * _ = coeffMap k (X 2+C s*X 0) at h
    simpa only [parameter,map_add,map_mul,mul_comm (coeffMap k (C s))] using h

/-- The rational point with chart coordinates x = 0, y/x = r and z/x = s. -/
def centerAt (r s : k) : Ideal (Ring k) := (center k).comap (ambientShear k r s).toRingHom

instance (r s : k) : (centerAt k r s).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ (ambientShear k r s).surjective

private theorem const_at_origin (a : k) : constantCoeff (toSeries k (coeffMap k (C a))) = a := by
  rw [toSeries_coeff]
  change constantCoeff (formalBlowupSubstitution k (algebraMap k _ a)) = a
  rw [AlgHom.commutes]
  exact constantCoeff_C a

theorem mem_centerAt_fromPoly (r s : k) (p : Poly k) :
    fromPoly k p ∈ centerAt k r s ↔ MvPolynomial.eval ![0,r,s] p = 0 := by
  let f := (constantCoeff.comp (toSeries k)).comp
    ((ambientShear k r s).toRingHom.comp (fromPoly k))
  have ev : f = MvPolynomial.eval ![0,r,s] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change constantCoeff (toSeries k (ambientShear k r s (fromPoly k (MvPolynomial.C a)))) = _
      rw [show fromPoly k (MvPolynomial.C a) = coeffMap k (C a) by simp [fromPoly],ambientShear_coeff]
      rw [show shear k r s (C a) = C a from (shear k r s).commutes a,const_at_origin]
      simp
    · intro i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
      · change constantCoeff (toSeries k (ambientShear k r s (fromPoly k (MvPolynomial.X 0)))) = _
        rw [show fromPoly k (MvPolynomial.X 0) = parameter k by simp [fromPoly],ambientShear_parameter]
        simp
      · have hy : fromPoly k (MvPolynomial.X 1) = ratio k 1 := by simp [fromPoly]
        change constantCoeff (toSeries k (ambientShear k r s (fromPoly k (MvPolynomial.X 1)))) = _
        rw [hy,ambientShear_ratio,map_add,map_add,← hy,toSeries_fromPoly,const_at_origin]
        simp
      · have hz : fromPoly k (MvPolynomial.X 2) = ratio k 2 := by simp [fromPoly]
        change constantCoeff (toSeries k (ambientShear k r s (fromPoly k (MvPolynomial.X 2)))) = _
        rw [hz,ambientShear_ratio,map_add,map_add,← hz,toSeries_fromPoly,const_at_origin]
        simp
  change f p = 0 ↔ _
  rw [ev]

/-- The coordinate shear on the quotient by the formal surface equation. -/
def surfaceShear (F : Series k) (r s : k) :
    (Series k ⧸ Ideal.span {F}) ≃+* (Series k ⧸ Ideal.span {shear k r s F}) :=
  Ideal.quotientEquiv _ _ (shear k r s).toRingEquiv (by rw [Ideal.map_span,Set.image_singleton]; rfl)

theorem surfaceShear_coeff (F : Series k) (r s : k) (f : Series k) :
    surfaceShear k F r s (surfaceProjection k F f) =
      surfaceProjection k (shear k r s F) (shear k r s f) := rfl

private theorem sheared_chart_equiv_exists (F : Series k) (r s : k) :
    ∃ d : surfaceChart k F ≃+* surfaceChart k (shear k r s F), ∀ f : Series k,
      d (algebraMap _ _ (surfaceProjection k F f)) =
        algebraMap _ _ (surfaceProjection k (shear k r s F) (shear k r s f)) := by
  let T := shear k r s
  let e := surfaceShear k F r s
  let π := surfaceProjection k F
  let π' := surfaceProjection k (T F)
  have ideals : ((maximalIdeal (Series k)).map π).map e.toRingHom = (maximalIdeal (Series k)).map π' := by
    have comp : e.toRingHom.comp π = π'.comp T.toRingEquiv.toRingHom := RingHom.ext (surfaceShear_coeff k F r s)
    rw [Ideal.map_map,comp,← Ideal.map_map]
    exact congrArg (Ideal.map π') (IsLocalRing.map_maximalIdeal_of_surjective T.toRingEquiv.toRingHom T.surjective)
  have param : e (π (X 0)) = π' (X 0) := by
    rw [surfaceShear_coeff,shear_X]
    rfl
  obtain ⟨d,hd⟩ := affineBlowUpAlgebra.exists_equiv_over (a := π (X 0)) (b := π' (X 0)) e
    (Ideal.mem_map_of_mem π (variable_mem k 0)) ideals param
  exact ⟨d,fun f => hd (π f)⟩

/-- Transport the surface blowup chart through the change of direction. -/
def shearedChartEquiv (F : Series k) (r s : k) : surfaceChart k F ≃+* surfaceChart k (shear k r s F) :=
  (sheared_chart_equiv_exists k F r s).choose

theorem shearedChartEquiv_coeff (F : Series k) (r s : k) (f : Series k) :
    shearedChartEquiv k F r s (algebraMap _ _ (surfaceProjection k F f)) =
      algebraMap _ _ (surfaceProjection k (shear k r s F) (shear k r s f)) :=
  (sheared_chart_equiv_exists k F r s).choose_spec f

private theorem sheared_chart_square (F : Series k) (r s : k) :
    (shearedChartEquiv k F r s).toRingHom.comp (surfaceChartMap k F) =
      (surfaceChartMap k (shear k r s F)).comp (ambientShear k r s).toRingHom := by
  let T := shear k r s
  let π := surfaceProjection k (T F)
  let β := ((algebraMap _ (surfaceChart k (T F))).comp π).comp T.toRingEquiv.toRingHom
  have reg : β (X 0) ∈ nonZeroDivisors _ := by
    change algebraMap (Series k ⧸ Ideal.span {T F}) (surfaceChart k (T F)) (π (shear k r s (X 0))) ∈ _
    rw [shear_X]
    exact affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  apply affineBlowUpAlgebra.chart_map_ext (variable_mem k 0) β reg
  · apply RingHom.ext
    intro f
    change shearedChartEquiv k F r s (surfaceChartMap k F (coeffMap k f)) = _
    rw [surfaceChartMap_coeff]
    exact (sheared_chart_equiv_exists k F r s).choose_spec f
  · apply RingHom.ext
    intro f
    change surfaceChartMap k (T F) (ambientShear k r s (coeffMap k f)) = _
    rw [ambientShear_coeff,surfaceChartMap_coeff]
    rfl

/-- The scheme stalk at a point of the first surface blowup chart. -/
abbrev chartStalk (F : Series k) (z : PrimeSpectrum (surfaceChart k F)) :=
  let π := surfaceProjection k F
  let J := (maximalIdeal (Series k)).map π
  let x : J := ⟨π (X 0), Ideal.mem_map_of_mem π (variable_mem k 0)⟩
  (affineBlowUp J).presheaf.stalk (affineBlowUp.chart J x z)

/-- The stalk on the original scheme at [1:r:s] is the stalk at the chart
origin for the sheared input equation. -/
theorem stalk_at_rational_direction (F : Series k) (r s : k) (z : PrimeSpectrum (surfaceChart k F))
    (above : z.asIdeal.comap (surfaceChartMap k F) = centerAt k r s) :
    ∃ z' : PrimeSpectrum (surfaceChart k (shear k r s F)),
      z'.asIdeal.comap (surfaceChartMap k (shear k r s F)) = center k ∧
        Nonempty (chartStalk k F z ≃+* chartStalk k (shear k r s F) z') := by
  let F' := shear k r s F
  let d := shearedChartEquiv k F r s
  let z' := PrimeSpectrum.comap d.symm.toRingHom z
  have hp : z.asIdeal = z'.asIdeal.comap d.toRingHom := by
    change z.asIdeal = (z.asIdeal.comap d.symm.toRingHom).comap d.toRingHom
    rw [Ideal.comap_comap, show d.symm.toRingHom.comp d.toRingHom = RingHom.id _ from
      RingHom.ext d.symm_apply_apply, Ideal.comap_id]
  refine ⟨z',?_,?_⟩
  · apply Ideal.comap_injective_of_surjective (ambientShear k r s).toRingHom (ambientShear k r s).surjective
    change (z'.asIdeal.comap (surfaceChartMap k F')).comap (ambientShear k r s).toRingHom = centerAt k r s
    rw [Ideal.comap_comap,← sheared_chart_square,← Ideal.comap_comap,← hp,above]
  · let π := surfaceProjection k F
    let J := (maximalIdeal (Series k)).map π
    let x : J := ⟨π (X 0), Ideal.mem_map_of_mem π (variable_mem k 0)⟩
    let π' := surfaceProjection k F'
    let J' := (maximalIdeal (Series k)).map π'
    let x' : J' := ⟨π' (X 0), Ideal.mem_map_of_mem π' (variable_mem k 0)⟩
    let l := Localization.localRingEquiv z.asIdeal z'.asIdeal d hp
    let e := openChartStalk (B := surfaceChart k F) (affineBlowUp.chart J x) z
    let e' := openChartStalk (B := surfaceChart k F') (affineBlowUp.chart J' x') z'
    exact ⟨(e.trans l).trans e'.symm⟩

/-- On the original first chart, any rational direction is decided by
the centered quadratic and cubic coefficients of its sheared equation. -/
theorem singular_stalk_at_rational_direction_iff (F : Series k) (r s : k)
    (q : TernaryConicCoefficients k) (initial : truncTotal 3 (shear k r s F) = q.equation)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) (onConic : q.xx = 0)
    (z : PrimeSpectrum (surfaceChart k F)) (above : z.asIdeal.comap (surfaceChartMap k F) = centerAt k r s) :
    (¬ IsRegularLocalRing (chartStalk k F z)) ↔
      ![1, 0, 0] ∈ q.form.radical ∧ coeff (Finsupp.single 0 3) (shear k r s F) = 0 := by
  obtain ⟨z',hc,⟨e⟩⟩ := stalk_at_rational_direction k F r s z above
  suffices reg : IsRegularLocalRing (chartStalk k F z) ↔ IsRegularLocalRing (chartStalk k (shear k r s F) z') from
    (not_congr reg).trans (singular_stalk_iff k (shear k r s F) q initial nonzero onConic z' hc)
  exact ⟨fun h => IsRegularLocalRing.of_ringEquiv e,fun h => IsRegularLocalRing.of_ringEquiv e.symm⟩

end Resolution.Lipman.FormalPointChart
