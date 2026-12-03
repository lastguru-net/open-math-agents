import research.Resolution.FormalDoublePointLinearPart

/-! Quadratic tangent equations at successive formal double points. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

private def sqIndex (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 2
private def crossIndex (i j : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1

/-- The six quadratic coefficients of a formal surface equation in chart coordinates. -/
def quadraticPart (H : Series k) : TernaryConicCoefficients k where
  xx := coeff (sqIndex 0) H
  xy := coeff (crossIndex 0 1) H
  xz := coeff (crossIndex 0 2) H
  yy := coeff (sqIndex 1) H
  yz := coeff (crossIndex 1 2) H
  zz := coeff (sqIndex 2) H

private theorem degree_two_indices {d : Fin 3 →₀ ℕ} (h : d.degree = 2) :
    d = sqIndex 0 ∨ d = crossIndex 0 1 ∨ d = crossIndex 0 2 ∨
    d = sqIndex 1 ∨ d = crossIndex 1 2 ∨ d = sqIndex 2 := by
  have sum : d 0 + d 1 + d 2 = 2 := by simpa [Finsupp.degree_eq_sum,Fin.sum_univ_three,add_assoc] using h
  have coords : (d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 0) ∨
      (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 1) ∨ (d 0 = 0 ∧ d 1 = 2 ∧ d 2 = 0) ∨
      (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 1) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 2) := by omega
  have cs : ∀ a b : Fin 3 →₀ ℕ, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
    intro a b h0 h1 h2
    ext i
    fin_cases i <;> assumption
  apply coords.imp _ (Or.imp _ (Or.imp _ (Or.imp _ (Or.imp _ _)))) <;>
    rintro ⟨h0,h1,h2⟩ <;> apply cs <;> simp [sqIndex,crossIndex,h0,h1,h2]

private theorem equation_coeff (q : TernaryConicCoefficients k) (d : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff d q.equation =
      (if sqIndex 0 = d then q.xx else 0) + (if crossIndex 0 1 = d then q.xy else 0) +
      (if crossIndex 0 2 = d then q.xz else 0) + (if sqIndex 1 = d then q.yy else 0) +
      (if crossIndex 1 2 = d then q.yz else 0) + (if sqIndex 2 = d then q.zz else 0) := by
  simp only [TernaryConicCoefficients.equation, MvPolynomial.C_mul_X_pow_eq_monomial,
    MvPolynomial.C_mul_X_eq_monomial]
  simp only [MvPolynomial.X,MvPolynomial.monomial_mul,mul_one,
    MvPolynomial.coeff_add,MvPolynomial.coeff_monomial,sqIndex,crossIndex]
  congr 1

private theorem same_index {d e : Fin 3 →₀ ℕ} : d = e ↔ d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0,h1,h2⟩
    ext i
    fin_cases i <;> assumption

/-- The coefficient of the square of the first variable is the first
coefficient of the tangent conic. -/
theorem coeff_first_square_of_tangent (F : Series k) (q : TernaryConicCoefficients k)
    (jet : truncTotal 3 F = q.equation) : coeff (Finsupp.single (0 : Fin 3) 2) F = q.xx := by
  change coeff (sqIndex 0) F = _
  rw [← coeff_truncTotal F (by simp [sqIndex] : (sqIndex 0).degree < 3),jet,equation_coeff]
  simp [same_index,sqIndex,crossIndex]

/-- At a singular hypersurface, its truncation through degree two is exactly
the conic obtained from the six indicated coefficients. -/
theorem truncTotal_eq_quadraticPart (H : Series k) (sing : H ∈ maximalIdeal (Series k)^2) :
    truncTotal 3 H = (quadraticPart k H).equation := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [equation_coeff]
  by_cases hd : d.degree = 2
  · rw [coeff_truncTotal _ (by omega : d.degree < 3)]
    rcases degree_two_indices hd with h|h|h|h|h|h <;> subst d <;>
      simp [quadraticPart,same_index,sqIndex,crossIndex]
  · have hs (i : Fin 3) : sqIndex i ≠ d := by rintro rfl; simp [sqIndex] at hd
    have hc (i j : Fin 3) : crossIndex i j ≠ d := by rintro rfl; simp [crossIndex] at hd
    simp only [if_neg (hs _),if_neg (hc _ _),add_zero]
    by_cases h : d.degree < 2
    · rw [coeff_truncTotal _ (by omega : d.degree < 3)]
      rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at sing
      exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h) sing)
    · exact coeff_truncTotal_eq_zero _ (by omega)

/-- A singular centered transform of a formal double point is again a
double point. Its explicit quadratic equation retains the binary part of the old
tangent cone, including when that cone is a double line. -/
theorem next_double_point_tangent {F H : Series k} (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (chart : formalBlowupSubstitution k F = (X 0)^2*H) (direction : ![1,0,0] ∈ q.form.radical)
    (cubic : coeff (Finsupp.single 0 3) F = 0) :
    let r := quadraticPart k H
    truncTotal 3 H = r.equation ∧
      planeConic r.xx r.xy r.xz r.yy r.yz r.zz ≠ 0 ∧
      (H ∈ maximalIdeal (Series k)^2 ∧ H ∉ maximalIdeal (Series k)^3) ∧
      (q.yy = r.yy ∧ q.yz = r.yz ∧ q.zz = r.zz) ∧
      (GoodConicCoordinate q.form (LinearMap.proj 0) → GoodConicCoordinate r.form (LinearMap.proj 0)) := by
  let r := quadraticPart k H
  obtain ⟨axis,tr⟩ := QuadraticMap.mem_radical_iff'.mp direction
  have xx : q.xx = 0 := by simpa [TernaryConicCoefficients.form, ternaryConic_apply] using axis
  have hy := tr ![0,1,0]
  have hz := tr ![0,0,1]
  simp [TernaryConicCoefficients.form, ternaryConic_apply,xx] at hy hz
  have xy : q.xy = 0 := by linear_combination hy
  have xz : q.xz = 0 := by linear_combination hz
  have sq := (formal_transform_mem_sq_iff k q initial chart xx).mpr ⟨cubic,xy,xz⟩
  have tangent : truncTotal 3 H = r.equation := truncTotal_eq_quadraticPart k H sq
  obtain ⟨yy,yz,zz⟩ := q.formal_chart_transform_binary_part r initial direction chart tangent
  have binary : ¬ (r.yy = 0 ∧ r.yz = 0 ∧ r.zz = 0) := by
    rintro ⟨hd,he,hf⟩
    exact nonzero (by simp [planeConic,xx,xy,xz,yy,yz,zz,hd,he,hf])
  have nz : planeConic r.xx r.xy r.xz r.yy r.yz r.zz ≠ 0 := by
    intro h
    apply binary
    have eq : planeConic r.xx r.xy r.xz r.yy r.yz r.zz = planeConic (0 : k) 0 0 0 0 0 :=
      h.trans (by simp [planeConic])
    exact (planeConic_coefficients eq).2.2.2
  have notCube : H ∉ maximalIdeal (Series k)^3 := by
    intro h
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at h
    have low (d : Fin 3 →₀ ℕ) (hd : d.degree = 2) : coeff d H = 0 :=
      coeff_of_lt_order (lt_of_lt_of_le (by rw [hd]; decide) h)
    exact binary ⟨low _ (by simp [sqIndex]),low _ (by simp [crossIndex]),low _ (by simp [sqIndex])⟩
  exact ⟨tangent,nz,⟨sq,notCube⟩,⟨yy,yz,zz⟩,
    q.good_coordinate_on_formal_chart_transform r initial direction chart tangent⟩

/-- At every singular stalk above the centered point, completion yields
another explicit formal double-point equation to which the same chart theorem
applies. A good coordinate continues to be good for this new equation. -/
theorem next_equation_at_singular_stalk (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0)
    (onConic : q.xx = 0) (z : PrimeSpectrum (surfaceChart k F))
    (hcenter : z.asIdeal.comap (surfaceChartMap k F) = center k) :
    let π := surfaceProjection k F
    let J := (maximalIdeal (Series k)).map π
    let x : J := ⟨π (X 0), Ideal.mem_map_of_mem π (variable_mem k 0)⟩
    let L := (affineBlowUp J).presheaf.stalk (affineBlowUp.chart J x z)
    (¬ IsRegularLocalRing L) →
      ∃ (H : Series k) (r : TernaryConicCoefficients k),
        Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series k ⧸ Ideal.span {H})) ∧
        formalBlowupSubstitution k F = X 0^2*H ∧ truncTotal 3 H = r.equation ∧
        planeConic r.xx r.xy r.xz r.yy r.yz r.zz ≠ 0 ∧
        (H ∈ maximalIdeal (Series k)^2 ∧ H ∉ maximalIdeal (Series k)^3) ∧
        (q.yy = r.yy ∧ q.yz = r.yz ∧ q.zz = r.zz) ∧
        (GoodConicCoordinate q.form (LinearMap.proj 0) → GoodConicCoordinate r.form (LinearMap.proj 0)) := by
  intro π J x L hs
  obtain ⟨direction,cubic⟩ := (singular_stalk_iff k F q initial nonzero onConic z hcenter).mp hs
  obtain ⟨H,p,hp,hpc,hF,_,E,_⟩ := completed_double_point_chart_at_center k F q initial nonzero onConic
  have sur := surfaceChartMap_surjective_of_double_point k F q initial nonzero
  have eq : p = z.asIdeal := Ideal.comap_injective_of_surjective _ sur (hpc.trans hcenter.symm)
  subst p
  let e := openChartStalk (B := surfaceChart k F) (affineBlowUp.chart J x) z
  obtain ⟨l⟩ := completion_local_equiv e
  exact ⟨H,quadraticPart k H,⟨l.trans E⟩,hF,next_double_point_tangent k q initial nonzero hF direction cubic⟩

end Resolution.Lipman.FormalPointChart
