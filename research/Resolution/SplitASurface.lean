import research.Resolution.OrdinaryDoublePoint

/-! Point blowups of the split hypersurfaces yz = xⁿ over perfect fields.
In the only possible singular chart the exponent drops by two. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry MvPowerSeries IsLocalRing
universe u
variable (k : Type u) [Field k]

/-- The completed hypersurface equation of a split type A point. -/
def splitAEquation (n : ℕ) : Series k := X 1 * X 2 - X 0 ^ n
private theorem trunc_yz :
    truncTotal 3 (X 1 * X 2 : Series k) = MvPolynomial.X 1 * MvPolynomial.X 2 := by
  let P : MvPolynomial (Fin 3) k := MvPolynomial.X 1 * MvPolynomial.X 2
  change truncTotal 3 (X 1 * X 2 : Series k) = P
  rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_X, ← MvPolynomial.coe_mul]
  apply (truncTotal_coe_eq_self_iff _ (by decide : 3 ≠ 0)).mpr
  exact lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) (by simp)
private theorem trunc_power_high (n : ℕ) : truncTotal 3 ((X 0 : Series k) ^ (n + 3)) = 0 := by
  ext d
  rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero]
  split_ifs with h
  · rw [coeff_X_pow, if_neg]
    rintro rfl
    simp at h
  · rfl
private theorem trunc_power_two : truncTotal 3 ((X 0 : Series k)^2) = MvPolynomial.X 0 ^ 2 := by
  rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_pow]
  exact (truncTotal_coe_eq_self_iff _ (by decide : 3 ≠ 0)).mpr (by simp)
private theorem linear_nonzero :
    coeff (Finsupp.single (0 : Fin 3) 1) (splitAEquation k 1) ≠ 0 := by
  rw [splitAEquation,pow_one,map_sub,← MvPolynomial.coe_X 1,← MvPolynomial.coe_X 2,
    ← MvPolynomial.coe_mul,MvPolynomial.coeff_coe]
  have miss : MvPolynomial.coeff (Finsupp.single (0 : Fin 3) 1)
      (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) k) = 0 := by
    rw [MvPolynomial.coeff_mul_X']
    simp
  simp [miss]

private def splitConic (a : k) : TernaryConicCoefficients k := ⟨a,0,0,0,1,0⟩
private theorem transverse (a : k) {w : Fin 3 → k} (h : w ∈ (splitConic k a).form.radical) :
    w 1 = 0 ∧ w 2 = 0 := by
  obtain ⟨val,polar⟩ := QuadraticMap.mem_radical_iff'.mp h
  have y := polar ![0,1,0]
  have z := polar ![0,0,1]
  simp [splitConic,TernaryConicCoefficients.form,ternaryConic_apply] at val y z
  change a * (w 0 * w 0) + w 1 * w 2 = 0 at val
  change a * (w 0 * w 0) + (w 1 + 1) * w 2 = 0 at y
  change a * (w 0 * w 0) + w 1 * (w 2 + 1) = 0 at z
  exact ⟨by linear_combination z - val, by linear_combination y - val⟩
private theorem ordinary : (splitConic k (-1)).form.radical = ⊥ := by
  apply le_bot_iff.mp
  intro w h
  obtain ⟨y,z⟩ := transverse k _ h
  have x := (QuadraticMap.mem_radical_iff'.mp h).1
  simp [splitConic,TernaryConicCoefficients.form,ternaryConic_apply,y,z] at x
  change w = 0
  funext i
  fin_cases i <;> simp_all
private theorem nondouble : ¬ (splitConic k 0).IsDoubleLine := by
  rintro ⟨j,l,h⟩
  let y : Fin 3 → k := ![0,1,0]
  let z : Fin 3 → k := ![0,0,1]
  have hy : 0 = j*(l y)^2 := by simpa [splitConic,TernaryConicCoefficients.form,ternaryConic_apply,y] using h y
  have hz : 0 = j*(l z)^2 := by simpa [splitConic,TernaryConicCoefficients.form,ternaryConic_apply,z] using h z
  have both := h (y+z)
  rw [l.map_add] at both
  have one : (splitConic k 0).form (y+z) = 1 := by
    simp [splitConic,TernaryConicCoefficients.form,ternaryConic_apply,y,z]
  rw [one] at both
  have jn : j ≠ 0 := by intro hj; simp [hj] at both
  have ly := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp hy.symm).resolve_left jn)
  have lz := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp hz.symm).resolve_left jn)
  simp [ly,lz] at both

private theorem tangent_two : truncTotal 3 (splitAEquation k 2) = (splitConic k (-1)).equation := by
  simp [splitAEquation,splitConic,TernaryConicCoefficients.equation,trunc_yz,trunc_power_two]
  ring

private theorem tangent_high (n : ℕ) :
    truncTotal 3 (splitAEquation k (n+3)) = (splitConic k 0).equation := by
  simp [splitAEquation,splitConic,TernaryConicCoefficients.equation,trunc_yz,trunc_power_high]

private theorem transform (n : ℕ) :
    formalBlowupSubstitution k (splitAEquation k (n+2)) = X 0^2 * splitAEquation k n := by
  simp [splitAEquation,formalBlowupSubstitution_X,pow_add]
  ring

/-- If the radical of a nondouble tangent conic points along the x-axis,
every singular point of the exceptional fiber has the completed equation
obtained by dividing the x-chart transform by x². -/
theorem singular_child_on_axis [PerfectField k] (F next : Series k) (q : TernaryConicCoefficients k)
    (tangent : truncTotal 3 F = q.equation) (nd : ¬ q.IsDoubleLine) (onConic : q.xx = 0)
    (direction : ∀ w ∈ q.form.radical, w 1 = 0 ∧ w 2 = 0)
    (transform : formalBlowupSubstitution k F = X 0^2 * next)
    (p : affineBlowUp (surfaceCenterIdeal k F)) (hp : SingularOnFiber k F p) :
    let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
    Nonempty (AdicCompletion (maximalIdeal L) L ≃+* Surface k next) ∧ next ∈ maximalIdeal (Series k)^2 := by
  have nz := q.planeConic_ne_zero_of_nondouble nd
  obtain ⟨w,nw,rad,charts⟩ := nondouble_singular_direction_on_fiber k F q tangent nd p hp
  obtain ⟨y,z⟩ := direction _ rad
  have x : w 0 ≠ 0 := by
    intro x
    apply nw
    funext i
    fin_cases i <;> assumption
  obtain ⟨v,rfl⟩ := (charts 0).mpr x
  obtain ⟨_,r,s,above,dir,_⟩ := nondouble_singular_exceptional_point k F q tangent nz
    nd v ((first_chart_over k F v).mp hp.1) hp.2
  obtain ⟨hr,hs⟩ := direction _ dir
  change r = 0 at hr
  change s = 0 at hs
  subst r
  subst s
  have recentered := stalk_at_rational_direction k F 0 0 v above
  rw [shear_zero] at recentered
  obtain ⟨v',centered,⟨E⟩⟩ := recentered
  have sing : ¬ IsRegularLocalRing (chartStalk k F v') := fun h =>
    hp.2 (IsRegularLocalRing.of_ringEquiv E.symm)
  obtain ⟨G,_,⟨M⟩,chart,_,_,sq,_,_⟩ :=
    next_equation_at_singular_stalk k F q tangent nz onConic v' centered sing
  have xn : (X 0 : Series k) ≠ 0 := by
    intro h
    have coeff_zero := congrArg (coeff (Finsupp.single (0 : Fin 3) 1) : Series k → k) h
    simp at coeff_zero
  have eq : G = next :=
    mul_left_cancel₀ (pow_ne_zero 2 xn) (chart.symm.trans transform)
  subst G
  obtain ⟨C⟩ := completion_local_equiv E
  exact ⟨⟨C.trans M⟩,sq.1⟩

private theorem singular_child [PerfectField k] (n : ℕ)
    (p : affineBlowUp (surfaceCenterIdeal k (splitAEquation k (n+3))))
    (hp : SingularOnFiber k (splitAEquation k (n+3)) p) :
    let L := (affineBlowUp (surfaceCenterIdeal k (splitAEquation k (n+3)))).presheaf.stalk p
    Nonempty (AdicCompletion (maximalIdeal L) L ≃+* Surface k (splitAEquation k (n+1))) ∧
      splitAEquation k (n+1) ∈ maximalIdeal (Series k)^2 := by
  exact singular_child_on_axis k _ _ _ (tangent_high k n) (nondouble k) rfl
    (fun _ h => transverse k 0 h) (transform k (n+1)) p hp

/-- After at most ⌊n/2⌋ further point blowups past the initial blowup,
all exceptional stalks of yz = xⁿ⁺² are regular. -/
theorem regular_formal_fibers_split_A [PerfectField k] (n : ℕ) :
    RegularFormalFibers (n/2) k (splitAEquation k (n+2)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact regular_formal_fiber_of_ordinary_double_point k _ _ (tangent_two k) (ordinary k)
    | 1 =>
      intro p hp
      have mem := (singular_child k 0 p hp).2
      rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at mem
      exact linear_nonzero k (coeff_of_lt_order (lt_of_lt_of_le (by norm_num [Finsupp.degree_single]) mem))
    | n+2 =>
      rw [show (n+2)/2 = n/2+1 by omega]
      intro p hp
      obtain ⟨E,_⟩ := singular_child k (n+1) p hp
      exact ⟨k,inferInstance,splitAEquation k (n+2),E,ih n (by omega)⟩

end Resolution.Lipman.FormalPointChart
