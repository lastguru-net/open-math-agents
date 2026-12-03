import research.Resolution.FormalDoubleLineInfinity

/-! The calculation at infinity takes place on the second affine chart of
the point blowup of the original formal hypersurface. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

abbrev secondSurfaceChart (F : Series k) : Type u :=
  affineBlowUpAlgebra ((maximalIdeal (Series k)).map (surfaceProjection k F)) (surfaceProjection k F (X 1))

private theorem exists_second_chart_equiv (F : Series k) :
    ∃ d : secondSurfaceChart k F ≃+* surfaceChart k (oppositeEquation k F), ∀ f : Series k,
      d (algebraMap _ _ (surfaceProjection k F f)) =
        algebraMap _ _ (surfaceProjection k (oppositeEquation k F) (oppositeEquation k f)) := by
  let T := renameEquiv k (Equiv.swap (0 : Fin 3) 1)
  let π := surfaceProjection k F
  let π' := surfaceProjection k (oppositeEquation k F)
  let e : (Series k ⧸ Ideal.span {F}) ≃+* _ := Ideal.quotientEquiv _ (Ideal.span {oppositeEquation k F})
    T.toRingEquiv (by rw [Ideal.map_span,Set.image_singleton]; rfl)
  have ideals : ((maximalIdeal (Series k)).map π).map e.toRingHom = (maximalIdeal (Series k)).map π' := by
    have comp : e.toRingHom.comp π = π'.comp T.toRingEquiv.toRingHom := RingHom.ext fun _ => rfl
    rw [Ideal.map_map,comp,← Ideal.map_map]
    exact congrArg (Ideal.map π') (IsLocalRing.map_maximalIdeal_of_surjective T.toRingEquiv.toRingHom T.surjective)
  have param : e (π (X 1)) = π' (X 0) := by
    change π' (T (X 1)) = π' (X 0)
    simp [T]
  obtain ⟨d,hd⟩ := affineBlowUpAlgebra.exists_equiv_over (a := π (X 1)) (b := π' (X 0)) e
    (Ideal.mem_map_of_mem π (variable_mem k 1)) ideals param
  exact ⟨d,fun f => hd (π f)⟩

/-- Exchanging x and y identifies the second chart with the first chart for
the permuted equation. -/
def secondChartEquiv (F : Series k) : secondSurfaceChart k F ≃+* surfaceChart k (oppositeEquation k F) :=
  (exists_second_chart_equiv k F).choose

theorem secondChartEquiv_coeff (F f : Series k) :
    secondChartEquiv k F (algebraMap _ _ (surfaceProjection k F f)) =
      algebraMap _ _ (surfaceProjection k (oppositeEquation k F) (oppositeEquation k f)) :=
  (exists_second_chart_equiv k F).choose_spec f

abbrev secondChartStalk (F : Series k) (z : PrimeSpectrum (secondSurfaceChart k F)) :=
  let π := surfaceProjection k F
  let J := (maximalIdeal (Series k)).map π
  let y : J := ⟨π (X 1),Ideal.mem_map_of_mem π (variable_mem k 1)⟩
  (affineBlowUp J).presheaf.stalk (affineBlowUp.chart J y z)

def oppositePoint (F : Series k) (z : PrimeSpectrum (secondSurfaceChart k F)) :
    PrimeSpectrum (surfaceChart k (oppositeEquation k F)) :=
  PrimeSpectrum.comap (secondChartEquiv k F).symm.toRingHom z

theorem second_chart_stalk_equiv (F : Series k) (z : PrimeSpectrum (secondSurfaceChart k F)) :
    Nonempty (secondChartStalk k F z ≃+* chartStalk k (oppositeEquation k F) (oppositePoint k F z)) := by
  let π := surfaceProjection k F
  let J := (maximalIdeal (Series k)).map π
  let y : J := ⟨π (X 1),Ideal.mem_map_of_mem π (variable_mem k 1)⟩
  let F' := oppositeEquation k F
  let π' := surfaceProjection k F'
  let J' := (maximalIdeal (Series k)).map π'
  let x' : J' := ⟨π' (X 0),Ideal.mem_map_of_mem π' (variable_mem k 0)⟩
  let d := secondChartEquiv k F
  let z' := oppositePoint k F z
  have hp : z.asIdeal = z'.asIdeal.comap d.toRingHom := by
    change z.asIdeal = (z.asIdeal.comap d.symm.toRingHom).comap d.toRingHom
    rw [Ideal.comap_comap,show d.symm.toRingHom.comp d.toRingHom = RingHom.id _ from
      RingHom.ext d.symm_apply_apply,Ideal.comap_id]
  let loc := Localization.localRingEquiv z.asIdeal z'.asIdeal d hp
  let e := openChartStalk (B := secondSurfaceChart k F) (affineBlowUp.chart J y) z
  let e' := openChartStalk (B := surfaceChart k F') (affineBlowUp.chart J' x') z'
  exact ⟨(e.trans loc).trans e'.symm⟩

/-- For a quadratic exceptional cubic, a singularity at [0:1:0] on the
original point blowup has a non-double tangent conic. -/
theorem second_chart_nondouble (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (deg : ((conePlane (truncTotal 4 F)).coeff 3).natDegree = 2)
    (z : PrimeSpectrum (secondSurfaceChart k F)) (above :
      (oppositePoint k F z).asIdeal.comap (surfaceChartMap k (oppositeEquation k F)) = centerAt k 0 0)
    (singular : ¬ IsRegularLocalRing (secondChartStalk k F z)) :
    let L := secondChartStalk k F z
    ∃ (H : Series k) (q : TernaryConicCoefficients k),
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* (Series k ⧸ Ideal.span {H})) ∧
      truncTotal 3 H = q.equation ∧ ¬ q.IsDoubleLine := by
  obtain ⟨e⟩ := second_chart_stalk_equiv k F z
  have hs : ¬ IsRegularLocalRing (chartStalk k (oppositeEquation k F) (oppositePoint k F z)) :=
    fun h => singular (IsRegularLocalRing.of_ringEquiv e.symm)
  obtain ⟨H,q,⟨E⟩,tangent,simple⟩ := quadratic_cubic_stalk_at_infinity k F initial deg _ above hs
  obtain ⟨M⟩ := completion_local_equiv e
  exact ⟨H,q,⟨M.trans E⟩,tangent,simple⟩

private theorem singular_on_chart (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (r : k) (z : PrimeSpectrum (surfaceChart k F))
    (above : z.asIdeal.comap (surfaceChartMap k F) = centerAt k r 0) :
    (¬ IsRegularLocalRing (chartStalk k F z)) ↔ ((conePlane (truncTotal 4 F)).coeff 3).IsRoot r := by
  let q : TernaryConicCoefficients k := ⟨0,0,0,0,0,1⟩
  have start : truncTotal 3 F = q.equation := by simpa [q,TernaryConicCoefficients.equation] using initial
  have nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by simp [q,planeConic,MvPolynomial.X_ne_zero]
  have rad : ![1,r,0] ∈ q.form.radical := by
    simp [q,QuadraticMap.mem_radical_iff',TernaryConicCoefficients.form,ternaryConic_apply,Matrix.vecHead,Matrix.vecTail]
  obtain ⟨b,c,pres⟩ := canonical_cubic_chart k F initial
  rw [singular_directions_on_first_chart k F q r 0 start nz (QuadraticMap.mem_radical_iff'.mp rad).1 z above,
    and_iff_right rad,double_line_cubic_eval k F _ b c pres]
  rfl

/-- At [0:1:0] on the original scheme, singularity is equivalent to vanishing
of the top coefficient of the exceptional cubic in the first chart. -/
theorem singular_second_chart_iff (F : Series k) (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (z : PrimeSpectrum (secondSurfaceChart k F)) (above :
      (oppositePoint k F z).asIdeal.comap (surfaceChartMap k (oppositeEquation k F)) = centerAt k 0 0) :
    (¬ IsRegularLocalRing (secondChartStalk k F z)) ↔ ((conePlane (truncTotal 4 F)).coeff 3).coeff 3 = 0 := by
  obtain ⟨e⟩ := second_chart_stalk_equiv k F z
  have reg : IsRegularLocalRing (secondChartStalk k F z) ↔
      IsRegularLocalRing (chartStalk k (oppositeEquation k F) (oppositePoint k F z)) :=
    ⟨fun _ => IsRegularLocalRing.of_ringEquiv e,fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩
  rw [not_congr reg,singular_on_chart k _ (opposite_double_line_tangent k F initial) 0 _ above,
    opposite_exceptional_cubic]
  simp [Polynomial.IsRoot,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_reflect,
    Polynomial.revAt_le (by decide : 0 ≤ 3)]

private theorem projective_root_set (h : Polynomial k) (nh : h ≠ 0) (deg : h.natDegree ≤ 3) :
    ∃ S : Finset (Option k), S.card ≤ 3 ∧ (∀ r : k, some r ∈ S ↔ h.IsRoot r) ∧ (none ∈ S ↔ h.coeff 3 = 0) := by
  classical
  let B := h.roots.toFinset.map ⟨some,Option.some_injective k⟩
  have finite (r : k) : some r ∈ B ↔ h.IsRoot r := by simp [B,Polynomial.mem_roots nh]
  have absent : none ∉ B := by simp [B]
  have bound : B.card ≤ h.natDegree := by
    simpa [B] using (Multiset.toFinset_card_le h.roots).trans (Polynomial.card_roots' h)
  by_cases inf : h.coeff 3 = 0
  · have lt : h.natDegree < 3 := by
      by_contra!
      have eq : h.natDegree = 3 := by omega
      exact Polynomial.leadingCoeff_ne_zero.mpr nh (by simpa [Polynomial.leadingCoeff,eq] using inf)
    refine ⟨insert none B,?_,fun r => by simpa using finite r,by simp [inf]⟩
    rw [Finset.card_insert_of_notMem absent]
    omega
  · exact ⟨B,bound.trans deg,finite,by simp [absent,inf]⟩

/-- Even after any field extension, the two charts of the original blowup
together have at most three singular directions on the whole exceptional line.
A finite coordinate is represented by some r, infinity by none. -/
theorem normal_double_line_projective_bound {K : Type*} [Field K] (φ : k →+* K) (F : Series k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    [IsDomain (surfaceChart k F)] [IsIntegrallyClosed (surfaceChart k F)] :
    let F' := MvPowerSeries.map φ F
    ∃ S : Finset (Option K), S.card ≤ 3 ∧
      (∀ r : K, ∀ z : PrimeSpectrum (surfaceChart K F'), z.asIdeal.comap (surfaceChartMap K F') = centerAt K r 0 →
        ((¬ IsRegularLocalRing (chartStalk K F' z)) ↔ some r ∈ S)) ∧
      (∀ z : PrimeSpectrum (secondSurfaceChart K F'), (oppositePoint K F' z).asIdeal.comap
        (surfaceChartMap K (oppositeEquation K F')) = centerAt K 0 0 →
        ((¬ IsRegularLocalRing (secondChartStalk K F' z)) ↔ none ∈ S)) := by
  intro F'
  obtain ⟨h,b,c,nh,deg,eq⟩ := normal_double_line_cubic k F initial
  have start : truncTotal 3 F' = (MvPolynomial.X 2)^2 := by simp [F',map_truncation,initial]
  have line := conePlane_chart_cubic _ _ _ _ (cubic_after_extension φ F h b c eq)
  change (conePlane (truncTotal 4 F')).coeff 3 = h.map φ at line
  obtain ⟨S,card,finite,inf⟩ := projective_root_set K (h.map φ)
    ((Polynomial.map_ne_zero_iff φ.injective).mpr nh) (Polynomial.natDegree_map_le.trans deg)
  exact ⟨S,card,fun r z above => (singular_on_chart K F' start r z above).trans (line ▸ (finite r).symm),
    fun z above => (singular_second_chart_iff K F' start z above).trans (line ▸ inf.symm)⟩

end Resolution.Lipman.FormalPointChart
