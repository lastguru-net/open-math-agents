import research.Resolution.FormalChartRecenter
import research.Resolution.GlobalIdealBlowup
import Mathlib.RingTheory.MvPowerSeries.Rename

/-! Coordinate charts on the blowup of a formal hypersurface at its closed
point. Each chart is the first one after exchanging its parameter with x. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries CategoryTheory
universe u
variable (k : Type u) [Field k]

abbrev surfaceCenterIdeal (F : Series k) := (maximalIdeal (Series k)).map (surfaceProjection k F)

abbrev centerCoordinate (F : Series k) (i : Fin 3) : surfaceCenterIdeal k F :=
  ⟨surfaceProjection k F (X i),Ideal.mem_map_of_mem _ (variable_mem k i)⟩

abbrev coordinateChart (F : Series k) (i : Fin 3) :=
  affineBlowUp.chart (surfaceCenterIdeal k F) (centerCoordinate k F i)

/-- The inverse image of the center in the chart of a is cut out by a. -/
theorem over_center_on_chart {R : Type*} [CommRing R] (J : Ideal R) (a : J)
    (z : PrimeSpectrum (affineBlowUpAlgebra J a)) :
    J ≤ ((affineBlowUp.π J) ((affineBlowUp.chart J a) z)).asIdeal ↔
      algebraMap R (affineBlowUpAlgebra J a) a ∈ z.asIdeal := by
  have base := congrArg (fun f : (AlgebraicGeometry.Spec (.of (affineBlowUpAlgebra J a))) ⟶ _ => f z)
    (affineBlowUp.chart_π J a)
  change J ≤ ((affineBlowUp.π J) ((affineBlowUp.chart J a) z)).asIdeal ↔ _
  rw [show (affineBlowUp.π J) ((affineBlowUp.chart J a) z) = _ from base]
  change J ≤ z.asIdeal.comap (algebraMap R _) ↔ _
  rw [← Ideal.map_le_iff_le_comap,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton a.property,
    Ideal.span_singleton_le_iff_mem]

/-- A singular point of the point blowup lying over the center. -/
def SingularOnFiber (F : Series k) (p : affineBlowUp (surfaceCenterIdeal k F)) : Prop :=
  surfaceCenterIdeal k F ≤ (affineBlowUp.π _ p).asIdeal ∧
    ¬ IsRegularLocalRing ((affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p)

theorem first_chart_over (F : Series k) (z : PrimeSpectrum (surfaceChart k F)) :
    surfaceCenterIdeal k F ≤ (affineBlowUp.π _ (coordinateChart k F 0 z)).asIdeal ↔
      surfaceChartMap k F (parameter k) ∈ z.asIdeal := by
  rw [parameter,surfaceChartMap_coeff]
  exact over_center_on_chart _ (centerCoordinate k F 0) z


theorem exists_coordinate_chart (F : Series k) (p : affineBlowUp (surfaceCenterIdeal k F)) :
    ∃ i, p ∈ (coordinateChart k F i).opensRange := by
  let J := surfaceCenterIdeal k F
  let s := Set.range fun i : Fin 3 => surfaceProjection k F (X i)
  have span : Ideal.span s = J := by
    change _ = (maximalIdeal (Series k)).map _
    rw [maximalIdeal_eq_span_range_X,Ideal.map_span,← Set.range_comp]
    rfl
  obtain ⟨⟨y,i,hi⟩,mem⟩ := affineBlowUp.exists_mem_opensRange_chart_of_span_eq J s span p
  subst y
  exact ⟨i,mem⟩

abbrev coordinateChartRing (F : Series k) (i : Fin 3) : Type u :=
  affineBlowUpAlgebra (surfaceCenterIdeal k F) (centerCoordinate k F i)

abbrev swappedEquation (i : Fin 3) := renameEquiv k (Equiv.swap (0 : Fin 3) i)

theorem trunc_rename (e : Fin 3 ≃ Fin 3) (F : Series k) (n : ℕ) :
    truncTotal n (renameEquiv k e F) = MvPolynomial.rename e (truncTotal n F) := by
  ext d
  obtain ⟨m,rfl⟩ := Finsupp.mapDomain_surjective e.surjective d
  rw [MvPolynomial.coeff_rename_mapDomain _ e.injective]
  by_cases low : m.degree < n
  · rw [coeff_truncTotal _ (by simpa using low),coeff_truncTotal _ low]
    simpa [Finsupp.embDomain_eq_mapDomain] using coeff_embDomain_rename e.toEmbedding F m
  · rw [coeff_truncTotal_eq_zero _ (by simpa using (by omega : n ≤ m.degree)),
      coeff_truncTotal_eq_zero _ (by omega)]

private theorem exists_swapped_chart_equiv (F : Series k) (i : Fin 3) :
    ∃ d : coordinateChartRing k F i ≃+* surfaceChart k (swappedEquation k i F), ∀ f : Series k,
      d (algebraMap _ _ (surfaceProjection k F f)) =
        algebraMap _ _ (surfaceProjection k (swappedEquation k i F) (swappedEquation k i f)) := by
  let T := renameEquiv k (Equiv.swap (0 : Fin 3) i)
  let π := surfaceProjection k F
  let π' := surfaceProjection k (swappedEquation k i F)
  let e : (Series k ⧸ Ideal.span {F}) ≃+* _ := Ideal.quotientEquiv _ (Ideal.span {swappedEquation k i F})
    T.toRingEquiv (by rw [Ideal.map_span,Set.image_singleton]; rfl)
  have ideals : ((maximalIdeal (Series k)).map π).map e.toRingHom = (maximalIdeal (Series k)).map π' := by
    have comp : e.toRingHom.comp π = π'.comp T.toRingEquiv.toRingHom := RingHom.ext fun _ => rfl
    rw [Ideal.map_map,comp,← Ideal.map_map]
    exact congrArg (Ideal.map π') (IsLocalRing.map_maximalIdeal_of_surjective T.toRingEquiv.toRingHom T.surjective)
  have param : e (π (X i)) = π' (X 0) := by
    change π' (T (X i)) = π' (X 0)
    simp [T]
  obtain ⟨d,hd⟩ := affineBlowUpAlgebra.exists_equiv_over (a := π (X i)) (b := π' (X 0)) e
    (Ideal.mem_map_of_mem π (variable_mem k i)) ideals param
  exact ⟨d,fun f => hd (π f)⟩

def swappedChartEquiv (F : Series k) (i : Fin 3) :
    coordinateChartRing k F i ≃+* surfaceChart k (swappedEquation k i F) := (exists_swapped_chart_equiv k F i).choose

theorem swappedChartEquiv_coeff (F f : Series k) (i : Fin 3) :
    swappedChartEquiv k F i (algebraMap _ _ (surfaceProjection k F f)) =
      algebraMap _ _ (surfaceProjection k (swappedEquation k i F) (swappedEquation k i f)) :=
  (exists_swapped_chart_equiv k F i).choose_spec f

def swappedPoint (F : Series k) (i : Fin 3) (z : PrimeSpectrum (coordinateChartRing k F i)) :
    PrimeSpectrum (surfaceChart k (swappedEquation k i F)) :=
  PrimeSpectrum.comap (swappedChartEquiv k F i).symm.toRingHom z

theorem swapped_chart_stalk_equiv (F : Series k) (i : Fin 3) (z : PrimeSpectrum (coordinateChartRing k F i)) :
    Nonempty ((affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk (coordinateChart k F i z) ≃+* chartStalk k (swappedEquation k i F) (swappedPoint k F i z)) := by
  let π := surfaceProjection k F
  let J := (maximalIdeal (Series k)).map π
  let y : J := ⟨π (X i),Ideal.mem_map_of_mem π (variable_mem k i)⟩
  let F' := swappedEquation k i F
  let π' := surfaceProjection k F'
  let J' := (maximalIdeal (Series k)).map π'
  let x' : J' := ⟨π' (X 0),Ideal.mem_map_of_mem π' (variable_mem k 0)⟩
  let d := swappedChartEquiv k F i
  let z' := swappedPoint k F i z
  have hp : z.asIdeal = z'.asIdeal.comap d.toRingHom := by
    change z.asIdeal = (z.asIdeal.comap d.symm.toRingHom).comap d.toRingHom
    rw [Ideal.comap_comap,show d.symm.toRingHom.comp d.toRingHom = RingHom.id _ from
      RingHom.ext d.symm_apply_apply,Ideal.comap_id]
  let loc := Localization.localRingEquiv z.asIdeal z'.asIdeal d hp
  let e := openChartStalk (B := coordinateChartRing k F i) (affineBlowUp.chart J y) z
  let e' := openChartStalk (B := surfaceChart k F') (affineBlowUp.chart J' x') z'
  exact ⟨(e.trans loc).trans e'.symm⟩

end Resolution.Lipman.FormalPointChart
