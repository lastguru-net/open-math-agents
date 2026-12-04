import research.Resolution.PointSequenceArcDiagram
import research.Resolution.PowerSeriesParameterIdeal
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The two points of the arc, their images on the local hypersurface,
and the contractions of the support primes along the chart sequence. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries

/-- The selected closed point in the formal hypersurface. -/
def PointEquation.center {p : ℕ} (s : PointEquation p) : Ideal (AdjoinRoot (coverPolynomial p s.M s.F)) :=
  let H := coverPolynomial p s.M s.F
  Ideal.span (Set.range (fun i : Fin 3 => AdjoinRoot.of H (X i)) ∪ {AdjoinRoot.root H})

/-- The arc is centered at the indicated closed point with its original
residue field. The generic point lies on the first boundary component
and off the second, so it avoids their intersection. -/
theorem PointEquation.support_of_centered_arc {p : ℕ} {s : PointEquation p} {L : Type*} [Field L] {φ : AdjoinRoot (coverPolynomial p s.M s.F) →+* PowerSeries L}
    (x0 : φ (AdjoinRoot.of _ (X 0))=0)
    (x1 : PowerSeries.X ∣ φ (AdjoinRoot.of _ (X 1)))
    (x2 : PowerSeries.X ∣ φ (AdjoinRoot.of _ (X 2)))
    (z : PowerSeries.X ∣ φ (AdjoinRoot.root _))
    (nonzero : φ (AdjoinRoot.of _ (X 1))≠0) :
    let H := coverPolynomial p s.M s.F
    let j := AdjoinRoot.of H
    (RingHom.ker φ).IsPrime ∧ RingHom.ker φ < s.center ∧
      j (X 0) ∈ RingHom.ker φ ∧ j (X 1) ∉ RingHom.ker φ ∧
      s.center=RingHom.ker (PowerSeries.constantCoeff.comp φ) ∧ s.center.IsMaximal ∧
      Function.Bijective ((Ideal.Quotient.mk s.center).comp (j.comp C)) := by
  intro H j
  let ψ := PowerSeries.constantCoeff.comp φ
  have inside : s.center ≤ RingHom.ker ψ := by
    apply Ideal.span_le.mpr
    rintro a (⟨i,rfl⟩|rfl)
    · change PowerSeries.constantCoeff (φ (j (X i)))=0
      fin_cases i
      · exact (congrArg (PowerSeries.constantCoeff (R := L)) x0).trans (map_zero _)
      · exact PowerSeries.X_dvd_iff.mp x1
      · exact PowerSeries.X_dvd_iff.mp x2
    · exact PowerSeries.X_dvd_iff.mp z
  let π := Ideal.Quotient.mk s.center
  let scal := π.comp (j.comp C)
  let : Nontrivial (AdjoinRoot H ⧸ s.center) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (RingHom.ker_isPrime ψ).ne_top inside)
  have vars (i : Fin 3) : π (j (X i))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i,rfl⟩))
  have rt : π (AdjoinRoot.root H)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
  have base (v : MvPowerSeries (Fin 3) s.K) : π (j v)=scal (constantCoeff v) := by
    have kill : Ideal.span (Set.range (X : Fin 3 → MvPowerSeries (Fin 3) s.K)) ≤ RingHom.ker (π.comp j) :=
      Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact vars i)
    have mem : v-C (constantCoeff v) ∈ Ideal.span (Set.range X) := mem_span_range_X_of_constantCoeff_eq_zero (by simp)
    have eq := kill mem
    change π (j (v-C (constantCoeff v)))=0 at eq
    rw [map_sub,map_sub,sub_eq_zero] at eq
    exact eq
  have eval : π.comp (AdjoinRoot.mk H) = scal.comp (constantCoeff.comp (Polynomial.evalRingHom 0)) := by
    apply Polynomial.ringHom_ext
    · intro b
      change π (j b)=scal (constantCoeff (Polynomial.eval 0 (Polynomial.C b)))
      rw [Polynomial.eval_C]; exact base b
    · change π (AdjoinRoot.root H)=scal (constantCoeff (Polynomial.eval 0 Polynomial.X))
      rw [Polynomial.eval_X,map_zero,map_zero,rt]
  have onto : Function.Surjective scal := by
    intro w
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective b
    exact ⟨_,(RingHom.congr_fun eval P).symm⟩
  have bij : Function.Bijective scal := ⟨scal.injective,onto⟩
  have maximal := Ideal.Quotient.maximal_of_isField s.center ((RingEquiv.ofBijective scal bij).symm.toMulEquiv.isField (Field.toIsField _))
  have eq := maximal.eq_of_le (RingHom.ker_isPrime ψ).ne_top inside
  have lower : RingHom.ker φ ≤ s.center := by
    rw [eq]; intro v hv
    change PowerSeries.constantCoeff (φ v)=0
    rw [show φ v=0 from hv,map_zero]
  have outside : j (X 1) ∉ RingHom.ker φ := by
    intro mem
    exact nonzero mem
  exact ⟨RingHom.ker_isPrime φ,lt_of_le_of_ne lower (fun h => outside (h.symm ▸ Ideal.Quotient.eq_zero_iff_mem.mp (vars 1))),
    x0,outside,eq,maximal,bij⟩

/-- The arc is centered at the indicated closed point with its original
residue field. The generic point lies on the first boundary component
and off the second, so it avoids their intersection. -/
theorem IsPointCoverArc.support {p : ℕ} {s : PointEquation p} {L : Type*} [Field L] {φ}
    (arc : IsPointCoverArc (L := L) s φ) :
    let H := coverPolynomial p s.M s.F
    let j := AdjoinRoot.of H
    (RingHom.ker φ).IsPrime ∧ RingHom.ker φ < s.center ∧
      j (X 0) ∈ RingHom.ker φ ∧ j (X 1) ∉ RingHom.ker φ ∧
      s.center=RingHom.ker (PowerSeries.constantCoeff.comp φ) ∧ s.center.IsMaximal ∧
      Function.Bijective ((Ideal.Quotient.mk s.center).comp (j.comp C)) := by
  obtain ⟨_,_,_,x0,x1,x2,z⟩ := arc
  exact PointEquation.support_of_centered_arc x0 (x1 ▸ dvd_rfl) x2 z (x1 ▸ PowerSeries.X_ne_zero)

/-- A chart maps the generic and closed points of the next arc to the
corresponding points of the preceding arc. -/
theorem arc_chart_contracts {p : ℕ} {s s' : PointEquation p} {L : Type*} [Field L] {φ φ' g}
    (arc : IsPointCoverArc (L := L) s φ) (arc' : IsPointCoverArc (L := L) s' φ')
    (comm : φ'.comp g=φ) :
    (RingHom.ker φ').comap g=RingHom.ker φ ∧ s'.center.comap g=s.center := by
  constructor
  · rw [← comm]; rfl
  · rw [arc'.support.2.2.2.2.1,arc.support.2.2.2.2.1,← comm]; rfl

open AlgebraicGeometry CategoryTheory
universe u

/-- On affine schemes the diagram is one nonconstant formal arc at
every selected closed point. Its generic point is on the first boundary
component and off the second, and the arc is eventually a closed immersion. -/
theorem HasPointArcDiagram.scheme_arcs {p : ℕ} {s : ℕ → PointEquation.{u} p} {L : Type u} [Field L]
    (diagram : HasPointArcDiagram s L) :
    let H := fun i => coverPolynomial p (s i).M (s i).F
    let V := fun i => Spec (.of (AdjoinRoot (H i)))
    let T := Spec (.of (PowerSeries L))
    let ξ : T := ⟨⊥,Ideal.isPrime_bot⟩
    let o : T := ⟨RingHom.ker (PowerSeries.constantCoeff (R := L)),RingHom.ker_isPrime _⟩
    ∃ (arc : ∀ i, T ⟶ V i) (chart : ∀ i, V (i+1) ⟶ V i),
      (∀ i, (arc (i+1) ≫ chart i) = arc i ∧ (arc i o).asIdeal=(s i).center ∧
        (arc i o).asIdeal.IsMaximal ∧ (arc i ξ).asIdeal < (arc i o).asIdeal ∧
        AdjoinRoot.of (H i) (X 0) ∈ (arc i ξ).asIdeal ∧ AdjoinRoot.of (H i) (X 1) ∉ (arc i ξ).asIdeal) ∧
      ∃ j, ∀ i ≥ j, IsClosedImmersion (arc i) := by
  intro H V T ξ o
  obtain ⟨φ,g,data,j,onto⟩ := diagram
  let arc (i) := Spec.map (CommRingCat.ofHom (φ i))
  let chart (i) := Spec.map (CommRingCat.ofHom (g i))
  refine ⟨arc,chart,fun i => ?_,j,fun i hi => IsClosedImmersion.spec_of_surjective _ (onto i hi)⟩
  have supp := (data i).1.support
  have gen : (arc i ξ).asIdeal=RingHom.ker (φ i) := rfl
  have cl : (arc i o).asIdeal=(s i).center := supp.2.2.2.2.1.symm
  rw [gen,cl]
  refine ⟨?_,rfl,supp.2.2.2.2.2.1,supp.2.1,supp.2.2.1,supp.2.2.2.1⟩
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (data i).2.2))

end Resolution.ArtinSchreier
