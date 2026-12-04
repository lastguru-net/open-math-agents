import research.Resolution.BoundaryArcPullback
import research.Resolution.PureBoundaryPointSequence
import research.Resolution.PointArcSupport

/-! A common formal arc through every chosen closed point across both charts of
the exceptional line. Its coefficient field is finite over each earlier field. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries
variable {p : ℕ}

def HasBoundaryArcDiagram (s : ℕ → BoundaryPoint p) (L : Type*) [Field L] : Prop :=
  ∃ (φ : ∀ i, (s i).CoverRing →+* PowerSeries L) (g : ∀ i, (s i).CoverRing →+* (s (i+1)).CoverRing),
    (∀ i, IsBoundaryArc (s i) (φ i) ∧ IsBoundaryChart (s i) (s (i+1)) (g i) ∧ (φ (i+1)).comp (g i)=φ i) ∧
    ∃ j, ∀ i ≥ j, Function.Surjective (φ i)

private theorem prepend [Fact p.Prime] (s : ℕ → BoundaryPoint p) {D : ℝ} {q : ℕ} (step : (s 0).Step (s 1) D q)
    {L : Type*} [Field L] (tail : HasBoundaryArcDiagram (fun i => s (i+1)) L) : HasBoundaryArcDiagram s L := by
  obtain ⟨φ,g,data,j,onto⟩ := tail
  obtain ⟨g₀,h₀⟩ := step.exists_boundary_chart
  let ψ : ∀ i, (s i).CoverRing →+* PowerSeries L
    | 0 => (φ 0).comp g₀
    | i+1 => φ i
  let h : ∀ i, (s i).CoverRing →+* (s (i+1)).CoverRing
    | 0 => g₀
    | i+1 => g i
  refine ⟨ψ,h,?_,j+1,?_⟩
  · intro i
    cases i with
    | zero => exact ⟨(data 0).1.pullback h₀,h₀,rfl⟩
    | succ i => exact data i
  · intro i hi
    cases i with
    | zero => omega
    | succ i => exact onto i (by omega)

/-- A boundary arc diagram on a suffix pulls back through every preceding
point chart, including coordinate corners. -/
theorem boundary_arc_diagram_of_suffix [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℝ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (n : ℕ) {L : Type*} [Field L] :
    HasBoundaryArcDiagram (fun i => s (n+i)) L → HasBoundaryArcDiagram s L := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro d
    apply ih
    apply prepend (fun i => s (n+i)) (step n)
    simpa only [Nat.succ_add,Nat.add_succ] using d

/-- Pull the rational-tail arc back through the finite prefix, allowing visits
to either coordinate corner and arbitrary finite residue extensions. -/
theorem boundary_arc_diagram_of_tail [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℝ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (j : ℕ) {L : Type*} [Field L]
    (two : ∀ n ≥ j, (s n).three=false)
    (tail : HasPointArcDiagram (fun i => (s (j+i)).equation) L) : HasBoundaryArcDiagram s L := by
  apply boundary_arc_diagram_of_suffix s D q step j
  obtain ⟨φ,g,data,k,onto⟩ := tail
  exact ⟨φ,g,fun i => ⟨isBoundaryArc_of_point (two (j+i) (by omega)) (data i).1,
      isBoundaryChart_of_point (two (j+i) (by omega)) (data i).2.1,(data i).2.2⟩,k,onto⟩

/-- At fixed primary data a general prepared cover reaches gamma at most two,
or admits a compatible formal arc along the entire sequence. -/
theorem gamma_le_two_or_arc [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N) :
    (∃ j, ∀ i ≥ j, (s i).gamma D ≤ 2) ∨ ∃ j, (∀ i ≥ j, (s i).three=false ∧ q i=1) ∧
      HasBoundaryArcDiagram s (s j).equation.K := by
  rcases gamma_le_two_or_arc_tail s D q step prep integral with small|⟨j,h,arc⟩
  · exact Or.inl small
  · exact Or.inr ⟨j,h,boundary_arc_diagram_of_tail s D q step j (fun n ge => (h n ge).1) arc⟩

/-- In a prepared pure cover the sharper gamma-one alternative holds, under the
rational-point type rule between consecutive two-component ordinary points. -/
theorem pure_gamma_one_or_arc [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N) (pure : (s 0).equation.M=0)
    (rational : ∀ i, (s i).three=false → ((s i).e:ℝ)=0 → (s (i+1)).three=false → q i=1 → ((s (i+1)).e:ℝ)=0) :
    (∃ j, ∀ i ≥ j, (s i).gamma D=1) ∨ ∃ j, (∀ i ≥ j, (s i).three=false ∧ q i=1) ∧
      HasBoundaryArcDiagram s (s j).equation.K := by
  rcases pure_gamma_one_or_arc_tail s D q step prep integral pure rational with small|⟨j,h,arc⟩
  · exact Or.inl small
  · exact Or.inr ⟨j,h,boundary_arc_diagram_of_tail s D q step j (fun n ge => (h n ge).1) arc⟩

open AlgebraicGeometry CategoryTheory
universe u

/-- The same trait maps to each completed local hypersurface. Its closed point
maps to the chosen center, and its generic point stays on the first boundary
component and off the other marked components. The arc is a closed immersion
after finitely many stages. -/
theorem HasBoundaryArcDiagram.scheme_arcs {s : ℕ → BoundaryPoint.{u} p} {L : Type u} [Field L]
    (diagram : HasBoundaryArcDiagram s L) :
    let V := fun i => Spec (.of (s i).CoverRing)
    let T := Spec (.of (PowerSeries L))
    let ξ : T := ⟨⊥,Ideal.isPrime_bot⟩
    let o : T := ⟨RingHom.ker (PowerSeries.constantCoeff (R := L)),RingHom.ker_isPrime _⟩
    ∃ (arc : ∀ i, T ⟶ V i) (chart : ∀ i, V (i+1) ⟶ V i),
      (∀ i, (arc (i+1) ≫ chart i)=arc i ∧ (arc i o).asIdeal=(s i).equation.center ∧
        (arc i o).asIdeal.IsMaximal ∧ (arc i ξ).asIdeal < (arc i o).asIdeal ∧
        AdjoinRoot.of _ (X 0) ∈ (arc i ξ).asIdeal ∧ AdjoinRoot.of _ (X 1) ∉ (arc i ξ).asIdeal ∧
        ((s i).three=true → AdjoinRoot.of _ (X 2) ∉ (arc i ξ).asIdeal)) ∧
      ∃ j, ∀ i ≥ j, IsClosedImmersion (arc i) := by
  intro V T ξ o
  obtain ⟨φ,g,data,j,onto⟩ := diagram
  let arc (i) := Spec.map (CommRingCat.ofHom (φ i))
  let chart (i) := Spec.map (CommRingCat.ofHom (g i))
  refine ⟨arc,chart,fun i => ?_,j,fun i hi => IsClosedImmersion.spec_of_surjective _ (onto i hi)⟩
  obtain ⟨_,_,_,x0,x1,x2,z,n1,n2⟩ := (data i).1
  have supp := PointEquation.support_of_centered_arc (s := (s i).equation) x0 x1 x2 z n1
  have gen : (arc i ξ).asIdeal=RingHom.ker (φ i) := rfl
  have cl : (arc i o).asIdeal=(s i).equation.center := supp.2.2.2.2.1.symm
  rw [gen,cl]
  refine ⟨?_,rfl,supp.2.2.2.2.2.1,supp.2.1,supp.2.2.1,supp.2.2.2.1,n2⟩
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (data i).2.2))

end Resolution.ArtinSchreier.BoundaryPoint
