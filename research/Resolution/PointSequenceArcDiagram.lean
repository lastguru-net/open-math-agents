import research.Resolution.ClosedPointArcPullback

/-! A formal arc through every point of the sequence, including the
finite prefix along which the residue field can increase. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.PointTransform Resolution.Inseparable

/-- All closed-point equations map to the same complete DVR. The maps
commute with the divided and translated charts and are eventually onto. -/
def HasPointArcDiagram {p : ℕ} (s : ℕ → PointEquation p) (L : Type*) [Field L] : Prop :=
  let A := fun i => AdjoinRoot (coverPolynomial p (s i).M (s i).F)
  ∃ (φ : ∀ i, A i →+* PowerSeries L) (g : ∀ i, A i →+* A (i+1)),
    (∀ i, IsPointCoverArc (s i) (φ i) ∧ IsCoverPointChart (s i) (s (i+1)) (g i) ∧
      (φ (i+1)).comp (g i)=φ i) ∧ ∃ j, ∀ i ≥ j, Function.Surjective (φ i)

private theorem diagram_of_rational {p : ℕ} [Fact p.Prime] (s : PointEquation p) (a : ℕ → s.K)
    (M F : ℕ → MvPowerSeries (Fin 3) s.K)
    (step : ∀ i, IsRationalLineSuccessor p (a i) (M i) (F i) (M (i+1)) (F (i+1))) :
    HasPointArcDiagram (fun i => s.withCoefficients (M i) (F i)) s.K := by
  obtain ⟨φ,g,t,data⟩ := rational_cover_arc_diagram p a M F step
  refine ⟨φ,g,fun i => ?_,0,fun i _ => (data i).2.2.2.1⟩
  obtain ⟨lin,con,ordinate,_,base,root,sc,comm⟩ := data i
  refine ⟨?_,?_,comm⟩
  · have applyBase (v) : φ i (AdjoinRoot.of _ v)=lineArcMap a i v := RingHom.congr_fun base v
    refine ⟨RingHom.id _,RingHom.Finite.id _,?_,?_,?_,?_,Ideal.mem_span_singleton.mp root⟩
    · intro b; exact (applyBase (C b)).trans ((lineArcMap a i).commutes b)
    · exact (applyBase (X 0)).trans (lineArcMap_X a i 0)
    · exact (applyBase (X 1)).trans (lineArcMap_X a i 1)
    · exact ((applyBase (X 2)).trans (lineArcMap_X a i 2)).symm ▸ dvd_mul_right _ _
  · let h := substAlgHom (R := s.K) (point_hasSubst 1 (lineDirection (a i)))
    refine ⟨RingHom.id _,h.toRingHom,t i,RingHom.Finite.id _,fun b => h.commutes b,?_,?_,?_,lin,con,sc,ordinate⟩
    · change h (X 0)=X 0*X 1
      rw [substAlgHom_X]; change (X 0+C (0:s.K))*X 1=X 0*X 1; simp; rfl
    · exact substAlgHom_X _ _
    · change X 1 ∣ h (X 2)
      rw [substAlgHom_X]; exact dvd_mul_left _ _

private theorem diagram_prepend {p : ℕ} [Fact p.Prime] (s : ℕ → PointEquation p) {q : ℕ} (step : (s 0).Step (s 1) q)
    {L : Type*} [Field L] (tail : HasPointArcDiagram (fun i => s (i+1)) L) : HasPointArcDiagram s L := by
  obtain ⟨φ,g,data,j,onto⟩ := tail
  obtain ⟨g₀,h₀⟩ := step.exists_cover_chart
  let A := fun i => AdjoinRoot (coverPolynomial p (s i).M (s i).F)
  let ψ : ∀ i, A i →+* PowerSeries L
    | 0 => (φ 0).comp g₀
    | i+1 => φ i
  let h : ∀ i, A i →+* A (i+1)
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

/-- A single formal curve through the entire sequence, defined over a
finite extension of the initial coefficient field. At the early points
the maps need not be onto when the field grows. -/
theorem point_sequence_arc_diagram {p : ℕ} [Fact p.Prime] (s : ℕ → PointEquation p) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) (q i)) (j : ℕ) (arc : HasCoverArcTail s j) :
    HasPointArcDiagram s (s j).K := by
  obtain ⟨M,F,a,eq,steps,_⟩ := arc
  have tail : HasPointArcDiagram (fun n => s (j+n)) (s j).K := by
    rw [show (fun n => s (j+n))=(fun n => (s j).withCoefficients (M n) (F n)) from funext eq]
    exact diagram_of_rational (s j) a M F steps
  have back (n) : HasPointArcDiagram (fun i => s (n+i)) (s j).K → HasPointArcDiagram s (s j).K := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro d
      apply ih
      apply diagram_prepend (fun i => s (n+i)) (step n)
      simpa only [Nat.succ_add,Nat.add_succ] using d
  exact back j tail

end Resolution.ArtinSchreier
