import research.Resolution.BoundaryPointSequence
import research.Resolution.ClosedPointArcPullback

/-! Pullback of a nonconstant centered arc through both exceptional coordinate
charts, including a change of residue field at an off-axis closed point. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries Resolution.Inseparable
variable {p : ℕ}

abbrev CoverRing (s : BoundaryPoint p) := AdjoinRoot (coverPolynomial p s.equation.M s.equation.F)

/-- On a three-component chart both transverse coordinates must stay nonzero
at the generic point of the arc. On a two-component chart only the second
parameter is required to stay nonzero. -/
def IsBoundaryArc (s : BoundaryPoint p) {L : Type*} [Field L] (φ : s.CoverRing →+* PowerSeries L) : Prop :=
  let j := AdjoinRoot.of (coverPolynomial p s.equation.M s.equation.F)
  ∃ f : s.equation.K →+* L, f.Finite ∧ (∀ a, φ (j (C a))=PowerSeries.C (f a)) ∧
    φ (j (X 0))=0 ∧ PowerSeries.X ∣ φ (j (X 1)) ∧ PowerSeries.X ∣ φ (j (X 2)) ∧
    PowerSeries.X ∣ φ (AdjoinRoot.root _) ∧ φ (j (X 1))≠0 ∧ (s.three=true → φ (j (X 2))≠0)

theorem isBoundaryArc_of_point {s : BoundaryPoint p} (two : s.three=false) {L : Type*} [Field L] {φ}
    (arc : IsPointCoverArc (L := L) s.equation φ) : s.IsBoundaryArc φ := by
  obtain ⟨f,fin,sc,x0,x1,x2,z⟩ := arc
  exact ⟨f,fin,sc,x0,x1 ▸ dvd_rfl,x2,z,x1 ▸ PowerSeries.X_ne_zero,by simp [two]⟩

/-- Coordinate formulas for the finite chart (including its unit off the
coordinate axis) and the two coordinate corners. -/
inductive ChartCoordinates (s t : BoundaryPoint p)
    (h : MvPowerSeries (Fin 3) s.equation.K →+* MvPowerSeries (Fin 3) t.equation.K) :
    Fin 3 → Prop where
  | finite (hx : h (X 1)=X 1) (u : MvPowerSeries (Fin 3) t.equation.K)
      (hy : h (X 2)=X 1*u) (unit : s.three=true → IsUnit u) : ChartCoordinates s t h 1
  | second (three : t.three=true) (hx : h (X 1)=X 1) (hy : h (X 2)=X 2*X 1) : ChartCoordinates s t h 1
  | third (three : t.three=true) (hx : h (X 1)=X 1*X 2) (hy : h (X 2)=X 2) : ChartCoordinates s t h 2

/-- A chart lifts the divided and translated equation and records its action
on the boundary coordinates. -/
def IsBoundaryChart (s t : BoundaryPoint p) (g : s.CoverRing →+* t.CoverRing) : Prop :=
  let H := coverPolynomial p s.equation.M s.equation.F
  let H' := coverPolynomial p t.equation.M t.equation.F
  let j := AdjoinRoot.of H'
  ∃ (i : Fin 3) (f : s.equation.K →+* t.equation.K)
    (h : MvPowerSeries (Fin 3) s.equation.K →+* MvPowerSeries (Fin 3) t.equation.K)
    (v : MvPowerSeries (Fin 3) t.equation.K),
    f.Finite ∧ (∀ a, h (C a)=C (f a)) ∧ h (X 0)=X 0*X i ∧ ChartCoordinates s t h i ∧
    h s.equation.M=X i^(p-1)*t.equation.M ∧
    h s.equation.F=X i^p*(t.equation.F+v^p-t.equation.M*v) ∧
    g.comp (AdjoinRoot.of H)=j.comp h ∧ g (AdjoinRoot.root H)=j (X i)*(AdjoinRoot.root H'-j v)

theorem isBoundaryChart_of_point {s t : BoundaryPoint p} (two : s.three=false) {g}
    (chart : IsCoverPointChart s.equation t.equation g) : IsBoundaryChart s t g := by
  obtain ⟨f,h,v,fin,sc,x0,x1,⟨u,x2⟩,lin,con,base,root⟩ := chart
  exact ⟨1,f,h,v,fin,sc,x0,.finite x1 u x2 (by simp [two]),lin,con,base,root⟩

theorem Step.exists_boundary_chart [Fact p.Prime] {s t : BoundaryPoint p} {D : ℝ} {q : ℕ}
    (step : s.Step t D q) : ∃ g, IsBoundaryChart s t g := by
  cases tt : t.three with
  | false =>
    rw [Step,if_neg (by simp [tt])] at step
    obtain ⟨_,step⟩ := step
    cases ss : s.three with
    | false =>
      rw [if_neg (by simp [ss])] at step
      obtain ⟨g,chart⟩ := step.exists_cover_chart
      exact ⟨g,isBoundaryChart_of_point ss chart⟩
    | true =>
      rw [if_pos ss] at step
      obtain ⟨P,pt,f,h,v,fin,sc,x0,x1,⟨u,x2,unit⟩,lin,con,_⟩ := mixed_point_base_map_over p _ _ _ _ _ step
      obtain ⟨g,base,root⟩ := lift_formal_cover_chart p _ _ _ _ v h lin con
      exact ⟨g,1,f,h,v,fin,sc,x0,.finite x1 u x2 (fun _ => unit pt.2),lin,con,base,root⟩
  | true =>
    rw [Step,if_pos tt] at step
    obtain ⟨c,_,_,m,b,id,_,lin,con⟩ := step
    cases t with
    | mk eqn d e three =>
      change eqn=s.equation.withCoefficients m b at id
      subst eqn
      let h := substAlgHom (R := s.equation.K) (chart_hasSubst (k := s.equation.K) c.otherIndices c.exceptionalIndex)
      let E := X (R := s.equation.K) c.exceptionalIndex
      have lin' : h s.equation.M=E^(p-1)*m := (substAlgHom_apply _ _).trans lin
      have con' : h s.equation.F=E^p*(b+0^p-m*0) := by
        simpa [E,zero_pow (Fact.out : p.Prime).ne_zero] using (substAlgHom_apply _ _).trans con
      obtain ⟨g,base,root⟩ := lift_formal_cover_chart_at p _ _ m b 0 E h.toRingHom lin' con'
      refine ⟨g,c.exceptionalIndex,RingHom.id _,h.toRingHom,0,RingHom.Finite.id _,fun a => h.commutes a,?_,?_,lin',con',base,root⟩
      · change h (X 0)=_
        rw [substAlgHom_X]
        cases c <;> simp [chartVariable,BoundaryChart.otherIndices] <;> rfl
      · have param (a : Fin 3) : h.toRingHom (X a)=chartVariable c.otherIndices c.exceptionalIndex a := substAlgHom_X _ _
        cases c with
        | second =>
          apply ChartCoordinates.second tt <;> apply (param _).trans <;> simp [chartVariable,BoundaryChart.otherIndices,BoundaryChart.exceptionalIndex] <;> rfl
        | third =>
          apply ChartCoordinates.third tt <;> apply (param _).trans <;> simp [chartVariable,BoundaryChart.otherIndices,BoundaryChart.exceptionalIndex] <;> rfl

/-- The pullback is centered at the earlier closed point and its generic
point stays off every transverse boundary component. -/
theorem IsBoundaryArc.pullback {s t : BoundaryPoint p} {L : Type*} [Field L] {φ g}
    (arc : IsBoundaryArc (L := L) t φ) (chart : IsBoundaryChart s t g) : IsBoundaryArc s (φ.comp g) := by
  obtain ⟨i,f,h,v,fin,sc,x0,coordinates,_,_,base,root⟩ := chart
  obtain ⟨f',fin',sc',u0,u1,u2,_,n1,n2⟩ := arc
  let j := AdjoinRoot.of (coverPolynomial p s.equation.M s.equation.F)
  let j' := AdjoinRoot.of (coverPolynomial p t.equation.M t.equation.F)
  let a := φ.comp j'
  have old (b) : (φ.comp g) (j b)=a (h b) := congrArg φ (RingHom.congr_fun base b)
  have exceptional : PowerSeries.X ∣ a (X i) := by
    cases coordinates with | finite => exact u1 | second => exact u1 | third => exact u2
  have axes : (PowerSeries.X ∣ a (h (X 1)) ∧ PowerSeries.X ∣ a (h (X 2))) ∧
      a (h (X 1))≠0 ∧ (s.three=true → a (h (X 2))≠0) := by
    cases coordinates with
    | finite hx u hy unit =>
      rw [hx,hy,map_mul]
      exact ⟨⟨u1,dvd_mul_of_dvd_left u1 _⟩,n1,fun st => mul_ne_zero n1 (((unit st).map a).ne_zero)⟩
    | second tt hx hy =>
      rw [hx,hy,map_mul]
      exact ⟨⟨u1,dvd_mul_of_dvd_left u2 _⟩,n1,fun _ => mul_ne_zero (n2 tt) n1⟩
    | third tt hx hy =>
      rw [hx,hy,map_mul]
      exact ⟨⟨dvd_mul_of_dvd_left u1 _,u2⟩,mul_ne_zero n1 (n2 tt),fun _ => n2 tt⟩
  refine ⟨f'.comp f,fin'.comp fin,?_,?_,(old _).symm ▸ axes.1.1,(old _).symm ▸ axes.1.2,?_,
    (old _).symm ▸ axes.2.1,fun st => (old _).symm ▸ axes.2.2 st⟩
  · intro b
    rw [old,sc]
    exact sc' _
  · rw [old,x0,map_mul,show a (X 0)=0 from u0,zero_mul]
  · change PowerSeries.X ∣ φ (g (AdjoinRoot.root _))
    rw [root,map_mul]
    exact dvd_mul_of_dvd_left exceptional _

end Resolution.ArtinSchreier.BoundaryPoint
