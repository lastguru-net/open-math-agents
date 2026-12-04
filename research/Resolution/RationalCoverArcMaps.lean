import research.Resolution.RationalPointCoverArc
import research.Resolution.ExceptionalRootDivision

/-! A compatible formal arc on the complete-local hypersurface models
of a rational point sequence, including the cover coordinate. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.PointTransform Resolution.Inseparable
variable {k : Type*} [Field k]

private theorem lift_cover {A B : Type*} [CommRing A] [CommRing B] (p : ℕ) (M F : A)
    (i : A →+* B) (z : B) (eq : z^p-i M*z+i F=0) :
    let H := coverPolynomial p M F
    ∃ h : AdjoinRoot H →+* B, h.comp (AdjoinRoot.of H)=i ∧ h (AdjoinRoot.root H)=z := by
  intro H
  have ev : H.eval₂ i z=0 := by simpa [H,coverPolynomial] using eq
  exact ⟨AdjoinRoot.lift i z ev,RingHom.ext (fun _ => AdjoinRoot.lift_of ev),AdjoinRoot.lift_root ev⟩

/-- A divided point-chart map on the base lifts to the p-cover. The
new field may extend the residue field of the old chart. -/
theorem lift_formal_cover_chart_at {k' : Type*} [Field k'] (p : ℕ) [Fact p.Prime] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' t E : MvPowerSeries (Fin 3) k')
    (h : MvPowerSeries (Fin 3) k →+* MvPowerSeries (Fin 3) k')
    (lin : h M=E^(p-1)*M') (con : h F=E^p*(F'+t^p-M'*t)) :
    let H := coverPolynomial p M F
    let H' := coverPolynomial p M' F'
    let j := AdjoinRoot.of H'
    ∃ g : AdjoinRoot H →+* AdjoinRoot H', g.comp (AdjoinRoot.of H)=j.comp h ∧
      g (AdjoinRoot.root H)=j E*(AdjoinRoot.root H'-j t) := by
  intro H H' j
  have pp := (Fact.out : p.Prime).pos
  have deg : H'.degree ≠ 0 := by
    rw [(monic_coverPolynomial p (Fact.out : p.Prime).one_lt M' F').2]
    exact Nat.cast_ne_zero.mpr pp.ne'
  let : Nontrivial (AdjoinRoot H') := Ideal.Quotient.nontrivial_iff.mpr (by
    intro entire
    have unit : IsUnit H' := Ideal.span_singleton_eq_top.mp entire
    have one : H'=1 := (monic_coverPolynomial p (Fact.out : p.Prime).one_lt M' F').1.isUnit_iff.mp unit
    exact deg (one ▸ Polynomial.degree_one))
  let base : k' →+* AdjoinRoot H' := j.comp C
  let : CharP (AdjoinRoot H') p := charP_of_injective_ringHom base.injective p
  let w := AdjoinRoot.root H'
  let x := j E
  have root : w^p-j M'*w+j F'=0 := by
    have ev : H'.eval₂ j w=w^p-j M'*w+j F' := by
      change (coverPolynomial p M' F').eval₂ j w=_
      simp only [coverPolynomial,Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_X_pow,
        Polynomial.eval₂_C,Polynomial.eval₂_X]
    exact ev.symm.trans (AdjoinRoot.eval₂_root H')
  apply lift_cover
  change (x*(w-j t))^p-j (h M)*(x*(w-j t))+j (h F)=0
  rw [lin,con,map_mul,map_mul,map_sub,map_add,map_mul,map_pow,map_pow,map_pow,mul_pow,sub_pow_char]
  have power : x^(p-1)*x=x^p := by rw [← pow_succ,Nat.sub_one_add_one pp.ne']
  change x^p*(w^p-(j t)^p)-x^(p-1)*j M'*(x*(w-j t))+x^p*(j F'+(j t)^p-j M'*j t)=0
  rw [show x^(p-1)*j M'*(x*(w-j t))=(x^(p-1)*x)*(j M'*(w-j t)) by ring,power]
  linear_combination x^p*root

/-- A divided point-chart map on the base lifts to the p-cover. The
new field may extend the residue field of the old chart. -/
theorem lift_formal_cover_chart {k' : Type*} [Field k'] (p : ℕ) [Fact p.Prime] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' t : MvPowerSeries (Fin 3) k')
    (h : MvPowerSeries (Fin 3) k →+* MvPowerSeries (Fin 3) k')
    (lin : h M=X 1^(p-1)*M') (con : h F=X 1^p*(F'+t^p-M'*t)) :
    let H := coverPolynomial p M F
    let H' := coverPolynomial p M' F'
    let j := AdjoinRoot.of H'
    ∃ g : AdjoinRoot H →+* AdjoinRoot H', g.comp (AdjoinRoot.of H)=j.comp h ∧
      g (AdjoinRoot.root H)=j (X 1)*(AdjoinRoot.root H'-j t) := by
  exact lift_formal_cover_chart_at p M F M' F' t (X 1) h lin con

private theorem lift_point_chart (p : ℕ) [Fact p.Prime] [CharP k p] (a : k)
    (M F M' F' t : MvPowerSeries (Fin 3) k)
    (lin : subst (pointVariable 1 (lineDirection a)) M=X 1^(p-1)*M')
    (con : subst (pointVariable 1 (lineDirection a)) F=X 1^p*(F'+t^p-M'*t)) :
    let H := coverPolynomial p M F
    let H' := coverPolynomial p M' F'
    let h := (substAlgHom (R := k) (point_hasSubst 1 (lineDirection a))).toRingHom
    let j := AdjoinRoot.of H'
    ∃ g : AdjoinRoot H →+* AdjoinRoot H', g.comp (AdjoinRoot.of H)=j.comp h ∧
      g (AdjoinRoot.root H)=j (X 1)*(AdjoinRoot.root H'-j t) := by
  intro H H' h j
  exact lift_formal_cover_chart p M F M' F' t h ((substAlgHom_apply _ _).trans lin) ((substAlgHom_apply _ _).trans con)

/-- An entire rational sequence has compatible surjective coordinate
maps to the same complete DVR k⟦T⟧. Thus Spec k⟦T⟧ is a nonconstant
closed arc on the hypersurface through the chosen point at every step.
The first base parameter vanishes, the second is T, and the cover
coordinate lies in (T). -/
theorem rational_cover_arc_diagram (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ → k)
    (M F : ℕ → MvPowerSeries (Fin 3) k) (step : ∀ i, IsRationalLineSuccessor p (a i) (M i) (F i) (M (i+1)) (F (i+1))) :
    let H := fun i => coverPolynomial p (M i) (F i)
    let A := fun i => AdjoinRoot (H i)
    let base := fun i => AdjoinRoot.of (H i)
    let chart := fun i => (substAlgHom (R := k) (point_hasSubst 1 (lineDirection (a i)))).toRingHom
    ∃ (φ : ∀ i, A i →+* PowerSeries k) (g : ∀ i, A i →+* A (i+1)) (t : ℕ → MvPowerSeries (Fin 3) k), ∀ i,
      chart i (M i)=X 1^(p-1)*M (i+1) ∧ chart i (F i)=X 1^p*(F (i+1)+(t i)^p-M (i+1)*t i) ∧
      g i (AdjoinRoot.root (H i))=base (i+1) (X 1)*(AdjoinRoot.root (H (i+1))-base (i+1) (t i)) ∧
      Function.Surjective (φ i) ∧ (φ i).comp (base i)=(lineArcMap a i).toRingHom ∧
      φ i (AdjoinRoot.root (H i)) ∈ Ideal.span {PowerSeries.X} ∧
      (g i).comp (base i)=(base (i+1)).comp (chart i) ∧ (φ (i+1)).comp (g i)=φ i := by
  intro H A base chart
  obtain ⟨y,t,data⟩ := rational_point_cover_roots p a M F step
  have arcs (i) := lift_cover p (M i) (F i) (lineArcMap a i).toRingHom (y i) (data i).2.1
  choose φ restriction root using arcs
  have charts (i) := lift_point_chart p (a i) (M i) (F i) (M (i+1)) (F (i+1)) (t i) (data i).2.2.1 (data i).2.2.2
  choose g scalars ordinate using charts
  refine ⟨φ,g,t,fun i => ⟨(substAlgHom_apply _ _).trans (data i).2.2.1,
    (substAlgHom_apply _ _).trans (data i).2.2.2,ordinate i,?_,restriction i,?_,scalars i,?_⟩⟩
  · intro z
    obtain ⟨f,eq⟩ := lineArcMap_surjective a i z
    exact ⟨base i f,(RingHom.congr_fun (restriction i) f).trans eq⟩
  · rw [root i,(data i).1,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · apply Inseparable.PureCover.pure_ext
    · apply RingHom.ext
      intro f
      have move := RingHom.congr_fun (scalars i) f
      change g i (base i f)=base (i+1) (chart i f) at move
      change φ (i+1) (g i (base i f))=φ i (base i f)
      rw [move,show φ (i+1) (base (i+1) (chart i f))=_ from RingHom.congr_fun (restriction (i+1)) (chart i f),
        show φ i (base i f)=_ from RingHom.congr_fun (restriction i) f]
      change lineArcMap a (i+1) (substAlgHom _ f)=lineArcMap a i f
      rw [substAlgHom_apply,lineArcMap_chart]
    · change φ (i+1) (g i (AdjoinRoot.root (H i)))=_
      rw [ordinate i,map_mul,map_sub,root (i+1),root i]
      change φ (i+1) (base (i+1) (X 1))*(y (i+1)-φ (i+1) (base (i+1) (t i)))=y i
      rw [show φ (i+1) (base (i+1) (X 1))=_ from RingHom.congr_fun (restriction (i+1)) (X 1),
        show φ (i+1) (base (i+1) (t i))=_ from RingHom.congr_fun (restriction (i+1)) (t i)]
      change lineArcMap a (i+1) (X 1)*(y (i+1)-lineArcMap a (i+1) (t i))=y i
      rw [lineArcMap_X]; exact (data i).1.symm

/-- An entire rational sequence has compatible surjective coordinate
maps to the same complete DVR k⟦T⟧. Thus Spec k⟦T⟧ is a nonconstant
closed arc on the hypersurface through the chosen point at every step.
The first base parameter vanishes, the second is T, and the cover
coordinate lies in (T). -/
theorem rational_cover_arc_maps (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ → k)
    (M F : ℕ → MvPowerSeries (Fin 3) k) (step : ∀ i, IsRationalLineSuccessor p (a i) (M i) (F i) (M (i+1)) (F (i+1))) :
    let H := fun i => coverPolynomial p (M i) (F i)
    let A := fun i => AdjoinRoot (H i)
    let base := fun i => AdjoinRoot.of (H i)
    let chart := fun i => (substAlgHom (R := k) (point_hasSubst 1 (lineDirection (a i)))).toRingHom
    ∃ (φ : ∀ i, A i →+* PowerSeries k) (g : ∀ i, A i →+* A (i+1)), ∀ i,
      Function.Surjective (φ i) ∧ (φ i).comp (base i)=(lineArcMap a i).toRingHom ∧
      φ i (AdjoinRoot.root (H i)) ∈ Ideal.span {PowerSeries.X} ∧
      (g i).comp (base i)=(base (i+1)).comp (chart i) ∧ (φ (i+1)).comp (g i)=φ i := by
  obtain ⟨φ,g,t,h⟩ := rational_cover_arc_diagram p a M F step
  exact ⟨φ,g,fun i => (h i).2.2.2⟩

end Resolution.ArtinSchreier
