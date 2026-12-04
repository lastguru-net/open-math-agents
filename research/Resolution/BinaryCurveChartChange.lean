import research.Resolution.FormalCurveDirection
import research.Resolution.EquimultipleCoordinateChart

/-! A rational sequence of curve charts can be expressed in one choice
of exceptional coordinate when each switch is in the overlap. The
calculation takes place in the transverse two-dimensional plane. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k]
local notation "B" => MvPowerSeries Bool k
local notation "x" => (X false : B)
local notation "y" => (X true : B)

/-- Substitution in the chart with the second coordinate exceptional. -/
def binaryChart (c : k) : B →ₐ[k] B :=
  substAlgHom (R := k) (curve_hasSubst false true (fun _ => c))

private theorem binary_x (c : k) : binaryChart c x=(x+C c)*y := by
  rw [binaryChart,substAlgHom_X]; simp [centerVariable]

private theorem binary_y (c : k) : binaryChart c y=y := by
  rw [binaryChart,substAlgHom_X]; simp [centerVariable]

/-- Every series on the old transverse plane is constant modulo the new
exceptional parameter. -/
theorem binary_chart_remainder (c : k) (s : B) : ∃ t : B, binaryChart c s=C (constantCoeff s)+y*t := by
  let f := (binaryChart c).toRingHom
  have high : s-C (constantCoeff s)∈IsLocalRing.maximalIdeal B := by
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,
      not_not,map_sub,constantCoeff_C,sub_self]
  have maps : (IsLocalRing.maximalIdeal B).map f ≤ Ideal.span {y} := by
    rw [maximalIdeal_eq_span_range_X,Ideal.map_le_iff_le_comap,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change binaryChart c (X i)∈Ideal.span {y}
    cases i
    · rw [binary_x,Ideal.mem_span_singleton]; exact ⟨_,mul_comm _ _⟩
    · rw [binary_y]; exact Ideal.mem_span_singleton_self _
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (maps (Ideal.mem_map_of_mem f high))
  change f (s-C (constantCoeff s))=y*t at ht
  rw [map_sub,show f (C (constantCoeff s))=C (constantCoeff s) from (binaryChart c).commutes _] at ht
  refine ⟨t,?_⟩
  change f s=_
  rw [← ht]; ring

/-- Coordinates representing the previous exceptional parameter and
the other transverse parameter in a single fixed chart system. -/
structure CurveFrame (k : Type*) [Field k] where
  exceptional : (MvPowerSeries Bool k)ˣ
  transverse : (MvPowerSeries Bool k)ˣ
  shear : MvPowerSeries Bool k

namespace CurveFrame

def long (q : CurveFrame k) : B := y*(q.exceptional:B)
def short (q : CurveFrame k) : B := x*(q.transverse:B)+y*q.shear

def identity (k : Type*) [Field k] : CurveFrame k := ⟨1,1,0⟩

private theorem next_frame (A B' : B) (a v : k) (au : IsUnit A) (vn : v≠0)
    (cong : ∃ w, B'-C a*A=x*C v+y*w) :
    ∃ r : CurveFrame k, r.long=y*A ∧ A*(r.short+C a)=B' := by
  obtain ⟨d,rfl⟩ := au
  obtain ⟨w,hw⟩ := cong
  obtain ⟨u,hu⟩ : IsUnit (C v:B) := (isUnit_iff_ne_zero.mpr vn).map C
  let r : CurveFrame k := ⟨d,u*d⁻¹,w*(↑d⁻¹:B)⟩
  refine ⟨r,rfl,?_⟩
  have eq : r.short=(x*C v+y*w)*(↑d⁻¹:B) := by
    dsimp only [r,short,Units.val_mul]
    rw [hu]; ring
  rw [eq,← hw]
  calc
    (d:B)*((B'-C a*(d:B))*(↑d⁻¹:B)+C a) =
      (B'-C a*(d:B))*((d:B)*(↑d⁻¹:B))+C a*(d:B) := by ring
    _=B' := by rw [d.mul_inv,mul_one,sub_add_cancel]

/-- The selected old coordinate pulls back to the new exceptional
parameter, and the other coordinate to its multiple by the translated
new transverse coordinate. -/
theorem advance (q : CurveFrame k) (swap : Bool) (a : k) (overlap : swap=true → a≠0) :
    ∃ (c : k) (r : CurveFrame k),
      binaryChart c (if swap then q.short else q.long)=r.long ∧
      binaryChart c (if swap then q.long else q.short)=r.long*(r.short+C a) := by
  let U : B := q.exceptional
  let V : B := q.transverse
  let W := q.shear
  let u := constantCoeff U
  let v := constantCoeff V
  let w := constantCoeff W
  have un : u≠0 := isUnit_iff_ne_zero.mp (q.exceptional.isUnit.map constantCoeff)
  have vn : v≠0 := isUnit_iff_ne_zero.mp (q.transverse.isUnit.map constantCoeff)
  have maps (c : k) : binaryChart c q.long=y*binaryChart c U ∧
      binaryChart c q.short=y*((x+C c)*binaryChart c V+binaryChart c W) := by
    constructor
    · change binaryChart c (y*U)=_
      rw [map_mul,binary_y]
    · change binaryChart c (x*V+y*W)=_
      rw [map_add,map_mul,map_mul,binary_x,binary_y]; ring
  cases swap with
  | false =>
    let c := (a*u-w)/v
    have slope : c*v+w=a*u := by dsimp [c]; field_simp; ring
    obtain ⟨U',hU⟩ := binary_chart_remainder c U
    obtain ⟨V',hV⟩ := binary_chart_remainder c V
    obtain ⟨W',hW⟩ := binary_chart_remainder c W
    let A := binaryChart c U
    let B' := (x+C c)*binaryChart c V+binaryChart c W
    have eq : B'-C a*A=x*C v+y*((x+C c)*V'+W'-C a*U') := by
      dsimp only [A,B']; rw [hU,hV,hW]
      have scalar := congrArg (C : k →+* B) slope
      simp only [map_add,map_mul] at scalar
      change _ = x*C v+_
      linear_combination scalar
    obtain ⟨r,ey,ex⟩ := next_frame A B' a v (q.exceptional.isUnit.map (binaryChart c)) vn ⟨_,eq⟩
    refine ⟨c,r,(maps c).1.trans ey.symm,?_⟩
    change binaryChart c q.short=_
    rw [(maps c).2,ey,mul_assoc,ex]
  | true =>
    have an := overlap rfl
    let c := (u/a-w)/v
    have slope : c*v+w=u/a := by dsimp [c]; field_simp; ring
    let A := (x+C c)*binaryChart c V+binaryChart c W
    let B' := binaryChart c U
    obtain ⟨U',hU⟩ := binary_chart_remainder c U
    obtain ⟨V',hV⟩ := binary_chart_remainder c V
    obtain ⟨W',hW⟩ := binary_chart_remainder c W
    have au : IsUnit A := by
      apply isUnit_iff_constantCoeff.mpr
      apply isUnit_iff_ne_zero.mpr
      dsimp only [A]; rw [hV,hW]
      simpa [u,v,w] using (slope ▸ div_ne_zero un an : c*v+w≠0)
    have eq : B'-C a*A=x*C (-a*v)+y*(U'-C a*((x+C c)*V'+W')) := by
      dsimp only [A,B']; rw [hU,hV,hW]
      have prod : a*(c*v+w)=u := by rw [slope]; field_simp
      have scalar := congrArg (C : k →+* B) prod
      simp only [map_add,map_mul] at scalar
      rw [map_mul,map_neg]
      linear_combination -scalar
    obtain ⟨r,ey,ex⟩ := next_frame A B' a (-a*v) au (mul_ne_zero (neg_ne_zero.mpr an) vn) ⟨_,eq⟩
    refine ⟨c,r,(maps c).2.trans ey.symm,?_⟩
    change binaryChart c q.long=_
    rw [(maps c).1,ey,mul_assoc,ex]

end CurveFrame
end Resolution.PointTransform
