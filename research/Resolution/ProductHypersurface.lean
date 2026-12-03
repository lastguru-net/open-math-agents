import research.Resolution.HypersurfaceBlowupChart
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Tactic

/-! The affine hypersurface xy = f over a coefficient ring. Inverting x
gives a Laurent polynomial ring, and its divisor x = 0 is an affine line
over the divisor f = 0 in the base. -/

noncomputable section
namespace Resolution.ProductHypersurface
open MvPolynomial
open scoped Polynomial
universe u v
variable {R : Type u} [CommRing R] (f : R)

/-- The ring R[x,y]/(xy-f). -/
abbrev Ring := MvPolynomial (Fin 2) R ⧸ Ideal.span {X 0 * X 1 - C f}

private abbrev q := Ideal.Quotient.mk (Ideal.span {X (R := R) (0 : Fin 2) * X 1 - C f})
/-- The first coordinate. -/
def x : Ring f := q f (X 0)
/-- The second coordinate. -/
def y : Ring f := q f (X 1)
/-- The map from the coefficient ring. -/
abbrev base : R →+* Ring f := (q f).comp C

theorem xy : x f * y f = base f f := sub_eq_zero.mp (by
  change q f (X 0) * q f (X 1) - q f (C f) = 0
  rw [← map_mul,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _)

variable {S : Type v} [CommRing S]

/-- Specify a map from the hypersurface by two elements with product f. -/
def lift (a : R →+* S) (b c : S) (h : b*c = a f) : Ring f →+* S :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom a ![b,c]) (by
    change Ideal.span {_} ≤ RingHom.ker _
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change (MvPolynomial.eval₂Hom a ![b,c]) (X 0 * X 1 - C f) = 0
    simp [h])

@[simp] theorem lift_x (a : R →+* S) (b c : S) (h) : lift f a b c h (x f) = b := by simp [lift,x,q]
@[simp] theorem lift_y (a : R →+* S) (b c : S) (h) : lift f a b c h (y f) = c := by simp [lift,y,q]
@[simp] theorem lift_base (a : R →+* S) (b c : S) (h) (r : R) : lift f a b c h (base f r) = a r := by
  simp [lift,base,q]

theorem hom_ext {g h : Ring f →+* S} (coeff : ∀ r : R, g (base f r) = h (base f r))
    (hx : g (x f) = h (x f)) (hy : g (y f) = h (y f)) : g = h := by
  have eq : g.comp (q f) = h.comp (q f) := by
    apply MvPolynomial.ringHom_ext coeff
    intro i
    fin_cases i
    · exact hx
    · exact hy
  exact RingHom.ext fun z => by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact RingHom.congr_fun eq p

theorem base_injective : Function.Injective (base f) := by
  let h := lift f (RingHom.id R) 1 f (one_mul _)
  exact Function.LeftInverse.injective (show Function.LeftInverse h (base f) from fun r => lift_base ..)

/-- The exceptional coordinate is a nonzerodivisor for nonzero f over a domain. -/
theorem x_regular [IsDomain R] (hf : f ≠ 0) : x f ∈ nonZeroDivisors (Ring f) := by
  let t : MvPolynomial (Fin 2) R := X 0
  have prime : Prime t := MvPolynomial.X_prime
  have : (Ideal.span {t}).IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  apply Lipman.parameter_regular_mod_strict_transform t _ (mem_nonZeroDivisors_iff_ne_zero.mpr prime.ne_zero)
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro zero
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : R))) hb
  simp [t,hf] at this

/-- After x is inverted the equation eliminates y. -/
def puncturedEquiv : Localization.Away (x f) ≃+* Localization.Away (Polynomial.X : R[X]) := by
  let L := Localization.Away (x f)
  let T := Localization.Away (Polynomial.X : R[X])
  let a := algebraMap (Ring f) L
  let b := algebraMap R[X] T
  let t := b Polynomial.X
  let c := b.comp Polynomial.C
  let d := IsLocalization.Away.invSelf (S := T) (Polynomial.X : R[X])
  have unit : t*d = 1 := IsLocalization.Away.mul_invSelf _
  let g := lift f c t (d*c f) (by rw [← mul_assoc,unit,one_mul])
  have gx : g (x f) = t := lift_x ..
  let F : L →+* T := IsLocalization.Away.lift (x f) (g := g)
    (gx ▸ IsLocalization.Away.algebraMap_isUnit (Polynomial.X : R[X]))
  let ev := Polynomial.eval₂RingHom (a.comp (base f)) (a (x f))
  have evX : ev Polynomial.X = a (x f) := Polynomial.eval₂_X ..
  let G : T →+* L := IsLocalization.Away.lift (Polynomial.X : R[X]) (g := ev)
    (evX ▸ IsLocalization.Away.algebraMap_isUnit (x f))
  have Fbase (r : Ring f) : F (a r) = g r := IsLocalization.Away.lift_eq _ _ _
  have Gbase (r : R[X]) : G (b r) = ev r := IsLocalization.Away.lift_eq _ _ _
  have Gt : G t = a (x f) := (Gbase _).trans evX
  have Gc (r : R) : G (c r) = a (base f r) := (Gbase _).trans (Polynomial.eval₂_C ..)
  refine RingEquiv.ofRingHom F G ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : R[X]))
    apply Polynomial.ringHom_ext
    · intro r
      change F (G (c r)) = c r
      rw [Gc,Fbase]
      exact lift_base ..
    · change F (G t) = t
      rw [Gt,Fbase,gx]
  · apply IsLocalization.ringHom_ext (Submonoid.powers (x f))
    apply hom_ext
    · intro r
      change G (F (a (base f r))) = _
      rw [Fbase,show g (base f r) = c r from lift_base ..,Gc]
      rfl
    · change G (F (a (x f))) = _
      rw [Fbase,gx,Gt]
      rfl
    · change G (F (a (y f))) = a (y f)
      have u := IsLocalization.Away.algebraMap_isUnit (S := L) (x f)
      apply u.mul_left_cancel
      change a (x f) * G (F (a (y f))) = a (x f) * a (y f)
      conv_lhs => lhs; rw [← Gt,← gx,← Fbase]
      rw [← map_mul,← map_mul,← map_mul,xy,Fbase,show g (base f f) = c f from lift_base ..,Gc]

theorem isDomain [IsDomain R] (hf : f ≠ 0) : IsDomain (Ring f) := by
  have : IsDomain (Localization.Away (Polynomial.X : R[X])) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away (Polynomial.X : R[X]))
      (Submonoid.powers_le.mpr (show (Polynomial.X : R[X]) ∈ nonZeroDivisors R[X] from
        mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
  let E := puncturedEquiv f
  have : IsDomain (Localization.Away (x f)) := E.injective.isDomain E.toRingHom
  exact (IsLocalization.injective (Localization.Away (x f)) (Submonoid.powers_le.mpr (x_regular f hf))).isDomain _

set_option backward.isDefEq.respectTransparency false in
/-- The divisor x = 0 has coordinate ring (R/f)[y]. -/
def divisorEquiv : (Ring f ⧸ Ideal.span {x f}) ≃+* (R ⧸ Ideal.span {f})[X] := by
  let q₁ := Ideal.Quotient.mk (Ideal.span {f})
  let q₂ := Ideal.Quotient.mk (Ideal.span {x f})
  have fz : q₁ f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have xz : q₂ (x f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let c := (Polynomial.C (R := R ⧸ Ideal.span {f})).comp q₁
  let ρ := lift f c 0 Polynomial.X (by simp [c,fz])
  let F := Ideal.Quotient.lift (Ideal.span {x f}) ρ (by
    change Ideal.span {_} ≤ RingHom.ker ρ
    exact (Ideal.span_singleton_le_iff_mem _).mpr (lift_x ..))
  let b := q₂.comp (base f)
  let G₀ := Ideal.Quotient.lift (Ideal.span {f}) b (by
    change Ideal.span {f} ≤ RingHom.ker b
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change q₂ (base f f) = 0
    rw [← xy,map_mul,xz]
    exact zero_mul (q₂ (y f)))
  let G := Polynomial.eval₂RingHom G₀ (q₂ (y f))
  refine RingEquiv.ofRingHom F G ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro t
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective t
      change F (G (Polynomial.C (q₁ r))) = _
      rw [show G (Polynomial.C (q₁ r)) = q₂ (base f r) from Polynomial.eval₂_C ..]
      change ρ (base f r) = c r
      exact lift_base ..
    · change F (G Polynomial.X) = Polynomial.X
      rw [show G Polynomial.X = q₂ (y f) from Polynomial.eval₂_X ..]
      change ρ (y f) = Polynomial.X
      exact lift_y ..
  · apply RingHom.ext
    intro t
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
    suffices eq : G.comp ρ = q₂ from RingHom.congr_fun eq t
    refine hom_ext (S := Ring f ⧸ Ideal.span {x f}) f (g := G.comp ρ) (h := q₂) ?_ ?_ ?_
    · intro r
      change G (ρ (base f r)) = _
      rw [show ρ (base f r) = c r from lift_base ..]
      exact Polynomial.eval₂_C ..
    · change G (ρ (x f)) = _
      rw [show ρ (x f) = 0 from lift_x ..,map_zero,xz]
    · change G (ρ (y f)) = _
      rw [show ρ (y f) = Polynomial.X from lift_y ..]
      exact Polynomial.eval₂_X ..

end Resolution.ProductHypersurface
