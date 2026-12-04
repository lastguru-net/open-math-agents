import research.Resolution.AlgebraicMixedPointPath
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Off the exceptional divisor, the explicit polynomial chart of a
rational point blowup induces an isomorphism on the two local rings. -/
noncomputable section
namespace Resolution.PointTransform

/-- A map and an inverse on the base rings induce inverse maps of the local rings. -/
theorem local_equiv_of_inverse_on_base {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (P : Ideal B) [P.IsPrime] {Q : Ideal A} [Q.IsPrime] (under : Q=P.comap g)
    (β : B →+* Localization.AtPrime Q)
    (left : β.comp g = algebraMap A (Localization.AtPrime Q))
    (right : (Localization.localRingHom Q P g under).comp β = algebraMap B (Localization.AtPrime P)) :
    ∃ E : Localization.AtPrime Q ≃+* Localization.AtPrime P,
      ∀ a : A, E (algebraMap A _ a) = algebraMap B _ (g a) := by
  let L := Localization.AtPrime Q
  let T := Localization.AtPrime P
  let f := Localization.localRingHom Q P g under
  have units (s : P.primeCompl) : IsUnit (β s) := by
    apply (Localization.isLocalHom_localRingHom Q P g under).map_nonunit
    change IsUnit ((f.comp β) s)
    rw [right]
    exact IsLocalization.map_units T s
  let h : T →+* L := IsLocalization.lift units
  have hb (b : B) : h (algebraMap B T b)=β b := IsLocalization.lift_eq _ _
  have fb (a : A) : f (algebraMap A L a)=algebraMap B T (g a) := Localization.localRingHom_to_map _ _ _ _ _
  refine ⟨RingEquiv.ofRingHom f h ?_ ?_,fb⟩
  · apply IsLocalization.ringHom_ext P.primeCompl
    ext1 b
    change f (h (algebraMap B T b))=algebraMap B T b
    rw [hb]
    exact RingHom.congr_fun right b
  · apply IsLocalization.ringHom_ext Q.primeCompl
    ext1 a
    change h (f (algebraMap A L a))=algebraMap A L a
    rw [fb,hb]
    exact RingHom.congr_fun left a

open MvPolynomial
variable {σ k : Type*} [Field k] [DecidableEq σ]
local notation "A" => MvPolynomial σ k

/-- At every prime missing the exceptional parameter, the local map of
the rational point chart is invertible. -/
theorem pointChart_local_equiv (j : σ) (t : σ → k) (P : Ideal A) [P.IsPrime]
    (outside : X j ∉ P) :
    let g := (Singularity.pointChart j t).toRingHom
    ∃ E : Localization.AtPrime (P.comap g) ≃+* Localization.AtPrime P,
      ∀ a : A, E (algebraMap A _ a) = algebraMap A _ (g a) := by
  let g := (Singularity.pointChart j t).toRingHom
  let Q := P.comap g
  let L := Localization.AtPrime Q
  let T := Localization.AtPrime P
  let l := algebraMap A L
  let r := algebraMap A T
  let f := Localization.localRingHom Q P g rfl
  have gj : g (X j)=X j := Singularity.pointChart_X_self j t
  have gi (i : σ) (h : i ≠ j) : g (X i)=X j*(X i+C (t i)) := Singularity.pointChart_X_of_ne t h
  have gc (a : k) : g (C a)=C a := (Singularity.pointChart j t).commutes a
  have unit : IsUnit (l (X j)) := (IsLocalization.AtPrime.isUnit_to_map_iff L Q _).mpr (by
    change g (X j) ∉ P
    rwa [gj])
  let v : L := ↑(unit.unit⁻¹)
  have uv : l (X j)*v=1 := unit.unit.mul_inv
  let w (i : σ) := if i=j then l (X j) else l (X i)*v-l (C (t i))
  let β := eval₂Hom (l.comp C) w
  have bx (i : σ) : β (X i)=w i := eval₂Hom_X' ..
  have bc (a : k) : β (C a)=l (C a) := eval₂Hom_C ..
  have fb (x : A) : f (l x)=r (g x) := Localization.localRingHom_to_map _ _ _ _ _
  have vu : r (X j)*f v=1 := by rw [← gj,← fb,← map_mul,uv,map_one]
  apply local_equiv_of_inverse_on_base g P rfl β
  · apply MvPolynomial.ringHom_ext
    · intro a; change β (g (C a))=l (C a); rw [gc,bc]
    · intro i
      change β (g (X i))=l (X i)
      by_cases h : i=j
      · subst i; rw [gj,bx]; simp [w]
      · rw [gi i h,map_mul,map_add,bx,bx,bc]
        simp only [w,if_pos rfl,if_neg h,sub_add_cancel]
        calc
          _ = l (X i)*(l (X j)*v) := by ring
          _ = _ := by rw [uv,mul_one]
  · apply MvPolynomial.ringHom_ext
    · intro a; change f (β (C a))=r (C a); rw [bc,fb,gc]
    · intro i
      change f (β (X i))=r (X i)
      rw [bx]
      by_cases h : i=j
      · subst i; simp only [w,if_pos rfl,fb,gj]
      · simp only [w,if_neg h,map_sub,map_mul,fb,gi i h,map_add,gc]
        calc
          _ = (r (X i)+r (C (t i)))*(r (X j)*f v)-r (C (t i)) := by ring
          _ = _ := by rw [vu,mul_one,add_sub_cancel_right]

end Resolution.PointTransform
