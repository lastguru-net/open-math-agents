import research.Resolution.ExceptionalThickeningTopology

/-! Local trivializations of the graded layers of an effective Cartier
divisor, given on chart functions by multiplication by the n-th power
of a local equation. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Scheme.IdealSheafData
universe u

private theorem same_additive_quotient {R S T : Type u} [AddCommGroup R] [AddCommGroup S] [AddCommGroup T]
    (f : R →+ S) (g : R →+ T) (sf : Function.Surjective f) (sg : Function.Surjective g)
    (rel : ∀ x y, f x = f y ↔ g x = g y) : ∃ e : S ≃+ T, ∀ t, e (f t) = g t := by
  choose v hv using (fun s => sf s)
  have act (t : R) : g (v (f t)) = g t := (rel _ _).mp (hv _)
  let d : S →+ T := {
    toFun := fun s => g (v s)
    map_zero' := by rw [← f.map_zero,act,g.map_zero]
    map_add' := by
      intro s t
      obtain ⟨x,rfl⟩ := sf s
      obtain ⟨y,rfl⟩ := sf t
      rw [← map_add,act,map_add,act,act] }
  have inj : Function.Injective d := fun s t h =>
    (hv s).symm.trans (((rel _ _).mpr h).trans (hv t))
  have onto : Function.Surjective d := by
    intro w
    obtain ⟨t,rfl⟩ := sg w
    exact ⟨f t,act t⟩
  exact ⟨AddEquiv.ofBijective d ⟨inj,onto⟩,act⟩

private theorem principal_power_cancel {R : Type u} [CommRing R] {r : R} (reg : IsRightRegular r)
    (n : ℕ) (x : R) : x * r^n ∈ (Ideal.span {r})^(n+1) ↔ x ∈ Ideal.span {r} := by
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y,(reg.pow n) ?_⟩
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hy
  · rintro ⟨y,rfl⟩
    exact ⟨y,by simp only [pow_succ,mul_assoc,mul_comm,mul_left_comm]⟩

variable {X : Scheme.{u}} {A : Type u} [CommRing A] (p : X ⟶ Spec (.of A)) (I : Ideal A)

set_option maxHeartbeats 1000000 in
/-- Sections of the n-th graded layer on a Cartier chart are obtained
by multiplying chart functions by rⁿ. This formula applies to every
representative of a function on the divisor. -/
theorem affine_cartier_layer_trivialization (U : X.affineOpens) (r : Γ(X,U.val)) (reg : IsRightRegular r)
    (gen : (extendedBaseIdeal p I).ideal U = Ideal.span {r}) (n : ℕ) :
    let J (d : ℕ) := extendedBaseIdeal p (I^d)
    let W := (J (n+1)).subschemeι ⁻¹ᵁ U.val
    let j := inclusion (extendedBaseIdeal_mono p (Ideal.pow_le_pow_right (I := I) (Nat.le_succ n)))
    let a := (J (n+1)).subschemeι.appTop.hom.comp (baseToGlobal p)
    let q := modulePullback j (globalCoefficient (J (n+1)).subscheme a)
    ∃ e : Γ((J 1).subscheme,(J 1).subschemeι ⁻¹ᵁ U.val) ≃+ (kernel q).obj.obj (op W),
      ∀ t : Γ(X,U.val), (kernel.ι q).hom.app (op W) (e ((J 1).subschemeι.app U.val t)) =
        (J (n+1)).subschemeι.app U.val (t*r^n) := by
  intro J W j a q
  let f (d : ℕ) := ((J d).subschemeι.app U.val).hom
  have ker (d : ℕ) : RingHom.ker (f d) = (Ideal.span {r})^d := by
    rw [show RingHom.ker (f d) = (J d).ideal U from (J d).ker_subschemeι_app U]
    change (extendedBaseIdeal p (I^d)).ideal U = _
    rw [extendedBaseIdeal_pow,ideal_pow]
    change ((extendedBaseIdeal p I).ideal U)^d = _
    rw [gen]
  let l := ((kernel.ι q).hom.app (op W)).hom
  have on := kernel_on_opens (closed_immersion_restriction_exact j a) W
  have comp (t : Γ(X,U.val)) : q.hom.app (op W) (f (n+1) t) = 0 ↔ t ∈ (Ideal.span {r})^n := by
    change t ∈ RingHom.ker (((j ≫ (J (n+1)).subschemeι).app U.val).hom) ↔ _
    rw [inclusion_subschemeι]
    exact Iff.of_eq (congrArg (fun L : Ideal Γ(X,U.val) => t ∈ L) (ker n))
  have mem (t : Γ(X,U.val)) : t * r^n ∈ (Ideal.span {r})^n := by
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact dvd_mul_left _ _
  choose v hv using fun t => on.2 (f (n+1) (t*r^n)) ((comp _).mpr (mem t))
  let g : Γ(X,U.val) →+ (kernel q).obj.obj (op W) := {
    toFun := v
    map_zero' := on.1 (by rw [hv,zero_mul,map_zero,map_zero]; rfl)
    map_add' := fun t s => on.1 (by
      change l (v (t+s)) = l (v t + v s)
      rw [map_add,show ∀ x, l (v x) = _ from hv,show l (v t) = _ from hv t,show l (v s) = _ from hv s,add_mul,map_add]; rfl) }
  have onto : Function.Surjective g := by
    intro s
    obtain ⟨t,ht⟩ := (J (n+1)).subschemeι_app_surjective U (l s)
    have zero : q.hom.app (op W) (l s) = 0 :=
      congrArg (fun (t : kernel q ⟶ _) => t.hom.app (op W) s) (kernel.condition q)
    have hm := (comp t).mp ((congrArg (q.hom.app (op W)) ht).trans zero)
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
    obtain ⟨y,hy⟩ := hm
    refine ⟨y,on.1 ((hv y).trans ?_)⟩
    exact (congrArg (f (n+1)) ((mul_comm y _).trans hy.symm)).trans ht
  have zero_iff (d : ℕ) (t : Γ(X,U.val)) : f d t = 0 ↔ t ∈ (Ideal.span {r})^d :=
    Iff.of_eq (congrArg (fun L : Ideal Γ(X,U.val) => t ∈ L) (ker d))
  have gzero (x : Γ(X,U.val)) : g x = 0 ↔ x ∈ Ideal.span {r} := calc
    _ ↔ l (g x) = l 0 := (show Function.Injective l from on.1).eq_iff.symm
    _ ↔ f (n+1) (x*r^n) = 0 := by rw [show l (g x) = _ from hv x,l.map_zero]; rfl
    _ ↔ x*r^n ∈ (Ideal.span {r})^(n+1) := zero_iff _ _
    _ ↔ _ := principal_power_cancel reg n x
  have eq_iff (t s : Γ(X,U.val)) : f 1 t = f 1 s ↔ g t = g s := calc
    _ ↔ f 1 (t-s) = 0 := by rw [map_sub,sub_eq_zero]
    _ ↔ (t-s) ∈ Ideal.span {r} := by rw [zero_iff,pow_one]
    _ ↔ g (t-s) = 0 := (gzero _).symm
    _ ↔ _ := by rw [map_sub,sub_eq_zero]
  obtain ⟨e,he⟩ := same_additive_quotient (f 1).toAddMonoidHom g
    ((J 1).subschemeι_app_surjective U) onto eq_iff
  exact ⟨e,fun t => (congrArg l (he t)).trans (hv t)⟩

end Resolution.Lipman
