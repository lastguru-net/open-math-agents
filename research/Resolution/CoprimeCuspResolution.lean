import research.Resolution.RamifiedCartierResolution

/-! A one-blowup resolution for coprime monomial cusps over an arbitrary
regular integral base, including threefolds in positive characteristic. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry CategoryTheory PureCover
universe u
variable {D : Type u} [CommRing D]

/-- The corrected equation Wⁿ=Xu is a polynomial graph over the
coefficient ring for every invertible u of that ring. -/
theorem linear_ramified_model (n : ℕ) (u : Dˣ) :
    let F := pureForm n (-(Polynomial.X*Polynomial.C (u:D)))
    Nonempty (AdjoinRoot F ≃+* Polynomial D) := by
  let F := pureForm n (-(Polynomial.X*Polynomial.C (u:D)))
  let A := AdjoinRoot F
  let i := AdjoinRoot.of F
  let w := AdjoinRoot.root F
  let val := Polynomial.X ^ n * Polynomial.C (↑(u⁻¹) : D)
  let ev := Polynomial.eval₂RingHom Polynomial.C val
  have evalX : ev Polynomial.X = val := Polynomial.eval₂_X _ _
  have evalC (t : D) : ev (Polynomial.C t) = Polynomial.C t := Polynomial.eval₂_C _ _
  have rel : (Polynomial.X : Polynomial D)^n+ev (-(Polynomial.X*Polynomial.C (u:D))) = 0 := by
    rw [map_neg,map_mul,evalX,evalC,show val = _ from rfl,mul_assoc,← Polynomial.C_mul]
    simp
  obtain ⟨f,base,root⟩ := pure_lift n (-(Polynomial.X*Polynomial.C (u:D))) ev Polynomial.X rel
  let g := Polynomial.eval₂RingHom (i.comp Polynomial.C) w
  have gc (t : D) : g (Polynomial.C t) = i (Polynomial.C t) := Polynomial.eval₂_C _ _
  have gx : g Polynomial.X = w := Polynomial.eval₂_X _ _
  have fc (t : Polynomial D) : f (i t) = ev t := RingHom.congr_fun base t
  have gw : g val = i Polynomial.X := by
    have law : w^n=i (Polynomial.X*Polynomial.C (u:D)) := pure_root_pow n _
    rw [show val = _ from rfl,map_mul,map_pow,gx,law,gc,← map_mul,mul_assoc,← Polynomial.C_mul]
    simp
  have left : g.comp f = RingHom.id A := by
    apply pure_ext
    · rw [RingHom.comp_assoc,base]
      exact Polynomial.ringHom_ext (fun t => (congrArg g (evalC t)).trans (gc t)) ((congrArg g evalX).trans gw)
    · change g (f w) = w
      rw [root,gx]
  have right : f.comp g = RingHom.id (Polynomial D) := by
    apply Polynomial.ringHom_ext
    · intro d
      change f (g (Polynomial.C d)) = Polynomial.C d
      rw [gc,fc,evalC]
    · change f (g Polynomial.X) = Polynomial.X
      rw [gx,root]
  exact ⟨RingEquiv.ofRingHom f g right left⟩

/-- The original resolution predicate for Zⁿ=Xʳu, for every coprime
pair (n,r), every constant unit of a regular integral base D, and any
locally finite type structure morphism to a perfect field. -/
theorem hasResolution_coprime_cusp [IsDomain D] [IsRegularRing D]
    (k : Type u) [Field k] [PerfectField k] (n r : ℕ) (hn : 1 < n) (cop : r.Coprime n) (u : Dˣ)
    (π : Spec (.of (AdjoinRoot (pureForm n (-(Polynomial.X^r*Polynomial.C (u:D)))))) ⟶ Spec (.of k))
    [LocallyOfFiniteType π] : Scheme.HasResolution π := by
  obtain ⟨i,s,_,bez⟩ := coprime_ramification_exponents hn cop
  let v := Units.map (Polynomial.C : D →+* Polynomial D).toMonoidHom u
  let F := pureForm n (-(Polynomial.X*(v : Polynomial D)^i))
  have changeUnit : (v : Polynomial D)^i = Polynomial.C ((u^i : Dˣ) : D) := by simp [v]
  obtain ⟨E⟩ : Nonempty (AdjoinRoot F ≃+* Polynomial D) := by
    exact (congrArg (fun c : Polynomial D => Nonempty (AdjoinRoot (pureForm n (-(Polynomial.X*c))) ≃+* Polynomial D))
      changeUnit).mpr (linear_ramified_model n (u^i))
  have : IsDomain (AdjoinRoot F) := E.injective.isDomain E.toRingHom
  have : IsRegularRing (AdjoinRoot F) := IsRegularRing.of_ringEquiv E.symm
  exact @hasResolution_ramified_cover (Polynomial D) _ _ _ k _ _ n r i s hn bez Polynomial.X v
    (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero) (inferInstanceAs (IsDomain (AdjoinRoot F)))
    (inferInstanceAs (IsRegularRing (AdjoinRoot F))) π ‹LocallyOfFiniteType π›

/-- In particular, the threefold cylinder over every such cusp over a
perfect field has a resolution. The two free coefficients are affine
plane coordinates. -/
theorem hasResolution_coprime_cusp_threefold (k : Type u) [Field k] [PerfectField k]
    (n r : ℕ) (hn : 1 < n) (cop : r.Coprime n) (u : kˣ) :
    let A := AdjoinRoot (pureForm n (-(Polynomial.X^r*Polynomial.C (MvPolynomial.C (σ := Fin 2) (u:k)))))
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  intro A
  let D := MvPolynomial (Fin 2) k
  let v : Dˣ := Units.map MvPolynomial.C.toMonoidHom u
  let s := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : LocallyOfFiniteType s := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact @hasResolution_coprime_cusp D _ _ _ k _ _ n r hn cop v s ‹LocallyOfFiniteType s›

end Resolution.Inseparable
