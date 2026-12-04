import research.Resolution.CurveChartBaseChange
import research.Resolution.ChartTransformOrder
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Descent of the full-order locus from a flat extension with the same
residue field at the origin. -/
noncomputable section
namespace Resolution
open AlgebraicGeometry IsLocalRing
universe u
variable {R S k : Type u} [CommRing R] [CommRing S] [Field k]

/-- Every prime in the original closed fiber lifts to the chosen closed
fiber after flat extension of the chart base and replacement of the
exceptional generator by an associate.  Both residue fields embed in
the original prime's residue field. -/
theorem curve_chart_lift_fiber (f : R →+* S) (flat : f.Flat) (I : Ideal R) (a : R) (ha : a∈I)
    (J : Ideal S) (image : I.map f=J) (b : S) (hb : b∈J) (ab : Associated (f a) b)
    (ε : R →+* k) (η : S →+* k) (κ : k →+* R) (sec : ε.comp κ=RingHom.id k)
    (compat : η.comp f=ε) :
    let D := affineBlowUpAlgebra I a
    let T := affineBlowUpAlgebra J b
    ∃ j : D →+* T, j.comp (algebraMap R D)=(algebraMap S T).comp f ∧
      ∀ (q : Ideal D) [q.IsPrime], (RingHom.ker ε).map (algebraMap R D) ≤ q →
        ∃ Q : Ideal T, Q.IsPrime ∧ Q.comap j=q ∧ (RingHom.ker η).map (algebraMap S T) ≤ Q := by
  intro D T
  obtain ⟨j,comm,extend⟩ := compatible_chart_evaluations f flat I a ha J image b hb ab
  refine ⟨j,comm,fun q _ origin => ?_⟩
  let β := algebraMap D q.ResidueField
  let g := algebraMap R D
  let θ := (β.comp g).comp κ
  have agree : β.comp g=(θ.comp η).comp f := by
    ext1 x
    change β (g x)=θ (η (f x))
    rw [show η (f x)=ε x from RingHom.congr_fun compat x]
    change β (g x)=β (g (κ (ε x)))
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub]
    apply Ideal.algebraMap_residueField_eq_zero.mpr
    apply origin
    apply Ideal.mem_map_of_mem
    change ε (x-κ (ε x))=0
    rw [map_sub,show ε (κ (ε x))=ε x from RingHom.congr_fun sec (ε x),sub_self]
  obtain ⟨γ,γj,γh⟩ := extend β (θ.comp η) agree
  refine ⟨RingHom.ker γ,RingHom.ker_isPrime γ,?_,Ideal.map_le_iff_le_comap.mpr ?_⟩
  · change RingHom.ker (γ.comp j)=q
    rw [γj]; exact Ideal.ker_algebraMap_residueField q
  · intro s hs
    change (γ.comp (algebraMap S T)) s=0
    rw [γh]; exact (congrArg θ hs).trans θ.map_zero

/-- If the divided equation on the extended chart has only one possible
full-order prime in the closed fiber, the original chart has only the
contraction of that prime.  A scaling that is a unit after extension is
allowed in the original polynomial equation. -/
theorem curve_chart_descend_rational_prime (f : R →+* S) (flat : f.Flat)
    (I : Ideal R) (a : R) (ha : a∈I) (J : Ideal S) (image : I.map f=J)
    (b : S) (hb : b∈J) (ab : Associated (f a) b) (ε : R →+* k) (η : S →+* k)
    (κ : k →+* R) (sec : ε.comp κ=RingHom.id k) (compat : η.comp f=ε)
    (p : ℕ) (c G : R) (unit : IsUnit (f c)) (along : c*G ∈ I^p)
    (y' : affineBlowUpAlgebra J b) (ρ : affineBlowUpAlgebra J b →+* k)
    (div : algebraMap S _ (f G)=(algebraMap S _ b)^p*y')
    (fixed : ∀ x, ρ (algebraMap S _ (f (κ x)))=x)
    (only : ∀ (Q : Ideal (affineBlowUpAlgebra J b)) [Q.IsPrime],
      (RingHom.ker η).map (algebraMap S _) ≤ Q →
      algebraMap _ (Localization.AtPrime Q) y' ∈ maximalIdeal (Localization.AtPrime Q)^p →
      Q=RingHom.ker ρ) :
    let D := affineBlowUpAlgebra I a
    let g := algebraMap R D
    ∃ (y : D) (σ : D →+* k), g (c*G)=(g a)^p*y ∧ Function.Surjective σ ∧
      (∀ x, σ (g (κ x))=x) ∧ ∀ (q : Ideal D) [q.IsPrime], (RingHom.ker ε).map g ≤ q →
        algebraMap D (Localization.AtPrime q) y ∈ maximalIdeal (Localization.AtPrime q)^p →
        q=RingHom.ker σ := by
  intro D g
  let T := affineBlowUpAlgebra J b
  let h := algebraMap S T
  obtain ⟨j,comm,liftPrime⟩ := curve_chart_lift_fiber f flat I a ha J image b hb ab ε η κ sec compat
  have onBase (r : R) : j (g r)=h (f r) := RingHom.congr_fun comm r
  have member := Ideal.mem_map_of_mem g along
  rw [Ideal.map_pow,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton] at member
  obtain ⟨y,hy⟩ := member
  obtain ⟨u,eu⟩ := ab.symm
  have factor : (h (u:S))^p*j y=h (f c)*y' := by
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem
      (affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors (I := J) (a := b)) p)).mp
    calc
      (h b)^p*((h (u:S))^p*j y)=(h (f a))^p*j y := by rw [← eu,map_mul,mul_pow,mul_assoc]
      _=j (g (c*G)) := by rw [hy,map_mul,map_pow,onBase]
      _=(h b)^p*(h (f c)*y') := by rw [onBase,map_mul,map_mul,div]; ring
  have fixed' (x : k) : (ρ.comp j) (g (κ x))=x := (congrArg ρ (onBase (κ x))).trans (fixed x)
  refine ⟨y,ρ.comp j,hy,fun x => ⟨_,fixed' x⟩,fixed',fun q _ origin high => ?_⟩
  obtain ⟨Q,hQ,hq,over'⟩ := liftPrime q origin
  let L := Localization.AtPrime Q
  let l := algebraMap T L
  have keep : l (j y)∈maximalIdeal L^p := by
    by_contra small
    exact Inseparable.not_mem_local_power_of_image j Q y p small (hq.symm ▸ high)
  have keep' := (maximalIdeal L^p).mul_mem_left (l ((h (u:S))^p)) keep
  rw [← map_mul,factor,map_mul] at keep'
  have prime := only Q over' (((maximalIdeal L^p).unit_mul_mem_iff_mem ((unit.map h).map l)).mp keep')
  rw [← hq,prime]; rfl

end Resolution
