import research.Resolution.AlgebraicCurveBlowup
import research.Resolution.ChartOrderAfterCompletion

/-! A divided transform on the actual affine blowup chart can be tested
by substitution into an arbitrary geometric chart. Lower order there
implies lower order in the localized blowup chart. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry IsLocalRing
universe u v

/-- Order at a contracted prime is bounded above by the order after any
ring map, including a nonflat map to a formal test chart. -/
theorem not_mem_local_power_of_image {D S : Type*} [CommRing D] [CommRing S]
    (γ : D →+* S) (q : Ideal S) [q.IsPrime] (y : D) (m : ℕ)
    (low : algebraMap S (Localization.AtPrime q) (γ y) ∉ maximalIdeal (Localization.AtPrime q)^m) :
    algebraMap D (Localization.AtPrime (q.comap γ)) y ∉ maximalIdeal (Localization.AtPrime (q.comap γ))^m := by
  let L := Localization.AtPrime (q.comap γ)
  let M := Localization.AtPrime q
  let g := Localization.localRingHom (q.comap γ) q γ rfl
  have : IsLocalHom g := Localization.isLocalHom_localRingHom _ _ _ _
  intro high
  have mapped := Ideal.mem_map_of_mem g high
  rw [Ideal.map_pow,Localization.localRingHom_to_map] at mapped
  exact low (Ideal.pow_right_mono (map_maximalIdeal_le g) m mapped)

/-- The affine blowup chart contains a divided transform; each compatible
geometric substitution takes it to the specified divided equation, and
detects strict order improvement at the corresponding contracted prime. -/
theorem blowup_chart_divided_order {R : Type u} [CommRing R] (I : Ideal R) (a f : R)
    (ha : a ∈ I) (m : ℕ) (high : f ∈ I^m) :
    let D := affineBlowUpAlgebra I a
    ∃ y : D, algebraMap R D f = (algebraMap R D a)^m*y ∧
      ∀ (S : Type v) [CommRing S] [IsDomain S] (β : R →+* S) (g : S),
        β a ≠ 0 → I.map β = Ideal.span {β a} → β f = (β a)^m*g →
        ∃ γ : D →+* S, γ.comp (algebraMap R D) = β ∧ γ y = g ∧
          ∀ (q : Ideal S) [q.IsPrime], algebraMap S (Localization.AtPrime q) g ∉ maximalIdeal (Localization.AtPrime q)^m →
            algebraMap D (Localization.AtPrime (q.comap γ)) y ∉ maximalIdeal (Localization.AtPrime (q.comap γ))^m := by
  let D := affineBlowUpAlgebra I a
  let h := algebraMap R D
  have hi := Ideal.mem_map_of_mem h high
  rw [Ideal.map_pow,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hi
  obtain ⟨y,hy⟩ := hi
  refine ⟨y,hy,fun S _ _ β g nz image val => ?_⟩
  let γ := affineBlowUpAlgebra.lift β ha (mem_nonZeroDivisors_of_ne_zero nz) image
  have comp : γ.comp h = β := affineBlowUpAlgebra.lift_comp_algebraMap _ _ _ _
  have eq : γ y = g := by
    apply mul_left_cancel₀ (pow_ne_zero m nz) (a := (β a)^m)
    have hy' := congrArg γ hy
    rw [map_mul,map_pow] at hy'
    change (γ.comp h) f = ((γ.comp h) a)^m*γ y at hy'
    rw [comp] at hy'
    exact hy'.symm.trans val
  refine ⟨γ,comp,eq,fun q _ low => ?_⟩
  exact not_mem_local_power_of_image γ q y m (eq ▸ low)

end Resolution.Inseparable
