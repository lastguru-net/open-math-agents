import research.Resolution.ResidueExtensionCompletion
import research.Resolution.FormalChartResidue

/-! Transporting a closed point to its residue-valued point on another
presentation of the scalar extension. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
open scoped TensorProduct

/-- On any ring presenting the finite separable scalar extension, residue
evaluation defines a closed point with the same completed local ring. -/
theorem residue_point_on_extension (k A B : Type*) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] (p : Ideal A) [p.IsMaximal] [FiniteDimensional k p.ResidueField]
    [Algebra.IsSeparable k p.ResidueField] (e : (A ⊗[k] p.ResidueField) ≃+* B) :
    ∃ (w : B →+* p.ResidueField), (∀ (a : A) (c : p.ResidueField),
      w (e (a ⊗ₜ[k] c)) = algebraMap A p.ResidueField a * c) ∧
      ∃ (q : Ideal B) (_ : q.IsMaximal), q = RingHom.ker w ∧
        Nonempty (AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) ≃+*
          AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) := by
  obtain ⟨v,hv,hp',_,M,_⟩ := completion_after_residue_field_extension k A p
  let w := v.toRingHom.comp e.symm.toRingHom
  let q := RingHom.ker w
  have hw (a : A) (c : p.ResidueField) : w (e (a ⊗ₜ[k] c)) = algebraMap A p.ResidueField a*c := by
    change v (e.symm (e _)) = _
    rw [e.symm_apply_apply,hv]
  have sur : Function.Surjective w := fun c => ⟨e (1 ⊗ₜ[k] c),by simp [hw]⟩
  let hq : q.IsMaximal := RingHom.ker_isMaximal_of_surjective w sur
  have comp : RingHom.ker v.toRingHom = q.comap e.toRingHom := by
    ext x
    change v x = 0 ↔ v (e.symm (e x)) = 0
    rw [e.symm_apply_apply]
  obtain ⟨l⟩ := FormalPointChart.completion_local_equiv (Localization.localRingEquiv _ q e comp)
  exact ⟨w,hw,q,hq,rfl,⟨M.trans l⟩⟩

namespace FormalPointChart
open AlgebraicGeometry MvPowerSeries

/-- A residue evaluation fixing the coefficients and killing the exceptional
parameter has kernel the center at its two direction coordinates. -/
theorem kernel_at_direction (k : Type*) [Field k] (v : Ring k →+* k)
    (ht : v (parameter k) = 0) (coeff : ∀ a : k, v (coeffMap k (C a)) = a) :
    RingHom.ker v = centerAt k (v (ratio k 1)) (v (ratio k 2)) := by
  let p : Ideal k := ⊥
  let g := algebraMap k p.ResidueField
  obtain ⟨center,_⟩ := rational_chart_residue k v (fun a => ⟨coeffMap k (C a),coeff a⟩) p
    (v (ratio k 1)) (v (ratio k 2)) (by change g (v (parameter k)) = 0; rw [ht,map_zero])
    (by change g _ = g (v (coeffMap k (C _))); rw [coeff])
    (by change g _ = g (v (coeffMap k (C _))); rw [coeff])
  exact center

end FormalPointChart
end Resolution.Lipman
