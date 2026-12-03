import research.Resolution.ArcConormalBound

/-! Uniform comparison of the second symbolic and ordinary powers of the ideal of a DVR arc. -/

noncomputable section
namespace Resolution.Lipman
attribute [local instance] RingHom.ker_isPrime
universe u v
variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {D : Type v} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

/-- Every equation in the symbolic square of the arc belongs to the ordinary square after
multiplication by one fixed power of the lifted uniformizer. -/
theorem arc_symbolic_square_bound (f : A →+* D) (onto : Function.Surjective f)
    {t : A} (uniformizer : Irreducible (f t)) :
    let P := RingHom.ker f
    let B := Localization.AtPrime P
    let S := ((P.map (algebraMap A B))^2).under A
    ∃ n : ℕ, ∀ b ∈ S, t^n*b ∈ P^2 := by
  intro P B S
  let α := algebraMap A B
  have sm : S.map α = (P^2).map α := by
    rw [Ideal.map_pow]
    exact IsLocalization.map_under P.primeCompl B _
  have small : S ≤ P := by
    intro b hb
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff B P b).mp
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) hb
  obtain ⟨n, hn⟩ := arc_uniformizer_clears_generic_containment f onto uniformizer S (P^2)
    S.fg_of_isNoetherianRing sm.le
  have bound : P^2 ⊔ P*S ≤ P^2 := by
    apply sup_le le_rfl
    rw [pow_two]
    exact Ideal.mul_mono_right small
  exact ⟨n, fun b hb => bound (hn b hb)⟩

/-- At a DVR generic point the parameter for the conormal bound can be chosen in the original ring. -/
theorem arc_conormal_bound_of_generic_dvr (f : A →+* D) (onto : Function.Surjective f)
    {t : A} (uniformizer : Irreducible (f t))
    [IsDomain (Localization.AtPrime (RingHom.ker f))]
    [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker f))] :
    ∃ a ∈ RingHom.ker f, ∃ n : ℕ, ∀ b ∈ RingHom.ker f,
      t^n*b ∈ Ideal.span {a} ⊔ (RingHom.ker f)^2 := by
  let P := RingHom.ker f
  let B := Localization.AtPrime P
  let I := P.map (algebraMap A B)
  obtain ⟨a, s, hs⟩ := IsLocalization.exists_mk'_eq P.primeCompl (Submodule.IsPrincipal.generator I)
  have gen : Ideal.span {IsLocalization.mk' B a s} = I := hs ▸ Ideal.span_singleton_generator I
  have ha : a ∈ P := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff B P a).mp
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply (IsLocalization.mk'_mem_iff (y := s)).mp
    change IsLocalization.mk' B a s ∈ I
    rw [← gen]
    exact Ideal.mem_span_singleton_self _
  refine ⟨a, ha, arc_conormal_bound f onto uniformizer ?_⟩
  change I = _
  rw [← gen]
  exact le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr
    (IsLocalization.mk'_mem_iff.mpr (Ideal.mem_span_singleton_self _)))
    ((Ideal.span_singleton_le_iff_mem _).mpr
      (IsLocalization.mk'_mem_iff.mp (Ideal.mem_span_singleton_self _)))

end Resolution.Lipman
