import research.Resolution.FormalPointChart
import research.Resolution.CompletionQuotients
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! The completed local ring at the centered rational point of the affine chart
of the point blowup of k[[x,y,z]], including its map on formal coefficients. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

/-- The rational point where the three new coordinates vanish. -/
def center : Ideal (Ring k) := RingHom.ker (constantCoeff.comp (toSeries k))

instance : (center k).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun a ↦ ⟨fromPoly k (MvPolynomial.C a), by
    change constantCoeff (toSeries k (fromPoly k _)) = _
    rw [toSeries_fromPoly]
    simp⟩)

private theorem param_mem_center : parameter k ∈ center k := by
  change constantCoeff (toSeries k (parameter k)) = 0
  simp

private theorem coe_mem_pow {p : Poly k} {n : ℕ} (h : (p : Series k) ∈ maximalIdeal (Series k)^n) :
    p ∈ MvPolynomial.idealOfVars (Fin 3) k ^ n := by
  rw [maximalIdeal_eq_span_range_X, mem_span_range_X_pow_iff_le_order] at h
  apply (MvPolynomial.mem_pow_idealOfVars_iff' _ _).mpr
  intro d hd
  exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) h)

private theorem poly_center : (MvPolynomial.idealOfVars (Fin 3) k).map (fromPoly k) ≤ center k := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change constantCoeff (toSeries k (fromPoly k (MvPolynomial.X j))) = 0
  simp [toSeries_fromPoly]

private theorem series_center : (center k).map (toSeries k) ≤ maximalIdeal (Series k) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change toSeries k x ∈ maximalIdeal (Series k)
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
  exact hx

private theorem series_mem_of_mem_power {n : ℕ} {x : Ring k} (h : x ∈ (center k)^n) :
    toSeries k x ∈ maximalIdeal (Series k)^n := by
  have mem := Ideal.mem_map_of_mem (toSeries k) h
  rw [Ideal.map_pow] at mem
  exact Ideal.pow_right_mono (series_center k) n mem

private theorem detects_power (n : ℕ) (x : Ring k) :
    toSeries k x ∈ maximalIdeal (Series k)^n ↔ x ∈ (center k)^n := by
  refine ⟨fun h => ?_, series_mem_of_mem_power k⟩
  obtain ⟨p,hp⟩ := polynomial_representative k n x
  have err : x - fromPoly k p ∈ (center k)^n :=
    Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).mpr (param_mem_center k)) n hp
  have hpoly : (p : Series k) ∈ maximalIdeal (Series k)^n := by
    have m := series_mem_of_mem_power k err
    rw [map_sub,toSeries_fromPoly] at m
    simpa using (maximalIdeal (Series k)^n).sub_mem h m
  have mem := Ideal.mem_map_of_mem (fromPoly k) (coe_mem_pow k hpoly)
  rw [Ideal.map_pow] at mem
  simpa using ((center k)^n).add_mem err (Ideal.pow_right_mono (poly_center k) n mem)

theorem completion_toSeries :
    ∃ E : AdicCompletion (center k) (Ring k) ≃+* Series k,
      ∀ x, E (AdicCompletion.of (center k) (Ring k) x) = toSeries k x := by
  have complete : IsAdicComplete (maximalIdeal (Series k)) (Series k) := by
    rw [maximalIdeal_eq_span_range_X]
    infer_instance
  obtain ⟨E,hE⟩ := completion_equiv_of_approximation (center k) (maximalIdeal (Series k))
    (toSeries k) (detects_power k) (fun n y => ⟨fromPoly k (truncTotal n y),by
      rw [toSeries_fromPoly]
      exact sub_truncTotal_mem_maximalIdeal_pow y n⟩)
  let e := (AdicCompletion.ofAlgEquiv (maximalIdeal (Series k))).symm
  exact ⟨E.trans e.toRingEquiv, fun x => (congrArg e (hE x)).trans (AdicCompletion.ofAlgEquiv_symm_of _ _)⟩

/-- At the origin of the exceptional chart, the completed stalk is the full power
series ring in x, y/x and z/x. On each original formal series the induced map is
the blowup substitution, including all higher-order terms. -/
theorem completed_local_ring :
    let L := Localization.AtPrime (center k)
    ∃ E : AdicCompletion (R := L) (maximalIdeal L) L ≃+* Series k,
      ∀ x : Ring k, E (AdicCompletion.of _ L (algebraMap (Ring k) L x)) = toSeries k x := by
  obtain ⟨l,hl⟩ := completion_equiv_at_maximal (center k)
  obtain ⟨e,he⟩ := completion_toSeries k
  refine ⟨l.symm.trans e,fun x => ?_⟩
  rw [RingEquiv.trans_apply,← hl,RingEquiv.symm_apply_apply,he]

end Resolution.Lipman.FormalPointChart
