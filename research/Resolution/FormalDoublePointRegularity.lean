/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
-/
import research.Resolution.FormalHypersurfaceCompletion
import research.Resolution.RegularLocalNormality
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Ideal.GoingDown

/-! Regularity on the centered chart from the cubic along its direction.
The power-series regularity proof comes from resolutionorg/hironaka at
29f3df958d023a944de44adcca91a18e5dabec88, Algebra/Local/PowerSeriesRegular.
The dimension comparison for completion comes from the singularity authors,
Apache 2.0, resolutionorg/singularity at 3c7e33e5a727e311d688db5f81cd597d1ace4754,
Algebra/CompletionCores. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries

section Parameters
variable (K : Type*) [Field K]
/-- `n ≤ dim K⟦X₁, …, Xₙ⟧`, by induction through `K⟦X₁, …, X_{n+1}⟧ ≅ K⟦X₁, …, Xₙ⟧⟦X⟧` and
`dim R + 1 ≤ dim R⟦X⟧`. -/
theorem natCast_le_ringKrullDim_mvPowerSeries (n : ℕ) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) K) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact ringKrullDim_nonneg_of_nontrivial
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv K n).toRingEquiv, Nat.cast_succ]
    exact le_trans (add_le_add ih le_rfl) ringKrullDim_succ_le_ringKrullDim_powerseries

/-- `𝔪 = ⟨X₁, …, Xₙ⟧` needs at most `n` generators. -/
theorem spanFinrank_maximalIdeal_mvPowerSeries_le (n : ℕ) :
    (maximalIdeal (MvPowerSeries (Fin n) K)).spanFinrank ≤ n := by
  rw [maximalIdeal_eq_span_range_X (Fin n) K]
  refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)) ?_
  rw [← Set.image_univ]
  exact le_trans (Set.ncard_image_le Set.finite_univ)
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])

/-- `K⟦X₁, …, Xₙ⟧` is a regular local ring (the target of the identification of
[Kol07, Definition 55]). -/
theorem isRegularLocalRing_mvPowerSeries (n : ℕ) : IsRegularLocalRing (MvPowerSeries (Fin n) K) :=
  IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (MvPowerSeries (Fin n) K)
    (le_trans (Nat.cast_le.mpr (spanFinrank_maximalIdeal_mvPowerSeries_le K n))
      (natCast_le_ringKrullDim_mvPowerSeries K n))

end Parameters

section Completion
variable (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

private theorem ringKrullDim_adicCompletion [IsNoetherianRing (AdicCompletion (maximalIdeal R) R)] :
    ringKrullDim (AdicCompletion (maximalIdeal R) R) = ringKrullDim R := by
  set S := AdicCompletion (maximalIdeal R) R
  have hcomap : (maximalIdeal S).comap (algebraMap R S) = maximalIdeal R :=
    IsLocalRing.maximalIdeal_comap _
  have : (maximalIdeal S).LiesOver (maximalIdeal R) := ⟨hcomap.symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R)
    (maximalIdeal S)
  have hmap : (maximalIdeal S).map
      (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))) = ⊥ := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_quotient_self _
  have h0 : ((maximalIdeal S).map
      (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)))).height = 0 := by
    rw [hmap]
    have : ((maximalIdeal R).map (algebraMap R S)).IsMaximal := by
      rw [← AdicCompletion.maximalIdeal_eq_map]
      infer_instance
    exact Ideal.height_eq_zero_iff_eq_bot.2 rfl
  rw [h0, add_zero] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]

private theorem regular_completion_iff [IsNoetherianRing (AdicCompletion (maximalIdeal R) R)] :
    IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) ↔ IsRegularLocalRing R := by
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff R, AdicCompletion.spanFinrank_maximalIdeal_eq,
    ringKrullDim_adicCompletion]

end Completion

universe u
variable (k : Type u) [Field k]

/-- A nonzero cubic along the selected direction makes the completed transform
a regular local ring over any field. -/
theorem regular_formal_transform_of_cubic {F H : Series k}
    (chart : formalBlowupSubstitution k F = (X 0)^2*H) (onSurface : constantCoeff H = 0)
    (cubic : coeff (Finsupp.single 0 3) F ≠ 0) : IsRegularLocalRing (Series k ⧸ Ideal.span {H}) := by
  have := isRegularLocalRing_mvPowerSeries k 3
  apply (Singularity.Algebra.quotient_span_singleton (R := Series k) ?_ ?_).1
  · rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
    exact onSurface
  · intro sq
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at sq
    apply cubic
    rw [← formal_transform_axis_coeff chart 1]
    exact coeff_of_lt_order (lt_of_lt_of_le (by simp) sq)

/-- The actual local ring at a centered point is regular precisely when its
divided formal equation defines a regular hypersurface. -/
theorem regular_stalk_iff_formal_transform (F H : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) (onConic : q.xx = 0)
    (transform : formalBlowupSubstitution k F = (X 0)^2*H)
    (z : PrimeSpectrum (surfaceChart k F)) (hcenter : z.asIdeal.comap (surfaceChartMap k F) = center k) :
    let π := surfaceProjection k F
    let J := (maximalIdeal (Series k)).map π
    let x : J := ⟨π (X 0), Ideal.mem_map_of_mem π (variable_mem k 0)⟩
    IsRegularLocalRing ((affineBlowUp J).presheaf.stalk (affineBlowUp.chart J x z)) ↔
      IsRegularLocalRing (Series k ⧸ Ideal.span {H}) := by
  let π := surfaceProjection k F
  let J := (maximalIdeal (Series k)).map π
  let x : J := ⟨π (X 0), Ideal.mem_map_of_mem π (variable_mem k 0)⟩
  let D := surfaceChart k F
  let L := Localization.AtPrime z.asIdeal
  obtain ⟨G,_,_,_,d,hd⟩ := double_point_chart k F q initial nonzero
  have sur : Function.Surjective (surfaceChartMap k F) := by
    rw [← surfaceChartMap_unique k F (d.toRingHom.comp (Ideal.Quotient.mk _)) hd]
    exact d.surjective.comp Ideal.Quotient.mk_surjective
  let := chart_noetherian k
  have : IsNoetherianRing D := isNoetherianRing_of_surjective _ _ (surfaceChartMap k F) sur
  obtain ⟨H',p,hp,hpcenter,chart,_,E,_⟩ := completed_double_point_chart_at_center k F q initial nonzero onConic
  have eq : p = z.asIdeal := Ideal.comap_injective_of_surjective _ sur (hpcenter.trans hcenter.symm)
  subst p
  have eqH := (q.exists_unique_formal_chart_transform initial).unique chart transform
  subst H'
  let A := AdicCompletion (R := L) (maximalIdeal L) L
  have : IsNoetherianRing A := isNoetherianRing_of_ringEquiv _ E.symm
  let e := openChartStalk (B := D) (affineBlowUp.chart J x) z
  constructor
  · intro hs
    have := IsRegularLocalRing.of_ringEquiv e
    have : IsRegularLocalRing A := (regular_completion_iff L).mpr this
    exact IsRegularLocalRing.of_ringEquiv E
  · intro hH
    have : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv E.symm
    have := (regular_completion_iff L).mp this
    exact IsRegularLocalRing.of_ringEquiv e.symm

/-- The nonzero cubic coefficient rules out a singularity at the actual point
of the blowup lying over the ambient chart origin. -/
theorem regular_stalk_of_cubic (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation)
    (nonzero : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) (onConic : q.xx = 0)
    (cubic : coeff (Finsupp.single 0 3) F ≠ 0)
    (z : PrimeSpectrum (surfaceChart k F)) (hcenter : z.asIdeal.comap (surfaceChartMap k F) = center k) :
    let π := surfaceProjection k F
    let J := (maximalIdeal (Series k)).map π
    let x : J := ⟨π (X 0), Ideal.mem_map_of_mem π (variable_mem k 0)⟩
    IsRegularLocalRing ((affineBlowUp J).presheaf.stalk (affineBlowUp.chart J x z)) := by
  obtain ⟨H,p,hp,_,chart,h0,_⟩ := completed_double_point_chart_at_center k F q initial nonzero onConic
  exact (regular_stalk_iff_formal_transform k F H q initial nonzero onConic chart z hcenter).mpr
    (regular_formal_transform_of_cubic k chart h0 cubic)

end Resolution.Lipman.FormalPointChart
