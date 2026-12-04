import research.Resolution.MixedCurveRationalPrime
import research.Resolution.PersistentMixedCurveImprovement

/-! A rational line sequence with prepared order p gives a curve
whose full-order locus on each formal-base blowup chart is either empty
or confined to a single rational closed point. -/
noncomputable section
namespace Resolution.ArtinSchreier
open AlgebraicGeometry MvPowerSeries Resolution.Inseparable Resolution.PointTransform IsLocalRing
universe u
variable {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Series" => TernarySeries k

/-- Blowing up the curve extracted from a rational line sequence leaves
at most one full-order prime per chart. A surviving prime is rational and
requires the initial linear term to have order exactly p-1. -/
theorem rational_mixed_curve_fiber (a : ℕ → k) (M F : ℕ → Series)
    (ord : (prepared p (F 0)).order=p)
    (step : ∀ n, IsRationalLineSuccessor p (a n) (M n) (F n) (M (n+1)) (F (n+1))) :
    let T := other (1:Fin 3)
    let e := branchEquiv T 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) 0)
    ∃ b : Series, X 1 ∣ b ∧
      ∀ (i l : Fin 3), i ≠ l → ({l,i}:Set (Fin 3))={0,2} →
        let R := Polynomial Series
        let a' : R := Polynomial.C (X l)
        let D := affineBlowUpAlgebra (adaptedCurveCenter k i l) a'
        let h := algebraMap R D
        ∃ y : D, h (coverPolynomial p (e (M 0)) (e (F 0)+b^p-e (M 0)*b))=(h a')^p*y ∧
          let bad := {q : PrimeSpectrum D | (maximalIdeal Series).map (h.comp Polynomial.C) ≤ q.asIdeal ∧
            h Polynomial.X ∈ q.asIdeal ∧
            algebraMap D (Localization.AtPrime q.asIdeal) y ∈ maximalIdeal (Localization.AtPrime q.asIdeal)^p}
          bad=∅ ∨ ((M 0).order=(p-1:ℕ) ∧ ∃ ρ : D →+* k, Function.Surjective ρ ∧
            (∀ c : k, ρ (h (Polynomial.C (C c)))=c) ∧ ∀ q ∈ bad, q.asIdeal=RingHom.ker ρ) := by
  intro T e
  by_cases high : p ≤ (M 0).order
  · obtain ⟨b,xb,charts⟩ := rational_mixed_improving_curve_of_linear_order p a M F ord high step
    refine ⟨b,xb,fun i l il pair => ?_⟩
    obtain ⟨y,div,small⟩ := charts i l il pair
    refine ⟨y,div,Or.inl (Set.eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro q hq
    exact small q.asIdeal hq.1 hq.2.1 hq.2.2
  obtain ⟨b,curves⟩ := rational_mixed_curve_center p a M F step
  obtain ⟨xb,linear,constant⟩ := curves 0
  let J := Ideal.span {X (0:Fin 3),X 2} (α := Series)
  have hc : e (F 0)+(b 0)^p-e (M 0)*b 0 ∈ J^p := by
    simpa only [Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,Set.pair_comm (X (2:Fin 3)) (X 0)] using constant
  have hm : e (M 0)∈J^(p-1) := by
    simpa only [Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,Set.pair_comm (X (2:Fin 3)) (X 0)] using linear
  have jo : J ≤ maximalIdeal Series := by
    rw [maximalIdeal_eq_span_range_X]
    apply Ideal.span_mono
    rintro _ (rfl | eq)
    · exact Set.mem_range_self _
    · obtain rfl := Set.mem_singleton_iff.mp eq
      exact Set.mem_range_self _
  have bound := Ideal.pow_right_mono jo (p-1) hm
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at bound
  have intact : (e (M 0)).order=(M 0).order := by
    dsimp only [e]
    rw [branchEquiv_apply,branch_order T 1 (Finset.notMem_erase _ _)]
  rw [intact] at bound
  have eq : (M 0).order=(p-1:ℕ) := by
    refine le_antisymm (le_of_not_gt fun lt => high ?_) bound
    have := ENat.natCast_add_one_le_iff.mpr lt
    rwa [← Nat.cast_one (R := ℕ∞),← Nat.cast_add,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero] at this
  refine ⟨b 0,xb,fun i l il pair => ?_⟩
  have axes : Ideal.span {X l,X i} (α := Series)=J := by
    simpa only [Set.image_insert_eq,Set.image_singleton] using
      congrArg (fun s : Set (Fin 3) => Ideal.span ((X : Fin 3 → Series) '' s)) pair
  obtain ⟨y,ρ,div,surj,fixed,only⟩ := borderline_curve_chart_rational_prime p _ _ i l il
    (intact.trans eq) (axes ▸ hm) (axes ▸ hc)
  exact ⟨y,div,Or.inr ⟨eq,ρ,surj,fixed,fun q hq => only q.asIdeal hq.1 hq.2.1 hq.2.2⟩⟩

end Resolution.ArtinSchreier
