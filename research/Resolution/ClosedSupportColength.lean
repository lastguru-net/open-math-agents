import research.Resolution.ResidualFiber

/-! Local finite colength for a sheaf of ideals supported at closed points. -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
universe u

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The support of an affine ideal sheaf is the zero locus of its ideal. -/
theorem specIdealSheaf_support {A : Type u} [CommRing A] (I : Ideal A) :
    ((specIdealSheaf I).support : Set (Spec (.of A))) = PrimeSpectrum.zeroLocus (I : Set A) := by
  rw [specIdealSheaf,coe_support_ofIdealTop,Spec_zeroLocus,← Ideal.coe_comap]
  rw [Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _)]

/-- When every point of the support is closed, no prime smaller than the
maximal ideal of a local ring can contain the stalk ideal there. Thus it
contains a power of the maximal ideal. -/
theorem maximalIdeal_pow_le_of_closed_support (I : X.IdealSheafData)
    (closed : ∀ y ∈ I.support, IsClosed ({y} : Set X)) (x : X) :
    ∃ n : ℕ, maximalIdeal (X.presheaf.stalk x)^n ≤ I.stalkIdeal x := by
  let A := X.presheaf.stalk x
  let f := X.fromSpecStalk x
  let M := I.stalkIdeal x
  let m := maximalIdeal A
  have : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
  have rad : m ≤ M.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro Q ⟨le,prime⟩
    let q : Spec A := ⟨Q,prime⟩
    have supp : q ∈ (specIdealSheaf M).support := (specIdealSheaf_support M).ge le
    have inS : f q ∈ I.support := by
      rwa [← comap_fromSpecStalk_eq_specIdealSheaf I x,support_comap] at supp
    have fp : f q ⤳ x := Scheme.range_fromSpecStalk.le (Set.mem_range_self q)
    have fx : f q = x := (show x = f q from fp.mem_closed (closed (f q) inS) (Set.mem_singleton _)).symm
    have eq : q = closedPoint A := f.isEmbedding.injective (fx.trans Scheme.fromSpecStalk_closedPoint.symm)
    exact (congrArg PrimeSpectrum.asIdeal eq).ge
  exact Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian m)

/-- The local length is finite at a supported point of such an ideal. -/
theorem stalkColength_ne_top_of_closed_support (I : X.IdealSheafData)
    (closed : ∀ y ∈ I.support, IsClosed ({y} : Set X)) (x : X)
    (small : I.stalkIdeal x ≤ maximalIdeal (X.presheaf.stalk x)) : stalkColength I x ≠ ⊤ := by
  obtain ⟨n,hn⟩ := maximalIdeal_pow_le_of_closed_support I closed x
  exact Module.length_ne_top_iff.mpr (finite_colength_of_maximalIdeal_pow_le hn small)

end Resolution.Lipman
