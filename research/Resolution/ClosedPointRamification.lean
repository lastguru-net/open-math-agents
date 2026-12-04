import research.Resolution.ExceptionalRamificationMonomial

/-! The ramification boundary at all closed points of the exceptional
line, with arbitrary choices of completed coefficient coordinates. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp IsLocalRing
variable {k k' : Type*} [Field k] [Field k']

open Classical in
/-- The order of the line coordinate T at the point defined by P. -/
def exceptionalAxisOrder (P : Polynomial k) : ℕ := if P ∣ Polynomial.X then 1 else 0

/-- Under any choice of formal parameter, the image of T is a unit
off the axis and a parameter times a unit on the axis. -/
theorem point_line_parameter [PerfectField k] (P : Polynomial k) (irr : Irreducible P) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    ∀ c : PowerSeries k' ≃+* S,
      let ψ := c.symm.toRingHom.comp ((algebraMap R S).comp (algebraMap (Polynomial k) R))
      ∃ u : PowerSeries k', IsUnit u ∧ ψ Polynomial.X=PowerSeries.X^(exceptionalAxisOrder P)*u := by
  classical
  intro I R S c ψ
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  by_cases onAxis : P ∣ Polynomial.X
  · obtain ⟨_,e,_,param⟩ := exceptional_point_parameter P irr
    let θ := e.trans c.symm
    have mapped : (maximalIdeal (PowerSeries I.ResidueField)).map θ.toRingHom=maximalIdeal (PowerSeries k') :=
      map_maximalIdeal_of_surjective θ.toRingHom θ.surjective
    rw [PowerSeries.maximalIdeal_eq_span_X,PowerSeries.maximalIdeal_eq_span_X,Ideal.map_span,Set.image_singleton] at mapped
    have par : θ PowerSeries.X=ψ P := congrArg c.symm param
    have assoc : Associated (PowerSeries.X : PowerSeries k') (ψ P) := by
      rw [← par]; exact (Ideal.span_singleton_eq_span_singleton.mp mapped).symm
    have same := Associated.map ψ (associated_of_dvd_dvd onAxis (irr.dvd_symm Polynomial.irreducible_X onAxis))
    obtain ⟨u,eu⟩ := assoc.trans same
    exact ⟨u,u.isUnit,by simpa [exceptionalAxisOrder,onAxis] using eu.symm⟩
  · have loc : IsUnit ((algebraMap (Polynomial k) R) Polynomial.X) := by
      apply (IsLocalization.AtPrime.isUnit_to_map_iff R I _).mpr
      change Polynomial.X ∉ Ideal.span {P}
      rwa [Ideal.mem_span_singleton]
    exact ⟨ψ Polynomial.X,(loc.map (algebraMap R S)).map c.symm.toRingHom,by simp [exceptionalAxisOrder,onAxis]⟩

/-- The boundary of the mixed equation on this point chart. -/
def exceptionalBoundary (b : Fin 3 →₀ ℕ) (r : ℕ) :=
  spaceIndex (b 0) (b.degree-1) (r*b 2)

/-- The support and nonzero corner of the original ramification monomial
determine those of the new one, for every closed point and every choice
of completed coordinates. -/
theorem closed_point_ramification [PerfectField k] (q : ℕ) (M : MvPowerSeries (Fin 3) k) (b : Fin 3 →₀ ℕ)
    (bound : ∀ a, coeff a M ≠ 0 → q • b ≤ a) (vertex : coeff (q • b) M ≠ 0) (ord : (q:ℕ∞) ≤ M.order)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables M=X 1^q*g)
    (P : Polynomial k) (irr : Irreducible P) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    ∀ (c : PowerSeries k' ≃+* S) (M' : MvPowerSeries (Fin 3) k'),
      pointSeriesEquiv c M'=map (algebraMap R S) (map (algebraMap (Polynomial k) R) g) →
      let b' := exceptionalBoundary b (exceptionalAxisOrder P)
      (∀ a, coeff a M' ≠ 0 → q • b' ≤ a) ∧ coeff (q • b') M' ≠ 0 := by
  intro I R S c M' eq b'
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let ψ := c.symm.toRingHom.comp ((algebraMap R S).comp (algebraMap (Polynomial k) R))
  obtain ⟨u,unit,var⟩ := point_line_parameter P irr c
  have fit : q ≤ (q • b).degree := Nat.cast_le.mp (ord.trans (order_le vertex))
  have raw : collectThirdVariable M'=map ψ g := by
    apply MvPowerSeries.ext
    intro a
    have entry := congrArg (coeff a) eq
    change c (coeff a (collectThirdVariable M')) = _ at entry
    rw [coeff_map,coeff_map] at entry
    rw [coeff_map]
    exact c.injective (entry.trans (c.apply_symm_apply _).symm)
  have changeCorner := specialized_ramification_corner q M (q • b) bound vertex fit g pull ψ
    (exceptionalAxisOrder P) u unit var M' raw
  have sm : (q • b).degree=q*b.degree := by rw [map_nsmul]; rfl
  have idx : spaceIndex ((q • b) 0) ((q • b).degree-q) (exceptionalAxisOrder P*(q • b) 2)=q • b' := by
    ext j
    fin_cases j
    · rfl
    · change (q • b).degree-q=q*(b.degree-1)
      rw [sm,Nat.mul_sub,Nat.mul_one]
    · change exceptionalAxisOrder P*(q*b 2)=q*(exceptionalAxisOrder P*b 2)
      ring
  simpa only [idx] using changeCorner

end Resolution.ArtinSchreier
