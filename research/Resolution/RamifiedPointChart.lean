import research.Resolution.RamifiedCartierResolution
import research.Resolution.NondivisiblePointOrder

/-! A regular model off the tangent hypersurface for each completed
weighted point chart, obtained by a single further blowup of the cover. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry CategoryTheory PureCover IsLocalRing MvPowerSeries PointTransform
universe u
variable {k : Type u} [Field k]

/-- An Eisenstein-type cover by the root of a regular parameter has a
regular local total space, even with inseparable residue characteristic. -/
theorem regular_local_ramification {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (n : ℕ) (hn : 1 < n) (c : R) (inside : c ∈ maximalIdeal R) (first : c ∉ maximalIdeal R^2) :
    IsRegularLocalRing (AdjoinRoot (pureForm n (-c))) := by
  let F := pureForm n (-c)
  let A := AdjoinRoot F
  let i := AdjoinRoot.of F
  let w := AdjoinRoot.root F
  let J := Ideal.span {w}
  let q := Ideal.Quotient.mk J
  have : IsDomain R := Singularity.Algebra.isDomain_of_isRegularLocalRing R
  have cr : c ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero (fun z => first (z ▸ Ideal.zero_mem _))
  have : Module.Finite R A := (ArtinSchreier.monic_coverPolynomial n hn 0 _).1.finite_adjoinRoot
  have : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  have reg : IsRegularLocalRing (R ⧸ Ideal.span {c}) := (Singularity.Algebra.quotient_span_singleton inside first).1
  obtain ⟨e⟩ := pure_zero_fiber n (by omega) c
  have : IsRegularLocalRing (A ⧸ J) := IsRegularLocalRing.of_ringEquiv e.symm
  have rel : w^n=i c := pure_root_pow n c
  have wr : w ∈ nonZeroDivisors A := by
    have h : w^n ∈ nonZeroDivisors A := rel ▸ pure_regular n hn c _ cr
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [ht,pow_succ] at h
    exact (mul_mem_nonZeroDivisors.mp h).2
  have atMax (P : Ideal A) [P.IsMaximal] : w ∈ P := by
    have under : P.comap i = maximalIdeal R := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) P)
    exact (inferInstance : P.IsPrime).mem_of_pow_mem n (rel ▸ (show c ∈ P.comap i from under ▸ inside))
  let M := (maximalIdeal (A ⧸ J)).comap q
  have mm : M.IsMaximal := Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective
  have : IsLocalRing A := IsLocalRing.of_unique_max_ideal ⟨M,mm,fun P hp => by
    let : P.IsMaximal := hp
    have le : J ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr (atMax P)
    have mq : (P.map q).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by simpa [q] using le)
    change P = (maximalIdeal (A ⧸ J)).comap q
    rw [← eq_maximalIdeal mq]
    exact (Ideal.comap_map_mk le).symm⟩
  exact Lipman.regular_local_of_cartier_quotient (atMax (maximalIdeal A)) wr

/-- At any direction off the tangent hypersurface, the weighted point
transform of Zᵖ+h has a finite, injective one-blowup regular local model.
The explicit isomorphism identifies the whole blowup with that model. -/
theorem regular_off_tangent_blowup {d : ℕ} (p : ℕ) [Fact p.Prime] {m q r : ℕ}
    (split : m=q*p+r) (pos : 0 < r) (rem : r < p) (j : Fin d) (a : Fin d → k)
    (h : MvPowerSeries (Fin d) k) (ord : h.order=m)
    (off : MvPolynomial.eval (direction j a) (initialPolynomial h) ≠ 0) :
    let R := MvPowerSeries (Fin d) k
    ∃ g : R, subst (pointVariable j a) h = X j^(q*p)*g ∧
      ∃ (c : R) (I : Ideal (AdjoinRoot (pureForm p g))) (ι : AdjoinRoot (pureForm p g) →+* AdjoinRoot (pureForm p c))
        (E : Spec (.of (AdjoinRoot (pureForm p c))) ≅ affineBlowUp I),
        IsRegularLocalRing (AdjoinRoot (pureForm p c)) ∧ ι.Finite ∧ Function.Injective ι ∧
        CategoryStruct.comp E.hom (affineBlowUp.π I) = Spec.map (CommRingCat.ofHom ι) := by
  let R := MvPowerSeries (Fin d) k
  have hp := (Fact.out : p.Prime)
  have cop : r.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos rem)).symm
  obtain ⟨i,s,_,bez⟩ := coprime_ramification_exponents hp.one_lt cop
  obtain ⟨v,div⟩ := exists_point_transform j a h m ord.ge
  have hom := homogeneous_shear j a _ (initialPolynomial_homogeneous h ord)
  have nz := homogeneous_axis_coeff_ne_zero _ hom j ((shear_eval_axis _ j a).symm ▸ off)
  have val := point_tangent_initial_slice j a h v ord div (Finsupp.single j m) (Finsupp.degree_single ..)
  have cv : constantCoeff v ≠ 0 := by
    rw [← val] at nz
    simpa only [Finsupp.erase_single,coeff_zero_eq_constantCoeff_apply] using nz
  have uv : IsUnit (-v) := (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr cv)).neg
  let u := uv.unit
  have sign : (u:R) = -v := uv.unit_spec
  let g := -(X j^r*(u:R))
  have pull : subst (pointVariable j a) h = X j^(q*p)*g := by
    rw [div,split,pow_add,mul_assoc]
    simp [g,sign]
  have xr : (X j : R) ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero (by
    intro z
    have bad := congrArg (coeff (Finsupp.single j 1)) z
    simp [coeff_X] at bad)
  let : IsRegularLocalRing R := Lipman.FormalPointChart.isRegularLocalRing_mvPowerSeries k d
  have xm : (X j : R) ∈ maximalIdeal R := by rw [mem_maximalIdeal]; simp [isUnit_iff_constantCoeff]
  have small : (X j : R) ∉ maximalIdeal R^2 := by
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order]
    intro high
    have z := coeff_of_lt_order (f := (X j : R)) (d := Finsupp.single j 1)
      (lt_of_lt_of_le (by rw [Finsupp.degree_single]; norm_num) high)
    simp [coeff_X] at z
  let c := X j*(u:R)^i
  have member : c ∈ maximalIdeal R := (maximalIdeal R).mul_mem_right _ xm
  have first : c ∉ maximalIdeal R^2 := fun yes => small (((maximalIdeal R)^2).mul_unit_mem_iff_mem (u.isUnit.pow i) |>.mp yes)
  have good := regular_local_ramification p hp.one_lt c member first
  obtain ⟨ι,E,_,_,fin,inj,eq⟩ := coprime_ramified_blowup p r i s hp.one_lt bez (X j : R) u xr
  exact ⟨g,pull,-c,_,ι,E,good,fin,inj,eq⟩

end Resolution.Inseparable
