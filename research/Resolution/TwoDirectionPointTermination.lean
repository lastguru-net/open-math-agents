import research.Resolution.TwoContactCurveCenter

/-! Termination of fixed-chart point sequences unless the original
two-direction mixed cover already admits a smooth improving curve.
Arbitrary rational directions in the chart and arbitrary formal changes
of ordinate are permitted at every point blowup. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.ContactSurface Matrix
open scoped Matrix
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => MvPowerSeries (Fin 3) k

/-- A coordinate in the linear part of an ideal is represented by an element
with precisely that linear part. -/
theorem contact_with_coordinate_jet (J : Ideal A) (i : Fin 3)
    (direction : MvPolynomial.X i∈J ⊔ (MvPolynomial.idealOfVars (Fin 3) k)^2) :
    ∃ H∈J, ∀ j, linearRow (H:S) j=if i=j then 1 else 0 := by
  let m := MvPolynomial.idealOfVars (Fin 3) k
  obtain ⟨H,member,V,rest,eq⟩ := Submodule.mem_sup.mp direction
  refine ⟨H,member,fun j => ?_⟩
  have v : MvPolynomial.pderiv j V∈m^1 :=
    Ideal.derivative_le_pow (k := k) (J := m^2) (a := 1) le_rfl (Ideal.derivation_apply_mem_derivative (MvPolynomial.pderiv j) rest)
  rw [pow_one] at v
  have vz := Singularity.mem_idealOfVars_iff.mp v
  have row := congrArg (fun f : A => MvPolynomial.constantCoeff (MvPolynomial.pderiv j f)) eq
  simp only [map_add,vz,add_zero] at row
  rw [linearRow,MvPowerSeries.pderiv_coe,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]
  change MvPolynomial.constantCoeff (MvPolynomial.pderiv j H)=_
  rw [row]
  by_cases same : i=j
  · subst j; simp
  · simp [MvPolynomial.pderiv_X_of_ne same,same]

/-- A fixed-chart mixed point transform, allowing both slopes in the
exceptional plane and an arbitrary change of the divided ordinate. -/
def IsThirdChartPointTransform (p : ℕ) (u v : S × S) : Prop :=
  ∃ (a : Fin 3 → k) (t : S),
    MvPowerSeries.subst (pointVariable 2 a) u.1=MvPowerSeries.X 2^(p-1)*v.1 ∧
    MvPowerSeries.subst (pointVariable 2 a) u.2=MvPowerSeries.X 2^p*(v.2+t^p-v.1*t)

/-- An infinite sequence in the third chart is impossible unless the
initial polynomial cover already has an improving smooth curve cut out
by the two original contact equations. -/
theorem two_direction_point_or_curve [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (g F : A)
    (rank : ∀ i : Fin 3, i≠2 → MvPolynomial.X i∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g}) ⊔
      (MvPolynomial.idealOfVars (Fin 3) k)^2) :
    ∃ H K : A, linearRow (H:S) ⨯₃ linearRow (K:S)≠0 ∧
      (Acc (fun v u : S × S => IsThirdChartPointTransform p u v) ((g:S),(F:S)) ∨
        HasTwoContactCurveBlowup p g F H K) := by
  obtain ⟨H,hH,rowH⟩ := contact_with_coordinate_jet _ _ (rank 0 (by decide))
  obtain ⟨K,hK,rowK⟩ := contact_with_coordinate_jet _ _ (rank 1 (by decide))
  have ind : linearRow (H:S) ⨯₃ linearRow (K:S)≠0 := by
    intro eq
    have e := congrFun eq 2
    simp [cross_apply,rowH,rowK] at e
  refine ⟨H,K,ind,or_iff_not_imp_left.mpr fun no => ?_⟩
  obtain ⟨s,start,step⟩ := not_acc_iff_exists_descending_chain.mp no
  choose a t lin con using step
  exact two_contact_curve_of_point_path p g F H K hH hK ind a (fun n => (s n).1) (fun n => (s n).2)
    t (congrArg Prod.fst start) (congrArg Prod.snd start) lin con

/-- Two nonzero diagonal terms of degree p-1 suffice, with arbitrary
higher terms and no restriction on the constant coefficient. -/
theorem diagonal_point_or_improving_curve [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (odd : 3≤p) (g F : A) (c : Fin 3 → k) (non : ∀ i, i≠2 → c i≠0)
    (tail : g-(∑ i, MvPolynomial.C (c i)*MvPolynomial.X i^(p-1))∈(MvPolynomial.idealOfVars (Fin 3) k)^p) :
    ∃ H K : A, linearRow (H:S) ⨯₃ linearRow (K:S)≠0 ∧
      (Acc (fun v u : S × S => IsThirdChartPointTransform p u v) ((g:S),(F:S)) ∨
        HasTwoContactCurveBlowup p g F H K) := by
  apply two_direction_point_or_curve p g F
  intro i ne
  exact diagonal_contact_direction p (p-1) (by omega) (by omega) g c i (non i ne)
    (by rwa [Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero])

end Resolution.ArtinSchreier
