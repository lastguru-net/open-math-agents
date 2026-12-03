import research.Resolution.CompleteResidueField
import research.Resolution.FormalDoublePointTangent
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.Perfect

/-! Formal coordinates for the completion of a regular local ring over a
field with finite separable residue extension, and the induced completed
hypersurface equation. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing MvPowerSeries
universe u v
section Coordinates
variable (k : Type u) [Field k] (R : Type v) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [baseAlg : Algebra k R] [resFinite : FiniteDimensional k (ResidueField R)] [resSep : Algebra.IsSeparable k (ResidueField R)]

/-- Complete the algebraic local ring in a given system of parameters. The
constant terms belong to its own residue field and the variables map to the
chosen parameters. -/
theorem completed_local_coordinates {n : ℕ} (x : Fin n → R)
    (gen : Ideal.span (Set.range x) = maximalIdeal R) (dim : ringKrullDim R = n) :
    let B := AdicCompletion (maximalIdeal R) R
    ∃ e : MvPowerSeries (Fin n) (ResidueField R) ≃+* B,
      (∀ a : k, e (C (algebraMap k (ResidueField R) a)) = algebraMap k B a) ∧
      (∀ b, residue B (e (C b)) = ResidueField.map (algebraMap R B) b) ∧
      ∀ i, e (X i) = algebraMap R B (x i) := by
  let B := AdicCompletion (maximalIdeal R) R
  let h := IsScalarTower.toAlgHom k R B
  let : IsLocalHom h := ⟨fun a hu => isUnit_of_map_unit (algebraMap R B) a hu⟩
  let ρ := ResidueField.mapAlgHom h
  have bij : Function.Bijective ρ := AdicCompletion.residueField_map_bijective R
  let E := AlgEquiv.ofBijective ρ bij
  let : FiniteDimensional k (ResidueField B) := Module.Finite.of_surjective ρ.toLinearMap bij.2
  let : Algebra.IsSeparable k (ResidueField B) := (AlgEquiv.Algebra.isSeparable_iff E).mp inferInstance
  obtain ⟨j,hj⟩ := finite_separable_residue_section k B
  let coeff := j.comp ρ
  let := coeff.toRingHom.toAlgebra
  have sur : Function.Surjective ((residue B).comp (algebraMap (ResidueField R) B)) := by
    intro b
    obtain ⟨a,rfl⟩ := bij.2 b
    exact ⟨a,hj (ρ a)⟩
  let y (i : Fin n) := algebraMap R B (x i)
  have genB : Ideal.span (Set.range y) = maximalIdeal B := by
    calc
      _ = (Ideal.span (Set.range x)).map (algebraMap R B) := by rw [Ideal.map_span,← Set.range_comp]; rfl
      _ = (maximalIdeal R).map (algebraMap R B) := congrArg (Ideal.map (algebraMap R B)) gen
      _ = _ := AdicCompletion.maximalIdeal_eq_map.symm
  obtain ⟨f,onto,_,_⟩ := complete_local_parameter_presentation (ResidueField R) B y genB sur
  let : IsNoetherianRing B := isNoetherianRing_of_surjective _ _ f onto
  have dimB := (FormalPointChart.ringKrullDim_adicCompletion R).trans dim
  obtain ⟨e,coef,vars⟩ := complete_local_parameter_equiv (ResidueField R) B y genB sur dimB
  exact ⟨e,fun a => (coef _).trans (coeff.commutes a),
    fun b => (congrArg (residue B) (coef b)).trans (hj (ρ b)),vars⟩

include k baseAlg resFinite resSep in
/-- The completed local ring of a hypersurface in a three-dimensional regular
local ring is a quotient of three-variable formal power series over the
residue field. The multiplicity-two condition on the algebraic equation
persists in its formal series. -/
theorem completed_double_hypersurface (x : Fin 3 → R)
    (gen : Ideal.span (Set.range x) = maximalIdeal R) (dim : ringKrullDim R = 3)
    {f : R} (f2 : f ∈ maximalIdeal R^2) (f3 : f ∉ maximalIdeal R^3)
    [IsLocalRing (R ⧸ Ideal.span {f})] :
    let A := R ⧸ Ideal.span {f}
    let K := ResidueField R
    ∃ F : FormalPointChart.Series K,
      F ∈ maximalIdeal (FormalPointChart.Series K)^2 ∧ F ∉ maximalIdeal (FormalPointChart.Series K)^3 ∧
      Nonempty (AdicCompletion (maximalIdeal A) A ≃+* (FormalPointChart.Series K ⧸ Ideal.span {F})) := by
  let B := AdicCompletion (maximalIdeal R) R
  let I := maximalIdeal R
  let J := Ideal.span {f}
  obtain ⟨e,_,_,_⟩ := completed_local_coordinates k R x gen dim
  let F := e.symm (algebraMap R B f)
  have order (n : ℕ) : F ∈ maximalIdeal (FormalPointChart.Series (ResidueField R))^n ↔ f ∈ I^n := by
    have equiv : (maximalIdeal (FormalPointChart.Series (ResidueField R))^n).map e.toRingHom = maximalIdeal B^n := by
      rw [Ideal.map_pow]
      exact congrArg (· ^ n) (map_ringEquiv_maximalIdeal e)
    have transport (y : B) : e.symm y ∈ maximalIdeal (FormalPointChart.Series (ResidueField R))^n ↔
        y ∈ maximalIdeal B^n := by
      rw [← equiv,Ideal.mem_map_iff_of_surjective e.toRingHom (show Function.Surjective e.toRingHom from e.surjective)]
      exact ⟨fun hy => ⟨e.symm y,hy,e.apply_symm_apply y⟩,
        fun ⟨v,hv,eq⟩ => (e.symm_apply_eq.mpr eq.symm) ▸ hv⟩
    change e.symm (algebraMap R B f) ∈ _ ↔ _
    rw [transport,AdicCompletion.maximalIdeal_eq_map,← Ideal.map_pow]
    change f ∈ ((I^n).map (algebraMap R B)).comap (algebraMap R B) ↔ _
    let : Module.FaithfullyFlat R B := Module.FaithfullyFlat.of_flat_of_isLocalHom
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat]
  refine ⟨F,(order 2).mpr f2,fun hf => f3 ((order 3).mp hf),?_⟩
  have q : Ideal.span {F} = (J.map (algebraMap R B)).map e.symm.toRingHom := by
    rw [Ideal.map_map,Ideal.map_span,Set.image_singleton]
    rfl
  have M := adicCompletionQuotientRingEquiv I J
  have m : I.map (Ideal.Quotient.mk J) = maximalIdeal (R ⧸ J) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← m]
  exact ⟨M.symm.trans (Ideal.quotientEquiv _ _ e.symm q)⟩

end Coordinates

section Regular
variable (k : Type u) [Field k] (R : Type v) [CommRing R] [IsRegularLocalRing R]
    [baseAlg : Algebra k R] [resFinite : FiniteDimensional k (ResidueField R)]
    [resSep : Algebra.IsSeparable k (ResidueField R)]

include k baseAlg resFinite resSep in
/-- The nonzero tangent conic needed for the formal blowup theorems is
obtained directly from the order-two equation in the algebraic local ring. -/
theorem algebraic_double_point_formal_tangent (dim : ringKrullDim R = 3)
    {f : R} (f2 : f ∈ maximalIdeal R^2) (f3 : f ∉ maximalIdeal R^3)
    [IsLocalRing (R ⧸ Ideal.span {f})] :
    let A := R ⧸ Ideal.span {f}
    let K := ResidueField R
    ∃ (F : FormalPointChart.Series K) (q : TernaryConicCoefficients K),
      truncTotal 3 F = q.equation ∧ planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 ∧
      Nonempty (AdicCompletion (maximalIdeal A) A ≃+* (FormalPointChart.Series K ⧸ Ideal.span {F})) := by
  classical
  obtain ⟨t,card,span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal R).fg_of_isNoetherianRing
  have rank : (maximalIdeal R).spanFinrank = 3 := by
    exact_mod_cast (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans dim
  let d : Fin 3 ≃ t := Fintype.equivOfCardEq (by simp [card,rank])
  let x (i : Fin 3) : R := d i
  have range : Set.range x = (t : Set R) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (d i).property
    · intro hz
      exact ⟨d.symm ⟨z,hz⟩,congrArg Subtype.val (d.apply_symm_apply ⟨z,hz⟩)⟩
  have gen : Ideal.span (Set.range x) = maximalIdeal R := range ▸ span
  obtain ⟨F,quad,notCube,e⟩ := completed_double_hypersurface k R x gen dim f2 f3
  let K := ResidueField R
  let q := FormalPointChart.quadraticPart K F
  have tangent : truncTotal 3 F = q.equation := FormalPointChart.truncTotal_eq_quadraticPart K F quad
  refine ⟨F,q,tangent,?_,e⟩
  intro zero
  have all := planeConic_coefficients (zero.trans (by simp [planeConic] : 0 = planeConic (0 : K) 0 0 0 0 0))
  obtain ⟨xx,xy,xz,yy,yz,zz⟩ := all
  have err := sub_truncTotal_mem_maximalIdeal_pow F 3
  rw [tangent] at err
  exact notCube (by simpa [TernaryConicCoefficients.equation,xx,xy,xz,yy,yz,zz] using err)

end Regular

/-- At a closed point of a finite-type algebra over a perfect field, the
residue field hypotheses of the formal tangent presentation hold automatically. -/
theorem closed_affine_double_point_formal_tangent (k : Type u) [Field k] [PerfectField k]
    (T : Type v) [CommRing T] [Algebra k T] [Algebra.FiniteType k T] (p : Ideal T) [p.IsMaximal]
    [IsRegularLocalRing (Localization.AtPrime p)] (dim : ringKrullDim (Localization.AtPrime p) = 3)
    {f : Localization.AtPrime p} (f2 : f ∈ maximalIdeal (Localization.AtPrime p)^2)
    (f3 : f ∉ maximalIdeal (Localization.AtPrime p)^3)
    [IsLocalRing (Localization.AtPrime p ⧸ Ideal.span {f})] :
    let A := Localization.AtPrime p ⧸ Ideal.span {f}
    ∃ (F : FormalPointChart.Series p.ResidueField) (q : TernaryConicCoefficients p.ResidueField),
      truncTotal 3 F = q.equation ∧ planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 ∧
      Nonempty (AdicCompletion (maximalIdeal A) A ≃+* (FormalPointChart.Series p.ResidueField ⧸ Ideal.span {F})) := by
  let : Algebra.FiniteType k p.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k T p.ResidueField) p.algebraMap_residueField_surjective
  let : FiniteDimensional k p.ResidueField := finite_of_finite_type_of_isJacobsonRing k p.ResidueField
  exact algebraic_double_point_formal_tangent k (Localization.AtPrime p) dim f2 f3

end Resolution.Lipman
