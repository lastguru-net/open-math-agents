import research.Resolution.QuadraticHilbertPresentation
import research.Resolution.CompleteLocalParameters
import research.Resolution.NoetherianCompletion
import research.Resolution.FormalDoublePointTangent
import research.Resolution.FormalDoubleLineStepRing
import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.LocalRing.Length

/-! Recover the quadratic equation of a surface double point from the
lengths of infinitesimal neighborhoods in the original local ring. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing MvPowerSeries
universe u

/-- A complete local ring of equal characteristic p with perfect residue
field contains a coefficient field lifting its entire residue field. -/
theorem perfect_residue_section_charP (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (p : ℕ) [Fact p.Prime] [CharP B p]
    [CharP (ResidueField B) p] [PerfectRing (ResidueField B) p] :
    ∃ j : ResidueField B →+* B, ∀ b, residue B (j b) = b := by
  let K := ResidueField B
  have : CharP (B ⧸ maximalIdeal B) p := inferInstanceAs (CharP K p)
  let φ := Perfection.map p (residue B)
  have bij : Function.Bijective φ := (Perfection.quotientMulEquiv p (maximalIdeal B)).bijective
  let E := RingEquiv.ofBijective φ bij
  let l := Perfection.lift p K K (RingHom.id K)
  refine ⟨(Perfection.coeff B p 0).comp (E.symm.toRingHom.comp l),?_⟩
  intro b
  change Perfection.coeff K p 0 (E (E.symm (l b))) = b
  rw [E.apply_symm_apply]
  rfl

/-- The first infinitesimal neighborhood has length one more than the
embedding dimension of the local ring. -/
theorem square_jet_length (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Module.length R (R ⧸ (maximalIdeal R)^2) = ((maximalIdeal R).spanFinrank : ℕ∞) + 1 := by
  let m := maximalIdeal R
  let h : m^2 ≤ m := Ideal.pow_le_self (by decide)
  let g := (Ideal.Quotient.factorₐ R h).toLinearMap
  have sur : Function.Surjective g := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩
  have ex : Function.Exact m.cotangentToQuotientSquare g := by
    apply LinearMap.exact_iff.mpr
    rw [Ideal.range_cotangentToQuotientSquare]
    ext x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Ideal.Quotient.eq_zero_iff_mem).trans Ideal.mk_mem_cotangentIdeal.symm
  have len := Module.length_eq_add_of_exact _ _ m.cotangentToQuotientSquare_injective sur ex
  have residueLen : Module.length R (ResidueField R) = 1 :=
    (Module.length_eq_of_surjective (S := R) (R := ResidueField R) residue_surjective).trans (Module.length_eq_one _ _)
  have cot := (Module.length_eq_of_surjective (M := CotangentSpace R) (R := ResidueField R)
    (S := R) residue_surjective).trans (Module.length_eq_finrank _ _)
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  exact len.trans (congrArg₂ (· + ·) cot residueLen)

/-- Length four of the first-order neighborhood means the maximal ideal
has precisely three minimal generators. -/
private theorem spanFinrank_of_length_four (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (four : Module.length R (R ⧸ (maximalIdeal R)^2) = 4) : (maximalIdeal R).spanFinrank = 3 := by
  rw [square_jet_length] at four
  enat_to_nat
  omega

private theorem length_completed_jet (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (n : ℕ) :
    let B := AdicCompletion (maximalIdeal A) A
    Module.length B (B ⧸ maximalIdeal B^n) = Module.length A (A ⧸ maximalIdeal A^n) := by
  let m := maximalIdeal A
  let B := AdicCompletion m A
  have eq : (m^n).map (algebraMap A B) = maximalIdeal B^n := by
    rw [Ideal.map_pow,AdicCompletion.maximalIdeal_eq_map]
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (m^n)
  have len := e.toLinearEquiv.length_eq
  rw [eq] at len
  change Module.length B (B ⧸ maximalIdeal B^n) = Module.length A (A ⧸ m^n)
  rw [len,IsLocalRing.length_baseChange,← AdicCompletion.maximalIdeal_eq_map]
  change Module.length A (A ⧸ m^n) * Module.length B (ResidueField B) = _
  rw [Module.length_eq_of_surjective (S := B) (R := ResidueField B) (M := ResidueField B) residue_surjective,
    Module.length_eq_one (ResidueField B) (ResidueField B),mul_one]

private theorem length_over_coefficient_field {K B : Type*} [Field K] [CommRing B] [IsLocalRing B] [Algebra K B]
    (sur : Function.Surjective ((residue B).comp (algebraMap K B)))
    (M : Type*) [AddCommGroup M] [Module B M] [Module K M] [IsScalarTower K B M] :
    Module.length K M = Module.length B M := by
  have : IsLocalHom (algebraMap K B) := ⟨fun a h => isUnit_iff_ne_zero.mpr (fun z => by simp [z] at h)⟩
  have rs : Function.Surjective (algebraMap (ResidueField K) (ResidueField B)) := by
    intro y
    obtain ⟨a,rfl⟩ := sur y
    exact ⟨residue K a, IsLocalRing.ResidueField.map_residue _ _⟩
  rw [IsLocalRing.length_restrictScalars K B M,Module.length_eq_of_surjective (M := ResidueField B) rs,
    Module.length_eq_one (ResidueField B) (ResidueField B),mul_one]

/-- A three-generator point with perfect residue field has a presentation
of its completion over that field. Dimensions of its jets are the
corresponding lengths in the algebraic local ring. -/
theorem complete_three_parameter_jets (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectField (ResidueField A)]
    (four : Module.length A (A ⧸ (maximalIdeal A)^2) = 4) :
    let B := AdicCompletion (maximalIdeal A) A
    ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (_ : Algebra K B)
      (f : FormalPointChart.Series K →ₐ[K] B), Function.Surjective f ∧
        ∀ n : ℕ, (Module.finrank K (B ⧸ (maximalIdeal B)^n) : ℕ∞) = Module.length A (A ⧸ (maximalIdeal A)^n) := by
  let B := AdicCompletion (maximalIdeal A) A
  let K := ResidueField B
  have char (R : Type u) [CommRing R] [Nontrivial R] (f : A →+* R) : CharP R p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero])
  have : CharP B p := char B (algebraMap A B)
  have : CharP K p := char K ((residue B).comp (algebraMap A B))
  have : PerfectField K := PerfectField.of_ringEquiv (RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective A))
  obtain ⟨j,hj⟩ := perfect_residue_section_charP B p
  let := j.toAlgebra
  have sur : Function.Surjective ((residue B).comp (algebraMap K B)) := fun b => ⟨b,hj b⟩
  let := isNoetherianRing_adicCompletion (maximalIdeal A)
  have rank := spanFinrank_of_length_four B ((length_completed_jet A 2).trans four)
  obtain ⟨t,card,span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal B).fg_of_isNoetherianRing
  let d : Fin 3 ≃ t := Fintype.equivOfCardEq (by simp [card,rank])
  let x (i : Fin 3) : B := d i
  have range : Set.range x = (t : Set B) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩; exact (d i).property
    · intro hz; exact ⟨d.symm ⟨z,hz⟩,congrArg Subtype.val (d.apply_symm_apply ⟨z,hz⟩)⟩
  obtain ⟨g,onto,coeff,_⟩ := complete_local_parameter_presentation K B x (range ▸ span) sur
  let f : FormalPointChart.Series K →ₐ[K] B := { g with commutes' := coeff }
  refine ⟨K,inferInstance,inferInstance,inferInstance,f,onto,?_⟩
  intro n
  let D := B ⧸ (maximalIdeal B)^n
  have H := (length_over_coefficient_field sur D).trans (length_completed_jet A n)
  have : Module.Finite K (FormalPointChart.Series K ⧸ maximalIdeal (FormalPointChart.Series K)^n) :=
    powerSeriesJets_finite K n
  have hmap : ((maximalIdeal (FormalPointChart.Series K))^n).map f = maximalIdeal B^n := by
    rw [Ideal.map_pow]
    exact congrArg (·^n) (map_maximalIdeal_of_surjective f.toRingHom onto)
  let bound := Ideal.map_le_iff_le_comap.mp hmap.le
  let ψ := Ideal.quotientMapₐ (maximalIdeal B^n) f bound
  have : Module.Finite K D := Module.Finite.of_surjective ψ.toLinearMap (Ideal.quotientMap_surjective (H := bound) onto)
  exact (Module.length_eq_finrank K D).symm.trans H

/-- A single defining equation of order two supplies the nonzero
tangent conic and the completed hypersurface model. -/
theorem formal_conic_of_quadratic_kernel {K B : Type u} [Field K] [CommRing B] [Algebra K B]
    (f : FormalPointChart.Series K →ₐ[K] B) (onto : Function.Surjective f)
    (F : FormalPointChart.Series K) (ord : F.order = 2) (ker : RingHom.ker f = Ideal.span {F}) :
    ∃ q : TernaryConicCoefficients K, Nonempty (B ≃+* FormalPointChart.Surface K F) ∧ truncTotal 3 F = q.equation ∧
      planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by
  let E := (RingHom.quotientKerEquivOfSurjective onto).symm.trans (Ideal.quotEquivOfEq ker)
  let q := FormalPointChart.quadraticPart K F
  have f2 : F ∈ maximalIdeal (FormalPointChart.Series K)^2 := by
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order,ord]; rfl
  have jet := FormalPointChart.truncTotal_eq_quadraticPart K F f2
  refine ⟨q,⟨E⟩,jet,?_⟩
  intro zero
  obtain ⟨xx,xy,xz,yy,yz,zz⟩ := planeConic_coefficients
    (zero.trans (by simp [planeConic] : 0 = planeConic (0 : K) 0 0 0 0 0))
  have high := sub_truncTotal_mem_maximalIdeal_pow F 3
  change truncTotal 3 F = q.equation at jet
  rw [jet] at high
  have h : F ∈ maximalIdeal (FormalPointChart.Series K)^3 := by
    simpa [TernaryConicCoefficients.equation,xx,xy,xz,yy,yz,zz] using high
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order,ord] at h
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) h

/-- At a positive-characteristic point with perfect residue field, the
square length function gives a quadratic formal hypersurface equation. -/
theorem formal_double_point_of_square_lengths (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectField (ResidueField A)]
    (lengths : ∀ n : ℕ, Module.length A (A ⧸ (maximalIdeal A)^n) = (n : ℕ∞)^2) :
    let B := AdicCompletion (maximalIdeal A) A
    ∃ (K : Type u) (_ : Field K) (_ : PerfectField K) (F : FormalPointChart.Series K)
      (q : TernaryConicCoefficients K), Nonempty (B ≃+* FormalPointChart.Surface K F) ∧
      truncTotal 3 F = q.equation ∧ planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0 := by
  obtain ⟨K,_,_,_,f,onto,coeff⟩ := complete_three_parameter_jets A p ((lengths 2).trans (by decide))
  obtain ⟨F,ord,ker⟩ := quadratic_kernel_of_jet_dimensions f onto (fun n => by exact_mod_cast (coeff n).trans (lengths n))
  exact ⟨K,inferInstance,inferInstance,F,formal_conic_of_quadratic_kernel f onto F ord ker⟩

end Resolution.Lipman
