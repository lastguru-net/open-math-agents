import research.Resolution.VarietyDimension
import research.Resolution.ProductHypersurfaceRegularity
import research.Resolution.Cases.Singularity.Algebra.Regular
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Polynomial.Quotient

/-! Regularity of monic covers on simple fibers and at primes where a
derivative is invertible. Applied to Z^p − MZ + F, a singular point
over a regular local base forces the residue polynomial to be a pth
power. The residue field of the base need not be perfect. -/

noncomputable section
namespace Resolution.ArtinSchreier
open Polynomial IsLocalRing
universe u v

/-- If a finite extension of a regular local ring has a field for its
closed fiber, then the extension is itself regular local. -/
theorem regular_local_of_field_fiber (R : Type u) (B : Type v) [CommRing R] [IsRegularLocalRing R]
    [CommRing B] [Algebra R B] [Module.Finite R B] (inj : Function.Injective (algebraMap R B))
    (fiber : IsField (B ⧸ (maximalIdeal R).map (algebraMap R B))) : IsRegularLocalRing B := by
  let f := algebraMap R B
  let J := (maximalIdeal R).map f
  have jm : J.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mpr fiber
  have : IsLocalRing B := IsLocalRing.of_unique_max_ideal ⟨J,jm,fun Q hQ => by
    have under := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) Q
    exact (jm.eq_of_le hQ.ne_top (Ideal.map_le_iff_le_comap.mpr (eq_maximalIdeal under).symm.le)).symm⟩
  let : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← eq_maximalIdeal jm,IsLocalRing.ringKrullDim_eq_of_isIntegral_of_injective f
    (Algebra.IsIntegral.isIntegral (R := R)) inj,← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)]
  exact_mod_cast Ideal.spanFinrank_map_le_of_fg f (IsNoetherian.noetherian (maximalIdeal R))

/-- At a prime of a hypersurface in a regular ambient ring, any
derivation whose value on the equation survives certifies regularity. -/
theorem regular_of_derivation {S A : Type u} [CommRing S] [CommRing A] [Algebra S A]
    (D : Derivation S A A) (h : A)
    (P : Ideal (A ⧸ Ideal.span {h})) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (P.comap (Ideal.Quotient.mk _)))]
    (nz : Ideal.Quotient.mk _ (D h) ∉ P) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let q := Ideal.Quotient.mk (Ideal.span {h})
  let Q := P.comap q
  let L := Localization.AtPrime Q
  let j := algebraMap A L
  have hQ : h ∈ Q := by
    change q h ∈ P
    rw [show q h = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact P.zero_mem
  have hm : j h ∈ maximalIdeal L := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q L]
    exact Ideal.mem_map_of_mem _ hQ
  have no : j h ∉ maximalIdeal L ^ 2 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q L,← Ideal.map_pow]
    intro mem
    obtain ⟨s,hs,col⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl L (Q^2) h).mp mem
    have maps (b : A) (hb : b ∈ Q^2) : D b ∈ Q := by
      rw [pow_two] at hb
      induction hb using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        rw [D.leibniz,smul_eq_mul,smul_eq_mul]
        exact Q.add_mem (Q.mul_mem_right _ hx) (Q.mul_mem_right _ hy)
      | add x y hx hy ihx ihy => rw [map_add]; exact Q.add_mem ihx ihy
    have both := maps _ col
    rw [D.leibniz,smul_eq_mul,smul_eq_mul] at both
    have outside : D h ∉ Q := nz
    have prod := (Q.add_mem_iff_left (Q.mul_mem_right _ hQ)).mp both
    exact outside ((Ideal.IsPrime.mem_or_mem inferInstance prod).resolve_left hs)
  have := (Singularity.Algebra.quotient_span_singleton hm no).1
  exact IsRegularLocalRing.of_ringEquiv (Lipman.hypersurfaceLocalEquiv h P)

def coverPolynomial {R : Type u} [CommRing R] (p : ℕ) (M F : R) : Polynomial R :=
  X^p - C M*X + C F

theorem monic_coverPolynomial {R : Type u} [CommRing R] [Nontrivial R] (p : ℕ) (hp : 1 < p) (M F : R) :
    (coverPolynomial p M F).Monic ∧ (coverPolynomial p M F).degree = p := by
  have d : (C (-M)*X + C F).degree < (p : WithBot ℕ) := by
    apply (degree_add_le _ _).trans_lt
    apply max_lt
    · exact (degree_C_mul_X_le _).trans_lt (by exact_mod_cast hp)
    · exact (degree_C_le).trans_lt (by exact_mod_cast (show 0 < p by omega))
  have eq : coverPolynomial p M F = X^p + (C (-M)*X + C F) := by simp [coverPolynomial]; ring
  rw [eq]
  have lt := d.trans_eq (degree_X_pow (R := R) p).symm
  exact ⟨(monic_X_pow p).add_of_left lt,(degree_add_eq_left_of_degree_lt lt).trans (degree_X_pow _)⟩

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

omit [Fact p.Prime] in
theorem derivative_coverPolynomial (M F : R) : (coverPolynomial p M F).derivative = -C M := by
  simp [coverPolynomial,derivative_X_pow ]

/-- Inverting M gives a standard étale algebra over the original base. -/
theorem etale_away_linear [Nontrivial R] (M F : R) :
    Algebra.IsStandardEtale R (Localization.Away (AdjoinRoot.mk (coverPolynomial p M F) (C M))) := by
  let h := coverPolynomial p M F
  let P : StandardEtalePair R := ⟨h,(monic_coverPolynomial p (Fact.out : p.Prime).one_lt M F).1,
    C M,-1,0,1,by simp [h,derivative_coverPolynomial]⟩
  exact Algebra.IsStandardEtale.of_equiv P.equivAwayAdjoinRoot

omit [Fact p.Prime] in
/-- At every point above M ≠ 0 the hypersurface over a regular ring is regular. -/
theorem regular_off_linear [IsRegularRing R] (M F : R) (P : Ideal (AdjoinRoot (coverPolynomial p M F)))
    [P.IsPrime] (away : AdjoinRoot.of _ M ∉ P) : IsRegularLocalRing (Localization.AtPrime P) := by
  have pr : @Ideal.IsPrime (Polynomial R ⧸ Ideal.span {coverPolynomial p M F}) _ P := ‹P.IsPrime›
  apply @regular_of_derivation R (Polynomial R) _ _ _ Polynomial.derivative' (coverPolynomial p M F) P pr inferInstance
  change AdjoinRoot.mk _ (coverPolynomial p M F).derivative ∉ P
  rwa [derivative_coverPolynomial,map_neg,Ideal.neg_mem_iff,AdjoinRoot.mk_C]

omit [CharP R p] in
/-- If the linear coefficient vanishes in the residue field but the
constant term has no pth root, the possibly inseparable closed fiber
is a field, and the total space is regular local. -/
theorem regular_local_of_no_residue_root [IsRegularLocalRing R] (M F : R)
    (vanish : M ∈ maximalIdeal R)
    (no : ∀ b : ResidueField R, b^p ≠ -(residue R F)) : IsRegularLocalRing (AdjoinRoot (coverPolynomial p M F)) := by
  let h := coverPolynomial p M F
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨mon,deg⟩ := monic_coverPolynomial p hp M F
  have dom : IsDomain R := Singularity.Algebra.isDomain_of_isRegularLocalRing R
  have inj : Function.Injective (AdjoinRoot.of h) := AdjoinRoot.of.injective_of_degree_ne_zero
    (by rw [show h.degree = p from deg]; norm_cast; omega)
  have : Module.Finite R (AdjoinRoot h) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux' mon)
  apply regular_local_of_field_fiber R _ inj
  let π := residue R
  have v : π M = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr vanish
  have eq : h.map π = (X^p - C (-(residue R F)) : Polynomial (ResidueField R)) := by
    rw [map_neg, sub_neg_eq_add]
    simp [h, coverPolynomial, v, π]
  have irr : Irreducible (h.map π) := eq ▸ X_pow_sub_C_irreducible_of_prime (Fact.out : p.Prime) no
  have field : IsField (Polynomial (ResidueField R) ⧸ Ideal.span {h.map π}) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
      (PrincipalIdealRing.isMaximal_of_irreducible irr)
  exact (AdjoinRoot.quotEquivQuotMap h (maximalIdeal R)).toMulEquiv.isField field

/-- A singular closed point forces a unique rational point on the closed
fiber of the cover, even over an imperfect residue field. -/
theorem singular_closed_fiber_is_rational [IsRegularLocalRing R] (M F : R)
    (P : Ideal (AdjoinRoot (coverPolynomial p M F))) [P.IsMaximal]
    (singular : ¬ IsRegularLocalRing (Localization.AtPrime P)) :
    M ∈ maximalIdeal R ∧ ∃ b : ResidueField R,
      (coverPolynomial p M F).map (residue R) = (X - C b)^p ∧
      ∀ (Q : Ideal (Polynomial (ResidueField R))) [Q.IsPrime],
        (coverPolynomial p M F).map (residue R) ∈ Q →
        Q = Ideal.span {X - C b} ∧
          Nonempty ((Polynomial (ResidueField R) ⧸ Q) ≃ₐ[ResidueField R] ResidueField R) := by
  classical
  let h := coverPolynomial p M F
  let B := AdjoinRoot h
  have vanish : M ∈ maximalIdeal R := by
    by_contra away
    let : Module.Finite R B := Module.Finite.of_basis (AdjoinRoot.powerBasisAux'
      (monic_coverPolynomial p (Fact.out : p.Prime).one_lt M F).1)
    let Q := P.comap (AdjoinRoot.mk h)
    have under : Q.comap C = maximalIdeal R := eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) P)
    have reg := Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal R Q under
    apply singular
    have pr : @Ideal.IsPrime (Polynomial R ⧸ Ideal.span {h}) _ P := inferInstanceAs P.IsPrime
    apply @regular_of_derivation R (Polynomial R) _ _ _ Polynomial.derivative' h P pr reg
    change AdjoinRoot.mk h h.derivative ∉ P
    rw [show h.derivative = -C M from derivative_coverPolynomial p M F, map_neg,
      Ideal.neg_mem_iff, AdjoinRoot.mk_C]
    exact P.notMem_of_isUnit ((notMem_maximalIdeal.mp away).map (AdjoinRoot.of h))
  obtain ⟨b,hb⟩ : ∃ b : ResidueField R, b^p = -(residue R F) := by
    by_contra! no
    let : IsRegularLocalRing B := regular_local_of_no_residue_root p M F vanish no
    have units : P.primeCompl ≤ IsUnit.submonoid B := by
      intro x hx
      apply notMem_maximalIdeal.mp
      rwa [← eq_maximalIdeal (show P.IsMaximal from inferInstance)]
    exact singular (IsRegularLocalRing.of_ringEquiv
      (IsLocalization.atUnits B P.primeCompl (S := Localization.AtPrime P) units).toRingEquiv)
  have v : residue R M = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr vanish
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast (residue R) p, CharP.cast_eq_zero, map_zero])
  have eq : h.map (residue R) = (X - C b)^p := by
    rw [sub_pow_char,← map_pow,hb,map_neg,sub_neg_eq_add]
    simp [h,coverPolynomial,v]
  refine ⟨vanish,b,eq,?_⟩
  intro Q hQ mem
  rw [eq] at mem
  have maximal := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C b)
  have e : Q = Ideal.span {X - C b} := (maximal.eq_of_le hQ.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr (hQ.mem_of_pow_mem p mem))).symm
  exact ⟨e, e ▸ ⟨quotientSpanXSubCAlgEquiv b⟩⟩

end Resolution.ArtinSchreier
