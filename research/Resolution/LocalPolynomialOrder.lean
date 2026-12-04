import research.Resolution.ArtinSchreierRegularFiber
import research.Resolution.HypersurfaceRegularity
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.IsPrimary

/-! The order of a polynomial in the ambient local ring at a rational
point over a local base, computed from all its Taylor coefficients. -/

noncomputable section
namespace Resolution.LocalPolynomialOrder

open Polynomial IsLocalRing
universe u
variable {R : Type u} [CommRing R]

/-- The point over the closed fiber with coordinate the residue of a. -/
def center (I : Ideal R) (a : R) : Ideal R[X] := I.comap (evalRingHom a)

instance (I : Ideal R) [I.IsMaximal] (a : R) : (center I a).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ (fun x => ⟨C x, eval_C⟩)

theorem mem_center_zero_pow (I : Ideal R) (f : R[X]) (n : ℕ) :
    f ∈ center I 0 ^ n ↔ ∀ i, f.coeff i ∈ I ^ (n-i) := by
  let J := center I 0
  have base (g : R[X]) (hg : g ∈ J) (i : ℕ) : g.coeff i ∈ I^(1-i) := by
    cases i with
    | zero => simpa [J,center,coeff_zero_eq_eval_zero] using hg
    | succ i => simp
  constructor
  · intro hf
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [pow_succ] at hf
      induction hf using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        intro k
        rw [coeff_mul]
        apply Ideal.sum_mem
        rintro ⟨i,j⟩ hij
        have e : i+j=k := by simpa using hij
        apply Ideal.pow_le_pow_right (show n+1-k ≤ (n-i)+(1-j) by omega)
        rw [pow_add]
        exact Ideal.mul_mem_mul (ih x hx i) (base y hy j)
      | add x y hx hy ix iy =>
        intro i
        rw [coeff_add]
        exact Ideal.add_mem _ (ix i) (iy i)
  · intro hc
    have included : I.map C ≤ J := Ideal.map_le_iff_le_comap.mpr fun x hx => by
      change (C x).eval 0 ∈ I
      simpa using hx
    have xJ : (X : R[X]) ∈ J := by change X.eval 0 ∈ I; simp
    rw [f.as_sum_support_C_mul_X_pow]
    apply Ideal.sum_mem
    intro i _
    apply Ideal.pow_le_pow_right (show n ≤ (n-i)+i by omega)
    rw [pow_add]
    apply Ideal.mul_mem_mul _ (Ideal.pow_mem_pow xJ i)
    apply pow_le_pow_left' included (n-i)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem C (hc i)

theorem mem_center_pow_iff_taylor (I : Ideal R) (a : R) (f : R[X]) (n : ℕ) :
    f ∈ center I a ^ n ↔ ∀ i, (taylor a f).coeff i ∈ I ^ (n-i) := by
  let e := (taylorEquiv a).toRingEquiv
  have cmp : (center I 0).comap e.toRingHom = center I a := by
    ext g
    change (taylor a g).eval 0 ∈ I ↔ g.eval a ∈ I
    rw [taylor_eval,zero_add]
  have mapped : (center I a).map e.toRingHom = center I 0 := by
    rw [← cmp,Ideal.map_comap_of_surjective e.toRingHom e.surjective]
  rw [← mem_center_zero_pow,← mapped,← Ideal.map_pow]
  change f ∈ _ ↔ f ∈ (Ideal.map e.toRingHom (center I a ^ n)).comap e.toRingHom
  rw [Ideal.comap_map_of_bijective e.toRingHom e.bijective]

/-- Localization at a maximal ideal preserves the order of every
element with respect to that ideal. -/
theorem mem_local_pow_iff (Q : Ideal R) [Q.IsMaximal] (f : R) (n : ℕ) :
    algebraMap R (Localization.AtPrime Q) f ∈ maximalIdeal (Localization.AtPrime Q)^n ↔
      f ∈ Q^n := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q),← Ideal.map_pow]
  refine ⟨fun h => ?_,Ideal.mem_map_of_mem _⟩
  by_cases zero : n = 0
  · simp [zero]
  have rad : (Q^n).radical = Q := (Ideal.radical_pow Q zero).trans
    (show Q.IsPrime from inferInstance).radical
  have primary := Ideal.isPrimary_iff.mp (Ideal.isPrimary_of_isMaximal_radical
    (rad.symm ▸ (show Q.IsMaximal from inferInstance)))
  obtain ⟨s,hs,prod⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl
    (Localization.AtPrime Q) (Q^n) f).mp h
  exact (primary.2 (mul_comm s f ▸ prod)).resolve_right (rad.symm ▸ hs)

/-- This criterion also applies at non-closed scheme points after
localizing the base at the prime beneath them. -/
theorem order_iff_taylor [IsLocalRing R] (a : R) (f : R[X]) (n : ℕ) :
    let Q := center (maximalIdeal R) a
    algebraMap R[X] (Localization.AtPrime Q) f ∈ maximalIdeal (Localization.AtPrime Q)^n ↔
      ∀ i, (taylor a f).coeff i ∈ maximalIdeal R ^ (n-i) :=
  (mem_local_pow_iff _ f n).trans (mem_center_pow_iff_taylor _ a f n)

theorem center_eq_of_residue_power [IsLocalRing R] (Q : Ideal R[X]) [Q.IsPrime]
    (under : Q.comap C = maximalIdeal R) (a : R) (f : R[X]) (hf : f ∈ Q) (n : ℕ)
    (power : f.map (residue R) = (X - C (residue R a)) ^ n) :
    Q = center (maximalIdeal R) a := by
  let t : R[X] := X - C a
  have rem : (f-t^n).map (residue R) = 0 := by simp [t,power]
  have inc : (maximalIdeal R).map C ≤ Q := Ideal.map_le_iff_le_comap.mpr under.ge
  have diff : f-t^n ∈ Q := by
    apply inc
    rw [Ideal.mem_map_C_iff]
    intro i
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change residue R ((f-t^n).coeff i) = 0
    exact (coeff_map _ _).symm.trans ((congrArg (fun g => coeff g i) rem).trans (coeff_zero _))
  have tQ : t ∈ Q := (show Q.IsPrime from inferInstance).mem_of_pow_mem n
    (by simpa using Q.sub_mem hf diff)
  ext g
  change g ∈ Q ↔ g.eval a ∈ maximalIdeal R
  have d : g-C (g.eval a) ∈ Q := Q.mem_of_dvd X_sub_C_dvd_sub_C_eval tQ
  have e : g ∈ Q ↔ C (g.eval a) ∈ Q :=
    ⟨fun hg => by simpa using Q.sub_mem hg d,fun hc => by simpa using Q.add_mem d hc⟩
  rw [e,← under]
  rfl

open Resolution.ArtinSchreier

/-- The exact order criterion for the degree-p equation at the lift a of
a residue coordinate. It includes the upper bound p. -/
theorem cover_order_iff [IsLocalRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (M F a : R) (n : ℕ) :
    let Q := center (maximalIdeal R) a
    algebraMap R[X] (Localization.AtPrime Q) (coverPolynomial p M F) ∈
      maximalIdeal (Localization.AtPrime Q)^n ↔
      n ≤ p ∧ M ∈ maximalIdeal R^(n-1) ∧ a^p-M*a+F ∈ maximalIdeal R^n := by
  refine (order_iff_taylor a _ n).trans ?_
  let c := a^p-M*a+F
  have hp := (Fact.out : p.Prime).one_lt
  have shift : taylor a (coverPolynomial p M F) = coverPolynomial p M c := by
    simp only [coverPolynomial,map_add,map_sub,taylor_X_pow,taylor_mul,taylor_C,taylor_X,
      add_pow_char,← map_pow,c,map_add,map_sub,map_mul]
    ring
  rw [shift]
  have high : (coverPolynomial p M c).coeff p = 1 := by
    simp [coverPolynomial,coeff_X,coeff_C,coeff_C_mul,(show 1 ≠ p by omega),(show p ≠ 0 by omega)]
  have lin : (coverPolynomial p M c).coeff 1 = -M := by
    simp [coverPolynomial,coeff_X_pow,(show 1 ≠ p by omega)]
  have const : (coverPolynomial p M c).coeff 0 = c := by
    simp [coverPolynomial,coeff_X_pow,(show 0 ≠ p by omega)]
  constructor
  · intro coeffs
    have mon := coeffs p
    rw [high] at mon
    refine ⟨?_,by simpa [lin] using coeffs 1,by simpa [const] using coeffs 0⟩
    by_contra! big
    exact (maximalIdeal R).one_notMem (Ideal.pow_le_self (by omega : n-p ≠ 0) mon)
  · rintro ⟨le,hm,hc⟩ i
    by_cases h0 : i = 0
    · simpa [h0,const] using hc
    by_cases h1 : i = 1
    · simpa [h1,lin] using hm
    by_cases he : i = p
    · simp [he,Nat.sub_eq_zero_of_le le]
    simp [coverPolynomial,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C,h0,Ne.symm h1,he]

private theorem local_cover_singular_iff [IsRegularLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (M F a : R) (P : Ideal (AdjoinRoot (coverPolynomial p M F))) [P.IsPrime]
    (above : P.comap (AdjoinRoot.mk _) = center (maximalIdeal R) a) :
    ¬ IsRegularLocalRing (Localization.AtPrime P) ↔
      M ∈ maximalIdeal R ∧ a^p-M*a+F ∈ maximalIdeal R^2 := by
  classical
  let h := coverPolynomial p M F
  let Q := P.comap (AdjoinRoot.mk h)
  let L := Localization.AtPrime Q
  let j := algebraMap R[X] L
  have eq : Q = center (maximalIdeal R) a := above
  have under : Q.comap C = maximalIdeal R := by
    rw [eq]
    ext x
    change (C x).eval a ∈ maximalIdeal R ↔ x ∈ maximalIdeal R
    rw [eval_C]
  have := Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal R Q under
  have dom := Singularity.Algebra.isDomain_of_isRegularLocalRing R
  have hm : j h ∈ maximalIdeal L := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q L]
    apply Ideal.mem_map_of_mem
    change AdjoinRoot.mk h h ∈ P
    rw [AdjoinRoot.mk_self]
    exact P.zero_mem
  have hp := (Fact.out : p.Prime).one_lt
  have nz : j h ≠ 0 := (map_ne_zero_iff _ (IsLocalization.injective L
    Q.primeCompl_le_nonZeroDivisors)).mpr (monic_coverPolynomial p hp M F).1.ne_zero
  have pr : @Ideal.IsPrime (R[X] ⧸ Ideal.span {h}) _ P := inferInstanceAs P.IsPrime
  let e : (L ⧸ Ideal.span {j h}) ≃+* Localization.AtPrime P :=
    @Lipman.hypersurfaceLocalEquiv R[X] _ h P pr
  have reg : IsRegularLocalRing (Localization.AtPrime P) ↔ j h ∉ maximalIdeal L^2 := by
    refine Iff.trans ?_ (Singularity.Algebra.isRegularLocalRing_quotient_iff L hm nz).2
    exact ⟨fun r => @IsRegularLocalRing.of_ringEquiv _ _ r _ _ e.symm,
      fun r => @IsRegularLocalRing.of_ringEquiv _ _ r _ _ e⟩
  rw [reg,not_not]
  change algebraMap R[X] (Localization.AtPrime Q) h ∈
    maximalIdeal (Localization.AtPrime Q)^2 ↔ _
  have : Q.IsMaximal := eq ▸ inferInstance
  rw [mem_local_pow_iff,eq]
  have h2 := (mem_local_pow_iff (center (maximalIdeal R) a) h 2).symm.trans
    (cover_order_iff p M F a 2)
  simpa [show 2 ≤ p by omega] using h2

/-- A singular closed point is detected exactly by the two coefficients
of its translated equation. The lift a and the ambient prime are part
of the conclusion, including when the residue field is imperfect. -/
theorem singular_iff_translated_coefficients [IsRegularLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (M F : R) (P : Ideal (AdjoinRoot (coverPolynomial p M F))) [P.IsMaximal] :
    ¬ IsRegularLocalRing (Localization.AtPrime P) ↔
      ∃ a : R, P.comap (AdjoinRoot.mk _) = center (maximalIdeal R) a ∧
        M ∈ maximalIdeal R ∧ a^p-M*a+F ∈ maximalIdeal R^2 := by
  constructor
  · intro singular
    obtain ⟨_,b,power,_⟩ := singular_closed_fiber_is_rational p M F P singular
    obtain ⟨a,ha⟩ := residue_surjective b
    let h := coverPolynomial p M F
    have : Module.Finite R (AdjoinRoot h) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux'
      (monic_coverPolynomial p (Fact.out : p.Prime).one_lt M F).1)
    let Q := P.comap (AdjoinRoot.mk h)
    have under : Q.comap C = maximalIdeal R := eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) P)
    have hf : h ∈ Q := by change AdjoinRoot.mk h h ∈ P; rw [AdjoinRoot.mk_self]; exact P.zero_mem
    have eq := center_eq_of_residue_power Q under a h hf p (by simpa [ha,h] using power)
    exact ⟨a,eq,(local_cover_singular_iff p M F a P eq).mp singular⟩
  · rintro ⟨a,eq,coeffs⟩
    exact (local_cover_singular_iff p M F a P eq).mpr coeffs

end Resolution.LocalPolynomialOrder
