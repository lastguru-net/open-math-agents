import research.Resolution.PersistentCurveGraph
import Mathlib.RingTheory.Derivation.MapCoeffs

/-! Exceptional equimultiple primes of a borderline mixed cover.
The order condition is imposed in the polynomial ambient local ring,
with no prescribed ordinate, residue extension, or center ideal. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries IsLocalRing
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation:max "Base" i:arg => MvPowerSeries {l : σ // l≠i} k

omit [Fintype σ] [DecidableEq σ] in
private theorem polynomial_linear_contacts (Q : Ideal (Polynomial S)) [Q.IsPrime] (g : S) (w : List σ)
    (bounds : ∃ s ∉ Q, s*Polynomial.C g ∈ Q^(1+w.length)) : Polynomial.C (iteratedPartial w g)∈Q := by
  induction w generalizing g with
  | nil =>
    obtain ⟨s,out,mem⟩ := bounds
    exact (Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› (by simpa using mem : s*Polynomial.C g∈Q)).resolve_left out
  | cons i w ih =>
    let D : Derivation k (Polynomial S) (Polynomial S) :=
      PolynomialModule.equivPolynomialSelf.compDer (pderiv k i).mapCoeffs
    have act : D (Polynomial.C g)=Polynomial.C (pderiv k i g) := by
      change PolynomialModule.equivPolynomialSelf ((pderiv k i).mapCoeffs (Polynomial.C g))=_
      rw [Derivation.mapCoeffs_C,PolynomialModule.equivPolynomialSelf_apply_eq,PolynomialModule.equivPolynomial_single,
        Polynomial.monomial_zero_left]
    have lower := derivation_with_denominator D Q (1+w.length) (Polynomial.C g) (by simpa [Nat.add_assoc] using bounds)
    exact ih _ (act ▸ lower)

omit [Fintype σ] [DecidableEq σ] in
theorem mixed_cover_contact_at_prime (p : ℕ) [CharP k p] (M F : S) (Q : Ideal (Polynomial S)) [Q.IsPrime]
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p M F) ∈ (maximalIdeal (Localization.AtPrime Q))^p)
    (w : List σ) (size : w.length+2 ≤ p) : iteratedPartial w M ∈ Q.comap Polynomial.C := by
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have mem := Ideal.pow_le_pow_right (by omega : (1+w.length)+1 ≤ p) high
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q,← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl] at mem
  have lin := derivation_with_denominator Polynomial.derivative' Q (1+w.length) (coverPolynomial p M F) mem
  change ∃ s ∉ Q, s*(coverPolynomial p M F).derivative∈Q^(1+w.length) at lin
  obtain ⟨s,hs,eq⟩ := lin
  rw [derivative_coverPolynomial] at eq
  apply polynomial_linear_contacts Q M w
  refine ⟨s,hs,?_⟩
  convert (Q^(1+w.length)).neg_mem eq using 1
  ring

/-- The order-p condition on the transformed cover forces a single graph
as the base of every height-two exceptional curve candidate. -/
theorem persistent_mixed_cover_prime_graph (p : ℕ) [Fact p.Prime] [CharP k p] (i j : σ) (ij : i≠j)
    (a : Base i) (M g F : S) (ord : M.order=(p-1:ℕ))
    (div : sectionPull i j a M=X j^(p-1)*g) (same : g.order=(p-1:ℕ)) :
    ∃ b : Base i, constantCoeff b=0 ∧ ∀ (Q : Ideal (Polynomial S)) [Q.IsPrime],
      (Q.comap Polynomial.C).height≤2 → Polynomial.C (X j)∈Q →
      algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g F) ∈ (maximalIdeal (Localization.AtPrime Q))^p →
      Q.comap Polynomial.C=Ideal.span {X j,X i+transverseBase i b} := by
  let H := iteratedPartial (List.replicate ((p-1)-1) i) g
  have hp := (Fact.out : p.Prime).one_lt
  have pure := section_transform_transverse_coefficient i j ij a (p-1) M g ord div same
  obtain ⟨z,nz⟩ := transverse_partial_smooth p i (p-1) (by omega) (by omega) g same pure
  obtain ⟨b,zero,assoc⟩ := smooth_equation_is_section i H z nz
  refine ⟨b,zero,fun Q _ ht exc high => graph_ideal_eq_of_height_le i j ij b zero _ ht exc ?_⟩
  apply ((Q.comap Polynomial.C).mem_iff_of_associated assoc).mp
  exact mixed_cover_contact_at_prime p g F Q high _ (by simp; omega)

/-- On the locus where the linear coefficient vanishes, a mixed cover is
purely inseparable and therefore has at most one prime over each base prime. -/
theorem mixed_cover_prime_ext {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (M F : A) (Q R : Ideal (Polynomial A)) [Q.IsPrime] [R.IsPrime]
    (qM : Polynomial.C M∈Q) (qF : coverPolynomial p M F∈Q)
    (rM : Polynomial.C M∈R) (rF : coverPolynomial p M F∈R)
    (same : Q.comap Polynomial.C=R.comap Polynomial.C) : Q=R := by
  let I := Ideal.span {Polynomial.C M,coverPolynomial p M F}
  let π := Ideal.Quotient.mk I
  have within (P : Ideal (Polynomial A)) (lin : Polynomial.C M∈P) (eq : coverPolynomial p M F∈P) : I≤P := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|h)
    · exact lin
    · obtain rfl := Set.mem_singleton_iff.mp h; exact eq
  have lz : π (Polynomial.C M)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have az : π (coverPolynomial p M F)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have xp : π (Polynomial.X : Polynomial A)^p=π (Polynomial.C (-F)) := by
    simp only [coverPolynomial,map_add,map_sub,map_mul,map_pow,lz,zero_mul,sub_zero] at az
    rw [map_neg,map_neg]; exact eq_neg_of_add_eq_zero_left az
  have coeff (f : Polynomial A) : ∃ c : A, π (f^p)=π (Polynomial.C c) := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨c,hc⟩ := hf
      obtain ⟨d,hd⟩ := hg
      exact ⟨c+d,by rw [add_pow_char,map_add,hc,hd,map_add,map_add]⟩
    | monomial n c =>
      refine ⟨c^p*(-F)^n,?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial,mul_pow,← pow_mul,pow_mul',
        map_mul,map_pow,show π ((Polynomial.X ^ p)^n)=_ from map_pow π _ n,map_pow π Polynomial.X p]
      simp only [map_mul,map_pow,xp]
  ext f
  obtain ⟨c,hc⟩ := coeff f
  have diff : f^p-Polynomial.C c ∈ I := Ideal.Quotient.eq.mp hc
  have test (P : Ideal (Polynomial A)) [pr : P.IsPrime] (inside : I≤P) :
      f∈P ↔ c∈P.comap Polynomial.C := by
    change f∈P ↔ Polynomial.C c∈P
    have d := inside diff
    constructor
    · intro h
      have pow := Ideal.pow_mem_of_mem P h p (Fact.out : p.Prime).pos
      simpa using P.sub_mem pow d
    · intro h
      exact pr.mem_of_pow_mem p (by simpa using P.add_mem d h)
  rw [test Q (within Q qM qF),test R (within R rM rF),same]

/-- At most one ambient order-p prime in a persistent section chart can
lie over an exceptional base prime of height at most two. -/
theorem persistent_mixed_cover_exceptional_unique (p : ℕ) [Fact p.Prime] [CharP k p] (i j : σ) (ij : i≠j)
    (a : Base i) (M g F : S) (ord : M.order=(p-1:ℕ))
    (div : sectionPull i j a M=X j^(p-1)*g) (same : g.order=(p-1:ℕ))
    (Q R : Ideal (Polynomial S)) [Q.IsPrime] [R.IsPrime]
    (hq : (Q.comap Polynomial.C).height≤2) (hr : (R.comap Polynomial.C).height≤2)
    (eq : Polynomial.C (X j)∈Q) (er : Polynomial.C (X j)∈R)
    (oq : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g F) ∈ (maximalIdeal (Localization.AtPrime Q))^p)
    (orr : algebraMap _ (Localization.AtPrime R) (coverPolynomial p g F) ∈ (maximalIdeal (Localization.AtPrime R))^p) :
    Q=R := by
  obtain ⟨b,_,all⟩ := persistent_mixed_cover_prime_graph p i j ij a M g F ord div same
  have hp := (Fact.out : p.Prime).one_lt
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have hit (P : Ideal (Polynomial S)) [P.IsPrime]
      (mem : algebraMap _ (Localization.AtPrime P) (coverPolynomial p g F) ∈ (maximalIdeal (Localization.AtPrime P))^p) :
      Polynomial.C g∈P ∧ coverPolynomial p g F∈P := by
    refine ⟨mixed_cover_contact_at_prime p g F P mem [] (by simp; omega),?_⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mp (Ideal.pow_le_self (by omega : p≠0) mem)
  have q := hit Q oq
  have r := hit R orr
  exact mixed_cover_prime_ext p g F Q R q.1 q.2 r.1 r.2 ((all Q hq eq oq).trans (all R hr er orr).symm)

end Resolution.ArtinSchreier
