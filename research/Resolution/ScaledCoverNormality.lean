import research.Resolution.ScaledRootBlowup
import research.Resolution.ArtinSchreierRegularFiber
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! A normal monic cover of degree at least two cannot contain a full
exceptional factor in the coefficients. In mixed characteristic-p form
this forbids a common scaling by the powers p−1 and p. -/
noncomputable section
namespace Resolution
open Polynomial
universe u v

/-- In a normal domain, every root of the scaled monic equation is
divisible by the scaling element. -/
theorem dvd_root_of_normal_scaled {R : Type u} [CommRing R] {A : Type v} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] (i : R →+* A) (G : R[X]) (mon : G.Monic) (a : R) (nz : i a ≠ 0)
    (z : A) (eq : (G.scaleRoots a).eval₂ i z = 0) : i a ∣ z := by
  let K := FractionRing A
  let f := algebraMap A K
  have inj := IsFractionRing.injective A K
  have nonzero : f (i a) ≠ 0 := fun h => nz (inj (h.trans (map_zero f).symm))
  let t := f z/f (i a)
  have rel : (f.comp i) a*t=f z := by
    change f (i a)*(f z/f (i a))=_
    rw [mul_comm,div_mul_cancel₀ _ nonzero]
  have law := congrArg f eq
  rw [hom_eval₂,map_zero,← rel,scaleRoots_eval₂_mul] at law
  have untwisted := (mul_eq_zero.mp law).resolve_left (pow_ne_zero _ nonzero)
  have integral : IsIntegral A t := by
    refine ⟨G.map i,mon.map i,?_⟩
    change (G.map i).eval₂ f t=0
    rwa [eval₂_map]
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral integral
  exact ⟨b,inj (by rw [map_mul,hb]; exact rel.symm)⟩

/-- The coefficient of Z in the monic power basis is one. Thus a full
root scaling in a normal cover has to be by a unit of the base ring. -/
theorem isUnit_of_normal_scaled_cover {R : Type u} [CommRing R] [Nontrivial R]
    (G : R[X]) (mon : G.Monic) (deg : 1 < G.natDegree) (a : R) (reg : a ∈ nonZeroDivisors R)
    [IsDomain (AdjoinRoot (G.scaleRoots a))] [IsIntegrallyClosed (AdjoinRoot (G.scaleRoots a))] :
    IsUnit a := by
  let F := G.scaleRoots a
  let i := AdjoinRoot.of F
  have fm : F.Monic := (monic_scaleRoots_iff a).mpr mon
  obtain ⟨b,hb⟩ := dvd_root_of_normal_scaled i G mon a (nonZeroDivisors.ne_zero (monic_regular fm a reg))
    (AdjoinRoot.root F) (AdjoinRoot.eval₂_root F)
  have sm : a • b=i a*b := Algebra.smul_def _ _
  rw [← sm] at hb
  have coeff := congrArg (fun y => (AdjoinRoot.modByMonicHom fm y).coeff 1) hb
  have low : (X : R[X]).degree < F.degree := by
    rw [degree_X,degree_eq_natDegree fm.ne_zero,natDegree_scaleRoots]
    exact_mod_cast deg
  rw [← AdjoinRoot.mk_X,AdjoinRoot.modByMonicHom_mk,(modByMonic_eq_self_iff fm).mpr low,
      coeff_X_one,map_smul,coeff_smul,smul_eq_mul] at coeff
  exact isUnit_iff_dvd_one.mpr ⟨_,coeff⟩

/-- The mixed cover with a common factor in its linear and constant
coefficients is precisely the polynomial obtained by scaling the root. -/
theorem scaleRoots_coverPolynomial {R : Type u} [CommRing R] [Nontrivial R] (p : ℕ) (hp : 1<p)
    (a m c : R) : (ArtinSchreier.coverPolynomial p m c).scaleRoots a =
    ArtinSchreier.coverPolynomial p (a^(p-1)*m) (a^p*c) := by
  have deg : (ArtinSchreier.coverPolynomial p m c).natDegree=p :=
    natDegree_eq_of_degree_eq_some (ArtinSchreier.monic_coverPolynomial p hp m c).2
  ext j
  rw [coeff_scaleRoots,deg]
  simp only [ArtinSchreier.coverPolynomial,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
  split_ifs <;> subst_vars <;> simp_all <;> ring

/-- In a normal mixed cover Z^p−MZ+F with a regular nonunit a, the two
divisibilities a^(p−1)∣M and a^p∣F cannot hold simultaneously. -/
theorem normal_mixed_cover_excludes_scaling {R : Type u} [CommRing R] [Nontrivial R]
    (p : ℕ) (hp : 1<p) (a M F : R) (reg : a ∈ nonZeroDivisors R) (nonunit : ¬ IsUnit a)
    [IsDomain (AdjoinRoot (ArtinSchreier.coverPolynomial p M F))]
    [IsIntegrallyClosed (AdjoinRoot (ArtinSchreier.coverPolynomial p M F))] :
    ¬ (a^(p-1) ∣ M ∧ a^p ∣ F) := by
  rintro ⟨⟨m,rfl⟩,⟨c,rfl⟩⟩
  let G := ArtinSchreier.coverPolynomial p m c
  have same := scaleRoots_coverPolynomial p hp a m c
  have : IsDomain (AdjoinRoot (G.scaleRoots a)) := same.symm ▸ inferInstanceAs (IsDomain (AdjoinRoot _))
  have : IsIntegrallyClosed (AdjoinRoot (G.scaleRoots a)) := same.symm ▸ inferInstanceAs (IsIntegrallyClosed (AdjoinRoot _))
  obtain ⟨mon,deg⟩ := ArtinSchreier.monic_coverPolynomial p hp m c
  exact nonunit (isUnit_of_normal_scaled_cover G mon ((natDegree_eq_of_degree_eq_some deg).symm ▸ hp) a reg)

end Resolution
