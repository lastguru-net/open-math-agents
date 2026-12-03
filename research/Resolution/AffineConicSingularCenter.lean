import research.Resolution.CartierRegularPoints

/-! On an affine conic chart of an effective Cartier divisor, all singular
points of the ambient scheme coincide when the conic is not a double line. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial Scheme.IdealSheafData
universe u

/-- Localizing a hypersurface ring at a prime agrees with taking the hypersurface
quotient of the corresponding local ring of the ambient affine scheme. -/
private noncomputable def hypersurfaceLocalEquiv {A : Type u} [CommRing A] (f : A)
    (p : Ideal (A ⧸ Ideal.span {f})) [p.IsPrime] :
    let P := p.comap (Ideal.Quotient.mk (Ideal.span {f}))
    (Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) f}) ≃+*
      Localization.AtPrime p := by
  let I := Ideal.span {f}
  let q := Ideal.Quotient.mk I
  let P := p.comap q
  let L := Localization.AtPrime P
  let T := Localization.AtPrime p
  let M := P.primeCompl
  have hm : M.map q = p.primeCompl := Ideal.map_primeCompl_comap_of_surjective q Ideal.Quotient.mk_surjective p
  let inst : IsLocalization (M.map q) T := (congrArg (fun N => IsLocalization N T) hm).mpr
    (inferInstanceAs (IsLocalization p.primeCompl T))
  let F : L →+* T := IsLocalization.map T q M.le_comap_map
  have onto : Function.Surjective F :=
    IsLocalization.map_surjective_of_surjective M L T Ideal.Quotient.mk_surjective
  have ker : RingHom.ker F = Ideal.span {algebraMap A L f} := by
    change RingHom.ker (IsLocalization.map T q M.le_comap_map : L →+* T) = _
    rw [IsLocalization.ker_map (M := M) (T := M.map q) T q rfl, Ideal.mk_ker]
    simp [I, Ideal.map_span]
  exact (Ideal.quotEquivOfEq ker.symm).trans (RingHom.quotientKerEquivOfSurjective onto)

/-- The stalk on an open affine chart is the localization at its corresponding prime. -/
private noncomputable def openChartStalk {B : Type u} [CommRing B] {D : Scheme.{u}}
    (j : Spec (.of B) ⟶ D) [IsOpenImmersion j] (z : PrimeSpectrum B) :
    D.presheaf.stalk (j z) ≃+* Localization.AtPrime z.asIdeal := by
  have : IsIso (j.stalkMap z) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := j)).mp ‹IsOpenImmersion j›).2 z
  exact ((asIso (j.stalkMap z)) ≪≫ Spec.stalkIso (.of B) z).commRingCatIsoToRingEquiv

variable {k : Type u} [Field k] [PerfectField k] {a b c d e f : k}
variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- At every singular ambient point in an affine Cartier conic chart, the corresponding plane
prime is the ideal of a rational point determined by the conic. -/
theorem affine_conic_singular_center
    (nd : ¬ ∃ j g h i : k, planeConic a b c d e f = C j * (C g + C h * MvPolynomial.X 0 + C i * MvPolynomial.X 1)^2)
    (J : X.IdealSheafData) (inv : J.IsInvertible)
    (j : Spec (.of (MvPolynomial (Fin 2) k ⧸ Ideal.span {planeConic a b c d e f})) ⟶ J.subscheme)
    [IsOpenImmersion j] (z : PrimeSpectrum (MvPolynomial (Fin 2) k ⧸ Ideal.span {planeConic a b c d e f}))
    (singular : ¬ IsRegularLocalRing (X.presheaf.stalk (J.subschemeι (j z)))) :
    let P := z.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {planeConic a b c d e f}))
    conicSingularIdeal a b c d e f = P ∧ ∃ pt : Fin 2 → k, P = RingHom.ker (eval pt) := by
  let Q := planeConic a b c d e f
  let I := Ideal.span {Q}
  let P := z.asIdeal.comap (Ideal.Quotient.mk I)
  have onConic : Q ∈ P := by
    change Ideal.Quotient.mk I Q ∈ z.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Q)]
    exact z.asIdeal.zero_mem
  let e := openChartStalk (B := MvPolynomial (Fin 2) k ⧸ I) j z
  exact singular_center_on_cartier_conic nd J inv (j z) P onConic
    (e.trans (hypersurfaceLocalEquiv Q z.asIdeal).symm) singular

/-- Two points in the same nondouble conic chart with singular ambient stalks coincide. -/
theorem affine_conic_at_most_one_singular_point
    (nd : ¬ ∃ j g h i : k, planeConic a b c d e f = C j * (C g + C h * MvPolynomial.X 0 + C i * MvPolynomial.X 1)^2)
    (J : X.IdealSheafData) (inv : J.IsInvertible)
    (j : Spec (.of (MvPolynomial (Fin 2) k ⧸ Ideal.span {planeConic a b c d e f})) ⟶ J.subscheme)
    [IsOpenImmersion j] (z w : PrimeSpectrum (MvPolynomial (Fin 2) k ⧸ Ideal.span {planeConic a b c d e f}))
    (hz : ¬ IsRegularLocalRing (X.presheaf.stalk (J.subschemeι (j z))))
    (hw : ¬ IsRegularLocalRing (X.presheaf.stalk (J.subschemeι (j w)))) : z = w := by
  apply PrimeSpectrum.ext
  apply Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
  exact (affine_conic_singular_center nd J inv j z hz).1.symm.trans
    (affine_conic_singular_center nd J inv j w hw).1

end Resolution.Lipman
