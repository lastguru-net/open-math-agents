import research.Resolution.ExtendAffineOpenBlowup
import research.Resolution.OddDoubleCoverBlowup
import research.Resolution.DoubleCoverQuadraticForm

/-! Proper smooth birational resolutions for the odd-axis threefold double
covers, over any perfect field. The nonzero coefficient case uses a chain
of point blowups, and the cylinder uses one blowup along a line. -/

noncomputable section
namespace Resolution.OddDoubleCover
open AlgebraicGeometry CategoryTheory
universe u
variable {k : Type u} [Field k] [PerfectField k]

private theorem regular_with_open {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [IsRegular U]
    (reg : ∀ x : X, x ∉ Set.range j → IsRegularLocalRing (X.presheaf.stalk x)) : IsRegular X := by
  constructor
  intro x
  by_cases h : x ∈ Set.range j
  · obtain ⟨y,rfl⟩ := h
    have : IsRegularLocalRing (U.presheaf.stalk y) := IsRegular.isRegularAt y
    exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.symm
  · exact reg x h

private theorem regular_outside_comp {U V X : Scheme.{u}} (i : U ⟶ V) (j : V ⟶ X) [IsOpenImmersion j]
    (hU : ∀ v : V, v ∉ Set.range i → IsRegularLocalRing (V.presheaf.stalk v))
    (hV : ∀ x : X, x ∉ Set.range j → IsRegularLocalRing (X.presheaf.stalk x)) :
    ∀ x : X, x ∉ Set.range (i ≫ j) → IsRegularLocalRing (X.presheaf.stalk x) := by
  intro x h
  by_cases mem : x ∈ Set.range j
  · obtain ⟨v,rfl⟩ := mem
    have := hU v (by rintro ⟨u,rfl⟩; exact h ⟨u,rfl⟩)
    exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap v)).commRingCatIsoToRingEquiv.symm
  · exact hV x mem

private theorem resolve_open (c : k) (nz : c ≠ 0) (n : ℕ) {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType s]
    (i : Spec (.of (Ring c (2*n+1))) ⟶ X) [IsOpenImmersion i]
    (reg : ∀ x : X, x ∉ Set.range i → IsRegularLocalRing (X.presheaf.stalk x)) : Scheme.HasResolution s := by
  induction n generalizing X with
  | zero =>
    have := regular_linear c nz
    have : IsRegular (Spec (.of (Ring c (2*0+1)))) := ⟨fun y =>
      IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (.of (Ring c 1)) y).commRingCatIsoToRingEquiv.symm⟩
    have : IsRegular X := regular_with_open i reg
    have := (Scheme.smooth_iff_isRegular s).mpr this
    exact Scheme.hasResolution_of_smooth s
  | succ n ih =>
    let J := center c (2*(n+1)+1) Set.univ
    have : J.IsMaximal := vertex_maximal c _
    let v : Spec (.of (Ring c (2*(n+1)+1))) := ⟨J,inferInstance⟩
    have cl : IsClosed ({v} : Set (Spec (.of (Ring c (2*(n+1)+1))))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal v).mpr inferInstance
    have := LocallyOfFiniteType.jacobsonSpace s
    have closed : IsClosed (i '' PrimeSpectrum.zeroLocus (J : Set _)) := by
      rw [PrimeSpectrum.zeroLocus_eq_singleton]
      change IsClosed (i '' ({v} : Set (Spec (.of (Ring c (2*(n+1)+1))))))
      rw [Set.image_singleton]
      apply isClosed_singleton_of_isLocallyClosed_singleton
      rw [← Set.image_singleton]
      exact cl.isLocallyClosed.image i.isOpenEmbedding.isInducing i.isOpenEmbedding.isOpen_range.isLocallyClosed
    let := LocallyOfFiniteType.isLocallyNoetherian s
    obtain ⟨Y,p,integ,prop,bir,j,openJ,away⟩ := extend_affine_open_blowup i J closed
      (center_complement c _ Set.univ (Set.mem_univ _)) reg
    obtain ⟨a,openA,out⟩ := point_step c (2*n+1)
    apply hasResolution_after_proper_birational s p bir
    exact ih (p ≫ s) (a ≫ j) (regular_outside_comp a j out away)

/-- The affine hypersurface Z²+XY+cW^(2n+3) admits a resolution in the exact
upstream sense. The conclusion includes integrality, properness, smoothness,
and a birational map over the original hypersurface. -/
theorem hasResolution (c : k) (n : ℕ) :
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap k (Ring c (2*n+3))))) := by
  let A := Ring c (2*n+3)
  let X := Spec (.of A)
  let s := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : IsDomain A := model_domain c (2*n+1)
  have : LocallyOfFiniteType s := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have reg (x : X) (outside : x ∉ Set.range (𝟙 X)) : IsRegularLocalRing (X.presheaf.stalk x) :=
    False.elim (outside ⟨x,rfl⟩)
  by_cases nz : c ≠ 0
  · exact resolve_open c nz (n+1) s (𝟙 X) reg
  · have z : c = 0 := not_not.mp nz
    subst c
    let J := center (0 : k) (2*n+3) plane
    have closed : IsClosed ((𝟙 X) '' PrimeSpectrum.zeroLocus (J : Set A)) := by
      change IsClosed (id '' PrimeSpectrum.zeroLocus (J : Set A))
      rw [Set.image_id_eq]
      exact PrimeSpectrum.isClosed_zeroLocus _
    let := LocallyOfFiniteType.isLocallyNoetherian s
    obtain ⟨Y,p,integ,prop,bir,j,op,away⟩ := extend_affine_open_blowup (𝟙 X) J closed
      (center_complement (0 : k) _ plane (by decide)) reg
    have := regular_line_blowup (k := k) (2*n+1)
    have := regular_with_open j away
    have := (Scheme.smooth_iff_isRegular (p ≫ s)).mpr this
    exact hasResolution_after_proper_birational s p bir (Scheme.hasResolution_of_smooth _)

end Resolution.OddDoubleCover

namespace Resolution.Inseparable
open AlgebraicGeometry MvPowerSeries Lipman.FormalPointChart
universe v
variable {K : Type v} [Field K] [PerfectField K] [CharP K 2]

/-- For every order-two prepared formal double cover, the parameter change
gives a model whose algebraic threefold has a proper smooth birational
resolution over the original field. -/
theorem resolved_quadratic_double_model (f : Series K) (ord : (prepared 2 f).order = 2) :
    ∃ (n : ℕ) (c : K) (t : Series K),
      Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap K (OddDoubleCover.Ring c (2*n+3))))) ∧
      let F := Polynomial.X^2 + Polynomial.C ((X 1*X 2+C c*X 0^(2*n+3)) : Series K)
      let H := Polynomial.X^2 + Polynomial.C f
      ∃ e : AdjoinRoot F ≃+* AdjoinRoot H,
        (∀ a : K, e (AdjoinRoot.mk F (Polynomial.C (C a))) = AdjoinRoot.mk H (Polynomial.C (C a))) ∧
        e (AdjoinRoot.root F) = AdjoinRoot.mk H (Polynomial.X+Polynomial.C t) := by
  obtain ⟨r,c,t,size,odd,eq⟩ := quadratic_double_cover_equiv f ord
  let n := (r-3)/2
  have exponent : 2*n+3 = r := by dsimp [n]; omega
  exact ⟨n,c,t,OddDoubleCover.hasResolution c n,exponent.symm ▸ eq⟩

end Resolution.Inseparable
