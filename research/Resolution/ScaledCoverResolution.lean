import research.Resolution.ScaledRootBlowup
import research.Resolution.RegularAffineBlowupCharts
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-! Resolution by dividing a root with a common factor. For a graph
Q(W)=T the divided cover is a polynomial ring over the coefficient base,
so its regularity holds everywhere in arbitrary characteristic. -/
noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory Polynomial
universe u

/-- If the divided monic equation defines a regular integral cover, the
blowup of (a,Z) resolves the scaled equation over the original base field. -/
theorem hasResolution_scaled_monic_cover {R k : Type u} [CommRing R] [Nontrivial R] [IsNoetherianRing R]
    [Field k] [PerfectField k] (G : R[X]) (mon : G.Monic) (a : R) (reg : a ∈ nonZeroDivisors R)
    [IsDomain (AdjoinRoot G)] [IsRegularRing (AdjoinRoot G)]
    (s : Spec (.of (AdjoinRoot (G.scaleRoots a))) ⟶ Spec (.of k)) [LocallyOfFiniteType s] :
    Scheme.HasResolution s := by
  let F := G.scaleRoots a
  let A := AdjoinRoot F
  let B := AdjoinRoot G
  let x := AdjoinRoot.of F a
  let I := Ideal.span {AdjoinRoot.root F,x}
  obtain ⟨ι,E,_,_,_,inj,_⟩ := scaled_root_blowup G mon a reg
  let : IsDomain A := inj.isDomain ι
  have scaledMon : F.Monic := (monic_scaleRoots_iff a).mpr mon
  let : Module.Finite R A := scaledMon.finite_adjoinRoot
  let : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  let : IsRegular (affineBlowUp I) := by
    constructor
    intro y
    let t : PrimeSpectrum B := E.inv y
    let : t.asIdeal.IsPrime := t.isPrime
    exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime t.asIdeal)
      ((Spec.stalkIso (.of B) t).commRingCatIsoToRingEquiv.symm.trans (asIso (E.inv.stalkMap y)).commRingCatIsoToRingEquiv)
  have nz : x ≠ 0 := nonZeroDivisors.ne_zero (monic_regular scaledMon a reg)
  have mem : x ∈ I := Ideal.subset_span (by simp)
  exact hasResolution_of_regular_affine_blowup k s I (fun eq => nz (Ideal.mem_bot.mp (eq ▸ mem)))

/-- Write T for the variable of S[T] and W for the root variable. -/
def graphEquation {S : Type*} [CommRing S] (Q : S[X]) : S[X][X] := Q.map C-C X

/-- The divided cover Q(W)=T is affine space in the W coordinate over S. -/
def graphRootEquiv {S : Type*} [CommRing S] (Q : S[X]) : AdjoinRoot (graphEquation Q) ≃+* S[X] := by
  let G := graphEquation Q
  let i := AdjoinRoot.of G
  let w := AdjoinRoot.root G
  let f : S[X] →+* S[X] := eval₂RingHom C Q
  have fC : f.comp C=C := eval₂RingHom_comp_C _ _
  have fX : f X=Q := eval₂_X ..
  have van : G.eval₂ f X=0 := by
    simp only [G,graphEquation,eval₂_sub,eval₂_map,eval₂_C,fC,eval₂_C_X,fX,sub_self]
  let φ := AdjoinRoot.lift f X van
  have φi : φ.comp i=f := AdjoinRoot.lift_comp_of van
  have φw : φ w=X := AdjoinRoot.lift_root van
  let ψ := eval₂RingHom (i.comp C) w
  have ψC : ψ.comp C=i.comp C := eval₂RingHom_comp_C _ _
  have ψX : ψ X=w := eval₂_X ..
  have relation : ψ Q=i X := by
    have old := AdjoinRoot.eval₂_root G
    change (Q.map C-C X).eval₂ i w=0 at old
    rw [eval₂_sub,eval₂_map,eval₂_C,sub_eq_zero] at old
    exact old
  apply RingEquiv.ofRingHom φ ψ
  · apply Polynomial.ringHom_ext
    · intro r
      change φ (ψ (C r))=C r
      rw [show ψ (C r)=i (C r) from RingHom.congr_fun ψC r]
      exact (RingHom.congr_fun φi _).trans (RingHom.congr_fun fC r)
    · exact (congrArg φ ψX).trans φw
  · apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,φi]
      apply Polynomial.ringHom_ext
      · intro r
        exact (congrArg ψ (RingHom.congr_fun fC r)).trans (RingHom.congr_fun ψC r)
      · exact (congrArg ψ fX).trans relation
    · exact (congrArg ψ φw).trans ψX

theorem graphEquation_monic {S : Type*} [CommRing S] [Nontrivial S] (Q : S[X]) (mon : Q.Monic)
    (pos : 0 < Q.natDegree) : (graphEquation Q).Monic := by
  apply (mon.map (C : S →+* S[X])).sub_of_left
  apply degree_C_le.trans_lt
  rw [degree_eq_natDegree (mon.map C).ne_zero,mon.natDegree_map]
  exact_mod_cast pos

/-- For monic positive-degree Q over a regular domain S and any nonzero
a in S[T], the equation obtained by clearing denominators in Q(Z/a)=T
has a one-blowup resolution. Taking S=k[x,y] gives threefolds, including
mixed covers with arbitrary base-dependent linear coefficient. -/
theorem hasResolution_scaled_graph {S k : Type u} [CommRing S] [IsDomain S] [IsRegularRing S]
    [Field k] [PerfectField k] (Q : S[X]) (mon : Q.Monic) (pos : 0<Q.natDegree) (a : S[X]) (nz : a ≠ 0)
    (s : Spec (.of (AdjoinRoot ((graphEquation Q).scaleRoots a))) ⟶ Spec (.of k)) [LocallyOfFiniteType s] :
    Scheme.HasResolution s := by
  let G := graphEquation Q
  let : IsDomain (AdjoinRoot G) := (graphRootEquiv Q).injective.isDomain (graphRootEquiv Q).toRingHom
  let : IsRegularRing (AdjoinRoot G) := IsRegularRing.of_ringEquiv (graphRootEquiv Q).symm
  exact hasResolution_scaled_monic_cover G (graphEquation_monic Q mon pos) a (mem_nonZeroDivisors_of_ne_zero nz) s

/-- Scaled graphs over the affine plane give threefolds over any perfect field.
The structure morphism is the canonical projection to the given field. -/
theorem hasResolution_scaled_graph_threefold (k : Type u) [Field k] [PerfectField k]
    (Q : (MvPolynomial (Fin 2) k)[X]) (mon : Q.Monic) (pos : 0 < Q.natDegree)
    (a : (MvPolynomial (Fin 2) k)[X]) (nz : a ≠ 0) :
    let R := (MvPolynomial (Fin 2) k)[X]
    let F := (graphEquation Q).scaleRoots a
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (AdjoinRoot.of F)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
  intro R F
  let : Module.Finite R (AdjoinRoot F) :=
    ((monic_scaleRoots_iff a).mpr (graphEquation_monic Q mon pos)).finite_adjoinRoot
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (AdjoinRoot.of F))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact hasResolution_scaled_graph Q mon pos a nz _

end Resolution
