import research.Resolution.CollectedThirdCoordinates
import research.Resolution.ExceptionalPointParameter
import research.Resolution.PurePointOrdinateDescent

/-! Successive pure point charts in ordinary three-parameter coordinates.
The residue degree and preparation are read from the chart identities. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k k' : Type*} [Field k] [Field k']

/-- Coordinates from two transverse variables and one power series
parameter over the residue field. -/
def pointSeriesEquiv {S : Type*} [CommRing S] (c : PowerSeries k' ≃+* S) :
    MvPowerSeries (Fin 3) k' ≃+* MvPowerSeries (Fin 2) S :=
  collectThirdRingEquiv.trans (RingEquiv.ofRingHom (map c.toRingHom) (map c.symm.toRingHom)
    (by apply RingHom.ext; intro F; apply MvPowerSeries.ext; intro d; change c (c.symm (coeff d F))=_; exact c.apply_symm_apply _)
    (by apply RingHom.ext; intro F; apply MvPowerSeries.ext; intro d; change c.symm (c (coeff d F))=_; exact c.symm_apply_apply _))

theorem pointSeries_polyhedron {S : Type*} [CommRing S] [IsLocalRing S]
    (c : PowerSeries k' ≃+* S) (p : ℕ) (F : MvPowerSeries (Fin 3) k') :
    localCoefficientPolyhedron p (pointSeriesEquiv c F)=polyhedron p 0 F :=
  (localCoefficientPolyhedron_map_equiv c p (collectThirdVariable F)).trans (localCoefficientPolyhedron_eq_polyhedron p F)

/-- The next power series is the divided transform at the closed point P,
expressed in an exceptional parameter over the new field and translated
in the cover coordinate. No inequality of projected invariants is part
of the relation. -/
def IsPurePointSuccessor (p : ℕ) (F : MvPowerSeries (Fin 3) k) (F' : MvPowerSeries (Fin 3) k') (degree : ℕ) : Prop :=
  ∃ (g : MvPowerSeries (Fin 2) (Polynomial k)) (P : Polynomial k) (irr : Irreducible P),
    subst exceptionalVariables F=X 1^p*g ∧ P.natDegree=degree ∧
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    ∃ (c : PowerSeries k' ≃+* S) (z : MvPowerSeries (Fin 2) S),
      pointSeriesEquiv c F'=map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)-z^p

/-- At every closed exceptional point one can take the actual residue
field, choose P as parameter, and remove every pth-power coefficient. -/
theorem exists_pure_point_successor (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F : MvPowerSeries (Fin 3) k) (ord : (p:ℕ∞) ≤ F.order) (P : Polynomial k) (irr : Irreducible P) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    ∃ F' : MvPowerSeries (Fin 3) I.ResidueField,
      (∀ v, coeff (p • v) F'=0) ∧ IsPurePointSuccessor p F F' (Module.finrank k I.ResidueField) := by
  intro I
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let R := Localization.AtPrime I
  let S := AdicCompletion (maximalIdeal R) R
  let : Algebra.FiniteType k I.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k (Polynomial k) I.ResidueField) I.algebraMap_residueField_surjective
  let : FiniteDimensional k I.ResidueField := finite_of_finite_type_of_isJacobsonRing k I.ResidueField
  let : PerfectField I.ResidueField := Algebra.IsAlgebraic.perfectField k
  let : CharP I.ResidueField p := charP_of_injective_algebraMap (algebraMap k I.ResidueField).injective p
  obtain ⟨rank,c,_,_⟩ := exceptional_point_parameter P irr
  obtain ⟨g,pull⟩ := exists_exceptional_line_transform p F ord
  let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
  let eqv := pointSeriesEquiv c
  let f := eqv.symm h
  refine ⟨Inseparable.prepared p f,Inseparable.coeff_prepared_multiple p f,g,P,irr,pull,rank.symm,c,eqv (Inseparable.rootPart p f),?_⟩
  change eqv (f-(Inseparable.rootPart p f)^p)=h-_
  rw [map_sub,map_pow,show eqv f=h from eqv.apply_symm_apply _]

private theorem clean_subset_add_power (p : ℕ) [Fact p.Prime] [CharP k' p]
    (F t : MvPowerSeries (Fin 3) k') (clean : ∀ v, coeff (p • v) F=0) :
    polyhedron p 0 F ⊆ polyhedron p 0 (F+t^p) := by
  intro x hx C cv up hm hf
  apply hx C cv up hm
  intro v active
  have off : v ∉ Set.range (fun b : Fin 3 →₀ ℕ => p • b) := by rintro ⟨b,rfl⟩; exact active (clean b)
  apply hf v
  rwa [map_add,Inseparable.coeff_pow_off_multiples p t v off,add_zero]

/-- Beta comparison directly between actual old and new equations, even
over different fields. The new equation's preparation gives polyhedron
containment automatically. The exceptional parameter has the same
projection height in the two charts. -/
theorem pure_successor_beta (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p]
    (F : MvPowerSeries (Fin 3) k) (F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsPurePointSuccessor p F F' q) (clean : ∀ v, coeff (p • v) F=0) (clean' : ∀ v, coeff (p • v) F'=0)
    (ord : (p:ℕ∞) ≤ F.order) (D d e : ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (axis : ∀ x ∈ polyhedron p 0 F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p 0 F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p 0 F, x 0<D)
    (next : ∀ x ∈ polyhedron p 0 F', D+(D+d+e-1)+e ≤ x 0+x 1+x 2) :
    let P₀ := projectedRegion (polyhedron p 0 F) D d e
    let Q := projectedRegion (polyhedron p 0 F') D (D+d+e-1) e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' P₀)
    let β := sInf (faceOrdinates P₀ (sInf (Prod.fst '' P₀)))
    let β' := sInf (faceOrdinates Q (sInf (Prod.fst '' Q)))
    IsLeast (Prod.fst '' Q) (B-1) ∧ β' ≤ β ∧
      (1<q → 0 ≤ β → 1<p*e+β → β'<β) := by
  intro P₀ Q B β β'
  obtain ⟨g,P,irr,pull,rfl,c,z,eq⟩ := step
  let I := Ideal.span {P}
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let R := Localization.AtPrime I
  let S := AdicCompletion (maximalIdeal R) R
  let eqv := pointSeriesEquiv c
  let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
  change eqv F'=h-z^p at eq
  have poly : localCoefficientPolyhedron p (h-z^p)=polyhedron p 0 F' := by rw [← eq]; exact pointSeries_polyhedron c p F'
  have raw : eqv (F'+(eqv.symm z)^p)=h := by rw [map_add,map_pow,eq,eqv.apply_symm_apply,sub_add_cancel]
  have larger : localCoefficientPolyhedron p h=polyhedron p 0 (F'+(eqv.symm z)^p) := by rw [← raw]; exact pointSeries_polyhedron c p _
  obtain ⟨g₀,pull₀,all⟩ := pure_point_beta_comparison p F clean ord D d e axis total slice integral
  have xn : (X (1:Fin 2) : MvPowerSeries (Fin 2) (Polynomial k)) ≠ 0 := by
    intro eq
    have h := congrArg (coeff (Finsupp.single (1:Fin 2) 1)) eq
    simp [coeff_X] at h
  have cancel : g₀=g := mul_left_cancel₀ (pow_ne_zero _ xn) (pull₀.symm.trans pull)
  subst g₀
  have zero : h-(0:MvPowerSeries (Fin 2) S)^p=h := by rw [zero_pow (Fact.out : p.Prime).ne_zero,sub_zero]
  have incl : localCoefficientPolyhedron p (h-z^p) ⊆ localCoefficientPolyhedron p (h-(0:MvPowerSeries (Fin 2) S)^p) := by
    rw [zero,poly,larger]
    exact clean_subset_add_power p F' _ clean'
  have deg : 0 < P.natDegree := irr.natDegree_pos
  have region : projectedRegion (localCoefficientPolyhedron p (h-z^p)) D (D+d+e-1) e=Q := by rw [poly]
  have low := section_bddBelow_of_total D (D+d+e-1) e (B-1) next
  have lowered : BddBelow (faceOrdinates (projectedRegion (localCoefficientPolyhedron p (h-z^p)) D (D+d+e-1) e) (B-1)) := by rw [region]; exact low
  obtain ⟨left,cap,strict⟩ := all P irr deg z incl lowered
  change IsLeast (Prod.fst '' projectedRegion (localCoefficientPolyhedron p (h-z^p)) D (D+d+e-1) e) (B-1) at left
  rw [region] at left
  change sInf (faceOrdinates (projectedRegion (localCoefficientPolyhedron p (h-z^p)) D (D+d+e-1) e)
    (sInf (Prod.fst '' projectedRegion (localCoefficientPolyhedron p (h-z^p)) D (D+d+e-1) e))) ≤ β at cap
  rw [region] at cap
  refine ⟨left,cap,fun extension nn large => ?_⟩
  have result := strict extension nn large
  change sInf (faceOrdinates (projectedRegion (localCoefficientPolyhedron p (h-z^p)) D (D+d+e-1) e)
    (sInf (Prod.fst '' projectedRegion (localCoefficientPolyhedron p (h-z^p)) D (D+d+e-1) e))) < β at result
  rwa [region] at result

end Resolution.ArtinSchreier
