import research.Resolution.BoundaryGammaTwo
import research.Resolution.SignedPureExceptionalPoint

/-! At a pure unit-index face, pass the completed polynomial estimates
to the actual prepared point on the blown-up cover. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable IsLocalRing
variable {k k' : Type*} [Field k] [Field k']

private theorem pure_local_equation {S : Type*} [CommRing S] [IsLocalRing S]
    (p : ℕ) (f : MvPowerSeries (Fin 2) S) :
    localEquationPolyhedron p 0 f=localCoefficientPolyhedron p f := by
  have empty : localCoefficientPolyhedron (p-1) (0 : MvPowerSeries (Fin 2) S)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx ∅ (convex_empty) (fun _ _ _ h => h) (by simp)
  have convex : Convex ℝ (localCoefficientPolyhedron p f) :=
    fun x hx y hy a b ha hb eq C cv up gen => cv (hx C cv up gen) (hy C cv up gen) ha hb eq
  rw [localEquationPolyhedron,empty,Set.empty_union,convex.convexHull_eq]

/-- Every off-axis translate has a nonempty first section of ordinary
ordinate at most one, and has signed ordinate at most zero on that line. -/
private def HasPureUnitSection (p : ℕ) (F : MvPowerSeries (Fin 3) k) (D E A : ℝ) : Prop :=
  ∃ g : MvPowerSeries (Fin 2) (Polynomial k), subst exceptionalVariables F=X 1^p*g ∧
    ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
      let I := Ideal.span {P}
      letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
      let R := Localization.AtPrime I
      let S := AdicCompletion (maximalIdeal R) R
      let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
      let K := fun z : MvPowerSeries (Fin 2) S => localCoefficientPolyhedron p (h-z^p)
      let Q := fun z e => projectedRegion (K z) D E e
      IsLeast (Prod.fst '' Q 0 0) A ∧ ∀ z, let Y := faceOrdinates (Q z 0) A
        Y.Nonempty ∧ sInf Y ≤ 1 ∧ (A,0) ∈ Q z (1/(p:ℝ))

private theorem HasPureUnitSection.gamma_one {p : ℕ} [Fact p.Prime] [CharP k' p]
    {F : MvPowerSeries (Fin 3) k} {M' F' : MvPowerSeries (Fin 3) k'} {q : ℕ} {D E A e : ℝ}
    (unit : HasPureUnitSection p F D E A)
    (step : IsMixedPointOver p 0 F M' F' (fun P => P.natDegree=q ∧ ¬ P ∣ Polynomial.X))
    (prep : IsPolyhedronPrepared p M' F') (kind : e=0 ∨ e=1/(p:ℝ))
    (total : ∀ x ∈ polyhedron p M' F', D+E+e ≤ x 0+x 1+x 2) :
    let Q := projectedRegion (polyhedron p M' F') D E e
    IsLeast (Prod.fst '' Q) A ∧ pointChartGamma e (sInf (faceOrdinates Q (sInf (Prod.fst '' Q))))=1 := by
  intro Q
  obtain ⟨g,con,all⟩ := unit
  have lin : subst (exceptionalVariables (k := k)) (0 : MvPowerSeries (Fin 3) k)=X 1^(p-1)*0 := by
    rw [← substAlgHom_apply (R := k) (exceptionalVariables_hasSubst (k := k)),map_zero,mul_zero]
  obtain ⟨P,irr,⟨_,off⟩,z,smaller,actual⟩ := step.realizes_coefficients 0 g lin con
    (fun t => polyhedron_subset_of_prepared p M' F' t prep)
  dsimp only at smaller actual
  simp only [map_zero,zero_mul,add_zero,pure_local_equation] at smaller actual
  obtain ⟨least,each⟩ := all P irr irr.natDegree_pos off
  obtain ⟨ne,cap,hit⟩ := each z
  dsimp only at least ne cap hit
  rw [actual] at ne cap hit smaller
  let Q₀ := projectedRegion (polyhedron p M' F') D E 0
  have first : IsLeast (Prod.fst '' Q₀) A := by
    obtain ⟨y,hy⟩ := ne
    refine ⟨⟨(A,y),hy,rfl⟩,?_⟩
    rintro _ ⟨v,⟨x,hx,front,h₁,h₂⟩,rfl⟩
    exact least.2 ⟨v,⟨x,smaller hx,front,h₁,h₂⟩,rfl⟩
  have eq := first_projection_independent (polyhedron p M' F') D E 0 e
  have first' : IsLeast (Prod.fst '' Q) A := eq ▸ first
  refine ⟨first',?_⟩
  rw [first'.csInf_eq]
  rcases kind with h|h
  · simp only [Q,h,pointChartGamma,if_true]
    exact max_eq_left (Nat.ceil_le.mpr (by simpa only [Nat.cast_one] using cap))
  · have low := section_bddBelow_of_total D E e A total
    have contact : (A,0) ∈ Q := by simpa only [Q,h] using hit
    have le : sInf (faceOrdinates Q A) ≤ 0 := csInf_le low contact
    have pos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    simp only [pointChartGamma,if_neg (h.trans_ne (one_div_pos.mpr pos).ne'),Nat.floor_of_nonpos le,add_zero]

/-- For a prepared pure cover the two hypotheses of Lemma 6.15 force gamma
one after two point blowups. The ordinary hypothesis asks for its unit-index
coefficient on the vertical face. The signed hypothesis only specifies the
ordinate. The second point can be in either chart, with arbitrary residue degree. -/
theorem BoundaryPoint.pure_gamma_two_resolves_edge {p : ℕ} [Fact p.Prime] {s t u : BoundaryPoint p} {q r : ℕ} {D : ℝ}
    (first : s.Step t D q) (second : t.Step u D r) (src : s.Prepared D) (middle : t.Prepared D) (dest : u.Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (pure : s.equation.M=0) (ss : s.three=false) (tt : t.three=true)
    (gs : s.gamma D=2) (gt : t.gamma D=2)
    (initial : ((s.e:ℝ)=0 ∧ ∃ i j : ℕ, (p:ℝ)*D-i=1 ∧ coeff (spaceIndex i j 2) s.equation.F ≠ 0 ∧
        (j:ℝ)-p*s.d=sInf (Prod.fst '' s.polygon D)) ∨ ((s.e:ℝ)=1/(p:ℝ) ∧ s.ordinate D=1)) :
    u.gamma D=1 := by
  have monotone := (second.gamma_descent middle dest integral).1
  have min : 1 ≤ u.gamma D := by dsimp only [gamma,pointChartGamma]; split <;> first | split <;> omega | omega
  by_contra bad
  have gu : u.gamma D=2 := by omega
  have uu := (gamma_two_exit first second src middle dest integral ss tt gs gt gu (initial.imp And.left And.right)).1
  have clean : ∀ v, coeff (p • v) s.equation.F=0 := by
    intro v
    by_contra nz
    have mem := src.prep v nz
    rw [pure] at mem
    exact mem ∅ convex_empty (fun _ _ _ h => h) (by simp) (by simp)
  have old := src.orderF
  have axis := src.axis
  have total := src.total
  have sl := src.slice
  rw [pure] at axis total sl
  have data := first
  rw [Step,if_pos tt] at data
  obtain ⟨c,entry,offset,m,f,id,_,lin,con⟩ := data
  obtain rfl := entry ss
  have de : (t.d:ℝ)=s.d := congrArg Prod.fst offset
  have ne : (t.e:ℝ)=D+s.d+s.e-1 := congrArg Prod.snd offset
  change subst (chartVariable {0,1} 2) s.equation.M = X 2^(p-1)*m at lin
  rw [pure,← substAlgHom_apply (R := s.equation.K) (chart_hasSubst {0,1} 2),map_zero] at lin
  have xn : (X (2:Fin 3) : MvPowerSeries (Fin 3) s.equation.K) ≠ 0 := by
    intro h
    have := congrArg (coeff (Finsupp.single (2:Fin 3) 1)) h
    simp [coeff_X] at this
  have mz : m=0 := (mul_eq_zero.mp lin.symm).resolve_left (pow_ne_zero _ xn)
  subst m
  have between := middle.orderF
  simp only [Step,uu,tt,Bool.false_eq_true,if_false,if_true] at second
  obtain ⟨ue,off⟩ := second
  rw [de,ne] at ue
  have next := dest.total
  rw [ue] at next
  have g : 1+⌊projectedWidth (t.polygon D)⌋₊=2 := by simpa only [gamma,tt,if_true] using gt
  have law := congrArg (fun z : PointEquation p => polyhedron p z.M z.F) id
  change polyhedron p t.equation.M t.equation.F=polyhedron p 0 f at law
  simp only [polygon,law,de,ne] at g
  rcases t with ⟨eqt,dt,et,bt⟩
  change eqt=_ at id
  subst eqt
  change (p:ℕ∞) ≤ f.order at between
  change IsMixedPointOver p 0 f u.equation.M u.equation.F _ at off
  let E := D+s.d+s.e-1
  let E' := D+s.d+E-1
  have enough (a : ℝ) (h : HasPureUnitSection p f D E' a) : False := by
    have res := (h.gamma_one off dest.prep (dest.kind uu) next).2
    exact bad (by simpa only [gamma,uu,Bool.false_eq_true,if_false,polygon,ue] using res)
  rcases initial with ⟨he,i,j,unitRow,active,abscissa⟩|⟨he,beta⟩
  · have zero (x) (hx : x ∈ polyhedron p 0 s.equation.F) : 0 ≤ x 2 :=
      hx (Set.Ici 0) (convex_Ici _) (fun _ _ le h => h.trans le) (by simp)
        (fun v _ n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) 2
    have bounds (x) (hx : x ∈ polyhedron p 0 s.equation.F) := And.intro (axis x hx) (And.intro (zero x hx) (total x hx))
    simp only [he] at bounds g
    simp only [gamma,ss,Bool.false_eq_true,if_false,pointChartGamma,he,if_true,polygon,pure] at gs
    simp only [polygon,pure,he] at abscissa
    obtain ⟨g',pull,all⟩ := pure_two_step_point_projections p _ _ D s.d con old between clean bounds i j unitRow active abscissa gs g
    apply enough _
    dsimp only [E',E]; rw [he]
    refine ⟨g',pull,fun P irr deg far => ?_⟩
    obtain ⟨left,_,each⟩ := all P irr deg far
    exact ⟨left,fun z => ⟨(each z).1,(each z).2.2.1,(each z).2.2.2.2⟩⟩
  · have bounds (x) (hx : x ∈ polyhedron p 0 s.equation.F) := And.intro (axis x hx) (total x hx)
    simp only [he] at bounds g
    simp only [ordinate,polygon,pure,he] at beta
    obtain ⟨g',pull,all⟩ := signed_pure_two_step_projections p _ _ D s.d con old between clean integral bounds sl beta g
    apply enough _
    dsimp only [E',E]; rw [he]
    refine ⟨g',pull,fun P irr deg far => ?_⟩
    obtain ⟨left,_,each⟩ := all P irr deg far
    exact ⟨left,fun z => ⟨(each z).1,(each z).2.2.1,(each z).2.2.2.2⟩⟩

end Resolution.ArtinSchreier
