import research.Resolution.ExceptionalResidueEmbedding

/-! Pullback of a formal arc across a closed exceptional point whose
residue field is allowed to grow. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k k' L : Type*} [Field k] [Field k'] [Field L]

/-- At every closed point the map on the base fixes the exceptional
parameter, takes the first parameter to its strict transform times that
parameter, and places the third parameter in the exceptional ideal.
The field extension on constants has the actual degree of the point. -/
theorem mixed_point_base_map_over (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p] [PerfectField k']
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (point : Polynomial k → Prop)
    (step : IsMixedPointOver p M F M' F' point) :
    ∃ (P : Polynomial k) (_ : point P) (f : k →+* k') (h : MvPowerSeries (Fin 3) k →+* MvPowerSeries (Fin 3) k') (t : MvPowerSeries (Fin 3) k'),
      f.Finite ∧ (∀ a, h (C a)=C (f a)) ∧ h (X 0)=X 0*X 1 ∧ h (X 1)=X 1 ∧ (∃ u, h (X 2)=X 1*u ∧ (¬ P ∣ Polynomial.X → IsUnit u)) ∧
      h M=X 1^(p-1)*M' ∧ h F=X 1^p*(F'+t^p-M'*t) ∧ (letI := f.toAlgebra; Module.finrank k k'=P.natDegree) := by
  obtain ⟨g,G,P,irr,lin,con,pt,c,t,mapped,shift⟩ := step
  let I := Ideal.span {P}
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let R := Localization.AtPrime I
  let S := AdicCompletion (maximalIdeal R) R
  let ψ := (algebraMap R S).comp (algebraMap (Polynomial k) R)
  let eqv := pointSeriesEquiv c
  let sub := substAlgHom (R := k) (exceptionalVariables_hasSubst (k := k))
  let h := eqv.symm.toRingHom.comp ((map ψ).comp sub.toRingHom)
  obtain ⟨f,fin,constant,degree⟩ := exceptional_scalar_embedding (k' := k') p P irr c
  have onX (i : Fin 3) : eqv (h (X i))=map ψ (exceptionalVariables i) := by
    change eqv (eqv.symm ((map ψ) (sub (X i))))=_
    rw [eqv.apply_symm_apply]; exact congrArg (map ψ) (substAlgHom_X _ _)
  have scalar (a : k') : eqv (C a)=C (c (PowerSeries.C a)) := by
    change map c.toRingHom (collectThirdRingEquiv (C a))=_
    rw [collected_parameters.1,map_C]; rfl
  have e0 : eqv (X 0)=X 0 := by
    change map c.toRingHom (collectThirdRingEquiv (X 0))=_
    rw [collected_parameters.2]; exact map_X _ _
  have e1 : eqv (X 1)=X 1 := by
    change map c.toRingHom (collectThirdRingEquiv (X 1))=_
    rw [collected_parameters.2]; exact map_X _ _
  have hx0 : planeIndex 1 1=Finsupp.single 0 1+Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [planeIndex]
  have hx1 : planeIndex 0 1=Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [planeIndex]
  have lift (n : ℕ) (H : MvPowerSeries (Fin 3) k) (v : MvPowerSeries (Fin 2) (Polynomial k))
      (pull : subst exceptionalVariables H=X 1^n*v) :
      h H=X 1^n*eqv.symm ((map ψ) v) := by
    apply eqv.injective
    change eqv (eqv.symm ((map ψ) (sub H)))=_
    rw [eqv.apply_symm_apply,show sub H=X 1^n*v from (substAlgHom_apply _ _).trans pull,map_mul,map_pow,map_X,
      map_mul,map_pow,e1,eqv.apply_symm_apply]
  have mf : eqv M'=map ψ g := mapped.trans (MvPowerSeries.map_map _ _ _)
  have Gf : map (algebraMap R S) (map (algebraMap (Polynomial k) R) G)=map ψ G := MvPowerSeries.map_map _ _ _
  refine ⟨P,pt,f,h,t,fin,?_,?_,?_,?_,?_,?_,degree⟩
  · intro a
    apply eqv.injective
    change eqv (eqv.symm ((map ψ) (sub (C a))))=_
    rw [eqv.apply_symm_apply,scalar,show sub (C a)=C (Polynomial.C a) from by
      simpa [MvPowerSeries.algebraMap_apply,Polynomial.algebraMap_eq] using sub.commutes a,map_C]
    exact congrArg C ((c.symm_apply_eq).mp (constant a))
  · apply eqv.injective
    rw [onX,map_mul,e0,e1]
    change map ψ (monomial (planeIndex 1 1) 1)=monomial (Finsupp.single 0 1) 1*monomial (Finsupp.single 1 1) 1
    rw [map_monomial,map_one,monomial_mul_monomial,one_mul,hx0]
  · apply eqv.injective
    rw [onX,e1]
    change map ψ (monomial (planeIndex 0 1) 1)=X 1
    rw [map_monomial,map_one,hx1]; rfl
  · refine ⟨eqv.symm (C (ψ Polynomial.X)),?_,?_⟩
    · apply eqv.injective
      rw [onX,map_mul,e1,eqv.apply_symm_apply]
      change map ψ (monomial (planeIndex 0 1) Polynomial.X)=monomial (Finsupp.single 1 1) 1*monomial 0 _
      rw [map_monomial,monomial_mul_monomial,one_mul,add_zero,hx1]
    · intro off
      have loc : IsUnit ((algebraMap (Polynomial k) R) Polynomial.X) := by
        apply (IsLocalization.AtPrime.isUnit_to_map_iff R I _).mpr
        change Polynomial.X ∉ Ideal.span {P}
        rwa [Ideal.mem_span_singleton]
      exact (((loc.map (algebraMap R S)).map C).map eqv.symm.toRingHom)
  · rw [lift _ _ _ lin,← mf,eqv.symm_apply_apply]
  · change F'=translate p M' (eqv.symm (map (algebraMap R S) (map (algebraMap (Polynomial k) R) G))) t at shift
    rw [Gf] at shift
    rw [lift _ _ _ con,shift,translate]; ring

/-- At every closed point the map on the base fixes the exceptional
parameter, takes the first parameter to its strict transform times that
parameter, and places the third parameter in the exceptional ideal.
The field extension on constants has the actual degree of the point. -/
theorem mixed_point_base_map (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p] [PerfectField k']
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsMixedPointSuccessor p M F M' F' q) :
    ∃ (f : k →+* k') (h : MvPowerSeries (Fin 3) k →+* MvPowerSeries (Fin 3) k') (t : MvPowerSeries (Fin 3) k'),
      f.Finite ∧ (∀ a, h (C a)=C (f a)) ∧ h (X 0)=X 0*X 1 ∧ h (X 1)=X 1 ∧ X 1 ∣ h (X 2) ∧
      h M=X 1^(p-1)*M' ∧ h F=X 1^p*(F'+t^p-M'*t) ∧ (letI := f.toAlgebra; Module.finrank k k'=q) := by
  obtain ⟨P,deg,f,h,t,fin,sc,x0,x1,⟨u,x2,_⟩,lin,con,rank⟩ :=
    mixed_point_base_map_over p M F M' F' _ step
  exact ⟨f,h,t,fin,sc,x0,x1,⟨u,x2⟩,lin,con,rank.trans deg⟩

/-- The parameter map of an arc over a finite extension of the coefficient field. -/
def IsPointCoverArc {p : ℕ} (s : PointEquation p) (φ : AdjoinRoot (coverPolynomial p s.M s.F) →+* PowerSeries L) : Prop :=
  let H := coverPolynomial p s.M s.F
  let j := AdjoinRoot.of H
  ∃ f : s.K →+* L, f.Finite ∧ (∀ a, φ (j (C a))=PowerSeries.C (f a)) ∧
    φ (j (X 0))=0 ∧ φ (j (X 1))=PowerSeries.X ∧
    PowerSeries.X ∣ φ (j (X 2)) ∧ PowerSeries.X ∣ φ (AdjoinRoot.root H)

/-- The base and ordinate formulas of a point chart on the hypersurface rings. -/
def IsCoverPointChart {p : ℕ} (s s' : PointEquation p)
    (g : AdjoinRoot (coverPolynomial p s.M s.F) →+* AdjoinRoot (coverPolynomial p s'.M s'.F)) : Prop :=
  let H := coverPolynomial p s.M s.F
  let H' := coverPolynomial p s'.M s'.F
  let j := AdjoinRoot.of H'
  ∃ (f : s.K →+* s'.K) (h : MvPowerSeries (Fin 3) s.K →+* MvPowerSeries (Fin 3) s'.K) (t : MvPowerSeries (Fin 3) s'.K),
    f.Finite ∧ (∀ a, h (C a)=C (f a)) ∧ h (X 0)=X 0*X 1 ∧ h (X 1)=X 1 ∧ X 1 ∣ h (X 2) ∧
    h s.M=X 1^(p-1)*s'.M ∧ h s.F=X 1^p*(s'.F+t^p-s'.M*t) ∧
    g.comp (AdjoinRoot.of H)=j.comp h ∧ g (AdjoinRoot.root H)=j (X 1)*(AdjoinRoot.root H'-j t)

theorem PointEquation.Step.exists_cover_chart {p q : ℕ} [Fact p.Prime] {s s' : PointEquation p} (h : s.Step s' q) :
    ∃ g, IsCoverPointChart s s' g := by
  obtain ⟨f,h,t,fin,sc,x0,x1,x2,lin,con,_⟩ := mixed_point_base_map p _ _ _ _ q h.mixed
  obtain ⟨g,baseEq,rootEq⟩ := lift_formal_cover_chart p _ _ _ _ t h lin con
  exact ⟨g,f,h,t,fin,sc,x0,x1,x2,lin,con,baseEq,rootEq⟩

/-- Precompose the specified arc with the chart, retaining the target DVR. -/
theorem IsPointCoverArc.pullback {p : ℕ} {s s' : PointEquation p} {φ} (arc : IsPointCoverArc (L := L) s' φ)
    {g} (chart : IsCoverPointChart s s' g) : IsPointCoverArc s (φ.comp g) := by
  obtain ⟨f,h,t,fin,sc,x0,x1,x2,_,_,baseEq,rootEq⟩ := chart
  obtain ⟨f',fin',sc',u0,u1,_,_⟩ := arc
  let j := AdjoinRoot.of (coverPolynomial p s.M s.F)
  let j' := AdjoinRoot.of (coverPolynomial p s'.M s'.F)
  have old (v) : (φ.comp g) (j v)=φ (j' (h v)) := congrArg φ (RingHom.congr_fun baseEq v)
  refine ⟨f'.comp f,fin'.comp fin,?_,?_,?_,?_,?_⟩
  · intro a
    rw [old,sc]; exact sc' _
  · rw [old,x0,map_mul,map_mul,u0,zero_mul]
  · rw [old,x1,u1]
  · obtain ⟨w,hw⟩ := x2
    rw [old,hw,map_mul,map_mul,u1]; exact dvd_mul_right _ _
  · change PowerSeries.X ∣ φ (g (AdjoinRoot.root _))
    rw [rootEq,map_mul,u1]; exact dvd_mul_right _ _

end Resolution.ArtinSchreier
