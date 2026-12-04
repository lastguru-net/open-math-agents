import research.Resolution.MixedExceptionalSuccessor
import research.Resolution.PersistentPointArc
import research.Resolution.PowerSeriesParameterIdeal

/-! Explicit coordinates on the affine exceptional line at a rational
point T=a. The specialization T↦a+W gives the point-blowup substitution
on an arbitrary formal three-variable equation. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp IsLocalRing
variable {k : Type*} [Field k]

private theorem series_hom_ext {σ τ : Type*} [Finite σ] [Finite τ]
    (f g : MvPowerSeries σ k →+* MvPowerSeries τ k)
    (scalar : ∀ a, f (C a)=g (C a)) (vars : ∀ i, f (X i)=g (X i))
    (localVar : ∀ i, f (X i) ∈ maximalIdeal (MvPowerSeries τ k)) : f=g := by
  let I := maximalIdeal (MvPowerSeries σ k)
  let J := maximalIdeal (MvPowerSeries τ k)
  have ideal (h : MvPowerSeries σ k →+* MvPowerSeries τ k) (v : ∀ i, h (X i) ∈ J) : I.map h ≤ J := by
    change (maximalIdeal _).map h ≤ J
    rw [maximalIdeal_eq_span_range_X,Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩; exact v i
  have gf := ideal g (fun i => (vars i) ▸ localVar i)
  have ff := ideal f localVar
  have polynomial : f.comp MvPolynomial.coeToMvPowerSeries.ringHom=g.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext <;> intro i
    · simpa only [RingHom.comp_apply,MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_C] using scalar i
    · simpa only [RingHom.comp_apply,MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_X] using vars i
  ext1 F
  apply sub_eq_zero.mp
  have all : f F-g F ∈ ⨅ n : ℕ, J^n := by
    apply Ideal.mem_iInf.mpr
    intro n
    let A : MvPolynomial σ k := truncTotal n F
    have err : F-(A : MvPowerSeries σ k) ∈ I^n := sub_truncTotal_mem_maximalIdeal_pow F n
    have move (h : MvPowerSeries σ k →+* MvPowerSeries τ k) (le : I.map h ≤ J) :
        h F-h A ∈ J^n := by
      have m := Ideal.mem_map_of_mem h err
      rw [Ideal.map_pow,map_sub] at m
      exact Ideal.pow_right_mono le n m
    have sa := RingHom.congr_fun polynomial A
    change f (A : MvPowerSeries σ k)=g A at sa
    have e := (J^n).sub_mem (move f ff) (move g gf)
    rw [sa] at e
    simpa only [sub_sub_sub_cancel_right] using e
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top] at all
  exact all

private theorem collected_monomial (v : Fin 3 →₀ ℕ) (a : k) :
    collectThirdRingEquiv (monomial v a)=monomial (planeIndex (v 0) (v 1)) (PowerSeries.monomial (v 2) a) := by
  classical
  ext d t
  change PowerSeries.coeff t (PowerSeries.mk (fun n => coeff (spaceIndex (d 0) (d 1) n) (monomial v a)))=_
  rw [PowerSeries.coeff_mk,coeff_monomial,coeff_monomial]
  have equal : spaceIndex (d 0) (d 1) t=v ↔ d=planeIndex (v 0) (v 1) ∧ t=v 2 := by
    constructor
    · intro eq
      refine ⟨?_,DFunLike.congr_fun eq 2⟩
      ext i
      fin_cases i <;> first | exact DFunLike.congr_fun eq 0 | exact DFunLike.congr_fun eq 1
    · rintro ⟨rfl,rfl⟩; ext i; fin_cases i <;> rfl
  by_cases hd : d=planeIndex (v 0) (v 1)
  · rw [if_pos hd,PowerSeries.coeff_monomial]
    by_cases ht : t=v 2
    · rw [if_pos (equal.mpr ⟨hd,ht⟩),if_pos ht]
    · rw [if_neg (fun eq => ht (equal.mp eq).2),if_neg ht]
  · rw [if_neg hd,if_neg (fun eq => hd (equal.mp eq).1),map_zero]

/-- Images of the three base parameters and of scalars under collection. -/
theorem collected_parameters :
    (∀ a : k, collectThirdRingEquiv (C a)=C (PowerSeries.C a)) ∧
    (∀ i : Fin 3, collectThirdRingEquiv (X (R := k) i)=
      (![X 0,X 1,C PowerSeries.X] : Fin 3 → MvPowerSeries (Fin 2) (PowerSeries k)) i) := by
  have zero : planeIndex 0 0=0 := by ext i; fin_cases i <;> rfl
  have x0 : planeIndex 1 0=single 0 1 := by ext i; fin_cases i <;> simp [planeIndex]
  have x1 : planeIndex 0 1=single 1 1 := by ext i; fin_cases i <;> simp [planeIndex]
  constructor
  · intro a
    change collectThirdRingEquiv (monomial 0 a)=_
    rw [collected_monomial]
    change monomial (planeIndex 0 0) (PowerSeries.monomial 0 a)=_
    rw [zero,PowerSeries.monomial_zero_eq_C_apply]; rfl
  · intro i
    change collectThirdRingEquiv (monomial (single i 1) 1)=_
    rw [collected_monomial]
    fin_cases i <;> simp [x0,x1,zero] <;> rfl
/-- The polynomial specialization in the transverse coordinate at T=a. -/
def rationalLineMap (a : k) : Polynomial k →+* PowerSeries k :=
  Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.X+PowerSeries.C a)

/-- The successive direction lies on the first boundary, with free
third coordinate a and exceptional parameter in position one. -/
def lineDirection (a : k) : Fin 3 → k := ![0,0,a]

open Resolution.PointTransform Resolution.Inseparable in
theorem rational_chart_specialization (a : k) (F : MvPowerSeries (Fin 3) k) :
    collectThirdRingEquiv (subst (pointVariable 1 (lineDirection a)) F)=
      map (rationalLineMap a) (subst exceptionalVariables F) := by
  let c := collectThirdRingEquiv (k := k)
  let ψ := rationalLineMap a
  let h := substAlgHom (R := k) (exceptionalVariables_hasSubst (k := k))
  have hv := point_hasSubst (1:Fin 3) (lineDirection a)
  let g := (substAlgHom (R := k) hv).toRingHom
  let f := c.symm.toRingHom.comp ((map ψ).comp h.toRingHom)
  have constants (t : k) : c (C t)=C (PowerSeries.C t) := collected_parameters.1 t
  have collectedX (i : Fin 3) : c (X i)=(![X 0,X 1,C PowerSeries.X] : Fin 3 → MvPowerSeries (Fin 2) (PowerSeries k)) i :=
    collected_parameters.2 i
  have hx0 : planeIndex 1 1=single 0 1+single 1 1 := by ext i; fin_cases i <;> simp [planeIndex]
  have hx1 : planeIndex 0 1=single 1 1 := by ext i; fin_cases i <;> simp [planeIndex]
  have onX (i) : f (X i)=g (X i) := by
    apply c.injective
    change c (c.symm (map ψ (h (X i))))=c (g (X i))
    rw [c.apply_symm_apply]
    change map ψ (substAlgHom _ (X i))=c (substAlgHom _ (X i))
    rw [substAlgHom_X,substAlgHom_X]
    fin_cases i
    · change map ψ (monomial (planeIndex 1 1) 1)=c ((X 0+C (0:k))*X 1)
      rw [map_zero,add_zero,map_mul,collectedX,collectedX,map_monomial,map_one,hx0]
      change monomial (single 0 1+single 1 1) 1=monomial (single 0 1) 1*monomial (single 1 1) 1
      rw [monomial_mul_monomial,mul_one]
    · change map ψ (monomial (planeIndex 0 1) 1)=c (X 1)
      rw [map_monomial,map_one,collectedX,hx1]; rfl
    · change map ψ (monomial (planeIndex 0 1) Polynomial.X)=c ((X 2+C a)*X 1)
      rw [map_mul,map_add,collectedX,constants,collectedX,map_monomial,hx1]
      change monomial (single 1 1) (ψ Polynomial.X)=(C PowerSeries.X+C (PowerSeries.C a))*X 1
      rw [← map_add]
      have eval : ψ Polynomial.X=PowerSeries.X+PowerSeries.C a := Polynomial.eval₂_X _ _
      rw [eval]
      change _=monomial 0 _*monomial (single 1 1) 1
      rw [monomial_mul_monomial,zero_add,mul_one]
  have same : f=g := by
    refine series_hom_ext f g ?_ onX ?_
    · intro t
      apply c.injective
      change c (c.symm (map ψ (h (C t))))=c (g (C t))
      rw [c.apply_symm_apply,show h (C t)=C (Polynomial.C t) from by simpa [MvPowerSeries.algebraMap_apply,Polynomial.algebraMap_eq] using h.commutes t,
        show g (C t)=C t from (substAlgHom (R := k) hv).commutes t,map_C,constants]
      exact congrArg C (Polynomial.eval₂_C _ _)
    · intro i
      rw [onX]
      change substAlgHom _ (X i) ∈ _
      rw [substAlgHom_X,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff]
      fin_cases i <;> simp [pointVariable,lineDirection]
  have val := RingHom.congr_fun same F
  change c.symm (map ψ (h F))=g F at val
  have val' := congrArg c val
  rw [c.apply_symm_apply] at val'
  have done : c (substAlgHom hv F)=map ψ (substAlgHom exceptionalVariables_hasSubst F) := val'.symm
  simpa only [substAlgHom_apply] using done

end Resolution.ArtinSchreier
