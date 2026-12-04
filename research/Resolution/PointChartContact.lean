import research.Resolution.MixedCoverContactSurface
import research.Resolution.CoordinateBlowupModel
import research.Resolution.Cases.Singularity.Invariant.LogJacobianBlowup
import Hironaka.Algebra.Derivative.Equiv

/-! Transport of the same contact equation across any rational affine
point chart, with the tangent-plane constraint on persistent directions. -/
noncomputable section
namespace Resolution.ContactSurface
open AlgebraicGeometry affineBlowUpAlgebra MvPolynomial
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "A" => MvPolynomial σ k

private def translation (v : σ → k) : A ≃ₐ[k] A := by
  let f (u : σ → k) := MvPolynomial.aeval (R := k) (fun l => X l+C (u l) : σ → A)
  apply AlgEquiv.ofAlgHom (f v) (f (-v))
  · ext l; simp [f]
  · ext l; simp [f]

omit [Fintype σ] in
/-- The actual blowup chart at the coordinate origin, expressed in
the polynomial coordinates centered at a rational exceptional direction. -/
theorem point_chart_presentation (j : σ) (t : σ → k) :
    ∃ E : affineBlowUpAlgebra (coordinateIdeal k Set.univ) (X j : A) ≃ₐ[k] A,
      ∀ P : A, E (algebraMap A _ P)=Singularity.pointChart j t P := by
  let v (i : σ) := if i=j then 0 else t i
  let e := coordinateSubspaceEquiv k Set.univ j
  let E := e.trans (translation v)
  refine ⟨E,?_⟩
  suffices eq : E.toRingHom.comp (algebraMap A _ )=(Singularity.pointChart j t).toRingHom from RingHom.congr_fun eq
  apply MvPolynomial.ringHom_ext
  · intro c
    change E (algebraMap A _ (C c))=Singularity.pointChart j t (C c)
    rw [← algebraMap_eq,← IsScalarTower.algebraMap_apply]
    exact (E.commutes c).trans ((Singularity.pointChart j t).commutes c).symm
  · intro i
    change translation v (e (algebraMap A _ (X i)))=Singularity.pointChart j t (X i)
    by_cases h : i=j
    · subst i
      rw [show e (algebraMap A _ (X j))=X j from coordinateSubspaceEquiv_algebraMap_X_of_not k Set.univ j (by simp)]
      simp [translation,v,Singularity.pointChart_X_self]
    · rw [show e (algebraMap A _ (X i))=X i*X j from coordinateSubspaceEquiv_algebraMap_X_of_mem k Set.univ j (Set.mem_univ _) h,
        Singularity.pointChart_X_of_ne t h]
      simp [translation,v,h,mul_comm]

/-- The ordinary coordinate point blowup transforms a contact equation
once, even if the ordinate or the pivot changes on later charts. -/
theorem polynomial_point_contact (m : ℕ) (pos : m≠0) (j : σ) (t : σ → k) (G H G' : A)
    (along : G∈(idealOfVars σ k)^m) (contact : H∈Ideal.derivativeIter k (m-1) (Ideal.span {G}))
    (div : Singularity.pointChart j t G=X j^m*G') :
    ∃ H' : A, Singularity.pointChart j t H=X j*H' ∧ H'∈Ideal.derivativeIter k (m-1) (Ideal.span {G'}) := by
  classical
  let J := coordinateIdeal (σ := σ) k Set.univ
  have eqJ : J=idealOfVars σ k := by simp [J,coordinateIdeal,idealOfVars]
  have xj : (X j : A)∈J := X_mem_coordinateIdeal k Set.univ (Set.mem_univ _)
  obtain ⟨U,V,g,h,der,_⟩ := affine_blowup_contact J (IsNoetherian.noetherian _) (X j) xj m pos G H (eqJ ▸ along) contact
  obtain ⟨E,base⟩ := point_chart_presentation j t
  let φ := algebraMap A (affineBlowUpAlgebra J (X j))
  have act (f : A) : E (φ f)=Singularity.pointChart j t f := base f
  change φ G=φ (X j)^m*U at g
  change φ H=φ (X j)*V at h
  have eg := congrArg E g
  simp only [map_mul,map_pow,act,div,Singularity.pointChart_X_self] at eg
  have coef := mul_left_cancel₀ (pow_ne_zero m (MvPolynomial.X_ne_zero j)) eg
  have surf := congrArg E h
  simp only [map_mul,act,Singularity.pointChart_X_self] at surf
  have cert := Ideal.mem_map_of_mem E der
  rw [← Ideal.derivativeIter_map_algEquiv E,Ideal.map_span,Set.image_singleton] at cert
  exact ⟨E V,surf,coef ▸ cert⟩

omit [Fintype σ] in
private theorem point_origin (j : σ) (t : σ → k) (H : A) : constantCoeff (Singularity.pointChart j t H)=constantCoeff H := by
  suffices eq : constantCoeff.comp (Singularity.pointChart j t).toRingHom=constantCoeff from RingHom.congr_fun eq H
  apply MvPolynomial.ringHom_ext
  · intro c; change constantCoeff (Singularity.pointChart j t (C c))=_; exact congrArg constantCoeff ((Singularity.pointChart j t).commutes c)
  · intro l; change constantCoeff (Singularity.pointChart j t (X l))=_
    by_cases h : l=j
    · subst l; rw [Singularity.pointChart_X_self]
    · rw [Singularity.pointChart_X_of_ne t h]; simp

/-- The transformed surface's value on a rational exceptional point is
the old tangent form evaluated at its direction. Its transverse partials
at that point are exactly the corresponding old partials. -/
theorem point_surface_jet (j : σ) (t : σ → k) (H H' : A) (div : Singularity.pointChart j t H=X j*H') :
    constantCoeff H'=∑ l, (if l=j then 1 else t l)*constantCoeff (pderiv l H) ∧
      ∀ l, l≠j → constantCoeff (pderiv l H')=constantCoeff (pderiv l H) := by
  let v (l : σ) : A := if l=j then 1 else X l+C (t l)
  have axis (l : σ) : Singularity.pointChart j t (X l)=X j*v l := by
    by_cases h : l=j
    · subst l; simp [v,Singularity.pointChart_X_self]
    · simp [v,h,Singularity.pointChart_X_of_ne t h]
  have e := Singularity.X_mul_pderiv_pointChart_eq_sum j t H
  simp only [map_mul,axis,mul_assoc,← Finset.mul_sum] at e
  have diff := mul_left_cancel₀ (MvPolynomial.X_ne_zero j) e
  have first := congrArg (constantCoeff : A →+* k) diff
  rw [div] at first
  simp only [pderiv_mul,pderiv_X_self,one_mul,map_add,map_mul,constantCoeff_X,zero_mul,add_zero,map_sum,
    point_origin] at first
  refine ⟨first.trans (Finset.sum_congr rfl fun l _ => ?_),?_⟩
  · by_cases eq : l=j <;> simp [v,eq]
  · intro l ne
    have d := Singularity.pderiv_pointChart_of_ne ne t H
    rw [div,pderiv_mul,pderiv_X_of_ne ne.symm] at d
    simp only [zero_mul,zero_add] at d
    exact (congrArg constantCoeff (mul_left_cancel₀ (MvPolynomial.X_ne_zero j) d)).trans (point_origin j t _)

/-- A full-order point on the contact surface leaves a smooth surface
in the new chart, transverse to the exceptional parameter. -/
theorem smooth_surface_point_successor (j : σ) (t : σ → k) (H H' : A)
    (smooth : ∃ l, constantCoeff (pderiv l H)≠0) (div : Singularity.pointChart j t H=X j*H')
    (origin : constantCoeff H'=0) : ∃ l, l≠j ∧ constantCoeff (pderiv l H')≠0 := by
  obtain ⟨val,rows⟩ := point_surface_jet j t H H' div
  by_contra! h
  have off (l : σ) (ne : l≠j) : constantCoeff (pderiv l H)=0 := (rows l ne).symm.trans (h l ne)
  rw [Finset.sum_eq_single j (by intro l _ ne; rw [off l ne,mul_zero]) (by simp),if_pos rfl,one_mul,origin] at val
  obtain ⟨l,hl⟩ := smooth
  by_cases eq : l=j
  · exact hl (eq ▸ val.symm)
  · exact hl (off l eq)

end Resolution.ContactSurface
