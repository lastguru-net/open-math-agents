import research.Resolution.SmoothPlaneGraphFactor
import research.Resolution.RationalBranchGraph

/-! A nonsingular strict transform of the algebraic plane equation
generates the selected branch after completion. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.PlaneBranch MvPowerSeries
variable {k : Type*} [Field k]
local notation "Series" => MvPowerSeries (Fin 3) k
local notation "Poly" => MvPolynomial (Fin 3) k
local notation "Plane" => Polynomial (Polynomial k)
local notation "S" => PowerSeries k

/-- View the plane equation in the original coordinates x₁,x₂. -/
def liftPlane (k : Type*) [Field k] : Polynomial (Polynomial k) →+* MvPolynomial (Fin 3) k :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 2)

private def axisHom : S →+* Series := (substAlgHom (R := k)
  (hasSubst_of_constantCoeff_zero (a := fun _ : Unit => (X (1:Fin 3):Series)) (by simp))).toRingHom

private theorem axis_eq (w : S) : axisHom w=axisSeries (1:Fin 3) w :=
  substAlgHom_apply _ _

private theorem axis_X : axisHom (PowerSeries.X:S)=X (1:Fin 3) := by
  rw [axis_eq]; unfold axisSeries
  exact subst_X (hasSubst_of_constantCoeff_zero (by simp)) ()

private theorem axis_C (r : k) : axisHom (PowerSeries.C r)=C r := by
  rw [axis_eq]; unfold axisSeries
  exact subst_C r

private theorem axis_constant (w : S) : constantCoeff (axisHom w)=PowerSeries.constantCoeff w := by
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const w,map_add,map_mul,axis_X,axis_C]
  simp

private def lineChange (a : ℕ → k) (n : ℕ) : Series ≃ₐ[k] Series :=
  branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)

private theorem lineChange_one (a : ℕ → k) (n : ℕ) : lineChange a n (X 1)=X 1 := by
  rw [lineChange,branchEquiv_apply,subst_X (branch_hasSubst _ _ _),branchVariable,if_neg (by decide)]

private theorem lineChange_two (a : ℕ → k) (n : ℕ) :
    lineChange a n (X 2)=X 2+axisHom (lineGraph a n) := by
  rw [lineChange,branchEquiv_apply,subst_X (branch_hasSubst _ _ _),branchVariable,if_pos (by decide),
    lineGraph,map_mul,axis_X,axis_eq]
  rfl

private def evaluated (b : S) : Polynomial S →+* Series :=
  Polynomial.eval₂RingHom axisHom (X 2+axisHom b)

private theorem scalar_part (b : S) (zero : PowerSeries.constantCoeff b=0) (v : Polynomial S) :
    constantCoeff (evaluated b v)=PowerSeries.constantCoeff (v.coeff 0) := by
  let f := (constantCoeff : Series →+* k).comp (evaluated b)
  let g := (PowerSeries.constantCoeff : S →+* k).comp (Polynomial.constantCoeff : Polynomial S →+* S)
  change f v=g v
  apply RingHom.congr_fun (f := f) (g := g)
  apply Polynomial.ringHom_ext
  · intro w
    simp [f,g,evaluated,axis_constant]
  · simp [f,g,evaluated,axis_constant,zero]

private theorem lift_compatibility (a : ℕ → k) (n : ℕ) (g : Plane) :
    lineChange a n ((liftPlane k g : Poly):Series)=
      evaluated (lineGraph a n) (g.map Polynomial.coeToPowerSeries.ringHom) := by
  let l := (lineChange a n).toRingHom.comp ((algebraMap Poly Series).comp (liftPlane k))
  let r := (evaluated (lineGraph a n)).comp (Polynomial.mapRingHom Polynomial.coeToPowerSeries.ringHom)
  change l g=r g
  apply RingHom.congr_fun (f := l) (g := r)
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro u
      change lineChange a n ((liftPlane k (Polynomial.C (Polynomial.C u)) : Poly):Series)=_
      simp only [liftPlane,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,MvPolynomial.coe_C]
      change lineChange a n (C u)=evaluated _ ((Polynomial.C (Polynomial.C u)).map _)
      rw [Polynomial.map_C,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C]
      simp only [evaluated,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,axis_C]
      exact (lineChange a n).commutes u
    · change lineChange a n ((liftPlane k (Polynomial.C Polynomial.X) : Poly):Series)=_
      simp only [liftPlane,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,MvPolynomial.coe_X]
      change lineChange a n (X 1)=evaluated _ ((Polynomial.C Polynomial.X).map _)
      rw [Polynomial.map_C,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]
      simp only [evaluated,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,axis_X,lineChange_one]
  · change lineChange a n ((liftPlane k Polynomial.X : Poly):Series)=_
    simp only [liftPlane,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,MvPolynomial.coe_X]
    change lineChange a n (X 2)=evaluated _ (Polynomial.X.map _)
    rw [Polynomial.map_X]; simpa [evaluated] using lineChange_two a n

/-- The selected regular curve equation becomes the second transverse
coordinate times a unit in the completed local ring. -/
theorem separated_graph_associated (a : ℕ → k) (n : ℕ) (g : Plane) (root : onGraph (lineGraph a n) g=0)
    (smooth : g∉(origin k)^2) :
    let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
    Associated (e ((liftPlane k g : Poly):Series)) (X 2) := by
  let b := lineGraph a n
  let e := lineChange a n
  obtain ⟨v,factor,non⟩ := smooth_graph_factor g b (lineGraph_constant a n) root smooth
  have unit : IsUnit (evaluated b v) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
    rw [scalar_part b (lineGraph_constant a n)]; exact non))
  have lc := lift_compatibility a n g
  rw [factor,map_mul,map_sub] at lc
  have linear : evaluated b Polynomial.X-evaluated b (Polynomial.C b)=X 2 := by simp [evaluated]
  change e ((liftPlane k g : Poly):Series)=(evaluated b Polynomial.X-evaluated b (Polynomial.C b))*evaluated b v at lc
  rw [linear] at lc
  change Associated (e ((liftPlane k g : Poly):Series)) (X 2)
  rw [lc]
  exact associated_mul_unit_left _ _ unit

/-- The rectifying change takes the completed ideal of the regular
algebraic plane curve exactly to the coordinate-axis ideal. -/
theorem separated_graph_ideal (a : ℕ → k) (n : ℕ) (g : Plane) (root : onGraph (lineGraph a n) g=0)
    (smooth : g∉(origin k)^2) :
    let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
    (Ideal.span {X (0:Fin 3),((liftPlane k g : Poly):Series)}).map e.toRingHom=Ideal.span {X 0,X 2} := by
  let e := lineChange a n
  have assoc : Associated (e ((liftPlane k g : Poly):Series)) (X 2) := separated_graph_associated a n g root smooth
  obtain ⟨u,eu⟩ := assoc.symm
  change (Ideal.span {X (0:Fin 3),((liftPlane k g : Poly):Series)}).map e.toRingHom=_
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  change Ideal.span {e (X 0),e ((liftPlane k g : Poly):Series)}=_
  rw [show e (X 0)=X 0 from rational_line_fixes_zero a n,← eu,Ideal.span_insert,
    Ideal.span_singleton_mul_right_unit u.isUnit]
  exact (Ideal.span_insert _ _).symm

end Resolution.ArtinSchreier
