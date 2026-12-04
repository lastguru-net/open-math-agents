import research.Resolution.PersistentPointCurveTermination
import research.Resolution.RelativeCurveTermination
import research.Resolution.MovingSectionAccessibility

/-! Termination for the scaled polynomial coefficients used on the two
algebraic charts of the regular curve selected on a borderline path. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.PlaneBranch MvPowerSeries
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k
local notation "Plane" => Polynomial (Polynomial k)

private theorem NoMixedScalingOn.scale_by_unit {R : Type*} [CommRing R] (p : ℕ) (hp : p≠0)
    (J : Ideal R) (M F : R) (h : NoMixedScalingOn p J M F) (u : Rˣ) :
    NoMixedScalingOn p J ((u:R)^(p-1)*M) ((u:R)^p*F) := by
  intro d hd nz b div
  let t := (↑(u⁻¹):R)*b
  have ut : (u:R)*t=b := by simp [t,← mul_assoc]
  have pre : (u:R)^(p-1)*(u:R)=(u:R)^p := by rw [← pow_succ,Nat.sub_one_add_one hp]
  have cmp : (u:R)^p*(F+t^p-M*t)=(u:R)^p*F+b^p-((u:R)^(p-1)*M)*b := by
    rw [← ut,mul_pow]
    linear_combination (M*t)*pre
  have cancel (n : ℕ) (x : R) (v : d^n ∣ (u:R)^n*x) : d^n ∣ x :=
    Ideal.mem_span_singleton.mp ((Ideal.span {d^n}).unit_mul_mem_iff_mem (u.isUnit.pow n) |>.mp
      (Ideal.mem_span_singleton.mpr v))
  exact h d hd nz t ⟨cancel _ _ div.1,cancel _ _ (cmp ▸ div.2)⟩

/-- The linear coefficient on a polynomial point path agrees with the
chosen formal path, independently of all choices of translated ordinates. -/
theorem point_path_linear_coefficient (p : ℕ) (a : ℕ → k) (m f : ℕ → S)
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1)))
    {u v : ℕ × A × A} (path : Relation.ReflTransGen (AlgebraicPointStep p a) u v)
    (old : (u.2.1:S)=m u.1) : (v.2.1:S)=m v.1 := by
  have nx : (X (1:Fin 3):S) ≠ 0 := by
    intro z; have := congrArg (coeff (Finsupp.single (1:Fin 3) 1) : S → k) z; simp at this
  induction path with
  | refl => exact old
  | @tail w v earlier step ih =>
    obtain ⟨index,_,div,_⟩ := step
    obtain ⟨_,linear,_⟩ := rational_line_successor_divisions p (a w.1) _ _ _ _ (steps w.1)
    rw [← ih,← coe_pointChart,div,MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X] at linear
    rw [index]
    exact mul_left_cancel₀ (pow_ne_zero _ nx) linear

/-- Both affine chart equations after inverting the ordinate denominator
use this same pair of scaled coefficients. All their permissible
successive formal curve transforms in the rectified plane terminate. -/
def TerminatesScaledCurve (p : ℕ) (a : ℕ → k) (n : ℕ) (V W d z : A) : Prop :=
  let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
  Acc (fun next old : S × S => IsMixedCurveTransform p 0 2 old next)
    (e ((d^(p-1)*V:A):S),e ((d^p*W-z^p+d^(p-1)*V*z:A):S))

/-- The scaled model carries the same obstruction for every subsequent
chart whose two transverse parameters lie in the chosen prime. -/
theorem point_path_scaled_curve_obstruction (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F V W d z : A) (a : ℕ → k) (n : ℕ)
    (path : Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    (ord : (V:S).order=(p-1:ℕ)) (non : MvPolynomial.constantCoeff d≠0) :
    let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
    let m := e ((d^(p-1)*V:A):S)
    let f := e ((d^p*W-z^p+d^(p-1)*V*z:A):S)
    ∃ J : Ideal S, X (0:Fin 3) ∈ J ∧ X 2 ∈ J ∧ m.order=(p-1:ℕ) ∧ NoMixedScalingOn p J m f := by
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
  obtain ⟨J,pr,x0,x2,off⟩ := exists_transverse_axis_prime (k := k)
  have fixed : e (X 1)=X 1 := by
    rw [branchEquiv_apply,subst_X (branch_hasSubst _ _ _),branchVariable,if_neg (Finset.notMem_erase _ _)]
  have out : X (1:Fin 3) ∉ J.comap e.toRingHom := fun mem => off (fixed ▸ mem : X 1 ∈ J)
  have good := point_path_excludes_scaling p a M F V W n path ord (J.comap e.toRingHom) out
  have nz : constantCoeff (d:S)≠0 := by rw [← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]; exact non
  have du := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr nz)
  have scaled := NoMixedScalingOn.scale_by_unit p (Fact.out : p.Prime).ne_zero _ _ _ good du.unit
  have adapted := NoMixedScalingOn.rectify p e.toRingEquiv J _ _ (-(e (z:S))) scaled
  let V' : A := d^(p-1)*V
  let W' : A := d^p*W-z^p+d^(p-1)*V*z
  have eqV : (V':S)=(d:S)^(p-1)*(V:S) := by simp [V']
  have neg : (-(e (z:S)))^p = -(e (z:S))^p := by
    simpa only [zero_sub,zero_pow (Fact.out : p.Prime).ne_zero] using sub_pow_char (p := p) (0:S) (e (z:S))
  have eqW : e (W':S)=e ((d:S)^p*(W:S))+(-(e (z:S)))^p-e (V':S)*(-(e (z:S))) := by
    have cs (a b : A) : ((a-b:A):S)=(a:S)-(b:S) :=
      map_sub MvPolynomial.coeToMvPowerSeries.ringHom a b
    simp only [W',MvPolynomial.coe_add,cs,MvPolynomial.coe_mul,MvPolynomial.coe_pow,eqV,
      map_add,map_sub,map_mul,map_pow,neg]; ring
  change NoMixedScalingOn p J (e ((d:S)^(p-1)*(V:S))) (e ((d:S)^p*(W:S))+(-(e (z:S)))^p-e ((d:S)^(p-1)*(V:S))*(-(e (z:S)))) at adapted
  rw [← eqV,← eqW] at adapted
  have unit : IsUnit ((d:S)^(p-1)) := du.pow _
  have small : ((d:S)^(p-1)).order=0 := by
    by_contra hn
    exact (isUnit_iff_ne_zero.mp (isUnit_iff_constantCoeff.mp unit)) (order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  have ordV : (e (V':S)).order=(p-1:ℕ) := by
    rw [branchEquiv_apply,branch_order (other (1:Fin 3)) 1 (Finset.notMem_erase _ _),eqV,order_mul,small,zero_add,ord]
  exact ⟨J,x0,x2,ordV,adapted⟩

theorem point_path_scaled_curve_termination (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F V W d z : A) (a : ℕ → k) (n : ℕ)
    (path : Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    (ord : (V:S).order=(p-1:ℕ)) (non : MvPolynomial.constantCoeff d≠0) :
    TerminatesScaledCurve p a n V W d z := by
  obtain ⟨J,x0,x2,order,obstruction⟩ := point_path_scaled_curve_obstruction p M F V W d z a n path ord non
  exact borderline_curve_accessible_of_no_scaling p 0 2 (by decide) _ _ order.le J x0 x2 obstruction

/-- For either fixed chart of the scaled algebraic equation, the centers
may move by arbitrary formal functions of the remaining coordinates. -/
theorem point_path_scaled_section_termination (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F V W d z : A) (a : ℕ → k) (n : ℕ)
    (path : Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    (ord : (V:S).order=(p-1:ℕ)) (non : MvPolynomial.constantCoeff d≠0) :
    let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
    let model : S × S := (e ((d^(p-1)*V:A):S),e ((d^p*W-z^p+d^(p-1)*V*z:A):S))
    Acc (fun next old => IsSectionCurveTransform p (0:Fin 3) 2 old next) model ∧
      Acc (fun next old => IsSectionCurveTransform p (2:Fin 3) 0 old next) model := by
  obtain ⟨J,x0,x2,_,obstruction⟩ := point_path_scaled_curve_obstruction p M F V W d z a n path ord non
  exact ⟨section_curve_accessible p 0 2 (by decide) _ _ J x0 x2 obstruction,
    section_curve_accessible p 2 0 (by decide) _ _ J x2 x0 obstruction⟩

/-- The selected regular curve has two algebraic monic charts, with at
most one full-order prime over the point on each. The corresponding
scaled equation in the rectified coordinates admits only terminating
sequences of permissible rational curve transforms on either chart. -/
theorem persistent_borderline_curve_models_terminate (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : A) (ord : (M:S).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    (a : ℕ → k) (m f : ℕ → S) (hm : m 0=(M:S)) (hf : f 0=(F:S))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (g h : Plane) (n : ℕ) (V W d z : A),
      let G := coverPolynomial p V W
      let H := ordinateCurveIdeal (separatedCenter h) d z
      Prime g ∧ Relation.ReflTransGen (DirectedStep a) (0,g) (n,h) ∧ RegularHypersurfacePoint (origin k) h ∧
        Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W) ∧ MvPolynomial.constantCoeff d≠0 ∧
        Polynomial.C d^p*G∈H^p ∧ IsMonicCurveChart p (separatedCenter h) (MvPolynomial.X 0) V W d z ∧
        IsMonicCurveChart p (separatedCenter h) (liftPlane k h) V W d z ∧
        HasSingleFullOrderPrime p H (MvPolynomial.X 0) d G ∧ HasSingleFullOrderPrime p H (liftPlane k h) d G ∧
        TerminatesScaledCurve p a n V W d z := by
  obtain ⟨g,h,n,V,W,d,z,prime,graph,regular,path,non,along,_,_,models,left,right⟩ :=
    persistent_borderline_algebraic_curve_fiber_and_models p M F ord a m f hm hf steps
  have eq : (V:S)=m n := point_path_linear_coefficient p a m f steps path hm.symm
  have linear := persistent_borderline_linear_order p a m f (hm ▸ ord) steps n
  exact ⟨g,h,n,V,W,d,z,prime,graph,regular,path,non,along,models.1,models.2,left,right,
    point_path_scaled_curve_termination p M F V W d z a n path (eq ▸ linear) non⟩

/-- Termination allows an arbitrary new formal section, a change between
the two transverse charts, and an ordinate translation at every step. -/
def TerminatesMovingSections (p : ℕ) (a : ℕ → k) (n : ℕ) (V W d z : A) : Prop :=
  let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
  Acc (fun next old : S × S => IsMovingCurveTransform p 0 2 old next)
    (e ((d^(p-1)*V:A):S),e ((d^p*W-z^p+d^(p-1)*V*z:A):S))

theorem point_path_scaled_moving_termination (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F V W d z : A) (a : ℕ → k) (n : ℕ)
    (path : Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    (ord : (V:S).order=(p-1:ℕ)) (non : MvPolynomial.constantCoeff d≠0) :
    TerminatesMovingSections p a n V W d z := by
  obtain ⟨J,x0,x2,order,obstruction⟩ := point_path_scaled_curve_obstruction p M F V W d z a n path ord non
  exact moving_curve_accessible_of_no_scaling p 0 2 (by decide) _ _ order.le J x0 x2 obstruction

/-- On a persistent borderline point path, the regular algebraic curve
admits two monic charts. Their common scaled coefficients admit only
finite sequences of the moving-section transforms. -/
theorem persistent_borderline_moving_curve_models_terminate (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : A) (ord : (M:S).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    (a : ℕ → k) (m f : ℕ → S) (hm : m 0=(M:S)) (hf : f 0=(F:S))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (h : Plane) (n : ℕ) (V W d z : A),
      RegularHypersurfacePoint (origin k) h ∧
      Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W) ∧ MvPolynomial.constantCoeff d≠0 ∧
      IsMonicCurveChart p (separatedCenter h) (MvPolynomial.X 0) V W d z ∧
      IsMonicCurveChart p (separatedCenter h) (liftPlane k h) V W d z ∧
      TerminatesMovingSections p a n V W d z := by
  obtain ⟨_,h,n,V,W,d,z,_,_,regular,path,non,_,_,_,models,_,_⟩ :=
    persistent_borderline_algebraic_curve_fiber_and_models p M F ord a m f hm hf steps
  have eq := point_path_linear_coefficient p a m f steps path hm.symm
  have linear := persistent_borderline_linear_order p a m f (hm ▸ ord) steps n
  exact ⟨h,n,V,W,d,z,regular,path,non,models.1,models.2,
    point_path_scaled_moving_termination p M F V W d z a n path (eq ▸ linear) non⟩

end Resolution.ArtinSchreier
