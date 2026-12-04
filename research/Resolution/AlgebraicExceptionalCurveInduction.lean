import research.Resolution.AlgebraicCurveSequenceTermination
import research.Resolution.ExceptionalCurveInduction

/-! Terminating exceptional-curve selection on the scaled monic model
of a regular curve found after algebraic point blowups. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.PlaneBranch MvPowerSeries
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k
local notation "Plane" => Polynomial (Polynomial k)

/-- A persistent rational point path on the borderline mixed cover
reaches a regular algebraic curve. At its scaled model there is a
terminating procedure that treats every order-p exceptional curve prime
on either completed transverse chart by blowing up its regular graph. -/
theorem persistent_borderline_exceptional_curves_terminate (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : A) (ord : (M:S).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    (a : ℕ → k) (m f : ℕ → S) (hm : m 0=(M:S)) (hf : f 0=(F:S))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (h : Plane) (n : ℕ) (V W d z : A),
      let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
      RegularHypersurfacePoint (origin k) h ∧ Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W) ∧
      MvPolynomial.constantCoeff d≠0 ∧ IsMonicCurveChart p (separatedCenter h) (MvPolynomial.X 0) V W d z ∧
      IsMonicCurveChart p (separatedCenter h) (liftPlane k h) V W d z ∧
      TerminatesExceptionalCurves p 0 2 (e ((d^(p-1)*V:A):S)) (e ((d^p*W-z^p+d^(p-1)*V*z:A):S)) := by
  obtain ⟨_,h,_,_,n,_,_,_,_,_,_,root,smooth,regular⟩ :=
    persistent_borderline_regular_curve p M F ord a m f hm hf steps
  obtain ⟨_,V,W,_,d,z,path,lin,_,_,unit,L,B⟩ :=
    point_path_regular_graph_coefficients p M F a m f hm hf steps n h root smooth
  let P := separatedCenter h
  let J := (Ideal.span {X (0:Fin 3),X 2} : Ideal S)
  let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
  have gen : (P.map (algebraMap A S)).map e.toRingHom=J := by
    change ((separatedCenter h).map (algebraMap A S)).map e.toRingHom=J
    rw [separatedCenter_completion]; exact separated_graph_ideal a n h root smooth
  have move (v : A) (l : ℕ) (mem : v∈P^l) : e (v:S)∈J^l := by
    have mapped := Ideal.mem_map_of_mem e.toRingHom (Ideal.mem_map_of_mem (algebraMap A S) mem)
    rwa [Ideal.map_pow,Ideal.map_pow,gen] at mapped
  have hd : d≠0 := fun eq => unit (eq ▸ MvPolynomial.constantCoeff.map_zero)
  have model (w : A) (hw : w∈P) := monic_curve_chart_away p P w V W d z hw hd L B
  have exactOrder : (V:S).order=(p-1:ℕ) := lin ▸ persistent_borderline_linear_order p a m f (hm ▸ ord) steps n
  obtain ⟨I,xi,xj,order,excludes⟩ := point_path_scaled_curve_obstruction p M F V W d z a n path exactOrder unit
  have acc := moving_curve_accessible_of_no_scaling p 0 2 (by decide) _ _ order.le I xi xj excludes
  exact ⟨h,n,V,W,d,z,regular,path,unit,model _ (Ideal.subset_span (Set.mem_insert _ _)),
    model _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))),
    exceptional_curve_induction p 0 2 (by decide) _ _ order.le (move _ _ L) (move _ _ B) acc⟩

end Resolution.ArtinSchreier
