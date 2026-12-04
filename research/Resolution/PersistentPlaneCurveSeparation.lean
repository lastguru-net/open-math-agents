import research.Resolution.AlgebraicBorderlinePlaneCurve
import research.Resolution.PlaneCenterCoordinates
import research.Resolution.PlaneGraphPointPath

/-! The algebraic equimultiple plane curve of a persistent borderline
mixed cover has a regular strict transform along the very same sequence
of rational point directions. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.PlaneBranch
variable {k : Type*} [Field k]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k
local notation "Plane" => Polynomial (Polynomial k)

private theorem plane_graph_comparison (a : ℕ → k) :
    (branchGraphMap a).comp (algebraMap Poly Series)=(onGraph (lineGraph a 0)).comp (restrictPlane k) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,restrict_C,onGraph_C,Polynomial.coe_C]
    change branchGraphMap a ((MvPolynomial.C r : Poly) : Series)=_
    rw [MvPolynomial.coe_C,branchGraph_C]
  · intro i
    simp only [RingHom.comp_apply,restrict_vars]
    change branchGraphMap a ((MvPolynomial.X i : Poly) : Series)=_
    rw [MvPolynomial.coe_X,branchGraph_X]
    fin_cases i
    · exact (map_zero _).symm
    · exact Polynomial.coe_X.symm.trans (onGraph_C _ _).symm
    · exact (onGraph_X _).symm

/-- Starting with the original polynomial equations, along a finite
prefix of the prescribed slopes the strict transform of their algebraic
equimultiple plane center has a regular local ring at the selected point. -/
theorem persistent_borderline_regular_curve (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    (a : ℕ → k) (m f : ℕ → Series) (hm : m 0=(M:Series)) (hf : f 0=(F:Series))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (g h : Plane) (d z : Poly) (n : ℕ), let P := (Ideal.span {g}).comap (restrictPlane k)
      Prime g ∧ P.height=2 ∧ MvPolynomial.constantCoeff d≠0 ∧ M∈P^(p-1) ∧
        d^p*F-z^p+d^(p-1)*M*z∈P^p ∧ Relation.ReflTransGen (DirectedStep a) (0,g) (n,h) ∧
        onGraph (lineGraph a n) h=0 ∧ h∉(origin k)^2 ∧ RegularHypersurfacePoint (origin k) h := by
  obtain ⟨P,pr,graph,height,plane,_,d,z,unit,lin,con⟩ :=
    persistent_borderline_plane_curve_on_graph p M F ord a m f hm hf steps
  rw [plane_graph_comparison a] at graph
  obtain ⟨g,prime,eq,root⟩ := center_equation_on_graph P height plane _ graph
  obtain ⟨n,h,path,res⟩ := finite_regular_point_on_path a (lineGraph a) (lineGraph_constant a) (lineGraph_step a) 0 g
    root (derivative_ne_zero_of_prime p g prime _ (lineGraph_constant a 0) root)
  refine ⟨g,h,d,z,n,prime,eq ▸ height,unit,eq ▸ lin,eq ▸ con,path,res⟩

end Resolution.ArtinSchreier
