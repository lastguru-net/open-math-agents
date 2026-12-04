import research.Resolution.RegularMixedCenterOrder
import research.Resolution.AlgebraicMixedPointPath

/-! A persistent borderline rational point sequence admits a finite
algebraic point-chart presentation ending at an actual algebraic
equimultiple curve blowup with a regular base curve at the chosen point. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.PlaneBranch AlgebraicGeometry
variable {k : Type*} [Field k]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k
local notation "Plane" => Polynomial (Polynomial k)

/-- The polynomial substitution on a mixed chart pulls the old cover
equation back to the full exceptional p-th power times the new equation. -/
theorem algebraic_point_equation (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ → k)
    (n j : ℕ) (M F V W : Poly) (step : AlgebraicPointStep p a (n,M,F) (j,V,W)) :
    ∃ c : k, let χ := Singularity.pointChart 1 (lineDirection (a n))
      let y := MvPolynomial.X (1:Fin 3) (R := k)
      let z := Polynomial.C y*(Polynomial.X-Polynomial.C (MvPolynomial.C c))
      ((coverPolynomial p M F).map χ.toRingHom).comp z=Polynomial.C y^p*coverPolynomial p V W := by
  obtain ⟨_,c,lin,con⟩ := step
  refine ⟨c,?_⟩
  let y := MvPolynomial.X (1:Fin 3) (R := k)
  let χ := Singularity.pointChart 1 (lineDirection (a n))
  change χ M=y^(p-1)*V at lin
  change χ F=y^p*(W+MvPolynomial.C c^p-V*MvPolynomial.C c) at con
  have pred : (Polynomial.C y:Polynomial Poly)^(p-1)*Polynomial.C y=Polynomial.C y^p := by
    rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]
  let : CharP Poly p := charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 3) k) p
  let : CharP (Polynomial Poly) p := charP_of_injective_ringHom Polynomial.C_injective p
  change ((coverPolynomial p M F).map χ.toRingHom).comp
    (Polynomial.C y*(Polynomial.X-Polynomial.C (MvPolynomial.C c)))=Polynomial.C y^p*coverPolynomial p V W
  simp only [coverPolynomial,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_mul,Polynomial.map_C,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,lin,con,
    Polynomial.add_comp,Polynomial.sub_comp,Polynomial.pow_comp,Polynomial.X_comp,Polynomial.mul_comp,Polynomial.C_comp,
    map_pow,map_mul,map_add,map_sub,mul_pow,sub_pow_char]
  linear_combination -(Polynomial.C V*(Polynomial.X-Polynomial.C (MvPolynomial.C c)))*pred

/-- The selected algebraic point charts reach a regular equimultiple plane
center. Its equation and ordinate are polynomial on d ≠ 0, and the two
base charts cover the blowup of the corresponding ideal on the cover. -/
theorem persistent_borderline_algebraic_blowup (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    (a : ℕ → k) (m f : ℕ → Series) (hm : m 0=(M:Series)) (hf : f 0=(F:Series))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (g h : Plane) (n : ℕ) (V W d z : Poly) (s : Series),
      let G := coverPolynomial p V W
      let π := AdjoinRoot.mk G
      let H := ordinateCurveIdeal (separatedCenter h) d z
      let base : Set (AdjoinRoot G) := {AdjoinRoot.of G (MvPolynomial.X 0),AdjoinRoot.of G (liftPlane k h)}
      let I := Ideal.span (insert (π (Polynomial.C d*Polynomial.X+Polynomial.C z)) base)
      Prime g ∧ Relation.ReflTransGen (DirectedStep a) (0,g) (n,h) ∧ RegularHypersurfacePoint (origin k) h ∧
        Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W) ∧ (V:Series)=m n ∧
        (W:Series)=f n+s^p-m n*s ∧ MvPowerSeries.constantCoeff s=0 ∧ MvPolynomial.constantCoeff d≠0 ∧
        d^(p-1)*V∈(separatedCenter h)^(p-1) ∧ d^p*W-z^p+d^(p-1)*V*z∈(separatedCenter h)^p ∧
        Polynomial.C d^p*G∈H^p ∧ H.map π=I ∧ ∀ x : affineBlowUp I, ∃ r : base,
          x ∈ (affineBlowUp.chart I ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩).opensRange := by
  obtain ⟨g,h,n,pr,path,reg,ip,ml,⟨t,fc⟩,_⟩ :=
    persistent_borderline_permissible_curve p M F ord a m f hm hf steps
  obtain ⟨V,W,s,charts,lin,rep,zero⟩ := algebraic_rational_point_path p a m f M F hm hf steps n
  let J := (separatedCenter h).map (algebraMap Poly Series)
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have adjusted : (W:Series)-(s+t)^p+(V:Series)*(s+t)∈J^p := by
    rw [rep,lin,add_pow_char]
    convert fc using 1
    ring
  obtain ⟨d,z,unit,L,A⟩ := polynomial_mixed_ordinate_descent p (separatedCenter h) V W (s+t)
    ip.isRadical (lin ▸ ml) adjusted
  refine ⟨g,h,n,V,W,d,z,s,pr,path,reg,charts,lin,rep,zero,unit,L,A,?_⟩
  exact mixed_curve_blowup Poly p V W (MvPolynomial.X 0) (liftPlane k h) d z L A

end Resolution.ArtinSchreier
