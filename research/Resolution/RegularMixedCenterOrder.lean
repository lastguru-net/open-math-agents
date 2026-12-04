import research.Resolution.PersistentPlaneCurveSeparation
import research.Resolution.SeparatedGraphIdeal
import research.Resolution.AlgebraicMixedCurveBlowup

/-! The separated curve is still equimultiple for the transformed mixed
cover. When the terminal cover has polynomial coefficients its ordinate
and the order certificates descend to a neighborhood of the point. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.PlaneBranch MvPowerSeries
variable {k : Type*} [Field k]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k
local notation "Plane" => Polynomial (Polynomial k)

/-- The base center cut out by the plane and the lifted strict-transform equation. -/
def separatedCenter (h : Polynomial (Polynomial k)) : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {MvPolynomial.X 0,liftPlane k h}

theorem separatedCenter_completion (h : Plane) :
    (separatedCenter h).map (algebraMap Poly Series)=Ideal.span {X (0:Fin 3),((liftPlane k h : Poly):Series)} := by
  rw [separatedCenter,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  change Ideal.span {((MvPolynomial.X (0:Fin 3):Poly):Series),_}=_
  rw [MvPolynomial.coe_X]; rfl

/-- At every separated point, the ordinary powers of the completed
algebraic center contain both translated mixed coefficients. -/
theorem separated_center_order (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ → k)
    (m f : ℕ → Series) (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1)))
    (n : ℕ) (h : Plane) (root : onGraph (lineGraph a n) h=0) (smooth : h∉(origin k)^2) :
    let I := (separatedCenter h).map (algebraMap Poly Series)
    I.IsPrime ∧ m n∈I^(p-1) ∧ ∃ t : Series, f n-t^p+m n*t∈I^p := by
  let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
  let I := (separatedCenter h).map (algebraMap Poly Series)
  let J := Ideal.span {X (0:Fin 3),X 2} (α := Series)
  have gen : I.map e.toRingHom=J := by
    change ((separatedCenter h).map (algebraMap Poly Series)).map e.toRingHom=J
    rw [separatedCenter_completion]; exact separated_graph_ideal a n h root smooth
  let swap := renameEquiv k (Equiv.swap (1:Fin 3) 2)
  have axes : (coordinateCurveIdeal k).map swap.toRingHom=J := by
    rw [coordinateCurveIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    change Ideal.span {swap (X 0),swap (X 1)}=J
    simp [swap,renameEquiv_apply,Equiv.swap_apply_of_ne_of_ne,J]
  let : J.IsPrime := axes ▸ Ideal.map_isPrime_of_equiv swap.toRingEquiv
  have back : J.comap e.toRingHom=I := by rw [← gen]; exact I.comap_map_of_bijective _ e.bijective
  have prime : I.IsPrime := back ▸ (inferInstance : (J.comap e.toRingHom).IsPrime)
  obtain ⟨b,curves⟩ := rational_mixed_curve_center p a m f steps
  have ⟨lin,con⟩ : HasCurveCenterOrder p 2 (e (m n)) (e (f n)+(b n)^p-e (m n)*b n) := (curves n).2
  have Jid : Ideal.span (X '' (insert (2:Fin 3) (({0} : Finset (Fin 3)) : Set (Fin 3))))=J := by
    simp [J,Set.image_insert_eq,Set.image_singleton,Set.pair_comm]
  rw [Jid] at lin con
  have reflect (r : ℕ) (g : Series) (mem : e g∈J^r) : g∈I^r := by
    apply (Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)).mp
    rw [Ideal.map_pow]
    change e g∈(I.map e.toRingHom)^r
    rwa [gen]
  let t := -(e.symm (b n))
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have neg : (-(b n))^p = -(b n)^p := by
    simpa only [zero_sub,zero_pow (Fact.out : p.Prime).ne_zero] using sub_pow_char (p := p) (0:Series) (b n)
  refine ⟨prime,reflect _ _ lin,t,reflect _ _ ?_⟩
  simpa only [t,map_sub,map_add,map_pow,map_mul,map_neg,AlgEquiv.apply_symm_apply,neg,
    sub_neg_eq_add,mul_neg,← sub_eq_add_neg] using con

/-- The selected sequence reaches a regular algebraic curve with an
equimultiple center on the transformed formal cover. Any polynomial
presentation of the terminal coefficients admits polynomial certificates
on an open neighborhood of that point. -/
theorem persistent_borderline_permissible_curve (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    (a : ℕ → k) (m f : ℕ → Series) (hm : m 0=(M:Series)) (hf : f 0=(F:Series))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (g h : Plane) (n : ℕ), let I := (separatedCenter h).map (algebraMap Poly Series)
      Prime g ∧ Relation.ReflTransGen (DirectedStep a) (0,g) (n,h) ∧
      RegularHypersurfacePoint (origin k) h ∧ I.IsPrime ∧ m n∈I^(p-1) ∧
      (∃ t : Series, f n-t^p+m n*t∈I^p) ∧ ∀ (V W : Poly), m n=(V:Series) → f n=(W:Series) →
        ∃ d z : Poly, MvPolynomial.constantCoeff d≠0 ∧ d^(p-1)*V∈(separatedCenter h)^(p-1) ∧
          d^p*W-z^p+d^(p-1)*V*z∈(separatedCenter h)^p := by
  obtain ⟨g,h,_,_,n,pr,_,_,_,_,path,root,smooth,regular⟩ :=
    persistent_borderline_regular_curve p M F ord a m f hm hf steps
  obtain ⟨ip,lin,t,con⟩ := separated_center_order p a m f steps n h root smooth
  refine ⟨g,h,n,pr,path,regular,ip,lin,⟨t,con⟩,fun V W hv hw => ?_⟩
  rw [hv] at lin con
  rw [hw] at con
  exact polynomial_mixed_ordinate_descent p (separatedCenter h) V W t ip.isRadical lin con

end Resolution.ArtinSchreier
