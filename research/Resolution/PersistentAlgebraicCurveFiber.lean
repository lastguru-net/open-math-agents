import research.Resolution.AlgebraicCurveChartPrime
import research.Resolution.AlgebraicRegularCurveBlowup
import research.Resolution.AlgebraicCurveCoverChart

/-! A persistent borderline rational point path reaches a regular
algebraic curve whose two polynomial blowup charts each have at most
one full-order prime over the selected point. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.PlaneBranch AlgebraicGeometry MvPowerSeries IsLocalRing
universe u
variable {k : Type u} [Field k]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k
local notation "Plane" => Polynomial (Polynomial k)

private theorem axes_le_maximal : (Ideal.span {X (0:Fin 3),X 2} : Ideal Series) ≤ maximalIdeal Series := by
  rw [maximalIdeal_eq_span_range_X]
  apply Ideal.span_mono
  rintro _ (rfl | h)
  · exact Set.mem_range_self _
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact Set.mem_range_self _

/-- At every stage of a persistent borderline point sequence the order
of the linear coefficient is still exactly p-1. -/
theorem persistent_borderline_linear_order (p : ℕ) [Fact p.Prime] [CharP k p]
    (a : ℕ → k) (m f : ℕ → Series) (ord : (m 0).order=(p-1:ℕ))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∀ n, (m n).order=(p-1:ℕ) := by
  obtain ⟨_,curves⟩ := rational_mixed_curve_center p a m f steps
  let e (n : ℕ) := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
  have lower (n : ℕ) : (p-1:ℕ) ≤ (m n).order := by
    have mem : e n (m n)∈(Ideal.span {X 0,X 2})^(p-1) := by
      simpa only [e,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,Set.pair_comm (X (2:Fin 3)) (X 0)] using (curves n).2.1
    have bound := Ideal.pow_right_mono axes_le_maximal (p-1) mem
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at bound
    simpa only [e,branchEquiv_apply,branch_order (other (1:Fin 3)) 1 (Finset.notMem_erase _ _)] using bound
  intro n
  induction n with
  | zero => exact ord
  | succ n ih =>
    obtain ⟨_,div,_⟩ := rational_line_successor_divisions p (a n) _ _ _ _ (steps n)
    exact le_antisymm (order_point_transform_le 1 (lineDirection (a n)) _ _ _ ih div) (lower _)

/-- Scaled polynomial coefficients at a regular graph on a rational
point path. Their orders along the curve hold in ordinary ideal powers,
before passage to the two affine blowup charts. -/
theorem point_path_regular_graph_coefficients (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : Poly) (a : ℕ → k) (m f : ℕ → Series) (hm : m 0=(M:Series)) (hf : f 0=(F:Series))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1)))
    (n : ℕ) (h : Plane) (root : onGraph (lineGraph a n) h=0) (smooth : h∉(origin k)^2) :
    let P := separatedCenter h
    (P.map (algebraMap Poly Series)).IsPrime ∧ ∃ (V W : Poly) (s : Series) (d z : Poly),
      Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W) ∧
      (V:Series)=m n ∧ (W:Series)=f n+s^p-m n*s ∧ constantCoeff s=0 ∧ MvPolynomial.constantCoeff d≠0 ∧
      d^(p-1)*V ∈ P^(p-1) ∧ d^p*W-z^p+d^(p-1)*V*z∈P^p := by
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  let P := separatedCenter h
  obtain ⟨ip,ml,r,fc⟩ := separated_center_order p a m f steps n h root smooth
  obtain ⟨V,W,s,path,lin,rep,zero⟩ := algebraic_rational_point_path p a m f M F hm hf steps n
  have adj : (W:Series)-(s+r)^p+(V:Series)*(s+r)∈(P.map (algebraMap Poly Series))^p := by
    rw [rep,lin,add_pow_char]
    convert fc using 1
    ring
  obtain ⟨d,z,unit,L,A⟩ := polynomial_mixed_ordinate_descent p P V W (s+r) ip.isRadical (lin ▸ ml) adj
  exact ⟨ip,V,W,s,d,z,path,lin,rep,zero,unit,L,A⟩

/-- The regular equimultiple curve reached by the algebraic point charts
gives a blowup covered by two base charts. In each polynomial ambient
chart the fiber over the origin contains at most one full-order prime,
which is rational if it occurs. On D(d) both charts on the cover are
again monic mixed equations over the corresponding blowup charts of the base. -/
theorem persistent_borderline_algebraic_curve_fiber_and_models (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    (a : ℕ → k) (m f : ℕ → Series) (hm : m 0=(M:Series)) (hf : f 0=(F:Series))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (g h : Plane) (n : ℕ) (V W d z : Poly),
      let G := coverPolynomial p V W
      let H := ordinateCurveIdeal (separatedCenter h) d z
      let π := AdjoinRoot.mk G
      let base : Set (AdjoinRoot G) := {AdjoinRoot.of G (MvPolynomial.X 0),AdjoinRoot.of G (liftPlane k h)}
      let I := Ideal.span (insert (π (Polynomial.C d*Polynomial.X+Polynomial.C z)) base)
      Prime g ∧ Relation.ReflTransGen (DirectedStep a) (0,g) (n,h) ∧ RegularHypersurfacePoint (origin k) h ∧
        Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W) ∧ MvPolynomial.constantCoeff d≠0 ∧
        Polynomial.C d^p*G∈H^p ∧ H.map π=I ∧
        (∀ x : affineBlowUp I, ∃ r : base, x ∈ (affineBlowUp.chart I ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩).opensRange) ∧
        (IsMonicCurveChart p (separatedCenter h) (MvPolynomial.X 0) V W d z ∧
          IsMonicCurveChart p (separatedCenter h) (liftPlane k h) V W d z) ∧
        HasSingleFullOrderPrime p H (MvPolynomial.X 0) d G ∧ HasSingleFullOrderPrime p H (liftPlane k h) d G := by
  obtain ⟨g,h,_,_,n,pr,_,_,_,_,path,root,smooth,regular⟩ :=
    persistent_borderline_regular_curve p M F ord a m f hm hf steps
  obtain ⟨ip,V,W,s,d,z,charts,lin,rep,zero,unit,L,A⟩ :=
    point_path_regular_graph_coefficients p M F a m f hm hf steps n h root smooth
  let P := separatedCenter h
  let P' := P.map (algebraMap Poly Series)
  let J := (Ideal.span {X (0:Fin 3),X 2} : Ideal Series)
  let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun i => lineDirection (a i)) n)
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  obtain ⟨along,image,cover⟩ := mixed_curve_blowup Poly p V W (MvPolynomial.X 0) (liftPlane k h) d z L A
  have hd : d≠0 := fun eq => unit (eq ▸ MvPolynomial.constantCoeff.map_zero)
  have model (w : Poly) (hw : w∈P) := monic_curve_chart_away p P w V W d z hw hd L A
  refine ⟨g,h,n,V,W,d,z,pr,path,regular,charts,unit,along,image,cover,
    ⟨model _ (Ideal.subset_span (Set.mem_insert _ _)),
      model _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩,?_⟩
  have im : P'.map e.toRingHom=J := by
    change ((separatedCenter h).map (algebraMap Poly Series)).map e.toRingHom=J
    rw [separatedCenter_completion]; exact separated_graph_ideal a n h root smooth
  let : P'.IsPrime := ip
  have radical : J.IsRadical := (im ▸ Ideal.map_isPrime_of_equiv (I := P') e.toRingEquiv).isRadical
  obtain ⟨b,curves⟩ := rational_mixed_curve_center p a m f steps
  have ⟨linear,constant⟩ : HasCurveCenterOrder p 2 (e (m n)) (e (f n)+(b n)^p-e (m n)*b n) := (curves n).2
  have axes : Ideal.span (X '' (insert (2:Fin 3) (({0} : Finset (Fin 3)) : Set (Fin 3))))=J := by
    simp [J,Set.image_insert_eq,Set.image_singleton,Set.pair_comm]
  rw [axes] at linear constant
  let t := b n-e s
  have ht : constantCoeff t=0 := by
    obtain ⟨v,hv⟩ := (curves n).1
    simp [t,hv,series_equiv_constant,zero]
  have translated : e (W:Series)+t^p-e (V:Series)*t∈J^p := by
    rw [rep,lin,map_sub,map_add,map_pow,map_mul]
    convert constant using 1
    dsimp [t]
    rw [sub_pow_char]; ring
  have ov : (e (V:Series)).order=(p-1:ℕ) := by
    rw [lin]; dsimp only [e]; rw [branchEquiv_apply,branch_order (other (1:Fin 3)) 1 (Finset.notMem_erase _ _)]
    exact persistent_borderline_linear_order p a m f (hm ▸ ord) steps n
  have chart (w : Poly) (i l : Fin 3) (il : i ≠ l) (axes : (Ideal.span {X l,X i} : Ideal Series)=J)
      (hw : w∈P) (assoc : Associated (e (w:Series)) (X l)) :
      HasSingleFullOrderPrime p (ordinateCurveIdeal P d z) w d (coverPolynomial p V W) := by
    apply algebraic_curve_chart_prime p e P V W w d z t i l il hw unit ht assoc A along _ (axes ▸ radical) ov
    · rwa [axes,lin]
    · rwa [axes]
    · rw [← Ideal.map_map,axes]; exact im
  constructor
  · apply chart _ 2 0 (by decide) rfl (Ideal.subset_span (Set.mem_insert _ _))
    rw [MvPolynomial.coe_X,show e (X 0)=X 0 from rational_line_fixes_zero a n]
  · apply chart _ 0 2 (by decide) (by rw [Set.pair_comm])
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact separated_graph_associated a n h root smooth

/-- The regular equimultiple curve reached by the algebraic point charts
gives a blowup covered by two base charts. In each polynomial ambient
chart the fiber over the origin contains at most one full-order prime,
which is rational if it occurs. -/
theorem persistent_borderline_algebraic_curve_fiber (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    (a : ℕ → k) (m f : ℕ → Series) (hm : m 0=(M:Series)) (hf : f 0=(F:Series))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (g h : Plane) (n : ℕ) (V W d z : Poly),
      let G := coverPolynomial p V W
      let H := ordinateCurveIdeal (separatedCenter h) d z
      let π := AdjoinRoot.mk G
      let base : Set (AdjoinRoot G) := {AdjoinRoot.of G (MvPolynomial.X 0),AdjoinRoot.of G (liftPlane k h)}
      let I := Ideal.span (insert (π (Polynomial.C d*Polynomial.X+Polynomial.C z)) base)
      Prime g ∧ Relation.ReflTransGen (DirectedStep a) (0,g) (n,h) ∧ RegularHypersurfacePoint (origin k) h ∧
        Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W) ∧ MvPolynomial.constantCoeff d≠0 ∧
        Polynomial.C d^p*G∈H^p ∧ H.map π=I ∧
        (∀ x : affineBlowUp I, ∃ r : base, x ∈ (affineBlowUp.chart I ⟨r,Ideal.subset_span (Set.mem_insert_of_mem _ r.2)⟩).opensRange) ∧
        HasSingleFullOrderPrime p H (MvPolynomial.X 0) d G ∧ HasSingleFullOrderPrime p H (liftPlane k h) d G := by
  obtain ⟨g,h,n,V,W,d,z,pr,path,reg,charts,unit,along,image,cover,_,left,right⟩ :=
    persistent_borderline_algebraic_curve_fiber_and_models p M F ord a m f hm hf steps
  exact ⟨g,h,n,V,W,d,z,pr,path,reg,charts,unit,along,image,cover,left,right⟩

end Resolution.ArtinSchreier
