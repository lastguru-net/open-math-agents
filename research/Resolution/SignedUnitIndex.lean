import research.Resolution.GeneralPointOrdinate

/-! The limiting signed-to-ordinary transition produces the actual coefficient
of unit index in Cossart–Piltant Corollary 6.12. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k k' : Type*} [Field k] [Field k']

/-- The order on the completed exceptional line is the third exponent of a
nonzero coefficient, for any choice of its power-series parameter. -/
theorem point_series_order_coefficient {S : Type*} [CommRing S] [IsLocalRing S]
    (c : PowerSeries k ≃+* S) (F : MvPowerSeries (Fin 3) k) (i m n : ℕ)
    (ord : IsGreatest {r : ℕ | coeff (planeIndex i m) (pointSeriesEquiv c F) ∈ maximalIdeal S^r} n) :
    coeff (spaceIndex i m n) F ≠ 0 := by
  let f := coeff (planeIndex i m) (collectThirdVariable F)
  have scalar : coeff (planeIndex i m) (pointSeriesEquiv c F)=c f := rfl
  have maxEq := map_maximalIdeal_of_surjective c.toRingHom c.surjective
  have mem (r : ℕ) : c f ∈ maximalIdeal S^r ↔ PowerSeries.X^r ∣ f := by
    calc c f ∈ maximalIdeal S^r ↔ f ∈ maximalIdeal (PowerSeries k)^r := by
           rw [← maxEq,← Ideal.map_pow]; exact Ideal.apply_mem_of_equiv_iff
         _ ↔ _ := by rw [PowerSeries.maximalIdeal_eq_span_X,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  rw [scalar] at ord
  have eval (t : ℕ) : PowerSeries.coeff t f = coeff (spaceIndex i m t) F := by
    change PowerSeries.coeff t (PowerSeries.mk (fun v => coeff (spaceIndex i m v) F))=_
    rw [PowerSeries.coeff_mk]
  intro zero
  have vanish := PowerSeries.X_pow_dvd_iff.mp ((mem n).mp ord.1)
  have next : PowerSeries.X^(n+1) ∣ f := PowerSeries.X_pow_dvd_iff.mpr (fun z hz => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with lt|rfl
    · exact vanish z lt
    · exact (eval z).trans zero)
  have bad : n+1 ≤ n := ord.2 ((mem (n+1)).mpr next)
  omega

/-- After an actual change of coefficient field and preparation of the cover,
the row inequalities hold at a nonzero coefficient of its new formal equation. -/
theorem mixed_point_ordinate_coefficient (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (point : Polynomial k → Prop)
    (step : IsMixedPointOver p M F M' F' point) (prep : IsPolyhedronPrepared p M F) (prep' : IsPolyhedronPrepared p M' F')
    (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e e' : ℝ) (rear : ∀ a, coeff a M ≠ 0 → D ≤ exponentPoint (p-1) a 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ h : ℤ, (p:ℝ)*(d+e)=h)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1) (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D)
    (next : ∀ x ∈ polyhedron p M' F', D+(D+d+e-1)+e' ≤ x 0+x 1+x 2) :
    let Q := projectedRegion (polyhedron p M F) D d e
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)
    let β := sInf (faceOrdinates Q (sInf (Prod.fst '' Q)))
    let R := projectedRegion (polyhedron p M' F') D (D+d+e-1) e'
    let A := sInf (Prod.fst '' R)
    let β' := sInf (faceOrdinates R A)
    A=B-1 ∧ ∃ (P : Polynomial k), Irreducible P ∧ point P ∧ ∃ i m l n : ℕ, coeff (spaceIndex i m n) F' ≠ 0 ∧ (l:ℝ)=p*D-i ∧
      ((m:ℝ)-p*(D+d+e-1))/l=A ∧ ChartRowEstimate p e e' P.natDegree β β' l n ∧
        ((∀ x ∈ polyhedron p M F, e ≤ x 2) → ¬ P ∣ Polynomial.X → (n:ℝ) ≤ 1+l*projectedWidth Q/P.natDegree) ∧
        (n:ℝ) ≤ p*e+l*(B-sInf (Prod.fst '' Q)) ∧ B-sInf (Prod.fst '' Q) ≤ β := by
  intro Q B β R A β'
  obtain ⟨g,h,lin,con,all⟩ := general_point_chart_coefficients p M F prep om of' D d e rear integral offset axis total slice e'
  obtain ⟨P,irr,atPoint,c,z,smaller,actual,series⟩ := step.realizes_series g h lin con
    (fun t => polyhedron_subset_of_prepared p M' F' t prep')
  have low := section_bddBelow_of_total D (D+d+e-1) e' (B-1) next
  obtain ⟨first,i,m,l,n,ord,leq,abscissa,row,width,fine,gap⟩ := all P irr z smaller (by simpa only [actual] using low)
  have aa : A=B-1 := by simpa only [actual] using first.csInf_eq
  refine ⟨aa,P,irr,atPoint,i,m,l,n,point_series_order_coefficient c F' i m n ?_,leq,abscissa.trans aa.symm,?_,fun bounds off => width ⟨bounds,off⟩,fine,gap⟩
  · simpa only [series] using ord
  · simpa only [actual] using row

/-- At the signed ordinate one, attainment of ordinary ordinate two forces
index one, exceptional order two, and a nonzero term on the new vertical face. -/
theorem signed_to_ordinary_unit_index (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsMixedPointSuccessor p M F M' F' q) (prep : IsPolyhedronPrepared p M F) (prep' : IsPolyhedronPrepared p M' F')
    (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d : ℝ) (rear : ∀ a, coeff a M ≠ 0 → D ≤ exponentPoint (p-1) a 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ h : ℤ, (p:ℝ)*(d+1/p)=h)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1) (total : ∀ x ∈ polyhedron p M F, D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D)
    (next : ∀ x ∈ polyhedron p M' F', D+(D+d+1/p-1)+0 ≤ x 0+x 1+x 2) :
    let Q := projectedRegion (polyhedron p M F) D d (1/p)
    let R := projectedRegion (polyhedron p M' F') D (D+d+1/p-1) 0
    let A := sInf (Prod.fst '' R)
    sInf (faceOrdinates Q (sInf (Prod.fst '' Q)))=1 → sInf (faceOrdinates R A)=2 →
      ∃ i m : ℕ, p*D-i=1 ∧ coeff (spaceIndex i m 2) F' ≠ 0 ∧ (m:ℝ)-p*(D+d+1/p-1)=A := by
  intro Q R A old new
  obtain ⟨_,_,_,_,i,m,l,n,active,leq,abscissa,⟨lp,cap,size,_⟩,_⟩ := mixed_point_ordinate_coefficient p M F M' F' _ step prep prep' om of'
    D d (1/p) 0 rear integral offset axis total slice next
  have pp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [new,mul_zero,sub_zero] at cap
  rw [old,mul_one_div_cancel pp,mul_one] at size
  have c := (le_div_iff₀ (show (0:ℝ)<l by exact_mod_cast lp)).mp cap
  have upper : l ≤ 1 := by exact_mod_cast (show (l:ℝ) ≤ 1 by linarith only [c,size])
  have lone : l=1 := by omega
  subst l
  have two : n=2 := by exact_mod_cast (show (n:ℝ)=2 by push_cast at size c; linarith only [c,size])
  subst n
  exact ⟨i,m,by simpa only [Nat.cast_one] using leq.symm,active,by simpa only [Nat.cast_one,div_one] using abscissa⟩

/-- After leaving a three-component point of width one, ordinary ordinate
two also forces a genuine unit-index coefficient on the vertical face. -/
theorem off_axis_unit_index (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [CharP k' p]
    (M F : MvPowerSeries (Fin 3) k) (M' F' : MvPowerSeries (Fin 3) k') (q : ℕ)
    (step : IsMixedPointOver p M F M' F' (fun P => P.natDegree=q ∧ ¬ P ∣ Polynomial.X))
    (prep : IsPolyhedronPrepared p M F) (prep' : IsPolyhedronPrepared p M' F')
    (om : ((p-1:ℕ):ℕ∞) ≤ M.order) (of' : (p:ℕ∞) ≤ F.order)
    (D d e : ℝ) (rear : ∀ a, coeff a M ≠ 0 → D ≤ exponentPoint (p-1) a 0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ h : ℤ, (p:ℝ)*(d+e)=h)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2) (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D)
    (next : ∀ x ∈ polyhedron p M' F', D+(D+d+e-1)+0 ≤ x 0+x 1+x 2) :
    let Q := projectedRegion (polyhedron p M F) D d e
    let R := projectedRegion (polyhedron p M' F') D (D+d+e-1) 0
    let A := sInf (Prod.fst '' R)
    projectedWidth Q ≤ 1 → sInf (faceOrdinates R A)=2 →
      ∃ i m : ℕ, p*D-i=1 ∧ coeff (spaceIndex i m 2) F' ≠ 0 ∧ (m:ℝ)-p*(D+d+e-1)=A := by
  intro Q R A width new
  obtain ⟨_,P,irr,⟨_,off⟩,i,m,l,n,active,leq,abscissa,⟨lp,cap,_⟩,estimate,_⟩ :=
    mixed_point_ordinate_coefficient p M F M' F' _ step prep prep' om of' D d e 0 rear integral offset
      (fun x hx => (bounds x hx).1) total slice next
  have ncap := estimate (fun x hx => (bounds x hx).2) off
  have positive : (0:ℝ)<P.natDegree := by exact_mod_cast irr.natDegree_pos
  have low : (1:ℝ) ≤ P.natDegree := by exact_mod_cast irr.natDegree_pos
  have size : (n:ℝ) ≤ 1+l := by
    apply ncap.trans (add_le_add_right _ 1)
    exact (div_le_iff₀ positive).mpr (mul_le_mul_of_nonneg_left (width.trans low) (Nat.cast_nonneg l))
  rw [new,mul_zero,sub_zero] at cap
  have c := (le_div_iff₀ (show (0:ℝ)<l by exact_mod_cast lp)).mp cap
  have upper : l ≤ 1 := by exact_mod_cast (show (l:ℝ) ≤ 1 by linarith only [c,size])
  have lone : l=1 := by omega
  subst l
  have two : n=2 := by exact_mod_cast (show (n:ℝ)=2 by push_cast at size c; linarith only [c,size])
  subst n
  exact ⟨i,m,by simpa only [Nat.cast_one] using leq.symm,active,by simpa only [Nat.cast_one,div_one] using abscissa⟩

end Resolution.ArtinSchreier
