import research.Resolution.GenericMixedCurveCenter
import research.Resolution.RationalBranchGraph
import research.Resolution.CoordinateCurvePrime

/-! A persistent rational line sequence yields a formal plane branch
whose algebraic contraction supports an equimultiple generic point. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable Resolution.PointTransform
variable {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k

omit [PerfectField k] in
/-- Undoing the formal parameter and ordinate changes gives a single
prime in the original coordinates containing the fixed plane equation. -/
theorem persistent_rational_formal_curve_on_graph (a : ℕ → k) (m f : ℕ → Series)
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (I : Ideal Series) (_ : I.IsPrime), I ≤ RingHom.ker (branchGraphMap a) ∧ X (0:Fin 3)∈I ∧ ¬ I ≤ Ideal.span {X 0} ∧ (∃ x y : Series, I=Ideal.span {x,y}) ∧
      m 0∈I^(p-1) ∧ ∃ t : Series, f 0-t^p+m 0*t∈I^p := by
  let T := other (1:Fin 3)
  let e := branchEquiv T 1 (Finset.notMem_erase _ _) (tails (fun n => lineDirection (a n)) 0)
  let J := Ideal.span {X (0:Fin 3),X 2} (α := Series)
  let I := J.map e.symm.toRingHom
  let swap := renameEquiv k (Equiv.swap (1:Fin 3) 2)
  have axes : (coordinateCurveIdeal k).map swap.toRingHom=J := by
    rw [coordinateCurveIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    change Ideal.span {swap (X 0),swap (X 1)}=J
    simp [swap,renameEquiv_apply,Equiv.swap_apply_of_ne_of_ne,J]
  let : J.IsPrime := axes ▸ Ideal.map_isPrime_of_equiv swap.toRingEquiv
  have ip : I.IsPrime := Ideal.map_isPrime_of_equiv e.symm.toRingEquiv
  have fixed : e.symm (X 0)=X 0 := e.symm_apply_eq.mpr (rational_line_fixes_zero a 0).symm
  have xmem : X (0:Fin 3)∈I := fixed ▸ Ideal.mem_map_of_mem e.symm.toRingHom
    (Ideal.subset_span (by simp) : X (0:Fin 3)∈J)
  have proper : ¬ I ≤ Ideal.span {X 0} := by
    intro le
    have mem := le (Ideal.mem_map_of_mem e.symm.toRingHom (Ideal.subset_span (by simp) : X (2:Fin 3)∈J))
    have div := map_dvd e (Ideal.mem_span_singleton.mp mem)
    change e (X 0) ∣ e (e.symm (X 2)) at div
    rw [e.apply_symm_apply,rational_line_fixes_zero a 0] at div
    have z := X_dvd_iff.mp div (Finsupp.single (2:Fin 3) 1) (by simp)
    simp at z
  have gen : I=Ideal.span {e.symm (X 0),e.symm (X 2)} := by
    dsimp only [I,J]; rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]; rfl
  obtain ⟨b,curves⟩ := rational_mixed_curve_center p a m f steps
  have ⟨lin,con⟩ : HasCurveCenterOrder p 2 (e (m 0)) (e (f 0)+(b 0)^p-e (m 0)*b 0) := (curves 0).2
  have Jid : Ideal.span (X '' (insert (2:Fin 3) (({0} : Finset (Fin 3)) : Set (Fin 3)))) = J := by
    simp [J,Set.image_insert_eq,Set.image_singleton,Set.pair_comm]
  rw [Jid] at lin con
  have ml := Ideal.mem_map_of_mem e.symm.toRingHom lin
  have fc := Ideal.mem_map_of_mem e.symm.toRingHom con
  rw [Ideal.map_pow] at ml fc
  change e.symm (e (m 0))∈I^(p-1) at ml
  change e.symm (e (f 0)+(b 0)^p-e (m 0)*b 0)∈I^p at fc
  simp only [map_sub,map_add,map_pow,map_mul,AlgEquiv.symm_apply_apply] at ml fc
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  let t := -(e.symm (b 0))
  have tp : t^p = -(e.symm (b 0))^p := by
    simpa only [zero_sub,zero_pow (Fact.out : p.Prime).ne_zero] using sub_pow_char (p := p) (0:Series) (e.symm (b 0))
  refine ⟨I,ip,rectified_curve_vanishes a,xmem,proper,⟨_,_,gen⟩,ml,t,?_⟩
  rw [tp,sub_neg_eq_add]; simpa only [t,mul_neg,← sub_eq_add_neg] using fc

omit [PerfectField k] in
/-- In the original parameters the curve prime contains the fixed plane equation. -/
theorem persistent_rational_formal_curve (a : ℕ → k) (m f : ℕ → Series)
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (I : Ideal Series) (_ : I.IsPrime), X (0:Fin 3)∈I ∧ ¬ I ≤ Ideal.span {X 0} ∧ (∃ x y : Series, I=Ideal.span {x,y}) ∧
      m 0∈I^(p-1) ∧ ∃ t : Series, f 0-t^p+m 0*t∈I^p := by
  obtain ⟨I,ip,_,rest⟩ := persistent_rational_formal_curve_on_graph p a m f steps
  exact ⟨I,ip,rest⟩

omit [PerfectField k] in
/-- The order conditions in the original formal coordinates. -/
theorem persistent_rational_formal_prime (a : ℕ → k) (m f : ℕ → Series)
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (I : Ideal Series) (_ : I.IsPrime), X (0:Fin 3)∈I ∧ (∃ x y : Series, I=Ideal.span {x,y}) ∧
      m 0∈I^(p-1) ∧ ∃ t : Series, f 0-t^p+m 0*t∈I^p := by
  obtain ⟨I,ip,xmem,_,gen,along⟩ := persistent_rational_formal_curve p a m f steps
  exact ⟨I,ip,xmem,gen,along⟩

/-- An infinite rational line sequence for a normal polynomial borderline
cover determines a plane prime of the polynomial base. At its generic
point both orders hold for an ordinate in the algebraic local ring. -/
theorem persistent_borderline_generic_curve (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    (a : ℕ → k) (m f : ℕ → Series) (hm : m 0=(M:Series)) (hf : f 0=(F:Series))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (I : Ideal Series) (_ : I.IsPrime), let P := I.under Poly
      let D := Localization.AtPrime P
      MvPolynomial.X (0:Fin 3)∈P ∧ algebraMap Poly D M ∈ IsLocalRing.maximalIdeal D^(p-1) ∧
        ∃ u : D, algebraMap Poly D F-u^p+algebraMap Poly D M*u∈IsLocalRing.maximalIdeal D^p := by
  obtain ⟨I,ip,xmem,gen,lin,t,con⟩ := persistent_rational_formal_prime p a m f steps
  rw [hm] at lin con
  rw [hf] at con
  refine ⟨I,ip,?_,generic_borderline_curve_center p M F ord I gen t lin con⟩
  change ((MvPolynomial.X (0:Fin 3) : Poly) : Series)∈I
  rwa [MvPolynomial.coe_X]

end Resolution.ArtinSchreier
