import research.Resolution.MixedOrdinateAlgebraization
import research.Resolution.RationalMixedCurveCenter
import research.Resolution.CoordinateCurvePrime

/-! Polynomial equations for the equimultiple curve of a persistent
mixed point sequence when the linear coefficient is divisible by the
p-th power of the fixed transverse parameter and the prepared constant
coefficient has order p. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable Resolution.PointTransform Matrix
open scoped Matrix
variable {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Series" => MvPowerSeries (Fin 3) k
local notation "Poly" => MvPolynomial (Fin 3) k

/-- Turn the formal center in straightened parameters into a polynomial
center with a certificate for both coefficients on a principal open. -/
theorem algebraize_mixed_curve_center (M F : Poly) (ord : (prepared p (F : Series)).order=p)
    (divides : MvPolynomial.X (0:Fin 3)^p ∣ M) (e : Series ≃ₐ[k] Series) (fixed : e (X 0)=X 0)
    (b : Series) (along : HasCurveCenterOrder p 2 (e (M:Series)) (e (F:Series)+b^p-e (M:Series)*b)) :
    ∃ (P Q d z : Poly), linearRow (P:Series) ⨯₃ linearRow (Q:Series) ≠ 0 ∧
      Ideal.span {(P:Series),(Q:Series)}=(Ideal.span {X (0:Fin 3),X 2}).map e.symm.toRingHom ∧
      MvPolynomial.constantCoeff d ≠ 0 ∧ d^(p-1)*M ∈ Ideal.span {P,Q}^(p-1) ∧
        d^p*F-z^p+d^(p-1)*M*z ∈ Ideal.span {P,Q}^p := by
  let J := Ideal.span {X (0:Fin 3),X 2} (α := Series)
  let x := e.symm (X 0)
  let y := e.symm (X 2)
  let I := Ideal.span {x,y}
  have image : J.map e.symm.toRingHom=I := by
    dsimp only [J]
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]; rfl
  have xeq : x=X 0 := e.symm_apply_eq.mpr fixed.symm
  have xmem : X (0:Fin 3) ∈ I := xeq ▸ (Ideal.subset_span (by simp) : x ∈ I)
  obtain ⟨m,hm⟩ := divides
  have Mhigh : (M : Series) ∈ I^p := by
    rw [hm,MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X]
    exact (I^p).mul_mem_right _ (Ideal.pow_mem_pow xmem p)
  have Jid : Ideal.span (X '' (insert (2:Fin 3) (({0} : Finset (Fin 3)) : Set (Fin 3)))) = J := by
    simp [J,Set.image_insert_eq,Set.image_singleton,Set.pair_comm]
  have strong := along.2
  rw [Jid] at strong
  have moved := Ideal.mem_map_of_mem e.symm.toRingHom strong
  rw [Ideal.map_pow,image] at moved
  change e.symm (e (F:Series)+b^p-e (M:Series)*b) ∈ I^p at moved
  simp only [map_sub,map_add,map_pow,map_mul,AlgEquiv.symm_apply_apply] at moved
  let t := -(e.symm b)
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have tp : t^p = -(e.symm b)^p := by
    simpa only [zero_sub,zero_pow (Fact.out : p.Prime).ne_zero] using sub_pow_char (p := p) (0:Series) (e.symm b)
  have mixed : (F:Series)-t^p+M*t ∈ I^p := by
    rw [tp,sub_neg_eq_add]; simpa only [t,mul_neg,← sub_eq_add_neg] using moved
  have pure : (F:Series)-t^p ∈ I^p := by
    simpa only [add_sub_cancel_right] using (I^p).sub_mem mixed ((I^p).mul_mem_right t Mhigh)
  have origin (j : Fin 3) : constantCoeff (e.symm (X j))=0 := by
    by_contra nz
    have unit := (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr nz)).map e.toRingHom
    change IsUnit (e (e.symm (X j))) at unit
    rw [e.apply_symm_apply,isUnit_iff_constantCoeff,constantCoeff_X] at unit
    exact not_isUnit_zero unit
  obtain ⟨P,Q,ind,all⟩ := polynomial_equimultiple_ideal p F ord
  have gen := all x y t (origin _) (origin _) pure
  let H := Ideal.span {P,Q}
  have extend : H.map MvPolynomial.coeToMvPowerSeries.ringHom = I := by
    dsimp only [H]
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    exact gen
  let swap := renameEquiv k (Equiv.swap (1:Fin 3) 2)
  have axes : (coordinateCurveIdeal k).map swap.toRingHom=J := by
    rw [coordinateCurveIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    change Ideal.span {swap (X 0),swap (X 1)}=J
    simp [swap,renameEquiv_apply,Equiv.swap_apply_of_ne_of_ne,J]
  have jp : J.IsPrime := axes ▸ Ideal.map_isPrime_of_equiv swap.toRingEquiv
  have ip : I.IsPrime := image ▸ Ideal.map_isPrime_of_equiv e.symm.toRingEquiv
  obtain ⟨d,z,unit,lin,con⟩ := polynomial_mixed_ordinate_descent p H M F t
    (extend ▸ ip.isRadical) (extend ▸ Ideal.pow_le_pow_right (by omega : p-1≤p) Mhigh) (extend ▸ mixed)
  exact ⟨P,Q,d,z,ind,gen.trans image.symm,unit,lin,con⟩

/-- For these polynomial mixed covers, infinite rational point blowups
produce an algebraic equimultiple curve in the original coordinates. -/
theorem rational_mixed_algebraic_curve (M F : Poly) (ord : (prepared p (F : Series)).order=p)
    (divides : MvPolynomial.X (0:Fin 3)^p ∣ M)
    (m f : ℕ → Series) (initialM : m 0=(M:Series)) (initialF : f 0=(F:Series)) (a : ℕ → k)
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ P Q d z : Poly, linearRow (P:Series) ⨯₃ linearRow (Q:Series) ≠ 0 ∧
      MvPolynomial.constantCoeff P=0 ∧ MvPolynomial.constantCoeff Q=0 ∧ MvPolynomial.constantCoeff d ≠ 0 ∧
      d^(p-1)*M ∈ Ideal.span {P,Q}^(p-1) ∧ d^p*F-z^p+d^(p-1)*M*z ∈ Ideal.span {P,Q}^p := by
  let T := other (1:Fin 3)
  let u := tails (fun n => lineDirection (a n)) 0
  let e := branchEquiv T 1 (Finset.notMem_erase _ _) u
  obtain ⟨b,curves⟩ := rational_mixed_curve_center p a m f steps
  have center : HasCurveCenterOrder p 2 (e (m 0)) (e (f 0)+(b 0)^p-e (m 0)*b 0) := (curves 0).2
  rw [initialM,initialF] at center
  have zero : u 0=0 := by
    apply PowerSeries.ext
    intro n
    simp [u,tails,directionTail,lineDirection]
  have fixed : e (X 0)=X 0 := by
    rw [branchEquiv_apply,subst_X (branch_hasSubst _ _ _),branchVariable,if_pos (by decide),zero]
    have hv : HasSubst (fun _ : Unit => X (R := k) (1:Fin 3)) := hasSubst_of_constantCoeff_zero (by simp)
    rw [axisSeries,← substAlgHom_apply (R := k) hv,map_zero,mul_zero,add_zero]
  obtain ⟨P,Q,d,z,ind,gen,unit,lin,con⟩ := algebraize_mixed_curve_center p M F ord divides e fixed (b 0) center
  have inside : (Ideal.span {X (0:Fin 3),X 2} : Ideal Series) ≤ RingHom.ker (constantCoeff : Series →+* k) := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | h)
    · exact constantCoeff_X _
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact constantCoeff_X _
  have atOrigin (v : Poly) (mem : (v : Series) ∈ Ideal.span {(P:Series),(Q:Series)}) : MvPolynomial.constantCoeff v=0 := by
    rw [gen] at mem
    obtain ⟨w,hw,eq⟩ := (Ideal.mem_map_iff_of_surjective _ e.symm.surjective).mp mem
    have wz : constantCoeff w=0 := inside hw
    have non : ¬IsUnit w := by rw [isUnit_iff_constantCoeff,wz]; exact not_isUnit_zero
    change e.symm w=(v:Series) at eq
    by_contra nz
    have unit : IsUnit (v:Series) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
      rw [← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]; exact nz))
    exact non (by rw [← eq] at unit; simpa using unit.map e.toRingHom)
  exact ⟨P,Q,d,z,ind,atOrigin P (Ideal.subset_span (by simp)),atOrigin Q (Ideal.subset_span (by simp)),unit,lin,con⟩

end Resolution.ArtinSchreier
