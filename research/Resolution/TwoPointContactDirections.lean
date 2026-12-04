import research.Resolution.FullContactPointImprovement
import research.Resolution.PointChartContact

/-! If two coordinate directions occur as initial forms of contact equations,
only one rational point can retain full order above a rational mixed-cover
point. This statement tests arbitrary exceptional primes of each monic chart. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.ContactSurface IsLocalRing MvPolynomial
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k

private theorem linear_contact_in_prime (p : ℕ) [Fact p.Prime] [CharP k p] (g F H : A)
    (contact : H∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g})) (Q : Ideal (Polynomial A)) [Q.IsPrime]
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g F)∈(maximalIdeal (Localization.AtPrime Q))^p) :
    Polynomial.C H∈Q := by
  have hp := (Fact.out : p.Prime).one_lt
  have member := mixed_cover_contact_from_linear p g F _ contact
  change Polynomial.C H∈Ideal.derivativeIter k (((p-1)-1)+1) _ at member
  rw [show ((p-1)-1)+1=p-1 by omega] at member
  exact derivative_contact_at_prime p (by omega) _ _ member Q high

/-- On the centered chart the ratio of a contact direction by the pivot
vanishes at each exceptional prime where the divided cover still has order p. -/
theorem point_contact_direction (p : ℕ) [Fact p.Prime] [CharP k p] (l j : Fin 3) (g g' F' : A)
    (along : g∈(idealOfVars (Fin 3) k)^(p-1))
    (direction : X l∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g}) ⊔ (idealOfVars (Fin 3) k)^2)
    (div : Singularity.pointChart j 0 g=X j^(p-1)*g')
    (Q : Ideal (Polynomial A)) [Q.IsPrime] (exc : Polynomial.C (X j)∈Q)
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g' F')∈(maximalIdeal (Localization.AtPrime Q))^p) :
    j≠l ∧ Polynomial.C (X l)∈Q := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨H,contact,V,rest,sum⟩ := Submodule.mem_sup.mp direction
  obtain ⟨H',s,cert⟩ := polynomial_point_contact (p-1) (by omega) j 0 g H g' along contact div
  obtain ⟨w,rem⟩ := Singularity.exists_pointChart_eq_X_pow_mul (j := j) (t := (0 : Fin 3 → k))
    (Singularity.le_ord_iff_mem_pow.mpr rest)
  let v : A := if l=j then 1 else X l
  have axis : Singularity.pointChart j (0 : Fin 3 → k) (X l : A)=X j*v := by
    by_cases h : l=j
    · subst l; simp [v,Singularity.pointChart_X_self]
    · simp [v,h,Singularity.pointChart_X_of_ne _ h]
  have equality : H'+X j*w=v := by
    apply mul_left_cancel₀ (X_ne_zero j)
    calc
      _=X j*H'+X j^2*w := by ring
      _=_ := by rw [← s,← rem,← map_add,sum,axis]
  let P := Q.comap Polynomial.C
  have hit : H'∈P := linear_contact_in_prime p g' F' H' cert Q high
  have vanish : v∈P := equality ▸ P.add_mem hit (P.mul_mem_right w exc)
  by_cases eq : l=j
  · simp [v,eq,P.one_notMem] at vanish
  · exact ⟨Ne.symm eq,show X l∈P by simpa [v,eq] using vanish⟩

/-- A full-order prime over the base origin is the rational point with this explicit ordinate. -/
theorem prime_at_rational_origin [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (g F : A) (Q : Ideal (Polynomial A)) [Q.IsPrime]
    (base : idealOfVars (Fin 3) k≤Q.comap Polynomial.C)
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g F)∈(maximalIdeal (Localization.AtPrime Q))^p) :
    let r := (frobeniusEquiv k p).symm (-constantCoeff F)
    Q=RingHom.ker (constantCoeff.comp (Polynomial.evalRingHom (C r : A))) := by
  intro r
  let O := RingHom.ker (constantCoeff.comp (Polynomial.evalRingHom (C r : A)))
  let π := (constantCoeff : A →+* k)
  have incl : RingHom.ker π≤Q.comap Polynomial.C :=
    fun f hf => base (Singularity.mem_idealOfVars_iff.mpr hf)
  have maximal := RingHom.ker_isMaximal_of_surjective π (fun b => ⟨C b,by simp [π]⟩)
  have same := maximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance) incl
  have origin : O.comap Polynomial.C=RingHom.ker π := by
    ext x; change constantCoeff ((Polynomial.C x).eval (C r))=0 ↔ π x=0
    rw [Polynomial.eval_C]
  have cg : Polynomial.C g∈Q := linear_contact_in_prime p g F g
    (Ideal.le_derivativeIter (k := k) _ _ (Ideal.mem_span_singleton_self g)) Q high
  have gz : π g=0 := by
    change g∈RingHom.ker π; rw [same]; exact cg
  have qG : coverPolynomial p g F∈Q := (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mp
    (Ideal.pow_le_self (Fact.out : p.Prime).ne_zero high)
  let : O.IsPrime := RingHom.ker_isPrime _
  apply mixed_cover_prime_ext p g F Q O cg qG
  · change g∈O.comap Polynomial.C
    rw [origin]; exact gz
  · change constantCoeff ((coverPolynomial p g F).eval (C r))=0
    change constantCoeff g=0 at gz
    simp only [coverPolynomial,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,map_add,map_sub,map_mul,map_pow,constantCoeff_C,gz,zero_mul,sub_zero]
    rw [show r^p= -constantCoeff F from frobenius_apply_frobeniusEquiv_symm k p _]; simp
  · exact same.symm.trans origin.symm

/-- In coordinates adapted to two independent contact directions, both
corresponding charts lose order. The remaining chart has at most one
full-order exceptional prime, the explicit rational closed point. -/
theorem two_contact_point_fiber [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (axis j : Fin 3) (g g' F' : A) (along : g∈(idealOfVars (Fin 3) k)^(p-1))
    (contacts : ∀ l, l≠axis → X l∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g}) ⊔ (idealOfVars (Fin 3) k)^2)
    (div : Singularity.pointChart j 0 g=X j^(p-1)*g') (Q : Ideal (Polynomial A)) [Q.IsPrime]
    (exc : Polynomial.C (X j)∈Q)
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g' F')∈(maximalIdeal (Localization.AtPrime Q))^p) :
    j=axis ∧ let r := (frobeniusEquiv k p).symm (-constantCoeff F')
      Q=RingHom.ker (constantCoeff.comp (Polynomial.evalRingHom (C r : A))) := by
  have hits (l : Fin 3) (ne : l≠axis) := point_contact_direction p l j g g' F' along (contacts l ne) div Q exc high
  have selected : j=axis := by
    by_contra ne; exact (hits j ne).1 rfl
  refine ⟨selected,prime_at_rational_origin p g' F' Q (Ideal.span_le.mpr ?_) high⟩
  rintro _ ⟨l,rfl⟩
  by_cases eq : l=j
  · exact eq ▸ exc
  · exact (hits l (selected ▸ eq)).2

end Resolution.ArtinSchreier
