import research.Resolution.AlgebraicOrderPCurve

/-! Algebraization of the cover coordinate on a reduced formal
equimultiple curve whose base ideal already has polynomial generators.
The linear coefficient need only have the required order p−1. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries

/-- Membership of a polynomial in the extension of a polynomial ideal
to the formal neighborhood descends to a principal open at the origin. -/
theorem polynomial_mem_near_origin {k σ : Type*} [Field k] [Fintype σ]
    (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k)
    (hf : (f : MvPowerSeries σ k) ∈ I.map MvPolynomial.coeToMvPowerSeries.ringHom) :
    ∃ c : MvPolynomial σ k, MvPolynomial.constantCoeff c=1 ∧ c*f ∈ I := by
  let R := MvPolynomial σ k
  let m := MvPolynomial.idealOfVars σ k
  let E := (MvPowerSeries.toAdicCompletionAlgEquiv σ k).toRingHom
  have comp : E.comp MvPolynomial.coeToMvPowerSeries.ringHom=algebraMap R (AdicCompletion m R) :=
    RingHom.ext fun a => MvPowerSeries.toAdicCompletion_coe a
  have mem := Ideal.mem_map_of_mem E hf
  rw [Ideal.map_map,comp,show E (f : MvPowerSeries σ k)=_ from RingHom.congr_fun comp f] at mem
  let π := Ideal.Quotient.mk I
  have jets : π f ∈ (⨅ n : ℕ, m^n • ⊤ : Submodule R (R ⧸ I)) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    let h := Ideal.Quotient.mk (m^n)
    let e := (AdicCompletion.evalₐ m n).toRingHom
    have comp' : e.comp (algebraMap R _)=h := RingHom.ext fun a => AdicCompletion.evalₐ_of m n a
    have he := Ideal.mem_map_of_mem e mem
    rw [Ideal.map_map,comp',show e (algebraMap R _ f)=_ from RingHom.congr_fun comp' f] at he
    change f ∈ (I.map h).comap h at he
    rw [Ideal.comap_map_of_surjective h Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,Ideal.mk_ker] at he
    obtain ⟨a,ha,b,hb,ab⟩ := Submodule.mem_sup.mp he
    have image := Ideal.mem_map_of_mem π hb
    rw [← ab,map_add,show π a=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add,Ideal.smul_top_eq_map]
    exact image
  obtain ⟨r,hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff (π f)).mp jets
  have van : MvPolynomial.constantCoeff (r:R)=0 :=
    (show m ≤ RingHom.ker (MvPolynomial.constantCoeff : R →+* k) from
      Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact MvPolynomial.constantCoeff_X k i)) r.2
  refine ⟨1-r,by simp [van],Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change π ((1-(r:R))*f)=0
  rw [map_mul,map_sub,map_one,sub_mul,one_mul]
  exact sub_eq_zero.mpr hr.symm

theorem scaled_mixed_translation_identity {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (M F t d z : R) :
    d^p*F-z^p+d^(p-1)*M*z =
      d^p*(F-t^p+M*t)+(d*t-z)^p-d^(p-1)*M*(d*t-z) := by
  rw [sub_pow_char,mul_pow]
  have pred : d^(p-1)*d=d^p := by rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]
  linear_combination (M*t)*pred

/-- Substituting a fraction with numerator congruent to d*t modulo the
center preserves the required order, after clearing denominators. -/
theorem scaled_mixed_translation_mem {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (I : Ideal R) (M F t d z : R) (linear : M∈I^(p-1)) (constant : F-t^p+M*t∈I^p)
    (same : d*t-z∈I) : d^p*F-z^p+d^(p-1)*M*z∈I^p := by
  have cross := Ideal.mul_mem_mul linear same
  rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero] at cross
  rw [scaled_mixed_translation_identity,mul_assoc (d^(p-1))]
  exact (I^p).sub_mem ((I^p).add_mem ((I^p).mul_mem_left _ constant) (Ideal.pow_mem_pow same p)) ((I^p).mul_mem_left _ cross)

/-- A formal translation for the mixed cover can be replaced by b/d on
a principal open at the origin. The returned polynomial certificate is
in the actual p-th power of the polynomial center ideal. -/
theorem polynomial_mixed_ordinate_descent {k σ : Type*} [Field k] [PerfectField k] [Fintype σ]
    (p : ℕ) [Fact p.Prime] [CharP k p] (I : Ideal (MvPolynomial σ k))
    (M F : MvPolynomial σ k) (t : MvPowerSeries σ k)
    (reduced : (I.map MvPolynomial.coeToMvPowerSeries.ringHom).IsRadical)
    (linear : (M : MvPowerSeries σ k) ∈ (I.map MvPolynomial.coeToMvPowerSeries.ringHom)^(p-1))
    (constant : (F : MvPowerSeries σ k)-t^p+M*t ∈ (I.map MvPolynomial.coeToMvPowerSeries.ringHom)^p) :
    ∃ d b : MvPolynomial σ k, MvPolynomial.constantCoeff d ≠ 0 ∧
      d^(p-1)*M ∈ I^(p-1) ∧ d^p*F-b^p+d^(p-1)*M*b ∈ I^p := by
  let S := MvPowerSeries σ k
  let h := MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := k)
  let J := I.map h
  have hp := (Fact.out : p.Prime).one_lt
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have lin : h M ∈ J^(p-1) := linear
  have con : h F-t^p+h M*t ∈ J^p := constant
  have pure : h F-t^p ∈ J := by
    have eq := J.sub_mem (Ideal.pow_le_self (by omega : p≠0) con)
      (J.mul_mem_right t (Ideal.pow_le_self (by omega : p-1≠0) lin))
    simpa only [add_sub_cancel_right] using eq
  obtain ⟨d,b,unit,old⟩ := Inseparable.polynomial_ordinate_descent p I F t pure
  let u := h d
  let v := h b
  let δ := u*t-v
  have diff : δ ∈ J := by
    have cert := Ideal.mem_map_of_mem h old
    rw [map_sub,map_mul,map_pow,map_pow] at cert
    have small := J.sub_mem cert (J.mul_mem_left (u^p) pure)
    refine reduced ⟨p,?_⟩
    change (u*t-v)^p ∈ J
    rw [sub_pow_char,mul_pow]
    convert small using 1
    dsimp only [u,v]
    ring
  let G := d^p*F-b^p+d^(p-1)*M*b
  have form : h G ∈ J^p := by
    change h (d^p*F-b^p+d^(p-1)*M*b) ∈ J^p
    simp only [map_add,map_sub,map_mul,map_pow]
    exact scaled_mixed_translation_mem p J _ _ t u v lin con diff
  obtain ⟨c,hc,member⟩ := polynomial_mem_near_origin (I^p) G (by rwa [Ideal.map_pow])
  obtain ⟨l,hl,lmem⟩ := polynomial_mem_near_origin (I^(p-1)) M (by rwa [Ideal.map_pow])
  let s := c*l
  have sp (n : ℕ) (pos : 0<n) : c ∣ s^n ∧ l ∣ s^n := by
    exact ⟨(dvd_mul_right c l).trans (dvd_pow_self _ pos.ne'),(dvd_mul_left l c).trans (dvd_pow_self _ pos.ne')⟩
  refine ⟨s*d,s*b,by simp [s,hc,hl,unit],?_,?_⟩
  · obtain ⟨z,hz⟩ := (sp (p-1) (by omega)).2
    rw [mul_pow,hz]
    convert (I^(p-1)).mul_mem_left (z*d^(p-1)) lmem using 1
    ring
  · obtain ⟨z,hz⟩ := (sp p (by omega)).1
    have power : s^(p-1)*s=s^p := by rw [← pow_succ,Nat.sub_one_add_one (by omega : p≠0)]
    have eq : (s*d)^p*F-(s*b)^p+(s*d)^(p-1)*M*(s*b)=s^p*G := by
      simp only [mul_pow,G]
      linear_combination (d^(p-1)*M*b)*power
    rw [eq,hz,mul_comm c z,mul_assoc]
    exact (I^p).mul_mem_left _ member

end Resolution.ArtinSchreier
