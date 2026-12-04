import research.Resolution.RationalMixedCurveCenter
import research.Resolution.MohFormalChart
import Mathlib.Algebra.MvPolynomial.Division

/-! Every finite prefix of a rational mixed point sequence starting from
polynomials has polynomial chart equations. Its formal cleaning differs
from those equations by an ordinate translation vanishing at the point. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries
variable {k : Type*} [Field k]
local notation "Series" => MvPowerSeries (Fin 3) k
local notation "Poly" => MvPolynomial (Fin 3) k

private theorem divide_polynomial {σ : Type*} (i : σ) (r : ℕ) (g : MvPolynomial σ k)
    (w : MvPowerSeries σ k) (eq : (g : MvPowerSeries σ k)=X i^r*w) :
    ∃ h : MvPolynomial σ k, g=MvPolynomial.X i^r*h ∧ (h : MvPowerSeries σ k)=w := by
  classical
  have div : X i^r ∣ (g : MvPowerSeries σ k) := ⟨w,eq⟩
  have pdiv : MvPolynomial.X i^r ∣ g := by
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_one_dvd_iff_modMonomial_eq_zero]
    ext d
    by_cases le : Finsupp.single i r ≤ d
    · simp [MvPolynomial.coeff_modMonomial_of_le _ le]
    · rw [MvPolynomial.coeff_modMonomial_of_not_le _ le,MvPolynomial.coeff_zero,← MvPolynomial.coeff_coe]
      exact X_pow_dvd_iff.mp div d (lt_of_not_ge (fun h => le (Finsupp.single_le_iff.mpr h)))
  obtain ⟨h,hh⟩ := pdiv
  have eq' := congrArg (fun q : MvPolynomial σ k => (q : MvPowerSeries σ k)) hh
  simp only [MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X] at eq'
  have nz : (X i : MvPowerSeries σ k)≠0 := by
    intro z; have zz := congrArg (coeff (Finsupp.single i 1) : MvPowerSeries σ k → k) z; simp at zz
  exact ⟨h,hh,mul_left_cancel₀ (pow_ne_zero _ nz) (eq'.symm.trans eq)⟩

private theorem point_divides (a : k) (s : Series) (zero : constantCoeff s=0) :
    X (1:Fin 3) ∣ subst (pointVariable 1 (lineDirection a)) s := by
  let v := pointVariable (1:Fin 3) (lineDirection a)
  let φ := (substAlgHom (R := k) (point_hasSubst 1 (lineDirection a))).toRingHom
  have all : Ideal.span (Set.range (X : Fin 3 → Series)) ≤ (Ideal.span {X (1:Fin 3)}).comap φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    change X 1 ∣ substAlgHom (point_hasSubst 1 (lineDirection a)) (X i : Series)
    rw [substAlgHom_apply,subst_X (point_hasSubst _ _)]
    by_cases hi : i=1 <;> simp [pointVariable,hi]
  have mem := all (mem_span_range_X_of_constantCoeff_eq_zero zero)
  change φ s∈Ideal.span {X (1:Fin 3)} at mem
  rw [Ideal.mem_span_singleton] at mem
  exact (substAlgHom_apply (point_hasSubst 1 (lineDirection a)) s) ▸ mem

/-- An algebraic point transform uses the prescribed base direction and
a constant translation of the divided cover ordinate. -/
def AlgebraicPointStep (p : ℕ) (a : ℕ → k) (u v : ℕ × Poly × Poly) : Prop :=
  v.1=u.1+1 ∧ ∃ c : k,
    Singularity.pointChart 1 (lineDirection (a u.1)) u.2.1=MvPolynomial.X 1^(p-1)*v.2.1 ∧
    Singularity.pointChart 1 (lineDirection (a u.1)) u.2.2=MvPolynomial.X 1^p*
      (v.2.2+MvPolynomial.C c^p-v.2.1*MvPolynomial.C c)

private theorem next_polynomial_point (p : ℕ) [Fact p.Prime] [CharP k p] (a : k) (V W : Poly)
    (m f m' f' s : Series) (linear : (V:Series)=m) (rep : (W:Series)=f+s^p-m*s)
    (center : constantCoeff s=0) (step : IsRationalLineSuccessor p a m f m' f') :
    ∃ (V' W' : Poly) (s' : Series) (c : k),
      Singularity.pointChart 1 (lineDirection a) V=MvPolynomial.X 1^(p-1)*V' ∧
      Singularity.pointChart 1 (lineDirection a) W=MvPolynomial.X 1^p*(W'+MvPolynomial.C c^p-V'*MvPolynomial.C c) ∧
      (V':Series)=m' ∧ (W':Series)=f'+s'^p-m'*s' ∧ constantCoeff s'=0 := by
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  let v := pointVariable (1:Fin 3) (lineDirection a)
  let φ := substAlgHom (R := k) (point_hasSubst 1 (lineDirection a))
  have pull (q : Poly) : ((Singularity.pointChart 1 (lineDirection a) q : Poly):Series)=φ (q:Series) :=
    (coe_pointChart _ _ q).trans (substAlgHom_apply _ _).symm
  obtain ⟨t,ml,fc⟩ := rational_line_successor_divisions p a m f m' f' step
  obtain ⟨l,hl⟩ := point_divides a s center
  have apply (q : Series) : φ q=subst v q := substAlgHom_apply _ _
  rw [← apply] at ml fc hl
  obtain ⟨V',hV,lv⟩ := divide_polynomial 1 (p-1) (Singularity.pointChart 1 (lineDirection a) V) m' (by rwa [pull,linear])
  let r := t+l
  let c := constantCoeff r
  have eq : ((Singularity.pointChart 1 (lineDirection a) W : Poly):Series)=X 1^p*(f'+r^p-m'*r) := by
    rw [pull,rep,map_sub,map_add,map_pow,map_mul,fc,ml,hl,mul_pow,show r=t+l from rfl,add_pow_char]
    have pred : (X (1:Fin 3) : Series)^(p-1)*X 1=X 1^p := by
      rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]
    linear_combination -(m'*l)*pred
  obtain ⟨H,hH,hh⟩ := divide_polynomial 1 p (Singularity.pointChart 1 (lineDirection a) W) _ eq
  let W' := H-MvPolynomial.C c^p+V'*MvPolynomial.C c
  let s' := r-C c
  refine ⟨V',W',s',c,hV,?_,lv,?_,by simp [s',c]⟩
  · rw [hH]; congr 1; dsimp only [W']; ring
  · change ((H-MvPolynomial.C c^p+V'*MvPolynomial.C c : Poly):Series)=_
    have coe_sub (U T : Poly) : ((U-T:Poly):Series)=(U:Series)-(T:Series) := map_sub MvPolynomial.coeToMvPowerSeries.ringHom U T
    simp only [MvPolynomial.coe_add,coe_sub,MvPolynomial.coe_pow,MvPolynomial.coe_mul,MvPolynomial.coe_C]
    change (H:Series)-C c^p+(V':Series)*C c=_
    rw [hh,lv,show s'=r-C c from rfl,sub_pow_char]; ring

/-- The entire finite algebraic point-chart path and its terminal formal
translation exist simultaneously, including the actual polynomial divisions. -/
theorem algebraic_rational_point_path (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ → k)
    (m f : ℕ → Series) (V W : Poly) (hm : m 0=(V:Series)) (hf : f 0=(W:Series))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) (n : ℕ) :
    ∃ (V' W' : Poly) (s : Series), Relation.ReflTransGen (AlgebraicPointStep p a) (0,V,W) (n,V',W') ∧
      (V':Series)=m n ∧ (W':Series)=f n+s^p-m n*s ∧ constantCoeff s=0 := by
  induction n with
  | zero => exact ⟨V,W,0,.refl,hm.symm,by simp [hf,(Fact.out : p.Prime).ne_zero],map_zero _⟩
  | succ n ih =>
    obtain ⟨U,T,s,path,lin,rep,zero⟩ := ih
    obtain ⟨U',T',b,c,ml,fc,l,eq,z⟩ := next_polynomial_point p (a n) U T _ _ _ _ s lin rep zero (steps n)
    have st : AlgebraicPointStep p a (n,U,T) (n+1,U',T') := ⟨rfl,c,ml,fc⟩
    exact ⟨U',T',b,path.tail st,l,eq,z⟩

end Resolution.ArtinSchreier
