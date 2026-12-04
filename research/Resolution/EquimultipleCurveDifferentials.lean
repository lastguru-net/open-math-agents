import research.Resolution.PersistentPointBranch
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! Ordinary partial derivatives of order p−1 supply two equations
vanishing on every equimultiple curve of a pure order-p cover. Their
independent linear terms are read from the tangent-gradient rows. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries PointTransform Matrix
open scoped Matrix
variable {σ k : Type*} [Field k] [DecidableEq σ]
private abbrev S (σ k : Type*) [Field k] := MvPowerSeries σ k

/-- The ordinary partials in a word, applied from left to right. -/
def iteratedPartial : List σ → S σ k → S σ k
  | [],f => f
  | i::is,f => iteratedPartial is (pderiv k i f)

private theorem partial_comm (i j : σ) (f : S σ k) :
    pderiv k i (pderiv k j f) = pderiv k j (pderiv k i f) := by
  by_cases h : i = j
  · rw [h]
  ext d
  simp only [coeff_pderiv,add_assoc,Finsupp.add_apply,Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne (Ne.symm h),add_zero]
  rw [add_comm (Finsupp.single i 1) (Finsupp.single j 1)]
  ring

private theorem iteratedPartial_comm (w : List σ) (i : σ) (f : S σ k) :
    pderiv k i (iteratedPartial w f) = iteratedPartial w (pderiv k i f) := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih => rw [iteratedPartial,ih,partial_comm,iteratedPartial]

omit [DecidableEq σ] in
theorem iteratedPartial_polynomial (w : List σ) (f : MvPolynomial σ k) :
    ∃ g : MvPolynomial σ k, (g : S σ k) = iteratedPartial w (f : S σ k) := by
  induction w generalizing f with
  | nil => exact ⟨f,rfl⟩
  | cons i w ih => simpa only [iteratedPartial,pderiv_coe] using ih (MvPolynomial.pderiv i f)

omit [DecidableEq σ] in
private theorem partial_ideal_pow (I : Ideal (S σ k)) (i : σ) (n : ℕ) {f : S σ k}
    (h : f ∈ I^(n+1)) : pderiv k i f ∈ I^n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on (C := fun g : S σ k => pderiv k i g ∈ I^(n+1)) h ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ ha
      · rw [pow_succ' I n]
        exact Ideal.mul_mem_mul hb (ih ha)
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

omit [DecidableEq σ] in
theorem iteratedPartial_ideal_pow (I : Ideal (S σ k)) (w : List σ) (n : ℕ) {f : S σ k}
    (h : f ∈ I^(n+w.length)) : iteratedPartial w f ∈ I^n := by
  induction w generalizing f with
  | nil => simpa only [List.length_nil,Nat.add_zero,iteratedPartial] using h
  | cons i w ih =>
    exact ih (partial_ideal_pow I i (n+w.length) (by simpa only [List.length_cons,Nat.add_assoc] using h))

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [DecidableEq σ] [Fact p.Prime] in
/-- Below characteristic p, ordinary iterated partials extract any
given coefficient up to a single nonzero scalar. -/
theorem extract_coefficient {d : σ →₀ ℕ} (small : d.degree < p) :
    ∃ (w : List σ) (c : k), w.length = d.degree ∧ c ≠ 0 ∧
      ∀ f : S σ k, constantCoeff (iteratedPartial w f) = c*coeff d f := by
  generalize deg : d.degree = n at *
  induction n generalizing d with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff _).mp deg
    exact ⟨[],1,rfl,one_ne_zero,fun f => by simp [iteratedPartial,coeff_zero_eq_constantCoeff_apply]⟩
  | succ n ih =>
    have non : d ≠ 0 := fun z => by simp [z] at deg
    obtain ⟨i,di⟩ := DFunLike.ne_iff.mp non
    have pos : 1 ≤ d i := Nat.pos_of_ne_zero di
    let e := d-Finsupp.single i 1
    have next : e+Finsupp.single i 1 = d := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr pos)
    have ed : e.degree = n := by
      have eq := congrArg Finsupp.degree next
      simpa [deg] using eq
    obtain ⟨w,c,size,nz,get⟩ := ih (d := e) ed (by omega)
    have limit := Finsupp.le_degree i e
    have factor : ((e i : k)+1) ≠ 0 := by
      have h : ¬p ∣ e i+1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      simpa only [Nat.cast_add,Nat.cast_one] using (CharP.cast_eq_zero_iff k p _).not.mpr h
    refine ⟨i::w,c*(e i+1),by simp [size],mul_ne_zero nz factor,fun f => ?_⟩
    rw [iteratedPartial,get,coeff_pderiv,next]
    ring

omit [DecidableEq σ] [Fact p.Prime] in
private theorem iteratedPartial_clean {w : List σ} (non : w ≠ []) (f t : S σ k) :
    iteratedPartial w (f-t^p) = iteratedPartial w f := by
  cases w with
  | nil => exact False.elim (non rfl)
  | cons i w =>
    have z : pderiv k i (t^p) = 0 := by
      rw [Derivation.leibniz_pow,nsmul_eq_mul]
      have : CharP (S σ k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
      rw [CharP.cast_eq_zero (S σ k) p,zero_mul]
    simp only [iteratedPartial,map_sub,z,sub_zero]

/-- Coefficients of the ordinary linear part, in the three base variables. -/
def linearRow (f : TernarySeries k) (i : Fin 3) : k := constantCoeff (pderiv k i f)

variable [PerfectField k]

/-- Two derivatives of the original equation have independent linear parts.
Both vanish on every center where a translation has order at least p.
In particular, for polynomial input these are polynomial equations. -/
theorem independent_equimultiple_equations (f : TernarySeries k) (ord : (prepared p f).order = p) :
    ∃ (u v : List (Fin 3)), u.length = p-1 ∧ v.length = p-1 ∧
      linearRow (iteratedPartial u f) ⨯₃ linearRow (iteratedPartial v f) ≠ 0 ∧
      ∀ (I : Ideal (TernarySeries k)) (t : TernarySeries k), f-t^p ∈ I^p →
        iteratedPartial u f ∈ I ∧ iteratedPartial v f ∈ I := by
  let h := prepared p f
  let H := initialPolynomial h
  have hom : H.IsHomogeneous p := initialPolynomial_homogeneous h ord
  obtain ⟨d,e,nz⟩ := two_gradient_rows H p hom (CharP.cast_eq_zero k p) (prepared_tangent_active p f ord)
  have pa : 1 < p := (Fact.out : p.Prime).one_lt
  have select (a : Fin 3 →₀ ℕ) (non : gradientRow H a ≠ 0) :
      ∃ (w : List (Fin 3)) (c : k), w.length = p-1 ∧ c ≠ 0 ∧ linearRow (iteratedPartial w f) = c • gradientRow H a := by
    obtain ⟨i,ni⟩ := Function.ne_iff.mp non
    have deg : a.degree = p-1 := (hom.pderiv.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr ni)).symm
    obtain ⟨w,c,len,cn,get⟩ := extract_coefficient (k := k) p (d := a) (by omega)
    have wn : w ≠ [] := fun eq => by simp [eq,deg] at len; omega
    have same : iteratedPartial w h = iteratedPartial w f := iteratedPartial_clean p wn f (rootPart p f)
    refine ⟨w,c,len.trans deg,cn,?_⟩
    funext l
    rw [linearRow,← same,iteratedPartial_comm,get,coeff_pderiv]
    simp only [gradientRow,H,Pi.smul_apply,smul_eq_mul,MvPolynomial.coeff_pderiv,coeff_initialPolynomial,
      show h.order = _ from ord,ENat.toNat_natCast,map_add,Finsupp.degree_single]
    rw [if_pos (by omega)]
  obtain ⟨u,c,ul,cn,uc⟩ := select d (fun z => nz (by rw [z,map_zero,LinearMap.zero_apply]))
  obtain ⟨v,b,vl,bn,vb⟩ := select e (fun z => nz (by rw [z,map_zero]))
  refine ⟨u,v,ul,vl,?_,?_⟩
  · rw [uc,vb]
    have eq : (c • gradientRow H d) ⨯₃ (b • gradientRow H e) = (c*b) • (gradientRow H d ⨯₃ gradientRow H e) := by
      ext i
      fin_cases i <;> simp [cross_apply] <;> ring
    rw [eq]
    exact smul_ne_zero (mul_ne_zero cn bn) nz
  intro I t ht
  have mem (w : List (Fin 3)) (size : w.length = p-1) : iteratedPartial w f ∈ I := by
    have nw : w ≠ [] := fun eq => by simp [eq] at size; omega
    rw [← iteratedPartial_clean p nw f t]
    have res := iteratedPartial_ideal_pow I w 1 (show f-t^p ∈ I^(1+w.length) by rwa [size,show 1+(p-1) = p by omega])
    simpa using res
  exact ⟨mem u ul,mem v vl⟩

end Resolution.Inseparable
