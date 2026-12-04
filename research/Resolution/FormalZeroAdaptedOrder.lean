import research.Resolution.AdaptedOrderPointBlowup
import research.Resolution.FormalMonomialParameters
import research.Resolution.MonomialCoverImprovement
import Mathlib.Algebra.Polynomial.Taylor

/-! A purely inseparable formal equation with zero adapted order
becomes monomial after preparation and a formal change of base parameters. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]

private theorem residual_linear {E : Finset σ} (h : MvPowerSeries σ k) {j : σ} (free : j ∉ E)
    (ord : (stripBoundary E h).order = 1) (active : MvPolynomial.pderiv j (initialPolynomial h) ≠ 0) :
    coeff (Finsupp.single j 1) (stripBoundary E h) ≠ 0 := by
  classical
  let b := boundaryExponent E h
  have bj : b j = 0 := by simp [b,boundaryExponent_apply,free]
  have ho : h.order = (b.degree+1 : ℕ) := by rw [order_eq_boundary_add E h,ord]; simp [b]
  obtain ⟨v,hv⟩ := MvPolynomial.exists_coeff_ne_zero active
  rw [MvPolynomial.coeff_pderiv,coeff_initialPolynomial] at hv
  obtain ⟨deg,non⟩ : (v+Finsupp.single j 1).degree = h.order.toNat ∧ coeff (v+Finsupp.single j 1) h ≠ 0 := by
    split_ifs at hv with eq
    · exact ⟨eq,left_ne_zero_of_mul hv⟩
    · simp at hv
  have comp : b ≤ v+Finsupp.single j 1 := boundaryExponent_le_of_mem_support E h non
  have le : b ≤ v := by
    intro i
    by_cases ne : i = j
    · simp [ne,bj]
    · simpa [Finsupp.single_eq_of_ne ne] using comp i
  have equal : v = b := by
    rw [ho,ENat.toNat_natCast,map_add,Finsupp.degree_single] at deg
    have part := congrArg Finsupp.degree (tsub_add_cancel_of_le le)
    rw [map_add] at part
    have zero : (v-b).degree = 0 := by omega
    have := (Finsupp.degree_eq_zero_iff _).mp zero
    exact le_antisymm (tsub_eq_zero_iff_le.mp this) le
  change coeff (b+Finsupp.single j 1) h ≠ 0
  rwa [equal] at non

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- After removing the boundary monomial at adapted order zero, the
remaining factor is a unit or a regular parameter transverse to the boundary. -/
theorem zeroOmega_factor (E : Finset σ) (f : MvPowerSeries σ k) (zero : formalOmega p E f = 0) :
    let h := prepared p f
    let g := stripBoundary E h
    IsUnit g ∨ constantCoeff g = 0 ∧ ∃ j ∉ E, coeff (Finsupp.single j 1) g ≠ 0 := by
  classical
  let h := prepared p f
  let g := stripBoundary E h
  change IsUnit g ∨ _
  by_cases unit : IsUnit g
  · exact Or.inl unit
  have cc : constantCoeff g = 0 := by simpa [isUnit_iff_constantCoeff] using unit
  have pos := one_le_order_iff_constCoeff_eq_zero.mpr cc
  change (if ∃ i ∉ E, MvPolynomial.pderiv i (initialPolynomial h) ≠ 0 then g.order-1 else g.order) = 0 at zero
  split_ifs at zero with active
  · obtain ⟨j,hj,der⟩ := active
    exact Or.inr ⟨cc,j,hj,residual_linear h hj (le_antisymm (tsub_eq_zero_iff_le.mp zero) pos) der⟩
  · simp [zero] at pos

omit [PerfectField k] in
private theorem map_monomial_scale {n : ℕ} (d : Fin n →₀ ℕ) (j : Fin n)
    (e : MvPowerSeries (Fin n) k ≃+* MvPowerSeries (Fin n) k) (v : MvPowerSeries (Fin n) k)
    (image : e (X j) = X j*v) (keep : ∀ i, i ≠ j → e (X i) = X i) :
    e (monomial d 1) = monomial d 1 * v^(d j) := by
  classical
  have var (i) : e (X i) = X i*(if i = j then v else 1) := by
    by_cases hi : i = j
    · simpa [hi] using image
    · simp [hi,keep i hi]
  rw [monomial_one_eq,d.prod_fintype _ (by simp),map_prod]
  simp only [map_pow,var,mul_pow,Finset.prod_mul_distrib,ite_pow,one_pow,
    Finset.prod_ite_eq',Finset.mem_univ,if_true]

/-- With a unit residual factor, one boundary variable absorbs a root of
the normalized unit. Its exponent is prime to p by preparation. -/
theorem unit_normal_form {n : ℕ} (E : Finset (Fin n)) (f : MvPowerSeries (Fin n) k)
    (unit : IsUnit (stripBoundary E (prepared p f))) :
    let h := prepared p f
    let d := boundaryExponent E h
    ∃ (c : k) (e : MvPowerSeries (Fin n) k ≃+* MvPowerSeries (Fin n) k),
      c ≠ 0 ∧ (¬ ∀ i, p ∣ d i) ∧ (∀ a, e (C a) = C a) ∧ e (monomial d c) = h := by
  classical
  let h := prepared p f
  let d := boundaryExponent E h
  let g := stripBoundary E h
  have nz : constantCoeff g ≠ 0 := isUnit_iff_ne_zero.mp (isUnit_constantCoeff g unit)
  have clean : ¬ ∀ i, p ∣ d i := by
    intro dvd
    obtain ⟨a,ha⟩ := (multiple_iff p d).mpr dvd
    apply nz
    change coeff (d+0) (prepared p f) = 0
    rw [add_zero,ha,coeff_prepared_multiple]
  obtain ⟨j,hj⟩ := not_forall.mp clean
  obtain ⟨v,v0,gv⟩ := exists_unit_root g unit (d j) (mt (CharP.cast_eq_zero_iff k p _).mp hj)
  obtain ⟨e,ce,im,keep⟩ := replace_parameter j (X j*v) (by simp)
    (by rw [X_def,coeff_monomial_mul]; simp [coeff_zero_eq_constantCoeff_apply,v0])
  refine ⟨constantCoeff g,e,nz,clean,ce,?_⟩
  have scale := map_monomial_scale d j e v im keep
  have mon : monomial d (constantCoeff g) = C (constantCoeff g)*monomial d 1 := by
    simp [monomial_eq']
  change e (monomial d (constantCoeff g)) = h
  rw [mon,map_mul,ce,scale]
  apply Eq.trans _ (boundary_factorization E h)
  change C (constantCoeff g)*(monomial d 1*v^d j) = monomial d 1*g
  conv_rhs => rw [gv]
  ring

/-- If the residual factor is transverse it replaces a single variable
outside the boundary. The new exponent of that variable is one. -/
theorem transverse_normal_form {n : ℕ} (E : Finset (Fin n)) (f : MvPowerSeries (Fin n) k)
    (cc : constantCoeff (stripBoundary E (prepared p f)) = 0) (j : Fin n) (free : j ∉ E)
    (linear : coeff (Finsupp.single j 1) (stripBoundary E (prepared p f)) ≠ 0) :
    let h := prepared p f
    let b := boundaryExponent E h
    let d := b+Finsupp.single j 1
    ∃ e : MvPowerSeries (Fin n) k ≃+* MvPowerSeries (Fin n) k,
      (¬ ∀ i, p ∣ d i) ∧ (∀ a, e (C a) = C a) ∧ e (monomial d 1) = h := by
  classical
  let h := prepared p f
  let b := boundaryExponent E h
  let g := stripBoundary E h
  obtain ⟨e,ce,im,keep⟩ := replace_parameter j g cc linear
  have bj : b j = 0 := by simp [b,boundaryExponent_apply,free]
  have clean : ¬ ∀ i, p ∣ (b+Finsupp.single j 1 : Fin n →₀ ℕ) i := by
    intro dv
    exact (Fact.out : p.Prime).not_dvd_one (by simpa [bj] using dv j)
  have fixed : e (monomial b 1) = monomial b 1 := by
    rw [monomial_one_eq,map_finsuppProd]
    apply Finset.prod_congr rfl
    intro i hi
    have ne : i ≠ j := fun eq => Finsupp.mem_support_iff.mp hi (eq ▸ bj)
    simp [keep i ne]
  refine ⟨e,clean,ce,?_⟩
  change e (monomial (b+Finsupp.single j 1) 1) = h
  have mon : monomial (b+Finsupp.single j 1) 1 = (monomial b 1 : MvPowerSeries _ k)*X j := by
    rw [X_def,monomial_mul_monomial,one_mul]
  rw [mon,map_mul,fixed,im]
  exact boundary_factorization E h

/-- The zero-adapted-order purely inseparable formal equation is carried
by a base parameter change and a translation in the cover variable to a
monomial equation. That algebraic model admits finite chartwise order
improvement at every ambient prime. -/
theorem zeroOmega_monomial_improvement {n : ℕ} (E : Finset (Fin n)) (f : MvPowerSeries (Fin n) k)
    (zero : formalOmega p E f = 0) :
    ∃ (d : Fin n →₀ ℕ) (c : k) (e : MvPowerSeries (Fin n) k ≃+* MvPowerSeries (Fin n) k)
      (t : MvPowerSeries (Fin n) k), c ≠ 0 ∧ (∀ a, e (C a) = C a) ∧
        f = e (monomial d c)+t^p ∧ MonomialCover.Reduction p c d := by
  let b := boundaryExponent E (prepared p f)
  have finish (d : Fin n →₀ ℕ) (c : k) (nz : c ≠ 0)
      (e : MvPowerSeries (Fin n) k ≃+* MvPowerSeries (Fin n) k) (ce : ∀ a, e (C a) = C a)
      (eq : e (monomial d c) = prepared p f) (clean : ¬ ∀ i, p ∣ d i) :
      f = e (monomial d c)+(rootPart p f)^p ∧ MonomialCover.Reduction p c d :=
    ⟨by rw [eq,prepared,sub_add_cancel],MonomialCover.finite_improvement p d nz clean⟩
  rcases zeroOmega_factor p E f zero with unit | ⟨cc,j,free,lin⟩
  · obtain ⟨c,e,nz,clean,ce,eq⟩ := unit_normal_form p E f unit
    exact ⟨b,c,e,rootPart p f,nz,ce,finish b c nz e ce eq clean⟩
  · obtain ⟨e,clean,ce,eq⟩ := transverse_normal_form p E f cc j free lin
    exact ⟨b+Finsupp.single j 1,1,e,rootPart p f,one_ne_zero,ce,finish _ 1 one_ne_zero e ce eq clean⟩

omit [PerfectField k] in
/-- A coefficient-field preserving base automorphism and a pth-power
translation induce the indicated isomorphism of the pure cover rings. -/
theorem pure_cover_equiv_of_form {n : ℕ} (g f t : MvPowerSeries (Fin n) k)
    (b : MvPowerSeries (Fin n) k ≃+* MvPowerSeries (Fin n) k)
    (cb : ∀ a, b (C a) = C a) (rep : f = b g+t^p) :
    let F := Polynomial.X^p + Polynomial.C g
    let H := Polynomial.X^p + Polynomial.C f
    ∃ e : AdjoinRoot F ≃+* AdjoinRoot H,
      (∀ a : k, e (AdjoinRoot.mk F (Polynomial.C (C a))) = AdjoinRoot.mk H (Polynomial.C (C a))) ∧
      e (AdjoinRoot.root F) = AdjoinRoot.mk H (Polynomial.X+Polynomial.C t) := by
  let F := Polynomial.X^p + Polynomial.C g
  let H := Polynomial.X^p + Polynomial.C f
  let φ := (Polynomial.mapEquiv b).trans (Polynomial.taylorEquiv t).toRingEquiv
  have var : φ Polynomial.X = Polynomial.X + Polynomial.C t := by
    change Polynomial.taylor t (Polynomial.map b.toRingHom Polynomial.X) = _
    rw [Polynomial.map_X,Polynomial.taylor_X]
  have const (x) : φ (Polynomial.C x) = Polynomial.C (b x) := by
    change Polynomial.taylor t (Polynomial.map b.toRingHom (Polynomial.C x)) = _
    rw [Polynomial.map_C,Polynomial.taylor_C]
    rfl
  have : CharP (MvPowerSeries (Fin n) k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have eq : φ F = H := by
    dsimp only [F,H]
    rw [map_add,map_pow,var,const,add_pow_char _ _ p,rep,map_add,map_pow]
    abel
  have idl : Ideal.span {H} = (Ideal.span {F}).map φ.toRingHom := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun x => Ideal.span {x}) eq.symm
  let e := Ideal.quotientEquiv _ _ φ idl
  exact ⟨e,fun a => congrArg (AdjoinRoot.mk H) ((const _).trans (congrArg Polynomial.C (cb a))),
    congrArg (AdjoinRoot.mk H) var⟩

/-- The change of base parameters and the shift in the cover coordinate induce
an isomorphism on the cover rings over the formal base. The isomorphism
respects the coefficient field and specifies the image of the cover coordinate. -/
theorem zeroOmega_cover_equiv {n : ℕ} (E : Finset (Fin n)) (f : MvPowerSeries (Fin n) k)
    (zero : formalOmega p E f = 0) :
    ∃ (d : Fin n →₀ ℕ) (c : k) (t : MvPowerSeries (Fin n) k), c ≠ 0 ∧
      MonomialCover.Reduction p c d ∧
      let F := Polynomial.X^p + Polynomial.C (monomial d c : MvPowerSeries (Fin n) k)
      let H := Polynomial.X^p + Polynomial.C f
      ∃ e : AdjoinRoot F ≃+* AdjoinRoot H,
        (∀ a : k, e (AdjoinRoot.mk F (Polynomial.C (C a))) = AdjoinRoot.mk H (Polynomial.C (C a))) ∧
        e (AdjoinRoot.root F) = AdjoinRoot.mk H (Polynomial.X+Polynomial.C t) := by
  obtain ⟨d,c,b,t,nz,cb,rep,red⟩ := zeroOmega_monomial_improvement p E f zero
  exact ⟨d,c,t,nz,red,pure_cover_equiv_of_form p _ f t b cb rep⟩

end Resolution.Inseparable
