import research.Resolution.DoubleCoverAxisNormalForm
import research.Resolution.ConicCoordinateSwap
import research.Resolution.FormalZeroAdaptedOrder

/-! Classification of formal purely inseparable double covers of a
three-dimensional regular base over a perfect field when the
prepared constant coefficient has order two. -/

noncomputable section
namespace Resolution.Inseparable
open IsLocalRing MvPowerSeries Resolution.Lipman Resolution.Lipman.FormalPointChart
variable {k : Type*} [Field k] [CharP k 2] [PerfectField k]

omit [PerfectField k] in
private theorem transport_double_axis (f : Series k) (form : HasDoubleAxisForm f)
    (b : Series k ≃+* Series k) (const : ∀ a, b (C a) = C a) (t : Series k) :
    HasDoubleAxisForm (b f+t^2) := by
  obtain ⟨r,c,e,w,sz,odd,keep,eq⟩ := form
  refine ⟨r,c,e.trans b,b w+t,sz,odd,fun a => (congrArg b (keep a)).trans (const a),?_⟩
  let : CharP (Series k) 2 := charP_of_injective_algebraMap (algebraMap k _).injective 2
  rw [eq,map_add,map_pow,add_pow_char _ _ 2,RingEquiv.trans_apply,add_assoc]

omit [CharP k 2] [PerfectField k] in
private theorem triangular_parameters (A B D : k) (hn : A ≠ 0) :
    let v : Fin 3 → Series k := ![X 0,X 1+C D*X 0,C A*X 2+C B*X 0]
    Ideal.span (Set.range v) = maximalIdeal (Series k) := by
  let v : Fin 3 → Series k := ![X 0,X 1+C D*X 0,C A*X 2+C B*X 0]
  let I := Ideal.span (Set.range v)
  change I = _
  have mem (l : Fin 3) : v l ∈ I := Ideal.subset_span ⟨l,rfl⟩
  have x0 : X 0 ∈ I := mem 0
  have x1 := (I.add_mem_iff_left (I.mul_mem_left (C D) x0)).mp (mem 1)
  have x2 := (I.add_mem_iff_left (I.mul_mem_left (C B) x0)).mp (mem 2)
  have inv := I.mul_mem_left (C A⁻¹) x2
  change C A⁻¹*(C A*X 2) ∈ I at inv
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at inv
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨s,rfl⟩
    fin_cases s <;> simp [v,isUnit_iff_constantCoeff]
  · rw [maximalIdeal_eq_span_range_X]
    apply Ideal.span_le.mpr
    rintro _ ⟨s,rfl⟩
    fin_cases s
    · exact x0
    · exact x1
    · exact inv

private theorem quadratic_splits_mod_square (q : TernaryConicCoefficients k) (nz : q.yz ≠ 0) :
    ∃ L : Series k, (q.equation : Series k) =
      (X 1+C (q.xz/q.yz)*X 0)*(C q.yz*X 2+C q.xy*X 0)+L^2 := by
  let : CharP (Series k) 2 := charP_of_injective_algebraMap (algebraMap k _).injective 2
  let root (c : k) : k := (frobeniusEquiv k 2).symm c
  have sq (c : k) : root c ^2 = c := frobenius_apply_frobeniusEquiv_symm k 2 c
  let B := q.xx-(q.xz/q.yz)*q.xy
  let L : Series k := C (root B)*X 0 + C (root q.yy)*X 1 + C (root q.zz)*X 2
  have squares : L^2 = C B*X 0^2+C q.yy*X 1^2+C q.zz*X 2^2 := by
    simp only [L,add_pow_char _ _ 2,mul_pow,← map_pow,sq]
  have cancel : C (q.xz/q.yz)*C q.yz = (C q.xz : Series k) := by rw [← map_mul,div_mul_cancel₀ _ nz]
  refine ⟨L,?_⟩
  rw [squares]
  simp only [TernaryConicCoefficients.equation,MvPolynomial.coe_add,MvPolynomial.coe_mul,
    MvPolynomial.coe_C,MvPolynomial.coe_X,MvPolynomial.coe_pow,B,map_sub,map_mul]
  linear_combination -(X 0*X 2)*cancel

private theorem double_axis_of_mixed_coefficient (F : Series k) (q : TernaryConicCoefficients k)
    (jet : truncTotal 3 F = q.equation) (mixed : q.yz ≠ 0) : HasDoubleAxisForm F := by
  let v : Fin 3 → Series k := ![X 0,X 1+C (q.xz/q.yz)*X 0,C q.yz*X 2+C q.xy*X 0]
  obtain ⟨b,ce,vars⟩ := powerSeries_parameter_equiv k v (triangular_parameters q.yz q.xy _ mixed)
  obtain ⟨L,sq⟩ := quadratic_splits_mod_square q mixed
  have high := sub_truncTotal_mem_maximalIdeal_pow F 3
  rw [jet,sq] at high
  let G := b.symm (F-L^2)
  have target : G-X 1*X 2 ∈ maximalIdeal (Series k)^3 := by
    have eq : b (G-X 1*X 2) = F-((v 1)*(v 2)+L^2) := by
      rw [map_sub,map_mul,vars,vars,show b G = _ from b.apply_symm_apply _]
      abel
    have mem := Ideal.mem_map_of_mem b.symm.toRingHom (show b (G-X 1*X 2) ∈ _ from eq ▸ high)
    rw [Ideal.map_pow,map_maximalIdeal_of_surjective _ b.symm.surjective] at mem
    exact (b.symm_apply_apply _ : b.symm (b (G-X 1*X 2)) = _) ▸ mem
  have form := transport_double_axis G (double_axis_of_split_jet G target) b ce L
  rwa [show b G = _ from b.apply_symm_apply _,sub_add_cancel] at form

/-- Every purely inseparable formal double cover with prepared order
two has the indicated axis form, over the original perfect field. -/
theorem double_axis_of_prepared_order_two (f : Series k) (ord : (prepared 2 f).order = 2) :
    HasDoubleAxisForm f := by
  let h := prepared 2 f
  let q := quadraticPart k h
  have jet := truncTotal_eq_quadraticPart k h (by
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order]
    exact ord.ge)
  have noSquares (l : Fin 3) : coeff (Finsupp.single l 2) h = 0 := by
    have eq : Finsupp.single l 2 = 2 • Finsupp.single l (1 : ℕ) := by
      ext s
      by_cases sl : s = l <;> simp [sl,Finsupp.single_eq_of_ne]
    rw [eq]
    exact coeff_prepared_multiple 2 f _
  have mixed : q.xy ≠ 0 ∨ q.xz ≠ 0 ∨ q.yz ≠ 0 := by
    by_contra! all
    obtain ⟨d,hd,deg⟩ := (order_eq_nat (f := h) (n := 2)).mp ord |>.1
    have z : q.equation = 0 := by
      simp [TernaryConicCoefficients.equation,show q.xx = 0 from noSquares 0,show q.yy = 0 from noSquares 1,
        show q.zz = 0 from noSquares 2,all.1,all.2.1,all.2.2]
    have eq := congrArg (MvPolynomial.coeff d) (jet.trans z)
    have lt : d.degree < 3 := deg.trans_lt (by decide : 2 < 3)
    rw [coeff_truncTotal h lt,MvPolynomial.coeff_zero] at eq
    exact hd eq
  have choose : ∃ s : Fin 3, (q.swapFirst s).yz ≠ 0 := by
    rcases mixed with a | b | c
    · exact ⟨2,a⟩
    · exact ⟨1,b⟩
    · exact ⟨0,c⟩
  obtain ⟨s,hs⟩ := choose
  let e := swappedEquation k s
  have form := double_axis_of_mixed_coefficient (e h) (q.swapFirst s) (q.swapFirst_tangent s h jet) hs
  have back := transport_double_axis (e h) form e.symm.toRingEquiv (fun x => e.symm.commutes x) (rootPart 2 f)
  change HasDoubleAxisForm (e.symm (e h)+(rootPart 2 f)^2) at back
  simpa only [e.symm_apply_apply,h,prepared,sub_add_cancel] using back

/-- The isomorphism from the odd-axis model to the given double cover
fixes the original coefficient field and translates the cover coordinate. -/
theorem quadratic_double_cover_equiv (f : Series k) (ord : (prepared 2 f).order = 2) :
    ∃ (r : ℕ) (c : k) (t : Series k), 3 ≤ r ∧ ¬2 ∣ r ∧
      let F := Polynomial.X^2 + Polynomial.C ((X 1*X 2+C c*X 0^r) : Series k)
      let H := Polynomial.X^2 + Polynomial.C f
      ∃ e : AdjoinRoot F ≃+* AdjoinRoot H,
        (∀ a : k, e (AdjoinRoot.mk F (Polynomial.C (C a))) = AdjoinRoot.mk H (Polynomial.C (C a))) ∧
        e (AdjoinRoot.root F) = AdjoinRoot.mk H (Polynomial.X+Polynomial.C t) := by
  obtain ⟨r,c,b,t,sz,odd,cb,rep⟩ := double_axis_of_prepared_order_two f ord
  exact ⟨r,c,t,sz,odd,pure_cover_equiv_of_form 2 _ f t b cb rep⟩

end Resolution.Inseparable
