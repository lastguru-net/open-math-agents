import research.Resolution.FormalDoublePointLinearPart

/-! The exceptional divisor on the first chart of the point blowup of a
formal double point, with its polynomial coordinates. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

abbrev Plane := MvPolynomial (Fin 2) k

/-- Polynomials in the two coordinates on the exceptional plane. -/
def planeMap : Plane k →+* Ring k :=
  (fromPoly k).comp (MvPolynomial.rename (Fin.succ : Fin 2 → Fin 3)).toRingHom

private theorem ambient_exceptional_plane :
    let π := Ideal.Quotient.mk (Ideal.span {parameter k})
    ∃ e : Plane k ≃+* (Ring k ⧸ Ideal.span {parameter k}), ∀ P, e P = π (planeMap k P) := by
  let π := Ideal.Quotient.mk (Ideal.span {parameter k})
  let ι := (MvPolynomial.rename (Fin.succ : Fin 2 → Fin 3) (R := k)).toRingHom
  let res := exceptionalPlaneRestriction k
  let f := π.comp (planeMap k)
  have zero : π (parameter k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have same : f.comp res = π.comp (fromPoly k) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f,res,planeMap,exceptionalPlaneRestriction,fromPoly]
    · intro i
      fin_cases i <;> simp [f,res,planeMap,exceptionalPlaneRestriction,fromPoly,zero]
  have sectionEq : res.comp ι = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [ι,res,exceptionalPlaneRestriction]
    · intro i; fin_cases i <;> simp [ι,res,exceptionalPlaneRestriction]
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro P hP
    have div : parameter k ∣ fromPoly k (ι P) := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hP)
    obtain ⟨Q,hQ⟩ := (parameter_dvd_fromPoly k (ι P)).mp div
    have h := congrArg res hQ
    have key : res (ι P) = P := RingHom.congr_fun sectionEq P
    rw [key] at h
    simpa [res,exceptionalPlaneRestriction] using h
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨P,hP⟩ := polynomial_representative k 1 z
    refine ⟨res P,(RingHom.congr_fun same P).trans ?_⟩
    exact (Ideal.Quotient.eq.mpr (by simpa using hP)).symm
  exact ⟨RingEquiv.ofBijective f ⟨inj,sur⟩,fun _ => rfl⟩

private theorem divided_equation_mod_parameter (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) {G : Ring k}
    (eq : coeffMap k F = parameter k^2*G) :
    ∃ b : Ring k, G = planeMap k (planeConic q.xx q.xy q.xz q.yy q.yz q.zz) + parameter k*b := by
  have high := Ideal.mem_map_of_mem (coeffMap k) (sub_truncTotal_mem_maximalIdeal_pow F 3)
  rw [Ideal.map_pow,affineBlowUpAlgebra.map_algebraMap_eq_span_singleton (variable_mem k 0),
    Ideal.span_singleton_pow,Ideal.mem_span_singleton,initial,map_sub] at high
  obtain ⟨b,hb⟩ := high
  have tangent : coeffMap k (q.equation : Series k) = parameter k^2 * fromPoly k q.chartTangent := by
    rw [← fromPoly_substitute,q.substitute_equation,map_mul,map_pow]
    simp [fromPoly]
  have same : planeMap k (planeConic q.xx q.xy q.xz q.yy q.yz q.zz) = fromPoly k q.chartTangent := by
    change fromPoly k _ = fromPoly k _
    apply congrArg
    simp [planeConic,TernaryConicCoefficients.chartTangent]
  refine ⟨b,?_⟩
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem (parameter_regular k) 2)).mp
  rw [same]
  change coeffMap k F - coeffMap k (q.equation : Series k) = parameter k^3*b at hb
  linear_combination hb - eq + tangent

private theorem present_fiber {P U D : Type*} [CommRing P] [CommRing U] [CommRing D]
    (w : P →+* U) (t G : U) (Q : P) (f : U →+* D)
    (e : P ≃+* U ⧸ Ideal.span {t}) (he : ∀ b, e b = Ideal.Quotient.mk _ (w b))
    (d : (U ⧸ Ideal.span {G}) ≃+* D) (hd : ∀ a, d (Ideal.Quotient.mk _ a) = f a)
    (fiber : e Q = Ideal.Quotient.mk _ G) :
    ∃ E : (P ⧸ Ideal.span {Q}) ≃+* D ⧸ Ideal.span {f t},
      ∀ b, E (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (f (w b)) := by
  let I := Ideal.span {t}
  let J := Ideal.span {G}
  let π := Ideal.Quotient.mk I
  let σ := Ideal.Quotient.mk J
  have one : J.map π = (Ideal.span {Q}).map e.toRingHom := by
    rw [show J = Ideal.span {G} from rfl,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) fiber.symm
  have two : Ideal.span {f t} = (I.map σ).map d.toRingHom := by
    rw [Ideal.map_map,show I = Ideal.span {t} from rfl,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) (hd t).symm
  let a := Ideal.quotientEquiv _ _ e one
  let b := DoubleQuot.quotQuotEquivComm I J
  let c := Ideal.quotientEquiv _ _ d two
  refine ⟨a.trans (b.trans c),fun z => ?_⟩
  change c (b (Ideal.Quotient.mk _ (e z))) = _
  rw [he]
  change c (b (DoubleQuot.quotQuotMk I J (w z))) = _
  rw [DoubleQuot.quotQuotEquivComm_quotQuotMk]
  exact congrArg (Ideal.Quotient.mk _) (hd (w z))

/-- The exceptional divisor on the actual surface blowup chart is the affine
tangent conic, scheme-theoretically. The equivalence sends both polynomial
coordinates to their blowup ratios. -/
theorem exceptional_conic_equiv (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) :
    let f := surfaceChartMap k F
    ∃ E : (Plane k ⧸ Ideal.span {planeConic q.xx q.xy q.xz q.yy q.yz q.zz}) ≃+*
      surfaceChart k F ⧸ Ideal.span {f (parameter k)},
      ∀ P, E (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (f (planeMap k P)) := by
  let f := surfaceChartMap k F
  let Q := planeConic q.xx q.xy q.xz q.yy q.yz q.zz
  let π := Ideal.Quotient.mk (Ideal.span {parameter k})
  obtain ⟨G,eq,_,_,d,hd⟩ := double_point_chart k F q initial nz
  have val : d.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {G})) = f := surfaceChartMap_unique k F _ hd
  obtain ⟨e,he⟩ := ambient_exceptional_plane k
  obtain ⟨b,hb⟩ := divided_equation_mod_parameter k F q initial eq
  have zero : π (parameter k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have fiber : e Q = π G := by rw [he,hb,map_add,map_mul,zero,zero_mul,add_zero]
  exact present_fiber (planeMap k) (parameter k) G Q f e he d (RingHom.congr_fun val) fiber

end Resolution.Lipman.FormalPointChart
