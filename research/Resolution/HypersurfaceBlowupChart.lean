import research.Resolution.ReesBlowupCharts

/-! A chart of a point blowup of a hypersurface, computed inside the ambient
blowup chart by division by the exceptional parameter. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry

variable {A : Type*} [CommRing A]

/-- If the restriction of the divided equation to the exceptional divisor is a
nonzerodivisor, the exceptional parameter stays a nonzerodivisor on the hypersurface. -/
theorem parameter_regular_mod_strict_transform (a g : A) (ha : a ∈ nonZeroDivisors A)
    (hg : Ideal.Quotient.mk (Ideal.span {a}) g ∈ nonZeroDivisors (A ⧸ Ideal.span {a})) :
    Ideal.Quotient.mk (Ideal.span {g}) a ∈ nonZeroDivisors (A ⧸ Ideal.span {g}) := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro z zero
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at zero
  obtain ⟨t, ht⟩ := zero
  let q := Ideal.Quotient.mk (Ideal.span {a})
  have qa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have qt : q t * q g = 0 := by
    rw [mul_comm, ← map_mul, ← ht, map_mul, qa, mul_zero]
  have div : a ∣ t := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp ((mem_nonZeroDivisors_iff_right.mp hg) _ qt))
  obtain ⟨u, rfl⟩ := div
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨u,(mul_cancel_right_mem_nonZeroDivisors ha).mp ?_⟩
  rw [ht]
  ring

private theorem eq_of_chart_comp {S : Type*} [CommRing S] {I : Ideal A} {a : A} (ha : a ∈ I)
    (f g : affineBlowUpAlgebra I a →+* S) (base : A →+* S)
    (reg : base a ∈ nonZeroDivisors S)
    (hf : f.comp (algebraMap A _) = base) (hg : g.comp (algebraMap A _) = base) : f = g := by
  apply RingHom.ext
  intro z
  obtain ⟨n,x,_,eq⟩ := (affineBlowUpAlgebra.mem_iff ha z).mp z.property
  exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem reg n)).mp
    ((affineBlowUpAlgebra.mul_pow_of_comp_eq base f hf z x n eq).trans
      (affineBlowUpAlgebra.mul_pow_of_comp_eq base g hg z x n eq).symm)

private theorem exists_chart_map {T : Type*} [CommRing T] (I : Ideal A) (a : A)
    (β : A →+* T) (ha : a ∈ I) (reg : β a ∈ nonZeroDivisors T)
    (gen : I.map β = Ideal.span {β a}) :
    ∃ δ : affineBlowUpAlgebra I a →+* T, δ.comp (algebraMap A _) = β :=
  ⟨affineBlowUpAlgebra.lift β ha reg gen, affineBlowUpAlgebra.lift_comp_algebraMap β ha reg gen⟩

private theorem quotient_chart_equiv {B Q : Type*} [CommRing B] [CommRing Q]
    {I : Ideal A} {a : A} (ha : a ∈ I) (q : A →+* B) (onto : Function.Surjective q)
    (u : affineBlowUpAlgebra I a →+* Q) (ontoU : Function.Surjective u) (v : B →+* Q)
    (base : ∀ x : A, v (q x) = u (algebraMap A _ x))
    (reg : v (q a) ∈ nonZeroDivisors Q)
    (w : Q →+* affineBlowUpAlgebra (I.map q) (q a))
    (coeff : ∀ x : A, w (u (algebraMap A _ x)) = algebraMap B _ (q x)) :
    ∃ e : Q ≃+* affineBlowUpAlgebra (I.map q) (q a), e.toRingHom = w := by
  let C := affineBlowUpAlgebra I a
  let D := affineBlowUpAlgebra (I.map q) (q a)
  let i := algebraMap A C
  let j := algebraMap B D
  have ha' : q a ∈ I.map q := Ideal.mem_map_of_mem q ha
  have gen : (I.map q).map v = Ideal.span {v (q a)} := by
    have eq : v.comp q = u.comp i := RingHom.ext base
    rw [Ideal.map_map, eq, base, ← Ideal.map_map, affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha,
      Ideal.map_span, Set.image_singleton]
  obtain ⟨back,extend⟩ := exists_chart_map (I.map q) (q a) v ha' reg gen
  have backCoeff (x : B) : back (j x) = v x := RingHom.congr_fun extend x
  have left : w.comp back = RingHom.id D := by
    refine eq_of_chart_comp ha' (w.comp back) (RingHom.id D) j
      affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors ?_ rfl
    apply RingHom.ext
    intro x
    obtain ⟨y,rfl⟩ := onto x
    exact (congrArg w (backCoeff (q y))).trans ((congrArg w (base y)).trans (coeff y))
  have right : back.comp w = RingHom.id Q := by
    have uc : (back.comp w).comp u = u := by
      refine eq_of_chart_comp ha _ _ (u.comp i) ((base a) ▸ reg) ?_ rfl
      exact RingHom.ext fun x => (congrArg back (coeff x)).trans ((backCoeff (q x)).trans (base x))
    apply RingHom.ext
    intro x
    obtain ⟨y,rfl⟩ := ontoU x
    exact RingHom.congr_fun uc y
  exact ⟨RingEquiv.ofRingHom w back left right, rfl⟩

private theorem factor_single {S : Type*} [CommRing S] (x : A) (f : A →+* S) (hx : f x = 0) :
    ∃ g : (A ⧸ Ideal.span {x}) →+* S, ∀ z, g (Ideal.Quotient.mk _ z) = f z :=
  ⟨Ideal.Quotient.lift _ f (fun _ hz => ((Ideal.span_singleton_le_iff_mem (RingHom.ker f)).mpr hx) hz),
    fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- The chart over A/(F) is the ambient chart modulo G when the pullback of F
is a power of the exceptional parameter times G, and G restricts regularly
to the exceptional divisor. The equivalence respects coefficients from A. -/
theorem hypersurface_blowup_chart_equiv {I : Ideal A} {a : A} (ha : a ∈ I) (F : A) (n : ℕ)
    (G : affineBlowUpAlgebra I a)
    (pullback : algebraMap A _ F = (algebraMap A (affineBlowUpAlgebra I a) a)^n * G)
    (transverse : Ideal.Quotient.mk (Ideal.span {algebraMap A (affineBlowUpAlgebra I a) a}) G ∈
      nonZeroDivisors _) :
    let q := Ideal.Quotient.mk (Ideal.span {F})
    let C := affineBlowUpAlgebra I a
    let D := affineBlowUpAlgebra (I.map q) (q a)
    ∃ e : (C ⧸ Ideal.span {G}) ≃+* D, ∀ x : A,
      e (Ideal.Quotient.mk _ (algebraMap A C x)) = algebraMap _ D (q x) := by
  let q := Ideal.Quotient.mk (Ideal.span {F})
  let B := A ⧸ Ideal.span {F}
  let C := affineBlowUpAlgebra I a
  let D := affineBlowUpAlgebra (I.map q) (q a)
  let Q := C ⧸ Ideal.span {G}
  let π := Ideal.Quotient.mk (Ideal.span {G})
  let i := algebraMap A C
  let j := algebraMap B D
  let base := j.comp q
  have ha' : q a ∈ I.map q := Ideal.mem_map_of_mem q ha
  have reg : base a ∈ nonZeroDivisors D := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have gen : I.map base = Ideal.span {base a} := by
    rw [show base = j.comp q from rfl, ← Ideal.map_map]
    exact affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha'
  obtain ⟨f, fbase⟩ := exists_chart_map I a base ha reg gen
  have fcoeff (x : A) : f (i x) = base x := RingHom.congr_fun fbase x
  have qF : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have fG : f G = 0 := by
    apply (mem_nonZeroDivisors_iff_right.mp (pow_mem reg n))
    rw [mul_comm, ← fcoeff, ← map_pow, ← map_mul, ← pullback, fcoeff]
    exact (congrArg j qF).trans (map_zero j)
  obtain ⟨forward, forward_mk⟩ := factor_single (A := C) (S := D) G f fG
  let coeff : A →+* Q := π.comp i
  have coeffF : coeff F = 0 := by
    change π (algebraMap A C F) = 0
    rw [pullback, map_mul, show π G = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _), mul_zero]
  obtain ⟨backBase, back_mk⟩ := factor_single (A := A) (S := Q) F coeff coeffF
  have qreg : coeff a ∈ nonZeroDivisors Q :=
    parameter_regular_mod_strict_transform _ _ affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors transverse
  have backReg : backBase (q a) ∈ nonZeroDivisors Q := (back_mk a).symm ▸ qreg
  have compat (x : A) : forward (π (i x)) = j (q x) := (forward_mk _).trans (fcoeff x)
  obtain ⟨e,he⟩ := quotient_chart_equiv (A := A) (B := B) (Q := Q) (I := I) (a := a)
    ha q (Ideal.Quotient.mk_surjective (I := Ideal.span {F})) π
    (Ideal.Quotient.mk_surjective (I := Ideal.span {G})) backBase back_mk backReg forward compat
  exact ⟨e,fun x => (RingHom.congr_fun he (π (i x))).trans (compat x)⟩

end Resolution.Lipman
