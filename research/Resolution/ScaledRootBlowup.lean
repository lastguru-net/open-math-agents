import research.Resolution.MonicCoverChartCover
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Flat.TorsionFree

/-! Dividing a root by a regular base function is the blowup of the
two-generated ideal (a,Z), for any monic equation. -/
noncomputable section
namespace Resolution
open AlgebraicGeometry CategoryTheory
universe u

theorem monic_regular {R : Type*} [CommRing R] {G : Polynomial R} (mon : G.Monic)
    (a : R) (reg : a ∈ nonZeroDivisors R) : AdjoinRoot.of G a ∈ nonZeroDivisors _ := by
  let B := AdjoinRoot G
  let : Module.Free R B := mon.free_adjoinRoot
  have sm := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) reg
  apply mem_nonZeroDivisors_iff_right.mpr
  intro y zero
  apply sm
  change a • y=a • (0:B)
  rw [smul_zero,Algebra.smul_def]
  change algebraMap R (AdjoinRoot G) a*y=0
  rwa [AdjoinRoot.algebraMap_eq,mul_comm]

/-- On the a-chart the new generator Z/a satisfies the original monic
equation. Monicity ensures this chart covers the entire blowup. -/
theorem scaled_root_division {R : Type u} [CommRing R] [Nontrivial R] (G : Polynomial R) (mon : G.Monic)
    (a : R) (reg : a ∈ nonZeroDivisors R) :
    let F := G.scaleRoots a
    let x := AdjoinRoot.of F a
    let z := AdjoinRoot.root F
    let I := Ideal.span {z,x}
    ∃ (ι : AdjoinRoot F →+* AdjoinRoot G) (E : affineBlowUpAlgebra I x ≃+* AdjoinRoot G),
      ι.comp (AdjoinRoot.of F) = AdjoinRoot.of G ∧ ι z = AdjoinRoot.of G a*AdjoinRoot.root G ∧
      ι.Finite ∧ Function.Injective ι ∧ E.toRingHom.comp (algebraMap (AdjoinRoot F) _) = ι ∧
      ∀ y : affineBlowUp I, y ∈ (affineBlowUp.chart I ⟨x,Ideal.subset_span (by simp)⟩).opensRange := by
  classical
  let F := G.scaleRoots a
  let A := AdjoinRoot F
  let B := AdjoinRoot G
  let i := AdjoinRoot.of F
  let j := AdjoinRoot.of G
  let z := AdjoinRoot.root F
  let w := AdjoinRoot.root G
  let x := i a
  let I := Ideal.span {z,x}
  let D := affineBlowUpAlgebra I x
  let h := algebraMap A D
  have zx : z ∈ I := Ideal.subset_span (by simp)
  have ax : x ∈ I := Ideal.subset_span (by simp)
  have law : F.eval₂ j (j a*w)=0 := Polynomial.scaleRoots_eval₂_eq_zero (s := a) j (AdjoinRoot.eval₂_root G)
  let ι := AdjoinRoot.lift j (j a*w) law
  have base : ι.comp i=j := AdjoinRoot.lift_comp_of law
  have ord : ι z=j a*w := AdjoinRoot.lift_root law
  have ix : ι x = j a := RingHom.congr_fun base a
  have image : I.map ι = Ideal.span {ι x} := by
    rw [show I = _ from rfl,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    rw [ord,ix,Ideal.span_insert,sup_eq_right,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have regular : ι x ∈ nonZeroDivisors B := by rw [ix]; exact monic_regular mon a reg
  let δ := affineBlowUpAlgebra.lift ι ax regular image
  have dh : δ.comp h = ι := affineBlowUpAlgebra.lift_comp_algebraMap ι ax regular image
  have zmem := Ideal.mem_map_of_mem h zx
  rw [affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ax,Ideal.mem_span_singleton] at zmem
  obtain ⟨v,hv⟩ := zmem
  have regx : h x ∈ nonZeroDivisors D := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have eqv : G.eval₂ (h.comp i) v=0 := by
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem regx G.natDegree)).mp
    have old := congrArg h (AdjoinRoot.eval₂_root F)
    rw [Polynomial.hom_eval₂,map_zero] at old
    change F.eval₂ (h.comp i) (h z)=0 at old
    rw [hv] at old
    change (G.scaleRoots a).eval₂ (h.comp i) ((h.comp i) a*v)=0 at old
    rw [Polynomial.scaleRoots_eval₂_mul] at old
    rw [mul_zero]
    exact old
  let ψ := AdjoinRoot.lift (h.comp i) v eqv
  have pc : ψ.comp j=h.comp i := AdjoinRoot.lift_comp_of eqv
  have pr : ψ w=v := AdjoinRoot.lift_root eqv
  have back : ψ.comp ι = h := by
    apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,base,pc]
    · change ψ (ι z) = h z
      rw [ord,map_mul,pr,hv]
      exact congrArg (·*v) (RingHom.congr_fun pc a)
  have left : ψ.comp δ = RingHom.id D := by
    let inj := affineBlowUpAlgebra.lift_unique h ax regx (affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ax)
    apply (inj _ _).trans (inj _ rfl).symm
    rw [RingHom.comp_assoc,dh,back]
  have right : δ.comp ψ = RingHom.id B := by
    apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,pc,← RingHom.comp_assoc,dh,base]
      rfl
    · change δ (ψ w) = w
      rw [pr]
      apply (mul_cancel_left_mem_nonZeroDivisors regular).mp
      have eq := congrArg δ hv
      rw [map_mul] at eq
      change (δ.comp h) z = (δ.comp h) x * δ v at eq
      rw [dh,ord,← ix] at eq
      exact eq.symm
  let E : D ≃+* B := RingEquiv.ofRingHom δ ψ right left
  have fin : j.Finite := RingHom.finite_algebraMap.mpr mon.finite_adjoinRoot
  have injh : Function.Injective h := fun a₁ a₂ eq =>
    IsLocalization.injective (Localization.Away x) (Submonoid.powers_le.mpr (monic_regular ((Polynomial.monic_scaleRoots_iff a).mpr mon) a reg)) (congrArg Subtype.val eq)
  let n := G.natDegree
  let f (t : Fin n) := i (F.coeff t)
  have coeffs (t : Fin n) : f t ∈ Ideal.span {x}^(n-(t:ℕ)) := by
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    change x^(n-(t:ℕ)) ∣ i ((G.scaleRoots a).coeff t)
    rw [Polynomial.coeff_scaleRoots,map_mul,map_pow]
    exact dvd_mul_left _ _
  have equation : z^n + ∑ t : Fin n, f t*z^(t:ℕ)=0 := by
    have old := AdjoinRoot.eval₂_root F
    rw [Polynomial.eval₂_eq_sum_range] at old
    have deg : F.natDegree=n := Polynomial.natDegree_scaleRoots _ _
    rw [deg,Finset.sum_range_succ,← Fin.sum_univ_eq_sum_range] at old
    have lead : F.coeff n=1 := (Polynomial.coeff_scaleRoots_natDegree G a).trans mon
    simpa only [lead,map_one,one_mul,add_comm,f,z,i] using old
  refine ⟨ι,E,base,ord,RingHom.Finite.of_comp_finite (base ▸ fin),?_,dh,fun y => ?_⟩
  · exact dh ▸ E.injective.comp injh
  obtain ⟨⟨r,hr⟩,point⟩ := MonicCover.integral_chart_cover ({x} : Set A) z n f coeffs equation y
  obtain rfl := Set.mem_singleton_iff.mp hr
  exact point

/-- The finite birational modification and the isomorphism identifying its
source with the blowup, over the undivided cover. -/
theorem scaled_root_blowup {R : Type u} [CommRing R] [Nontrivial R]
    (G : Polynomial R) (mon : G.Monic) (a : R) (reg : a ∈ nonZeroDivisors R) :
    let F := G.scaleRoots a
    let z := AdjoinRoot.root F
    let I := Ideal.span {z,AdjoinRoot.of F a}
    ∃ (ι : AdjoinRoot F →+* AdjoinRoot G) (E : Spec (.of (AdjoinRoot G)) ≅ affineBlowUp I),
      ι.comp (AdjoinRoot.of F) = AdjoinRoot.of G ∧ ι z = AdjoinRoot.of G a*AdjoinRoot.root G ∧
      ι.Finite ∧ Function.Injective ι ∧ (CategoryStruct.comp E.hom (affineBlowUp.π I) = Spec.map (CommRingCat.ofHom ι)) := by
  intro F z I
  obtain ⟨ι,e,base,ord,fin,inj,eq,cover⟩ := scaled_root_division G mon a reg
  let c : I := ⟨AdjoinRoot.of F a,Ideal.subset_span (by simp)⟩
  have : IsIso (affineBlowUp.chart I c) := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (eq_top_iff.mpr (fun y _ => cover y))
  refine ⟨ι,(Scheme.Spec.mapIso e.toCommRingCatIso.op) ≪≫ asIso (affineBlowUp.chart I c),
    base,ord,fin,inj,?_⟩
  change CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (affineBlowUp.chart I c)) _ = _
  rw [Category.assoc,affineBlowUp.chart_π,← Spec.map_comp,← CommRingCat.ofHom_comp,eq]

end Resolution
