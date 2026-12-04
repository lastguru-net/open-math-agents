import research.Resolution.MonicCoverChartCover
import research.Resolution.PolynomialGraphQuotient
import research.Resolution.Cases.RegularModel
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! Blowup charts for the odd-axis threefold double cover. All charts
except the axial one are polynomial graphs. On the axial chart a point
blowup subtracts two from the exponent. -/

noncomputable section
namespace Resolution.OddDoubleCover
open AlgebraicGeometry CategoryTheory MvPolynomial affineBlowUpAlgebra
open scoped Classical
universe u
variable {k : Type u} [Field k]
private abbrev Idx := Option (Fin 3)
private abbrev P (k : Type u) [Field k] := MvPolynomial Idx k
private abbrev B (k : Type u) [Field k] := MvPolynomial (Fin 3) k

/-- The axis is the first base coordinate. The cover coordinate is indexed by none. -/
def equation (c : k) (r : ℕ) : P k :=
  X none^2 + X (some 1)*X (some 2) + C c*X (some 0)^r

abbrev Ring (c : k) (r : ℕ) := P k ⧸ Ideal.span {equation c r}
private abbrev q (c : k) (r : ℕ) := Ideal.Quotient.mk (Ideal.span {equation c r})
/-- The ideal of a coordinate blowup center on the cover. -/
abbrev center (c : k) (r : ℕ) (S : Set (Fin 3)) :=
  (coordinateIdeal k (MonicCover.coverCenter S)).map (q c r)
private abbrev chart (c : k) (r : ℕ) (S : Set (Fin 3)) (j : Fin 3) :=
  affineBlowUpAlgebra (center c r S) (q c r (X (some j)))
/-- The two transverse base coordinates defining the axial line. -/
abbrev plane : Set (Fin 3) := {1,2}

private theorem covering (c : k) (r : ℕ) (S : Set (Fin 3))
    (ord : X 1*X 2 + C c*X 0^r ∈ coordinateIdeal k S^2) (x : affineBlowUp (center c r S)) :
    ∃ j : S, x ∈ (affineBlowUp.chart (center c r S) ⟨q c r (X (some j.1)),
      Ideal.mem_map_of_mem _ (X_mem_coordinateIdeal k _ (by simp [MonicCover.coverCenter]))⟩).opensRange := by
  let f : Fin 2 → B k := ![X 1*X 2+C c*X 0^r,0]
  have F : MonicCover.equation 2 f = equation c r := by
    simp [MonicCover.equation,equation,Fin.sum_univ_two,f,add_assoc]
  have ord' (i : Fin 2) : f i ∈ coordinateIdeal k S ^ (2-(i : ℕ)) := by
    fin_cases i <;> simp [f,ord]
  have cov := MonicCover.coordinate_charts_cover S 2 f ord'
  let covered (H : P k) : Prop :=
    let qH := Ideal.Quotient.mk (Ideal.span {H})
    let I := (coordinateIdeal k (MonicCover.coverCenter S)).map qH
    ∀ y : affineBlowUp I, ∃ j : S, y ∈ (affineBlowUp.chart I ⟨qH (X (some j.1)),
      Ideal.mem_map_of_mem _ (X_mem_coordinateIdeal k _ (by simp [MonicCover.coverCenter]))⟩).opensRange
  exact (congrArg covered F).mp cov x

private theorem coeff_order (c : k) (r : ℕ) :
    X 1*X 2+C c*X 0^(r+2) ∈ coordinateIdeal k (Set.univ : Set (Fin 3))^2 := by
  let I := coordinateIdeal k (Set.univ : Set (Fin 3))
  have mem (i : Fin 3) : X i ∈ I := X_mem_coordinateIdeal k _ (Set.mem_univ _)
  apply Ideal.add_mem
  · rw [pow_two]
    exact Ideal.mul_mem_mul (mem 1) (mem 2)
  · rw [pow_add,← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (mem 0) 2)

private theorem chart_X (S : Set (Fin 3)) (j : Fin 3) (i : Idx) :
    chartSubst k (MonicCover.coverCenter S) (some j) (X i) =
      if i ∈ MonicCover.coverCenter S ∧ i ≠ some j then X i * X (some j) else X i := by
  classical
  split_ifs with h
  · exact chartSubst_X_of_mem _ _ _ h.1 h.2
  · exact chartSubst_X_of_not _ _ _ h

private theorem primitive (G : P k) (j : Fin 3) (ev : eval (fun i : Idx => if i = none then 1 else 0) G = 1) :
    ¬ (X (some j) : P k) ∣ G := by
  rintro ⟨v,h⟩
  rw [h] at ev
  simp at ev

/-- The chart in the W direction of the point blowup is precisely the
odd-axis model with exponent reduced by two. -/
theorem axial_chart (c : k) (r : ℕ) :
    Nonempty (chart c (r+2) Set.univ 0 ≃+* Ring c r) := by
  have tr : chartSubst k (MonicCover.coverCenter Set.univ) (some 0) (equation c (r+2)) =
      X (some 0)^2*equation c r := by
    simp only [equation,map_add,map_mul,map_pow,chart_X]
    simp [MonicCover.coverCenter,pow_add]
    ring
  have pr : ¬ (X (some 0) : P k) ∣ equation c r := by
    by_cases zero : r = 0
    · subst r
      rintro ⟨v,h⟩
      let t : Idx → Polynomial k := fun i => if i = none then Polynomial.X else 0
      have eq := congrArg (aeval (R := k) t) h
      have e : (Polynomial.X : Polynomial k)^2 + Polynomial.C c = 0 := by
        simpa [equation,t] using eq
      have a := congrArg (fun f : Polynomial k => f.coeff 2) e
      simp at a
    · exact primitive _ 0 (by simp [equation,zero])
  obtain ⟨e,_⟩ := Lipman.coordinate_hypersurface_chart (MonicCover.coverCenter Set.univ) (some 0)
    (by simp [MonicCover.coverCenter]) _ _ 2 tr pr
  exact ⟨e⟩

private def graph (j : Idx) (g : MvPolynomial {i : Idx // i ≠ j} k) (F : P k)
    (eq : F = X j - rename Subtype.val g) :
    (P k ⧸ Ideal.span {F}) ≃+* MvPolynomial {i : Idx // i ≠ j} k := by
  subst F
  exact Lipman.polynomialGraphQuotient j g

private theorem side_chart (c : k) (r : ℕ) (S : Set (Fin 3)) (j o : Fin 3)
    (side : (j = 1 ∧ o = 2) ∨ (j = 2 ∧ o = 1))
    (kind : S = Set.univ ∨ (S = plane ∧ c = 0)) :
    Nonempty (chart c (r+2) S j ≃+* MvPolynomial {i : Idx // i ≠ some o} k) := by
  let G : P k := X (some o) + (X none^2 + C c*X (some j)^r*X (some 0)^(r+2))
  have mem : some j ∈ MonicCover.coverCenter S := by
    rcases kind with rfl | ⟨rfl,_⟩ <;> rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [MonicCover.coverCenter,plane]
  have tr : chartSubst k (MonicCover.coverCenter S) (some j) (equation c (r+2)) =
      X (some j)^2*G := by
    rcases kind with rfl | ⟨rfl,rfl⟩ <;> rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [G,equation,map_add,map_mul,map_pow,chart_X] <;>
      simp [MonicCover.coverCenter,plane,pow_add,mul_pow] <;> ring
  have pr : ¬ (X (some j) : P k) ∣ G := primitive G j (by simp [G])
  obtain ⟨e,_⟩ := Lipman.coordinate_hypersurface_chart (MonicCover.coverCenter S) (some j)
    mem _ G 2 tr pr
  let v (i : Idx) (h : i ≠ some o) : MvPolynomial {i : Idx // i ≠ some o} k := X ⟨i,h⟩
  have jo : some j ≠ some o := by rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have wo : some 0 ≠ some o := by rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  refine ⟨e.trans (graph (some o) (-(v none (by simp)^2 + C c*v (some j) jo^r*v (some 0) wo^(r+2))) G ?_)⟩
  simp [G,v]
  ring

/-- The final exponent-one model is a polynomial graph. -/
theorem regular_linear (c : k) (nz : c ≠ 0) : IsRegularRing (Ring c 1) := by
  let w : Idx := some 0
  let v (i : Idx) (ne : i ≠ w) : MvPolynomial {i : Idx // i ≠ w} k := X ⟨i,ne⟩
  let g := -C c⁻¹*(v none (by decide)^2+v (some 1) (by decide)*v (some 2) (by decide))
  have eq : equation c 1 = C c*(X w-rename Subtype.val g) := by
    have unit : (C c : P k)*C c⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ nz,map_one]
    simp [equation,w,g,v,mul_add,mul_sub,← mul_assoc,unit]
    ring
  have ideal : Ideal.span {equation c 1} = Ideal.span {X w-rename Subtype.val g} := by
    rw [eq,Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr nz).map C) _]
  let e := (Ideal.quotEquivOfEq ideal).trans (Lipman.polynomialGraphQuotient w g)
  exact IsRegularRing.of_ringEquiv e.symm

private theorem regular_chart_point {A : Type u} [CommRing A] (I : Ideal A) (a : I)
    (x : affineBlowUp I) (hx : x ∈ (affineBlowUp.chart I a).opensRange)
    (reg : IsRegularRing (affineBlowUpAlgebra I a.val)) :
    IsRegularLocalRing ((affineBlowUp I).presheaf.stalk x) := by
  obtain ⟨y,rfl⟩ := hx
  let j := affineBlowUp.chart I a
  exact IsRegularLocalRing.of_ringEquiv ((Spec.stalkIso (.of (affineBlowUpAlgebra I a.val)) y).commRingCatIsoToRingEquiv.symm.trans
    (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.symm)

/-- After one actual point blowup, the smaller model embeds openly
and every stalk outside its image is regular. -/
theorem point_step (c : k) (r : ℕ) :
    ∃ j : Spec (.of (Ring c r)) ⟶ affineBlowUp (center c (r+2) Set.univ),
      IsOpenImmersion j ∧ ∀ x, x ∉ Set.range j →
        IsRegularLocalRing ((affineBlowUp (center c (r+2) Set.univ)).presheaf.stalk x) := by
  let I := center c (r+2) Set.univ
  let a (i : Fin 3) : I := ⟨q c (r+2) (X (some i)), Ideal.mem_map_of_mem _
    (X_mem_coordinateIdeal k _ (by simp [MonicCover.coverCenter]))⟩
  obtain ⟨e⟩ := axial_chart c r
  let h := Spec.map e.toCommRingCatIso.hom
  have : IsIso h := inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))
  refine ⟨h ≫ affineBlowUp.chart I (a 0),inferInstance,?_⟩
  intro x outside
  obtain ⟨⟨i,_⟩,hi⟩ := covering c (r+2) Set.univ (coeff_order c r) x
  change x ∈ (affineBlowUp.chart I (a i)).opensRange at hi
  fin_cases i
  · obtain ⟨y,hy⟩ := hi
    obtain ⟨t,ht⟩ := h.surjective y
    exact False.elim (outside ⟨t,by simpa [Scheme.Hom.comp_apply,ht] using hy⟩)
  · obtain ⟨e⟩ := side_chart c r Set.univ 1 2 (Or.inl ⟨rfl,rfl⟩) (Or.inl rfl)
    have : IsRegularRing (affineBlowUpAlgebra I (a 1).val) := IsRegularRing.of_ringEquiv e.symm
    exact regular_chart_point I _ x hi this
  · obtain ⟨e⟩ := side_chart c r Set.univ 2 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl rfl)
    have : IsRegularRing (affineBlowUpAlgebra I (a 2).val) := IsRegularRing.of_ringEquiv e.symm
    exact regular_chart_point I _ x hi this

/-- For a vanishing axis coefficient the single blowup of the singular
line has regular stalks everywhere. -/
theorem regular_line_blowup (r : ℕ) :
    IsRegular (affineBlowUp (center (0 : k) (r+2) plane)) := by
  let I := center (0 : k) (r+2) plane
  have ord : X 1*X 2+C (0 : k)*X 0^(r+2) ∈ coordinateIdeal k plane^2 := by
    rw [map_zero,zero_mul,add_zero,pow_two]
    exact Ideal.mul_mem_mul (X_mem_coordinateIdeal k _ (by decide : (1 : Fin 3) ∈ plane))
      (X_mem_coordinateIdeal k _ (by decide : (2 : Fin 3) ∈ plane))
  constructor
  intro x
  obtain ⟨⟨i,inside⟩,hi⟩ := covering (0 : k) (r+2) plane ord x
  have cases : i = 1 ∨ i = 2 := inside
  rcases cases with rfl | rfl
  · obtain ⟨e⟩ := side_chart (0 : k) r plane 1 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
    have : IsRegularRing (chart (0 : k) (r+2) plane 1) := IsRegularRing.of_ringEquiv e.symm
    exact regular_chart_point I _ x hi this
  · obtain ⟨e⟩ := side_chart (0 : k) r plane 2 1 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
    have : IsRegularRing (chart (0 : k) (r+2) plane 2) := IsRegularRing.of_ringEquiv e.symm
    exact regular_chart_point I _ x hi this

/-- The chart in the X direction is a domain and the map to it is injective. -/
theorem model_domain (c : k) (r : ℕ) : IsDomain (Ring c (r+2)) := by
  let x : P k := X (some 1)
  have px : Prime x := MvPolynomial.X_prime
  have : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime px.ne_zero).mpr px
  have reg : q c (r+2) x ∈ nonZeroDivisors (Ring c (r+2)) := by
    apply Lipman.parameter_regular_mod_strict_transform x _ (mem_nonZeroDivisors_iff_ne_zero.mpr px.ne_zero)
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro zero
    have dv := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zero)
    exact primitive _ 1 (by simp [equation,pow_add]) dv
  let D := chart c (r+2) Set.univ 1
  obtain ⟨e⟩ := side_chart c r Set.univ 1 2 (Or.inl ⟨rfl,rfl⟩) (Or.inl rfl)
  have : IsDomain D := e.injective.isDomain e.toRingHom
  have inj : Function.Injective (algebraMap (Ring c (r+2)) D) := by
    intro b d eq
    exact IsLocalization.injective (Localization.Away (q c (r+2) x)) (Submonoid.powers_le.mpr reg)
      (congrArg Subtype.val eq)
  exact inj.isDomain (algebraMap _ D)

/-- The ideal of the origin is maximal over the original field. -/
theorem vertex_maximal (c : k) (r : ℕ) : (center c (r+1) Set.univ).IsMaximal := by
  let I := coordinateIdeal k (MonicCover.coverCenter (Set.univ : Set (Fin 3)))
  have all : MonicCover.coverCenter (Set.univ : Set (Fin 3)) = Set.univ := by
    ext i
    cases i <;> simp [MonicCover.coverCenter]
  have eqI : I = RingHom.ker (constantCoeff : P k →+* k) := by
    have eq : I = idealOfVars Idx k := by simp [I,all,coordinateIdeal,idealOfVars]
    ext f
    rw [eq,← pow_one (idealOfVars Idx k),mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff,RingHom.mem_ker,constantCoeff_eq]
  have : I.IsMaximal := eqI ▸ RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a,by simp⟩)
  apply Ideal.IsMaximal.map_of_surjective_of_ker_le (m := I) Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker,Ideal.span_singleton_le_iff_mem,eqI,RingHom.mem_ker]
  simp [equation,pow_succ]

/-- A rational point with X=1 lies outside either of the chosen centers. -/
theorem center_complement (c : k) (r : ℕ) (S : Set (Fin 3)) (hx : (1 : Fin 3) ∈ S) :
    ∃ a : Spec (.of (Ring c (r+1))), a ∉ PrimeSpectrum.zeroLocus (center c (r+1) S : Set _) := by
  let t : Idx → k := fun i => if i = some 1 then 1 else 0
  let e := eval t
  have van : e (equation c (r+1)) = 0 := by simp [e,equation,t,pow_succ]
  let f := Ideal.Quotient.lift (Ideal.span {equation c (r+1)}) e
    (by
      change Ideal.span {_} ≤ RingHom.ker e
      exact (Ideal.span_singleton_le_iff_mem _).mpr van)
  let a : PrimeSpectrum (Ring c (r+1)) := ⟨RingHom.ker f,RingHom.ker_isPrime _⟩
  refine ⟨a,fun h => ?_⟩
  have mem : q c (r+1) (X (some 1)) ∈ center c (r+1) S :=
    Ideal.mem_map_of_mem _ (X_mem_coordinateIdeal k _ (by simpa [MonicCover.coverCenter] using hx))
  have abs := h mem
  change e (X (some 1)) = 0 at abs
  simp [e,t] at abs

end Resolution.OddDoubleCover
