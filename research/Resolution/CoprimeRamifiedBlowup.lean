import research.Resolution.ExceptionalRootDivision
import Mathlib.Data.Int.GCD

/-! A pure cover ramified along one parameter with coprime exponents.
One blowup realizes the new uniformizer obtained from Bézout's identity. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry CategoryTheory PureCover
universe u

theorem pure_root_pow {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    AdjoinRoot.root (pureForm n (-c)) ^ n = AdjoinRoot.of _ c := by
  simpa only [map_neg,← sub_eq_add_neg,sub_eq_zero] using root_relation n (-c)

/-- Choose the two nonnegative exponents of the fractional generator. -/
theorem coprime_ramification_exponents {r n : ℕ} (hn : 1 < n) (cop : r.Coprime n) :
    ∃ i s : ℕ, i < n ∧ r*i=n*s+1 := by
  obtain ⟨i,small,eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hn
  refine ⟨i,r*i/n,small,?_⟩
  have sum := Nat.mod_add_div (r*i) n
  rw [eq] at sum
  omega

section Identities
variable {A : Type*} [CommRing A] {r i n s : ℕ}

private theorem unit_cancel (u : Aˣ) (c : ℕ) :
    (u : A)^c * (↑(u⁻¹) : A)^c = 1 := by rw [← mul_pow]; simp

private theorem newRootPowers (u : Aˣ) (a w : A) (eq : r*i=n*s+1) (rel : w^n=a*(u:A)^i) :
    (w^r*(↑(u⁻¹) : A)^s)^n = a^r*(u:A) ∧
    (w^r*(↑(u⁻¹) : A)^s)^i = a^s*w := by
  constructor
  · rw [mul_pow,pow_right_comm w,rel,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm i r,eq,pow_succ,Nat.mul_comm s n]
    calc
      a^r * ((u:A)^(n*s)*(u:A)) * (↑(u⁻¹) : A)^(n*s) =
          a^r*(u:A)*((u:A)^(n*s)*(↑(u⁻¹) : A)^(n*s)) := by ring
      _ = _ := by rw [unit_cancel,mul_one]
  · rw [mul_pow,← pow_mul,eq,pow_succ,pow_mul,rel,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm s i]
    calc
      a^s*(u:A)^(i*s)*w*(↑(u⁻¹) : A)^(i*s) = a^s*w*((u:A)^(i*s)*(↑(u⁻¹) : A)^(i*s)) := by ring
      _ = _ := by rw [unit_cancel,mul_one]

private theorem oldRootPowers (u : Aˣ) (a z : A) (eq : r*i=n*s+1) (rel : z^n=a^r*(u:A)) :
    (z^i)^n = (a^s)^n*(a*(u:A)^i) ∧
    (z^i)^r*(↑(u⁻¹) : A)^s = (a^s)^r*z := by
  constructor
  · rw [pow_right_comm z,rel,mul_pow,← pow_mul,eq,pow_succ,pow_mul,pow_right_comm a n s]
    ring
  · rw [← pow_mul,Nat.mul_comm i r,eq,pow_succ,pow_mul,rel,mul_pow,pow_right_comm a r s]
    calc
      (a^s)^r*(u:A)^s*z*(↑(u⁻¹) : A)^s = (a^s)^r*z*((u:A)^s*(↑(u⁻¹) : A)^s) := by ring
      _ = _ := by rw [unit_cancel,mul_one]

end Identities

/-- A single chart covers the blowup of (Zⁱ,aˢ), where ri=ns+1.
It is the finite, birational monic cover Wⁿ=a uⁱ. The map identifies
the original ordinate with Wʳu⁻ˢ, including in characteristic n. -/
theorem coprime_ramified_blowup {R : Type u} [CommRing R] [Nontrivial R]
    (n r i s : ℕ) (hn : 1 < n) (bez : r*i=n*s+1) (a : R) (u : Rˣ) (reg : a ∈ nonZeroDivisors R) :
    let F := pureForm n (-(a^r*(u:R)))
    let G := pureForm n (-(a*(u:R)^i))
    let z := AdjoinRoot.root F
    let x := (AdjoinRoot.of F a)^s
    let I := Ideal.span {z^i,x}
    ∃ (ι : AdjoinRoot F →+* AdjoinRoot G) (E : Spec (.of (AdjoinRoot G)) ≅ affineBlowUp I),
      ι.comp (AdjoinRoot.of F) = AdjoinRoot.of G ∧
      ι z = AdjoinRoot.root G ^ r * AdjoinRoot.of G ((↑(u⁻¹) : R)^s) ∧
      ι.Finite ∧ Function.Injective ι ∧
      CategoryStruct.comp E.hom (affineBlowUp.π I) = Spec.map (CommRingCat.ofHom ι) := by
  let F := pureForm n (-(a^r*(u:R)))
  let G := pureForm n (-(a*(u:R)^i))
  let A := AdjoinRoot F
  let B := AdjoinRoot G
  let hA := AdjoinRoot.of F
  let hB := AdjoinRoot.of G
  let z := AdjoinRoot.root F
  let w := AdjoinRoot.root G
  let x := (hA a)^s
  let I := Ideal.span {z^i,x}
  let D := affineBlowUpAlgebra I x
  let h := algebraMap A D
  let U := Units.map hB.toMonoidHom u
  have nw : w^n = hB a*(U:B)^i := by
    change w^n = hB a*(hB (u:R))^i
    rw [← map_pow,← map_mul]; exact pure_root_pow n _
  obtain ⟨law,num⟩ := newRootPowers U (hB a) w bez nw
  let y := w^r*(↑(U⁻¹) : B)^s
  have ly : y^n+hB (-(a^r*(u:R))) = 0 := by rw [map_neg,map_mul,map_pow,← sub_eq_add_neg,sub_eq_zero]; exact law
  obtain ⟨ι,base,ord⟩ := pure_lift n (-(a^r*(u:R))) hB y ly
  have ix : ι x = (hB a)^s := by
    change ι ((hA a)^s) = _
    rw [map_pow]; exact congrArg (·^s) (RingHom.congr_fun base a)
  have iz : ι (z^i) = ι x*w := by rw [map_pow,ord,ix]; exact num
  have ax : x ∈ I := Ideal.subset_span (by simp)
  have zm : z^i ∈ I := Ideal.subset_span (by simp)
  have image : I.map ι = Ideal.span {ι x} := by
    rw [show I = _ from rfl,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,iz,
      Ideal.span_insert,sup_eq_right,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have regular : ι x ∈ nonZeroDivisors B := ix ▸ pow_mem (pure_regular n hn a _ reg) s
  let δ := affineBlowUpAlgebra.lift ι ax regular image
  have dh : δ.comp h = ι := affineBlowUpAlgebra.lift_comp_algebraMap ι ax regular image
  have zmem := Ideal.mem_map_of_mem h zm
  rw [affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ax,Ideal.mem_span_singleton] at zmem
  obtain ⟨v,hv⟩ := zmem
  have regx : h x ∈ nonZeroDivisors D := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  let l := h.comp hA
  let V := Units.map l.toMonoidHom u
  have old : (h z)^n = (l a)^r*(V:D) := by
    change (h z)^n = h (hA a)^r*h (hA (u:R))
    rw [← map_pow,← map_pow,← map_mul,← hA.map_pow,← map_mul]
    exact congrArg h (pure_root_pow n _)
  obtain ⟨power,original⟩ := oldRootPowers V (l a) (h z) bez old
  have den : h x = (l a)^s := map_pow h _ _
  have hv' : (h z)^i = h x*v := (map_pow h z i).symm.trans hv
  have pv : v^n + l (-(a*(u:R)^i)) = 0 := by
    rw [map_neg,← sub_eq_add_neg,sub_eq_zero,map_mul,map_pow]
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem regx n)).mp
    rw [← mul_pow,← hv',den]
    exact power
  obtain ⟨ψ,pc,pr⟩ := pure_lift n (-(a*(u:R)^i)) l v pv
  have back : ψ.comp ι = h := by
    apply pure_ext
    · rw [RingHom.comp_assoc,base,pc]
    · change ψ (ι z) = h z
      have coef (c : R) : ψ (hB c) = l c := RingHom.congr_fun pc c
      rw [ord,show y = w^r*hB ((↑(u⁻¹) : R)^s) by simp [y,U],map_mul,map_pow,pr,coef]
      apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem regx r)).mp
      change (h x)^r*(v^r*l ((↑(u⁻¹) : R)^s)) = (h x)^r*h z
      rw [← mul_assoc,← mul_pow,← hv',den,map_pow]
      exact original
  have left : ψ.comp δ = RingHom.id D := by
    let uniq := affineBlowUpAlgebra.lift_unique h ax regx (affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ax)
    apply (uniq _ _).trans (uniq _ rfl).symm
    rw [RingHom.comp_assoc,dh,back]
  have right : δ.comp ψ = RingHom.id B := by
    apply pure_ext
    · rw [RingHom.comp_assoc,pc,← RingHom.comp_assoc,dh,base]; rfl
    · change δ (ψ w) = w
      rw [pr]
      apply (mul_cancel_left_mem_nonZeroDivisors regular).mp
      have e := congrArg δ hv
      rw [map_mul] at e
      change (δ.comp h) (z^i) = (δ.comp h) x * δ v at e
      rw [dh,iz] at e
      exact e.symm
  let E : D ≃+* B := RingEquiv.ofRingHom δ ψ right left
  have fin : hB.Finite := RingHom.finite_algebraMap.mpr ((ArtinSchreier.monic_coverPolynomial n hn 0 _).1.finite_adjoinRoot)
  have injh : Function.Injective h := fun a₁ a₂ eq =>
    IsLocalization.injective (Localization.Away x) (Submonoid.powers_le.mpr (pow_mem (pure_regular n hn a _ reg) s)) (congrArg Subtype.val eq)
  have zo : z^n = (hA a)^r*(Units.map hA.toMonoidHom u:Aˣ) := by
    change z^n = hA a^r*hA (u:R)
    rw [← map_pow,← map_mul]; exact pure_root_pow n _
  have mult := (oldRootPowers (Units.map hA.toMonoidHom u) (hA a) z bez zo).1
  have powI : (z^i)^n ∈ Ideal.span {x}^n := by rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,mult]; exact dvd_mul_right _ _
  let c : I := ⟨x,ax⟩
  have : IsIso (affineBlowUp.chart I c) := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (eq_top_iff.mpr (fun t _ => by
      obtain ⟨⟨b,hb⟩,yes⟩ := power_chart_cover ({x} : Set A) (z^i) n (by omega) powI t
      obtain rfl := Set.mem_singleton_iff.mp hb
      exact yes))
  refine ⟨ι,(Scheme.Spec.mapIso E.toCommRingCatIso.op) ≪≫ asIso (affineBlowUp.chart I c),base,?_,
    RingHom.Finite.of_comp_finite (base ▸ fin),dh ▸ E.injective.comp injh,?_⟩
  · change ι z = w^r*hB ((↑(u⁻¹) : R)^s)
    rw [ord]; simp [y,U]
  · change CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom E.toRingHom)) (affineBlowUp.chart I c)) _ = _
    rw [Category.assoc,affineBlowUp.chart_π,← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun f : A →+* B => Spec.map (CommRingCat.ofHom f)) dh

end Resolution.Inseparable
