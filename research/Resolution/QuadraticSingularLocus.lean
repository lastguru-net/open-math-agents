import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Length
import Mathlib.Tactic

/-! Quadrics in the square of a plane ideal of colength greater than one,
over a perfect field (Stacks 54.12.2). This controls the possible singular
centers above a rational double point, including in characteristic two. -/

noncomputable section
namespace Resolution.Lipman
open MvPolynomial
universe u
variable {k : Type u} [Field k]
private abbrev Plane (k : Type u) [Field k] := MvPolynomial (Fin 2) k

/-- Two affine-linear equations in the plane with independent linear parts
force both coordinates to be scalars. -/
private theorem dependent_equations {B : Type u} [CommRing B]
    (v : k →+* B) (x y : B)
    (wide : ¬ (Set.range v x ∧ Set.range v y)) {a b c d e f : k}
    (h : v a + v b*x + v c*y = 0) (h' : v d + v e*x + v f*y = 0) :
    b*f - c*e = 0 := by
  by_contra hn
  let D := b*f-c*e
  have hx : v D*x = v (c*d-f*a) := by
    dsimp [D]; simp only [map_sub,map_mul]
    linear_combination v f * h - v c * h'
  have hy : v D*y = v (e*a-b*d) := by
    dsimp [D]; simp only [map_sub,map_mul]
    linear_combination v b * h' - v e * h
  have solve {z : B} {w : k} (H : v D*z = v w) : Set.range v z := by
    refine ⟨D⁻¹*w,?_⟩
    rw [map_mul,← H,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
  exact wide ⟨solve hx,solve hy⟩

private theorem gradient_of_square {I : Ideal (Plane k)} {z : Plane k} (hz : z ∈ I^2) (i : Fin 2) :
    pderiv i z ∈ I := by
  rw [pow_two] at hz
  refine Submodule.smul_induction_on hz (fun a ha b hb => ?_) (fun z w hz hw => ?_)
  · change pderiv i (a*b) ∈ I
    rw [pderiv_mul]
    exact I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_right _ ha)
  · rw [map_add]
    exact I.add_mem hz hw

private theorem coordinates_not_scalar {I : Ideal (Plane k)} (high : 1 < Module.length k (Plane k ⧸ I)) :
    let q := Ideal.Quotient.mk I
    let v := q.comp (C : k →+* Plane k)
    ¬ (Set.range v (q (X 0)) ∧ Set.range v (q (X 1))) := by
  intro q v h
  have vars (i : Fin 2) : Set.range v (q (X i)) := by
    fin_cases i
    · exact h.1
    · exact h.2
  have sur : Function.Surjective v := by
    intro w
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective w
    induction s using MvPolynomial.induction_on with
    | C t => exact ⟨t,rfl⟩
    | add f g hf hg =>
      obtain ⟨t,ht⟩ := hf
      obtain ⟨u,hu⟩ := hg
      exact ⟨t+u,by rw [map_add,map_add,ht,hu]⟩
    | mul_X f i hf =>
      obtain ⟨t,ht⟩ := hf
      obtain ⟨u,hu⟩ := vars i
      exact ⟨t*u,by rw [map_mul,map_mul,ht,hu]⟩
  let l := Algebra.linearMap k (Plane k ⧸ I)
  have onto : Function.Surjective l := sur
  have bound := Module.length_le_of_surjective l onto
  exact (not_lt_of_ge (bound.trans_eq (by simp)) high)

/-- Coefficient equations for a scalar multiple of the square of an
affine-linear polynomial. -/
private def IsDoubleLine (a b c d e f : k) : Prop :=
  ∃ j g h i : k, a = j*g^2 ∧ b = 2*j*g*h ∧ c = 2*j*g*i ∧
    d = j*h^2 ∧ e = 2*j*h*i ∧ f = j*i^2

private theorem double_line_of_gradient [PerfectField k] {B : Type u} [CommRing B] [Nontrivial B]
    (v : k →+* B) (x y : B) (wide : ¬ (Set.range v x ∧ Set.range v y)) {a b c d e f : k}
    (dx : v b + v (2*d)*x + v e*y = 0) (dy : v c + v e*x + v (2*f)*y = 0)
    (dz : v (2*a) + v b*x + v c*y = 0) : IsDoubleLine a b c d e f := by
  have det := dependent_equations v x y wide dx dy
  have mix := dependent_equations v x y wide dx dz
  by_cases hd : (2 : k)*d = 0
  · have ee : e = 0 := by
      rw [hd,zero_mul,zero_sub,neg_eq_zero,mul_self_eq_zero] at det
      exact det
    subst e
    have hb : b = 0 := v.injective (by simpa only [hd,map_zero,zero_mul,add_zero] using dx)
    subst b
    by_cases two : (2 : k) = 0
    · have hchar : CharP k 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr two
      have hc : c = 0 := v.injective (by simpa only [two,zero_mul,map_zero,zero_mul,add_zero] using dy)
      subst c
      obtain ⟨g,hg⟩ := (PerfectRing.bijective_frobenius (R := k) (p := 2)).surjective a
      obtain ⟨h,hh⟩ := (PerfectRing.bijective_frobenius (R := k) (p := 2)).surjective d
      obtain ⟨i,hi⟩ := (PerfectRing.bijective_frobenius (R := k) (p := 2)).surjective f
      exact ⟨1,g,h,i,by simpa using hg.symm,by simp [two],by simp [two],by simpa using hh.symm,
        by simp [two],by simpa using hi.symm⟩
    · have dz' : v (2*a) + v c*y = 0 := by simpa using dz
      have dy' : v c + v (2*f)*y = 0 := by simpa using dy
      have dd : d = 0 := (mul_eq_zero.mp hd).resolve_left two
      subst d
      by_cases hf : f = 0
      · subst f
        have hc : c = 0 := v.injective (by simpa using dy')
        subst c
        exact ⟨a,1,0,0,by simp,by simp,by simp,by simp,by simp,by simp⟩
      · have ac : 2*a*(2*f) = c*c := v.injective (by
          simp only [map_mul]
          simp only [map_mul] at dz' dy'
          linear_combination (v 2 * v f)*dz' - v c*dy')
        refine ⟨(2*(2*f))⁻¹,c,0,2*f,?_,by ring,?_,by ring,by ring,?_⟩
        all_goals field_simp [two,hf] <;> linear_combination ac
  · have two : (2 : k) ≠ 0 := left_ne_zero_of_mul hd
    have nd : d ≠ 0 := right_ne_zero_of_mul hd
    have ac : 2*a*(2*d) = b*b := v.injective (by
      have cross := congrArg v mix
      simp only [map_sub,map_mul,map_zero] at cross
      simp only [map_mul] at dx dz ⊢
      linear_combination (v 2 * v d)*dz - v b*dx - y*cross)
    refine ⟨(2*(2*d))⁻¹,b,2*d,e,?_,?_,?_,?_,?_,?_⟩
    all_goals field_simp [two,nd] <;> first | linear_combination ac | linear_combination mix | linear_combination det

/-- The six-coefficient equation of a conic on a plane chart. -/
def planeConic (a b c d e f : k) : MvPolynomial (Fin 2) k :=
  C a + C b * X 0 + C c * X 1 + C d * X 0 ^ 2 + C e * X 0 * X 1 + C f * X 1 ^ 2

/-- The first coordinate derivative of the affine equation. -/
theorem planeConic_pderiv_zero (a b c d e f : k) :
    pderiv 0 (planeConic a b c d e f) = C b + C (2*d)*X 0 + C e*X 1 := by
  simp [planeConic, pderiv_X, map_ofNat]
  ring

/-- The second coordinate derivative of the affine equation. -/
theorem planeConic_pderiv_one (a b c d e f : k) :
    pderiv 1 (planeConic a b c d e f) = C c + C e*X 0 + C (2*f)*X 1 := by
  simp [planeConic, pderiv_X, map_ofNat]
  ring

/-- If the conic and its derivatives vanish modulo an ideal of colength
greater than one, the conic is a scalar multiple of a square. -/
theorem conic_double_line_of_singular_subscheme [PerfectField k] (I : Ideal (MvPolynomial (Fin 2) k))
    {a b c d e f : k} (high : 1 < Module.length k (MvPolynomial (Fin 2) k ⧸ I))
    (inside : planeConic a b c d e f ∈ I)
    (sing : ∀ i : Fin 2, pderiv i (planeConic a b c d e f) ∈ I) :
    ∃ j g h i : k, planeConic a b c d e f = C j*(C g+C h*X 0+C i*X 1)^2 := by
  let B := MvPolynomial (Fin 2) k ⧸ I
  let q := Ideal.Quotient.mk I
  let v := q.comp (C : k →+* MvPolynomial (Fin 2) k)
  let x := q (X 0)
  let y := q (X 1)
  have wide := coordinates_not_scalar high
  have nB : Nontrivial B := by
    rcases subsingleton_or_nontrivial B with small | large
    · exact (wide ⟨⟨0,Subsingleton.elim _ _⟩,⟨0,Subsingleton.elim _ _⟩⟩).elim
    · exact large
  have dx : v b + v (2*d)*x + v e*y = 0 := by
    have H := Ideal.Quotient.eq_zero_iff_mem.mpr (sing 0)
    simpa only [planeConic_pderiv_zero, v, x, y, q, RingHom.comp_apply, map_add, map_mul] using H
  have dy : v c + v e*x + v (2*f)*y = 0 := by
    have H := Ideal.Quotient.eq_zero_iff_mem.mpr (sing 1)
    simpa only [planeConic_pderiv_one, v, x, y, q, RingHom.comp_apply, map_add, map_mul] using H
  have zero : v a + v b*x + v c*y + v d*x^2 + v e*x*y + v f*y^2 = 0 := by
    have H := Ideal.Quotient.eq_zero_iff_mem.mpr inside
    simpa only [planeConic, v, x, y, q, RingHom.comp_apply, map_add, map_mul, map_pow] using H
  have dz : v (2*a) + v b*x + v c*y = 0 := by
    simp only [map_mul,map_ofNat] at dx dy ⊢
    linear_combination 2*zero-x*dx-y*dy
  obtain ⟨j,g,h,i,rfl,rfl,rfl,rfl,rfl,rfl⟩ := double_line_of_gradient v x y wide dx dy dz
  exact ⟨j,g,h,i,by simp only [planeConic,map_mul,map_pow,map_ofNat]; ring⟩

/-- Stacks 54.12.2 over a perfect field. A nondouble conic cannot vanish
to second order on a plane subscheme of colength greater than one. -/
theorem conic_double_line_of_mem_ideal_square [PerfectField k] (I : Ideal (MvPolynomial (Fin 2) k))
    {a b c d e f : k} (high : 1 < Module.length k (MvPolynomial (Fin 2) k ⧸ I))
    (sq : planeConic a b c d e f ∈ I^2) :
    ∃ j g h i : k, planeConic a b c d e f = C j*(C g+C h*X 0+C i*X 1)^2 :=
  conic_double_line_of_singular_subscheme I high (Ideal.pow_le_self (by decide : 2 ≠ 0) sq)
    (gradient_of_square sq)

/-- The ideal cutting out the singular subscheme in an affine plane chart. -/
def conicSingularIdeal (a b c d e f : k) : Ideal (MvPolynomial (Fin 2) k) :=
  let Q := planeConic a b c d e f
  Ideal.span {Q, pderiv 0 Q, pderiv 1 Q}

/-- A conic which is not a double line has singular subscheme of length at most one. -/
theorem conic_singular_colength_le_one [PerfectField k] {a b c d e f : k}
    (nd : ¬ ∃ j g h i : k, planeConic a b c d e f = C j*(C g+C h*X 0+C i*X 1)^2) :
    Module.length k (MvPolynomial (Fin 2) k ⧸ conicSingularIdeal a b c d e f) ≤ 1 := by
  by_contra! high
  apply nd (conic_double_line_of_singular_subscheme _ high (Ideal.subset_span (by simp)) ?_)
  intro i
  fin_cases i <;> apply Ideal.subset_span <;> simp

/-- A nonempty subscheme of affine space of length at most one is a reduced rational point. -/
private theorem ideal_eq_point_of_colength_le_one {σ : Type*} (I : Ideal (MvPolynomial σ k))
    (proper : I ≠ ⊤) (small : Module.length k (MvPolynomial σ k ⧸ I) ≤ 1) :
    ∃ pt : σ → k, I = RingHom.ker (eval pt) := by
  let B := MvPolynomial σ k ⧸ I
  let : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr proper
  let q := Ideal.Quotient.mk I
  let v := q.comp (C : k →+* MvPolynomial σ k)
  have lower := Module.length_le_of_injective (Algebra.linearMap k B) (algebraMap k B).injective
  have simple : IsSimpleModule k B := Module.length_eq_one_iff.mp
    (small.antisymm (by simpa using lower))
  have onto : Function.Surjective v := by
    let l := Algebra.linearMap k B
    change Function.Surjective l
    apply LinearMap.range_eq_top.mp
    apply (eq_bot_or_eq_top (LinearMap.range l)).resolve_left
    intro zero
    have mem : (1 : B) ∈ LinearMap.range l := ⟨1, map_one (algebraMap k B)⟩
    rw [zero, Submodule.mem_bot] at mem
    exact one_ne_zero mem
  choose pt hpt using fun i : σ => onto (q (X i))
  have hq : q = v.comp (eval pt) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      simp [v, q]
    · intro i
      simpa only [RingHom.comp_apply, eval_X] using (hpt i).symm
  refine ⟨pt, (Ideal.mk_ker (I := I)).symm.trans ?_⟩
  change RingHom.ker q = _
  rw [hq]
  exact RingHom.ker_comp_of_injective _ v.injective

/-- The affine singular subscheme of a nondouble conic is empty or a single reduced rational point. -/
theorem conic_singular_ideal_eq_top_or_point [PerfectField k] {a b c d e f : k}
    (nd : ¬ ∃ j g h i : k, planeConic a b c d e f = C j*(C g+C h*X 0+C i*X 1)^2) :
    conicSingularIdeal a b c d e f = ⊤ ∨
      ∃ pt : Fin 2 → k, conicSingularIdeal a b c d e f = RingHom.ker (eval pt) := by
  exact or_iff_not_imp_left.mpr fun proper =>
    ideal_eq_point_of_colength_le_one _ proper (conic_singular_colength_le_one nd)

/-- A prime where the conic has order at least two contains the singular ideal.
Clearing a local denominator and applying the product rule works at every prime. -/
theorem conic_singular_ideal_le_of_local_order_two {a b c d e f : k}
    (P : Ideal (MvPolynomial (Fin 2) k)) [hp : P.IsPrime]
    (ord : algebraMap _ (Localization.AtPrime P) (planeConic a b c d e f) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ 2) :
    conicSingularIdeal a b c d e f ≤ P := by
  let Q := planeConic a b c d e f
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P), ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at ord
  obtain ⟨s, hs, hsQ⟩ := ord
  have outside : s ∉ P := hs
  have inside : Q ∈ P := (hp.mem_or_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) hsQ)).resolve_left outside
  have deriv (i : Fin 2) : pderiv i Q ∈ P := by
    have h := gradient_of_square hsQ i
    rw [pderiv_mul] at h
    exact (hp.mem_or_mem ((P.add_mem_iff_right (P.mul_mem_left _ inside)).mp h)).resolve_left outside
  apply Ideal.span_le.mpr
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨inside, deriv 0, deriv 1⟩

/-- On a nondouble conic every prime of local order at least two equals the same rational point. -/
theorem conic_unique_rational_center_of_local_order_two [PerfectField k] {a b c d e f : k}
    (nd : ¬ ∃ j g h i : k, planeConic a b c d e f = C j*(C g+C h*X 0+C i*X 1)^2)
    (P : Ideal (MvPolynomial (Fin 2) k)) [hp : P.IsPrime]
    (ord : algebraMap _ (Localization.AtPrime P) (planeConic a b c d e f) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ 2) :
    conicSingularIdeal a b c d e f = P ∧ ∃ pt : Fin 2 → k, P = RingHom.ker (eval pt) := by
  have le := conic_singular_ideal_le_of_local_order_two P ord
  rcases conic_singular_ideal_eq_top_or_point nd with top | ⟨pt, hpt⟩
  · exact (hp.ne_top (top_le_iff.mp (top ▸ le))).elim
  · have max : (RingHom.ker (eval pt)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ (fun t => ⟨C t, eval_C t⟩)
    have eq := max.eq_of_le hp.ne_top (hpt ▸ le)
    exact ⟨hpt.trans eq, pt, eq.symm⟩

end Resolution.Lipman
