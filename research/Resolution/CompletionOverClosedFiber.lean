import research.Resolution.CompletionQuotients
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.Maps

/-! Completing the base preserves the formal neighborhood of any closed
subscheme supported scheme-theoretically on the closed fiber. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing TensorProduct
open scoped TensorProduct
set_option maxHeartbeats 450000
universe u v
variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (D : Type v) [CommRing D] [Algebra A D]

private theorem approximation_in_completion (b : AdicCompletion (maximalIdeal A) A) (n : ℕ) :
    ∃ a : A, b - algebraMap A _ a ∈ ((maximalIdeal A)^n).map (algebraMap A _) := by
  let m := maximalIdeal A
  let B := AdicCompletion m A
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (b.val n)
  refine ⟨a,?_⟩
  rw [← Submodule.restrictScalars_mem A,← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval m.fg_of_isNoetherianRing]
  change AdicCompletion.eval m A n (b - AdicCompletion.of m A a) = 0
  rw [map_sub,sub_eq_zero]
  exact ha.symm

/-- A map from the completion to a separated ring is determined by its
restriction to the original ring if that restriction sends the maximal ideal
into the ideal of definition. -/
theorem ringHom_ext_from_completion {S : Type v} [CommRing S] (J : Ideal S) [IsHausdorff J S]
    (f g : AdicCompletion (maximalIdeal A) A →+* S)
    (agree : f.comp (algebraMap A _) = g.comp (algebraMap A _))
    (maps : (maximalIdeal A).map (g.comp (algebraMap A _)) ≤ J) : f = g := by
  let m := maximalIdeal A
  let ι := algebraMap A (AdicCompletion m A)
  have bound (h : AdicCompletion m A →+* S) (H : m.map (h.comp ι) ≤ J) (n : ℕ) :
      ((m^n).map ι).map h ≤ J^n := by
    rw [Ideal.map_map,Ideal.map_pow]
    exact Ideal.pow_right_mono H n
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' J
  intro n x
  obtain ⟨a,ha⟩ := approximation_in_completion A x n
  have approx (h : AdicCompletion m A →+* S) (H : m.map (h.comp ι) ≤ J) :
      Ideal.Quotient.mk (J^n) (h x) = Ideal.Quotient.mk (J^n) (h (ι a)) := by
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact bound h H n (Ideal.mem_map_of_mem h ha)
  have same : f (ι a) = g (ι a) := RingHom.congr_fun agree a
  exact (approx f (agree ▸ maps)).trans ((congrArg _ same).trans (approx g maps).symm)

private theorem closed_fiber_powers (q : Ideal D) (liesOver : (maximalIdeal A).map (algebraMap A D) ≤ q) :
    let B := AdicCompletion (maximalIdeal A) A
    let T := D ⊗[A] B
    let j := algebraMap D T
    (∀ n d, j d ∈ (q.map j)^n ↔ d ∈ q^n) ∧ (∀ n y, ∃ d, y - j d ∈ (q.map j)^n) := by
  let m := maximalIdeal A
  let B := AdicCompletion m A
  let T := D ⊗[A] B
  let j := algebraMap D T
  let ι := (Algebra.TensorProduct.includeRight : B →ₐ[A] T).toRingHom
  have cmp : ι.comp (algebraMap A B) = j.comp (algebraMap A D) := by
    ext a
    exact (Algebra.TensorProduct.includeRight.commutes a).trans (IsScalarTower.algebraMap_apply A D T a)
  let : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  constructor
  · intro n d
    rw [← Ideal.map_pow]
    change d ∈ ((q^n).map (algebraMap D T)).comap (algebraMap D T) ↔ _
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat]
  · intro n y
    have le : ((m^n).map (algebraMap A B)).map ι ≤ (q.map j)^n := by
      calc
        _ = ((m.map (algebraMap A D)).map j)^n := by rw [Ideal.map_map,cmp,← Ideal.map_map,Ideal.map_pow,Ideal.map_pow]
        _ ≤ _ := Ideal.pow_right_mono (Ideal.map_mono (f := j) liesOver) n
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0,by simp⟩
    | tmul d b =>
      obtain ⟨a,ha⟩ := approximation_in_completion A b n
      refine ⟨d * algebraMap A D a,?_⟩
      have prod : d ⊗ₜ[A] b = j d * ι b := by
        change _ = (d ⊗ₜ[A] (1 : B)) * ((1 : D) ⊗ₜ[A] b)
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have base : ι (algebraMap A B a) = j (algebraMap A D a) := RingHom.congr_fun cmp a
      rw [prod,map_mul,← base,← mul_sub,← map_sub]
      exact ((q.map j)^n).mul_mem_left _ (le (Ideal.mem_map_of_mem ι ha))
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,by rw [map_add,add_sub_add_comm]; exact ((q.map j)^n).add_mem ha hb⟩

/-- The formal neighborhood of an ideal in the closed fiber is unchanged
after base change to the completed base. The equivalence preserves elements
of the original algebra. -/
theorem completion_over_closed_fiber (q : Ideal D) (liesOver : (maximalIdeal A).map (algebraMap A D) ≤ q) :
    let B := AdicCompletion (maximalIdeal A) A
    let T := D ⊗[A] B
    let j := algebraMap D T
    ∃ E : AdicCompletion q D ≃+* AdicCompletion (q.map j) T,
      ∀ d, E (AdicCompletion.of q D d) = AdicCompletion.of (q.map j) T (j d) := by
  obtain ⟨detect,approx⟩ := closed_fiber_powers A D q liesOver
  exact completion_equiv_of_approximation q _ _ detect approx

/-- A closed point over the closed point of the base has a unique closed
point defined by its extended ideal after completing the base. Its completed
local ring is canonically identified with the original completed stalk. -/
theorem completed_stalk_over_closed_fiber (q : Ideal D) [q.IsMaximal]
    (liesOver : (maximalIdeal A).map (algebraMap A D) ≤ q) :
    let T := D ⊗[A] AdicCompletion (maximalIdeal A) A
    let j := algebraMap D T
    let Q := q.map j
    ∃ hQ : Q.IsMaximal, letI := hQ.isPrime
      let L := Localization.AtPrime q
      let M := Localization.AtPrime Q
      ∃ E : AdicCompletion (R := L) (maximalIdeal L) L ≃+* AdicCompletion (R := M) (maximalIdeal M) M,
        ∀ d : D, E (AdicCompletion.of _ L (algebraMap D L d)) =
          AdicCompletion.of _ M (algebraMap T M (j d)) := by
  let T := D ⊗[A] AdicCompletion (maximalIdeal A) A
  let j := algebraMap D T
  let Q := q.map j
  obtain ⟨det,approx⟩ := closed_fiber_powers A D q liesOver
  have det₁ (x : D) : j x ∈ Q ↔ x ∈ q := by simpa only [pow_one] using det 1 x
  let g := Ideal.quotientMap Q j (I := q) (fun x hx => (det₁ x).mpr hx)
  have ij : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((det₁ a).mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have sj : Function.Surjective g := by
    intro z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,ha⟩ := approx 1 y
    refine ⟨Ideal.Quotient.mk q a,(Ideal.Quotient.eq.mpr ?_).symm⟩
    simpa only [pow_one] using ha
  have hQ : Q.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr
    ((RingEquiv.ofBijective g ⟨ij,sj⟩).toMulEquiv.isField_congr.mp
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient q).mp inferInstance))
  let := hQ.isPrime
  obtain ⟨E,hE⟩ := completion_over_closed_fiber A D q liesOver
  obtain ⟨l,hl⟩ := completion_equiv_at_maximal q
  obtain ⟨m,hm⟩ := completion_equiv_at_maximal Q
  refine ⟨hQ,l.symm.trans (E.trans m),fun d => ?_⟩
  change m (E (l.symm _)) = _
  rw [← hl,l.symm_apply_apply,hE,hm]

end Resolution.Lipman
