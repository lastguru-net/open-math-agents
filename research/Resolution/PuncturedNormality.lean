import research.Resolution.NormalityDescent
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! A depth-two local ring is a normal domain if it is normal on its
punctured spectrum. We use a regular pair at the closed point to extend
divisibility and to exclude intersections of distinct components. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R]

private theorem cancel_power_mod_power {x y : R} (nx : x ∈ R⁰) (regular : ∀ a, x ∣ y*a → x ∣ a)
    (n m : ℕ) {a : R} (h : x^n ∣ y^m*a) : x^n ∣ a := by
  have one (j : ℕ) (u : R) (hu : x ∣ y^j*u) : x ∣ u := by
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      apply ih
      apply regular
      simpa only [pow_succ',mul_assoc] using hu
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨b,rfl⟩ := one m a ((dvd_pow_self x (Nat.succ_ne_zero n)).trans h)
    have small : x^n ∣ y^m*b := by
      apply (dvd_cancel_left_mem_nonZeroDivisors nx).mp
      simpa only [pow_succ',mul_left_comm (y^m) x] using h
    simpa only [pow_succ'] using mul_dvd_mul_left x (ih small)

private theorem power_mem_of_supported [IsLocalRing R] (I : Ideal R)
    (support : ∀ (P : Ideal R) [P.IsPrime], I ≤ P → P = maximalIdeal R)
    {x : R} (hx : x ∈ maximalIdeal R) : ∃ n : ℕ, x^n ∈ I := by
  have le : maximalIdeal R ≤ I.radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro P ⟨inc,prime⟩
    exact (support P inc).ge
  exact le hx

private theorem annihilator_meets_complement (P I : Ideal R) [P.IsPrime] (fg : I.FG)
    (van : ∀ a ∈ I, algebraMap R (Localization.AtPrime P) a = 0) :
    ∃ t : P.primeCompl, (t : R) ∈ I.annihilator := by
  induction I, fg using Submodule.fg_induction with
  | singleton a =>
    have zero := van a (Submodule.subset_span (Set.mem_singleton a))
    obtain ⟨t,ht⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) a).mp zero
    exact ⟨t,(Submodule.mem_annihilator_span_singleton a _).mpr ht⟩
  | sup I J _ _ hi hj =>
    obtain ⟨s,hs⟩ := hi fun a ha => van a (Ideal.mem_sup_left ha)
    obtain ⟨t,ht⟩ := hj fun a ha => van a (Ideal.mem_sup_right ha)
    refine ⟨s*t,?_⟩
    rw [Submodule.annihilator_sup]
    exact ⟨I.annihilator.mul_mem_right _ hs,J.annihilator.mul_mem_left _ ht⟩

private theorem one_ideal_zero [IsLocalRing R] {x y : R} (xm : x ∈ maximalIdeal R) (ym : y ∈ maximalIdeal R)
    (nx : x ∈ R⁰) (regular : ∀ a, x ∣ y*a → x ∣ a) (I J : Ideal R)
    (orthogonal : ∀ a ∈ I, ∀ b ∈ J, a*b = 0)
    (support : ∀ (P : Ideal R) [P.IsPrime], I ⊔ J ≤ P → P = maximalIdeal R) :
    I = ⊥ ∨ J = ⊥ := by
  obtain ⟨n,hn⟩ := power_mem_of_supported _ support xm
  obtain ⟨m,hm⟩ := power_mem_of_supported _ support ym
  obtain ⟨a,ha,b,hb,ab⟩ := Submodule.mem_sup.mp hn
  obtain ⟨c,hc,d,hd,cd⟩ := Submodule.mem_sup.mp hm
  have syz : y^m*a = x^n*c := by
    rw [← ab,← cd]
    linear_combination orthogonal a ha d hd - orthogonal c hc b hb
  obtain ⟨t,ht⟩ := cancel_power_mod_power nx regular n m (show x^n ∣ y^m*a from ⟨c,syz⟩)
  have bu : b = x^n*(1-t) := by linear_combination ab-ht
  have kill (A B : Ideal R) (h : x^n ∈ A) (cross : ∀ a ∈ A, ∀ b ∈ B, a*b = 0) : B = ⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem nx n)).mp (by simpa using cross _ h _ hw)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show t+(1-t)=1 by ring) with u | v
  · right
    apply kill I J _ orthogonal
    exact (I.mul_unit_mem_iff_mem u).mp (ht ▸ ha)
  · left
    apply kill J I _ (fun b hb a ha => (mul_comm b a).trans (orthogonal a ha b hb))
    exact (J.mul_unit_mem_iff_mem v).mp (bu ▸ hb)

/-- Normal domains on the punctured spectrum cannot have distinct components
meeting only at a closed point of depth at least two. Only the domain part of
punctured normality is needed here. -/
theorem isDomain_of_punctured_domains [IsLocalRing R] [IsNoetherianRing R] {x y : R}
    (xm : x ∈ maximalIdeal R) (ym : y ∈ maximalIdeal R) (nx : x ∈ R⁰)
    (regular : ∀ a, x ∣ y*a → x ∣ a)
    (punctured : ∀ (P : Ideal R) [P.IsPrime], P ≠ maximalIdeal R → IsDomain (Localization.AtPrime P)) :
    IsDomain R := by
  have : NoZeroDivisors R := by
    constructor
    intro a b hab
    let I := (Ideal.span {a}).annihilator
    let J := I.annihilator
    have mem (r : R) : r ∈ I ↔ r*a=0 := Submodule.mem_annihilator_span_singleton a r
    have cross (u : R) (hu : u ∈ I) (v : R) (hv : v ∈ J) : u*v = 0 :=
      (mul_comm u v).trans (Submodule.mem_annihilator.mp hv u hu)
    have AJ : a ∈ J := Submodule.mem_annihilator.mpr fun r hr => (mul_comm a r).trans ((mem r).mp hr)
    have BI : b ∈ I := (mem b).mpr ((mul_comm b a).trans hab)
    suffices h : I = ⊥ ∨ J = ⊥ by
      rcases h with h | h
      · exact Or.inr (show b ∈ (⊥ : Ideal R) from h ▸ BI)
      · exact Or.inl (show a ∈ (⊥ : Ideal R) from h ▸ AJ)
    apply one_ideal_zero xm ym nx regular I J cross
    intro P prime inc
    by_contra outside
    let S := Localization.AtPrime P
    let : IsDomain S := punctured P outside
    let f := algebraMap R S
    by_cases zero : f a = 0
    · obtain ⟨r,hr⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl S a).mp zero
      exact r.property (inc (Ideal.mem_sup_left ((mem r).mpr hr)))
    · obtain ⟨r,hr⟩ := annihilator_meets_complement P I (IsNoetherian.noetherian I) (fun u hu => by
        have h := congrArg f ((mem u).mp hu)
        rw [map_mul,map_zero] at h
        exact (mul_eq_zero.mp h).resolve_right zero)
      exact r.property (inc (Ideal.mem_sup_right hr))
  exact IsDomain.mk

/-- Divisibility in a depth-two local domain is detected away from the closed
point. Two powers of a regular pair clear the denominator. -/
theorem dvd_of_dvd_on_punctured_spectrum [IsLocalRing R] [IsDomain R]
    {x y : R} (xm : x ∈ maximalIdeal R) (ym : y ∈ maximalIdeal R) (nx : x ∈ R⁰)
    (regular : ∀ a, x ∣ y*a → x ∣ a) {u v : R} (nu : u ≠ 0)
    (away : ∀ (P : Ideal R) [P.IsPrime], P ≠ maximalIdeal R →
      algebraMap R (Localization.AtPrime P) u ∣ algebraMap R (Localization.AtPrime P) v) : u ∣ v := by
  let I := (Ideal.span {u}).colon {v}
  have mem (r : R) : r ∈ I ↔ u ∣ r*v := Submodule.mem_colon_singleton.trans Ideal.mem_span_singleton
  have supported (P : Ideal R) [P.IsPrime] (inc : I ≤ P) : P = maximalIdeal R := by
    by_contra outside
    let j := algebraMap R (Localization.AtPrime P)
    have loc : j v ∈ (Ideal.span {u}).map j := by
      rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
      exact away P outside
    obtain ⟨s,hs,h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl _ _ _).mp loc
    exact hs (inc ((mem s).mpr (Ideal.mem_span_singleton.mp h)))
  obtain ⟨n,hn⟩ := power_mem_of_supported I supported xm
  obtain ⟨m,hm⟩ := power_mem_of_supported I supported ym
  obtain ⟨a,ha⟩ := (mem _).mp hn
  obtain ⟨b,hb⟩ := (mem _).mp hm
  have cross : y^m*a = x^n*b := by
    apply mul_left_cancel₀ nu
    linear_combination x^n*hb-y^m*ha
  obtain ⟨t,ht⟩ := cancel_power_mod_power nx regular n m (show x^n ∣ y^m*a from ⟨b,cross⟩)
  refine ⟨t,(mul_cancel_left_mem_nonZeroDivisors (pow_mem nx n)).mp ?_⟩
  rw [ha,ht]
  ring

/-- A Noetherian local ring of depth at least two with normal punctured
spectrum is a normal domain. The local ring itself may initially have
zero divisors. -/
theorem normal_of_punctured_normal [IsLocalRing R] [IsNoetherianRing R]
    {x y : R} (xm : x ∈ maximalIdeal R) (ym : y ∈ maximalIdeal R) (nx : x ∈ R⁰)
    (regular : ∀ a, x ∣ y*a → x ∣ a)
    (away : ∀ (P : Ideal R) [P.IsPrime], P ≠ maximalIdeal R →
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P)) :
    IsDomain R ∧ IsIntegrallyClosed R := by
  let : IsDomain R := isDomain_of_punctured_domains xm ym nx regular (fun P _ h => (away P h).1)
  refine ⟨inferInstance,(isIntegrallyClosed_iff (FractionRing R)).mpr ?_⟩
  intro z hz
  let K := FractionRing R
  let f := algebraMap R K
  obtain ⟨a,b,nb,rep⟩ := IsFractionRing.div_surjective R z
  have bn : f b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors nb
  have eq : z*f b = f a := (eq_div_iff bn).mp rep.symm
  have divides : b ∣ a := by
    apply dvd_of_dvd_on_punctured_spectrum xm ym nx regular (nonZeroDivisors.ne_zero nb)
    intro P prime hp
    let S := Localization.AtPrime P
    let : IsIntegrallyClosed S := (away P hp).2
    let j := algebraMap R S
    let L := FractionRing S
    have mono : Function.Injective (algebraMap R L) := by
      rw [IsScalarTower.algebraMap_eq R S L]
      exact (IsFractionRing.injective S L).comp (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)
    let g : K →ₐ[R] L := IsFractionRing.liftAlgHom (g := Algebra.ofId R L) mono
    obtain ⟨c,hc⟩ := (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed S)
      (IsIntegral.tower_top (A := S) (hz.map g))
    refine ⟨c,IsFractionRing.injective S L ?_⟩
    have move := congrArg g eq
    rw [map_mul,g.commutes,g.commutes,← hc] at move
    change algebraMap S L (j a) = algebraMap S L (j b*c)
    rw [map_mul,← IsScalarTower.algebraMap_apply R S L a,← IsScalarTower.algebraMap_apply R S L b]
    exact move.symm.trans (mul_comm _ _)
  obtain ⟨c,hc⟩ := divides
  refine ⟨c,mul_right_cancel₀ bn ?_⟩
  rw [eq,hc,map_mul,mul_comm]

end Resolution.Lipman
