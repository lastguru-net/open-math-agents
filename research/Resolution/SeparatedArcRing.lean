import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic

/-! The separated quotient of a local domain with nonzero principal maximal ideal is a
DVR. The ring need not be Noetherian. This is used on the union of the local blowup rings
along an infinite sequence with a persistent exceptional parameter (Stacks 54.10.1). -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- Elements divisible by every power of the persistent parameter. -/
def arcInfinitesimals (t : R) : Ideal R := ⨅ n : ℕ, Ideal.span {t^n}

omit [IsDomain R] [IsLocalRing R] in
private theorem infinitesimal_iff {t x : R} : x ∈ arcInfinitesimals t ↔ ∀ n : ℕ, t^n ∣ x := by
  simp only [arcInfinitesimals, Ideal.mem_iInf, Ideal.mem_span_singleton]

omit [IsDomain R] in
private theorem finite_order {t x : R} (gen : maximalIdeal R = Ideal.span {t})
    (hx : x ∉ arcInfinitesimals t) : ∃ n : ℕ, ∃ u : R, IsUnit u ∧ x = t^n*u := by
  classical
  have fails : ∃ n : ℕ, ¬t^n ∣ x := by simpa only [infinitesimal_iff, not_forall] using hx
  let k := Nat.find fails
  have bad : ¬t^k ∣ x := Nat.find_spec fails
  have pos : 0 < k := Nat.pos_of_ne_zero (fun e => bad (by simp [e]))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have prev : t^n ∣ x := not_not.mp (Nat.find_min fails (show n < k by omega))
  obtain ⟨u, hu⟩ := prev
  refine ⟨n,u,?_,hu⟩
  by_contra nu
  have mem : u ∈ maximalIdeal R := nu
  rw [gen, Ideal.mem_span_singleton] at mem
  obtain ⟨v,hv⟩ := mem
  exact bad ⟨v, by rw [hu, hn, pow_succ, hv, mul_assoc]⟩

omit [IsLocalRing R] in
private theorem finite_order_not_mem {t u : R} (nt : t ≠ 0) (nu : ¬IsUnit t)
    (hu : IsUnit u) (n : ℕ) : t^n*u ∉ arcInfinitesimals t := by
  intro h
  have div := (infinitesimal_iff.mp h) (n+1)
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ nt)] at div
  exact nu (isUnit_of_dvd_unit div hu)

/-- The elements of infinite order form a prime ideal, even if the increasing union of
blowup local rings is not Noetherian. -/
theorem arc_infinitesimals_prime {t : R} (nt : t ≠ 0) (gen : maximalIdeal R = Ideal.span {t}) :
    (arcInfinitesimals t).IsPrime := by
  have nu : ¬IsUnit t := show t ∈ maximalIdeal R from gen ▸ Ideal.mem_span_singleton_self _
  refine ⟨?_, fun {x y} h => ?_⟩
  · intro eq
    have H := finite_order_not_mem nt nu isUnit_one 0
    exact H (eq ▸ Submodule.mem_top)
  · by_contra! hxy
    obtain ⟨n,u,hu,rfl⟩ := finite_order gen hxy.1
    obtain ⟨m,v,hv,rfl⟩ := finite_order gen hxy.2
    apply finite_order_not_mem nt nu (hu.mul hv) (n+m)
    convert h using 1
    ring

/-- The separated quotient is a DVR and the image of the parameter is a uniformizer. -/
theorem separated_arc_ring {t : R} (nt : t ≠ 0) (gen : maximalIdeal R = Ideal.span {t}) :
    let S := R ⧸ arcInfinitesimals t
    ∃ (_ : IsDomain S), IsDiscreteValuationRing S ∧ Irreducible (Ideal.Quotient.mk (arcInfinitesimals t) t) := by
  intro S
  let J := arcInfinitesimals t
  let q := Ideal.Quotient.mk J
  have : J.IsPrime := arc_infinitesimals_prime nt gen
  have : IsDomain S := Ideal.Quotient.isDomain _
  have : IsLocalRing S := .of_surjective' q Ideal.Quotient.mk_surjective
  have nu : ¬IsUnit t := show t ∈ maximalIdeal R from gen ▸ Ideal.mem_span_singleton_self _
  have nq : q t ≠ 0 := by
    intro z
    have mem := Ideal.Quotient.eq_zero_iff_mem.mp z
    exact finite_order_not_mem nt nu isUnit_one 1 (by simpa using mem)
  have m : maximalIdeal S = Ideal.span {q t} := by
    rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, gen, Ideal.map_span,
      Set.image_singleton]
  have irr := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal (q t) nq m
  refine ⟨inferInstance, IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨q t, irr, ?_⟩, irr⟩
  intro x nx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have na : a ∉ arcInfinitesimals t := fun ha => nx (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  obtain ⟨n,u,hu,ea⟩ := finite_order gen na
  refine ⟨n, ?_⟩
  change Associated ((q t)^n) (q a)
  rw [ea, map_mul, map_pow]
  exact associated_mul_unit_right _ _ (q.isUnit_map hu)

end Resolution.Lipman
