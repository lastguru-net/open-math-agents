import research.Resolution.ArcSymbolicSquare
import Mathlib.RingTheory.Nakayama
import Mathlib.Order.Minimal

/-! A uniform bound for principalizing the kernel of an arc. Choosing a coefficient of
minimal DVR valuation simultaneously removes the linear term in all conormal relations. -/

noncomputable section
namespace Resolution.Lipman
attribute [local instance] RingHom.ker_isPrime
universe u v w
variable {A : Type u} [CommRing A] {D : Type v} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

/-- A single element generates the arc ideal modulo relations which become quadratic after
multiplication by a fixed power of the uniformizer. -/
theorem arc_rank_one_bound [IsNoetherianRing A] (f : A →+* D) (onto : Function.Surjective f)
    {t : A} (uniformizer : Irreducible (f t))
    [IsDomain (Localization.AtPrime (RingHom.ker f))]
    [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker f))] :
    ∃ n : ℕ, ∃ a ∈ RingHom.ker f, ∀ b ∈ RingHom.ker f, ∃ r : A,
      t^n*(b-r*a) ∈ (RingHom.ker f)^2 := by
  classical
  let P := RingHom.ker f
  obtain ⟨x, hx, n, bound⟩ := arc_conormal_bound_of_generic_dvr f onto uniformizer
  have coeff (b : P) : ∃ c : A, t^n*b.val-c*x ∈ P^2 := by
    obtain ⟨v, hv, e, he, eq⟩ := Submodule.mem_sup.mp (bound b.val b.property)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    exact ⟨c, by rwa [← eq, add_sub_cancel_left]⟩
  choose c rel using coeff
  let V (b : P) := IsDiscreteValuationRing.addVal D (f (c b))
  obtain ⟨a, amin⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : P => True) V ⟨0, trivial⟩
  refine ⟨n, a.val, a.property, fun b hb => ?_⟩
  let j : P := ⟨b,hb⟩
  obtain ⟨d, hd⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp (amin.le (j := j) trivial)
  obtain ⟨r, hr⟩ := onto d
  have diff : c j - r*c a ∈ P := by
    change f (c j - r*c a) = 0
    rw [map_sub, map_mul, hr, hd, mul_comm, sub_self]
  have err : (c j-r*c a)*x ∈ P^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul diff hx
  refine ⟨r, ?_⟩
  convert (P^2).add_mem ((P^2).sub_mem (rel j) ((P^2).mul_mem_left r (rel a))) err using 1
  change t^n*(b-r*a.val) = t^n*b-c j*x - r*(t^n*a.val-c a*x) + (c j-r*c a)*x
  ring

variable {B : Type w} [CommRing B] [IsDomain B]

/-- If the old ideal acquires the exceptional factor to power n, a rank-one bound at n
already makes the transformed ideal principal in the local ring. -/
theorem arc_principal_after_bound (φ : A →+* B) (P : Ideal A) (Q : Ideal B)
    {t a : A} {n : ℕ} (nt : φ t ≠ 0) (ha : a ∈ P)
    (bound : ∀ b ∈ P, ∃ r : A, t^n*(b-r*a) ∈ P^2)
    (factor : P.map φ = Ideal.span {(φ t)^n} * Q)
    (finite : Q.FG) (jac : Q ≤ Ideal.jacobson ⊥) : Q.IsPrincipal := by
  let T := (φ t)^n
  have nz : T ≠ 0 := pow_ne_zero _ nt
  obtain ⟨z, hz, eqz⟩ := Ideal.mem_span_singleton_mul.mp (factor ▸ Ideal.mem_map_of_mem φ ha)
  have gen (b : A) (hb : b ∈ P) : φ b ∈ Ideal.span {T} * (Ideal.span {z} ⊔ Q^2) := by
    obtain ⟨r, hr⟩ := bound b hb
    obtain ⟨v, _, eqv⟩ := Ideal.mem_span_singleton_mul.mp (factor ▸ Ideal.mem_map_of_mem φ hb)
    have h := Ideal.mem_map_of_mem φ hr
    rw [Ideal.map_pow, factor, mul_pow, Ideal.span_singleton_pow] at h
    obtain ⟨w, hw, eqw⟩ := Ideal.mem_span_singleton_mul.mp h
    have cancel : T^2 * w = T^2*(v - φ r*z) := by
      rw [eqw, map_mul, map_pow, map_sub, map_mul, ← eqv, ← eqz]
      change T*(T*v - φ r*(T*z)) = T^2*(v - φ r*z)
      ring
    have hv : v ∈ Ideal.span {z} ⊔ Q^2 := by
      have hw' : v - φ r*z ∈ Q^2 := (mul_left_cancel₀ (pow_ne_zero _ nz) cancel) ▸ hw
      have hsum : (v-φ r*z)+φ r*z ∈ Ideal.span {z} ⊔ Q^2 :=
        Ideal.add_mem _ (Submodule.mem_sup_right hw') (Submodule.mem_sup_left
          ((Ideal.span {z}).mul_mem_left _ (Ideal.mem_span_singleton_self _)))
      simpa only [sub_add_cancel] using hsum
    exact Ideal.mem_span_singleton_mul.mpr ⟨v, hv, eqv⟩
  have inclusion : Ideal.span {T}*Q ≤ Ideal.span {T}*(Ideal.span {z} ⊔ Q^2) := by
    rw [← factor]
    exact Ideal.map_le_iff_le_comap.mpr gen
  have lin : Q ≤ Ideal.span {z} ⊔ Q^2 := by
    intro b hb
    have h := inclusion (Ideal.mem_span_singleton_mul.mpr ⟨b, hb, rfl⟩)
    obtain ⟨w, hw, eq⟩ := Ideal.mem_span_singleton_mul.mp h
    exact (mul_left_cancel₀ nz eq) ▸ hw
  refine ⟨z, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hz)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot finite jac
  simpa only [pow_two, Ideal.smul_eq_mul] using lin

end Resolution.Lipman
