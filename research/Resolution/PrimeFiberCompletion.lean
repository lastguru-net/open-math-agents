import research.Resolution.CompletionOverClosedFiber
import Mathlib.RingTheory.RingHom.Flat

/-! Base completion preserves completed stalks at every prime of the closed
fiber, including its nonclosed points. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
open scoped TensorProduct
universe u v

/-- A flat map dense modulo every power of an extended prime ideal
preserves the completion of the local ring at that prime. -/
theorem completed_local_equiv_of_flat_approximation {D S : Type*} [CommRing D] [CommRing S]
    (f : D →+* S) (flat : f.Flat) (q : Ideal D) [q.IsPrime] (p : Ideal S) [p.IsPrime]
    (contraction : q = p.comap f) (extended : q.map f = p) (approx : ∀ n y, ∃ x, y - f x ∈ p^n) :
    let L := Localization.AtPrime q
    let M := Localization.AtPrime p
    let g := Localization.localRingHom q p f contraction
    ∃ E : AdicCompletion (maximalIdeal L) L ≃+* AdicCompletion (maximalIdeal M) M,
      ∀ x, E (AdicCompletion.of _ L x) = AdicCompletion.of _ M (g x) := by
  let L := Localization.AtPrime q
  let M := Localization.AtPrime p
  let g := Localization.localRingHom q p f contraction
  let i := algebraMap D L
  let j := algebraMap S M
  have gi (x : D) : g (i x) = j (f x) := Localization.localRingHom_to_map q p f contraction x
  have mg : (maximalIdeal L).map g = maximalIdeal M := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q L,Ideal.map_map,
      show g.comp i = j.comp f from RingHom.ext gi,← Ideal.map_map,extended]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal p M
  let := g.toAlgebra
  let : IsLocalHom (algebraMap L M) := Localization.isLocalHom_localRingHom q p f contraction
  have : Module.Flat L M := flat.localRingHom p q contraction
  have : Module.FaithfullyFlat L M := Module.FaithfullyFlat.of_flat_of_isLocalHom
  apply completion_equiv_of_approximation _ _ g
  · intro n x
    rw [← mg,← Ideal.map_pow]
    change x ∈ (((maximalIdeal L)^n).map (algebraMap L M)).comap (algebraMap L M) ↔ _
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat]
  · intro n y
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ n =>
      let H := (maximalIdeal M)^(n+1)
      let m := Ideal.Quotient.mk H
      have congruence (s : S) : ∃ d, s - f d ∈ p^(n+1) ∧ m (j s) = m (j (f d)) := by
        obtain ⟨d,h⟩ := approx (n+1) s
        refine ⟨d,h,Ideal.Quotient.eq.mpr ?_⟩
        have := Ideal.mem_map_of_mem j h
        rwa [Ideal.map_pow,IsLocalization.AtPrime.map_eq_maximalIdeal p M,map_sub] at this
      obtain ⟨⟨s,t⟩,h⟩ := IsLocalization.surj p.primeCompl y
      obtain ⟨b,_,hb⟩ := congruence s
      obtain ⟨c,hc,ht⟩ := congruence t
      have nc : c ∉ q := by
        intro hq
        have fc : c ∈ p.comap f := contraction ▸ hq
        exact t.property (sub_add_cancel (t : S) (f c) ▸ p.add_mem (Ideal.pow_le_self (by omega) hc) fc)
      let t' : q.primeCompl := ⟨c,nc⟩
      let x := IsLocalization.mk' L b t'
      refine ⟨x,Ideal.Quotient.eq.mp ?_⟩
      have unit := (IsLocalization.map_units M t).map m
      apply (IsUnit.mul_left_inj unit).mp
      calc
        m y * m (j t) = m (j s) := (map_mul m _ _).symm.trans (congrArg m h)
        _ = m (g (i b)) := hb.trans (congrArg m (gi b).symm)
        _ = m (g x) * m (j t) := by
          rw [ht,← gi,← map_mul,← map_mul,IsLocalization.mk'_spec L b t']

/-- At any prime above the closed point of a Noetherian local base, base
completion induces an isomorphism of completed local rings. -/
theorem completed_prime_stalk_over_closed_fiber (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (D : Type v) [CommRing D] [Algebra A D] (q : Ideal D) [q.IsPrime]
    (liesOver : (maximalIdeal A).map (algebraMap A D) ≤ q) :
    let T := D ⊗[A] AdicCompletion (maximalIdeal A) A
    let j := algebraMap D T
    let P := q.map j
    ∃ (hp : P.IsPrime), letI := hp
      P.comap j = q ∧
      ∃ E : AdicCompletion (R := Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) ≃+*
          AdicCompletion (R := Localization.AtPrime P) (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P),
        ∀ d : D, E (AdicCompletion.of _ _ (algebraMap D (Localization.AtPrime q) d)) =
          AdicCompletion.of _ _ (algebraMap T (Localization.AtPrime P) (j d)) := by
  let T := D ⊗[A] AdicCompletion (maximalIdeal A) A
  let j := algebraMap D T
  let P := q.map j
  obtain ⟨det,approx⟩ := closed_fiber_powers A D q liesOver
  have h (x : D) : j x ∈ P ↔ x ∈ q := by simpa only [pow_one] using det 1 x
  let e := quotientEquivOfApproximation q P j h (fun y => by simpa only [pow_one] using approx 1 y)
  let : IsDomain (T ⧸ P) := e.symm.injective.isDomain e.symm.toRingHom
  have hp : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime P).mp inferInstance
  have contraction : P.comap j = q := Ideal.ext h
  have flat : j.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨E,hE⟩ := completed_local_equiv_of_flat_approximation j flat q P contraction.symm rfl approx
  exact ⟨hp,contraction,E,fun d => (hE _).trans (congrArg (AdicCompletion.of _ _)
    (Localization.localRingHom_to_map q P j contraction.symm d))⟩

end Resolution.Lipman
