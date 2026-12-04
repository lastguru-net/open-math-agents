import research.Resolution.FiniteFrobenius
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Algebra

/-! Descent of a formal ordinate translation. Over an F-finite local
ring, congruences to a p-th power modulo an ideal at every finite jet
imply one exact congruence in the local ring. -/

noncomputable section
namespace Resolution.Inseparable
open IsLocalRing

private theorem finite_image_closed_mod_ideal (R S : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (I : Ideal S) (a : S)
    (approx : ∀ n : ℕ, ∃ x : R, a - algebraMap R S x ∈ I ⊔ ((maximalIdeal R)^n).map (algebraMap R S)) :
    ∃ x : R, a - algebraMap R S x ∈ I := by
  let m := maximalIdeal R
  let h := Algebra.linearMap R S
  let N := h.range ⊔ I.restrictScalars R
  let q := N.mkQ
  have z : q a ∈ (⨅ n : ℕ, m^n • ⊤ : Submodule R (S ⧸ N)) := by
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    obtain ⟨x,hx⟩ := approx n
    obtain ⟨i,hi,b,hb,eq⟩ := Submodule.mem_sup.mp hx
    have killed : q (h x + i) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr
      (Submodule.mem_sup.mpr ⟨h x,⟨x,rfl⟩,i,hi,rfl⟩)
    have small : b ∈ (m^n • ⊤ : Submodule R S) := by rwa [Ideal.smul_top_eq_map]
    have small' := (Submodule.smul_top_le_comap_smul_top (m^n) q) small
    have eq' : a = h x + i + b := by change i + b = a - h x at eq; linear_combination -eq
    rwa [eq', map_add, killed, zero_add]
  rw [m.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal.isMaximal R).ne_top] at z
  obtain ⟨_,⟨x,rfl⟩,i,hi,eq⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero N).mp z)
  refine ⟨x,?_⟩
  change a - h x ∈ I
  rwa [← eq,add_sub_cancel_left]

private theorem finite_hom_closed_mod_ideal (R S : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing S] (F : R →+* S) (fin : F.Finite) (I : Ideal S) (a : S)
    (approx : ∀ n : ℕ, ∃ x : R, a - F x ∈ I ⊔ ((maximalIdeal R)^n).map F) :
    ∃ x : R, a - F x ∈ I := by
  let := F.toAlgebra
  let : Module.Finite R S := fin
  exact finite_image_closed_mod_ideal R S I a approx

/-- The p-th powers modulo any ideal are closed for the maximal-ideal
adic topology of a Noetherian local ring with finite Frobenius. -/
theorem frobenius_approximation (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (p : ℕ) [Fact p.Prime] [CharP A p] (fin : (frobenius A p).Finite) (I : Ideal A) (a : A)
    (approx : ∀ n : ℕ, ∃ x : A, a-x^p ∈ I ⊔ maximalIdeal A^n) :
    ∃ x : A, a-x^p ∈ I := by
  let F := frobenius A p
  let m := maximalIdeal A
  have rad : m ≤ (m.map F).radical := fun x hx => ⟨p,Ideal.mem_map_of_mem F hx⟩
  obtain ⟨c,hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian m)
  apply finite_hom_closed_mod_ideal A A F fin I a
  intro n
  obtain ⟨x,hx⟩ := approx (c*n)
  refine ⟨x, (sup_le_sup_left ?_ I) hx⟩
  change m^(c*n) ≤ (m^n).map F
  rw [pow_mul, Ideal.map_pow]
  exact Ideal.pow_right_mono hc n

/-- Projecting to every finite jet gives local representatives even when
the original formal root only lives in the completion of a nonlocal ring. -/
theorem frobenius_local_ordinate {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (fin : (frobenius A p).Finite)
    (h : R →+* A) (m I : Ideal R) (inside : m.map h ≤ maximalIdeal A) (f : R)
    (t : AdicCompletion m R)
    (high : algebraMap R _ f - t^p ∈ I.map (algebraMap R (AdicCompletion m R))) :
    ∃ x : A, h f - x^p ∈ I.map h := by
  apply frobenius_approximation A p fin
  intro n
  let π := Ideal.Quotient.mk (m^n)
  let ev := (AdicCompletion.evalₐ m n).toRingHom
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (ev t)
  have comp : ev.comp (algebraMap R _) = π := RingHom.ext fun a => AdicCompletion.evalₐ_of m n a
  have he := Ideal.mem_map_of_mem ev high
  rw [Ideal.map_map,comp,map_sub,map_pow,← hr] at he
  have eq : ev (algebraMap R _ f) = π f := RingHom.congr_fun comp f
  rw [eq] at he
  have mem : f-r^p ∈ (I.map π).comap π := by simpa only [Ideal.mem_comap,map_sub,map_pow] using he
  rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,Ideal.mk_ker] at mem
  have mapped := Ideal.mem_map_of_mem h mem
  rw [Ideal.map_sup,Ideal.map_pow,map_sub,map_pow] at mapped
  exact ⟨h r,(sup_le_sup_left (Ideal.pow_right_mono inside n) _) mapped⟩

end Resolution.Inseparable
