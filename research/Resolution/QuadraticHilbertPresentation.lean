import research.Resolution.PowerSeriesJetDimension
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A surface with the Hilbert function of a rational double point is a
quadratic formal hypersurface. Multiplication by its first quadratic
relation accounts for the kernel in every degree. -/

noncomputable section
namespace Resolution.Lipman
open MvPowerSeries IsLocalRing
universe u v
variable {k : Type u} [Field k]
private abbrev P := MvPowerSeries (Fin 3) k
private abbrev Jet (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) := R ⧸ (maximalIdeal R)^n
private abbrev mkJet (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) := Ideal.Quotient.mk ((maximalIdeal R)^n)

private theorem choose_gap (n : ℕ) : (n+4).choose 3 = (n+2).choose 3 + (n+2)^2 := by
  have two := Nat.add_one_mul_choose_eq (n+1) 1
  simp only [Nat.choose_one_right] at two
  change (n+2+1+1).choose (2+1) = _
  rw [Nat.choose_succ_succ (n+2+1) 2,Nat.choose_succ_succ (n+2) 1,Nat.choose_succ_succ (n+2) 2,
    Nat.choose_one_right]
  nlinarith

private theorem mem_pow {n : ℕ} (a : P (k := k)) :
    a ∈ (maximalIdeal (P (k := k)))^n ↔ (n : ℕ∞) ≤ a.order := by
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order]

private def mulJets (F : P (k := k)) (ord : F.order = 2) (n : ℕ) :
    Jet (P (k := k)) n →ₗ[k] Jet (P (k := k)) (n+2) := by
  let m := maximalIdeal (P (k := k))
  apply (m^n).restrictScalars k |>.mapQ ((m^(n+2)).restrictScalars k) (LinearMap.mulLeft k F)
  intro x hx
  change F*x ∈ m^(n+2)
  rw [mem_pow,order_mul,ord,add_comm]
  exact_mod_cast add_le_add_right ((mem_pow x).mp hx) (2 : ℕ∞)

private theorem mulJets_inj (F : P (k := k)) (ord : F.order = 2) (n : ℕ) :
    Function.Injective (mulJets F ord n) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
  change mkJet _ (n+2) (F*x) = 0 at hv
  change mkJet _ n x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,mem_pow] at hv ⊢
  rw [order_mul,ord,add_comm (2 : ℕ∞) x.order] at hv
  exact (ENat.add_le_add_iff_right (by decide : (2 : ℕ∞) ≠ ⊤)).mp (by exact_mod_cast hv)

variable {B : Type v} [CommRing B] [IsLocalRing B] [Algebra k B]
private theorem maximalPowerMap (f : P (k := k) →ₐ[k] B) (hf : Function.Surjective f) (n : ℕ) :
    ((maximalIdeal (P (k := k)))^n).map f = (maximalIdeal B)^n := by
  rw [Ideal.map_pow]
  exact congrArg (·^n) (map_maximalIdeal_of_surjective f.toRingHom hf)

private def jetMap (f : P (k := k) →ₐ[k] B) (hf : Function.Surjective f) (n : ℕ) :
    Jet (P (k := k)) n →ₐ[k] Jet B n :=
  Ideal.quotientMapₐ _ f (Ideal.map_le_iff_le_comap.mp (maximalPowerMap f hf n).le)

private theorem jetMap_surj (f : P (k := k) →ₐ[k] B) (hf : Function.Surjective f) (n : ℕ) :
    Function.Surjective (jetMap f hf n) :=
  Ideal.quotientMap_surjective (H := Ideal.map_le_iff_le_comap.mp (maximalPowerMap f hf n).le) hf

/-- Four independent first-order coefficients force every relation to
have order at least two. -/
theorem order_ge_two_of_four_first_jets (f : P (k := k) →ₐ[k] B) (hf : Function.Surjective f)
    (four : Module.finrank k (Jet B 2) = 4) {F : P (k := k)} (kill : f F = 0) : 2 ≤ F.order := by
  have : Module.Finite k (Jet (P (k := k)) 2) := powerSeriesJets_finite k 2
  have : Module.Finite k (Jet B 2) := Module.Finite.of_surjective (jetMap f hf 2).toLinearMap (jetMap_surj f hf 2)
  have bij : Function.Injective (jetMap f hf 2).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_powerSeriesJets,four]; decide)).mpr
      (jetMap_surj f hf 2)
  have z : mkJet _ 2 F = 0 := bij (by change mkJet B 2 (f F) = _; simp [kill])
  exact (mem_pow F).mp (Ideal.Quotient.eq_zero_iff_mem.mp z)

/-- A drop from ten to fewer than ten independent coefficients through
degree two gives an exact relation of order two in the local ring. -/
theorem exists_order_two_relation (f : P (k := k) →ₐ[k] B) (hf : Function.Surjective f)
    (four : Module.finrank k (Jet B 2) = 4) (small : Module.finrank k (Jet B 3) < 10) :
    ∃ F : P (k := k), f F = 0 ∧ F.order = 2 := by
  have : Module.Finite k (Jet (P (k := k)) 3) := powerSeriesJets_finite k 3
  have : Module.Finite k (Jet B 3) := Module.Finite.of_surjective (jetMap f hf 3).toLinearMap (jetMap_surj f hf 3)
  have nz : LinearMap.ker (jetMap f hf 3).toLinearMap ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by rw [finrank_powerSeriesJets]; exact small)
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change mkJet B 3 (f a) = 0 at hz
  have ha := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [← maximalPowerMap f hf 3] at ha
  obtain ⟨b,hb,eq⟩ := (Ideal.mem_map_iff_of_surjective f.toRingHom hf).mp ha
  let F := a-b
  have kill : f F = 0 := (map_sub f a b).trans (sub_eq_zero.mpr eq.symm)
  have z3 : mkJet _ 3 F ≠ 0 := by simpa [F,Ideal.Quotient.eq_zero_iff_mem.mpr hb] using nz
  have ge := order_ge_two_of_four_first_jets f hf four kill
  have lt : F.order < 3 := lt_of_not_ge (fun h => z3 (Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_pow F).mpr h)))
  refine ⟨F,kill,le_antisymm ?_ ge⟩
  lift F.order to ℕ using (ne_top_of_lt (lt.trans_le le_top)) with t
  exact_mod_cast (show t ≤ 2 by exact Nat.le_of_lt_succ (by exact_mod_cast lt))

/-- If the n-th infinitesimal neighborhood has dimension n² over the
coefficient field, the kernel of a three-parameter presentation is
generated by a single series of order two. -/
theorem quadratic_kernel_of_jet_dimensions (f : MvPowerSeries (Fin 3) k →ₐ[k] B)
    (hf : Function.Surjective f)
    (jets : ∀ n : ℕ, Module.finrank k (B ⧸ (maximalIdeal B)^n) = n^2) :
    ∃ F : MvPowerSeries (Fin 3) k, F.order = 2 ∧ RingHom.ker f = Ideal.span {F} := by
  obtain ⟨F,kill,ord⟩ := exists_order_two_relation f hf (jets 2) (by rw [jets]; decide)
  let S := P (k := k)
  let m := maximalIdeal S
  let J := Ideal.span {F}
  let π := Ideal.Quotient.mk J
  have inside : J ≤ RingHom.ker f := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr kill)
  have finite (n : ℕ) : Module.Finite k (Jet S n) := powerSeriesJets_finite k n
  have ranges (n : ℕ) : LinearMap.range (mulJets F ord n) = LinearMap.ker (jetMap f hf (n+2)).toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
      change mkJet B (n+2) (f (F*a)) = 0
      simp [kill]
    · have h := (jetMap f hf (n+2)).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (jetMap_surj f hf _),finrank_top,jets,finrank_powerSeriesJets] at h
      rw [LinearMap.finrank_range_of_inj (mulJets_inj F ord n),finrank_powerSeriesJets]
      change (n+2)^2 + _ = (n+4).choose 3 at h
      rw [choose_gap] at h
      omega
  refine ⟨F,ord,le_antisymm ?_ inside⟩
  intro a ha
  change f a = 0 at ha
  have proper : J ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top f.toRingHom) inside
  let := Ideal.Quotient.nontrivial_iff.mpr proper
  let : IsLocalRing (S ⧸ J) := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π a = 0
  apply (show (⨅ n : ℕ, (maximalIdeal (S ⧸ J))^n) = ⊥ from
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top) ▸ (show π a ∈ ⨅ n : ℕ, (maximalIdeal (S ⧸ J))^n from ?_)
  apply Ideal.mem_iInf.mpr
  intro n
  have mem : mkJet S (n+2) a ∈ LinearMap.ker (jetMap f hf (n+2)).toLinearMap := by
    change mkJet B (n+2) (f a) = 0
    simp [ha]
  rw [← ranges] at mem
  obtain ⟨y,hy⟩ := mem
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  have diff : a - F*b ∈ m^(n+2) := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change mkJet S (n+2) (a-F*b) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hy.symm)
  have h := Ideal.mem_map_of_mem π ((Ideal.pow_le_pow_right (show n ≤ n+2 by omega)) diff)
  rw [Ideal.map_pow,map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective] at h
  simpa [map_sub,map_mul,π,J,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)] using h

end Resolution.Lipman
