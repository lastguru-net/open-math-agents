import research.Resolution.CompleteArcLimit
import research.Resolution.CompletedArcKernel
import research.Resolution.ArcTowerRegularity
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.KrullDimension.Field

/-! Termination along a persistent exceptional parameter on a complete normal surface.
The hypotheses describe the local rings of a sequence of point blowups. No choice of
an arc or equations for its kernel is needed. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
attribute [local instance] RingHom.ker_isPrime
universe u v
variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

/-- At the generic point of a nonsingular arc on a normal local surface the local ring is
a DVR. Its prime lies strictly between the zero ideal and the closed point. -/
theorem normal_surface_generic_arc_dvr (dim : ringKrullDim A = 2) (f : A →+* D)
    (onto : Function.Surjective f) {t : A} (ht : t ∈ maximalIdeal A) (irr : Irreducible (f t)) :
    IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker f)) := by
  let P := RingHom.ker f
  let L := Localization.AtPrime P
  have nz : P ≠ ⊥ := by
    intro z
    let e := RingEquiv.ofBijective f ⟨(RingHom.injective_iff_ker_eq_bot _).mpr z,onto⟩
    have eq := ringKrullDim_eq_of_ringEquiv e
    rw [dim, IsDiscreteValuationRing.ringKrullDim_eq_one D] at eq
    exact (by decide : (2 : WithBot ℕ∞) ≠ 1) eq
  have lt : P < maximalIdeal A := by
    refine lt_of_le_of_ne (le_maximalIdeal (RingHom.ker_isPrime f).ne_top) ?_
    intro eq
    exact irr.ne_zero (show t ∈ P from eq.symm ▸ ht)
  have hM : (maximalIdeal A).height = 2 := by
    have H := (maximalIdeal_height_eq_ringKrullDim (R := A)).trans dim
    exact WithBot.coe_inj.mp H
  have hP : P.height = 1 := by
    refine le_antisymm ((ENat.add_le_add_iff_right (k := 1) ENat.one_ne_top).mp ?_) ?_
    · exact (Ideal.height_add_one_le_of_lt_of_isPrime lt).trans_eq hM
    · simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr nz)
  have dimL : ringKrullDim L = 1 := by rw [IsLocalization.AtPrime.ringKrullDim_eq_height P L,hP]; rfl
  have : Ring.KrullDimLE 1 L := Ring.krullDimLE_iff.mpr dimL.le
  have : IsIntegrallyClosed L := isIntegrallyClosed_of_isLocalization L P.primeCompl P.primeCompl_le_nonZeroDivisors
  have : Ring.DimensionLEOne L := ⟨fun {I} hI hp =>
    (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 L›) I hI hp⟩
  have : IsDedekindRing L := {}
  have non : ¬IsField L := fun hf => zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans dimL)
  exact ((IsDiscreteValuationRing.TFAE L non).out 2 0).mp (inferInstance : IsDedekindDomain L)

variable (B : ℕ → Type u) [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)]
    [∀ i, IsLocalRing (B i)] [∀ i, IsNoetherianRing (B i)] [IsIntegrallyClosed (B 0)]
    (F : ∀ i j, i ≤ j → B i →+* B j) [DirectedSystem B (F · · ·)]
    {k : Type v} [Field k] (ρ : ∀ i, B i →+* k) (t : ∀ i, B i)

/-- Local blowup charts may be completed at the chosen point at any stage. -/
theorem persistent_surface_eventually_regular_with_completions [IsPrecomplete (maximalIdeal (B 0)) (B 0)]
    (dim : ringKrullDim (B 0) = 2) (inj : ∀ i j h, Function.Injective (F i j h))
    (onto : ∀ i, Function.Surjective (ρ i)) (compat : ∀ i j h x, ρ j (F i j h x) = ρ i x)
    (param : ∀ i j h, F i j h (t i) = t j) (nonzero : t 0 ≠ 0) (center : t 0 ∈ maximalIdeal (B 0))
    (chart : ∀ i, let g := F i (i+1) (Nat.le_succ i)
      IsLocalizedBlowupChart g (maximalIdeal (B i)) (t i) ∨ IsCompletedBlowupChart g (maximalIdeal (B i)) (t i)) :
    ∃ N : ℕ, ∀ n ≥ N, IsRegularLocalRing (B n) := by
  have ct (i : ℕ) : t i ∈ maximalIdeal (B i) := by
    rw [← ker_eq_maximalIdeal (ρ i) (onto i), ← param 0 i (Nat.zero_le i)]
    change ρ i (F 0 i (Nat.zero_le i) (t 0)) = 0
    rw [compat]
    exact (show t 0 ∈ RingHom.ker (ρ 0) by rwa [ker_eq_maximalIdeal (ρ 0) (onto 0)])
  have factor (i : ℕ) : (maximalIdeal (B i)).map (F i (i+1) (Nat.le_succ i)) =
      Ideal.span {F i (i+1) (Nat.le_succ i) (t i)} :=
    (chart i).elim (fun h => h.exceptional (ct i)) (fun h => h.exceptional (ct i))
  obtain ⟨R, ringR, dom, dvr, complete, d, s, comp, _, sur, irr⟩ :=
    complete_arc_from_blowup_sequence B F ρ t inj onto compat param nonzero center
      (fun i => (factor i).le.trans_eq (by rw [param]))
  have : IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker (d 0))) :=
    normal_surface_generic_arc_dvr dim (d 0) (sur 0) center (irr 0)
  apply arc_tower_eventually_regular B t (fun i => F i (i+1) (Nat.le_succ i)) d sur irr
    (fun i => param i (i+1) (Nat.le_succ i))
  intro i
  rw [← param i (i+1) (Nat.le_succ i)]
  rcases chart i with h | h <;> exact h.arc_kernel (d i) (sur i) (irr i) (d (i+1)) (comp i (i+1) (Nat.le_succ i))

/-- Along successive local point blowups of a complete normal surface, if the residue
field stays fixed and the same parameter defines every chart, all sufficiently late local
rings are regular. -/
theorem persistent_surface_eventually_regular [IsPrecomplete (maximalIdeal (B 0)) (B 0)]
    (dim : ringKrullDim (B 0) = 2) (inj : ∀ i j h, Function.Injective (F i j h))
    (onto : ∀ i, Function.Surjective (ρ i)) (compat : ∀ i j h x, ρ j (F i j h x) = ρ i x)
    (param : ∀ i j h, F i j h (t i) = t j) (nonzero : t 0 ≠ 0) (center : t 0 ∈ maximalIdeal (B 0))
    (chart : ∀ i, IsLocalizedBlowupChart (F i (i+1) (Nat.le_succ i)) (maximalIdeal (B i)) (t i)) :
    ∃ N : ℕ, ∀ n ≥ N, IsRegularLocalRing (B n) := by
  exact persistent_surface_eventually_regular_with_completions B F ρ t dim inj onto compat param nonzero center
    (fun i => Or.inl (chart i))

end Resolution.Lipman
