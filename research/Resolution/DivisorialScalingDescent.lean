import research.Resolution.GenericMixedCurveCenter
import research.Resolution.BorderlineCurveAccessibility
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Ideal.GoingDown

/-! A formal scaling of a polynomial mixed equation at borderline order
forces full order at a height-one polynomial prime. Thus normality may
be tested at algebraic divisors before choosing the formal curve charts. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable IsLocalRing MvPowerSeries

/-- Order p at a translated ordinate over the generic point of Q. -/
def HasMixedOrderAt {R : Type*} [CommRing R] (p : ℕ) (M F : R) (Q : Ideal R) [Q.IsPrime] : Prop :=
  let D := Localization.AtPrime Q
  let φ := algebraMap R D
  φ M ∈ maximalIdeal D^(p-1) ∧ ∃ t : D, φ F-t^p+φ M*t ∈ maximalIdeal D^p

private theorem minimal_of_nonzero_mem {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) [I.IsPrime] (small : I.height ≤ 1) (x : R) (nz : x ≠ 0) (mem : x ∈ I) :
    I ∈ (Ideal.span {x}).minimalPrimes := by
  refine ⟨⟨inferInstance,I.span_singleton_le_iff_mem.mpr mem⟩,fun J h sub => ?_⟩
  let : J.IsPrime := h.1
  have pos : (⊥ : Ideal R) < J := bot_lt_iff_ne_bot.mpr fun eq =>
    nz (by simpa only [eq,Ideal.mem_bot] using h.2 (Ideal.mem_span_singleton_self x))
  by_contra fail
  have one : (1:ℕ∞) ≤ J.height := by simpa using Ideal.height_add_one_le_of_lt_of_isPrime pos
  have two : (2:ℕ∞) ≤ I.height := (add_le_add one (le_refl 1)).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge sub fail))
  exact (by decide : ¬ (2:ℕ∞) ≤ 1) (two.trans small)

variable {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k

/-- Every common scaling in a formal prime is detected by a polynomial
divisor through that prime. It suffices that the linear coefficient has
ordinary order p−1. -/
theorem formal_scaling_has_algebraic_divisor (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    (P : Ideal Series) [P.IsPrime] (d b : Series) (hd : d ∈ P)
    (lin : d^(p-1) ∣ (M:Series)) (con : d^p ∣ (F:Series)+b^p-(M:Series)*b) :
    ∃ (Q : Ideal Poly) (_ : Q.IsPrime), Q ≤ P.under Poly ∧ Q.height=1 ∧ HasMixedOrderAt p M F Q := by
  let : IsDomain Series := NoZeroDivisors.to_isDomain _
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  let : Module.Flat Poly Series := Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 3) k).toLinearEquiv
  obtain ⟨I,component,sub⟩ := Ideal.exists_minimalPrimes_le (P.span_singleton_le_iff_mem.mpr hd)
  let : I.IsPrime := component.1.1
  have small := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ I component
  have dmem : d ∈ I := component.1.2 (Ideal.mem_span_singleton_self d)
  have lower {x : Series} (n : ℕ) (h : d^n ∣ x) : x ∈ I^n := by
    obtain ⟨r,rfl⟩ := h
    exact (I^n).mul_mem_right _ (Ideal.pow_mem_pow dmem n)
  have ml := lower _ lin
  have neg : (-b)^p = -b^p := by
    simpa only [zero_sub,zero_pow (Fact.out : p.Prime).ne_zero] using sub_pow_char (p := p) (0:Series) b
  have fc : (F:Series)-(-b)^p+(M:Series)*(-b) ∈ I^p := by
    rw [neg,sub_neg_eq_add,mul_neg,← sub_eq_add_neg]; exact lower _ con
  have non : (M:Series) ≠ 0 := by
    obtain ⟨⟨a,hn,_⟩,_⟩ := order_eq_nat.mp ord
    intro z
    exact hn (by rw [z,map_zero])
  have pos : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have mem : (M:Series) ∈ I := Ideal.pow_le_self (by omega : p-1≠0) ml
  let J := Ideal.span {M}
  have minimal : I ∈ (J.map (algebraMap Poly Series)).minimalPrimes := by
    rw [show J=Ideal.span {M} from rfl,Ideal.map_span,Set.image_singleton]
    exact minimal_of_nonzero_mem I small (M:Series) non mem
  let Q := I.under Poly
  have smaller : Q ∈ J.minimalPrimes := by
    refine ⟨⟨inferInstance,Ideal.map_le_iff_le_comap.mp minimal.1.2⟩,fun q h le => ?_⟩
    let : q.IsPrime := h.1
    obtain ⟨T,ltT,pr,lies⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := q) (q := Q) I le
    have JT : J.map (algebraMap Poly Series) ≤ T := Ideal.map_le_iff_le_comap.mpr (h.2.trans_eq lies.over)
    have eq := le_antisymm ltT (minimal.2 ⟨pr,JT⟩ ltT)
    exact le_of_eq ((congrArg (Ideal.under Poly) eq.symm).trans lies.over.symm)
  have qnon : Q ≠ ⊥ := by
    intro z
    have mm : M ∈ Q := mem
    have mz : M=0 := by simpa only [z,Ideal.mem_bot] using mm
    exact non (by simp [mz])
  have ht := le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q smaller)
    (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr qnon))
  exact ⟨Q,inferInstance,Ideal.comap_mono sub,ht,borderline_order_at_minimal_branch p M F ord J I minimal (-b) ml fc⟩

omit [PerfectField k] in
/-- Over the local ring of a divisor, its prime generator supplies the
common scaling forced by full order. -/
theorem not_hasMixedOrderAt_of_divisor_obstruction (M F : Poly) (Q : Ideal Poly) [Q.IsPrime] (one : Q.height=1)
    (excludes : NoMixedScalingOn p (maximalIdeal (Localization.AtPrime Q))
      (algebraMap Poly (Localization.AtPrime Q) M) (algebraMap Poly (Localization.AtPrime Q) F)) :
    ¬ HasMixedOrderAt p M F Q := by
  let D := Localization.AtPrime Q
  let φ := algebraMap Poly D
  let : CharP D p := charP_of_injective_ringHom (algebraMap k D).injective p
  obtain ⟨x,gen⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one one).principal
  have xn : x ≠ 0 := by
    intro z
    exact Q.ne_bot_of_height_eq_one one (gen.trans (by simp [z]))
  have principal : maximalIdeal D=Ideal.span {φ x} := by
    calc
      maximalIdeal D = Q.map φ := (IsLocalization.AtPrime.map_eq_maximalIdeal Q D).symm
      _ = (Ideal.span {x}).map φ := congrArg (Ideal.map φ) gen
      _ = _ := by rw [Ideal.map_span,Set.image_singleton]
  rintro ⟨hm,b,hf⟩
  have neg : (-b)^p = -b^p := by
    simpa only [zero_sub,zero_pow (Fact.out : p.Prime).ne_zero] using sub_pow_char (p := p) (0:D) b
  have nz : φ x ≠ 0 := fun eq => xn ((IsLocalization.injective D Q.primeCompl_le_nonZeroDivisors) (eq.trans (map_zero φ).symm))
  apply excludes
    (φ x) (principal ▸ Ideal.mem_span_singleton_self _) nz (-b)
  rw [principal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm hf
  refine ⟨hm,?_⟩
  change φ x^p ∣ φ F+(-b)^p-φ M*(-b)
  rw [neg,show φ F + -b^p - φ M * -b = φ F - b^p + φ M*b by ring]
  exact hf

omit [PerfectField k] in
/-- The order-p condition at a height-one polynomial prime contradicts
normality of the monic cover over its local base ring. -/
theorem not_hasMixedOrderAt_of_normal_divisor (M F : Poly) (Q : Ideal Poly) [Q.IsPrime] (one : Q.height=1)
    [IsDomain (AdjoinRoot (coverPolynomial p (algebraMap Poly (Localization.AtPrime Q) M)
      (algebraMap Poly (Localization.AtPrime Q) F)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (algebraMap Poly (Localization.AtPrime Q) M)
      (algebraMap Poly (Localization.AtPrime Q) F)))] : ¬ HasMixedOrderAt p M F Q := by
  let D := Localization.AtPrime Q
  let : CharP D p := charP_of_injective_ringHom (algebraMap k D).injective p
  exact not_hasMixedOrderAt_of_divisor_obstruction p M F Q one
    (noMixedScalingOn_of_normal p _ (maximalIdeal.isMaximal D).ne_top _ _)

/-- Checking the polynomial divisors through a formal prime is sufficient
to exclude every formal scaling in that prime. -/
theorem noMixedScalingOn_of_algebraic_divisors (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    (P : Ideal Series) [P.IsPrime]
    (good : ∀ (Q : Ideal Poly) [Q.IsPrime], Q ≤ P.under Poly → Q.height=1 → ¬ HasMixedOrderAt p M F Q) :
    NoMixedScalingOn p P (M:Series) (F:Series) := by
  intro d hd _ b div
  obtain ⟨Q,prime,sub,one,full⟩ := formal_scaling_has_algebraic_divisor p M F ord P d b hd div.1 div.2
  exact good Q sub one full

end Resolution.ArtinSchreier
