import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Ordinary powers of a plane curve prime in a polynomial threefold
are saturated at its generic point. -/
noncomputable section
namespace Resolution.PlanePrime
open Polynomial
variable {R : Type*} [CommRing R]

/-- Coefficientwise description of the powers of the inverse image of
an ideal under evaluation at zero in one variable. -/
theorem mem_pow_iff (Q : Ideal R) (n : ℕ) (g : R[X]) :
    g ∈ (Q.comap (constantCoeff : R[X] →+* R))^n ↔ ∀ i, g.coeff i∈Q^(n-i) := by
  let P := Q.comap (constantCoeff : R[X] →+* R)
  have xmem : (X : R[X])∈P := by change constantCoeff X∈Q; simp
  constructor
  · intro h
    induction n generalizing g with
    | zero => intro i; simp
    | succ n ih =>
      rw [pow_succ] at h
      induction h using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        intro i
        rw [coeff_mul]
        apply Ideal.sum_mem
        rintro ⟨j,l⟩ jl
        have eq : j+l=i := Finset.mem_antidiagonal.mp jl
        change a.coeff j*b.coeff l∈_
        by_cases zero : l=0
        · subst l
          have ji : j=i := by simpa using eq
          subst j
          apply Ideal.pow_le_pow_right (show n+1-i≤(n-i)+1 by omega)
          rw [pow_succ]
          exact Ideal.mul_mem_mul (ih a ha i) hb
        · exact Ideal.pow_le_pow_right (show n+1-i≤n-j by omega) ((Q^(n-j)).mul_mem_right _ (ih a ha j))
      | add a _ b _ ha hb => intro i; rw [coeff_add]; exact (Q^_).add_mem (ha i) (hb i)
  · intro tests
    have le : Q.map (C : R →+* R[X]) ≤ P := Ideal.map_le_iff_le_comap.mpr (fun x hx => by
      change constantCoeff (C x)∈Q; simpa using hx)
    rw [g.as_sum_support_C_mul_X_pow]
    apply Ideal.sum_mem
    intro i _
    have c := Ideal.mem_map_of_mem (C : R →+* R[X]) (tests i)
    rw [Ideal.map_pow] at c
    apply Ideal.pow_le_pow_right (I := P) (show n≤(n-i)+i by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_right_mono le _ c) (Ideal.pow_mem_pow xmem i)

/-- Saturation of the powers on the coefficient ring implies saturation
of the powers after adjoining a transverse parameter to the ideal. -/
theorem cancel (Q : Ideal R) (cancelQ : ∀ n a b, a∉Q → a*b∈Q^n → b∈Q^n)
    (n : ℕ) (a b : R[X]) (outside : a∉Q.comap (constantCoeff : R[X] →+* R))
    (multiple : a*b∈(Q.comap (constantCoeff : R[X] →+* R))^n) :
    b∈(Q.comap (constantCoeff : R[X] →+* R))^n := by
  apply (mem_pow_iff Q n b).mpr
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply cancelQ _ (a.coeff 0) _ outside
    have all := (mem_pow_iff Q n _).mp multiple i
    rw [coeff_mul] at all
    let s := Finset.antidiagonal i
    let v : ℕ × ℕ → R := fun t => a.coeff t.1*b.coeff t.2
    have mem : (0,i)∈s := Finset.mem_antidiagonal.mpr (zero_add i)
    have rest : ∑ t ∈ s.erase (0,i), v t ∈ Q^(n-i) := by
      apply Ideal.sum_mem
      rintro ⟨j,l⟩ h
      obtain ⟨ne,hs⟩ := Finset.mem_erase.mp h
      have eq : j+l=i := Finset.mem_antidiagonal.mp hs
      have lt : l < i := by
        by_contra! h
        obtain rfl : j=0 := by omega
        exact ne (Prod.ext rfl (by omega))
      exact (Q^_).mul_mem_left _ (Ideal.pow_le_pow_right (by omega : n-i≤n-l) (ih l lt))
    change ∑ t ∈ s, v t ∈ Q^(n-i) at all
    rw [← Finset.sum_erase_add _ _ mem] at all
    exact ((Q^_).add_mem_iff_right rest).mp all

variable [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R]

/-- Over a factorial Noetherian base, every prime of height at most two
containing the polynomial parameter has saturated ordinary powers. -/
theorem cancel_plane_prime (P : Ideal R[X]) [P.IsPrime] (height : P.height ≤ 2) (xmem : X∈P)
    (n : ℕ) (a b : R[X]) (outside : a∉P) (multiple : a*b∈P^n) : b∈P^n := by
  let Q := P.comap (C : R →+* R[X])
  let E := Q.map (C : R →+* R[X])
  have incl : E ≤ P := Ideal.map_comap_le
  have xout : (X : R[X]) ∉ E := by
    intro h
    exact (inferInstance : Q.IsPrime).ne_top (Q.eq_top_iff_one.mpr (by simpa using Ideal.mem_map_C_iff.mp h 1))
  have strict : E < P := lt_of_le_of_ne incl (fun eq => xout (eq ▸ xmem))
  have eq : P=Q.comap (constantCoeff : R[X] →+* R) := by
    ext f
    have div : X ∣ f-C (f.coeff 0) := X_dvd_iff.mpr (by simp)
    have diff : f-C (f.coeff 0)∈P := Ideal.mem_of_dvd _ div xmem
    change f∈P ↔ C (f.coeff 0)∈P
    constructor
    · intro h; exact (P.sub_mem_iff_right h).mp diff
    · intro h; exact (P.sub_mem_iff_left h).mp diff
  rw [eq] at outside multiple ⊢
  apply cancel Q _ n a b outside multiple
  intro m u v un uv
  by_cases zero : Q=⊥
  · by_cases z : m=0
    · simp [z]
    · rw [zero,Ideal.bot_pow z,Ideal.mem_bot] at uv ⊢
      exact (mul_eq_zero.mp uv).resolve_left (by simpa [zero] using un)
  have underlying : E.under R=Q := by
    ext x; change C x∈Q.map C ↔ x∈Q
    constructor
    · intro h; simpa using Ideal.mem_map_C_iff.mp h 0
    · exact Ideal.mem_map_of_mem C
  have : E.LiesOver Q := ⟨underlying.symm⟩
  have hq : Q.height ≤ E.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown Q E]
    exact le_self_add
  have bound := (add_le_add_left hq 1).trans ((Ideal.height_add_one_le_of_lt_of_isPrime strict).trans height)
  have one : Q.height=1 := by
    apply le_antisymm _ (Order.one_le_iff_ne_zero.mpr (Q.height_eq_zero_iff_eq_bot.not.mpr zero))
    by_contra! h
    have two : (2:ℕ∞)≤Q.height := le_of_not_gt (fun low => h.not_ge ((ENat.lt_natCast_add_one_iff (n := 1)).mp low))
    exact (by decide : ¬(2:ℕ∞)+1≤2) ((add_le_add_left two 1).trans bound)
  obtain ⟨q,gen⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one one).principal
  change Q=Ideal.span {q} at gen
  have nz : q≠0 := by intro z; exact zero (by simp [gen,z])
  have prime : Prime q := (Ideal.span_singleton_prime nz).mp (gen ▸ (inferInstance : Q.IsPrime))
  rw [gen,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at uv ⊢
  exact prime.pow_dvd_of_dvd_mul_left m (by simpa [gen,Ideal.mem_span_singleton] using un) uv

end Resolution.PlanePrime
