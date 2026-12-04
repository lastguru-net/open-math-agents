import research.Resolution.TranslatedPointProjection

/-! The projected Newton polygon of a pure equation over a local coefficient
ring. Its third exponent is the order in the maximal ideal. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing

variable {S : Type*} [CommRing S] [IsLocalRing S]

/-- Smallest convex upper set containing the exponents of a pure cover,
using the finite orders of its nonzero coefficients in the local ring. -/
def localCoefficientPolyhedron (p : ℕ) (h : MvPowerSeries (Fin 2) S) : Set (Fin 3 → ℝ) :=
  {x | ∀ K : Set (Fin 3 → ℝ), Convex ℝ K → IsUpperSet K →
    (∀ i m n : ℕ, coeff (planeIndex i m) h ≠ 0 →
      IsGreatest {v : ℕ | coeff (planeIndex i m) h ∈ maximalIdeal S^v} n →
      exponentPoint p (spaceIndex i m n) ∈ K) → x ∈ K}

/-- Project with the third coordinate measured at the closed point. -/
def localProjectedRegion (p : ℕ) (D E : ℝ) (h : MvPowerSeries (Fin 2) S) : Set (ℝ × ℝ) :=
  projectedRegion (localCoefficientPolyhedron p h) D E 0

/-- Ordinates on the vertical line of abscissa A. -/
def faceOrdinates (Q : Set (ℝ × ℝ)) (A : ℝ) : Set ℝ := {y | (A,y) ∈ Q}

theorem local_ordinate_nonneg (p : ℕ) (D E : ℝ) (h : MvPowerSeries (Fin 2) S)
    {w : ℝ × ℝ} (mem : w ∈ localProjectedRegion p D E h) : 0 ≤ w.2 := by
  obtain ⟨x,hx,front,_,ord⟩ := mem
  have h2 : 0 ≤ x 2 := by
    apply hx {y | 0 ≤ y 2}
    · intro x hx y hy a b ha hb _
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    · exact fun x y le hx => hx.trans (le 2)
    · intro i m n _ _
      change 0 ≤ (n:ℝ)/p
      positivity
  exact (div_nonneg (by simpa using h2) (sub_pos.mpr front).le).trans ord

/-- Project an actual coefficient order from any third-coordinate height. -/
theorem local_order_projected_point_shift (p : ℕ) (hp : 0 < p) (D E e : ℝ)
    (h : MvPowerSeries (Fin 2) S) (i m n : ℕ) (front : 0 < (p:ℝ)*D-i)
    (nz : coeff (planeIndex i m) h ≠ 0)
    (ord : IsGreatest {v : ℕ | coeff (planeIndex i m) h ∈ maximalIdeal S^v} n) :
    (((m:ℝ)-p*E)/((p:ℝ)*D-i),((n:ℝ)-p*e)/((p:ℝ)*D-i)) ∈ projectedRegion (localCoefficientPolyhedron p h) D E e := by
  let x := exponentPoint p (spaceIndex i m n)
  have inside : x ∈ localCoefficientPolyhedron p h := fun _ _ _ inc => inc i m n nz ord
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp
  have small : (i:ℝ)/p < D := (div_lt_iff₀ pos).mpr (by linarith)
  refine ⟨x,inside,small,?_,?_⟩
  · change ((m:ℝ)/p-E)/(D-i/p) ≤ _
    apply le_of_eq
    field_simp [pos.ne',(sub_pos.mpr small).ne',front.ne']
  · change ((n:ℝ)/p-e)/(D-i/p) ≤ _
    apply le_of_eq
    field_simp [pos.ne',(sub_pos.mpr small).ne',front.ne']

theorem local_order_projected_point (p : ℕ) (hp : 0 < p) (D E : ℝ)
    (h : MvPowerSeries (Fin 2) S) (i m n : ℕ) (front : 0 < (p:ℝ)*D-i)
    (nz : coeff (planeIndex i m) h ≠ 0)
    (ord : IsGreatest {v : ℕ | coeff (planeIndex i m) h ∈ maximalIdeal S^v} n) :
    (((m:ℝ)-p*E)/((p:ℝ)*D-i),(n:ℝ)/((p:ℝ)*D-i)) ∈ localProjectedRegion p D E h := by
  simpa [localProjectedRegion] using local_order_projected_point_shift p hp D E 0 h i m n front nz ord

/-- The supporting half-space contains the entire local coefficient polyhedron,
including the part on the far side of the projection center. -/
theorem local_coefficient_support (p : ℕ) (hp : 0 < p) (D E A : ℝ)
    (h : MvPowerSeries (Fin 2) S) (nonneg : 0 ≤ A)
    (base : ∀ i m : ℕ, coeff (planeIndex i m) h ≠ 0 → p*E ≤ (m:ℝ))
    (lower : A ∈ abscissaBounds p D E h) :
    ∀ x ∈ localCoefficientPolyhedron p h, A*(D-x 0) ≤ x 1-E := by
  intro x hx
  apply hx {y | A*(D-y 0) ≤ y 1-E}
  · intro y hy z hz a b ha hb sum
    change A*(D-(a*y 0+b*z 0)) ≤ a*y 1+b*z 1-E
    change A*(D-y 0) ≤ y 1-E at hy
    change A*(D-z 0) ≤ z 1-E at hz
    linear_combination (norm := ring_nf) a*hy + b*hz - (A*D+E)*sum
    exact le_rfl
  · intro y z le hy
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (le 0) _) nonneg).trans
      (hy.trans (sub_le_sub_right (le 1) E))
  · intro i m n nz _
    have coeffBound : A*((p:ℝ)*D-i) ≤ (m:ℝ)-p*E := by
      by_cases act : 0 < (p:ℝ)*D-i
      · exact (le_div_iff₀ act).mp (lower i m act nz)
      · exact (mul_nonpos_of_nonneg_of_nonpos nonneg (le_of_not_gt act)).trans (sub_nonneg.mpr (base i m nz))
    have pos : 0 < (p:ℝ) := by exact_mod_cast hp
    change A*(D-i/p) ≤ (m:ℝ)/p-E
    field_simp [pos.ne']
    linarith only [coeffBound]

/-- A lower bound on individual slices extends to the whole convex upper
polyhedron when E bounds the second coordinate, and the slope is nonnegative. -/
theorem local_projected_abscissa_bound (p : ℕ) (hp : 0 < p) (D E A : ℝ)
    (h : MvPowerSeries (Fin 2) S) (nonneg : 0 ≤ A)
    (base : ∀ i m : ℕ, coeff (planeIndex i m) h ≠ 0 → p*E ≤ (m:ℝ))
    (lower : A ∈ abscissaBounds p D E h) :
    A ∈ lowerBounds (Prod.fst '' localProjectedRegion p D E h) := by
  rintro _ ⟨w,⟨x,hx,front,h1,_⟩,rfl⟩
  have all := local_coefficient_support p hp D E A h nonneg base lower x hx
  exact ((le_div_iff₀ (sub_pos.mpr front)).mpr all).trans h1

/-- If a coefficient's normalized order is bounded, its order is attained. -/
theorem exists_greatest_local_order_of_bound (c : S) (L H : ℝ) (front : 0 < L)
    (bounded : ∀ n : ℕ, c ∈ maximalIdeal S^n → (n:ℝ)/L ≤ H) :
    ∃ n : ℕ, IsGreatest {v : ℕ | c ∈ maximalIdeal S^v} n := by
  classical
  let good (n : ℕ) := c ∈ maximalIdeal S^n
  let bound := ⌈H*L⌉₊
  have upper (n : ℕ) (mem : good n) : n ≤ bound := by
    exact_mod_cast ((div_le_iff₀ front).mp (bounded n mem)).trans (Nat.le_ceil _)
  have zero : good 0 := by simp [good]
  exact ⟨Nat.findGreatest good bound,Nat.findGreatest_spec (Nat.zero_le _) zero,
    fun v hv => Nat.le_findGreatest (upper v hv) hv⟩

/-- Integral exponents turn the exceptional-point order estimate into the
floor bound of Cossart–Piltant (6.18). -/
theorem normalized_order_floor_bound (n l : ℕ) (hl : 0 < l) (u : ℝ)
    (bound : (n:ℝ)/l ≤ 1/(l:ℝ)+u) : (n:ℝ)/l ≤ 1+(⌊u⌋₊:ℝ) := by
  have pos : 0 < (l:ℝ) := by exact_mod_cast hl
  have le := (div_le_iff₀ pos).mp bound
  rw [add_mul,one_div_mul_cancel pos.ne'] at le
  have lt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one u) pos
  have ints : n < (1+⌊u⌋₊)*l+1 := by
    exact_mod_cast (show (n:ℝ) < (1+(⌊u⌋₊:ℝ))*l+1 by linarith)
  apply (div_le_iff₀ pos).mpr
  exact_mod_cast (Nat.lt_succ_iff.mp ints)

end Resolution.ArtinSchreier
