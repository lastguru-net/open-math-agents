import research.Resolution.UnitOrdinateResidueDegrees
import research.Resolution.ScaledCoverNormality

/-! In a prepared gamma-one sequence the growing boundary offset forces
arbitrarily large common powers in the actual coefficients. If normal
completed cover rings recur arbitrarily late, only height one survives,
and the entire sequence admits a compatible formal arc. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

/-- A lower bound on one coordinate of the whole polyhedron gives a
common scaling of the defining equation, including its linear term. -/
theorem coordinate_scaling {k σ : Type*} [Field k] (M F : MvPowerSeries σ k) (v : σ) (r : ℕ)
    (bound : ∀ x ∈ polyhedron p M F, (r:ℝ) ≤ x v) :
    (X v)^(r*(p-1)) ∣ M ∧ (X v)^(r*p) ∣ F := by
  have hp := (Fact.out : p.Prime).one_lt
  have extract {n : ℕ} (pos : 0<n) (G : MvPowerSeries σ k)
      (mem : ∀ u, coeff u G ≠ 0 → exponentPoint n u ∈ polyhedron p M F) :
      (X v)^(r*n) ∣ G := by
    apply X_pow_dvd_iff.mpr
    intro u low
    by_contra nz
    have le := bound _ (mem u nz)
    change (r:ℝ) ≤ (u v:ℝ)/n at le
    have high : r*n ≤ u v := by
      exact_mod_cast (le_div_iff₀ (by exact_mod_cast pos : (0:ℝ)<n)).mp le
    omega
  exact ⟨extract (by omega) M (fun u nz _ _ _ l _ => l u nz),
    extract (by omega) F (fun u nz _ _ _ _ c => c u nz)⟩

/-- A normal cover ring at a prepared point has boundary offset below one. -/
theorem Prepared.offset_lt_one_of_normal {s : BoundaryPoint p} {D : ℝ} (h : s.Prepared D)
    [IsDomain s.CoverRing] [IsIntegrallyClosed s.CoverRing] : (s.d:ℝ)<1 := by
  by_contra! big
  let a := (X 1 : MvPowerSeries (Fin 3) s.equation.K)
  have nonzero : a ≠ 0 := by
    intro z
    have h := congrArg (coeff (Finsupp.single (1:Fin 3) 1) (R := s.equation.K)) z
    simp [a] at h
  have nonunit : ¬IsUnit a := by
    intro unit
    have hz := unit.map (constantCoeff : MvPowerSeries (Fin 3) s.equation.K →+* _)
    simp [a] at hz
  have factors := coordinate_scaling (p := p) s.equation.M s.equation.F 1 1
    (fun x hx => by simpa only [Nat.cast_one] using big.trans (h.axis x hx))
  exact normal_mixed_cover_excludes_scaling p (Fact.out : p.Prime).one_lt a _ _
    (mem_nonZeroDivisors_of_ne_zero nonzero) nonunit (by simpa only [one_mul,a] using factors)

/-- At height greater than one the two defining coefficients are eventually
divisible by any prescribed full exceptional power. -/
theorem ordinary_tail_has_scalings (s : ℕ → BoundaryPoint p) (D : ℝ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (j : ℕ) (two : ∀ n, (s (j+n)).three=false) (e : ∀ n, ((s (j+n)).e:ℝ)=0)
    (large : 1<D) (r : ℕ) : ∃ N, ∀ i ≥ N, (r:ℝ) ≤ (s i).d ∧
      (X (1:Fin 3))^(r*(p-1)) ∣ (s i).equation.M ∧ (X (1:Fin 3))^(r*p) ∣ (s i).equation.F := by
  have move (n : ℕ) : ((s (j+n)).d:ℝ)=(s j).d+(n:ℝ)*(D-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have law := step (j+n)
      have next : (s (j+n+1)).three=false := two (n+1)
      rw [Step,if_neg (by simp [next])] at law
      rw [show j+(n+1)=j+n+1 by omega,law.1,e n,ih]
      push_cast
      ring
  obtain ⟨N,hn⟩ := exists_nat_gt (((r:ℝ)-(s j).d)/(D-1))
  have base := (div_lt_iff₀ (sub_pos.mpr large)).mp hn
  refine ⟨j+N,fun i hi => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
  have mono := mul_le_mul_of_nonneg_right (show (N:ℝ)≤n by exact_mod_cast (show N ≤ n by omega)) (sub_nonneg.mpr large.le)
  have bound : (r:ℝ) ≤ (s (j+n)).d := by rw [move]; linarith
  exact ⟨bound,coordinate_scaling _ _ 1 r (fun x hx => bound.trans ((prep _).axis x hx))⟩

/-- For cofinally normal completed covers, every persistent small-abscissa
gamma-one sequence has height exactly one and eventually rational residue
extensions. The resulting arc is compatible through every point chart. -/
theorem small_abscissa_normal_sequence_arc (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets) (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N)
    (one : ∀ i, (s i).gamma D=1) (initial : (s 0).SmallAbscissa D)
    (normal : ∀ N, ∃ i ≥ N, IsDomain (s i).CoverRing ∧ IsIntegrallyClosed (s i).CoverRing) :
    D=1 ∧ ∃ j, (∀ n, q (j+n)=1) ∧ HasBoundaryArcDiagram s (s j).equation.K := by
  obtain ⟨low,j,stable,alt⟩ := small_abscissa_residue_alternative s D q step prep offsets integral one initial
  have height : D=1 := by
    by_contra ne
    have large : (1:ℝ)<(D:ℝ) := by exact_mod_cast (lt_of_le_of_ne low (Ne.symm ne))
    obtain ⟨N,bound⟩ := ordinary_tail_has_scalings s D q step prep j (fun n => (stable n).1)
      (fun n => (stable n).2.1) large 1
    obtain ⟨i,hi,dom,norm⟩ := normal N
    exact (not_le_of_gt (prep i).offset_lt_one_of_normal) (by simpa using (bound i hi).1)
  refine ⟨height,j,?_⟩
  rcases alt with arc|⟨_,⟨a,ha⟩,_⟩
  · exact arc
  rw [height] at ha
  have eq : p=p*a+1 := by exact_mod_cast (show (p:ℝ)=p*a+1 by simpa using ha)
  have multiple : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p a)).mp (eq ▸ dvd_rfl)
  exact ((Fact.out : p.Prime).not_dvd_one multiple).elim

end Resolution.ArtinSchreier.BoundaryPoint
