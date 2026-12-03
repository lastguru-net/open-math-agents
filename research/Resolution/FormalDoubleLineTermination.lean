import research.Resolution.FormalDoubleLineStepRing
import research.Resolution.FormalDoubleLineSurface
import research.Resolution.PointBlowupSequence

/-! Termination of a persistent sequence of normalized double-line hypersurfaces
at rational directions over a common coefficient field. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

/-- Over a fixed coefficient field an infinite sequence of double-line
transforms is impossible if its first two restricted cubics are nonzero and
its tail consists of domains beginning with a normal surface. -/
theorem no_infinite_double_line_sequence (F : ℕ → Series k) (v : ℕ → Option k)
    (initial : ∀ n, truncTotal 3 (F n) = (MvPolynomial.X 2)^2)
    (first : exceptionalCubic k (F 0) ≠ 0) (second : exceptionalCubic k (F 1) ≠ 0)
    (domain : ∀ i, IsDomain (Surface k (F (i+3)))) [IsIntegrallyClosed (Surface k (F 3))] :
    ¬ ∀ n, IsDoubleLineStep k (F n) (F (n+1)) (v n) := by
  intro step
  let B (i : ℕ) := Surface k (F (i+3))
  let t (i : ℕ) : B i := surfaceProjection k (F (i+3)) (X 0)
  let dom : ∀ i, IsDomain (B i) := domain
  let loc : ∀ i, IsLocalRing (B i) := fun i =>
    IsLocalRing.of_surjective' (surfaceProjection k (F (i+3))) Ideal.Quotient.mk_surjective
  let norm : IsIntegrallyClosed (B 0) := (inferInstance : IsIntegrallyClosed (Surface k (F 3)))
  let complete : IsPrecomplete (maximalIdeal (B 0)) (B 0) := surface_precomplete k (F 3)
  have tail (i : ℕ) : ∃ (g : B i →+* B (i+1)) (_ : IsLocalHom g),
      IsCompletedBlowupChart g (maximalIdeal (B i)) (t i) ∧ g (t i) = t (i+1) ∧
      Function.Surjective (ResidueField.map g) := by
    obtain ⟨r,hr⟩ := (persistent_double_line_sequence_of_two_cubics k F v initial first second step
      (i+3) (by omega)).2
    exact finite_step_local_map k (initial (i+3)) (hr ▸ step (i+3))
  let g (i : ℕ) := (tail i).choose
  let localMaps : ∀ i, IsLocalHom (g i) := fun i => (tail i).choose_spec.choose
  have data (i : ℕ) := (tail i).choose_spec.choose_spec
  obtain ⟨dim,_,nz⟩ := double_line_surface k (initial 3)
  have mem : t 0 ∈ maximalIdeal (B 0) := by
    change surfaceProjection k (F 3) (X 0) ∈ maximalIdeal (Surface k (F 3))
    rw [← map_maximalIdeal_of_surjective (surfaceProjection k (F 3)) Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ (variable_mem k 0)
  obtain ⟨N,reg⟩ := regular_of_successive_charts B g t dim nz mem
    (fun i => (data i).2.1) (fun i => (data i).2.2) (fun i => Or.inr (data i).1)
  exact (double_line_surface k (initial (N+3))).2.1 (reg N le_rfl)

end Resolution.Lipman.FormalPointChart
