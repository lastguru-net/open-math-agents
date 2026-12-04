import research.Resolution.ProjectedLatticeSupport
import research.Resolution.OrdinaryBoundaryCharts

/-! Termination of the persistent ordinary three-boundary sequence in
Cossart–Piltant Proposition 6.16(d-1). The bound is fixed by the starting
equation and works for every order of the two coordinate corners. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k]

def boundaryOffsetTrace (D : ℝ) (de : ℝ × ℝ) (charts : ℕ → BoundaryChart) : ℕ → ℝ × ℝ
  | 0 => de
  | j+1 => (charts j).offsets D (boundaryOffsetTrace D de charts j)

/-- For every original equation with rational projection data, there is
a uniform finite bound on ordinary coordinate corner blowups preserving
both the total order bound and positive projected width. After the bound,
either the total bound has already failed, or the projected polygon is a
single quadrant and the three-component integer gamma is one. -/
theorem ordinary_boundary_corner_termination (p : ℕ) (hp : 1 < p)
    (M₀ F₀ : MvPowerSeries (Fin 3) k) (D d e : ℚ)
    (bounds : ∀ x ∈ polyhedron p M₀ F₀, (d:ℝ) ≤ x 1 ∧ (e:ℝ) ≤ x 2)
    (slice : ∃ x ∈ polyhedron p M₀ F₀, x 0 < (D:ℝ)) :
    ∃ limit : ℕ, ∀ n ≥ limit, ∀ (charts : ℕ → BoundaryChart) (M F : ℕ → MvPowerSeries (Fin 3) k),
      M 0=M₀ → F 0=F₀ →
      (∀ j < n, subst (chartVariable (charts j).otherIndices (charts j).exceptionalIndex) (M j) =
        X (charts j).exceptionalIndex^(p-1)*M (j+1)) →
      (∀ j < n, subst (chartVariable (charts j).otherIndices (charts j).exceptionalIndex) (F j) =
        X (charts j).exceptionalIndex^p*F (j+1)) →
      let de := boundaryOffsetTrace D (d,e) charts
      let P := fun j => projectedRegion (polyhedron p (M j) (F j)) D (de j).1 (de j).2
      (∃ j < n, ∃ x ∈ polyhedron p (M j) (F j), x 0+x 1+x 2 < (D:ℝ)+(de j).1+(de j).2) ∨
      ((∃ u : ℝ × ℝ, P n=Set.Ici u) ∧ projectedWidth (P n)=0 ∧ 1+⌊projectedWidth (P n)⌋₊=1) := by
  obtain ⟨L,nonempty,N,pos,h,support⟩ := projected_lattice_support p M₀ F₀ D d e bounds slice
  let : Nonempty L := nonempty.to_subtype
  refine ⟨boundaryCornerGap h,fun n enough charts M F me fe lin con => ?_⟩
  intro de P
  by_cases lost : ∃ j < n, ∃ x ∈ polyhedron p (M j) (F j), x 0+x 1+x 2 < (D:ℝ)+(de j).1+(de j).2
  · exact Or.inl lost
  right
  push Not at lost
  have axes (j : ℕ) (hj : j ≤ n) : ∀ x ∈ polyhedron p (M j) (F j), (de j).1 ≤ x 1 ∧ (de j).2 ≤ x 2 := by
    induction j with
    | zero =>
      change ∀ x ∈ polyhedron p (M 0) (F 0), (d:ℝ) ≤ x 1 ∧ (e:ℝ) ≤ x 2
      simpa only [me,fe] using bounds
    | succ j ih =>
      have lt : j < n := by omega
      exact (charts j).transverse_strict_transform p hp _ _ _ _ D (de j) (lin j lt) (con j lt)
        (fun x hx => ⟨(ih lt.le x hx).1,(ih lt.le x hx).2,lost j lt x hx⟩)
  have step (j : ℕ) (hj : j < n) : P (j+1)=(charts j).region (P j) := by
    exact (charts j).region_of_strict_transform p hp _ _ _ _ D (de j) (lin j hj) (con j hj)
      (fun x hx => ⟨(axes j hj.le x hx).1,(axes j hj.le x hx).2,lost j hj x hx⟩)
  have initial : SupportsRegion (latticePointAt 0 (1/(N:ℝ)) ∘ h) (P 0) := by
    change SupportsRegion _ (projectedRegion (polyhedron p (M 0) (F 0)) D d e)
    simpa only [me,fe] using support
  obtain ⟨⟨u,um,least⟩,zero⟩ := corner_region_termination h 0 (1/(N:ℝ)) (by positivity) charts P initial n enough step
  have quadrant : P n = Set.Ici u := by
    ext v
    constructor
    · exact least v
    · intro le
      obtain ⟨x,hx,lt,h₁,h₂⟩ := um
      exact ⟨x,hx,lt,h₁.trans le.1,h₂.trans le.2⟩
  exact ⟨⟨u,quadrant⟩,zero,by simp [zero]⟩

end Resolution.ArtinSchreier
