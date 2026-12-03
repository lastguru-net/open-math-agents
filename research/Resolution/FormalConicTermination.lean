import research.Resolution.FormalDoubleLineStepRing
import research.Resolution.FormalDoubleLineSurface
import research.Resolution.PointBlowupSequence

/-! Termination along rational singular directions of a nondouble tangent
conic. A coordinate nonzero at the first direction stays nonzero at every
subsequent singular direction. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

private theorem centered_local_map {F H : Series k} [IsLocalRing (Surface k F)] [IsLocalRing (Surface k H)]
    (r s : k) (q : TernaryConicCoefficients k)
    (tangent : truncTotal 3 (shear k r s F) = q.equation)
    (nz : planeConic q.xx q.xy q.xz q.yy q.yz q.zz ≠ 0) (onConic : q.xx = 0)
    (chart : formalBlowupSubstitution k (shear k r s F) = X 0^2*H) :
    ∃ (g : Surface k F →+* Surface k H) (_ : IsLocalHom g),
      IsCompletedBlowupChart g (maximalIdeal (Surface k F)) (surfaceProjection k F (X 0)) ∧
      g (surfaceProjection k F (X 0)) = surfaceProjection k H (X 0) ∧
      Function.Surjective (ResidueField.map g) := by
  have result (G : Series k) [IsLocalRing (Surface k G)] (eq : G = shear k 0 0 H) :
      ∃ (g : Surface k F →+* Surface k G) (_ : IsLocalHom g),
        IsCompletedBlowupChart g (maximalIdeal (Surface k F)) (surfaceProjection k F (X 0)) ∧
        g (surfaceProjection k F (X 0)) = surfaceProjection k G (X 0) ∧
        Function.Surjective (ResidueField.map g) := by
    subst G
    obtain ⟨g,blow,values⟩ := finite_direction_ring k r s 0 0 q tangent nz onConic chart
    obtain ⟨loc,keep,res⟩ := finite_direction_local_map k r s 0 0 g blow values
    exact ⟨g,loc,blow,keep,res⟩
  exact result H (shear_zero k H).symm

/-- A normal formal surface of multiplicity two cannot have an infinite chain
of singular point blowups over a fixed coefficient field starting from a
nondouble tangent conic. The coordinates are chosen so the first direction
has nonzero first coordinate. The chart rule is required only when this
coordinate is nonzero. -/
theorem no_infinite_nondouble_conic_sequence (F : ℕ → Series k)
    (q : ℕ → TernaryConicCoefficients k) (w : ℕ → Fin 3 → k)
    (initial : ∀ i, truncTotal 3 (F i) = (q i).equation)
    (nz : ∀ i, planeConic (q i).xx (q i).xy (q i).xz (q i).yy (q i).yz (q i).zz ≠ 0)
    (domain : ∀ i, IsDomain (Surface k (F i))) [IsIntegrallyClosed (Surface k (F 0))]
    (nd : ¬ (q 0).IsDoubleLine) (start : w 0 0 ≠ 0) (nw : ∀ i, w i ≠ 0)
    (singular : ∀ i, w i ∈ (q i).form.radical) :
    ¬ ∀ i, w i 0 ≠ 0 → formalBlowupSubstitution k
      (shear k (w i 1 / w i 0) (w i 2 / w i 0) (F i)) = X 0^2*F (i+1) := by
  intro step
  let A (i : ℕ) := Surface k (F i)
  let t (i : ℕ) := surfaceProjection k (F i) (X 0)
  let dom : ∀ i, IsDomain (A i) := domain
  let loc : ∀ i, IsLocalRing (A i) := fun i =>
    IsLocalRing.of_surjective' (surfaceProjection k (F i)) Ideal.Quotient.mk_surjective
  let complete := surface_precomplete k (F 0)
  let r (i : ℕ) := w i 1 / w i 0
  let s (i : ℕ) := w i 2 / w i 0
  let Q (i : ℕ) := shiftedConic k (q i) (r i) (s i)
  have tangent (i : ℕ) := trunc_shear_of_tangent k (F i) (q i) (r i) (s i) (initial i)
  have dir (i : ℕ) (h : w i 0 ≠ 0) : ![1,r i,s i] ∈ (q i).form.radical := by
    have eq : ![1,r i,s i] = (w i 0)⁻¹ • w i := by
      ext j
      fin_cases j <;> simp [r,s,div_eq_inv_mul,h]
    exact eq ▸ (q i).form.radical.smul_mem _ (singular i)
  have finiteDir (i : ℕ) (good : GoodConicCoordinate (q i).form (LinearMap.proj 0)) : w i 0 ≠ 0 :=
    good_coordinate_nonzero_at_singular_vector (by simp) good (nw i) (singular i)
  have good (i : ℕ) : GoodConicCoordinate (q i).form (LinearMap.proj 0) := by
    induction i with
    | zero => exact good_coordinate_of_nonzero_at_singular_vector _ nd (singular 0) start
    | succ i ih =>
      have h := finiteDir i ih
      have rad := dir i h
      have zero := (QuadraticMap.mem_radical_iff'.mp rad).1
      have centered := (radical_direction_iff k (q i) (r i) (s i) zero).mpr rad
      exact (Q i).good_coordinate_on_formal_chart_transform (q (i+1)) (tangent i) centered
        (step i h) (initial _) ((q i).good_coordinate_of_same_binary_part (Q i) rfl rfl rfl ih)
  have maps (i : ℕ) : ∃ (g : A i →+* A (i+1)) (_ : IsLocalHom g),
      IsCompletedBlowupChart g (maximalIdeal (A i)) (t i) ∧ g (t i) = t (i+1) ∧
      Function.Surjective (ResidueField.map g) := by
    have h := finiteDir i (good i)
    exact centered_local_map k (r i) (s i) (Q i) (tangent i) (shifted_conic_nonzero k _ _ _ (nz i))
      (QuadraticMap.mem_radical_iff'.mp (dir i h)).1 (step i h)
  let g (i : ℕ) := (maps i).choose
  let localMaps : ∀ i, IsLocalHom (g i) := fun i => (maps i).choose_spec.choose
  have data (i : ℕ) := (maps i).choose_spec.choose_spec
  have order (i : ℕ) := conic_equation_order k (q i) (initial i) (nz i)
  have surface (i : ℕ) := singular_hypersurface k (order i).1 (order i).2
  have mem : t 0 ∈ maximalIdeal (A 0) := by
    change surfaceProjection k (F 0) (X 0) ∈ maximalIdeal (Surface k (F 0))
    rw [← map_maximalIdeal_of_surjective (surfaceProjection k (F 0)) Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ (variable_mem k 0)
  obtain ⟨N,reg⟩ := regular_of_successive_charts A g t (surface 0).1 (surface 0).2.2 mem
    (fun i => (data i).2.1) (fun i => (data i).2.2) (fun i => Or.inr (data i).1)
  exact (surface N).2.1 (reg N le_rfl)

end Resolution.Lipman.FormalPointChart
