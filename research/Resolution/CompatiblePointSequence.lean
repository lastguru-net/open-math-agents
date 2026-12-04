import research.Resolution.RationalCoverArcMaps

/-! Equations with varying residue fields and fixed-field coordinates at
rational steps. An eventually equiresidual sequence is represented on
one field from its last extension onward. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.PointTransform Resolution.Inseparable
universe u

/-- A three-parameter p-cover in a chosen perfect residue field. -/
structure PointEquation (p : ℕ) where
  K : Type u
  [field : Field K]
  [characteristic : CharP K p]
  [perfect : PerfectField K]
  M : MvPowerSeries (Fin 3) K
  F : MvPowerSeries (Fin 3) K

attribute [instance] PointEquation.field PointEquation.characteristic PointEquation.perfect

def PointEquation.withCoefficients {p : ℕ} (s : PointEquation p) (M F : MvPowerSeries (Fin 3) s.K) : PointEquation p :=
  {s with M := M, F := F}

/-- Choose T−a as parameter at a rational point. A nonrational step can
use any identification of the completed coefficient ring. -/
inductive PointEquation.Step {p : ℕ} (s : PointEquation.{u} p) : PointEquation.{u} p → ℕ → Prop
  | rational (a : s.K) (M' F' : MvPowerSeries (Fin 3) s.K) (h : IsRationalLineSuccessor p a s.M s.F M' F') :
      s.Step (s.withCoefficients M' F') 1
  | extension (s' : PointEquation p) (q : ℕ) (large : 1<q) (h : IsMixedPointSuccessor p s.M s.F s'.M s'.F q) :
      s.Step s' q

theorem PointEquation.Step.mixed {p q : ℕ} {s s' : PointEquation p} (h : s.Step s' q) :
    IsMixedPointSuccessor p s.M s.F s'.M s'.F q := by
  cases h with
  | rational a M' F' h => exact rational_line_successor_is_mixed p a s.M s.F M' F' h
  | extension s' q large h => exact h

theorem PointEquation.Step.fixed {p q : ℕ} {s s' : PointEquation p} (h : s.Step s' q) (degree : q=1) :
    ∃ (a : s.K) (M' F' : MvPowerSeries (Fin 3) s.K), s'=s.withCoefficients M' F' ∧
      IsRationalLineSuccessor p a s.M s.F M' F' := by
  cases h with
  | rational a m f step => exact ⟨a,m,f,rfl,step⟩
  | extension s' q large step => omega

/-- Align all fields and equations along an equiresidual tail. -/
theorem point_equation_rational_tail {p : ℕ} (s : ℕ → PointEquation p) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) (q i)) (j : ℕ) (one : ∀ i ≥ j, q i=1) :
    ∃ (M F : ℕ → MvPowerSeries (Fin 3) (s j).K) (a : ℕ → (s j).K),
      (∀ n, s (j+n)=(s j).withCoefficients (M n) (F n)) ∧
      ∀ n, IsRationalLineSuccessor p (a n) (M n) (F n) (M (n+1)) (F (n+1)) := by
  classical
  let V := MvPowerSeries (Fin 3) (s j).K
  let W (n) := {v : V × V // s (j+n)=(s j).withCoefficients v.1 v.2}
  let initial : W 0 := ⟨⟨(s j).M,(s j).F⟩,rfl⟩
  have move (n) (v : W n) :
      ∃ (v' : W (n+1)) (a : (s j).K), IsRationalLineSuccessor p a v.1.1 v.1.2 v'.1.1 v'.1.2 := by
    have raw := step (j+n)
    rw [v.2] at raw
    obtain ⟨a,m,f,eq,h⟩ := raw.fixed (one _ (Nat.le_add_right j n))
    exact ⟨⟨(m,f),eq⟩,a,h⟩
  let path : (n : ℕ) → W n := Nat.rec initial (fun n v => (move n v).choose)
  exact ⟨fun n => (path n).1.1,fun n => (path n).1.2,fun n => (move n (path n)).choose_spec.choose,
    fun n => (path n).2,fun n => (move n (path n)).choose_spec.choose_spec⟩

/-- A compatible arc through every equation in the tail starting at j.
The coordinate maps are onto the complete DVR over the residue field of
the jth point, with the original hypersurface equations and chart maps. -/
def HasCoverArcTail {p : ℕ} (s : ℕ → PointEquation p) (j : ℕ) : Prop :=
  ∃ (M F : ℕ → MvPowerSeries (Fin 3) (s j).K) (a : ℕ → (s j).K),
    (∀ n, s (j+n)=(s j).withCoefficients (M n) (F n)) ∧
    (∀ n, IsRationalLineSuccessor p (a n) (M n) (F n) (M (n+1)) (F (n+1))) ∧
    let H := fun n => coverPolynomial p (M n) (F n)
    let A := fun n => AdjoinRoot (H n)
    let base := fun n => AdjoinRoot.of (H n)
    let chart := fun n => (substAlgHom (R := (s j).K) (point_hasSubst 1 (lineDirection (a n)))).toRingHom
    ∃ (φ : ∀ n, A n →+* PowerSeries (s j).K) (g : ∀ n, A n →+* A (n+1)), ∀ n,
      Function.Surjective (φ n) ∧ (φ n).comp (base n)=(lineArcMap a n).toRingHom ∧
      φ n (AdjoinRoot.root (H n)) ∈ Ideal.span {PowerSeries.X} ∧
      (g n).comp (base n)=(base (n+1)).comp (chart n) ∧ (φ (n+1)).comp (g n)=φ n

theorem point_equation_arc_of_degree_one {p : ℕ} [Fact p.Prime] (s : ℕ → PointEquation p) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) (q i)) (j : ℕ) (one : ∀ i ≥ j, q i=1) : HasCoverArcTail s j := by
  obtain ⟨M,F,a,eq,steps⟩ := point_equation_rational_tail s q step j one
  exact ⟨M,F,a,eq,steps,rational_cover_arc_maps p a M F steps⟩

end Resolution.ArtinSchreier
