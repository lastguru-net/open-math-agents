import research.Resolution.SectionChartOrder
import research.Resolution.SwitchingSectionSequence

/-! Termination of permissible mixed curve transforms with moving
formal sections and unrestricted choices between the two charts. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation:max "Base" i:arg => MvPowerSeries {l : σ // l≠i} k

/-- Each step may use either exceptional parameter and an arbitrary section
over the other coordinates, followed by any translation of the ordinate. -/
def IsMovingCurveTransform (p : ℕ) (i j : σ) (old next : S × S) : Prop :=
  ∃ (u v : σ), AxisOrder i j u v ∧ IsSectionCurveTransform p u v old next

private theorem unit_after_switch (i j u v : σ) (ij : i≠j) (sw : i=v ∧ j=u) (a : Base i) (b : Base u)
    (m : ℕ) (pos : 0 < m) (f g h : S) (ord : f.order=m) (first : sectionPull i j a f=X j^m*g)
    (mid : g.order=m) (next : sectionPull u v b g=X v^m*h) (last : h.order=m) : IsUnit b := by
  obtain ⟨rfl,rfl⟩ := sw
  exact section_switch_unit _ _ ij a b m pos f g h ord first mid next last

/-- A common-scaling obstruction and borderline linear order guarantee
accessibility even when both the formal section and the exceptional
coordinate change at every step. -/
theorem moving_curve_accessible_of_no_scaling (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : σ) (ij : i≠j) (M F : S) (ord : M.order ≤ (p-1:ℕ))
    (I : Ideal S) (xi : X i ∈ I) (xj : X j ∈ I) (excludes : NoMixedScalingOn p I M F) :
    Acc (fun next old : S × S => IsMovingCurveTransform p i j old next) (M,F) := by
  by_contra no
  obtain ⟨s,start,steps⟩ := not_acc_iff_exists_descending_chain.mp no
  choose u v axes chart using steps
  choose a t hl hc using chart
  have lin (n : ℕ) : sectionPull (u n) (v n) (a n) (s n).1=X (v n)^(p-1)*(s (n+1)).1 :=
    (sectionPull_apply ..).trans (hl n)
  have con (n : ℕ) : sectionPull (u n) (v n) (a n) (s n).2=X (v n)^p*((s (n+1)).2+(t n)^p-(s (n+1)).1*t n) :=
    (sectionPull_apply ..).trans (hc n)
  have sep (n : ℕ) : u n≠v n := by
    rcases axes n with h|h
    · rwa [h.1,h.2]
    · rw [h.1,h.2]; exact ij.symm
  have bound (n : ℕ) := section_division_bounds (u n) (v n) (sep n) (a n) (p-1) _ _ (lin n)
  have exactOrder (n : ℕ) : (s n).1.order=(p-1:ℕ) := by
    induction n with
    | zero => exact le_antisymm (start ▸ ord) (bound 0).1
    | succ n ih => exact le_antisymm ((bound n).2 ih) (bound (n+1)).1
  have moves (n : ℕ) : (u n=u (n+1) ∧ v n=v (n+1)) ∨
      (u n=v (n+1) ∧ v n=u (n+1) ∧ IsUnit (a (n+1))) := by
    have choices : (u n=u (n+1) ∧ v n=v (n+1)) ∨ (u n=v (n+1) ∧ v n=u (n+1)) := by
      rcases axes n with h|h <;> rcases axes (n+1) with g|g <;> simp [h.1,h.2,g.1,g.2]
    rcases choices with h|h
    · exact Or.inl h
    · have hp := (Fact.out : p.Prime).one_lt
      exact Or.inr ⟨h.1,h.2,unit_after_switch _ _ _ _ (sep n) h (a n) (a (n+1)) _ (by omega)
        _ _ _ (exactOrder n) (lin n) (exactOrder (n+1)) (lin (n+1)) (exactOrder (n+2))⟩
  have initialAxes : X (u 0) ∈ I ∧ X (v 0) ∈ I := by
    rcases axes 0 with h|h
    · simpa only [h.1,h.2] using And.intro xi xj
    · simpa only [h.1,h.2] using And.intro xj xi
  exact switching_section_sequence_impossible p u v (sep 0) a moves (fun n => (s n).1) (fun n => (s n).2)
    t I initialAxes.1 initialAxes.2 (by simpa only [start] using excludes) lin con

theorem normal_moving_curve_accessible (p : ℕ) [Fact p.Prime] [CharP k p] (i j : σ) (ij : i≠j)
    (M F : S) (ord : M.order ≤ (p-1:ℕ)) [IsDomain (AdjoinRoot (coverPolynomial p M F))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p M F))] :
    Acc (fun next old : S × S => IsMovingCurveTransform p i j old next) (M,F) := by
  obtain ⟨I,axes,excludes⟩ := normal_curve_scaling_obstruction p M F
  exact moving_curve_accessible_of_no_scaling p i j ij M F ord I (axes i) (axes j) excludes

end Resolution.ArtinSchreier
