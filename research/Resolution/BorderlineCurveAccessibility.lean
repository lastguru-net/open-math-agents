import research.Resolution.SwitchingMixedCurveTermination
import Mathlib.Order.WellFounded

/-! The tree of permissible mixed curve transforms in a fixed transverse
plane is well founded from a normal cover of borderline linear order.
No normality of later equations or preservation of their order is assumed. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k

/-- Exceptional divisibility on a rational curve chart already forces the
original series to have at least the indicated ordinary order. If its
order equals the exponent, the next coefficient has at most that order. -/
theorem curve_division_bounds (i j : σ) (ij : i≠j) (a : k) (m : ℕ) (f g : S)
    (div : subst (centerVariable {i} j (fun _ => a)) f=X j^m*g) :
    (m : ℕ∞) ≤ f.order ∧ (f.order = m → g.order ≤ m) := by
  let b := centerDirection {i} (fun _ => a)
  let F := subst (shearVariable j b) f
  have hj : j∉({i}:Finset σ) := by simpa using ij.symm
  rw [center_pullback {i} j hj] at div
  have same : F.order=f.order := order_shear j b f
  refine ⟨?_,fun eq => (center_transform_order {i} j hj m F g (same.trans eq) div).1⟩
  rw [← same]
  apply nat_le_order
  intro d small
  by_contra nz
  obtain ⟨w,_,ex⟩ := exponent_has_strict_transform {i} j hj m F g div d nz
  have bal := DFunLike.congr_fun ex j
  rw [chartExponent_at {i} j hj] at bal
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at bal
  have le : ∑ l ∈ insert j ({i}:Finset σ), d l ≤ d.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- Either chart may be selected at each blowup of the coordinate
curve. The ordinate can be translated by any series on the new chart. -/
def IsMixedCurveTransform (p : ℕ) (i j : σ) (old next : S × S) : Prop :=
  ∃ (u v : σ) (a : k) (t : S), ((u=i ∧ v=j) ∨ (u=j ∧ v=i)) ∧
    subst (centerVariable {u} v (fun _ => a)) old.1=X v^(p-1)*next.1 ∧
    subst (centerVariable {u} v (fun _ => a)) old.2=X v^p*(next.2+t^p-next.1*t)

/-- Excluding a common scaling on the transverse ideal suffices for termination. -/
theorem borderline_curve_accessible_of_no_scaling (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : σ) (ij : i≠j) (M F : S) (ord : M.order≤(p-1:ℕ))
    (I : Ideal S) (xi : X i ∈ I) (xj : X j ∈ I) (excludes : NoMixedScalingOn p I M F) :
    Acc (fun next old : S × S => IsMixedCurveTransform p i j old next) (M,F) := by
  by_contra no
  obtain ⟨s,start,steps⟩ := not_acc_iff_exists_descending_chain.mp no
  choose u v a t axes lin con using steps
  have sep (n : ℕ) : u n≠v n := by
    rcases axes n with h|h
    · rwa [h.1,h.2]
    · rw [h.1,h.2]; exact ij.symm
  have bound (n : ℕ) := curve_division_bounds (u n) (v n) (sep n) (a n) (p-1) _ _ (lin n)
  have exactOrder (n : ℕ) : (s n).1.order=(p-1:ℕ) := by
    induction n with
    | zero => exact le_antisymm (start ▸ ord) (bound 0).1
    | succ n ih => exact le_antisymm ((bound n).2 ih) (bound (n+1)).1
  have moves (n : ℕ) : (u (n+1)=u n ∧ v (n+1)=v n) ∨ (u (n+1)=v n ∧ v (n+1)=u n) := by
    rcases axes n with h|h <;> rcases axes (n+1) with g|g <;> simp [h.1,h.2,g.1,g.2]
  have initialAxes : X (u 0) ∈ I ∧ X (v 0) ∈ I := by
    rcases axes 0 with h|h
    · simpa only [h.1,h.2] using And.intro xi xj
    · simpa only [h.1,h.2] using And.intro xj xi
  exact curve_termination_switching_of_no_scaling p u v (sep 0) a moves (fun n => (s n).1)
    (fun n => (s n).2) t I initialAxes.1 initialAxes.2 (by simpa only [start] using excludes)
    (fun n => ⟨exactOrder n,lin n,con n⟩)

/-- From a normal initial mixed cover whose linear coefficient has
order at most p-1, all successive rational curve transforms with the
same two transverse coordinates terminate. This accessibility statement
allows induction on the actual choices of chart, slope and ordinate. -/
theorem normal_borderline_curve_accessible (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : σ) (ij : i≠j) (M F : S) (ord : M.order≤(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p M F))] [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p M F))] :
    Acc (fun next old : S × S => IsMixedCurveTransform p i j old next) (M,F) := by
  obtain ⟨I,axes,excludes⟩ := normal_curve_scaling_obstruction p M F
  exact borderline_curve_accessible_of_no_scaling p i j ij M F ord I (axes i) (axes j) excludes

/-- Normality after localization at any prime containing the two transverse
parameters suffices for termination on both charts. -/
theorem locally_normal_borderline_curve_accessible (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : σ) (ij : i ≠ j) (M F : S) (ord : M.order ≤ (p-1 : ℕ))
    (P : Ideal S) [P.IsPrime] (xi : X i ∈ P) (xj : X j ∈ P)
    [IsDomain (AdjoinRoot (coverPolynomial p (algebraMap S (Localization.AtPrime P) M)
      (algebraMap S (Localization.AtPrime P) F)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (algebraMap S (Localization.AtPrime P) M)
      (algebraMap S (Localization.AtPrime P) F)))] :
    Acc (fun next old : S × S => IsMixedCurveTransform p i j old next) (M,F) := by
  let : IsDomain S := NoZeroDivisors.to_isDomain _
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  exact borderline_curve_accessible_of_no_scaling p i j ij M F ord P xi xj
    (noMixedScalingOn_of_local_normal p P M F)

end Resolution.ArtinSchreier
