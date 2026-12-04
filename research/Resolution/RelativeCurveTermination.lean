import research.Resolution.RelativeCurveSection
import research.Resolution.CurveScalingObstruction
import Mathlib.Order.WellFounded

/-! Termination of a fixed exceptional chart with arbitrary formal sections
and ordinate translations. The section may vary with the longitudinal
parameters, including at infinitely many successive blowups. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k

/-- A permissible chart when the base coordinate is translated by an
arbitrary series in the coordinates other than i. -/
def IsSectionCurveTransform (p : ℕ) (i j : σ) (old next : S × S) : Prop :=
  ∃ (a : MvPowerSeries {l : σ // l ≠ i} k) (t : S),
    subst (sectionChart i j a) old.1=X j^(p-1)*next.1 ∧
    subst (sectionChart i j a) old.2=X j^p*(next.2+t^p-next.1*t)

/-- An infinite section sequence forces a full scaling by a parameter in
the original transverse ideal. No order assumption on the initial equation
is required for this fixed-chart assertion. -/
theorem section_curve_accessible (p : ℕ) [Fact p.Prime] [CharP k p] (i j : σ) (ij : i≠j)
    (M F : S) (I : Ideal S) (xi : X i ∈ I) (xj : X j ∈ I) (excludes : NoMixedScalingOn p I M F) :
    Acc (fun next old : S × S => IsSectionCurveTransform p i j old next) (M,F) := by
  by_contra no
  obtain ⟨s,start,steps⟩ := not_acc_iff_exists_descending_chain.mp no
  choose a t lin con using steps
  obtain ⟨E,exc,square,center⟩ := section_chart_rectification i j ij a
  let m n := E n (s n).1
  let f n := E n (s n).2
  let v n := E (n+1) (t n)
  have ml (n : ℕ) : subst (chartVariable {i} j) (m n)=X j^(p-1)*m (n+1) := by
    change subst _ (E n (s n).1)=_
    rw [square,lin,map_mul,map_pow,exc]
  have fc (n : ℕ) : subst (chartVariable {i} j) (f n)=X j^p*(f (n+1)+(v n)^p-m (n+1)*v n) := by
    change subst _ (E n (s n).2)=_
    rw [square,con,map_mul,map_pow,exc,map_sub,map_add,map_pow,map_mul]
  obtain ⟨b,all⟩ := mixed_coordinate_persistence p {i} (Finset.singleton_nonempty i) j
    (by simpa using ij.symm) m f v ml fc
  obtain ⟨_,mh,fh⟩ := all 0
  simp only [Finset.coe_singleton,Set.image_singleton,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at mh fh
  have nz : (X i : S) ≠ 0 := by
    intro z; have := congrArg (coeff (Finsupp.single i 1) : S → k) z; simp at this
  let e := (E 0).symm
  have dn : e (X i) ≠ 0 := fun eq => nz (e.injective (eq.trans (map_zero e).symm))
  apply excludes (e (X i)) (center I xi xj) dn (e (b 0))
  exact ⟨by simpa only [e,m,map_pow,AlgEquiv.symm_apply_apply,start] using map_dvd e mh,
    by simpa only [e,m,f,map_pow,map_sub,map_add,map_mul,AlgEquiv.symm_apply_apply,start] using map_dvd e fh⟩

theorem normal_section_curve_accessible (p : ℕ) [Fact p.Prime] [CharP k p] (i j : σ) (ij : i≠j)
    (M F : S) [IsDomain (AdjoinRoot (coverPolynomial p M F))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p M F))] :
    Acc (fun next old : S × S => IsSectionCurveTransform p i j old next) (M,F) := by
  obtain ⟨I,axes,excludes⟩ := normal_curve_scaling_obstruction p M F
  exact section_curve_accessible p i j ij M F I (axes i) (axes j) excludes

end Resolution.ArtinSchreier
