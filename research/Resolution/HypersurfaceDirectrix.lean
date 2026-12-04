import research.Resolution.RationalDirectionTransform
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Monad

/-! The directrix of a hypersurface tangent form is the linear space of
directions whose translations preserve the form. Identities are tested
in algebras over the coefficient field, including over finite fields.
An exceptional direction retaining the order lies in this space. -/

noncomputable section
namespace Resolution.PointTransform
open MvPolynomial
universe u
variable {k : Type u} [Field k] {σ : Type} [DecidableEq σ]

/-- Translation directions of H, tested as polynomial identities over k. -/
def directrix (H : MvPolynomial σ k) : Submodule k (σ → k) where
  carrier := {v | ∀ (A : Type u) [CommRing A] [Algebra k A] (x : σ → A) (t : A),
    aeval (fun i => x i + t * algebraMap k A (v i)) H = aeval x H}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw A _ _ x t
    have one := hw A (fun i => x i + t*algebraMap k A (v i)) t
    have two := hv A x t
    simpa only [Pi.add_apply,map_add,mul_add,add_assoc] using one.trans two
  smul_mem' := by
    intro c v hv A _ _ x t
    simpa only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc] using hv A x (t*algebraMap k A c)

def direction (j : σ) (a : σ → k) (i : σ) : k := if i = j then 1 else a i

def shearPoly (j : σ) (a : σ → k) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => if i = j then X j else X i + C (a i)*X j

private theorem homogeneous_shear (j : σ) (a : σ → k) (H : MvPolynomial σ k) {m : ℕ}
    (hom : H.IsHomogeneous m) : (shearPoly j a H).IsHomogeneous m := by
  rw [shearPoly,aeval_def,algebraMap_eq]
  have h := hom.eval₂ (C : k →+* MvPolynomial σ k)
    (fun i => if i = j then X j else X i + C (a i)*X j)
    (fun r => isHomogeneous_C _ _) (fun i => by
      split
      · exact isHomogeneous_X _ _
      · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _))
  rw [Nat.one_mul] at h
  exact h

/-- Independence of the exceptional coordinate in the sheared form
gives translation invariance in the corresponding direction. -/
theorem direction_mem_of_independent (j : σ) (a : σ → k) (H : MvPolynomial σ k)
    (indep : j ∉ (shearPoly j a H).vars) : direction j a ∈ directrix H := by
  intro A _ _ x t
  let w (s : A) (i : σ) := if i = j then x j+s else x i - algebraMap k A (a i)*x j
  have eval (s : A) : aeval (w s) (shearPoly j a H) =
      aeval (fun i => x i + s*algebraMap k A (direction j a i)) H := by
    suffices eq : (aeval (w s)).comp (shearPoly j a) =
      aeval (fun i => x i + s*algebraMap k A (direction j a i)) from AlgHom.congr_fun eq H
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i = j
    · simp [shearPoly,hi,w,direction]
    · simp [shearPoly,hi,w,direction]
      ring
  have equal : aeval (w t) (shearPoly j a H) = aeval (w 0) (shearPoly j a H) := by
    apply eval₂Hom_congr' rfl _ rfl
    intro i hi _
    have n : i ≠ j := fun h => indep (h ▸ hi)
    simp [w,n]
  rw [eval,eval] at equal
  simpa using equal

/-- The directrix can be calculated without evaluating at field points:
in coordinates adapted to a direction the exceptional variable must
be absent from the tangent polynomial. -/
theorem direction_mem_iff (j : σ) (a : σ → k) (H : MvPolynomial σ k) :
    direction j a ∈ directrix H ↔ j ∉ (shearPoly j a H).vars := by
  refine ⟨fun h => ?_,direction_mem_of_independent j a H⟩
  let x (i : σ) : MvPolynomial σ k := if i = j then 0 else X i
  have shift := h (MvPolynomial σ k) x (X j)
  have varsEq : (fun i => x i + X j * algebraMap k (MvPolynomial σ k) (direction j a i)) =
      (fun i => if i = j then X j else X i + C (a i)*X j) := by
    ext1 i
    by_cases hi : i = j <;> simp [x,direction,hi,algebraMap_eq,mul_comm]
  rw [varsEq] at shift
  change shearPoly j a H = aeval x H at shift
  rw [shift]
  intro present
  obtain ⟨i,_,hi⟩ := mem_vars_bind₁ x H present
  by_cases ij : i = j <;> simp [x,ij,Ne.symm] at hi

variable [Fintype σ]

private theorem coe_shearPoly (j : σ) (a : σ → k) (H : MvPolynomial σ k) :
    ((shearPoly j a H : MvPolynomial σ k) : MvPowerSeries σ k) =
      MvPowerSeries.subst (shearVariable j a) (H : MvPowerSeries σ k) := by
  have hs := shear_hasSubst j a
  induction H using MvPolynomial.induction_on with
  | C c => simp [shearPoly,MvPowerSeries.subst_C]
  | add p q hp hq => rw [map_add,coe_add,coe_add,MvPowerSeries.subst_add hs,hp,hq]
  | mul_X p i ih =>
    rw [map_mul,coe_mul,coe_mul,MvPowerSeries.subst_mul hs,ih,coe_X,MvPowerSeries.subst_X hs]
    congr 1
    by_cases hi : i = j <;> simp [shearPoly,shearVariable,hi]

/-- If the strict transform retains order m, its exceptional direction
is in the directrix of the degree-m initial form of the original series. -/
theorem direction_mem_of_order_persists (j : σ) (a : σ → k) (f g : MvPowerSeries σ k)
    (H : MvPolynomial σ k) (m : ℕ) (hom : H.IsHomogeneous m)
    (tail : (m+1 : ℕ) ≤ (f-(H : MvPowerSeries σ k)).order)
    (pull : MvPowerSeries.subst (pointVariable j a) f = (MvPowerSeries.X j)^m*g)
    (persist : m ≤ g.order) : direction j a ∈ directrix H := by
  apply direction_mem_of_independent
  intro present
  obtain ⟨d,hd,hj⟩ := (mem_vars_iff_mem_support j).mp present
  have deg : d.degree = m := ((homogeneous_shear j a H hom).degree_eq_sum_deg_support hd).symm
  have pos : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have kill := tangent_independent_of_persistence j a f g m pull persist d deg pos
  have low : (d.degree : ℕ∞) < (MvPowerSeries.subst (shearVariable j a) (f-(H : MvPowerSeries σ k))).order := by
    rw [order_shear,deg]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) tail
  have zero := MvPowerSeries.coeff_of_lt_order low
  rw [MvPowerSeries.subst_sub (shear_hasSubst j a),map_sub,kill,← coe_shearPoly,MvPolynomial.coeff_coe,zero_sub,neg_eq_zero] at zero
  exact (mem_support_iff.mp hd) zero

/-- A direction outside the directrix gives an immediate strict drop,
including when the characteristic divides the multiplicity. -/
theorem order_drops_outside_directrix (j : σ) (a : σ → k) (f g : MvPowerSeries σ k)
    (H : MvPolynomial σ k) (m : ℕ) (hom : H.IsHomogeneous m)
    (tail : (m+1 : ℕ) ≤ (f-(H : MvPowerSeries σ k)).order)
    (pull : MvPowerSeries.subst (pointVariable j a) f = (MvPowerSeries.X j)^m*g)
    (outside : direction j a ∉ directrix H) : g.order < m :=
  lt_of_not_ge (fun persist => outside (direction_mem_of_order_persists j a f g H m hom tail pull persist))

/-- For a cone, and even with arbitrary corrections of order at least 2m,
the directrix gives precisely the directions of maximal order after blowing up. -/
theorem order_persists_iff_of_high_tail (j : σ) (a : σ → k) (f g : MvPowerSeries σ k)
    (H : MvPolynomial σ k) {m : ℕ} (hm : 0 < m) (hom : H.IsHomogeneous m)
    (tail : (2*m : ℕ) ≤ (f-(H : MvPowerSeries σ k)).order)
    (pull : MvPowerSeries.subst (pointVariable j a) f = (MvPowerSeries.X j)^m*g) :
    m ≤ g.order ↔ direction j a ∈ directrix H := by
  constructor
  · exact direction_mem_of_order_persists j a f g H m hom
      (le_trans (by exact_mod_cast (show m+1 ≤ 2*m by omega)) tail) pull
  · intro dir
    apply (order_point_transform_iff j a f g m m pull).mpr
    intro d hd
    have dj : d j ≤ d.degree := Finsupp.le_degree _ _
    by_cases high : 2*m ≤ d.degree
    · omega
    have low : (d.degree : ℕ∞) < (MvPowerSeries.subst (shearVariable j a) (f-(H : MvPowerSeries σ k))).order := by
      rw [order_shear]
      exact lt_of_lt_of_le (by exact_mod_cast lt_of_not_ge high) tail
    have equal := MvPowerSeries.coeff_of_lt_order low
    rw [MvPowerSeries.subst_sub (shear_hasSubst j a),map_sub,← coe_shearPoly,MvPolynomial.coeff_coe,
      sub_eq_zero] at equal
    have mem : d ∈ (shearPoly j a H).support := mem_support_iff.mpr (equal ▸ hd)
    have deg : d.degree = m := ((homogeneous_shear j a H hom).degree_eq_sum_deg_support mem).symm
    have free := mem_support_notMem_vars_zero mem ((direction_mem_iff j a H).mp dir)
    omega

end Resolution.PointTransform
