import research.Resolution.CoordinateResidualFactor
import research.Resolution.AdaptedOrderSequence

/-! Adapted order at the origin of a coordinate chart of an equimultiple
center for a purely inseparable cover. The center may have positive
dimension. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- A nonboundary derivative of the initial form is nonzero exactly
when some term of the residual tangent form has nonzero exponent in
that direction in the coefficient field. -/
theorem residual_tangent_derivative (E : Finset σ) (h : MvPowerSeries σ k) (m : ℕ)
    (ord : (stripBoundary E h).order = m) (i : σ) (free : i ∉ E) :
    MvPolynomial.pderiv i (initialPolynomial h) ≠ 0 ↔
      ∃ v : σ →₀ ℕ, v.degree = m ∧ coeff v (stripBoundary E h) ≠ 0 ∧ (v i : k) ≠ 0 := by
  let b := boundaryExponent E h
  have bi : b i = 0 := by simp [b,boundaryExponent_apply,free]
  have ho : h.order.toNat = b.degree+m := by rw [order_eq_boundary_add E h,ord,← Nat.cast_add,ENat.toNat_natCast]
  constructor
  · intro active
    obtain ⟨w,hw⟩ := MvPolynomial.exists_coeff_ne_zero active
    rw [MvPolynomial.coeff_pderiv,coeff_initialPolynomial,ho] at hw
    split_ifs at hw with deg
    · let z := w+Finsupp.single i 1
      have nz : coeff z h ≠ 0 := left_ne_zero_of_mul hw
      have le : b ≤ z := boundaryExponent_le_of_mem_support E h nz
      have eq : b+(z-b) = z := add_tsub_cancel_of_le le
      have dz := congrArg Finsupp.degree eq
      rw [map_add] at dz
      change z.degree = b.degree+m at deg
      refine ⟨z-b,by omega,?_,?_⟩
      · change coeff (b+(z-b)) h ≠ 0
        rwa [eq]
      · simpa [z,Finsupp.tsub_apply,bi] using right_ne_zero_of_mul hw
    · simp at hw
  · rintro ⟨v,degree,co,ex⟩ zero
    let z := b+v
    have zi : z i = v i := by simp [z,bi]
    have pos : 0 < z i := Nat.pos_of_ne_zero (fun eq => ex (by rw [← zi,eq,Nat.cast_zero]))
    let w := z-Finsupp.single i 1
    have eq : w+Finsupp.single i 1 = z := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr pos)
    have val : w i+1 = v i := by simpa [zi] using DFunLike.congr_fun eq i
    have deg : z.degree = b.degree+m := by simp [z,degree]
    have co' : coeff z h ≠ 0 := co
    have der := congrArg (MvPolynomial.coeff w) zero
    rw [MvPolynomial.coeff_pderiv,eq,coeff_initialPolynomial,ho,if_pos deg,MvPolynomial.coeff_zero] at der
    exact (mul_ne_zero co' (by simpa only [← Nat.cast_add_one,val] using ex)) der

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- At the origin of an equimultiple coordinate center neither the
residual order nor the adapted order increases. If the residual order
persists, every initial residual coefficient is unchanged on this chart
and each of its exponents misses the exceptional coordinate. -/
theorem formalOmega_coordinateCenter (E T : Finset σ) (j : σ) (hj : j ∉ T)
    (m : ℕ) (f g t : MvPowerSeries σ k) (ord : formalResidualOrder p E f = m)
    (along : stripBoundary E (prepared p f) ∈ Ideal.span (X '' (insert j (T : Set σ)))^m)
    (pull : subst (chartVariable T j) f = X j^p*(g+t^p)) :
    formalResidualOrder p (insert j E) g ≤ m ∧ formalOmega p (insert j E) g ≤ formalOmega p E f ∧
      (formalResidualOrder p (insert j E) g = m → ∀ d : σ →₀ ℕ, d.degree = m →
        coeff d (stripBoundary E (prepared p f)) ≠ 0 → d j = 0 ∧
        coeff d (stripBoundary (insert j E) (prepared p g)) = coeff d (stripBoundary E (prepared p f))) := by
  classical
  let h := prepared p f
  let H := prepared p g
  let E' := insert j E
  let F := stripBoundary E h
  let G := stripBoundary E' H
  have ho : F.order = m := ord
  have tr : subst (chartVariable T j) h = X j^p*H := by
    have clean : prepared p (g+t^p) = prepared p g := by
      simpa only [add_sub_cancel_right] using (prepared_translate p (g+t^p) t).symm
    simpa only [h,H,clean] using prepared_strict_transform p T j hj f (g+t^p) pull
  have cf := ((centerOrder_iff_ideal_power T j hj m F).mpr along)
  obtain ⟨_,div⟩ := stripBoundary_coordinate_chart E T j hj p m h H ho cf tr
  obtain ⟨small,tangent⟩ := center_transform_order T j hj m F G ho div
  refine ⟨small,?_,fun same d deg non => (tangent same d non deg).2⟩
  have bounds := formalOmega_bounds p E' g
  have srcBounds := formalOmega_bounds p E f
  by_cases same : G.order = m
  · let old := ∃ i ∉ E, MvPolynomial.pderiv i (initialPolynomial h) ≠ 0
    let new := ∃ i ∉ E', MvPolynomial.pderiv i (initialPolynomial H) ≠ 0
    change (if new then G.order-1 else G.order) ≤ (if old then F.order-1 else F.order)
    rw [same,ho]
    by_cases active : old
    · have oa := active
      obtain ⟨i,free,hder⟩ := active
      obtain ⟨v,deg,co,ex⟩ := (residual_tangent_derivative E h m ho i free).mp hder
      obtain ⟨_,vj,cv⟩ := tangent same v co deg
      have ij : i ≠ j := fun eq => ex (by rw [eq,vj,Nat.cast_zero])
      have free' : i ∉ E' := fun hi => (Finset.mem_insert.mp hi).elim ij free
      have act' : new := ⟨i,free',(residual_tangent_derivative E' H m same i free').mpr
        ⟨v,deg,by rwa [cv],ex⟩⟩
      rw [if_pos act',if_pos oa]
    · rw [if_neg active]
      split_ifs <;> simp
  · have lt : G.order < m := lt_of_le_of_ne small same
    have hi := bounds.1
    have lo := srcBounds.2
    change formalOmega p E' g ≤ G.order at hi
    rw [ord] at lo
    change formalOmega p E' g ≤ _
    exact le_of_not_gt (fun bad => by
      have hlt := bad.trans_le hi
      generalize formalOmega p E f = a at *
      generalize G.order = b at *
      enat_to_nat
      omega)

end Resolution.Inseparable
