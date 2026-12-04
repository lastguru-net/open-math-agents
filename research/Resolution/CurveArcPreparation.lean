import research.Resolution.FormalCurveDirection
import research.Resolution.PreparedRepeatedCurve
import research.Resolution.InseparablePointTransform

/-! Preparation under a change of ruling parameter by a formal branch
in the exceptional coordinate. When the ruling parameter lies outside
the boundary, the change preserves residual order and equimultiplicity. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

def arcEquiv (i j : σ) (ij : i ≠ j) (q : PowerSeries k) :
    MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k :=
  AlgEquiv.ofAlgHom (substAlgHom (R := k) (arc_hasSubst i j q))
    (substAlgHom (R := k) (arc_hasSubst i j (-q)))
    (AlgHom.ext fun F => by simpa only [AlgHom.comp_apply,AlgHom.id_apply,substAlgHom_apply,neg_neg] using arc_inverse i j ij (-q) F)
    (AlgHom.ext fun F => by simpa only [AlgHom.comp_apply,AlgHom.id_apply,substAlgHom_apply] using arc_inverse i j ij q F)

theorem arcEquiv_apply (i j : σ) (ij : i ≠ j) (q : PowerSeries k) (f : MvPowerSeries σ k) :
    arcEquiv i j ij q f = subst (arcVariable i j q) f := substAlgHom_apply (arc_hasSubst i j q) f

private theorem arc_fixed_monomial (i j : σ) (ij : i ≠ j) (q : PowerSeries k)
    (b : σ →₀ ℕ) (bi : b i = 0) : arcEquiv i j ij q (monomial b 1) = monomial b 1 := by
  rw [monomial_one_eq,Finsupp.prod,map_prod]
  apply Finset.prod_congr rfl
  intro s hs
  have ne : s ≠ i := fun e => (Finsupp.mem_support_iff.mp hs) (e ▸ bi)
  rw [map_pow,arcEquiv_apply,subst_X (arc_hasSubst i j q),arcVariable,if_neg ne]

private theorem arc_center_mem (i j : σ) (ij : i ≠ j) (q : PowerSeries k) (m : ℕ) (F : MvPowerSeries σ k)
    (mem : F ∈ Ideal.span (X '' insert j ({i} : Set σ))^m) :
    arcEquiv i j ij q F ∈ Ideal.span (X '' insert j ({i} : Set σ))^m := by
  let I := Ideal.span (X '' insert j ({i} : Set σ)) (α := MvPowerSeries σ k)
  let φ := (arcEquiv i j ij q).toRingHom
  have xi : X i ∈ I := Ideal.subset_span ⟨i,by simp,rfl⟩
  have xj : X j ∈ I := Ideal.subset_span ⟨j,by simp,rfl⟩
  have stable : I.map φ ≤ I := by
    rw [show I = Ideal.span _ from rfl,Ideal.map_span,Ideal.span_le]
    rintro _ ⟨_,⟨l,hl,rfl⟩,rfl⟩
    change arcEquiv i j ij q (X l) ∈ I
    rw [arcEquiv_apply,subst_X (arc_hasSubst i j q)]
    rcases hl with rfl | hl
    · simpa [arcVariable,ij.symm] using xj
    · have li : l = i := hl
      simpa [arcVariable,li] using I.add_mem xi (I.mul_mem_right (axisSeries j q) xj)
  have high : (I^m).map φ ≤ I^m := by rw [Ideal.map_pow]; exact Ideal.pow_right_mono stable m
  exact high (Ideal.mem_map_of_mem φ mem)

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

private theorem arc_clean_support (i j : σ) (ij : i ≠ j) (q : PowerSeries k) (f : MvPowerSeries σ k) :
    (prepared p (arcEquiv i j ij q f)).support ⊆ (arcEquiv i j ij q (prepared p f)).support := by
  change _ ⊆ (arcEquiv i j ij q (f-(rootPart p f)^p)).support
  rw [map_sub,map_pow]
  exact support_prepared_subset_translate p _ _

theorem prepared_order_arc (i j : σ) (ij : i ≠ j) (q : PowerSeries k) (f : MvPowerSeries σ k) :
    (prepared p (arcEquiv i j ij q f)).order = (prepared p f).order := by
  have le (s : PowerSeries k) (g : MvPowerSeries σ k) :
      (prepared p g).order ≤ (prepared p (arcEquiv i j ij s g)).order := by
    rw [← order_arc i j ij s (prepared p g),← arcEquiv_apply i j ij s]
    apply le_order
    intro d low
    by_contra nz
    exact (arc_clean_support p i j ij s g nz) (coeff_of_lt_order low)
  have back := le (-q) (arcEquiv i j ij q f)
  simpa only [arcEquiv_apply,arc_inverse i j ij] using le_antisymm back (by
    simpa only [arcEquiv_apply,arc_inverse i j ij] using le q f)

/-- Boundary valuations of a cleaned coefficient are unchanged by a
formal branch translation that fixes the boundary parameters. -/
theorem arc_boundary (E : Finset σ) (i j : σ) (ij : i ≠ j) (free : i ∉ E) (q : PowerSeries k)
    (f : MvPowerSeries σ k) (non : (prepared p f).order ≠ ⊤) :
    boundaryExponent E (prepared p (arcEquiv i j ij q f)) = boundaryExponent E (prepared p f) := by
  have le (s : PowerSeries k) (g : MvPowerSeries σ k) (finite : (prepared p g).order ≠ ⊤) :
      boundaryExponent E (prepared p g) ≤ boundaryExponent E (prepared p (arcEquiv i j ij s g)) := by
    let H := prepared p (arcEquiv i j ij s g)
    let b := boundaryExponent E (prepared p g)
    have fin : H.order ≠ ⊤ := (prepared_order_arc p i j ij s g) ▸ finite
    obtain ⟨v,hv,_⟩ := exists_coeff_ne_zero_and_order (ENat.natCast_toNat fin)
    have has : H.support.Nonempty := ⟨v,hv⟩
    have bi : b i = 0 := by simp [b,boundaryExponent_apply,free]
    have raw := congrArg (arcEquiv i j ij s) (boundary_factorization E (prepared p g))
    rw [map_mul,arc_fixed_monomial i j ij s _ bi] at raw
    have lower (d : σ →₀ ℕ) (hd : d ∈ H.support) : b ≤ d := by
      have nz := arc_clean_support p i j ij s g hd
      change coeff d (arcEquiv i j ij s (prepared p g)) ≠ 0 at nz
      by_contra bad
      rw [← raw,coeff_monomial_mul,if_neg bad] at nz
      exact nz rfl
    intro l
    by_cases hl : l ∈ E
    · obtain ⟨v,hv,eq⟩ := Nat.sInf_mem (has.image fun d : σ →₀ ℕ => d l)
      change b l ≤ boundaryExponent E H l
      rw [boundaryExponent_apply E H l,if_pos hl,← eq]
      exact lower v hv l
    · simp [boundaryExponent_apply,hl]
  have finite : (prepared p (arcEquiv i j ij q f)).order ≠ ⊤ := (prepared_order_arc p i j ij q f) ▸ non
  have back := le (-q) (arcEquiv i j ij q f) finite
  simp only [arcEquiv_apply,arc_inverse i j ij] at back
  exact le_antisymm (by simpa only [arcEquiv_apply] using back) (le q f non)

/-- The residual order and the defining-ideal condition of an equimultiple
curve center are invariant under the branch translation. -/
theorem arc_residual_center (E : Finset σ) (i j : σ) (ij : i ≠ j) (free : i ∉ E)
    (q : PowerSeries k) (f : MvPowerSeries σ k) (m : ℕ) (ord : formalResidualOrder p E f = m)
    (along : stripBoundary E (prepared p f) ∈ Ideal.span (X '' insert j ({i} : Set σ))^m) :
    formalResidualOrder p E (arcEquiv i j ij q f) = m ∧
      stripBoundary E (prepared p (arcEquiv i j ij q f)) ∈ Ideal.span (X '' insert j ({i} : Set σ))^m := by
  let h := prepared p f
  let H := prepared p (arcEquiv i j ij q f)
  let b := boundaryExponent E h
  have ro : (stripBoundary E h).order = m := ord
  have non : h.order ≠ ⊤ := by rw [order_eq_boundary_add E h,ro]; simp
  have same : boundaryExponent E H = b := arc_boundary p E i j ij free q f non
  have oh : H.order = h.order := prepared_order_arc p i j ij q f
  have order : (stripBoundary E H).order = (stripBoundary E h).order := by
    exact le_antisymm (strip_order_mono E oh same.ge) (strip_order_mono E oh.symm same.le)
  refine ⟨order.trans ro,?_⟩
  have hj : j ∉ ({i} : Finset σ) := by simpa using ij.symm
  have am := arc_center_mem i j ij q m _ along
  have bound := (centerOrder_iff_ideal_power {i} j hj m _).mpr (by simpa using am)
  have bi : b i = 0 := by simp [b,boundaryExponent_apply,free]
  have raw := congrArg (arcEquiv i j ij q) (boundary_factorization E h)
  rw [map_mul,arc_fixed_monomial i j ij q _ bi] at raw
  suffices clean : CenterOrderAtLeast (insert j {i}) m (stripBoundary E H) by
    simpa using (centerOrder_iff_ideal_power {i} j hj m _).mp clean
  intro d hd
  apply bound d
  change coeff (boundaryExponent E H+d) H ≠ 0 at hd
  rw [same] at hd
  have nz := arc_clean_support p i j ij q f hd
  change coeff (b+d) (arcEquiv i j ij q h) ≠ 0 at nz
  rwa [← raw,coeff_add_monomial_mul,one_mul] at nz

end Resolution.Inseparable
