import research.Resolution.EquimultipleCurveEquations
import Mathlib.RingTheory.MvPowerSeries.Evaluation

/-! Higher Hasse derivatives of a formal equation along an equimultiple ideal.
Taylor expansion takes place in two successive power series rings. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries
open MvPowerSeries.WithPiTopology

private abbrev S (σ k : Type*) [CommRing k] := MvPowerSeries σ k

/-- Translation by formal increments. Its constant coefficient in the
increments recovers the input. -/
theorem exists_formal_taylor (σ k : Type*) [CommRing k] :
    ∃ T : S σ k →+* MvPowerSeries σ (S σ k),
      (∀ f, constantCoeff (T f) = f) ∧ (∀ c : k, T (C c) = C (C c)) ∧
      ∀ i : σ, T (X i) = C (X i) + X i := by
  let : UniformSpace k := ⊥
  let h : k →+* MvPowerSeries σ (S σ k) := C.comp C
  let y (i : σ) : MvPowerSeries σ (S σ k) := C (X i) + X i
  have hc : Continuous h := continuous_of_discreteTopology
  have hy : HasEval y := HasEval.add (HasEval.X.map continuous_C) HasEval.X
  let T := eval₂Hom hc hy
  have cT : Continuous T := by
    change Continuous (eval₂Hom hc hy)
    rw [coe_eval₂Hom]
    exact continuous_eval₂ hc hy
  have tc (c : k) : T (C c) = C (C c) := by simp [T,coe_eval₂Hom,h]
  have tx (i : σ) : T (X i) = C (X i) + X i := by simp [T,coe_eval₂Hom,y]
  refine ⟨T,?_,tc,tx⟩
  have agree : (constantCoeff.comp T).comp MvPolynomial.coeToMvPowerSeries.ringHom =
      MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_C,tc,constantCoeff_C]
    · intro i
      simp only [RingHom.comp_apply,MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_X,tx,map_add,constantCoeff_C,constantCoeff_X,add_zero]
  have eq : (fun f => constantCoeff (T f)) = id :=
    denseRange_toMvPowerSeries.equalizer ((continuous_constantCoeff _).comp cT) continuous_id
      (funext (RingHom.congr_fun agree))
  exact congr_fun eq

/-- A Taylor coefficient of order strictly less than m vanishes modulo I
on every element of I to the m-th power. -/
theorem taylor_coeff_mem {σ k : Type*} [Finite σ] [CommRing k]
    (T : S σ k →+* MvPowerSeries σ (S σ k)) (base : ∀ f, constantCoeff (T f) = f)
    (I : Ideal (S σ k)) {f : S σ k} {m : ℕ} (mem : f ∈ I^m)
    (d : σ →₀ ℕ) (deg : d.degree < m) : coeff d (T f) ∈ I := by
  let q := Ideal.Quotient.mk I
  let φ := (MvPowerSeries.map (σ := σ) q).comp T
  let J := Ideal.span (Set.range (X : σ → MvPowerSeries σ (S σ k ⧸ I)))
  have mapped : I.map φ ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    apply mem_span_range_X_of_constantCoeff_eq_zero
    change constantCoeff (MvPowerSeries.map q (T a)) = 0
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,base]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have fm := Ideal.mem_map_of_mem φ mem
  rw [Ideal.map_pow] at fm
  have high := (mem_span_range_X_pow_iff_le_order m (φ f)).mp (Ideal.pow_right_mono mapped _ fm)
  have z := coeff_of_lt_order (f := φ f) (lt_of_lt_of_le (by exact_mod_cast deg) high)
  exact Ideal.Quotient.eq_zero_iff_mem.mp z

/-- In characteristic p, translation of the ordinate by a pth power
does not affect a Taylor coefficient whose total degree is prime to p. -/
theorem taylor_coeff_mem_after_translation {σ k : Type*} [Finite σ] [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (T : S σ k →+* MvPowerSeries σ (S σ k)) (base : ∀ f, constantCoeff (T f) = f)
    (I : Ideal (S σ k)) (f t : S σ k) {m : ℕ} (mem : f-t^p ∈ I^m)
    (d : σ →₀ ℕ) (deg : d.degree < m) (off : ¬ p ∣ d.degree) : coeff d (T f) ∈ I := by
  have : CharP (S σ k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have hp := (Fact.out : p.Prime).ne_zero
  have zero : coeff d ((T t)^p) = 0 := by
    rw [← map_frobenius_expand p hp,coeff_map]
    rw [← (frobenius (S σ k) p).map_zero]
    congr 1
    by_contra nz
    obtain ⟨e,_,he⟩ := support_expand_subset p hp (T t) (show d ∈ (expand p hp (T t)).support from nz)
    apply off
    rw [← he, map_nsmul, nsmul_eq_mul]
    exact dvd_mul_right p e.degree
  simpa only [map_sub,map_pow,zero,sub_zero] using taylor_coeff_mem T base I mem d deg

end Resolution.Inseparable
