import research.Resolution.CoordinateHypersurfaceChart
import Mathlib.RingTheory.AdjoinRoot

/-! A permissible coordinate blowup of a monic hypersurface cover.
If the coefficient of Z^i vanishes to order at least m−i along the
center, its base-direction charts are again monic covers of degree m. -/

noncomputable section
namespace Resolution.MonicCover
open AlgebraicGeometry MvPolynomial affineBlowUpAlgebra
variable {k σ : Type*} [Field k]
private abbrev P (σ k : Type*) [Field k] := MvPolynomial σ k

/-- Add the distinguished variable Z to the base center. -/
def coverCenter (S : Set σ) : Set (Option σ) := insert none (some '' S)

def equation (m : ℕ) (f : Fin m → P σ k) : P (Option σ) k :=
  X none ^ m + ∑ i : Fin m, rename some (f i) * X none ^ (i : ℕ)

def polynomial (m : ℕ) (f : Fin m → P σ k) : Polynomial (P σ k) :=
  Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)

theorem equation_as_polynomial (m : ℕ) (f : Fin m → P σ k) :
    optionEquivLeft k σ (equation m f) = polynomial m f := by
  have lift (g : P σ k) : optionEquivLeft k σ (rename some g) = Polynomial.C g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
    | mul_X g i ih => rw [map_mul,map_mul,rename_X,optionEquivLeft_X_some,ih,map_mul]
  simp only [equation,polynomial,map_add,map_pow,map_sum,map_mul,optionEquivLeft_X_none,lift]

theorem polynomial_monic (m : ℕ) (f : Fin m → P σ k) :
    (polynomial m f).Monic ∧ (polynomial m f).natDegree = m := by
  have deg := Polynomial.degree_sum_fin_lt f
  have main := Polynomial.degree_X_pow (R := P σ k) m
  have lt := deg.trans_eq main.symm
  exact ⟨(Polynomial.monic_X_pow m).add_of_left lt,Polynomial.natDegree_eq_of_degree_eq_some
    ((Polynomial.degree_add_eq_left_of_degree_lt lt).trans main)⟩

/-- On a coordinate chart, order along the center gives divisibility by the exceptional parameter. -/
theorem chart_dvd (S : Set σ) (j : σ) (n : ℕ) {g : P σ k} (hg : g ∈ coordinateIdeal k S ^ n) :
    (X j)^n ∣ chartSubst k S j g := by
  classical
  let β := (chartSubst k S j).toRingHom
  have le : (coordinateIdeal k S).map β ≤ Ideal.span {X j} := by
    rw [coordinateIdeal,Ideal.map_span,Ideal.span_le]
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    change chartSubst k S j (X i) ∈ _
    by_cases eq : i = j
    · subst i
      rw [chartSubst_X_self]
      exact Ideal.mem_span_singleton_self _
    · rw [chartSubst_X_of_mem _ _ _ hi eq]
      apply Ideal.mem_span_singleton.mpr
      exact dvd_mul_left _ _
  have mem := Ideal.mem_map_of_mem β hg
  rw [Ideal.map_pow] at mem
  have mem' := Ideal.pow_right_mono le n mem
  rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at mem'

private theorem chart_rename (S : Set σ) (j : σ) (g : P σ k) :
    chartSubst k (coverCenter S) (some j) (rename some g) =
      rename some (chartSubst k S j g) := by
  suffices eq : (chartSubst k (coverCenter S) (some j)).comp (rename some) =
      (rename some).comp (chartSubst k S j) from AlgHom.congr_fun eq g
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,rename_X]
  by_cases h : i ∈ S ∧ i ≠ j
  · rw [chartSubst_X_of_mem _ _ _ (by simpa [coverCenter] using h.1) (by simpa using h.2),
      chartSubst_X_of_mem _ _ _ h.1 h.2,map_mul,rename_X,rename_X]
  · rw [chartSubst_X_of_not _ _ _ (by simpa [coverCenter] using h),
      chartSubst_X_of_not _ _ _ h,rename_X]

private theorem equation_primitive (m : ℕ) (f : Fin m → P σ k) (j : σ) :
    ¬ (X (some j) : P (Option σ) k) ∣ equation m f := by
  rintro ⟨g,eq⟩
  have h := congrArg (optionEquivLeft k σ) eq
  rw [equation_as_polynomial,map_mul,optionEquivLeft_X_some] at h
  have lc := congrArg (fun q : Polynomial (P σ k) => q.coeff m) h
  have mon := polynomial_monic m f
  have top := Polynomial.coeff_natDegree (p := polynomial m f)
  rw [mon.2,mon.1.leadingCoeff] at top
  rw [top,Polynomial.coeff_C_mul] at lc
  exact MvPolynomial.X_prime.not_isUnit (isUnit_of_dvd_one ⟨_,lc⟩)

/-- Each base chart of the blowup of the cover itself is isomorphic to
a monic polynomial algebra of the original degree over the base chart.
The divided coefficients and the map on the original ring are specified. -/
theorem coordinate_blowup (S : Set σ) (j : σ) (hj : j ∈ S) (m : ℕ) (f : Fin m → P σ k)
    (order : ∀ i : Fin m, f i ∈ coordinateIdeal k S ^ (m-(i : ℕ))) :
    let q := Ideal.Quotient.mk (Ideal.span {equation m f})
    let D := affineBlowUpAlgebra ((coordinateIdeal k (coverCenter S)).map q) (q (X (some j)))
    ∃ g : Fin m → P σ k, (∀ i, chartSubst k S j (f i) = (X j)^(m-(i : ℕ))*g i) ∧
      ∃ e : D ≃+* AdjoinRoot (polynomial m g), ∀ z : P (Option σ) k,
        e (algebraMap _ D (q z)) =
          AdjoinRoot.mk _ (optionEquivLeft k σ (chartSubst k (coverCenter S) (some j) z)) := by
  choose g hg using fun i => chart_dvd S j _ (order i)
  let a : P (Option σ) k := X (some j)
  let z : P (Option σ) k := X none
  let β := chartSubst k (coverCenter S) (some j)
  have bz : β z = z*a := chartSubst_X_of_mem _ _ _ (Set.mem_insert _ _) (by simp)
  have eq : β (equation m f) = a^m * equation m g := by
    simp only [equation,map_add,map_sum,map_mul,map_pow,mul_add,Finset.mul_sum]
    change (β z)^m + _ = a^m*z^m + _
    rw [bz,mul_pow,mul_comm (z^m)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change chartSubst k (coverCenter S) (some j) (rename some (f i)) * (z*a)^(i : ℕ) = _
    rw [chart_rename,hg,map_mul,map_pow,rename_X,mul_pow]
    have power : a^(m-(i : ℕ))*a^(i : ℕ) = a^m := by rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
    change (a^(m-(i : ℕ))*_) * (z^(i : ℕ)*a^(i : ℕ)) = a^m*(_ * z^(i : ℕ))
    rw [← power]
    ring
  obtain ⟨e,he⟩ := Lipman.coordinate_hypersurface_chart (coverCenter S) (some j)
    (by simpa [coverCenter] using hj) _ _ m eq (equation_primitive m g j)
  let E := (optionEquivLeft k σ).toRingEquiv
  have ideal : Ideal.span {polynomial m g} = (Ideal.span {equation m g}).map E.toRingHom := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun q => Ideal.span {q}) (equation_as_polynomial m g).symm
  let Q := Ideal.quotientEquiv _ _ E ideal
  refine ⟨g,hg,e.trans Q,fun z => ?_⟩
  exact congrArg Q (he z)

end Resolution.MonicCover
