import research.Resolution.CompletedMixedFace

/-! Recovering the first supporting face in the divided chart from weights
of the original three-variable Artin–Schreier equation. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp
variable {k : Type*} [Field k]

/-- Weight of a source exponent after the substitution (UV,V,VT), before
dividing the equation by the exceptional factor. -/
def sourcePointWeight (w : Fin 2 → ℕ) (v : Fin 3 →₀ ℕ) := w 0*v 0 + w 1*v.degree

private theorem planeWeight (w : Fin 2 → ℕ) (d : Fin 2 →₀ ℕ) :
    weight w d = w 0*d 0+w 1*d 1 := by
  rw [weight_eq_sum,Fin.sum_univ_two]
  change d 0*w 0+d 1*w 1=_
  ring

private theorem source_degree (v : Fin 3 →₀ ℕ) : v.degree = v 0+v 1+v 2 := by
  rw [degree_eq_sum,Fin.sum_univ_three]

/-- A nonzero chart coefficient has a source monomial of the corresponding
total degree and first exponent. -/
theorem exceptional_source_exponent (q : ℕ) (F : MvPowerSeries (Fin 3) k)
    (h : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables F = X 1^q*h)
    (b : Fin 2 →₀ ℕ) (nz : coeff b h ≠ 0) :
    ∃ u : Fin 3 →₀ ℕ, coeff u F ≠ 0 ∧ u 0 = b 0 ∧ u.degree=q+b 1 := by
  have idx : planeIndex (b 0) (b 1) = b := by ext j; fin_cases j <;> rfl
  let H := coeff b h
  have term : H.coeff H.natDegree ≠ 0 := by
    rw [show H.coeff H.natDegree = H.leadingCoeff from Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr nz
  have eq := (strict_exceptional_slice q F h pull (b 0) (b 1)).1 H.natDegree
  rw [idx] at eq
  change H.coeff H.natDegree = _ at eq
  rw [eq] at term
  split_ifs at term with fit
  · refine ⟨_,term,rfl,?_⟩
    rw [source_degree]
    change b 0+(q+b 1-b 0-H.natDegree)+H.natDegree = q+b 1
    omega
  · contradiction

theorem source_exceptional_coefficient_ne_zero (q : ℕ) (F : MvPowerSeries (Fin 3) k)
    (h : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables F = X 1^q*h)
    (v : Fin 3 →₀ ℕ) (active : coeff v F ≠ 0) (fit : q ≤ v.degree) :
    coeff (planeIndex (v 0) (v.degree-q)) h ≠ 0 := by
  intro hz
  have eq := (strict_exceptional_slice q F h pull (v 0) (v.degree-q)).1 (v 2)
  have total := source_degree v
  rw [hz,Polynomial.coeff_zero,if_pos (by omega)] at eq
  have idx : spaceIndex (v 0) (q+(v.degree-q)-v 0-v 2) (v 2)=v := by
    ext j
    fin_cases j
    · rfl
    · change q+(v.degree-q)-v 0-v 2=v 1
      omega
    · rfl
  exact active (idx ▸ eq.symm)

private theorem source_weight_eq (w : Fin 2 → ℕ) (q : ℕ) (v : Fin 3 →₀ ℕ) (b : Fin 2 →₀ ℕ)
    (first : v 0 = b 0) (sum : v.degree=q+b 1) :
    sourcePointWeight w v = weight w b+q*w 1 := by
  rw [sourcePointWeight,first,sum,planeWeight]
  ring

/-- Both lexicographic supporting conditions in the chart follow from
the original weights, with no information about translated coordinates. -/
theorem chart_support_of_source_weights (p : ℕ) (M F : MvPowerSeries (Fin 3) k)
    (g h : MvPowerSeries (Fin 2) (Polynomial k))
    (lin : subst exceptionalVariables M = X 1^(p-1)*g) (con : subst exceptionalVariables F = X 1^p*h)
    (w : Fin 2 → ℕ) (v : Fin 3 →₀ ℕ) (fit : p ≤ v.degree)
    (linear : ∀ u, coeff u M ≠ 0 → (p-1)*sourcePointWeight w v ≤ p*sourcePointWeight w u ∧
      ((p-1)*sourcePointWeight w v = p*sourcePointWeight w u → (p-1)*v 0 < p*u 0))
    (constant : ∀ u, coeff u F ≠ 0 → sourcePointWeight w v ≤ sourcePointWeight w u ∧
      (sourcePointWeight w v = sourcePointWeight w u → v 0 ≤ u 0)) :
    let d := planeIndex (v 0) (v.degree-p)
    (∀ b, coeff b g ≠ 0 → (p-1)*weight w d ≤ p*weight w b ∧
      ((p-1)*weight w d = p*weight w b → (p-1)*v 0 < p*b 0)) ∧
    (∀ b, earlierFaceExponent w b d → coeff b h = 0) := by
  intro d
  have first := source_weight_eq w p v d rfl (by change v.degree = p+(v.degree-p); omega)
  constructor
  · intro b active
    obtain ⟨u,hu,ui,us⟩ := exceptional_source_exponent (p-1) M g lin b active
    obtain ⟨le,tie⟩ := linear u hu
    have h1 : (p-1)*sourcePointWeight w v = (p-1)*weight w d + (p-1)*p*w 1 := by rw [first]; ring
    have h2 : p*sourcePointWeight w u = p*weight w b + (p-1)*p*w 1 := by
      rw [source_weight_eq w _ u b ui us]; ring
    rw [h1,h2] at le tie
    exact ⟨by omega,fun eq => ui ▸ tie (by rw [eq])⟩
  · intro b bad
    by_contra active
    obtain ⟨u,hu,ui,us⟩ := exceptional_source_exponent p F h con b active
    obtain ⟨le,tie⟩ := constant u hu
    rw [first,source_weight_eq w p u b ui us] at le tie
    obtain lt | ⟨eq,lt⟩ := bad
    · omega
    · have h := tie (by rw [eq])
      change b 0 < v 0 at lt
      omega

end Resolution.ArtinSchreier
