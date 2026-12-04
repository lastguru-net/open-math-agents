import research.Resolution.FormalChartSupport
import research.Resolution.ExceptionalResidueOrder

/-! Coefficients in the second chart of a three-dimensional point blowup,
keeping the coordinate T on the exceptional line as a polynomial variable. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
variable {k : Type*} [Field k]

def planeIndex (i n : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i,n]

def spaceIndex (i j t : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i,j,t]

/-- In this point chart the original coordinates are UV, V and VT. -/
def exceptionalVariables : Fin 3 → MvPowerSeries (Fin 2) (Polynomial k) :=
  ![monomial (planeIndex 1 1) 1,monomial (planeIndex 0 1) 1,monomial (planeIndex 0 1) Polynomial.X]

theorem exceptionalVariables_hasSubst : HasSubst (exceptionalVariables (k := k)) := by
  apply hasSubst_of_constantCoeff_zero
  have h (i : ℕ) : planeIndex i 1 ≠ 0 := fun eq => by
    have e := DFunLike.congr_fun eq 1
    simp [planeIndex] at e
  intro i
  fin_cases i <;> simp [exceptionalVariables,← coeff_zero_eq_constantCoeff_apply,coeff_monomial,Ne.symm (h _)]

private theorem exceptional_product (d : Fin 3 →₀ ℕ) :
    (d.prod fun j t => (exceptionalVariables (k := k) j)^t) =
      monomial (planeIndex (d 0) (d 0+d 1+d 2)) (Polynomial.X^(d 2)) := by
  rw [d.prod_fintype _ (by simp),Fin.prod_univ_three]
  change (monomial (planeIndex 1 1) (1 : Polynomial k))^(d 0) *
    (monomial (planeIndex 0 1) 1)^(d 1) * (monomial (planeIndex 0 1) Polynomial.X)^(d 2) = _
  simp only [monomial_pow,monomial_mul_monomial,one_pow,one_mul]
  apply congrArg (fun m : Fin 2 →₀ ℕ => monomial m (Polynomial.X^(d 2) : Polynomial k))
  ext i
  fin_cases i <;> simp [planeIndex]

private theorem planeIndex_eq {a b i n : ℕ} :
    planeIndex a b = planeIndex i n ↔ a=i ∧ b=n := by
  constructor
  · intro h
    exact ⟨DFunLike.congr_fun h 0,DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- A coefficient of UⁱVⁿ in the pulled-back series is a polynomial in T.
Its Tᵗ coefficient comes from a single term of the original series. -/
theorem coeff_exceptional_slice (f : MvPowerSeries (Fin 3) k) (i n t : ℕ) :
    (coeff (planeIndex i n) (subst exceptionalVariables f)).coeff t =
      if i+t ≤ n then coeff (spaceIndex i (n-i-t) t) f else 0 := by
  classical
  let a := exceptionalVariables (k := k)
  let b := planeIndex i n
  let L := (Polynomial.lcoeff k t).toAddMonoidHom
  change L (coeff b (subst a f)) = _
  rw [coeff_subst exceptionalVariables_hasSubst,L.map_finsum (coeff_subst_finite exceptionalVariables_hasSubst f b)]
  have term (d : Fin 3 →₀ ℕ) :
      L (coeff d f • coeff b (d.prod fun j v => (a j)^v)) =
        if d 0=i ∧ d 0+d 1+d 2=n ∧ d 2=t then coeff d f else 0 := by
    rw [show (d.prod fun j v => (a j)^v) = _ from exceptional_product d]
    change (coeff d f • coeff (planeIndex i n) (monomial (planeIndex (d 0) (d 0+d 1+d 2)) (Polynomial.X^(d 2)))).coeff t = _
    rw [Polynomial.coeff_smul,coeff_monomial]
    split_ifs with eq hit hit
    · obtain ⟨_,_,rfl⟩ := hit
      simp
    · have coords := planeIndex_eq.mp eq
      have ne : d 2 ≠ t := fun h => hit ⟨coords.1.symm,coords.2.symm,h⟩
      simp [Polynomial.coeff_X_pow,Ne.symm ne]
    · exact False.elim (eq (planeIndex_eq.mpr ⟨hit.1.symm,hit.2.1.symm⟩))
    · simp
  rw [finsum_congr term]
  by_cases le : i+t ≤ n
  · let d := spaceIndex i (n-i-t) t
    rw [if_pos le,finsum_eq_single _ d]
    · change (if i=i ∧ i+(n-i-t)+t=n ∧ t=t then coeff d f else 0) = _
      rw [if_pos ⟨rfl,by omega,rfl⟩]
    · intro v ne
      apply if_neg
      rintro ⟨h0,deg,h2⟩
      apply ne
      ext j
      fin_cases j
      · exact h0
      · change v 1 = n-i-t
        omega
      · exact h2
  · rw [if_neg le]
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    apply if_neg
    rintro ⟨h0,deg,h2⟩
    omega

/-- Order at least s gives an actual divided transform over the entire
exceptional line, before choosing a closed point on it. -/
theorem exists_exceptional_line_transform (s : ℕ) (f : MvPowerSeries (Fin 3) k) (ord : (s : ℕ∞) ≤ f.order) :
    ∃ g : MvPowerSeries (Fin 2) (Polynomial k), subst exceptionalVariables f = X 1^s*g := by
  apply X_pow_dvd_iff.mpr
  intro d small
  have idx : planeIndex (d 0) (d 1) = d := by ext j; fin_cases j <;> rfl
  rw [← idx]
  ext t
  rw [coeff_exceptional_slice,Polynomial.coeff_zero]
  split_ifs with lt
  · apply coeff_of_lt_order
    have deg : (spaceIndex (d 0) (d 1-d 0-t) t).degree = d 1 := by
      rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]
      change d 0+(d 1-d 0-t)+t=d 1
      omega
    rw [deg]
    exact (Nat.cast_lt.mpr small).trans_le ord
  · rfl

/-- Exact residual polynomial coefficients after division by s exceptional
powers. Its degree is bounded by s+m−i. -/
theorem strict_exceptional_slice (s : ℕ) (f : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f = X 1^s*g)
    (i m : ℕ) :
    let H := coeff (planeIndex i m) g
    (∀ t, H.coeff t = if i+t ≤ s+m then coeff (spaceIndex i (s+m-i-t) t) f else 0) ∧
      H.natDegree ≤ s+m-i := by
  intro H
  have idx : planeIndex i (s+m) = Finsupp.single 1 s + planeIndex i m := by
    ext j
    fin_cases j <;> simp [planeIndex]
  have val : coeff (planeIndex i (s+m)) (subst exceptionalVariables f) = H := by
    rw [pull,idx,X_pow_eq,coeff_add_monomial_mul,one_mul]
  have all (t) := (congrArg (fun r : Polynomial k => r.coeff t) val).symm.trans
    (coeff_exceptional_slice f i (s+m) t)
  refine ⟨all,Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht => ?_⟩
  rw [all,if_neg (by omega)]

end Resolution.ArtinSchreier
