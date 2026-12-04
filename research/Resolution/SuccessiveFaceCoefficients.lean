import research.Resolution.ExceptionalCoefficientSlice

/-! Source exponents for the first third chart followed by a blowup at a
point of the exceptional line in the second chart. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k]

/-- The third coordinate is replaced by the total degree minus the
exceptional power. The other two exponents are preserved. -/
theorem third_chart_support_iff (p : ℕ) (F F₁ : MvPowerSeries (Fin 3) k)
    (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁) (i j t : ℕ) :
    coeff (spaceIndex i j t) F₁ ≠ 0 ↔ ∃ u, coeff (spaceIndex i j u) F ≠ 0 ∧ i+j+u=p+t := by
  have eq (v : Fin 3 →₀ ℕ) :
      chartExponent {0,1} 2 v = Finsupp.single 2 p + spaceIndex i j t ↔
        v 0=i ∧ v 1=j ∧ v 0+v 1+v 2=p+t := by
    constructor
    · intro h
      have h₀ := DFunLike.congr_fun h 0
      have h₁ := DFunLike.congr_fun h 1
      have h₂ := DFunLike.congr_fun h 2
      simp [chartExponent,spaceIndex] at h₀ h₁ h₂
      exact ⟨h₀,h₁,by omega⟩
    · rintro ⟨h₀,h₁,h₂⟩
      ext a
      fin_cases a <;> simp [chartExponent,spaceIndex] <;> omega
  rw [strict_support {0,1} 2 (by decide) p F F₁ first]
  constructor
  · rintro ⟨v,active,equality⟩
    obtain ⟨h₀,h₁,h₂⟩ := (eq v).mp equality
    have idx : spaceIndex i j (v 2)=v := by ext a; fin_cases a <;> first | exact h₀.symm | exact h₁.symm | rfl
    exact ⟨_,idx ▸ active,by omega⟩
  · rintro ⟨u,active,sum⟩
    exact ⟨_,active,(eq _).mpr ⟨rfl,rfl,sum⟩⟩

/-- The first exponent stays fixed in the third chart, so preparation on
one source row suffices on the same transformed row. -/
theorem third_chart_clean_row (p : ℕ) (F F₁ : MvPowerSeries (Fin 3) k)
    (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁) (i : ℕ) (clean : ∀ v, p*v 0=i → coeff (p • v) F=0) :
    ∀ v, p*v 0=i → coeff (p • v) F₁=0 := by
  intro v vi
  by_contra active
  have idx : spaceIndex (p*v 0) (p*v 1) (p*v 2)=p • v := by ext a; fin_cases a <;> simp [spaceIndex]
  obtain ⟨u,hu,total⟩ := (third_chart_support_iff p F F₁ first _ _ _).mp (idx ▸ active)
  have div : p ∣ u := by
    have lhs : p ∣ p*v 0+p*v 1 := dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
    have rhs : p ∣ p+p*v 2 := dvd_add (dvd_refl _) (dvd_mul_right _ _)
    exact (Nat.dvd_add_right lhs).mp (total ▸ rhs)
  obtain ⟨b,rfl⟩ := div
  have old : spaceIndex (p*v 0) (p*v 1) (p*b)=p • spaceIndex (v 0) (v 1) b := by ext a; fin_cases a <;> simp [spaceIndex]
  exact hu (old ▸ clean _ vi)

/-- A globally pth-power-free pure constant term remains so in the
unshifted third chart. -/
theorem third_chart_pure_clean (p : ℕ) (F F₁ : MvPowerSeries (Fin 3) k)
    (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁) (clean : ∀ v, coeff (p • v) F=0) :
    ∀ v, coeff (p • v) F₁=0 := by
  exact fun v => third_chart_clean_row p F F₁ first (p*v 0) (fun u _ => clean u) v rfl

/-- An original term of third exponent two at the smallest second exponent
in its row gives the highest polynomial coefficient on the next chart
slice, with the exact relation 2*natDegree=m+2. -/
theorem successive_slice_top (p : ℕ) (F F₁ : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k))
    (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁) (second : subst exceptionalVariables F₁=X 1^p*g)
    (i j : ℕ) (active : coeff (spaceIndex i j 2) F ≠ 0)
    (min : ∀ b u, coeff (spaceIndex i b u) F ≠ 0 → j ≤ b)
    (ord : (p:ℕ∞) ≤ F.order) (ord₁ : (p:ℕ∞) ≤ F₁.order) :
    let t := i+j+2-p
    let m := i+j+t-p
    let H := coeff (planeIndex i m) g
    H ≠ 0 ∧ H.natDegree=t ∧ m+2=2*t ∧ p+t=i+j+2 ∧ p+m=i+j+t := by
  intro t m H
  have degree (b c s : ℕ) : (spaceIndex b c s).degree=b+c+s := by
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]; rfl
  have fit₀ : p ≤ i+j+2 := Nat.cast_le.mp ((ord.trans (order_le active)).trans_eq (congrArg Nat.cast (degree _ _ _)))
  have old : coeff (spaceIndex i j t) F₁ ≠ 0 := (third_chart_support_iff p F F₁ first _ _ _).mpr ⟨2,active,by dsimp [t]; omega⟩
  have fit₁ : p ≤ i+j+t := Nat.cast_le.mp ((ord₁.trans (order_le old)).trans_eq (congrArg Nat.cast (degree _ _ _)))
  have total : p+m=i+j+t := by dsimp [m]; omega
  have val := (strict_exceptional_slice p F₁ g second i m).1
  have atTop : H.coeff t ≠ 0 := by
    rw [show H.coeff t = _ from val t,if_pos (by omega),show p+m-i-t=j by omega]
    exact old
  have bound : H.natDegree ≤ t := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (by
    intro s hs
    rw [show H.coeff s = _ from val s]
    split_ifs with fits
    · by_contra nz
      obtain ⟨b,origin,_⟩ := (third_chart_support_iff p F F₁ first _ _ _).mp nz
      have less := min _ b origin
      omega
    · rfl)
  exact ⟨fun h => atTop (by rw [h,Polynomial.coeff_zero]),le_antisymm bound (Polynomial.le_natDegree_of_ne_zero atTop),
    by dsimp [t,m]; dsimp [t] at fit₁; omega,by dsimp [t]; omega,total⟩

/-- A source coefficient of third exponent zero determines the trailing
coefficient after two charts. Each possible old third exponent is 2s-m,
where s is the polynomial exponent in the second chart. -/
theorem successive_slice_bottom (p : ℕ) (F F₁ : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k))
    (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁) (second : subst exceptionalVariables F₁=X 1^p*g)
    (i j : ℕ) (active : coeff (spaceIndex i j 0) F ≠ 0)
    (ord : (p:ℕ∞) ≤ F.order) (ord₁ : (p:ℕ∞) ≤ F₁.order) :
    let t := i+j-p
    let m := i+j+t-p
    let H := coeff (planeIndex i m) g
    H ≠ 0 ∧ H.natTrailingDegree=t ∧ m=2*t ∧ p+t=i+j ∧ p+m=i+j+t := by
  intro t m H
  have degree (b c s : ℕ) : (spaceIndex b c s).degree=b+c+s := by
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]; rfl
  have fit₀ : p ≤ i+j+0 := Nat.cast_le.mp ((ord.trans (order_le active)).trans_eq (congrArg Nat.cast (degree _ _ _)))
  have old : coeff (spaceIndex i j t) F₁ ≠ 0 := (third_chart_support_iff p F F₁ first _ _ _).mpr ⟨0,active,by dsimp [t]; omega⟩
  have fit₁ : p ≤ i+j+t := Nat.cast_le.mp ((ord₁.trans (order_le old)).trans_eq (congrArg Nat.cast (degree _ _ _)))
  have total : p+m=i+j+t := by dsimp [m]; omega
  have val := (strict_exceptional_slice p F₁ g second i m).1
  have hit : H.coeff t ≠ 0 := by
    rw [show H.coeff t = _ from val t,if_pos (by omega),show p+m-i-t=j by omega]
    exact old
  have nz : H ≠ 0 := fun h => hit (by rw [h,Polynomial.coeff_zero])
  have twice : m=2*t := by dsimp [m,t]; dsimp [t] at fit₁; omega
  have bound : t ≤ H.natTrailingDegree := by
    by_contra! small
    have lead : H.coeff H.natTrailingDegree ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr nz
    rw [show H.coeff H.natTrailingDegree=_ from val _] at lead
    split_ifs at lead with fits
    · obtain ⟨u,_,sum⟩ := (third_chart_support_iff p F F₁ first _ _ _).mp lead
      omega
    · contradiction
  exact ⟨nz,le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hit) bound,twice,by dsimp [t]; omega,total⟩

end Resolution.ArtinSchreier
