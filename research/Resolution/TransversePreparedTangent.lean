import research.Resolution.PersistentPointLine

/-! For a pure cover of prepared order p, a persistent point chart
leaves a nonzero clean degree-p term entirely in its exceptional plane.
At the next point blowup every persistent direction is transverse to that
plane. This allows all successive persistent points to use the same chart. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- A degree-m term survives restriction to the plane Xⱼ=0 after cleaning. -/
def hasTransverseTerm (m : ℕ) (j : σ) (f : MvPowerSeries σ k) : Prop :=
  ∃ d : σ →₀ ℕ, d j = 0 ∧ d.degree = m ∧ coeff d (prepared p f) ≠ 0

/-- The transverse term for an ordinary order-p point chart. -/
abbrev transverseTangent (j : σ) (f : MvPowerSeries σ k) := hasTransverseTerm p p j f

omit [Fintype σ] [DecidableEq σ] in
theorem hasTransverseTerm_map {m : ℕ} {K : Type*} [Field K] [CharP K p] [PerfectField K] (φ : k →+* K)
    {j : σ} {f : MvPowerSeries σ k} (h : hasTransverseTerm p m j f) : hasTransverseTerm p m j (map φ f) := by
  obtain ⟨d,dj,deg,non⟩ := h
  exact ⟨d,dj,deg,by rw [prepared_map_field,coeff_map]; exact (map_ne_zero φ).mpr non⟩

omit [Fintype σ] [DecidableEq σ] in
theorem transverseTangent_map {K : Type*} [Field K] [CharP K p] [PerfectField K] (φ : k →+* K)
    {j : σ} {f : MvPowerSeries σ k} (h : transverseTangent p j f) : transverseTangent p j (map φ f) :=
  hasTransverseTerm_map p φ h

/-- A point chart divided at its full p-divisible order retains a
transverse term whenever that order persists. -/
theorem transverse_of_divisible_point {m : ℕ} (div : p ∣ m) (j : σ) (a : σ → k) (f g t : MvPowerSeries σ k)
    (ord : (prepared p f).order = m)
    (pull : subst (pointVariable j a) (prepared p f) = X j^m*(g+t^p))
    (persist : m ≤ (prepared p g).order) : (prepared p g).order = m ∧ hasTransverseTerm p m j g := by
  let h := prepared p f
  let F := subst (shearVariable j a) h
  let H := prepared p F
  have clean : prepared p (g+t^p) = prepared p g := by
    simpa only [add_sub_cancel_right] using (prepared_translate p (g+t^p) t).symm
  have fixed : prepared p h = h := prepared_translate p f (rootPart p f)
  have oo : H.order = m := (prepared_order_shear p j a h).trans (by rwa [fixed])
  obtain ⟨⟨d,hd,deg⟩,_⟩ := order_eq_nat.mp oo
  have b := (prepared_point_division_iff p div j a h (g+t^p) m pull).mp (clean ▸ persist) d hd
  have dj : d j = 0 := by omega
  rw [point_pullback] at pull
  have step := prepared_divisible_transform p (other j) j (Finset.notMem_erase _ _) div F (g+t^p) pull
  rw [clean] at step
  have se : ∑ i ∈ other j, d i = m := by
    have ds := Finsupp.degree_eq_sum d
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),dj,add_zero] at ds
    exact ds.symm.trans deg
  have ce : chartExponent (other j) j d = Finsupp.single j m + d := by
    rw [chartExponent,se,add_comm]
  have non := (strict_support (other j) j (Finset.notMem_erase _ _) m H (prepared p g) step d).mpr ⟨d,hd,ce⟩
  exact ⟨le_antisymm ((order_le non).trans_eq (by rw [deg])) persist,⟨d,dj,deg,non⟩⟩

/-- Transversality after the ordinary order-p division. -/
theorem transverseTangent_of_point (j : σ) (a : σ → k) (f g t : MvPowerSeries σ k)
    (ord : (prepared p f).order = p)
    (pull : subst (pointVariable j a) (prepared p f) = X j^p*(g+t^p))
    (persist : p ≤ (prepared p g).order) : (prepared p g).order = p ∧ transverseTangent p j g :=
  transverse_of_divisible_point p (dvd_refl _) j a f g t ord pull persist

private def planeSeries (j : σ) (h : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun d => if d j = 0 then coeff d h else 0

omit [Fintype σ] [DecidableEq σ] [PerfectField k] in
private theorem planeCoeff (j : σ) (h : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    coeff d (planeSeries j h) = if d j = 0 then coeff d h else 0 := rfl

omit [Fintype σ] [DecidableEq σ] in
private theorem plane_clean (j : σ) (f : MvPowerSeries σ k) :
    prepared p (planeSeries j (prepared p f)) = planeSeries j (prepared p f) := by
  apply prepared_of_clean
  intro d
  simp [planeCoeff]

variable {K : Type*} [Field K] [PerfectField K] [CharP K p]

/-- An initial form of p-divisible degree with a clean transverse term has no nonzero
persistent direction inside the plane Xⱼ=0. -/
theorem divisible_direction_transverse {m : ℕ} (div : p ∣ m) (j l : Fin 3) (a : Fin 3 → k)
    (f g t : MvPowerSeries (Fin 3) k) (ord : (prepared p f).order = m)
    (plane : hasTransverseTerm p m j f)
    (pull : subst (pointVariable l a) (prepared p f) = X l^m*(g+t^p))
    (persist : m ≤ (prepared p g).order) : direction l a j ≠ 0 := by
  intro parallel
  let h := prepared p f
  let v := direction l a
  let B := planeSeries j h
  have fixed := plane_clean p j f
  have bo : B.order = m := by
    obtain ⟨d,dj,deg,nz⟩ := plane
    have bn : coeff d B ≠ 0 := by simpa [B,planeCoeff,dj] using nz
    refine le_antisymm ((order_le bn).trans_eq (by rw [deg])) (le_order fun e low => ?_)
    rw [planeCoeff]
    have z : coeff e h = 0 := coeff_of_lt_order (ord ▸ low)
    simp [z]
  have active := prepared_tangent_active p B (m := m) (fixed ▸ bo)
  rw [fixed] at active
  have hom := initialPolynomial_homogeneous B bo
  have row (i : Fin 3) (d : Fin 3 →₀ ℕ) :
      MvPolynomial.coeff d (MvPolynomial.pderiv i (initialPolynomial B)) =
        if (d+Finsupp.single i 1 : Fin 3 →₀ ℕ) j = 0 then MvPolynomial.coeff d (MvPolynomial.pderiv i (initialPolynomial h)) else 0 := by
    rw [MvPolynomial.coeff_pderiv,MvPolynomial.coeff_pderiv,coeff_initialPolynomial,coeff_initialPolynomial,
      bo,show h.order = _ from ord,planeCoeff]
    split_ifs <;> simp_all
  have inactive : MvPolynomial.pderiv j (initialPolynomial B) = 0 := by
    ext d
    simp [row]
  have vanish := gradient_vanishes_of_divisible_point p div l a f g t m ord le_rfl pull
    (by simpa only [show 2*m-m = m by omega] using persist)
  have restricted : ∑ i, MvPolynomial.C (v i)*MvPolynomial.pderiv i (initialPolynomial B) = 0 := by
    ext d
    have old := congrArg (MvPolynomial.coeff d) vanish
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_zero] at old ⊢
    by_cases dj : d j = 0
    · apply Eq.trans _ old
      apply Finset.sum_congr rfl
      intro i _
      by_cases ij : i = j
      · simp [ij,v,parallel]
      · simp [row,Finsupp.single_eq_of_ne (Ne.symm ij),dj,v,h]
    · apply Finset.sum_eq_zero
      intro i _
      by_cases ij : i = j
      · simp [ij,inactive]
      · simp [row,Finsupp.single_eq_of_ne (Ne.symm ij),dj]
  obtain ⟨w,_,line⟩ := ternary_gradient_line (initialPolynomial B) m hom ((CharP.cast_eq_zero_iff k p m).mpr div) active
  let axis : Fin 3 → k := Pi.single j (1 : k)
  have killsAxis : ∑ i, MvPolynomial.C (axis i)*MvPolynomial.pderiv i (initialPolynomial B) = 0 := by
    simp [axis,Pi.single_apply,ite_mul,inactive]
  obtain ⟨s,hs⟩ := line k (RingHom.id k) axis (by simpa only [MvPolynomial.map_id] using killsAxis)
  obtain ⟨t',ht⟩ := line k (RingHom.id k) v (by simpa only [MvPolynomial.map_id] using restricted)
  have one : (1 : k) = s*w j := by simpa [axis] using congrFun hs j
  have wn : w j ≠ 0 := fun z => (one_ne_zero : (1 : k) ≠ 0) (by simpa only [z,mul_zero] using one)
  have kill : t' = 0 := (mul_eq_zero.mp ((congrFun ht j).symm.trans parallel)).resolve_right wn
  have bad := congrFun ht l
  simp [v,direction,kill] at bad

/-- Transversality of persistent directions for an ordinary order-p chart. -/
theorem persistent_direction_transverse (j l : Fin 3) (a : Fin 3 → k)
    (f g t : MvPowerSeries (Fin 3) k) (ord : (prepared p f).order = p)
    (plane : transverseTangent p j f)
    (pull : subst (pointVariable l a) (prepared p f) = X l^p*(g+t^p))
    (persist : p ≤ (prepared p g).order) : direction l a j ≠ 0 :=
  divisible_direction_transverse p (dvd_refl _) j l a f g t ord plane pull persist

end Resolution.Inseparable
