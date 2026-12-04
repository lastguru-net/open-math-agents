import research.Resolution.TranslatedExceptionalOrder
import research.Resolution.ProjectedWidthDescent

/-! The nonmonomial degree of a lowest-face coefficient is controlled by the
width of the original projected polygon, as in the proof of Proposition 6.8. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
variable {k : Type*} [Field k]

/-- Coordinates in the projected polygon for a monomial of the constant
term. The transverse coordinates use denominator pD−i. -/
theorem coefficient_projected_point (p : ℕ) (hp : 0 < p) (M f : MvPowerSeries (Fin 3) k)
    (D d e : ℝ) (i j t : ℕ) (front : 0 < (p:ℝ)*D-i) (active : coeff (spaceIndex i j t) f ≠ 0) :
    (((j:ℝ)-p*d)/((p:ℝ)*D-i),((t:ℝ)-p*e)/((p:ℝ)*D-i)) ∈ projectedRegion (polyhedron p M f) D d e := by
  let x := exponentPoint p (spaceIndex i j t)
  have inside : x ∈ polyhedron p M f := fun _ _ _ _ hF => hF _ active
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp
  have small : (i:ℝ)/p < D := (div_lt_iff₀ pos).mpr (by linarith)
  have eq (w z : ℝ) : (w/p-z)/(D-i/p) = (w-p*z)/(p*D-i) := by
    field_simp [pos.ne',(sub_pos.mpr small).ne',front.ne']
  exact ⟨x,inside,small,(eq j d).le,(eq t e).le⟩

/-- Any polynomial slice attaining the minimum projected sum splits as a
boundary power times G, with deg(G) ≤ (pD−i) C. This is the input-degree
estimate for bounding the order at translated closed points. -/
theorem face_slice_degree_le_width (p : ℕ) (hp : 0 < p) (M f : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f = X 1^p*g)
    (D d e : ℝ) (i m : ℕ) (front : 0 < (p:ℝ)*D-i) (nz : coeff (planeIndex i m) g ≠ 0)
    (bounds : ∀ x ∈ polyhedron p M f, d ≤ x 1 ∧ e ≤ x 2) :
    let P := projectedRegion (polyhedron p M f) D d e
    let B := ((p+m-i : ℕ) - (p:ℝ)*(d+e))/((p:ℝ)*D-i)
    IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' P) B →
      ∃ G : Polynomial k, coeff (planeIndex i m) g = Polynomial.X^(coeff (planeIndex i m) g).natTrailingDegree*G ∧
        G ≠ 0 ∧ (G.natDegree : ℝ) ≤ ((p:ℝ)*D-i)*projectedWidth P := by
  intro P B face
  let H := coeff (planeIndex i m) g
  let a := H.natTrailingDegree
  let b := H.natDegree
  have div : Polynomial.X^a ∣ H := Polynomial.X_pow_dvd_iff.mpr fun n hn => by
    by_contra ne
    exact hn.not_ge (Polynomial.natTrailingDegree_le_of_ne_zero ne)
  obtain ⟨G,fac⟩ := div
  have gn : G ≠ 0 := fun zero => nz (fac.trans (by simp [zero]))
  have deg : b = a+G.natDegree := by
    change H.natDegree = _
    rw [fac,Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) gn,Polynomial.natDegree_X_pow]
  have low (z : ℝ × ℝ) (hz : z ∈ P) : 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    obtain ⟨x,hx,lt,h1,h2⟩ := hz
    exact ⟨(div_nonneg (sub_nonneg.mpr (bounds x hx).1) (sub_nonneg.mpr lt.le)).trans h1,
      (div_nonneg (sub_nonneg.mpr (bounds x hx).2) (sub_nonneg.mpr lt.le)).trans h2⟩
  have bp : BddBelow (Prod.fst '' P) := ⟨0,by rintro _ ⟨v,hv,rfl⟩; exact (low _ hv).1⟩
  have cp : BddBelow (Prod.snd '' P) := ⟨0,by rintro _ ⟨v,hv,rfl⟩; exact (low _ hv).2⟩
  let L := (p:ℝ)*D-i
  let u (t : ℕ) : ℝ × ℝ := (((p+m-i-t : ℕ):ℝ)-p*d, (t:ℝ)-p*e)
  have endpoint (t) (ht : H.coeff t ≠ 0) :
      ((u t).1/L,(u t).2/L) ∈ P ∧ (u t).1/L+(u t).2/L=B := by
    have h := (strict_exceptional_slice p f g pull i m).1 t
    change H.coeff t = _ at h
    rw [h] at ht
    split_ifs at ht with keep
    · have natEq : (p+m-i-t)+t=p+m-i := by omega
      have re : ((p+m-i-t : ℕ):ℝ) + t = ((p+m-i : ℕ):ℝ) := by exact_mod_cast natEq
      refine ⟨coefficient_projected_point p hp M f D d e _ _ _ front ht,?_⟩
      change (((p+m-i-t : ℕ):ℝ)-p*d)/L+((t:ℝ)-p*e)/L = (((p+m-i : ℕ):ℝ)-p*(d+e))/L
      rw [← add_div]
      congr 1
      linarith
    · contradiction
  have ha := endpoint a (Polynomial.coeff_natTrailingDegree_ne_zero.mpr nz)
  have hb := endpoint b (by rw [show H.coeff b=H.leadingCoeff from Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr nz)
  have xlow := csInf_le bp (show (u b).1/L ∈ Prod.fst '' P from ⟨_,hb.1,rfl⟩)
  have ylow := csInf_le cp (show (u a).2/L ∈ Prod.snd '' P from ⟨_,ha.1,rfl⟩)
  have width : (u b).2/L-(u a).2/L ≤ projectedWidth P := by
    unfold projectedWidth
    rw [face.csInf_eq]
    linarith [hb.2]
  rw [← sub_div] at width
  have cast : (b:ℝ) = a+(G.natDegree:ℝ) := by exact_mod_cast deg
  have w := (div_le_iff₀ front).mp width
  change ((b:ℝ)-p*e)-((a:ℝ)-p*e) ≤ projectedWidth P*L at w
  refine ⟨G,fac,gn,?_⟩
  change _ ≤ L*projectedWidth P
  rw [mul_comm L]
  linarith

/-- For a pure equation there is always a nonzero polynomial slice on the
lowest face when the projected region is nonempty. Its degree after removing
the boundary factor is controlled by the original width. -/
theorem exists_lowest_face_slice (p : ℕ) (hp : 0 < p) (f : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f = X 1^p*g)
    (D d e : ℝ) (bounds : ∀ x ∈ polyhedron p 0 f, d ≤ x 1 ∧ e ≤ x 2)
    (slice : ∃ x ∈ polyhedron p 0 f, x 0 < D) (ord : (p : ℕ∞) ≤ f.order) :
    let Q := projectedRegion (polyhedron p 0 f) D d e
    ∃ i m a : ℕ, ∃ G : Polynomial k, let L := (p:ℝ)*D-i
      0 < L ∧ coeff (planeIndex i m) g = Polynomial.X^a*G ∧ G ≠ 0 ∧
      IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' Q) ((((p+m-i : ℕ):ℝ)-p*(d+e))/L) ∧
      (G.natDegree : ℝ) ≤ L*projectedWidth Q := by
  intro Q
  obtain ⟨x,hx,lt,active,least,_⟩ := projected_slope_attained p 0 f D (d+e)
    (fun x hx => add_le_add (bounds x hx).1 (bounds x hx).2) slice
  rcases active with ⟨_,bad,_⟩ | ⟨v,hv,rfl⟩
  · simp at bad
  let i := v 0
  let j := v 1
  let t := v 2
  let n := i+j+t
  let m := n-p
  have de : v.degree=n := by rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]
  have enough : p ≤ n := Nat.cast_le.mp ((ord.trans (order_le hv)).trans_eq (congrArg Nat.cast de))
  have restore : p+m=n := by dsimp [m]; omega
  have same : spaceIndex i j t = v := by ext h; fin_cases h <;> rfl
  have nz : coeff (planeIndex i m) g ≠ 0 := by
    intro zero
    have h := (strict_exceptional_slice p f g pull i m).1 t
    have h1 : i+t ≤ p+m := by rw [restore]; dsimp [n]; omega
    have h2 : p+m-i-t=j := by rw [restore]; dsimp [n]; omega
    rw [zero,Polynomial.coeff_zero,if_pos h1,h2,same] at h
    exact hv h.symm
  let L := (p:ℝ)*D-i
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  change (i:ℝ)/p < D at lt
  have front : 0 < L := by have h := (div_lt_iff₀ pp).mp lt; dsimp [L]; linarith
  let B := (((p+m-i : ℕ):ℝ)-p*(d+e))/L
  have nt : (p+m-i : ℕ) = j+t := by rw [restore]; dsimp [n]; omega
  have tilt : projectedSlope D (d+e) (exponentPoint p v) = B := by
    change ((j:ℝ)/p+t/p-(d+e))/(D-i/p) = (((p+m-i : ℕ):ℝ)-p*(d+e))/((p:ℝ)*D-i)
    rw [nt,Nat.cast_add]
    field_simp [pp.ne',(sub_pos.mpr lt).ne',front.ne']
  have sm (z : Fin 3 → ℝ) : (z 1-d)/(D-z 0)+(z 2-e)/(D-z 0) = projectedSlope D (d+e) z := by
    unfold projectedSlope
    rw [← add_div]; ring
  let x := exponentPoint p v
  let u := ((x 1-d)/(D-x 0),(x 2-e)/(D-x 0))
  have um : u ∈ Q := ⟨x,hx,lt,le_rfl,le_rfl⟩
  have face : IsLeast ((fun w : ℝ × ℝ => w.1+w.2) '' Q) B := by
    refine ⟨⟨u,um,(sm x).trans tilt⟩,?_⟩
    rintro _ ⟨w,⟨y,hy,ly,h1,h2⟩,rfl⟩
    rw [← tilt]
    have le := least.2 (show projectedSlope D (d+e) y ∈ _ from ⟨y,hy,ly,rfl⟩)
    exact le.trans ((sm y).symm.le.trans (add_le_add h1 h2))
  obtain ⟨G,fac,gn,bound⟩ := face_slice_degree_le_width p hp 0 f g pull D d e i m front nz bounds face
  exact ⟨i,m,_,G,front,fac,gn,face,bound⟩

end Resolution.ArtinSchreier
