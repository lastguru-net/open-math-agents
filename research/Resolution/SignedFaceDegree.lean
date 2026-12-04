import research.Resolution.ProjectedVerticalVertex
import research.Resolution.ProjectedFaceSlice
import research.Resolution.MixedSourceWeights

/-! Degree of the entire exceptional polynomial on the minimum-sum face
of the ordinary or signed projection, before translation at the point. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp
variable {k : Type*} [Field k]

/-- A supporting slice has full degree at most pe + (pD-i) beta. The
bound uses the ordinate on the old leftmost vertical line and includes
the powers of the exceptional-line parameter. -/
theorem full_face_degree_le_sum_gap (p : ℕ) (hp : 0 < p) (M f : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f=X 1^p*g)
    (D d e : ℝ) (i m : ℕ) (front : 0 < (p:ℝ)*D-i) (nz : coeff (planeIndex i m) g ≠ 0)
    (axis : ∀ x ∈ polyhedron p M f, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M f, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M f, x 0<D) :
    let P := projectedRegion (polyhedron p M f) D d e
    let A := sInf (Prod.fst '' P)
    let β := sInf (faceOrdinates P A)
    let L := (p:ℝ)*D-i
    let B := (((p+m-i:ℕ):ℝ)-p*(d+e))/L
    IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' P) B →
      B ≤ A+β ∧ ((coeff (planeIndex i m) g).natDegree:ℝ) ≤ p*e+L*(B-A) := by
  intro P A β L B face
  obtain ⟨v,hv,sv,_,av,vertex⟩ := projected_vertical_vertex p M f D d e axis total slice
  have vert : (A,β) ∈ P := by
    change sInf (faceOrdinates P A) ∈ faceOrdinates P A
    rw [vertex.csInf_eq]; exact vertex.1
  have sumUpper : B ≤ A+β := face.2 (Set.mem_image_of_mem (fun u : ℝ × ℝ => u.1+u.2) vert)
  refine ⟨sumUpper,?_⟩
  let H := coeff (planeIndex i m) g
  let t := H.natDegree
  have ht : H.coeff t ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr nz
  have val := (strict_exceptional_slice p f g pull i m).1 t
  change H.coeff t = _ at val
  rw [val] at ht
  split_ifs at ht with fit
  · let j := p+m-i-t
    have point := coefficient_projected_point p hp M f D d e i j t front ht
    have low : BddBelow (Prod.fst '' P) := ⟨0,by
      rintro _ ⟨u,⟨x,hx,small,h₁,_⟩,rfl⟩
      exact (div_nonneg (sub_nonneg.mpr (axis x hx)) (sub_pos.mpr small).le).trans h₁⟩
    have bound := csInf_le low (Set.mem_image_of_mem Prod.fst point)
    change A ≤ ((j:ℝ)-p*d)/L at bound
    have sm : (j:ℝ)+t=((p+m-i:ℕ):ℝ) := by exact_mod_cast (show j+t=p+m-i by dsimp [j]; omega)
    have eq : ((j:ℝ)-p*d)/L+((t:ℝ)-p*e)/L=B := by
      dsimp only [B]; rw [← add_div]; congr 1; linarith only [sm]
    have cap : ((t:ℝ)-p*e)/L ≤ B-A := by linarith only [bound,eq]
    change (t:ℝ) ≤ _
    linarith only [(div_le_iff₀ (show 0<L from front)).mp cap]
  · contradiction

theorem full_face_degree_le_ordinate (p : ℕ) (hp : 0 < p) (M f : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f=X 1^p*g)
    (D d e : ℝ) (i m : ℕ) (front : 0 < (p:ℝ)*D-i) (nz : coeff (planeIndex i m) g ≠ 0)
    (axis : ∀ x ∈ polyhedron p M f, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M f, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M f, x 0<D) :
    let P := projectedRegion (polyhedron p M f) D d e
    let A := sInf (Prod.fst '' P)
    let β := sInf (faceOrdinates P A)
    let L := (p:ℝ)*D-i
    let B := (((p+m-i:ℕ):ℝ)-p*(d+e))/L
    IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' P) B →
      ((coeff (planeIndex i m) g).natDegree:ℝ) ≤ p*e+L*β := by
  intro P A β L B face
  obtain ⟨sum,cap⟩ := full_face_degree_le_sum_gap p hp M f g pull D d e i m front nz axis total slice face
  exact cap.trans (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [sum]) front.le) _)

/-- A pure cover always supplies a supporting slice with the full-degree
estimate, including if the center of projection has height 1/p. -/
theorem pure_supporting_full_degree (p : ℕ) (hp : 0<p) (f : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f=X 1^p*g)
    (ord : (p:ℕ∞) ≤ f.order) (D d e : ℝ)
    (axis : ∀ x ∈ polyhedron p 0 f, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p 0 f, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p 0 f, x 0<D) :
    let P := projectedRegion (polyhedron p 0 f) D d e
    let A := sInf (Prod.fst '' P)
    let β := sInf (faceOrdinates P A)
    let B := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' P)
    ∃ i m : ℕ, let L := (p:ℝ)*D-i
      0 < L ∧ coeff (planeIndex i m) g ≠ 0 ∧
      ((m:ℝ)-p*(D+d+e-1))/L=B-1 ∧
      IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' P) B ∧ 1 ≤ B ∧
      ((coeff (planeIndex i m) g).natDegree:ℝ) ≤ p*e+L*β := by
  intro P A β B
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  obtain ⟨x,hx,lt,src,least,_⟩ := weighted_projected_slope_attained_above p 0 f D (d+e) 1 zero_le_one 1 zero_le_one
    (fun y hy => by linarith only [total y hy]) slice
  rcases src with ⟨v,empty,_⟩ | ⟨v,hv,rfl⟩
  · simp at empty
  let i := v 0
  let m := v.degree-p
  let L := (p:ℝ)*D-i
  have fit : p ≤ v.degree := Nat.cast_le.mp (ord.trans (order_le hv))
  have nz := source_exceptional_coefficient_ne_zero p f g pull v hv fit
  have front : 0<L := sub_pos.mpr (by
    change (v 0:ℝ)/p<D at lt
    linarith only [(div_lt_iff₀ pp).mp lt])
  have deg : v.degree=v 0+v 1+v 2 := by rw [degree_eq_sum,Fin.sum_univ_three]
  have sm : p+m-i=v 1+v 2 := by dsimp [m,i]; omega
  let b := (((p+m-i:ℕ):ℝ)-p*(d+e))/L
  have val : weightedProjectedSlope D (d+e) 1 (exponentPoint p v)=b := by
    change ((v 1:ℝ)/p+1*((v 2:ℝ)/p)-(d+e))/(D-(v 0:ℝ)/p)=_
    dsimp only [b,L,i]; rw [show p+m-v 0=v 1+v 2 from sm,Nat.cast_add]
    field_simp [pp.ne',(sub_pos.mpr lt).ne',(show (p:ℝ)*D-v 0 ≠ 0 from front.ne')]
  let u := (((exponentPoint p v) 1-d)/(D-(exponentPoint p v) 0),((exponentPoint p v) 2-e)/(D-(exponentPoint p v) 0))
  have point : u ∈ P := ⟨_,hx,lt,le_rfl,le_rfl⟩
  have rewriteSlope (y : Fin 3 → ℝ) : weightedProjectedSlope D (d+e) 1 y=(y 1-d)/(D-y 0)+(y 2-e)/(D-y 0) := by
    unfold weightedProjectedSlope; rw [← add_div]; ring
  have face : IsLeast ((fun w : ℝ × ℝ => w.1+w.2) '' P) b := by
    refine ⟨⟨u,point,(rewriteSlope _).symm.trans val⟩,?_⟩
    rintro _ ⟨w,⟨y,hy,small,h₁,h₂⟩,rfl⟩
    have h := least.2 (show weightedProjectedSlope D (d+e) 1 y ∈ _ from ⟨y,hy,small,rfl⟩)
    rw [val,rewriteSlope] at h
    exact h.trans (add_le_add h₁ h₂)
  have beq : B=b := face.csInf_eq
  have one : 1 ≤ b := by
    rw [← val]
    apply (le_div_iff₀ (sub_pos.mpr lt)).mpr
    linarith only [total _ hx]
  refine ⟨i,m,front,nz,?_,beq.symm ▸ face,beq.symm ▸ one,?_⟩
  · rw [beq]
    exact (abscissa_change_for_slice p i m D d e (by omega) front).symm
  · exact full_face_degree_le_ordinate p hp 0 f g pull D d e i m front nz axis total slice face

end Resolution.ArtinSchreier
