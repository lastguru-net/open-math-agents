import research.Resolution.ConsecutiveThirdCharts
import research.Resolution.SuccessiveFaceCoefficients
import research.Resolution.ProjectedFaceSlice

/-! A term with third exponent two on the original vertical face supplies
an explicit supporting coefficient after two point blowups. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k]

/-- The unit-index case of the coefficient computation in Cossart–Piltant,
Lemma 6.15. It applies to the constant coefficient of a mixed equation as
well as to a pure equation. The geometry and the new residual polynomial
are deduced from the original term and the two strict transform formulas. -/
theorem two_step_exceptional_face (p : ℕ) (hp : 1 < p) (M F M₁ F₁ : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (D d : ℝ)
    (lin : subst (chartVariable {0,1} 2) M=X 2^(p-1)*M₁)
    (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁) (second : subst exceptionalVariables F₁=X 1^p*g)
    (ord : (p:ℕ∞) ≤ F.order) (ord₁ : (p:ℕ∞) ≤ F₁.order)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ 0 ≤ x 2 ∧ D+d+0 ≤ x 0+x 1+x 2)
    (i j : ℕ) (unitRow : (p:ℝ)*D-i=1) (active : coeff (spaceIndex i j 2) F ≠ 0) :
    let E := D+d+0-1
    let P := projectedRegion (polyhedron p M F) D d 0
    let Q := projectedRegion (polyhedron p M₁ F₁) D d E
    let A := sInf (Prod.fst '' P)
    let t := i+j+2-p
    let m := i+j+t-p
    (j:ℝ)-p*d=A → max 1 ⌈sInf (faceOrdinates P A)⌉₊=2 → 1+⌊projectedWidth Q⌋₊=2 →
      ((m:ℝ)-p*(D+d+E-1))/((p:ℝ)*D-i)=2*A ∧
      IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' Q) (2*A+1) ∧
      (∀ x ∈ polyhedron p M₁ F₁, d ≤ x 1 ∧ E ≤ x 2 ∧ D+d+E ≤ x 0+x 1+x 2) ∧
      ∃ (a : ℕ) (G : Polynomial k), coeff (planeIndex i m) g=Polynomial.X^a*G ∧ G ≠ 0 ∧
        G.natDegree ≤ 1 ∧ m+2=2*(a+G.natDegree) := by
  intro E P Q A t m abscissa g₀ g₁
  have pos : 0 < p := by omega
  have front : 0 < (p:ℝ)*D-i := by rw [unitRow]; norm_num
  have axis (x) (hx : x ∈ polyhedron p M F) := And.intro (bounds x hx).1 (bounds x hx).2.1
  have low : 0 ∈ lowerBounds (Prod.fst '' P) := by
    rintro _ ⟨u,hu,rfl⟩
    exact (projectedRegion_nonnegative axis hu).1
  have smallest (b u : ℕ) (nz : coeff (spaceIndex i b u) F ≠ 0) : j ≤ b := by
    have point := coefficient_projected_point p pos M F D d 0 i b u front nz
    have le := csInf_le ⟨0,low⟩ (Set.mem_image_of_mem Prod.fst point)
    change A ≤ ((b:ℝ)-p*d)/((p:ℝ)*D-i) at le
    rw [unitRow,div_one,← abscissa] at le
    exact_mod_cast (show (j:ℝ) ≤ b by linarith only [le])
  obtain ⟨x,hx,lt,_,_⟩ := coefficient_projected_point p pos M F D d 0 i j 2 front active
  obtain ⟨_,_,width,total,_,next,sl₁⟩ := third_chart_gamma_two_geometry p hp M F M₁ F₁ D d 0 lin first bounds ⟨x,hx,lt⟩ g₀ g₁
  have axis₁ (v) (hv : v ∈ polyhedron p M₁ F₁) := And.intro (next v hv).1 (next v hv).2.1
  obtain ⟨w,hw,least⟩ := projected_sum_witness p M₁ F₁ D d E axis₁ sl₁
  have support : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' Q) (w.1+w.2) :=
    ⟨⟨w,hw,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact least u hu⟩
  have minSum : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' Q) (2*A+1) := by
    rwa [← total,support.csInf_eq]
  obtain ⟨hz,hdeg,row,et,em⟩ := successive_slice_top p F F₁ g first second i j active smallest ord ord₁
  change p+t=i+j+2 at et
  change p+m=i+j+t at em
  have rt : (p:ℝ)+t=i+j+2 := by exact_mod_cast et
  have rm : (p:ℝ)+m=i+j+t := by exact_mod_cast em
  have frontSum : (((p+m-i:ℕ):ℝ)-(p:ℝ)*(d+E))/((p:ℝ)*D-i)=2*A+1 := by
    rw [show p+m-i=j+t by omega,Nat.cast_add,unitRow,div_one]
    dsimp [E]
    linarith only [unitRow,rt,abscissa]
  have fixed : ((m:ℝ)-p*(D+d+E-1))/((p:ℝ)*D-i)=2*A := by
    rw [unitRow,div_one]
    dsimp [E]
    linarith only [unitRow,rt,rm,abscissa]
  obtain ⟨G,fac,nz,size⟩ := face_slice_degree_le_width p pos M₁ F₁ g second D d E i m front hz axis₁ (frontSum.symm ▸ minSum)
  change (G.natDegree:ℝ) ≤ ((p:ℝ)*D-i)*projectedWidth Q at size
  rw [unitRow,width,one_mul] at size
  let a := (coeff (planeIndex i m) g).natTrailingDegree
  have top : (coeff (planeIndex i m) g).natDegree=a+G.natDegree := by
    conv_lhs => rw [fac,Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) nz,Polynomial.natDegree_X_pow]
  change (coeff (planeIndex i m) g).natDegree=t at hdeg
  change m+2=2*t at row
  exact ⟨fixed,minSum,next,a,G,fac,nz,by exact_mod_cast size,by omega⟩

end Resolution.ArtinSchreier
