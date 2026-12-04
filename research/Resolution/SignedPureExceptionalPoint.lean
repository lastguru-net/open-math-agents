import research.Resolution.SignedThirdChart
import research.Resolution.PureTwoStepExceptionalPoint

/-! The signed-projection alternative of Cossart–Piltant Lemma 6.15(2)
for pure covers, including translations at rational closed points. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable IsLocalRing
variable {k : Type*} [Field k]

/-- If beta is one in the signed projection and gamma remains two at the
third chart, the next two-boundary ordinate is at most one at every
off-axis closed point, and the signed projection contains the point of
ordinate zero there. The source coefficient of third exponent zero and
unit index is deduced from equality. -/
theorem signed_pure_two_step_projections (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F F₁ : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁)
    (ord : (p:ℕ∞) ≤ F.order) (ord₁ : (p:ℕ∞) ≤ F₁.order) (clean : ∀ v, coeff (p • v) F=0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (bounds : ∀ x ∈ polyhedron p 0 F, d ≤ x 1 ∧ D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p 0 F, x 0<D) :
    let E := D+d+1/p-1
    let E' := D+d+E-1
    let P₀ := projectedRegion (polyhedron p 0 F) D d (1/p)
    let Q := projectedRegion (polyhedron p 0 F₁) D d E
    let A := sInf (Prod.fst '' P₀)
    sInf (faceOrdinates P₀ A)=1 → 1+⌊projectedWidth Q⌋₊=2 →
      ∃ g : MvPowerSeries (Fin 2) (Polynomial k), subst exceptionalVariables F₁=X 1^p*g ∧
        ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
          let I := Ideal.span {P}
          letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
          let R := Localization.AtPrime I
          let S := AdicCompletion (maximalIdeal R) R
          let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
          let polygon := fun z : MvPowerSeries (Fin 2) S => localProjectedRegion p D E' (h-z^p)
          IsLeast (Prod.fst '' polygon 0) (2*A-1) ∧
          IsGreatest (⋃ z, lowerBounds (Prod.fst '' polygon z)) (2*A-1) ∧
          ∀ z, let Y := faceOrdinates (polygon z) (2*A-1)
            Y.Nonempty ∧ 0 ≤ sInf Y ∧ sInf Y ≤ 1 ∧ max 1 ⌈sInf Y⌉₊=1 ∧
            (2*A-1,0) ∈ projectedRegion (localCoefficientPolyhedron p (h-z^p)) D E' (1/p) := by
  intro E E' P₀ Q A beta gamma
  have hp := (Fact.out : p.Prime).one_lt
  have pos := (Fact.out : p.Prime).pos
  have pp : 0 < (p:ℝ) := by exact_mod_cast pos
  have linear : subst (chartVariable (k := k) {0,1} (2:Fin 3)) (0 : MvPowerSeries (Fin 3) k)=X 2^(p-1)*0 := by
    rw [← substAlgHom_apply (R := k) (chart_hasSubst {0,1} 2),map_zero,mul_zero]
  obtain ⟨_,_,width,sum,x,hx,depth,height,abscissa,actual⟩ := signed_gamma_two_source p hp 0 F 0 F₁ D d
    linear first integral (fun v h => by simpa using h.prop) bounds slice beta gamma
  rcases actual with ⟨_,empty,_⟩ | ⟨v,active,origin⟩
  · simp at empty
  have zero : v 2=0 := by
    rw [origin] at height; change (v 2:ℝ)/p=0 at height
    exact_mod_cast (div_eq_zero_iff.mp height).resolve_right pp.ne'
  let i := v 0
  let j := v 1
  have idx : spaceIndex i j 0=v := by ext c; fin_cases c <;> first | rfl | exact zero.symm
  have nz : coeff (spaceIndex i j 0) F ≠ 0 := idx ▸ active
  have unitRow : (p:ℝ)*D-i=1 := by
    rw [origin] at depth
    change D-(i:ℝ)/p=1/p at depth
    field_simp [pp.ne'] at depth
    linarith only [depth]
  have front : 0 < (p:ℝ)*D-i := by rw [unitRow]; norm_num
  change (x 1-d)/(D-x 0)=A+1 at abscissa
  have small : 0 < D-x 0 := depth ▸ one_div_pos.mpr pp
  have coord := (div_eq_iff small.ne').mp abscissa
  have aj : (j:ℝ)-p*d=A+1 := by
    rw [depth,origin] at coord
    change (j:ℝ)/p-d=(A+1)*(1/p) at coord
    field_simp [pp.ne'] at coord
    linarith only [coord]
  have large : 1 ≤ A := by
    have bound := (bounds x hx).2
    have cap : 2 ≤ (x 1-d)/(D-x 0) := (le_div_iff₀ small).mpr (by linarith only [bound,depth,height])
    linarith only [cap,abscissa]
  obtain ⟨g,second⟩ := exists_exceptional_line_transform p F₁ ord₁
  let t := i+j-p
  let m := i+j+t-p
  let H := coeff (planeIndex i m) g
  obtain ⟨nonzero,trailing,twice,et,em⟩ := successive_slice_bottom p F F₁ g first second i j nz ord ord₁
  change p+t=i+j at et
  change p+m=i+j+t at em
  change H.natTrailingDegree=t at trailing
  change m=2*t at twice
  have rt : (p:ℝ)+t=i+j := by exact_mod_cast et
  have rm : (p:ℝ)+m=i+j+t := by exact_mod_cast em
  have old : coeff (spaceIndex i j t) F₁ ≠ 0 := (third_chart_support_iff p F F₁ first _ _ _).mpr ⟨0,nz,by omega⟩
  have pE : (p:ℝ)*E=p*D+p*d+1-p := by dsimp [E]; field_simp [pp.ne']
  have ordT : (t:ℝ)-p*E=A-1 := by linarith only [rt,unitRow,aj,pE]
  have fixed : ((m:ℝ)-p*E')/((p:ℝ)*D-i)=2*A-1 := by
    rw [unitRow,div_one]
    dsimp only [E']
    linarith only [rm,unitRow,aj,ordT]
  have numeric : (((p+m-i:ℕ):ℝ)-p*(d+E))/((p:ℝ)*D-i)=2*A := by
    rw [show p+m-i=j+t by omega,Nat.cast_add,unitRow,div_one]
    linarith only [aj,ordT]
  have next := point_chart_transverse_bounds p hp 0 F 0 F₁ d (D+d+1/p) linear first bounds
  have low (u : ℝ × ℝ) (hu : u ∈ Q) := projectedRegion_nonnegative next hu
  let S := fun u : ℝ × ℝ => u.1+u.2
  have lower : 2*A ∈ lowerBounds (S '' Q) := by
    change sInf (S '' Q)=2*A at sum
    rw [← sum]
    intro v hv
    apply csInf_le _ hv
    exact ⟨0,by rintro _ ⟨u,hu,rfl⟩; exact add_nonneg (low u hu).1 (low u hu).2⟩
  have point := coefficient_projected_point p pos 0 F₁ D d E i j t front old
  have least : IsLeast (S '' Q) (2*A) := ⟨⟨_,point,by
    change ((j:ℝ)-p*d)/((p:ℝ)*D-i)+((t:ℝ)-p*E)/((p:ℝ)*D-i)=2*A
    rw [unitRow,div_one,div_one,aj,ordT]; ring⟩,lower⟩
  have total (y) (hy : y ∈ polyhedron p 0 F₁) : D+d+E ≤ y 0+y 1+y 2 := by
    obtain ⟨yd,ye⟩ := next y hy
    by_cases small : y 0<D
    · let u := ((y 1-d)/(D-y 0),(y 2-E)/(D-y 0))
      have mem : u ∈ Q := ⟨y,hy,small,le_rfl,le_rfl⟩
      have h := lower (Set.mem_image_of_mem S mem)
      have le : 1 ≤ (y 1-d)/(D-y 0)+(y 2-E)/(D-y 0) := (show 1 ≤ 2*A by linarith only [large]).trans h
      rw [← add_div] at le
      linarith only [(le_div_iff₀ (sub_pos.mpr small)).mp le]
    · linarith
  obtain ⟨G,fac,gn,size⟩ := face_slice_degree_le_width p pos 0 F₁ g second D d E i m front nonzero next (numeric.symm ▸ least)
  change (G.natDegree:ℝ) ≤ ((p:ℝ)*D-i)*projectedWidth Q at size
  rw [unitRow,width,one_mul] at size
  refine ⟨g,second,pure_unit_index_completed_point_both p F₁ g second D d E (2*A-1) (by linarith only [large]) i m H.natTrailingDegree G unitRow fixed
    total (by simpa using lower) fac gn (by exact_mod_cast size) (fun _ => by omega) (third_chart_pure_clean p F F₁ first clean)⟩

/-- Integer descent with the ordinary projection at the second point. -/
theorem signed_pure_two_step_gamma_one (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F F₁ : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁)
    (ord : (p:ℕ∞) ≤ F.order) (ord₁ : (p:ℕ∞) ≤ F₁.order) (clean : ∀ v, coeff (p • v) F=0)
    (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (bounds : ∀ x ∈ polyhedron p 0 F, d ≤ x 1 ∧ D+d+1/p ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p 0 F, x 0<D) :
    let E := D+d+1/p-1
    let E' := D+d+E-1
    let P₀ := projectedRegion (polyhedron p 0 F) D d (1/p)
    let Q := projectedRegion (polyhedron p 0 F₁) D d E
    let A := sInf (Prod.fst '' P₀)
    sInf (faceOrdinates P₀ A)=1 → 1+⌊projectedWidth Q⌋₊=2 →
      ∃ g : MvPowerSeries (Fin 2) (Polynomial k), subst exceptionalVariables F₁=X 1^p*g ∧
        ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
          let I := Ideal.span {P}
          letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
          let R := Localization.AtPrime I
          let S := AdicCompletion (maximalIdeal R) R
          let h := map (algebraMap R S) (map (algebraMap (Polynomial k) R) g)
          let polygon := fun z : MvPowerSeries (Fin 2) S => localProjectedRegion p D E' (h-z^p)
          IsLeast (Prod.fst '' polygon 0) (2*A-1) ∧
          IsGreatest (⋃ z, lowerBounds (Prod.fst '' polygon z)) (2*A-1) ∧
          ∀ z, let Y := faceOrdinates (polygon z) (2*A-1)
            Y.Nonempty ∧ 0 ≤ sInf Y ∧ sInf Y ≤ 1 ∧ max 1 ⌈sInf Y⌉₊=1 := by
  intro E E' P₀ Q A beta gamma
  obtain ⟨g,second,all⟩ := signed_pure_two_step_projections p F F₁ D d first ord ord₁ clean integral bounds slice beta gamma
  refine ⟨g,second,fun P irr deg off => ?_⟩
  obtain ⟨left,greatest,each⟩ := all P irr deg off
  refine ⟨left,greatest,fun z => ?_⟩
  obtain ⟨ne,low,cap,one,_⟩ := each z
  exact ⟨ne,low,cap,one⟩

end Resolution.ArtinSchreier
