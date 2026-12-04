import research.Resolution.StrictMixedExceptionalFace
import research.Resolution.ChartSupportingWeight
import research.Resolution.TwoStepExceptionalFace

/-! Two successive point blowups at the unit-index face of a mixed
Artin–Schreier equation, when its linear coefficient is above the face. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp Resolution.Inseparable IsLocalRing
variable {k : Type*} [Field k]

/-- The strict linear-face alternative of the two-step unit-index descent.
Only the linear coefficient is tested for strictness on the intermediate
supporting plane. All constant-term support bounds follow from the
original polygon, and cleanliness is needed on a single original row. -/
theorem mixed_two_step_point_gamma_one (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F M₁ F₁ : MvPowerSeries (Fin 3) k) (D d : ℝ)
    (lin : subst (chartVariable {0,1} 2) M=X 2^(p-1)*M₁) (first : subst (chartVariable {0,1} 2) F=X 2^p*F₁)
    (ord : (p:ℕ∞) ≤ F.order) (ord₁ : (p:ℕ∞) ≤ F₁.order) (orderM₁ : ((p-1:ℕ):ℕ∞) ≤ M₁.order)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ 0 ≤ x 2 ∧ D+d+0 ≤ x 0+x 1+x 2)
    (integral : ∃ l : ℕ, (p:ℝ)*d=l)
    (i j : ℕ) (unitRow : (p:ℝ)*D-i=1) (active : coeff (spaceIndex i j 2) F ≠ 0)
    (clean : ∀ v, p*v 0=i → coeff (p • v) F=0) :
    let E := D+d+0-1
    let E' := D+d+E-1
    let P₀ := projectedRegion (polyhedron p M F) D d 0
    let Q := projectedRegion (polyhedron p M₁ F₁) D d E
    let A := sInf (Prod.fst '' P₀)
    (j:ℝ)-p*d=A → max 1 ⌈sInf (faceOrdinates P₀ A)⌉₊=2 → 1+⌊projectedWidth Q⌋₊=2 →
    (∀ v, coeff v M₁ ≠ 0 → let x := exponentPoint (p-1) v
      2*A*(D-x 0)+E' < x 0+x 1+x 2-1) →
      ∃ g h : MvPowerSeries (Fin 2) (Polynomial k),
        subst exceptionalVariables M₁=X 1^(p-1)*g ∧ subst exceptionalVariables F₁=X 1^p*h ∧
        ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → ¬ P ∣ Polynomial.X →
          let I := Ideal.span {P}
          letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
          let R := Localization.AtPrime I
          let S := AdicCompletion (maximalIdeal R) R
          let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
          let T := fun z : MvPowerSeries (Fin 2) S => φ h-z^p+φ g*z
          let K := fun z => localEquationPolyhedron p (φ g) (T z)
          let polygon := fun z => projectedRegion (K z) D E' 0
          ∀ z, K z ⊆ K 0 →
            IsLeast (Prod.fst '' polygon z) (2*A) ∧
            let Y := faceOrdinates (polygon z) (2*A)
            Y.Nonempty ∧ 0 ≤ sInf Y ∧ sInf Y ≤ 1 ∧ max 1 ⌈sInf Y⌉₊=1 := by
  intro E E' P₀ Q A abscissa g₀ g₁ strict
  have hp := (Fact.out : p.Prime).one_lt
  have pos := (Fact.out : p.Prime).pos
  have pp : (0:ℝ)<p := by exact_mod_cast pos
  have qp : 0 < p-1 := Nat.sub_pos_of_lt hp
  have qq : (0:ℝ)<(p-1:ℕ) := by exact_mod_cast qp
  have front : 0 < (p:ℝ)*D-i := by rw [unitRow]; norm_num
  obtain ⟨g,linear⟩ := exists_exceptional_line_transform (p-1) M₁ orderM₁
  obtain ⟨h,second⟩ := exists_exceptional_line_transform p F₁ ord₁
  let t := i+j+2-p
  let m := i+j+t-p
  let b := planeIndex i m
  obtain ⟨fixed,face,next,a,G,fac,nz,width,row⟩ := two_step_exceptional_face p hp M F M₁ F₁ h D d lin first second ord ord₁ bounds i j unitRow active abscissa g₀ g₁
  change ((m:ℝ)-p*E')/((p:ℝ)*D-i)=2*A at fixed
  have nn : 0 ≤ A := by
    have hit := coefficient_projected_point p pos M F D d 0 i j 2 front active
    have n := (projectedRegion_nonnegative (fun x hx => ⟨(bounds x hx).1,(bounds x hx).2.1⟩) hit).1
    change 0 ≤ ((j:ℝ)-p*d)/((p:ℝ)*D-i) at n
    rwa [unitRow,div_one,abscissa] at n
  obtain ⟨l,il⟩ := integral
  have lj : l ≤ j := by exact_mod_cast (show (l:ℝ) ≤ j by linarith only [nn,abscissa,il])
  let w : Fin 2 → ℕ := ![2*(j-l),1]
  have wone : w 1=1 := rfl
  have wpos : 0 < w 1 := by rw [wone]; decide
  have slope : 2*A*(w 1:ℝ)=w 0 := by
    rw [wone,Nat.cast_one,show w 0=2*(j-l) from rfl]
    rw [Nat.cast_mul,Nat.cast_sub lj]
    push_cast
    linarith only [abscissa,il]
  have normalized : (weight w b:ℝ)=(p:ℝ)*((w 0:ℝ)*D+w 1*E') := by
    rw [chart_weight_real,← slope,wone,Nat.cast_one]
    change 2*A*1*(i:ℝ)+1*(m:ℝ)=(p:ℝ)*(2*A*1*D+1*E')
    have eq := (div_eq_iff front.ne').mp fixed
    linarith only [eq]
  have global := source_support_of_projected_sum D d E (2*A) (by linarith) (fun x hx => (next x hx).2.2) face.2
  have constant (c) (hc : coeff c h ≠ 0) : weight w b ≤ weight w c := by
    obtain ⟨v,hv,eq⟩ := exceptional_chart_weight p pos F₁ h second w (2*A) D E' slope c hc
    let x := exponentPoint p v
    have mem : x ∈ polyhedron p M₁ F₁ := fun _ _ _ _ inc => inc v hv
    have le : 2*A*(D-x 0)+E' ≤ x 0+x 1+x 2-1 := global x mem
    change _ = (p:ℝ)*(w 1:ℝ)*(x 0+x 1+x 2-1-(2*A*(D-x 0)+E')) at eq
    exact_mod_cast (show (weight w b:ℝ) ≤ weight w c by
      rw [normalized]; linarith only [eq,mul_nonneg (mul_nonneg pp.le (Nat.cast_nonneg (w 1))) (sub_nonneg.mpr le)])
  have above (c) (hc : coeff c g ≠ 0) : (p-1)*weight w b < p*weight w c := by
    obtain ⟨v,hv,eq⟩ := exceptional_chart_weight (p-1) qp M₁ g linear w (2*A) D E' slope c hc
    let x := exponentPoint (p-1) v
    have lt : 2*A*(D-x 0)+E' < x 0+x 1+x 2-1 := strict v hv
    change _ = ((p-1:ℕ):ℝ)*(w 1:ℝ)*(x 0+x 1+x 2-1-(2*A*(D-x 0)+E')) at eq
    have gain := mul_pos (mul_pos qq (show (0:ℝ)<w 1 by exact_mod_cast wpos)) (sub_pos.mpr lt)
    have up : ((p-1:ℕ):ℝ)*((w 0:ℝ)*D+w 1*E') < weight w c := by linarith only [gain,eq]
    have cross := mul_lt_mul_of_pos_left up pp
    rw [mul_left_comm,← normalized] at cross
    exact_mod_cast cross
  have valid := third_chart_clean_row p F F₁ first i clean
  have hn : coeff b h ≠ 0 := by change coeff (planeIndex i m) h ≠ 0; rw [fac]; exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) nz
  refine ⟨g,h,linear,second,fun P irr deg off => ?_⟩
  exact strict_mixed_unit_face_gamma_one p g h i m a G fac nz width row
    (fun di dm => exceptional_slice_not_pth_power_of_row p F₁ h second i m valid di dm hn)
    w wpos D E' (2*A) unitRow fixed slope ((div_eq_iff pp.ne').mpr (normalized.trans (mul_comm _ _)))
    above constant P irr deg off

end Resolution.ArtinSchreier
