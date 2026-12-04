import research.Resolution.RationalLineSuccessor

/-! A formal arc on a p-cover through every point in a rational sequence
of actual divided and translated charts. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.PointTransform Resolution.Inseparable
variable {k : Type*} [Field k]

/-- Images of the three base parameters on the arc after n blowups. -/
def lineArcVariables (a : ℕ → k) (n : ℕ) : Fin 3 → PowerSeries k :=
  ![0,PowerSeries.X,PowerSeries.X*directionTail a n]

private theorem lineArc_hasSubst (a : ℕ → k) (n : ℕ) : HasSubst (lineArcVariables a n) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp [lineArcVariables,PowerSeries.X_apply]

/-- The parameter of the arc is the exceptional variable in every chart. -/
def lineArcMap (a : ℕ → k) (n : ℕ) : MvPowerSeries (Fin 3) k →ₐ[k] PowerSeries k :=
  substAlgHom (R := k) (lineArc_hasSubst a n)

theorem lineArcMap_X (a : ℕ → k) (n : ℕ) (i : Fin 3) : lineArcMap a n (X i)=lineArcVariables a n i :=
  substAlgHom_X _ _

theorem lineArcMap_surjective (a : ℕ → k) (n : ℕ) : Function.Surjective (lineArcMap a n) := by
  intro f
  refine ⟨axisSeries 1 f,?_⟩
  have axis : HasSubst (fun _ : Unit => X (R := k) (1:Fin 3)) := hasSubst_of_constantCoeff_zero (by simp)
  rw [lineArcMap,substAlgHom_apply,axisSeries,subst_comp_subst_apply axis (lineArc_hasSubst _ _)]
  have eq : (fun (_ : Unit) => subst (R := k) (lineArcVariables a n) (X 1))=(X : Unit → PowerSeries k) := by
    funext j; cases j; rw [subst_X (lineArc_hasSubst _ _)]; rfl
  rw [eq,subst_self]; rfl

/-- The arc maps of consecutive charts agree after the actual rational
point substitution, on every base series. -/
theorem lineArcMap_chart (a : ℕ → k) (n : ℕ) (f : MvPowerSeries (Fin 3) k) :
    lineArcMap a (n+1) (subst (pointVariable 1 (lineDirection (a n))) f)=lineArcMap a n f := by
  let h := lineArc_hasSubst a (n+1)
  simp only [lineArcMap,substAlgHom_apply,subst_comp_subst_apply (point_hasSubst _ _) h]
  congr 1
  funext i
  fin_cases i
  · change subst (lineArcVariables a (n+1)) ((X 0+C (0:k))*X 1)=0
    rw [map_zero,add_zero,subst_mul h,subst_X h,subst_X h]; exact zero_mul _
  · change subst (lineArcVariables a (n+1)) (X 1)=PowerSeries.X
    rw [subst_X h]; rfl
  · change subst (lineArcVariables a (n+1)) ((X 2+C (a n))*X 1)=PowerSeries.X*directionTail a n
    rw [subst_mul h,subst_add h,subst_X h,subst_X h,subst_C,directionTail_step a n]
    change (PowerSeries.X*directionTail a (n+1)+PowerSeries.C (a n))*PowerSeries.X=_
    ring

private def coverArcCoeff (t : ℕ → PowerSeries k) : ℕ → ℕ → k
  | 0,_ => 0
  | m+1,n => coverArcCoeff t m (n+1)-PowerSeries.coeff m (t n)

private def coverArcSeries (t : ℕ → PowerSeries k) (n : ℕ) : PowerSeries k :=
  PowerSeries.mk fun m => coverArcCoeff t m n

private theorem coverArc_step (t : ℕ → PowerSeries k) (n : ℕ) :
    coverArcSeries t n=PowerSeries.X*(coverArcSeries t (n+1)-t n) := by
  apply PowerSeries.ext
  intro m
  cases m with
  | zero => simp [coverArcSeries,coverArcCoeff]
  | succ m => simp only [PowerSeries.coeff_succ_X_mul,map_sub,coverArcSeries,PowerSeries.coeff_mk,coverArcCoeff]

private theorem zero_of_divided_sequence (p : ℕ) (hp : 0<p) (G : ℕ → PowerSeries k)
    (step : ∀ i, G i=PowerSeries.X^p*G (i+1)) (i : ℕ) : G i=0 := by
  have div (n j : ℕ) : PowerSeries.X^(p*n) ∣ G j := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      rw [step j,Nat.mul_succ,pow_add,mul_comm (PowerSeries.X^(p*n))]
      exact mul_dvd_mul_left _ (ih (j+1))
  apply PowerSeries.ext
  intro m
  rw [map_zero]
  apply PowerSeries.X_pow_dvd_iff.mp (div (m+1) i)
  exact Nat.lt_of_succ_le ((Nat.le_mul_of_pos_left _ hp))

/-- The successive cover ordinates are determined by the translated
equations. They satisfy the cover equation over k⟦T⟧ at every step. -/
theorem rational_point_cover_roots (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ → k)
    (M F : ℕ → MvPowerSeries (Fin 3) k) (step : ∀ i, IsRationalLineSuccessor p (a i) (M i) (F i) (M (i+1)) (F (i+1))) :
    ∃ (y : ℕ → PowerSeries k) (t : ℕ → MvPowerSeries (Fin 3) k), ∀ i,
      y i=PowerSeries.X*(y (i+1)-lineArcMap a (i+1) (t i)) ∧
      (y i)^p-lineArcMap a i (M i)*y i+lineArcMap a i (F i)=0 ∧
      subst (pointVariable 1 (lineDirection (a i))) (M i)=X 1^(p-1)*M (i+1) ∧
      subst (pointVariable 1 (lineDirection (a i))) (F i)=X 1^p*(F (i+1)+(t i)^p-M (i+1)*t i) := by
  have h (i) := rational_line_successor_divisions p (a i) (M i) (F i) (M (i+1)) (F (i+1)) (step i)
  choose t lin con using h
  let T i := lineArcMap a (i+1) (t i)
  let y := coverArcSeries T
  let m i := lineArcMap a i (M i)
  let f i := lineArcMap a i (F i)
  let G i := (y i)^p-m i*y i+f i
  let x : PowerSeries k := PowerSeries.X
  let : CharP (PowerSeries k) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have drop (i) : G i=x^p*G (i+1) := by
    have oldM : m i=x^(p-1)*m (i+1) := by
      change lineArcMap a i (M i)=_
      rw [← lineArcMap_chart a i (M i),lin i,map_mul,map_pow,lineArcMap_X]; rfl
    have oldF : f i=x^p*(f (i+1)+(T i)^p-m (i+1)*T i) := by
      change lineArcMap a i (F i)=_
      rw [← lineArcMap_chart a i (F i),con i,map_mul,map_pow,lineArcMap_X,map_sub,map_add,map_pow,map_mul]; rfl
    change (y i)^p-m i*y i+f i=_
    rw [show y i=x*(y (i+1)-T i) from coverArc_step T i,oldM,oldF,mul_pow,sub_pow_char]
    have power : x^(p-1)*x=x^p := by rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]
    rw [show x^(p-1)*m (i+1)*(x*(y (i+1)-T i))=(x^(p-1)*x)*(m (i+1)*(y (i+1)-T i)) by ring,power]
    dsimp only [G]; ring
  exact ⟨y,t,fun i => ⟨coverArc_step T i,zero_of_divided_sequence p (Fact.out : p.Prime).pos G drop i,lin i,con i⟩⟩

end Resolution.ArtinSchreier
