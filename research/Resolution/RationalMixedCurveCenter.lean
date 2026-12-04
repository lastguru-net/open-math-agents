import research.Resolution.MixedPointCurvePersistence
import research.Resolution.PointArcCoordinates
import research.Resolution.CurveCenterCriterion

/-! Persistent rational point blowups on a mixed p-cover yield a smooth
formal equimultiple curve, even when preparation changes the cover
coordinate by an arbitrary series at every step. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.PointTransform Resolution.Inseparable
variable {k : Type*} [Field k]
local notation "Series" => MvPowerSeries (Fin 3) k

/-- After rectifying the base parameters, successive arbitrary translations
can be absorbed modulo the p-th power of the ideal of the axis. -/
theorem mixed_origin_curve_order (p : ℕ) [Fact p.Prime] [CharP k p] (M F t : ℕ → Series)
    (lin : ∀ i, subst (chartVariable (other 1) 1) (M i)=X 1^(p-1)*M (i+1))
    (con : ∀ i, subst (chartVariable (other 1) 1) (F i)=X 1^p*(F (i+1)+(t i)^p-M (i+1)*t i)) :
    ∃ b : ℕ → Series, ∀ i, X 1 ∣ b i ∧ HasCurveCenterOrder p 2 (M i) (F i+(b i)^p-M i*b i) := by
  let T := other (1:Fin 3)
  have out : (1:Fin 3) ∉ T := Finset.notMem_erase _ _
  let I : Ideal (Series) := Ideal.span (X '' (insert (2:Fin 3) (({0} : Finset (Fin 3)) : Set (Fin 3))))
  have mem (r : ℕ) (g : Series) : CenterOrderAtLeast T r g ↔ g ∈ I^r := by
    have ids : T=insert 2 {0} := by decide
    rw [ids]
    exact centerOrder_iff_ideal_power {0} 2 (by decide) r g
  let c := substAlgHom (R := k) (chart_hasSubst (k := k) T 1)
  have cv (f : Series) : c f = subst (chartVariable T 1) f := substAlgHom_apply _ _
  have cx : c (X 1)=X 1 := by rw [substAlgHom_X]; simp [chartVariable,out]
  have cM (i) : c (M i)=X 1^(p-1)*M (i+1) := (cv _).trans (lin i)
  have cF (i) : c (F i)=X 1^p*(F (i+1)+(t i)^p-M (i+1)*t i) := (cv _).trans (con i)
  have mh (i) : M i ∈ I^(p-1) := (mem _ _).mp
    (repeated_chart_center T 1 out (p-1) (fun n => M (i+n)) (fun n => lin _))
  obtain ⟨b,tail⟩ := exceptional_translation_tail 1 t
  let delta i := c (b (i+1)-t i)-(b (i+1)-t i)
  have delta_mem (i) : delta i ∈ I := by
    simpa only [pow_one,delta,cv] using (mem 1 _).mp (point_chart_difference T 1 out (b (i+1)-t i))
  let H i := F i+(b i)^p-M i*b i
  let E i := (delta i)^p-M (i+1)*delta i
  have pp := (Fact.out : p.Prime).pos
  let : CharP Series p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have power (x : Series) : x^(p-1)*x=x^p := by
    rw [← pow_succ,Nat.sub_one_add_one pp.ne']
  have high (i) : CenterOrderAtLeast T p (E i) := by
    have prod := Ideal.mul_mem_mul (mh (i+1)) (delta_mem i)
    rw [← pow_succ,Nat.sub_one_add_one pp.ne'] at prod
    exact (mem p _).mpr ((I^p).sub_mem (Ideal.pow_mem_pow (delta_mem i) p) prod)
  have law (i) : c (H i)=X 1^p*(H (i+1)+E i) := by
    have cb : c (b i)=X 1*(b (i+1)-t i+delta i) := by
      conv_lhs => rw [tail i,map_mul,cx]
      exact congrArg (X 1*·) (by dsimp only [delta]; abel)
    change c (F i+(b i)^p-M i*b i)=_
    rw [map_sub,map_add,map_pow,map_mul,cF,cM,cb,mul_pow,add_pow_char,sub_pow_char]
    rw [show X (R := k) (1:Fin 3)^(p-1)*M (i+1)*(X 1*(b (i+1)-t i+delta i))=
        (X 1^(p-1)*X 1)*(M (i+1)*(b (i+1)-t i+delta i)) by ring,power]
    dsimp only [H,E]
    ring
  exact ⟨b,fun i => ⟨⟨_,tail i⟩,mh i,(mem _ _).mp (repeated_chart_center_with_errors T 1 out p H E high (fun n => (cv _).symm.trans (law n)) i)⟩⟩

/-- The parameter transverse to the selected rational line is fixed
by the simultaneous straightening of the point sequence. -/
theorem rational_line_fixes_zero (a : ℕ → k) (n : ℕ) :
    let T := other (1:Fin 3)
    let e := branchEquiv T 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
    e (X 0)=X 0 := by
  let T := other (1:Fin 3)
  let u := tails (fun r => lineDirection (a r)) n
  let e := branchEquiv T 1 (Finset.notMem_erase _ _) u
  have zero : u 0=0 := by
    apply PowerSeries.ext
    intro n
    simp [u,tails,directionTail,lineDirection]
  have fixed : e (X 0)=X 0 := by
    rw [branchEquiv_apply,subst_X (branch_hasSubst _ _ _),branchVariable,if_pos (by decide),zero]
    have hv : HasSubst (fun _ : Unit => X (R := k) (1:Fin 3)) := hasSubst_of_constantCoeff_zero (by simp)
    rw [axisSeries,← substAlgHom_apply (R := k) hv,map_zero,mul_zero,add_zero]
  exact fixed

/-- Over a fixed residue field, every infinite rational line sequence
admits a rectification of the base and a translated cover coordinate
for which the formal curve has the required two coefficient orders. -/
theorem rational_mixed_curve_center (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ → k)
    (M F : ℕ → Series) (step : ∀ n, IsRationalLineSuccessor p (a n) (M n) (F n) (M (n+1)) (F (n+1))) :
    let T := other (1:Fin 3)
    let e i := branchEquiv T 1 (Finset.notMem_erase _ _) (tails (fun n => lineDirection (a n)) i)
    ∃ b : ℕ → Series, ∀ i, X 1 ∣ b i ∧
      HasCurveCenterOrder p 2 (e i (M i)) (e i (F i)+(b i)^p-e i (M i)*b i) := by
  intro T e
  choose t lin con using fun n => rational_line_successor_divisions p (a n) _ _ _ _ (step n)
  have conjugate (i) (v : Series) : subst (chartVariable T 1) (e i v)=
      e (i+1) (subst (pointVariable 1 (lineDirection (a i))) v) := by
    simp only [e,branchEquiv_apply]
    exact branch_chart (1:Fin 3) (fun n => lineDirection (a n)) i v
  have xfix (i) : e i (X 1)=X 1 := by
    rw [branchEquiv_apply,subst_X (branch_hasSubst _ _ _)]
    simp [branchVariable,T,other]
  apply mixed_origin_curve_order p (fun n => e n (M n)) (fun n => e n (F n)) (fun n => e (n+1) (t n))
  · intro i
    rw [conjugate,lin,map_mul,map_pow,xfix]
  · intro i
    rw [conjugate,con,map_mul,map_pow,xfix,map_sub,map_add,map_pow,map_mul]

end Resolution.ArtinSchreier
