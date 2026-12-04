import research.Resolution.RelativeChartAxes
import research.Resolution.BorderlineCurveAccessibility

/-! Ordinary order detects when a chart switch along a formal section
must be in the overlap. Reduction of the section to its residue changes
the successor by an order-preserving inequality. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable Resolution.ArtinSchreier
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation:max "Base" i:arg => MvPowerSeries {l : σ // l≠i} k

omit [DecidableEq σ] in
theorem transverseBase_constant (i : σ) (a : Base i) : constantCoeff (transverseBase i a)=constantCoeff a := by
  let e := Function.Embedding.subtype (fun l : σ => l≠i)
  have eq : transverseBase i a=rename e a := by
    rw [transverseBase_apply,rename_eq_subst]; rfl
  rw [eq]; exact constantCoeff_rename _ _

/-- After a coordinate translation on the successor, the base chart is
the rational chart at the closed-point value of the section. -/
theorem section_residue_chart_on_axis (i j : σ) (ij : i≠j) (a : Base i) :
    ∃ T : S →ₐ[k] S, (∀ f : S, f.order ≤ (T f).order) ∧ (∀ l, l≠i → T (X l)=X l) ∧
      (∀ (f : S) (m : ℕ), coeff (Finsupp.single i m) (T f)=coeff (Finsupp.single i m) f) ∧
      ∀ f : S, subst (centerVariable {i} j (fun _ => constantCoeff a)) f=T (sectionPull i j a f) := by
  let c := constantCoeff a
  let z (l : σ) : S := if l=i then X i+C c-transverseBase i a else X l
  have zero (l : σ) : constantCoeff (z l)=0 := by by_cases h : l=i <;> simp [z,h,c,transverseBase_constant]
  have hz := hasSubst_of_constantCoeff_zero zero
  let T := substAlgHom (R := k) hz
  have fix (l : σ) (ne : l≠i) : T (X l)=X l := (substAlgHom_X hz l).trans (if_neg ne)
  have bt : T (transverseBase i a)=transverseBase i a := by
    change substAlgHom (R := k) hz (transverseBase i a)=_
    rw [substAlgHom_apply]
    have hb : HasSubst (fun l : {l : σ // l≠i} => (X l.1:S)) := hasSubst_of_constantCoeff_zero (by simp)
    rw [transverseBase_apply,subst_comp_subst_apply hb hz]
    congr 1; funext l; exact (subst_X hz l.1).trans (if_neg l.2)
  refine ⟨T,fun f => ?_,fix,fun f m => ?_,fun f => ?_⟩
  · have one : 1 ≤ ⨅ s, (z s).order := le_iInf fun s => one_le_order_iff_constCoeff_eq_zero.mpr (zero s)
    change f.order ≤ (substAlgHom (R := k) hz f).order
    rw [substAlgHom_apply]
    exact (le_mul_of_one_le_left' one).trans (le_order_subst hz f)
  · let r (l : σ) : k := if l=i then 1 else 0
    have ax (g : S) : coeff (Finsupp.single i m) (rescale r g)=coeff (Finsupp.single i m) g := by
      simp [coeff_rescale,Finsupp.prod_single_index,r]
    have hb : HasSubst (fun l : {l : σ // l≠i} => (X l.1:S)) := hasSubst_of_constantCoeff_zero (by simp)
    have baseAxis : rescale r (transverseBase i a)=C c := by
      rw [rescale_eq_subst,transverseBase_apply,subst_comp_subst_apply hb (HasSubst.smul_X r)]
      have off : (fun l : {l : σ // l≠i} => subst (r • (X : σ → S)) (X l.1:S))=0 := by
        funext l; rw [subst_X (HasSubst.smul_X r)]; simp [r,l.2]
      simp [off,subst_zero_eq_C_constantCoeff,c]
    have same : rescale r (T f)=rescale r f := by
      rw [show T f=subst z f from substAlgHom_apply hz f]
      simp only [rescale_eq_subst,subst_comp_subst_apply hz (HasSubst.smul_X r)]
      congr 1; funext l
      rw [← rescale_eq_subst]
      by_cases eq : l=i
      · subst l
        rw [show z i=X i+C c-transverseBase i a from if_pos rfl,map_sub,map_add,baseAxis,
          show rescale r (C c:S)=C c by rw [rescale_eq_subst,subst_C],add_sub_cancel_right,
          rescale_eq_subst,subst_X (HasSubst.smul_X r)]
      · rw [show z l=X l from if_neg eq,rescale_eq_subst,subst_X (HasSubst.smul_X r)]
    rw [← ax (T f),same,ax]
  · change subst _ f=substAlgHom (R := k) hz (sectionPull i j a f)
    rw [substAlgHom_apply,sectionPull_apply,subst_comp_subst_apply (sectionChart_hasSubst i j a) hz]
    congr 1; funext l
    by_cases h : l=i
    · subst l; rw [sectionChart_apply,if_pos rfl]
      rw [← substAlgHom_apply (R := k) hz]
      change _=T (X j*(X i+transverseBase i a))
      rw [map_mul,map_add,fix _ ij.symm,bt,show T (X i)=X i+C c-transverseBase i a from (substAlgHom_X hz i).trans (if_pos rfl)]
      simp [centerVariable,c,mul_comm]
    · rw [sectionChart_apply,if_neg h,subst_X hz]
      simp [centerVariable,h,z]

theorem section_residue_chart (i j : σ) (ij : i≠j) (a : Base i) :
    ∃ T : S →ₐ[k] S, (∀ f : S, f.order ≤ (T f).order) ∧ (∀ l, l≠i → T (X l)=X l) ∧
      ∀ f : S, subst (centerVariable {i} j (fun _ => constantCoeff a)) f=T (sectionPull i j a f) := by
  obtain ⟨T,ord,fixed,_,chart⟩ := section_residue_chart_on_axis i j ij a
  exact ⟨T,ord,fixed,chart⟩

/-- At every persistent section the successor retains a nonzero pure
transverse term of the original degree, independently of the section. -/
theorem section_transform_transverse_coefficient (i j : σ) (ij : i≠j) (a : Base i)
    (m : ℕ) (f g : S) (ord : f.order=m) (div : sectionPull i j a f=X j^m*g)
    (same : g.order=m) : coeff (Finsupp.single i m) g≠0 := by
  obtain ⟨T,incr,fixed,axis,chart⟩ := section_residue_chart_on_axis i j ij a
  have eq := chart f
  rw [div,map_mul,map_pow,fixed _ ij.symm] at eq
  have exactOrder := le_antisymm ((curve_division_bounds i j ij _ m _ _ eq).2 ord) (same ▸ incr g)
  rw [← axis]
  exact curve_transform_transverse_coefficient i j ij _ m f (T g) ord eq exactOrder

theorem section_division_bounds (i j : σ) (ij : i≠j) (a : Base i) (m : ℕ) (f g : S)
    (div : sectionPull i j a f=X j^m*g) : (m:ℕ∞) ≤ f.order ∧ (f.order=m → g.order ≤ m) := by
  obtain ⟨T,ord,fix,eq⟩ := section_residue_chart i j ij a
  have pull := eq f
  rw [div,map_mul,map_pow,fix _ ij.symm] at pull
  obtain ⟨lo,hi⟩ := curve_division_bounds i j ij _ m f (T g) pull
  exact ⟨lo,fun h => (ord g).trans (hi h)⟩

omit [DecidableEq σ] in
private theorem higher_than_initial (g : S) (m : ℕ) (ord : g.order=m) :
    ((m+1:ℕ):ℕ∞) ≤ (g-(initialPolynomial g:S)).order := by
  apply nat_le_order
  intro d small
  rw [map_sub,MvPolynomial.coeff_coe,coeff_initialPolynomial,ord,ENat.toNat_natCast]
  by_cases eq : d.degree=m
  · simp [eq]
  · have low : (d.degree:ℕ∞)<g.order := by rw [ord]; exact_mod_cast (show d.degree < m by omega)
    simp [eq,coeff_of_lt_order low]

theorem section_switch_unit (i j : σ) (ij : i≠j) (a : Base i) (b : Base j) (m : ℕ) (pos : 0 < m)
    (f g h : S) (ord : f.order=m) (first : sectionPull i j a f=X j^m*g)
    (mid : g.order=m) (second : sectionPull j i b g=X i^m*h) (last : h.order=m) : IsUnit b := by
  obtain ⟨T,incr,fixed,firstEq⟩ := section_residue_chart i j ij a
  have old := firstEq f
  rw [first,map_mul,map_pow,fixed _ ij.symm] at old
  have unchanged := le_antisymm ((curve_division_bounds i j ij _ m _ _ old).2 ord) (mid ▸ incr g)
  have pure := curve_transform_transverse_coefficient i j ij _ m f (T g) ord old unchanged
  obtain ⟨U,incr',fixed',secondEq⟩ := section_residue_chart j i ij.symm b
  have next := secondEq g
  rw [second,map_mul,map_pow,fixed' _ ij] at next
  have endOrd := le_antisymm ((curve_division_bounds j i ij.symm _ m _ _ next).2 mid) (last ▸ incr' h)
  obtain ⟨c,_,tan⟩ := curve_tangent_of_persistence j i ij.symm _ m g (U h) mid next endOrd
  apply isUnit_iff_constantCoeff.mpr
  apply isUnit_iff_ne_zero.mpr
  intro bz
  simp only [bz,neg_zero,map_zero,zero_mul,add_zero] at tan
  have high := (higher_than_initial g m mid).trans (incr _)
  rw [tan,MvPolynomial.coe_mul,MvPolynomial.coe_C,MvPolynomial.coe_pow,MvPolynomial.coe_X,
    map_sub,map_mul,map_pow,fixed _ ij.symm,show T (C c)=C c from T.commutes c] at high
  let d := Finsupp.single i m
  have lt : (d.degree:ℕ∞) < ((m+1:ℕ):ℕ∞) := by
    rw [show d.degree=m from Finsupp.degree_single ..]; exact_mod_cast Nat.lt_succ_self m
  have small := coeff_of_lt_order (lt.trans_le high)
  have diff : Finsupp.single j m≠d := by
    intro same; have := DFunLike.congr_fun same i
    exact pos.ne (by simpa [d,Finsupp.single_eq_of_ne ij] using this)
  apply pure
  simpa only [map_sub,coeff_C_mul,coeff_X_pow,if_neg diff,if_neg (Ne.symm diff),mul_zero,sub_zero,d] using small

end Resolution.PointTransform
