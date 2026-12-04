import research.Resolution.SectionChartOrder
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! A formal equation smooth in one variable cuts out a section over the
other variables. This form keeps the same transverse and exceptional coordinates. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries IsLocalRing
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation:max "Base" i:arg => MvPowerSeries {l : σ // l≠i} k

private def splitIndex (i : σ) : Option {l : σ // l≠i} ≃ σ :=
  ((Equiv.optionSubtype i).symm (Equiv.refl _)).1

private def splitVariable (i : σ) : S ≃ₐ[k] PowerSeries (Base i) :=
  (renameEquiv k (splitIndex i).symm).trans (optionEquivLeft _ k)

omit [Fintype σ] in
private theorem split_pure (i : σ) (f : S) (n : ℕ) :
    constantCoeff (PowerSeries.coeff n (splitVariable i f))=coeff (Finsupp.single i n) f := by
  let e := (splitIndex i).symm.toEmbedding
  have none : e i=none := (splitIndex i).symm_apply_eq.mpr rfl
  change constantCoeff (PowerSeries.coeff n (optionEquivLeft _ k (rename e f)))=_
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_coeff_optionEquivLeft,Finsupp.optionElim_zero,
    ← none,← Finsupp.embDomain_single,coeff_embDomain_rename]

omit [Fintype σ] in
private theorem split_X (i : σ) : splitVariable (k := k) i (X i)=PowerSeries.X := by
  change optionEquivLeft _ k (rename (splitIndex i).symm (X i))=_
  rw [rename_X,show (splitIndex i).symm i=none from (splitIndex i).symm_apply_eq.mpr rfl,optionEquivLeft_X_none]

private theorem split_base (i : σ) (a : Base i) :
    splitVariable i (transverseBase i a)=PowerSeries.C a := by
  let u := Function.Embedding.subtype (fun l : σ => l≠i)
  let e := (splitIndex i).symm
  have eq : transverseBase i a=rename u a := by rw [transverseBase_apply,rename_eq_subst]; rfl
  change optionEquivLeft _ k (rename e (transverseBase i a))=_
  rw [eq,rename_rename]
  have idx : e ∘ u=Function.Embedding.some := by
    funext l; exact e.symm.injective (by simp [e,splitIndex,u])
  have aligned : rename ((e : σ → _) ∘ u) a=rename (Function.Embedding.some : _ ↪ _) a := by
    rw [rename_eq_subst,rename_eq_subst]; congr 2
  rw [aligned]
  ext n d
  rw [coeff_coeff_optionEquivLeft,PowerSeries.coeff_C]
  by_cases zero : n=0
  · subst n
    have ed : d.optionElim 0=d.embDomain Function.Embedding.some := by
      ext l; cases l <;> simp [Finsupp.embDomain_some_some]
    rw [ed,coeff_embDomain_rename,if_pos rfl]
  · rw [if_neg zero,map_zero]
    apply coeff_rename_eq_zero
    rintro ⟨v,hv⟩
    have := DFunLike.congr_fun hv none
    rw [← Finsupp.embDomain_eq_mapDomain] at this
    exact zero (by simpa using this.symm)

/-- A nonzero transverse linear term cuts out a graph by Weierstrass
preparation of degree one, over the formal ring of all the other variables. -/
theorem smooth_equation_is_section (i : σ) (H : S) (origin : constantCoeff H=0)
    (smooth : coeff (Finsupp.single i 1) H≠0) :
    ∃ b : Base i, constantCoeff b=0 ∧ Associated H (X i+transverseBase i b) := by
  let B := Base i
  let E := splitVariable (k := k) i
  let G := E H
  let : IsAdicComplete (maximalIdeal B) B := by rw [maximalIdeal_eq_span_range_X]; infer_instance
  have res (n : ℕ) : PowerSeries.coeff n (G.map (residue B))=0 ↔ coeff (Finsupp.single i n) H=0 := by
    rw [PowerSeries.coeff_map,residue_eq_zero_iff,mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero,not_not,show constantCoeff (PowerSeries.coeff n G)=_ from split_pure i H n]
  have atZero := (res 0).mpr (by simpa [coeff_zero_eq_constantCoeff_apply] using origin)
  have atOne := (res 1).not.mpr smooth
  have ord : (G.map (residue B)).order=1 := PowerSeries.order_eq_nat.mpr ⟨atOne,fun n h => by
    obtain rfl : n=0 := by omega
    exact atZero⟩
  have nz : G.map (residue B) ≠ 0 := fun h => atOne (h ▸ map_zero _)
  obtain ⟨W,t,fact⟩ := G.exists_isWeierstrassFactorization nz
  have deg : W.natDegree=1 := by rw [fact.natDegree_eq_toNat_order_map,ord]; rfl
  let b := W.coeff 0
  have eq : G=(PowerSeries.X+PowerSeries.C b)*t := by
    conv_lhs => rw [fact.eq_mul]
    rw [fact.isDistinguishedAt.monic.eq_X_add_C deg,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C]
  have assoc : Associated (X i+transverseBase i b) H := by
    refine ⟨fact.isUnit.unit.map E.symm.toMonoidHom,?_⟩
    apply E.injective
    simp only [map_mul,map_add,Units.coe_map,IsUnit.unit_spec]
    change (splitVariable i (X i)+splitVariable i (transverseBase i b))*E (E.symm t)=G
    rw [E.apply_symm_apply,split_X,split_base,eq]
  have Cb := assoc.map (constantCoeff : S →+* k)
  rw [map_add,constantCoeff_X,zero_add,origin] at Cb
  rw [transverseBase_constant] at Cb
  exact ⟨b,(associated_zero_iff_eq_zero _).mp Cb,assoc.symm⟩

end Resolution.PointTransform
