import research.Resolution.RelativeCurveTermination
import Mathlib.RingTheory.MvPowerSeries.Rename

/-! Reduction of a formal chart along the common axis of its two
transverse coordinates. On the exceptional divisor it retains exactly
the formal functions of the remaining coordinates. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
abbrev AxisScalars (i j : σ) (k : Type*) [CommRing k] :=
  MvPowerSeries {l : σ // l≠i ∧ l≠j} k

def axisEmbedding (i j : σ) := Function.Embedding.subtype (fun l : σ => l≠i ∧ l≠j)
def axisInclude (i j : σ) : AxisScalars i j k →ₐ[k] S := rename (axisEmbedding i j)
def axisRestrict (i j : σ) : S →ₐ[k] AxisScalars i j k := killCompl (axisEmbedding i j)

theorem sectionChart_apply (i j l : σ) (a : MvPowerSeries {s : σ // s≠i} k) :
    sectionChart i j a l=if l=i then X j*(X i+transverseBase i a) else X l := rfl

theorem sectionChart_hasSubst (i j : σ) (a : MvPowerSeries {s : σ // s≠i} k) :
    HasSubst (sectionChart i j a) := hasSubst_of_constantCoeff_zero (by
  intro l; by_cases eq : l=i <;> simp [sectionChart_apply,eq])

def sectionPull (i j : σ) (a : MvPowerSeries {s : σ // s≠i} k) : S →ₐ[k] S :=
  substAlgHom (R := k) (sectionChart_hasSubst i j a)

theorem sectionPull_apply (i j : σ) (a : MvPowerSeries {s : σ // s≠i} k) (f : S) :
    sectionPull i j a f=subst (sectionChart i j a) f := substAlgHom_apply _ _

omit [Fintype σ] [DecidableEq σ] in
theorem axis_fixed_by_substitution (i j : σ) (v : σ → S) (hv : HasSubst v)
    (fixed : ∀ l, l≠i → l≠j → v l=X l) (f : AxisScalars i j k) :
    subst v (axisInclude i j f)=axisInclude i j f := by
  let e := axisEmbedding i j
  change subst v (rename e f)=rename e f
  rw [rename_eq_subst,subst_comp_subst_apply (HasSubst.X_comp e) hv]
  congr 1
  funext l
  exact (subst_X hv l.1).trans (fixed _ l.2.1 l.2.2)

theorem subtract_axis_restriction (i j : σ) (ij : i≠j) (f : S) :
    f-axisInclude i j (axisRestrict i j f) ∈ Ideal.span {X i,X j} := by
  let e := axisEmbedding i j
  have membership := centerOrder_iff_ideal_power (k := k) ({j}:Finset σ) i
    (by simpa using ij) 1 (f-axisInclude i j (axisRestrict i j f))
  simp only [Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton,pow_one] at membership
  apply membership.mp
  intro d nz
  by_contra! low
  simp only [Finset.sum_insert (by simpa using ij : i∉({j}:Finset σ)),Finset.sum_singleton] at low
  have di : d i=0 := by omega
  have dj : d j=0 := by omega
  have image : d ∈ Set.range (Finsupp.embDomain e) := by
    apply (Finsupp.mem_range_embDomain_iff e d).mpr
    intro l hl
    have non := Finsupp.mem_support_iff.mp hl
    exact ⟨⟨l,fun h => non (h ▸ di),fun h => non (h ▸ dj)⟩,rfl⟩
  obtain ⟨l,rfl⟩ := image
  apply nz
  change coeff (Finsupp.embDomain e l) (f-rename e (killCompl e f))=0
  rw [map_sub,coeff_embDomain_rename,coeff_killCompl,sub_self]

theorem chart_axis_remainder (i j : σ) (ij : i≠j) (v : σ → S) (hv : HasSubst v)
    (xi : X j ∣ v i) (xj : X j ∣ v j) (fixed : ∀ l, l≠i → l≠j → v l=X l) (f : S) :
    ∃ r : S, substAlgHom (R := k) hv f=axisInclude i j (axisRestrict i j f)+X j*r := by
  let φ := substAlgHom (R := k) hv
  have maps : Ideal.span {X i,X j} ≤ (Ideal.span {X j}).comap φ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|h)
    · change φ (X i) ∈ Ideal.span {X j}
      rw [Ideal.mem_span_singleton,show φ (X i)=v i from substAlgHom_X _ _]; exact xi
    · obtain rfl := Set.mem_singleton_iff.mp h
      change φ (X j) ∈ Ideal.span {X j}
      rw [Ideal.mem_span_singleton,show φ (X j)=v j from substAlgHom_X _ _]; exact xj
  have mem := maps (subtract_axis_restriction i j ij f)
  change φ (f-axisInclude i j (axisRestrict i j f)) ∈ Ideal.span {X j} at mem
  rw [Ideal.mem_span_singleton,map_sub,show φ (axisInclude i j (axisRestrict i j f))=_ from
    (substAlgHom_apply _ _).trans (axis_fixed_by_substitution i j _ hv fixed _)] at mem
  obtain ⟨r,hr⟩ := mem
  exact ⟨r,by change φ f=_; rw [← hr]; ring⟩

omit [DecidableEq σ] in
private theorem incl_hasSubst (i : σ) : HasSubst (fun l : {s : σ // s≠i} => (X l.1:S)) :=
  hasSubst_of_constantCoeff_zero (by simp)

omit [DecidableEq σ] in
theorem transverseBase_apply (i : σ) (a : MvPowerSeries {l : σ // l≠i} k) :
    transverseBase i a=subst (fun s : {l : σ // l≠i} => (X s.1:S)) a :=
  substAlgHom_apply (incl_hasSubst i) _

omit [DecidableEq σ] in
/-- An axis coefficient is also a permissible section for the i-chart. -/
theorem axis_as_section (i j : σ) (c : AxisScalars i j k) :
    ∃ b : MvPowerSeries {l : σ // l≠i} k, transverseBase i b=axisInclude i j c := by
  let e : {l : σ // l≠i ∧ l≠j} ↪ {l : σ // l≠i} :=
    ⟨fun l => ⟨l.1,l.2.1⟩,fun _ _ h => Subtype.ext (congrArg (fun s : {l : σ // l≠i} => s.1) h)⟩
  refine ⟨rename e c,?_⟩
  rw [transverseBase_apply,rename_eq_subst,subst_comp_subst_apply (HasSubst.X_comp e) (incl_hasSubst i),
    axisInclude,rename_eq_subst]
  congr 1
  funext l
  exact subst_X (incl_hasSubst i) (e l)

omit [DecidableEq σ] in
theorem transverseBase_congr (i : σ) (v w : σ → S) (hv : HasSubst v) (hw : HasSubst w)
    (same : ∀ l, l≠i → v l=w l) (a : MvPowerSeries {l : σ // l≠i} k) :
    subst v (transverseBase i a)=subst w (transverseBase i a) := by
  rw [transverseBase_apply,subst_comp_subst_apply (incl_hasSubst i) hv,subst_comp_subst_apply (incl_hasSubst i) hw]
  congr 1
  funext l
  exact (subst_X hv l.1).trans ((same _ l.2).trans (subst_X hw l.1).symm)

end Resolution.PointTransform
