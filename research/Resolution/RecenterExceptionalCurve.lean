import research.Resolution.ExceptionalCurvePermissibility
import research.Resolution.MovingSectionAccessibility

/-! An exceptional curve found by testing the order in its ambient local
ring determines an actual moving-section successor. The complete base and
ordinate are both recentered at the identified regular curve. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries IsLocalRing
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation:max "Base" i:arg => MvPowerSeries {l // l≠i} k

omit [DecidableEq σ] [Fintype σ] in
theorem linear_order_of_mixed_cover_prime (p : ℕ) [CharP k p] (M F : S) (Q : Ideal (Polynomial S)) [Q.IsPrime]
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p M F)∈(maximalIdeal (Localization.AtPrime Q))^p) :
    ((p-1:ℕ):ℕ∞)≤M.order := by
  apply nat_le_order
  intro d small
  obtain ⟨w,c,len,cn,extract⟩ := extract_coefficient (k := k) p (d := d) (by omega)
  have contact := mixed_cover_contact_at_prime p M F Q high w (by omega)
  have non : ¬ IsUnit (iteratedPartial w M) := fun unit => (Q.comap Polynomial.C).notMem_of_isUnit unit contact
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not,extract] at non
  exact (mul_eq_zero.mp non).resolve_left cn

/-- Shifting the successor coordinate to the exceptional graph changes
only the section parameter of the preceding blowup. -/
theorem recenter_curve_chart (i j : σ) (ij : i≠j) (a b : Base i) (origin : constantCoeff b=0) :
    ∃ U : S ≃ₐ[k] S, U (X j)=X j ∧
      (Ideal.span {X j,X i+transverseBase i b}).map U.toRingHom=Ideal.span {X j,X i} ∧
      ∀ f : S, U (sectionPull i j a f)=sectionPull i j (a-b) f := by
  let A := transverseBase (k := k) i
  have zero : constantCoeff (A (-b))=0 := by simp [A,transverseBase_constant,origin]
  obtain ⟨U,act,_⟩ := exists_section_translation i (-b) zero
  let v (l : σ) := if l=i then X i+A (-b) else X l
  have hv : HasSubst v := hasSubst_of_constantCoeff_zero (by intro l; by_cases eq : l=i <;> simp [v,eq,A,transverseBase_constant,origin])
  have onX (l : σ) : U (X l)=v l := (act _).trans (subst_X hv l)
  have fixed (l : σ) (ne : l≠i) : U (X l)=X l := (onX l).trans (if_neg ne)
  have onBase (c : Base i) : U (A c)=A c := by
    rw [act]
    change subst v (transverseBase i c)=_
    exact (transverseBase_congr i v X hv HasSubst.X (fun l h => if_neg h) c).trans (congrFun subst_self _)
  have xi : U (X i)=X i-A b := (onX i).trans ((if_pos rfl).trans (by rw [map_neg,sub_eq_add_neg]))
  have xj := fixed j ij.symm
  refine ⟨U,xj,?_,?_⟩
  · rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    change Ideal.span {U (X j),U (X i+A b)}=_
    rw [xj,map_add,xi,onBase,sub_add_cancel]
  · intro f
    rw [act,sectionPull_apply,sectionPull_apply,subst_comp_subst_apply (sectionChart_hasSubst i j a) hv]
    congr 1; funext l
    rw [← show U (sectionChart i j a l)=subst v (sectionChart i j a l) from act _]
    by_cases h : l=i
    · subst l; rw [sectionChart_apply,sectionChart_apply,if_pos rfl,if_pos rfl,map_mul,map_add,xi,xj,onBase,map_sub]
      ring
    · rw [sectionChart_apply,sectionChart_apply,if_neg h,if_neg h,fixed _ h]

local notation "T" => TernarySeries k

/-- In a chart obtained by permissible division of a mixed cover, a
height-two exceptional prime retaining order p gives a permissible
moving-section successor. Its translated equation has ordinary order
at least p along the straightened base curve. -/
theorem recenter_at_full_order_curve (p : ℕ) [Fact p.Prime] [CharP k p] (i j : Fin 3) (ij : i≠j)
    (a : Base i) (M F g G u : T) (ord : M.order≤(p-1:ℕ))
    (lin : sectionPull i j a M=X j^(p-1)*g)
    (con : sectionPull i j a F=X j^p*(G+u^p-g*u))
    (Q : Ideal (Polynomial T)) [Q.IsPrime] (height : (Q.comap Polynomial.C).height≤2)
    (exc : Polynomial.C (X j)∈Q)
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g G)∈(maximalIdeal (Localization.AtPrime Q))^p) :
    ∃ (b : Base i) (t : T) (U : T ≃ₐ[k] T),
      let P := Q.comap Polynomial.C
      let J := (Ideal.span {X j,X i} : Ideal T)
      let m := U g
      let f := U (t^p-g*t+G)
      P=Ideal.span {X j,X i+transverseBase i b} ∧ Q=LocalPolynomialOrder.center P t ∧
      P.map U.toRingHom=J ∧ m∈J^(p-1) ∧ f∈J^p ∧ IsSectionCurveTransform p i j (M,F) (m,f) := by
  have cp : CharP T p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have bounds := section_division_bounds i j ij a (p-1) M g lin
  have orig := le_antisymm ord bounds.1
  have same := le_antisymm (bounds.2 orig) (linear_order_of_mixed_cover_prime p g G Q high)
  obtain ⟨b,zero,all⟩ := persistent_exceptional_curve_permissible p i j ij a M g G orig lin same
  obtain ⟨base,_,t,center,mg,fg⟩ := all Q height exc high
  obtain ⟨U,xj,ideals,square⟩ := recenter_curve_chart i j ij a b zero
  have mapped : (Q.comap Polynomial.C).map U.toRingHom=Ideal.span {X j,X i} := base ▸ ideals
  have move {n : ℕ} {x : T} (h : x∈(Q.comap Polynomial.C)^n) : U x∈(Ideal.span {X j,X i})^n := by
    have mem := Ideal.mem_map_of_mem U.toRingHom h
    rwa [Ideal.map_pow,mapped] at mem
  refine ⟨b,t,U,base,center,mapped,move mg,move fg,a-b,U (u-t),?_,?_⟩
  · rw [← sectionPull_apply,← square,lin,map_mul,map_pow,xj]
  · rw [← sectionPull_apply,← square,con,map_mul,map_pow,xj]
    change X j^p*U (G+u^p-g*u)=X j^p*(U (t^p-g*t+G)+(U (u-t))^p-U g*U (u-t))
    simp only [map_add,map_sub,map_pow,map_mul,sub_pow_char]
    ring

end Resolution.ArtinSchreier
