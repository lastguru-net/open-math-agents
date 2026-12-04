import research.Resolution.MixedCoordinatePersistence

/-! Termination in a fixed curve chart when each center is translated
by a formal function of the other base coordinates. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation:max "Base" i:arg => MvPowerSeries {l : σ // l ≠ i} k

private def inclVars (i : σ) (l : {s : σ // s ≠ i}) : S := X l.1
omit [DecidableEq σ] in
private theorem inclSubst (i : σ) : HasSubst (inclVars (k := k) i) :=
  hasSubst_of_constantCoeff_zero (by simp [inclVars])
/-- Embed the ring of formal functions independent of the selected coordinate. -/
def transverseBase (i : σ) : Base i →ₐ[k] S := substAlgHom (R := k) (inclSubst i)

private def replaceVar (i : σ) (u : S) (l : σ) : S := if l=i then u else X l
private theorem replaceSubst (i : σ) (u : S) (zero : constantCoeff u=0) :
    HasSubst (replaceVar i u) := hasSubst_of_constantCoeff_zero (by
  intro l; by_cases h : l=i <;> simp [replaceVar,h,zero])

omit [DecidableEq σ] in
private theorem base_fixed (i : σ) (v : σ → S) (hv : HasSubst v)
    (fixed : ∀ l, l≠i → v l=X l) (f : Base i) :
    subst v (transverseBase i f)=transverseBase i f := by
  rw [transverseBase,substAlgHom_apply,subst_comp_subst_apply (inclSubst i) hv]
  congr 1
  funext l
  exact (subst_X hv l.1).trans (fixed l.1 l.2)

omit [Fintype σ] [DecidableEq σ] in
private theorem subst_square (x y u v : σ → S) (hx : HasSubst x) (hy : HasSubst y)
    (hu : HasSubst u) (hv : HasSubst v) (eq : ∀ l, subst y (x l)=subst v (u l)) (f : S) :
    subst y (subst x f)=subst v (subst u f) := by
  rw [subst_comp_subst_apply hx hy,subst_comp_subst_apply hu hv,funext eq]

/-- Pull back on the chart with exceptional parameter j, using a
section with values in the formal functions independent of i. -/
def sectionChart (i j : σ) (a : Base i) : σ → S :=
  replaceVar i (X j*(X i+transverseBase i a))

private theorem sectionSubst (i j : σ) (a : Base i) : HasSubst (sectionChart i j a) :=
  replaceSubst _ _ (by simp)

/-- Translate one coordinate by a formal section vanishing at the origin,
leaving the complementary variables fixed. -/
theorem exists_section_translation (i : σ) (b : Base i) (zero : constantCoeff (transverseBase i b)=0) :
    ∃ E : S ≃ₐ[k] S, (∀ f : S, E f=subst (fun l => if l=i then X i+transverseBase i b else X l) f) ∧
      E.symm (X i)=X i-transverseBase i b := by
  let A := transverseBase (k := k) i
  let z (c : Base i) := replaceVar i (X i+A c)
  have hz (c : Base i) (h : constantCoeff (A c)=0) : HasSubst (z c) := replaceSubst _ _ (by simp [h])
  have neg : constantCoeff (A (-b))=0 := by simp [A,zero]
  have cancel (b c : Base i) (hb : constantCoeff (A b)=0) (hc : constantCoeff (A c)=0) (sum : c+b=0)
      (f : S) : subst (z c) (subst (z b) f)=f := by
    rw [subst_comp_subst_apply (hz b hb) (hz c hc)]
    have self : subst X f=f := congrFun subst_self f
    convert self using 2
    funext l
    by_cases h : l=i
    · subst l
      rw [show z b i=X i+A b from if_pos rfl,subst_add (hz c hc),subst_X (hz c hc),
        base_fixed i _ (hz c hc) (fun l h => if_neg h) b,show z c i=X i+A c from if_pos rfl,
        add_assoc,← map_add A,sum,map_zero,add_zero]
    · rw [show z b l=X l from if_neg h,subst_X (hz c hc),show z c l=X l from if_neg h]
  let E := AlgEquiv.ofAlgHom (substAlgHom (R := k) (hz b zero)) (substAlgHom (R := k) (hz (-b) neg))
    (AlgHom.ext fun f => by simpa only [AlgHom.comp_apply,AlgHom.id_apply,substAlgHom_apply] using (cancel (-b) b neg zero (add_neg_cancel b) f))
    (AlgHom.ext fun f => by simpa only [AlgHom.comp_apply,AlgHom.id_apply,substAlgHom_apply] using (cancel b (-b) zero neg (neg_add_cancel b) f))
  refine ⟨E,fun f => substAlgHom_apply (hz b zero) f,?_⟩
  change substAlgHom (R := k) (hz (-b) neg) (X i)=_
  rw [substAlgHom_X,show z (-b) i=X i+A (-b) from if_pos rfl,map_neg,sub_eq_add_neg]

/-- A sequence of formal sections can be straightened by triangular
coordinate changes at every stage. The inverse coordinate at stage zero
lies in the ideal of the two transverse parameters. -/
theorem section_chart_rectification (i j : σ) (ij : i≠j) (a : ℕ → Base i) :
    ∃ (E : ℕ → S ≃ₐ[k] S), (∀ n, E n (X j)=X j) ∧
      (∀ n (f : S), subst (chartVariable {i} j) (E n f)=E (n+1) (subst (sectionChart i j (a n)) f)) ∧
      (∀ I : Ideal S, X i ∈ I → X j ∈ I → (E 0).symm (X i) ∈ I) := by
  let l : {s : σ // s≠i} := ⟨j,ij.symm⟩
  obtain ⟨B,hB⟩ := exceptional_translation_tail l (fun n => -a n)
  let A := transverseBase (k := k) i
  let w n := A (B n)
  have longitudinal : A (X l)=X j := by rw [show A=transverseBase i from rfl,transverseBase,substAlgHom_X]; rfl
  have tail (n : ℕ) : w n=X j*(w (n+1)+A (a n)) := by
    change A (B n)=_
    rw [hB n,sub_neg_eq_add,map_mul,map_add,longitudinal]
  have zero (n : ℕ) : constantCoeff (w n)=0 := by rw [tail]; simp
  let v (n : ℕ) := replaceVar i (X i+w n)
  have hv n : HasSubst (v n) := replaceSubst _ _ (by simp [zero])
  have basev n (g : Base i) : subst (v n) (A g)=A g := base_fixed i _ (hv n) (fun l h => if_neg h) _
  have vi n : v n i=X i+w n := if_pos rfl
  choose E he inverse using fun n => exists_section_translation i (B n) (zero n)
  refine ⟨E,fun n => (he n _).trans ((subst_X (hv n) j).trans (if_neg ij.symm)),?_,?_⟩
  · intro n f
    rw [he,he]
    let c := chartVariable (k := k) {i} j
    have hc : HasSubst c := chart_hasSubst (k := k) {i} j
    have fc s (h : s≠i) : c s=X s := by simp [c,chartVariable,h]
    have ci : c i=X j*X i := by simp [c,chartVariable,mul_comm]
    have bc (g : Base i) : subst c (A g)=A g := base_fixed i _ hc fc _
    apply subst_square _ c _ _ (hv n) hc (sectionSubst i j _) (hv (n+1))
    intro s
    by_cases h : s=i
    · subst s
      rw [vi,show sectionChart i j (a n) i=X j*(X i+A (a n)) from if_pos rfl]
      change subst c (X i+A (B n))=subst (v (n+1)) (X j*(X i+A (a n)))
      rw [subst_add hc,subst_X hc,ci,bc,subst_mul (hv _),subst_add (hv _),subst_X (hv _),subst_X (hv _),basev]
      change X j*X i+w n=v (n+1) j*(v (n+1) i + A (a n))
      rw [show v (n+1) j=X j from if_neg ij.symm,vi,tail n]; ring
    · rw [show v n s=X s from if_neg h,show sectionChart i j (a n) s=X s from if_neg h,
        subst_X (show HasSubst c from hc),subst_X (hv (n+1)),fc s h]
      exact (if_neg h).symm
  · intro I xi xj
    rw [inverse]
    change X i-w 0 ∈ I
    rw [tail]
    exact I.sub_mem xi (I.mul_mem_right _ xj)

end Resolution.PointTransform
