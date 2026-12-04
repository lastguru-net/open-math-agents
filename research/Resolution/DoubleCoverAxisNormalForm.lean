import research.Resolution.FormalSplitNode
import research.Resolution.FormalMonomialParameters
import research.Resolution.InseparablePreparation

/-! A purely inseparable double cover whose tangent product has been
split is equivalent, as a formal equation, to Z²+XY+cWʳ with r odd.
The higher coefficients of the original equation are arbitrary. -/

noncomputable section
namespace Resolution.Inseparable
open IsLocalRing MvPowerSeries Resolution.Lipman Resolution.Lipman.FormalPointChart
variable {k : Type*} [Field k] [CharP k 2] [PerfectField k]

/-- A formal parameter change in the three base variables and a
translation in the cover coordinate reduce the coefficient to a mixed
quadratic and an odd pure power. The scalar may vanish. -/
def HasDoubleAxisForm (F : Series k) : Prop :=
  ∃ (r : ℕ) (c : k) (e : Series k ≃+* Series k) (t : Series k),
    3 ≤ r ∧ ¬2 ∣ r ∧ (∀ a, e (C a) = C a) ∧ F = e (X 1*X 2+C c*X 0^r)+t^2

omit [CharP k 2] [PerfectField k] in
private theorem scale_first_parameter (U V : Series k) (u : U ∈ maximalIdeal (Series k)^2)
    (v : V ∈ maximalIdeal (Series k)^2) (w : Series k) (unit : IsUnit w) :
    ∃ e : Series k ≃+* Series k, (∀ a, e (C a) = C a) ∧ e (X 0) = X 0*w ∧
      e (X 1) = X 1+U ∧ e (X 2) = X 2+V := by
  let q : Fin 3 → Series k := ![X 0,X 1+U,X 2+V]
  let s : Fin 3 → Series k := ![X 0*w,X 1+U,X 2+V]
  have old : Ideal.span (Set.range q) = maximalIdeal (Series k) := by
    simpa [q] using perturbed_generators u v 1
  have eq : Ideal.span (Set.range s) = Ideal.span (Set.range q) := by
    have mem (p : Fin 3 → Series k) (i : Fin 3) : p i ∈ Ideal.span (Set.range p) :=
      Ideal.subset_span ⟨i,rfl⟩
    apply le_antisymm <;> apply Ideal.span_le.mpr <;> rintro _ ⟨i,rfl⟩ <;> fin_cases i
    · exact Ideal.mul_mem_right _ _ (mem q 0)
    · exact mem q 1
    · exact mem q 2
    · obtain ⟨v,hv⟩ := unit
      have keep := (Ideal.span (Set.range s)).mul_mem_right (↑v⁻¹ : Series k) (mem s 0)
      change X 0*w*(↑v⁻¹ : Series k) ∈ _ at keep
      change (X 0 : Series k) ∈ _
      simpa [← hv,mul_assoc] using keep
    · exact mem s 1
    · exact mem s 2
  obtain ⟨e,ce,var⟩ := powerSeries_parameter_equiv k s (eq.trans old)
  exact ⟨e,ce,var 0,var 1,var 2⟩

theorem double_axis_of_split_jet (F : Series k) (jet : F-X 1*X 2 ∈ maximalIdeal (Series k)^3) :
    HasDoubleAxisForm F := by
  obtain ⟨U,V,H,u,v,high,axis,rep⟩ := split_node_parameters F jet
  let G := prepared 2 H
  let t := rootPart 2 H
  have decomp : H = G+t^2 := by simp [G,t,prepared]
  have done (r : ℕ) (c : k) (w : Series k) (unit : IsUnit w) (size : 3 ≤ r) (odd : ¬2 ∣ r)
      (eq : G = C c*(X 0*w)^r) : HasDoubleAxisForm F := by
    obtain ⟨e,ce,w0,u1,v2⟩ := scale_first_parameter U V u v w unit
    refine ⟨r,c,e,t,size,odd,ce,?_⟩
    rw [rep,decomp,eq,map_add,map_mul,map_mul,map_pow,ce,w0,u1,v2]
    abel
  by_cases non : G = 0
  · exact done 3 0 1 isUnit_one (by decide) (by decide) (by simp [non])
  have has : G.support ⊆ H.support := by
    simpa only [zero_pow (by decide : 2 ≠ 0),sub_zero] using support_prepared_subset_translate 2 H 0
  have highG : G ∈ maximalIdeal (Series k)^3 := by
    rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at high ⊢
    apply nat_le_order
    intro d low
    by_contra hd
    exact (has hd) (coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast low) high))
  have axisG (d : Fin 3 →₀ ℕ) (off : d 1 ≠ 0 ∨ d 2 ≠ 0) : coeff d G = 0 := by
    by_contra hd
    exact (has hd) (axis d off)
  obtain ⟨n,W,unit,eq⟩ := axis_factor non highG axisG
  let r := n+3
  have cn : constantCoeff W ≠ 0 := isUnit_iff_ne_zero.mp (isUnit_constantCoeff W unit)
  have term : coeff (Finsupp.single 0 r + 0) G ≠ 0 := by
    rw [eq,X_pow_eq,coeff_add_monomial_mul,one_mul,coeff_zero_eq_constantCoeff_apply]
    exact cn
  have odd : ¬2 ∣ r := by
    rintro ⟨d,rd⟩
    have mult : Finsupp.single (0 : Fin 3) r = 2 • Finsupp.single 0 d := by
      ext l
      by_cases hl : l = 0 <;> simp [hl,rd,Finsupp.single_eq_of_ne]
    rw [add_zero,mult] at term
    exact term (coeff_prepared_multiple 2 H _)
  obtain ⟨w,w0,root⟩ := exists_unit_root W unit r ((CharP.cast_eq_zero_iff k 2 _).not.mpr odd)
  refine done r (constantCoeff W) w (isUnit_iff_constantCoeff.mpr (w0 ▸ isUnit_one)) (by dsimp [r]; omega) odd ?_
  rw [eq,mul_pow]
  conv_lhs => rw [root]
  change (X 0 : Series k)^r * (C _*w^r) = C _*(X 0^r*w^r)
  ring

end Resolution.Inseparable
