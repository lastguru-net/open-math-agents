import research.Resolution.PersistentCurveContact
import research.Resolution.SmoothFormalSection
import research.Resolution.FiniteMixedCurveCenters

/-! Identification of a height-two equimultiple prime on the exceptional
divisor with one graph over the remaining parameters. -/
noncomputable section
namespace Resolution.PointTransform
open MvPowerSeries Resolution.Inseparable Resolution.ArtinSchreier IsLocalRing
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation:max "Base" i:arg => MvPowerSeries {l : σ // l≠i} k

theorem transverse_pair_prime (i j : σ) (ij : i≠j) : (Ideal.span {X i,X j} : Ideal S).IsPrime := by
  let π := (axisRestrict (k := k) i j).toRingHom
  have xi : π (X i)=0 := killCompl_X_eq_zero (e := axisEmbedding i j) (by rintro ⟨l,h⟩; exact l.2.1 h)
  have xj : π (X j)=0 := killCompl_X_eq_zero (e := axisEmbedding i j) (by rintro ⟨l,h⟩; exact l.2.2 h)
  have eq : Ideal.span {X i,X j}=RingHom.ker π := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ (rfl|h)
      · exact xi
      · obtain rfl := Set.mem_singleton_iff.mp h; exact xj
    · intro f hf
      have z : axisRestrict i j f=0 := hf
      simpa only [z,map_zero,sub_zero] using subtract_axis_restriction i j ij f
  let : IsDomain (AxisScalars i j k) := NoZeroDivisors.to_isDomain _
  exact eq ▸ RingHom.ker_isPrime _

/-- A graph on the exceptional divisor already has codimension two.
Hence a prime of height at most two containing it is the graph itself. -/
theorem graph_ideal_eq_of_height_le (i j : σ) (ij : i≠j) (b : Base i) (origin : constantCoeff b=0)
    (P : Ideal S) [P.IsPrime] (height : P.height≤2) (exceptional : X j∈P)
    (graph : X i+transverseBase i b∈P) : P=Ideal.span {X j,X i+transverseBase i b} := by
  obtain ⟨E,acts,_⟩ := exists_section_translation i b ((transverseBase_constant i b).trans origin)
  let v (l : σ) := if l=i then X i+transverseBase i b else X l
  have hv : HasSubst v := hasSubst_of_constantCoeff_zero (by
    intro l; by_cases eq : l=i <;> simp [v,eq,transverseBase_constant,origin])
  have Ei : E (X i)=X i+transverseBase i b := (acts _).trans ((subst_X hv i).trans (if_pos rfl))
  have Ej : E (X j)=X j := (acts _).trans ((subst_X hv j).trans (if_neg ij.symm))
  let : IsDomain S := NoZeroDivisors.to_isDomain _
  let J := (Ideal.span {X i,X j} : Ideal S)
  let B := (Ideal.span {X j} : Ideal S)
  let Q := P.comap E.toRingHom
  have : J.IsPrime := transverse_pair_prime i j ij
  have : B.IsPrime := formal_variable_span_isPrime j
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have incl : J ≤ Q := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|h)
    · change E (X i)∈P; rwa [Ei]
    · obtain rfl := Set.mem_singleton_iff.mp h; change E (X j)∈P; rwa [Ej]
  have lt : B < J := by
    apply lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp)))
    intro eq
    have xi : X i ∈ B := eq.ge (Ideal.subset_span (by simp))
    have z := X_dvd_iff.mp (Ideal.mem_span_singleton.mp xi) (Finsupp.single i 1) (Finsupp.single_eq_of_ne ij.symm)
    simp at z
  have nz : (X j:S)≠0 := by
    intro h; have := congrArg (coeff (Finsupp.single j 1) : S → k) h; simp at this
  have first : 1 ≤ B.height := by
    rw [Order.one_le_iff_ne_zero,Ne,Ideal.height_eq_zero_iff_eq_bot,Ideal.span_singleton_eq_bot]
    exact nz
  have equal : J=Q := by
    by_contra miss
    have a := Ideal.height_add_one_le_of_lt_of_isPrime lt
    have c := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne incl miss)
    have bd : Q.height ≤ 2 := (E.toRingEquiv.height_comap P).le.trans height
    have three : (3:ℕ∞) ≤ 2 := calc
      (3:ℕ∞) = 1+1+1 := by norm_num
      _ ≤ J.height+1 := add_le_add_left ((add_le_add_left first 1).trans a) 1
      _ ≤ _ := c.trans bd
    exact (by decide : ¬ (3:ℕ∞) ≤ 2) three
  have mapped := congrArg (Ideal.map E.toRingHom) equal
  change Ideal.map E.toRingHom (Ideal.span {X i,X j})=Ideal.map E.toRingHom (P.comap E.toRingHom) at mapped
  rw [Ideal.map_comap_of_surjective E.toRingHom E.surjective] at mapped
  rw [← mapped,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  change Ideal.span {E (X i),E (X j)}=_
  rw [Ei,Ej,Set.pair_comm]

/-- Every height-two prime on the exceptional divisor at which the
borderline coefficient retains its order is a single formal graph.
The section is chosen independently of the prime. -/
theorem persistent_section_prime_is_graph (p : ℕ) [CharP k p] (i j : σ) (ij : i≠j) (a : Base i)
    (m : ℕ) (pos : 0 < m) (small : m < p) (f g : S) (ord : f.order=m)
    (div : sectionPull i j a f=X j^m*g) (same : g.order=m) :
    ∃ b : Base i, constantCoeff b=0 ∧ ∀ (P : Ideal S) [P.IsPrime], P.height≤2 → X j ∈ P →
      algebraMap S (Localization.AtPrime P) g ∈ (maximalIdeal (Localization.AtPrime P))^m →
      P=Ideal.span {X j,X i+transverseBase i b} := by
  obtain ⟨H,z,nz,all⟩ := persistent_section_contact p i j ij a m pos small f g ord div same
  obtain ⟨b,zero,assoc⟩ := smooth_equation_is_section i H z nz
  exact ⟨b,zero,fun P _ ht exc high => graph_ideal_eq_of_height_le i j ij b zero P ht exc
    ((P.mem_iff_of_associated assoc).mp (all P high))⟩

end Resolution.PointTransform
