import research.Resolution.RationalCompletePowers
import research.Resolution.SurfaceChartAlgebra

/-! Normality of blowup charts when all powers of the center are integrally closed. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry Polynomial
universe u
variable {A : Type u} [CommRing A] [IsDomain A] {I : Ideal A} {a : A}

private theorem integral_relation {B L : Type*} [CommRing B] [CommRing L] [Algebra B L]
    {z : L} (h : IsIntegral B z) : ∃ (d : ℕ) (c : Fin d → B),
      z^d + ∑ i, algebraMap B L (c i) * z^i.val = 0 := by
  obtain ⟨p,mon,ev⟩ := h
  refine ⟨p.natDegree,fun i => p.coeff i.val,?_⟩
  change aeval z p = 0 at ev
  rw [aeval_eq_sum_range,Finset.sum_range_succ,coeff_natDegree,mon,one_smul] at ev
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap B L (p.coeff i) * z^i),add_comm]
  simpa only [Algebra.smul_def] using ev

private theorem rescale_relation {L : Type*} [CommRing L] {z : L} {d : ℕ} (c : Fin d → L)
    (rel : z^d + ∑ i, c i * z^i.val = 0) (b : L) (N : ℕ) :
    (z*b^N)^d + ∑ i, (c i * b^(N*(d-i.val))) * (z*b^N)^i.val = 0 := by
  have term (i : Fin d) : (c i * b^(N*(d-i.val))) * (z*b^N)^i.val = (c i * z^i.val)*b^(N*d) := by
    have exp : N*(d-i.val)+N*i.val = N*d := by rw [← Nat.mul_add,Nat.sub_add_cancel i.isLt.le]
    rw [mul_pow,← pow_mul,← exp,pow_add]
    ring
  simp_rw [term]
  rw [mul_pow,← pow_mul,← Finset.sum_mul,← add_mul,rel,zero_mul]

omit [IsDomain A] in
private theorem extend_denominator (ha : a ∈ I) (z : Localization.Away a)
    {e m : ℕ} (em : e ≤ m) {r : A} (hr : r ∈ I^e)
    (eq : z * algebraMap A (Localization.Away a) a ^ e = algebraMap A _ r) :
    ∃ t ∈ I^m, z * algebraMap A (Localization.Away a) a ^ m = algebraMap A _ t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le em
  exact ⟨r * a^k,(pow_add I e k).symm ▸ Ideal.mul_mem_mul hr (Ideal.pow_mem_pow ha k),by
    rw [pow_add,← mul_assoc,eq,map_mul,map_pow]⟩

/-- Every element of the localization integral over a blowup chart belongs
to the chart when every power of the center satisfies the monic equation test. -/
theorem integral_mem_blowup_chart (ha : a ∈ I) (na : a ≠ 0)
    (closed : ∀ (n : ℕ) {d : ℕ} (v : Fin d → A), (∀ i, v i ∈ (I^n)^(d-i.val)) →
      ∀ t : A, t^d + ∑ i, v i * t^i.val = 0 → t ∈ I^n)
    {z : Localization.Away a} (hz : IsIntegral (affineBlowUpAlgebra I a) z) :
    z ∈ affineBlowUpAlgebra I a := by
  classical
  let L := Localization.Away a
  let f := algebraMap A L
  obtain ⟨d,c,rel⟩ := integral_relation hz
  choose e r hr er using fun i => (affineBlowUpAlgebra.mem_iff ha (c i)).mp (c i).property
  obtain ⟨x,⟨_,k,rfl⟩,hx⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers a) z
  have ex : z * f a ^ k = f x := by
    rw [← hx,← map_pow]
    exact IsLocalization.mk'_spec L x _
  let N := k + Finset.univ.sup e
  have le (i : Fin d) : e i ≤ N := (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  have co (i : Fin d) : ∃ t ∈ I^(N*(d-i.val)),
      (c i : L) * f a ^ (N*(d-i.val)) = f t := by
    apply extend_denominator ha (c i : L) ((le i).trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt i.isLt))) (hr i) (er i)
  choose b hb eb using co
  let t := x * a^(Finset.univ.sup e)
  have et : z * f a ^ N = f t := by
    rw [show N = k + Finset.univ.sup e from rfl,pow_add,← mul_assoc,ex,map_mul,map_pow]
  have inj : Function.Injective f := IsLocalization.injective L (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero na))
  have weighted := rescale_relation (fun i => (c i : L)) rel (f a) N
  rw [et] at weighted
  simp_rw [eb] at weighted
  have base : t^d + ∑ i, b i * t^i.val = 0 := by
    apply inj
    simpa only [map_add,map_sum,map_pow,map_mul,map_zero] using weighted
  exact (affineBlowUpAlgebra.mem_iff ha z).mpr ⟨N,t,closed N b (fun i => by rw [← pow_mul]; exact hb i) _ base, et⟩

/-- The affine chart of the blowup of a normal domain is normal when all
powers of the center are integrally closed. -/
theorem normal_blowup_chart [IsIntegrallyClosed A] (ha : a ∈ I) (na : a ≠ 0)
    (closed : ∀ (n : ℕ) {d : ℕ} (v : Fin d → A), (∀ i, v i ∈ (I^n)^(d-i.val)) →
      ∀ t : A, t^d + ∑ i, v i * t^i.val = 0 → t ∈ I^n) :
    IsIntegrallyClosed (affineBlowUpAlgebra I a) := by
  let L := Localization.Away a
  let C := affineBlowUpAlgebra I a
  have nz : Submonoid.powers a ≤ nonZeroDivisors A := Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero na)
  let : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors _ nz
  let : IsIntegrallyClosed L := isIntegrallyClosed_of_isLocalization L _ nz
  let F := FractionRing L
  let f := algebraMap L F
  let : Algebra C F := inferInstance
  have : IsScalarTower C L F := inferInstance
  have inj : Function.Injective (algebraMap L F) := IsFractionRing.injective L F
  have injC : Function.Injective (algebraMap C F) := inj.comp Subtype.val_injective
  let : FaithfulSMul C F := (faithfulSMul_iff_algebraMap_injective C F).mpr injC
  have : IsIntegrallyClosedIn C F := by
    apply isIntegrallyClosedIn_iff.mpr
    refine ⟨injC,fun {x} hx => ?_⟩
    obtain ⟨z,rfl⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed L) (IsIntegral.tower_top (A := L) hx)
    have hz : IsIntegral C z := (isIntegral_algebraMap_iff inj).mp hx
    exact ⟨⟨z,integral_mem_blowup_chart ha na closed hz⟩,rfl⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn C F

open CategoryTheory TopologicalSpace ReesAlgebra

/-- Normality holds at every point of the scheme blowup. -/
theorem normal_stalks_blowup_of_complete_powers [IsIntegrallyClosed A]
    (closed : ∀ (n : ℕ) {d : ℕ} (v : Fin d → A), (∀ i, v i ∈ (I^n)^(d-i.val)) →
      ∀ t : A, t^d + ∑ i, v i * t^i.val = 0 → t ∈ I^n)
    (x : affineBlowup I) : IsIntegrallyClosed ((affineBlowup I).presheaf.stalk x) := by
  obtain ⟨a,mem⟩ := Opens.mem_iSup.mp ((affineBlowup_iSup_basicOpen I).ge (Set.mem_univ x))
  have na : a.val ≠ 0 := by
    intro h
    have z : degreeOne I a = 0 := Subtype.ext (by change Polynomial.monomial 1 a.val = 0; rw [h,map_zero])
    rw [z,Proj.basicOpen_zero] at mem
    exact mem
  let j := affineBlowupChartι I a
  rw [← Proj.opensRange_awayι _ _ (degreeOne_mem I a) Nat.zero_lt_one] at mem
  obtain ⟨y,ey⟩ := (show x ∈ j.opensRange from mem)
  have : IsDomain (Localization.Away a.val) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero na))
  have : IsDomain (Chart I a) := (surfaceChartEquiv a).injective.isDomain _
  have : IsIntegrallyClosed (affineBlowUpAlgebra I a) := normal_blowup_chart a.property na closed
  have : IsIntegrallyClosed (Chart I a) := IsIntegrallyClosed.of_equiv (surfaceChartEquiv a).symm
  have := normal_spec_stalk y
  exact ey ▸ IsIntegrallyClosed.of_equiv (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.symm

end Resolution.Lipman
