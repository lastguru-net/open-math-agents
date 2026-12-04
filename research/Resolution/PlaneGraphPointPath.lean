import research.Resolution.ReducedPlaneGraph
import research.Resolution.HypersurfaceRegularity
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Ideal.IsPrimary

/-! Regularity of the plane-curve strict transform at the point selected
by a prescribed sequence of rational slopes. -/
noncomputable section
namespace Resolution.PlaneBranch
open Polynomial IsLocalRing
variable {k : Type*} [Field k]
local notation "A" => Polynomial k
local notation "B" => Polynomial (Polynomial k)
local notation "S" => PowerSeries k

private theorem origin_eq_kernel :
    origin k=RingHom.ker ((Polynomial.constantCoeff : A →+* k).comp (Polynomial.constantCoeff : B →+* A)) := by
  ext f
  change f.coeff 0∈Ideal.span {(X:A)} ↔ (f.coeff 0).coeff 0=0
  rw [Ideal.mem_span_singleton,X_dvd_iff]

instance origin_maximal : (origin k).IsMaximal := by
  rw [origin_eq_kernel]
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  exact ⟨C (C r),by simp⟩

private theorem point_on_curve (g : B) (b : S) (zero : PowerSeries.constantCoeff b=0) (root : onGraph b g=0) :
    g∈origin k := by
  have cmp : PowerSeries.constantCoeff.comp (onGraph b)=
      (Polynomial.constantCoeff : A →+* k).comp (Polynomial.constantCoeff : B →+* A) := by
    apply Polynomial.ringHom_ext
    · intro v
      simp only [RingHom.comp_apply,onGraph_C,Polynomial.constantCoeff_apply,Polynomial.coeff_C_zero]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe]
    · simp [zero]
  rw [origin_eq_kernel,RingHom.mem_ker,← cmp,RingHom.comp_apply,root,map_zero]

/-- Regularity of a local hypersurface ring at an ambient prime. -/
def RegularHypersurfacePoint {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (g : R) : Prop :=
  IsRegularLocalRing (Localization.AtPrime P ⧸ Ideal.span {algebraMap R (Localization.AtPrime P) g})

private theorem regular_at_maximal {R : Type*} [CommRing R] [IsDomain R] [IsRegularRing R]
    (P : Ideal R) [P.IsMaximal] (g : R) (atPoint : g∈P) (smooth : g∉P^2) :
    RegularHypersurfacePoint P g := by
  let L := Localization.AtPrime P
  let i := algebraMap R L
  have member : i g∈maximalIdeal L := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L]
    exact Ideal.mem_map_of_mem i atPoint
  have non : i g≠0 := by
    intro z
    have eq : g=0 := IsLocalization.injective L P.primeCompl_le_nonZeroDivisors (z.trans (map_zero i).symm)
    exact smooth (eq ▸ (P^2).zero_mem)
  apply (Singularity.Algebra.isRegularLocalRing_quotient_iff L member non).2.mpr
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L,← Ideal.map_pow]
  intro localMem
  obtain ⟨s,hs,mul⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L _ _).mp localMem
  have rad : (P^2).radical=P := by rw [Ideal.radical_pow _ (by decide : (2:ℕ)≠0),Ideal.IsPrime.radical inferInstance]
  have primary := Ideal.isPrimary_of_isMaximal_radical (rad ▸ (inferInstance : P.IsMaximal))
  rcases (Ideal.isPrimary_iff.mp primary).2 (mul_comm s g ▸ mul) with h | h
  · exact smooth h
  · exact hs (rad ▸ h)

/-- At the terminal point the local hypersurface ring of the algebraic
plane curve is regular. -/
theorem regular_plane_point (g : B) (b : S) (zero : PowerSeries.constantCoeff b=0)
    (root : onGraph b g=0) (smooth : g∉(origin k)^2) : RegularHypersurfacePoint (origin k) g :=
  regular_at_maximal (origin k) g (point_on_curve g b zero root) smooth

/-- The chart is prescribed by the nth rational point direction. -/
def DirectedStep (a : ℕ → k) (v w : ℕ × B) : Prop :=
  w.1=v.1+1 ∧ ∃ m : ℕ, 2≤m ∧ chart (a v.1) v.2=C (X:A)^m*w.2 ∧ ¬ C (X:A)∣w.2

/-- Along the given directions the actual strict transforms reach a regular
point at a finite index. -/
theorem finite_regular_point_on_path (a : ℕ → k) (b : ℕ → S) (zero : ∀ i, PowerSeries.constantCoeff (b i)=0)
    (direction : ∀ i, b i=PowerSeries.X*(b (i+1)+PowerSeries.C (a i))) (i : ℕ) (g : B)
    (root : onGraph (b i) g=0) (nz : onGraph (b i) (derivative g)≠0) :
    ∃ (n : ℕ) (h : B), Relation.ReflTransGen (DirectedStep a) (i,g) (n,h) ∧ onGraph (b n) h=0 ∧
      h∉(origin k)^2 ∧ RegularHypersurfacePoint (origin k) h := by
  generalize eq : (onGraph (b i) (derivative g)).order.toNat=r
  induction r using Nat.strong_induction_on generalizing i g with
  | h r ih =>
    by_cases singular : g∈(origin k)^2
    · obtain ⟨q,c,⟨d,m,two,dir,fac,clean⟩,cz,rt,nn,lt⟩ := singular_successor g (b i) (zero i) root nz singular
      have sum : b (i+1)+PowerSeries.C (a i)=c+PowerSeries.C d :=
        mul_left_cancel₀ PowerSeries.X_ne_zero ((direction i).symm.trans dir)
      have slope := congrArg PowerSeries.constantCoeff sum
      simp only [map_add,zero,cz,PowerSeries.constantCoeff_C,zero_add] at slope
      change a i=d at slope
      subst d
      have cc : b (i+1)=c := add_right_cancel sum
      subst c
      obtain ⟨n,h,path,res⟩ := ih _ (lt.trans_eq eq) _ q rt nn rfl
      have st : DirectedStep a (i,g) (i+1,q) := ⟨rfl,m,two,fac,clean⟩
      exact ⟨n,h,Relation.ReflTransGen.head st path,res⟩
    · exact ⟨i,g,.refl,root,singular,regular_plane_point g (b i) (zero i) root singular⟩

end Resolution.PlaneBranch
