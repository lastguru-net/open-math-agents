import research.Resolution.PointPersistencePolynomial
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! A weighted center on a full exceptional line from the first two
Taylor coefficients of its transverse polynomial coefficients. -/

noncomputable section
namespace Resolution.Inseparable
open MvPolynomial
universe u v
variable {k : Type u} {K : Type v} [Field k] [Field K]

private abbrev Plane (k : Type*) [CommRing k] := MvPolynomial (Fin 2) (Polynomial k)
private abbrev Three (k : Type*) [CommRing k] := MvPolynomial (Option (Fin 2)) k

private theorem split_coeff (F : Three K) (d : Fin 2 →₀ ℕ) (e : ℕ) :
    (coeff d (optionEquivRight K (Fin 2) F)).coeff e = coeff (d.optionElim e) F := by
  classical
  induction F using MvPolynomial.induction_on generalizing d e with
  | C c =>
    rw [optionEquivRight_C]
    by_cases dz : d=0
    · subst d
      by_cases ez : e=0
      · simp [ez]
      · have ne := Finsupp.optionElim_ne_zero_of_left e (0 : Fin 2 →₀ ℕ) ez
        rw [coeff_C_of_ne_zero ne,coeff_zero_C,Polynomial.coeff_C,if_neg ez]
    · rw [coeff_C_of_ne_zero (Finsupp.optionElim_ne_zero_of_right e d dz),coeff_C_of_ne_zero dz,Polynomial.coeff_zero]
  | add f g hf hg => simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hf,hg]
  | mul_X f i ih =>
    cases i with
    | none =>
      rw [map_mul,optionEquivRight_X_none,mul_comm _ (C Polynomial.X),MvPolynomial.coeff_C_mul,MvPolynomial.coeff_mul_X']
      cases e with
      | zero => simp [Finsupp.mem_support_iff]
      | succ e =>
        have sub : d.optionElim (e+1) - Finsupp.single none 1 = d.optionElim e := by
          ext i; cases i <;> simp [Finsupp.tsub_apply]
        rw [if_pos (by simpa only [Finsupp.mem_support_iff,Finsupp.optionElim_apply_none] using Nat.succ_ne_zero e),sub,Polynomial.coeff_X_mul,ih]
    | some i =>
      rw [map_mul,optionEquivRight_X_some,MvPolynomial.coeff_mul_X',MvPolynomial.coeff_mul_X']
      by_cases di : d i = 0
      · simp [Finsupp.mem_support_iff,di]
      · have sub : d.optionElim e - Finsupp.single (some i) 1 = (d-Finsupp.single i 1).optionElim e := by
          ext l; cases l <;> simp [Finsupp.tsub_apply,Finsupp.single_apply]
        rw [if_pos (Finsupp.mem_support_iff.mpr di),if_pos (Finsupp.mem_support_iff.mpr (by simpa only [Finsupp.optionElim_apply_some] using di)),sub,ih]

/-- The genuine completed polynomial germ in the coordinates x, y, z-s
at the parameter s on the line x=y=0. -/
def lineGerm (φ : k →+* K) (s : K) (F : Plane k) : MvPowerSeries (Option (Fin 2)) K :=
  ((optionEquivRight K (Fin 2)).symm
    (MvPolynomial.map ((Polynomial.taylorAlgHom s).toRingHom.comp (Polynomial.mapRingHom φ)) F) : Three K)

private theorem line_coeff (φ : k →+* K) (s : K) (F : Plane k) (d : Fin 2 →₀ ℕ) (e : ℕ) :
    MvPowerSeries.coeff (d.optionElim e) (lineGerm φ s F) =
      (Polynomial.taylor s ((coeff d F).map φ)).coeff e := by
  rw [lineGerm,MvPolynomial.coeff_coe,← split_coeff,AlgEquiv.apply_symm_apply,MvPolynomial.coeff_map]
  rfl

private theorem option_degree (d : Fin 2 →₀ ℕ) (e : ℕ) : (d.optionElim e).degree = e+d.degree := by
  simp [Finsupp.degree_eq_sum,Fintype.sum_option]

private theorem lineGerm_add_pow (p : ℕ) (φ : k →+* K) (s : K) (F T : Plane k) :
    lineGerm φ s (F+T^p) = lineGerm φ s F+(lineGerm φ s T)^p := by
  simp only [lineGerm,map_add,map_pow,MvPolynomial.coe_add,MvPolynomial.coe_pow]

/-- If the prepared orders at infinitely many points of the line are at
least b, a single polynomial shift puts the equation in the nth power
of its line ideal. One can take n=b unless b is one modulo p. -/
theorem algebraic_center_of_persistent_line (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    [CharP K p] [PerfectField K] (φ : k →+* K) (F : Plane k) (b n : ℕ) (bound : n ≤ b)
    (gap : n < b ∨ ¬p ∣ b-1) (U : Set K) (many : U.Infinite)
    (high : ∀ s ∈ U, (b : ℕ∞) ≤ (prepared p (lineGerm φ s F)).order) :
    ∃ T : Plane k, F+T^p ∈ MvPolynomial.idealOfVars (Fin 2) (Polynomial k)^n := by
  classical
  let E := optionEquivRight k (Fin 2)
  let G := Singularity.cleanPart p (E.symm F)
  obtain ⟨T,ht⟩ := Singularity.exists_add_pow_eq_cleanPart p 1 (E.symm F)
  have shift : F+(E T)^p = E G := by simpa only [map_add,map_pow,pow_one,AlgEquiv.apply_symm_apply] using congrArg E ht
  refine ⟨E T,shift ▸ (MvPolynomial.mem_pow_idealOfVars_iff' n (E G)).mpr ?_⟩
  intro d low
  let Q := MvPolynomial.coeff d (E G)
  have detect (P : Polynomial k) (vanish : ∀ s ∈ U, (P.map φ).eval s = 0) : P=0 := by
    by_contra nz
    have nn := (Polynomial.map_ne_zero_iff φ.injective).mpr nz
    apply many
    apply (P.map φ).roots.toFinset.finite_toSet.subset
    intro s hs
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nn).mpr (vanish s hs))
  have vanish (s : K) (hs : s ∈ U) (e : ℕ) (deg : e+d.degree < b)
      (off : ¬∀ i, p ∣ (d.optionElim e) i) : (Polynomial.taylor s (Q.map φ)).coeff e = 0 := by
    have clean : prepared p (lineGerm φ s (E G)) = prepared p (lineGerm φ s F) := by
      rw [← shift,lineGerm_add_pow]
      simpa only [add_sub_cancel_right] using
        (prepared_translate p (lineGerm φ s F+(lineGerm φ s (E T))^p) (lineGerm φ s (E T))).symm
    have ord := high s hs
    rw [← clean] at ord
    have lt : ((d.optionElim e).degree : ℕ∞) < b := by rw [option_degree]; exact_mod_cast deg
    have z := MvPowerSeries.coeff_of_lt_order (lt.trans_le ord)
    rw [coeff_prepared_off_multiples p _ _ (fun ⟨w,eq⟩ => off ((multiple_iff p _).mp ⟨w,eq.symm⟩)),line_coeff] at z
    exact z
  by_cases powers : ∀ i, p ∣ d i
  · have pd : p ∣ d.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.dvd_sum fun i _ => powers i
    have deg : 1+d.degree < b := by
      rcases gap with lt | off
      · omega
      · by_contra! ge
        have eq : b-1=d.degree := by omega
        exact off (eq ▸ pd)
    have deriv : Q.derivative=0 := by
      apply detect
      intro s hs
      have z := vanish s hs 1 deg (fun all => (Fact.out : p.Prime).not_dvd_one (by simpa using all none))
      simpa only [Polynomial.taylor_coeff_one,Polynomial.derivative_map] using z
    change Q=0
    ext e
    rw [Polynomial.coeff_zero]
    by_cases pe : p ∣ e
    · have all (i : Option (Fin 2)) : p ∣ (d.optionElim e) i := by cases i <;> simp [pe,powers]
      change (MvPolynomial.coeff d (optionEquivRight k (Fin 2) G)).coeff e = 0
      rw [split_coeff,Singularity.coeff_cleanPart,if_pos all]
    · have eq := congrArg (fun f : Polynomial k => f.coeff e)
        (Polynomial.expand_contract p deriv (Fact.out : p.Prime).ne_zero)
      simpa only [Polynomial.coeff_expand (Fact.out : p.Prime).pos,if_neg pe] using eq.symm
  · apply detect
    intro s hs
    have z := vanish s hs 0 (by omega) (fun all => powers fun i => by simpa using all (some i))
    simpa only [Polynomial.taylor_coeff_zero] using z

private theorem map_hasse (φ : k →+* K) (Q : Polynomial k) (e : ℕ) :
    (Polynomial.hasseDeriv e Q).map φ = Polynomial.hasseDeriv e (Q.map φ) := by
  ext i
  simp only [Polynomial.coeff_map,Polynomial.hasseDeriv_coeff,map_mul,map_natCast]

private def lineJet (F : Plane k) (v : Option (Fin 2) →₀ ℕ) : Polynomial k :=
  Polynomial.hasseDeriv (v none) (MvPolynomial.coeff v.some F)

private def lineJetIndices (p b : ℕ) : Set (Option (Fin 2) →₀ ℕ) :=
  {v | v.degree < b ∧ v ∉ Set.range (fun w : Option (Fin 2) →₀ ℕ => p • w)}

/-- A generator of the ideal of all low-degree Taylor coefficients that
survive preparation on the polynomial family of germs along the line. -/
def lineOrderPolynomial (p : ℕ) (F : Plane k) (b : ℕ) : Polynomial k :=
  Submodule.IsPrincipal.generator (Ideal.span (lineJet F '' lineJetIndices p b))

/-- One equation over the ground field cuts out the order-at-least-b
points of an algebraic chart along its affine line after arbitrary
perfect field extensions. -/
theorem algebraic_line_order_equation (p : ℕ) [Fact p.Prime] (F : Plane k) (b : ℕ) :
    ∀ (L : Type v) [Field L] [CharP L p] [PerfectField L] (φ : k →+* L) (s : L),
      (b : ℕ∞) ≤ (prepared p (lineGerm φ s F)).order ↔ (lineOrderPolynomial p F b).eval₂ φ s = 0 := by
  classical
  let I := Ideal.span (lineJet F '' lineJetIndices p b)
  let D := lineOrderPolynomial p F b
  intro L _ _ _ φ s
  change _ ↔ D.eval₂ φ s = 0
  let ev := Polynomial.eval₂RingHom φ s
  have eq (v : Option (Fin 2) →₀ ℕ) (off : v ∈ lineJetIndices p b) : ev (lineJet F v) =
      MvPowerSeries.coeff v (prepared p (lineGerm φ s F)) := by
    rw [coeff_prepared_off_multiples p _ v off.2]
    conv_rhs => arg 1; rw [← v.optionElim_some]
    rw [line_coeff,Polynomial.taylor_coeff,← map_hasse,Polynomial.eval_map]
    rfl
  have roots : D.eval₂ φ s = 0 ↔ ∀ v ∈ lineJetIndices p b, ev (lineJet F v) = 0 := by
    change D ∈ RingHom.ker ev ↔ _
    rw [← Ideal.span_singleton_le_iff_mem,show Ideal.span {D} = I from Ideal.span_singleton_generator I,
      Ideal.span_le,Set.image_subset_iff]
    rfl
  rw [roots]
  refine ⟨fun high v bd => (eq v bd).trans (MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast bd.1) high)),?_⟩
  intro zeros
  apply MvPowerSeries.le_order
  intro v low
  by_cases mult : v ∈ Set.range (fun w : Option (Fin 2) →₀ ℕ => p • w)
  · obtain ⟨w,rfl⟩ := mult
    exact coeff_prepared_multiple p _ w
  · have bd : v ∈ lineJetIndices p b := ⟨by exact_mod_cast low,mult⟩
    exact (eq v bd).symm.trans (zeros v bd)

/-- Along any affine line of a polynomial threefold cover, either a
single polynomial shift attains the required order along the entire
line ideal, or one nonzero polynomial defines precisely the remaining
geometric points. In particular the latter case is uniformly finite. -/
theorem algebraic_line_center_or_finite (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (F : Plane k) (b n : ℕ) (bound : n ≤ b) (gap : n < b ∨ ¬p ∣ b-1) :
    (∃ T : Plane k, F+T^p ∈ MvPolynomial.idealOfVars (Fin 2) (Polynomial k)^n) ∨
      ∃ D : Polynomial k, D ≠ 0 ∧ ∀ (L : Type v) [Field L] [CharP L p] [PerfectField L] (φ : k →+* L) (s : L),
        (b : ℕ∞) ≤ (prepared p (lineGerm φ s F)).order ↔ D.eval₂ φ s = 0 := by
  classical
  let D := lineOrderPolynomial p F b
  by_cases nz : D ≠ 0
  · exact Or.inr ⟨D,nz,algebraic_line_order_equation p F b⟩
  left
  let L := AlgebraicClosure k
  have z : lineOrderPolynomial p F b = 0 := Classical.not_not.mp nz
  exact algebraic_center_of_persistent_line p (algebraMap k L) F b n bound gap Set.univ Set.infinite_univ
    (fun s _ => (algebraic_line_order_equation p F b L (algebraMap k L) s).mpr (by simp [z]))

end Resolution.Inseparable
