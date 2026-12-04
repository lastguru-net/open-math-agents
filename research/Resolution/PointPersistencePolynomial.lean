import research.Resolution.NondivisiblePointOrder

/-! A univariate polynomial over the ground field detects the entire locus
of persistent weighted point transforms on a parametrized exceptional line. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries PointTransform
universe u v
variable {k : Type u} [Field k]
private abbrev S (K : Type*) [Field K] := MvPowerSeries (Fin 3) K
private abbrev P (K : Type*) [CommRing K] := MvPolynomial (Fin 3) K

private def paramShear (j : Fin 3) (a : Fin 3 → Polynomial k) :
    P k →+* P (Polynomial k) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
    fun i => if i=j then MvPolynomial.X j else MvPolynomial.X i+MvPolynomial.C (a i)*MvPolynomial.X j

private theorem specialize_shear {K : Type v} [Field K] (φ : k →+* K) (s : K) (j : Fin 3)
    (a : Fin 3 → Polynomial k) (H : P k) :
    let ev := Polynomial.eval₂RingHom φ s
    MvPolynomial.map ev (paramShear j a H) = shearPoly j (ev ∘ a) (MvPolynomial.map φ H) := by
  dsimp only
  induction H using MvPolynomial.induction_on with
  | C c => simp [paramShear,shearPoly]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i ih =>
    simp only [map_mul,MvPolynomial.map_X,ih]
    by_cases ij : i=j <;> simp [paramShear,shearPoly,ij]

private theorem shear_truncated_coeff (h : S k) (j : Fin 3) (a : Fin 3 → k)
    (n : ℕ) (d : Fin 3 →₀ ℕ) (deg : d.degree < n) :
    MvPolynomial.coeff d (shearPoly j a (truncTotal n h)) = coeff d (subst (shearVariable j a) h) := by
  have tail : (n : ℕ∞) ≤ (h-(truncTotal n h : S k)).order := by
    apply le_order
    intro e he
    have small : e.degree < n := by exact_mod_cast he
    rw [map_sub,MvPolynomial.coeff_coe,coeff_truncTotal h small,sub_self]
  have small : (d.degree : ℕ∞) < (subst (shearVariable j a) (h-(truncTotal n h : S k))).order := by
    rw [order_shear]; exact lt_of_lt_of_le (by exact_mod_cast deg) tail
  have eq := coeff_of_lt_order small
  rw [subst_sub (shear_hasSubst j a),← coe_shearPoly,map_sub,MvPolynomial.coeff_coe,sub_eq_zero] at eq
  exact eq.symm

private theorem trunc_map {K : Type v} [Field K] (φ : k →+* K) (h : S k) (n : ℕ) :
    truncTotal n (MvPowerSeries.map φ h) = MvPolynomial.map φ (truncTotal n h) := by
  ext d
  rw [MvPolynomial.coeff_map]
  by_cases small : d.degree < n
  · rw [coeff_truncTotal _ small,coeff_truncTotal _ small,coeff_map]
  · simp [coeff_truncTotal_eq_zero _ (Nat.le_of_not_gt small)]

/-- On any polynomially parametrized family in a point chart, membership
in the order-at-least-b locus is a single polynomial equation over k.
It tests actual prepared transforms over all perfect field extensions. -/
theorem exists_persistence_polynomial (p : ℕ) [Fact p.Prime]
    (j : Fin 3) (a : Fin 3 → Polynomial k) (h : S k) (n b : ℕ) (divisible : p ∣ n) :
    ∃ D : Polynomial k, ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K] (φ : k →+* K) (s : K)
      (g : S K), subst (pointVariable j ((Polynomial.eval₂RingHom φ s) ∘ a)) (MvPowerSeries.map φ h) = X j^n*g →
      ((b : ℕ∞) ≤ (prepared p g).order ↔ D.eval₂ φ s = 0) := by
  classical
  let H := paramShear j a (truncTotal (n+b) h)
  let bad (d : Fin 3 →₀ ℕ) : Prop := d ∉ Set.range (fun e : Fin 3 →₀ ℕ => p • e) ∧ 2*d.degree < n+b+d j
  let I : Ideal (Polynomial k) := Ideal.span ((fun d => MvPolynomial.coeff d H) '' {d | bad d})
  let D := Submodule.IsPrincipal.generator I
  refine ⟨D,fun K _ _ _ φ s g pull => ?_⟩
  let ev := Polynomial.eval₂RingHom φ s
  let A := ev ∘ a
  have zero (d : Fin 3 →₀ ℕ) (bd : bad d) : ev (MvPolynomial.coeff d H) =
      coeff d (prepared p (subst (shearVariable j A) (MvPowerSeries.map φ h))) := by
    have dj := Finsupp.le_degree j d
    have deg : d.degree < n+b := by have lt := bd.2; omega
    rw [coeff_prepared_off_multiples p _ d bd.1,← shear_truncated_coeff _ j A (n+b) d deg,trunc_map]
    change ev (MvPolynomial.coeff d H) = MvPolynomial.coeff d (shearPoly j A _)
    rw [← MvPolynomial.coeff_map]
    exact congrArg (MvPolynomial.coeff d) (specialize_shear φ s j a _)
  have roots : D.eval₂ φ s = 0 ↔ ∀ d, bad d → ev (MvPolynomial.coeff d H) = 0 := by
    change D ∈ RingHom.ker ev ↔ _
    rw [← Ideal.span_singleton_le_iff_mem,show Ideal.span {D} = I from Ideal.span_singleton_generator I,
      Ideal.span_le,Set.image_subset_iff]
    rfl
  rw [roots,prepared_point_division_iff p divisible j A _ g b pull]
  constructor
  · intro high d bd
    rw [zero d bd]
    exact by_contra fun nz => (Nat.not_le_of_gt bd.2) (high d nz)
  · intro equations d nz
    by_contra! lt
    have outside : d ∉ Set.range (fun e : Fin 3 →₀ ℕ => p • e) := by
      rintro ⟨e,rfl⟩
      exact nz (coeff_prepared_multiple p _ e)
    have bd : bad d := ⟨outside,lt⟩
    exact nz ((zero d bd).symm.trans (equations d bd))

/-- A parametrized line is either everywhere persistent over every perfect
extension, or has only finitely many persistent parameters, bounded
uniformly for all perfect extensions. Every parameter has an actual chart. -/
theorem persistence_line_all_or_finite (p : ℕ) [Fact p.Prime]
    (j : Fin 3) (a : Fin 3 → Polynomial k) (h : S k) (n b : ℕ) (divisible : p ∣ n)
    (enough : (n : ℕ∞) ≤ h.order) :
    (∀ (K : Type v) [Field K] [CharP K p] [PerfectField K] (φ : k →+* K) (s : K),
      ∃ g : S K, subst (pointVariable j ((Polynomial.eval₂RingHom φ s) ∘ a)) (MvPowerSeries.map φ h) = X j^n*g ∧
        (b : ℕ∞) ≤ (prepared p g).order) ∨
    ∃ B : ℕ, ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K] (φ : k →+* K),
      ∃ points : Finset K, points.card ≤ B ∧ ∀ s : K,
        ∃ g : S K, subst (pointVariable j ((Polynomial.eval₂RingHom φ s) ∘ a)) (MvPowerSeries.map φ h) = X j^n*g ∧
          ((b : ℕ∞) ≤ (prepared p g).order ↔ s ∈ points) := by
  classical
  obtain ⟨D,equation⟩ := exists_persistence_polynomial.{u,v} p j a h n b divisible
  have chart (K : Type v) [Field K] (φ : k →+* K) (s : K) :=
    exists_point_transform j ((Polynomial.eval₂RingHom φ s) ∘ a) (MvPowerSeries.map φ h) n
      ((order_map_field φ h).symm ▸ enough)
  by_cases z : D=0
  · left
    intro K _ _ _ φ s
    obtain ⟨g,pull⟩ := chart K φ s
    exact ⟨g,pull,(equation K φ s g pull).mpr (by simp [z])⟩
  right
  refine ⟨D.natDegree,fun K _ _ _ φ => ?_⟩
  have nz := (Polynomial.map_ne_zero_iff φ.injective).mpr z
  refine ⟨(D.map φ).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le),fun s => ?_⟩
  obtain ⟨g,pull⟩ := chart K φ s
  refine ⟨g,pull,?_⟩
  rw [equation K φ s g pull,Multiset.mem_toFinset,Polynomial.mem_roots nz]
  simp only [Polynomial.IsRoot,Polynomial.eval_map]

end Resolution.Inseparable
