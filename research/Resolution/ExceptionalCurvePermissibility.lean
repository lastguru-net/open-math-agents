import research.Resolution.MixedCoverCurveOrdinate
import research.Resolution.GenericCurveOrderCriterion

/-! A persistent height-two exceptional curve on a borderline cover
is a regular formal graph. The coefficients satisfy the ordinary
ideal-power conditions for blowing up the curve, including its ordinate. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]
local notation "S" => TernarySeries k
local notation:max "Base" i:arg => MvPowerSeries {l : Fin 3 // l≠i} k

theorem graph_curve_coordinates (i j : Fin 3) (ij : i≠j) (b : Base i) (origin : constantCoeff b=0) :
    ∃ E : S ≃ₐ[k] S, (coordinateCurveIdeal k).map E.toRingHom=Ideal.span {X j,X i+transverseBase i b} := by
  let u := Equiv.swap (0:Fin 3) j
  let e := u.trans (Equiv.swap (u 1) i)
  have zero : u 0=j := Equiv.swap_apply_left _ _
  have ne : j≠u 1 := by rw [← zero]; exact u.injective.ne (by decide)
  have ej : e 0=j := by change Equiv.swap (u 1) i (u 0)=_; rw [zero,Equiv.swap_apply_of_ne_of_ne ne ij.symm]
  have ei : e 1=i := Equiv.swap_apply_left _ _
  obtain ⟨T,act,_⟩ := exists_section_translation i b ((transverseBase_constant i b).trans origin)
  let v (l : Fin 3) := if l=i then X i+transverseBase i b else X l
  have hv : HasSubst v := hasSubst_of_constantCoeff_zero (by intro l; by_cases eq : l=i <;> simp [v,eq,transverseBase_constant,origin])
  let E := (renameEquiv k e).trans T
  have coord (l : Fin 3) : E (X l)=v (e l) := by
    change T (rename e (X l))=_
    rw [rename_X,act]; exact subst_X hv _
  refine ⟨E,?_⟩
  rw [coordinateCurveIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  change Ideal.span {E (X 0),E (X 1)}=_
  rw [coord,coord,ej,ei,show v j=X j from if_neg ij.symm,show v i=X i+transverseBase i b from if_pos rfl]

theorem graph_curve_powers (i j : Fin 3) (ij : i≠j) (b : Base i) (origin : constantCoeff b=0) :
    let I := (Ideal.span {X j,X i+transverseBase i b} : Ideal S)
    Nonempty ((S ⧸ I) ≃+* PowerSeries k) ∧
      ∀ n : ℕ, ∀ {s a : S}, s ∉ I → s*a∈I^n → a∈I^n := by
  obtain ⟨E,mapI⟩ := graph_curve_coordinates i j ij b origin
  let I := (Ideal.span {X j,X i+transverseBase i b} : Ideal S)
  let J := coordinateCurveIdeal k
  let e := E.toRingEquiv
  have eq : I=J.map e.toRingHom := mapI.symm
  let iso := Ideal.quotientEquiv J I e eq
  refine ⟨⟨iso.symm.trans (coordinateCurveQuotient (k := k))⟩,?_⟩
  intro n s a out high
  have away : e.symm s∉J := fun h => out (eq.ge ((Ideal.symm_apply_mem_of_equiv_iff (f := e)).mp h))
  have transfer (x : S) : e.symm x∈J^n ↔ x∈I^n := by
    rw [Ideal.symm_apply_mem_of_equiv_iff,Ideal.map_pow,eq]
    rfl
  apply (transfer a).mp
  exact coordinateCurveIdeal_cancel n away ((map_mul e.symm s a) ▸ (transfer (s*a)).mpr high)

local instance {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] (t : A) :
    (LocalPolynomialOrder.center P t).IsPrime := Ideal.comap_isPrime (Polynomial.evalRingHom t) P

private theorem local_power_congr {A : Type*} [CommRing A] (Q J : Ideal A) [Q.IsPrime] [J.IsPrime]
    (eq : Q=J) (f : A) (n : ℕ) (h : algebraMap A (Localization.AtPrime Q) f∈(maximalIdeal (Localization.AtPrime Q))^n) :
    algebraMap A (Localization.AtPrime J) f∈(maximalIdeal (Localization.AtPrime J))^n := by
  subst J; exact h

open Polynomial in
private theorem ordinary_powers_of_local_center {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime]
    (cancel : ∀ n : ℕ, ∀ {s a : A}, s∉P → s*a∈P^n → a∈P^n)
    (t : A) (f : A[X]) (n : ℕ)
    (high : algebraMap _ (Localization.AtPrime (LocalPolynomialOrder.center P t)) f ∈
      (maximalIdeal (Localization.AtPrime (LocalPolynomialOrder.center P t)))^n) :
    ∀ i, (taylor t f).coeff i ∈ P^(n-i) := by
  let e := (taylorEquiv t).toRingEquiv
  let J := LocalPolynomialOrder.center P t
  let J₀ := P.comap (evalRingHom (0:A))
  have cmp : J₀.comap e.toRingHom=J := by
    ext x; change (taylor t x).eval 0∈P ↔ x.eval t∈P; rw [taylor_eval,zero_add]
  have mapped : J.map e.toRingHom=J₀ := by rw [← cmp,Ideal.map_comap_of_surjective e.toRingHom e.surjective]
  apply (LocalPolynomialOrder.mem_local_center_pow_of_saturated P cancel n (taylor t f)).mp
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal J (Localization.AtPrime J),← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff J.primeCompl] at high
  change algebraMap _ (Localization.AtPrime J₀) (e f) ∈ (maximalIdeal (Localization.AtPrime J₀))^n
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal J₀ (Localization.AtPrime J₀),← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff J₀.primeCompl]
  obtain ⟨s,out,hs⟩ := high
  have ne : e s∉J₀ := fun h => out (cmp ▸ (show s∈J₀.comap e.toRingHom from h))
  have mem := Ideal.mem_map_of_mem e.toRingHom hs
  rw [Ideal.map_pow,show (LocalPolynomialOrder.center P t).map e.toRingHom=J₀ from mapped] at mem
  exact ⟨e s,ne,(map_mul e s f) ▸ mem⟩

/-- Local order on a regular graph gives ordinary ideal-power conditions
for both coefficients after lifting the ordinate from the curve. -/
theorem mixed_cover_powers_on_graph (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : Fin 3) (ij : i≠j) (b : Base i) (zero : constantCoeff b=0) (g F : S)
    (Q : Ideal (Polynomial S)) [Q.IsPrime] (base : Q.comap Polynomial.C=Ideal.span {X j,X i+transverseBase i b})
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g F) ∈ (maximalIdeal (Localization.AtPrime Q))^p) :
    let P := Q.comap Polynomial.C
    Nonempty ((S ⧸ P) ≃+* PowerSeries k) ∧ ∃ t : S, Q=LocalPolynomialOrder.center P t ∧
      g∈P^(p-1) ∧ t^p-g*t+F∈P^p := by
  intro P
  change P=Ideal.span {X j,X i+transverseBase i b} at base
  obtain ⟨⟨iso⟩,cancel⟩ := graph_curve_powers i j ij b zero
  let e := (Ideal.quotEquivOfEq base).trans iso
  have normal : IsIntegrallyClosed (S ⧸ P) := IsIntegrallyClosed.of_equiv e.symm
  have cp : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have hp := (Fact.out : p.Prime).one_lt
  have linear : Polynomial.C g∈Q := mixed_cover_contact_at_prime p g F Q high [] (by simp; omega)
  obtain ⟨t,center⟩ := mixed_cover_ordinate_on_normal_curve p g F Q linear (Ideal.pow_le_pow_right (by omega : 2≤p) high)
  have cancelP : ∀ n : ℕ, ∀ {s a : S}, s∉P → s*a∈P^n → a∈P^n := base ▸ cancel
  have localized := local_power_congr Q (LocalPolynomialOrder.center P t) center _ p high
  have jets := ordinary_powers_of_local_center P cancelP t (coverPolynomial p g F) p localized
  have shift : Polynomial.taylor t (coverPolynomial p g F)=coverPolynomial p g (t^p-g*t+F) := by
    simp only [coverPolynomial,map_add,map_sub,Polynomial.taylor_X_pow,Polynomial.taylor_mul,
      Polynomial.taylor_C,Polynomial.taylor_X,add_pow_char,← map_pow,map_add,map_sub,map_mul]
    ring
  rw [shift] at jets
  let c := t^p-g*t+F
  change ∀ n, (coverPolynomial p g c).coeff n∈P^(p-n) at jets
  refine ⟨⟨e⟩,t,center,?_,?_⟩
  · simpa [coverPolynomial,Polynomial.coeff_X_pow,show 1≠p by omega] using jets 1
  · change c∈P^p
    simpa [coverPolynomial,Polynomial.coeff_X_pow,show 0≠p by omega] using jets 0

/-- At every persistent order-p prime over an exceptional curve, the
ordinate is a formal function on the regular graph, the base quotient is
a one-variable formal series ring, and the graph is a permissible center. -/
theorem persistent_exceptional_curve_permissible (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : Fin 3) (ij : i≠j) (a : Base i) (M g F : S) (ord : M.order=(p-1:ℕ))
    (div : sectionPull i j a M=X j^(p-1)*g) (same : g.order=(p-1:ℕ)) :
    ∃ b : Base i, constantCoeff b=0 ∧ ∀ (Q : Ideal (Polynomial S)) [Q.IsPrime],
      (Q.comap Polynomial.C).height≤2 → Polynomial.C (X j)∈Q →
      algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g F) ∈ (maximalIdeal (Localization.AtPrime Q))^p →
      let P := Q.comap Polynomial.C
      P=Ideal.span {X j,X i+transverseBase i b} ∧ Nonempty ((S ⧸ P) ≃+* PowerSeries k) ∧
        ∃ t : S, Q=LocalPolynomialOrder.center P t ∧ g∈P^(p-1) ∧ t^p-g*t+F∈P^p := by
  obtain ⟨b,zero,all⟩ := persistent_mixed_cover_prime_graph p i j ij a M g F ord div same
  refine ⟨b,zero,?_⟩
  intro Q prime height exc high P
  have base : P=Ideal.span {X j,X i+transverseBase i b} := all Q height exc high
  exact ⟨base,mixed_cover_powers_on_graph p i j ij b zero g F Q base high⟩

end Resolution.ArtinSchreier
