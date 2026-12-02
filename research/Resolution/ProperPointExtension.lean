import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! Extending a field-valued point of a proper scheme over a domain. A single
nonzero ideal controls every normal local extension inside the algebraic
field extension. -/

/- A primitive polynomial relation forces a rational function or its inverse
to be regular in a normal local ring. This lets one control chart generators
after principalizing the coefficient ideals on a modification of the base. -/
noncomputable section LipmanPrimitiveRelation
namespace Resolution.Lipman
open Polynomial
variable {K : Type*} [Field K] (R : Subring K) [IsIntegrallyClosedIn R K] [IsLocalRing R]

omit [IsIntegrallyClosedIn R K] [IsLocalRing R] in
private lemma eval_mem_overring (p : R[X]) {V : Subring K} (h : R ≤ V) {t : K} (ht : t ∈ V) :
    p.eval₂ R.subtype t ∈ V := by
  rw [eval₂_eq_sum, Polynomial.sum]
  exact V.sum_mem fun j _ => V.mul_mem (h (p.coeff j).property) (V.pow_mem ht j)

omit [IsIntegrallyClosedIn R K] [IsLocalRing R] in
private lemma mem_of_unit_mul_mem (r : R) (hr : IsUnit r) {t : K} (h : (r : K) * t ∈ R) : t ∈ R := by
  obtain ⟨u,rfl⟩ := hr
  convert R.mul_mem ((u⁻¹ : Rˣ).val.property) h using 1
  rw [← mul_assoc, ← R.coe_mul]
  simp

theorem mem_or_inv_mem_of_laurent_relation {t : K} (ht : t ≠ 0)
    (P Q : R[X]) (c : R) (hc : IsUnit c)
    (rel : t * P.eval₂ R.subtype t + (c : K) + t⁻¹ * Q.eval₂ R.subtype t⁻¹ = 0) :
    t ∈ R ∨ t⁻¹ ∈ R := by
  let p := P.eval₂ R.subtype t
  let q := Q.eval₂ R.subtype t⁻¹
  let a := t * p
  let b := t⁻¹ * q
  have hab : a + b = -(c : K) := by change t * p + t⁻¹ * q = -_; linear_combination rel
  have test (V : ValuationSubring K) (le : R ≤ V.toSubring) : a ∈ V ∧ b ∈ V ∧ p ∈ V ∧ q ∈ V := by
    have hc' : -(c : K) ∈ V := V.toSubring.neg_mem (le c.property)
    rcases V.mem_or_inv_mem t with H | H
    · have hp := eval_mem_overring R P le H
      have ha := V.toSubring.mul_mem H hp
      have hb : b ∈ V := by rw [show b = -(c : K) - a by linear_combination hab]; exact V.toSubring.sub_mem hc' ha
      have hq : q = t * b := by simp [b,ht]
      exact ⟨ha,hb,hp,hq ▸ V.toSubring.mul_mem H hb⟩
    · have hq := eval_mem_overring R Q le H
      have hb := V.toSubring.mul_mem H hq
      have ha : a ∈ V := by rw [show a = -(c : K) - b by linear_combination hab]; exact V.toSubring.sub_mem hc' hb
      have hp : p = t⁻¹ * a := by simp [a,ht]
      exact ⟨ha,hb,hp ▸ V.toSubring.mul_mem H ha,hq⟩
  have mem (x : K) (H : ∀ V : ValuationSubring K, R ≤ V.toSubring → x ∈ V) : x ∈ R := by
    by_contra hn
    obtain ⟨V,le,hn'⟩ := R.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
    exact hn' (H V le)
  let a' : R := ⟨a,mem a fun V le => (test V le).1⟩
  let b' : R := ⟨b,mem b fun V le => (test V le).2.1⟩
  have e : a' + b' = -c := Subtype.ext hab
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (e ▸ hc.neg : IsUnit (a' + b')) with ha | hb
  · right
    apply mem_of_unit_mul_mem R a' ha
    have : p ∈ R := mem p fun V le => (test V le).2.2.1
    convert this using 1
    change t * p * t⁻¹ = p
    field_simp
  · left
    apply mem_of_unit_mul_mem R b' hb
    have : q ∈ R := mem q fun V le => (test V le).2.2.2
    convert this using 1
    change t⁻¹ * q * t = q
    field_simp

end Resolution.Lipman
end LipmanPrimitiveRelation

/- A chart test using a coefficient of a polynomial relation in any degree. -/
noncomputable section LipmanPrimitivePolynomial
namespace Resolution.Lipman
open Polynomial
variable {K : Type*} [Field K] (R : Subring K)

private lemma eval_divX (p : R[X]) (t : K) :
    p.eval₂ R.subtype t = t * p.divX.eval₂ R.subtype t + (p.coeff 0 : K) := by
  simpa only [eval₂_add,eval₂_mul,eval₂_X,eval₂_C,Subring.coe_subtype] using congrArg (Polynomial.eval₂ R.subtype t) (X_mul_divX_add p).symm

private lemma split_eval_at (p : R[X]) (t : K) (ht : t ≠ 0) (i : ℕ) :
    ∃ P Q : R[X], p.eval₂ R.subtype t =
      t ^ i * (t * P.eval₂ R.subtype t + (p.coeff i : K) + t⁻¹ * Q.eval₂ R.subtype t⁻¹) := by
  induction i generalizing p with
  | zero =>
    exact ⟨p.divX,0,by simpa using eval_divX R p t⟩
  | succ i ih =>
    obtain ⟨P,Q,H⟩ := ih p.divX
    refine ⟨P,Q + C (p.coeff 0) * X^i,?_⟩
    rw [eval_divX R p t,H,coeff_divX]
    simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,Subring.coe_subtype,pow_succ,inv_pow]
    field_simp
    ring

/-- A root in the fraction field of a normal local ring lies on one of the
two affine charts of the projective line if a coefficient of its equation
is a unit. The unit coefficient may be in the middle of the polynomial. -/
theorem mem_or_inv_mem_of_unit_coeff [IsIntegrallyClosedIn R K] [IsLocalRing R]
    {t : K} (p : R[X]) (h : p.eval₂ R.subtype t = 0) (i : ℕ) (hu : IsUnit (p.coeff i)) :
    t ∈ R ∨ t⁻¹ ∈ R := by
  by_cases ht : t = 0
  · exact Or.inl (ht ▸ R.zero_mem)
  obtain ⟨P,Q,H⟩ := split_eval_at R p t ht i
  exact mem_or_inv_mem_of_laurent_relation R ht P Q (p.coeff i) hu
    ((mul_eq_zero.mp (H.symm.trans h)).resolve_left (pow_ne_zero _ ht))

end Resolution.Lipman
end LipmanPrimitivePolynomial

/- Making the ideal of coefficients principal suffices to decide regularity
of a chart generator in a dominating valuation ring. -/
noncomputable section LipmanCoefficientIdeal
namespace Resolution.Lipman
open Polynomial IsLocalRing
variable {K : Type*} [Field K]

theorem mem_or_inv_mem_of_principal_content (R : Subring K) [IsIntegrallyClosedIn R K]
    [IsLocalRing R] {t : K} (p : R[X]) (hp : p ≠ 0) (root : p.eval₂ R.subtype t = 0)
    (pr : p.contentIdeal.IsPrincipal) : t ∈ R ∨ t⁻¹ ∈ R := by
  obtain ⟨q,hq⟩ := pr.contentIdeal_generator_dvd
  let d := pr.generator
  have hd : d ≠ 0 := by
    intro eq
    exact hp (by simpa only [show pr.generator = 0 from eq, C_0, zero_mul] using hq)
  have hdK : (d : K) ≠ 0 := fun h => hd (Subtype.ext h)
  have root' : q.eval₂ R.subtype t = 0 := by
    rw [hq,eval₂_mul,eval₂_C] at root
    exact (mul_eq_zero.mp root).resolve_left hdK
  have hmem : d ∈ (Ideal.span {d}) * q.contentIdeal := by
    have H := (C d).contentIdeal_mul_le_mul_contentIdeal q
    rw [contentIdeal_C, ← hq] at H
    exact H (Submodule.IsPrincipal.generator_mem p.contentIdeal)
  obtain ⟨u,hu,heu⟩ := Ideal.mem_span_singleton_mul.mp hmem
  have u1 : u = 1 := mul_left_cancel₀ hd (heu.trans (mul_one d).symm)
  have H : ∃ i, IsUnit (q.coeff i) := by
    by_contra! h
    have le : q.contentIdeal ≤ maximalIdeal R := by
      rw [contentIdeal_def,Ideal.span_le]
      intro r hr
      obtain ⟨i,_,rfl⟩ := Polynomial.mem_coeffs_iff.mp hr
      exact h i
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr (le (u1 ▸ hu)))
  obtain ⟨i,hi⟩ := H
  exact mem_or_inv_mem_of_unit_coeff R q root' i hi

theorem mem_of_comparable_of_domination (R V : LocalSubring K) (dom : R ≤ V) {t : K}
    (comp : t ∈ R.toSubring ∨ t⁻¹ ∈ R.toSubring) (hv : t ∈ V.toSubring) : t ∈ R.toSubring := by
  rcases comp with H | h
  · exact H
  by_cases ht : t = 0
  · exact ht ▸ R.toSubring.zero_mem
  let a : R.toSubring := ⟨t⁻¹,h⟩
  have un : IsUnit (Subring.inclusion dom.1 a) := isUnit_iff_exists_inv.mpr
    ⟨⟨t,hv⟩,Subtype.ext (inv_mul_cancel₀ ht)⟩
  obtain ⟨u,hu⟩ := dom.2.1 a un
  have eq : t⁻¹ * (((u⁻¹ : R.toSubringˣ).val : R.toSubring) : K) = 1 := by
    change (a : K) * _ = 1
    rw [← hu, ← R.toSubring.coe_mul]
    simp
  have e : (((u⁻¹ : R.toSubringˣ).val : R.toSubring) : K) = t := by
    field_simp at eq
    exact eq
  exact e ▸ (u⁻¹ : R.toSubringˣ).val.property

/-- After principalizing the coefficient ideal on the base, its normal upper
model has every chart generator seen by a dominating valuation. -/
theorem mem_of_principal_content_at_valuation {A : Type*} [CommRing A]
    (R : LocalSubring K) [IsIntegrallyClosedIn R.toSubring K] (f : A →+* R.toSubring)
    (p : A[X]) (hp : p.map f ≠ 0) (t : K) (root : (p.map f).eval₂ R.toSubring.subtype t = 0)
    (pr : (p.contentIdeal.map f).IsPrincipal) (V : ValuationSubring K) (dom : R ≤ V.toLocalSubring)
    (h : t ∈ V) : t ∈ R.toSubring := by
  apply mem_of_comparable_of_domination R V.toLocalSubring dom _ h
  apply mem_or_inv_mem_of_principal_content R.toSubring (p.map f) hp root
  rwa [contentIdeal_map_eq_map_contentIdeal]

end Resolution.Lipman
end LipmanCoefficientIdeal

/- Simultaneous control of finitely many algebraic chart generators by a
single nonzero ideal in the base ring. -/
noncomputable section LipmanChartDenominators
namespace Resolution.Lipman
open Polynomial IsLocalRing
open scoped nonZeroDivisors

private theorem isPrincipal_of_local_product {D : Type*} [CommRing D] [IsDomain D] [IsLocalRing D]
    (I J : Ideal D) (hne : I * J ≠ 0) (h : (I * J).IsPrincipal) : I.IsPrincipal := by
  obtain ⟨d,hd⟩ := h.principal
  have d0 : d ≠ 0 := by rintro rfl; exact hne (by simpa using hd)
  have finite : {M : Ideal D | M.IsMaximal}.Finite := (Set.finite_singleton (maximalIdeal D)).subset
    (fun M hm => eq_maximalIdeal hm)
  apply Ideal.IsPrincipal.of_finite_maximals_of_isUnit finite
  have eq : ((I : FractionalIdeal D⁰ (FractionRing D)) * (J : FractionalIdeal D⁰ (FractionRing D))) =
      FractionalIdeal.spanSingleton D⁰ (algebraMap D (FractionRing D) d) := by
    rw [← FractionalIdeal.coeIdeal_mul,hd,FractionalIdeal.coeIdeal_span_singleton]
  have u := (toPrincipalIdeal D (FractionRing D) (Units.mk0 (algebraMap D (FractionRing D) d)
    (by simpa only [map_zero] using (IsFractionRing.injective D (FractionRing D)).ne d0))).isUnit
  simp only [coe_toPrincipalIdeal,Units.val_mk0] at u
  rw [← eq] at u
  exact isUnit_of_mul_isUnit_left u

/-- For any finite family of algebraic rational functions, there is one
finitely generated nonzero ideal on the base such that, after making it
principal, each generator regular in a dominating valuation is already
regular in the normal local ring. -/
theorem exists_chart_coefficient_ideal {A L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field L] [Algebra A L] (inj : Function.Injective (algebraMap A L)) (s : Finset L)
    (alg : ∀ t ∈ s, IsAlgebraic A t) : ∃ J : Ideal A, J ≠ 0 ∧ J.FG ∧
      ∀ (R : LocalSubring L) [IsIntegrallyClosedIn R.toSubring L]
        (f : A →+* R.toSubring), R.toSubring.subtype.comp f = algebraMap A L →
        (J.map f).IsPrincipal → ∀ (V : ValuationSubring L), R ≤ V.toLocalSubring →
        ∀ t ∈ s, t ∈ V → t ∈ R.toSubring := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,IsNoetherian.noetherian _,by simp⟩
  | @insert t s ht IH =>
    obtain ⟨p,hp,root⟩ := alg t (Finset.mem_insert_self _ _)
    obtain ⟨J,hJ,_,HJ⟩ := IH (fun x hx => alg x (Finset.mem_insert_of_mem hx))
    let I := p.contentIdeal
    have hI : I ≠ 0 := fun h => hp ((contentIdeal_eq_bot_iff p).mp h)
    refine ⟨I * J,mul_ne_zero hI hJ,IsNoetherian.noetherian _,?_⟩
    intro R _ f eq pr V dom x hx hv
    have hf : Function.Injective f := by
      apply Function.Injective.of_comp (f := R.toSubring.subtype)
      exact show Function.Injective (R.toSubring.subtype.comp f) from eq ▸ inj
    rw [Ideal.map_mul] at pr
    have hn (T : Ideal A) (hn : T ≠ 0) : T.map f ≠ 0 := by
      intro h
      apply hn
      exact bot_unique (((Ideal.map_eq_bot_iff_le_ker f).mp h).trans ((RingHom.injective_iff_ker_eq_bot f).mp hf).le)
    have hn' := mul_ne_zero (hn I hI) (hn J hJ)
    rcases Finset.mem_insert.mp hx with rfl | hs
    · apply mem_of_principal_content_at_valuation R f p _ x _ (isPrincipal_of_local_product _ _ hn' pr) V dom hv
      · exact fun hz => hp (Polynomial.map_injective f hf (hz.trans (Polynomial.map_zero f).symm))
      · simpa only [Polynomial.eval₂_map,eq,← Polynomial.aeval_def] using root
    · have hJ' : (J.map f).IsPrincipal := isPrincipal_of_local_product _ (I.map f)
          (by rwa [mul_comm]) (by rwa [mul_comm])
      exact HJ R f eq hJ' V dom x hs hv

end Resolution.Lipman
end LipmanChartDenominators

/- Simultaneous control of arbitrary elements in finitely many affine chart
rings, using a finite generating set in each chart. -/
noncomputable section LipmanFiniteCharts
namespace Resolution.Lipman
variable {A L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field L] [Algebra A L] [Algebra.IsAlgebraic A L]

theorem exists_ideal_for_finite_charts (inj : Function.Injective (algebraMap A L))
    {ι : Type*} [Fintype ι] (D : ι → Type*) [∀ i, CommRing (D i)] [∀ i, Algebra A (D i)]
    [∀ i, Algebra.FiniteType A (D i)] (e : ∀ i, D i →ₐ[A] L) :
    ∃ J : Ideal A, J ≠ 0 ∧ J.FG ∧ ∀ (R : LocalSubring L) [IsIntegrallyClosedIn R.toSubring L]
      (f : A →+* R.toSubring), R.toSubring.subtype.comp f = algebraMap A L →
      (J.map f).IsPrincipal → ∀ (V : ValuationSubring L), R ≤ V.toLocalSubring →
      ∀ i, (∀ a, e i a ∈ V) → ∀ a, e i a ∈ R.toSubring := by
  classical
  choose G hG using fun i => (Algebra.FiniteType.out (R := A) (A := D i))
  let T := Finset.univ.biUnion fun i => (G i).image (e i)
  obtain ⟨J,hn,hfg,H⟩ := exists_chart_coefficient_ideal inj T (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  refine ⟨J,hn,hfg,fun R _ f eq pr V dom i hv a => ?_⟩
  let E : Subalgebra A (D i) :=
    { (R.toSubring.comap (e i).toRingHom) with
      algebraMap_mem' := fun r => by
        change e i (algebraMap A (D i) r) ∈ R.toSubring
        rw [(e i).commutes,← eq]
        exact (f r).property }
  have le : Algebra.adjoin A (G i : Set (D i)) ≤ E := by
    apply Algebra.adjoin_le
    intro x hx
    exact H R f eq pr V dom _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hx⟩) (hv x)
  exact le (hG i ▸ (show a ∈ (⊤ : Subalgebra A (D i)) from trivial))

end Resolution.Lipman
end LipmanFiniteCharts

/- A modification principalizing one coefficient ideal controls all local
extensions of a given field-valued point to a proper scheme over the base. -/
noncomputable section LipmanProperCharts
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
variable {A L : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field L] [Algebra A L] [Algebra.IsAlgebraic A L] {Y : Scheme.{u}}

theorem exists_ideal_extending_proper_point (inj : Function.Injective (algebraMap A L))
    (q : Y ⟶ Spec (.of A)) [IsProper q] (g : Spec (.of L) ⟶ Y)
    (w : (g ≫ q) = Spec.map (CommRingCat.ofHom (algebraMap A L))) :
    ∃ J : Ideal A, J ≠ 0 ∧ J.FG ∧ ∀ (R : LocalSubring L) [IsIntegrallyClosedIn R.toSubring L]
      (f : A →+* R.toSubring), R.toSubring.subtype.comp f = algebraMap A L →
      (J.map f).IsPrincipal → ∃ l : Spec (.of R.toSubring) ⟶ Y,
      (Spec.map (CommRingCat.ofHom R.toSubring.subtype) ≫ l) = g ∧ (l ≫ q) = Spec.map (CommRingCat.ofHom f) := by
  classical
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  let U := Y.affineCover.finiteSubcover
  let T (i : U.I₀) := Γ(U.X i,⊤)
  let c (i : U.I₀) : Spec (T i) ⟶ Y := (U.X i).isoSpec.inv ≫ U.f i
  have (i : U.I₀) : IsOpenImmersion (c i) := inferInstanceAs (IsOpenImmersion ((U.X i).isoSpec.inv ≫ U.f i))
  let b (i : U.I₀) : CommRingCat.of A ⟶ T i := Spec.preimage (c i ≫ q)
  letI (i : U.I₀) : Algebra A (T i) := (b i).hom.toAlgebra
  have (i : U.I₀) : Algebra.FiniteType A (T i) := by
    change (b i).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [show Spec.map (b i) = _ from Spec.map_preimage (c i ≫ q)]
    infer_instance
  let I := {i : U.I₀ // ∃ e : T i ⟶ CommRingCat.of L, (Spec.map e ≫ c i) = g}
  let e (i : I) := i.property.choose
  have chart (i : I) : (Spec.map (e i) ≫ c i.val) = g := i.property.choose_spec
  have eb (i : I) : (b i.val ≫ e i) = CommRingCat.ofHom (algebraMap A L) := by
    apply Spec.map_injective
    rw [Spec.map_comp,show Spec.map (b i.val) = _ from Spec.map_preimage _,← Category.assoc,chart,w]
  let t (i : I) : T i.val →ₐ[A] L := ⟨(e i).hom,fun a => ConcreteCategory.congr_hom (eb i) a⟩
  obtain ⟨J,hn,hfg,H⟩ := exists_ideal_for_finite_charts inj (fun i : I => T i.val) t
  refine ⟨J,hn,hfg,fun R _ f eq pr => ?_⟩
  obtain ⟨V,dom⟩ := R.exists_le_valuationSubring
  let jV := CommRingCat.ofHom (algebraMap V L)
  let fV : A →+* V := (Subring.inclusion dom.1).comp f
  let sq : ValuativeCommSq q := { R := V,K := L,i₁ := g,i₂ := Spec.map (CommRingCat.ofHom fV)
                                  commSq := ⟨by rw [w,← Spec.map_comp]; exact congrArg Spec.map (CommRingCat.hom_ext eq.symm)⟩ }
  have proper : UniversallyClosed q := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at proper
  have : sq.commSq.HasLift := proper.1 sq
  let lV := sq.commSq.lift
  have lvg : (Spec.map jV ≫ lV) = g := sq.commSq.fac_left
  let j := U.idx (lV (closedPoint V))
  have cover : Set.range lV ⊆ Set.range (U.f j) := by
    rintro _ ⟨x,rfl⟩
    exact ((specializes_closedPoint x).map lV.continuous).mem_open (U.f j).opensRange.isOpen (U.covers _)
  let lift := IsOpenImmersion.lift (U.f j) lV cover
  let v : T j ⟶ CommRingCat.of V := Spec.preimage (lift ≫ (U.X j).isoSpec.hom)
  have chartv : (Spec.map v ≫ c j) = lV := by
    simp only [v,c,Spec.map_preimage,Category.assoc,Iso.hom_inv_id_assoc]
    exact IsOpenImmersion.lift_fac ..
  have chartg : (Spec.map (v ≫ jV) ≫ c j) = g := by rw [Spec.map_comp,Category.assoc,chartv,lvg]
  let i : I := ⟨j,⟨v ≫ jV,chartg⟩⟩
  have tv : e i = v ≫ jV := Spec.map_injective ((cancel_mono (c j)).mp ((chart i).trans chartg.symm))
  have reg : ∀ a, e i a ∈ R.toSubring := H R f eq pr V dom i fun a => by
    change e i a ∈ V
    rw [tv]
    exact (v a).property
  let r := (e i).hom.codRestrict R.toSubring reg
  refine ⟨Spec.map (CommRingCat.ofHom r) ≫ c j,?_,?_⟩
  · rw [← Spec.map_comp_assoc]
    exact chart i
  · rw [Category.assoc,← Spec.map_preimage (c j ≫ q),← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    exact (ConcreteCategory.congr_hom (eb i) a).trans (DFunLike.congr_fun eq a).symm

end Resolution.Lipman
end LipmanProperCharts

/- A map from the generic point extends globally if it extends over each
local ring of the source. The target is separated and of finite type locally. -/
noncomputable section LipmanExtendRational
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable {X Y S : Scheme.{u}} [IsIntegral X]

private theorem specializes_partial_map (p : X.PartialMap Y) (x : X) (hx : x ∈ p.domain) :
    (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ p.fromSpecStalkOfMem hx) = p.fromFunctionField := by
  let η := genericPoint X
  have hη : η ∈ p.domain := (genericPoint_specializes x).mem_open p.domain.isOpen hx
  change (_ ≫ p.domain.fromSpecStalkOfMem x hx ≫ p.hom) = (p.domain.fromSpecStalkOfMem η hη ≫ p.hom)
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono p.domain.ι).mp
  simp [η,Scheme.Opens.fromSpecStalkOfMem_ι,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

theorem extend_generic_map_of_local_extensions (sX : X ⟶ S) (sY : Y ⟶ S)
    [LocallyOfFiniteType sY] [Y.IsSeparated] [S.IsSeparated]
    (φ : Spec X.functionField ⟶ Y) (base : (φ ≫ sY) = (X.fromSpecStalk _ ≫ sX))
    (localExt : ∀ x : X, ∃ l : Spec (X.presheaf.stalk x) ⟶ Y,
      (l ≫ sY) = (X.fromSpecStalk x ≫ sX) ∧
      (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l) = φ) :
    ∃ r : X ⟶ Y, (X.fromSpecStalk _ ≫ r) = φ ∧ (r ≫ sY) = sX := by
  let F := Scheme.RationalMap.ofFunctionField sX sY φ base
  have he : F.fromFunctionField = φ := Scheme.RationalMap.fromFunctionField_ofFunctionField ..
  have all : F.domain = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨l,hl,e⟩ := localExt x
    let p := Scheme.PartialMap.ofFromSpecStalk sX sY l hl
    have hx : x ∈ p.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk ..
    refine Scheme.RationalMap.mem_domain.mpr ⟨p,hx,Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
    rw [he,Scheme.RationalMap.fromFunctionField_toRationalMap,← specializes_partial_map p x hx]
    simpa only [p,Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk] using e
  let P := F.toPartialMap
  have hD : P.domain = ⊤ := all
  have iso : IsIso P.domain.ι := by rw [hD]; exact X.topIso.isIso_hom
  let r := inv P.domain.ι ≫ P.hom
  have eq : (X.fromSpecStalk (genericPoint X) ≫ r) = φ := by
    have hg : genericPoint X ∈ P.domain := by rw [hD]; trivial
    have H : (P.domain.fromSpecStalkOfMem _ hg ≫ P.hom) = φ :=
      (congrArg Scheme.RationalMap.fromFunctionField F.toRationalMap_toPartialMap).trans he
    rw [← P.domain.fromSpecStalkOfMem_ι _ hg]
    simpa only [r,Category.assoc,IsIso.hom_inv_id_assoc] using H
  have dom : IsDominant (X.fromSpecStalk (genericPoint X)) := by
    rw [isDominant_iff, denseRange_iff_closure_range, ← Set.univ_subset_iff]
    intro x _
    exact (genericPoint_specializes x).mem_closed isClosed_closure
      (subset_closure ⟨_,Scheme.fromSpecStalk_closedPoint⟩)
  refine ⟨r,eq,ext_of_isDominant (X.fromSpecStalk (genericPoint X)) ?_⟩
  rw [← Category.assoc,eq,base]

end Resolution.Lipman
end LipmanExtendRational

/- Extending proper field-valued points on normal models whose stalks
principalize a fixed nonzero ideal in the base. -/
noncomputable section LipmanProperPointExtension
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
universe u
variable {A L : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field L] [Algebra A L] [Algebra.IsAlgebraic A L] {Y : Scheme.{u}}

private theorem closed_local_range (O : Type u) [CommRing O] [IsLocalRing O] [Algebra O L]
    [IsIntegrallyClosedIn O L] : IsIntegrallyClosedIn (LocalSubring.range (algebraMap O L)).toSubring L := by
  let R := LocalSubring.range (algebraMap O L)
  let h : O →+* R.toSubring := (algebraMap O L).rangeRestrict
  letI : Algebra O R.toSubring := h.toAlgebra
  have : IsScalarTower O R.toSubring L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral O R.toSubring := ⟨fun x => by
    obtain ⟨a,ha⟩ := x.property
    have H : x = algebraMap O R.toSubring a := Subtype.ext ha.symm
    exact H ▸ isIntegral_algebraMap⟩
  apply Subring.isIntegrallyClosedIn_iff.mpr
  intro x hx
  exact isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn O L) |>.2 (isIntegral_trans x hx)

theorem exists_ideal_extending_proper_point_local (inj : Function.Injective (algebraMap A L))
    (q : Y ⟶ Spec (.of A)) [IsProper q] (g : Spec (.of L) ⟶ Y)
    (w : (g ≫ q) = Spec.map (CommRingCat.ofHom (algebraMap A L))) :
    ∃ J : Ideal A, J ≠ 0 ∧ J.FG ∧ ∀ (O : Type u) [CommRing O] [IsLocalRing O] [Algebra O L]
      [IsIntegrallyClosedIn O L] (f : A →+* O), (algebraMap O L).comp f = algebraMap A L →
      (J.map f).IsPrincipal → ∃ l : Spec (.of O) ⟶ Y,
      (Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l) = g ∧ (l ≫ q) = Spec.map (CommRingCat.ofHom f) := by
  obtain ⟨J,hn,hfg,H⟩ := exists_ideal_extending_proper_point inj q g w
  refine ⟨J,hn,hfg,fun O _ _ _ _ f eq pr => ?_⟩
  let R := LocalSubring.range (algebraMap O L)
  have : IsIntegrallyClosedIn R.toSubring L := closed_local_range O
  let h : O →+* R.toSubring := (algebraMap O L).rangeRestrict
  let e : O ≃+* R.toSubring := RingEquiv.ofBijective h ⟨fun _ _ H =>
    (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn O L)).1 (congrArg Subtype.val H),
    (algebraMap O L).rangeRestrict_surjective⟩
  have pr' : (J.map (h.comp f)).IsPrincipal := by rw [← Ideal.map_map]; exact pr.map_ringHom h
  obtain ⟨l,hg,hq⟩ := H R (h.comp f) eq pr'
  refine ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ l,?_,?_⟩
  · rw [← Spec.map_comp_assoc,← hg]
    congr 2
    apply CommRingCat.hom_ext
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  · rw [Category.assoc,hq,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    exact e.symm_apply_apply (f a)

end Resolution.Lipman
end LipmanProperPointExtension

/- Simultaneous extension from a given algebraic field to all normal models
with that function field principalizing the coefficient ideal. -/
noncomputable section LipmanProperModelExtension
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
universe u
variable {A L : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field L] [Algebra A L] [Algebra.IsAlgebraic A L] {Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
theorem exists_ideal_dominating_proper_model (inj : Function.Injective (algebraMap A L))
    (q : Y ⟶ Spec (.of A)) [IsProper q] (g : Spec (.of L) ⟶ Y)
    (w : (g ≫ q) = Spec.map (CommRingCat.ofHom (algebraMap A L))) :
    ∃ J : Ideal A, J ≠ 0 ∧ J.FG ∧ ∀ {X : Scheme.{u}} [IsIntegral X]
      (s : X ⟶ Spec (.of A)) (v : X.functionField ≃+* L),
      (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ X.fromSpecStalk (genericPoint X) ≫ s) =
        Spec.map (CommRingCat.ofHom (algebraMap A L)) →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      (∀ x : X, (J.map (Spec.preimage (X.fromSpecStalk x ≫ s)).hom).IsPrincipal) →
      ∃ r : X ⟶ Y, (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ X.fromSpecStalk (genericPoint X) ≫ r) = g ∧ (r ≫ q) = s := by
  obtain ⟨J,ne,fg,localH⟩ := exists_ideal_extending_proper_point_local inj q g w
  refine ⟨J,ne,fg,fun {X} _ s v comm normal pr => ?_⟩
  let t := Spec.map (CommRingCat.ofHom v.toRingHom)
  let u := Spec.map (CommRingCat.ofHom v.symm.toRingHom)
  have tu : (t ≫ u) = 𝟙 _ := by
    change (Spec.map _ ≫ Spec.map _) = _
    rw [← Spec.map_comp,Spec.map_eq_id]
    ext a
    exact v.apply_symm_apply a
  have ut : (u ≫ t) = 𝟙 _ := by
    change (Spec.map _ ≫ Spec.map _) = _
    rw [← Spec.map_comp,Spec.map_eq_id]
    ext a
    exact v.symm_apply_apply a
  have base : ((u ≫ g) ≫ q) = (X.fromSpecStalk (genericPoint X) ≫ s) := by
    rw [Category.assoc,w,← comm]
    change (u ≫ t ≫ _) = _
    rw [← Category.assoc,ut,Category.id_comp]
  have sy : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from q]
    infer_instance
  have localExt (x : X) : ∃ l : Spec (X.presheaf.stalk x) ⟶ Y,
      (l ≫ q) = (X.fromSpecStalk x ≫ s) ∧
      (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l) = (u ≫ g) := by
    let O := X.presheaf.stalk x
    let a := Spec.preimage (X.fromSpecStalk x ≫ s)
    let ρ := v.toRingHom.comp (algebraMap O X.functionField)
    letI : Algebra O L := ρ.toAlgebra
    let e : X.functionField ≃ₐ[O] L := AlgEquiv.ofRingEquiv (f := v) (fun _ => rfl)
    have : IsFractionRing O L := IsLocalization.isLocalization_of_algEquiv _ e
    have : IsIntegrallyClosedIn O L := (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mp (normal x)
    let z := Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))
    have chart : Spec.map (CommRingCat.ofHom ρ) = (t ≫ z) := (Spec.map_comp _ _)
    have eq : ρ.comp a.hom = algebraMap A L := by
      suffices HH : (a ≫ CommRingCat.ofHom ρ) = CommRingCat.ofHom (algebraMap A L) from congrArg CommRingCat.Hom.hom HH
      apply Spec.map_injective
      refine (Spec.map_comp a (CommRingCat.ofHom ρ)).trans ?_
      erw [show Spec.map a = _ from Spec.map_preimage _,chart,Category.assoc]
      change (_ ≫ Spec.map _ ≫ X.fromSpecStalk x ≫ s) = _
      rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
      exact comm
    obtain ⟨l,hl,e2⟩ := localH O a.hom eq (pr x)
    refine ⟨l,e2.trans (Spec.map_preimage _),?_⟩
    change (Spec.map (CommRingCat.ofHom ρ) ≫ l) = g at hl
    erw [chart] at hl
    rw [← hl,Category.assoc,← Category.assoc u t,ut,Category.id_comp]

  obtain ⟨r,er,over⟩ := extend_generic_map_of_local_extensions s q (u ≫ g) base localExt
  exact ⟨r,by rw [er,← Category.assoc,tu,Category.id_comp],over⟩

end Resolution.Lipman
end LipmanProperModelExtension
