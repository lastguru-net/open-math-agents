import research.Resolution.ExceptionalRootDivision
import research.Resolution.BlowupChartEquiv
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-! For F in J^(nq), blowing up (Z,J^q) on Z^n + F = 0 realizes
the cover W^n + F/a^(nq) over the ordinary base chart R[J/a].
Here q is any positive integer and a is a regular element of J. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry PureCover
universe u

private theorem regular_of_regular_succ_pow {R : Type*} [CommRing R] (a : R) (q : ℕ)
    (reg : a^(q+1) ∈ nonZeroDivisors R) : a ∈ nonZeroDivisors R := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro y hy
  apply mem_nonZeroDivisors_iff_right.mp reg y
  rw [pow_succ',← mul_assoc,hy,zero_mul]

private theorem principal_of_principal_power {R T : Type*} [CommRing R] [CommRing T]
    (h : R →+* T) (J : Ideal R) (a : R) (ha : a ∈ J) (q : ℕ)
    (reg : h a ∈ nonZeroDivisors T) (div : (J^(q+1)).map h ≤ Ideal.span {(h a)^(q+1)}) :
    J.map h = Ideal.span {h a} := by
  apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem h ha))
  apply Ideal.map_le_iff_le_comap.mpr
  intro s hs
  have mem : a^q*s ∈ J^(q+1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha q) hs
  have divides := div (Ideal.mem_map_of_mem h mem)
  rw [Ideal.mem_span_singleton,map_mul,map_pow,pow_succ] at divides
  obtain ⟨v,hv⟩ := divides
  apply Ideal.mem_span_singleton.mpr
  refine ⟨v,(mul_cancel_left_mem_nonZeroDivisors (pow_mem reg q)).mp ?_⟩
  rwa [← mul_assoc]

/-- An ordinary blowup of a possibly nonreduced ideal on the pure cover
implements weighted ordinate division over its base chart. The isomorphism
specifies the quotient and its compatibility with the original equation. -/
theorem weighted_pure_cover_chart {R : Type u} [CommRing R] [Nontrivial R]
    (J : Ideal R) (a : R) (ha : a ∈ J) (ra : a ∈ nonZeroDivisors R)
    (n : ℕ) (hn : 1 < n) (q : ℕ) (hq : 0 < q) (f : R) (high : f ∈ J^(q*n)) :
    let A := AdjoinRoot (pureForm n f)
    let D := affineBlowUpAlgebra J a
    let i := AdjoinRoot.of (pureForm n f)
    let h := algebraMap R D
    let z := AdjoinRoot.root (pureForm n f)
    let I := (J^q).map i ⊔ Ideal.span {z}
    ∃ g : D, h f = (h a)^(q*n)*g ∧
      ∃ (E : affineBlowUpAlgebra I ((i a)^q) ≃+* AdjoinRoot (pureForm n g)),
        let γ := E.toRingHom.comp (algebraMap A _)
        γ.comp i = (AdjoinRoot.of (pureForm n g)).comp h ∧
        γ z = AdjoinRoot.of (pureForm n g) ((h a)^q) * AdjoinRoot.root (pureForm n g) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let D := affineBlowUpAlgebra J a
  let h := algebraMap R D
  let A := AdjoinRoot (pureForm n f)
  let i := AdjoinRoot.of (pureForm n f)
  let z := AdjoinRoot.root (pureForm n f)
  let I := (J^(q+1)).map i ⊔ Ideal.span {z}
  let x := (i a)^(q+1)
  let V := affineBlowUpAlgebra I x
  let τ := algebraMap A V
  have hj : J.map h = Ideal.span {h a} := affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha
  have fh := Ideal.mem_map_of_mem h high
  rw [Ideal.map_pow,hj,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at fh
  obtain ⟨g,hg⟩ := fh
  let B := AdjoinRoot (pureForm n g)
  let b := AdjoinRoot.of (pureForm n g)
  let w := AdjoinRoot.root (pureForm n g)
  let c := (h a)^(q+1)
  have hg' : h f = c^n*g := by rw [hg,← pow_mul]
  have law : (b c*w)^n+(b.comp h) f = 0 := by
    rw [RingHom.comp_apply,hg',map_mul,map_pow b c n,mul_pow,← mul_add,root_relation, mul_zero]
  obtain ⟨ι,base,ordinate⟩ := pure_lift n f (b.comp h) (b c*w) law
  have ix : ι x = b c := by
    change ι ((i a)^(q+1)) = b ((h a)^(q+1))
    rw [map_pow,map_pow]
    exact congrArg (·^(q+1)) (RingHom.congr_fun base a)
  have hr : h a ∈ nonZeroDivisors D := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have injh : Function.Injective h := fun a₁ a₂ e =>
    IsLocalization.injective (Localization.Away a) (Submonoid.powers_le.mpr ra) (congrArg Subtype.val e)
  have : Nontrivial D := injh.nontrivial
  have rb : b (h a) ∈ nonZeroDivisors B := pure_regular n hn (h a) g hr
  have rx : ι x ∈ nonZeroDivisors B := by rw [ix,show c = _ from rfl,map_pow]; exact pow_mem rb _
  have xmem : x ∈ I := le_sup_left (b := Ideal.span {z}) (by
    change (i a)^(q+1) ∈ (J^(q+1)).map i
    rw [← map_pow]
    exact Ideal.mem_map_of_mem i (Ideal.pow_mem_pow ha _))
  have zm : z ∈ I := le_sup_right (a := (J^(q+1)).map i) (Ideal.mem_span_singleton_self _)
  have image : I.map ι = Ideal.span {ι x} := by
    change ((J^(q+1)).map i ⊔ Ideal.span {z}).map ι = _
    rw [Ideal.map_sup,Ideal.map_map,base,← Ideal.map_map,Ideal.map_pow,hj,Ideal.span_singleton_pow,
      Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton,ix,ordinate,
      sup_eq_left,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  let δ := affineBlowUpAlgebra.lift ι xmem rx image
  have δτ : δ.comp τ = ι := affineBlowUpAlgebra.lift_comp_algebraMap ι xmem rx image
  have gen : I.map τ = Ideal.span {τ x} := affineBlowUpAlgebra.map_algebraMap_eq_span_singleton xmem
  have regx : τ x ∈ nonZeroDivisors V := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  let μ := τ.comp i
  have μx : τ x = (μ a)^(q+1) := map_pow τ _ _
  have rμ := regular_of_regular_succ_pow (μ a) q (μx ▸ regx)
  have imμ : J.map μ = Ideal.span {μ a} := by
    apply principal_of_principal_power μ J a ha q rμ
    rw [← μx,← gen]
    change _ ≤ I.map τ
    exact (le_of_eq (Ideal.map_map i τ).symm).trans (Ideal.map_mono le_sup_left)
  let ν := affineBlowUpAlgebra.lift μ ha rμ imμ
  have νh : ν.comp h = μ := affineBlowUpAlgebra.lift_comp_algebraMap μ ha rμ imμ
  have νc : ν c = τ x := by rw [μx,show c = _ from rfl,map_pow]; exact congrArg (·^(q+1)) (RingHom.congr_fun νh a)
  have zmem := gen ▸ Ideal.mem_map_of_mem τ zm
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp zmem
  have rel : v^n+ν g = 0 := by
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem regx n)).mp
    have eq := congrArg τ (root_relation n f)
    change τ (z^n+i f) = τ 0 at eq
    rw [map_add,map_pow,hv,mul_pow,map_zero] at eq
    have coeff : τ (i f) = (τ x)^n*ν g := by
      change μ f = _
      rw [← νh,RingHom.comp_apply,hg',map_mul,map_pow,νc]
    rwa [mul_add,mul_zero,← coeff]
  obtain ⟨ψ,ψb,ψw⟩ := pure_lift n g ν v rel
  have back : ψ.comp ι = τ := by
    apply pure_ext
    · rw [RingHom.comp_assoc,base,← RingHom.comp_assoc,ψb,νh]
    · change ψ (ι z) = τ z
      rw [ordinate,map_mul,ψw,hv,← νc]
      exact congrArg (·*v) (RingHom.congr_fun ψb c)
  have left : ψ.comp δ = RingHom.id V := by
    apply affineBlowUpAlgebra.chart_map_ext xmem τ regx
    · rw [RingHom.comp_assoc,δτ,back]
    · rfl
  have δν : δ.comp ν = b := by
    apply affineBlowUpAlgebra.chart_map_ext ha (b.comp h) rb
    · rw [RingHom.comp_assoc,νh,show μ = τ.comp i from rfl,← RingHom.comp_assoc,δτ,base]
    · rfl
  have right : δ.comp ψ = RingHom.id B := by
    apply pure_ext
    · rw [RingHom.comp_assoc,ψb,δν]; rfl
    · change δ (ψ w) = w
      rw [ψw]
      apply (mul_cancel_left_mem_nonZeroDivisors rx).mp
      have eq := congrArg δ hv
      rw [map_mul] at eq
      change (δ.comp τ) z = (δ.comp τ) x * δ v at eq
      rw [δτ,ordinate,← ix] at eq
      exact eq.symm
  let E := RingEquiv.ofRingHom δ ψ right left
  exact ⟨g,hg,E,δτ ▸ base,δτ ▸ ordinate⟩

open scoped Pointwise

private theorem span_set_power {R : Type*} [CommRing R] (s : Set R) (q : ℕ) :
    Ideal.span (s^q) = (Ideal.span s)^q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,pow_succ,← Ideal.span_mul_span',ih]

/-- Powers of the original base generators cover the weighted blowup,
without extra mixed-product or ordinate charts. -/
theorem weighted_pure_charts_cover {R : Type u} [CommRing R] (s : Set R) (z : R)
    (q n : ℕ) (hq : 0 < q) (hn : 0 < n) (high : z^n ∈ (Ideal.span s)^(q*n)) :
    let I := (Ideal.span s)^q ⊔ Ideal.span {z}
    ∀ x : affineBlowUp I, ∃ a : s, x ∈ (affineBlowUp.chart I
      ⟨(a:R)^q,(le_sup_left : (Ideal.span s)^q ≤ I) (Ideal.pow_mem_pow (Ideal.subset_span a.2) q)⟩).opensRange := by
  intro I x
  have gen : Ideal.span (insert z (s^q)) = I := by rw [Ideal.span_insert,span_set_power,sup_comm]
  have ord : z^n ∈ Ideal.span (s^q)^n := by rwa [span_set_power,← pow_mul]
  have mixed (L : Ideal R) (eq : Ideal.span (insert z (s^q)) = L) (y : affineBlowUp L) :
      ∃ t : ↥(s^q : Set R), y ∈ (affineBlowUp.chart L
        ⟨t,eq ▸ Ideal.subset_span (Set.mem_insert_of_mem z t.2)⟩).opensRange := by
    subst L
    exact power_chart_cover (s^q) z n hn ord y
  obtain ⟨⟨t,ht⟩,good⟩ := mixed I gen x
  obtain ⟨f,hf,prod⟩ := Set.mem_pow_iff_prod.mp ht
  let o : Fin q := ⟨0,hq⟩
  refine ⟨⟨f o,hf o⟩,?_⟩
  rw [affineBlowUp.opensRange_chart,Proj.mem_basicOpen] at good ⊢
  let P := x.asHomogeneousIdeal.toIdeal
  let y (i : Fin q) := reesAlgebra.degreeOne I ⟨(f i)^q,(le_sup_left : (Ideal.span s)^q ≤ I) (Ideal.pow_mem_pow (Ideal.subset_span (hf i)) q)⟩
  let r := reesAlgebra.degreeOne I ⟨t,gen ▸ Ideal.subset_span (Set.mem_insert_of_mem z ht)⟩
  have relation : r^q = ∏ i, y i := by
    apply Subtype.ext
    change (reesAlgebra I).val (r^q) = (reesAlgebra I).val (∏ i, y i)
    simp only [map_pow,map_prod,Subalgebra.val_apply]
    change (Polynomial.monomial 1 t)^q = ∏ i, Polynomial.monomial 1 ((f i)^q)
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,pow_one,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,map_pow]
    rw [Finset.prod_pow,← map_prod,prod]
  intro bad
  apply good (x.isPrime.mem_of_pow_mem q (r := r) ?_)
  rw [relation]
  exact P.mem_of_dvd (Finset.dvd_prod_of_mem y (Finset.mem_univ o)) bad

end Resolution.Inseparable
