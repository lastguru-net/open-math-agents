import research.Resolution.PolynomialSectionBlowup
import research.Resolution.ExceptionalCurveOrPoint

/-! The isolated full-order alternative on a polynomial exceptional chart
is an actual rational point of the cover. Its blowup is covered by the
three base-direction charts, each a monic transformed equation. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries IsLocalRing AlgebraicGeometry
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k

open Polynomial in
private theorem rational_ordinate_kernel (r : k) :
    ordinateCurveIdeal (MvPolynomial.idealOfVars (Fin 3) k) 1 (-MvPolynomial.C r) =
      RingHom.ker (MvPolynomial.constantCoeff.comp (evalRingHom (MvPolynomial.C r : A))) := by
  let m := MvPolynomial.idealOfVars (Fin 3) k
  let t := (MvPolynomial.C r:A)
  let ε := MvPolynomial.constantCoeff.comp (evalRingHom t)
  change m.map Polynomial.C ⊔ Ideal.span {Polynomial.C 1*Polynomial.X+Polynomial.C (-t)}=RingHom.ker ε
  simp only [Polynomial.C_1,one_mul,map_neg,← sub_eq_add_neg]
  have base : m.map Polynomial.C≤RingHom.ker ε := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change MvPolynomial.constantCoeff ((Polynomial.C x).eval t)=0
    rw [eval_C]; exact Singularity.mem_idealOfVars_iff.mp hx
  refine le_antisymm (sup_le base (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr ?_)) ?_
  · change MvPolynomial.constantCoeff ((Polynomial.X-Polynomial.C t).eval t)=0; simp
  · intro f hf
    have mem : f.eval t∈m := Singularity.mem_idealOfVars_iff.mpr hf
    have diff : f-Polynomial.C (f.eval t)∈Ideal.span {Polynomial.X-Polynomial.C t} :=
      Ideal.mem_span_singleton.mpr Polynomial.X_sub_C_dvd_sub_C_eval
    let J := m.map Polynomial.C ⊔ Ideal.span {Polynomial.X-Polynomial.C t}
    have l : m.map Polynomial.C≤J := le_sup_left
    have h : Ideal.span {Polynomial.X-Polynomial.C t}≤J := le_sup_right
    simpa using J.add_mem (h diff) (l (Ideal.mem_map_of_mem Polynomial.C mem))

/-- The rational point, the ideal of that point inside the cover, and
the three monic charts covering its blowup. -/
def HasPolynomialPointBlowup (p : ℕ) (g F : A) (r : k) : Prop :=
  let m := MvPolynomial.idealOfVars (Fin 3) k
  let f := coverPolynomial p g F
  let π := AdjoinRoot.mk f
  let i := AdjoinRoot.of f
  let dirs := i '' Set.range (MvPolynomial.X : Fin 3 → A)
  let u := π (Polynomial.X-Polynomial.C (MvPolynomial.C r))
  let J := Ideal.span (insert u dirs)
  (∃ ε : AdjoinRoot f →+* k, Function.Surjective ε ∧ ε.comp i=MvPolynomial.constantCoeff ∧
    ε (AdjoinRoot.root f)=r ∧ J=RingHom.ker ε) ∧
  (∀ l : Fin 3, IsMonicCurveChart p m (MvPolynomial.X l) g F 1 (-MvPolynomial.C r)) ∧
  ∀ x : affineBlowUp J, ∃ v : dirs,
    x∈(affineBlowUp.chart J ⟨v,Ideal.subset_span (Set.mem_insert_of_mem _ v.2)⟩).opensRange

/-- The order-p condition at the formal closed point supplies the two
ordinary polynomial ideal powers for its algebraic point blowup. -/
theorem point_order_coefficients (p : ℕ) [Fact p.Prime] [CharP k p] (g F : A) (r : k)
    (power : coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (C r))^p) :
    let m := MvPolynomial.idealOfVars (Fin 3) k
    let t := (MvPolynomial.C r:A)
    (1:A)^(p-1)*g∈m^(p-1) ∧ (1:A)^p*F-(-t)^p+1^(p-1)*g*(-t)∈m^p := by
  intro m t
  let O := LocalPolynomialOrder.center (maximalIdeal S) (C r)
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have high := (LocalPolynomialOrder.mem_local_pow_iff O _ p).mpr power
  obtain ⟨_,hg,hc⟩ := (LocalPolynomialOrder.cover_order_iff p (g:S) (F:S) (C r) p).mp high
  have descend (a : A) (n : ℕ) (mem : (a:S)∈maximalIdeal S^n) : a∈m^n := by
    apply Singularity.le_ord_iff_mem_pow.mp
    rwa [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order] at mem
  have lin : (1:A)^(p-1)*g∈m^(p-1) := by simpa using descend g _ hg
  have neg : (-t)^p= -(t^p) := by simpa [zero_pow (Fact.out : p.Prime).ne_zero] using (sub_pow_char (p := p) (0:A) t)
  have con : (1:A)^p*F-(-t)^p+1^(p-1)*g*(-t)∈m^p := by
    apply descend
    change (algebraMap A S) ((1:A)^p*F-(-t)^p+1^(p-1)*g*(-t))∈maximalIdeal S^p
    simp only [one_pow,one_mul,neg,map_add,map_pow,map_mul,map_neg,sub_neg_eq_add]
    rw [show (algebraMap A S) t=C r from MvPolynomial.coe_C r]
    change (F:S)+(C r)^p+(g:S)* -(C r)∈maximalIdeal S^p
    convert hc using 1; ring
  exact ⟨lin,con⟩

theorem point_blowup_of_closed_order (p : ℕ) [Fact p.Prime] [CharP k p] (g F : A) (r : k)
    (power : coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (C r))^p) :
    HasPolynomialPointBlowup p g F r := by
  let m := MvPolynomial.idealOfVars (Fin 3) k
  let t := (MvPolynomial.C r:A)
  let f := coverPolynomial p g F
  let π := AdjoinRoot.mk f
  let i := AdjoinRoot.of f
  let K := ordinateCurveIdeal m 1 (-t)
  obtain ⟨lin,con⟩ := point_order_coefficients p g F r power
  have blow := mixed_center_blowup A p g F (Set.range MvPolynomial.X) 1 (-t) lin con
  have fk : f∈K := Ideal.pow_le_self (Fact.out : p.Prime).ne_zero (by simpa using blow.1 : f∈K^p)
  let h := MvPolynomial.constantCoeff.comp (Polynomial.evalRingHom t)
  have ideal : K=RingHom.ker h := rational_ordinate_kernel r
  have eval : Polynomial.eval₂RingHom MvPolynomial.constantCoeff r=h := by
    apply Polynomial.ringHom_ext
    · intro a
      change (Polynomial.C a).eval₂ MvPolynomial.constantCoeff r=MvPolynomial.constantCoeff ((Polynomial.C a).eval t)
      rw [Polynomial.eval₂_C,Polynomial.eval_C]
    · change Polynomial.X.eval₂ MvPolynomial.constantCoeff r=MvPolynomial.constantCoeff (Polynomial.X.eval t)
      simp [t]
  have root : f.eval₂ MvPolynomial.constantCoeff r=0 := by
    change (Polynomial.eval₂RingHom MvPolynomial.constantCoeff r) f=0
    rw [eval]; exact (show f∈RingHom.ker h from ideal ▸ fk)
  let ε := AdjoinRoot.lift MvPolynomial.constantCoeff r root
  have comm : ε.comp π=h := by
    apply RingHom.ext
    intro x
    change AdjoinRoot.lift _ _ root (AdjoinRoot.mk f x)=h x
    rw [AdjoinRoot.lift_mk]; exact RingHom.congr_fun eval x
  have onto : Function.Surjective π := Ideal.Quotient.mk_surjective
  have ker : (RingHom.ker ε).comap π=K := by rw [RingHom.comap_ker,comm,← ideal]
  have result : K.map π=RingHom.ker ε := by rw [← ker,Ideal.map_comap_of_surjective π onto]
  let dirs := i '' Set.range (MvPolynomial.X : Fin 3 → A)
  let u := π (Polynomial.X-Polynomial.C t)
  have coord : π (Polynomial.C 1*Polynomial.X+Polynomial.C (-t))=u := by simp [u,sub_eq_add_neg]
  have charts := blow.2.2
  change ∀ x : affineBlowUp (Ideal.span (insert (π (Polynomial.C 1*Polynomial.X+Polynomial.C (-t))) dirs)), _ at charts
  rw [coord] at charts
  refine ⟨⟨ε,(fun x => ⟨i (MvPolynomial.C x),(AdjoinRoot.lift_of root).trans (by simp)⟩),
    AdjoinRoot.lift_comp_of root,AdjoinRoot.lift_root root,?_⟩,?_,charts⟩
  · have image := blow.2.1
    change K.map π=Ideal.span (insert (π (Polynomial.C 1*Polynomial.X+Polynomial.C (-t))) dirs) at image
    rw [coord] at image
    exact image.symm.trans result
  · intro l
    exact monic_curve_chart_away p m (MvPolynomial.X l) g F 1 (-t)
      (Ideal.subset_span (Set.mem_range_self l)) one_ne_zero lin con

/-- Without a height assumption, every exceptional prime retaining full
order gives an algebraic blowup of its rational closed specialization.
Away from that point it also gives a smooth algebraic curve blowup. -/
theorem polynomial_full_order_point_or_curve [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : Fin 3) (ij : i≠j) (g F : A) (same : (g:S).order=(p-1:ℕ))
    (pure : coeff (Finsupp.single i (p-1)) (g:S)≠0)
    (Q : Ideal (Polynomial S)) [Q.IsPrime] (exc : Polynomial.C (X j)∈Q)
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p (g:S) (F:S))∈(maximalIdeal (Localization.AtPrime Q))^p) :
    let r := (frobeniusEquiv k p).symm (-constantCoeff (F:S))
    let O := LocalPolynomialOrder.center (maximalIdeal S) (C r)
    HasPolynomialPointBlowup p g F r ∧ Q≤O ∧ (Q=O ∨ HasPolynomialExceptionalCurve p j g F Q) := by
  classical
  intro r O
  obtain ⟨b,_,all⟩ := exceptional_full_order_curve_or_point p i j ij (g:S) (F:S) same pure
  obtain ⟨le,closed,eq|⟨graph,_⟩⟩ := all Q exc high
  · exact ⟨point_blowup_of_closed_order p g F r closed,le,Or.inl eq⟩
  · let P := Q.comap Polynomial.C
    let s : Finset S := {X j,X i+transverseBase i b}
    have span : Ideal.span (s : Set S)=P := by simpa [s] using graph.symm
    have minimal : P∈(Ideal.span (s : Set S)).minimalPrimes := by rw [span,Ideal.minimalPrimes_eq_subsingleton_self]; simp
    have ht := Ideal.height_le_card_of_mem_minimalPrimes_span_finset minimal
    have count : s.card≤2 := Finset.card_le_two
    exact ⟨point_blowup_of_closed_order p g F r closed,le,Or.inr (polynomial_exceptional_curve p i j ij g F same pure Q
      (ht.trans (by exact_mod_cast count)) exc high)⟩

/-- The two alternatives apply to the divided polynomial coefficients
on each transverse chart of a coordinate curve, with no bound assumed
on the height of the exceptional prime. -/
theorem polynomial_section_chart_blowups [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : Fin 3) (ij : i≠j) (a : MvPolynomial {l : Fin 3 // l≠i} k) (M F : A)
    (ord : (M:S).order=(p-1:ℕ)) (linear : M∈(Ideal.span {MvPolynomial.X j,MvPolynomial.X i})^(p-1))
    (constant : F∈(Ideal.span {MvPolynomial.X j,MvPolynomial.X i})^p) :
    ∃ g f : A, polynomialSectionPull i j a M=MvPolynomial.X j^(p-1)*g ∧
      polynomialSectionPull i j a F=MvPolynomial.X j^p*f ∧
      let r := (frobeniusEquiv k p).symm (-constantCoeff (f:S))
      let O := LocalPolynomialOrder.center (maximalIdeal S) (C r)
      ∀ (Q : Ideal (Polynomial S)) [Q.IsPrime], Polynomial.C (X j)∈Q →
        algebraMap _ (Localization.AtPrime Q) (coverPolynomial p (g:S) (f:S))∈(maximalIdeal (Localization.AtPrime Q))^p →
        HasPolynomialPointBlowup p g f r ∧ Q≤O ∧ (Q=O ∨ HasPolynomialExceptionalCurve p j g f Q) := by
  obtain ⟨g,f,div,con,_⟩ := polynomial_section_chart_successor p i j ij a M F ord linear constant
  refine ⟨g,f,div,con,?_⟩
  intro r O Q prime exc high
  obtain ⟨same,pure⟩ := polynomial_section_transverse_term p i j ij a M g f ord div Q high
  exact polynomial_full_order_point_or_curve p i j ij g f same pure Q exc high

end Resolution.ArtinSchreier
