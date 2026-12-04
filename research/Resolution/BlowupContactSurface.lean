import Hironaka.Algebra.Local.BlowUpLiftTransform
import Hironaka.Algebra.Derivative.Localization
import Hironaka.Scheme.Smooth.ChartRing
import research.Resolution.PersistentCurveContact

/-! A contact equation for a marked hypersurface and its transforms on
algebraic point and curve blowup charts. Containment in the order locus
is tested at arbitrary primes, including nonclosed ones. -/
noncomputable section
namespace Resolution.ContactSurface
open IsLocalRing
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- Division by the exceptional parameter commutes with the derivative
bound for all derivative orders up to the mark. -/
theorem transform_derivatives (x : Fin n → R) (r : Fin n) (I : Ideal R) (a m : ℕ)
    (along : I≤chartCenter x r^(m+a)) :
    transformIdeal x r (Ideal.derivativeIter k a I) m ≤
      Ideal.derivativeIter k a (transformIdeal x r I (m+a)) := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    rw [Ideal.derivativeIter_succ,Ideal.derivativeIter_succ]
    have eq : m+(a+1)=(m+1)+a := by omega
    rw [eq] at along ⊢
    exact (Derivation.transformIdeal_derivative_le x r (Ideal.derivativeIter_le_pow along)).trans
      (Ideal.derivative_mono (ih (m+1) along))

/-- The order-p test on the equation at any prime forces every element
of its (p-1)st derivative ideal to vanish there. -/
theorem derivative_contact_at_prime (p : ℕ) (pos : p≠0) (G H : R)
    (contact : H∈Ideal.derivativeIter k (p-1) (Ideal.span {G})) (Q : Ideal R) [Q.IsPrime]
    (high : algebraMap R (Localization.AtPrime Q) G∈(maximalIdeal (Localization.AtPrime Q))^p) : H∈Q := by
  let L := Localization.AtPrime Q
  let φ := algebraMap R L
  let I := Ideal.span {G}
  have loc (a : ℕ) : (Ideal.derivativeIter k a I).map φ≤Ideal.derivativeIter k a (I.map φ) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Ideal.derivativeIter_succ,Ideal.derivativeIter_succ]
      exact (Ideal.derivative_map_le Q.primeCompl _).trans (Ideal.derivative_mono ih)
  have incl : I.map φ ≤ maximalIdeal L^(1+(p-1)) := by
    rw [show 1+(p-1)=p by omega]
    apply Ideal.map_le_iff_le_comap.mpr
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show φ G∈(maximalIdeal L : Ideal L)^p from high))
  have bound := Ideal.derivativeIter_le_pow (k := k) (a := 1) (r := p-1) incl
  have mem := bound (loc _ (Ideal.mem_map_of_mem φ contact))
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q H).mp (by simpa using mem)

/-- On an order-p blowup chart the transforms of the given two
equations retain their derivative-ideal containment, and the surface
contains every full-order point of the transformed hypersurface. -/
theorem contact_on_chart (x : Fin n → R) (r : Fin n) (p : ℕ) (pos : p≠0) (G H : R)
    (along : G∈chartCenter x r^p) (contact : H∈Ideal.derivativeIter k (p-1) (Ideal.span {G})) :
    let B := chartRing x r
    let φ := algebraMap R B
    ∃ G' H' : B, φ G=φ (x r)^p*G' ∧ φ H=φ (x r)*H' ∧
      H'∈Ideal.derivativeIter k (p-1) (Ideal.span {G'}) ∧
      ∀ (Q : Ideal B) [Q.IsPrime], algebraMap B (Localization.AtPrime Q) G'∈(maximalIdeal (Localization.AtPrime Q))^p → H'∈Q := by
  intro B φ
  let I := Ideal.span {G}
  have incl : I≤chartCenter x r^p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr along)
  have eq : 1+(p-1)=p := by omega
  have total : I≤chartCenter x r^(1+(p-1)) := by rw [eq]; exact incl
  have hh : H∈chartCenter x r^1 := Ideal.derivativeIter_le_pow (k := k) (a := 1) (r := p-1) total contact
  let G' := transformElem x r G along
  let H' := transformElem x r H hh
  have g : φ (x r)^p*G'=φ G := algebraMap_pow_mul_transformElem x r G along
  have h : φ (x r)*H'=φ H := by simpa only [pow_one] using algebraMap_pow_mul_transformElem x r H hh
  have principal : Ideal.span {G'}=transformIdeal x r I p := by
    apply eq_transformIdeal_of_span_pow_mul_eq x r incl
    dsimp only [I]
    rw [Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun y : B => Ideal.span {y}) g
  have bound := transform_derivatives (k := k) x r I (p-1) 1 total
  rw [eq,← principal] at bound
  have cert := bound (transformElem_mem_transformIdeal x r contact hh)
  exact ⟨G',H',g.symm,h.symm,cert,fun Q _ high => derivative_contact_at_prime p pos G' H' cert Q high⟩

/-- Adding the chosen exceptional generator last gives a coordinate
presentation of every affine chart of a finitely generated center. -/
private theorem present_chart (J : Ideal R) (fg : J.FG) (a : R) (ha : a∈J) :
    ∃ (n : ℕ) (x : Fin (n+1) → R), chartCenter x (Fin.last n)=J ∧ x (Fin.last n)=a := by
  obtain ⟨n,f,gen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
  change Ideal.span (Set.range f)=J at gen
  refine ⟨n,Fin.snoc f a,?_,Fin.snoc_last _ _⟩
  have full : {s : Fin (n+1) | s≤Fin.last n}=Set.univ := Set.eq_univ_of_forall Fin.le_last
  rw [chartCenter,full,Set.image_univ,Fin.range_snoc,Ideal.span_insert,gen]
  exact sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))

/-- The order-p coefficient and its once-divided contact equation on
the actual Rees-algebra chart. -/
def HasContactTransform (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R]
    (p : ℕ) (a G H : R) (B : Subalgebra R (Localization.Away a)) : Prop :=
  let φ := algebraMap R B
  ∃ G' H' : B, φ G=φ a^p*G' ∧ φ H=φ a*H' ∧
    H'∈Ideal.derivativeIter k (p-1) (Ideal.span {G'}) ∧
    ∀ (Q : Ideal B) [Q.IsPrime], algebraMap B (Localization.AtPrime Q) G'∈(maximalIdeal (Localization.AtPrime Q))^p → H'∈Q

/-- All base-direction charts of an arbitrary finitely generated
order-p center carry the induced contact equation. -/
theorem affine_blowup_contact (J : Ideal R) (fg : J.FG) (a : R) (ha : a∈J) (p : ℕ) (pos : p≠0)
    (G H : R) (along : G∈J^p) (contact : H∈Ideal.derivativeIter k (p-1) (Ideal.span {G})) :
    HasContactTransform k p a G H (AlgebraicGeometry.affineBlowUpAlgebra J a) := by
  obtain ⟨n,x,gen,axis⟩ := present_chart J fg a ha
  have hh := contact_on_chart x (Fin.last n) p pos G H (gen ▸ along) contact
  have result : HasContactTransform k p (x (Fin.last n)) G H
      (AlgebraicGeometry.affineBlowUpAlgebra (chartCenter x (Fin.last n)) (x (Fin.last n))) := by
    rw [chartCenter,AlgebraicGeometry.affineBlowUpAlgebra_span_eq_chartRing]
    exact hh
  rwa [gen,axis] at result

end Resolution.ContactSurface
