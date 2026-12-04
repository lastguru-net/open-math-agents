import research.Resolution.AlgebraicCoverCenter
import research.Resolution.PointChartLocalEquiv
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Local rings of the blowup center on the hypersurface. Off the
denominator, the equation for the ordinate makes the center isomorphic
on local rings to the base curve. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Polynomial IsLocalRing
variable {A : Type*} [CommRing A]

private theorem clear_ordinate_denominator {B : Type*} [CommRing B] (π : A[X] →+* B)
    (d z : A) (rel : π (C d)*π X=π (C (-z))) (f : A[X]) :
    ∃ (n : ℕ) (v : A), π (C d)^n*π f=π (C v) := by
  induction f using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨n,a*(-z)^n,?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    calc
      _ = π (C a)*(π (C d)*π X)^n := by rw [mul_pow]; ring
      _ = _ := by rw [rel,map_mul,map_mul,map_pow,map_pow]
  | add s t hs ht =>
    obtain ⟨n,a,hn⟩ := hs
    obtain ⟨m,b,hm⟩ := ht
    refine ⟨n+m,d^m*a+d^n*b,?_⟩
    calc
      _ = π (C d)^m*(π (C d)^n*π s)+π (C d)^n*(π (C d)^m*π t) := by
        rw [map_add,pow_add]; ring
      _ = _ := by rw [hn,hm]; simp only [map_add,map_mul,map_pow]

/-- At every prime missing the denominator, the base prime determines
the point of the center on the hypersurface uniquely. -/
theorem cover_curve_prime_unique (I : Ideal A) (d z : A) (f : A[X]) :
    let U := (ordinateCurveIdeal I d z).map (AdjoinRoot.mk f)
    let c := (Ideal.Quotient.mk U).comp (AdjoinRoot.of f)
    ∀ (P T : Ideal (AdjoinRoot f ⧸ U)) [P.IsPrime] [T.IsPrime],
      c d∉P → P.comap c=T.comap c → P=T := by
  intro U c P T pPrime tPrime out same
  let π := (Ideal.Quotient.mk U).comp (AdjoinRoot.mk f)
  have gen : C d*X+C z∈ordinateCurveIdeal I d z :=
    le_sup_right (a := I.map C) (Ideal.mem_span_singleton_self _)
  have killed : π (C d*X+C z)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ gen)
  have rel : π (C d)*π X=π (C (-z)) := by
    rw [map_add,map_mul] at killed
    rw [map_neg,map_neg]
    exact eq_neg_of_add_eq_zero_left killed
  have cmp (a : A) : c a∈P ↔ c a∈T := SetLike.ext_iff.mp same a
  ext x
  have onto : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp (show Function.Surjective (AdjoinRoot.mk f) from Ideal.Quotient.mk_surjective)
  obtain ⟨h,rfl⟩ := onto x
  obtain ⟨n,a,eq⟩ := clear_ordinate_denominator π d z rel h
  change c d^n*π h=c a at eq
  have test (J : Ideal (AdjoinRoot f ⧸ U)) [prime : J.IsPrime] (outside : c d∉J) : π h∈J ↔ c a∈J := by
    rw [← eq,prime.mul_mem_iff_mem_or_mem]
    exact ⟨Or.inr,fun h => h.resolve_left (fun mem => outside (prime.mem_of_pow_mem n mem))⟩
  exact (test P out).trans ((cmp a).trans (test T (fun mem => out ((cmp d).mpr mem))).symm)

/-- Every closed point of the base curve away from the denominator lifts
to a closed point of the center inside the hypersurface with the same local ring. -/
theorem cover_curve_local_ring (I : Ideal A) (d z : A) (f : A[X]) (n : ℕ)
    (contained : C d^n*f ∈ ordinateCurveIdeal I d z)
    (q : Ideal (A ⧸ I)) [q.IsMaximal] (out : Ideal.Quotient.mk I d∉q) :
    let U := (ordinateCurveIdeal I d z).map (AdjoinRoot.mk f)
    let c := (Ideal.Quotient.mk U).comp (AdjoinRoot.of f)
    ∃ (P : Ideal (AdjoinRoot f ⧸ U)) (_ : P.IsMaximal), P.comap c=q.comap (Ideal.Quotient.mk I) ∧
      ∃ E : Localization.AtPrime q ≃+* Localization.AtPrime P, ∀ x : A,
        E (algebraMap _ _ (Ideal.Quotient.mk I x))=algebraMap _ _ (c x) := by
  intro U c
  let K := ordinateCurveIdeal I d z
  let B := AdjoinRoot f ⧸ U
  let ρ := Ideal.Quotient.mk I
  let π := (Ideal.Quotient.mk U).comp (AdjoinRoot.mk f)
  have kill (v : A[X]) (mem : v∈K) : π v=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ mem)
  have incl : I.map C≤K := le_sup_left
  have coeff (x : A) : π (C x)=c x := rfl
  let g : (A ⧸ I) →+* B := Ideal.Quotient.lift I c (fun x hx => kill (C x) (incl (Ideal.mem_map_of_mem C hx)))
  let L := Localization.AtPrime q
  let l := algebraMap (A ⧸ I) L
  let i := l.comp ρ
  have unit : IsUnit (i d) := (IsLocalization.AtPrime.isUnit_to_map_iff L q _).mpr out
  let t := -(↑(unit.unit⁻¹) : L)*i z
  have rel : i d*t+i z=0 := by
    calc
      _ = -(i d*↑(unit.unit⁻¹))*i z+i z := by ring
      _ = 0 := by rw [show i d*↑(unit.unit⁻¹)=1 from unit.unit.mul_inv]; ring
  let v := eval₂RingHom i t
  have killed : K≤RingHom.ker v := by
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr ?_)
    · intro x hx
      change (C x).eval₂ i t=0
      rw [eval₂_C]
      change l (ρ x)=0
      rw [show ρ x=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    · change v (C d*X+C z)=0
      rw [map_add,map_mul,show v (C d)=i d from eval₂_C ..,show v X=t from eval₂_X ..,show v (C z)=i z from eval₂_C ..]
      exact rel
  have root : f.eval₂ i t=0 := by
    have hz : v (C d^n*f)=0 := killed contained
    change v (C d^n*f)=0 at hz
    rw [map_mul,map_pow,show v (C d)=i d from eval₂_C ..] at hz
    exact (unit.pow n).mul_right_inj.mp (by simpa using hz : i d^n*v f=i d^n*0)
  let h := AdjoinRoot.lift i t root
  have ker : U≤RingHom.ker h := by
    change K.map (AdjoinRoot.mk f) ≤ RingHom.ker h
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change h (AdjoinRoot.mk f x)=0
    simp only [h,AdjoinRoot.lift_mk]; exact killed hx
  let β := Ideal.Quotient.lift U h (fun x hx => ker hx)
  have left : β.comp g=l := by
    apply RingHom.ext
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact AdjoinRoot.lift_of root
  let res := (residue L).comp β
  have onto : Function.Surjective res := by
    intro x
    obtain ⟨a,ha⟩ := q.algebraMap_residueField_surjective x
    refine ⟨g a,?_⟩
    change residue L (β (g a))=x
    rw [show β (g a)=l a from RingHom.congr_fun left a]
    exact ha
  let P := RingHom.ker res
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ onto
  have under : q=P.comap g := by
    ext a
    change a∈q ↔ residue L (β (g a))=0
    rw [show β (g a)=l a from RingHom.congr_fun left a,residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L q a).symm
  let T := Localization.AtPrime P
  let r := algebraMap B T
  let ϕ := Localization.localRingHom q P g under
  have base (x : A) : ϕ (i x)=r (c x) := Localization.localRingHom_to_map q P g under (ρ x)
  have ord : ϕ t=r (π X) := by
    apply (unit.map ϕ).mul_right_inj.mp
    have a := congrArg ϕ rel
    have member : C d*X+C z∈K := le_sup_right (a := I.map C) (Ideal.mem_span_singleton_self _)
    have b := congrArg r (kill _ member)
    simp only [map_add,map_mul,map_zero] at a b
    rw [coeff,coeff,← base,← base] at b
    linear_combination a-b
  have right : ϕ.comp β=r := by
    apply RingHom.ext
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v,rfl⟩ := (show Function.Surjective (AdjoinRoot.mk f) from Ideal.Quotient.mk_surjective) x
    change ϕ (h (AdjoinRoot.mk f v))=r (π v)
    simp only [h,AdjoinRoot.lift_mk]
    have maps : ϕ.comp (eval₂RingHom i t)=r.comp π := by
      apply Polynomial.ringHom_ext
      · intro x
        change ϕ ((C x).eval₂ i t)=r (c x)
        rw [eval₂_C,base]
      · change ϕ (X.eval₂ i t)=r (π X)
        rw [eval₂_X,ord]
    exact RingHom.congr_fun maps v
  obtain ⟨E,compat⟩ := local_equiv_of_inverse_on_base g P under β left right
  exact ⟨P,inferInstance,by rw [under,Ideal.comap_comap]; rfl,E,fun x => compat (ρ x)⟩

end Resolution.ArtinSchreier
