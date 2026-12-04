import research.Resolution.ExceptionalCurvePermissibility

/-! All full-order primes on a completed transverse chart lie over the
smooth exceptional graph or at its closed point. The closed ordinate is
explicit over the ground field. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]
local notation "S" => TernarySeries k
local notation:max "Base" i:arg => MvPowerSeries {l : Fin 3 // l≠i} k

private theorem graph_or_closed (I P : Ideal S) [P.IsPrime] (inside : I≤P)
    (line : Nonempty ((S ⧸ I) ≃+* PowerSeries k)) : P=I ∨ P=maximalIdeal S := by
  obtain ⟨e⟩ := line
  let ψ := e.toRingHom.comp (Ideal.Quotient.mk I)
  have onto : Function.Surjective ψ := e.surjective.comp Ideal.Quotient.mk_surjective
  have ker : RingHom.ker ψ=I := by
    ext x; change e (Ideal.Quotient.mk I x)=0 ↔ x∈I
    rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
  have pull : (P.map ψ).comap ψ=P := by rw [Ideal.comap_map_of_surjective' _ onto,ker,sup_eq_left.mpr inside]
  by_cases zero : P.map ψ=⊥
  · left; rw [← pull,zero]; exact ker
  · right
    have pr := Ideal.map_isPrime_of_surjective onto (ker ▸ inside : RingHom.ker ψ≤P)
    have : (P.map ψ).IsMaximal := pr.isMaximal_of_ne_bot zero
    exact IsLocalRing.eq_maximalIdeal (pull ▸ Ideal.comap_isMaximal_of_surjective ψ onto (K := P.map ψ))

private theorem ordinary_center_cover (p : ℕ) [Fact p.Prime] [CharP k p] (P : Ideal S) (t g F : S)
    (lin : g∈P^(p-1)) (con : t^p-g*t+F∈P^p) :
    coverPolynomial p g F∈(LocalPolynomialOrder.center P t)^p := by
  let Q := LocalPolynomialOrder.center P t
  let W := Polynomial.X-Polynomial.C t
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  let : CharP (Polynomial S) p := charP_of_injective_ringHom Polynomial.C_injective p
  have wm : W∈Q := by change (Polynomial.X-Polynomial.C t).eval t∈P; simp
  have coeff (n : ℕ) (x : S) (mem : x∈P^n) : Polynomial.C x∈Q^n := by
    apply Ideal.pow_right_mono (I := P.map Polynomial.C) (J := Q) ?_ n
    · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem Polynomial.C mem
    · apply Ideal.map_le_iff_le_comap.mpr
      intro a ha; change (Polynomial.C a).eval t∈P; simpa using ha
  have linW := Ideal.mul_mem_mul (coeff _ _ lin) wm
  have poweq : Q^(p-1)*Q=Q^p := by rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]
  have high : Polynomial.C g*W∈Q^p := poweq ▸ linW
  have eq : coverPolynomial p g F=W^p-Polynomial.C g*W+Polynomial.C (t^p-g*t+F) := by
    simp only [W,sub_pow_char,coverPolynomial,map_add,map_sub,map_mul,map_pow]
    ring
  exact eq ▸ (Q^p).add_mem ((Q^p).sub_mem (Ideal.pow_mem_pow wm _) high) (coeff _ _ con)

private theorem comap_center (P : Ideal S) (t : S) : (LocalPolynomialOrder.center P t).comap Polynomial.C=P := by
  ext x; change (Polynomial.C x).eval t∈P ↔ x∈P; rw [Polynomial.eval_C]

private theorem constant_at_origin (x : S) : x∈maximalIdeal S ↔ constantCoeff x=0 := by
  rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]

/-- Every exceptional prime of full order specializes to the same rational
closed point, which itself has full order. The only other possibility is
a single regular graph curve, with ordinary order-p along its whole ideal. -/
theorem exceptional_full_order_curve_or_point [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : Fin 3) (ij : i≠j) (g F : S) (same : g.order=(p-1:ℕ))
    (pure : coeff (Finsupp.single i (p-1)) g≠0) :
    let r := (frobeniusEquiv k p).symm (-constantCoeff F)
    let O := LocalPolynomialOrder.center (maximalIdeal S) (C r)
    ∃ b : Base i, constantCoeff b=0 ∧
      ∀ (Q : Ideal (Polynomial S)) [Q.IsPrime], Polynomial.C (X j)∈Q →
        algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g F)∈(maximalIdeal (Localization.AtPrime Q))^p →
        Q≤O ∧ coverPolynomial p g F∈O^p ∧
          (Q=O ∨ (Q.comap Polynomial.C=Ideal.span {X j,X i+transverseBase i b} ∧ coverPolynomial p g F∈Q^p)) := by
  intro r O
  let m := maximalIdeal S
  let G := coverPolynomial p g F
  let w := List.replicate ((p-1)-1) i
  let H := iteratedPartial w g
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨zz,nz⟩ := transverse_partial_smooth p i (p-1) (by omega) (by omega) g same pure
  obtain ⟨b,zero,assoc⟩ := smooth_equation_is_section i H zz nz
  let I := (Ideal.span {X j,X i+transverseBase i b} : Ideal S)
  have line := (graph_curve_powers i j ij b zero).1
  have gzero : constantCoeff g=0 := one_le_order_iff_constCoeff_eq_zero.mp (by rw [same]; exact_mod_cast (by omega : 1≤p-1))
  have gO : Polynomial.C g∈O := by change (Polynomial.C g).eval (C r)∈m; rw [Polynomial.eval_C]; exact (constant_at_origin _).mpr gzero
  have GO : G∈O := by
    change (coverPolynomial p g F).eval (C r)∈m
    rw [constant_at_origin]
    simp only [coverPolynomial,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,map_add,map_sub,map_pow,map_mul,constantCoeff_C,gzero,zero_mul,sub_zero]
    rw [show r^p= -constantCoeff F from frobenius_apply_frobeniusEquiv_symm k p _]; simp
  have outer (T : Ideal (Polynomial S)) [T.IsPrime] (tg : Polynomial.C g∈T) (tf : G∈T) (tm : T.comap Polynomial.C=m) : T=O :=
    mixed_cover_prime_ext p g F T O tg tf gO GO (tm.trans (comap_center m (C r)).symm)
  refine ⟨b,zero,?_⟩
  intro Q prime exc high
  let P := Q.comap Polynomial.C
  have cq : Polynomial.C g∈Q := mixed_cover_contact_at_prime p g F Q high [] (by simp; omega)
  have qG : G∈Q := (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mp (Ideal.pow_le_self (by omega : p≠0) high)
  have hit : H∈P := mixed_cover_contact_at_prime p g F Q high w (by simp [w]; omega)
  have inc : I≤P := Ideal.span_le.mpr (by
    rintro _ (rfl|h)
    · exact exc
    · obtain rfl := Set.mem_singleton_iff.mp h; exact (P.mem_iff_of_associated assoc).mp hit)
  rcases graph_or_closed I P inc line with curve|closed
  · obtain ⟨_,t,center,linear,constant⟩ := mixed_cover_powers_on_graph p i j ij b zero g F Q curve high
    have power : G∈Q^p := center ▸ ordinary_center_cover p P t g F linear constant
    let T := LocalPolynomialOrder.center m t
    have up : Q≤T := by
      rw [center]
      exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal (inferInstance : P.IsPrime).ne_top)
    have eq := outer T (up cq) (up qG) (comap_center m t)
    have incl : Q≤O := eq ▸ up
    exact ⟨incl,Ideal.pow_right_mono incl p power,Or.inr ⟨curve,power⟩⟩
  · have eq := outer Q cq qG closed
    have localPower : G∈Q^p := by
      have max : Q.IsMaximal := eq ▸ (inferInstance : O.IsMaximal)
      exact (LocalPolynomialOrder.mem_local_pow_iff Q G p).mp high
    exact ⟨eq.le,eq ▸ localPower,Or.inl eq⟩

end Resolution.ArtinSchreier
