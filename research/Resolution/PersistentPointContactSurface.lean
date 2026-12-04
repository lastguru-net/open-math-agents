import research.Resolution.SmoothPointSurfaceChart
import research.Resolution.RecenterExceptionalCurve
import Mathlib.Algebra.MvPolynomial.Division

/-! A fixed smooth algebraic contact surface through all full-order
centers of a rational point path on a borderline mixed cover. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.ContactSurface IsLocalRing
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k

/-- Successively substitute and divide the same surface equation by
the exceptional variable on each point chart. -/
def pointSurfacePath (H : A) (j : ℕ → Fin 3) (t : ℕ → Fin 3 → k) : ℕ → A
  | 0 => H
  | n+1 => (Singularity.pointChart (j n) (t n) (pointSurfacePath H j t n)).divMonomial (Finsupp.single (j n) 1)

/-- The initial surface is chosen before the point path. At each full-order
stage it remains smooth, it constrains the next direction to its tangent
plane, and its equation contains every full-order prime of the actual
algebraic cover. The derivative certificate also persists if the next
blowup uses a different permissible center. -/
theorem persistent_point_contact_surface [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (i : Fin 3) (g F : A)
    (ord : (g:S).order=(p-1:ℕ)) (pure : MvPowerSeries.coeff (Finsupp.single i (p-1)) (g:S)≠0) :
    ∃ H : A, MvPolynomial.constantCoeff H=0 ∧ MvPolynomial.constantCoeff (MvPolynomial.pderiv i H)≠0 ∧
      Polynomial.C H∈Ideal.derivativeIter k (p-1) (Ideal.span {coverPolynomial p g F}) ∧
      ∀ (N : ℕ) (j : ℕ → Fin 3) (t : ℕ → Fin 3 → k) (M W : ℕ → A), M 0=g →
        (∀ n<N, Singularity.pointChart (j n) (t n) (M n)=MvPolynomial.X (j n)^(p-1)*M (n+1)) →
        (∀ n≤N, ∃ (Q : Ideal (Polynomial S)) (_ : Q.IsPrime), algebraMap _ (Localization.AtPrime Q)
          (coverPolynomial p (M n:S) (W n:S))∈(maximalIdeal (Localization.AtPrime Q))^p) →
        let V := pointSurfacePath H j t
        (∀ n≤N, SmoothPolynomialSurfaceOrigin (V n) ∧ MvPolynomial.constantCoeff (V n)=0 ∧ (∃ l, MvPolynomial.constantCoeff (MvPolynomial.pderiv l (V n))≠0) ∧
          let G := coverPolynomial p (M n) (W n)
          (∀ (Q : Ideal (Polynomial A)) [Q.IsPrime], algebraMap _ (Localization.AtPrime Q) G∈
            (maximalIdeal (Localization.AtPrime Q))^p → Polynomial.C (V n)∈Q) ∧
          ∀ (J : Ideal (Polynomial A)) (a : Polynomial A), a∈J → G∈J^p →
            HasContactTransform k p a G (Polynomial.C (V n)) (AlgebraicGeometry.affineBlowUpAlgebra J a)) ∧
        ∀ n<N, IsSurfacePointChart (j n) (t n) (V n) (V (n+1)) ∧
          Singularity.pointChart (j n) (t n) (V n)=MvPolynomial.X (j n)*V (n+1) ∧
          (∑ l, (if l=j n then 1 else t n l)*MvPolynomial.constantCoeff (MvPolynomial.pderiv l (V n)))=0 ∧
          ∃ l, l≠j n ∧ MvPolynomial.constantCoeff (MvPolynomial.pderiv l (V (n+1)))≠0 := by
  obtain ⟨H,z,smooth,base,ambient⟩ := borderline_polynomial_contact p i g F ord pure
  refine ⟨H,z,smooth,ambient,?_⟩
  intro N j t M W start div live V
  let m := p-1
  let B := MvPolynomial.idealOfVars (Fin 3) k
  have hp := (Fact.out : p.Prime).one_lt
  have pos : m≠0 := by dsimp [m]; omega
  have mEq : 1+(m-1)=m := by omega
  have along (n : ℕ) (hn : n≤N) : M n∈B^m := by
    obtain ⟨Q,prime,high⟩ := live n hn
    exact Singularity.le_ord_iff_mem_pow.mp (linear_order_of_mixed_cover_prime p _ _ Q high)
  let valid (n : ℕ) := V n∈Ideal.derivativeIter k (m-1) (Ideal.span {M n}) ∧
    MvPolynomial.constantCoeff (V n)=0 ∧ ∃ l, MvPolynomial.constantCoeff (MvPolynomial.pderiv l (V n))≠0
  have advance (n : ℕ) (hn : n<N) (v : valid n) : valid (n+1) ∧
      Singularity.pointChart (j n) (t n) (V n)=MvPolynomial.X (j n)*V (n+1) ∧
      (∑ l, (if l=j n then 1 else t n l)*MvPolynomial.constantCoeff (MvPolynomial.pderiv l (V n)))=0 ∧
      ∃ l, l≠j n ∧ MvPolynomial.constantCoeff (MvPolynomial.pderiv l (V (n+1)))≠0 := by
    obtain ⟨h,eq,der⟩ := polynomial_point_contact m pos (j n) (t n) (M n) (V n) (M (n+1)) (along n hn.le) v.1 (div n hn)
    have vh : V (n+1)=h := by
      change (Singularity.pointChart (j n) (t n) (V n)).divMonomial _=h
      rw [eq]; exact MvPolynomial.divMonomial_monomial_mul _ _
    rw [← vh] at eq der
    have incl : Ideal.span {M (n+1)}≤B^(1+(m-1)) := by
      rw [mEq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (along _ hn))
    have closed : MvPolynomial.constantCoeff (V (n+1))=0 := Singularity.mem_idealOfVars_iff.mp
      (by simpa only [pow_one] using (Ideal.derivativeIter_le_pow (k := k) (a := 1) (r := m-1) incl der))
    obtain ⟨l,ne,non⟩ := smooth_surface_point_successor (j n) (t n) (V n) (V (n+1)) v.2.2 eq closed
    have plane := (point_surface_jet _ _ _ _ eq).1.symm.trans closed
    exact ⟨⟨der,closed,l,non⟩,eq,plane,l,ne,non⟩
  have all (n : ℕ) (hn : n≤N) : valid n := by
    induction n with
    | zero => exact ⟨start ▸ base,z,i,smooth⟩
    | succ n ih => exact (advance n hn (ih (Nat.le_of_succ_le hn))).1
  refine ⟨?_,fun n hn => ?_⟩
  case refine_2 =>
    obtain ⟨_,eq,plane,trans⟩ := advance n hn (all n hn.le)
    exact ⟨surface_point_chart _ _ _ _ eq trans,eq,plane,trans⟩
  intro n hn
  obtain ⟨der,atOrigin,trans⟩ := all n hn
  refine ⟨smooth_surface_origin _ atOrigin trans,atOrigin,trans,?_⟩
  intro G
  have cert := mixed_cover_contact_from_linear p (M n) (W n) _ der
  change Polynomial.C (V n)∈Ideal.derivativeIter k ((m-1)+1) (Ideal.span {G}) at cert
  rw [Nat.sub_one_add_one pos] at cert
  exact ⟨fun Q _ high => derivative_contact_at_prime p (Fact.out : p.Prime).ne_zero G _ cert Q high,
    fun J a ha pow => affine_blowup_contact J (IsNoetherian.noetherian _) a ha p (Fact.out : p.Prime).ne_zero G _ pow cert⟩

end Resolution.ArtinSchreier
