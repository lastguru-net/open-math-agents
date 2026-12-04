import research.Resolution.PersistentBorderlineCurve
import research.Resolution.PlanePrimePowers
import Mathlib.Algebra.MvPolynomial.Division

/-! A persistent rational line sequence on a normal borderline polynomial
cover determines a height-two algebraic plane center through the origin.
Both coefficient conditions hold in its ordinary powers. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable Resolution.PointTransform
variable {k : Type*} [Field k]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k

private theorem cancel_plane_curve (P : Ideal Poly) [P.IsPrime] (height : P.height≤2)
    (xmem : MvPolynomial.X (0:Fin 3)∈P) (n : ℕ) (a b : Poly) (outside : a∉P)
    (multiple : a*b∈P^n) : b∈P^n := by
  let e := (MvPolynomial.finSuccEquiv k 2).toRingEquiv
  let J := P.map e.toRingHom
  let : J.IsPrime := Ideal.map_isPrime_of_equiv e
  have bound : J.height≤2 := (e.height_map P).trans_le height
  have xm : Polynomial.X ∈ J := by
    have h := Ideal.mem_map_of_mem e.toRingHom xmem
    change MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X 0) ∈ J at h
    rwa [MvPolynomial.finSuccEquiv_X_zero] at h
  have out : e a∉J := fun h => outside (Ideal.apply_mem_of_equiv_iff.mp h)
  have both := Ideal.mem_map_of_mem e.toRingHom multiple
  rw [map_mul,Ideal.map_pow] at both
  have result := PlanePrime.cancel_plane_prime J bound xm n (e a) (e b) out both
  apply (Ideal.apply_mem_of_equiv_iff (f := e)).mp
  rw [Ideal.map_pow]
  exact result

variable [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Through the original point there is an algebraic plane curve with the
equimultiple orders on the open set d ≠ 0. Membership is in the ordinary
ideal powers of the polynomial ring before any localization. -/
theorem persistent_borderline_plane_curve_on_graph (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    (a : ℕ → k) (m f : ℕ → Series) (hm : m 0=(M:Series)) (hf : f 0=(F:Series))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (P : Ideal Poly) (_ : P.IsPrime), P ≤ RingHom.ker ((branchGraphMap a).comp (algebraMap Poly Series)) ∧
      P.height=2 ∧ MvPolynomial.X (0:Fin 3)∈P ∧
      P ≤ RingHom.ker MvPolynomial.constantCoeff ∧ ∃ d z : Poly, MvPolynomial.constantCoeff d≠0 ∧
        M∈P^(p-1) ∧ d^p*F-z^p+d^(p-1)*M*z∈P^p := by
  classical
  obtain ⟨I,ip,graph,xmem,wider,gen,lin,t,con⟩ := persistent_rational_formal_curve_on_graph p a m f steps
  rw [hm] at lin con
  rw [hf] at con
  let j := algebraMap Poly Series
  let P := I.comap j
  let x := MvPolynomial.X (0:Fin 3) (R := k)
  have xcoe : j x=X 0 := MvPolynomial.coe_X _
  have xP : x∈P := by change j x∈I; rwa [xcoe]
  obtain ⟨H,Q,_,centers⟩ := finite_borderline_curve_centers p M F ord
  let J := Ideal.span {H,Q}
  obtain ⟨minI,minP⟩ := centers I t gen lin con
  have upper : P.height≤2 := by
    let s : Finset Poly := {H,Q}
    have eq : Ideal.span (s : Set Poly)=J := by simp [J,s]
    have member : P∈(Ideal.span (s : Set Poly)).minimalPrimes := eq ▸ minP
    have card : s.card ≤ 2 := Finset.card_le_two
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset member).trans (by exact_mod_cast card)
  have above : J≤P := minP.1.2
  have strict : Ideal.span {x} < P := by
    apply lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr xP)
    intro eq
    have plane : P.map j=Ideal.span {X (0:Fin 3)} := by rw [← eq,Ideal.map_span,Set.image_singleton,xcoe]
    have inc : J.map j ≤ Ideal.span {X (0:Fin 3)} := plane ▸ Ideal.map_mono above
    exact wider (minI.2 ⟨formal_variable_span_isPrime _,inc⟩ ((Ideal.span_singleton_le_iff_mem _).mpr xmem))
  have prime : (Ideal.span {x}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)).mpr MvPolynomial.X_prime
  have one : 1≤(Ideal.span {x}).height := by
    rw [Order.one_le_iff_ne_zero,Ne,Ideal.height_eq_zero_iff_eq_bot,Ideal.span_singleton_eq_bot]
    exact MvPolynomial.X_ne_zero _
  have lower : (2:ℕ∞)≤P.height := (add_le_add_left one 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime strict)
  have origin : P ≤ RingHom.ker MvPolynomial.constantCoeff := by
    intro g hg
    change MvPolynomial.constantCoeff g=0
    by_contra nz
    have unit : IsUnit (g:Series) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
      rw [← coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]; exact nz))
    exact ip.ne_top (I.eq_top_of_isUnit_mem hg unit)
  have ordinary (g : Poly) (r : ℕ) (h : (g:Series)∈I^r) : g∈P^r := by
    have localOrder := (local_order_of_minimal_formal_branch p J I minI g r).mp (by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I,← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ h)
    change algebraMap _ (Localization.AtPrime P) g ∈ IsLocalRing.maximalIdeal _^r at localOrder
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P,← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at localOrder
    obtain ⟨s,outside,multiple⟩ := localOrder
    exact cancel_plane_curve P upper xP r s g outside multiple
  obtain ⟨d,z,unit,along⟩ := polynomial_hasse_ordinate p M F ord
  exact ⟨P,inferInstance,(fun _ hx => graph hx),upper.antisymm lower,xP,origin,d,z,unit,ordinary _ _ lin,
    ordinary _ p ((along I lin).2.mp ⟨t,con⟩)⟩

/-- Ordinary polynomial powers certify the orders along the algebraic plane center. -/
theorem persistent_borderline_algebraic_plane_curve (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    (a : ℕ → k) (m f : ℕ → Series) (hm : m 0=(M:Series)) (hf : f 0=(F:Series))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1))) :
    ∃ (P : Ideal Poly) (_ : P.IsPrime), P.height=2 ∧ MvPolynomial.X (0:Fin 3)∈P ∧
      P ≤ RingHom.ker MvPolynomial.constantCoeff ∧ ∃ d z : Poly, MvPolynomial.constantCoeff d≠0 ∧
        M∈P^(p-1) ∧ d^p*F-z^p+d^(p-1)*M*z∈P^p := by
  obtain ⟨P,pr,_,rest⟩ := persistent_borderline_plane_curve_on_graph p M F ord a m f hm hf steps
  exact ⟨P,pr,rest⟩

end Resolution.ArtinSchreier
