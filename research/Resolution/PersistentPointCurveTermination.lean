import research.Resolution.PointPathDivisors
import research.Resolution.NormalOriginDivisors
import research.Resolution.PersistentAlgebraicCurveFiber

/-! Termination of repeated curve blowups in the rectified transverse plane
after any finite prefix of a persistent borderline point sequence. Normality
is used only for the original cover, before any point blowups. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries IsLocalRing
variable {k : Type*} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k

/-- After a finite polynomial point path, a full scaling cannot meet a
formal prime away from the exceptional parameter. -/
theorem point_path_excludes_scaling (a : ℕ → k) (M F V W : A) (n : ℕ)
    (path : Relation.ReflTransGen (AlgebraicPointStep p a) (0,M,F) (n,V,W))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    (ord : (V:S).order=(p-1:ℕ)) (P : Ideal S) [P.IsPrime] (off : X (1:Fin 3) ∉ P) :
    NoMixedScalingOn p P (V:S) (W:S) := by
  apply noMixedScalingOn_of_algebraic_divisors p V W ord P
  intro Q prime sub one full
  have outside : MvPolynomial.X (1:Fin 3) ∉ Q := fun mem => off (by
    have := sub mem
    change ((MvPolynomial.X (1:Fin 3) : A):S) ∈ P at this
    simpa only [MvPolynomial.coe_X] using this)
  have orig : Q ≤ RingHom.ker (MvPolynomial.constantCoeff : A →+* k) := by
    rw [← formal_origin_under]
    exact sub.trans (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.ne_top ‹P.IsPrime›)))
  obtain ⟨q,pr,ht,_,origin,initial⟩ := point_path_full_divisor p a path Q outside orig full
  exact normal_formal_origin_excludes_divisors p M F q origin (ht.trans one) initial

/-- Transport the obstruction across rectification and any translation of
the cover ordinate. -/
theorem NoMixedScalingOn.rectify {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : R ≃+* R) (J : Ideal R) (m f t : R) (h : NoMixedScalingOn p (J.comap e) m f) :
    NoMixedScalingOn p J (e m) (e f+t^p-e m*t) := by
  intro d mem nz b div
  have hd : e.symm d ∈ J.comap e := by change e (e.symm d) ∈ J; rwa [e.apply_symm_apply]
  have ne : e.symm d ≠ 0 := fun eq => nz (e.symm.injective (eq.trans (map_zero e.symm).symm))
  apply h _ hd ne (e.symm (t+b))
  have con : d^p ∣ e f+(t+b)^p-e m*(t+b) := by
    rw [show e f+(t+b)^p-e m*(t+b)=e f+t^p-e m*t+b^p-e m*b by rw [add_pow_char]; ring]
    exact div.2
  exact ⟨by simpa only [map_pow,RingEquiv.symm_apply_apply] using map_dvd e.symm div.1,
    by simpa only [map_sub,map_add,map_mul,map_pow,RingEquiv.symm_apply_apply] using map_dvd e.symm con⟩

/-- At every stage of a persistent borderline rational point sequence, the
two charts of the curve in rectified coordinates admit no infinite run.
The order of the linear coefficient and normality are tested before the
point sequence starts, and the final initial ordinate translation is arbitrary. -/
theorem persistent_point_curve_accessible (M F : A) (ord : (M:S).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:S) (F:S)))]
    (a : ℕ → k) (m f : ℕ → S) (hm : m 0=(M:S)) (hf : f 0=(F:S))
    (steps : ∀ i, IsRationalLineSuccessor p (a i) (m i) (f i) (m (i+1)) (f (i+1)))
    (n : ℕ) (b : S) :
    let e := branchEquiv (other (1:Fin 3)) 1 (Finset.notMem_erase _ _) (tails (fun r => lineDirection (a r)) n)
    Acc (fun next old : S × S => IsMixedCurveTransform p 0 2 old next)
      (e (m n),e (f n)+b^p-e (m n)*b) := by
  intro e
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  obtain ⟨V,W,s,path,lin,rep,_⟩ := algebraic_rational_point_path p a m f M F hm hf steps n
  obtain ⟨J,pr,x0,x2,off⟩ := exists_transverse_axis_prime (k := k)
  have ordn := persistent_borderline_linear_order p a m f (hm ▸ ord) steps n
  have fixed : e (X 1)=X 1 := by
    rw [branchEquiv_apply,subst_X (branch_hasSubst _ _ _),branchVariable,if_neg (Finset.notMem_erase _ _)]
  have out : X (1:Fin 3) ∉ J.comap e.toRingHom := fun mem => off (fixed ▸ mem : X 1 ∈ J)
  have good := point_path_excludes_scaling p a M F V W n path (lin ▸ ordn) (J.comap e.toRingHom) out
  have adapted := NoMixedScalingOn.rectify p e.toRingEquiv J (V:S) (W:S) (b-e s) good
  have eq : e (W:S)+(b-e s)^p-e (V:S)*(b-e s)=e (f n)+b^p-e (m n)*b := by
    rw [rep,lin,map_sub,map_add,map_pow,map_mul,sub_pow_char]; ring
  change NoMixedScalingOn p J (e (V:S)) (e (W:S)+(b-e s)^p-e (V:S)*(b-e s)) at adapted
  rw [eq,lin] at adapted
  have order : (e (m n)).order=(p-1:ℕ) := by
    rw [branchEquiv_apply,branch_order (other (1:Fin 3)) 1 (Finset.notMem_erase _ _)]
    exact ordn
  exact borderline_curve_accessible_of_no_scaling p 0 2 (by decide) _ _ order.le J x0 x2 adapted

end Resolution.ArtinSchreier
