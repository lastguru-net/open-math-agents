import research.Resolution.DivisorialScalingDescent
import research.Resolution.PointChartLocalEquiv

/-! A full-order divisor missing the exceptional parameter pulls back to
a full-order divisor of the original polynomial equation along a finite
path of actual rational point blowups. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform IsLocalRing MvPolynomial
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k

private theorem pull_mixed_order {R : Type*} [CommRing R] [IsLocalRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (x c m f : R) (lin : m ∈ maximalIdeal R^(p-1))
    (con : ∃ t : R, f-t^p+m*t ∈ maximalIdeal R^p) :
    x^(p-1)*m ∈ maximalIdeal R^(p-1) ∧ ∃ b : R,
      x^p*(f+c^p-m*c)-b^p+(x^(p-1)*m)*b ∈ maximalIdeal R^p := by
  obtain ⟨t,ht⟩ := con
  refine ⟨(maximalIdeal R^(p-1)).mul_mem_left _ lin,x*(t+c),?_⟩
  have pred : x^(p-1)*x=x^p := by rw [← pow_succ,Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero]
  have eq : x^p*(f+c^p-m*c)-(x*(t+c))^p+(x^(p-1)*m)*(x*(t+c))=x^p*(f-t^p+m*t) := by
    rw [mul_pow,add_pow_char]
    linear_combination m*(t+c)*pred
  rw [eq]
  exact (maximalIdeal R^p).mul_mem_left _ ht

/-- At each step the old and new polynomial local rings are isomorphic
off the exceptional parameter. A full-order divisor there on the new
chart induces one of the same height on the old chart. -/
theorem point_step_full_divisor (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ → k)
    {u v : ℕ × A × A} (step : AlgebraicPointStep p a u v) (P : Ideal A) [P.IsPrime]
    (out : X (1:Fin 3) ∉ P) (full : HasMixedOrderAt p v.2.1 v.2.2 P) :
    let g := (Singularity.pointChart 1 (lineDirection (a u.1))).toRingHom
    (P.comap g).height=P.height ∧ X (1:Fin 3) ∉ P.comap g ∧ HasMixedOrderAt p u.2.1 u.2.2 (P.comap g) := by
  let g := (Singularity.pointChart 1 (lineDirection (a u.1))).toRingHom
  let Q := P.comap g
  let L := Localization.AtPrime Q
  let T := Localization.AtPrime P
  let l := algebraMap A L
  let r := algebraMap A T
  let : CharP T p := charP_of_injective_ringHom (algebraMap k T).injective p
  obtain ⟨E,base⟩ := pointChart_local_equiv 1 (lineDirection (a u.1)) P out
  have dim := ringKrullDim_eq_of_ringEquiv E
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q L,IsLocalization.AtPrime.ringKrullDim_eq_height P T] at dim
  have back (x : A) : E.symm (r (g x))=l x := E.symm_apply_eq.mpr (base x).symm
  have mem (n : ℕ) {z : T} (h : z ∈ maximalIdeal T^n) : E.symm z ∈ maximalIdeal L^n := by
    have mapped := Ideal.mem_map_of_mem E.symm.toRingHom h
    have eq : (maximalIdeal T).map E.symm.toRingHom = maximalIdeal L :=
      IsLocalRing.map_maximalIdeal_of_surjective E.symm.toRingHom E.symm.surjective
    rw [Ideal.map_pow,eq] at mapped
    exact mapped
  obtain ⟨_,c,hm,hf⟩ := step
  change g u.2.1=_ at hm
  change g u.2.2=_ at hf
  obtain ⟨lin,con⟩ := full
  obtain ⟨oldM,b,oldF⟩ := pull_mixed_order p (r (X 1)) (r (C c)) _ _ lin con
  have mp : r (g u.2.1)=(r (X 1))^(p-1)*r v.2.1 := by rw [hm,map_mul,map_pow]
  have fp : r (g u.2.2)=(r (X 1))^p*(r v.2.2+(r (C c))^p-r v.2.1*r (C c)) := by
    rw [hf,map_mul,map_pow,map_sub,map_add,map_mul,map_pow]
  rw [← mp] at oldM oldF
  rw [← fp] at oldF
  refine ⟨WithBot.coe_injective dim,?_,?_,E.symm b,?_⟩
  · change g (X 1) ∉ P
    rwa [show g (X 1)=X 1 from Singularity.pointChart_X_self ..]
  · simpa only [back] using mem _ oldM
  · simpa only [map_add,map_sub,map_mul,map_pow,back] using mem _ oldF

/-- The pullback of a prime through the origin on a point chart is
again through the origin, for any rational direction on that chart. -/
theorem pointChart_comap_le_origin (j : Fin 3) (t : Fin 3 → k) (P : Ideal A)
    (atOrigin : P ≤ RingHom.ker (constantCoeff : A →+* k)) :
    P.comap (Singularity.pointChart j t).toRingHom ≤ RingHom.ker (constantCoeff : A →+* k) := by
  let g := (Singularity.pointChart j t).toRingHom
  have eq : (constantCoeff : A →+* k).comp g=constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a; change constantCoeff (g (C a))=_
      rw [show g (C a)=C a from (Singularity.pointChart j t).commutes a]
    · intro i
      by_cases h : i=j
      · subst i; change constantCoeff (g (X j))=_
        rw [show g (X j)=X j from Singularity.pointChart_X_self ..]
      · change constantCoeff (g (X i))=_
        rw [show g (X i)=_ from Singularity.pointChart_X_of_ne t h]
        simp
  intro z hz
  exact (RingHom.congr_fun eq z).symm.trans (atOrigin hz)

/-- A terminal full-order divisor off the exceptional parameter persists
back to the starting polynomial local model of the path. -/
theorem point_path_full_divisor (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ → k)
    {u v : ℕ × A × A} (path : Relation.ReflTransGen (AlgebraicPointStep p a) u v)
    (P : Ideal A) [P.IsPrime] (out : X (1:Fin 3) ∉ P) (atOrigin : P ≤ RingHom.ker (constantCoeff : A →+* k))
    (full : HasMixedOrderAt p v.2.1 v.2.2 P) :
    ∃ (Q : Ideal A) (_ : Q.IsPrime), Q.height=P.height ∧ X (1:Fin 3) ∉ Q ∧
      Q ≤ RingHom.ker (constantCoeff : A →+* k) ∧ HasMixedOrderAt p u.2.1 u.2.2 Q := by
  induction path generalizing P with
  | refl => exact ⟨P,inferInstance,rfl,out,atOrigin,full⟩
  | tail earlier step ih =>
    obtain ⟨same,miss,prev⟩ := point_step_full_divisor p a step P out full
    obtain ⟨Q,pr,ht,off,orig,h⟩ := ih _ miss (pointChart_comap_le_origin _ _ P atOrigin) prev
    exact ⟨Q,pr,ht.trans same,off,orig,h⟩

end Resolution.ArtinSchreier
