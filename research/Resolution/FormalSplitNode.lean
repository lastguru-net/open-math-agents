import research.Resolution.BinaryTangentNormality
import research.Resolution.CompleteLocalParameters
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! Splitting a formal surface equation with transverse tangent planes by
successive corrections in powers of the maximal ideal. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open IsLocalRing MvPowerSeries
universe u
variable {k : Type u} [Field k]

private abbrev m := maximalIdeal (Series k)
private abbrev Index := Fin 3 →₀ ℕ

private theorem mem_power {f : Series k} {n : ℕ} :
    f ∈ m^n ↔ ∀ d : Index, d.degree < n → coeff d f = 0 := by
  change f ∈ (maximalIdeal (MvPowerSeries (Fin 3) k))^n ↔ _
  rw [maximalIdeal_eq_span_range_X,mem_span_range_X_pow_iff_le_order]
  exact ⟨fun h d hd => coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) h),nat_le_order⟩

/-- Decompose a series as a sum of a multiple of y, a multiple of z and a
series in x alone. Choosing the y terms first makes the splitting additive. -/
private def peel (i : Fin 3) (test : Index → Prop) [DecidablePred test] (f : Series k) : Series k :=
  fun d => if test d then coeff (d + Finsupp.single i 1) f else 0
private abbrev peelY (f : Series k) := peel 1 (fun _ => True) f
private abbrev peelZ (f : Series k) := peel 2 (fun d => d 1 = 0) f
private def axisPart (f : Series k) : Series k :=
  fun d => if d 1 = 0 ∧ d 2 = 0 then coeff d f else 0

private theorem peel_sub (i : Fin 3) (test : Index → Prop) [DecidablePred test] (f g : Series k) :
    peel i test (f-g) = peel i test f - peel i test g := by
  ext d
  change (if test d then coeff _ (f-g) else 0) = _
  rw [map_sub]
  change (if test d then coeff _ (f-g) else 0) = (if test d then coeff _ f else 0) - (if test d then coeff _ g else 0)
  by_cases h : test d <;> simp [h]

private theorem peel_mem (i : Fin 3) (test : Index → Prop) [DecidablePred test] {f : Series k} {n : ℕ}
    (h : f ∈ m^(n+1)) : peel i test f ∈ m^n := by
  apply mem_power.mpr
  intro d hd
  change (if test d then coeff (d + Finsupp.single i 1) f else 0) = 0
  split_ifs
  · apply mem_power.mp h
    simpa [Finsupp.degree_single] using Nat.add_lt_add_right hd 1
  · rfl

private theorem decompose_series (f : Series k) :
    f = X 1 * peelY f + X 2 * peelZ f + axisPart f := by
  ext d
  simp only [map_add,X_def,coeff_monomial_mul,Finsupp.single_le_iff,one_mul]
  change coeff d f = (if 1 ≤ d 1 then peelY f (d - Finsupp.single 1 1) else 0) +
    (if 1 ≤ d 2 then peelZ f (d - Finsupp.single 2 1) else 0) +
    (if d 1 = 0 ∧ d 2 = 0 then coeff d f else 0)
  have unrelated : (d - Finsupp.single (2 : Fin 3) 1 : Index) 1 = d 1 := by simp
  by_cases hy : 1 ≤ d 1 <;> by_cases hz : 1 ≤ d 2
  all_goals simp_all [peel,tsub_add_cancel_of_le,Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]

private def improve (E : Series k) (p : Series k × Series k) : Series k × Series k :=
  (peelZ (E-p.1*p.2),peelY (E-p.1*p.2))

private def small (p : Series k × Series k) := p.1 ∈ m^2 ∧ p.2 ∈ m^2
private def close (n : ℕ) (p q : Series k × Series k) :=
  p.1-q.1 ∈ m^n ∧ p.2-q.2 ∈ m^n

private theorem improve_small {E : Series k} (hE : E ∈ m^3) (p : Series k × Series k) (hp : small p) :
    small (improve E p) := by
  have prod : p.1*p.2 ∈ m^4 := (pow_add (m (k := k)) 2 2).symm ▸ Ideal.mul_mem_mul hp.1 hp.2
  have err := (m (k := k)^3).sub_mem hE (Ideal.pow_le_pow_right (by decide : 3 ≤ 4) prod)
  exact ⟨peel_mem 2 (fun d => d 1 = 0) err,peel_mem 1 (fun _ => True) err⟩

private theorem improve_close (E : Series k) (n : ℕ) {p q : Series k × Series k}
    (hp : small p) (hq : small q) (h : close n p q) : close (n+1) (improve E p) (improve E q) := by
  have one : (p.1-q.1)*p.2 ∈ m^(n+2) := (pow_add (m (k := k)) n 2).symm ▸ Ideal.mul_mem_mul h.1 hp.2
  have two : (p.2-q.2)*q.1 ∈ m^(n+2) := (pow_add (m (k := k)) n 2).symm ▸ Ideal.mul_mem_mul h.2 hq.1
  have err : (E-p.1*p.2)-(E-q.1*q.2) ∈ m^(n+2) := by
    convert (m (k := k)^(n+2)).neg_mem ((m (k := k)^(n+2)).add_mem one two) using 1
    ring
  change peelZ _ - peelZ _ ∈ _ ∧ peelY _ - peelY _ ∈ _
  rw [← peel_sub,← peel_sub]
  exact ⟨peel_mem 2 (fun d => d 1 = 0) err,peel_mem 1 (fun _ => True) err⟩

private theorem limit_of_steps (f : ℕ → Series k)
    (step : ∀ n : ℕ, f (n+1)-f n ∈ m^n) : ∃ L : Series k, ∀ n : ℕ, L-f n ∈ m^n := by
  let L : Series k := fun d => coeff d (f (d.degree+1))
  have stationary (d : Index) (i j : ℕ) (lo : d.degree < i) (le : i ≤ j) :
      coeff d (f j) = coeff d (f i) := by
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      have zero := mem_power.mp (step j) d (lo.trans_le h)
      rw [map_sub,sub_eq_zero] at zero
      exact zero.trans ih
  refine ⟨L,fun n => mem_power.mpr ?_⟩
  intro d hd
  rw [map_sub,sub_eq_zero]
  exact (stationary d (d.degree+1) n (Nat.lt_succ_self _) hd).symm

private theorem eq_of_close_all {f g : Series k} (h : ∀ n : ℕ, f-g ∈ m^n) : f=g := by
  ext d
  exact sub_eq_zero.mp ((map_sub (coeff d) f g).symm.trans (mem_power.mp (h _) d (Nat.lt_succ_self _)))

private theorem fixed_point_in_square (T : Series k × Series k → Series k × Series k)
    (stays : ∀ p, small p → small (T p))
    (shrinks : ∀ n : ℕ, ∀ {p q}, small p → small q → close n p q → close (n+1) (T p) (T q)) :
    ∃ p, small p ∧ T p = p := by
  let p : ℕ → Series k × Series k := fun n => Nat.rec (0,0) (fun _ q => T q) n
  have sm (i : ℕ) : small (p i) := by
    induction i with
    | zero => exact ⟨Ideal.zero_mem _,Ideal.zero_mem _⟩
    | succ i ih => exact stays _ ih
  have jump (i : ℕ) : close i (p (i+1)) (p i) := by
    induction i with
    | zero => simp [close]
    | succ i ih => exact shrinks i (sm (i+1)) (sm i) ih
  obtain ⟨U,hu⟩ := limit_of_steps (fun i => (p i).1) (fun i => (jump i).1)
  obtain ⟨V,hv⟩ := limit_of_steps (fun i => (p i).2) (fun i => (jump i).2)
  let L := (U,V)
  have smL : small L :=
    ⟨by simpa using (m (k := k)^2).add_mem (hu 2) (sm 2).1,
     by simpa using (m (k := k)^2).add_mem (hv 2) (sm 2).2⟩
  have approx (n : ℕ) : close n (T L) L := by
    have H := shrinks n smL (sm n) ⟨hu n,hv n⟩
    change (T L).1-(p (n+1)).1 ∈ _ ∧ (T L).2-(p (n+1)).2 ∈ _ at H
    constructor
    · apply Ideal.pow_le_pow_right (Nat.le_succ n)
      convert (m (k := k)^(n+1)).sub_mem H.1 (hu (n+1)) using 1
      dsimp [L]
      ring
    · apply Ideal.pow_le_pow_right (Nat.le_succ n)
      convert (m (k := k)^(n+1)).sub_mem H.2 (hv (n+1)) using 1
      dsimp [L]
      ring
  exact ⟨L,smL,Prod.ext (eq_of_close_all fun n => (approx n).1) (eq_of_close_all fun n => (approx n).2)⟩

private theorem split_fixed_point (E : Series k) (hE : E ∈ m^3) :
    ∃ p : Series k × Series k, small p ∧ improve E p = p :=
  fixed_point_in_square (improve E) (improve_small hE) (improve_close E)

/-- A formal equation with quadratic part yz splits into a product of two
independent parameters and a series supported on powers of x. This includes
characteristic two. -/
theorem split_node_parameters (F : Series k) (jet : F-X 1*X 2 ∈ maximalIdeal (Series k)^3) :
    ∃ U V H : Series k, U ∈ maximalIdeal (Series k)^2 ∧ V ∈ maximalIdeal (Series k)^2 ∧ H ∈ maximalIdeal (Series k)^3 ∧
      (∀ d : Fin 3 →₀ ℕ, (d 1 ≠ 0 ∨ d 2 ≠ 0) → coeff d H = 0) ∧
      F = (X 1+U)*(X 2+V)+H := by
  let E := F-X 1*X 2
  obtain ⟨⟨U,V⟩,sm,fix⟩ := split_fixed_point E jet
  let r := E-U*V
  have fy : peelY r = V := congrArg Prod.snd fix
  have fz : peelZ r = U := congrArg Prod.fst fix
  have dec := decompose_series r
  rw [fy,fz] at dec
  have prod : U*V ∈ m^4 := (pow_add (m (k := k)) 2 2).symm ▸ Ideal.mul_mem_mul sm.1 sm.2
  have hr : r ∈ m^3 := (m (k := k)^3).sub_mem jet (Ideal.pow_le_pow_right (by decide : 3 ≤ 4) prod)
  refine ⟨U,V,axisPart r,sm.1,sm.2,mem_power.mpr ?_,?_,?_⟩
  · intro d hd
    change (if _ then coeff d r else 0) = 0
    simp [mem_power.mp hr d hd]
  · intro d hd
    change (if d 1 = 0 ∧ d 2 = 0 then coeff d r else 0) = 0
    exact if_neg (by tauto)
  · dsimp [r,E] at dec
    linear_combination dec


private theorem on_axis (d : Index) (hy : d 1 = 0) (hz : d 2 = 0) :
    d = Finsupp.single 0 (d 0) := by
  ext i
  fin_cases i <;> simp [hy,hz]

private theorem axis_factor {H : Series k} (hn : H ≠ 0) (ht : H ∈ m^3)
    (axis : ∀ d : Index, (d 1 ≠ 0 ∨ d 2 ≠ 0) → coeff d H = 0) :
    ∃ (n : ℕ) (W : Series k), IsUnit W ∧ H = X 0 ^ (n+3) * W := by
  classical
  have some : ∃ t : ℕ, coeff (Finsupp.single 0 t) H ≠ 0 := by
    by_contra! h
    apply hn
    ext d
    rw [map_zero]
    by_cases y : d 1 = 0
    · by_cases z : d 2 = 0
      · exact (congrArg (fun e => coeff e H) (on_axis d y z)).trans (h (d 0))
      · exact axis d (Or.inr z)
    · exact axis d (Or.inl y)
  let t := Nat.find some
  have nz : coeff (Finsupp.single (0 : Fin 3) t) H ≠ 0 := Nat.find_spec some
  have low : 3 ≤ t := by
    by_contra! small
    exact nz (mem_power.mp ht _ (by simpa [Finsupp.degree_single] using small))
  let W : Series k := fun d => coeff (d + Finsupp.single 0 t) H
  have unit : IsUnit W := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by
    change coeff (0 + Finsupp.single (0 : Fin 3) t) H ≠ 0
    simpa using nz))
  refine ⟨t-3,W,unit,?_⟩
  rw [Nat.sub_add_cancel low,X_pow_eq]
  ext d
  rw [coeff_monomial_mul]
  split_ifs with le
  · change coeff d H = 1 * coeff (d-Finsupp.single 0 t + Finsupp.single 0 t) H
    rw [tsub_add_cancel_of_le le,one_mul]
  · by_cases y : d 1 = 0
    · by_cases z : d 2 = 0
      · have lt : d 0 < t := Nat.lt_of_not_ge (fun h => le (Finsupp.single_le_iff.mpr h))
        rw [on_axis d y z]
        exact not_ne_iff.mp (Nat.find_min some lt)
      · exact axis d (Or.inr z)
    · exact axis d (Or.inl y)


private theorem variables_equiv_over (p : Fin 3 → Series k)
    (gen : Ideal.span (Set.range p) = maximalIdeal (Series k)) :
    ∃ e : Series k ≃+* Series k, (∀ a, e (C a) = C a) ∧ ∀ i, e (X i) = p i := by
  let : IsAdicComplete (maximalIdeal (Series k)) (Series k) := by
    change IsAdicComplete (maximalIdeal (MvPowerSeries (Fin 3) k)) _
    rw [maximalIdeal_eq_span_range_X]
    infer_instance
  have res : Function.Surjective ((residue (Series k)).comp (algebraMap k (Series k))) := by
    intro b
    obtain ⟨f,rfl⟩ := residue_surjective b
    refine ⟨constantCoeff f,Ideal.Quotient.eq.mpr ?_⟩
    change ¬ IsUnit (C (constantCoeff f)-f)
    rw [isUnit_iff_constantCoeff,map_sub,constantCoeff_C,sub_self]
    exact not_isUnit_zero
  have dim : ringKrullDim (Series k) = (3 : ℕ) := le_antisymm
    ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans (Nat.cast_le.mpr (spanFinrank_maximalIdeal_mvPowerSeries_le k 3)))
    (natCast_le_ringKrullDim_mvPowerSeries k 3)
  obtain ⟨e,coeff,v⟩ := complete_local_parameter_equiv k (Series k) p gen res dim
  exact ⟨e,coeff,v⟩

private theorem variables_equiv (p : Fin 3 → Series k)
    (gen : Ideal.span (Set.range p) = maximalIdeal (Series k)) :
    ∃ e : Series k ≃+* Series k, ∀ i, e (X i) = p i := by
  obtain ⟨e,_,v⟩ := variables_equiv_over p gen
  exact ⟨e,v⟩

private theorem perturbed_generators {U V : Series k} (u : U ∈ m^2) (v : V ∈ m^2)
    (w : (Series k)ˣ) :
    Ideal.span (Set.range (![X 0,X 1+U,(w : Series k)*(X 2+V)] : Fin 3 → Series k)) = m := by
  let p : Fin 3 → Series k := ![X 0,X 1+U,(w : Series k)*(X 2+V)]
  let N := Ideal.span (Set.range p)
  change N = m
  have u' := (Ideal.pow_le_self (by decide : 2 ≠ 0)) u
  have v' := (Ideal.pow_le_self (by decide : 2 ≠ 0)) v
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact variable_mem k 0
    · exact (m (k := k)).add_mem (variable_mem k 1) u'
    · exact Ideal.mul_mem_left _ _ ((m (k := k)).add_mem (variable_mem k 2) v')
  · apply Submodule.le_of_le_smul_of_le_jacobson_bot (m (k := k)).fg_of_isNoetherianRing
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    rw [Ideal.smul_eq_mul,← pow_two]
    have mem (i : Fin 3) : p i ∈ N := Ideal.subset_span ⟨i,rfl⟩
    have X0 : (X 0 : Series k) ∈ N := mem 0
    have X1 : X 1+U ∈ N := mem 1
    have X2 : X 2+V ∈ N := by
      have q := N.mul_mem_left (↑w⁻¹ : Series k) (mem 2)
      change (↑w⁻¹ : Series k)*((w : Series k)*(X 2+V)) ∈ N at q
      simpa [← mul_assoc] using q
    conv_lhs => rw [show (m (k := k)) = Ideal.span (Set.range X) from maximalIdeal_eq_span_range_X _ _]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.mem_sup_left X0
    · change X 1 ∈ N ⊔ m^2
      have h : X 1+U+(-U) ∈ N ⊔ m^2 := Submodule.add_mem_sup X1 ((m (k := k)^2).neg_mem u)
      rwa [add_neg_cancel_right] at h
    · change X 2 ∈ N ⊔ m^2
      have h : X 2+V+(-V) ∈ N ⊔ m^2 := Submodule.add_mem_sup X2 ((m (k := k)^2).neg_mem v)
      rwa [add_neg_cancel_right] at h

private theorem parameter_nonzero {F U : Series k} (hf : F ∈ m^2) (u : U ∈ m^2) (i : Fin 3) :
    surfaceProjection k F (X i+U) ≠ 0 := by
  intro zero
  have mem : X i+U ∈ Ideal.span {F} := Ideal.Quotient.eq_zero_iff_mem.mp zero
  have sq := (Ideal.span_singleton_le_iff_mem _).mpr hf mem
  have x : (X i : Series k) ∈ m^2 := by simpa using (m (k := k)^2).sub_mem sq u
  have vanish := mem_power.mp x (Finsupp.single i 1) (by simp [Finsupp.degree_single])
  simp at vanish

/-- An irreducible completed surface with split transverse quadratic tangent
is formally a split type A point. The higher coefficients are arbitrary. -/
theorem split_node_normal_form (F : Series k) [IsDomain (Surface k F)]
    (jet : F-X 1*X 2 ∈ maximalIdeal (Series k)^3) :
    ∃ n : ℕ, Nonempty (Surface k F ≃+* Surface k (splitAEquation k (n+3))) := by
  obtain ⟨U,V,H,u,v,ht,axis,eq⟩ := split_node_parameters F jet
  have f2 : F ∈ m^2 := by
    have yz : (X 1 * X 2 : Series k) ∈ m^2 := pow_two (m (k := k)) ▸ Ideal.mul_mem_mul (variable_mem k 1) (variable_mem k 2)
    simpa using (m (k := k)^2).add_mem (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) jet) yz
  have hn : H ≠ 0 := by
    intro zero
    have factor : (X 1+U)*(X 2+V) = F := by simpa [zero] using eq.symm
    have van : surfaceProjection k F (X 1+U)*surfaceProjection k F (X 2+V) = 0 := by
      rw [← map_mul,factor]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    exact (mul_ne_zero (parameter_nonzero f2 u 1) (parameter_nonzero f2 v 2)) van
  obtain ⟨n,_,⟨w,rfl⟩,hH⟩ := axis_factor hn ht axis
  let b := -w⁻¹
  let p : Fin 3 → Series k := ![X 0,X 1+U,(b : Series k)*(X 2+V)]
  obtain ⟨e,vars⟩ := variables_equiv p (perturbed_generators u v b)
  have he : e (splitAEquation k (n+3)) = (b : Series k)*F := by
    rw [splitAEquation,map_sub,map_mul,map_pow,vars,vars,vars,eq,hH]
    change (X 1+U)*((b : Series k)*(X 2+V)) - (X 0)^(n+3) =
      (b : Series k)*((X 1+U)*(X 2+V)+(X 0)^(n+3)*(w : Series k))
    have bw : (b : Series k)*(w : Series k) = -1 := by simp [b]
    linear_combination -(X 0 : Series k)^(n+3)*bw
  refine ⟨n,⟨(Ideal.quotientEquiv _ _ e ?_).symm⟩⟩
  rw [Ideal.map_span,Set.image_singleton]
  change Ideal.span {F} = Ideal.span {e (splitAEquation k (n+3))}
  rw [he,Ideal.span_singleton_mul_left_unit b.isUnit]


/-- Two distinct tangent planes defined over the residue field may be
specified in any regular system of ambient parameters. -/
theorem split_tangent_normal_form (F : Series k) [IsDomain (Surface k F)]
    (p : Fin 3 → Series k) (gen : Ideal.span (Set.range p) = maximalIdeal (Series k))
    (jet : F-p 1*p 2 ∈ maximalIdeal (Series k)^3) :
    ∃ n : ℕ, Nonempty (Surface k F ≃+* Surface k (splitAEquation k (n+3))) := by
  obtain ⟨e,vars⟩ := variables_equiv p gen
  let G := e.symm F
  have eg : e G = F := e.apply_symm_apply _
  let M : Surface k G ≃+* Surface k F := Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span,Set.image_singleton]; exact congrArg (fun z => Ideal.span {z}) eg.symm)
  let : IsDomain (Surface k G) := M.injective.isDomain M.toRingHom
  have cube : (maximalIdeal (Series k)^3).map e.symm.toRingHom = maximalIdeal (Series k)^3 := by
    rw [Ideal.map_pow,map_maximalIdeal_of_surjective _ e.symm.surjective]
  have lead := Ideal.mem_map_of_mem e.symm.toRingHom jet
  rw [cube] at lead
  have y (i : Fin 3) : e.symm (p i) = X i := by rw [← vars,e.symm_apply_apply]
  change e.symm (F-p 1*p 2) ∈ _ at lead
  rw [map_sub,map_mul,y,y] at lead
  obtain ⟨n,⟨E⟩⟩ := split_node_normal_form G lead
  exact ⟨n,⟨M.symm.trans E⟩⟩

namespace BinaryQuadratic
variable (q : BinaryQuadratic k)

private def solveLinear (r s : Series k) : Series k × Series k :=
  (C q.disc⁻¹*(C q.b*s-2*C q.c*r), C q.disc⁻¹*(C q.b*r-2*C q.a*s))

private theorem solve_mem {I : Ideal (Series k)} {r s : Series k} (hr : r ∈ I) (hs : s ∈ I) :
    (q.solveLinear r s).1 ∈ I ∧ (q.solveLinear r s).2 ∈ I :=
  ⟨I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ hs) (I.mul_mem_left _ hr)),
   I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ hr) (I.mul_mem_left _ hs))⟩

private theorem solve_polar (nd : q.disc ≠ 0) (r s : Series k) :
    let p := q.solveLinear r s
    (2*C q.a*p.1+C q.b*p.2 = r) ∧ (C q.b*p.1+2*C q.c*p.2 = s) := by
  have inv : C (σ := Fin 3) q.disc⁻¹ * (C q.b^2-4*C q.a*C q.c) = 1 := by
    have id := congrArg (C : k →+* Series k) (inv_mul_cancel₀ nd)
    simpa [disc,map_ofNat] using id
  dsimp [solveLinear]
  exact ⟨by linear_combination r*inv,by linear_combination s*inv⟩

private def adjust (E : Series k) (p : Series k × Series k) :=
  let D := E-q.eval p.1 p.2
  q.solveLinear (peelY D) (peelZ D)

private theorem pair_mul {n : ℕ} {a b c d : Series k} (ha : a-c ∈ m^n) (hb : b-d ∈ m^n)
    (bsmall : b ∈ m^2) (csmall : c ∈ m^2) : a*b-c*d ∈ m^(n+2) := by
  rw [show a*b-c*d = (a-c)*b+(b-d)*c by ring,pow_add]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul ha bsmall) (Ideal.mul_mem_mul hb csmall)

private theorem eval_close (n : ℕ) {p r : Series k × Series k} (hp : small p) (hr : small r) (h : close n p r) :
    q.eval p.1 p.2-q.eval r.1 r.2 ∈ m^(n+2) := by
  let I := m (k := k)^(n+2)
  have a := I.mul_mem_left (C q.a) (pair_mul h.1 h.1 hp.1 hr.1)
  have b := I.mul_mem_left (C q.b) (pair_mul h.1 h.2 hp.2 hr.1)
  have c := I.mul_mem_left (C q.c) (pair_mul h.2 h.2 hp.2 hr.2)
  change C q.a*p.1^2+C q.b*p.1*p.2+C q.c*p.2^2-(C q.a*r.1^2+C q.b*r.1*r.2+C q.c*r.2^2) ∈ I
  convert I.add_mem (I.add_mem a b) c using 1
  ring

private theorem adjust_small {E : Series k} (hE : E ∈ m^3) (p : Series k × Series k) (hp : small p) :
    small (q.adjust E p) := by
  have h : close 2 p (0,0) := by simpa [close, small] using hp
  have d := q.eval_close 2 hp (by exact ⟨Ideal.zero_mem _,Ideal.zero_mem _⟩) h
  have prod : q.eval p.1 p.2 ∈ m^4 := by simpa [eval] using d
  have er := (m (k := k)^3).sub_mem hE (Ideal.pow_le_pow_right (by decide : 3 ≤ 4) prod)
  exact q.solve_mem (peel_mem 1 (fun _ => True) er) (peel_mem 2 (fun d => d 1 = 0) er)

private theorem adjust_close (E : Series k) (n : ℕ) {p r : Series k × Series k}
    (hp : small p) (hr : small r) (h : close n p r) : close (n+1) (q.adjust E p) (q.adjust E r) := by
  let J := m (k := k)^(n+2)
  let d := E-q.eval p.1 p.2
  let f := E-q.eval r.1 r.2
  have er : d-f ∈ J := by
    have neg := J.neg_mem (q.eval_close n hp hr h)
    convert neg using 1
    dsimp [d,f]
    ring
  have Y := peel_mem 1 (fun _ => True) er
  have Z := peel_mem 2 (fun i => i 1 = 0) er
  rw [peel_sub] at Y Z
  obtain ⟨one,two⟩ := q.solve_mem Y Z
  change (q.solveLinear (peelY d) (peelZ d)).1-_ ∈ _ ∧ (q.solveLinear (peelY d) (peelZ d)).2-_ ∈ _
  constructor
  · convert one using 1
    dsimp [adjust,solveLinear,d,f,peelY,peelZ]
    ring
  · convert two using 1
    dsimp [adjust,solveLinear,d,f,peelY,peelZ]
    ring

/-- Formal completion of the square in the two transverse directions works
for any binary form of nonzero discriminant, including in characteristic two. -/
theorem split_parameters (nd : q.disc ≠ 0) (F : Series k) (jet : F-q.eval (X 1) (X 2) ∈ maximalIdeal (Series k)^3) :
    ∃ U V H : Series k, U ∈ maximalIdeal (Series k)^2 ∧ V ∈ maximalIdeal (Series k)^2 ∧ H ∈ maximalIdeal (Series k)^3 ∧
      (∀ d : Fin 3 →₀ ℕ, (d 1 ≠ 0 ∨ d 2 ≠ 0) → coeff d H = 0) ∧
      F = q.eval (X 1+U) (X 2+V)+H := by
  let E := F-q.eval (X 1) (X 2)
  obtain ⟨⟨U,V⟩,sm,fix⟩ := fixed_point_in_square (q.adjust E) (q.adjust_small jet) (q.adjust_close E)
  let r := E-q.eval U V
  have pol := q.solve_polar nd (peelY r) (peelZ r)
  change q.solveLinear (peelY r) (peelZ r) = (U,V) at fix
  dsimp only at pol
  rw [fix] at pol
  have dec := decompose_series r
  rw [← pol.1,← pol.2] at dec
  have hzero : close 2 (U,V) (0,0) := by simpa [close,small] using sm
  have hh := q.eval_close 2 sm (by exact ⟨Ideal.zero_mem _,Ideal.zero_mem _⟩) hzero
  have prod : q.eval U V ∈ m^4 := by simpa [eval] using hh
  have hr := (m (k := k)^3).sub_mem jet (Ideal.pow_le_pow_right (by decide : 3 ≤ 4) prod)
  refine ⟨U,V,axisPart r,sm.1,sm.2,mem_power.mpr ?_,?_,?_⟩
  · intro d hd
    change (if _ then coeff d (E-q.eval U V) else 0) = 0
    split_ifs
    · exact mem_power.mp hr d hd
    · rfl
  · intro d hd
    change (if d 1 = 0 ∧ d 2 = 0 then coeff d r else 0) = 0
    exact if_neg (by tauto)
  · change F = C q.a*(X 1+U)^2+C q.b*(X 1+U)*(X 2+V)+C q.c*(X 2+V)^2+axisPart r
    change F-(C q.a*X 1^2+C q.b*X 1*X 2+C q.c*X 2^2)-(C q.a*U^2+C q.b*U*V+C q.c*V^2) = _ at dec
    linear_combination dec

private theorem quotient_independent {F U V : Series k} (f2 : F ∈ m^2) (u : U ∈ m^2) (v : V ∈ m^2) :
    ¬ surfaceProjection k F (X 2+V) ∣ surfaceProjection k F (X 1+U) := by
  rintro ⟨a,ha⟩
  let π := surfaceProjection k F
  obtain ⟨r,rfl⟩ := (show Function.Surjective π from Ideal.Quotient.mk_surjective) a
  have zero : π ((X 1+U)-(X 2+V)*r) = 0 := by
    rw [map_sub,map_mul,sub_eq_zero]
    exact ha
  have ideal := Ideal.Quotient.eq_zero_iff_mem.mp zero
  have bad := (Ideal.span_singleton_le_iff_mem _).mpr f2 ideal
  let I := m (k := k)^2
  have x : X 1-X 2*r ∈ I := by
    convert I.add_mem (I.sub_mem bad u) (I.mul_mem_right r v) using 1
    ring
  have low := mem_power.mp x (Finsupp.single (1 : Fin 3) 1) (by simp [Finsupp.degree_single])
  rw [map_sub,X_def 2,coeff_monomial_mul,if_neg] at low
  · simp at low
  · simp [Finsupp.single_le_iff]

/-- Every normal completed surface with nondegenerate binary tangent has
a finite point-blowup depth. The quadratic factors need not be defined
over the original residue field. -/
theorem finite_depth_of_binary_tangent [PerfectField k] (nd : q.disc ≠ 0) (F : Series k)
    [IsDomain (Surface k F)] [IsIntegrallyClosed (Surface k F)]
    (jet : F-q.eval (X 1) (X 2) ∈ maximalIdeal (Series k)^3) :
    ∃ n : ℕ, RegularFormalFibers n k F := by
  obtain ⟨U,V,H,u,v,ht,axis,eq⟩ := q.split_parameters nd F jet
  let I := m (k := k)^2
  have mem (i j : Fin 3) : (X i*X j : Series k) ∈ I := by
    dsimp [I]
    rw [pow_two]
    exact Ideal.mul_mem_mul (variable_mem k i) (variable_mem k j)
  have quad : q.eval (X 1) (X 2) ∈ I := by
    unfold eval
    simp only [pow_two,mul_assoc]
    exact I.add_mem (I.add_mem (I.mul_mem_left _ (mem 1 1)) (I.mul_mem_left _ (mem 1 2))) (I.mul_mem_left _ (mem 2 2))
  have f2 : F ∈ I := by
    simpa using I.add_mem (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) jet) quad
  have hn : H ≠ 0 := by
    intro van
    let π := surfaceProjection k F
    have zero : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have qb : q.eval (π (X 1+U)) (π (X 2+V)) = 0 := by
      have h := congrArg π eq
      rw [zero,van,add_zero] at h
      simpa [eval,π,surfaceProjection,← IsScalarTower.algebraMap_apply] using h.symm
    exact quotient_independent f2 u v (q.dvd_of_zero nd (parameter_nonzero f2 v 2) qb)
  obtain ⟨n,W,unit,factor⟩ := axis_factor hn ht axis
  let p : Fin 3 → Series k := ![X 0,X 1+U,X 2+V]
  have span : Ideal.span (Set.range p) = m := by simpa [p] using perturbed_generators u v 1
  obtain ⟨e,coeff,vars⟩ := variables_equiv_over p span
  let G := q.equation (n+3) (e.symm W)
  have he : e G = F := by
    change e (C q.a*X 1^2+C q.b*X 1*X 2+C q.c*X 2^2+X 0^(n+3)*e.symm W) = F
    simp only [map_add,map_mul,map_pow,coeff,vars,e.apply_symm_apply]
    rw [eq,factor]
    rfl
  let A : Surface k G ≃+* Surface k F := Ideal.quotientEquiv _ _ e
    (by rw [Ideal.map_span,Set.image_singleton]; exact congrArg (fun z => Ideal.span {z}) he.symm)
  let : IsDomain (Surface k G) := A.injective.isDomain A.toRingHom
  let : IsLocalRing (Surface k F) := IsLocalRing.of_surjective' _ (show Function.Surjective (surfaceProjection k F) from Ideal.Quotient.mk_surjective)
  let : IsLocalRing (Surface k G) := IsLocalRing.of_surjective' _ (show Function.Surjective (surfaceProjection k G) from Ideal.Quotient.mk_surjective)
  exact ⟨(n+1)/2,regular_formal_fibers_of_equiv F G A.symm (surface_center_of_equiv F G A.symm) _
    (q.regular_fibers_equation nd (n+1) _ (unit.map e.symm))⟩


end BinaryQuadratic

end Resolution.Lipman.FormalPointChart
