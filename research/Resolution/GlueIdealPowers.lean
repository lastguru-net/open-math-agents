import research.Resolution.ExceptionalIdealRelations
import research.Resolution.RationalSurfaceOverlap

/-! Descent of powers of an invertible ideal across the two affine opens on
a local surface. This is the multiplication step in Stacks 54.9.3. -/

noncomputable section
namespace Resolution.Lipman
open BigOperators
universe u v
variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {ι : Type*} [Fintype ι]

private theorem expand_ideal_power (x : ι → B) (J : Ideal B) (gen : Ideal.span (Set.range x) = J)
    (n : ℕ) {t : B} (ht : t ∈ J^(n+1)) :
    ∃ d : ι → B, (∀ i, d i ∈ J^n) ∧ ∑ i, x i * d i = t := by
  rw [pow_succ] at ht
  refine Submodule.mul_induction_on (C := fun t => ∃ d : ι → B, (∀ i, d i ∈ J^n) ∧ ∑ i, x i * d i = t) ht ?_ ?_
  · intro a ha b hb
    obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp (show b ∈ Ideal.span (Set.range x) from gen.symm ▸ hb)
    refine ⟨fun i => a * v i,fun i => (J^n).mul_mem_right _ ha,?_⟩
    rw [← hv,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · rintro a b ⟨s,hs,eqs⟩ ⟨t,ht,eqt⟩
    refine ⟨s+t,fun i => (J^n).add_mem (hs i) (ht i),?_⟩
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,eqs,eqt]

private theorem alternating_sum_zero (x : ι → B) (z : ι → ι → B) :
    ∑ i, x i * (∑ j, (z i j - z j i) * x j) = 0 := by
  simp_rw [Finset.mul_sum,sub_mul,mul_sub,Finset.sum_sub_distrib,sub_eq_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- A smaller ideal generating the same extended ideal on both open sets
already supplies every factor after the first in the descended products. -/
theorem glue_reduction_ideal_powers (u : A →+* B) (v : A →+* C) (b : B →+* D) (c : C →+* D)
    (comm : b.comp u = c.comp v) (split : ∀ t : D, ∃ y z, b y - c z = t)
    (I J : Ideal A) (le : J ≤ I) (x : ι → A) (gen : Ideal.span (Set.range x) = J)
    (mapU : J.map u = I.map u) (mapV : J.map v = I.map v)
    [Module.Projective D (I.map (b.comp u))]
    (base : ∀ y ∈ I.map u, ∀ z ∈ I.map v, b y = c z → ∃ t ∈ I, u t = y ∧ v t = z)
    (n : ℕ) {y : B} {z : C} (hy : y ∈ (I.map u)^(n+1)) (hz : z ∈ (I.map v)^(n+1))
    (yz : b y = c z) : ∃ t ∈ J^n * I, u t = y ∧ v t = z := by
  classical
  let genMap {S : Type u} [CommRing S] (f : A →+* S) (eq : J.map f = I.map f) : Ideal.span (Set.range (fun i => f (x i))) = I.map f := by
    rw [← eq,← gen,Ideal.map_span,← Set.range_comp]; rfl
  have xJ (i : ι) : x i ∈ J := by rw [← gen]; exact Ideal.subset_span (Set.mem_range_self i)
  have xI (i : ι) : x i ∈ I := le (xJ i)
  induction n generalizing y z with
  | zero => simpa using base y (by simpa using hy) z (by simpa using hz) yz
  | succ n ih =>
    obtain ⟨a,ha,ea⟩ := expand_ideal_power _ _ (genMap u mapU) (n+1) hy
    obtain ⟨g,hg,eg⟩ := expand_ideal_power _ _ (genMap v mapV) (n+1) hz
    let J := I.map (b.comp u)
    let ξ (i : ι) : J := ⟨(b.comp u) (x i),Ideal.mem_map_of_mem _ (xI i)⟩
    let d (i : ι) := b (a i) - c (g i)
    have baseEq (i : ι) : b (u (x i)) = c (v (x i)) := DFunLike.congr_fun comm _
    have pwb (k : ℕ) : ((I.map u)^k).map b = J^k := by rw [Ideal.map_pow,Ideal.map_map]
    have pwc (k : ℕ) : ((I.map v)^k).map c = J^k := by rw [Ideal.map_pow,Ideal.map_map,← comm]
    have mem (i : ι) : d i ∈ J^(n+1) := (J^(n+1)).sub_mem
      (pwb _ ▸ Ideal.mem_map_of_mem b (ha i)) (pwc _ ▸ Ideal.mem_map_of_mem c (hg i))
    have rel : ∑ i, (ξ i : D) * d i = 0 := by
      change ∑ i, b (u (x i)) * (b (a i) - c (g i)) = 0
      simp_rw [mul_sub,Finset.sum_sub_distrib]
      apply sub_eq_zero.mpr
      calc
        _ = b y := by rw [← ea]; simp
        _ = c z := yz
        _ = _ := by rw [← eg]; simp [baseEq]
    obtain ⟨w,hw,eqw⟩ := relations_of_projective_ideal J ξ (genMap (b.comp u) (by rw [← Ideal.map_map,← Ideal.map_map,mapU])) n d mem rel
    have separate (i j : ι) : ∃ e ∈ (I.map u)^n, ∃ f ∈ (I.map v)^n, b e - c f = w i j := by
      simpa only [Ideal.map_pow] using split_extended_ideal u v b c comm split (I^n)
        (show w i j ∈ (I^n).map (b.comp u) by rw [Ideal.map_pow]; exact hw i j)
    choose e he f hf sep using separate
    let corr {S : Type u} [CommRing S] (m : A →+* S) (a : ι → ι → S) (i : ι) :=
      ∑ j, (a i j - a j i) * m (x j)
    have cmem {S : Type u} [CommRing S] (m : A →+* S) (a : ι → ι → S)
        (ha : ∀ i j, a i j ∈ (I.map m)^n) (i : ι) : corr m a i ∈ (I.map m)^(n+1) := by
      rw [pow_succ]
      exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_mul ((I.map m ^ n).sub_mem (ha i j) (ha j i))
        (Ideal.mem_map_of_mem m (xI j)))
    have eqcorr (i : ι) : b (a i - corr u e i) = c (g i - corr v f i) := by
      have E := eqw i
      change b (a i) - c (g i) = _ at E
      simp only [map_sub,corr,map_sum,map_mul]
      have id : (∑ j, (b (e i j) - b (e j i)) * b (u (x j))) -
          (∑ j, (c (f i j) - c (f j i)) * c (v (x j))) = ∑ j, (w i j - w j i) * (ξ j : D) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        change _ = (w i j - w j i) * b (u (x j))
        rw [← sep i j,← sep j i,← baseEq j]; ring
      linear_combination E - id
    choose t ht ut vt using fun i => ih (((I.map u)^(n+1)).sub_mem (ha i) (cmem u e he i))
      (((I.map v)^(n+1)).sub_mem (hg i) (cmem v f hf i)) (eqcorr i)
    refine ⟨∑ i, x i * t i,?_,?_,?_⟩
    · rw [pow_succ',mul_assoc]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (xJ i) (ht i)
    · simp only [map_sum,map_mul,ut,mul_sub,Finset.sum_sub_distrib,ea,corr,alternating_sum_zero,sub_zero]
    · simp only [map_sum,map_mul,vt,mul_sub,Finset.sum_sub_distrib,eg,corr,alternating_sum_zero,sub_zero]

/-- If compatible sections of the extended ideal descend, the same is true for
every positive power when its restriction to the overlap is projective. -/
theorem glue_positive_ideal_powers (u : A →+* B) (v : A →+* C) (b : B →+* D) (c : C →+* D)
    (comm : b.comp u = c.comp v) (split : ∀ t : D, ∃ y z, b y - c z = t)
    (I : Ideal A) (x : ι → A) (gen : Ideal.span (Set.range x) = I)
    [Module.Projective D (I.map (b.comp u))]
    (base : ∀ y ∈ I.map u, ∀ z ∈ I.map v, b y = c z → ∃ t ∈ I, u t = y ∧ v t = z)
    (n : ℕ) {y : B} {z : C} (hy : y ∈ (I.map u)^(n+1)) (hz : z ∈ (I.map v)^(n+1))
    (yz : b y = c z) : ∃ t ∈ I^(n+1), u t = y ∧ v t = z := by
  simpa only [← pow_succ] using glue_reduction_ideal_powers u v b c comm split I I le_rfl x gen rfl rfl base n hy hz yz

end Resolution.Lipman
