import research.Resolution.LocalizedAffinePairs

/-! Splitting an additive Čech cocycle on a finite distinguished cover of
an arbitrary affine scheme. A second clearing of denominators handles zero
divisors on intersections. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}} {U : X.Opens}

private theorem res_res {W V D : X.Opens} (j : V ≤ D) (i : W ≤ V) (x : Γ(X,D)) :
    sectionRes i (sectionRes j x) = sectionRes (i.trans j) x :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE j).op (homOfLE i).op) x).symm

private theorem clear_section {V : X.Opens} (vU : V ≤ U) (aff : IsAffineOpen V) (f : Γ(X,U))
    (t : Γ(X,V ⊓ X.basicOpen f)) :
    ∃ (e : ℕ) (s : Γ(X,V)), sectionRes (inf_le_left : V ⊓ X.basicOpen f ≤ V) s =
      sectionRes (inf_le_left.trans vU) f ^ e * t := by
  let W := V ⊓ X.basicOpen f
  let i : W ≤ V := inf_le_left
  let g := sectionRes vU f
  let : Algebra Γ(X,V) Γ(X,W) := (sectionRes i).toAlgebra
  have loc : IsLocalization.Away g Γ(X,W) := aff.isLocalization_of_eq_basicOpen g (homOfLE i)
    (X.basicOpen_res f (homOfLE vU).op).symm
  obtain ⟨e,s,hs⟩ := IsLocalization.Away.surj g t
  change t * sectionRes i (sectionRes vU f)^e = sectionRes i s at hs
  rw [res_res,mul_comm] at hs
  exact ⟨e,s,hs.symm⟩

private theorem clear_equality {V : X.Opens} (vU : V ≤ U) (aff : IsAffineOpen V) (f : Γ(X,U))
    {s t : Γ(X,V)} (h : sectionRes (inf_le_left : V ⊓ X.basicOpen f ≤ V) s = sectionRes inf_le_left t) :
    ∃ e : ℕ, (sectionRes vU f)^e * s = (sectionRes vU f)^e * t := by
  let W := V ⊓ X.basicOpen f
  let i : W ≤ V := inf_le_left
  let g := sectionRes vU f
  let : Algebra Γ(X,V) Γ(X,W) := (sectionRes i).toAlgebra
  have loc : IsLocalization.Away g Γ(X,W) := aff.isLocalization_of_eq_basicOpen g (homOfLE i)
    (X.basicOpen_res f (homOfLE vU).op).symm
  exact IsLocalization.Away.exists_of_eq (S := Γ(X,W)) g h

/-- On a finite distinguished cover of an affine open, every additive
Čech 1-cocycle consists of differences of regular functions on the charts. -/
theorem split_affine_cech {ι : Type u} [Fintype ι] (f : ι → Γ(X,U)) (aff : IsAffineOpen U)
    (span : Ideal.span (Set.range f) = ⊤)
    (c : ∀ i j, Γ(X,X.basicOpen (f i) ⊓ X.basicOpen (f j)))
    (cycle : ∀ i j k (W : X.Opens) (wi : W ≤ X.basicOpen (f i)) (wj : W ≤ X.basicOpen (f j))
      (wk : W ≤ X.basicOpen (f k)), sectionRes (le_inf wi wj) (c i j) + sectionRes (le_inf wj wk) (c j k) =
        sectionRes (le_inf wi wk) (c i k)) :
    ∃ t : ∀ i, Γ(X,X.basicOpen (f i)), ∀ i j,
      sectionRes inf_le_left (t i) - sectionRes inf_le_right (t j) = c i j := by
  classical
  let V (i : ι) := X.basicOpen (f i)
  have vU (i : ι) : V i ≤ U := X.basicOpen_le _
  let W (i j : ι) := V i ⊓ V j
  have left (i j : ι) : W i j ≤ V i := inf_le_left
  have right (i j : ι) : W i j ≤ V j := inf_le_right
  have wU (i j : ι) : W i j ≤ U := (left i j).trans (vU i)
  let J : Ideal Γ(X,U) := {
    carrier := {r | ∃ t : ∀ i, Γ(X,V i), ∀ i j, sectionRes (left i j) (t i) - sectionRes (right i j) (t j) =
      sectionRes (wU i j) r * c i j}
    zero_mem' := ⟨fun _ => 0,fun _ _ => by simp⟩
    add_mem' := by
      rintro r s ⟨t,ht⟩ ⟨u,hu⟩
      exact ⟨fun i => t i + u i,fun i j => by
        rw [map_add,map_add,map_add,add_mul,← ht,← hu]; abel⟩
    smul_mem' := by
      rintro b r ⟨t,ht⟩
      refine ⟨fun i => sectionRes (vU i) b * t i,fun i j => ?_⟩
      change _ = sectionRes _ (b*r) * _
      rw [map_mul,map_mul,res_res,res_res,map_mul,mul_assoc,← ht,mul_sub] }
  have power (k : ι) : ∃ n : ℕ, (f k)^n ∈ J := by
    choose den y hy using fun i => clear_section (vU i) (aff.basicOpen (f i)) (f k) (c i k)
    let N := Finset.univ.sup den
    have le (i : ι) : den i ≤ N := Finset.le_sup (Finset.mem_univ i)
    let t (i : ι) := (sectionRes (vU i) (f k))^(N-den i) * y i
    have eq (i : ι) : sectionRes (left i k) (t i) = (sectionRes (wU i k) (f k))^N * c i k := by
      change sectionRes _ (_ * _) = _
      rw [map_mul,map_pow,res_res,hy,← mul_assoc,← pow_add,Nat.sub_add_cancel (le i)]
    have lift (i j : ι) : ∃ n : ℕ,
        (sectionRes (wU i j) (f k))^n *
          (sectionRes (left i j) (t i) - sectionRes (right i j) (t j)) =
        (sectionRes (wU i j) (f k))^n * ((sectionRes (wU i j) (f k))^N * c i j) := by
      have wa : IsAffineOpen (W i j) := by
        change IsAffineOpen (X.basicOpen (f i) ⊓ X.basicOpen (f j))
        rw [← X.basicOpen_mul]; exact aff.basicOpen _
      apply clear_equality (wU i j) wa (f k)
      let T := W i j ⊓ V k
      let ti : T ≤ V i := inf_le_left.trans (left i j)
      let tj : T ≤ V j := inf_le_left.trans (right i j)
      let tk : T ≤ V k := inf_le_right
      have E (l : ι) (tl : T ≤ V l) : sectionRes tl (t l) =
          (sectionRes (tl.trans (vU l)) (f k))^N * sectionRes (le_inf tl tk) (c l k) := by
        have h := congrArg (sectionRes (le_inf tl tk)) (eq l)
        simpa only [map_mul,map_pow,res_res] using h
      rw [map_sub,res_res,res_res,E i ti,E j tj,← mul_sub]
      conv_rhs => rw [map_mul,map_pow,res_res]
      exact congrArg (fun z => (sectionRes (ti.trans (vU i)) (f k))^N * z)
        (sub_eq_iff_eq_add.mpr (cycle i j k T ti tj tk).symm)
    choose exp hexp using lift
    let P := Finset.univ.sup fun z : ι × ι => exp z.1 z.2
    have large (i j : ι) : exp i j ≤ P :=
      Finset.le_sup (f := fun z : ι × ι => exp z.1 z.2) (Finset.mem_univ (i,j))
    refine ⟨P+N,fun i => (sectionRes (vU i) (f k))^P * t i,fun i j => ?_⟩
    simp only [map_mul,map_pow,res_res,← mul_sub]
    have h := congrArg (fun z => (sectionRes (wU i j) (f k))^(P-exp i j) * z) (hexp i j)
    simpa only [← mul_assoc,← pow_add,← Nat.add_assoc,Nat.sub_add_cancel (large i j)] using h
  have top : J.radical = ⊤ := top_unique (span ▸ Ideal.span_le.mpr (Set.range_subset_iff.mpr power))
  obtain ⟨t,ht⟩ := (show (1 : Γ(X,U)) ∈ J from (Ideal.radical_eq_top.mp top) ▸ Submodule.mem_top)
  exact ⟨t,fun i j => by simpa only [map_one,one_mul] using ht i j⟩

end Resolution.Lipman
