import research.Resolution.LipmanFiniteTransfer

/-! Splitting of additive Čech two-cocycles for the structure sheaf on
a finite distinguished affine cover of an integral scheme. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace

private theorem split_two_cocycle_of_cleared {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype ι] (f : ι → R) (cover : Ideal.span (Set.range f) = ⊤)
    (M : ι → ι → Submodule R V) (c : ι → ι → ι → V)
    (cycle : ∀ i j k l, c j k l - c i k l + c i j l = c i j k)
    (clear : ∀ i j k, ∃ n : ℕ, f k ^ n • c i j k ∈ M i j) :
    ∃ b : ∀ i j, M i j, ∀ i j k, (b j k : V) - b i k + b i j = c i j k := by
  classical
  choose den hd using clear
  let N := Finset.univ.sup fun p : ι × ι × ι => den p.1 p.2.1 p.2.2
  have large (i j k : ι) : den i j k ≤ N :=
    Finset.le_sup (f := fun p : ι × ι × ι => den p.1 p.2.1 p.2.2) (Finset.mem_univ (i,j,k))
  have reg (i j k : ι) : f k ^ N • c i j k ∈ M i j := by
    rw [← Nat.sub_add_cancel (large i j k),pow_add,mul_smul]
    exact (M i j).smul_mem _ (hd i j k)
  have span : Ideal.span (Set.range fun i => f i ^ N) = ⊤ := by
    simpa only [← Set.range_comp,Function.comp_def] using Ideal.span_pow_eq_top _ cover N
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp span)
  let b (i j : ι) : M i j := ⟨∑ k, a k • (f k ^ N • c i j k),
    Submodule.sum_mem _ (fun k _ => (M i j).smul_mem _ (reg i j k))⟩
  refine ⟨b,fun i j k => ?_⟩
  change (∑ l, a l • (f l ^ N • c j k l)) - (∑ l, a l • (f l ^ N • c i k l)) +
    (∑ l, a l • (f l ^ N • c i j l)) = _
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  calc
    _ = ∑ l, (a l * f l^N) • c i j k := by
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_smul,← smul_sub,← smul_sub,← smul_add,← smul_add,cycle]
    _ = _ := by rw [← Finset.sum_smul,ha,one_smul]

attribute [local instance] nonemptyOpenInf

/-- A rational two-cocycle regular on triple overlaps is the coboundary of
rational functions that are regular on the corresponding pairwise overlaps. -/
theorem split_affine_two_cocycle (X : Scheme) [IsIntegral X] {U : X.Opens} [Nonempty U] (aff : IsAffineOpen U)
    {ι : Type*} [Fintype ι] (f : ι → Γ(X,U)) (cover : Ideal.span (Set.range f) = ⊤)
    [∀ i, Nonempty (X.basicOpen (f i))] (c : ι → ι → ι → X.functionField)
    (cycle : ∀ i j k l, c j k l - c i k l + c i j l = c i j k)
    (reg : ∀ i j k, ∃ t : Γ(X,(X.basicOpen (f i) ⊓ X.basicOpen (f j)) ⊓ X.basicOpen (f k)),
      X.germToFunctionField _ t = c i j k) :
    ∃ b : ∀ i j, Γ(X,X.basicOpen (f i) ⊓ X.basicOpen (f j)), ∀ i j k,
      X.germToFunctionField _ (b j k) - X.germToFunctionField _ (b i k) +
        X.germToFunctionField _ (b i j) = c i j k := by
  let W (i j : ι) := X.basicOpen (f i) ⊓ X.basicOpen (f j)
  have sub (i j : ι) : W i j ≤ U := inf_le_left.trans (X.basicOpen_le (f i))
  have affine (i j : ι) : IsAffineOpen (W i j) := by
    change IsAffineOpen (X.basicOpen (f i) ⊓ X.basicOpen (f j))
    rw [← X.basicOpen_mul]
    exact aff.basicOpen _
  have inh (i j : ι) : Nonempty (W i j) := nonemptyOpenInf _ _
  obtain ⟨b,hb⟩ := split_two_cocycle_of_cleared f cover (fun i j => rationalSections X (sub i j)) c cycle
    fun i j k => clear_rational_overlap X (sub i j) (affine i j) (f k) _ (reg i j k)
  choose t ht using fun i j => (b i j).property
  exact ⟨t,fun i j k => by rw [ht,ht,ht]; exact hb i j k⟩

end Resolution.Lipman
