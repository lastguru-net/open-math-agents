import research.Resolution.LipmanSurfaceBound

/-! Finite separable transfer for the cohomology of surface modifications. -/

/- Additive Čech 1-cocycles on a finite distinguished affine cover can be
split by a partition of unity after clearing denominators. -/
noncomputable section LipmanAffineCocycle
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory
universe u

/-- The submodules model sections on the members of the cover, inside
a common rational module. The denominator for each overlap may differ. -/
theorem split_cocycle_of_cleared {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype ι] (f : ι → R) (cover : Ideal.span (Set.range f) = ⊤)
    (M : ι → Submodule R V) (c : ι → ι → V)
    (cycle : ∀ i j k, c i j + c j k = c i k)
    (clear : ∀ i j, ∃ n : ℕ, f j ^ n • c i j ∈ M i) :
    ∃ t : ∀ i, M i, ∀ i j, (t i : V) - t j = c i j := by
  classical
  choose den hden using clear
  let N := Finset.univ.sup fun p : ι × ι => den p.1 p.2
  have large (i j : ι) : den i j ≤ N := Finset.le_sup (f := fun p : ι × ι => den p.1 p.2) (Finset.mem_univ (i,j))
  have reg (i j : ι) : f j ^ N • c i j ∈ M i := by
    rw [← Nat.sub_add_cancel (large i j),pow_add,mul_smul]
    exact (M i).smul_mem _ (hden i j)
  have span : Ideal.span (Set.range fun i => f i ^ N) = ⊤ := by
    simpa only [← Set.range_comp,Function.comp_def] using Ideal.span_pow_eq_top _ cover N
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp span)
  let t (i : ι) : M i := ⟨∑ j, a j • (f j ^ N • c i j),
    Submodule.sum_mem _ (fun j _ => (M i).smul_mem _ (reg i j))⟩
  refine ⟨t,fun i j => ?_⟩
  change (∑ l, a l • (f l ^ N • c i l)) - (∑ l, a l • (f l ^ N • c j l)) = _
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ l, (a l * f l^N) • c i j := by
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_smul,← smul_sub,← smul_sub,← cycle i j l,add_sub_cancel_right]
    _ = _ := by rw [← Finset.sum_smul,ha,one_smul]

end Resolution.Lipman
end LipmanAffineCocycle

/- Regularity on distinguished opens and splitting of additive Čech
1-cocycles for the structure sheaf of an integral affine scheme. -/
noncomputable section LipmanAffineValues
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
universe u
attribute [local instance] nonemptyTop

variable (X : Scheme.{u}) [IsIntegral X]

private instance nonemptyInfOpen (U V : X.Opens) [Nonempty U] [Nonempty V] :
    Nonempty (U ⊓ V : X.Opens) :=
  ⟨⟨genericPoint X,((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›),
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)⟩⟩

/-- Sections on a nonempty subopen as a module of rational functions. -/
def rationalSections {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U) :
    Submodule Γ(X,U) X.functionField where
  carrier := Set.range (X.germToFunctionField V)
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,map_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨b,rfl⟩
    refine ⟨X.presheaf.map (homOfLE h).op a * b,?_⟩
    rw [map_mul,Algebra.smul_def]
    exact congrArg (· * X.germToFunctionField V b) (ConcreteCategory.congr_hom (X.presheaf.germ_res _ _ _) a)

theorem clear_rational_overlap {U V : X.Opens} [Nonempty U] [Nonempty V] (vU : V ≤ U) (hV : IsAffineOpen V)
    (f : Γ(X,U)) [Nonempty (V ⊓ X.basicOpen f : X.Opens)] (z : X.functionField)
    (reg : z ∈ rationalSections X (inf_le_left.trans vU : V ⊓ X.basicOpen f ≤ U)) :
    ∃ n : ℕ, f^n • z ∈ rationalSections X vU := by
  let W := V ⊓ X.basicOpen f
  let i : W ⟶ V := homOfLE inf_le_left
  let g := X.presheaf.map (homOfLE vU).op f
  letI : Algebra Γ(X,V) Γ(X,W) := (X.presheaf.map i.op).hom.toAlgebra
  have loc : IsLocalization.Away g Γ(X,W) :=
    hV.isLocalization_of_eq_basicOpen g i (X.basicOpen_res f (homOfLE vU).op).symm
  obtain ⟨s,hs⟩ := reg
  obtain ⟨n,t,ht⟩ := IsLocalization.Away.surj g s
  refine ⟨n,t,?_⟩
  have res (v : Γ(X,V)) : X.germToFunctionField W (algebraMap Γ(X,V) Γ(X,W) v) =
      X.germToFunctionField V v := ConcreteCategory.congr_hom (X.presheaf.germ_res i _ _) v
  have val : X.germToFunctionField V g = X.germToFunctionField U f :=
    ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE vU) _ _) f
  have eq := congrArg (X.germToFunctionField W) ht
  rw [map_mul,map_pow,res,res,hs,val] at eq
  rw [Algebra.smul_def,map_pow,mul_comm]
  exact eq.symm

theorem split_affine_cocycle {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {ι : Type*} [Fintype ι] (f : ι → Γ(X,U))
    (cover : Ideal.span (Set.range f) = ⊤) [inh : ∀ i, Nonempty (X.basicOpen (f i))]
    (c : ι → ι → X.functionField) (cycle : ∀ i j k, c i j + c j k = c i k)
    (reg : ∀ i j, ∃ t : Γ(X,X.basicOpen (f i) ⊓ X.basicOpen (f j)),
      X.germToFunctionField _ t = c i j) :
    ∃ s : ∀ i, Γ(X,X.basicOpen (f i)), ∀ i j,
      X.germToFunctionField _ (s i) - X.germToFunctionField _ (s j) = c i j := by
  obtain ⟨t,ht⟩ := split_cocycle_of_cleared f cover (fun i => rationalSections X (X.basicOpen_le (f i))) c cycle
    fun i j => clear_rational_overlap X (X.basicOpen_le _) (hU.basicOpen (f i)) (f j) _ (reg i j)
  choose s hs using fun i => (t i).property
  exact ⟨s,fun i j => by rw [hs,hs]; exact ht i j⟩

end Resolution.Lipman
end LipmanAffineValues

/- Local lifts along a sheaf epimorphism on a finite distinguished cover,
and the kernel description on every open set. -/
noncomputable section LipmanAffineLifts
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u

variable {A : Type u} [CommRing A] {X : Scheme.{u}}
abbrev moduleSheaf (X : Scheme.{u}) (A : Type u) [CommRing A] :=
  Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A)

local notation "Sh" => moduleSheaf X A

abbrev moduleRes (M : Sh) {U V : X.Opens} (inc : V ≤ U) := M.obj.map (homOfLE inc).op

theorem moduleRes_comp (M : Sh) {U V W : X.Opens} (i : V ≤ U) (j : W ≤ V) (x : M.obj.obj (op U)) :
    moduleRes M j (moduleRes M i x) = moduleRes M (j.trans i) x :=
  (ConcreteCategory.congr_hom (M.obj.map_comp (homOfLE i).op (homOfLE j).op) x).symm

theorem moduleRes_map {M N : Sh} (q : M ⟶ N) {U V : X.Opens} (i : V ≤ U) (x : M.obj.obj (op U)) :
    (q.hom.app (op V)) (moduleRes M i x) = moduleRes N i (q.hom.app (op U) x) :=
  ConcreteCategory.congr_hom (q.hom.naturality (homOfLE i).op) x

theorem affine_cover_lifting {M N : Sh} (q : M ⟶ N) [hq : Epi q] {U : X.Opens}
    (hU : IsAffineOpen U) (s : N.obj.obj (op U)) :
    ∃ (F : Finset Γ(X,U)), Ideal.span (F : Set Γ(X,U)) = ⊤ ∧ ∀ f ∈ F,
      Nonempty (X.basicOpen f) ∧ ∃ t : M.obj.obj (op (X.basicOpen f)),
        q.hom.app _ t = moduleRes N (X.basicOpen_le f) s := by
  classical
  let good : Set Γ(X,U) := {f | Nonempty (X.basicOpen f) ∧
    ∃ t : M.obj.obj (op (X.basicOpen f)), q.hom.app _ t = moduleRes N (X.basicOpen_le f) s}
  have qloc : TopCat.Presheaf.IsLocallySurjective (X := (TopCat.of X)) (C := ModuleCat.{u} A) q.hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi (X := (TopCat.of X)) (C := ModuleCat.{u} A) q).mpr hq
  have local' := (TopCat.Presheaf.isLocallySurjective_iff (X := (TopCat.of X)) (C := ModuleCat.{u} A) q.hom).mp qloc
  have span : Ideal.span good = ⊤ := by
    apply hU.self_le_iSup_basicOpen_iff.mp
    intro x hx
    obtain ⟨V,vU,⟨t,ht⟩,xV⟩ := local' U s x hx
    obtain ⟨f,hf,xf⟩ := hU.exists_basicOpen_le (⟨x,xV⟩ : V) hx
    have fg : f ∈ good := ⟨⟨⟨x,xf⟩⟩,moduleRes M hf t,
      (moduleRes_map q hf t).trans ((congrArg (moduleRes N hf) ht).trans (moduleRes_comp N vU hf s))⟩
    exact Opens.mem_iSup.mpr ⟨(⟨f,fg⟩ : good),xf⟩
  obtain ⟨F,hF,one⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).mp span)
  exact ⟨F,(Ideal.eq_top_iff_one _).mpr one,fun f hf => hF hf⟩

theorem kernel_on_opens {L M N : Sh} {i : L ⟶ M} {q : M ⟶ N} {z : (i ≫ q) = 0}
    (h : (ShortComplex.mk i q z).ShortExact) (U : X.Opens) :
    Function.Injective (i.hom.app (op U)) ∧ ∀ t : M.obj.obj (op U), q.hom.app _ t = 0 →
      ∃ s : L.obj.obj (op U), i.hom.app _ s = t := by
  let E := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A) ⋙
    (evaluation (X.Opens)ᵒᵖ (ModuleCat.{u} A)).obj (op U)
  obtain ⟨hex,mono⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp inferInstance _ h
  exact ⟨(ModuleCat.mono_iff_injective _).mp mono, ((ShortComplex.mk i q z).map E).moduleCat_exact_iff.mp hex⟩

end Resolution.Lipman
end LipmanAffineLifts

/- An extension of sheaves of modules with structure-sheaf kernel is exact
on sections over each affine open of an integral scheme. -/
noncomputable section LipmanAffineExact
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u

variable {A : Type u} [CommRing A] {X : Scheme.{u}} [IsIntegral X] (a : A →+* Γ(X,⊤))
  {M N : moduleSheaf X A} (i : structureModule X a ⟶ M) (q : M ⟶ N) {z : (i ≫ q) = 0}
  (h : (ShortComplex.mk i q z).ShortExact)

theorem nonemptyOpenInf (U V : X.Opens) [Nonempty U] [Nonempty V] : Nonempty (U ⊓ V : X.Opens) :=
  ⟨⟨genericPoint X,((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›),
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)⟩⟩

attribute [local instance] nonemptyOpenInf

private theorem value_res {V W : X.Opens} [Nonempty V] [Nonempty W] (j : W ≤ V) (x : Γ(X,V)) :
    X.germToFunctionField W (moduleRes (structureModule X a) j x) = X.germToFunctionField V x :=
  ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE j) _ _) x

include h in
theorem affine_sections_surjective {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (q.hom.app (op U)) := by
  classical
  intro s
  have : Epi q := h.epi_g
  obtain ⟨F,span,good⟩ := affine_cover_lifting q hU s
  let V (j : F) := X.basicOpen j.val
  have vU (j : F) : V j ≤ U := X.basicOpen_le j.val
  have cover : U ≤ ⨆ j : F, V j := hU.self_le_iSup_basicOpen_iff.mpr span
  have inh (j : F) : Nonempty (V j) := (good j j.property).1
  choose t ht using fun j : F => (good j j.property).2
  let O := structureModule X a
  let diff (j k : F) := moduleRes M (inf_le_left : V j ⊓ V k ≤ V j) (t j) -
    moduleRes M (inf_le_right : V j ⊓ V k ≤ V k) (t k)
  have dq (j k : F) : q.hom.app _ (diff j k) = 0 := by
    change (q.hom.app _).hom (_ - _) = 0
    rw [map_sub,moduleRes_map,moduleRes_map,ht,ht,moduleRes_comp,moduleRes_comp,sub_self]
  choose c hc using fun j k : F => (kernel_on_opens h (V j ⊓ V k)).2 (diff j k) (dq j k)
  let C (j k : F) := X.germToFunctionField (V j ⊓ V k) (c j k)
  have eqres (j k : F) {W : X.Opens} (wj : W ≤ V j) (wk : W ≤ V k) :
      i.hom.app (op W) (moduleRes O (le_inf wj wk) (c j k)) =
        moduleRes M wj (t j) - moduleRes M wk (t k) := by
    rw [moduleRes_map,hc]
    change (moduleRes M _).hom (_ - _) = _
    rw [map_sub,moduleRes_comp,moduleRes_comp]
  have cycle (j k l : F) : C j k + C k l = C j l := by
    let W := (V j ⊓ V k) ⊓ V l
    have jW : W ≤ V j := inf_le_left.trans inf_le_left
    have kW : W ≤ V k := inf_le_left.trans inf_le_right
    have lW : W ≤ V l := inf_le_right
    have eq : moduleRes O (le_inf jW kW) (c j k) + moduleRes O (le_inf kW lW) (c k l) =
        moduleRes O (le_inf jW lW) (c j l) := by
      apply (kernel_on_opens h W).1
      change (i.hom.app (op W)).hom (_ + _) = _
      rw [map_add,eqres j k jW kW,eqres k l kW lW,eqres j l jW lW,sub_add_sub_cancel]
    calc
      _ = X.germToFunctionField W (moduleRes O (le_inf jW kW) (c j k)) +
          X.germToFunctionField W (moduleRes O (le_inf kW lW) (c k l)) :=
        congrArg₂ (· + ·) (value_res a _ _).symm (value_res a _ _).symm
      _ = X.germToFunctionField W (moduleRes O (le_inf jW lW) (c j l)) :=
        (map_add (X.germToFunctionField W).hom _ _).symm.trans (congrArg (X.germToFunctionField W) eq)
      _ = _ := value_res a _ _
  by_cases u : Nonempty U
  · have span' : Ideal.span (Set.range fun j : F => j.val) = ⊤ := by rwa [show (Set.range fun j : F => j.val) = (F : Set Γ(X,U)) from Subtype.range_coe]
    obtain ⟨b,hb⟩ := split_affine_cocycle X hU (fun j : F => j.val) span' C cycle (fun j k => ⟨c j k,rfl⟩)
    let T (j : F) := t j - i.hom.app (op (V j)) (b j)
    have compat : TopCat.Presheaf.IsCompatible M.obj V T := by
      intro j k
      let W := V j ⊓ V k
      have l : W ≤ V j := inf_le_left
      have r : W ≤ V k := inf_le_right
      have cb : moduleRes O l (b j) - moduleRes O r (b k) = c j k := by
        apply X.germToFunctionField_injective W
        exact (map_sub (X.germToFunctionField W).hom _ _).trans
          ((congrArg₂ (· - ·) (value_res a l (b j)) (value_res a r (b k))).trans (hb j k))
      have L : moduleRes M l (i.hom.app _ (b j)) - moduleRes M r (i.hom.app _ (b k)) =
          moduleRes M l (t j) - moduleRes M r (t k) := calc
        _ = i.hom.app (op W) (moduleRes O l (b j)) - i.hom.app (op W) (moduleRes O r (b k)) :=
          congrArg₂ (· - ·) (moduleRes_map i l (b j)).symm (moduleRes_map i r (b k)).symm
        _ = i.hom.app (op W) (c j k) := (map_sub (i.hom.app (op W)).hom _ _).symm.trans (congrArg _ cb)
        _ = _ := hc j k
      change (moduleRes M l).hom (_ - _) = (moduleRes M r).hom (_ - _)
      rw [map_sub,map_sub]
      generalize moduleRes M l (i.hom.app _ (b j)) = a₁ at L ⊢
      generalize moduleRes M r (i.hom.app _ (b k)) = a₂ at L ⊢
      generalize moduleRes M l (t j) = x₁ at L ⊢
      generalize moduleRes M r (t k) = x₂ at L ⊢
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using (sub_eq_sub_iff_add_eq_add.mp L).symm)
    obtain ⟨t',H,_⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X) M V U (fun j => homOfLE (vU j)) cover T compat
    refine ⟨t',TopCat.Sheaf.eq_of_locally_eq' (X := TopCat.of X) N V U (fun j => homOfLE (vU j)) cover _ _ (fun j => ?_)⟩
    change moduleRes N (vU j) (q.hom.app _ t') = _
    rw [← moduleRes_map,show moduleRes M (vU j) t' = T j from H j]
    change (q.hom.app _).hom (_ - _) = _
    rw [map_sub,ht]
    have zero := congrArg (fun (t : O ⟶ N) => t.hom.app (op (V j)) (b j)) z
    change q.hom.app _ (i.hom.app _ (b j)) = 0 at zero
    rw [zero,sub_zero]
  · refine ⟨0,TopCat.Sheaf.eq_of_locally_eq' (X := TopCat.of X) N V U (fun j => homOfLE (vU j)) cover _ _ (fun j => ?_)⟩
    exact (u ((inh j).map fun x => (⟨x.val,vU j x.property⟩ : U))).elim

end Resolution.Lipman
end LipmanAffineExact

/- Vanishing of first structure-sheaf cohomology on integral affine schemes,
with any base coefficient ring acting through global functions. -/
noncomputable section LipmanAffineH1
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
universe u
attribute [local instance] HasExt.standard

theorem affine_H1_zero {A : Type u} [CommRing A] (X : Scheme.{u}) [IsIntegral X] [IsAffine X]
    (a : A →+* Γ(X,⊤)) (e : firstCohomology X A (structureModule X a)) : e = 0 := by
  let J := Opens.grothendieckTopology X
  let O := structureModule X a
  let i := Injective.ι O
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have h : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  obtain ⟨x,hx⟩ := Ext.covariant_sequence_exact₁ (unitSheaf J A) h e (Ext.eq_zero_of_injective _) (rfl : 0+1=1)
  let EQ := zeroExtSections.{u,u+1} J (isTerminalTop (α := X.Opens)) S.X₃
  let EI := zeroExtSections.{u,u+1} J (isTerminalTop (α := X.Opens)) S.X₂
  obtain ⟨v,hv⟩ := affine_sections_surjective a i (cokernel.π i) h (isAffineOpen_top X) (EQ x)
  let y := EI.symm v
  have lift : y.comp (Ext.mk₀ S.g) (add_zero 0) = x := EQ.injective <| by
    change zeroExtSections J _ S.X₃ _ = _
    rw [zeroExtSections_naturality,show zeroExtSections J _ S.X₂ y = v from EI.apply_symm_apply _]
    exact hv
  rw [← hx,← lift,Ext.comp_assoc _ _ _ (by decide : 0+0=0) (by decide : 0+1=1) rfl,h.comp_extClass,Ext.comp_zero]

end Resolution.Lipman
end LipmanAffineH1

/- First cohomology as the cokernel of global sections of an injective presentation. -/
noncomputable section LipmanCokernelH1
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
universe u
attribute [local instance] HasExt.standard

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}

def sectionsCokernelH1 {M I Q : moduleSheaf X A} {i : M ⟶ I} {q : I ⟶ Q} {z : (i ≫ q) = 0}
    (h : (ShortComplex.mk i q z).ShortExact) [Injective I] :
    (Q.obj.obj (op (⊤ : X.Opens)) ⧸ LinearMap.range (q.hom.app (op ⊤)).hom) ≃ₗ[A] firstCohomology X A M := by
  let J := Opens.grothendieckTopology X
  let P := unitSheaf J A
  let EQ := zeroExtSections.{u,u+1} J (isTerminalTop (α := X.Opens)) Q
  let v := (Ext.mk₀ q).postcompOfLinear A P (add_zero 0)
  let δ := h.extClass.postcompOfLinear A P (rfl : 0+1=1)
  have he : Function.Exact v δ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₃' _ h 0 1 rfl)
  have sur : Function.Surjective δ := fun y => Ext.covariant_sequence_exact₁ _ h y (Ext.eq_zero_of_injective _) rfl
  have ran : Submodule.map EQ.toLinearMap v.range = LinearMap.range (q.hom.app (op ⊤)).hom := by
    ext x
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨_,(zeroExtSections_naturality J isTerminalTop q t).symm⟩
    · rintro ⟨s,rfl⟩
      obtain ⟨t,rfl⟩ := (zeroExtSections.{u,u+1} J isTerminalTop I).surjective s
      exact ⟨v t,⟨t,rfl⟩,zeroExtSections_naturality J isTerminalTop q t⟩
  exact ((Submodule.Quotient.equiv _ _ EQ ran).symm.trans
    (Submodule.quotEquivOfEq _ _ he.linearMap_ker_eq.symm)).trans (δ.quotKerEquivOfSurjective sur)

end Resolution.Lipman
end LipmanCokernelH1

/- The finite (more generally affine) direct-image comparison for first
cohomology, obtained from the cokernel of an injective presentation. -/
noncomputable section LipmanAffineDirectImage
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
universe u
attribute [local instance] HasExt.standard

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}

private theorem push_injective_top {T S : TopCat.{u}} (p : S ⟶ T) :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} A) p).PreservesInjectiveObjects := by
  let F := TopCat.Sheaf.pullback (ModuleCat.{u} A) p
  have : PreservesFiniteLimits F :=
    Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
      (Opens.map p) (ModuleCat.{u} A) (Opens.grothendieckTopology T) (Opens.grothendieckTopology S)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} A) p)

variable (f : Y ⟶ X)
abbrev pushModules (A : Type u) [CommRing A] : moduleSheaf Y A ⥤ moduleSheaf X A :=
  TopCat.Sheaf.pushforward (ModuleCat.{u} A) f.base

theorem pushModules_preserves_injective : (pushModules f A).PreservesInjectiveObjects :=
  push_injective_top (A := A) f.base

private instance pushModulesAdditive : (pushModules f A).Additive where
  map_add := rfl

variable [IsIntegral Y] [IsAffineHom f] (a : A →+* Γ(Y,⊤))

theorem push_affine_presentation_exact {I Q : moduleSheaf Y A} {i : structureModule Y a ⟶ I} {q : I ⟶ Q}
    {z : (i ≫ q) = 0} (h : (ShortComplex.mk i q z).ShortExact) :
    let F := pushModules f A
    (ShortComplex.mk (F.map i) (F.map q) (show ((F.map i) ≫ (F.map q)) = 0 from
      (F.map_comp i q).symm.trans ((congrArg F.map z).trans (F.map_zero _ _)))).ShortExact := by
  let F := pushModules f A
  let S := (ShortComplex.mk i q z).map F
  change S.ShortExact
  apply shortExact_of_sections_on_basis (fun U : X.affineOpens => U.val)
    (by simpa only [Subtype.range_coe] using X.isBasis_affineOpens)
  intro U
  let V := f ⁻¹ᵁ U.val
  have hV : IsAffineOpen V := U.property.preimage f
  obtain ⟨inj,ker⟩ := kernel_on_opens h V
  have sur := affine_sections_surjective a i q h hV
  exact ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).mpr ker)
    ((ModuleCat.mono_iff_injective _).mpr inj) ((ModuleCat.epi_iff_surjective _).mpr sur)

def affine_H1_direct_image :
    firstCohomology X A ((pushModules f A).obj (structureModule Y a)) ≃ₗ[A]
      firstCohomology Y A (structureModule Y a) := by
  let O := structureModule Y a
  let i := Injective.ι O
  let q := cokernel.π i
  have h : (ShortComplex.mk i q (cokernel.condition i)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  have := pushModules_preserves_injective (A := A) f
  let h' := push_affine_presentation_exact f a h
  exact (sectionsCokernelH1 h').symm.trans (sectionsCokernelH1 h)

end Resolution.Lipman
end LipmanAffineDirectImage

/- Compatibility of the coefficient module of a direct image with the
direct image of the coefficient module. -/
noncomputable section LipmanPushCoefficients
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}} (f : Y ⟶ X) (a : A →+* Γ(X,⊤))

theorem push_structure_coefficients :
    coefficientSheaf (pushRing f) (pushCoeff f (globalCoefficient X a)) =
      (TopCat.Sheaf.pushforward (ModuleCat.{u} A) f.base).obj
        (structureModule Y (f.appTop.hom.comp a)) := by
  let c := globalCoefficient Y (f.appTop.hom.comp a)
  let c' : Coefficients A (pushRing f) := Functor.whiskerLeft (Opens.map f.base).op c
  have eq : pushCoeff f (globalCoefficient X a) = c' := by
    ext U t
    exact ConcreteCategory.congr_hom (f.c.naturality (homOfLE (show U.unop ≤ ⊤ from le_top)).op) (a t)
  rw [eq]
  rfl

theorem lengths_torsion_congr {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (e : M ≃ₗ[A] N) (r : A) :
    Module.length A (Submodule.torsionBy A M r) = Module.length A (Submodule.torsionBy A N r) := by
  let eq : (Submodule.torsionBy A M r).map e.toLinearMap = Submodule.torsionBy A N r := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,Submodule.mem_torsionBy_iff,
      Submodule.mem_torsionBy_iff,← e.map_smul,EmbeddingLike.map_eq_zero_iff]
  exact ((e.submoduleMap _).trans (LinearEquiv.ofEq _ _ eq)).length_eq

end Resolution.Lipman
end LipmanPushCoefficients

/- The finite separable trace inequality for the first cohomology groups
on the two schemes themselves. -/
noncomputable section LipmanSurfaceTransfer
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
universe u
attribute [local instance] HasExt.standard nonemptyTop

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsDominant f] [IsFinite f] [Algebra X.functionField Y.functionField]
  [FiniteDimensional X.functionField Y.functionField] [Algebra.IsSeparable X.functionField Y.functionField]
  (compatible : algebraMap X.functionField Y.functionField = (rationalPullback f).hom)
  (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
  [Algebra A X.functionField] [Algebra A Y.functionField] [IsScalarTower A X.functionField Y.functionField]
  (normalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
  (a : A →+* Γ(X,⊤)) (ha : ∀ t, algebraMap A X.functionField t = X.germToFunctionField ⊤ (a t))

include compatible normal normalY ha in
theorem finite_trace_source_H1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι X.functionField Y.functionField) (r : A)
    (hb : ∀ i, _root_.IsIntegral A (b i)) (ht : ∀ i, _root_.IsIntegral A (r • b.traceDual i)) :
    let M := firstCohomology Y A (structureModule Y (f.appTop.hom.comp a))
    let N := firstCohomology X A (structureModule X a)
    Module.length A M ≤ Module.length A (Submodule.torsionBy A M r) + Fintype.card ι • Module.length A N := by
  let c := globalCoefficient X a
  let P := unitSheaf (Opens.grothendieckTopology X) A
  have H := geometric_trace_bound.{u,u+1} f compatible normal b normalY a ha r hb ht P 1
  dsimp only at H
  rw [push_structure_coefficients f a] at H
  let E := affine_H1_direct_image f (f.appTop.hom.comp a)
  dsimp only
  rw [← E.length_eq,← lengths_torsion_congr E r]
  exact H

include compatible normal normalY ha in
theorem exists_finite_trace_source_H1 [IsDomain A] [IsFractionRing A X.functionField] :
    ∃ r : A, r ≠ 0 ∧
      let M := firstCohomology Y A (structureModule Y (f.appTop.hom.comp a))
      let N := firstCohomology X A (structureModule X a)
      Module.length A M ≤ Module.length A (Submodule.torsionBy A M r) +
        Module.finrank X.functionField Y.functionField • Module.length A N := by
  classical
  obtain ⟨ι,b,r,hr,hb,ht⟩ := exists_integral_trace_pair A X.functionField Y.functionField
  exact ⟨r,hr,by simpa only [Module.finrank_eq_card_basis b] using
    finite_trace_source_H1 f compatible normal normalY a ha b r hb ht⟩

end Resolution.Lipman
end LipmanSurfaceTransfer

/- The uniform surface torsion bound with coefficients restricted along
a finite local ring map. -/
noncomputable section LipmanScalarTorsion
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian IsLocalRing Opposite
universe u
attribute [local instance] HasExt.standard

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
  [IsLocalHom (algebraMap A B)] {Y : Scheme.{u}} [IsIntegral Y]

theorem restricted_scalar_torsion_length (b : B →+* Γ(Y,⊤)) (r : A) (hn : b (algebraMap A B r) ≠ 0) :
    Module.length A (Submodule.torsionBy A (firstCohomology Y A
        (structureModule Y (b.comp (algebraMap A B)))) r) =
    Module.length B (Submodule.torsionBy B (firstCohomology Y B
        (structureModule Y b)) (algebraMap A B r)) * Module.length (ResidueField A) (ResidueField B) := by
  let a := b.comp (algebraMap A B)
  let r' := algebraMap A B r
  let D := (divisorModule Y b r').obj.obj (op (⊤ : Y.Opens))
  let p := ((divisorRestriction Y b r').hom.app (op ⊤)).hom.range
  letI : Module A D := Module.compHom D (algebraMap A B)
  have : IsScalarTower A B D := IsScalarTower.of_compHom A B D
  let eB := principalDivisorTorsion Y b r' hn
  let eA := principalDivisorTorsion Y a r hn
  change Module.length A _ = Module.length B _ * _
  rw [← eA.length_eq,← eB.length_eq]
  have eq : ((divisorRestriction Y a r).hom.app (op ⊤)).hom.range = p.restrictScalars A := by
    ext x; rfl
  calc
    _ = Module.length A (D ⧸ p.restrictScalars A) := (Submodule.quotEquivOfEq _ _ eq).length_eq
    _ = Module.length A (D ⧸ p) := (Submodule.Quotient.restrictScalarsEquiv A p).length_eq
    _ = _ := length_restrictScalars A B (D ⧸ p)

theorem uniform_restricted_torsion_length (k : Type u) [Field k]
    [IsDomain B] [IsIntegrallyClosed B] [Algebra k B] [Algebra.EssFiniteType k B]
    [Module.Finite A B] (dim : (maximalIdeal B).height = 2) (r : A) (hn : algebraMap A B r ≠ 0) :
    ∃ C : ℕ, ∀ {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ Spec (.of B)) [IsProper p],
      Scheme.BirationalOver p (𝟙 _) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
      Module.length A (Submodule.torsionBy A (firstCohomology Y A
        (structureModule Y ((baseToGlobal p).comp (algebraMap A B)))) r) ≤ C := by
  obtain ⟨C,hC⟩ := uniform_H1_torsion_length k dim (algebraMap A B r) hn
  have : Module.Finite A (ResidueField B) := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom A B (ResidueField B)).toLinearMap residue_surjective
  have : Module.Finite (ResidueField A) (ResidueField B) := Module.Finite.of_restrictScalars_finite A _ _
  refine ⟨C * Module.finrank (ResidueField A) (ResidueField B),fun {Y} _ p _ bir normal => ?_⟩
  have rb := (map_ne_zero_iff _ (birational_global_bijective p bir).1).mpr hn
  rw [restricted_scalar_torsion_length (baseToGlobal p) r rb,Module.length_eq_finrank,Nat.cast_mul]
  exact mul_le_mul_left (hC p bir normal) _

end Resolution.Lipman
end LipmanScalarTorsion

/- A trace basis and its single denominator transport across a commutative
square of field isomorphisms, keeping the denominator in the original ring. -/
noncomputable section LipmanTraceTransport
namespace Resolution.Lipman
open Module
universe u

variable {A K L K' L' ι : Type u} [CommRing A] [Field K] [Field L] [Field K'] [Field L']
  [Algebra A K] [Algebra A L] [Algebra A K'] [Algebra A L'] [Algebra K L] [Algebra K' L']
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι]
  (eK : K ≃ₐ[A] K') (eL : L ≃ₐ[A] L')
  (comm : (algebraMap K' L').comp eK.toRingEquiv.toRingHom =
    eL.toRingEquiv.toRingHom.comp (algebraMap K L))

include comm in
theorem transport_integral_trace_pair (b : Basis ι K L) (r : A)
    (hb : ∀ i, _root_.IsIntegral A (b i)) (ht : ∀ i, _root_.IsIntegral A (r • b.traceDual i)) :
    letI := Module.Finite.of_equiv_equiv eK.toRingEquiv eL.toRingEquiv comm
    letI := Algebra.IsSeparable.of_equiv_equiv eK.toRingEquiv eL.toRingEquiv comm
    ∃ B : Basis ι K' L', (∀ i, _root_.IsIntegral A (B i)) ∧ ∀ i, _root_.IsIntegral A (r • B.traceDual i) := by
  letI : Algebra K L' := (eL.toRingEquiv.toRingHom.comp (algebraMap K L)).toAlgebra
  let e : L ≃ₐ[K] L' := { eL.toRingEquiv with commutes' := fun _ => rfl }
  let b₁ := b.map e.toLinearEquiv
  have sm (v : K) (x : L') : eK v • x = v • x := by
    rw [Algebra.smul_def,Algebra.smul_def]
    exact congrArg (· * x) (DFunLike.congr_fun comm v)
  let B := b₁.mapCoeffs eK.toRingEquiv sm
  have hb' (i : ι) : B i = eL (b i) := b₁.mapCoeffs_apply _ sm i
  haveI := Module.Finite.of_equiv_equiv eK.toRingEquiv eL.toRingEquiv comm
  haveI := Algebra.IsSeparable.of_equiv_equiv eK.toRingEquiv eL.toRingEquiv comm
  have dual : (B.traceDual : ι → L') = fun i => eL (b.traceDual i) := by
    apply Basis.traceDual_eq_iff.mpr
    intro i j
    rw [Algebra.traceForm_apply,hb',← map_mul]
    have H := Algebra.trace_eq_of_equiv_equiv eK.toRingEquiv eL.toRingEquiv comm (b.traceDual i * b j)
    change _ = eK.symm _ at H
    rw [b.trace_traceDual_mul] at H
    simpa using (congrArg eK H).symm
  exact ⟨B,fun i => (hb' i).symm ▸ (hb i).map eL.toAlgHom,fun i => by
    rw [congrFun dual i]
    exact (eL.toLinearEquiv.map_smul r (b.traceDual i)) ▸ (ht i).map eL.toAlgHom⟩

end Resolution.Lipman
end LipmanTraceTransport

/- A commuting diagram of normal modifications over a finite extension
induces the same fraction-field extension on every model. -/
noncomputable section LipmanModelFields
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors
universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of A)) (q : Y ⟶ Spec (.of B)) (g : Y ⟶ X)
  (sq : (g ≫ p) = (q ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))))

include sq in
theorem model_global_square : g.appTop.hom.comp (baseToGlobal p) = (baseToGlobal q).comp (algebraMap A B) := by
  let v := CommRingCat.ofHom (algebraMap A B)
  have sw := congrArg Scheme.Hom.appTop sq
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at sw
  have H : (((Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop) ≫ g.appTop) =
      (v ≫ ((Scheme.ΓSpecIso (.of B)).inv ≫ q.appTop)) := by
    rw [Category.assoc,sw,Scheme.ΓSpecIso_inv_naturality_assoc v]
  exact congrArg CommRingCat.Hom.hom H

variable [IsIntegral X] [IsIntegral Y] [IsDominant g]
attribute [local instance] nonemptyTop

include sq in
theorem model_generic_square : (rationalPullback g).hom.comp (scalarFunctionField p) =
    (scalarFunctionField q).comp (algebraMap A B) := by
  ext t
  have := preimage_nonempty g (⊤ : X.Opens)
  let h := model_global_square p q g sq
  exact (ConcreteCategory.congr_hom (rationalPullback_germ g (⊤ : X.Opens)) (baseToGlobal p t)).trans
    (congrArg (Y.germToFunctionField ⊤) (DFunLike.congr_fun h t))

variable [IsDomain A] [IsDomain B] [UniversallyClosed p] [UniversallyClosed q]
  (bp : Scheme.BirationalOver p (𝟙 _)) (bq : Scheme.BirationalOver q (𝟙 _))
  (K L : Type u) [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A L] [Algebra K L]
  [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]

include sq bp bq in
theorem model_fraction_isomorphisms :
    letI := (scalarFunctionField p).toAlgebra
    letI := (scalarFunctionField q).toAlgebra
    letI := ((scalarFunctionField q).comp (algebraMap A B)).toAlgebra
    letI := (rationalPullback g).hom.toAlgebra
    ∃ (eK : K ≃ₐ[A] X.functionField) (eL : L ≃ₐ[A] Y.functionField),
      (rationalPullback g).hom.comp eK.toRingEquiv.toRingHom =
        eL.toRingEquiv.toRingHom.comp (algebraMap K L) := by
  letI := (scalarFunctionField p).toAlgebra
  letI := (scalarFunctionField q).toAlgebra
  letI := ((scalarFunctionField q).comp (algebraMap A B)).toAlgebra
  letI := (rationalPullback g).hom.toAlgebra
  have : IsScalarTower A B Y.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := birational_functionField p bp
  have := birational_functionField q bq
  let eK := IsLocalization.algEquiv A⁰ K X.functionField
  let eL := (IsLocalization.algEquiv B⁰ L Y.functionField).restrictScalars A
  refine ⟨eK,eL,IsFractionRing.ringHom_ext (A := A) (fun t => ?_)⟩
  change (rationalPullback g) (eK (algebraMap A K t)) = eL (algebraMap K L (algebraMap A K t))
  rw [eK.commutes,← IsScalarTower.algebraMap_apply,eL.commutes]
  exact DFunLike.congr_fun (model_generic_square p q g sq) t

end Resolution.Lipman
end LipmanModelFields

/- A single additive error bound in the separable transfer inequality
works on all finite diagrams of normal surface modifications. -/
noncomputable section LipmanUniformTransfer
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian IsLocalRing
universe u

attribute [local instance] HasExt.standard nonemptyTop

/-- The diagram case of Stacks 0AXL. The constant depends only on the rings
and their fraction-field extension. Both cohomology groups use A-coefficients. -/
theorem uniform_H1_finite_diagrams (k A B K L : Type u) [Field k]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [IsLocalRing A] [IsLocalRing B]
    [IsIntegrallyClosed B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Finite A B]
    [Algebra k B] [Algebra.EssFiniteType k B] (dim : (maximalIdeal B).height = 2)
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A L] [Algebra K L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ C : ℕ, ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
      (p : X ⟶ Spec (.of A)) (q : Y ⟶ Spec (.of B)) [IsProper p] [IsProper q]
      (g : Y ⟶ X) [IsFinite g] [IsDominant g],
      (g ≫ p) = (q ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) →
      Scheme.BirationalOver p (𝟙 _) → Scheme.BirationalOver q (𝟙 _) →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) →
      Module.length A (firstCohomology Y A (structureModule Y ((baseToGlobal q).comp (algebraMap A B)))) ≤
        C + Module.finrank K L • Module.length A (firstCohomology X A (structureModule X (baseToGlobal p))) := by
  classical
  obtain ⟨s,b,r,hr,hb,ht⟩ := exists_integral_trace_pair A K L
  have rn : algebraMap A B r ≠ 0 := by
    intro hz
    have H := congrArg (algebraMap B L) hz
    rw [← IsScalarTower.algebraMap_apply,map_zero,IsScalarTower.algebraMap_apply A K L] at H
    exact hr ((IsFractionRing.injective A K) (((algebraMap K L).injective (H.trans (map_zero _).symm)).trans (map_zero _).symm))
  obtain ⟨C,hC⟩ := uniform_restricted_torsion_length (A := A) (B := B) k dim r rn
  refine ⟨C,fun {X Y} _ _ p q _ _ g _ _ sq bp bq nx ny => ?_⟩
  letI := (scalarFunctionField p).toAlgebra
  letI := (scalarFunctionField q).toAlgebra
  letI := ((scalarFunctionField q).comp (algebraMap A B)).toAlgebra
  letI := (rationalPullback g).hom.toAlgebra
  have : IsScalarTower A X.functionField Y.functionField := IsScalarTower.of_algebraMap_eq fun t =>
    (DFunLike.congr_fun (model_generic_square p q g sq) t).symm
  obtain ⟨eK,eL,comm⟩ := model_fraction_isomorphisms p q g sq bp bq K L
  have finite := Module.Finite.of_equiv_equiv eK.toRingEquiv eL.toRingEquiv comm
  have sep := Algebra.IsSeparable.of_equiv_equiv eK.toRingEquiv eL.toRingEquiv comm
  obtain ⟨b',hb',ht'⟩ := transport_integral_trace_pair eK eL comm b r hb ht
  have H := finite_trace_source_H1 g rfl nx ny (baseToGlobal p) (fun _ => rfl) b' r hb' ht'
  dsimp only at H
  rw [model_global_square p q g sq] at H
  rw [Module.finrank_eq_card_basis b]
  exact H.trans (add_le_add_left (hC q bq ny) _)

end Resolution.Lipman
end LipmanUniformTransfer

/- Regular functions descend along a proper birational morphism to a
normal integral scheme. -/
noncomputable section LipmanBirationalDirect
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _))

private theorem isIso_specializes_of_eq {x y : X} (eq : x = y) (h : x ⤳ y) :
    IsIso (X.presheaf.stalkSpecializes h) := by
  subst y
  rw [X.presheaf.stalkSpecializes_refl]
  infer_instance

include bir in
theorem birational_rationalPullback_iso [IsDominant f] : IsIso (rationalPullback f) := by
  obtain ⟨U,du,hu⟩ := exists_dense_isIso_restriction f bir
  let V := f ⁻¹ᵁ U
  have xU : genericPoint X ∈ U := (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr
    (by simpa using du.nonempty)
  have yV : genericPoint Y ∈ V := by change f (genericPoint Y) ∈ U; rwa [image_generic]
  let w : V.toScheme := ⟨genericPoint Y,yV⟩
  have : IsOpenImmersion (V.ι ≫ f) := (morphismRestrict_ι f U) ▸
    (inferInstance : IsOpenImmersion ((f ∣_ U) ≫ U.ι))
  have : IsIso (V.ι.stalkMap w) := inferInstanceAs (IsIso (Scheme.Hom.stalkMap V.ι w))
  have : IsIso (f.stalkMap (V.ι w) ≫ V.ι.stalkMap w) :=
    (Scheme.Hom.stalkMap_comp V.ι f w) ▸ (inferInstance : IsIso ((V.ι ≫ f).stalkMap w))
  have : IsIso (f.stalkMap (genericPoint Y)) := IsIso.of_isIso_comp_right (f.stalkMap (V.ι w)) (V.ι.stalkMap w)
  unfold rationalPullback
  have := isIso_specializes_of_eq (image_generic f) (show f (genericPoint Y) ⤳ genericPoint X by rw [image_generic])
  infer_instance

theorem integral_app_affine {U : X.Opens} (hU : IsAffineOpen U) : (f.app U).hom.IsIntegral := by
  have : IsAffine U := hU
  have h := isIntegral_appTop_of_universallyClosed (f ∣_ U)
  rw [morphismRestrict_appTop,CommRingCat.hom_comp,RingHom.isIntegral_respectsIso.cancel_right_isIso] at h
  let P (V : X.Opens) := (f.app V).hom.IsIntegral
  have H : P (U.ι ''ᵁ ⊤) := h
  exact (U.ι_image_top ▸ H : P U)

include bir in
theorem bijective_app_of_normal_modification (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {U : X.Opens} (hU : IsAffineOpen U) : Function.Bijective (f.app U) := by
  classical
  by_cases ne : Nonempty U
  · have : Surjective f := ⟨Scheme.surjective_of_birationalOver_id f bir⟩
    have := preimage_nonempty f U
    have := birational_rationalPullback_iso f bir
    let K := X.functionField
    let L := Y.functionField
    let R := Γ(X,U)
    let B := Γ(Y,f ⁻¹ᵁ U)
    let j := f.app U
    let e := (asIso (rationalPullback f)).commRingCatIsoToRingEquiv
    let v : B →+* K := e.symm.toRingHom.comp (Y.germToFunctionField (f ⁻¹ᵁ U)).hom
    have comm (r : R) : v (j r) = algebraMap R K r := by
      apply e.injective
      exact (e.apply_symm_apply _).trans (ConcreteCategory.congr_hom (rationalPullback_germ f U) r).symm
    letI : Algebra R B := j.hom.toAlgebra
    let i : B →ₐ[R] K := ⟨v,comm⟩
    have inj : Function.Injective v := e.symm.injective.comp (Y.germToFunctionField_injective _)
    have := affine_sections_normal normal U hU
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    refine ⟨fun x y eq => IsFractionRing.injective R K ((comm x).symm.trans ((congrArg v eq).trans (comm y))),fun b => ?_⟩
    have hi : _root_.IsIntegral R (i b) := ((show _root_.IsIntegral R b from integral_app_affine f hU b)).map i
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    exact ⟨a,inj ((comm a).trans ha)⟩
  · have eq : U = ⊥ := by ext x; exact ⟨fun hx => (ne ⟨⟨x,hx⟩⟩).elim,False.elim⟩
    subst U
    have : Subsingleton Γ(Y, f ⁻¹ᵁ ⊥) := by rw [f.preimage_bot]; infer_instance
    exact ⟨Function.injective_of_subsingleton _,fun b => ⟨0,Subsingleton.elim _ _⟩⟩

include bir in
theorem modulePullback_isIso_of_normal (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {A : Type u} [CommRing A] (a : A →+* Γ(X,⊤)) :
    IsIso (modulePullback f (globalCoefficient X a)) := by
  apply TopCat.Sheaf.isIso_iff_isIso_basis (X := TopCat.of X) (C := ModuleCat.{u} A)
    (B := fun U : X.affineOpens => U.val) (by simpa only [Subtype.range_coe] using X.isBasis_affineOpens)
  intro U
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_app_of_normal_modification f bir normal U.property)

end Resolution.Lipman
end LipmanBirationalDirect

/- First cohomology of a direct image embeds in first cohomology upstairs,
without an affineness assumption. This gives monotonicity on refinements. -/
noncomputable section LipmanH1Refinement
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace
universe u

attribute [local instance] HasExt.standard

private theorem cokernel_inclusion {A P M N : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (t : P →ₗ[A] M) (j : M →ₗ[A] N) (inj : Function.Injective j) :
    ∃ u : (M ⧸ t.range) →ₗ[A] (N ⧸ (j.comp t).range), Function.Injective u := by
  have eq : (j.comp t).range.comap j = t.range := by
    ext x; exact ⟨fun ⟨y,hy⟩ => ⟨y,inj hy⟩,fun ⟨y,hy⟩ => ⟨y,congrArg j hy⟩⟩
  let l := t.range.mapQ (j.comp t).range j eq.ge
  refine ⟨l,?_⟩
  rw [← LinearMap.ker_eq_bot,Submodule.ker_mapQ,eq]
  apply le_antisymm _ bot_le
  rintro _ ⟨x,hx,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

theorem H1_direct_image_injection {A : Type u} [CommRing A] {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : moduleSheaf Y A) :
    ∃ j : firstCohomology X A ((pushModules f A).obj M) →ₗ[A] firstCohomology Y A M,
      Function.Injective j := by
  let F := pushModules f A
  have : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} A) f.base).isRightAdjoint
  have : F.PreservesInjectiveObjects := pushModules_preserves_injective f
  let i := Injective.ι M
  let q := cokernel.π i
  let S := ShortComplex.mk i q (cokernel.condition i)
  have h : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  obtain ⟨ex,mono⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mp inferInstance S h
  let T := S.map F
  let j := cokernel.desc T.f T.g T.zero
  have : Injective T.X₂ := F.injective_obj_of_injective (X := Injective.under M) inferInstance
  have mj : Mono j := T.exact_iff_mono_cokernel_desc.mp ex
  have h' : (ShortComplex.mk T.f (cokernel.π T.f) (cokernel.condition T.f)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel T.f), mono_f := mono }
  let ev := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A) ⋙
    (evaluation (X.Opens)ᵒᵖ (ModuleCat.{u} A)).obj (op ⊤)
  let t := ((cokernel.π T.f).hom.app (op ⊤)).hom
  let l := (j.hom.app (op ⊤)).hom
  have inj : Function.Injective l := (ModuleCat.mono_iff_injective (ev.map j)).mp inferInstance
  have comp : l.comp t = (q.hom.app (op ⊤)).hom := by
    ext x
    exact congrArg (fun (v : T.X₂ ⟶ T.X₃) => v.hom.app (op ⊤) x) (cokernel.π_desc T.f T.g T.zero)
  have lift := cokernel_inclusion t l inj
  rw [comp] at lift
  obtain ⟨u,iu⟩ := lift
  let e := sectionsCokernelH1 h'
  let d := sectionsCokernelH1 h
  exact ⟨d.toLinearMap.comp (u.comp e.symm.toLinearMap),d.injective.comp (iu.comp e.symm.injective)⟩

theorem H1_direct_image_length_le {A : Type u} [CommRing A] {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : moduleSheaf Y A) :
    Module.length A (firstCohomology X A ((pushModules f A).obj M)) ≤
      Module.length A (firstCohomology Y A M) := by
  obtain ⟨j,inj⟩ := H1_direct_image_injection f M
  exact Module.length_le_of_injective j inj

theorem H1_injection_of_modification {A : Type u} [CommRing A] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _))
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (a : A →+* Γ(X,⊤)) :
    ∃ j : firstCohomology X A (structureModule X a) →ₗ[A]
      firstCohomology Y A (structureModule Y (f.appTop.hom.comp a)), Function.Injective j := by
  let c := globalCoefficient X a
  let P := unitSheaf (Opens.grothendieckTopology X) A
  let φ := modulePullback f c
  have : IsIso φ := modulePullback_isIso_of_normal f bir normal a
  have inj : Function.Injective ((Ext.mk₀ φ).postcompOfLinear A P (add_zero 1)) := by
    refine Function.LeftInverse.injective (g := (Ext.mk₀ (inv φ)).postcompOfLinear A P (add_zero 1)) (fun x => ?_)
    change (x.comp (Ext.mk₀ φ) (add_zero 1)).comp (Ext.mk₀ (inv φ)) (add_zero 1) = x
    rw [Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,IsIso.hom_inv_id,Ext.comp_mk₀_id]
  have embed : ∃ j : firstCohomology X A (structureModule X a) →ₗ[A]
      firstCohomology X A (coefficientSheaf (pushRing f) (pushCoeff f (globalCoefficient X a))), Function.Injective j :=
    ⟨_,inj⟩
  rw [push_structure_coefficients f a] at embed
  obtain ⟨j,ij⟩ := embed
  obtain ⟨u,iu⟩ := H1_direct_image_injection f (structureModule Y (f.appTop.hom.comp a))
  exact ⟨u.comp j,iu.comp ij⟩

theorem H1_length_le_of_modification {A : Type u} [CommRing A] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsProper f] (bir : Scheme.BirationalOver f (𝟙 _))
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (a : A →+* Γ(X,⊤)) :
    Module.length A (firstCohomology X A (structureModule X a)) ≤
      Module.length A (firstCohomology Y A (structureModule Y (f.appTop.hom.comp a))) := by
  obtain ⟨j,inj⟩ := H1_injection_of_modification f bir normal a
  exact Module.length_le_of_injective j inj

end Resolution.Lipman
end LipmanH1Refinement
