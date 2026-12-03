import research.Resolution.AffineInvertibleIdeal
import research.Resolution.GlueIdealPowers
import research.Resolution.MaximalSurfaceVanishing

/-! The global sections of positive powers of the exceptional ideal on a
two-affine model of a rational surface singularity, as in Stacks 54.9.3. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing Opposite
universe u
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (p : X ⟶ Spec (.of A))

private abbrev chartScalar (U : X.Opens) := (sectionRes (le_top : U ≤ ⊤)).comp (baseToGlobal p)

private theorem chartScalar_res {V U : X.Opens} (i : V ≤ U) :
    (sectionRes i).comp (chartScalar p U) = chartScalar p V := by
  ext t
  exact (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE (le_top : U ≤ ⊤)).op
    (homOfLE i).op) (baseToGlobal p t)).symm

variable [IsLocalRing A]

private theorem chart_mem_maximal (x : X) (hx : (p x).asIdeal = maximalIdeal A)
    {U : X.Opens} (inside : x ∈ U) {t : A}
    (mem : chartScalar p U t ∈ (maximalIdeal A).map (chartScalar p U)) : t ∈ maximalIdeal A := by
  let g := (X.presheaf.germ U x inside).hom
  have eq : g.comp (chartScalar p U) = scalarStalk p x := by
    ext a
    exact X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) x inside (baseToGlobal p a)
  have h := Ideal.mem_map_of_mem g mem
  rw [Ideal.map_map,eq] at h
  have le : (maximalIdeal A).map (scalarStalk p x) ≤ maximalIdeal (X.presheaf.stalk x) :=
    Ideal.map_le_iff_le_comap.mpr (by rw [← scalarStalk_center p x,hx])
  rw [← hx,scalarStalk_center p x]
  exact le ((DFunLike.congr_fun eq t) ▸ h)

variable [IsDomain A] [IsIntegrallyClosed A] [IsIntegral X] [IsProper p]
variable (bir : Scheme.BirationalOver p (𝟙 _))
include bir

private theorem descend_maximal_on_cover {U V : X.Opens} (cover : U ⊔ V = ⊤)
    (y : Γ(X,U)) (hy : y ∈ (maximalIdeal A).map (chartScalar p U))
    (z : Γ(X,V)) (hz : z ∈ (maximalIdeal A).map (chartScalar p V))
    (h : sectionRes (inf_le_left : U ⊓ V ≤ U) y = sectionRes (inf_le_right : U ⊓ V ≤ V) z) :
    ∃ t ∈ maximalIdeal A, chartScalar p U t = y ∧ chartScalar p V t = z := by
  obtain ⟨s,hu,hv⟩ := glue_module_pair (structureModule X (baseToGlobal p)) cover y z h
  obtain ⟨t,et⟩ := (birational_global_bijective p bir).2 s
  have uy : chartScalar p U t = y := (congrArg (sectionRes (le_top : U ≤ ⊤)) et).trans hu
  have vz : chartScalar p V t = z := (congrArg (sectionRes (le_top : V ≤ ⊤)) et).trans hv
  have := birational_model_surjective p bir
  obtain ⟨x,hx⟩ := p.surjective (⟨maximalIdeal A,(maximalIdeal.isMaximal A).isPrime⟩ : PrimeSpectrum A)
  have mem : x ∈ U ⊔ V := cover ▸ trivial
  refine ⟨t,?_,uy,vz⟩
  rcases (show x ∈ U ∨ x ∈ V from mem) with u | v
  · exact chart_mem_maximal p x (congrArg PrimeSpectrum.asIdeal hx) u (uy.symm ▸ hy)
  · exact chart_mem_maximal p x (congrArg PrimeSpectrum.asIdeal hx) v (vz.symm ▸ hz)

/-- A reduction generating the same invertible ideal on a two-affine
model supplies the factors in every positive power. -/
private theorem maximal_pow_mem_of_reduction [IsNoetherianRing A] (inv : (extendedBaseIdeal p (maximalIdeal A)).IsInvertible)
    (van : ∀ z : firstCohomology X A (structureModule X (baseToGlobal p)), z = 0)
    (Q : Ideal A) (le : Q ≤ maximalIdeal A) (same : extendedBaseIdeal p Q = extendedBaseIdeal p (maximalIdeal A))
    {U V : X.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V) [Nonempty U] [Nonempty V]
    (cover : U ⊔ V = ⊤) (n : ℕ) {t : A}
    (yu : chartScalar p U t ∈ ((maximalIdeal A).map (chartScalar p U))^(n+1))
    (zv : chartScalar p V t ∈ ((maximalIdeal A).map (chartScalar p V))^(n+1)) :
    t ∈ Q^n * maximalIdeal A := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : X.IsSeparated := by rw [Scheme.isSeparated_iff,← terminal.comp_from p]; infer_instance
  let W := U ⊓ V
  let b := sectionRes (inf_le_left : W ≤ U)
  let c := sectionRes (inf_le_right : W ≤ V)
  have left : b.comp (chartScalar p U) = chartScalar p W := chartScalar_res p _
  have comm : b.comp (chartScalar p U) = c.comp (chartScalar p V) := left.trans (chartScalar_res p _).symm
  have eq : (maximalIdeal A).map (b.comp (chartScalar p U)) =
      (extendedBaseIdeal p (maximalIdeal A)).ideal ⟨W,hu.inf hv⟩ := by
    rw [left]; exact (Ideal.map_map _ _).symm
  have : Module.Projective Γ(X,W) ((maximalIdeal A).map (b.comp (chartScalar p U))) := by
    rw [eq]; exact projective_ideal_on_affine _ inv ⟨W,hu.inf hv⟩
  have agrees (T : X.Opens) (aff : IsAffineOpen T) :
      Q.map (chartScalar p T) = (maximalIdeal A).map (chartScalar p T) := by
    have e := congrArg (fun I : X.IdealSheafData => I.ideal ⟨T,aff⟩) same
    change (Q.map (baseToGlobal p)).map (sectionRes le_top) = ((maximalIdeal A).map (baseToGlobal p)).map (sectionRes le_top) at e
    simpa only [Ideal.map_map] using e
  obtain ⟨d,g,gen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian Q)
  obtain ⟨s,hs,us,-⟩ := glue_reduction_ideal_powers _ _ b c comm
    (split_overlap_of_H1_zero _ van U V cover) _ Q le g gen (agrees U hu) (agrees V hv)
    (descend_maximal_on_cover p bir cover) n yu zv
    (DFunLike.congr_fun comm t)
  have inj : Function.Injective (chartScalar p U) :=
    (map_injective_of_isIntegral X (homOfLE (le_top : U ≤ ⊤))).comp (birational_global_bijective p bir).1
  exact inj us ▸ hs

/-- Membership in a positive power of the maximal ideal can be tested
on a two-affine cover provided its extension is invertible and H¹(O) vanishes. -/
private theorem maximal_pow_mem_of_two_affines [IsNoetherianRing A] (inv : (extendedBaseIdeal p (maximalIdeal A)).IsInvertible)
    (van : ∀ z : firstCohomology X A (structureModule X (baseToGlobal p)), z = 0)
    {U V : X.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V) [Nonempty U] [Nonempty V]
    (cover : U ⊔ V = ⊤) (n : ℕ) {t : A}
    (yu : chartScalar p U t ∈ ((maximalIdeal A).map (chartScalar p U))^(n+1))
    (zv : chartScalar p V t ∈ ((maximalIdeal A).map (chartScalar p V))^(n+1)) :
    t ∈ maximalIdeal A ^ (n+1) := by
  simpa only [← pow_succ] using maximal_pow_mem_of_reduction p bir inv van _ le_rfl rfl hu hv cover n yu zv

/-- If a smaller ideal generates the extended maximal ideal on a normal
model with vanishing H¹, every positive power is already obtained by
multiplying the maximal ideal by the corresponding power of the smaller ideal. -/
theorem maximal_powers_of_equal_extension [IsNoetherianRing A]
    (inv : (extendedBaseIdeal p (maximalIdeal A)).IsInvertible)
    (van : ∀ z : firstCohomology X A (structureModule X (baseToGlobal p)), z = 0)
    (cover : ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤)
    (Q : Ideal A) (le : Q ≤ maximalIdeal A) (same : extendedBaseIdeal p Q = extendedBaseIdeal p (maximalIdeal A))
    (n : ℕ) : maximalIdeal A^(n+1) = Q^n * maximalIdeal A := by
  refine le_antisymm ?_ (by rw [pow_succ]; gcongr)
  intro t ht
  have res (W : X.Opens) : chartScalar p W t ∈ ((maximalIdeal A).map (chartScalar p W))^(n+1) :=
    by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem (chartScalar p W) ht
  have onTop (aff : IsAffineOpen (⊤ : X.Opens)) : t ∈ Q^n * maximalIdeal A := by
    let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
    exact maximal_pow_mem_of_reduction p bir inv van Q le same aff aff (sup_idem _) n (res _) (res _)
  obtain ⟨U,V,hu,hv,cov⟩ := cover
  by_cases u : Nonempty U
  · by_cases v : Nonempty V
    · exact maximal_pow_mem_of_reduction p bir inv van Q le same hu hv cov n (res _) (res _)
    · have bot := V.not_nonempty_iff_eq_bot.mp (fun h => v h.to_subtype)
      rw [bot,sup_bot_eq] at cov
      exact onTop (cov ▸ hu)
  · have bot := U.not_nonempty_iff_eq_bot.mp (fun h => u h.to_subtype)
    rw [bot,bot_sup_eq] at cov
    exact onTop (cov ▸ hv)

/-- On a proper birational model admitting a two-affine cover, the extension
of every power of the maximal ideal contracts to that power, assuming the
extended maximal ideal is invertible and the first cohomology vanishes. -/
theorem extended_maximal_pow_contracts [IsNoetherianRing A]
    (inv : (extendedBaseIdeal p (maximalIdeal A)).IsInvertible)
    (van : ∀ z : firstCohomology X A (structureModule X (baseToGlobal p)), z = 0)
    (cover : ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤)
    (K : Ideal A) (n : ℕ) :
    extendedBaseIdeal p K ≤ extendedBaseIdeal p (maximalIdeal A ^ n) ↔ K ≤ maximalIdeal A ^ n := by
  refine ⟨?_, extendedBaseIdeal_mono p⟩
  intro le t ht
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨U,V,hu,hv,cov⟩ := cover
    have res (W : X.Opens) (aff : IsAffineOpen W) : chartScalar p W t ∈
        ((maximalIdeal A).map (chartScalar p W))^(n+1) := by
      have h := le ⟨W,aff⟩ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht))
      change chartScalar p W t ∈ ((maximalIdeal A ^ (n+1)).map (baseToGlobal p)).map (sectionRes le_top) at h
      rwa [Ideal.map_map,Ideal.map_pow] at h
    have onTop (aff : IsAffineOpen (⊤ : X.Opens)) : t ∈ maximalIdeal A ^ (n+1) := by
      let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
      exact maximal_pow_mem_of_two_affines p bir inv van aff aff (sup_idem _) n (res _ aff) (res _ aff)
    by_cases u : Nonempty U
    · by_cases v : Nonempty V
      · exact maximal_pow_mem_of_two_affines p bir inv van hu hv cov n (res U hu) (res V hv)
      · have bot := V.not_nonempty_iff_eq_bot.mp (fun h => v h.to_subtype)
        rw [bot,sup_bot_eq] at cov
        exact onTop (cov ▸ hu)
    · have bot := U.not_nonempty_iff_eq_bot.mp (fun h => u h.to_subtype)
      rw [bot,bot_sup_eq] at cov
      exact onTop (cov ▸ hv)

omit p bir [IsProper p] in
/-- The contraction assertion applies in particular to any model of a local
surface finite over a blowup, including the normalized blowup of the closed point. -/
theorem extended_maximal_pow_contracts_finite_over_blowup [IsNoetherianRing A]
    (dim : ringKrullDim A = 2) (J : Ideal A) (ν : X ⟶ affineBlowup J) [IsFinite ν]
    (bν : Scheme.BirationalOver (ν ≫ affineBlowupMap J) (𝟙 _))
    (inv : (extendedBaseIdeal (ν ≫ affineBlowupMap J) (maximalIdeal A)).IsInvertible)
    (van : ∀ z : firstCohomology X A (structureModule X (baseToGlobal (ν ≫ affineBlowupMap J))), z = 0)
    (K : Ideal A) (n : ℕ) :
    extendedBaseIdeal (ν ≫ affineBlowupMap J) K ≤
      extendedBaseIdeal (ν ≫ affineBlowupMap J) (maximalIdeal A ^ n) ↔ K ≤ maximalIdeal A ^ n := by
  have : IsProper (affineBlowupMap J) := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  exact extended_maximal_pow_contracts _ bν inv van (two_affines_finite_over_surface_blowup dim J ν bν) K n

end Resolution.Lipman
