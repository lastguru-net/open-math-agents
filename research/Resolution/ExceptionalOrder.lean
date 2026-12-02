import research.Resolution.BlowupIdealQuotient

/-! The largest exceptional order in Stacks 0AGT. -/
noncomputable section

namespace Resolution.Lipman

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Opposite

universe u

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

/-- Containment after extending base ideals remains containment in each
local ring of the model. -/
theorem map_scalarStalk_le_of_extendedBaseIdeal_le (p : X ⟶ Spec (.of A)) {I J : Ideal A}
    (h : extendedBaseIdeal p I ≤ extendedBaseIdeal p J) (z : X) :
    I.map (scalarStalk p z) ≤ J.map (scalarStalk p z) := by
  obtain ⟨U,aff,hz,-⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show z ∈ (⊤ : X.Opens) from trivial)
  let r := sectionRes (le_top : U ≤ ⊤)
  let g := (X.presheaf.germ U z hz).hom
  have cmp (K : Ideal A) : ((extendedBaseIdeal p K).ideal ⟨U,aff⟩).map g = K.map (scalarStalk p z) := by
    change (((K.map (baseToGlobal p)).map r).map g) = _
    rw [Ideal.map_map,Ideal.map_map]
    congr 1
    ext a
    exact X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) z hz (baseToGlobal p a)
  rw [← cmp I,← cmp J]
  exact Ideal.map_mono (h ⟨U,aff⟩)

/-- At a point of the exceptional fibre, Nakayama gives strict containment
between successive powers of a nonzero finitely generated ideal. -/
theorem not_pow_le_pow_succ_of_local {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
    (J : Ideal R) (fg : J.FG) (nonzero : J ≠ ⊥) (proper : J ≤ maximalIdeal R) (n : ℕ) :
    ¬ J ^ n ≤ J ^ (n + 1) := by
  intro le
  have smul : J ^ n ≤ J • (J ^ n : Ideal R) := by simpa only [smul_eq_mul,← pow_succ'] using le
  have bot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J (J ^ n) (Ideal.FG.pow fg) smul
    (proper.trans (maximalIdeal_le_jacobson _))
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  exact pow_ne_zero n nx ((Submodule.mem_bot R).mp (bot ▸ Ideal.pow_mem_pow hx n))

/-- The order on any proper normal-base birational model is bounded by the
power of the maximal ideal contained in the original ideal. -/
theorem exceptional_order_le [IsIntegral X] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (p : X ⟶ Spec (.of A)) [IsProper p] (bir : Scheme.BirationalOver p (𝟙 _))
    (nonzero : maximalIdeal A ≠ ⊥) {M : Ideal A} {n d : ℕ} (power : maximalIdeal A ^ n ≤ M)
    (order : extendedBaseIdeal p M ≤ extendedBaseIdeal p (maximalIdeal A ^ d)) : d ≤ n := by
  by_contra! dn
  have := birational_model_surjective p bir
  obtain ⟨z,hz⟩ := p.surjective (⟨maximalIdeal A,(maximalIdeal.isMaximal A).isPrime⟩ : PrimeSpectrum A)
  let f := scalarStalk p z
  let J := (maximalIdeal A).map f
  have le : J ^ n ≤ J ^ (n+1) := by
    have H := map_scalarStalk_le_of_extendedBaseIdeal_le p ((extendedBaseIdeal_mono p power).trans order) z
    rw [Ideal.map_pow,Ideal.map_pow] at H
    exact H.trans (Ideal.pow_le_pow_right (Nat.succ_le_of_lt dn))
  have topOpen : Nonempty (⊤ : X.Opens) := ⟨⟨z,trivial⟩⟩
  have inj : Function.Injective f :=
    (germ_injective_of_isIntegral X (U := ⊤) z trivial).comp (birational_global_bijective p bir).1
  have nz : J ≠ ⊥ := by
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
    intro bot
    have mem : f x ∈ J := Ideal.mem_map_of_mem f hx
    exact nx (inj (((Submodule.mem_bot (X.presheaf.stalk z)).mp (bot ▸ mem)).trans (map_zero f).symm))
  have proper : J ≤ maximalIdeal (X.presheaf.stalk z) := by
    apply Ideal.map_le_iff_le_comap.mpr
    change maximalIdeal A ≤ (maximalIdeal (X.presheaf.stalk z)).comap (scalarStalk p z)
    rw [← scalarStalk_center,hz]
  exact not_pow_le_pow_succ_of_local J (Ideal.FG.map (IsNoetherian.noetherian _) f) nz proper n le

/-- The exceptional order on a regular surface point blowup exists, is positive,
is at most n, and is the largest exponent with the required sheaf containment. -/
theorem regular_point_exceptional_order [IsRegularLocalRing A] (dim : ringKrullDim A = 2)
    {M : Ideal A} {n : ℕ} (power : maximalIdeal A ^ n ≤ M) (small : M ≤ maximalIdeal A) :
    let p := affineBlowupMap (maximalIdeal A)
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ extendedBaseIdeal p M ≤ extendedBaseIdeal p (maximalIdeal A ^ d) ∧
      ∀ e : ℕ, extendedBaseIdeal p M ≤ extendedBaseIdeal p (maximalIdeal A ^ e) → e ≤ d := by
  classical
  let p := affineBlowupMap (maximalIdeal A)
  let P (e : ℕ) := extendedBaseIdeal p M ≤ extendedBaseIdeal p (maximalIdeal A ^ e)
  have := Singularity.Algebra.isDomain_of_isRegularLocalRing A
  have := Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing A
  obtain ⟨_,_,_,ne⟩ := regular_surface_maximalIdeal_generators dim
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have := Resolution.affineBlowup_integral (maximalIdeal A) ⟨x,hx⟩ nx
  have proper : IsProper p := affineBlowupMap_isProper _ (IsNoetherian.noetherian _)
  have bir := Resolution.affineBlowup_birational (maximalIdeal A) ⟨x,hx⟩ nx
  have bound (e : ℕ) (he : P e) : e ≤ n := exceptional_order_le p bir ne power he
  have one : P 1 := by simpa only [P,pow_one] using extendedBaseIdeal_mono p small
  exact ⟨Nat.findGreatest P n,Nat.le_findGreatest (bound 1 one) one,Nat.findGreatest_le n,
    Nat.findGreatest_spec (bound 1 one) one,fun e he => Nat.le_findGreatest (bound e he) he⟩

end Resolution.Lipman
