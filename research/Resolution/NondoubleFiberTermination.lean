import research.Resolution.NondoubleSingularFiber
import research.Resolution.FormalConicTermination

/-! Termination on entire exceptional fibers for nondouble tangent conics. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u

/-- All exceptional stalks are regular after at most n further rounds of
blowing up singular points of the first exceptional fiber. Each new local
equation presents the completed stalk of the chosen scheme point. -/
def RegularFormalFibers : ℕ → (k : Type u) → [Field k] → Series k → Prop
  | 0, k, _, F => ∀ p, ¬ SingularOnFiber k F p
  | n+1, k, _, F => ∀ p, SingularOnFiber k F p →
      let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
      ∃ (K : Type u) (_ : Field K) (G : Series K),
        Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface K G) ∧ RegularFormalFibers n K G

theorem RegularFormalFibers.succ (n : ℕ) (k : Type u) [Field k] (F : Series k)
    (resolved : RegularFormalFibers n k F) : RegularFormalFibers (n+1) k F := by
  induction n generalizing k with
  | zero => exact fun p hp => (resolved p hp).elim
  | succ n ih =>
    intro p hp
    obtain ⟨K,_,G,e,depth⟩ := resolved p hp
    exact ⟨K,inferInstance,G,e,ih K G depth⟩

variable (k : Type u) [Field k] [PerfectField k]

/-- Closure under the completed local equations arising over the center. -/
def ClosedUnderFiberCompletions (M : Set (Series k)) : Prop :=
  ∀ F ∈ M, ∀ p, SingularOnFiber k F p →
    let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
    ∀ G : Series k, Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface k G) → G ∈ M

private abbrev GoodModel (M : Set (Series k)) :=
  {a : Series k × TernaryConicCoefficients k // a.1 ∈ M ∧ truncTotal 3 a.1 = a.2.equation ∧
    GoodConicCoordinate a.2.form (LinearMap.proj 0)}

private def Successor {M : Set (Series k)} (B A : GoodModel k M) : Prop :=
  ∃ r s : k, ![1,r,s] ∈ A.val.2.form.radical ∧
    formalBlowupSubstitution k (shear k r s A.val.1) = X 0^2 * B.val.1

omit [PerfectField k] in
private theorem good_model_wellFounded (M : Set (Series k))
    (normal : ∀ F ∈ M, IsDomain (Surface k F) ∧ IsIntegrallyClosed (Surface k F)) :
    WellFounded (Successor k (M := M)) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,hf⟩
  choose r s rad chart using hf
  let F (i : ℕ) := (f i).val.1
  let q (i : ℕ) := (f i).val.2
  let w (i : ℕ) : Fin 3 → k := ![1,r i,s i]
  have nd (i : ℕ) : ¬ (q i).IsDoubleLine := good_coordinate_excludes_double_line (f i).property.2.2
  let := (normal _ (f 0).property.1).2
  apply no_infinite_nondouble_conic_sequence k F q w (fun i => (f i).property.2.1)
    (fun i => (q i).planeConic_ne_zero_of_nondouble (nd i)) (fun i => (normal _ (f i).property.1).1)
    (nd 0) one_ne_zero (fun i eq => one_ne_zero (congrFun eq 0)) rad
  intro i _
  simpa [w,F] using chart i

omit [PerfectField k] in
private theorem centerAt_injective {r s r' s' : k} (eq : centerAt k r s = centerAt k r' s') :
    r = r' ∧ s = s' := by
  have van (P : Poly k) (h : MvPolynomial.eval ![0,r,s] P = 0) : MvPolynomial.eval ![0,r',s'] P = 0 :=
    (mem_centerAt_fromPoly k r' s' P).mp (eq ▸ (mem_centerAt_fromPoly k r s P).mpr h)
  have h₁ := van (MvPolynomial.X 1 - MvPolynomial.C r) (by simp)
  have h₂ := van (MvPolynomial.X 2 - MvPolynomial.C s) (by simp)
  simp only [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C] at h₁ h₂
  exact ⟨(sub_eq_zero.mp h₁).symm,(sub_eq_zero.mp h₂).symm⟩

private theorem bounded_of_unique_point (F : Series k) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nd : ¬ q.IsDoubleLine)
    (resolve : ∀ p, SingularOnFiber k F p →
      let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
      ∃ (G : Series k) (n : ℕ), Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface k G) ∧
        RegularFormalFibers n k G) : ∃ n, RegularFormalFibers n k F := by
  by_cases has : ∃ p, SingularOnFiber k F p
  · obtain ⟨p,hp⟩ := has
    obtain ⟨G,n,e,depth⟩ := resolve p hp
    refine ⟨n+1,fun z hz => ?_⟩
    obtain rfl := nondouble_singular_fiber_unique k F q initial nd hp hz
    exact ⟨k,inferInstance,G,e,depth⟩
  · exact ⟨0,fun p hp => has ⟨p,hp⟩⟩

/-- If normalized local models are normal domains and remain in the family
on passing to completed stalks, finitely many rounds resolve the singular
exceptional points of any member with a nondouble tangent conic. -/
theorem regular_fibers_of_nondouble (M : Set (Series k))
    (normal : ∀ F ∈ M, IsDomain (Surface k F) ∧ IsIntegrallyClosed (Surface k F))
    (closed : ClosedUnderFiberCompletions k M)
    (F : Series k) (hF : F ∈ M) (q : TernaryConicCoefficients k)
    (initial : truncTotal 3 F = q.equation) (nd : ¬ q.IsDoubleLine) : ∃ n, RegularFormalFibers n k F := by
  have bounded (A : GoodModel k M) : ∃ n, RegularFormalFibers n k A.val.1 := by
    induction A using (good_model_wellFounded k M normal).induction with
    | h A ih =>
      let f := A.val.1
      let c := A.val.2
      have tan : truncTotal 3 f = c.equation := A.property.2.1
      have good : GoodConicCoordinate c.form (LinearMap.proj 0) := A.property.2.2
      have nd' : ¬ c.IsDoubleLine := good_coordinate_excludes_double_line good
      apply bounded_of_unique_point k f c tan nd'
      intro p hp
      obtain ⟨(z : PrimeSpectrum (surfaceChart k f)),rfl⟩ := singular_in_good_chart k f c tan 0 good p hp
      have through := (first_chart_over k f z).mp hp.1
      have nz := c.planeConic_ne_zero_of_nondouble nd'
      obtain ⟨r,s,G,next,center,e,chart,tangent,_,nextGood⟩ := nondouble_singular_successor k f c tan nz nd' z through hp.2
      obtain ⟨_,r',s',center',rad,_⟩ := nondouble_singular_exceptional_point k f c tan nz nd' z through hp.2
      have dirs : r = r' ∧ s = s' := centerAt_injective k (center.symm.trans center')
      obtain ⟨rfl,rfl⟩ := dirs
      let B : GoodModel k M := ⟨⟨G,next⟩,closed f A.property.1 _ hp G e,tangent,nextGood⟩
      obtain ⟨n,depth⟩ := ih B ⟨_,_,rad,chart⟩
      exact ⟨G,n,e,depth⟩
  apply bounded_of_unique_point k F q initial nd
  intro p hp
  obtain ⟨_,_,_,G,next,e,_,tangent,good⟩ := nondouble_successor_on_fiber k F q initial nd p hp
  obtain ⟨n,depth⟩ := bounded ⟨⟨G,next⟩,closed F hF _ hp G e,tangent,good⟩
  exact ⟨G,n,e,depth⟩

end Resolution.Lipman.FormalPointChart
