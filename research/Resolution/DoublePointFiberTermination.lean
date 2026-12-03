import research.Resolution.DoubleLineFiberTermination
import research.Resolution.NondoubleFiberTermination

/-! Combine termination for the two kinds of tangent cones, retaining the
actual completed stalks and allowing a change of residue field. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u

private theorem regular_fibers_of_finite_locus (k : Type u) [Field k] (F : Series k)
    (points : Finset (affineBlowUp (surfaceCenterIdeal k F))) (locus : ∀ p, p ∈ points ↔ SingularOnFiber k F p)
    (children : ∀ p, SingularOnFiber k F p →
      let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
      ∃ (n : ℕ) (K : Type u) (_ : Field K) (G : Series K),
        Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface K G) ∧ RegularFormalFibers n K G) :
    ∃ n, RegularFormalFibers n k F := by
  classical
  let n (p : points) := (children p.val ((locus p.val).mp p.property)).choose
  let N := Finset.univ.sup n
  refine ⟨N+1,fun p hp => ?_⟩
  let z : points := ⟨p,(locus p).mpr hp⟩
  obtain ⟨K,_,G,e,depth⟩ := (children z.val ((locus z.val).mp z.property)).choose_spec
  have le : n z ≤ N := Finset.le_sup (f := n) (Finset.mem_univ z)
  exact ⟨K,inferInstance,G,e,Nat.le_induction depth (fun m _ => RegularFormalFibers.succ m K G) N le⟩

/-- For a normalized double-line hypersurface over a perfect field, all
exceptional formal branches reach regular stalks with one finite depth bound
if the local family stays normal, its double-line charts are normal, and the
family contains the completed local models of its singular blowup points. -/
theorem regular_fibers_of_double_line
    (models : ∀ (K : Type u) [Field K], Set (Series K))
    (normal : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K,
      IsDomain (Surface K F) ∧ IsIntegrallyClosed (Surface K F))
    (chartNormal : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K,
      truncTotal 3 F = (MvPolynomial.X 2)^2 → IsDomain (surfaceChart K F) ∧ IsIntegrallyClosed (surfaceChart K F))
    (closed : ∀ (K : Type u) [Field K] [PerfectField K], ∀ F ∈ models K, ∀ p, SingularOnFiber K F p →
      let L := (affineBlowUp (surfaceCenterIdeal K F)).presheaf.stalk p
      ∀ (K' : Type u) [Field K'] [PerfectField K'] (G : Series K'),
        Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface K' G) → G ∈ models K')
    (k : Type u) [Field k] [PerfectField k] (F : Series k) (hF : F ∈ models k)
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) : ∃ n, RegularFormalFibers n k F := by
  let D : Set (Series k) := {f | f ∈ models k ∧ truncTotal 3 f = (MvPolynomial.X 2)^2}
  have nz (f : Series k) (hf : f ∈ D) : exceptionalCubic k f ≠ 0 := by
    let := (chartNormal k f hf.1 hf.2).1
    let := (chartNormal k f hf.1 hf.2).2
    exact canonical_cubic_nonzero k f hf.2
  have wf := wellFounded_double_line_steps k D (fun _ h => h.2) nz
    (fun f h => (normal k f h.1).1) (fun f h => (normal k f h.1).2)
  suffices all : ∀ A : D, ∃ n, RegularFormalFibers n k A.val by exact all ⟨F,hF,initial⟩
  intro A
  induction A using wf.induction with
  | h A ih =>
    let f := A.val
    have hm : f ∈ models k := A.property.1
    have tan : truncTotal 3 f = (MvPolynomial.X 2)^2 := A.property.2
    let := (chartNormal k f hm tan).1
    let := (chartNormal k f hm tan).2
    obtain ⟨_,_,points,locus,_,_⟩ := finite_singular_double_line_fiber k f tan
    apply regular_fibers_of_finite_locus k f points locus
    intro p hp
    rcases singular_fiber_alternative_over_perfect_field k f tan p hp with ⟨K,_,_,G,q,e,tangent,_,nd⟩ | ⟨v,G,step,tangent,e⟩
    · have hG := closed k f hm p hp K G e
      have stable : ClosedUnderFiberCompletions K (models K) := fun g hg z hz H eq =>
        closed K g hg z hz K H eq
      obtain ⟨n,regular⟩ := regular_fibers_of_nondouble K (models K) (normal K) stable G hG q tangent nd
      exact ⟨n,K,inferInstance,G,e,regular⟩
    · let B : D := ⟨G,closed k f hm p hp k G e,tangent⟩
      obtain ⟨n,regular⟩ := ih B ⟨v,step⟩
      exact ⟨n,k,inferInstance,G,e,regular⟩

end Resolution.Lipman.FormalPointChart
