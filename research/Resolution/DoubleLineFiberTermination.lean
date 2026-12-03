import research.Resolution.DoubleLineFiberDescent

/-! A uniform bound on the depth of the double-line case over the full
exceptional fibers of a family of normal point blowups. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry IsLocalRing MvPowerSeries
universe u
variable (k : Type u) [Field k]

/-- After blowing up F once, each singular point has a nondouble completed
equation, or one of its normalized double-line presentations takes at most
n more blowups. At depth zero all singular points must already be nondouble. -/
def DoubleLineDepthLE : ℕ → Series k → Prop
  | 0, F => ∀ p, SingularOnFiber k F p →
      HasNondoubleConic ((affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p)
  | n+1, F => ∀ p, SingularOnFiber k F p →
      let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p
      HasNondoubleConic L ∨ ∃ (v : Option k) (G : Series k), IsDoubleLineStep k F G v ∧
        truncTotal 3 G = (MvPolynomial.X 2)^2 ∧
        Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface k G) ∧ DoubleLineDepthLE n G

private theorem double_line_depth_succ (n : ℕ) (F : Series k) (h : DoubleLineDepthLE k n F) :
    DoubleLineDepthLE k (n+1) F := by
  induction n generalizing F with
  | zero => exact fun p hp => Or.inl (h p hp)
  | succ n ih =>
    intro p hp
    exact (h p hp).imp_right fun ⟨v,G,step,norm,e,depth⟩ => ⟨v,G,step,norm,e,ih G depth⟩

private theorem wellFounded_double_line_steps (M : Set (Series k))
    (initial : ∀ F ∈ M, truncTotal 3 F = (MvPolynomial.X 2)^2)
    (nz : ∀ F ∈ M, exceptionalCubic k F ≠ 0)
    (domains : ∀ F ∈ M, IsDomain (Surface k F)) (normal : ∀ F ∈ M, IsIntegrallyClosed (Surface k F)) :
    WellFounded (fun G F : M => ∃ v, IsDoubleLineStep k F.val G.val v) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,hf⟩
  choose v steps using hf
  let := normal _ (f 3).property
  exact no_infinite_double_line_sequence k (fun i => (f i).val) v (fun i => initial _ (f i).property)
    (nz _ (f 0).property) (nz _ (f 1).property) (fun i => domains _ (f (i+3)).property) steps

/-- In a family closed under normalized double-line transforms, if the
formal surfaces and their first blowup charts are normal domains, every
starting surface has a single finite depth bound valid at all singular
points on all its exceptional fibers. -/
theorem bounded_double_line_fibers [PerfectField k] (M : Set (Series k))
    (initial : ∀ F ∈ M, truncTotal 3 F = (MvPolynomial.X 2)^2)
    (normal : ∀ F ∈ M, IsDomain (Surface k F) ∧ IsIntegrallyClosed (Surface k F) ∧
      IsDomain (surfaceChart k F) ∧ IsIntegrallyClosed (surfaceChart k F))
    (stable : ∀ F ∈ M, ∀ (v : Option k) (G : Series k), IsDoubleLineStep k F G v →
      truncTotal 3 G = (MvPolynomial.X 2)^2 → G ∈ M) :
    ∀ F ∈ M, ∃ n, DoubleLineDepthLE k n F := by
  classical
  have nz (F : Series k) (h : F ∈ M) : exceptionalCubic k F ≠ 0 := by
    let := (normal F h).2.2.1
    let := (normal F h).2.2.2
    exact canonical_cubic_nonzero k F (initial F h)
  have wf := wellFounded_double_line_steps k M initial nz (fun F h => (normal F h).1) (fun F h => (normal F h).2.1)
  suffices all : ∀ A : M, ∃ n, DoubleLineDepthLE k n A.val by
    exact fun F h => all ⟨F,h⟩
  intro A
  induction A using wf.induction with
  | h A ih =>
    let F := A.val
    have hm : F ∈ M := A.property
    let := (normal F hm).2.2.1
    let := (normal F hm).2.2.2
    obtain ⟨_,_,points,exactPoints,_,_⟩ := finite_singular_double_line_fiber k F (initial F hm)
    have localBound (p : points) : ∃ n : ℕ,
        let L := (affineBlowUp (surfaceCenterIdeal k F)).presheaf.stalk p.val
        HasNondoubleConic L ∨ ∃ (v : Option k) (G : Series k), IsDoubleLineStep k F G v ∧
          truncTotal 3 G = (MvPolynomial.X 2)^2 ∧
          Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* Surface k G) ∧ DoubleLineDepthLE k n G := by
      have hp := (exactPoints p.val).mp p.property
      rcases singular_fiber_leaves_or_normalizes k F (initial F hm) p.val hp with exit | ⟨v,G,step,tangent,e⟩
      · exact ⟨0,Or.inl exit⟩
      · have hG := stable F hm v G step tangent
        obtain ⟨n,depth⟩ := ih ⟨G,hG⟩ ⟨v,step⟩
        exact ⟨n,Or.inr ⟨v,G,step,tangent,e,depth⟩⟩
    choose n hn using localBound
    let N := Finset.univ.sup n
    refine ⟨N+1,?_⟩
    intro p hp
    let z : points := ⟨p,(exactPoints p).mpr hp⟩
    have le : n z ≤ N := Finset.le_sup (f := n) (Finset.mem_univ z)
    refine (hn z).imp_right fun ⟨v,G,step,tangent,e,depth⟩ => ⟨v,G,step,tangent,e,?_⟩
    exact Nat.le_induction depth (fun m _ => double_line_depth_succ k m G) N le

end Resolution.Lipman.FormalPointChart
