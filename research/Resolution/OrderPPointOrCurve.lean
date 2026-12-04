import research.Resolution.PersistentPointBranch

/-! Local multiplicity improvement for purely inseparable threefold
hypersurfaces whose prepared coefficient has order exactly p.
Either finitely many point blowups suffice or a smooth formal curve in
the original base gives improvement in one blowup. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries PointTransform IsLocalRing
universe u v
variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- At each point blowup all geometric directions except the selected
rational point improve. At the last blowup every geometric direction improves. -/
inductive FinitePointImprovement (j : Fin 3) : TernarySeries k → Prop
  | last (f : TernarySeries k) (all : AtPersistentDirections.{u,v} p f (fun _ _ _ _ => False)) :
      FinitePointImprovement j f
  | next (f h : TernarySeries k) (b : Fin 3 → k)
      (step : subst (pointVariable j b) (prepared p f) = X j^p*h)
      (childOrder : (prepared p h).order = p)
      (unique : AtPersistentDirections.{u,v} p f (fun _ _ φ v =>
        v j ≠ 0 ∧ ∀ i, v i = v j*φ (direction j b i)))
      (child : FinitePointImprovement j h) : FinitePointImprovement j f

/-- The center is a smooth formal coordinate curve after a single base
parameter change over k. It is equimultiple in the transformed equation,
and every direction on its two base charts lowers the actual ambient order. -/
def ImprovingCurveCoordinates (f : TernarySeries k) (j : Fin 3) (e : TernarySeries k ≃ₐ[k] TernarySeries k) : Prop :=
    let h := prepared p (e f)
    CenterOrderAtLeast (other j) p h ∧
      ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K] (φ : k →+* K)
        (i l : Fin 3), i ≠ j → l ≠ j → i ≠ l → ∀ v : Fin 3 → K,
        ∃ g : TernarySeries K, subst (centerVariable {i} l v) (map φ h) = X l^p*g ∧
          (prepared p g).order < p ∧ ∀ b : TernarySeries K,
            let A := TernarySeries K
            let Q := LocalPolynomialOrder.center (maximalIdeal A) b
            algebraMap (Polynomial A) (Localization.AtPrime Q) (ArtinSchreier.coverPolynomial p 0 g) ∉
              maximalIdeal (Localization.AtPrime Q)^p

/-- A formal parameter change and a smooth curve that improve every
geometric direction. -/
def FormalCurveImprovement (f : TernarySeries k) : Prop :=
  ∃ j e, ImprovingCurveCoordinates.{u,v} p f j e

/-- No assumption about a pre-existing chart sequence is needed. Every
such formal germ admits finite geometric point improvement or a single
improving curve blowup, in arbitrary prime characteristic. -/
theorem order_p_point_or_curve (f : TernarySeries k) (ord : (prepared p f).order = p) :
    (∃ j, FinitePointImprovement.{u,v} p j f) ∨ FormalCurveImprovement.{u,v} p f := by
  classical
  obtain ⟨j,contains⟩ := exists_persistent_chart.{u,v} p f ord
  by_cases done : FinitePointImprovement.{u,v} p j f
  · exact Or.inl ⟨j,done⟩
  right
  let Z := {g : TernarySeries k // (prepared p g).order = p ∧
    AtPersistentDirections.{u,v} p g (fun _ _ _ v => v j ≠ 0) ∧ ¬ FinitePointImprovement.{u,v} p j g}
  have advance (z : Z) : ∃ (b : Fin 3 → k) (h : Z),
      subst (pointVariable j b) (prepared p z.val) = X j^p*h.val := by
    obtain terminal | ⟨b,h,step,ho,pl,only⟩ := persistent_chart_step.{u,v} p z.val z.2.1 j z.2.2.1
    · exact False.elim (z.2.2.2 (.last _ terminal))
    have avoid : ¬ FinitePointImprovement.{u,v} p j h := fun finished =>
      z.2.2.2 (.next _ _ b step ho only finished)
    exact ⟨b,⟨h,ho,transverse_contains.{u,v} p h ho j pl,avoid⟩,step⟩
  choose directionAt child step using advance
  let path (n : ℕ) : Z := Nat.rec (⟨f,ord,contains,done⟩ : Z) (fun _ z => child z) n
  let a (n : ℕ) := directionAt (path n)
  let F (n : ℕ) := (path n).val
  let T (_ : ℕ) : TernarySeries k := 0
  have pull (n : ℕ) : subst (pointVariable j (a n)) (prepared p (F n)) = X j^p*(F (n+1)+(T n)^p) := by
    simpa only [T,zero_pow (Fact.out : p.Prime).ne_zero,add_zero] using step (path n)
  let e := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a 0)
  refine ⟨j,e,point_run_cover_center p j a F T pull,?_⟩
  intro K _ _ _ φ
  exact (order_p_point_run_improves p φ j a F T ord pull).2

end Resolution.Inseparable
