import research.Resolution.PersistentPointBranch

/-! Local reduction of every positive p-divisible prepared order, using
point and curve charts where the ordinate is divided by the corresponding
exceptional power. The conclusion bounds the prepared order of the
coefficient in every geometric direction. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries PointTransform
universe u v
variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- At each point blowup all geometric directions except the selected
rational point improve. At the last blowup every geometric direction improves. -/
inductive FiniteDividedPointImprovement (m : ℕ) (j : Fin 3) : TernarySeries k → Prop
  | last (f : TernarySeries k) (all : AtDividedDirections.{u,v} p m f (fun _ _ _ _ => False)) :
      FiniteDividedPointImprovement m j f
  | next (f h : TernarySeries k) (b : Fin 3 → k)
      (step : subst (pointVariable j b) (prepared p f) = X j^m*h)
      (childOrder : (prepared p h).order = m)
      (unique : AtDividedDirections.{u,v} p m f (fun _ _ φ v =>
        v j ≠ 0 ∧ ∀ i, v i = v j*φ (direction j b i)))
      (child : FiniteDividedPointImprovement m j h) : FiniteDividedPointImprovement m j f

/-- A smooth formal curve where division at weight m exists on both
normal charts and lowers prepared order in every geometric direction. -/
def DividedCurveCoordinates (m : ℕ) (f : TernarySeries k) (j : Fin 3)
    (e : TernarySeries k ≃ₐ[k] TernarySeries k) : Prop :=
  let h := prepared p (e f)
  CenterOrderAtLeast (other j) m h ∧
    ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K] (φ : k →+* K) (i l : Fin 3),
      i ≠ j → l ≠ j → i ≠ l → ∀ v : Fin 3 → K, ∃ g : TernarySeries K,
        subst (centerVariable {i} l v) (map φ h) = X l^m*g ∧ (prepared p g).order < m

/-- At every p-divisible prepared order the possible persistent point
is unique. A finite succession of point charts or a single formally
smooth curve in the initial base lowers that order in every direction. -/
theorem divisible_order_point_or_curve {m : ℕ} (hm : p ∣ m) (f : TernarySeries k) (ord : (prepared p f).order = m) :
    (∃ j, FiniteDividedPointImprovement.{u,v} p m j f) ∨ (∃ j e, DividedCurveCoordinates.{u,v} p m f j e) := by
  classical
  obtain ⟨j,contains⟩ := exists_divisible_chart.{u,v} p hm f ord
  by_cases done : FiniteDividedPointImprovement.{u,v} p m j f
  · exact Or.inl ⟨j,done⟩
  right
  let Z := {g : TernarySeries k // (prepared p g).order = m ∧
    AtDividedDirections.{u,v} p m g (fun _ _ _ v => v j ≠ 0) ∧ ¬ FiniteDividedPointImprovement.{u,v} p m j g}
  have advance (z : Z) : ∃ (b : Fin 3 → k) (h : Z),
      subst (pointVariable j b) (prepared p z.val) = X j^m*h.val := by
    obtain terminal | ⟨b,h,step,ho,pl,only⟩ := divisible_chart_step.{u,v} p hm z.val z.2.1 j z.2.2.1
    · exact False.elim (z.2.2.2 (.last _ terminal))
    have avoid : ¬ FiniteDividedPointImprovement.{u,v} p m j h := fun finished =>
      z.2.2.2 (.next _ _ b step ho only finished)
    exact ⟨b,⟨h,ho,transverse_contains_divided.{u,v} p hm h ho j pl,avoid⟩,step⟩
  choose directionAt child step using advance
  let path (n : ℕ) : Z := Nat.rec (⟨f,ord,contains,done⟩ : Z) (fun _ z => child z) n
  let a (n : ℕ) := directionAt (path n)
  let F (n : ℕ) := (path n).val
  let T (_ : ℕ) : TernarySeries k := 0
  have pull (n : ℕ) : subst (pointVariable j (a n)) (prepared p (F n)) = X j^m*(F (n+1)+(T n)^p) := by
    simpa only [T,zero_pow (Fact.out : p.Prime).ne_zero,add_zero] using step (path n)
  let e := branchEquiv (other j) j (Finset.notMem_erase _ _) (tails a 0)
  refine ⟨j,e,divided_run_curve_center p hm j a F T pull,?_⟩
  intro K _ _ _ φ
  exact (divisible_point_run_improves p hm φ j a F T ord pull).2

end Resolution.Inseparable
