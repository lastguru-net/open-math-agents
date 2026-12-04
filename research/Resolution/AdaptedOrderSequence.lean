import research.Resolution.AdaptedOrderResidueExtension

/-! Finite successions of purely inseparable point blowups, allowing the
residue field to grow at each center. A residual order jump forces the
adapted order to stay constant throughout the whole intervening sequence. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries Resolution.PointTransform
universe u
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable (p : ℕ) [Fact p.Prime]

theorem formalOmega_bounds {k : Type*} [Field k] [CharP k p] [PerfectField k]
    (E : Finset σ) (f : MvPowerSeries σ k) :
    formalOmega p E f ≤ formalResidualOrder p E f ∧ formalResidualOrder p E f ≤ formalOmega p E f+1 := by
  classical
  let r := formalResidualOrder p E f
  let active := ∃ i ∉ E, MvPolynomial.pderiv i (initialPolynomial (prepared p f)) ≠ 0
  change (if active then r-1 else r) ≤ r ∧ r ≤ (if active then r-1 else r)+1
  by_cases h : active
  · rw [if_pos h]
    exact ⟨tsub_le_self,le_tsub_add⟩
  · simp [h]

/-- A point chart, together with its residue extension, exceptional
divisor and arbitrary cleaning translation in the target. -/
def IsFormalPointStep {k K : Type u} [Field k] [Field K] [CharP k p] [PerfectField k]
    [DecidableEq K] (E F : Finset σ) (f : MvPowerSeries σ k) (g : MvPowerSeries σ K) : Prop :=
  ∃ (φ : k →+* K) (j : σ) (a : σ → K) (t : MvPowerSeries σ K) (m : ℕ),
    (prepared p f).order = m ∧ p ≤ m ∧ F = Singularity.blowupDivisor E j a ∧
      subst (pointVariable j a) (map φ (prepared p f)) = X j^p*(g+t^p)

variable {K : ℕ → Type u} [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, PerfectField (K i)]
    [∀ i, DecidableEq (K i)] (E : ℕ → Finset σ) (f : ∀ i, MvPowerSeries σ (K i))

/-- On any finite interval of point blowups, the adapted order does not
increase and the total residual order rise is at most one, independently
of the length of the interval. -/
theorem point_sequence_bounds {N : ℕ}
    (steps : ∀ i < N, IsFormalPointStep p (E i) (E (i+1)) (f i) (f (i+1))) {i j : ℕ}
    (ij : i ≤ j) (last : j ≤ N) :
    formalOmega p (E j) (f j) ≤ formalOmega p (E i) (f i) ∧
    formalResidualOrder p (E j) (f j) ≤ formalResidualOrder p (E i) (f i)+1 := by
  have mono : formalOmega p (E j) (f j) ≤ formalOmega p (E i) (f i) := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ h _ ih =>
      obtain ⟨φ,c,a,t,m,ord,perm,bdry,chart⟩ := steps h (by omega)
      rw [bdry]
      exact (formalOmega_pointChart_extension φ p _ c a _ _ t m ord perm chart).trans (ih (by omega))
  exact ⟨mono,(formalOmega_bounds p (E j) (f j)).2.trans
    (add_le_add_left (mono.trans (formalOmega_bounds p (E i) (f i)).1) 1)⟩

/-- If the residual order has risen between two centers then the
adapted order at *every* intermediate center equals the initial residual
order. This prohibits a second rise above the initial order plus one. -/
theorem adapted_order_of_residual_jump {N : ℕ}
    (steps : ∀ i < N, IsFormalPointStep p (E i) (E (i+1)) (f i) (f (i+1))) {i t j : ℕ}
    (it : i ≤ t) (tj : t ≤ j) (last : j ≤ N)
    (jump : formalResidualOrder p (E i) (f i) < formalResidualOrder p (E j) (f j)) :
    formalOmega p (E t) (f t) = formalResidualOrder p (E i) (f i) ∧
    formalResidualOrder p (E j) (f j) = formalResidualOrder p (E i) (f i)+1 := by
  have old := (point_sequence_bounds p E f steps it (tj.trans last)).1
  have new := (point_sequence_bounds p E f steps tj last).1
  have lo := (formalOmega_bounds p (E i) (f i)).1
  have hi := (formalOmega_bounds p (E j) (f j)).2
  generalize formalResidualOrder p (E i) (f i) = a at *
  generalize formalResidualOrder p (E j) (f j) = b at *
  generalize formalOmega p (E j) (f j) = x at *
  generalize formalOmega p (E t) (f t) = y at *
  generalize formalOmega p (E i) (f i) = z at *
  enat_to_nat
  omega

/-- In an infinite sequence of admissible point charts the adapted order
eventually stabilizes. Thereafter the residual order takes at most two
adjacent values, even if the residue fields continue to grow. -/
theorem eventual_adapted_plateau
    (steps : ∀ i, IsFormalPointStep p (E i) (E (i+1)) (f i) (f (i+1))) :
    ∃ N : ℕ, ∀ j ≥ N, formalOmega p (E j) (f j) = formalOmega p (E N) (f N) ∧
      (formalResidualOrder p (E j) (f j) = formalOmega p (E N) (f N) ∨
       formalResidualOrder p (E j) (f j) = formalOmega p (E N) (f N)+1) := by
  let w (i : ℕ) := formalOmega p (E i) (f i)
  obtain ⟨v,⟨N,rfl⟩,low⟩ := wellFounded_lt.has_min (Set.range w) ⟨_,0,rfl⟩
  refine ⟨N,fun j hj => ?_⟩
  have eq : w j = w N := le_antisymm
    (point_sequence_bounds p E f (N := j) (fun i _ => steps i) hj le_rfl).1
    (le_of_not_gt (low _ ⟨j,rfl⟩))
  refine ⟨eq,?_⟩
  have ⟨lower,upper⟩ := formalOmega_bounds p (E j) (f j)
  change w j ≤ _ at lower
  change _ ≤ w j+1 at upper
  rw [eq] at lower upper
  change _ = w N ∨ _ = w N+1
  generalize formalResidualOrder p (E j) (f j) = a at *
  generalize w N = b at *
  enat_to_nat <;> first | trivial | omega

end Resolution.Inseparable
