import research.Resolution.PureExceptionalSuccessor
import research.Resolution.ProjectedOrdinateLattice

/-! Termination of repeated residue-field extensions in the pure
ordinary and signed point sequences of Cossart–Piltant §6. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries

/-- An infinite sequence of prepared pure equations with the same
two-boundary projection height reaches beta ≤ max(0,1-pe), or all
sufficiently late exceptional points have residue degree one and the
ordinate is constant. The only step hypothesis is the divided and
translated chart identity over the new field. -/
theorem pure_point_sequence_descent (p : ℕ) [Fact p.Prime] (K : ℕ → Type*) [∀ i, Field (K i)]
    [∀ i, CharP (K i) p] [∀ i, PerfectField (K i)] (F : (i : ℕ) → MvPowerSeries (Fin 3) (K i))
    (q : ℕ → ℕ) (step : ∀ i, IsPurePointSuccessor p (F i) (F (i+1)) (q i))
    (ord : ∀ i, (p:ℕ∞) ≤ (F i).order) (clean : ∀ i v, coeff (p • v) (F i)=0)
    (D e : ℝ) (d : ℕ → ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (height : ∃ h : ℤ, (p:ℝ)*e=h)
    (trans : ∀ i, d (i+1)=D+d i+e-1)
    (axis : ∀ i x, x ∈ polyhedron p 0 (F i) → d i ≤ x 1)
    (total : ∀ i x, x ∈ polyhedron p 0 (F i) → D+d i+e ≤ x 0+x 1+x 2)
    (slice : ∀ i, ∃ x ∈ polyhedron p 0 (F i), x 0<D) :
    let P := fun i => projectedRegion (polyhedron p 0 (F i)) D (d i) e
    let β := fun i => sInf (faceOrdinates (P i) (sInf (Prod.fst '' P i)))
    (∃ i, β i ≤ max 0 (1-p*e)) ∨ ∃ j, ∀ i ≥ j, β i=β j ∧ q i=1 := by
  intro P β
  by_cases small : ∃ i, β i ≤ max 0 (1-p*e)
  · exact Or.inl small
  right
  have large (i : ℕ) : max 0 (1-p*e)<β i := lt_of_not_ge (fun h => small ⟨i,h⟩)
  have nn (i) : 0 ≤ β i := (le_max_left _ _).trans (large i).le
  have positive (i) : 1<p*e+β i := by linarith only [(le_max_right 0 (1-p*e)).trans_lt (large i)]
  have along (i) : β (i+1) ≤ β i ∧ (1<q i → β (i+1)<β i) := by
    have next (x) (hx : x ∈ polyhedron p 0 (F (i+1))) := total (i+1) x hx
    have transition := pure_successor_beta p (F i) (F (i+1)) (q i) (step i) (clean i) (clean (i+1))
      (ord i) D (d i) e integral (axis i) (total i) (slice i) (by simpa only [← trans i] using next)
    dsimp only [β,P]
    rw [trans i]
    exact ⟨transition.2.1,fun ext => transition.2.2 ext (nn i) (positive i)⟩
  obtain ⟨N,hn⟩ := integral
  obtain ⟨j,frozen⟩ := projected_ordinate_sequence_stabilizes p N (Fact.out : p.Prime).one_lt K (fun _ => 0) F
    (fun _ => D) d (fun _ => e) (fun _ => ⟨N,le_rfl,hn⟩) (fun _ => height) axis total slice nn (fun i => (along i).1)
  refine ⟨j,fun i ji => ⟨frozen i ji,?_⟩⟩
  have later : β (i+1)=β i := (frozen (i+1) (by omega)).trans (frozen i ji).symm
  have irrdeg : 0<q i := by
    obtain ⟨_,P,irr,_,eq,_⟩ := step i
    exact eq ▸ irr.natDegree_pos
  by_contra! diff
  have drop := (along i).2 (by omega)
  linarith only [drop,later]

/-- Infinitely many nontrivial residue extensions force the integer invariant
gamma to one in either of the two projections. -/
theorem pure_point_sequence_reaches_gamma_one (p : ℕ) [Fact p.Prime] (K : ℕ → Type*) [∀ i, Field (K i)]
    [∀ i, CharP (K i) p] [∀ i, PerfectField (K i)] (F : (i : ℕ) → MvPowerSeries (Fin 3) (K i))
    (q : ℕ → ℕ) (step : ∀ i, IsPurePointSuccessor p (F i) (F (i+1)) (q i))
    (ord : ∀ i, (p:ℕ∞) ≤ (F i).order) (clean : ∀ i v, coeff (p • v) (F i)=0)
    (D e : ℝ) (d : ℕ → ℝ) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (height : ∃ h : ℤ, (p:ℝ)*e=h)
    (trans : ∀ i, d (i+1)=D+d i+e-1)
    (axis : ∀ i x, x ∈ polyhedron p 0 (F i) → d i ≤ x 1)
    (total : ∀ i x, x ∈ polyhedron p 0 (F i) → D+d i+e ≤ x 0+x 1+x 2)
    (slice : ∀ i, ∃ x ∈ polyhedron p 0 (F i), x 0<D)
    (growth : ∀ j, ∃ i ≥ j, 1 < q i) :
    let P := fun i => projectedRegion (polyhedron p 0 (F i)) D (d i) e
    let β := fun i => sInf (faceOrdinates (P i) (sInf (Prod.fst '' P i)))
    ∃ i, (e=0 → max 1 ⌈β i⌉₊=1) ∧ (e=1/(p:ℝ) → 1+⌊β i⌋₊=1) := by
  intro P β
  have pos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  rcases pure_point_sequence_descent p K F q step ord clean D e d integral height trans axis total slice with hit | ⟨j,tail⟩
  · obtain ⟨i,hi⟩ := hit
    change β i ≤ max 0 (1-p*e) at hi
    refine ⟨i,fun he => ?_,fun he => ?_⟩
    · have h : β i ≤ 1 := by simpa [he] using hi
      exact max_eq_left ((Nat.ceil_le).mpr (by simpa using h))
    · have h : β i ≤ 0 := by simpa [he,pos.ne'] using hi
      rw [Nat.floor_of_nonpos h,add_zero]
  · obtain ⟨i,ji,large⟩ := growth j
    exact False.elim ((ne_of_gt large) (tail i ji).2)

end Resolution.ArtinSchreier
