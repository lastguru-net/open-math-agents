import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-! Descent for the two possible coordinate corners of a three-boundary
point blowup. On a lattice, the horizontal and vertical endpoint gaps
bound the number of steps before the support has a common minimum. -/
noncomputable section
namespace Resolution.ArtinSchreier

/-- The two ordinary points obtained by using the second or third parameter
as the exceptional parameter, in the fixed order of the transverse axes. -/
inductive BoundaryChart
  | second
  | third
  deriving DecidableEq

namespace BoundaryChart

/-- The linear part of the action on projected exponents. The affine shift
is common to all exponents and so does not enter the integer gap. -/
def shear {α : Type*} [Add α] (chart : BoundaryChart) (u : α × α) : α × α :=
  match chart with
  | .third => (u.1,u.1+u.2)
  | .second => (u.1+u.2,u.2)

end BoundaryChart

variable {ι : Type*}

/-- The family has a point minimizing both coordinates simultaneously. -/
def hasCornerMinimum (h : ι → ℕ × ℕ) : Prop := ∃ j, ∀ t, h j ≤ h t

private def leftEndpoint (h : ι → ℕ × ℕ) : ℕ × ℕ :=
  let x := sInf (Set.range (fun t => (h t).1))
  (x,sInf {y | ∃ t, h t=(x,y)})

private def swapAxes (h : ι → ℕ × ℕ) (i : ι) := (h i).swap

private theorem left_fst_le (h : ι → ℕ × ℕ) (i : ι) : (leftEndpoint h).1 ≤ (h i).1 :=
  Nat.sInf_le ⟨i,rfl⟩

private theorem left_snd_le (h : ι → ℕ × ℕ) (i : ι) (first : (h i).1=(leftEndpoint h).1) :
    (leftEndpoint h).2 ≤ (h i).2 := Nat.sInf_le ⟨i,Prod.ext first rfl⟩

private theorem left_mem [Nonempty ι] (h : ι → ℕ × ℕ) : ∃ i, h i=leftEndpoint h := by
  have ne : (Set.range (fun i => (h i).1)).Nonempty := Set.range_nonempty _
  obtain ⟨i,eq⟩ := Nat.sInf_mem ne
  have first : (h i).1=(leftEndpoint h).1 := eq
  have ys : ({y | ∃ t, h t=((leftEndpoint h).1,y)} : Set ℕ).Nonempty := ⟨(h i).2,i,Prod.ext first rfl⟩
  exact Nat.sInf_mem ys

/-- Sum of the vertical gap above the lowest ordinate and the horizontal
gap to the right of the smallest abscissa, in lattice units. -/
def boundaryCornerGap (h : ι → ℕ × ℕ) : ℕ :=
  (leftEndpoint h).2-(leftEndpoint (swapAxes h)).1 +
  ((leftEndpoint (swapAxes h)).2-(leftEndpoint h).1)

private theorem gap_swap (h : ι → ℕ × ℕ) : boundaryCornerGap (swapAxes h) = boundaryCornerGap h := by
  unfold boundaryCornerGap
  rw [show swapAxes (swapAxes h)=h from rfl,Nat.add_comm]

private theorem minimum_of_gap_zero [Nonempty ι] (h : ι → ℕ × ℕ) (zero : boundaryCornerGap h=0) : hasCornerMinimum h := by
  obtain ⟨i,eq⟩ := left_mem h
  refine ⟨i,fun j => ⟨eq ▸ left_fst_le h j,?_⟩⟩
  have lo := left_fst_le (swapAxes h) j
  change (leftEndpoint (swapAxes h)).1 ≤ (h j).2 at lo
  rw [eq]
  unfold boundaryCornerGap at zero
  omega

private theorem left_after_third [Nonempty ι] (h : ι → ℕ × ℕ) :
    leftEndpoint (BoundaryChart.third.shear ∘ h) =
      ((leftEndpoint h).1,(leftEndpoint h).1+(leftEndpoint h).2) := by
  let h' := BoundaryChart.third.shear ∘ h
  obtain ⟨i,hi⟩ := left_mem h
  obtain ⟨j,hj⟩ := left_mem h'
  have lo := left_fst_le h j
  have hi' := left_fst_le h' i
  have first : (leftEndpoint h').1=(leftEndpoint h).1 := by
    have a := congrArg Prod.fst hj
    change (h j).1 = (leftEndpoint h').1 at a
    have b : (h i).1 = (leftEndpoint h).1 := congrArg Prod.fst hi
    change (leftEndpoint h').1 ≤ (h i).1 at hi'
    omega
  have back := left_snd_le h j ((congrArg Prod.fst hj).trans first)
  have forth := left_snd_le h' i ((congrArg Prod.fst hi).trans first.symm)
  change (leftEndpoint h').2 ≤ (h i).1+(h i).2 at forth
  have atj : (h j).1+(h j).2 = (leftEndpoint h').2 := congrArg Prod.snd hj
  have atj₁ : (h j).1=(leftEndpoint h).1 := (congrArg Prod.fst hj).trans first
  rw [hi] at forth
  exact Prod.ext first (by change (leftEndpoint h').2 = _; omega)

private theorem third_gap_drop [Nonempty ι] (h : ι → ℕ × ℕ) (unresolved : ¬ hasCornerMinimum h) :
    boundaryCornerGap (BoundaryChart.third.shear ∘ h) < boundaryCornerGap h := by
  let h' := BoundaryChart.third.shear ∘ h
  obtain ⟨j,hj⟩ := left_mem (swapAxes h')
  obtain ⟨i,hi⟩ := left_mem (swapAxes h)
  let L := leftEndpoint h
  let B := leftEndpoint (swapAxes h)
  let N := leftEndpoint (swapAxes h')
  have j₁ : (h j).1=N.2 := congrArg Prod.snd hj
  have j₂ : (h j).1+(h j).2=N.1 := congrArg Prod.fst hj
  have i₁ : (h i).1=B.2 := congrArg Prod.snd hi
  have i₂ : (h i).2=B.1 := congrArg Prod.fst hi
  have lj : L.1 ≤ (h j).1 := left_fst_le h j
  have bj : B.1 ≤ (h j).2 := left_fst_le (swapAxes h) j
  have shortest : N.1 ≤ (h i).1+(h i).2 := left_fst_le (swapAxes h') i
  have strict : L.1+B.1 < N.1 := by
    by_contra! small
    have x : (h j).1=L.1 := by omega
    have y : (h j).2=B.1 := by omega
    apply unresolved
    exact ⟨j,fun t => ⟨x ▸ left_fst_le h t,y ▸ left_fst_le (swapAxes h) t⟩⟩
  obtain ⟨k,hk⟩ := left_mem h
  have leftSum : N.1 ≤ (h k).1+(h k).2 := left_fst_le (swapAxes h') k
  rw [hk] at leftSum
  change N.1 ≤ L.1+L.2 at leftSum
  unfold boundaryCornerGap
  rw [left_after_third]
  change L.1+L.2-N.1+(N.2-L.1) < L.2-B.1+(B.2-L.1)
  omega

/-- Each choice of corner lowers the gap until a common minimum appears. -/
theorem boundary_corner_gap_drop [Nonempty ι] (h : ι → ℕ × ℕ) (chart : BoundaryChart) (unresolved : ¬ hasCornerMinimum h) :
    boundaryCornerGap (chart.shear ∘ h) < boundaryCornerGap h := by
  cases chart with
  | third => exact third_gap_drop h unresolved
  | second =>
    have still : ¬ hasCornerMinimum (swapAxes h) := fun ⟨j,hit⟩ =>
      unresolved ⟨j,fun t => ⟨(hit t).2,(hit t).1⟩⟩
    have drop := third_gap_drop (swapAxes h) still
    rw [← gap_swap (BoundaryChart.second.shear ∘ h),← gap_swap h]
    have symm : swapAxes (BoundaryChart.second.shear ∘ h) = BoundaryChart.third.shear ∘ swapAxes h := by
      funext j
      change ((h j).2,(h j).1+(h j).2) = ((h j).2,(h j).2+(h j).1)
      rw [Nat.add_comm]
    rw [symm]
    exact drop

/-- Sequence of lattice supports for arbitrary choices of the two charts. -/
def boundaryCornerTrace (h : ι → ℕ × ℕ) (charts : ℕ → BoundaryChart) : ℕ → ι → ℕ × ℕ
  | 0 => h
  | n+1 => (charts n).shear ∘ boundaryCornerTrace h charts n

private theorem minimum_after_shear (h : ι → ℕ × ℕ) (chart : BoundaryChart) :
    hasCornerMinimum h → hasCornerMinimum (chart.shear ∘ h) := by
  rintro ⟨i,hi⟩
  refine ⟨i,fun j => ?_⟩
  cases chart
  · exact ⟨add_le_add (hi j).1 (hi j).2,(hi j).2⟩
  · exact ⟨(hi j).1,add_le_add (hi j).1 (hi j).2⟩

/-- The initial endpoint gap bounds the number of consecutive coordinate
corner blowups, in any order, before the support has a common minimum. -/
theorem boundary_corner_termination [Nonempty ι] (h : ι → ℕ × ℕ) (charts : ℕ → BoundaryChart) (n : ℕ)
    (enough : boundaryCornerGap h ≤ n) : hasCornerMinimum (boundaryCornerTrace h charts n) := by
  have steps (s : ℕ) : hasCornerMinimum (boundaryCornerTrace h charts s) ∨
      boundaryCornerGap (boundaryCornerTrace h charts s)+s ≤ boundaryCornerGap h := by
    induction s with
    | zero => exact Or.inr (Nat.le_refl _)
    | succ j ih =>
      by_cases done : hasCornerMinimum (boundaryCornerTrace h charts j)
      · exact Or.inl (minimum_after_shear _ (charts j) done)
      · have old := ih.resolve_left done
        have drop := boundary_corner_gap_drop _ (charts j) done
        right
        change boundaryCornerGap ((charts j).shear ∘ boundaryCornerTrace h charts j)+(j+1) ≤ _
        omega
  rcases steps n with win | left
  · exact win
  · exact minimum_of_gap_zero _ (by omega)

end Resolution.ArtinSchreier
