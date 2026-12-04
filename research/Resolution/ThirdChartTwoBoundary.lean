import research.Resolution.LocalCoefficientPolygon

/-! The two-boundary to three-boundary transition in Cossart–Piltant
Proposition 6.13 and the equality case of Remark 6.14. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable

private theorem third_chart_gamma_arithmetic (C β W : ℝ) (nonnegative : 0 ≤ W)
    (left : W ≤ C) (right : W ≤ β-C) :
    1+⌊W⌋₊ ≤ max 1 ⌈β⌉₊ ∧
      (2 ≤ max 1 ⌈β⌉₊ → max 1 ⌈β⌉₊ ≤ 1+⌊W⌋₊ → max 1 ⌈β⌉₊ = 2 ∧ β = 2 ∧ C = 1) := by
  let g := max 1 ⌈β⌉₊
  have half := Nat.floor_le nonnegative
  have upper : β ≤ (g:ℝ) := (Nat.le_ceil β).trans (Nat.cast_le.mpr (le_max_right _ _))
  have twice : 2*⌊W⌋₊ ≤ g := by
    exact_mod_cast (show 2*(⌊W⌋₊:ℝ) ≤ (g:ℝ) by linarith)
  have min : 1 ≤ g := le_max_left _ _
  constructor
  · change 1+⌊W⌋₊ ≤ g
    omega
  · intro hi eq
    change 2 ≤ g at hi
    change g ≤ 1+⌊W⌋₊ at eq
    have ge : g=2 := by omega
    have n : ⌊W⌋₊=1 := by omega
    rw [n,Nat.cast_one] at half
    rw [ge,Nat.cast_ofNat] at upper
    exact ⟨ge,by linarith,by linarith⟩

/-- The shear formula and both endpoint bounds remain valid when old
ordinates can be negative. Only the first coordinate needs a lower bound. -/
theorem signed_third_chart_image {P Q : Set (ℝ × ℝ)}
    (image : ∀ w, w ∈ Q ↔ ∃ u ∈ P, u.1 ≤ w.1 ∧ u.1+u.2-1 ≤ w.2)
    (nonneg : ∀ u ∈ P, 0 ≤ u.1) (v : ℝ × ℝ) (mem : v ∈ P)
    (minSum : ∀ u ∈ P, v.1+v.2 ≤ u.1+u.2)
    (section_ne : (faceOrdinates P (sInf (Prod.fst '' P))).Nonempty) :
    let A := sInf (Prod.fst '' P)
    let C := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' P)-A
    let β := sInf (faceOrdinates P A)
    sInf (Prod.fst '' Q)=A ∧ sInf (Prod.snd '' Q)=v.1+v.2-1 ∧
      sInf (faceOrdinates Q A)=A+β-1 ∧ 0 ≤ projectedWidth Q ∧
      projectedWidth Q ≤ min (C-v.2) (β-C) := by
  intro A C β
  let B := v.1+v.2
  have face : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' P) B := ⟨⟨v,mem,rfl⟩,by
    rintro _ ⟨u,hu,rfl⟩; exact minSum u hu⟩
  have cval : C = B-A := by dsimp only [C]; rw [face.csInf_eq]
  have first (u) (hu : u ∈ P) : A ≤ u.1 := by
    exact csInf_le ⟨0,by rintro _ ⟨z,hz,rfl⟩; exact (nonneg z hz)⟩ ⟨u,hu,rfl⟩
  obtain ⟨a1,a2,nq,shrink⟩ := width_after_point_image_signed image nonneg v mem minSum
  have lw : projectedWidth Q ≤ C-v.2 := by rw [cval]; dsimp [B]; linarith only [shrink]
  let Y := faceOrdinates P A
  let Z := faceOrdinates Q A
  have lift (y) (hy : y ∈ Y) : A+y-1 ∈ Z := (image _).mpr ⟨(A,y),hy,le_rfl,le_rfl⟩
  have lower : A+β-1 ∈ lowerBounds Z := by
    rintro y hz
    obtain ⟨u,hu,small,ord⟩ := (image (A,y)).mp hz
    have coord : u.1 = A := le_antisymm small (first u hu)
    have um : u.2 ∈ Y := by change (A,u.2) ∈ P; rw [← coord]; exact hu
    have bet := csInf_le (show BddBelow Y from ⟨B-A,fun y hy => by have le := minSum (A,y) hy; change B ≤ A+y at le; linarith⟩) um
    change u.1+u.2-1 ≤ y at ord
    linarith
  have neY : Y.Nonempty := section_ne
  obtain ⟨y0,hy0⟩ := neY
  have newβ : sInf Z = A+β-1 := by
    refine le_antisymm ?_ (le_csInf ⟨_,lift y0 hy0⟩ lower)
    suffices h : sInf Z-A+1 ≤ β by linarith
    apply le_csInf section_ne
    intro y hy
    linarith only [csInf_le ⟨_,lower⟩ (lift y hy)]
  have lowSum : B-1 ∈ lowerBounds ((fun u : ℝ × ℝ => u.1+u.2) '' Q) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨u,hu,h1,h2⟩ := (image z).mp hz
    linarith only [minSum u hu,h1,h2,(nonneg u hu),show B=v.1+v.2 from rfl]
  have rwid : projectedWidth Q ≤ β-C := by
    suffices h : projectedWidth Q+C ≤ β by linarith
    apply le_csInf section_ne
    intro y hy
    have z := csInf_le ⟨_,lowSum⟩ (show A+(A+y-1) ∈ (fun u : ℝ × ℝ => u.1+u.2) '' Q from
      ⟨(A,A+y-1),lift y hy,rfl⟩)
    unfold projectedWidth
    rw [a1,a2,cval]
    change _-A-(B-1)+(B-A) ≤ y
    linarith only [z]
  exact ⟨a1,a2,newβ,nq,le_min lw rwid⟩

private theorem case_one_image {P Q : Set (ℝ × ℝ)}
    (image : ∀ w, w ∈ Q ↔ ∃ u ∈ P, u.1 ≤ w.1 ∧ u.1+u.2-1 ≤ w.2)
    (nonneg : ∀ u ∈ P, 0 ≤ u.1 ∧ 0 ≤ u.2) (v : ℝ × ℝ) (mem : v ∈ P)
    (minSum : ∀ u ∈ P, v.1+v.2 ≤ u.1+u.2)
    (section_ne : (faceOrdinates P (sInf (Prod.fst '' P))).Nonempty) :
    let A := sInf (Prod.fst '' P)
    let A₃ := sInf (Prod.snd '' P)
    let C := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' P)-A
    let β := sInf (faceOrdinates P A)
    sInf (faceOrdinates Q A) = A+β-1 ∧ projectedWidth Q ≤ min (C-A₃) (β-C) ∧
      1+⌊projectedWidth Q⌋₊ ≤ max 1 ⌈β⌉₊ ∧
      (2 ≤ max 1 ⌈β⌉₊ → max 1 ⌈β⌉₊ ≤ 1+⌊projectedWidth Q⌋₊ →
        max 1 ⌈β⌉₊ = 2 ∧ β = 2 ∧ C = 1) := by
  intro A A₃ C β
  obtain ⟨_,_,vert,nn,cap⟩ := signed_third_chart_image image (fun u hu => (nonneg u hu).1) v mem minSum section_ne
  have cut : 0 ≤ v.2 := (nonneg v mem).2
  have lower : BddBelow (Prod.snd '' P) := ⟨0,by rintro _ ⟨u,hu,rfl⟩; exact (nonneg u hu).2⟩
  have ord : A₃ ≤ v.2 := csInf_le lower (Set.mem_image_of_mem Prod.snd mem)
  have lhs : projectedWidth Q ≤ C-v.2 := cap.trans (min_le_left _ _)
  have rhs : projectedWidth Q ≤ β-C := cap.trans (min_le_right _ _)
  exact ⟨vert,le_min (by linarith only [lhs,ord]) rhs,third_chart_gamma_arithmetic C β _ nn (by linarith only [lhs,cut]) rhs⟩

/-- The first projected coordinate on a nonempty slice is attained. -/
theorem first_ordinate_section_nonempty {k : Type*} [Field k] (p : ℕ)
    (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lower : ∀ x ∈ polyhedron p M F, d ≤ x 1) (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d e
    (faceOrdinates P (sInf (Prod.fst '' P))).Nonempty := by
  intro P
  obtain ⟨x,hx,small,_,least,_⟩ := weighted_projected_slope_attained p M F D d 0 le_rfl
    (by simpa using lower) slice
  let u := ((x 1-d)/(D-x 0),(x 2-e)/(D-x 0))
  have mem : u ∈ P := ⟨x,hx,small,le_rfl,le_rfl⟩
  have low : IsLeast (Prod.fst '' P) u.1 := by
    refine ⟨⟨u,mem,rfl⟩,?_⟩
    rintro _ ⟨z,⟨t,ht,lt,h1,_⟩,rfl⟩
    have done := least.2 (show weightedProjectedSlope D d 0 t ∈ _ from ⟨t,ht,lt,rfl⟩)
    exact (show u.1 ≤ (t 1-d)/(D-t 0) by simpa [u,weightedProjectedSlope] using done).trans h1
  exact ⟨u.2,low.csInf_eq ▸ mem⟩

/-- The minimum coordinate sum on the projected region is realized by a point. -/
theorem projected_sum_witness {k : Type*} [Field k] (p : ℕ)
    (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2) (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d e
    ∃ v ∈ P, ∀ u ∈ P, v.1+v.2 ≤ u.1+u.2 := by
  intro P
  obtain ⟨x,hx,lt,_,least,_⟩ := projected_slope_attained p M F D (d+e)
    (fun y hy => add_le_add (bounds y hy).1 (bounds y hy).2) slice
  let v := ((x 1-d)/(D-x 0),(x 2-e)/(D-x 0))
  have vm : v ∈ P := ⟨x,hx,lt,le_rfl,le_rfl⟩
  have sum (z : Fin 3 → ℝ) : projectedSlope D (d+e) z = (z 1-d)/(D-z 0)+(z 2-e)/(D-z 0) := by
    unfold projectedSlope; rw [← add_div]; ring
  refine ⟨v,vm,?_⟩
  rintro u ⟨y,hy,ly,h1,h2⟩
  have h := least.2 (show projectedSlope D (d+e) y ∈ _ from ⟨y,hy,ly,rfl⟩)
  rw [sum x,sum y] at h
  exact h.trans (add_le_add h1 h2)

/-- In the actual third blowup chart a transition from two to three
boundary components strictly lowers gamma whenever the old gamma exceeds
two. Equality at an old gamma at least two forces beta=2 and C=1. -/
theorem two_boundary_third_chart {k : Type*} [Field k] (p : ℕ) (hp : 1 < p)
    (M F M' F' : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lin : subst (chartVariable {0,1} 2) M = X 2^(p-1)*M')
    (con : subst (chartVariable {0,1} 2) F = X 2^p*F')
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2 ∧ D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d e
    let Q := projectedRegion (polyhedron p M' F') D d (D+d+e-1)
    let A := sInf (Prod.fst '' P)
    let A₃ := sInf (Prod.snd '' P)
    let C := sInf ((fun u : ℝ × ℝ => u.1+u.2) '' P)-A
    let β := sInf (faceOrdinates P A)
    sInf (faceOrdinates Q A) = A+β-1 ∧ projectedWidth Q ≤ min (C-A₃) (β-C) ∧
      1+⌊projectedWidth Q⌋₊ ≤ max 1 ⌈β⌉₊ ∧
      (2 ≤ max 1 ⌈β⌉₊ → max 1 ⌈β⌉₊ ≤ 1+⌊projectedWidth Q⌋₊ →
        max 1 ⌈β⌉₊ = 2 ∧ β = 2 ∧ C = 1) := by
  intro P Q A A₃ C β
  have nonempty := first_ordinate_section_nonempty p M F D d e (fun x hx => (bounds x hx).1) slice
  have law := projected_region_point_transform p hp M F M' F' D d e lin con
    (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2.2)
  obtain ⟨v,hv,least⟩ := projected_sum_witness p M F D d e (fun x hx => ⟨(bounds x hx).1,(bounds x hx).2.1⟩) slice
  exact case_one_image law (fun u hu => projectedRegion_nonnegative (fun x hx => ⟨(bounds x hx).1,(bounds x hx).2.1⟩) hu)
    v hv least nonempty

end Resolution.ArtinSchreier
