import research.Resolution.SmallAbscissaSequence

/-! The residue degrees on the ordinary unit-ordinate tail. Two nontrivial
extensions have indices congruent modulo p. An exceptional tail at small
abscissa must also have projection height equal to an integer plus 1/p. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
variable {p : ℕ} [Fact p.Prime]

/-- At constant abscissa and ordinary ordinate one, any two indices of
nontrivial residue extensions differ by a multiple of the characteristic. -/
theorem ordinary_extensions_spaced (s : ℕ → BoundaryPoint p) (D : ℝ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (two : ∀ i, (s i).three=false) (e : ∀ i, ((s i).e:ℝ)=0) (beta : ∀ i, (s i).leftOrdinate D=1)
    (frozen : ∀ i, (s i).abscissa D=(s 0).abscissa D) (integral : ∃ N : ℕ, (p:ℝ)*D=N)
    (i r : ℕ) (ext : 1<q i) (ext' : 1<q (i+r)) : p ∣ r := by
  have move (j) : ((s (j+1)).d:ℝ)=(s j).d+(D-1) := by
    have h := step j
    rw [Step,if_neg (by simp [two])] at h
    rw [h.1,e]
    ring
  have translated (j n : ℕ) : ((s (j+n)).d:ℝ)=(s j).d+(n:ℝ)*(D-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show j+(n+1)=j+n+1 by omega,move (j+n),ih]
      push_cast
      ring
  obtain ⟨a,b,hd,first⟩ := (step i).ordinary_extension_congruences (two _) (two _) (prep _) (prep _) integral
    (e _) (e _) (beta _) (beta _) ext
  obtain ⟨_,b',_,last⟩ := (step (i+r)).ordinary_extension_congruences (two _) (two _) (prep _) (prep _) integral
    (e _) (e _) (beta _) (beta _) ext'
  rw [frozen] at first last
  have shift : ((s (i+r+1)).d:ℝ)=(s (i+1)).d+(r:ℝ)*(D-1) := by
    simpa only [show i+1+r=i+r+1 by omega] using translated (i+1) r
  rw [shift] at last
  have eq : (r:ℝ)=p*((b':ℝ)-b-r*(a-1:ℝ)) := by linear_combination last-first-(r:ℝ)*hd
  have divides : (p:ℤ) ∣ (r:ℤ) := ⟨(b':ℤ)-b-r*((a:ℤ)-1),by exact_mod_cast eq⟩
  exact_mod_cast divides

/-- After (6.39), an infinite gamma-one point sequence either yields an
arc over a finite-stage residue field or has a zero-abscissa tail at
height a+1/p, with residue extensions in a single congruence class. -/
theorem small_abscissa_residue_alternative (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets) (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N)
    (one : ∀ i, (s i).gamma D=1) (initial : (s 0).SmallAbscissa D) :
    1 ≤ D ∧ ∃ j, (∀ n, (s (j+n)).three=false ∧ ((s (j+n)).e:ℝ)=0 ∧ (s (j+n)).leftOrdinate D=1 ∧
        (s (j+n)).abscissa D=(s j).abscissa D) ∧
      (((∀ n, q (j+n)=1) ∧ HasBoundaryArcDiagram s (s j).equation.K) ∨
        ((s j).abscissa D=0 ∧ (∃ a : ℕ, (p:ℝ)*(D:ℝ)=p*a+1) ∧
           (∀ i r : ℕ, 1<q (j+i) → 1<q (j+i+r) → p ∣ r))) := by
  obtain ⟨high,j,stable,alt⟩ := small_abscissa_zero_or_arc s D q step prep offsets integral one initial
  refine ⟨high,j,stable,?_⟩
  rcases alt with zero|arc
  · have line (n) : (s (j+n)).equation.Step (s (j+n+1)).equation (q (j+n)) := by
      have h := step (j+n)
      simp only [Step,(stable n).1,show (s (j+n+1)).three=false from (stable (n+1)).1,Bool.false_eq_true,if_false] at h
      exact h.2
    by_cases nonrat : ∃ n, 1<q (j+n)
    · obtain ⟨n,ext⟩ := nonrat
      obtain ⟨a,_,hd,_⟩ := (step (j+n)).ordinary_extension_congruences (stable n).1 (stable (n+1)).1 (prep _) (prep _)
        integral (stable n).2.1 (stable (n+1)).2.1 (stable n).2.2.1 (stable (n+1)).2.2.1 ext
      refine Or.inr ⟨zero,⟨a,hd⟩,fun i r ext ext' => ?_⟩
      exact ordinary_extensions_spaced (fun n => s (j+n)) D (fun n => q (j+n)) (fun n => step _) (fun n => prep _)
        (fun n => (stable n).1) (fun n => (stable n).2.1) (fun n => (stable n).2.2.1) (fun n => (stable n).2.2.2)
        integral i r ext (by simpa only [Nat.add_assoc] using ext')
    · have degree (n) : q (j+n)=1 := by
        obtain ⟨_,_,P,irr,_,_,hp,_⟩ := (line n).mixed
        have pos := irr.natDegree_pos
        have h : ¬ 1<q (j+n) := fun ext => nonrat ⟨n,ext⟩
        omega
      refine Or.inl ⟨degree,boundary_arc_diagram_of_tail s D q step j ?_ ?_⟩
      · intro i hi
        obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
        exact (stable n).1
      · let eqs (n : ℕ) := (s (j+n)).equation
        let deg (n : ℕ) := q (j+n)
        exact point_sequence_arc_diagram eqs deg line 0 (point_equation_arc_of_degree_one eqs deg line 0 (fun n _ => degree n))
  · exact Or.inl arc

end Resolution.ArtinSchreier.BoundaryPoint
