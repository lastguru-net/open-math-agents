import research.Resolution.SmallAbscissaTransitions

/-! Gamma-one point sequences satisfying Cossart–Piltant (6.39), allowing
arbitrary switches of boundary type. At low projection height the entire
sequence must stop preserving its prepared data. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem Step.preserves_offset {s t : BoundaryPoint p} {D : ℝ} {q : ℕ} (h : s.Step t D q)
    (src : s.Prepared D) (integral : ∃ N : ℕ, (p:ℝ)*D=N) (offset : ∃ z : ℤ, (p:ℝ)*s.d=z) :
    ∃ z : ℤ, (p:ℝ)*t.d=z := by
  have exceptional (d : (t.d:ℝ)=D+s.d+s.e-1) : ∃ z : ℤ, (p:ℝ)*t.d=z := by
    obtain ⟨N,hn⟩ := integral
    obtain ⟨z,hz⟩ := src.offset
    refine ⟨N+z-p,?_⟩
    rw [d]; push_cast
    linear_combination hn+hz
  cases tt : t.three with
  | false => rw [Step,if_neg (by simp [tt])] at h; exact exceptional h.1
  | true =>
    rw [Step,if_pos tt] at h
    obtain ⟨c,_,off,_⟩ := h
    have d := congrArg Prod.fst off
    cases c with
    | second => exact exceptional d
    | third => exact (show (t.d:ℝ)=s.d from d).symm ▸ offset

omit [Fact p.Prime] in
private theorem SmallAbscissa.exhausted {s : BoundaryPoint p} {D : ℝ} (h : s.SmallAbscissa D)
    (src : s.Prepared D) (corner : s.three=true) : s.CurvesExhausted D := by
  intro c shift _
  have bound := shift _ src.left_vertex.2
  cases c with
  | second => exact (not_lt_of_ge bound.1 h.1)
  | third => exact (not_lt_of_ge bound.2 (h.2 corner))

private theorem frequently_two (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets) (small : ∀ i, (s i).SmallAbscissa D) (a : ℕ) :
    ∃ n, (s (a+n)).three=false := by
  by_contra! h
  have corner (i : ℕ) : (s (a+i)).three=true := by simpa using h i
  apply not_infinite_corner_center_sequence (fun n => s (a+n)) D (fun n => prep _) (fun n => offsets _)
  intro n
  left
  refine ⟨(small _).exhausted (prep _) (corner n),?_⟩
  have data := step (a+n)
  have next : (s (a+n+1)).three=true := corner (n+1)
  rw [Step,if_pos next] at data
  obtain ⟨c,_,off,m,f,id,_,lin,con⟩ := data
  exact ⟨c,corner n,corner (n+1),off,m,f,id,lin,con⟩

/-- After (6.39) occurs at gamma one, switches between boundary types
eventually cease. The proof uses the actual chart equations, rather than a
hypothesis that restricts the sequence to a single boundary type. -/
theorem small_abscissa_eventually_two (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets) (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N)
    (one : ∀ i, (s i).gamma D=1) (initial : (s 0).SmallAbscissa D) :
    ∃ a, ∀ n, (s (a+n)).three=false ∧ (s (a+n)).abscissa D<1 := by
  have small (i : ℕ) : (s i).SmallAbscissa D := by
    induction i with
    | zero => exact initial
    | succ i ih => exact ((step i).small_abscissa (prep i) (prep _) integral (one i) ih).1
  have along (i) := ((step i).small_abscissa (prep i) (prep _) integral (one i) (small i)).2
  obtain ⟨b,two⟩ := frequently_two s D q step prep offsets small 0
  rw [Nat.zero_add] at two
  obtain ⟨N,hn⟩ := integral
  have grid (i : ℕ) : ∃ z : ℤ, (p:ℝ)*(s (b+i)).d=z := by
    induction i with
    | zero => exact (prep b).first_offset_integral two
    | succ i ih => exact (step _).preserves_offset (prep _) ⟨N,hn⟩ ih
  obtain ⟨j,frozen⟩ := discrete_ordinate_stabilizes (fun i => (s (b+i)).abscissa D)
    (p*N).factorial (Nat.factorial_pos _) (fun i => projected_abscissa_lattice p (Fact.out : p.Prime).one_lt N
      _ _ D (s (b+i)).d (s (b+i)).e ⟨N,le_rfl,hn⟩ (grid i) (prep _).axis (prep _).total (prep _).slice)
    (fun i => (prep _).left_vertex.1) (fun i => (along (b+i)).1)
  have constant (n : ℕ) : (s (b+j+n)).abscissa D=(s (b+j)).abscissa D := by
    simpa only [Nat.add_assoc] using frozen (j+n) (by omega)
  refine ⟨b+j,fun n => ⟨?_,(small _).1⟩⟩
  by_contra! failed
  have stays (k : ℕ) : (s (b+j+n+k)).three=true := by
    induction k with
    | zero => simpa using failed
    | succ k ih =>
      cases f : (s (b+j+n+(k+1))).three with
      | true => rfl
      | false =>
        have drop := (along (b+j+n+k)).2 ih f
        have prev := constant (n+k)
        have next := constant (n+k+1)
        simp only [← Nat.add_assoc] at prev next
        linarith
  obtain ⟨k,exit⟩ := frequently_two s D q step prep offsets small (b+j+n)
  simp [stays k] at exit

omit [Fact p.Prime] in
private theorem height_of_ordinary_tail (s : ℕ → BoundaryPoint p) (D : ℝ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets)
    (two : ∀ i, (s i).three=false) (ordinary : ∀ i, ((s i).e:ℝ)=0) : 1 ≤ D := by
  by_contra! low
  have eq (i : ℕ) : ((s i).d:ℝ)=(s 0).d-(i:ℝ)*(1-D) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := step i
      rw [Step,if_neg (by simp [two])] at h
      rw [h.1,ordinary i,ih]
      push_cast
      ring
  obtain ⟨n,large⟩ := exists_nat_gt (((s 0).d:ℝ)/(1-D))
  have too := (div_lt_iff₀ (sub_pos.mpr low)).mp large
  have nonneg : 0 ≤ ((s n).d:ℝ) := (offsets n).1
  linarith [eq n]

/-- At fixed primary data and gamma one, (6.39) forces an infinite
point-blowup sequence into ordinary two-component points of ordinate one.
Such a sequence requires D at least one, and has either abscissa zero or
residue degree one on the tail with a compatible arc through every chart. -/
theorem small_abscissa_zero_or_arc (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (offsets : ∀ i, 0 ≤ (s i).boundaryOffsets) (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N)
    (one : ∀ i, (s i).gamma D=1) (initial : (s 0).SmallAbscissa D) :
    1 ≤ D ∧ ∃ j, (∀ n, (s (j+n)).three=false ∧ ((s (j+n)).e:ℝ)=0 ∧ (s (j+n)).leftOrdinate D=1 ∧
      (s (j+n)).abscissa D=(s j).abscissa D) ∧
      ((s j).abscissa D=0 ∨ (∀ n, q (j+n)=1) ∧ HasBoundaryArcDiagram s (s j).equation.K) := by
  obtain ⟨a,off⟩ := small_abscissa_eventually_two s D q step prep offsets integral one initial
  obtain ⟨j,frozen,alt⟩ := two_boundary_gamma_one_integer_or_arc (fun i => s (a+i)) D (fun i => q (a+i))
    (fun i => step _) (fun i => prep _) (fun i => (off i).1) (fun i => one _) integral
  have plateau (n : ℕ) : (s (a+j+n)).three=false ∧ ((s (a+j+n)).e:ℝ)=0 ∧ (s (a+j+n)).leftOrdinate D=1 ∧
      (s (a+j+n)).abscissa D=(s (a+j)).abscissa D := by
    obtain ⟨h,e,b⟩ := frozen (j+n) (by omega)
    rw [Nat.add_assoc]
    exact ⟨(off _).1,e,b,h⟩
  have high := height_of_ordinary_tail (fun i => s (a+j+i)) D (fun i => q (a+j+i))
    (fun i => step _) (fun i => offsets _) (fun i => (plateau i).1) (fun i => (plateau i).2.1)
  refine ⟨by exact_mod_cast high,a+j,plateau,?_⟩
  rcases alt with ⟨z,h⟩|⟨degree,arc⟩
  · left
    have nonneg := (prep (a+j)).left_vertex.1
    have less := (off j).2
    change (s (a+j)).abscissa D=(z:ℝ) at h
    rw [h] at nonneg less ⊢
    have nn : 0 ≤ z := by exact_mod_cast nonneg
    have lt : z < 1 := by exact_mod_cast less
    exact_mod_cast (show z=0 by omega)
  · exact Or.inr ⟨fun n => by simpa only [Nat.add_assoc] using degree (j+n) (by omega),
      boundary_arc_diagram_of_suffix s D q step a arc⟩

end Resolution.ArtinSchreier.BoundaryPoint
