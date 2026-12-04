import research.Resolution.SignedBoundaryHeight

/-! The gamma-one or arc alternative for prepared purely inseparable covers
in both affine charts, with the rational-point type condition of
Cossart–Piltant Proposition 6.8(3). -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryPoint
open MvPowerSeries Resolution.Inseparable

variable {p : ℕ}

theorem Step.preserves_pure {s t : BoundaryPoint p} {D : ℝ} {q : ℕ} (h : s.Step t D q)
    (pure : s.equation.M=0) : t.equation.M=0 := by
  cases tt : t.three with
  | false =>
    simp only [Step,tt,Bool.false_eq_true,if_false] at h
    obtain ⟨_,h⟩ := h
    have line : IsMixedPointSuccessor p s.equation.M s.equation.F t.equation.M t.equation.F q := by
      cases ss : s.three with
      | false => rw [if_neg (by simp [ss])] at h; exact h.mixed
      | true => rw [if_pos ss] at h; exact h.mono (fun _ a => a.1)
    ext v
    rw [map_zero]
    by_contra active
    obtain ⟨w,hw,_⟩ := successor_linear_exponent p _ _ _ _ q line v active
    simp [pure] at hw
  | true =>
    rw [Step,if_pos tt] at h
    obtain ⟨c,_,_,m,f,id,_,lin,_⟩ := h
    rw [pure,← substAlgHom_apply (R := s.equation.K) (chart_hasSubst c.otherIndices c.exceptionalIndex),map_zero] at lin
    have xn : (X c.exceptionalIndex : MvPowerSeries (Fin 3) s.equation.K) ≠ 0 := by
      intro h
      have := congrArg (coeff (Finsupp.single c.exceptionalIndex 1)) h
      simp [coeff_X] at this
    have eq := congrArg (fun z : PointEquation p => z.M=0) id
    exact eq.mpr ((mul_eq_zero.mp lin.symm).resolve_left (pow_ne_zero _ xn))

/-- If gamma remains two throughout a pure sequence, the three-component
locus is eventually avoided. -/
theorem pure_gamma_two_eventually_two_boundary [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N) (pure : (s 0).equation.M=0) (two : ∀ i, (s i).gamma D=2)
    (rational : ∀ i, (s i).three=false → ((s i).e:ℝ)=0 → (s (i+1)).three=false → q i=1 → ((s (i+1)).e:ℝ)=0) :
    ∃ j, ∀ i ≥ j, (s i).three=false := by
  classical
  have zero (i) : (s i).equation.M=0 := by induction i with | zero => exact pure | succ i ih => exact (step i).preserves_pure ih
  have degree (i) := (step i).degree_one_of_gamma_two (prep i) (prep (i+1)) integral (two i) (two (i+1))
  by_contra infinite
  have uncontrolled (j : ℕ) : ¬ (s j).HasControlledOrdinate D := by
    intro start
    have control (n : ℕ) : (s (j+n)).HasControlledOrdinate D := by
      induction n with
      | zero => exact start
      | succ n ih =>
        exact controlled_ordinate_next (step (j+n)) (step (j+n+1)) (prep _) (prep _) (prep _) integral
          (zero _) (two _) (two _) (two _) (rational _) ih
    apply infinite
    refine ⟨j,fun i ji => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ji
    exact (control n).1
  have signed (j : ℕ) (off : (s j).three=false) : ((s j).e:ℝ)=1/p := by
    apply ((prep j).kind off).resolve_left
    intro ordinary
    have tail (n : ℕ) : (s (j+n)).three=false ∧ ((s (j+n)).e:ℝ)=0 := by
      induction n with
      | zero => exact ⟨off,ordinary⟩
      | succ n ih =>
        have away : (s (j+n+1)).three=false := by
          cases h : (s (j+n+1)).three with
          | false => rfl
          | true =>
            exact False.elim (uncontrolled _ (controlled_ordinate_after_entry (step (j+n)) (step (j+n+1)) (prep _)
              (prep _) (prep _) integral ih.1 h (two _) (two _) (two _) (Or.inl ih.2)))
        exact ⟨away,rational _ ih.1 ih.2 away (degree _)⟩
    apply infinite
    refine ⟨j,fun i ji => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ji
    exact (tail n).1
  have high (i : ℕ) (off : (s i).three=false) : 1<(s i).ordinate D := by
    have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    have h := signed i off
    have round : 1+⌊(s i).ordinate D⌋₊=2 := by
      simpa only [gamma,off,Bool.false_eq_true,if_false,pointChartGamma,if_neg (h.trans_ne (one_div_pos.mpr pp).ne'),ordinate] using two i
    have low := (Nat.one_le_floor_iff ((s i).ordinate D)).mp (by omega)
    exact lt_of_le_of_ne low (fun eq => uncontrolled i ⟨off,Or.inr ⟨h,eq.symm⟩⟩)
  have again (j : ℕ) : ∃ i ≥ j, (s i).three=false := by
    by_contra! h
    obtain ⟨i,_,one⟩ := corner_tail_reaches_one s D q step prep j (fun n hn => by simpa using h n hn)
    have := two i
    omega
  obtain ⟨N,dn⟩ := integral
  have grid (i : ℕ) (off : (s i).three=false) :=
    signed_ordinate_lattice (s i) D N dn (prep i) (signed i off) (high i off).le
  let V (n : ℕ) := ∃ i, (s i).three=false ∧ (N.factorial:ℝ)*(s i).ordinate D=n
  have existsVal : ∃ n, V n := by
    obtain ⟨i,_,off⟩ := again 0
    obtain ⟨n,eq⟩ := grid i off
    exact ⟨n,i,off,eq⟩
  obtain ⟨j,off,least⟩ := Nat.find_spec existsVal
  have low (i) (no : (s i).three=false) : (s j).boundaryHeight D ≤ (s i).boundaryHeight D := by
    obtain ⟨n,eq⟩ := grid i no
    have bound := Nat.find_min' existsVal (show V n from ⟨i,no,eq⟩)
    have realBound : (N.factorial:ℝ)*(s j).ordinate D ≤ (N.factorial:ℝ)*(s i).ordinate D := by
      rw [least,eq]; exact_mod_cast bound
    simpa only [boundaryHeight,off,no,Bool.false_eq_true,if_false] using
      le_of_mul_le_mul_left realBound (show 0<(N.factorial:ℝ) by exact_mod_cast Nat.factorial_pos N)
  have compare (i) := (step i).signed_boundary_height (prep i) (prep (i+1)) ⟨N,dn⟩ (two i) (two (i+1)) (signed i) (signed (i+1))
  have mono : Antitone (fun i => (s i).boundaryHeight D) := antitone_nat_of_succ_le (fun i => (compare i).1)
  have stay (n : ℕ) : (s (j+n)).three=false := by
    induction n with
    | zero => exact off
    | succ n ih =>
      cases h : (s (j+n+1)).three with
      | false => rfl
      | true =>
        have drop := (compare (j+n)).2 ih h (high _ ih)
        obtain ⟨i,hi,no⟩ := again (j+n+1)
        exact False.elim ((low i no).not_gt (((mono hi).trans_lt drop).trans_le (mono (Nat.le_add_right j n))))
  apply infinite
  refine ⟨j,fun i ji => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ji
  exact stay n

/-- For a prepared pure cover either gamma is eventually one, or a common
formal arc over a finite-stage residue field passes through the entire
eventual rational tail. Both ordinary corner charts and closed finite-chart
points of arbitrary residue degree are allowed. -/
theorem pure_gamma_one_or_arc_tail [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N) (pure : (s 0).equation.M=0)
    (rational : ∀ i, (s i).three=false → ((s i).e:ℝ)=0 → (s (i+1)).three=false → q i=1 → ((s (i+1)).e:ℝ)=0) :
    (∃ j, ∀ i ≥ j, (s i).gamma D=1) ∨ ∃ j,
      (∀ i ≥ j, (s i).three=false ∧ q i=1) ∧
        HasPointArcDiagram (fun n => (s (j+n)).equation) (s j).equation.K := by
  classical
  rcases gamma_le_two_or_arc_tail s D q step prep integral with ⟨j,small⟩|arc
  · have mono : Antitone (fun i => (s i).gamma D) := antitone_nat_of_succ_le
      (fun i => ((step i).gamma_descent (prep i) (prep (i+1)) integral).1)
    by_cases one : ∃ n ≥ j, (s n).gamma D=1
    · obtain ⟨n,_,h⟩ := one
      exact Or.inl ⟨n,fun i hi => le_antisymm ((mono hi).trans h.le) ((s i).gamma_pos D)⟩
    right
    have freeze (i : ℕ) (ji : j ≤ i) : (s i).gamma D=2 := by
      have neq : (s i).gamma D ≠ 1 := fun h => one ⟨i,ji,h⟩
      exact le_antisymm (small i ji)
        (Nat.succ_le_of_lt (lt_of_le_of_ne ((s i).gamma_pos D) (Ne.symm neq)))
    have pure' (i) : (s i).equation.M=0 := by
      induction i with | zero => exact pure | succ i ih => exact (step i).preserves_pure ih
    obtain ⟨k,off⟩ := pure_gamma_two_eventually_two_boundary (fun n => s (j+n)) D (fun n => q (j+n))
      (fun n => step (j+n)) (fun n => prep (j+n)) integral (pure' j) (fun n => freeze _ (by omega)) (fun n => rational (j+n))
    let m := j+k
    have outside (i) (mi : m ≤ i) : (s i).three=false := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le mi
      simpa only [m,Nat.add_assoc] using off (k+n) (by omega)
    have degree (i) (mi : m ≤ i) : q i=1 :=
      (step i).degree_one_of_gamma_two (prep i) (prep (i+1)) integral (freeze i (by dsimp [m] at mi; omega))
        (freeze (i+1) (by dsimp [m] at mi; omega))
    let eqs := fun n => (s (m+n)).equation
    let deg := fun n => q (m+n)
    have line (n : ℕ) : (eqs n).Step (eqs (n+1)) (deg n) := by
      have data := step (m+n)
      simp only [Step,outside (m+n) (by omega),outside (m+n+1) (by omega),Bool.false_eq_true,if_false] at data
      exact data.2
    exact ⟨m,fun i mi => ⟨outside i mi,degree i mi⟩,point_sequence_arc_diagram eqs deg line 0
      (point_equation_arc_of_degree_one eqs deg line 0 (fun n _ => degree (m+n) (by omega)))⟩
  · exact Or.inr arc

/-- For ordinary two-boundary projections the rational-point type condition
is automatic. There is still no restriction on visits to either coordinate corner. -/
theorem ordinary_pure_gamma_one_or_arc_tail [Fact p.Prime] (s : ℕ → BoundaryPoint p) (D : ℚ) (q : ℕ → ℕ)
    (step : ∀ i, (s i).Step (s (i+1)) D (q i)) (prep : ∀ i, (s i).Prepared D)
    (integral : ∃ N : ℕ, (p:ℝ)*(D:ℝ)=N) (pure : (s 0).equation.M=0)
    (ordinary : ∀ i, (s i).three=false → ((s i).e:ℝ)=0) :
    (∃ j, ∀ i ≥ j, (s i).gamma D=1) ∨ ∃ j,
      (∀ i ≥ j, (s i).three=false ∧ q i=1) ∧
        HasPointArcDiagram (fun n => (s (j+n)).equation) (s j).equation.K :=
  pure_gamma_one_or_arc_tail s D q step prep integral pure (fun i _ _ tt _ => ordinary (i+1) tt)

end Resolution.ArtinSchreier.BoundaryPoint
