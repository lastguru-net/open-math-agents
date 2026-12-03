import research.Resolution.FormalDoubleLineTransitions

/-! Control of the chart parameter along sequences of persistent double lines.
After three transitions, every remaining double-line point lies in the chart
where the first parameter is exceptional. -/

noncomputable section
namespace Resolution.Lipman.FormalPointChart
open AlgebraicGeometry MvPowerSeries
universe u
variable (k : Type u) [Field k]

/-- At infinity the roles of the first two parameters are exchanged. -/
def directionEquation (F : Series k) : Option k → Series k
  | none => oppositeEquation k F
  | some _ => F

/-- A point blowup with a second double line, followed by the shift which
normalizes the new equation. Its direction is a projective line coordinate. -/
def IsDoubleLineStep (F G : Series k) (v : Option k) : Prop :=
  ∃ (H : Series k) (q : TernaryConicCoefficients k) (s : k),
    formalBlowupSubstitution k (shear k (v.getD 0) 0 (directionEquation k F v)) = X 0^2*H ∧
    truncTotal 3 H = q.equation ∧ q.IsDoubleLine ∧ G = shear k 0 s H

private theorem finite_step_square {F H : Series k} (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (r : k) (chart : formalBlowupSubstitution k (shear k r 0 F) = X 0^2*H)
    (q : TernaryConicCoefficients k) (tangent : truncTotal 3 H = q.equation) (double : q.IsDoubleLine) :
    (Polynomial.X-Polynomial.C r)^2 ∣ exceptionalCubic k F := by
  obtain ⟨b,c,eq⟩ := canonical_cubic_chart k F initial
  obtain ⟨rt,mt⟩ := formal_double_line_multiple_root k _ b c r eq chart q tangent double
  exact square_factor k _ r rt mt

private theorem quadratic_step {F G : Series k} {v : Option k} (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (deg : (exceptionalCubic k F).natDegree = 2) (step : IsDoubleLineStep k F G v) :
    (∃ r, v = some r) ∧ (exceptionalCubic k G).natDegree = 2 := by
  obtain ⟨H,q,s,chart,tangent,double,rfl⟩ := step
  cases v with
  | none =>
    have zero := (double_at_infinity k initial chart q tangent double).2
    have nz : exceptionalCubic k F ≠ 0 := fun h => by simp [h] at deg
    exact False.elim (Polynomial.leadingCoeff_ne_zero.mpr nz
      (by change (exceptionalCubic k F).coeff _ = 0; rw [deg]; exact zero))
  | some r =>
    obtain ⟨b,c,eq⟩ := canonical_cubic_chart k F initial
    have sq := finite_step_square k initial r chart q tangent double
    exact ⟨⟨r,rfl⟩,(persistent_quadratic_cubic k _ b c r s eq chart deg sq).1⟩

private theorem low_degree_step_at_infinity {F G : Series k} {v : Option k}
    (initial : truncTotal 3 F = (MvPolynomial.X 2)^2) (nz : exceptionalCubic k F ≠ 0)
    (low : (exceptionalCubic k F).natDegree ≤ 1) (step : IsDoubleLineStep k F G v) : v = none := by
  cases v with
  | none => rfl
  | some r =>
    obtain ⟨H,q,_,chart,tangent,double,_⟩ := step
    exact False.elim (finite_nondouble_of_degree_le_one k initial nz low r chart q tangent double)

private theorem linear_step {F G : Series k} {v : Option k} (initial : truncTotal 3 F = (MvPolynomial.X 2)^2)
    (deg : (exceptionalCubic k F).natDegree = 1) (step : IsDoubleLineStep k F G v) :
    (exceptionalCubic k G).natDegree = 2 := by
  have nz : exceptionalCubic k F ≠ 0 := fun h => by simp [h] at deg
  obtain rfl := low_degree_step_at_infinity k initial nz deg.le step
  obtain ⟨H,q,s,chart,_,_,rfl⟩ := step
  exact linear_at_infinity_enters_quadratic k initial deg chart s

/-- Starting with any nonzero exceptional cubic, three successive persistent
double lines give a quadratic exceptional cubic. -/
theorem three_double_line_steps {F G J M : Series k} {v w u : Option k}
    (f : truncTotal 3 F = (MvPolynomial.X 2)^2) (g : truncTotal 3 G = (MvPolynomial.X 2)^2)
    (j : truncTotal 3 J = (MvPolynomial.X 2)^2) (nf : exceptionalCubic k F ≠ 0) (ng : exceptionalCubic k G ≠ 0)
    (first : IsDoubleLineStep k F G v) (second : IsDoubleLineStep k G J w) (third : IsDoubleLineStep k J M u) :
    (exceptionalCubic k M).natDegree = 2 := by
  let A := directionEquation k F v
  have fa : truncTotal 3 A = (MvPolynomial.X 2)^2 := by
    cases v with
    | none => exact opposite_double_line_tangent k F f
    | some r => exact f
  have na : exceptionalCubic k A ≠ 0 := by
    cases v with
    | some r => exact nf
    | none =>
      change (conePlane (truncTotal 4 (oppositeEquation k F))).coeff 3 ≠ 0
      rw [opposite_exceptional_cubic]
      intro h
      exact nf (by simpa using congrArg (Polynomial.reflect 3) h)
  let r := v.getD 0
  obtain ⟨H,q,s,chart,tangent,double,rfl⟩ := first
  change formalBlowupSubstitution k (shear k r 0 A) = X 0^2*H at chart
  by_cases cube : (Polynomial.X-Polynomial.C r)^3 ∣ exceptionalCubic k A
  · have low := triple_root_drops_degree k fa r s cube chart
    by_cases linear : (exceptionalCubic k (shear k 0 s H)).natDegree = 1
    · exact (quadratic_step k j (linear_step k g linear second) third).2
    · have eq : (exceptionalCubic k (shear k 0 s H)).natDegree = 0 := by omega
      obtain rfl := low_degree_step_at_infinity k g ng low second
      obtain ⟨J',_,t,chart',_,_,rfl⟩ := second
      exact linear_step k j (consecutive_triples_give_linear k fa na r s t cube chart g eq chart' j) third
  · obtain ⟨b,c,pres⟩ := canonical_cubic_chart k A fa
    have sq := finite_step_square k fa r chart q tangent double
    have qdeg := exact_double_root_enters_quadratic k _ b c r s pres chart sq cube
    exact (quadratic_step k j (quadratic_step k g qdeg second).2 third).2

/-- The nonvanishing needed to stabilize the exceptional coordinate is confined
to the first two cubics. Every subsequent transition preserves the quadratic case. -/
theorem persistent_double_line_sequence_of_two_cubics (F : ℕ → Series k) (v : ℕ → Option k)
    (initial : ∀ n, truncTotal 3 (F n) = (MvPolynomial.X 2)^2)
    (first : exceptionalCubic k (F 0) ≠ 0) (second : exceptionalCubic k (F 1) ≠ 0)
    (step : ∀ n, IsDoubleLineStep k (F n) (F (n+1)) (v n)) :
    ∀ n ≥ 3, (exceptionalCubic k (F n)).natDegree = 2 ∧ ∃ r : k, v n = some r := by
  intro n hn
  have deg : (exceptionalCubic k (F n)).natDegree = 2 := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact three_double_line_steps k (initial 0) (initial 1) (initial 2) first second (step 0) (step 1) (step 2)
    | succ i _ ih => exact (quadratic_step k (initial i) ih (step i)).2
  exact ⟨deg,(quadratic_step k (initial n) deg (step n)).1⟩

/-- Every sequence of actual formal chart transitions with persistent double
lines has a fixed exceptional parameter from the third step on. Normality of
the charts supplies the nonvanishing needed even over finite fields. -/
theorem persistent_double_line_sequence (F : ℕ → Series k) (v : ℕ → Option k)
    (initial : ∀ n, truncTotal 3 (F n) = (MvPolynomial.X 2)^2)
    (domain : ∀ n, IsDomain (surfaceChart k (F n)))
    (normal : ∀ n, IsIntegrallyClosed (surfaceChart k (F n)))
    (step : ∀ n, IsDoubleLineStep k (F n) (F (n+1)) (v n)) :
    ∀ n ≥ 3, (exceptionalCubic k (F n)).natDegree = 2 ∧ ∃ r : k, v n = some r := by
  have nz (n : ℕ) : exceptionalCubic k (F n) ≠ 0 := by
    let := domain n
    let := normal n
    exact canonical_cubic_nonzero k _ (initial n)
  exact persistent_double_line_sequence_of_two_cubics k F v initial (nz 0) (nz 1) step

end Resolution.Lipman.FormalPointChart
