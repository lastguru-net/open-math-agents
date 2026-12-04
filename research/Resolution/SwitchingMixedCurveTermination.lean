import research.Resolution.MovingCurveChart
import research.Resolution.PersistentCurveSwitch
import research.Resolution.CurveScalingObstruction

/-! Termination of rational curve blowups in the same transverse plane
with arbitrary switches between its two affine charts. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k

theorem rescale_mixed_chart {R : Type*} [CommRing R] (p : ℕ) (hp : p≠0) (h y u m f t : R) :
    h^p*((y*u)^p*(f+t^p-m*t)) =
      y^p*((h*u)^p*f+((h*u)*t)^p-((h*u)^(p-1)*m)*((h*u)*t)) := by
  have prod : ((h*u)^(p-1)*m)*((h*u)*t)=(h*u)^p*m*t := by
    rw [show ((h*u)^(p-1)*m)*((h*u)*t) = ((h*u)^(p-1)*(h*u))*m*t by ring,
      ← pow_succ,Nat.sub_one_add_one hp]
  rw [prod]; simp only [mul_pow]; ring

/-- An infinite sequence of chart choices in their overlaps forces a common scaling in the initial transverse ideal. -/
theorem curve_termination_in_overlap_of_no_scaling (p : ℕ) [Fact p.Prime] [CharP k p]
    (u v : ℕ → σ) (ne : u 0≠v 0) (a : ℕ → k)
    (moves : ∀ n, (u (n+1)=u n ∧ v (n+1)=v n) ∨ (u (n+1)=v n ∧ v (n+1)=u n ∧ a n≠0))
    (M F t : ℕ → S) (I : Ideal S) (xi : X (u 0) ∈ I) (xj : X (v 0) ∈ I)
    (excludes : NoMixedScalingOn p I (M 0) (F 0)) :
    ¬ (∀ n, curvePull (u (n+1)) (v (n+1)) (a n) (M n)=X (v (n+1))^(p-1)*M (n+1) ∧
      curvePull (u (n+1)) (v (n+1)) (a n) (F n)=X (v (n+1))^p*(F (n+1)+(t n)^p-M (n+1)*t n)) := by
  intro steps
  let i := u 0
  let j := v 0
  have axes (n : ℕ) : u n≠v n ∧ (i=u n ∨ i=v n) := by
    induction n with
    | zero => exact ⟨ne,Or.inl rfl⟩
    | succ n ih =>
      rcases moves n with same|sw
      · rwa [same.1,same.2]
      · rw [sw.1,sw.2.1]; exact ⟨ih.1.symm,ih.2.symm⟩
  have advance (n : ℕ) (q : CurveFrame k) : ∃ (c : k) (r : CurveFrame k),
      ∀ f : S, curvePull i j c (frameMap i j (u n) (v n) q f)=
        frameMap i j (u (n+1)) (v (n+1)) r (curvePull (u (n+1)) (v (n+1)) (a n) f) := by
    rcases moves n with same|sw
    · rw [same.1,same.2]
      exact exists_frame_square i j (u n) (v n) ne (axes n).1 (axes n).2 q false (a n) (by simp)
    · rw [sw.1,sw.2.1]
      exact exists_frame_square i j (u n) (v n) ne (axes n).1 (axes n).2 q true (a n) (fun _ => sw.2.2)
  choose c r squares using advance
  let q : ℕ → CurveFrame k := Nat.rec (CurveFrame.identity k) r
  let b n := c n (q n)
  let μ n := frameMap i j (u n) (v n) (q n)
  let π n := curvePull i j (b n)
  let scale n := curvePlane i j ((q (n+1)).exceptional:MvPowerSeries Bool k)
  let H : ℕ → S := Nat.rec 1 (fun n h => π n h*scale n)
  have square (n : ℕ) (g : S) : π n (μ n g)=μ (n+1) (curvePull (u (n+1)) (v (n+1)) (a n) g) :=
    squares n (q n) g
  have exc (n : ℕ) : μ (n+1) (X (v (n+1)))=X j*scale n :=
    frameMap_exceptional_factor _ _ _ _ (axes (n+1)).1 _
  let m n := H n^(p-1)*μ n (M n)
  let f n := H n^p*μ n (F n)
  let τ n := H (n+1)*μ (n+1) (t n)
  have start (g : S) : μ 0 g=g := frameMap_identity i j ne g
  have initialM : m 0=M 0 := by change (1:S)^(p-1)*μ 0 (M 0)=_; rw [one_pow,one_mul,start]
  have initialF : f 0=F 0 := by change (1:S)^p*μ 0 (F 0)=_; rw [one_pow,one_mul,start]
  apply curve_termination_of_no_scaling p i j ne b m f τ I xi xj
    (by simpa only [initialM,initialF] using excludes)
  intro n
  have next : H (n+1)=π n (H n)*scale n := rfl
  have pull (g : S) : subst (centerVariable {i} j (fun _ => b n)) g=π n g := (substAlgHom_apply _ g).symm
  constructor
  · rw [pull]
    change π n (H n^(p-1)*μ n (M n))=(X j)^(p-1)*(H (n+1)^(p-1)*μ (n+1) (M (n+1)))
    rw [map_mul,map_pow,square,(steps n).1,map_mul,map_pow,exc,next]
    simp only [mul_pow]; ring
  · rw [pull]
    change π n (H n^p*μ n (F n))=X j^p*(H (n+1)^p*μ (n+1) (F (n+1))+
      (H (n+1)*μ (n+1) (t n))^p-(H (n+1)^(p-1)*μ (n+1) (M (n+1)))*(H (n+1)*μ (n+1) (t n)))
    rw [map_mul,map_pow,square,(steps n).2,map_mul,map_pow,exc,map_sub,map_add,map_pow,map_mul,next]
    exact rescale_mixed_chart p (Fact.out : p.Prime).ne_zero _ _ _ _ _ _

/-- An infinite run with every chart switch in the overlap can be
expressed in a single exceptional coordinate. Each ordinate and both
coefficients are scaled by the chart transition units. -/
theorem normal_mixed_curve_termination_in_overlap (p : ℕ) [Fact p.Prime] [CharP k p]
    (u v : ℕ → σ) (ne : u 0≠v 0) (a : ℕ → k)
    (moves : ∀ n, (u (n+1)=u n ∧ v (n+1)=v n) ∨ (u (n+1)=v n ∧ v (n+1)=u n ∧ a n≠0))
    (M F t : ℕ → S) [IsDomain (AdjoinRoot (coverPolynomial p (M 0) (F 0)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M 0) (F 0)))] :
    ¬ (∀ n, curvePull (u (n+1)) (v (n+1)) (a n) (M n)=X (v (n+1))^(p-1)*M (n+1) ∧
      curvePull (u (n+1)) (v (n+1)) (a n) (F n)=X (v (n+1))^p*(F (n+1)+(t n)^p-M (n+1)*t n)) := by
  obtain ⟨I,axes,excludes⟩ := normal_curve_scaling_obstruction p (M 0) (F 0)
  exact curve_termination_in_overlap_of_no_scaling p u v ne a moves M F t I (axes _) (axes _) excludes

/-- Infinite permissible chart switches at borderline order force a common scaling in the initial transverse ideal. -/
theorem curve_termination_switching_of_no_scaling (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : ℕ → σ) (ne : i 0≠j 0) (a : ℕ → k)
    (charts : ∀ n, (i (n+1)=i n ∧ j (n+1)=j n) ∨ (i (n+1)=j n ∧ j (n+1)=i n))
    (M F t : ℕ → S) (I : Ideal S) (xi : X (i 0) ∈ I) (xj : X (j 0) ∈ I)
    (excludes : NoMixedScalingOn p I (M 0) (F 0)) :
    ¬ (∀ n, (M n).order=(p-1:ℕ) ∧
      subst (centerVariable {i n} (j n) (fun _ => a n)) (M n)=X (j n)^(p-1)*M (n+1) ∧
      subst (centerVariable {i n} (j n) (fun _ => a n)) (F n)=X (j n)^p*(F (n+1)+(t n)^p-M (n+1)*t n)) := by
  intro steps
  let u n := i (n-1)
  let v n := j (n-1)
  have sep (n : ℕ) : i n≠j n := by
    induction n with
    | zero => exact ne
    | succ n ih =>
      rcases charts n with same|sw
      · rwa [same.1,same.2]
      · rw [sw.1,sw.2]; exact ih.symm
  have moves (n : ℕ) : (u (n+1)=u n ∧ v (n+1)=v n) ∨ (u (n+1)=v n ∧ v (n+1)=u n ∧ a n≠0) := by
    cases n with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ n =>
      simp only [u,v,Nat.add_sub_cancel]
      rcases charts n with same|sw
      · exact Or.inl same
      · refine Or.inr ⟨sw.1,sw.2,?_⟩
        have first := (steps n).2.1
        have second := (steps (n+1)).2.1
        rw [sw.1,sw.2] at second
        have pos := (Fact.out : p.Prime).one_lt
        exact curve_switch_slope_ne_zero (i n) (j n) (sep n) (fun _ => a n) (fun _ => a (n+1))
          (p-1) (by omega) _ _ _ (steps n).1 first (steps (n+1)).1 second (steps (n+2)).1
  apply curve_termination_in_overlap_of_no_scaling p u v ne a moves M F t I xi xj excludes
  intro n
  simpa only [u,v,Nat.add_sub_cancel,curvePull,substAlgHom_apply] using (steps n).2

/-- A normal mixed cover cannot retain linear order p-1 through
infinitely many permissible rational curve blowups in a fixed transverse
plane. Either affine chart may be selected at each step, the rational
slopes are arbitrary, and each transformed ordinate may be translated. -/
theorem normal_mixed_curve_termination_switching (p : ℕ) [Fact p.Prime] [CharP k p]
    (i j : ℕ → σ) (ne : i 0≠j 0) (a : ℕ → k)
    (charts : ∀ n, (i (n+1)=i n ∧ j (n+1)=j n) ∨ (i (n+1)=j n ∧ j (n+1)=i n))
    (M F t : ℕ → S) [IsDomain (AdjoinRoot (coverPolynomial p (M 0) (F 0)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M 0) (F 0)))] :
    ¬ (∀ n, (M n).order=(p-1:ℕ) ∧
      subst (centerVariable {i n} (j n) (fun _ => a n)) (M n)=X (j n)^(p-1)*M (n+1) ∧
      subst (centerVariable {i n} (j n) (fun _ => a n)) (F n)=X (j n)^p*(F (n+1)+(t n)^p-M (n+1)*t n)) := by
  obtain ⟨I,axes,excludes⟩ := normal_curve_scaling_obstruction p (M 0) (F 0)
  exact curve_termination_switching_of_no_scaling p i j ne a charts M F t I (axes _) (axes _) excludes

end Resolution.ArtinSchreier
