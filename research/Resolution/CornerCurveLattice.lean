import research.Resolution.CornerCurveDescent
import Mathlib.Data.Rat.Cast.Order

/-! A rational starting quadrant fixes the lattice for all subsequent point
and curve charts. No denominator bounds on later charts are assumed. -/
noncomputable section
namespace Resolution.ArtinSchreier.BoundaryChart

/-- A point blowup followed by m curve blowups on the exceptional axis. For
the two projected minima the unit T is 1. For the boundary offsets it is 1-D. -/
def afterPointCurves {A : Type*} [Ring A] (c : BoundaryChart) (T : A) (m : ℕ) (u : A × A) : A × A :=
  match c with
  | .second => (u.1+u.2-(m+1)*T,u.2)
  | .third => (u.1,u.1+u.2-(m+1)*T)

/-- The selected point chart, followed by the indicated number of curve
divisions on each axis in any order. -/
def afterChartCurves {A : Type*} [Ring A] (c : BoundaryChart) (T : A) (m : ℕ × ℕ) (u : A × A) : A × A :=
  match c with
  | .second => (u.1+u.2-(m.1+1)*T,u.2-m.2*T)
  | .third => (u.1-m.1*T,u.1+u.2-(m.2+1)*T)

private def runTrace (choices : ℕ → BoundaryChart × (ℕ × ℕ)) (T : ℤ) (u : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => u
  | i+1 => (choices i).1.afterChartCurves T (choices i).2 (runTrace choices T u i)

private def realCoords (u : ℤ × ℤ) : ℝ × ℝ := (u.1,u.2)
private def scaled (N : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (N*u.1,N*u.2)

private theorem trace_scaled (choices : ℕ → BoundaryChart × (ℕ × ℕ)) (N T : ℝ) (t : ℤ) (unit : (t:ℝ)=N*T)
    (u : ℕ → ℝ × ℝ) (a : ℤ × ℤ) (init : realCoords a=scaled N (u 0))
    (law : ∀ i, u (i+1)=(choices i).1.afterChartCurves T (choices i).2 (u i)) (i : ℕ) :
    realCoords (runTrace choices t a i)=scaled N (u i) := by
  induction i with
  | zero => exact init
  | succ i ih =>
    rw [law,runTrace]
    have x := congrArg Prod.fst ih
    have y := congrArg Prod.snd ih
    dsimp [realCoords,scaled] at x y
    cases (choices i).1 <;> ext <;> simp only [realCoords,scaled,afterChartCurves,Int.cast_add,Int.cast_sub,
      Int.cast_mul,Int.cast_one,Int.cast_natCast,x,y,unit] <;> ring

private theorem scale_rationals {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ n : ℕ, 0<n ∧ ∀ i, ∃ z : ℤ, (z:ℝ)=(n:ℝ)*(f i:ℝ) := by
  classical
  let n := ∏ i, (f i).den
  refine ⟨n,Finset.prod_pos (fun i _ => (f i).den_pos),fun i => ?_⟩
  obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  refine ⟨(m:ℤ)*(f i).num,?_⟩
  change _=(∏ j, (f j).den : ℕ)*(f i:ℝ)
  rw [hm,Rat.cast_def]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (f i).den_nz]

/-- At D<1 there is no infinite sequence of nonnegative reduced quadrant
data in which actual point transitions alternate with any finite number of
curve shifts on either axis. The lattice is obtained from the five initial
rationals (two abscissae, two offsets, and 1-D). -/
theorem not_infinite_reduced_mixed_corner (K : ℚ) (pos : 0<K) (a d : ℕ → ℝ × ℝ)
    (A B : ℚ × ℚ) (initA : a 0=((A.1:ℝ),(A.2:ℝ))) (initB : d 0=((B.1:ℝ),(B.2:ℝ)))
    (nonneg : ∀ i, 0 ≤ a i ∧ 0 ≤ d i)
    (stable : ∀ i, ((a i).1<1 ∨ (d i).1<(K:ℝ)) ∧ ((a i).2<1 ∨ (d i).2<(K:ℝ)))
    (law : ∀ i, ∃ (c : BoundaryChart) (m : ℕ × ℕ), a (i+1)=c.afterChartCurves 1 m (a i) ∧
      d (i+1)=c.afterChartCurves (K:ℝ) m (d i)) : False := by
  classical
  choose c m point offset using law
  let choices (i : ℕ) := (c i,m i)
  let f : Fin 5 → ℚ := ![A.1,A.2,B.1,B.2,K]
  obtain ⟨n,hn,z⟩ := scale_rationals f
  choose v grid using z
  let N := (n:ℤ)
  let t := v 4
  let x := runTrace choices N (v 0,v 1)
  let y := runTrace choices t (v 2,v 3)
  have Npos : (0:ℝ)<n := by exact_mod_cast hn
  have tEq : (t:ℝ)=(n:ℝ)*(K:ℝ) := grid 4
  have xEq (i) : realCoords (x i)=scaled n (a i) := by
    apply trace_scaled choices (n:ℝ) 1 N (by simp [N]) a _ _ point i
    rw [initA]
    exact Prod.ext (grid 0) (grid 1)
  have yEq (i) : realCoords (y i)=scaled n (d i) := by
    apply trace_scaled choices (n:ℝ) (K:ℝ) t tEq d _ _ offset i
    rw [initB]
    exact Prod.ext (grid 2) (grid 3)
  have threshold {v t : ℤ} {b k : ℝ} (hv : (v:ℝ)=(n:ℝ)*b) (ht : (t:ℝ)=(n:ℝ)*k) (lt : b<k) : v<t := by
    exact_mod_cast (hv.trans_lt ((mul_lt_mul_of_pos_left lt Npos).trans_eq ht.symm))
  have small (i) : BelowCurveThreshold N t (x i) (y i) := by
    have eq1 : (N:ℝ)=(n:ℝ)*1 := by simp [N]
    obtain ⟨s₁,s₂⟩ := stable i
    exact ⟨s₁.imp (threshold (congrArg Prod.fst (xEq i)) eq1) (threshold (congrArg Prod.fst (yEq i)) tEq),
      s₂.imp (threshold (congrArg Prod.snd (xEq i)) eq1) (threshold (congrArg Prod.snd (yEq i)) tEq)⟩
  have positive (v : ℤ × ℤ) (b : ℝ × ℝ) (h : realCoords v=scaled n b) (posb : 0 ≤ b) : 0 ≤ v := by
    have left := congrArg Prod.fst h
    have right := congrArg Prod.snd h
    constructor
    · change (0:ℤ) ≤ v.1
      exact_mod_cast (show (0:ℝ) ≤ (v.1:ℝ) from (mul_nonneg Npos.le posb.1).trans_eq left.symm)
    · change (0:ℤ) ≤ v.2
      exact_mod_cast (show (0:ℝ) ≤ (v.2:ℝ) from (mul_nonneg Npos.le posb.2).trans_eq right.symm)
  have hN : 0 ≤ N := Int.natCast_nonneg n
  have hK : 0 ≤ t := by exact_mod_cast ((mul_nonneg Npos.le (Rat.cast_nonneg.mpr pos.le)).trans_eq tEq.symm)
  have move (i) : (c i).ReducedPointStep N t (x i) (y i) (x (i+1)) (y (i+1)) := by
    have dec (k : ℕ) (r : ℤ) (hr : 0 ≤ r) : r ≤ ((k:ℤ)+1)*r := by
      nlinarith [mul_nonneg (Int.natCast_nonneg k) hr]
    change (c i).ReducedPointStep N t (x i) (y i) ((c i).afterChartCurves N (m i) (x i)) ((c i).afterChartCurves t (m i) (y i))
    have lessN₁ := dec (m i).1 N hN
    have lessN₂ := dec (m i).2 N hN
    have lessT₁ := dec (m i).1 t hK
    have lessT₂ := dec (m i).2 t hK
    have zeros (k : ℕ) (r : ℤ) (hr : 0 ≤ r) : 0 ≤ (k:ℤ)*r := mul_nonneg (Int.natCast_nonneg k) hr
    have zN₁ := zeros (m i).1 N hN
    have zN₂ := zeros (m i).2 N hN
    have zT₁ := zeros (m i).1 t hK
    have zT₂ := zeros (m i).2 t hK
    cases c i <;> simp only [ReducedPointStep,afterChartCurves] <;> exact ⟨by omega,by omega,by omega,by omega⟩
  let r := cornerCurveRank N t (x 0) (y 0)
  have too := (reduced_corner_run_bound N t hN hK (r.toNat+1) x y
    (fun i _ => ⟨positive _ _ (xEq i) (nonneg i).1,positive _ _ (yEq i) (nonneg i).2⟩)
    (fun i _ => small i) (fun i _ => ⟨_,move i⟩)).2
  change ((r.toNat+1:ℕ):ℤ) ≤ r at too
  omega

/-- The same-axis case of the mixed-coordinate result. -/
theorem not_infinite_reduced_corner (K : ℚ) (pos : 0<K) (a d : ℕ → ℝ × ℝ)
    (A B : ℚ × ℚ) (initA : a 0=((A.1:ℝ),(A.2:ℝ))) (initB : d 0=((B.1:ℝ),(B.2:ℝ)))
    (nonneg : ∀ i, 0 ≤ a i ∧ 0 ≤ d i)
    (stable : ∀ i, ((a i).1<1 ∨ (d i).1<(K:ℝ)) ∧ ((a i).2<1 ∨ (d i).2<(K:ℝ)))
    (law : ∀ i, ∃ (c : BoundaryChart) (m : ℕ), a (i+1)=c.afterPointCurves 1 m (a i) ∧
      d (i+1)=c.afterPointCurves (K:ℝ) m (d i)) : False := by
  apply not_infinite_reduced_mixed_corner K pos a d A B initA initB nonneg stable
  intro i
  obtain ⟨c,m,h,g⟩ := law i
  cases c with
  | second => exact ⟨.second,(m,0),by simpa [afterPointCurves,afterChartCurves] using h,by simpa [afterPointCurves,afterChartCurves] using g⟩
  | third => exact ⟨.third,(0,m),by simpa [afterPointCurves,afterChartCurves] using h,by simpa [afterPointCurves,afterChartCurves] using g⟩

end Resolution.ArtinSchreier.BoundaryChart
