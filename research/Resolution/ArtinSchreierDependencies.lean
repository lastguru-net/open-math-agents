import research.Resolution.CharacteristicPolyhedron
import Mathlib.Data.Finsupp.PWO
import Mathlib.Order.WellFounded

/-! The coefficient of exponent pe in M t only depends on the coefficients
of t at v with a + v = pe and M_a nonzero. An infinite chain of such
dependencies starts inside every convex upper set containing the scaled
support of M. The argument uses Dickson's lemma in finitely many variables. -/

noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
universe u v
variable {k : Type u} [Field k] {σ : Type v}

def Depends (p : ℕ) (M : MvPowerSeries σ k) (v e : σ →₀ ℕ) : Prop :=
  ∃ a : σ →₀ ℕ, coeff a M ≠ 0 ∧ a + v = p • e

def latticePoint (e : σ →₀ ℕ) : σ → ℝ := fun i => (e i : ℝ)

/-- The first point is a strict convex combination of a point of C and the last point. -/
private def Blend (C : Set (σ → ℝ)) (x y : σ → ℝ) :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ c ∈ C, ∀ i, x i = (1-t)*c i + t*y i

private theorem Blend.trans {C : Set (σ → ℝ)} (conv : Convex ℝ C)
    {x y z : σ → ℝ} (h : Blend C x y) (h' : Blend C y z) : Blend C x z := by
  obtain ⟨s,hs,hs',a,ha,xa⟩ := h
  obtain ⟨t,ht,ht',b,hb,yb⟩ := h'
  have st := mul_lt_one_of_nonneg_of_lt_one_left hs.le hs' ht'.le
  have pos : 0 < 1-s*t := sub_pos.mpr st
  let A := (1-s)/(1-s*t)
  let B := s*(1-t)/(1-s*t)
  have hc : A • a + B • b ∈ C := by
    apply conv ha hb (div_nonneg (by linarith) pos.le) (div_nonneg (mul_nonneg hs.le (by linarith)) pos.le)
    field_simp [pos.ne']
    ring
  refine ⟨s*t,mul_pos hs ht,st,_,hc,fun i => ?_⟩
  change x i = (1-s*t)*(A*a i + B*b i) + s*t*z i
  rw [xa i,yb i]
  dsimp [A,B]
  field_simp [pos.ne']
  ring

private theorem Blend.mem_of_le {C : Set (σ → ℝ)} (upper : IsUpperSet C)
    {x y : σ → ℝ} (h : Blend C x y) (xy : x ≤ y) : x ∈ C := by
  obtain ⟨s,hs,hs',a,ha,eq⟩ := h
  apply upper _ ha
  intro i
  have bound := mul_le_mul_of_nonneg_left (xy i) hs.le
  apply le_of_mul_le_mul_left (a := 1-s) _ (sub_pos.mpr hs')
  linarith [eq i]

private theorem Blend.mem_of_right {C : Set (σ → ℝ)} (conv : Convex ℝ C)
    {x y : σ → ℝ} (h : Blend C x y) (hy : y ∈ C) : x ∈ C := by
  obtain ⟨s,hs,hs',a,ha,eq⟩ := h
  have hx : x = (1-s) • a + s • y := funext eq
  rw [hx]
  exact conv ha hy (sub_nonneg.mpr hs'.le) hs.le (by ring)

private theorem depends_blend (p : ℕ) (hp : 1 < p) (M : MvPowerSeries σ k)
    {C : Set (σ → ℝ)} (hM : ∀ a, coeff a M ≠ 0 → exponentPoint (p-1) a ∈ C)
    {v e : σ →₀ ℕ} (dep : Depends p M v e) : Blend C (latticePoint e) (latticePoint v) := by
  obtain ⟨a,ha,eq⟩ := dep
  have pp : (1:ℝ) < p := by exact_mod_cast hp
  have pos : (0:ℝ) < p := by linarith
  have pred : ((p-1 : ℕ) : ℝ) = (p : ℝ)-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨1/(p:ℝ),one_div_pos.mpr pos,(div_lt_one pos).mpr pp,_,hM _ ha,fun i => ?_⟩
  have hi : a i + v i = p*e i := by simpa using DFunLike.congr_fun eq i
  have hi' : (a i:ℝ) + (v i:ℝ) = (p:ℝ)*(e i:ℝ) := by exact_mod_cast hi
  dsimp [exponentPoint,latticePoint]
  rw [pred]
  field_simp [pos.ne',sub_ne_zero.mpr pp.ne']
  nlinarith [congrArg (fun x : ℝ => x*((p:ℝ)-1)) hi']

theorem latticePoint_mem_of_depends (p : ℕ) (hp : 1 < p) (M : MvPowerSeries σ k)
    {C : Set (σ → ℝ)} (conv : Convex ℝ C)
    (hM : ∀ a, coeff a M ≠ 0 → exponentPoint (p-1) a ∈ C)
    {v e : σ →₀ ℕ} (dep : Depends p M v e) (hv : latticePoint v ∈ C) : latticePoint e ∈ C :=
  (depends_blend p hp M hM dep).mem_of_right conv hv

/-- All the exponents outside the polyhedron of the linear coefficient
admit well-founded recursion on their coefficient dependencies. -/
theorem latticePoint_mem_of_not_acc [Finite σ] (p : ℕ) (hp : 1 < p) (M : MvPowerSeries σ k)
    {C : Set (σ → ℝ)} (conv : Convex ℝ C) (upper : IsUpperSet C)
    (hM : ∀ a, coeff a M ≠ 0 → exponentPoint (p-1) a ∈ C)
    {e : σ →₀ ℕ} (h : ¬Acc (Depends p M) e) : latticePoint e ∈ C := by
  obtain ⟨f,first,step⟩ := not_acc_iff_exists_descending_chain.mp h
  have along (i j : ℕ) (hij : i < j) : Blend C (latticePoint (f i)) (latticePoint (f j)) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have last := depends_blend p hp M hM (step j)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with lt | rfl
      · exact (ih lt).trans conv last
      · exact last
  obtain ⟨i,j,hij,le⟩ := wellQuasiOrdered_le f
  have hi := (along i j hij).mem_of_le upper (fun a => Nat.cast_le.mpr (le a))
  rw [← first]
  by_cases zero : i = 0
  · simpa [zero] using hi
  · exact (along 0 i (Nat.pos_of_ne_zero zero)).mem_of_right conv hi

end Resolution.ArtinSchreier
