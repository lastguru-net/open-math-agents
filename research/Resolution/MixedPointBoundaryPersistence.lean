import research.Resolution.PreparedMixedSuccessor

/-! The drift of the second ramification exponent on persistent point
sequences. It excludes off-axis rational points as well as residue
extensions when the signed height exceeds the first boundary exponent. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp

/-- A nonzero corner coefficient together with coordinatewise
divisibility describes a monomial times a unit. -/
def IsRamificationCorner {k : Type*} [Field k] (q : ℕ) (M : MvPowerSeries (Fin 3) k) (b : Fin 3 →₀ ℕ) : Prop :=
  (∀ a, coeff a M ≠ 0 → q • b ≤ a) ∧ coeff (q • b) M ≠ 0

/-- Every mixed point sequence carries its whole ramification boundary
forward from the initial linear term. -/
theorem mixed_point_sequence_boundaries (p : ℕ) (K : ℕ → Type*) [∀ i, Field (K i)] [∀ i, PerfectField (K i)]
    (M F : (i : ℕ) → MvPowerSeries (Fin 3) (K i)) (q : ℕ → ℕ)
    (step : ∀ i, IsMixedPointSuccessor p (M i) (F i) (M (i+1)) (F (i+1)) (q i))
    (ord : ∀ i, ((p-1:ℕ):ℕ∞) ≤ (M i).order) (b₀ : Fin 3 →₀ ℕ)
    (corner : IsRamificationCorner (p-1) (M 0) b₀) :
    ∃ (b : ℕ → Fin 3 →₀ ℕ) (r : ℕ → ℕ), b 0=b₀ ∧
      (∀ i, IsRamificationCorner (p-1) (M i) (b i)) ∧
      ∀ i, (r i=0 ∨ r i=1 ∧ q i=1) ∧ b (i+1)=exceptionalBoundary (b i) (r i) := by
  classical
  let S (i) := {b : Fin 3 →₀ ℕ // IsRamificationCorner (p-1) (M i) b}
  have next (i) (v : S i) := mixed_successor_ramification p (M i) (F i) (M (i+1)) (F (i+1)) (q i)
    (step i) v.1 v.2.1 v.2.2 (ord i)
  let follow (i) (v : S i) : S (i+1) := ⟨exceptionalBoundary v.1 (next i v).choose,(next i v).choose_spec.2⟩
  let seq : (i : ℕ) → S i := Nat.rec ⟨b₀,corner⟩ follow
  exact ⟨fun i => (seq i).1,fun i => (next i (seq i)).choose,rfl,fun i => (seq i).2,
    fun i => ⟨(next i (seq i)).choose_spec.1,rfl⟩⟩

/-- In a persistent projection the sum of the first and third
ramification exponents can never fall below D+e. Its deficit would
force the second exponent below the transverse projection bound after
finitely many more steps. -/
theorem persistent_boundary_budget (b : ℕ → Fin 3 →₀ ℕ) (r : ℕ → ℕ)
    (rec : ∀ i, b (i+1)=exceptionalBoundary (b i) (r i)) (cap : ∀ i, r i ≤ 1) (pos : ∀ i, 0<(b i).degree)
    (D e : ℝ) (d : ℕ → ℝ) (trans : ∀ i, d (i+1)=D+d i+e-1)
    (axis : ∀ i, d i ≤ b i 1) : ∀ i, D+e ≤ b i 0+b i 2 := by
  have first (i) : b (i+1) 0=b i 0 := by rw [rec]; rfl
  have last : Antitone (fun i => b i 2) := antitone_nat_of_succ_le fun i => by
    rw [rec]; change r i*b i 2 ≤ b i 2
    simpa only [one_mul] using Nat.mul_le_mul_right (b i 2) (cap i)
  let gap (i : ℕ) : ℝ := b i 1-d i
  have next (i) : gap (i+1)=gap i+(b i 0+b i 2-(D+e)) := by
    have second : b (i+1) 1=(b i).degree-1 := by rw [rec]; rfl
    dsimp only [gap]; rw [second,Nat.cast_sub (pos i),degree_eq_sum,Fin.sum_univ_three,trans]
    push_cast; ring
  intro i
  by_contra! less
  let δ : ℝ := D+e-(b i 0+b i 2)
  have plus : 0<δ := sub_pos.mpr less
  have fixed (n : ℕ) : b (i+n) 0=b i 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (first _).trans ih
  have drop (n : ℕ) : gap (i+n) ≤ gap i-n*δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have leNat : b (i+n) 2 ≤ b i 2 := last (Nat.le_add_right i n)
      have le : (b (i+n) 2:ℝ) ≤ b i 2 := by exact_mod_cast leNat
      rw [show i+(n+1)=i+n+1 by omega,next,fixed,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      dsimp only [δ] at *
      linarith only [ih,le]
  obtain ⟨n,large⟩ := exists_nat_gt (gap i/δ)
  have strict := (div_lt_iff₀ plus).mp large
  have nn : 0 ≤ gap (i+n) := sub_nonneg.mpr (axis _)
  linarith only [nn,drop n,strict]

/-- At D+e strictly above the initial first ramification exponent, an
infinite persistent point run must retain the third boundary at every
step. In particular any earlier off-axis step with third exponent zero
precludes such a run, even at a rational point. -/
theorem mixed_point_sequence_retains_third_boundary (p : ℕ) (hp : 1<p) (K : ℕ → Type*) [∀ i, Field (K i)]
    [∀ i, PerfectField (K i)] (M F : (i : ℕ) → MvPowerSeries (Fin 3) (K i)) (q : ℕ → ℕ)
    (step : ∀ i, IsMixedPointSuccessor p (M i) (F i) (M (i+1)) (F (i+1)) (q i))
    (ord : ∀ i, ((p-1:ℕ):ℕ∞) ≤ (M i).order) (b₀ : Fin 3 →₀ ℕ)
    (corner : IsRamificationCorner (p-1) (M 0) b₀)
    (D e : ℝ) (d : ℕ → ℝ) (trans : ∀ i, d (i+1)=D+d i+e-1)
    (axis : ∀ i x, x ∈ polyhedron p (M i) (F i) → d i ≤ x 1) (high : (b₀ 0:ℝ)<D+e) :
    0 < b₀ 2 ∧ ∃ b : ℕ → Fin 3 →₀ ℕ, b 0=b₀ ∧
      (∀ i, IsRamificationCorner (p-1) (M i) (b i)) ∧
      ∀ i, q i=1 ∧ b (i+1)=exceptionalBoundary (b i) 1 ∧ 0 < b i 2 := by
  obtain ⟨b,r,start,all,next⟩ := mixed_point_sequence_boundaries p K M F q step ord b₀ corner
  have rp : 0<p-1 := by omega
  have pos (i) : 0 < (b i).degree := by
    have fit : p-1 ≤ ((p-1) • b i).degree := Nat.cast_le.mp ((ord i).trans (order_le (all i).2))
    rw [map_nsmul] at fit
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,nsmul_zero] at fit
    omega
  have left (i) : b i 0=b₀ 0 := by
    induction i with
    | zero => rw [start]
    | succ i ih => rw [(next i).2]; exact ih
  have cap (i) : r i≤1 := by rcases (next i).1 with h|⟨h,_⟩ <;> omega
  have ax (i) : d i ≤ b i 1 := by
    have x := axis i (exponentPoint (p-1) ((p-1) • b i)) (fun _ _ _ l _ => l _ (all i).2)
    simpa [exponentPoint,rp.ne',Nat.cast_ne_zero.mpr rp.ne'] using x
  have budget := persistent_boundary_budget b r (fun i => (next i).2) cap pos D e d trans ax
  have nonzero (i) : 0<b i 2 := by
    have le := budget i
    rw [left] at le
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,add_zero] at le
    exact high.not_ge le
  refine ⟨start ▸ nonzero 0,b,start,all,fun i => ?_⟩
  rcases (next i).1 with zero | ⟨one,degree⟩
  · have impossible := nonzero (i+1)
    rw [(next i).2,zero] at impossible
    simp [exceptionalBoundary,spaceIndex] at impossible
  · exact ⟨degree,one ▸ (next i).2,nonzero i⟩

end Resolution.ArtinSchreier
