import research.Resolution.ProjectedVerticalVertex
import Mathlib.Data.Nat.Factorial.Basic

/-! A uniform discrete set of ordinates in point sequences. This supplies
the discreteness used in Cossart–Piltant Proposition 6.16(d-2). -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
variable {k : Type*} [Field k]

/-- The denominator of a projected coefficient coordinate divides (pN)!
whenever pD is integral and at most N. The ordinate shift may be signed. -/
private theorem coefficient_ordinate_lattice (p q N c : ℕ) (hp : 0 < p) (hq : 0 < q) (qp : q ≤ p)
    (cap : c ≤ N) (i t : ℕ) (D e : ℝ) (dc : (p:ℝ)*D=c) (h : ℤ) (ec : (p:ℝ)*e=h)
    (front : (i:ℝ)/q < D) :
    ∃ n : ℤ, (((p*N).factorial:ℕ):ℝ)*(((t:ℝ)/q-e)/(D-(i:ℝ)/q))=n := by
  have pp : (0:ℝ)<p := by exact_mod_cast hp
  have qq : (0:ℝ)<q := by exact_mod_cast hq
  have iq := (div_lt_iff₀ qq).mp front
  have cross : p*i < q*c := by
    have h := mul_lt_mul_of_pos_left iq pp
    exact_mod_cast (show (p:ℝ)*i < q*c by rw [← dc]; linarith only [h])
  let den := q*c-p*i
  have dp : 0 < den := Nat.sub_pos_of_lt cross
  have bound : den ≤ p*N := (Nat.sub_le _ _).trans (Nat.mul_le_mul qp cap)
  obtain ⟨a,fac⟩ := Nat.dvd_factorial dp bound
  have converted : (den:ℝ)=q*c-p*i := by dsimp [den]; rw [Nat.cast_sub cross.le,Nat.cast_mul,Nat.cast_mul]
  have normalized : (((t:ℝ)/q-e)/(D-(i:ℝ)/q))*(den:ℝ)=(p:ℝ)*t-q*h := by
    have pd : (den:ℝ)=(D-(i:ℝ)/q)*((p:ℝ)*q) := by
      rw [converted,← dc]; field_simp [qq.ne']
    rw [pd,← mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr front).ne',← ec]
    field_simp [qq.ne']
  refine ⟨(a:ℤ)*((p:ℤ)*t-q*h),?_⟩
  rw [fac,Nat.cast_mul]
  push_cast
  linear_combination (a:ℝ)*normalized

/-- The grid is independent of all equation coefficients and of the field.
It also works with projection height 1/p. -/
theorem projected_ordinate_lattice (p : ℕ) (hp : 1<p) (N : ℕ)
    (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (integral : ∃ c : ℕ, c ≤ N ∧ (p:ℝ)*D=c) (height : ∃ h : ℤ, (p:ℝ)*e=h)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) :
    let P := projectedRegion (polyhedron p M F) D d e
    let β := sInf (faceOrdinates P (sInf (Prod.fst '' P)))
    ∃ n : ℤ, (((p*N).factorial:ℕ):ℝ)*β=n := by
  intro P β
  obtain ⟨c,cap,dc⟩ := integral
  obtain ⟨h,ec⟩ := height
  obtain ⟨x,_,front,source,_,least⟩ := projected_vertical_vertex p M F D d e axis total slice
  dsimp only [β]
  rw [least.csInf_eq]
  rcases source with ⟨v,_,rfl⟩ | ⟨v,_,rfl⟩
  · exact coefficient_ordinate_lattice p (p-1) N c (by omega) (by omega) (by omega) cap (v 0) (v 2) D e dc h ec front
  · exact coefficient_ordinate_lattice p p N c (by omega) (by omega) le_rfl cap (v 0) (v 2) D e dc h ec front

/-- The leftmost projected abscissa is on the same uniform lattice when
the first transverse offset has integral p-multiple. -/
theorem projected_abscissa_lattice (p : ℕ) (hp : 1<p) (N : ℕ)
    (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (integral : ∃ c : ℕ, c ≤ N ∧ (p:ℝ)*D=c) (offset : ∃ h : ℤ, (p:ℝ)*d=h)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (total : ∀ x ∈ polyhedron p M F, D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0<D) :
    let P := projectedRegion (polyhedron p M F) D d e
    ∃ n : ℤ, (((p*N).factorial:ℕ):ℝ)*sInf (Prod.fst '' P)=n := by
  intro P
  obtain ⟨c,cap,dc⟩ := integral
  obtain ⟨h,ec⟩ := offset
  obtain ⟨x,_,front,source,left,_⟩ := projected_vertical_vertex p M F D d e axis total slice
  change _=sInf (Prod.fst '' P) at left
  rw [← left]
  rcases source with ⟨v,_,rfl⟩ | ⟨v,_,rfl⟩
  · exact coefficient_ordinate_lattice p (p-1) N c (by omega) (by omega) (by omega) cap (v 0) (v 1) D d dc h ec front
  · exact coefficient_ordinate_lattice p p N c (by omega) (by omega) le_rfl cap (v 0) (v 1) D d dc h ec front

/-- A nonnegative, nonincreasing sequence on one such grid has a constant
tail. In particular any transitions imposing strict descent end before
some finite index. -/
theorem discrete_ordinate_stabilizes (β : ℕ → ℝ) (K : ℕ) (kp : 0<K)
    (grid : ∀ i, ∃ n : ℤ, (K:ℝ)*β i=n) (pos : ∀ i, 0 ≤ β i) (mono : ∀ i, β (i+1) ≤ β i) :
    ∃ j, ∀ i ≥ j, β i=β j := by
  classical
  have denom : (0:ℝ)<K := by exact_mod_cast kp
  have natural (i) : ∃ n : ℕ, (K:ℝ)*β i=n := by
    obtain ⟨z,hz⟩ := grid i
    have nn : 0 ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z by rw [← hz]; exact mul_nonneg denom.le (pos i))
    refine ⟨z.toNat,hz.trans ?_⟩
    exact_mod_cast (Int.toNat_of_nonneg nn).symm
  choose n eq using natural
  have existsValue : ∃ m, m ∈ Set.range n := ⟨_,⟨0,rfl⟩⟩
  obtain ⟨j,hj⟩ := Nat.find_spec existsValue
  refine ⟨j,fun i ji => le_antisymm (antitone_nat_of_succ_le mono ji) ?_⟩
  apply le_of_mul_le_mul_left _ denom
  rw [eq,eq]
  exact_mod_cast (show n j ≤ n i by rw [hj]; exact Nat.find_min' _ ⟨i,rfl⟩)

/-- In a sequence of actual projected equations over possibly different
fields, a uniform bound on the integral pD forces a nonincreasing
nonnegative beta to stabilize. Any transitions on which beta decreases
strictly must eventually cease. -/
theorem projected_ordinate_sequence_stabilizes (p N : ℕ) (hp : 1 < p)
    (K : ℕ → Type*) [∀ i, Field (K i)] (M F : (i : ℕ) → MvPowerSeries (Fin 3) (K i))
    (D d e : ℕ → ℝ) (integral : ∀ i, ∃ c : ℕ, c ≤ N ∧ (p:ℝ)*D i=c)
    (height : ∀ i, ∃ h : ℤ, (p:ℝ)*e i=h)
    (axis : ∀ i x, x ∈ polyhedron p (M i) (F i) → d i ≤ x 1)
    (total : ∀ i x, x ∈ polyhedron p (M i) (F i) → D i+d i+e i ≤ x 0+x 1+x 2)
    (slice : ∀ i, ∃ x ∈ polyhedron p (M i) (F i), x 0<D i) :
    let P := fun i => projectedRegion (polyhedron p (M i) (F i)) (D i) (d i) (e i)
    let β := fun i => sInf (faceOrdinates (P i) (sInf (Prod.fst '' P i)))
    (∀ i, 0 ≤ β i) → (∀ i, β (i+1) ≤ β i) → ∃ j, ∀ i ≥ j, β i=β j := by
  intro P β pos mono
  exact discrete_ordinate_stabilizes β (p*N).factorial (Nat.factorial_pos _) (fun i =>
    projected_ordinate_lattice p hp N (M i) (F i) (D i) (d i) (e i) (integral i) (height i)
      (axis i) (total i) (slice i)) pos mono

end Resolution.ArtinSchreier
