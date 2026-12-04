import research.Resolution.BoundaryCornerPolygon

/-! Finite lattice supports for Cossart–Piltant projected characteristic
polyhedra. Rational projection data yield a common denominator before
any sequence of ordinary point blowups. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
variable {k : Type*} [Field k]

private def projectPoint (D d e : ℝ) (x : Fin 3 → ℝ) : ℝ × ℝ :=
  ((x 1-d)/(D-x 0),(x 2-e)/(D-x 0))

private theorem projected_finite_support (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    ∃ L : Finset (Fin 3 → ℝ), L.Nonempty ∧
      SupportsRegion (fun i : L => projectPoint D d e i.val) (projectedRegion (polyhedron p M F) D d e) ∧
      ∀ x ∈ L, ∃ n : ℕ, ∃ v : Fin 3 →₀ ℕ, x=exponentPoint n v := by
  classical
  obtain ⟨G,inside,actual,spanG⟩ := finite_polyhedron_generators p M F
  let L := G.filter fun x => x 0 < D
  have nonempty : L.Nonempty := by
    by_contra! empty
    have above : ∀ x ∈ G, D ≤ x 0 := by
      intro x hx
      by_contra! below
      have hit : x ∈ L := Finset.mem_filter.mpr ⟨hx,below⟩
      simp [empty] at hit
    have cv : Convex ℝ {x : Fin 3 → ℝ | D ≤ x 0} := by
      intro x hx y hy a b ha hb sum
      change D ≤ a*x 0+b*y 0
      calc D = a*D+b*D := by rw [← add_mul,sum,one_mul]
           _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    obtain ⟨x,hx,lt⟩ := slice
    exact lt.not_ge (spanG _ cv (fun v z le hv => hv.trans (le 0)) (fun y hy => above y hy) hx)
  refine ⟨L,nonempty,⟨fun i => ?_,?_⟩,?_⟩
  · obtain ⟨mem,small⟩ := Finset.mem_filter.mp i.property
    exact ⟨i.val,inside mem,small,le_rfl,le_rfl⟩
  · intro a b c ha hb test u hu
    have pos := projectedRegion_nonnegative bounds hu
    by_cases hc : 0 ≤ c
    · obtain ⟨x,hx,small,h₁,h₂⟩ := hu
      let K := {v : Fin 3 → ℝ | c*D+a*d+b*e ≤ c*v 0+a*v 1+b*v 2}
      have cv : Convex ℝ K := by
        intro v hv z hz l r hl hr sum
        change _ ≤ c*(l*v 0+r*z 0)+a*(l*v 1+r*z 1)+b*(l*v 2+r*z 2)
        calc _ = l*(c*D+a*d+b*e)+r*(c*D+a*d+b*e) := by rw [← add_mul,sum,one_mul]
             _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hv hl) (mul_le_mul_of_nonneg_left hz hr)).trans_eq (by ring)
      have up : IsUpperSet K := fun v z le hv => hv.trans (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (le 0) hc) (mul_le_mul_of_nonneg_left (le 1) ha))
        (mul_le_mul_of_nonneg_left (le 2) hb))
      have init : (↑G : Set _) ⊆ K := by
        intro v mem
        change c*D+a*d+b*e ≤ c*v 0+a*v 1+b*v 2
        by_cases low : v 0 < D
        · have h := test ⟨v,Finset.mem_filter.mpr ⟨mem,low⟩⟩
          change c ≤ a*((v 1-d)/(D-v 0))+b*((v 2-e)/(D-v 0)) at h
          rw [← mul_div_assoc,← mul_div_assoc,← add_div] at h
          linarith only [(le_div_iff₀ (sub_pos.mpr low)).mp h]
        · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_of_not_gt low) hc)
            (mul_le_mul_of_nonneg_left (bounds v (inside mem)).1 ha)) (mul_le_mul_of_nonneg_left (bounds v (inside mem)).2 hb)
      have h : c*D+a*d+b*e ≤ c*x 0+a*x 1+b*x 2 := spanG K cv up init hx
      apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))
      rw [← mul_div_assoc,← mul_div_assoc,← add_div]
      apply (le_div_iff₀ (sub_pos.mpr small)).mpr
      linarith only [h]
    · exact (le_of_not_ge hc).trans (add_nonneg (mul_nonneg ha pos.1) (mul_nonneg hb pos.2))
  · intro x hx
    obtain ⟨v,_,eq⟩ | ⟨v,_,eq⟩ := actual x (Finset.mem_filter.mp hx).1
    · exact ⟨_,v,eq⟩
    · exact ⟨_,v,eq⟩

private theorem rational_lattice {ι : Type*} [Fintype ι] (f : ι → ℚ × ℚ)
    (pos : ∀ i, 0 ≤ (f i).1 ∧ 0 ≤ (f i).2) :
    ∃ N : ℕ, 0 < N ∧ ∃ h : ι → ℕ × ℕ,
      ∀ i, latticePointAt 0 (1/(N:ℝ)) (h i) = (((f i).1:ℝ),((f i).2:ℝ)) := by
  classical
  let a (i : ι) := (f i).1.den
  let b (i : ι) := (f i).2.den
  let N := (∏ i, a i)*(∏ i, b i)
  have na : 0 < ∏ i, a i := Finset.prod_pos fun i _ => (f i).1.den_pos
  have nb : 0 < ∏ i, b i := Finset.prod_pos fun i _ => (f i).2.den_pos
  have scale (q : ℚ) (nonneg : 0 ≤ q) (div : q.den ∣ N) : ∃ m : ℕ, (1/(N:ℝ)) * m = (q:ℝ) := by
    obtain ⟨z,eq⟩ := div
    have npos : 0 < N := Nat.mul_pos na nb
    have zp : z ≠ 0 := by intro zero; simp [zero] at eq; omega
    have num : (q.num.toNat:ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr nonneg)
    refine ⟨q.num.toNat*z,?_⟩
    rw [eq,Rat.cast_def,Nat.cast_mul,Nat.cast_mul]
    have n : ((q.num.toNat:ℕ):ℝ)=(q.num:ℝ) := by exact_mod_cast num
    rw [n]
    field_simp [(Nat.cast_ne_zero.mpr q.den_nz : (q.den:ℝ) ≠ 0),(Nat.cast_ne_zero.mpr zp : (z:ℝ) ≠ 0)]
  choose x first using fun i => scale (f i).1 (pos i).1
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) _)
  choose y second using fun i => scale (f i).2 (pos i).2
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem b (Finset.mem_univ i)) _)
  exact ⟨N,Nat.mul_pos na nb,fun i => (x i,y i),fun i => Prod.ext (by simpa [latticePointAt] using first i)
    (by simpa [latticePointAt] using second i)⟩

/-- The projected polygon has a nonempty supporting family on one positive
rational lattice. This is derived from the original mixed equation and the
rational projection center and boundary offsets. -/
theorem projected_lattice_support (p : ℕ) (M F : MvPowerSeries (Fin 3) k) (D d e : ℚ)
    (bounds : ∀ x ∈ polyhedron p M F, (d:ℝ) ≤ x 1 ∧ (e:ℝ) ≤ x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < (D:ℝ)) :
    ∃ (L : Finset (Fin 3 → ℝ)), L.Nonempty ∧ ∃ N : ℕ, 0 < N ∧ ∃ h : L → ℕ × ℕ,
      SupportsRegion (latticePointAt 0 (1/(N:ℝ)) ∘ h) (projectedRegion (polyhedron p M F) D d e) := by
  classical
  obtain ⟨L,ne,points,gen⟩ := projected_finite_support p M F D d e bounds slice
  have rat (i : L) : ∃ q : ℚ × ℚ, projectPoint D d e i.val = ((q.1:ℝ),(q.2:ℝ)) := by
    obtain ⟨n,v,eq⟩ := gen i.val i.property
    refine ⟨((((v 1:ℚ)/n-d)/(D-(v 0:ℚ)/n)),(((v 2:ℚ)/n-e)/(D-(v 0:ℚ)/n))),?_⟩
    rw [eq]
    simp [projectPoint,exponentPoint]
  choose f hf using rat
  have nonneg (i : L) : 0 ≤ (f i).1 ∧ 0 ≤ (f i).2 := by
    have pos := projectedRegion_nonnegative bounds (points.mem i)
    rw [hf i] at pos
    change (0:ℝ) ≤ ((f i).1:ℝ) ∧ (0:ℝ) ≤ ((f i).2:ℝ) at pos
    exact_mod_cast pos
  obtain ⟨N,npos,h,eq⟩ := rational_lattice f nonneg
  have same : latticePointAt 0 (1/(N:ℝ)) ∘ h = fun i : L => projectPoint D d e i.val := by
    funext i
    exact (eq i).trans (hf i).symm
  exact ⟨L,ne,N,npos,h,same ▸ points⟩

end Resolution.ArtinSchreier
