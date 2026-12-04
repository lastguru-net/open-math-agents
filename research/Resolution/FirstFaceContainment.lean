import research.Resolution.ExceptionalLinearFace
import research.Resolution.RefinedArtinSchreierFace

/-! A preparation that shrinks the full Newton polyhedron preserves
both supporting conditions at the first exponent of its face. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp IsLocalRing
variable {S : Type*} [CommRing S] [IsLocalRing S]

/-- Every nonzero coefficient in a Noetherian local ring has finite order. -/
theorem finite_local_coefficient_order [IsNoetherianRing S] {c : S} (nz : c ≠ 0) :
    ∃ n : ℕ, IsGreatest {v : ℕ | c ∈ maximalIdeal S^v} n := by
  classical
  obtain ⟨N,out⟩ : ∃ n : ℕ, c ∉ maximalIdeal S^n := by
    by_contra! all
    have mem : c ∈ ⨅ n : ℕ, maximalIdeal S^n := Ideal.mem_iInf.mpr all
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top] at mem
    exact nz mem
  let good (n : ℕ) := c ∈ maximalIdeal S^n
  have upper (n) (mem : good n) : n ≤ N := by
    by_contra! lt
    exact out (Ideal.pow_le_pow_right lt.le mem)
  have zero : good 0 := by simp [good]
  exact ⟨Nat.findGreatest good N,Nat.findGreatest_spec (Nat.zero_le _) zero,fun n hn => Nat.le_findGreatest (upper n hn) hn⟩

private def chartLinearForm (w : Fin 2 → ℕ) (x : Fin 3 → ℝ) : ℝ := w 0*x 0+w 1*x 1

private theorem chartLinearForm_exponent (w : Fin 2 → ℕ) (q i m n : ℕ) :
    chartLinearForm w (exponentPoint q (spaceIndex i m n)) = (weight w (planeIndex i m):ℝ)/q := by
  rw [weight_eq_sum,Fin.sum_univ_two]
  change (w 0:ℝ)*((i:ℝ)/q)+w 1*((m:ℝ)/q)=((i*w 0+m*w 1:ℕ):ℝ)/q
  push_cast
  ring

/-- A common weight inequality on the two coefficient supports extends
to the whole local Artin–Schreier Newton polyhedron. -/
theorem local_equation_weight_bound (p : ℕ) (hp : 1 < p) (w : Fin 2 → ℕ) (H : ℕ)
    (M F : MvPowerSeries (Fin 2) S)
    (lin : ∀ b, coeff b M ≠ 0 → (p-1)*H ≤ p*weight w b)
    (con : ∀ b, coeff b F ≠ 0 → H ≤ weight w b) :
    ∀ x ∈ localEquationPolyhedron p M F, (H:ℝ)/p ≤ (w 0:ℝ)*x 0+w 1*x 1 := by
  let K := {x : Fin 3 → ℝ | (H:ℝ)/p ≤ chartLinearForm w x}
  have cv : Convex ℝ K := by
    intro x hx y hy a b ha hb sum
    change (H:ℝ)/p ≤ (w 0:ℝ)*(a*x 0+b*y 0)+w 1*(a*x 1+b*y 1)
    calc (H:ℝ)/p = a*(H/p)+b*(H/p) := by rw [← add_mul,sum,one_mul]
         _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by
           unfold chartLinearForm; ring)
  have up : IsUpperSet K := by
    intro x y le hx
    change (H:ℝ)/p ≤ chartLinearForm w x at hx
    exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left (le 0) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (le 1) (Nat.cast_nonneg _)))
  have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have qp : (0:ℝ) < (p-1 : ℕ) := by exact_mod_cast (show 0 < p-1 by omega)
  apply convexHull_min _ cv
  apply Set.union_subset
  · intro x hx
    apply hx K cv up
    intro i m n active _
    change _ ≤ chartLinearForm w _
    rw [chartLinearForm_exponent]
    apply (div_le_div_iff₀ pp qp).mpr
    have le := lin _ active
    exact_mod_cast (show H*(p-1) ≤ weight w (planeIndex i m)*p by simpa only [mul_comm] using le)
  · intro x hx
    apply hx K cv up
    intro i m n active _
    change _ ≤ chartLinearForm w _
    rw [chartLinearForm_exponent]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (con _ active)) pp.le

/-- Containment of the full Newton polyhedron preserves each supporting
weight of the combined linear and constant coefficients. -/
theorem coefficient_weight_of_polyhedron_subset [IsNoetherianRing S] (p : ℕ) (hp : 1 < p)
    (w : Fin 2 → ℕ) (H : ℕ) (M F T : MvPowerSeries (Fin 2) S)
    (lin : ∀ b, coeff b M ≠ 0 → (p-1)*H ≤ p*weight w b)
    (con : ∀ b, coeff b F ≠ 0 → H ≤ weight w b)
    (incl : localEquationPolyhedron p M T ⊆ localEquationPolyhedron p M F) :
    ∀ b, coeff b T ≠ 0 → H ≤ weight w b := by
  intro b active
  obtain ⟨n,ord⟩ := finite_local_coefficient_order active
  have idx : planeIndex (b 0) (b 1) = b := by ext j; fin_cases j <;> rfl
  let x := exponentPoint p (spaceIndex (b 0) (b 1) n)
  have inT : x ∈ localCoefficientPolyhedron p T := by
    intro K _ _ inc
    exact inc (b 0) (b 1) n (idx ▸ active) (idx ▸ ord)
  have inside := incl (show x ∈ localEquationPolyhedron p M T from subset_convexHull ℝ _ (Or.inr inT))
  have h := local_equation_weight_bound p hp w H M F lin con x inside
  change _ ≤ chartLinearForm w _ at h
  rw [chartLinearForm_exponent,idx] at h
  have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  exact_mod_cast (div_le_div_iff_of_pos_right pp).mp h

/-- A smaller Newton polyhedron cannot introduce an earlier constant-term
exponent. The proof uses both the supporting weight and its refinement. -/
theorem first_face_of_polyhedron_subset [IsNoetherianRing S] (p : ℕ) (hp : 1 < p)
    (w : Fin 2 → ℕ) (d : Fin 2 →₀ ℕ) (M F T : MvPowerSeries (Fin 2) S)
    (lin : ∀ b, coeff b M ≠ 0 → (p-1)*weight w d ≤ p*weight w b ∧
      ((p-1)*weight w d = p*weight w b → (p-1)*d 0 < p*b 0))
    (con : ∀ b, coeff b F ≠ 0 → weight w d ≤ weight w b ∧ (weight w d = weight w b → d 0 ≤ b 0))
    (incl : localEquationPolyhedron p M T ⊆ localEquationPolyhedron p M F) :
    ∀ b, coeff b T ≠ 0 → weight w d ≤ weight w b ∧ (weight w d = weight w b → d 0 ≤ b 0) := by
  intro b active
  have bound (W : Fin 2 → ℕ) (lin' : ∀ a, coeff a M ≠ 0 → (p-1)*weight W d ≤ p*weight W a)
      (con' : ∀ a, coeff a F ≠ 0 → weight W d ≤ weight W a) :=
    coefficient_weight_of_polyhedron_subset p hp W (weight W d) M F T lin' con' incl b active
  have base := bound w (fun b hz => (lin b hz).1) (fun b hz => (con b hz).1)
  refine ⟨base,fun eq => ?_⟩
  let K := (p-1)*d 0+d 0+1
  have large : (p-1)*d 0 < K := by dsimp [K]; omega
  have large' : d 0 ≤ K := by dsimp [K]; omega
  have more := bound (refinedWeight w K)
    (fun b hz => (refinedWeight_strict p w d b K large (lin b hz).1 (lin b hz).2).le)
    (fun b hz => refinedWeight_mono w d b K large' (con b hz).1 (con b hz).2)
  rw [refinedWeight_eq,refinedWeight_eq,eq] at more
  omega

end Resolution.ArtinSchreier
