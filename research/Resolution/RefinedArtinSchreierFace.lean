import research.Resolution.WeightedArtinSchreierFace

/-! Refining a supporting weight by its first exponent isolates the
smallest-abscissa vertex in Cossart–Piltant (6.25)–(6.27). -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp

def refinedWeight (w : Fin 2 → ℕ) (K : ℕ) (j : Fin 2) := K*w j + if j=0 then 1 else 0

theorem refinedWeight_eq (w : Fin 2 → ℕ) (K : ℕ) (b : Fin 2 →₀ ℕ) :
    weight (refinedWeight w K) b = K*weight w b + b 0 := by
  simp only [weight_eq_sum,Fin.sum_univ_two]
  change b 0*(K*w 0+1)+b 1*(K*w 1+0) = K*(b 0*w 0+b 1*w 1)+b 0
  ring

theorem refinedWeight_mono (w : Fin 2 → ℕ) (d b : Fin 2 →₀ ℕ) (K : ℕ) (large' : d 0 ≤ K) (le : weight w d ≤ weight w b) (tie : weight w d = weight w b → d 0 ≤ b 0) :
      weight (refinedWeight w K) d ≤ weight (refinedWeight w K) b := by
    simp only [refinedWeight_eq]
    obtain eq | gt := eq_or_lt_of_le le
    · rw [eq]
      exact Nat.add_le_add_left (tie eq) _
    · have gap := Nat.mul_le_mul_left K (Nat.succ_le_of_lt gt)
      rw [Nat.mul_succ] at gap
      omega

theorem refinedWeight_strict (p : ℕ) (w : Fin 2 → ℕ) (d b : Fin 2 →₀ ℕ) (K : ℕ)
    (large : (p-1)*d 0 < K)
    (le : (p-1)*weight w d ≤ p*weight w b)
    (tie : (p-1)*weight w d = p*weight w b → (p-1)*d 0 < p*b 0) :
    (p-1)*weight (refinedWeight w K) d < p*weight (refinedWeight w K) b := by
    simp only [refinedWeight_eq]
    rw [Nat.mul_add,Nat.mul_add,show (p-1)*(K*weight w d)=K*((p-1)*weight w d) by ring,
      show p*(K*weight w b)=K*(p*weight w b) by ring]
    obtain eq | lt := eq_or_lt_of_le le
    · rw [eq]
      exact Nat.add_lt_add_left (tie eq) _
    · have gap := Nat.mul_le_mul_left K (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ] at gap
      omega

/-- A translation preserving the supporting face and the first active
exponent on it agrees there with a pure pth-power translation. A linear
term may lie on the face provided its normalized first exponent is larger. -/
theorem translation_on_first_face {S : Type*} [CommRing S] [IsReduced S]
    (p : ℕ) [Fact p.Prime] [CharP S p] (w : Fin 2 → ℕ) (d : Fin 2 →₀ ℕ)
    (M F z : MvPowerSeries (Fin 2) S)
    (lin : ∀ b, coeff b M ≠ 0 → (p-1)*weight w d ≤ p*weight w b ∧
      ((p-1)*weight w d = p*weight w b → (p-1)*d 0 < p*b 0))
    (old : ∀ b, coeff b F ≠ 0 → weight w d ≤ weight w b ∧ (weight w d = weight w b → d 0 ≤ b 0))
    (new : ∀ b, coeff b (F-z^p+M*z) ≠ 0 → weight w d ≤ weight w b ∧
      (weight w d = weight w b → d 0 ≤ b 0)) :
    coeff d (F-z^p+M*z) = coeff d (F-z^p) := by
  let K := (p-1)*d 0 + d 0 + 1
  let W := refinedWeight w K
  have large : (p-1)*d 0 < K := by dsimp [K]; omega
  have large' : d 0 ≤ K := by dsimp [K]; omega
  have scale (b) (active : coeff b M ≠ 0) := refinedWeight_strict p w d b K large (lin b active).1 (lin b active).2
  apply (translation_above_support p W (weight W d) M F z scale ?_ ?_).2 d le_rfl
  · intro b low
    by_contra active
    exact low.not_ge (refinedWeight_mono w d b K large' (old b active).1 (old b active).2)
  · intro b low
    by_contra active
    exact low.not_ge (refinedWeight_mono w d b K large' (new b active).1 (new b active).2)

end Resolution.ArtinSchreier
