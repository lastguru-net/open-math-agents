import research.Resolution.ExceptionalCoefficientSlice
import research.Resolution.ArtinSchreierPreparation

/-! Boundary factors and pth-power preparation on the exceptional line
of the second point chart of a purely inseparable threefold cover. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
variable {k : Type*} [Field k]

/-- Boundary exponents of the two transverse parameters give a sharper
degree bound on the coefficient remaining after the factor Tᵃ is removed. -/
theorem factor_exceptional_slice (s : ℕ) (f : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f = X 1^s*g)
    (i m a b : ℕ) (bounds : ∀ j t, i+j+t=s+m → coeff (spaceIndex i j t) f ≠ 0 → a ≤ t ∧ b ≤ j) :
    ∃ G : Polynomial k, coeff (planeIndex i m) g = Polynomial.X^a*G ∧ G.natDegree ≤ s+m-i-b-a := by
  let H := coeff (planeIndex i m) g
  have val := (strict_exceptional_slice s f g pull i m).1
  have support (t : ℕ) (nonzero : H.coeff t ≠ 0) : a ≤ t ∧ t+b+i ≤ s+m := by
    change (coeff (planeIndex i m) g).coeff t ≠ 0 at nonzero
    rw [val] at nonzero
    split_ifs at nonzero with h
    · obtain ⟨low,hi⟩ := bounds _ _ (by omega) nonzero
      exact ⟨low,by omega⟩
    · contradiction
  have divide : Polynomial.X^a ∣ H := Polynomial.X_pow_dvd_iff.mpr fun t lt => by
    by_contra nz
    exact lt.not_ge (support t nz).1
  obtain ⟨G,fac⟩ := divide
  refine ⟨G,fac,Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t large => ?_⟩
  by_contra nz
  have eq : H.coeff (t+a) = G.coeff t := by rw [fac,Polynomial.coeff_X_pow_mul]
  have limit := (support _ (eq ▸ nz)).2
  omega

/-- Preparation at the selected first-coordinate exponent suffices for
the non-pth-power calculation on the exceptional line. -/
theorem exceptional_slice_not_pth_power_of_row (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : MvPowerSeries (Fin 3) k)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f = X 1^p*g)
    (i m : ℕ) (clean : ∀ v : Fin 3 →₀ ℕ, p*v 0 = i → coeff (p • v) f = 0) (di : p ∣ i) (dm : p ∣ m) (nz : coeff (planeIndex i m) g ≠ 0) :
    ¬ ∃ G : Polynomial k, G^p=coeff (planeIndex i m) g := by
  let H := coeff (planeIndex i m) g
  have vanish (t : ℕ) : H.coeff (t*p) = 0 := by
    rw [show H = _ from rfl,(strict_exceptional_slice p f g pull i m).1]
    split_ifs with le
    · let d := spaceIndex i (p+m-i-t*p) (t*p)
      have dt : p ∣ t*p := dvd_mul_left p t
      have dj : p ∣ p+m-i-t*p := Nat.dvd_sub (Nat.dvd_sub (dvd_add (dvd_refl p) dm) di) dt
      have ⟨v,ev⟩ := (Inseparable.multiple_iff p d).mpr (fun j => by
        fin_cases j
        · exact di
        · exact dj
        · exact dt)
      change coeff d f = 0
      rw [ev]
      apply clean
      have hi := DFunLike.congr_fun ev 0
      change i = (p • v) 0 at hi
      simpa using hi.symm
    · rfl
  rintro ⟨G,eq⟩
  have zero : G=0 := by
    ext t
    have hz := vanish t
    change (coeff (planeIndex i m) g).coeff (t*p) = 0 at hz
    rw [← eq,← Polynomial.map_frobenius_expand p,Polynomial.coeff_map,
      Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos,frobenius_def] at hz
    simpa [(Fact.out : p.Prime).ne_zero] using hz
  exact nz (eq.symm.trans (by simp [zero,(Fact.out : p.Prime).ne_zero]))

/-- For a prepared pure equation, every nonzero slice whose two chart
indices are divisible by p is a non-pth-power polynomial in T. -/
theorem exceptional_slice_not_pth_power (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : MvPowerSeries (Fin 3) k) (clean : ∀ d, coeff (p • d) f = 0)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f = X 1^p*g)
    (i m : ℕ) (di : p ∣ i) (dm : p ∣ m) (nz : coeff (planeIndex i m) g ≠ 0) :
    ¬ ∃ G : Polynomial k, G^p=coeff (planeIndex i m) g := by
  exact exceptional_slice_not_pth_power_of_row p f g pull i m (fun v _ => clean v) di dm nz

/-- Outside the orthant of the Artin–Schreier linear coefficient, ordinary
preparation implies the required single-row condition. -/
theorem exceptional_slice_not_pth_power_of_prepared (p : ℕ) [Fact p.Prime] [CharP k p]
    (b : Fin 3 →₀ ℕ) (f : MvPowerSeries (Fin 3) k) (prep : IsPrepared p b f)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f = X 1^p*g)
    (i m : ℕ) (below : i < p*b 0) (di : p ∣ i) (dm : p ∣ m) (nz : coeff (planeIndex i m) g ≠ 0) :
    ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) g := by
  apply exceptional_slice_not_pth_power_of_row p f g pull i m _ di dm nz
  intro v eq
  by_contra active
  exact below.not_ge (eq ▸ Nat.mul_le_mul_left p (prep v active 0))

end Resolution.ArtinSchreier
