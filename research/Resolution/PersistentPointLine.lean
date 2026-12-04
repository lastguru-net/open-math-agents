import research.Resolution.PreparedPointTangent
import research.Resolution.OrderPCurveImprovement

/-! A single rational projective direction bounds all points where the
prepared residual order can persist when the characteristic divides the
initial order. Every other direction of an order-p germ improves the
actual ambient hypersurface order. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries PointTransform IsLocalRing
universe u v
variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- The direction vector over k is independent of residue extension,
chart, point, and translation of the cover coordinate. -/
theorem divisible_point_line {n : ℕ} (hn : p ∣ n) (f : MvPowerSeries (Fin 3) k) (m : ℕ)
    (ord : (prepared p f).order = m) (hp : n ≤ m) (div : p ∣ m) :
    ∃ w : Fin 3 → k, w ≠ 0 ∧ ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K]
      (φ : k →+* K) (j : Fin 3) (a : Fin 3 → K) (g t : MvPowerSeries (Fin 3) K),
      subst (pointVariable j a) (map φ (prepared p f)) = X j^n*(g+t^p) →
      (2*m-n : ℕ) ≤ (prepared p g).order →
      w j ≠ 0 ∧ ∀ i, direction j a i = φ (w i / w j) := by
  let H := initialPolynomial (prepared p f)
  have hom : H.IsHomogeneous m := initialPolynomial_homogeneous _ ord
  have van : (m : k) = 0 := (CharP.cast_eq_zero_iff k p m).mpr div
  obtain ⟨w,nz,line⟩ := ternary_gradient_line.{u,v} H m hom van (prepared_tangent_active p f ord)
  refine ⟨w,nz,?_⟩
  intro K _ _ _ φ j a g t pull persist
  have deg : (prepared p (map φ f)).order = m := by rw [prepared_map_field,order_map_field,ord]
  rw [← prepared_map_field] at pull
  have kill := gradient_vanishes_of_divisible_point p hn j a (map φ f) g t m deg hp pull persist
  rw [prepared_map_field,initialPolynomial_map_field] at kill
  obtain ⟨s,seq⟩ := line K φ (direction j a) kill
  have unit : 1 = s*φ (w j) := by simpa [direction] using congrFun seq j
  have coord : w j ≠ 0 := fun eq => one_ne_zero (by simpa only [eq,map_zero,mul_zero] using unit)
  refine ⟨coord,fun i => ?_⟩
  rw [map_div₀]
  apply (eq_div_iff (map_ne_zero φ |>.mpr coord)).mpr
  calc
    direction j a i * φ (w j) = (s*φ (w i))*φ (w j) := by rw [congrFun seq i]; rfl
    _ = φ (w i)*(s*φ (w j)) := by ring
    _ = φ (w i) := by rw [← unit,mul_one]

/-- The line bound for an ordinary point blowup of the cover. -/
theorem persistent_point_line (f : MvPowerSeries (Fin 3) k) (m : ℕ)
    (ord : (prepared p f).order = m) (hp : p ≤ m) (div : p ∣ m) :
    ∃ w : Fin 3 → k, w ≠ 0 ∧ ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K]
      (φ : k →+* K) (j : Fin 3) (a : Fin 3 → K) (g t : MvPowerSeries (Fin 3) K),
      subst (pointVariable j a) (map φ (prepared p f)) = X j^p*(g+t^p) →
      (2*m-p : ℕ) ≤ (prepared p g).order →
      w j ≠ 0 ∧ ∀ i, direction j a i = φ (w i / w j) :=
  divisible_point_line p (dvd_refl _) f m ord hp div

/-- Outside this one base-field direction the order of the cover equation
drops below p in the actual ambient local ring, at every lift. -/
theorem point_ambient_order_drop_off_line (f : MvPowerSeries (Fin 3) k)
    (ord : (prepared p f).order = p) :
    ∃ w : Fin 3 → k, w ≠ 0 ∧ ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K]
      (φ : k →+* K) (j : Fin 3) (a : Fin 3 → K) (g t : MvPowerSeries (Fin 3) K),
      subst (pointVariable j a) (map φ (prepared p f)) = X j^p*(g+t^p) →
      ¬ (w j ≠ 0 ∧ ∀ i, direction j a i = φ (w i / w j)) →
      (prepared p g).order < p ∧ ∀ b : MvPowerSeries (Fin 3) K,
        let A := MvPowerSeries (Fin 3) K
        let Q := LocalPolynomialOrder.center (maximalIdeal A) b
        algebraMap (Polynomial A) (Localization.AtPrime Q) (ArtinSchreier.coverPolynomial p 0 g) ∉
          maximalIdeal (Localization.AtPrime Q)^p := by
  obtain ⟨w,nz,line⟩ := persistent_point_line.{u,v} p f p ord le_rfl (dvd_refl _)
  refine ⟨w,nz,?_⟩
  intro K _ _ _ φ j a g t pull outside
  have low : (prepared p g).order < p := lt_of_not_ge (fun h =>
    outside (line K φ j a g t pull (by simpa only [show 2*p-p = p by omega] using h)))
  exact ⟨low,cover_ambient_order_drop p g low⟩

end Resolution.Inseparable
