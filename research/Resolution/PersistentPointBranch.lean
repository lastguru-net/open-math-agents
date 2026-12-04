import research.Resolution.TransversePreparedTangent
import research.Resolution.PreparedPointOverlap

/-! Selection of the unique possible point of order p over the original
field, using one fixed affine chart along a persistent branch. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries PointTransform
universe u v
variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
abbrev TernarySeries (k : Type*) [Field k] := MvPowerSeries (Fin 3) k

/-- A test on the homogeneous direction of every geometric point retaining
order p after a point blowup, with arbitrary cleaning of the divided equation. -/
def AtDividedDirections (m : ℕ) (f : TernarySeries k)
    (test : ∀ (K : Type v) [Field K], (k →+* K) → (Fin 3 → K) → Prop) : Prop :=
  ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K] (φ : k →+* K)
    (l : Fin 3) (a : Fin 3 → K) (g t : TernarySeries K),
    subst (pointVariable l a) (map φ (prepared p f)) = X l^m*(g+t^p) →
    m ≤ (prepared p g).order → test K φ (direction l a)

/-- Persistent directions for the ordinary cover blowup. -/
def AtPersistentDirections (f : TernarySeries k)
    (test : ∀ (K : Type v) [Field K], (k →+* K) → (Fin 3 → K) → Prop) : Prop := AtDividedDirections.{u,v} p p f test

omit [Fact p.Prime] [CharP k p] [PerfectField k] in
private theorem map_point_pull {K : Type v} [Field K] (φ : k →+* K) (j : Fin 3) (b : Fin 3 → k)
    (f h : TernarySeries k) (pull : subst (pointVariable j b) f = X j^p*h) :
    subst (pointVariable j (φ ∘ b)) (map φ f) = X j^p*map φ h := by
  have eq := congrArg (map φ) pull
  rw [map_subst (point_hasSubst j b)] at eq
  have V : (fun i => map φ (pointVariable j b i)) = pointVariable j (φ ∘ b) := by
    funext i
    by_cases ij : i = j <;> simp [pointVariable,ij]
  simpa only [V,map_mul,map_pow,map_X] using eq

/-- Some base-field affine chart contains every geometrically persistent point. -/
theorem exists_divisible_chart {m : ℕ} (div : p ∣ m) (f : TernarySeries k) (ord : (prepared p f).order = m) :
    ∃ j : Fin 3, AtDividedDirections.{u,v} p m f (fun _ _ _ v => v j ≠ 0) := by
  obtain ⟨w,nz,line⟩ := divisible_point_line.{u,v} p div f m ord le_rfl div
  obtain ⟨j,wj⟩ := Function.ne_iff.mp nz
  refine ⟨j,?_⟩
  intro K _ _ _ φ l a g t pull high
  obtain ⟨wl,eq⟩ := line K φ l a g t pull (by simpa only [show 2*m-m = m by omega] using high)
  rw [eq j]
  exact (map_ne_zero φ).mpr (div_ne_zero wj wl)

/-- Specialization to division by the characteristic. -/
theorem exists_persistent_chart (f : TernarySeries k) (ord : (prepared p f).order = p) :
    ∃ j : Fin 3, AtPersistentDirections.{u,v} p f (fun _ _ _ v => v j ≠ 0) :=
  exists_divisible_chart.{u,v} p (dvd_refl _) f ord

/-- The exceptional plane condition persists at each further step. -/
theorem transverse_contains_divided {m : ℕ} (div : p ∣ m) (f : TernarySeries k) (ord : (prepared p f).order = m) (j : Fin 3)
    (plane : hasTransverseTerm p m j f) :
    AtDividedDirections.{u,v} p m f (fun _ _ _ v => v j ≠ 0) := by
  intro K _ _ _ φ l a g t pull high
  apply divisible_direction_transverse p div j l a (map φ f) g t
    (by rwa [prepared_map_field,order_map_field]) (hasTransverseTerm_map p φ plane) _ high
  rwa [prepared_map_field]

/-- Specialization to division by the characteristic. -/
theorem transverse_contains (f : TernarySeries k) (ord : (prepared p f).order = p) (j : Fin 3)
    (plane : transverseTangent p j f) :
    AtPersistentDirections.{u,v} p f (fun _ _ _ v => v j ≠ 0) :=
  transverse_contains_divided.{u,v} p (dvd_refl _) f ord j plane

/-- Either the order drops everywhere or a base-field point on the chosen
chart retains it. The conclusion compares every chart over every perfect
extension to precisely that point. -/
theorem divisible_chart_step {m : ℕ} (div : p ∣ m) (f : TernarySeries k) (ord : (prepared p f).order = m) (j : Fin 3)
    (contains : AtDividedDirections.{u,v} p m f (fun _ _ _ v => v j ≠ 0)) :
    AtDividedDirections.{u,v} p m f (fun _ _ _ _ => False) ∨
      ∃ (b : Fin 3 → k) (h : TernarySeries k),
        subst (pointVariable j b) (prepared p f) = X j^m*h ∧
        (prepared p h).order = m ∧ hasTransverseTerm p m j h ∧
        AtDividedDirections.{u,v} p m f (fun _ _ φ v =>
          v j ≠ 0 ∧ ∀ i, v i = v j*φ (direction j b i)) := by
  classical
  obtain ⟨w,_,line⟩ := divisible_point_line.{u,v} p div f m ord le_rfl div
  by_cases wj : w j = 0
  · left
    intro K _ _ _ φ l a g t pull high
    obtain ⟨_,eq⟩ := line K φ l a g t pull (by simpa only [show 2*m-m = m by omega] using high)
    exact contains K φ l a g t pull high (by rw [eq j,wj,zero_div,map_zero])
  let b (i : Fin 3) := w i/w j
  have db (i : Fin 3) : direction j b i = w i/w j := by
    by_cases ij : i = j <;> simp [direction,b,ij,wj]
  obtain ⟨h,hp⟩ := exists_point_transform j b (prepared p f) m ord.ge
  have agree : AtDividedDirections.{u,v} p m f (fun _ _ φ v =>
      v j ≠ 0 ∧ ∀ i, v i = v j*φ (direction j b i)) := by
    intro K _ _ _ φ l a g t pull high
    obtain ⟨wl,eq⟩ := line K φ l a g t pull (by simpa only [show 2*m-m = m by omega] using high)
    refine ⟨contains K φ l a g t pull high,fun i => ?_⟩
    rw [eq i,eq j,db,← map_mul]
    congr 1
    field_simp
  by_cases high : m ≤ (prepared p h).order
  · obtain ⟨ho,pl⟩ := transverse_of_divisible_point p div j b f h 0 ord (by simpa [zero_pow (Fact.out : p.Prime).ne_zero] using hp) high
    exact Or.inr ⟨b,h,hp,ho,pl,agree⟩
  left
  intro K _ _ _ φ l a g t pull persist
  obtain ⟨nz,eq⟩ := agree K φ l a g t pull persist
  have unit : direction l a j*φ (direction j b l) = 1 := (eq l).symm.trans (by simp [direction])
  have scale (i : Fin 3) : direction j (φ ∘ b) i = φ (direction j b i) := by
    by_cases ij : i = j <;> simp [direction,ij]
  have bn : direction j (φ ∘ b) l ≠ 0 := by
    rw [scale]
    intro z
    simp only [z,mul_zero,zero_ne_one] at unit
  have norm (i : Fin 3) : direction l a i*direction j (φ ∘ b) l = direction j (φ ∘ b) i := by
    rw [scale,scale,eq i]
    calc
      _ = φ (direction j b i)*(direction l a j*φ (direction j b l)) := by ring
      _ = _ := by rw [unit,mul_one]
  have le := overlap_divisible_order_le p div l j a (φ ∘ b) bn norm _ _ _ pull (map_point_pull m φ j b _ h hp)
  have clean : prepared p (g+t^p) = prepared p g := by
    simpa only [add_sub_cancel_right] using (prepared_translate p (g+t^p) t).symm
  rw [clean,prepared_map_field,order_map_field] at le
  exact high (persist.trans le)

/-- Specialization to division by the characteristic. -/
theorem persistent_chart_step (f : TernarySeries k) (ord : (prepared p f).order = p) (j : Fin 3)
    (contains : AtPersistentDirections.{u,v} p f (fun _ _ _ v => v j ≠ 0)) :
    AtPersistentDirections.{u,v} p f (fun _ _ _ _ => False) ∨
      ∃ (b : Fin 3 → k) (h : TernarySeries k),
        subst (pointVariable j b) (prepared p f) = X j^p*h ∧
        (prepared p h).order = p ∧ transverseTangent p j h ∧
        AtPersistentDirections.{u,v} p f (fun _ _ φ v =>
          v j ≠ 0 ∧ ∀ i, v i = v j*φ (direction j b i)) :=
  divisible_chart_step.{u,v} p (dvd_refl _) f ord j contains

end Resolution.Inseparable
