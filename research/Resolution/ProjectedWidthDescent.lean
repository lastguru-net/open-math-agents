import research.Resolution.ProjectedPointBlowup
import research.Resolution.PowerSeriesParameterIdeal

/-! The width C and integer invariant γ do not increase in the third point
chart in the three-component case of Cossart–Piltant, Proposition 6.13. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable

/-- Difference between the minimum transverse coordinate sum and the two
coordinate infima, as in Cossart–Piltant (6.6), case 2. -/
def projectedWidth (P : Set (ℝ × ℝ)) : ℝ :=
  sInf ((fun x : ℝ × ℝ => x.1+x.2) '' P) - sInf (Prod.fst '' P) - sInf (Prod.snd '' P)

theorem width_after_point_image_signed {P Q : Set (ℝ × ℝ)}
    (image : ∀ w, w ∈ Q ↔ ∃ u ∈ P, u.1 ≤ w.1 ∧ u.1+u.2-1 ≤ w.2)
    (nonneg : ∀ u ∈ P, 0 ≤ u.1) (v : ℝ × ℝ) (mem : v ∈ P)
    (minSum : ∀ u ∈ P, v.1+v.2 ≤ u.1+u.2) :
    sInf (Prod.fst '' Q) = sInf (Prod.fst '' P) ∧
      sInf (Prod.snd '' Q) = v.1+v.2-1 ∧ 0 ≤ projectedWidth Q ∧
      projectedWidth Q ≤ v.1-sInf (Prod.fst '' P) := by
  let B := v.1+v.2
  let T (u : ℝ × ℝ) := (u.1,u.1+u.2-1)
  have tmem (u) (hu : u ∈ P) : T u ∈ Q := (image _).mpr ⟨u,hu,le_rfl,le_rfl⟩
  have pn : P.Nonempty := ⟨v,mem⟩
  have qn : Q.Nonempty := ⟨T v,tmem v mem⟩
  have bp : BddBelow (Prod.fst '' P) := ⟨0,by rintro _ ⟨u,hu,rfl⟩; exact (nonneg u hu)⟩
  have low (w) (hw : w ∈ Q) : 0 ≤ w.1 ∧ B-1 ≤ w.2 := by
    obtain ⟨u,hu,h1,h2⟩ := (image w).mp hw
    exact ⟨(nonneg u hu).trans h1,(sub_le_sub_right (minSum u hu) 1).trans h2⟩
  have bq : BddBelow (Prod.fst '' Q) := ⟨0,by rintro _ ⟨w,hw,rfl⟩; exact (low w hw).1⟩
  have eq1 : sInf (Prod.fst '' Q) = sInf (Prod.fst '' P) := by
    apply le_antisymm
    · apply le_csInf (pn.image _)
      rintro _ ⟨u,hu,rfl⟩
      exact csInf_le bq ⟨T u,tmem u hu,rfl⟩
    · apply le_csInf (qn.image _)
      rintro _ ⟨w,hw,rfl⟩
      obtain ⟨u,hu,h1,_⟩ := (image w).mp hw
      exact (csInf_le bp ⟨u,hu,rfl⟩).trans h1
  have eq2 : IsLeast (Prod.snd '' Q) (B-1) := ⟨⟨T v,tmem v mem,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact (low w hw).2⟩
  let sum (u : ℝ × ℝ) := u.1+u.2
  have eqB : IsLeast (sum '' P) B := ⟨⟨v,mem,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact minSum u hu⟩
  have bsum : BddBelow (sum '' Q) := ⟨B-1,by
    rintro _ ⟨w,hw,rfl⟩
    exact (low w hw).2.trans (le_add_of_nonneg_left (low w hw).1)⟩
  have bound := csInf_le bsum (show sum (T v) ∈ sum '' Q from ⟨_,tmem v mem,rfl⟩)
  have widthQ : 0 ≤ projectedWidth Q := by
    have floorSum : sInf (Prod.fst '' Q) + (B-1) ≤ sInf (sum '' Q) := by
      apply le_csInf (qn.image _)
      rintro _ ⟨w,hw,rfl⟩
      exact add_le_add (csInf_le bq ⟨w,hw,rfl⟩) (low w hw).2
    change 0 ≤ sInf (sum '' Q) - sInf (Prod.fst '' Q) - sInf (Prod.snd '' Q)
    rw [eq2.csInf_eq]
    linarith
  refine ⟨eq1,eq2.csInf_eq,widthQ,?_⟩
  change sInf (sum '' Q) - _ - _ ≤ _
  rw [eq1,eq2.csInf_eq]
  change sInf (sum '' Q) ≤ v.1+(v.1+v.2-1) at bound
  dsimp only [B]
  linarith

theorem width_after_point_image {P Q : Set (ℝ × ℝ)}
    (image : ∀ w, w ∈ Q ↔ ∃ u ∈ P, u.1 ≤ w.1 ∧ u.1+u.2-1 ≤ w.2)
    (nonneg : ∀ u ∈ P, 0 ≤ u.1 ∧ 0 ≤ u.2) (v : ℝ × ℝ) (mem : v ∈ P)
    (minSum : ∀ u ∈ P, v.1+v.2 ≤ u.1+u.2) :
    sInf (Prod.fst '' Q) = sInf (Prod.fst '' P) ∧
      sInf (Prod.snd '' Q) = v.1+v.2-1 ∧ 0 ≤ projectedWidth Q ∧
      ∀ u ∈ P, projectedWidth Q + (v.2-u.2) ≤ projectedWidth P := by
  obtain ⟨a,b,n,cap⟩ := width_after_point_image_signed image (fun u hu => (nonneg u hu).1) v mem minSum
  have least : IsLeast ((fun u : ℝ × ℝ => u.1+u.2) '' P) (v.1+v.2) :=
    ⟨⟨_,mem,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact minSum u hu⟩
  refine ⟨a,b,n,fun u hu => ?_⟩
  have bounded : BddBelow (Prod.snd '' P) := ⟨0,by rintro _ ⟨z,hz,rfl⟩; exact (nonneg z hz).2⟩
  have lower := csInf_le bounded (Set.mem_image_of_mem Prod.snd hu)
  unfold projectedWidth
  rw [least.csInf_eq]
  change projectedWidth Q + (v.2-u.2) ≤ _
  linarith only [cap,lower]

theorem projectedRegion_nonnegative {P : Set (Fin 3 → ℝ)} {D d e : ℝ}
    (bounds : ∀ x ∈ P, d ≤ x 1 ∧ e ≤ x 2) {u : ℝ × ℝ}
    (hu : u ∈ projectedRegion P D d e) : 0 ≤ u.1 ∧ 0 ≤ u.2 := by
  obtain ⟨x,hx,lt,h1,h2⟩ := hu
  exact ⟨(div_nonneg (sub_nonneg.mpr (bounds x hx).1) (sub_nonneg.mpr lt.le)).trans h1,
    (div_nonneg (sub_nonneg.mpr (bounds x hx).2) (sub_nonneg.mpr lt.le)).trans h2⟩

/-- For the actual strict transforms of a degree-p Artin–Schreier or pure
equation, the three-component secondary invariant γ=1+⌊C⌋ does not
increase in this point chart. The hypotheses are inequalities on the old
polyhedron, and no information about the vertices of the new one is assumed. -/
theorem point_chart_width_descent {k : Type*} [Field k] (p : ℕ) (hp : 1 < p)
    (M F M' F' : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lin : subst (chartVariable {0,1} 2) M = X 2^(p-1)*M')
    (con : subst (chartVariable {0,1} 2) F = X 2^p*F')
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2 ∧ D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let P := projectedRegion (polyhedron p M F) D d e
    let Q := projectedRegion (polyhedron p M' F') D d (D+d+e-1)
    projectedWidth Q ≤ projectedWidth P ∧ 1+⌊projectedWidth Q⌋₊ ≤ 1+⌊projectedWidth P⌋₊ := by
  intro P Q
  have law := projected_region_point_transform p hp M F M' F' D d e lin con
    (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2.2)
  obtain ⟨x,hx,lt,_,least,_⟩ := projected_slope_attained p M F D (d+e)
    (fun y hy => add_le_add (bounds y hy).1 (bounds y hy).2.1) slice
  let v := ((x 1-d)/(D-x 0),(x 2-e)/(D-x 0))
  have vm : v ∈ P := ⟨x,hx,lt,le_rfl,le_rfl⟩
  have sum (z : Fin 3 → ℝ) : projectedSlope D (d+e) z = (z 1-d)/(D-z 0)+(z 2-e)/(D-z 0) := by
    unfold projectedSlope
    rw [← add_div]
    ring
  have pos (z) (hz : z ∈ P) : 0 ≤ z.1 ∧ 0 ≤ z.2 :=
    projectedRegion_nonnegative (fun x hx => ⟨(bounds x hx).1,(bounds x hx).2.1⟩) hz
  have minSum (u) (hu : u ∈ P) : v.1+v.2 ≤ u.1+u.2 := by
    obtain ⟨y,hy,ly,h1,h2⟩ := hu
    have h := least.2 (show projectedSlope D (d+e) y ∈ _ from ⟨y,hy,ly,rfl⟩)
    rw [sum x,sum y] at h
    exact h.trans (add_le_add h1 h2)
  have desc : projectedWidth Q ≤ projectedWidth P := by
    simpa using (width_after_point_image law pos v vm minSum).2.2.2 v vm
  exact ⟨desc,Nat.add_le_add_left (Nat.floor_mono desc) 1⟩

/-- A point on the lowest sum face one unit above another point of the
old polygon forces a strict drop of γ. A fractional gap still yields the
corresponding quantitative decrease of the real width. -/
theorem point_chart_width_drop {k : Type*} [Field k] (p : ℕ) (hp : 1 < p)
    (M F M' F' : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lin : subst (chartVariable {0,1} 2) M = X 2^(p-1)*M')
    (con : subst (chartVariable {0,1} 2) F = X 2^p*F')
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2 ∧ D+d+e ≤ x 0+x 1+x 2) :
    let P := projectedRegion (polyhedron p M F) D d e
    let Q := projectedRegion (polyhedron p M' F') D d (D+d+e-1)
    ∀ u ∈ P, ∀ v ∈ P, (∀ z ∈ P, v.1+v.2 ≤ z.1+z.2) →
      projectedWidth Q + (v.2-u.2) ≤ projectedWidth P ∧
      (1 ≤ v.2-u.2 → 1+⌊projectedWidth Q⌋₊ < 1+⌊projectedWidth P⌋₊) := by
  intro P Q u hu v hv face
  have law := projected_region_point_transform p hp M F M' F' D d e lin con
    (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2.2)
  have pos (z) (hz : z ∈ P) : 0 ≤ z.1 ∧ 0 ≤ z.2 :=
    projectedRegion_nonnegative (fun x hx => ⟨(bounds x hx).1,(bounds x hx).2.1⟩) hz
  obtain ⟨wq,h⟩ := (width_after_point_image law pos v hv face).2.2
  have drop := h u hu
  refine ⟨drop,fun gap => ?_⟩
  have step : projectedWidth Q+1 ≤ projectedWidth P := (add_le_add_right gap _).trans drop
  have floorStep := Nat.floor_mono step
  rw [Nat.floor_add_one wq] at floorStep
  change ⌊projectedWidth Q⌋₊ + 1 ≤ ⌊projectedWidth P⌋₊ at floorStep
  exact Nat.add_lt_add_left floorStep 1

/-- Construct the prepared point transform from the orders of the input
coefficients. A unit vertical gap on the lowest face forces a strict drop
of the integer invariant for this actual transform. -/
theorem exists_prepared_point_chart_drop {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (M F : MvPowerSeries (Fin 3) k) (D d e : ℝ) (mord : ((p-1 : ℕ) : ℕ∞) ≤ M.order)
    (ford : (p : ℕ∞) ≤ F.order) (prep : IsPolyhedronPrepared p M F)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2 ∧ D+d+e ≤ x 0+x 1+x 2) :
    let P := projectedRegion (polyhedron p M F) D d e
    ∀ u ∈ P, ∀ v ∈ P, (∀ z ∈ P, v.1+v.2 ≤ z.1+z.2) → 1 ≤ v.2-u.2 →
      ∃ M' F' : MvPowerSeries (Fin 3) k,
        subst (chartVariable {0,1} 2) M = X 2^(p-1)*M' ∧ subst (chartVariable {0,1} 2) F = X 2^p*F' ∧
        IsPolyhedronPrepared p M' F' ∧
        1+⌊projectedWidth (projectedRegion (polyhedron p M' F') D d (D+d+e-1))⌋₊ < 1+⌊projectedWidth P⌋₊ := by
  intro P u hu v hv face gap
  have all : insert (2 : Fin 3) (↑({0,1} : Finset (Fin 3)) : Set (Fin 3)) = Set.univ := by
    ext i
    fin_cases i <;> decide
  obtain ⟨M',F',lin,con,prepared,_⟩ := exists_minimal_strict_transform p {0,1} 2 (by decide) M F
    (by rw [all,Set.image_univ,mem_span_range_X_pow_iff_le_order]; exact mord)
    (by rw [all,Set.image_univ,mem_span_range_X_pow_iff_le_order]; exact ford) prep
  exact ⟨M',F',lin,con,prepared,
    (point_chart_width_drop p (Fact.out : p.Prime).one_lt M F M' F' D d e lin con bounds u hu v hv face).2 gap⟩

end Resolution.ArtinSchreier
