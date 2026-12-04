import research.Resolution.ThirdChartTwoBoundary

/-! The repeated third-chart branch of Cossart–Piltant Lemma 6.15.
An equality at gamma two cannot persist through the next such blowup. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable

/-- At equality in the two-boundary to three-boundary transition, the first
transformed polygon has width one and fixed coordinate and sum minima.
The total lower bound persists throughout the intermediate polyhedron. -/
theorem third_chart_gamma_two_geometry {k : Type*} [Field k] (p : ℕ) (hp : 1 < p)
    (M F M₁ F₁ : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lin₁ : subst (chartVariable {0,1} 2) M = X 2^(p-1)*M₁)
    (con₁ : subst (chartVariable {0,1} 2) F = X 2^p*F₁)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2 ∧ D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let E := D+d+e-1
    let P := projectedRegion (polyhedron p M F) D d e
    let Q := projectedRegion (polyhedron p M₁ F₁) D d E
    let A := sInf (Prod.fst '' P)
    max 1 ⌈sInf (faceOrdinates P A)⌉₊ = 2 → 1+⌊projectedWidth Q⌋₊ = 2 →
      sInf (Prod.fst '' Q)=A ∧ sInf (Prod.snd '' Q)=A ∧ projectedWidth Q=1 ∧
      sInf ((fun u : ℝ × ℝ => u.1+u.2) '' Q)=2*A+1 ∧ sInf (faceOrdinates Q A)=A+1 ∧
      (∀ x ∈ polyhedron p M₁ F₁, d ≤ x 1 ∧ E ≤ x 2 ∧ D+d+E ≤ x 0+x 1+x 2) ∧
      (∃ x ∈ polyhedron p M₁ F₁, x 0 < D) := by
  intro E P Q A g₀ g₁
  let S := fun u : ℝ × ℝ => u.1+u.2
  let β := sInf (faceOrdinates P A)
  have b₀ (x) (hx : x ∈ polyhedron p M F) := And.intro (bounds x hx).1 (bounds x hx).2.1
  have φ := projected_region_point_transform p hp M F M₁ F₁ D d e lin₁ con₁
    (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2.2)
  obtain ⟨v,hv,least⟩ := projected_sum_witness p M F D d e b₀ slice
  have nonneg (u) (hu : u ∈ P) := projectedRegion_nonnegative b₀ hu
  obtain ⟨axis₁,axis₂,wq,_⟩ := width_after_point_image φ nonneg v hv least
  have lower : 0 ≤ A := by
    apply le_csInf ((show P.Nonempty from ⟨v,hv⟩).image _)
    rintro _ ⟨u,hu,rfl⟩
    exact (nonneg _ hu).1
  have oldB : IsLeast (S '' P) (S v) := ⟨⟨v,hv,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact least u hu⟩
  obtain ⟨vert,cap,_,eqcase⟩ := two_boundary_third_chart p hp M F M₁ F₁ D d e lin₁ con₁ bounds slice
  obtain ⟨_,eqβ,eqC⟩ := eqcase g₀.ge (g₀.trans g₁.symm).le
  change β=2 at eqβ
  change sInf (S '' P)-A=1 at eqC
  have W₁ : projectedWidth Q=1 := by
    have hi := cap.trans (min_le_right _ _)
    change projectedWidth Q ≤ β-(sInf (S '' P)-A) at hi
    rw [eqβ,eqC] at hi
    have n : ⌊projectedWidth Q⌋₊=1 := by omega
    have lo := Nat.floor_le wq
    rw [n,Nat.cast_one] at lo
    linarith
  have A₁ : sInf (Prod.fst '' Q) = A := axis₁
  have A₂ : sInf (Prod.snd '' Q) = A := by
    rw [oldB.csInf_eq] at eqC
    exact axis₂.trans (by change S v - 1 = A; linarith)
  have B₁ : sInf (S '' Q) = 2*A+1 := by
    unfold projectedWidth at W₁
    change sInf (S '' Q) - _ - _ = 1 at W₁
    rw [A₁,A₂] at W₁
    linarith
  have coords := point_chart_transverse_bounds p hp M F M₁ F₁ d (D+d+e) lin₁ con₁
    (fun x hx => ⟨(bounds x hx).1,(bounds x hx).2.2⟩)
  have Qlow : BddBelow (S '' Q) := ⟨0,by
    rintro _ ⟨q,hq,rfl⟩
    exact add_nonneg (projectedRegion_nonnegative coords hq).1 (projectedRegion_nonnegative coords hq).2⟩
  have next (x) (hx : x ∈ polyhedron p M₁ F₁) : d ≤ x 1 ∧ E ≤ x 2 ∧ D+d+E ≤ x 0+x 1+x 2 := by
    obtain ⟨h₁,h₂⟩ := coords x hx
    refine ⟨h₁,h₂,?_⟩
    by_cases lt : x 0 < D
    · let u := ((x 1-d)/(D-x 0),(x 2-E)/(D-x 0))
      have um : u ∈ Q := ⟨x,hx,lt,le_rfl,le_rfl⟩
      have su := csInf_le Qlow (Set.mem_image_of_mem S um)
      rw [B₁] at su
      have h : 1 ≤ (x 1-d)/(D-x 0)+(x 2-E)/(D-x 0) :=
        (show 1 ≤ 2*A+1 by linarith).trans su
      rw [← add_div] at h
      linarith only [(le_div_iff₀ (sub_pos.mpr lt)).mp h]
    · linarith
  have sl₁ : ∃ x ∈ polyhedron p M₁ F₁, x 0 < D := by
    have hit : (v.1, S v-1) ∈ Q := (φ _).mpr ⟨v,hv,le_rfl,le_rfl⟩
    obtain ⟨x,hx,lt,_,_⟩ := hit
    exact ⟨x,hx,lt⟩
  change sInf (faceOrdinates Q A) = A+β-1 at vert
  exact ⟨A₁,A₂,W₁,B₁,by rw [vert,eqβ]; ring,next,sl₁⟩

/-- If the two-boundary gamma and the first transformed gamma are both two,
the next third chart has width zero and gamma one. Only the initial
polyhedron is required to satisfy the transverse and total lower bounds. -/
theorem consecutive_third_charts_gamma_two {k : Type*} [Field k] (p : ℕ) (hp : 1 < p)
    (M F M₁ F₁ M₂ F₂ : MvPowerSeries (Fin 3) k) (D d e : ℝ)
    (lin₁ : subst (chartVariable {0,1} 2) M = X 2^(p-1)*M₁)
    (con₁ : subst (chartVariable {0,1} 2) F = X 2^p*F₁)
    (lin₂ : subst (chartVariable {0,1} 2) M₁ = X 2^(p-1)*M₂)
    (con₂ : subst (chartVariable {0,1} 2) F₁ = X 2^p*F₂)
    (bounds : ∀ x ∈ polyhedron p M F, d ≤ x 1 ∧ e ≤ x 2 ∧ D+d+e ≤ x 0+x 1+x 2)
    (slice : ∃ x ∈ polyhedron p M F, x 0 < D) :
    let E := D+d+e-1
    let P := projectedRegion (polyhedron p M F) D d e
    let Q := projectedRegion (polyhedron p M₁ F₁) D d E
    let R := projectedRegion (polyhedron p M₂ F₂) D d (D+d+E-1)
    let A := sInf (Prod.fst '' P)
    max 1 ⌈sInf (faceOrdinates P A)⌉₊ = 2 → 1+⌊projectedWidth Q⌋₊ = 2 →
      projectedWidth R = 0 ∧ 1+⌊projectedWidth R⌋₊ = 1 := by
  intro E P Q R A g₀ g₁
  let S := fun u : ℝ × ℝ => u.1+u.2
  obtain ⟨A₁,_,_,B₁,vert,next,sl₁⟩ := third_chart_gamma_two_geometry p hp M F M₁ F₁ D d e lin₁ con₁ bounds slice g₀ g₁
  have second := two_boundary_third_chart p hp M₁ F₁ M₂ F₂ D d E lin₂ con₂ next sl₁
  have upper := second.2.1.trans (min_le_right _ _)
  change projectedWidth R ≤ sInf (faceOrdinates Q (sInf (Prod.fst '' Q))) - (sInf (S '' Q)-sInf (Prod.fst '' Q)) at upper
  rw [A₁,B₁,vert] at upper
  have law₂ := projected_region_point_transform p hp M₁ F₁ M₂ F₂ D d E lin₂ con₂
    (fun x hx => (next x hx).1) (fun x hx => (next x hx).2.2)
  obtain ⟨t,ht,lowest⟩ := projected_sum_witness p M₁ F₁ D d E (fun x hx => ⟨(next x hx).1,(next x hx).2.1⟩) sl₁
  have nonnegR := (width_after_point_image law₂ (fun u hu => projectedRegion_nonnegative (fun x hx => ⟨(next x hx).1,(next x hx).2.1⟩) hu) t ht lowest).2.2.1
  change 0 ≤ projectedWidth R at nonnegR
  have result : projectedWidth R = 0 := by linarith
  exact ⟨result,by simp [result]⟩

end Resolution.ArtinSchreier
