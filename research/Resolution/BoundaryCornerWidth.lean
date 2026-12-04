import research.Resolution.BoundaryCornerPolygon
import research.Resolution.ThirdChartTwoBoundary

noncomputable section
namespace Resolution.ArtinSchreier

private theorem projectedWidth_swap (P : Set (ℝ × ℝ)) : projectedWidth (Prod.swap '' P)=projectedWidth P := by
  simp only [projectedWidth,Set.image_image,Prod.fst_swap,Prod.snd_swap]
  simp only [add_comm]
  ring

/-- Either coordinate corner decreases the width weakly. Swapping the two
transverse coordinates interchanges the charts and preserves the width. -/
theorem BoundaryChart.width_le (c : BoundaryChart) (P : Set (ℝ × ℝ))
    (nonneg : ∀ u ∈ P, 0 ≤ u.1 ∧ 0 ≤ u.2) (v : ℝ × ℝ) (hv : v ∈ P)
    (least : ∀ u ∈ P, v.1+v.2 ≤ u.1+u.2) : projectedWidth (c.region P) ≤ projectedWidth P := by
  have third (Q : Set (ℝ × ℝ)) (nn : ∀ u ∈ Q, 0 ≤ u.1 ∧ 0 ≤ u.2) (z : ℝ × ℝ) (hz : z ∈ Q)
      (low : ∀ u ∈ Q, z.1+z.2 ≤ u.1+u.2) : projectedWidth (BoundaryChart.third.region Q) ≤ projectedWidth Q := by
    simpa using (width_after_point_image (P := Q) (Q := BoundaryChart.third.region Q)
      (fun _ => Iff.rfl) nn z hz low).2.2.2 z hz
  cases c with
  | third => exact third P nonneg v hv least
  | second =>
    have swap : BoundaryChart.third.region (Prod.swap '' P)=Prod.swap '' (BoundaryChart.second.region P) := by
      ext z
      constructor
      · rintro ⟨_,⟨u,hu,rfl⟩,le⟩
        refine ⟨z.swap,⟨u,hu,?_,le.1⟩,Prod.swap_swap z⟩
        simpa [BoundaryChart.pointMap,add_comm] using le.2
      · rintro ⟨z,⟨u,hu,le⟩,rfl⟩
        exact ⟨u.swap,⟨u,hu,rfl⟩,le.2,by simpa [BoundaryChart.pointMap,add_comm] using le.1⟩
    have result := third (Prod.swap '' P) (by rintro _ ⟨u,hu,rfl⟩; exact ⟨(nonneg u hu).2,(nonneg u hu).1⟩)
      v.swap ⟨v,hv,rfl⟩ (by rintro _ ⟨u,hu,rfl⟩; simpa [add_comm] using least u hu)
    rwa [swap,projectedWidth_swap,projectedWidth_swap] at result

end Resolution.ArtinSchreier
