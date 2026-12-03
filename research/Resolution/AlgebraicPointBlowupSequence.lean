import research.Resolution.CompletedPointBlowup
import research.Resolution.FormalDoublePointRegularity
import research.Resolution.PointBlowupSequence

/-! Termination for algebraic point-blowup sequences with a persistent
exceptional parameter and fixed residue fields, by passage to completions. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Scheme.IdealSheafData
universe u
section
variable {A L : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing L] [IsLocalRing L] [IsNoetherianRing L] (j : A →+* L) [IsLocalHom j]
local notation "φ" => adicCompletionRingHom (maximalIdeal A) (maximalIdeal L) j (map_maximalIdeal_le j)
private theorem completion_map_isLocal : IsLocalHom φ := by
  let ι := algebraMap A (AdicCompletion (maximalIdeal A) A)
  let ιL := algebraMap L (AdicCompletion (maximalIdeal L) L)
  have comp : (φ).comp ι = ιL.comp j := RingHom.ext fun x => adicCompletionRingHom_algebraMap _ _ j (map_maximalIdeal_le j) x
  apply ((local_hom_TFAE φ).out 2 0).mp
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, comp, ← Ideal.map_map]
  exact (Ideal.map_mono (f := ιL) (map_maximalIdeal_le j)).trans_eq AdicCompletion.maximalIdeal_eq_map.symm

private theorem completion_map_residue_onto [IsLocalHom φ] (res : Function.Surjective (ResidueField.map j)) :
    Function.Surjective (ResidueField.map φ) := by
  let ι := algebraMap A (AdicCompletion (maximalIdeal A) A)
  let ιL := algebraMap L (AdicCompletion (maximalIdeal L) L)
  intro x
  obtain ⟨l,rfl⟩ := (AdicCompletion.residueField_map_bijective L).surjective x
  obtain ⟨b,rfl⟩ := res l
  obtain ⟨a,rfl⟩ := residue_surjective (R := A) b
  refine ⟨ResidueField.map ι (residue A a),?_⟩
  simp only [ResidueField.map_residue]
  exact congrArg _ (adicCompletionRingHom_algebraMap _ _ j (map_maximalIdeal_le j) a)
end
/-- Along a tower of actual local point-blowup charts with a fixed exceptional
parameter and fixed residue fields, analytic normality at the first point and
analytic irreducibility along the tower imply eventual regularity of the
original local rings. -/
theorem regular_of_algebraic_point_charts (R : ℕ → Type u) [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]
    [∀ i, IsNoetherianRing (R i)] [∀ i, IsDomain (AdicCompletion (maximalIdeal (R i)) (R i))]
    [IsIntegrallyClosed (AdicCompletion (maximalIdeal (R 0)) (R 0))]
    (g : ∀ i, R i →+* R (i+1)) [∀ i, IsLocalHom (g i)] (t : ∀ i, R i)
    (dim : ringKrullDim (R 0) = 2) (nt : t 0 ≠ 0) (ct : t 0 ∈ maximalIdeal (R 0))
    (keep : ∀ i, g i (t i) = t (i+1)) (res : ∀ i, Function.Surjective (ResidueField.map (g i)))
    (chart : ∀ i, IsLocalizedBlowupChart (g i) (maximalIdeal (R i)) (t i)) :
    ∃ N : ℕ, ∀ n ≥ N, IsRegularLocalRing (R n) := by
  let B (i : ℕ) := AdicCompletion (maximalIdeal (R i)) (R i)
  let ι (i : ℕ) := algebraMap (R i) (B i)
  let β (i : ℕ) := adicCompletionRingHom _ _ (g i) (map_maximalIdeal_le (g i))
  let x (i : ℕ) := ι i (t i)
  let : ∀ i, IsNoetherianRing (B i) := fun i => isNoetherianRing_adicCompletion (maximalIdeal (R i))
  let : ∀ i, IsLocalHom (β i) := fun i => completion_map_isLocal (g i)
  have dimB : ringKrullDim (B 0) = 2 := (FormalPointChart.ringKrullDim_adicCompletion (R 0)).trans dim
  have nz : x 0 ≠ 0 := fun h => nt (AdicCompletion.of_injective (maximalIdeal (R 0)) (R 0)
    (h.trans (map_zero (ι 0)).symm))
  have mem : x 0 ∈ maximalIdeal (B 0) := map_nonunit (ι 0) _ ct
  have gt (i : ℕ) : β i (x i) = x (i+1) :=
    (adicCompletionRingHom_algebraMap _ _ (g i) (map_maximalIdeal_le (g i)) (t i)).trans
      (congrArg (ι (i+1)) (keep i))
  obtain ⟨N,hN⟩ := regular_of_successive_charts B β x dimB nz mem gt
    (fun i => completion_map_residue_onto (g i) (res i))
    (fun i => Or.inr ((chart i).complete_of_residue_surjective (res i)))
  exact ⟨N,fun n hn => (FormalPointChart.regular_completion_iff (R n)).mp (hN n hn)⟩

/-- Closed points on successive algebraic surface blowups eventually become
regular if the exceptional parameter and residue fields persist, the first
point is analytically normal, and the later points are analytically irreducible. -/
theorem algebraic_point_blowup_sequence_eventually_regular (X : ℕ → Scheme.{u}) (p : ∀ i, X i)
    (π : ∀ i, X (i+1) ⟶ X i) (centerMap : ∀ i, π i (p (i+1)) = p i)
    (closed : ∀ i, IsClosed {p i})
    (blow : ∀ i, IsBlowUp (vanishingIdeal (⟨{p i}, closed i⟩ : Closeds (X i))) (π i))
    [∀ i, IsIntegral (X i)] [∀ i, IsLocallyNoetherian (X i)]
    [∀ i, IsDomain (AdicCompletion (maximalIdeal ((X i).presheaf.stalk (p i))) ((X i).presheaf.stalk (p i)))]
    [IsIntegrallyClosed (AdicCompletion (maximalIdeal ((X 0).presheaf.stalk (p 0))) ((X 0).presheaf.stalk (p 0)))]
    (dim : ringKrullDim ((X 0).presheaf.stalk (p 0)) = 2)
    (t : ∀ i, maximalIdeal ((X i).presheaf.stalk (p i))) (nt : (t 0).val ≠ 0)
    (keep : ∀ i, pointedStalkMap (π i) (centerMap i) (t i) = (t (i+1)).val)
    (res : ∀ i, Function.Surjective (ResidueField.map (pointedStalkMap (π i) (centerMap i))))
    (exceptional : ∀ i, (maximalIdeal ((X i).presheaf.stalk (p i))).map (pointedStalkMap (π i) (centerMap i)) =
      Ideal.span {(t (i+1)).val}) :
    ∃ N : ℕ, ∀ n ≥ N, IsRegularLocalRing ((X n).presheaf.stalk (p n)) := by
  apply regular_of_algebraic_point_charts (fun i => (X i).presheaf.stalk (p i))
    (fun i => pointedStalkMap (π i) (centerMap i)) (fun i => (t i).val) dim nt (t 0).property keep res
  intro i
  exact point_blowup_stalk_chart (π i) (centerMap i) (closed i) (blow i) (t i) (by rw [keep,exceptional])

end Resolution.Lipman
