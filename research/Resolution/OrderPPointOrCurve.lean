import research.Resolution.DivisibleOrderPointOrCurve

/-! Local multiplicity improvement for purely inseparable threefold
hypersurfaces whose prepared coefficient has order exactly p.
Either finitely many point blowups suffice or a smooth formal curve in
the original base gives improvement in one blowup. -/

noncomputable section
namespace Resolution.Inseparable
open MvPowerSeries PointTransform IsLocalRing
universe u v
variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- At each point blowup all geometric directions except the selected
rational point improve. At the last blowup every geometric direction improves. -/
inductive FinitePointImprovement (j : Fin 3) : TernarySeries k → Prop
  | last (f : TernarySeries k) (all : AtPersistentDirections.{u,v} p f (fun _ _ _ _ => False)) :
      FinitePointImprovement j f
  | next (f h : TernarySeries k) (b : Fin 3 → k)
      (step : subst (pointVariable j b) (prepared p f) = X j^p*h)
      (childOrder : (prepared p h).order = p)
      (unique : AtPersistentDirections.{u,v} p f (fun _ _ φ v =>
        v j ≠ 0 ∧ ∀ i, v i = v j*φ (direction j b i)))
      (child : FinitePointImprovement j h) : FinitePointImprovement j f

/-- The center is a smooth formal coordinate curve after a single base
parameter change over k. It is equimultiple in the transformed equation,
and every direction on its two base charts lowers the actual ambient order. -/
def ImprovingCurveCoordinates (f : TernarySeries k) (j : Fin 3) (e : TernarySeries k ≃ₐ[k] TernarySeries k) : Prop :=
    let h := prepared p (e f)
    CenterOrderAtLeast (other j) p h ∧
      ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K] (φ : k →+* K)
        (i l : Fin 3), i ≠ j → l ≠ j → i ≠ l → ∀ v : Fin 3 → K,
        ∃ g : TernarySeries K, subst (centerVariable {i} l v) (map φ h) = X l^p*g ∧
          (prepared p g).order < p ∧ ∀ b : TernarySeries K,
            let A := TernarySeries K
            let Q := LocalPolynomialOrder.center (maximalIdeal A) b
            algebraMap (Polynomial A) (Localization.AtPrime Q) (ArtinSchreier.coverPolynomial p 0 g) ∉
              maximalIdeal (Localization.AtPrime Q)^p

/-- A formal parameter change and a smooth curve that improve every
geometric direction. -/
def FormalCurveImprovement (f : TernarySeries k) : Prop :=
  ∃ j e, ImprovingCurveCoordinates.{u,v} p f j e

/-- No assumption about a pre-existing chart sequence is needed. Every
such formal germ admits finite geometric point improvement or a single
improving curve blowup, in arbitrary prime characteristic. -/
theorem order_p_point_or_curve (f : TernarySeries k) (ord : (prepared p f).order = p) :
    (∃ j, FinitePointImprovement.{u,v} p j f) ∨ FormalCurveImprovement.{u,v} p f := by
  obtain points | ⟨j,e,along,charts⟩ := divisible_order_point_or_curve.{u,v} p (dvd_refl _) f ord
  · obtain ⟨j,tree⟩ := points
    left
    refine ⟨j,?_⟩
    clear ord
    induction tree with
    | last g terminal => exact .last g terminal
    | next g h b step high unique _ ih => exact .next g h b step high unique ih
  · refine Or.inr ⟨j,e,along,fun K _ _ _ φ i l ij lj il v => ?_⟩
    obtain ⟨g,pull,low⟩ := charts K φ i l ij lj il v
    exact ⟨g,pull,low,cover_ambient_order_drop p g low⟩

end Resolution.Inseparable
