import research.Resolution.RefinedArtinSchreierFace
import research.Resolution.NoetherianCompletion
import research.Resolution.RegularLocalNormality
import research.Resolution.FormalDoublePointRegularity

/-! At the smallest first exponent on the constant-term face, higher
linear terms preserve the exceptional residue-order bound. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp IsLocalRing
variable {k : Type*} [Field k]

/-- Earlier exponents have smaller supporting weight, or the same weight
and strictly smaller first exponent. -/
def earlierFaceExponent (w : Fin 2 → ℕ) (b d : Fin 2 →₀ ℕ) : Prop :=
  weight w b < weight w d ∨ (weight w b = weight w d ∧ b 0 < d 0)

private theorem no_earlier_iff (w : Fin 2 → ℕ) (b d : Fin 2 →₀ ℕ) :
    ¬ earlierFaceExponent w b d ↔ weight w d ≤ weight w b ∧ (weight w d = weight w b → d 0 ≤ b 0) := by
  unfold earlierFaceExponent
  omega

/-- For every completed translation, either an earlier face exponent
appears or the distinguished coefficient survives with the same order
bound as in the purely inseparable calculation. At zero translation the
first alternative is impossible. -/
theorem completed_mixed_face_order (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 2) (Polynomial k)) (w : Fin 2 → ℕ) (i m a : ℕ) (G : Polynomial k)
    (fac : coeff (planeIndex i m) F = Polynomial.X^a*G) (nz : G ≠ 0)
    (prepared : p ∣ i → p ∣ m → ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) F)
    (lin : ∀ b, coeff b M ≠ 0 → (p-1)*weight w (planeIndex i m) ≤ p*weight w b ∧
      ((p-1)*weight w (planeIndex i m) = p*weight w b → (p-1)*i < p*b 0))
    (old : ∀ b, earlierFaceExponent w b (planeIndex i m) → coeff b F = 0)
    (P : Polynomial k) (irr : Irreducible P) (deg : 0 < P.natDegree) (axis : a=0 ∨ ¬ P ∣ Polynomial.X) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    let toPoint := fun f : MvPowerSeries (Fin 2) (Polynomial k) =>
      map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
    let T := fun z : MvPowerSeries (Fin 2) S => toPoint F-z^p+toPoint M*z
    let prior := fun z => ∃ b, earlierFaceExponent w b (planeIndex i m) ∧ coeff b (T z) ≠ 0
    ¬ prior 0 ∧ ∀ z, prior z ∨
      (coeff (planeIndex i m) (T z) ≠ 0 ∧ ∀ n : ℕ, coeff (planeIndex i m) (T z) ∈ maximalIdeal S^n →
        n ≤ 1+G.natDegree/P.natDegree ∧
        ((¬ p ∣ i ∨ ¬ p ∣ m ∨ p ∣ n) → n ≤ G.natDegree/P.natDegree) ∧
        (a=0 → 1 < P.natDegree → 1 < G.natDegree → n < G.natDegree)) := by
  intro I R S toPoint T prior
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let : IsNoetherianRing S := Resolution.Lipman.isNoetherianRing_adicCompletion (maximalIdeal R)
  let : IsRegularLocalRing S := (Resolution.Lipman.FormalPointChart.regular_completion_iff R).mpr inferInstance
  let : IsDomain S := Singularity.Algebra.isDomain_of_isRegularLocalRing S
  let φ : k →+* S := (algebraMap R S).comp ((algebraMap (Polynomial k) R).comp Polynomial.C)
  let : CharP S p := charP_of_injective_ringHom φ.injective p
  let d := planeIndex i m
  have source (V : MvPowerSeries (Fin 2) (Polynomial k)) (b : Fin 2 →₀ ℕ)
      (active : coeff b (toPoint V) ≠ 0) : coeff b V ≠ 0 := by
    intro hz
    exact active (by simp [toPoint,coeff_map,hz])
  have unchanged : T 0 = toPoint F := by simp [T,zero_pow (Fact.out : p.Prime).ne_zero]
  constructor
  · rintro ⟨b,early,active⟩
    rw [unchanged] at active
    exact source F b active (old b early)
  · intro z
    by_cases earlier : prior z
    · exact Or.inl earlier
    right
    have eq : coeff d (T z) = coeff d (toPoint F-z^p) := by
      apply translation_on_first_face p w d (toPoint M) (toPoint F) z
      · exact fun b active => lin b (source M b active)
      · exact fun b active => (no_earlier_iff w b d).mp (fun bad => source F b active (old b bad))
      · exact fun b active => (no_earlier_iff w b d).mp (fun bad => earlier ⟨b,bad,active⟩)
    change coeff d (T z) ≠ 0 ∧ _
    rw [eq]
    have bound := completed_slice_order_bound p F i m a G fac nz prepared P irr deg axis z
    refine ⟨?_,fun n mem => bound n (eq ▸ mem)⟩
    intro hz
    have high := (bound (2+G.natDegree/P.natDegree) (hz ▸ Ideal.zero_mem _)).1
    omega

end Resolution.ArtinSchreier
