import research.Resolution.TwoPointContactDirections
import research.Resolution.PointChartContact

/-! Two transverse contact equations single out one projective direction,
including at exceptional primes with nontrivial residue field. They remain
transverse in the corresponding preferred chart. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.ContactSurface IsLocalRing MvPolynomial
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k

/-- Homogeneous direction coordinates on the j-chart, translated by t. -/
def directionCoordinate (j : Fin 3) (t : Fin 3 → k) (i : Fin 3) : A := if i=j then 1 else X i+C (t i)

private theorem substituted_coordinate (j : Fin 3) (t : Fin 3 → k) (i : Fin 3) :
    Singularity.pointChart j t (X i : A)=X j*directionCoordinate j t i := by
  by_cases same : i=j
  · subst i; simp [directionCoordinate,Singularity.pointChart_X_self]
  · simp [directionCoordinate,same,Singularity.pointChart_X_of_ne _ same]

/-- Every exceptional prime of the strict transform of H satisfies the
original tangent equation in its residue field. -/
theorem point_tangent_at_prime (j : Fin 3) (t : Fin 3 → k) (H H' : A)
    (div : Singularity.pointChart j t H=X j*H') (P : Ideal A) (exc : X j∈P) (hit : H'∈P) :
    (∑ i, directionCoordinate j t i*C (constantCoeff (pderiv i H)))∈P := by
  let π := Ideal.Quotient.mk P
  let φ := Singularity.pointChart j t
  have axis (i : Fin 3) : φ (X i)=X j*directionCoordinate j t i := substituted_coordinate j t i
  have cmp : π.comp φ.toRingHom=(π.comp C).comp constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c; change π (φ (C c))=π (C (constantCoeff (C c)))
      rw [show φ (C c)=C c from φ.commutes c,constantCoeff_C]
    · intro i; change π (φ (X i))=π (C (constantCoeff (X i)))
      rw [axis,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr exc,zero_mul,constantCoeff_X,map_zero,map_zero]
  have atBase (f : A) : π (φ f)=π (C (constantCoeff f)) := RingHom.congr_fun cmp f
  have D := Singularity.X_mul_pderiv_pointChart_eq_sum j t H
  change X j*pderiv j (φ H)=∑ i, φ (X i*pderiv i H) at D
  simp only [map_mul,axis,mul_assoc,← Finset.mul_sum] at D
  have cancel := mul_left_cancel₀ (X_ne_zero j) D
  change φ H=X j*H' at div
  rw [div,pderiv_mul,pderiv_X_self,one_mul] at cancel
  have evaluated := congrArg π cancel
  have hz : π H'=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hit
  have xz : π (X j)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr exc
  simp only [map_add,map_mul,map_sum,atBase,hz,xz,zero_mul,add_zero] at evaluated
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [map_mul,map_sum] using evaluated.symm

/-- All full-order primes have nonzero third homogeneous coordinate.
On the preferred chart the two affine slopes are prescribed by the
original tangent equations. -/
theorem two_contact_preferred_chart (p : ℕ) [Fact p.Prime] [CharP k p] (j : Fin 3) (t : Fin 3 → k)
    (M M' F' : A) (H : Fin 2 → A) (along : M∈(idealOfVars (Fin 3) k)^(p-1))
    (contact : ∀ i, H i∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {M}))
    (rows : ∀ i l : Fin 2, constantCoeff (pderiv l.castSucc (H i))=if i=l then 1 else 0)
    (div : Singularity.pointChart j t M=X j^(p-1)*M') (Q : Ideal (Polynomial A)) [Q.IsPrime]
    (exc : Polynomial.C (X j)∈Q)
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p M' F')∈(maximalIdeal (Localization.AtPrime Q))^p) :
    let P := Q.comap Polynomial.C
    directionCoordinate j t 2∉P ∧ ∀ i : Fin 2,
      directionCoordinate j t i.castSucc+directionCoordinate j t 2*C (constantCoeff (pderiv 2 (H i)))∈P := by
  intro P
  have hp := (Fact.out : p.Prime).one_lt
  have tangent (i : Fin 2) : directionCoordinate j t i.castSucc+directionCoordinate j t 2*C (constantCoeff (pderiv 2 (H i)))∈P := by
    obtain ⟨H',eq,cert⟩ := polynomial_point_contact (p-1) (by omega) j t M (H i) M' along (contact i) div
    have mem := mixed_cover_contact_from_linear p M' F' _ cert
    change Polynomial.C H'∈Ideal.derivativeIter k (((p-1)-1)+1) _ at mem
    rw [show ((p-1)-1)+1=p-1 by omega] at mem
    have hit := derivative_contact_at_prime p (by omega) _ _ mem Q high
    have jet := point_tangent_at_prime j t (H i) H' eq P exc hit
    rw [Fin.sum_univ_castSucc] at jet
    simpa [rows,apply_ite,mul_ite] using jet
  refine ⟨fun missing => ?_,tangent⟩
  have vanish (i : Fin 2) : directionCoordinate j t i.castSucc∈P := by
    simpa using P.sub_mem (tangent i) (P.mul_mem_right (C (constantCoeff (pderiv 2 (H i)))) missing)
  apply P.one_notMem
  fin_cases j
  · simpa [directionCoordinate] using vanish 0
  · simpa [directionCoordinate] using vanish 1
  · simpa [directionCoordinate] using missing

end Resolution.ArtinSchreier
