import research.Resolution.FullContactPointImprovement
import research.Resolution.AlgebraicMixedCurveBlowup

/-! A permissible mixed-cover curve cut out by two independent base
contact equations lowers order on both exceptional charts over D(d). -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.ContactSurface IsLocalRing AlgebraicGeometry
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k

/-- On the open where the ordinate is defined, the two base directions
cover the blowup. In each chart the divided equation has order below p
at every exceptional prime, with arbitrary residue field. -/
def ImprovesOnTwoCurveCharts (p : ℕ) (g F H K d z : A) : Prop :=
  let L := Localization.Away d
  let β := algebraMap A L
  let G := coverPolynomial p (β g) (β F)
  let π := AdjoinRoot.mk G
  let J := ordinateCurveIdeal (Ideal.span {β H,β K}) (β d) (β z)
  let dirs : Set (AdjoinRoot G) := {AdjoinRoot.of G (β H),AdjoinRoot.of G (β K)}
  let U := Ideal.span (insert (π (Polynomial.C (β d)*Polynomial.X+Polynomial.C (β z))) dirs)
  (J.map π=U ∧ ∀ x : affineBlowUp U, ∃ v : dirs,
    x∈(affineBlowUp.chart U ⟨v,Ideal.subset_span (Set.mem_insert_of_mem _ v.2)⟩).opensRange) ∧
  ∀ v∈({H,K} : Set A), let a := Polynomial.C (β v)
    let B := affineBlowUpAlgebra J a
    let φ := algebraMap (Polynomial L) B
    ∃ G' : B, φ G=φ a^p*G' ∧ ∀ (Q : Ideal B) [Q.IsPrime], φ a∈Q →
      algebraMap B (Localization.AtPrime Q) G'∉(maximalIdeal (Localization.AtPrime Q))^p

theorem two_contact_curve_improves (p : ℕ) [Fact p.Prime] [CharP k p] (g F H K d z : A)
    (hH : H∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g})) (hK : K∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g}))
    (nz : d≠0) (lin : d^(p-1)*g∈Ideal.span {H,K}^(p-1)) (con : d^p*F-z^p+d^(p-1)*g*z∈Ideal.span {H,K}^p) :
    ImprovesOnTwoCurveCharts p g F H K d z := by
  unfold ImprovesOnTwoCurveCharts
  intro L β G π J dirs U
  let I := Ideal.span ({H,K} : Set A)
  let T := Ideal.span ({β H,β K} : Set L)
  have im : I.map β=T := by rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  let : CharP L p := charP_of_injective_ringHom
    (IsLocalization.injective L (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero nz))) p
  have lm := Ideal.mem_map_of_mem β lin
  have cm := Ideal.mem_map_of_mem β con
  change _∈(I^(p-1)).map β at lm
  change _∈(I^p).map β at cm
  rw [Ideal.map_pow,im,map_mul,map_pow] at lm
  rw [Ideal.map_pow,im,map_add,map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow] at cm
  obtain ⟨ambient,ideal,cover⟩ := mixed_curve_blowup L p (β g) (β F) (β H) (β K) (β d) (β z) lm cm
  have along : G∈J^p := ((J^p).unit_mul_mem_iff_mem (((IsLocalization.Away.algebraMap_isUnit d).map Polynomial.C).pow p)).mp ambient
  have passes (n : ℕ) : (Ideal.derivativeIter k n (Ideal.span {g})).map β≤Ideal.derivativeIter k n (Ideal.span {β g}) := by
    induction n with
    | zero => simp [Ideal.map_span,Set.image_singleton]
    | succ n ih =>
      rw [Ideal.derivativeIter_succ,Ideal.derivativeIter_succ]
      exact (Ideal.derivative_map_le (Submonoid.powers d) _).trans (Ideal.derivative_mono ih)
  refine ⟨⟨ideal,cover⟩,?_⟩
  intro v hv a B θ
  have member : v∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g}) := by
    rcases hv with rfl|h; exact hH; exact Set.mem_singleton_iff.mp h ▸ hK
  have loc := passes _ (Ideal.mem_map_of_mem β member)
  have cert := mixed_cover_contact_over (k := k) p (β g) (β F) _ loc
  have hp := (Fact.out : p.Prime).one_lt
  change a∈Ideal.derivativeIter k (((p-1)-1)+1) (Ideal.span {G}) at cert
  rw [show ((p-1)-1)+1=p-1 by omega] at cert
  have tv : β v∈T := im ▸ Ideal.mem_map_of_mem β (Ideal.subset_span hv : v∈I)
  have aj : a∈J := (le_sup_left : T.map Polynomial.C≤J) (Ideal.mem_map_of_mem Polynomial.C tv)
  exact chart_order_drops (k := k) J (IsNoetherian.noetherian _) a aj p (by omega) G along
    ((le_sup_left : Ideal.derivativeIter k (p-1) (Ideal.span {G})≤_ ⊔ J^2) cert)

end Resolution.ArtinSchreier
