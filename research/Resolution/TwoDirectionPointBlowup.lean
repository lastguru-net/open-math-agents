import research.Resolution.TwoPointContactDirections
import research.Resolution.DiagonalContactImprovement

/-! Polynomial presentations of the three base-direction charts of a mixed
point blowup. In the two-direction case only one explicit rational
exceptional point can retain the original order. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.ContactSurface IsLocalRing AlgebraicGeometry AlgebraicGeometry.affineBlowUpAlgebra MvPolynomial
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => TernarySeries k

/-- The algebra of the actual cover chart with base and ordinate compatibility
in rational polynomial coordinates. -/
def IsTranslatedPolynomialPointChart (p : ℕ) (g F : A) (r : k) (j : Fin 3) (t : Fin 3 → k) (g' F' : A) : Prop :=
  let f := coverPolynomial p g F
  let f' := coverPolynomial p g' F'
  let π := AdjoinRoot.mk f
  let J := ordinateCurveIdeal (idealOfVars (Fin 3) k) 1 (-C r)
  let B := affineBlowUpAlgebra (J.map π) (π (Polynomial.C (X j)))
  let φ := algebraMap (AdjoinRoot f) B
  ∃ E : B ≃+* AdjoinRoot f',
    (∀ x : A, E (φ (π (Polynomial.C x)))=AdjoinRoot.of f' (Singularity.pointChart j t x)) ∧
    E (φ (π (Polynomial.X-Polynomial.C (C r))))=AdjoinRoot.of f' (X j)*AdjoinRoot.root f'

theorem translated_polynomial_point_chart_model (p : ℕ) [Fact p.Prime] [CharP k p] (g F : A) (r : k) (j : Fin 3) (t : Fin 3 → k)
    (power : coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (MvPowerSeries.C r))^p) :
    ∃ g' F' : A, Singularity.pointChart j t g=X j^(p-1)*g' ∧
      Singularity.pointChart j t (F-(-C r)^p+g*(-C r))=X j^p*F' ∧ IsTranslatedPolynomialPointChart p g F r j t g' F' := by
  let I := idealOfVars (Fin 3) k
  let D := affineBlowUpAlgebra I (X j)
  let φ := algebraMap A D
  obtain ⟨lin,con⟩ := point_order_coefficients p g F r power
  obtain ⟨u,v,lu,cv,B,coeff,ord⟩ := relative_mixed_blowup_chart p I (X j)
    (Ideal.subset_span (Set.mem_range_self j)) g F (-C r) 1 isUnit_one lin con
  have pres : ∃ e : D ≃ₐ[k] A, ∀ x : A, e (φ x)=Singularity.pointChart j t x := by
    have eq : coordinateIdeal (σ := Fin 3) k Set.univ=I := by simp [I,coordinateIdeal,idealOfVars]
    have chart := point_chart_presentation j t
    rw [eq] at chart
    exact chart
  obtain ⟨e,act⟩ := pres
  have pivot : e (φ (X j))=X j := (act _).trans (Singularity.pointChart_X_self j t)
  change φ ((1:A)^(p-1)*g)=(φ (X j))^(p-1)*u at lu
  change φ ((1:A)^p*F-(-C r)^p+1^(p-1)*g*(-C r))=(φ (X j))^p*v at cv
  simp only [one_pow,one_mul] at lu cv
  refine ⟨e u,e v,?_,?_,?_⟩
  · exact (act g).symm.trans ((congrArg e lu).trans (by rw [map_mul,map_pow,pivot]))
  · exact (act _).symm.trans ((congrArg e cv).trans (by rw [map_mul,map_pow,pivot]))
  let f := coverPolynomial p u v
  let f' := coverPolynomial p (e u) (e v)
  have assoc : Associated (f.map e.toRingEquiv) f' := by
    have eq : f.map e.toRingEquiv=f' := by simp [f,f',coverPolynomial]
    rw [eq]
  let T := AdjoinRoot.mapRingEquiv e.toRingEquiv f f' assoc
  have onBase (x : D) : T (AdjoinRoot.of f x)=AdjoinRoot.of f' (e x) := by
    exact AdjoinRoot.map_of e.toRingEquiv.toRingHom f f' assoc.symm.dvd x
  have onRoot : T (AdjoinRoot.root f)=AdjoinRoot.root f' := AdjoinRoot.map_root e.toRingEquiv.toRingHom f f' assoc.symm.dvd
  refine ⟨B.trans T,fun x => ?_,?_⟩
  · change T (B _)=_
    rw [coeff,onBase,act]
  · change T (B _)=_
    simp only [Polynomial.C_1,one_mul,map_neg,← sub_eq_add_neg] at ord
    rw [ord,map_mul,onBase,onRoot,pivot]

/-- The polynomial presentation with zero transverse translation. -/
abbrev IsPolynomialPointChart (p : ℕ) (g F : A) (r : k) (j : Fin 3) (g' F' : A) : Prop :=
  IsTranslatedPolynomialPointChart p g F r j 0 g' F'

theorem polynomial_point_chart_model (p : ℕ) [Fact p.Prime] [CharP k p] (g F : A) (r : k) (j : Fin 3)
    (power : coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (MvPowerSeries.C r))^p) :
    ∃ g' F' : A, Singularity.pointChart j 0 g=X j^(p-1)*g' ∧
      Singularity.pointChart j 0 (F-(-C r)^p+g*(-C r))=X j^p*F' ∧ IsPolynomialPointChart p g F r j g' F' :=
  translated_polynomial_point_chart_model p g F r j 0 power

/-- Every point of the exceptional fiber is covered by the three monic
charts below. A full-order prime occurs only on the singled-out chart,
at the indicated rational point of that chart. -/
theorem two_direction_blowup [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (axis : Fin 3) (g F : A) (r : k)
    (power : coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (MvPowerSeries.C r))^p)
    (contacts : ∀ l, l≠axis → X l∈Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g}) ⊔ (idealOfVars (Fin 3) k)^2) :
    HasPolynomialPointBlowup p g F r ∧ ∀ j : Fin 3, ∃ g' F' : A, IsPolynomialPointChart p g F r j g' F' ∧
      ∀ (Q : Ideal (Polynomial A)) [Q.IsPrime], Polynomial.C (X j)∈Q →
        algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g' F')∈(maximalIdeal (Localization.AtPrime Q))^p →
        j=axis ∧ let b := (frobeniusEquiv k p).symm (-constantCoeff F')
          Q=RingHom.ker (constantCoeff.comp (Polynomial.evalRingHom (C b : A))) := by
  refine ⟨point_blowup_of_closed_order p g F r power,fun j => ?_⟩
  obtain ⟨g',F',div,_,model⟩ := polynomial_point_chart_model p g F r j power
  have along := (point_order_coefficients p g F r power).1
  refine ⟨g',F',model,fun Q _ exc high => ?_⟩
  exact two_contact_point_fiber p axis j g g' F' (by simpa using along) contacts div Q exc high

/-- Diagonal tangent forms with two nonzero coefficients have at most
one full-order exceptional point even with arbitrary higher terms. -/
theorem diagonal_two_direction_blowup [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (odd : 3≤p)
    (axis : Fin 3) (g F : A) (r : k) (c : Fin 3 → k) (non : ∀ i, i≠axis → c i≠0)
    (tail : g-(∑ i, C (c i)*X i^(p-1))∈(idealOfVars (Fin 3) k)^p)
    (power : coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (MvPowerSeries.C r))^p) :
    HasPolynomialPointBlowup p g F r ∧ ∀ j : Fin 3, ∃ g' F' : A, IsPolynomialPointChart p g F r j g' F' ∧
      ∀ (Q : Ideal (Polynomial A)) [Q.IsPrime], Polynomial.C (X j)∈Q →
        algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g' F')∈(maximalIdeal (Localization.AtPrime Q))^p →
        j=axis ∧ let b := (frobeniusEquiv k p).symm (-constantCoeff F')
          Q=RingHom.ker (constantCoeff.comp (Polynomial.evalRingHom (C b : A))) := by
  apply two_direction_blowup p axis g F r power
  intro l ne
  exact diagonal_contact_direction p (p-1) (by omega) (by omega) g c l (non l ne)
    (by rwa [Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero])

end Resolution.ArtinSchreier
