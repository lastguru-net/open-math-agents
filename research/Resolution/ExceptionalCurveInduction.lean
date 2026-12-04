import research.Resolution.RecenterExceptionalCurve

/-! Terminating selection of regular exceptional curve centers in a
borderline threefold model. Every choice of chart admits transformed
coefficients. The recursive step tests primes in the ambient local
ring and recenters at the curve it finds. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]
local notation "S" => TernarySeries k
local notation:max "Base" i:arg => MvPowerSeries {l : Fin 3 // l≠i} k

theorem section_divides_center_power (i j : Fin 3) (ij : i≠j) (a : Base i) (n : ℕ) (f : S)
    (along : f ∈ (Ideal.span {X j,X i})^n) : X j^n ∣ sectionPull i j a f := by
  let φ := sectionPull (k := k) i j a
  have maps : (Ideal.span {X j,X i}).map φ.toRingHom ≤ Ideal.span {X j} := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ (rfl|h)
    · change φ (X j)∈Ideal.span {X j}
      rw [show φ (X j)=X j from (substAlgHom_X _ _).trans (if_neg ij.symm)]
      exact Ideal.subset_span (by simp)
    · obtain rfl := Set.mem_singleton_iff.mp h
      change φ (X i)∈Ideal.span {X j}
      rw [show φ (X i)=X j*(X i+transverseBase i a) from (substAlgHom_X _ _).trans (if_pos rfl),Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
  have mem := Ideal.mem_map_of_mem φ.toRingHom along
  rw [Ideal.map_pow] at mem
  have image := Ideal.pow_right_mono maps n mem
  rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at image

/-- A finite-branch-length procedure for the exceptional curves: on
either chart one can form the strict transform, and for every remaining
order-p curve prime on its exceptional divisor one can take its regular
graph as the next center and repeat. Leaves have no such prime.
Branch lengths need not have a uniform bound. -/
def TerminatesExceptionalCurves (p : ℕ) (i j : Fin 3) (M₀ F₀ : S) : Prop :=
  ∀ C : S → S → Prop, (∀ M F : S, (∀ (u v : Fin 3), AxisOrder i j u v → ∀ a : Base u,
      ∃ g G : S, sectionPull u v a M=X v^(p-1)*g ∧ sectionPull u v a F=X v^p*G ∧
        ∀ (Q : Ideal (Polynomial S)) [Q.IsPrime], (Q.comap Polynomial.C).height≤2 → Polynomial.C (X v)∈Q →
          algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g G)∈(maximalIdeal (Localization.AtPrime Q))^p →
          ∃ (b : Base u) (t : S) (U : S ≃ₐ[k] S),
            let P := Q.comap Polynomial.C
            P=Ideal.span {X v,X u+transverseBase u b} ∧ Q=LocalPolynomialOrder.center P t ∧
            P.map U.toRingHom=Ideal.span {X v,X u} ∧
            C (U g) (U (t^p-g*t+G))) → C M F) → C M₀ F₀

theorem exceptional_curve_induction (p : ℕ) [Fact p.Prime] [CharP k p] (i j : Fin 3) (ij : i≠j)
    (M F : S) (ord : M.order≤(p-1:ℕ)) (alongM : M∈(Ideal.span {X i,X j})^(p-1))
    (alongF : F∈(Ideal.span {X i,X j})^p)
    (acc : Acc (fun next old : S×S => IsMovingCurveTransform p i j old next) (M,F)) :
    TerminatesExceptionalCurves p i j M F := by
  intro C step
  suffices general : ∀ s : S×S, Acc (fun next old : S×S => IsMovingCurveTransform p i j old next) s →
      s.1.order≤(p-1:ℕ) → s.1∈(Ideal.span {X i,X j})^(p-1) → s.2∈(Ideal.span {X i,X j})^p →
      C s.1 s.2 by exact general _ acc ord alongM alongF
  intro s accessible
  induction accessible with
  | intro s preceding ih =>
    intro bound hm hf
    apply step
    intro u v axes a
    have uv : u≠v := by rcases axes with h|h <;> rw [h.1,h.2]; exacts [ij,ij.symm]
    have J : (Ideal.span {X v,X u} : Ideal S)=Ideal.span {X i,X j} := by
      rcases axes with h|h
      · rw [h.1,h.2,Set.pair_comm]
      · rw [h.1,h.2]
    obtain ⟨g,lin⟩ := section_divides_center_power u v uv a (p-1) s.1 (J ▸ hm)
    obtain ⟨G,con⟩ := section_divides_center_power u v uv a p s.2 (J ▸ hf)
    refine ⟨g,G,lin,con,?_⟩
    intro Q pr height exc high
    have adj : sectionPull u v a s.2=X v^p*(G+(0:S)^p-g*0) := by simpa [(Fact.out : p.Prime).ne_zero] using con
    obtain ⟨b,t,U,prime,center,mapped,mg,fg,chart⟩ :=
      recenter_at_full_order_curve p u v uv a s.1 s.2 g G 0 bound lin adj Q height exc high
    have mem : IsMovingCurveTransform p i j s (U g,U (t^p-g*t+G)) := ⟨u,v,axes,chart⟩
    obtain ⟨c,_,ml,_⟩ := chart
    have both := section_division_bounds u v uv c (p-1) s.1 (U g) ((sectionPull_apply ..).trans ml)
    exact ⟨b,t,U,prime,center,mapped,ih _ mem (both.2 (le_antisymm bound both.1)) (J ▸ mg) (J ▸ fg)⟩

end Resolution.ArtinSchreier
