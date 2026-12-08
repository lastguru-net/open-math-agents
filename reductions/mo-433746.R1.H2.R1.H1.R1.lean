import OMAReductions.R_mo_433746_R1_H2_R1

/-!
# The weak inverse, compactness, and ordered diagonalization

Credit: @lastguru-net

The weak inverse is built by Riesz representation. Its compactness on L²
and its kernel describe the analytic embedding and density steps. The remaining
spectral assembly uses an ordinary bounded positive compact operator, with no
fractional integrals in its statement.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace OMA.R_mo_433746_R1_H2_R1_H1_R1

open OMA.S_mo_433746

private theorem domain_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (hf : IsFormDomain f) :
    IsFormDomain g := by
  refine ⟨hf.1.ae_eq h, ?_, hf.2.2.congr ?_⟩
  · filter_upwards [h, hf.2.1] with x hx hzero hi
    rw [← hx, hzero hi]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with z h₁ h₂
    rw [h₁, h₂]

private theorem domain_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsFormDomain f) :
    IsFormDomain (c • f) := by
  refine ⟨hf.1.const_mul c, ?_, ?_⟩
  · filter_upwards [hf.2.1] with x hx hi
    simp [hx hi]
  · convert hf.2.2.const_mul (c ^ 2) using 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, mul_div_assoc]

private theorem pair_invariance {a b c d : ℝ → ℝ}
    (h₁ : a =ᵐ[volume] b) (h₂ : c =ᵐ[volume] d) :
    (∫ x in interval, a x * c x) = ∫ x in interval, b x * d x :=
  integral_congr_ae (ae_restrict_of_ae (h₁.mul h₂))

private theorem inner_eq_pair {f g : Lp ℝ 2 (volume : Measure ℝ)}
    (hg : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → g x = 0) :
    inner ℝ f g = ∫ x in interval, f x * g x := by
  rw [L2.inner_def, ← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards [hg] with x h
  by_cases hx : x ∈ interval
  · simp [Set.indicator_of_mem hx, mul_comm]
  · simp [Set.indicator_of_notMem hx, h hx]

/-- Existence and exact normalization of a bounded positive weak inverse. -/
def H1 : Prop :=
  let U := Lp ℝ 2 (volume : Measure ℝ)
  ∃ K : U →L[ℝ] U, K.IsPositive ∧
    (∀ f : U, IsFormDomain (K f) ∧
      ∀ g : ℝ → ℝ, IsFormDomain g → energy (K f) g = ∫ x in interval, f x * g x) ∧
    (∀ (f : U) (l : ℝ), IsFormDomain f → (IsWeakEigenfunction f l ↔ l • K f = f))

/-- Rellich compactness and density for the bounded variational inverse. -/
def H2 : Prop :=
  let U := Lp ℝ 2 (volume : Measure ℝ)
  ∀ K : U →L[ℝ] U,
    (∀ f : U, IsFormDomain (K f) ∧
      ∀ g : ℝ → ℝ, IsFormDomain g → energy (K f) g = ∫ x in interval, f x * g x) →
    IsCompactOperator K ∧
    (∀ f : U, K f = 0 → ∀ᵐ x ∂(volume : Measure ℝ), x ∈ interval → f x = 0)

/-- Ordered positive compact spectrum on the subspace supported in the interval,
with the kernel confined to the exterior. -/
def H3 : Prop :=
  let U := Lp ℝ 2 (volume : Measure ℝ)
  let S (f : U) := ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → f x = 0
  ∀ K : U →L[ℝ] U, K.IsPositive → IsCompactOperator K →
    (∀ f : U, S (K f)) →
    (∀ f : U, K f = 0 → ∀ᵐ x ∂(volume : Measure ℝ), x ∈ interval → f x = 0) →
    ∃ (m : ℕ → ℝ) (v : ℕ → U), Antitone m ∧ (∀ j, 0 < m j) ∧
      (∀ j, K (v j) = m j • v j) ∧ (∀ j, S (v j)) ∧
      (∀ j k, inner ℝ (v j) (v k) = if j = k then 1 else 0) ∧
      (∀ f g : U, S f → S g → (∀ j, inner ℝ f (v j) = inner ℝ g (v j)) → f = g)

theorem main : H1 → H2 → H3 → OMA.R_mo_433746_R1_H2_R1.H1 := by
  classical
  intro hinverse hcompact hspectral
  obtain ⟨K, hpos, hspec, heigen⟩ := hinverse
  obtain ⟨hK, hker⟩ := hcompact K hspec
  obtain ⟨m, v, hmon, hm, hv, hsup, hortho, hsep⟩ :=
    hspectral K hpos hK (fun f => (hspec f).1.2.1) hker
  have hinv (j : ℕ) : (m j)⁻¹ • K (v j) = v j := by
    rw [hv j, smul_smul, inv_mul_cancel₀ (hm j).ne', one_smul]
  have hform (j : ℕ) : IsFormDomain (v j) := by
    have hae := Lp.coeFn_smul (m j)⁻¹ (K (v j))
    rw [hinv j] at hae
    exact domain_ae hae.symm (domain_smul (m j)⁻¹ (hspec (v j)).1)
  refine ⟨fun j => (m j)⁻¹, fun j => v j, ?_, fun j => inv_pos.mpr (hm j), ?_, ?_, ?_⟩
  · intro j k hjk
    exact inv_anti₀ (hm k) (hmon hjk)
  · intro j
    exact (heigen (v j) _ (hform j)).2 (hinv j)
  · intro j k
    exact (inner_eq_pair (hsup k)).symm.trans (hortho j k)
  · intro f g hf hg hfg
    let F := hf.1.toLp f
    let G := hg.1.toLp g
    have hF : IsFormDomain F := domain_ae hf.1.coeFn_toLp.symm hf
    have hG : IsFormDomain G := domain_ae hg.1.coeFn_toLp.symm hg
    have h : F = G := hsep F G hF.2.1 hG.2.1 (fun j => by
      rw [inner_eq_pair (hsup j), inner_eq_pair (hsup j),
        pair_invariance hf.1.coeFn_toLp Filter.EventuallyEq.rfl,
        pair_invariance hg.1.coeFn_toLp Filter.EventuallyEq.rfl, hfg j])
    have hfa : (F : ℝ → ℝ) =ᵐ[volume] f := hf.1.coeFn_toLp
    rw [h] at hfa
    exact hfa.symm.trans hg.1.coeFn_toLp

end OMA.R_mo_433746_R1_H2_R1_H1_R1
