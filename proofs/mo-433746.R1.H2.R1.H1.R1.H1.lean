import OMAReductions.R_mo_433746_R1_H2_R1_H1_R1

/-! Concrete $L^2$ graph model of the actual MO 433746 form, not a
Fourier-space or spectral-Laplacian substitute. Only Mathlib and the
problem's original definitions are used. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.MO433746FormGraph

open OMA.S_mo_433746

noncomputable abbrev U := Lp ℝ 2 (volume : Measure ℝ)
noncomputable abbrev V := Lp ℝ 2 (volume : Measure (ℝ × ℝ))

noncomputable def quotient (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 - f z.2) / (z.1 - z.2)

def supported (f : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → f x = 0

def graphSet : Set (U × V) :=
  {w | supported w.1 ∧ w.2 =ᵐ[volume] quotient w.1}

private theorem ae_fst {p : ℝ → Prop} (hp : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p z.1 :=
  MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hp

private theorem ae_snd {p : ℝ → Prop} (hp : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p z.2 :=
  MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hp

theorem quotient_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    quotient f =ᵐ[volume] quotient g := by
  filter_upwards [ae_fst h, ae_snd h] with z h₁ h₂
  simp [quotient, h₁, h₂]

private theorem quotient_meas {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (quotient f) volume := by
  change AEStronglyMeasurable (fun z : ℝ × ℝ => (f z.1 - f z.2) / (z.1 - z.2)) volume
  simp only [div_eq_mul_inv]
  exact ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul (by
      fun_prop : Measurable (fun z : ℝ × ℝ => (z.1 - z.2)⁻¹)).aestronglyMeasurable

theorem isFormDomain_iff_quotient {f : ℝ → ℝ} : IsFormDomain f ↔
    MemLp f 2 volume ∧ supported f ∧ MemLp (quotient f) 2 volume := by
  constructor <;> rintro ⟨hl, hs, hq⟩ <;> refine ⟨hl, hs, ?_⟩
  · apply (memLp_two_iff_integrable_sq (quotient_meas hl.aestronglyMeasurable)).2
    simpa [quotient, div_pow] using hq
  · have hi := (memLp_two_iff_integrable_sq (quotient_meas hl.aestronglyMeasurable)).1 hq
    simpa [quotient, div_pow] using hi

theorem isFormDomain_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    IsFormDomain f ↔ IsFormDomain g := by
  have hs : supported f ↔ supported g := by
    constructor <;> intro hh
    · filter_upwards [h, hh] with x hx h' hi
      rw [← hx, h' hi]
    · filter_upwards [h, hh] with x hx h' hi
      rw [hx, h' hi]
  simp only [isFormDomain_iff_quotient, memLp_congr_ae h, hs,
    memLp_congr_ae (quotient_congr h)]

theorem isFormDomain_iff_graph {f : ℝ → ℝ} : IsFormDomain f ↔
    ∃ w ∈ graphSet, (w.1 : ℝ → ℝ) =ᵐ[volume] f := by
  constructor
  · rw [isFormDomain_iff_quotient]
    rintro ⟨hf, hs, hq⟩
    refine ⟨(hf.toLp f, hq.toLp (quotient f)), ⟨?_, ?_⟩, hf.coeFn_toLp⟩
    · filter_upwards [hf.coeFn_toLp, hs] with x hx h' hi
      rw [hx, h' hi]
    · exact hq.coeFn_toLp.trans (quotient_congr hf.coeFn_toLp).symm
  · rintro ⟨w, ⟨ws, wq⟩, hf⟩
    apply (isFormDomain_congr hf).1
    exact isFormDomain_iff_quotient.2 ⟨Lp.memLp w.1, ws, (Lp.memLp w.2).ae_eq wq⟩

theorem graph_energy {u v : U × V} (hu : u ∈ graphSet) (hv : v ∈ graphSet) :
    energy u.1 v.1 = inner ℝ u.2 v.2 / (2 * Real.pi) := by
  unfold energy
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu.2, hv.2] with z hz hz'
  rw [Real.inner_apply, hz, hz', quotient, quotient, div_mul_div_comm, pow_two]

theorem isClosed_graphSet : IsClosed graphSet := by
  apply IsSeqClosed.isClosed
  intro w x hw hx
  obtain ⟨a, ha, hax⟩ := (tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto x).comp hx)).exists_seq_tendsto_ae
  have ht := ((continuous_snd.tendsto x).comp hx).comp ha.tendsto_atTop
  obtain ⟨b, hb, hbx⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hfst : ∀ᵐ y ∂(volume : Measure ℝ),
      Tendsto (fun n => (w (a (b n))).1 y) atTop (𝓝 (x.1 y)) := by
    filter_upwards [hax] with y hy
    exact hy.comp hb.tendsto_atTop
  have hs : ∀ᵐ y ∂(volume : Measure ℝ), ∀ n, y ∉ interval → (w n).1 y = 0 :=
    ae_all_iff.2 fun n => (hw n).1
  have hq : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ∀ n, (w n).2 z = quotient (w n).1 z :=
    ae_all_iff.2 fun n => (hw n).2
  refine ⟨?_, ?_⟩
  · filter_upwards [hs, hfst] with y hy ht hyo
    have he : (fun n => (w (a (b n))).1 y) = fun _ => 0 := funext fun n => hy _ hyo
    rw [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · filter_upwards [hq, ae_fst hfst, ae_snd hfst, hbx] with z hz hz₁ hz₂ ht
    have hlim : Tendsto (fun n => quotient (w (a (b n))).1 z) atTop (𝓝 (quotient x.1 z)) :=
      (hz₁.sub hz₂).div_const _
    have he : (fun n => (w (a (b n))).2 z) = fun n => quotient (w (a (b n))).1 z :=
      funext fun n => hz _
    change Tendsto (fun n => (w (a (b n))).2 z) atTop (𝓝 (x.2 z)) at ht
    rw [he] at ht
    exact tendsto_nhds_unique ht hlim

private theorem quotient_add (f g : ℝ → ℝ) (z : ℝ × ℝ) :
    quotient (f + g) z = quotient f z + quotient g z := by
  have h : f z.1 + g z.1 - (f z.2 + g z.2) =
      (f z.1 - f z.2) + (g z.1 - g z.2) := by ring
  simp only [quotient, Pi.add_apply, h, add_div]

private theorem quotient_smul (c : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :
    quotient (c • f) z = c * quotient f z := by
  simp only [quotient, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_div_assoc]

noncomputable def graphSubmodule : Submodule ℝ (U × V) where
  carrier := graphSet
  zero_mem' := by
    change supported (⇑(0 : U)) ∧ (⇑(0 : V)) =ᵐ[volume] quotient (⇑(0 : U))
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx _
      exact hx
    · have hq := quotient_congr (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ))
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ)), hq] with z hz hz'
      rw [hz, hz']
      simp [quotient]
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · change supported (⇑(u.1 + v.1))
      filter_upwards [hu.1, hv.1, Lp.coeFn_add u.1 v.1] with x hx hy hz hi
      rw [hz]
      change u.1 x + v.1 x = 0
      rw [hx hi, hy hi, add_zero]
    · change (⇑(u.2 + v.2)) =ᵐ[volume] quotient (⇑(u.1 + v.1))
      have hq := quotient_congr (Lp.coeFn_add u.1 v.1)
      filter_upwards [hu.2, hv.2, Lp.coeFn_add u.2 v.2, hq] with z hx hy hz hq'
      rw [hz, hq', quotient_add]
      change u.2 z + v.2 z = _
      rw [hx, hy]
  smul_mem' c u hu := by
    refine ⟨?_, ?_⟩
    · change supported (⇑(c • u.1))
      filter_upwards [hu.1, Lp.coeFn_smul c u.1] with x hx hy hi
      simp [hy, hx hi]
    · change (⇑(c • u.2)) =ᵐ[volume] quotient (⇑(c • u.1))
      have hq := quotient_congr (Lp.coeFn_smul c u.1)
      filter_upwards [hu.2, Lp.coeFn_smul c u.2, hq] with z hx hy hz
      simp [hy, hz, quotient_smul, hx, smul_eq_mul]

instance : CompleteSpace graphSubmodule := isClosed_graphSet.completeSpace_coe

private theorem integral_sq_eq_norm_sq {A : Type*} [MeasurableSpace A]
    {μ : Measure A} (f : Lp ℝ 2 μ) : (∫ x, (f x) ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two]

/-- Coercivity from the unit-length exterior interval `(2,3)`. -/
theorem graph_coercive (w : U × V) (hw : w ∈ graphSet) :
    ‖w.1‖ ^ 2 ≤ 16 * ‖w.2‖ ^ 2 := by
  let J := Set.Ioo (2 : ℝ) 3
  let μ : Measure ℝ := volume
  let ν : Measure ℝ := μ.restrict J
  have hμ : μ.prod μ = (volume : Measure (ℝ × ℝ)) := rfl
  have hle : μ.prod ν ≤ μ.prod μ := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hv : ν Set.univ = 1 := by
    norm_num [ν, μ, J, Measure.restrict_apply, Real.volume_Ioo]
  have hvInt : ∫ _y, (1 : ℝ) ∂ν = 1 := by simp [hv, integral_const, Measure.real]
  have hy : ∀ᵐ y ∂ν, y ∈ J := ae_restrict_mem measurableSet_Ioo
  have huSq : Integrable (fun x => (w.1 x)^2) μ :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable w.1)).1 (Lp.memLp w.1)
  have hqSq : Integrable (fun z => (w.2 z)^2) (μ.prod μ) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable w.2)).1 (Lp.memLp w.2)
  have hleft : Integrable (fun z : ℝ × ℝ => (w.1 z.1)^2) (μ.prod ν) := by
    have hyInt : Integrable (fun _ : ℝ => (1 : ℝ)) ν :=
      integrable_const_iff.2 (Or.inr ⟨by rw [hv]; exact ENNReal.one_lt_top⟩)
    simpa using huSq.mul_prod hyInt
  have hc : ∀ᵐ z ∂(μ.prod ν), (w.1 z.1)^2 ≤ 16 * (w.2 z)^2 := by
    have hxzero := ae_mono hle (ae_fst hw.1)
    have hyzero := ae_mono hle (ae_snd hw.1)
    have hzq := ae_mono hle hw.2
    filter_upwards [hxzero, hyzero, hzq, Measure.quasiMeasurePreserving_snd.ae hy]
      with z hxs hys hq hj
    by_cases hxi : z.1 ∈ interval
    · have hx : -1 < z.1 ∧ z.1 < 1 := hxi
      have hy : 2 < z.2 ∧ z.2 < 3 := hj
      have hz : z.2 ∉ interval := by intro hi; exact (not_lt_of_ge (by linarith : 1 ≤ z.2)) hi.2
      have hxy : z.1 - z.2 ≠ 0 := by linarith [hx.2, hy.1]
      have he : w.2 z * (z.1 - z.2) = w.1 z.1 := by
        rw [hq, quotient, hys hz, sub_zero, div_mul_cancel₀ _ hxy]
      have hdist : (z.1 - z.2)^2 ≤ 16 := by
        have ha : |z.1 - z.2| ≤ 4 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
        nlinarith [abs_nonneg (z.1 - z.2), sq_abs (z.1 - z.2)]
      rw [← he, mul_pow]
      calc
        _ ≤ (w.2 z)^2 * 16 := mul_le_mul_of_nonneg_left hdist (sq_nonneg (w.2 z))
        _ = _ := mul_comm _ _
    · simpa only [hxs hxi, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (w.2 z)))
  calc
    ‖w.1‖ ^ 2 = ∫ z : ℝ × ℝ, (w.1 z.1)^2 ∂(μ.prod ν) := by
      rw [integral_prod _ hleft, ← integral_sq_eq_norm_sq]
      congr 1
      funext x
      simpa only [mul_one, hvInt] using
        (integral_const_mul (μ := ν) ((w.1 x)^2) (fun _ => (1 : ℝ))).symm
    _ ≤ ∫ z : ℝ × ℝ, 16 * (w.2 z)^2 ∂(μ.prod ν) :=
      integral_mono_ae hleft ((hqSq.mono_measure hle).const_mul _) hc
    _ ≤ ∫ z : ℝ × ℝ, 16 * (w.2 z)^2 ∂(μ.prod μ) :=
      integral_mono_measure hle (Eventually.of_forall fun _ => by positivity) (hqSq.const_mul _)
    _ = 16 * ‖w.2‖ ^ 2 := by rw [integral_const_mul, integral_sq_eq_norm_sq]

noncomputable def graphToU : graphSubmodule →L[ℝ] U :=
  (ContinuousLinearMap.fst ℝ U V).comp graphSubmodule.subtypeL

noncomputable def graphToV : graphSubmodule →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ U V).comp graphSubmodule.subtypeL

private theorem graph_norm_le (x : graphSubmodule) : ‖x‖ ≤ 4 * ‖graphToV x‖ := by
  have h := graph_coercive x.1 x.2
  have h₁ : ‖x.1.1‖ ≤ 4 * ‖x.1.2‖ := by
    by_contra! hk
    have hl := mul_self_lt_mul_self (show 0 ≤ 4 * ‖x.1.2‖ by positivity) hk
    nlinarith
  change ‖x.1‖ ≤ 4 * ‖x.1.2‖
  exact max_le h₁ (by nlinarith [norm_nonneg x.1.2])

private theorem graphToV_anti : AntilipschitzWith 4 graphToV := by
  rw [antilipschitzWith_iff_le_mul_dist]
  intro x y
  simpa only [dist_eq_norm, ← map_sub, NNReal.coe_ofNat] using graph_norm_le (x - y)

/-- The same form domain, now as a Hilbert space with norm `‖quotient f‖₂`. -/
noncomputable def energySpace : Submodule ℝ V := graphToV.range

instance : CompleteSpace energySpace := (graphToV_anti.isClosed_range graphToV.uniformContinuous).completeSpace_coe

noncomputable def energyEquiv : graphSubmodule ≃L[ℝ] energySpace :=
  ContinuousLinearEquiv.ofBijective graphToV.rangeRestrict
    (LinearMap.ker_eq_bot.mpr fun x y h => graphToV_anti.injective (congrArg Subtype.val h))
    (LinearMap.range_eq_top.mpr (by
      intro y
      obtain ⟨x, hx⟩ := y.2
      exact ⟨x, Subtype.ext hx⟩))

noncomputable def energyInclusion : energySpace →L[ℝ] U :=
  graphToU.comp energyEquiv.symm.toContinuousLinearMap

noncomputable def solveGraph (f : U) : graphSubmodule :=
  energyEquiv.symm ((2 * Real.pi) • energyInclusion.adjoint f)

/-- Riesz solution of the original energy equation, with the normalization
`1 / (2π)` accounted for exactly. -/
theorem solveGraph_energy (f : U) (x : graphSubmodule) :
    energy (solveGraph f).1.1 x.1.1 = inner ℝ f x.1.1 := by
  rw [graph_energy (solveGraph f).2 x.2]
  change inner ℝ (energyEquiv (solveGraph f)) (energyEquiv x) / (2 * Real.pi) =
    inner ℝ f x.1.1
  rw [solveGraph, ContinuousLinearEquiv.apply_symm_apply]
  change @inner ℝ energySpace _ ((2 * Real.pi) • energyInclusion.adjoint f) (energyEquiv x) /
    (2 * Real.pi) = inner ℝ f x.1.1
  rw [real_inner_smul_left (energyInclusion.adjoint f) (energyEquiv x) (2 * Real.pi),
    ContinuousLinearMap.adjoint_inner_left]
  have he : energyInclusion (energyEquiv x) = x.1.1 := by
    simp [energyInclusion, graphToU]
  rw [he, mul_comm, mul_div_cancel_right₀ _ (by positivity : 2 * Real.pi ≠ 0)]

noncomputable def weakInverse : U →L[ℝ] U :=
  (2 * Real.pi) • (energyInclusion.comp energyInclusion.adjoint)

theorem weakInverse_positive : weakInverse.IsPositive :=
  energyInclusion.isPositive_self_comp_adjoint.smul_of_nonneg (by positivity)

private theorem solveGraph_fst (f : U) : (solveGraph f).1.1 = weakInverse f := by
  change graphToU (energyEquiv.symm ((2 * Real.pi) • energyInclusion.adjoint f)) = _
  simp [weakInverse, energyInclusion]

private theorem energy_congr_right (f : ℝ → ℝ) {g g' : ℝ → ℝ}
    (h : g =ᵐ[volume] g') : energy f g = energy f g' := by
  unfold energy
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_fst h, ae_snd h] with z h₁ h₂
  rw [h₁, h₂]

private theorem inner_eq_setIntegral (f g : U) (hg : supported g) :
    inner ℝ f g = ∫ x in interval, f x * g x := by
  rw [L2.inner_def, ← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards [hg] with x h
  by_cases hx : x ∈ interval
  · simp [Set.indicator_of_mem hx, mul_comm]
  · simp [Set.indicator_of_notMem hx, h hx]

/-- The bounded positive weak inverse satisfies the original variational
identity against every test in `IsFormDomain`. No compactness or spectral
assumption is needed here. -/
theorem weakInverse_spec (f : U) : IsFormDomain (weakInverse f) ∧
    ∀ g : ℝ → ℝ, IsFormDomain g → energy (weakInverse f) g = ∫ x in interval, f x * g x := by
  constructor
  · exact isFormDomain_iff_graph.2 ⟨(solveGraph f).1, (solveGraph f).2,
      by rw [solveGraph_fst]⟩
  · intro g hg
    obtain ⟨v, hv, hva⟩ := isFormDomain_iff_graph.1 hg
    have he := solveGraph_energy f (⟨v, hv⟩ : graphSubmodule)
    change energy (solveGraph f).1.1 v.1 = inner ℝ f v.1 at he
    rw [solveGraph_fst, energy_congr_right (weakInverse f) hva, inner_eq_setIntegral f v.1 hv.1] at he
    rw [he]
    exact integral_congr_ae (ae_restrict_of_ae (Filter.EventuallyEq.rfl.mul hva))

private theorem energy_symm (f g : ℝ → ℝ) : energy f g = energy g f := by
  simp only [energy, mul_comm (f _ - f _) (g _ - g _)]

private theorem energy_smul (c : ℝ) (f g : ℝ → ℝ) :
    energy (c • f) g = c * energy f g := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_assoc, mul_div_assoc,
    integral_const_mul]

/-- The nonlocal variational eigenvalue problem is the ordinary eigenspace
problem for the bounded inverse, restricted to the form domain. -/
theorem weakEigenfunction_iff (f : U) (hf : IsFormDomain f) (l : ℝ) :
    IsWeakEigenfunction f l ↔ l • weakInverse f = f := by
  constructor
  · intro h
    obtain ⟨w, hw, hwa⟩ := isFormDomain_iff_graph.1 hf
    let x : graphSubmodule := ⟨w, hw⟩
    have hxf : x.1.1 = f := Lp.ext hwa
    let y := solveGraph f
    let z := x - l • y
    have hz : IsFormDomain z.1.1 :=
      isFormDomain_iff_graph.2 ⟨z.1, z.2, Filter.EventuallyEq.rfl⟩
    have h₁ : energy x.1.1 z.1.1 = l * inner ℝ f z.1.1 := by
      rw [hxf, h.2 _ hz, inner_eq_setIntegral f z.1.1 z.2.1]
    have h₂ : energy y.1.1 z.1.1 = inner ℝ f z.1.1 := solveGraph_energy f z
    rw [graph_energy x.2 z.2] at h₁
    rw [graph_energy y.2 z.2] at h₂
    have hp : 2 * Real.pi ≠ 0 := by positivity
    rw [div_eq_iff hp] at h₁ h₂
    have hzz : inner ℝ z.1.2 z.1.2 = 0 := by
      change inner ℝ (x.1.2 - l • y.1.2) z.1.2 = 0
      rw [inner_sub_left, real_inner_smul_left, h₁, h₂]
      ring
    have hzn : z.1.2 = 0 := by
      rw [real_inner_self_eq_norm_sq] at hzz
      exact norm_eq_zero.mp (by nlinarith)
    have hz0 : z = 0 := graphToV_anti.injective (by simpa [graphToV] using hzn)
    have hxy : x = l • y := sub_eq_zero.mp hz0
    have hpr : x.1.1 = l • y.1.1 := congrArg (fun t : graphSubmodule => t.1.1) hxy
    rwa [hxf, solveGraph_fst, eq_comm] at hpr
  · intro h
    refine ⟨hf, ?_⟩
    intro g hg
    have ha := Lp.coeFn_smul l (weakInverse f)
    rw [h] at ha
    rw [energy_symm f g, energy_congr_right g ha, energy_symm g, energy_smul,
      (weakInverse_spec f).2 g hg]

end OMA.MO433746FormGraph


open OMA.MO433746FormGraph in
theorem OMA.solution : OMA.R_mo_433746_R1_H2_R1_H1_R1.H1 := by
  exact ⟨weakInverse, weakInverse_positive, weakInverse_spec,
    fun f l hf => weakEigenfunction_iff f hf l⟩
