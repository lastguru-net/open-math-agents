import OMAReductions.R_mo_433746_R1_H2_R1_H1_R1

/-!
Credit: @lastguru-net

The inverse is compact because projecting its output onto cell averages gives
finite-rank operators converging in operator norm. The variance identity on
each cell bounds the squared error by half the cell width times the
squared L² norm of the divided difference. Smooth functions supported in the
interval belong to the form domain, so the fundamental lemma applied to the
variational identity confines the kernel to the exterior.
-/

open Filter MeasureTheory Set Function ContinuousLinearMap
open scoped ENNReal NNReal Topology BigOperators

namespace OMA.MO433746Compact

open OMA.S_mo_433746

noncomputable abbrev U := Lp ℝ 2 (volume : Measure ℝ)

noncomputable def quotient (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 - f z.2) / (z.1 - z.2)

private theorem quotient_integrable_sq {f : ℝ → ℝ} (hf : IsFormDomain f) :
    Integrable (fun z => (quotient f z)^2) volume := by
  simpa [quotient, div_pow] using hf.2.2

private theorem integral_sq_eq_norm_sq {A : Type*} [MeasurableSpace A]
    {μ : Measure A} (f : Lp ℝ 2 μ) : (∫ x, (f x) ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two]

private theorem inner_eq_setIntegral (f g : U)
    (hg : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → g x = 0) :
    inner ℝ f g = ∫ x in interval, f x * g x := by
  rw [L2.inner_def, ← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards [hg] with x h
  by_cases hx : x ∈ interval
  · simp [Set.indicator_of_mem hx, mul_comm]
  · simp [Set.indicator_of_notMem hx, h hx]

private theorem centered_variance {μ : Measure ℝ} [IsFiniteMeasure μ] {v : ℝ → ℝ}
    (hv : MemLp v 2 μ) (hc : ∫ x, v x ∂μ = 0) :
    (∫ z : ℝ × ℝ, (v z.1 - v z.2)^2 ∂(μ.prod μ)) =
      2 * μ.real univ * ∫ x, (v x)^2 ∂μ := by
  have hvi := hv.integrable (by norm_num)
  have hvs := hv.integrable_sq
  have h1 : Integrable (fun z : ℝ × ℝ => (v z.1)^2) (μ.prod μ) := by
    simpa using hvs.mul_prod (integrable_const (1 : ℝ))
  have h2 : Integrable (fun z : ℝ × ℝ => (v z.2)^2) (μ.prod μ) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod hvs
  have h3 := (hvi.mul_prod hvi).const_mul (2 : ℝ)
  simp_rw [show ∀ z : ℝ × ℝ, (v z.1 - v z.2)^2 =
      (v z.1)^2 + (v z.2)^2 - 2 * (v z.1 * v z.2) by intro z; ring]
  have h12 : Integrable (fun z : ℝ × ℝ => (v z.1)^2 + (v z.2)^2) (μ.prod μ) := h1.add h2
  rw [integral_sub h12 h3, integral_add h1 h2,
    integral_fun_fst (fun x => (v x)^2), integral_fun_snd (fun x => (v x)^2),
    integral_const_mul, integral_prod_mul, hc]
  simp only [smul_eq_mul, mul_zero, sub_zero]
  ring

private theorem cell_variance_bound {f : ℝ → ℝ} (hf : IsFormDomain f) {a b : ℝ} (hab : a < b) :
    (∫ x in Ioc a b, (f x - ((∫ y in Ioc a b, f y) / (b-a)))^2) ≤
      ((b-a)/2) * ∫ z in (Ioc a b) ×ˢ (Ioc a b), (quotient f z)^2 := by
  let J := Ioc a b
  let μ : Measure ℝ := volume.restrict J
  let c := (∫ x, f x ∂μ) / (b-a)
  let v := fun x => f x - c
  have hvol : volume J = ENNReal.ofReal (b-a) := Real.volume_Ioc
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol]; exact ENNReal.ofReal_lt_top⟩
  have hμ : μ.real univ = b-a := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hfm : MemLp f 2 μ := hf.1.mono_measure Measure.restrict_le_self
  have hvm : MemLp v 2 μ := hfm.sub (memLp_const c)
  have hvc : ∫ x, v x ∂μ = 0 := by
    change (∫ x, f x - c ∂μ) = 0
    rw [integral_sub (hfm.integrable (by norm_num)) (integrable_const c), integral_const,
      smul_eq_mul, hμ]
    dsimp [c]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have hv := centered_variance hvm hvc
  simp only [v, sub_sub_sub_cancel_right] at hv
  rw [hμ] at hv
  have hle : (∫ z, (f z.1 - f z.2)^2 ∂(μ.prod μ)) ≤
      (b-a)^2 * ∫ z, (quotient f z)^2 ∂(μ.prod μ) := by
    have hq : Integrable (fun z => (quotient f z)^2) (μ.prod μ) := by
      exact (quotient_integrable_sq hf).mono_measure (Measure.prod_mono
        Measure.restrict_le_self Measure.restrict_le_self)
    have hpt : ∀ᵐ z ∂(μ.prod μ), (f z.1 - f z.2)^2 ≤ (b-a)^2 * (quotient f z)^2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume)
        (measurableSet_Ioc : MeasurableSet J)),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume)
          (measurableSet_Ioc : MeasurableSet J))] with z hx hy
      change z.1 ∈ Ioc a b at hx
      change z.2 ∈ Ioc a b at hy
      by_cases hxy : z.1 = z.2
      · simp [quotient, hxy]
      · have he : (quotient f z) * (z.1 - z.2) = f z.1 - f z.2 := by
          exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)
        have hd : (z.1 - z.2)^2 ≤ (b-a)^2 := by
          have hd' : |z.1 - z.2| ≤ b-a := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd' 2
        rw [← he, mul_pow, mul_comm ((quotient f z)^2)]
        exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hq.const_mul _) hpt
  rw [hv] at hle
  have hb : 0 < b-a := sub_pos.mpr hab
  have hdiv : (∫ x, (f x - c)^2 ∂μ) ≤
      ((b-a)/2) * ∫ z, (quotient f z)^2 ∂(μ.prod μ) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * (b-a) by positivity)).mp
    calc
      _ ≤ (b-a)^2 * ∫ z, (quotient f z)^2 ∂(μ.prod μ) := hle
      _ = _ := by ring
  rw [Measure.prod_restrict] at hdiv
  exact hdiv

private noncomputable def width (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1)

private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private noncomputable def edge (n k : ℕ) : ℝ := -1 + k * width n

private theorem edge_mono (n : ℕ) : StrictMono (edge n) := by
  intro i j hij
  unfold edge
  linarith only [mul_lt_mul_of_pos_right (show (i : ℝ) < (j : ℝ) by exact_mod_cast hij) (width_pos n)]

private theorem edge_last (n : ℕ) : edge n (n+1) = 1 := by
  unfold edge width
  rw [Nat.cast_add, Nat.cast_one, mul_comm, div_mul_cancel₀ _ (by positivity)]
  norm_num

private noncomputable def cell (n : ℕ) (i : Fin (n+1)) : Set ℝ :=
  Ioc (edge n i) (edge n (i+1))

private theorem cell_meas (n : ℕ) (i : Fin (n+1)) : MeasurableSet (cell n i) :=
  measurableSet_Ioc

private theorem edge_diff (n k : ℕ) : edge n (k+1) - edge n k = width n := by
  simp only [edge, Nat.cast_add, Nat.cast_one]
  ring

private theorem cell_union (n : ℕ) : (⋃ i, cell n i) = Ioc (-1 : ℝ) 1 := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    change edge n i < x ∧ x ≤ edge n (i+1) at hi
    have hl := (edge_mono n).monotone (Nat.zero_le (i : ℕ))
    have hr := (edge_mono n).monotone (Nat.succ_le_of_lt i.isLt)
    rw [show edge n 0 = -1 by simp [edge]] at hl
    rw [edge_last] at hr
    exact ⟨hl.trans_lt hi.1, hi.2.trans hr⟩
  · intro x hx
    have hx' : x ∈ Ioc (edge n 0) (edge n (n+1)) := by
      rw [edge_last, show edge n 0 = -1 by simp [edge]]
      exact hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc (n+1) (edge n) hx')
    obtain ⟨hiN, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, Finset.mem_range.mp hiN⟩, hxi⟩

private theorem cell_disjoint (n : ℕ) : Pairwise (Disjoint on cell n) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Ioc_disjoint_Ioc_of_le ((edge_mono n).monotone (Nat.succ_le_of_lt h))
  · exact (Ioc_disjoint_Ioc_of_le ((edge_mono n).monotone (Nat.succ_le_of_lt h))).symm

private noncomputable def cellVec (n : ℕ) (i : Fin (n+1)) : U :=
  indicatorConstLp 2 (cell_meas n i)
    (by change volume (Ioc (edge n i) (edge n (i+1))) ≠ ∞; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) 1

private theorem cellVec_ae (n : ℕ) (i : Fin (n+1)) :
    (⇑(cellVec n i)) =ᵐ[volume] (cell n i).indicator (fun _ => 1) :=
  indicatorConstLp_coeFn

private theorem inner_cellVec (n : ℕ) (i : Fin (n+1)) (u : U) :
    inner ℝ (cellVec n i) u = ∫ x in cell n i, u x := by
  rw [L2.inner_def, ← integral_indicator (cell_meas n i)]
  apply integral_congr_ae
  filter_upwards [cellVec_ae n i] with x hx
  by_cases hi : x ∈ cell n i
  · simp [hx, hi]
  · simp [hx, hi]

private noncomputable def term (n : ℕ) (i : Fin (n+1)) : U →L[ℝ] U :=
  (width n)⁻¹ • (ContinuousLinearMap.toSpanSingleton ℝ (cellVec n i)).comp
    (innerSL ℝ (cellVec n i))

private noncomputable def project (n : ℕ) : U →L[ℝ] U :=
  ∑ i : Fin (n+1), term n i

private noncomputable def average (n : ℕ) (i : Fin (n+1)) (u : U) : ℝ :=
  (∫ x in cell n i, u x) / width n

private theorem project_isCompact (n : ℕ) : IsCompactOperator (project n) := by
  change project n ∈ compactOperator (RingHom.id ℝ) U U
  apply Submodule.sum_mem
  intro i _
  change IsCompactOperator (term n i)
  unfold term
  exact ((isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℝ (cellVec n i))).comp_clm
      (innerSL ℝ (cellVec n i))).smul ((width n)⁻¹ : ℝ)

private theorem project_apply (n : ℕ) (u : U) :
    project n u = ∑ i : Fin (n+1), average n i u • cellVec n i := by
  simp only [project, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [term, ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
    inner_cellVec, average, smul_smul, div_eq_mul_inv, mul_comm]

private theorem project_ae (n : ℕ) (u : U) : (⇑(project n u)) =ᵐ[volume]
    fun x => ∑ i : Fin (n+1), (cell n i).indicator (fun _ => average n i u) x := by
  rw [project_apply]
  have hs : ∀ i : Fin (n+1),
      (⇑(average n i u • cellVec n i)) =ᵐ[volume]
        (cell n i).indicator (fun _ => average n i u) := by
    intro i
    filter_upwards [Lp.coeFn_smul (average n i u) (cellVec n i), cellVec_ae n i] with x hx hy
    by_cases hi : x ∈ cell n i <;> simp [hx, hy, hi, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin (n+1) => average n i u • cellVec n i),
    ae_all_iff.2 hs] with x hx hy
  rw [hx]
  exact Finset.sum_congr rfl (fun i _ => hy i)

private theorem sum_cell_on (n : ℕ) (u : U) (x : ℝ) (i : Fin (n+1)) (h : x ∈ cell n i) :
    (∑ j : Fin (n+1), (cell n j).indicator (fun _ => average n j u) x) = average n i u := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj
    have h' : x ∉ cell n j := fun hjx => (disjoint_left.1 (cell_disjoint n hj)) hjx h
    simp [h']
  · simp

private theorem sum_cell_off (n : ℕ) (u : U) (x : ℝ) (h : x ∉ ⋃ i, cell n i) :
    (∑ j : Fin (n+1), (cell n j).indicator (fun _ => average n j u) x) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact indicator_of_notMem (fun hj => h (mem_iUnion.2 ⟨j, hj⟩)) _

private theorem project_error_sq (n : ℕ) (u : U) (hu : IsFormDomain u) :
    ‖u - project n u‖^2 ≤
      (width n / 2) * ∫ z : ℝ × ℝ, (quotient u z)^2 := by
  let v := u - project n u
  let S := ⋃ i, cell n i
  have hS : MeasurableSet S := MeasurableSet.iUnion (cell_meas n)
  have hv := (Lp.memLp v).integrable_sq
  have hv_ae : (⇑v) =ᵐ[volume] fun x =>
      u x - ∑ i : Fin (n+1), (cell n i).indicator (fun _ => average n i u) x := by
    filter_upwards [Lp.coeFn_sub u (project n u), project_ae n u] with x hx hx'
    change (u - project n u) x = _
    rw [hx]
    change u x - project n u x = _
    rw [hx']
  have hv_zero : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ S → v x = 0 := by
    filter_upwards [hv_ae, hu.2.1] with x hx hz hxS
    have hz' : x ∉ interval := by
      intro hi
      apply hxS
      change x ∈ ⋃ i, cell n i
      rw [cell_union]
      exact ⟨hi.1, hi.2.le⟩
    rw [hx, sum_cell_off n u x hxS, hz hz', sub_zero]
  have hq := quotient_integrable_sq hu
  have hd : 0 ≤ width n / 2 := by have := width_pos n; positivity
  change ‖v‖^2 ≤ _
  rw [← integral_sq_eq_norm_sq]
  calc
    (∫ x, (v x)^2) = ∫ x in S, (v x)^2 := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      filter_upwards [hv_zero] with x hx
      by_cases h : x ∈ S
      · simp [h]
      · simp [h, hx h]
    _ = ∑ i : Fin (n+1), ∫ x in cell n i, (v x)^2 :=
      integral_iUnion_fintype (cell_meas n) (cell_disjoint n) (fun _ => hv.integrableOn)
    _ ≤ ∑ i : Fin (n+1), (width n / 2) *
        ∫ z in (cell n i) ×ˢ (cell n i), (quotient u z)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hEq : (∫ x in cell n i, (v x)^2) =
          ∫ x in cell n i, (u x - average n i u)^2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hv_ae, ae_restrict_mem (cell_meas n i)] with x he hi
        rw [he, sum_cell_on n u x i hi]
      rw [hEq]
      have h := cell_variance_bound hu (edge_mono n (Nat.lt_succ_self (i : ℕ)))
      simpa only [cell, average, edge_diff] using h
    _ ≤ (width n/2) * ∫ z : ℝ × ℝ, (quotient u z)^2 := by
      rw [← Finset.mul_sum, ← integral_iUnion_fintype
        (fun i => (cell_meas n i).prod (cell_meas n i))
        (fun _ _ hij => disjoint_prod.mpr (Or.inl (cell_disjoint n hij)))
        (fun _ => hq.integrableOn)]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hq (Eventually.of_forall fun _ => sq_nonneg _)) hd

private theorem inverse_q_bound {K : U →L[ℝ] U}
    (hK : ∀ f : U, IsFormDomain (K f) ∧
      ∀ g : ℝ → ℝ, IsFormDomain g → energy (K f) g = ∫ x in interval, f x * g x) (f : U) :
    (∫ z, (quotient (K f) z)^2) ≤ (2 * Real.pi * ‖K‖) * ‖f‖^2 := by
  have hf := (hK f).1
  have he := (hK f).2 (K f) hf
  unfold energy at he
  rw [← inner_eq_setIntegral f (K f) hf.2.1, div_eq_iff (by positivity : 2 * Real.pi ≠ 0)] at he
  have he' : (∫ z, (quotient (K f) z)^2) = 2 * Real.pi * inner ℝ f (K f) := by
    simp only [quotient, div_pow]
    simpa only [pow_two, mul_comm] using he
  rw [he']
  calc
    _ ≤ 2 * Real.pi * (‖f‖ * ‖K f‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm f (K f)) (by positivity)
    _ ≤ 2 * Real.pi * (‖f‖ * (‖K‖ * ‖f‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (K.le_opNorm f) (norm_nonneg f)) (by positivity)
    _ = _ := by ring

private theorem inverse_isCompact (K : U →L[ℝ] U)
    (hK : ∀ f : U, IsFormDomain (K f) ∧
      ∀ g : ℝ → ℝ, IsFormDomain g → energy (K f) g = ∫ x in interval, f x * g x) :
    IsCompactOperator K := by
  let C := 2 * Real.pi * ‖K‖
  let r := fun n => width n / 2 * C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr (n : ℕ) : 0 ≤ r n := by dsimp [r]; have := width_pos n; positivity
  have hsq (n : ℕ) (f : U) : ‖((project n).comp K - K) f‖^2 ≤ r n * ‖f‖^2 := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ← norm_sub_rev (K f)]
    calc
      _ ≤ (width n / 2) * ∫ z, (quotient (K f) z)^2 :=
        project_error_sq n (K f) (hK f).1
      _ ≤ (width n / 2) * (C * ‖f‖^2) := by
        exact mul_le_mul_of_nonneg_left (inverse_q_bound hK f) (by have := width_pos n; positivity)
      _ = _ := by simp only [r, mul_assoc]
  have hopp (n : ℕ) : ‖(project n).comp K - K‖ ≤ Real.sqrt (r n) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro f
    have H := hsq n f
    have he : (Real.sqrt (r n) * ‖f‖)^2 = r n * ‖f‖^2 := by
      rw [mul_pow, Real.sq_sqrt (hr n)]
    rw [← he] at H
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp H
  have hlim : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    have he (n : ℕ) : r n = C * (1 / ((n : ℝ) + 1)) := by
      dsimp [r, width]
      ring
    rw [show r = (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) from funext he]
    simpa only [mul_zero] using h
  have hsqrt : Tendsto (fun n => Real.sqrt (r n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  have hconv : Tendsto (fun n => (project n).comp K) atTop (𝓝 K) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hopp hsqrt)
  exact isCompactOperator_of_tendsto hconv (Eventually.of_forall fun n => (project_isCompact n).comp_clm K)

private theorem smooth_test_in_form {g : ℝ → ℝ} (hd : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ interval) : IsFormDomain g := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hd.continuous
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have hout : ∀ x ∉ interval, g x = 0 := by
    intro x hx
    by_contra hn
    exact hx (hs (subset_tsupport _ hn))
  refine ⟨hc.memLp_of_bound hd.continuous.aestronglyMeasurable _ (Eventually.of_forall hM),
    Eventually.of_forall hout, ?_⟩
  let k := fun t : ℝ => (1 + t^2)⁻¹
  let ind := interval.indicator (fun _ : ℝ => (1 : ℝ))
  let D := fun z : ℝ × ℝ => ind z.1 * k (z.2 - z.1)
  let C := (L : ℝ)^2 + (2*M)^2
  have hC : 0 ≤ C := by positivity
  have hDi : Integrable D volume := by
    have hi : Integrable ind volume := by
      exact integrable_indicator_iff (show MeasurableSet interval from measurableSet_Ioo) |>.2
        (integrableOn_const (by simp [interval, Real.volume_Ioo]))
    exact MeasurePreserving.integrable_comp_of_integrable
      (measurePreserving_prod_sub (volume : Measure ℝ) (volume : Measure ℝ))
      (hi.mul_prod integrable_inv_one_add_sq)
  have hDs : Integrable (fun z : ℝ × ℝ => D z.swap) volume := hDi.swap
  have hm : Measurable (fun z : ℝ × ℝ => (g z.1 - g z.2)^2 / (z.1 - z.2)^2) := by
    exact (((hd.continuous.measurable.comp measurable_fst).sub
      (hd.continuous.measurable.comp measurable_snd)).pow_const _).div
      ((measurable_fst.sub measurable_snd).pow_const _)
  refine ((hDi.add hDs).const_mul C).mono' hm.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro z
  have hn : 0 ≤ (g z.1 - g z.2)^2 / (z.1 - z.2)^2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  have hD (z : ℝ × ℝ) : 0 ≤ D z := by
    dsimp [D, k, ind]
    exact mul_nonneg (by classical exact indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
  have hq : (g z.1 - g z.2)^2 / (z.1 - z.2)^2 ≤ C / (1 + (z.2 - z.1)^2) := by
    by_cases hz : z.1 = z.2
    · simp [hz, hC]
    have hn0 : z.1 - z.2 ≠ 0 := sub_ne_zero.mpr hz
    have hd0 : 0 < (z.1 - z.2)^2 := sq_pos_of_ne_zero hn0
    have hL₁ : |g z.1-g z.2| ≤ L * |z.1-z.2| := by
      simpa only [Real.dist_eq] using hL.dist_le_mul z.1 z.2
    have hQ : (g z.1 - g z.2)^2 / (z.1 - z.2)^2 ≤ (L : ℝ)^2 := by
      apply (div_le_iff₀ hd0).2
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hL₁ 2
    have hAbs : |g z.1 - g z.2| ≤ 2*M := by
      have ha := abs_sub (g z.1) (g z.2)
      have h₁ := hM z.1
      have h₂ := hM z.2
      rw [Real.norm_eq_abs] at h₁ h₂
      linarith
    have hQ₂ : (g z.1 - g z.2)^2 ≤ (2*M)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    rw [show (z.2-z.1)^2 = (z.1-z.2)^2 by ring]
    apply (le_div_iff₀ (by positivity : 0 < 1+(z.1-z.2)^2)).2
    rw [mul_add, mul_one, div_mul_cancel₀ _ hd0.ne']
    exact add_le_add hQ hQ₂
  by_cases hx : z.1 ∈ interval
  · have hDx : D z = (1 + (z.2-z.1)^2)⁻¹ := by simp [D, k, ind, hx]
    change _ ≤ C * (D z + D z.swap)
    calc
      _ ≤ C * D z := by simpa only [hDx, div_eq_mul_inv] using hq
      _ ≤ C * (D z + D z.swap) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hD _)) hC
  · by_cases hy : z.2 ∈ interval
    · have hDy : D z.swap = (1 + (z.2-z.1)^2)⁻¹ := by
        simp [D, k, ind, hy, show (z.1-z.2)^2 = (z.2-z.1)^2 by ring]
      change _ ≤ C * (D z + D z.swap)
      calc
        _ ≤ C * D z.swap := by simpa only [hDy, div_eq_mul_inv] using hq
        _ ≤ C * (D z + D z.swap) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hD _)) hC
    · rw [hout z.1 hx, hout z.2 hy, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
      exact mul_nonneg hC (add_nonneg (hD _) (hD _))

private theorem kernel_exterior (K : U →L[ℝ] U)
    (hK : ∀ f : U, IsFormDomain (K f) ∧
      ∀ g : ℝ → ℝ, IsFormDomain g → energy (K f) g = ∫ x in interval, f x * g x) :
    ∀ f : U, K f = 0 → ∀ᵐ x ∂(volume : Measure ℝ), x ∈ interval → f x = 0 := by
  intro f hzero
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  · exact ((Lp.memLp f).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  · intro g hd hc hs
    have hg := (hK f).2 g (smooth_test_in_form hd hc hs)
    have hleft : energy (K f) g = 0 := by
      have hae : (K f : ℝ → ℝ) =ᵐ[volume] 0 := by
        rw [hzero]
        exact Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)
      unfold energy
      suffices (∫ z : ℝ × ℝ, ((K f : ℝ → ℝ) z.1 - (K f : ℝ → ℝ) z.2) *
          (g z.1 - g z.2) / (z.1-z.2)^2) = 0 by rw [this, zero_div]
      rw [← integral_zero (μ := (volume : Measure (ℝ × ℝ))) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae, Measure.quasiMeasurePreserving_snd.ae hae]
        with z h₁ h₂
      change ((K f : ℝ → ℝ) z.1 - (K f : ℝ → ℝ) z.2) * (g z.1 - g z.2) /
        (z.1-z.2)^2 = 0
      simp [h₁, h₂]
    rw [← integral_indicator (show MeasurableSet interval from measurableSet_Ioo)] at hg
    rw [hleft] at hg
    rw [hg]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ interval
    · simp [hx, smul_eq_mul, mul_comm]
    · have hz : g x = 0 := by
        by_contra hn
        exact hx (hs (subset_tsupport _ hn))
      simp [hx, hz]

end OMA.MO433746Compact

open OMA.MO433746Compact in
theorem OMA.solution : OMA.R_mo_433746_R1_H2_R1_H1_R1.H2 := by
  intro K hK
  exact ⟨inverse_isCompact K hK, kernel_exterior K hK⟩

