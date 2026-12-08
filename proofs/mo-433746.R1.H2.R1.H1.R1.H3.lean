import OMAReductions.R_mo_433746_R1_H2_R1_H1_R1

/-!
Credit: @lastguru-net

For a compact positive injective operator, choose a unit vector at the
operator norm on each successive orthogonal complement. The norms are
antitone. Compactness rules out a fixed positive lower bound for them,
which proves that the greedy eigenvectors separate all points.
-/

open Filter MeasureTheory Set Submodule
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace OMA.MO433746Ordered

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem maximal_eigenvector {T : E →L[ℝ] E} [Nontrivial E]
    (hc : IsCompactOperator T) (hp : T.IsPositive) (hi : Function.Injective T) :
    ∃ x : E, ‖x‖ = 1 ∧ T x = ‖T‖ • x := by
  have hn : T ≠ 0 := by
    intro h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne E
    exact hxy (hi (by simp [h]))
  have hr := T.spectralRadius_eq_nnnorm hp.isSelfAdjoint
  have hnS : (spectrum ℝ T).Nonempty := by
    by_contra h
    have hS : spectrum ℝ T = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hz : (‖T‖₊ : ℝ≥0∞) = 0 := hr.symm.trans (by simp [spectralRadius, hS])
    exact hn (norm_eq_zero.mp (by simpa using congrArg ENNReal.toReal hz))
  have hr' : (spectralRadius ℝ T).toReal = ‖T‖ := by rw [hr]; rfl
  have hnorm : ‖T‖ ∈ spectrum ℝ T := by
    rcases Real.spectralRadius_mem_spectrum_or hnS with h | h
    · simpa only [hr'] using h
    · rw [hr'] at h
      have hnonneg : 0 ≤ -‖T‖ := (SpectrumRestricts.nnreal_iff.mp hp.spectrumRestricts) _ h
      linarith only [hnonneg, norm_pos_iff.mpr hn]
  obtain ⟨y, hy, hy0⟩ := ((hc.hasEigenvalue_iff_mem_spectrum
    (norm_ne_zero_iff.mpr hn)).2 hnorm).exists_hasEigenvector
  have hey : T y = ‖T‖ • y := Module.End.mem_eigenspace_iff.mp hy
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  · rw [map_smul, hey, smul_comm]

omit [CompleteSpace E] in
private theorem not_uniform_eigenvalue_lower_bound {T : E →L[ℝ] E} (hc : IsCompactOperator T)
    {v : ℕ → E} {m : ℕ → ℝ} (hn : ∀ i, ‖v i‖ = 1)
    (ho : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0)
    (he : ∀ i, T (v i) = m i • v i) {r : ℝ} (hr : 0 < r) :
    ¬ ∀ i, r ≤ m i := by
  intro hl
  obtain ⟨z, _, φ, hφ, hφlim⟩ := (hc.isCompact_closure_image_closedBall 1).isSeqCompact
    (x := fun n => T (v n)) fun n => subset_closure (mem_image_of_mem T (by simpa using (hn n).le))
  have hs : Tendsto (fun n => T (v (φ (n+1))) - T (v (φ n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hφlim.comp (tendsto_add_atTop_nat 1)).sub hφlim
  have hevent : ∀ᶠ n in atTop, ‖T (v (φ (n+1))) - T (v (φ n))‖ < r :=
    (tendsto_order.1 (by simpa only [norm_zero] using hs.norm)).2 _ hr
  obtain ⟨n, hnlt⟩ := hevent.exists
  have hne := (hφ (Nat.lt_succ_self n)).ne'
  have h₁ := hl (φ (n+1))
  have h₂ := hl (φ n)
  have heq : ‖T (v (φ (n+1))) - T (v (φ n))‖^2 = (m (φ (n+1)))^2 + (m (φ n))^2 := by
    rw [norm_sub_sq_real, he, he, real_inner_smul_left, real_inner_smul_right, ho _ _ hne]
    simp [norm_smul, hn, Real.norm_of_nonneg (hr.le.trans h₁), Real.norm_of_nonneg (hr.le.trans h₂)]
  have hs₁ := (sq_le_sq₀ hr.le (hr.le.trans h₁)).2 h₁
  have hs₂ : ‖T (v (φ (n+1))) - T (v (φ n))‖^2 < r^2 :=
    (sq_lt_sq₀ (norm_nonneg _) hr.le).2 hnlt
  nlinarith only [heq, hs₁, hs₂, sq_nonneg (m (φ n))]

private structure Frame (T : E →L[ℝ] E) where
  used : Submodule ℝ E
  fin : FiniteDimensional ℝ used
  invariant : ∀ x ∈ used, T x ∈ used

omit [CompleteSpace E] in
private theorem complementary_invariant {T : E →L[ℝ] E} (hs : T.IsSymmetric) (p : Frame T) :
    ∀ x ∈ p.usedᗮ, T x ∈ p.usedᗮ := by
  intro x hx y hy
  calc
    inner ℝ y (T x) = inner ℝ (T y) x := (hs y x).symm
    _ = 0 := ((p.used.mem_orthogonal x).1 hx) _ (p.invariant y hy)

omit [CompleteSpace E] in
private theorem complement_nontrivial {T : E →L[ℝ] E} (hE : ¬ FiniteDimensional ℝ E)
    (p : Frame T) : Nontrivial p.usedᗮ := by
  let : FiniteDimensional ℝ p.used := p.fin
  rw [← not_subsingleton_iff_nontrivial, Submodule.subsingleton_iff_eq_bot]
  intro h
  have ht := (p.used.orthogonal_eq_bot_iff).mp h
  let : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := ht ▸ p.fin
  exact hE (Submodule.topEquiv (R := ℝ) (M := E)).finiteDimensional

private noncomputable def Frame.extend {T : E →L[ℝ] E} (p : Frame T) (v : E) {m : ℝ}
    (hv : T v = m • v) : Frame T := by
  letI : FiniteDimensional ℝ p.used := p.fin
  refine ⟨p.used ⊔ ℝ ∙ v, inferInstance, ?_⟩
  intro x hx
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [map_add, map_smul, hv, smul_smul]
  exact Submodule.add_mem_sup (p.invariant _ hu) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem ordered_basis (T : E →L[ℝ] E) (hcomp : IsCompactOperator T)
    (hpos : T.IsPositive) (hinj : Function.Injective T) (hE : ¬ FiniteDimensional ℝ E) :
    ∃ (m : ℕ → ℝ) (v : ℕ → E), Antitone m ∧ (∀ j, 0 < m j) ∧
      (∀ j, T (v j) = m j • v j) ∧
      (∀ j k, inner ℝ (v j) (v k) = if j = k then 1 else 0) ∧
      (∀ f g : E, (∀ j, inner ℝ f (v j) = inner ℝ g (v j)) → f = g) := by
  classical
  let rest (p : Frame T) : p.usedᗮ →L[ℝ] p.usedᗮ :=
    T.restrict (complementary_invariant hpos.isSymmetric p)
  have hrest_pos (p : Frame T) : (rest p).IsPositive := by
    refine (ContinuousLinearMap.isPositive_iff _).2 ⟨?_, ?_⟩
    · exact hpos.isSymmetric.restrict_invariant (complementary_invariant hpos.isSymmetric p)
    · exact fun x => (ContinuousLinearMap.isPositive_iff T).1 hpos |>.2 x
  have hrest_inj (p : Frame T) : Function.Injective (rest p) := by
    intro x y heq
    exact Subtype.ext (hinj (congrArg Subtype.val heq))
  have hrest_eigen (p : Frame T) :
      ∃ x : p.usedᗮ, ‖x‖ = 1 ∧ rest p x = ‖rest p‖ • x := by
    let := complement_nontrivial hE p
    have hc : IsCompactOperator (rest p) :=
      hcomp.restrict' (complementary_invariant hpos.isSymmetric p)
    exact maximal_eigenvector hc (hrest_pos p) (hrest_inj p)
  choose pick hpn hpe using hrest_eigen
  have he (p : Frame T) : T (pick p : E) = ‖rest p‖ • (pick p : E) :=
    congrArg Subtype.val (hpe p)
  let init : Frame T := ⟨⊥, inferInstance, by simp⟩
  let s : ℕ → Frame T := Nat.rec init fun _ p => p.extend (pick p) (he p)
  let v (n : ℕ) : E := pick (s n)
  let m (n : ℕ) : ℝ := ‖rest (s n)‖
  have hstep (n : ℕ) : (s (n+1)).used = (s n).used ⊔ ℝ ∙ v n := rfl
  have hsmono : Monotone fun n => (s n).used :=
    monotone_nat_of_le_succ (fun n => by rw [hstep]; exact le_sup_left)
  have hins (n : ℕ) : v n ∈ (s (n+1)).used := by
    rw [hstep]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hn (n : ℕ) : ‖v n‖ = 1 := hpn _
  have hev (n : ℕ) : T (v n) = m n • v n := he _
  have hb (n : ℕ) (x : E) (hx : x ∈ (s n).usedᗮ) : ‖T x‖ ≤ m n * ‖x‖ :=
    (rest (s n)).le_opNorm ⟨x, hx⟩
  have hmpos (n : ℕ) : 0 < m n := by
    by_contra! h
    have hzero : m n = 0 := le_antisymm h (norm_nonneg (rest (s n)))
    have hTzero : T (v n) = 0 := by rw [hev, hzero, zero_smul]
    have hz : v n = 0 := hinj (hTzero.trans (map_zero T).symm)
    have hn' := hn n
    simp [hz] at hn'
  have hmmono : Antitone m := by
    intro n k hnk
    have h := hb n (v k) (Submodule.orthogonal_le (hsmono hnk) (pick (s k)).property)
    rwa [hev, norm_smul, Real.norm_of_nonneg (hmpos k).le, hn, mul_one, mul_one] at h
  have ho (i j : ℕ) (hij : i ≠ j) : inner ℝ (v i) (v j) = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Submodule.inner_right_of_mem_orthogonal
        (hsmono (Nat.succ_le_of_lt h) (hins i)) (pick (s j)).property
    · exact Submodule.inner_left_of_mem_orthogonal
        (hsmono (Nat.succ_le_of_lt h) (hins j)) (pick (s i)).property
  refine ⟨m, v, hmmono, hmpos, hev, ?_, ?_⟩
  · intro j k
    by_cases h : j = k
    · subst k
      simp [hn]
    · simp [h, ho _ _ h]
  · intro f g hfg
    by_contra hnfg
    let x := f-g
    have hxo (n : ℕ) : x ∈ (s n).usedᗮ := by
      induction n with
      | zero => change x ∈ (⊥ : Submodule ℝ E)ᗮ; simp
      | succ n ih =>
        rw [hstep, ← Submodule.inf_orthogonal, Submodule.mem_inf,
          Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact ⟨ih, by dsimp [x]; rw [inner_sub_left, hfg, sub_self]⟩
    have hx : x ≠ 0 := sub_ne_zero.mpr hnfg
    have hTx : T x ≠ 0 := fun h => hx (hinj (by simpa using h))
    have hr : 0 < ‖T x‖ / ‖x‖ :=
      div_pos (norm_pos_iff.mpr hTx) (norm_pos_iff.mpr hx)
    exact not_uniform_eigenvalue_lower_bound hcomp hn ho hev hr
      (fun n => (div_le_iff₀ (norm_pos_iff.mpr hx)).2 (hb n x (hxo n)))

end Abstract

open OMA.S_mo_433746

noncomputable abbrev U := Lp ℝ 2 (volume : Measure ℝ)

private def supported : Submodule ℝ U where
  carrier := {f | ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → f x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx _
    exact hx
  add_mem' {f g} hf hg := by
    change ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → (f+g) x = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hx hfx hgx hxi
    rw [hx]
    change f x + g x = 0
    rw [hfx hxi, hgx hxi, add_zero]
  smul_mem' c f hf := by
    change ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → (c • f) x = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with x hx hfx hxi
    rw [hx]
    change c * f x = 0
    rw [hfx hxi, mul_zero]

private theorem isClosed_supported : IsClosed (supported : Set U) := by
  apply IsSeqClosed.isClosed
  intro w f hw hf
  obtain ⟨a, _, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hw' : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n, x ∉ interval → w n x = 0 :=
    ae_all_iff.2 fun n => hw n
  filter_upwards [ha, hw'] with x hx hz hxi
  have he : (fun n => w (a n) x) = fun _ => 0 := funext fun n => hz _ hxi
  rw [he] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

private instance supported_complete : CompleteSpace supported := isClosed_supported.completeSpace_coe

private noncomputable def cut (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private theorem cut_pos (n : ℕ) : 0 < cut n := by unfold cut; positivity

private theorem cut_lt_one (n : ℕ) : cut n < 1 := by
  unfold cut
  exact (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem cut_anti : StrictAnti cut := by
  intro i j h
  unfold cut
  exact one_div_lt_one_div_of_lt (by positivity)
    (by linarith only [show (i : ℝ) < (j : ℝ) by exact_mod_cast h])

private noncomputable def band (n : ℕ) : Set ℝ := Ioc (cut (n+1)) (cut n)

private theorem band_le (n : ℕ) : band n ⊆ interval := by
  intro x hx
  change cut (n+1) < x ∧ x ≤ cut n at hx
  exact ⟨(by linarith [cut_pos (n+1), hx.1]), hx.2.trans_lt (cut_lt_one n)⟩

private theorem band_disjoint : Pairwise (fun i j => Disjoint (band i) (band j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (Ioc_disjoint_Ioc_of_le (cut_anti.antitone (Nat.succ_le_of_lt h))).symm
  · exact Ioc_disjoint_Ioc_of_le (cut_anti.antitone (Nat.succ_le_of_lt h))

private theorem band_meas (n : ℕ) : MeasurableSet (band n) := measurableSet_Ioc

private theorem band_finite (n : ℕ) : volume (band n) ≠ ∞ := by
  rw [band, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private noncomputable def bandVector (n : ℕ) : supported := by
  refine ⟨indicatorConstLp 2 (band_meas n) (band_finite n) 1, ?_⟩
  have hae : ∀ᵐ x : ℝ ∂volume,
      x ∉ band n → indicatorConstLp 2 (band_meas n) (band_finite n) (1 : ℝ) x = 0 :=
    indicatorConstLp_coeFn_notMem
  filter_upwards [hae] with x hx hxi
  exact hx fun hn => hxi (band_le n hn)

private theorem bandVector_norm_pos (n : ℕ) : 0 < ‖bandVector n‖ := by
  have h : inner ℝ (bandVector n : U) (bandVector n : U) =
      (volume : Measure ℝ).real (band n ∩ band n) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (band_meas n) (band_meas n)
      (band_finite n) (band_finite n)
  rw [real_inner_self_eq_norm_sq, inter_self, Measure.real, band, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (cut_anti (Nat.lt_succ_self n)).le)] at h
  have hpos : 0 < cut n-cut (n+1) := sub_pos.mpr (cut_anti (Nat.lt_succ_self n))
  change 0 < ‖(bandVector n : U)‖
  by_contra! h'
  rw [le_antisymm h' (norm_nonneg _), zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  linarith

private theorem bandVector_orthog {i j : ℕ} (hij : i ≠ j) :
    inner ℝ (bandVector i) (bandVector j) = 0 := by
  change inner ℝ (bandVector i : U) (bandVector j : U) = 0
  rw [show inner ℝ (bandVector i : U) (bandVector j : U) =
      (volume : Measure ℝ).real (band i ∩ band j) from
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (band_meas i) (band_meas j)
      (band_finite i) (band_finite j)]
  simp [(band_disjoint hij).inter_eq]

private theorem supported_infinite : ¬ FiniteDimensional ℝ supported := by
  intro h
  let : FiniteDimensional ℝ supported := h
  let v (n : ℕ) : supported := ‖bandVector n‖⁻¹ • bandVector n
  have ho : Orthonormal ℝ v := by
    constructor
    · intro n
      simp only [v, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖bandVector n‖⁻¹)]
      exact inv_mul_cancel₀ (bandVector_norm_pos n).ne'
    · intro i j hij
      change inner ℝ (‖bandVector i‖⁻¹ • (bandVector i : U))
        (‖bandVector j‖⁻¹ • (bandVector j : U)) = 0
      have hz : inner ℝ (bandVector i : U) (bandVector j : U) = 0 := bandVector_orthog hij
      rw [real_inner_smul_left, real_inner_smul_right, hz, mul_zero, mul_zero]
  exact (Module.Finite.not_linearIndependent_of_infinite (R := ℝ) (M := supported) v) ho.linearIndependent


private theorem lifted_basis (K : U →L[ℝ] U)
    (hpos : K.IsPositive) (hcomp : IsCompactOperator K)
    (hs : ∀ f : U, K f ∈ supported)
    (hker : ∀ f : U, K f = 0 → ∀ᵐ x ∂(volume : Measure ℝ), x ∈ interval → f x = 0) :
    ∃ (m : ℕ → ℝ) (v : ℕ → U), Antitone m ∧ (∀ j, 0 < m j) ∧
      (∀ j, K (v j) = m j • v j) ∧ (∀ j, v j ∈ supported) ∧
      (∀ j k, inner ℝ (v j) (v k) = if j = k then 1 else 0) ∧
      (∀ f g : U, f ∈ supported → g ∈ supported →
        (∀ j, inner ℝ f (v j) = inner ℝ g (v j)) → f = g) := by
  let T : supported →L[ℝ] supported := K.restrict (fun x _ => hs x)
  have hc : IsCompactOperator T := hcomp.restrict' (fun x _ => hs x)
  have hp : T.IsPositive :=
    (ContinuousLinearMap.isPositive_iff _).2
      ⟨hpos.isSymmetric.restrict_invariant (fun x _ => hs x),
        fun x => (ContinuousLinearMap.isPositive_iff K).1 hpos |>.2 x⟩
  have hi : Function.Injective T := by
    intro f g h
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hz : K ((f : U) - (g : U)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
    have hOut : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ interval → ((f : U) - (g : U)) x = 0 :=
      supported.sub_mem f.2 g.2
    exact Lp.ext (by
      filter_upwards [hker _ hz, hOut, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx hx' hzero
      rw [hzero]
      by_cases hxi : x ∈ interval
      · exact hx hxi
      · exact hx' hxi)
  obtain ⟨m, v, hmono, hm, he, ho, hsep⟩ := ordered_basis T hc hp hi supported_infinite
  refine ⟨m, fun n => v n, hmono, hm, fun n => congrArg Subtype.val (he n),
    fun n => (v n).2, ho, ?_⟩
  intro f g hf hg h
  have hs' : (⟨f, hf⟩ : supported) = ⟨g, hg⟩ :=
    hsep ⟨f, hf⟩ ⟨g, hg⟩ h
  exact congrArg Subtype.val hs'

end OMA.MO433746Ordered

open OMA.MO433746Ordered in
theorem OMA.solution : OMA.R_mo_433746_R1_H2_R1_H1_R1.H3 := by
  intro K hpos hcomp hs hker
  exact lifted_basis K hpos hcomp hs hker
