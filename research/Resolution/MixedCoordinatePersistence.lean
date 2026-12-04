import research.Resolution.MixedPointCurvePersistence

/-! Simultaneous ordinate translation for infinite mixed-cover blowups
in a fixed coordinate chart. Both coefficients then vanish to the full
required orders along the transverse coordinate subspace. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable Resolution.PointTransform
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

theorem mixed_coordinate_persistence (p : ℕ) [Fact p.Prime] [CharP k p]
    (T : Finset σ) (non : T.Nonempty) (j : σ) (out : j ∉ T)
    (M F t : ℕ → MvPowerSeries σ k)
    (lin : ∀ i, subst (chartVariable T j) (M i)=X j^(p-1)*M (i+1))
    (con : ∀ i, subst (chartVariable T j) (F i)=X j^p*(F (i+1)+(t i)^p-M (i+1)*t i)) :
    let I := Ideal.span (X '' (T : Set σ)) (α := MvPowerSeries σ k)
    ∃ b : ℕ → MvPowerSeries σ k, ∀ i, X j ∣ b i ∧ M i ∈ I^(p-1) ∧ F i+(b i)^p-M i*b i ∈ I^p := by
  intro I
  have mem (r : ℕ) (g : MvPowerSeries σ k) : CenterOrderAtLeast T r g ↔ g ∈ I^r := by
    obtain ⟨l,hl⟩ := non
    simpa only [← Finset.coe_insert,Finset.insert_erase hl] using
      centerOrder_iff_ideal_power (T.erase l) l (Finset.notMem_erase _ _) r g
  let c := substAlgHom (R := k) (chart_hasSubst (k := k) T j)
  have cv (f : MvPowerSeries σ k) : c f = subst (chartVariable T j) f := substAlgHom_apply _ _
  have cx : c (X j)=X j := by rw [substAlgHom_X]; simp [chartVariable,out]
  have cM (i) : c (M i)=X j^(p-1)*M (i+1) := (cv _).trans (lin i)
  have cF (i) : c (F i)=X j^p*(F (i+1)+(t i)^p-M (i+1)*t i) := (cv _).trans (con i)
  have mh (i) : M i ∈ I^(p-1) := (mem _ _).mp
    (repeated_chart_center T j out (p-1) (fun n => M (i+n)) (fun n => lin _))
  obtain ⟨b,tail⟩ := exceptional_translation_tail j t
  let delta i := c (b (i+1)-t i)-(b (i+1)-t i)
  have delta_mem (i) : delta i ∈ I := by
    simpa only [pow_one,delta,cv] using (mem 1 _).mp (point_chart_difference T j out (b (i+1)-t i))
  let H i := F i+(b i)^p-M i*b i
  let E i := (delta i)^p-M (i+1)*delta i
  have pp := (Fact.out : p.Prime).pos
  let : CharP (MvPowerSeries σ k) p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have power (x : MvPowerSeries σ k) : x^(p-1)*x=x^p := by
    rw [← pow_succ,Nat.sub_one_add_one pp.ne']
  have high (i) : CenterOrderAtLeast T p (E i) := by
    have prod := Ideal.mul_mem_mul (mh (i+1)) (delta_mem i)
    rw [← pow_succ,Nat.sub_one_add_one pp.ne'] at prod
    exact (mem p _).mpr ((I^p).sub_mem (Ideal.pow_mem_pow (delta_mem i) p) prod)
  have law (i) : c (H i)=X j^p*(H (i+1)+E i) := by
    have cb : c (b i)=X j*(b (i+1)-t i+delta i) := by
      conv_lhs => rw [tail i,map_mul,cx]
      exact congrArg (X j*·) (by dsimp only [delta]; abel)
    change c (F i+(b i)^p-M i*b i)=_
    rw [map_sub,map_add,map_pow,map_mul,cF,cM,cb,mul_pow,add_pow_char,sub_pow_char]
    rw [show X (R := k) j^(p-1)*M (i+1)*(X j*(b (i+1)-t i+delta i))=
        (X j^(p-1)*X j)*(M (i+1)*(b (i+1)-t i+delta i)) by ring,power]
    dsimp only [H,E]
    ring
  exact ⟨b,fun i => ⟨⟨_,tail i⟩,mh i,(mem _ _).mp (repeated_chart_center_with_errors T j out p H E high (fun n => (cv _).symm.trans (law n)) i)⟩⟩

end Resolution.ArtinSchreier
