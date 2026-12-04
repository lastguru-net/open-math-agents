import research.Resolution.SectionFrameTransition
import research.Resolution.SwitchingMixedCurveTermination

/-! Termination with moving formal sections and changes of exceptional
coordinate in their overlaps. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries
variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
local notation "S" => MvPowerSeries σ k
local notation:max "Base" i:arg => MvPowerSeries {l : σ // l≠i} k

theorem switching_section_sequence_impossible (p : ℕ) [Fact p.Prime] [CharP k p]
    (u v : ℕ → σ) (ne : u 0≠v 0) (a : (n : ℕ) → Base (u n))
    (moves : ∀ n, (u n=u (n+1) ∧ v n=v (n+1)) ∨ (u n=v (n+1) ∧ v n=u (n+1) ∧ IsUnit (a (n+1))))
    (M F t : ℕ → S) (I : Ideal S) (xi : X (u 0) ∈ I) (xj : X (v 0) ∈ I)
    (excludes : NoMixedScalingOn p I (M 0) (F 0))
    (lin : ∀ n, sectionPull (u n) (v n) (a n) (M n)=X (v n)^(p-1)*M (n+1))
    (con : ∀ n, sectionPull (u n) (v n) (a n) (F n)=X (v n)^p*(F (n+1)+(t n)^p-M (n+1)*t n)) : False := by
  let i := u 0
  let j := v 0
  let U n := u (n-1)
  let V n := v (n-1)
  have axes (n : ℕ) : AxisOrder i j (u n) (v n) := by
    induction n with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ n ih =>
      rcases moves n with same|sw
      · rwa [← same.1,← same.2]
      · rw [← sw.2.1,← sw.1]; exact ih.flip
  have sep (n : ℕ) : u n≠v n := by
    rcases axes n with h|h
    · rwa [h.1,h.2]
    · rw [h.1,h.2]; exact ne.symm
  have trans (n : ℕ) : (U n=u n ∧ V n=v n) ∨ (U n=v n ∧ V n=u n ∧ IsUnit (a n)) := by
    cases n with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ n => exact moves n
  have advance (n : ℕ) (q : SectionFrame σ k) := q.exists_square i j (U n) (V n) (u n) (v n) ne
    (sep n) (axes n) (a n) (trans n)
  choose c r squares using advance
  let q : ℕ → SectionFrame σ k := Nat.rec (SectionFrame.identity σ k) r
  let b n := c n (q n)
  let π n := sectionPull i j (b n)
  let μ n := (q n).toMap i j (U n) (V n)
  let scale (n : ℕ) := ((q (n+1)).exceptional:S)
  let H : ℕ → S := Nat.rec 1 (fun n h => π n h*scale n)
  let m n := H n^(p-1)*μ n (M n)
  let f n := H n^p*μ n (F n)
  let τ n := H (n+1)*μ (n+1) (t n)
  have square (n : ℕ) (g : S) : π n (μ n g)=μ (n+1) (sectionPull (u n) (v n) (a n) g) := squares n (q n) g
  have exc (n : ℕ) : μ (n+1) (X (v n))=X j*scale n := (q (n+1)).map_exceptional i j (u n) (v n) (sep n)
  have start (g : S) : μ 0 g=g := SectionFrame.map_identity i j g
  have initialM : m 0=M 0 := by change (1:S)^(p-1)*μ 0 (M 0)=_; rw [one_pow,one_mul,start]
  have initialF : f 0=F 0 := by change (1:S)^p*μ 0 (F 0)=_; rw [one_pow,one_mul,start]
  have acc := section_curve_accessible p i j ne (M 0) (F 0) I xi xj excludes
  refine (not_acc_iff_exists_descending_chain.mpr ?_) acc
  refine ⟨fun n => (m n,f n),Prod.ext initialM initialF,fun n => ⟨b n,τ n,?_,?_⟩⟩
  · rw [← sectionPull_apply]
    change π n (H n^(p-1)*μ n (M n))=X j^(p-1)*(H (n+1)^(p-1)*μ (n+1) (M (n+1)))
    rw [map_mul,map_pow,square,lin,map_mul,map_pow,exc,show H (n+1)=π n (H n)*scale n from rfl]
    simp only [mul_pow]; ring
  · rw [← sectionPull_apply]
    change π n (H n^p*μ n (F n))=X j^p*(H (n+1)^p*μ (n+1) (F (n+1))+
      (H (n+1)*μ (n+1) (t n))^p-(H (n+1)^(p-1)*μ (n+1) (M (n+1)))*(H (n+1)*μ (n+1) (t n)))
    rw [map_mul,map_pow,square,con,map_mul,map_pow,exc,map_sub,map_add,map_pow,map_mul,
      show H (n+1)=π n (H n)*scale n from rfl]
    exact rescale_mixed_chart p (Fact.out : p.Prime).ne_zero _ _ _ _ _ _

end Resolution.ArtinSchreier
