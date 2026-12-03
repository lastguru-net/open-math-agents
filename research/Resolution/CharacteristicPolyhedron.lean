import research.Resolution.ArtinSchreierPreparation
import Mathlib.Analysis.Convex.Hull

/-! Characteristic polyhedra for purely inseparable and Artin–Schreier
equations in a formal power series ring, following Cossart–Piltant,
§2.1, Definition 2.8 and Proposition 2.7. -/

noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
universe u v
variable {k : Type u} [Field k] {σ : Type v}

/-- The point associated to a coefficient of Z^(p−n) with exponent d. -/
def exponentPoint (n : ℕ) (d : σ →₀ ℕ) : σ → ℝ := fun i => (d i : ℝ) / n

/-- The smallest convex upper set containing the scaled exponents of the
constant and linear coefficients of Z^p − M Z + F. -/
def polyhedron (p : ℕ) (M F : MvPowerSeries σ k) : Set (σ → ℝ) :=
  {x | ∀ C : Set (σ → ℝ), Convex ℝ C → IsUpperSet C →
    (∀ a, coeff a M ≠ 0 → exponentPoint (p-1) a ∈ C) →
    (∀ d, coeff d F ≠ 0 → exponentPoint p d ∈ C) → x ∈ C}

private theorem point_multiple (n : ℕ) (hn : 0 < n) (d : σ →₀ ℕ) :
    exponentPoint n (n • d) = fun i => (d i : ℝ) := by
  ext i
  simp [exponentPoint,hn.ne']

private theorem point_above_segment (p : ℕ) (hp : 1 < p) {C : Set (σ → ℝ)}
    (conv : Convex ℝ C) (upper : IsUpperSet C) {b e d : σ →₀ ℕ}
    (hb : (fun i => (b i : ℝ)) ∈ C) (he : (fun i => (e i : ℝ)) ∈ C)
    (bound : (p-1) • b + e ≤ d) : exponentPoint p d ∈ C := by
  have pos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  let a : ℝ := ((p-1 : ℕ) : ℝ) / p
  let c : ℝ := 1 / p
  have add : a+c = 1 := by
    change _ / (p : ℝ) + 1 / p = 1
    rw [← add_div,show ((p-1 : ℕ) : ℝ) + 1 = p by exact_mod_cast (Nat.sub_one_add_one (by omega : p ≠ 0)),
      div_self pos.ne']
  apply upper _ (conv hb he (show 0 ≤ a from div_nonneg (by positivity) pos.le)
    (show 0 ≤ c from div_nonneg zero_le_one pos.le) add)
  intro i
  change a * (b i : ℝ) + c * (e i : ℝ) ≤ (d i : ℝ) / p
  calc
    _ = (((p-1 : ℕ) : ℝ)*(b i : ℝ) + (e i : ℝ)) / p := by dsimp [a,c]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ pos.le
      exact_mod_cast (show (p-1)*b i + e i ≤ d i from by simpa using bound i)

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Every term of a translation lies in the polyhedron of the translated
equation if the starting coordinate is prepared. -/
private theorem translation_points_mem (M F t : MvPowerSeries σ k) (b : σ →₀ ℕ)
    (bound : ∀ a, coeff a M ≠ 0 → (p-1) • b ≤ a) (prep : IsPrepared p b F)
    {C : Set (σ → ℝ)} (conv : Convex ℝ C) (upper : IsUpperSet C) (hb : (fun i => (b i : ℝ)) ∈ C)
    (newF : ∀ d, coeff d (translate p M F t) ≠ 0 → exponentPoint p d ∈ C)
    (e : σ →₀ ℕ) (he : coeff e t ≠ 0) : (fun i => (e i : ℝ)) ∈ C := by
  have hp := (Fact.out : p.Prime).pos
  have hpp := (Fact.out : p.Prime).one_lt
  by_cases above : b ≤ e
  · exact upper (fun i => Nat.cast_le.mpr (above i)) hb
  obtain ⟨i,hi⟩ : ∃ i, e i < b i := by
    by_contra! h
    exact above h
  generalize eq : e i = n at *
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases new : coeff (p • e) (translate p M F t) ≠ 0
    · simpa only [point_multiple p hp] using newF _ new
    · have old : coeff (p • e) F = 0 := by
        by_contra no
        exact above (prep e no)
      have cor : coeff (p • e) (M*t) ≠ 0 := by
        intro z
        apply new
        rw [translate,map_add,map_sub,old,z,Inseparable.coeff_pow_at_multiple,zero_sub,add_zero]
        exact neg_ne_zero.mpr (pow_ne_zero _ he)
      obtain ⟨v,hv,ve⟩ := correction_witness p M t b bound cor
      have vi : v i < e i := by
        have key : (p-1)*b i + v i ≤ p*e i := by simpa using ve i
        have lt := Nat.mul_lt_mul_of_pos_left (show e i < b i by omega) (by omega : 0 < p-1)
        have eqp : (p-1)*e i + e i = p*e i := by rw [← Nat.succ_mul,show (p-1).succ = p by omega]
        omega
      have outside : ¬ b ≤ v := fun h => (by omega : v i < b i).not_ge (h i)
      have vc : (fun a => (v a : ℝ)) ∈ C := by
        apply ih (v i) (by omega) v hv outside <;> omega
      simpa only [point_multiple p hp] using point_above_segment p hpp conv upper hb vc ve

/-- When the coefficient of Z is a monomial times a unit, any prepared
coordinate minimizes the polyhedron over all formal translations. -/
theorem prepared_polyhedron_subset (M F t : MvPowerSeries σ k) (b : σ →₀ ℕ)
    (bound : ∀ a, coeff a M ≠ 0 → (p-1) • b ≤ a) (vertex : coeff ((p-1) • b) M ≠ 0)
    (prep : IsPrepared p b F) : polyhedron p M F ⊆ polyhedron p M (translate p M F t) := by
  intro x hx C conv upper hM newF
  have hp := (Fact.out : p.Prime).pos
  have hpp := (Fact.out : p.Prime).one_lt
  have hb : (fun i => (b i : ℝ)) ∈ C := by
    simpa only [point_multiple (p-1) (by omega)] using hM _ vertex
  apply hx C conv upper hM
  intro d hd
  by_cases new : coeff d (translate p M F t) ≠ 0
  · exact newF _ new
  by_cases hit : d ∈ Set.range (fun e : σ →₀ ℕ => p • e)
  · obtain ⟨e,rfl⟩ := hit
    rw [point_multiple p hp]
    exact upper (fun i => Nat.cast_le.mpr (prep e hd i)) hb
  · have cor : coeff d (M*t) ≠ 0 := by
      intro z
      apply new
      simpa only [translate,map_add,map_sub,z,Inseparable.coeff_pow_off_multiples p t d hit,sub_zero,add_zero] using hd
    obtain ⟨e,he,ed⟩ := correction_witness p M t b bound cor
    exact point_above_segment p hpp conv upper hb
      (translation_points_mem p M F t b bound prep conv upper hb newF e he) ed

variable [PerfectField k]

/-- The minimum over all formal translations is attained by a single
translation, for the Artin–Schreier branch with a normal-crossings
monomial times a unit as its linear coefficient. -/
theorem exists_minimal_polyhedron (M F : MvPowerSeries σ k) (b : σ →₀ ℕ)
    (bound : ∀ a, coeff a M ≠ 0 → (p-1) • b ≤ a) (vertex : coeff ((p-1) • b) M ≠ 0) :
    ∃ t, IsPrepared p b (translate p M F t) ∧
      ∀ s, polyhedron p M (translate p M F t) ⊆ polyhedron p M (translate p M F s) := by
  obtain ⟨t,ht⟩ := exists_prepared_translation p M F b bound
  refine ⟨t,ht,fun s => ?_⟩
  have H := prepared_polyhedron_subset p M (translate p M F t) (s-t) b bound vertex ht
  simpa only [← translate_add,add_sub_cancel] using H

/-- In the purely inseparable branch, deleting pth powers minimizes the
Newton polyhedron over every formal translation. -/
theorem inseparable_minimal_polyhedron (F t : MvPowerSeries σ k) :
    polyhedron p 0 (Inseparable.prepared p F) ⊆ polyhedron p 0 (translate p 0 F t) := by
  intro x hx C conv upper hM newF
  apply hx C conv upper hM
  intro d hd
  apply newF
  have h : coeff d (F - t ^ p) ≠ 0 :=
    Inseparable.support_prepared_subset_translate p F t (show d ∈ _ from hd)
  simpa only [translate, zero_mul, add_zero] using h

end Resolution.ArtinSchreier
