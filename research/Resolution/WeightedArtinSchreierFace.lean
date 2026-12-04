import research.Resolution.TranslatedPointProjection

/-! If the linear coefficient is strictly above a supporting weight,
translation of the Artin–Schreier equation acts on that face by Frobenius. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp
variable {S σ : Type*} [CommRing S]

private theorem product_witness {M z : MvPowerSeries σ S} {d : σ →₀ ℕ}
    (nz : coeff d (M*z) ≠ 0) : ∃ b c, coeff b M ≠ 0 ∧ coeff c z ≠ 0 ∧ b+c=d := by
  classical
  rw [coeff_mul] at nz
  obtain ⟨⟨b,c⟩,mem,active⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  exact ⟨b,c,left_ne_zero_of_mul active,right_ne_zero_of_mul active,Finset.mem_antidiagonal.mp mem⟩

/-- For every translation preserving the lower supporting weight H, the
translation itself has weight at least H/p, and the mixed correction M*z
vanishes on the whole face of weight H. No monomial hypothesis is needed. -/
theorem translation_above_support (p : ℕ) [Fact p.Prime] [CharP S p] [IsReduced S]
    (w : σ → ℕ) (H : ℕ) (M F z : MvPowerSeries σ S)
    (lin : ∀ b, coeff b M ≠ 0 → (p-1)*H < p*(weight w b))
    (old : ∀ b, weight w b < H → coeff b F = 0)
    (new : ∀ b, weight w b < H → coeff b (F-z^p+M*z) = 0) :
    (∀ c, coeff c z ≠ 0 → H ≤ p*(weight w c)) ∧
    ∀ d, weight w d ≤ H → coeff d (F-z^p+M*z) = coeff d (F-z^p) := by
  have pos := (Fact.out : p.Prime).pos
  have split (n : ℕ) : (p-1)*n+n=p*n := by
    rw [← Nat.succ_mul, show (p-1).succ=p by omega]
  have above (c : σ →₀ ℕ) (hc : coeff c z ≠ 0) : H ≤ p*(weight w c) := by
    have nz : z ≠ 0 := fun eq => hc (by rw [eq,map_zero])
    obtain ⟨a,ha,min⟩ := exists_coeff_ne_zero_and_weightedOrder w ((ne_zero_iff_weightedOrder_finite w).mp nz)
    let n := weight w a
    have least (v : σ →₀ ℕ) (hv : coeff v z ≠ 0) : n ≤ weight w v := by
      exact_mod_cast min.le.trans (weightedOrder_le w hv)
    suffices H ≤ p*n from this.trans (Nat.mul_le_mul_left p (least c hc))
    by_contra! low
    have weightEq : weight w (p • a) = p*n := by rw [map_nsmul]; rfl
    have mixed : coeff (p • a) (M*z) = 0 := by
      by_contra active
      obtain ⟨b,v,nb,nv,add⟩ := product_witness active
      have eq : weight w b + weight w v = p*n := by rw [← map_add,add,weightEq]
      have lt : p*((p-1)*n) < p*(weight w b) :=
        calc _ = (p-1)*(p*n) := by ring
             _ ≤ (p-1)*H := Nat.mul_le_mul_left _ low.le
             _ < _ := lin b nb
      have more := add_lt_add_of_lt_of_le (Nat.lt_of_mul_lt_mul_left lt) (least v nv)
      rw [split,eq] at more
      exact more.false
    have atp := new (p • a) (weightEq ▸ low)
    rw [map_add,map_sub,old _ (weightEq ▸ low),mixed,add_zero,zero_sub,neg_eq_zero,
      ← MvPowerSeries.map_frobenius_expand p pos.ne',coeff_map,coeff_expand_smul,frobenius_def] at atp
    exact ha ((isNilpotent_iff_eq_zero.mp ⟨p,atp⟩))
  refine ⟨above,fun d hd => ?_⟩
  rw [map_add]
  suffices coeff d (M*z) = 0 by rw [this,add_zero]
  by_contra active
  obtain ⟨b,v,nb,nv,add⟩ := product_witness active
  have sum : weight w b + weight w v ≤ H := by rw [← map_add,add]; exact hd
  have impossible := add_lt_add_of_lt_of_le (lin b nb) (above v nv)
  rw [split,← Nat.mul_add] at impossible
  exact (not_lt_of_ge (Nat.mul_le_mul_left p sum)) impossible

end Resolution.ArtinSchreier
