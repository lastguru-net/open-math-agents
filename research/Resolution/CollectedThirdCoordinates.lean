import research.Resolution.PowerSeriesCoefficientPolygon

/-! Reassemble an exceptional-line equation into three ordinary power
series coordinates, preserving multiplication and the Newton polyhedron. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries IsLocalRing
variable {k : Type*} [Field k]

private def joinIndex (d : Fin 2 →₀ ℕ) (n : ℕ) := spaceIndex (d 0) (d 1) n
private def firstTwo (v : Fin 3 →₀ ℕ) := planeIndex (v 0) (v 1)
private theorem join_first (v : Fin 3 →₀ ℕ) : joinIndex (firstTwo v) (v 2)=v := by ext a; fin_cases a <;> rfl
private theorem first_join (d : Fin 2 →₀ ℕ) (n : ℕ) : firstTwo (joinIndex d n)=d := by ext a; fin_cases a <;> rfl

private theorem collected_coeff (F : MvPowerSeries (Fin 3) k) (d : Fin 2 →₀ ℕ) (n : ℕ) :
    PowerSeries.coeff n (coeff d (collectThirdVariable F))=coeff (joinIndex d n) F := by
  change PowerSeries.coeff n (PowerSeries.mk (fun t => coeff (joinIndex d t) F))=_
  rw [PowerSeries.coeff_mk]

private theorem collected_mul (F G : MvPowerSeries (Fin 3) k) :
    collectThirdVariable (F*G)=collectThirdVariable F*collectThirdVariable G := by
  classical
  ext d n
  rw [collected_coeff,coeff_mul,coeff_mul,map_sum]
  simp only [PowerSeries.coeff_mul,collected_coeff]
  let val (w : ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) × (ℕ × ℕ)) :=
    coeff (joinIndex w.1.1 w.2.1) F*coeff (joinIndex w.1.2 w.2.2) G
  change _ = ∑ u ∈ Finset.antidiagonal d, ∑ v ∈ Finset.antidiagonal n, val (u,v)
  rw [← Finset.sum_product]
  apply Finset.sum_bij'
    (fun u _ => ((firstTwo u.1,firstTwo u.2),(u.1 2,u.2 2)))
    (fun w _ => (joinIndex w.1.1 w.2.1,joinIndex w.1.2 w.2.2))
  · rintro ⟨a,b⟩ hu
    have eq := Finset.mem_antidiagonal.mp hu
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_antidiagonal.mpr
      ext t
      fin_cases t
      · exact DFunLike.congr_fun eq 0
      · exact DFunLike.congr_fun eq 1
    · exact Finset.mem_antidiagonal.mpr (DFunLike.congr_fun eq 2)
  · rintro ⟨⟨a,b⟩,⟨u,v⟩⟩ hw
    obtain ⟨pair,sum⟩ := Finset.mem_product.mp hw
    have ab := Finset.mem_antidiagonal.mp pair
    have uv := Finset.mem_antidiagonal.mp sum
    apply Finset.mem_antidiagonal.mpr
    ext t
    fin_cases t
    · exact DFunLike.congr_fun ab 0
    · exact DFunLike.congr_fun ab 1
    · exact uv
  · rintro ⟨a,b⟩ _; simp only [join_first]
  · rintro ⟨⟨a,b⟩,⟨u,v⟩⟩ _; simp only [first_join]; rfl
  · rintro ⟨a,b⟩ _; simp only [val,join_first]

private def expandThirdVariable (h : MvPowerSeries (Fin 2) (PowerSeries k)) : MvPowerSeries (Fin 3) k :=
  fun v => PowerSeries.coeff (v 2) (coeff (firstTwo v) h)

/-- Collecting the third variable is a ring equivalence, so the coordinate
conversion respects ordinate translations and pth powers. -/
def collectThirdRingEquiv : MvPowerSeries (Fin 3) k ≃+* MvPowerSeries (Fin 2) (PowerSeries k) where
  toFun := collectThirdVariable
  invFun := expandThirdVariable
  left_inv F := by ext v; change PowerSeries.coeff (v 2) (coeff (firstTwo v) (collectThirdVariable F))=_; rw [collected_coeff,join_first]
  right_inv h := by ext d n; rw [collected_coeff]; change PowerSeries.coeff n (coeff (firstTwo (joinIndex d n)) h)=_; rw [first_join]
  map_mul' := collected_mul
  map_add' F G := by ext d n; rw [collected_coeff,map_add,map_add,map_add,collected_coeff,collected_coeff]

/-- An isomorphism of local coefficient rings preserves the entire
coefficient polyhedron before projecting. -/
theorem localCoefficientPolyhedron_map_equiv {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (e : R ≃+* S) (p : ℕ) (f : MvPowerSeries (Fin 2) R) :
    localCoefficientPolyhedron p (map e.toRingHom f)=localCoefficientPolyhedron p f := by
  have maxEq : (maximalIdeal R).map e.toRingHom=maximalIdeal S := map_maximalIdeal_of_surjective _ e.surjective
  have orders (c : R) : {n : ℕ | e c ∈ maximalIdeal S^n}={n : ℕ | c ∈ maximalIdeal R^n} := by
    ext n
    change e c ∈ maximalIdeal S^n ↔ _
    rw [← maxEq,← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff
  ext x
  constructor
  · intro hx K cv up inc
    apply hx K cv up
    intro i m n active greatest
    rw [coeff_map] at active greatest
    rw [show {t : ℕ | e.toRingHom (coeff (planeIndex i m) f) ∈ maximalIdeal S^t}=_ from orders _] at greatest
    exact inc i m n (fun zero => active (by rw [zero,map_zero])) greatest
  · intro hx K cv up inc
    apply hx K cv up
    intro i m n active greatest
    apply inc i m n
    · rw [coeff_map]; exact (map_ne_zero_iff _ e.injective).mpr active
    · rw [coeff_map,show {t : ℕ | e.toRingHom (coeff (planeIndex i m) f) ∈ maximalIdeal S^t}=_ from orders _]
      exact greatest

end Resolution.ArtinSchreier
