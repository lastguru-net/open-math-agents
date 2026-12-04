import research.Resolution.PreparedExceptionalSlice

/-! Order bounds for coefficients of the actual translated point chart
at a closed point of the exceptional line of a prepared pure cover. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries
variable {k : Type*} [Field k]

private theorem local_unchanged_bound (P F : Polynomial k) (a e : ℕ)
    (irr : Irreducible P) (degree : 0 < P.natDegree) (axis : a=0 ∨ ¬ P ∣ Polynomial.X)
    (nz : F ≠ 0) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    algebraMap (Polynomial k) R (Polynomial.X^a*F) ∈ IsLocalRing.maximalIdeal R^e →
      e ≤ F.natDegree/P.natDegree := by
  intro I R mem
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  have h : Polynomial.X^a*F ∈ I^e := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal_pow I R e]
    exact mem
  change Polynomial.X^a*F ∈ Ideal.span {P}^e at h
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  have cop : IsCoprime P (Polynomial.X^a) := by
    rcases axis with rfl | na
    · rw [pow_zero]; exact isCoprime_one_right
    · exact (irr.coprime_iff_not_dvd.mpr na).pow_right
  have small := Polynomial.natDegree_le_of_dvd (cop.pow_left.dvd_of_dvd_mul_left h) nz
  rw [Polynomial.natDegree_pow] at small
  exact (Nat.le_div_iff_mul_le degree).mpr small

/-- The exceptional order bound only needs preparation of the selected
polynomial slice when both chart exponents are divisible by p. -/
theorem localized_slice_order_bound (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (g : MvPowerSeries (Fin 2) (Polynomial k))
    (i m a : ℕ) (G : Polynomial k) (fac : coeff (planeIndex i m) g = Polynomial.X^a*G) (nz : G ≠ 0)
    (prepared : p ∣ i → p ∣ m → ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) g)
    (P : Polynomial k) (irr : Irreducible P) (degree : 0 < P.natDegree) (axis : a=0 ∨ ¬ P ∣ Polynomial.X) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    ∀ (z : MvPowerSeries (Fin 2) R) (e : ℕ),
      coeff (planeIndex i m) (map (algebraMap (Polynomial k) R) g-z^p) ∈ IsLocalRing.maximalIdeal R^e →
      e ≤ 1+G.natDegree/P.natDegree ∧ ((¬ p ∣ i ∨ ¬ p ∣ m ∨ p ∣ e) → e ≤ G.natDegree/P.natDegree) ∧
      (a=0 → 1 < P.natDegree → 1 < G.natDegree → e < G.natDegree) := by
  intro I R z e vanish
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have hp := (Fact.out : p.Prime).ne_zero
  rw [map_sub,coeff_map,fac,← MvPowerSeries.map_frobenius_expand p hp,coeff_map,frobenius_def] at vanish
  by_cases both : p ∣ i ∧ p ∣ m
  · have hclean := prepared both.1 both.2
    rw [fac] at hclean
    obtain ⟨weak,sharp,improve⟩ := local_exceptional_residue_order p P G a irr degree axis hclean _ e vanish
    exact ⟨weak,fun h => sharp ((h.resolve_left (not_not.mpr both.1)).resolve_left (not_not.mpr both.2)),improve⟩
  · have off : coeff (planeIndex i m) (expand p hp z) = 0 := by
      by_cases di : p ∣ i
      · exact coeff_expand_of_not_dvd p hp z (i := 1) (fun dm => both ⟨di,dm⟩)
      · exact coeff_expand_of_not_dvd p hp z (i := 0) di
    rw [off,zero_pow hp,sub_zero] at vanish
    have sharp := local_unchanged_bound P G a e irr degree axis nz vanish
    refine ⟨by omega,fun _ => sharp,fun _ deg big => ?_⟩
    exact lt_of_le_of_lt sharp (Nat.div_lt_self (by omega) deg)

/-- The full degree counts all conjugate roots of a closed point. For a
positive order the derivative saves one degree in the translated row. -/
theorem localized_degree_product_lt (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (i m : ℕ)
    (nz : coeff (planeIndex i m) g ≠ 0)
    (prepared : p ∣ i → p ∣ m → ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) g)
    (P : Polynomial k) (irr : Irreducible P) (degree : 0<P.natDegree) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    ∀ (z : MvPowerSeries (Fin 2) R) (n : ℕ), 0<n →
      coeff (planeIndex i m) (map (algebraMap (Polynomial k) R) g-z^p) ∈ IsLocalRing.maximalIdeal R^n →
      P.natDegree*(n-1)<(coeff (planeIndex i m) g).natDegree := by
  intro I R z n pos vanish
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  let H := coeff (planeIndex i m) g
  have hp := (Fact.out : p.Prime).ne_zero
  rw [map_sub,coeff_map,← MvPowerSeries.map_frobenius_expand p hp,coeff_map,frobenius_def] at vanish
  by_cases both : p ∣ i ∧ p ∣ m
  · exact local_order_degree_product_lt p P H irr degree (prepared both.1 both.2) _ n vanish
  · have off : coeff (planeIndex i m) (expand p hp z)=0 := by
      by_cases di : p ∣ i
      · exact coeff_expand_of_not_dvd p hp z (i := 1) (fun dm => both ⟨di,dm⟩)
      · exact coeff_expand_of_not_dvd p hp z (i := 0) di
    rw [off,zero_pow hp,sub_zero] at vanish
    have le := local_unchanged_bound P H 0 n irr degree (Or.inl rfl) nz (by simpa only [pow_zero,one_mul] using vanish)
    have prod := (Nat.le_div_iff_mul_le degree).mp le
    rw [Nat.mul_comm] at prod
    exact (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt pos (by decide)) degree).trans_le prod

/-- An entire exceptional polynomial, with no monomial factor removed,
bounds the order even at rational points. -/
theorem localized_full_degree (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (i m : ℕ)
    (nz : coeff (planeIndex i m) g ≠ 0)
    (prepared : p ∣ i → p ∣ m → ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) g)
    (P : Polynomial k) (irr : Irreducible P) (degree : 0<P.natDegree) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    ∀ (z : MvPowerSeries (Fin 2) R) (n : ℕ),
      coeff (planeIndex i m) (map (algebraMap (Polynomial k) R) g-z^p) ∈ IsLocalRing.maximalIdeal R^n →
        n ≤ (coeff (planeIndex i m) g).natDegree := by
  intro I R z n high
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  let H := coeff (planeIndex i m) g
  by_cases both : p ∣ i ∧ p ∣ m
  · rw [map_sub,coeff_map,← MvPowerSeries.map_frobenius_expand p (Fact.out : p.Prime).ne_zero,coeff_map,frobenius_def] at high
    exact local_order_le_full_degree p P H irr degree (prepared both.1 both.2) _ n high
  · have fac : coeff (planeIndex i m) g=Polynomial.X^0*H := by simp [H]
    have sharp := (localized_slice_order_bound p g i m 0 H fac nz prepared P irr degree (Or.inl rfl) z n high).2.1
    have nondiv : ¬ p ∣ i ∨ ¬ p ∣ m := not_and_or.mp both
    exact (sharp (nondiv.imp_right Or.inl)).trans (Nat.div_le_self _ _)

/-- A translated chart coefficient at UⁱVᵐ cannot have arbitrarily high
order at a closed exceptional point. The loss of one is possible only when
both chart exponents are p-divisible and the resulting order is not. -/
theorem translated_point_chart_order (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (f : MvPowerSeries (Fin 3) k) (clean : ∀ d, coeff (p • d) f = 0)
    (g : MvPowerSeries (Fin 2) (Polynomial k)) (pull : subst exceptionalVariables f = X 1^p*g)
    (i m a : ℕ) (G : Polynomial k) (fac : coeff (planeIndex i m) g = Polynomial.X^a*G) (nz : G ≠ 0)
    (P : Polynomial k) (irr : Irreducible P) (degree : 0 < P.natDegree) (axis : a=0 ∨ ¬ P ∣ Polynomial.X) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    ∀ (z : MvPowerSeries (Fin 2) R) (e : ℕ),
      coeff (planeIndex i m) (map (algebraMap (Polynomial k) R) g-z^p) ∈ IsLocalRing.maximalIdeal R^e →
      e ≤ 1+G.natDegree/P.natDegree ∧ ((¬ p ∣ i ∨ ¬ p ∣ m ∨ p ∣ e) → e ≤ G.natDegree/P.natDegree) ∧
      (a=0 → 1 < P.natDegree → 1 < G.natDegree → e < G.natDegree) := by
  have hn : coeff (planeIndex i m) g ≠ 0 := fac ▸ mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) nz
  exact localized_slice_order_bound p g i m a G fac nz
    (fun di dm => exceptional_slice_not_pth_power p f clean g pull i m di dm hn) P irr degree axis

/-- Starting with the original series, construct the point chart and bound
its translated coefficients in terms of their original total degree and
the two original boundary exponents. -/
theorem exists_point_chart_order_bound (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (f : MvPowerSeries (Fin 3) k) (clean : ∀ d, coeff (p • d) f = 0) (ord : (p : ℕ∞) ≤ f.order) :
    ∃ g : MvPowerSeries (Fin 2) (Polynomial k), subst exceptionalVariables f = X 1^p*g ∧
      ∀ i m a b : ℕ, coeff (planeIndex i m) g ≠ 0 →
      (∀ j t, i+j+t=p+m → coeff (spaceIndex i j t) f ≠ 0 → a ≤ t ∧ b ≤ j) →
      ∀ (P : Polynomial k) (irr : Irreducible P), 0 < P.natDegree → (a=0 ∨ ¬ P ∣ Polynomial.X) →
      let I := Ideal.span {P}
      letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
      let R := Localization.AtPrime I
      ∀ (z : MvPowerSeries (Fin 2) R) (e : ℕ),
        coeff (planeIndex i m) (map (algebraMap (Polynomial k) R) g-z^p) ∈ IsLocalRing.maximalIdeal R^e →
        e ≤ 1+(p+m-i-b-a)/P.natDegree ∧
          ((¬ p ∣ i ∨ ¬ p ∣ m ∨ p ∣ e) → e ≤ (p+m-i-b-a)/P.natDegree) := by
  obtain ⟨g,pull⟩ := exists_exceptional_line_transform p f ord
  refine ⟨g,pull,fun i m a b hn bounds P irr degree axis => ?_⟩
  obtain ⟨G,fac,limit⟩ := factor_exceptional_slice p f g pull i m a b bounds
  have nz : G ≠ 0 := fun zero => hn (by simp [fac,zero])
  intro I R z e vanish
  obtain ⟨weak,sharp,_⟩ := translated_point_chart_order p f clean g pull i m a G fac nz P irr degree axis z e vanish
  exact ⟨weak.trans (Nat.add_le_add_left (Nat.div_le_div_right limit) 1),
    fun h => (sharp h).trans (Nat.div_le_div_right limit)⟩

end Resolution.ArtinSchreier
