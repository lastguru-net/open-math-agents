import research.Resolution.CompletedMixedFace
import research.Resolution.UnitWidthExceptionalFace
import research.Resolution.FirstFaceContainment

/-! In a mixed equation, the whole supporting face is unaffected by the
linear translation term if the linear coefficient lies strictly above it. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Finsupp IsLocalRing
variable {k : Type*} [Field k]

/-- A unit-index supporting slice forces gamma one for every translation
shrinking the mixed polyhedron. Other constant slices on the same
supporting line may have smaller or larger first exponents. -/
theorem strict_mixed_unit_face_gamma_one (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : MvPowerSeries (Fin 2) (Polynomial k)) (i m a : ℕ) (G : Polynomial k)
    (fac : coeff (planeIndex i m) F=Polynomial.X^a*G) (nz : G ≠ 0)
    (width : G.natDegree ≤ 1) (row : m+2=2*(a+G.natDegree))
    (clean : p ∣ i → p ∣ m → ¬ ∃ U : Polynomial k, U^p=coeff (planeIndex i m) F)
    (w : Fin 2 → ℕ) (pw : 0 < w 1) (D E s : ℝ) (unitRow : (p:ℝ)*D-i=1)
    (fixed : ((m:ℝ)-p*E)/((p:ℝ)*D-i)=s) (slope : s*w 1=w 0)
    (balance : (weight w (planeIndex i m):ℝ)/p=(w 0:ℝ)*D+w 1*E)
    (linear : ∀ b, coeff b M ≠ 0 → (p-1)*weight w (planeIndex i m) < p*weight w b)
    (constant : ∀ b, coeff b F ≠ 0 → weight w (planeIndex i m) ≤ weight w b)
    (P : Polynomial k) (irr : Irreducible P) (deg : 0 < P.natDegree) (off : ¬ P ∣ Polynomial.X) :
    let I := Ideal.span {P}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let R := Localization.AtPrime I
    let S := AdicCompletion (maximalIdeal R) R
    let φ := fun f : MvPowerSeries (Fin 2) (Polynomial k) => map (algebraMap R S) (map (algebraMap (Polynomial k) R) f)
    let T := fun z : MvPowerSeries (Fin 2) S => φ F-z^p+φ M*z
    let K := fun z => localEquationPolyhedron p (φ M) (T z)
    let polygon := fun z => projectedRegion (K z) D E 0
    ∀ z, K z ⊆ K 0 →
      IsLeast (Prod.fst '' polygon z) s ∧
      let Y := faceOrdinates (polygon z) s
      Y.Nonempty ∧ 0 ≤ sInf Y ∧ sInf Y ≤ 1 ∧ max 1 ⌈sInf Y⌉₊=1 := by
  intro I R S φ T K polygon z incl
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
  let : IsNoetherianRing S := Resolution.Lipman.isNoetherianRing_adicCompletion (maximalIdeal R)
  let : IsRegularLocalRing S := (Resolution.Lipman.FormalPointChart.regular_completion_iff R).mpr inferInstance
  let : IsDomain S := Singularity.Algebra.isDomain_of_isRegularLocalRing S
  let χ : k →+* S := (algebraMap R S).comp ((algebraMap (Polynomial k) R).comp Polynomial.C)
  let : CharP S p := charP_of_injective_ringHom χ.injective p
  let b := planeIndex i m
  let H := weight w b
  have hp := (Fact.out : p.Prime).one_lt
  have pp := (Fact.out : p.Prime).pos
  have front : 0 < (p:ℝ)*D-i := by rw [unitRow]; norm_num
  have source (f : MvPowerSeries (Fin 2) (Polynomial k)) (b) (active : coeff b (φ f) ≠ 0) :
      coeff b f ≠ 0 := fun zero => active (by simp [φ,coeff_map,zero])
  have lin (b) (active : coeff b (φ M) ≠ 0) := linear b (source M b active)
  have old (b) (active : coeff b (φ F) ≠ 0) := constant b (source F b active)
  have zero : T 0=φ F := by simp [T,zero_pow pp.ne']
  have smaller : K z ⊆ localEquationPolyhedron p (φ M) (φ F) := by simpa only [K,zero] using incl
  have new := coefficient_weight_of_polyhedron_subset p hp w H (φ M) (φ F) (T z) (fun b h => (lin b h).le) old smaller
  have same : coeff b (T z)=coeff b (φ F-z^p) := by
    apply (translation_above_support p w H (φ M) (φ F) z lin
      (fun c lt => by by_contra nz; exact lt.not_ge (old c nz))
      (fun c lt => by by_contra nz; exact lt.not_ge (new c nz))).2 b le_rfl
  have small := completed_unit_width_face p F i m a G fac nz width row clean P irr deg off z
  have small' : coeff b (T z) ∉ maximalIdeal S^2 := by rw [same]; exact small
  have cn : coeff b (T z) ≠ 0 := fun eq => small' (eq ▸ Ideal.zero_mem _)
  obtain ⟨n,on⟩ := finite_local_coefficient_order cn
  have cap : n ≤ 1 := by by_contra! gt; exact small' (Ideal.pow_le_pow_right (by omega : 2 ≤ n) on.1)
  have point := local_order_projected_point p pp D E (T z) i m n front cn on
  rw [fixed,unitRow,div_one] at point
  obtain ⟨x,hx,xf,xl,xr⟩ := point
  have hit : (s,(n:ℝ)) ∈ polygon z := ⟨x,subset_convexHull ℝ _ (Or.inr hx),xf,xl,xr⟩
  have left : s ∈ lowerBounds (Prod.fst '' polygon z) := by
    rintro _ ⟨u,⟨v,hv,small,h₁,_⟩,rfl⟩
    have bound := local_equation_weight_bound p hp w H (φ M) (φ F) (fun a ha => (lin a ha).le) old v (smaller hv)
    rw [show (H:ℝ)/p=_ from balance] at bound
    apply le_trans _ h₁
    apply (le_div_iff₀ (sub_pos.mpr small)).mpr
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<w 1 by exact_mod_cast pw)
    calc s*(D-v 0)*w 1 = (w 0:ℝ)*(D-v 0) := by rw [mul_right_comm,slope]
         _ ≤ (v 1-E)*w 1 := by linarith only [bound]
  let Y := faceOrdinates (polygon z) s
  have nn : 0 ∈ lowerBounds Y := by
    rintro y ⟨v,hv,small,_,h₂⟩
    exact (div_nonneg (by simpa using local_equation_third_nonneg _ _ _ v hv) (sub_pos.mpr small).le).trans h₂
  have ne : Y.Nonempty := ⟨n,hit⟩
  have upper := (csInf_le ⟨0,nn⟩ (show (n:ℝ) ∈ Y from hit)).trans (Nat.cast_le_one.mpr cap)
  exact ⟨⟨⟨_,hit,rfl⟩,left⟩,ne,le_csInf ne nn,upper,max_eq_left (Nat.ceil_le.mpr (by simpa using upper))⟩

end Resolution.ArtinSchreier
