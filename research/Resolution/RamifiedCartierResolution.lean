import research.Resolution.CoprimeRamifiedBlowup
import research.Resolution.ProductHypersurfaceRegularity
import research.Resolution.RegularAffineBlowupCharts

/-! Resolution along a regular ramification divisor for a pure cover
whose exponent is coprime to the cover degree. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry CategoryTheory PureCover
universe u

/-- Setting the ordinate to zero in the cover Zⁿ=c recovers the base
divisor defined by c, with its full scheme structure. -/
theorem pure_zero_fiber {R : Type u} [CommRing R] (n : ℕ) (hn : 0 < n) (c : R) :
    let F := pureForm n (-c)
    Nonempty ((AdjoinRoot F ⧸ Ideal.span {AdjoinRoot.root F}) ≃+* (R ⧸ Ideal.span {c})) := by
  let F := pureForm n (-c)
  let A := AdjoinRoot F
  let i := AdjoinRoot.of F
  let w := AdjoinRoot.root F
  let J := Ideal.span {w}
  let I := Ideal.span {c}
  let h := Ideal.Quotient.mk J
  let j := Ideal.Quotient.mk I
  have cz : j c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have wz : h w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨ev,base,root⟩ := pure_lift n (-c) j 0 (by rw [zero_pow hn.ne',map_neg,cz,neg_zero,zero_add])
  let f := Ideal.Quotient.lift J ev (Ideal.span_singleton_le_iff_mem _ |>.mpr (show w ∈ RingHom.ker ev from root))
  have pass : h (i c) = 0 := by
    have eq : w^n=i c := pure_root_pow n c
    rw [← eq,map_pow,wz,zero_pow hn.ne']
  let g := Ideal.Quotient.lift I (h.comp i) (Ideal.span_singleton_le_iff_mem _ |>.mpr (show c ∈ RingHom.ker (h.comp i) from pass))
  have gf : g.comp f = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    change g.comp ev = h
    apply pure_ext
    · rw [RingHom.comp_assoc,base]; rfl
    · change g (ev w) = h w
      rw [root,map_zero,wz]
  have fg : f.comp g = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    exact base
  exact ⟨RingEquiv.ofRingHom f g fg gf⟩

/-- The corrected cover Wⁿ=a u is regular at every point over a=0
whenever a cuts out a regular effective Cartier divisor. This allows
arbitrary residue fields and arbitrary ramification characteristic. -/
theorem regular_ramified_divisor {R : Type u} [CommRing R] [Nontrivial R] [IsNoetherianRing R]
    (n : ℕ) (hn : 1 < n) (a : R) (u : Rˣ) (reg : a ∈ nonZeroDivisors R) [IsRegularRing (R ⧸ Ideal.span {a})]
    (P : Ideal (AdjoinRoot (pureForm n (-(a*(u:R)))))) [P.IsPrime]
    (above : AdjoinRoot.of _ a ∈ P) : IsRegularLocalRing (Localization.AtPrime P) := by
  let F := pureForm n (-(a*(u:R)))
  let A := AdjoinRoot F
  let i := AdjoinRoot.of F
  let w := AdjoinRoot.root F
  have rel : w^n=i a*i (u:R) := (pure_root_pow n _).trans (map_mul i _ _)
  have wp : w ∈ P := (inferInstance : P.IsPrime).mem_of_pow_mem n (rel ▸ P.mul_mem_right _ above)
  have regular : w ∈ nonZeroDivisors A := by
    have powreg : w^n ∈ nonZeroDivisors A := rel ▸ mul_mem (pure_regular n hn a _ reg) ((u.isUnit.map i).mem_nonZeroDivisors)
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [ht,pow_succ] at powreg
    exact (mul_mem_nonZeroDivisors.mp powreg).2
  obtain ⟨e⟩ := pure_zero_fiber n (by omega) (a*(u:R))
  have me := Ideal.span_singleton_mul_right_unit u.isUnit a
  have : IsRegularRing (R ⧸ Ideal.span {a*(u:R)}) := me ▸ (inferInstance : IsRegularRing (R ⧸ Ideal.span {a}))
  have : IsRegularRing (A ⧸ Ideal.span {w}) := IsRegularRing.of_ringEquiv e.symm
  have : Module.Finite R A := (ArtinSchreier.monic_coverPolynomial n hn 0 _).1.finite_adjoinRoot
  have : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  exact ProductHypersurface.regular_at_cartier_divisor w regular P wp

/-- A single blowup solves the original HasResolution conclusion if its
Bézout model is regular. It is enough to supply integrality of that
model, since the original cover injects into it. -/
theorem hasResolution_ramified_cover {R : Type u} [CommRing R] [Nontrivial R] [IsNoetherianRing R]
    (k : Type u) [Field k] [PerfectField k] (n r i s : ℕ) (hn : 1 < n) (bez : r*i=n*s+1) (a : R) (u : Rˣ)
    (reg : a ∈ nonZeroDivisors R) [IsDomain (AdjoinRoot (pureForm n (-(a*(u:R)^i))))]
    [IsRegularRing (AdjoinRoot (pureForm n (-(a*(u:R)^i))))]
    (π : Spec (.of (AdjoinRoot (pureForm n (-(a^r*(u:R)))))) ⟶ Spec (.of k)) [LocallyOfFiniteType π] :
    Scheme.HasResolution π := by
  let F := pureForm n (-(a^r*(u:R)))
  let G := pureForm n (-(a*(u:R)^i))
  let A := AdjoinRoot F
  let B := AdjoinRoot G
  let x := (AdjoinRoot.of F a)^s
  let I := Ideal.span {AdjoinRoot.root F^i,x}
  obtain ⟨ι,E,_,_,_,inj,_⟩ := coprime_ramified_blowup n r i s hn bez a u reg
  have : IsDomain A := inj.isDomain ι
  have : Module.Finite R A := (ArtinSchreier.monic_coverPolynomial n hn 0 _).1.finite_adjoinRoot
  have : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  have : IsRegular (affineBlowUp I) := by
    constructor
    intro y
    let t : PrimeSpectrum B := E.inv y
    have : t.asIdeal.IsPrime := t.isPrime
    exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime t.asIdeal)
      ((Spec.stalkIso (.of B) t).commRingCatIsoToRingEquiv.symm.trans
        (asIso (E.inv.stalkMap y)).commRingCatIsoToRingEquiv)
  have xm : x ∈ I := Ideal.subset_span (by simp)
  have nz : x ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (pow_mem (pure_regular n hn a _ reg) s)
  exact hasResolution_of_regular_affine_blowup k π I (fun z => nz (Ideal.mem_bot.mp (z ▸ xm)))

end Resolution.Inseparable
