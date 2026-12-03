import research.Resolution.HilbertDoublePoint

/-! The commutativity relation between the two generators of a stable
reduction bounds the length of the second infinitesimal neighborhood. -/

noncomputable section
namespace Resolution.Lipman
open IsLocalRing
variable {R : Type*} [CommRing R]

private def mulToCube (I : Ideal R) (a : I) : I.Cotangent →ₗ[R] R ⧸ I^3 :=
  ((I^2).mapQ (I^3) (LinearMap.mulLeft R (a : R)) (by
    intro x hx
    change a.val * x ∈ I^3
    rw [show (3 : ℕ) = 1+2 from rfl, pow_add,pow_one]
    exact Ideal.mul_mem_mul a.property hx)).comp I.cotangentToQuotientSquare

private theorem mulToCube_apply (I : Ideal R) (a z : I) :
    mulToCube I a (I.toCotangent z) = Ideal.Quotient.mk (I^3) (a.val*z.val) := rfl

/-- In embedding dimension three, stability under a two-generator reduction
forces a quadratic relation in the tangent cone. -/
theorem cube_jet_length_lt_ten [IsLocalRing R] [IsNoetherianRing R]
    (edim : (maximalIdeal R).spanFinrank = 3) (a b : maximalIdeal R)
    (stable : (maximalIdeal R)^2 = Ideal.span {a.val,b.val} * maximalIdeal R) :
    Module.length R (R ⧸ (maximalIdeal R)^3) < 10 := by
  let m := maximalIdeal R
  let V := m.Cotangent
  let D := (mulToCube m a).coprod (mulToCube m b)
  let π := (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := m) (by decide : 2 ≤ 3))).toLinearMap
  have sur : Function.Surjective π := by
    intro t
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨Ideal.Quotient.mk _ t,rfl⟩
  have exactD : LinearMap.ker π = LinearMap.range D := by
    ext z
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
    constructor
    · intro hz
      have h : z ∈ m^2 := Ideal.Quotient.eq_zero_iff_mem.mp hz
      rw [stable,Ideal.span_insert,Ideal.sup_mul] at h
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp h
      obtain ⟨u,hmu,rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
      obtain ⟨v,hmv,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
      exact ⟨(m.toCotangent ⟨u,hmu⟩,m.toCotangent ⟨v,hmv⟩),by
        change Ideal.Quotient.mk (m^3) (a.val*u) + Ideal.Quotient.mk (m^3) (b.val*v) = _
        rw [← map_add,eq]⟩
    · rintro ⟨⟨u,v⟩,eq⟩
      obtain ⟨u,rfl⟩ := m.toCotangent_surjective u
      obtain ⟨v,rfl⟩ := m.toCotangent_surjective v
      rw [← eq]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [pow_two]
      exact (m*m).add_mem (Ideal.mul_mem_mul a.property u.property) (Ideal.mul_mem_mul b.property v.property)
  have lenV : Module.length R V = 3 := by
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at edim
    exact ((Module.length_eq_of_surjective (M := CotangentSpace R) (R := ResidueField R)
      (S := R) residue_surjective).trans (Module.length_eq_finrank _ _)).trans (by exact_mod_cast edim)
  have Dlen : Module.length R (V × V) = 6 := by rw [Module.length_prod,lenV]; decide
  have notinj : ¬ Function.Injective D := by
    intro inj
    have rel : D (m.toCotangent b,-m.toCotangent a) = D 0 := by
      rw [map_zero]
      change mulToCube m a (m.toCotangent b) + mulToCube m b (-m.toCotangent a) = 0
      rw [map_neg,mulToCube_apply,mulToCube_apply,mul_comm,add_neg_cancel]
    have pair := inj rel
    have a2 : a.val ∈ m^2 := (m.toCotangent_eq_zero a).mp (by simpa using congrArg Prod.snd pair)
    have b2 : b.val ∈ m^2 := (m.toCotangent_eq_zero b).mp (congrArg Prod.fst pair)
    have vanish (x : V × V) : D x = 0 := by
      obtain ⟨u,v⟩ := x
      obtain ⟨u,rfl⟩ := m.toCotangent_surjective u
      obtain ⟨v,rfl⟩ := m.toCotangent_surjective v
      change Ideal.Quotient.mk (m^3) (a.val*u.val) + Ideal.Quotient.mk (m^3) (b.val*v.val) = 0
      rw [← map_add,Ideal.Quotient.eq_zero_iff_mem,pow_succ]
      exact (m^2 * m).add_mem (Ideal.mul_mem_mul a2 u.property) (Ideal.mul_mem_mul b2 v.property)
    have : Subsingleton (V × V) := ⟨fun x y => inj ((vanish x).trans (vanish y).symm)⟩
    exact (by decide : (0 : ℕ∞) ≠ 6) (Module.length_eq_zero.symm.trans Dlen)
  let g := D.rangeRestrict
  have nonzero : LinearMap.ker g ≠ ⊥ := by simpa [g,LinearMap.ker_rangeRestrict,LinearMap.ker_eq_bot] using notinj
  have : Nontrivial (LinearMap.ker g) := Submodule.nontrivial_iff_ne_bot.mpr nonzero
  have pos := Module.length_pos (R := R) (M := LinearMap.ker g)
  have e := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g (Submodule.subtype_injective _)
    (fun ⟨z,x,h⟩ => ⟨x,Subtype.ext h⟩) (LinearMap.exact_subtype_ker_map g)
  have ex : Function.Exact (LinearMap.range D).subtype π := by
    rw [LinearMap.exact_iff,Submodule.range_subtype,exactD]
  have target := Module.length_eq_add_of_exact (LinearMap.range D).subtype π
    (Submodule.subtype_injective _) sur ex
  have four := square_jet_length R
  rw [edim] at four
  change Module.length R (R ⧸ m^3) = Module.length R (LinearMap.range D) + Module.length R (R ⧸ m^2) at target
  rw [four] at target
  rw [Dlen] at e
  have arith (i j : ℕ∞) (eq : 6 = i + j) (h : 0 < i) : j + 4 < 10 := by
    obtain ⟨fi,fj⟩ := ENat.add_lt_top.mp (eq ▸ (by decide : (6 : ℕ∞) < ⊤))
    obtain ⟨i,rfl⟩ := ENat.ne_top_iff_exists.mp fi.ne
    obtain ⟨j,rfl⟩ := ENat.ne_top_iff_exists.mp fj.ne
    have e' : 6 = i + j := by exact_mod_cast eq
    have p' : 0 < i := by exact_mod_cast h
    exact_mod_cast (show j + 4 < 10 by omega)
  rw [target]
  exact arith _ _ e pos

end Resolution.Lipman
