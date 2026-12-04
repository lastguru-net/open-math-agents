import research.Resolution.ExceptionalRootDivision

/-! Over the principal open where d is a unit, the translated ordinate
U = d Z + b identifies the original pure cover with U^p + d^p F - b^p. -/

noncomputable section
namespace Resolution.Inseparable
open PureCover
universe u

theorem pure_cover_ordinate_equiv {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (d : Rˣ) (b f : R) :
    let F := pureForm p f
    let G := pureForm p ((d:R)^p*f-b^p)
    ∃ E : AdjoinRoot G ≃+* AdjoinRoot F, E.toRingHom.comp (AdjoinRoot.of G) = AdjoinRoot.of F ∧
      E (AdjoinRoot.root G) = AdjoinRoot.of F d*AdjoinRoot.root F + AdjoinRoot.of F b := by
  let F := pureForm p f
  let g := (d:R)^p*f-b^p
  let G := pureForm p g
  let i := AdjoinRoot.of F
  let j := AdjoinRoot.of G
  let z := AdjoinRoot.root F
  let w := AdjoinRoot.root G
  let v := (↑(d⁻¹) : R)
  have vd : v*(d:R) = 1 := by simp [v]
  have dv := (mul_comm (d:R) v).trans vd
  have charS (S : Type u) [CommRing S] (ι : R →+* S) [Nontrivial S] : CharP S p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by rw [← map_natCast ι,CharP.cast_eq_zero,map_zero])
  have push (S : Type u) [CommRing S] (ι : R →+* S) (y : S) (eq : y^p+ι f = 0) :
      (ι d*y+ι b)^p+ι g = 0 := by
    rcases subsingleton_or_nontrivial S with trivial | non
    · exact Subsingleton.elim _ _
    have := charS S ι
    rw [add_pow_char,mul_pow,show g = _ from rfl,map_sub,map_mul,map_pow,map_pow]
    linear_combination (ι (d:R))^p * eq
  have pull (S : Type u) [CommRing S] (ι : R →+* S) (y : S) (eq : y^p+ι g = 0) :
      (ι v*(y-ι b))^p+ι f = 0 := by
    rcases subsingleton_or_nontrivial S with trivial | non
    · exact Subsingleton.elim _ _
    have := charS S ι
    rw [mul_pow,sub_pow_char]
    have eq' : y^p + ((ι (d:R))^p*ι f-(ι b)^p) = 0 := by simpa only [g,map_sub,map_mul,map_pow] using eq
    have inv : (ι v)^p*(ι (d:R))^p = 1 := by rw [← mul_pow,← map_mul,vd,map_one,one_pow]
    linear_combination (ι v)^p*eq' - ι f*(inv)
  obtain ⟨α,αc,αw⟩ := pure_lift p g i _ (push _ i z (root_relation p f))
  obtain ⟨β,βc,βz⟩ := pure_lift p f j _ (pull _ j w (root_relation p g))
  have left : β.comp α = RingHom.id _ := by
    apply pure_ext
    · rw [RingHom.comp_assoc,αc,βc]; rfl
    · change β (α w) = w
      have coef x := RingHom.congr_fun βc x
      change ∀ x : R, β (i x) = j x at coef
      rw [αw,map_add,map_mul,coef,coef,βz,← mul_assoc,← map_mul,dv,map_one,one_mul,sub_add_cancel]
  have right : α.comp β = RingHom.id _ := by
    apply pure_ext
    · rw [RingHom.comp_assoc,βc,αc]; rfl
    · change α (β z) = z
      have coef x := RingHom.congr_fun αc x
      change ∀ x : R, α (j x) = i x at coef
      rw [βz,map_mul,map_sub,coef,coef,αw,add_sub_cancel_right,← mul_assoc,← map_mul,vd,map_one,one_mul]
  exact ⟨RingEquiv.ofRingHom α β right left,αc,αw⟩

end Resolution.Inseparable
