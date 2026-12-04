import research.Resolution.ConeCoordinates
import research.Resolution.MonicCoverBlowup

/-! The exceptional fiber of the point blowup of a hypersurface is
given, on each affine chart, by the corresponding chart of its
projectivized tangent cone, in arbitrary dimension and characteristic. -/

noncomputable section
namespace Resolution.Cone
open AlgebraicGeometry MvPolynomial affineBlowUpAlgebra
variable {k σ : Type*} [Field k] [DecidableEq σ]

abbrev Hypersurface (F : MvPolynomial σ k) := MvPolynomial σ k ⧸ Ideal.span {F}
abbrev projection (F : MvPolynomial σ k) := Ideal.Quotient.mk (Ideal.span {F})
abbrev vertexIdeal (F : MvPolynomial σ k) := (coordinateIdeal k Set.univ).map (projection F)
abbrev pointChart (F : MvPolynomial σ k) (j : σ) := affineBlowUpAlgebra (vertexIdeal F) (projection F (X j))

private def factor {A B : Type*} [CommRing A] [CommRing B] (p : A) (f : A →+* B) (h : f p = 0) :
    (A ⧸ Ideal.span {p}) →+* B :=
  Ideal.Quotient.lift _ f ((Ideal.span_singleton_le_iff_mem (RingHom.ker f)).mpr h)

set_option backward.isDefEq.respectTransparency false in
/-- Setting the exceptional variable to zero in a hypersurface chart
evaluates its equation at zero and leaves just the ratio coordinates. -/
theorem section_quotient_equiv (j : σ) (G : MvPolynomial σ k) :
    Nonempty ((Hypersurface G ⧸ Ideal.span {projection G (X j)}) ≃+* Hypersurface (sectionAt j 0 G)) := by
  let H := sectionAt j 0 G
  let q := projection G
  let a := q (X j)
  let π := Ideal.Quotient.mk (Ideal.span {a})
  let γ := π.comp q
  let β := (projection H).comp (sectionAt j 0).toRingHom
  have kill : β G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let δ := factor G β kill
  have zero : δ a = 0 := by
    change projection H (sectionAt j 0 (X j)) = 0
    simp [sectionAt]
  let forward := factor a δ zero
  have az : γ (X j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let incl := (rename (R := k) (Subtype.val : Ratios j → σ)).toRingHom
  have recover : (γ.comp incl).comp (sectionAt j 0).toRingHom = γ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [incl,sectionAt]
    · intro i
      by_cases hi : i = j
      · subst i
        simp [sectionAt,az]
      · simp [sectionAt,hi,incl]
  have hz : (γ.comp incl) H = 0 := by
    change ((γ.comp incl).comp (sectionAt j 0).toRingHom) G = 0
    rw [recover]
    change π (q G) = 0
    rw [show q G = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),map_zero]
  let target := Hypersurface G ⧸ Ideal.span {a}
  let restricted : MvPolynomial (Ratios j) k →+* target := γ.comp incl
  have hz' : H ∈ RingHom.ker restricted := hz
  let back : Hypersurface H →+* target := Ideal.Quotient.lift _ restricted
    ((Ideal.span_singleton_le_iff_mem (RingHom.ker restricted)).mpr hz')
  refine ⟨RingEquiv.ofRingHom forward back ?_ ?_⟩
  · apply RingHom.ext
    intro z
    obtain ⟨h,rfl⟩ := Ideal.Quotient.mk_surjective z
    change projection H (sectionAt j 0 (rename Subtype.val h)) = projection H h
    rw [sectionAt_rename]
  · apply RingHom.ext
    intro z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨h,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact RingHom.congr_fun recover h

/-- The actual affine chart of the exceptional divisor has the ring
defined by the dehomogenized initial form. -/
theorem exceptional_chart (j : σ) (F H : MvPolynomial σ k) (m : ℕ)
    (hom : H.IsHomogeneous m) (nz : H ≠ 0)
    (tail : F-H ∈ coordinateIdeal k Set.univ ^ (m+1)) :
    Nonempty ((pointChart F j ⧸ Ideal.span {algebraMap (Hypersurface F) (pointChart F j) (projection F (X j))})
      ≃+* Hypersurface (sectionAt j 1 H)) := by
  obtain ⟨V,hV⟩ := MonicCover.chart_dvd (Set.univ : Set σ) j (m+1) tail
  let G := rename Subtype.val (sectionAt j 1 H) + X j*V
  have pull : chartSubst k Set.univ j F = (X j)^m*G := by
    have h := hV
    rw [map_sub,homogeneous_pullback j H hom] at h
    rw [← sub_add_cancel (chartSubst k Set.univ j F) ((X j)^m*rename Subtype.val (sectionAt j 1 H)),
      h,pow_succ]
    dsimp [G]
    ring
  have ev : sectionAt j 0 G = sectionAt j 1 H := by
    rw [show G = _ + _ from rfl,map_add,sectionAt_rename,map_mul]
    simp [sectionAt]
  have prim : ¬ X j ∣ G := by
    rintro ⟨w,eq⟩
    have h := congrArg (sectionAt j 0) eq
    rw [ev,map_mul] at h
    apply sectionAt_one_ne_zero j H hom nz
    rw [show sectionAt j (0 : k) (X j) = 0 by simp [sectionAt],zero_mul] at h
    exact h
  obtain ⟨e,he⟩ := Lipman.coordinate_hypersurface_chart Set.univ j (Set.mem_univ _) F G m pull prim
  let a := algebraMap (Hypersurface F) (pointChart F j) (projection F (X j))
  have ea : e a = projection G (X j) := (he _).trans (congrArg (projection G) (chartSubst_X_self k Set.univ j))
  have ideal : Ideal.span {projection G (X j)} = (Ideal.span {a}).map e.toRingHom := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun r => Ideal.span {r}) ea.symm
  obtain ⟨b⟩ := section_quotient_equiv j G
  rw [ev] at b
  exact ⟨(Ideal.quotientEquiv _ _ e ideal).trans b⟩

end Resolution.Cone
