import research.Resolution.WeightedPureCover
import research.Resolution.TranslatedPureCover

/-! A polynomial equimultiplicity certificate defines one ordinary blowup
of the original pure cover whose charts are the weighted divided equations. -/

noncomputable section
namespace Resolution.Inseparable
open AlgebraicGeometry PureCover
universe u

/-- With a unit ordinate denominator and a center of coefficient order at
least pq, the single blowup (dZ+b,J^q) is covered by the qth powers of
the base generators. On every chart with regular generator its ring is
the explicitly divided pure cover of the ordinary base blowup chart. -/
theorem translated_weighted_pure_blowup {R : Type u} [CommRing R] [Nontrivial R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (s : Set R) (q : ℕ) (hq : 0 < q)
    (d : Rˣ) (b f : R) (high : (d:R)^p*f-b^p ∈ (Ideal.span s)^(q*p)) :
    let F := pureForm p f
    let i := AdjoinRoot.of F
    let z := i (d:R)*AdjoinRoot.root F+i b
    let I := ((Ideal.span s)^q).map i ⊔ Ideal.span {z}
    let member (a : s) : (i (a:R))^q ∈ I := le_sup_left (b := Ideal.span {z}) (by
      rw [← map_pow]; exact Ideal.mem_map_of_mem i (Ideal.pow_mem_pow (Ideal.subset_span a.2) _))
    (∀ x : affineBlowUp I, ∃ a : s, x ∈ (affineBlowUp.chart I ⟨(i (a:R))^q,member a⟩).opensRange) ∧
      ∀ (a : s), (a:R) ∈ nonZeroDivisors R →
        let D := affineBlowUpAlgebra (Ideal.span s) (a:R)
        let h := algebraMap R D
        ∃ g : D, h ((d:R)^p*f-b^p) = (h a)^(q*p)*g ∧
          ∃ E : affineBlowUpAlgebra I ((i (a:R))^q) ≃+* AdjoinRoot (pureForm p g),
            let γ := E.toRingHom.comp (algebraMap (AdjoinRoot F) _)
            γ.comp i = (AdjoinRoot.of (pureForm p g)).comp h ∧
            γ z = AdjoinRoot.of (pureForm p g) ((h a)^q)*AdjoinRoot.root (pureForm p g) := by
  intro F i z I member
  let f' := (d:R)^p*f-b^p
  let G := pureForm p f'
  let j := AdjoinRoot.of G
  let w := AdjoinRoot.root G
  let J := Ideal.span s
  let L := (J^q).map j ⊔ Ideal.span {w}
  obtain ⟨e,ec,ew⟩ := pure_cover_ordinate_equiv p d b f
  have coef (r : R) : e (j r) = i r := RingHom.congr_fun ec r
  have ez : e w = z := ew
  constructor
  · let t := i '' s
    have span : (Ideal.span t)^q = (J^q).map i := by rw [Ideal.map_pow,Ideal.map_span]
    have hz : z^p = -i f' := by
      have rel := congrArg e (root_relation p f')
      change e (w^p+j f') = e 0 at rel
      rw [map_add,map_pow,ez,coef,map_zero] at rel
      exact eq_neg_of_add_eq_zero_left rel
    have zh : z^p ∈ (Ideal.span t)^(q*p) := by
      have cert := Ideal.mem_map_of_mem i high
      rw [Ideal.map_pow,Ideal.map_span] at cert
      rw [hz]
      exact ((Ideal.span t)^(q*p)).neg_mem cert
    have transfer (K : Ideal (AdjoinRoot F)) (eq : (Ideal.span t)^q ⊔ Ideal.span {z} = K)
        (x : affineBlowUp K) : ∃ a : s, ∃ ha : (i (a:R))^q ∈ K,
          x ∈ (affineBlowUp.chart K ⟨(i (a:R))^q,ha⟩).opensRange := by
      subst K
      obtain ⟨⟨_,a,mem,rfl⟩,yes⟩ := weighted_pure_charts_cover t z q p hq (Fact.out : p.Prime).pos zh x
      exact ⟨⟨a,mem⟩,_,yes⟩
    intro x
    obtain ⟨a,_,yes⟩ := transfer I (by rw [span]) x
    exact ⟨a,yes⟩
  intro a reg
  let x := (j (a:R))^q
  let y := (i (a:R))^q
  have hx : x ∈ L := le_sup_left (b := Ideal.span {w}) (by
    change (j (a:R))^q ∈ (J^q).map j
    rw [← map_pow]; exact Ideal.mem_map_of_mem j (Ideal.pow_mem_pow (Ideal.subset_span a.2) _))
  have ideals : L.map e.toRingHom = I := by
    change ((J^q).map j ⊔ Ideal.span {w}).map _ = _
    rw [Ideal.map_sup,Ideal.map_map,ec,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun z' => (J^q).map i ⊔ Ideal.span {z'}) ez
  obtain ⟨k,compat⟩ := affineBlowUpAlgebra.exists_equiv_over (b := y) e hx ideals
    (show e x = y by rw [show x = _ from rfl,map_pow,coef])
  obtain ⟨g,div,E,base,ord⟩ := weighted_pure_cover_chart J (a:R) (Ideal.subset_span a.2) reg p
    (Fact.out : p.Prime).one_lt q hq f' high
  let A := AdjoinRoot F
  let B := AdjoinRoot G
  let H := k.symm.trans E
  have rev (r : B) : k.symm (algebraMap A _ (e r)) = algebraMap B _ r :=
    k.injective (by rw [k.apply_symm_apply,compat])
  refine ⟨g,div,H,?_,?_⟩
  · apply RingHom.ext
    intro c
    change E (k.symm (algebraMap A _ (i c))) = _
    rw [← coef,rev]
    exact RingHom.congr_fun base c
  · change E (k.symm (algebraMap A _ z)) = _
    rw [← ez,rev]
    exact ord

end Resolution.Inseparable
