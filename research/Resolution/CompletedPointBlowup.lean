import research.Resolution.AffineBlowupFlatBaseChange
import research.Resolution.CompletionOverClosedFiber

/-! A closed point on a point-blowup chart and its lift to the blowup of
the completed base have the same completed local ring. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option maxHeartbeats 550000
universe u

private theorem transport_closed_fiber (A D S : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing D] [Algebra A D] [CommRing S] (q : Ideal D) [q.IsMaximal]
    (closedFiber : (maximalIdeal A).map (algebraMap A D) ≤ q)
    (e : (D ⊗[A] AdicCompletion (maximalIdeal A) A) ≃+* S) (d : D →+* S)
    (coeff : ∀ x : D, e (algebraMap D _ x) = d x) :
    ∃ (p : Ideal S) (hp : p.IsMaximal), letI := hp.isPrime
      p.comap d = q ∧
      ∃ E : AdicCompletion (R := Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) ≃+*
          AdicCompletion (R := Localization.AtPrime p) (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p),
        ∀ x : D, E (AdicCompletion.of _ _ (algebraMap D (Localization.AtPrime q) x)) =
          AdicCompletion.of _ _ (algebraMap S (Localization.AtPrime p) (d x)) := by
  let B := AdicCompletion (maximalIdeal A) A
  let T := D ⊗[A] B
  let j := algebraMap D T
  let Q : Ideal T := q.map j
  obtain ⟨hQ,_⟩ := completed_stalk_over_closed_fiber A D q closedFiber
  obtain ⟨E,hE⟩ := completion_over_closed_fiber A D q closedFiber
  let p : Ideal S := Q.map e.toRingHom
  have hp : p.IsMaximal := (Ideal.isMaximal_map_iff_of_bijective e.toRingHom e.bijective).mpr hQ
  let : p.IsPrime := hp.isPrime
  have eqQ : Q = p.comap e.toRingHom := (Ideal.comap_map_of_bijective e.toRingHom e.bijective).symm
  obtain ⟨H,hH⟩ := completion_equiv_of_quotients Q p e.toRingHom (fun n =>
    Ideal.quotientEquiv _ _ e (Ideal.map_pow e.toRingHom Q n).symm) (fun _ _ => rfl)
  obtain ⟨L,hL⟩ := completion_equiv_at_maximal q
  obtain ⟨M,hM⟩ := completion_equiv_at_maximal p
  have ff : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨p,hp,?_,L.symm.trans (E.trans (H.trans M)),fun x => ?_⟩
  · have eq : e.toRingHom.comp j = d := RingHom.ext coeff
    rw [← eq,← Ideal.comap_comap,← eqQ]
    exact q.comap_map_eq_self_of_faithfullyFlat
  · change M (H (E (L.symm _))) = _
    rw [← hL,L.symm_apply_apply,hE,hH,hM]
    exact congrArg (fun z : S => AdicCompletion.of _ (Localization.AtPrime p)
      (algebraMap S (Localization.AtPrime p) z)) (coeff x)

/-- Completion of the local ring after blowing up at the closed point agrees
with the completed local ring of the corresponding chart over the completed
base. Every element of the algebraic chart has its canonical image. -/
theorem completed_point_blowup_chart (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (a : A) (q : Ideal (affineBlowUpAlgebra (maximalIdeal A) a)) [q.IsMaximal]
    (closedFiber : (maximalIdeal A).map (algebraMap A (affineBlowUpAlgebra (maximalIdeal A) a)) ≤ q) :
    let B := AdicCompletion (maximalIdeal A) A
    let D : Type u := affineBlowUpAlgebra (maximalIdeal A) a
    let S : Type u := affineBlowUpAlgebra ((maximalIdeal A).map (algebraMap A B)) (algebraMap A B a)
    let d := affineBlowUpAlgebra.baseChangeHom B a (maximalIdeal A)
    ∃ (p : Ideal S) (hp : p.IsMaximal), letI := hp.isPrime
      p.comap d.toRingHom = q ∧
      ∃ E : AdicCompletion (R := Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) ≃+*
          AdicCompletion (R := Localization.AtPrime p) (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p),
        ∀ x : D, E (AdicCompletion.of _ _ (algebraMap D (Localization.AtPrime q) x)) =
          AdicCompletion.of _ _ (algebraMap S (Localization.AtPrime p) (d x)) := by
  let I := maximalIdeal A
  let B := AdicCompletion I A
  let D : Type u := affineBlowUpAlgebra I a
  let S : Type u := affineBlowUpAlgebra (I.map (algebraMap A B)) (algebraMap A B a)
  let T := D ⊗[A] B
  let j := algebraMap D T
  let d := affineBlowUpAlgebra.baseChangeHom B a I
  let swap := Algebra.TensorProduct.comm A D B
  let t := AlgEquiv.ofBijective (affineBlowUpAlgebra.tensorHom B a I)
    (affineBlowUpAlgebra.tensorHom_bijective_of_flat B a I)
  let e := swap.toRingEquiv.trans t.toRingEquiv
  have coeff (x : D) : e (j x) = d x := by
    change affineBlowUpAlgebra.tensorHom B a I ((1 : B) ⊗ₜ[A] x) = _
    rw [affineBlowUpAlgebra.tensorHom_tmul,map_one,one_mul]
  exact transport_closed_fiber A D S q closedFiber e d.toRingHom coeff

end Resolution.Lipman
