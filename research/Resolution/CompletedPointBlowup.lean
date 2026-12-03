import research.Resolution.AffineBlowupFlatBaseChange
import research.Resolution.PrimeFiberCompletion
import research.Resolution.CompletedArcKernel
import research.Resolution.NoetherianCompletion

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

private theorem completed_chart_tensor_equiv (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (a : A) :
    let I := maximalIdeal A
    let B := AdicCompletion I A
    let D : Type u := affineBlowUpAlgebra I a
    let S : Type u := affineBlowUpAlgebra (I.map (algebraMap A B)) (algebraMap A B a)
    ∃ e : (D ⊗[A] B) ≃+* S, ∀ x : D, e (algebraMap D _ x) = affineBlowUpAlgebra.baseChangeHom B a I x := by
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
  exact ⟨e,coeff⟩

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
  obtain ⟨e,coeff⟩ := completed_chart_tensor_equiv A a
  exact transport_closed_fiber A _ _ q closedFiber e _ coeff

private theorem completion_congr {R T : Type u} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    (e : R ≃+* T) :
    ∃ E : AdicCompletion (maximalIdeal R) R ≃+* AdicCompletion (maximalIdeal T) T,
      ∀ x : R, E (AdicCompletion.of _ R x) = AdicCompletion.of _ T (e x) := by
  have maps := map_maximalIdeal_of_surjective e.toRingHom e.surjective
  exact completion_equiv_of_quotients _ _ e.toRingHom
    (fun n => Ideal.quotientEquiv _ _ e (by rw [Ideal.map_pow]; exact congrArg (· ^ n) maps.symm)) (fun _ _ => rfl)

private theorem transport_prime_fiber (A D S : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing D] [Algebra A D] [CommRing S] (q : Ideal D) [q.IsPrime]
    (closedFiber : (maximalIdeal A).map (algebraMap A D) ≤ q)
    (e : (D ⊗[A] AdicCompletion (maximalIdeal A) A) ≃+* S) (d : D →+* S)
    (coeff : ∀ x : D, e (algebraMap D _ x) = d x) :
    ∃ (p : Ideal S) (hp : p.IsPrime), letI := hp
      p.comap d = q ∧
      ∃ E : AdicCompletion (R := Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) ≃+*
          AdicCompletion (R := Localization.AtPrime p) (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p),
        ∀ x : D, E (AdicCompletion.of _ _ (algebraMap D (Localization.AtPrime q) x)) =
          AdicCompletion.of _ _ (algebraMap S (Localization.AtPrime p) (d x)) := by
  let T := D ⊗[A] AdicCompletion (maximalIdeal A) A
  let j := algebraMap D T
  let Q := q.map j
  obtain ⟨hQ,contraction,E,hE⟩ := completed_prime_stalk_over_closed_fiber A D q closedFiber
  change Q.IsPrime at hQ
  let p : Ideal S := Q.comap e.symm.toRingHom
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have eqQ : Q = p.comap e.toRingHom := by
    ext x
    change x ∈ Q ↔ e.symm (e x) ∈ Q
    rw [e.symm_apply_apply]
  let l := Localization.localRingEquiv Q p e eqQ
  obtain ⟨H,hH⟩ := completion_congr (R := Localization.AtPrime Q) (T := Localization.AtPrime p) l
  refine ⟨p,hp,?_,E.trans H,fun x => ?_⟩
  · have eq : e.toRingHom.comp j = d := RingHom.ext coeff
    rw [← eq,← Ideal.comap_comap,← eqQ]
    exact contraction
  · change H (E _) = _
    rw [hE,hH]
    exact congrArg (AdicCompletion.of _ _) ((Localization.localRingHom_to_map Q p e eqQ (j x)).trans
      (congrArg (algebraMap S (Localization.AtPrime p)) (coeff x)))

/-- A point of any residue transcendence degree on the exceptional fiber lifts to
a point on the blowup of the completed base with the same completed local ring. -/
theorem completed_point_blowup_chart_prime (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (a : A) (q : Ideal (affineBlowUpAlgebra (maximalIdeal A) a)) [q.IsPrime]
    (closedFiber : (maximalIdeal A).map (algebraMap A (affineBlowUpAlgebra (maximalIdeal A) a)) ≤ q) :
    let B := AdicCompletion (maximalIdeal A) A
    let D : Type u := affineBlowUpAlgebra (maximalIdeal A) a
    let S : Type u := affineBlowUpAlgebra ((maximalIdeal A).map (algebraMap A B)) (algebraMap A B a)
    let d := affineBlowUpAlgebra.baseChangeHom B a (maximalIdeal A)
    ∃ (p : Ideal S) (hp : p.IsPrime), letI := hp
      p.comap d.toRingHom = q ∧
      ∃ E : AdicCompletion (R := Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) ≃+*
          AdicCompletion (R := Localization.AtPrime p) (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p),
        ∀ x : D, E (AdicCompletion.of _ _ (algebraMap D (Localization.AtPrime q) x)) =
          AdicCompletion.of _ _ (algebraMap S (Localization.AtPrime p) (d x)) := by
  obtain ⟨e,coeff⟩ := completed_chart_tensor_equiv A a
  exact transport_prime_fiber A _ _ q closedFiber e _ coeff

private theorem extended_ideal_of_approximation {D T : Type*} [CommRing D] [CommRing T] (j : D →+* T)
    (q : Ideal D) (Q : Ideal T) (contract : Q.comap j = q) (approx : ∀ y, ∃ x, y-j x ∈ q.map j) :
    q.map j = Q := by
  have lower : q.map j ≤ Q := Ideal.map_le_iff_le_comap.mpr contract.ge
  apply le_antisymm lower
  intro y hy
  obtain ⟨x,hx⟩ := approx y
  have diff : y-j x ∈ Q := lower hx
  have jx : j x ∈ Q := (Q.sub_mem_iff_right hy).mp diff
  have xq : x ∈ q := contract ▸ (show x ∈ Q.comap j from jx)
  exact ((q.map j).sub_mem_iff_left (Ideal.mem_map_of_mem j xq)).mp hx

private theorem descend_completed_chart_prime (A D S : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing D] [Algebra A D] [CommRing S] (e : (D ⊗[A] AdicCompletion (maximalIdeal A) A) ≃+* S)
    (d : D →+* S) (coef : ∀ x : D, e (algebraMap D _ x) = d x) (P : Ideal S) [P.IsPrime]
    (above : (maximalIdeal A).map (algebraMap A D) ≤ P.comap d) :
    let L := Localization.AtPrime (P.comap d)
    let M := Localization.AtPrime P
    Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* AdicCompletion (R := M) (maximalIdeal M) M) := by
  let T := D ⊗[A] AdicCompletion (maximalIdeal A) A
  let j := algebraMap D T
  let q := P.comap d
  let Q := P.comap e.toRingHom
  have cmp : Q.comap j = q := by
    ext x
    exact (congrArg (· ∈ P) (coef x)).to_iff
  obtain ⟨_,approx⟩ := closed_fiber_powers A D q above
  have extended := extended_ideal_of_approximation j q Q cmp (fun y => by simpa only [pow_one] using approx 1 y)
  obtain ⟨prime,_,E,_⟩ := completed_prime_stalk_over_closed_fiber A D q above
  let t := Localization.localRingEquiv (q.map j) P e extended
  obtain ⟨H,_⟩ := completion_congr (R := Localization.AtPrime (q.map j)) (T := Localization.AtPrime P) t
  exact ⟨E.trans H⟩

/-- Conversely, every prime over the closed point on a chart of the completed
blowup has the same completed local ring as its contraction on the algebraic
chart. This includes nonclosed points of the exceptional fiber. -/
theorem descend_completed_point_blowup_chart (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (a : A) :
    let m := maximalIdeal A
    let B := AdicCompletion m A
    let D : Type u := affineBlowUpAlgebra m a
    let S : Type u := affineBlowUpAlgebra (m.map (algebraMap A B)) (algebraMap A B a)
    let d := affineBlowUpAlgebra.baseChangeHom B a m
    ∀ (P : Ideal S) [P.IsPrime], m.map (algebraMap A D) ≤ P.comap d.toRingHom →
      let L := Localization.AtPrime (P.comap d.toRingHom)
      let M := Localization.AtPrime P
      Nonempty (AdicCompletion (R := L) (maximalIdeal L) L ≃+* AdicCompletion (R := M) (maximalIdeal M) M) := by
  intro m B D S d P hP above
  obtain ⟨e,coef⟩ := completed_chart_tensor_equiv A a
  exact descend_completed_chart_prime A D S e d.toRingHom coef P above

/-- The structural map on completions of an algebraic point-blowup step is
itself a completed blowup chart of the completed base. The denominator is the
image of the original exceptional parameter. -/
theorem isCompletedBlowupChart_of_point_blowup {A L : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing L] [IsLocalRing L] [IsNoetherianRing L]
    (j : A →+* L) [IsLocalHom j] (a : A)
    (q : Ideal (affineBlowUpAlgebra (maximalIdeal A) a)) [q.IsMaximal]
    (closedFiber : (maximalIdeal A).map (algebraMap A (affineBlowUpAlgebra (maximalIdeal A) a)) ≤ q)
    (e : Localization.AtPrime q ≃+* L)
    (chart : (e.toRingHom.comp (algebraMap _ (Localization.AtPrime q))).comp
      (algebraMap A (affineBlowUpAlgebra (maximalIdeal A) a)) = j) :
    IsCompletedBlowupChart (adicCompletionRingHom _ _ j (map_maximalIdeal_le j))
      (maximalIdeal (AdicCompletion (maximalIdeal A) A)) (algebraMap A _ a) := by
  let m := maximalIdeal A
  let B := AdicCompletion m A
  let ι := algebraMap A B
  let D : Type u := affineBlowUpAlgebra m a
  let C := AdicCompletion (maximalIdeal L) L
  let ιL := algebraMap L C
  let φ := adicCompletionRingHom m (maximalIdeal L) j (map_maximalIdeal_le j)
  let S : Type u := affineBlowUpAlgebra (m.map ι) (ι a)
  let d := affineBlowUpAlgebra.baseChangeHom B a m
  obtain ⟨p,hp,_,E,hE⟩ := completed_point_blowup_chart A a q closedFiber
  change Ideal S at p
  let : p.IsPrime := hp.isPrime
  let L' := Localization.AtPrime p
  let j' := (algebraMap S L').comp (algebraMap B S)
  let ι' := AdicCompletion.of (R := L') (maximalIdeal L') L'
  let : IsNoetherianRing B := isNoetherianRing_adicCompletion m
  let : IsNoetherianRing S := isNoetherianRing_affineBlowUpAlgebra (m.map ι) (ι a)
  obtain ⟨K,hK⟩ := completion_congr (R := Localization.AtPrime q) (T := L) e
  let out := E.symm.trans K
  change IsCompletedBlowupChart φ (maximalIdeal B) (ι a)
  rw [AdicCompletion.maximalIdeal_eq_map]
  refine ⟨L',inferInstance,inferInstance,inferInstance,j',out,
    ⟨p,inferInstance,RingEquiv.refl _,rfl⟩,?_⟩
  have restriction : φ.comp ι = ιL.comp j := RingHom.ext fun x =>
    adicCompletionRingHom_algebraMap m _ j (map_maximalIdeal_le j) x
  apply ringHom_ext_from_completion A (maximalIdeal C)
  · rw [restriction]
    apply RingHom.ext
    intro x
    have base : d (algebraMap A D x) = algebraMap B S (ι x) :=
      (d.commutes x).trans (IsScalarTower.algebraMap_apply A B S x)
    change K (E.symm (ι' (algebraMap S L' (algebraMap B S (ι x))))) = ιL (j x)
    rw [← base,← hE (algebraMap A D x),E.symm_apply_apply,hK,← chart]
    rfl
  · rw [restriction,← Ideal.map_map]
    exact (Ideal.map_mono (f := ιL) (map_maximalIdeal_le j)).trans_eq AdicCompletion.maximalIdeal_eq_map.symm

private theorem chart_point_isClosed {A L : Type u} [CommRing A] [IsLocalRing A]
    [CommRing L] [IsLocalRing L] (j : A →+* L) [IsLocalHom j]
    (res : Function.Surjective (ResidueField.map j)) (a : A)
    (q : Ideal (affineBlowUpAlgebra (maximalIdeal A) a)) [q.IsPrime] (e : Localization.AtPrime q ≃+* L)
    (chart : (e.toRingHom.comp (algebraMap (affineBlowUpAlgebra (maximalIdeal A) a) (Localization.AtPrime q))).comp
      (algebraMap A (affineBlowUpAlgebra (maximalIdeal A) a)) = j) :
    q.IsMaximal ∧ (maximalIdeal A).map (algebraMap A (affineBlowUpAlgebra (maximalIdeal A) a)) ≤ q := by
  let D : Type u := affineBlowUpAlgebra (maximalIdeal A) a
  let β := e.toRingHom.comp (algebraMap D (Localization.AtPrime q))
  let r := (residue L).comp β
  have values (x : A) : r (algebraMap A D x) = residue L (j x) :=
    congrArg (residue L) (RingHom.congr_fun chart x)
  have onto : Function.Surjective r := by
    intro x
    obtain ⟨z,hz⟩ := res x
    obtain ⟨b,rfl⟩ := residue_surjective (R := A) z
    exact ⟨algebraMap A D b,(values b).trans ((ResidueField.map_residue j b).symm.trans hz)⟩
  let : IsLocalHom e.toRingHom := ⟨fun x hx => (MulEquiv.isUnit_map e).mp hx⟩
  have ker : RingHom.ker r = q := by
    rw [show r = (residue L).comp β from rfl,← RingHom.comap_ker,ker_residue,
      show β = e.toRingHom.comp (algebraMap D (Localization.AtPrime q)) from rfl,
      ← Ideal.comap_comap,maximalIdeal_comap]
    exact IsLocalization.AtPrime.under_maximalIdeal _ _
  refine ⟨ker ▸ RingHom.ker_isMaximal_of_surjective r onto, Ideal.map_le_iff_le_comap.mpr ?_⟩
  intro x hx
  change algebraMap A D x ∈ q
  rw [← ker,RingHom.mem_ker,values,residue_eq_zero_iff]
  exact map_nonunit j x hx

/-- Completion preserves any local point-blowup chart whose closed point
has the same residue field as the base. -/
theorem IsLocalizedBlowupChart.complete_of_residue_surjective {A L : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing L] [IsLocalRing L] [IsNoetherianRing L]
    {j : A →+* L} [IsLocalHom j] {a : A} (h : IsLocalizedBlowupChart j (maximalIdeal A) a)
    (res : Function.Surjective (ResidueField.map j)) :
    IsCompletedBlowupChart (adicCompletionRingHom _ _ j (map_maximalIdeal_le j))
      (maximalIdeal (AdicCompletion (maximalIdeal A) A)) (algebraMap A _ a) := by
  obtain ⟨q,hq,e,chart⟩ := h
  obtain ⟨hqmax,closedFiber⟩ := chart_point_isClosed j res a q e chart
  exact isCompletedBlowupChart_of_point_blowup j a q closedFiber e chart

end Resolution.Lipman
