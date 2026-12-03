import research.Resolution.CompletionOfQuotient
import research.Resolution.CompletionQuotients
import research.Resolution.PersistentBlowupChart

/-! Extension of arc kernels through the completion of a local blowup chart.
An arc onto a complete local ring already exhausts the quotient of the
completion by the extended kernel. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry IsLocalRing
universe u v w

section Kernel
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {D : Type v} [CommRing D] [IsLocalRing D] [IsAdicComplete (maximalIdeal D) D]

/-- If the restriction of an arc to the original local ring is surjective, its
kernel in the completion is the extension of its original kernel. -/
theorem complete_arc_kernel (d : AdicCompletion (maximalIdeal A) A →+* D)
    (onto : Function.Surjective (d.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)))) :
    RingHom.ker d =
      (RingHom.ker (d.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)))).map
        (algebraMap A (AdicCompletion (maximalIdeal A) A)) := by
  let I := maximalIdeal A
  let B := AdicCompletion I A
  let ι := algebraMap A B
  let f := d.comp ι
  let J := RingHom.ker f
  let π := Ideal.Quotient.mk J
  let Q := Ideal.Quotient.mk (J.map ι)
  let e : (A ⧸ J) ≃+* D := RingHom.quotientKerEquivOfSurjective onto
  have comp : e.toRingHom.comp π = f := RingHom.ext fun _ => rfl
  have image : (I.map π).map e.toRingHom = maximalIdeal D := by
    rw [Ideal.map_map,comp]
    exact map_maximalIdeal_of_surjective f onto
  obtain ⟨E,hE⟩ := completion_equiv_of_quotients (I.map π) (maximalIdeal D) e.toRingHom
    (fun n => Ideal.quotientEquiv _ _ e (by rw [Ideal.map_pow]; exact congrArg (· ^ n) image.symm)) (fun _ _ => rfl)
  let T := (adicCompletionQuotientRingEquiv I J).trans E
  have values (a : A) : T (Q (ι a)) = AdicCompletion.of _ D (f a) := by
    change E (adicCompletionQuotientRingEquiv I J (Q (ι a))) = _
    rw [adicCompletionQuotientRingEquiv_algebraMap]
    exact hE (π a)
  have covers (y : B) : ∃ a : A, Q y = Q (ι a) := by
    obtain ⟨z,hz⟩ := (AdicCompletion.ofAlgEquiv (maximalIdeal D)).surjective (T (Q y))
    obtain ⟨a,ha⟩ := onto z
    refine ⟨a,T.injective ?_⟩
    rw [values,show f a = z from ha]
    exact hz.symm
  have le : J.map ι ≤ RingHom.ker d := Ideal.map_le_iff_le_comap.mpr (fun _ h => h)
  refine le_antisymm (fun y hy => ?_) le
  obtain ⟨a,ha⟩ := covers y
  have diff : y - ι a ∈ J.map ι := Ideal.Quotient.eq.mp ha
  have eq : d y = f a := sub_eq_zero.mp (by simpa [f] using (RingHom.mem_ker.mp (le diff)))
  have orig : a ∈ J := RingHom.mem_ker.mpr (eq.symm.trans (RingHom.mem_ker.mp hy))
  exact (J.map ι).sub_mem_iff_left (Ideal.mem_map_of_mem ι orig) |>.mp diff

end Kernel
section Chart
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B]

/-- A step obtained by completing the stalk of a blowup chart at its maximal
ideal, with the original structure map on coefficients. -/
def IsCompletedBlowupChart (φ : A →+* B) (I : Ideal A) (t : A) : Prop :=
  ∃ (L : Type u) (_ : CommRing L) (_ : IsLocalRing L) (_ : IsNoetherianRing L)
    (j : A →+* L) (e : AdicCompletion (maximalIdeal L) L ≃+* B),
      IsLocalizedBlowupChart j I t ∧
        (e.toRingHom.comp (algebraMap L (AdicCompletion (maximalIdeal L) L))).comp j = φ

theorem IsCompletedBlowupChart.exceptional {φ : A →+* B} {I : Ideal A} {t : A}
    (chart : IsCompletedBlowupChart φ I t) (ht : t ∈ I) : I.map φ = Ideal.span {φ t} := by
  obtain ⟨L,_,_,_,j,e,localChart,rfl⟩ := chart
  rw [← Ideal.map_map,localChart.exceptional ht,Ideal.map_span,Set.image_singleton]
  rfl

theorem IsCompletedBlowupChart.arc_kernel [IsLocalRing A] {φ : A →+* B} {t : A}
    (chart : IsCompletedBlowupChart φ (maximalIdeal A) t)
    {D : Type w} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [IsAdicComplete (maximalIdeal D) D]
    (f : A →+* D) (onto : Function.Surjective f) (uniformizer : Irreducible (f t))
    (d : B →+* D) (compat : d.comp φ = f) :
    (RingHom.ker f).map φ = Ideal.span {φ t} * RingHom.ker d := by
  obtain ⟨L,_,_,_,j,e,localChart,rfl⟩ := chart
  let ι := algebraMap L (AdicCompletion (maximalIdeal L) L)
  let ψ := e.toRingHom.comp ι
  let g := d.comp ψ
  have cmp : g.comp j = f := compat
  have sur : Function.Surjective g := by
    intro x
    obtain ⟨a,ha⟩ := onto x
    exact ⟨j a,by simpa only [← RingHom.comp_apply,cmp] using ha⟩
  have ker : (RingHom.ker g).map ψ = RingHom.ker d := by
    rw [show ψ = e.toRingHom.comp ι from rfl,← Ideal.map_map]
    have K := complete_arc_kernel (d.comp e.toRingHom) sur
    change RingHom.ker (d.comp e.toRingHom) = (RingHom.ker g).map ι at K
    rw [← K,← RingHom.comap_ker]
    exact Ideal.map_comap_of_surjective e.toRingHom e.surjective _
  change (RingHom.ker f).map (ψ.comp j) = _
  rw [← Ideal.map_map,localChart.arc_kernel f onto uniformizer g cmp,Ideal.map_mul,ker,
    Ideal.map_span,Set.image_singleton]
  rfl

end Chart
end Resolution.Lipman
