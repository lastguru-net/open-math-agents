import research.Resolution.WeakTransform

/-! Regularity and dimension at the remaining closed points after a surface
point blowup (Stacks 0AHH). -/
noncomputable section

namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace ReesAlgebra

universe u

variable {B S : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
  [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]

/-- At a maximal ideal on a principal divisor whose coordinate ring is a
principal ideal domain of dimension one, a lift of a uniformizer and the
equation of the divisor generate the maximal ideal. The two prime
inclusions through the divisor give the matching lower dimension bound. -/
theorem regular_localization_on_principal_curve (f : B →+* S) (sur : Function.Surjective f)
    (nf : ¬ IsField S) {t : B} (nt : t ≠ 0) (ker : RingHom.ker f = Ideal.span {t})
    (Q : Ideal B) [Q.IsMaximal] (ht : t ∈ Q) :
    IsRegularLocalRing (Localization.AtPrime Q) ∧ ringKrullDim (Localization.AtPrime Q) = 2 := by
  let K := RingHom.ker f
  have : K.IsPrime := RingHom.ker_isPrime f
  have kq : RingHom.ker f ≤ Q := ker ▸ (Ideal.span_singleton_le_iff_mem Q).mpr ht
  have := Ideal.IsMaximal.map_of_surjective_of_ker_le sur kq
  have ne : Q.map f ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField inferInstance nf
  have kt : K < Q := lt_of_le_not_ge kq (fun h => ne ((Ideal.map_eq_bot_iff_le_ker f).mpr h))
  have memt : t ∈ RingHom.ker f := ker ▸ Ideal.mem_span_singleton_self t
  have pos : (⊥ : Ideal B) < K := bot_lt_iff_ne_bot.mpr (fun z => nt ((Submodule.mem_bot B).mp (z ▸ memt)))
  have h1 : (1 : ℕ∞) ≤ K.height := by simpa using Ideal.height_add_one_le_of_lt_of_isPrime pos
  have h2 : (2 : ℕ∞) ≤ Q.height := (add_le_add h1 (le_refl 1)).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime kt)
  obtain ⟨s,hs⟩ := (show (Q.map f).IsPrincipal from inferInstance).principal
  obtain ⟨b,hb⟩ := sur s
  let P := Ideal.span {t,b}
  have pk : RingHom.ker f ≤ P := ker ▸ (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.subset_span (Set.mem_insert _ _))
  have eq : P.map f = Q.map f := by
    change (Ideal.span {t,b}).map f = _
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,show f t = 0 from memt,
      hb,Ideal.span_insert_zero,hs]
  have pq : P = Q := by
    have e := congrArg (Ideal.comap f) eq
    simpa only [Ideal.comap_map_of_surjective' _ sur,sup_eq_left.mpr pk,sup_eq_left.mpr kq] using e
  have rank : Q.spanFinrank ≤ 2 := by
    rw [← pq]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_singleton b).insert t)).trans
      ((Set.ncard_insert_le t {b}).trans_eq (by simp))
  have height : Q.height = 2 := le_antisymm ((Ideal.height_le_spanFinrank Q (Ideal.IsMaximal.ne_top inferInstance)).trans
    (by exact_mod_cast rank)) h2
  let L := Localization.AtPrime Q
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing Q.primeCompl L inferInstance
  have dim : ringKrullDim L = 2 := by rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q L,height]; rfl
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le L ?_,dim⟩
  have localRank : (maximalIdeal L).spanFinrank ≤ 2 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q L]
    exact (Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian Q)).trans rank
  rw [dim]
  exact_mod_cast localRank

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

/-- The stalk on a parameter chart at a closed point of its exceptional
line is regular of dimension two over every residue field. -/
theorem regular_surface_chart_localization (dim : ringKrullDim A = 2) (a b : maximalIdeal A)
    (gen : maximalIdeal A = Ideal.span {a.val,b.val}) (Q : Ideal (Chart (maximalIdeal A) a)) [Q.IsMaximal]
    (ht : coefficientToChart _ a a.val ∈ Q) :
    IsRegularLocalRing (Localization.AtPrime Q) ∧ ringKrullDim (Localization.AtPrime Q) = 2 := by
  have := Singularity.Algebra.isDomain_of_isRegularLocalRing A
  have nz := parameter_ne_zero dim a b gen
  have := isDomain_parameter_chart a nz
  have := surface_chart_noetherian a b gen
  obtain ⟨f,sur,ker,-⟩ := regular_surface_chart_residue dim a b gen
  have notzero := (map_ne_zero_iff _ (chart_coefficient_injective a nz)).mpr nz
  exact regular_localization_on_principal_curve f sur (Polynomial.not_isField _) notzero ker Q ht

/-- Every closed point of the blowup of a regular local surface is again a
regular point of dimension two. In particular all closed residual points
are eligible for the next step of surface principalization. -/
theorem point_blowup_regular_at_closed (dim : ringKrullDim A = 2)
    (x : affineBlowup (maximalIdeal A)) (closed : IsClosed ({x} : Set (affineBlowup (maximalIdeal A)))) :
    let R := (affineBlowup (maximalIdeal A)).presheaf.stalk x
    IsRegularLocalRing R ∧ ringKrullDim R = 2 := by
  let m := maximalIdeal A
  let p := affineBlowupMap m
  have : IsProper p := affineBlowupMap_isProper m (IsNoetherian.noetherian _)
  have hc : IsClosed ({p x} : Set (Spec (.of A))) := by simpa using p.isClosedMap {x} closed
  have base : (p x).asIdeal = m := IsLocalRing.eq_maximalIdeal ((p x).isClosed_singleton_iff_isMaximal.mp hc)
  have onChart (a b : m) (gen : m = Ideal.span {a.val,b.val}) (q : Spec (.of (Chart m a)))
      (hx : affineBlowupChartι m a q = x) :
      IsRegularLocalRing ((affineBlowup m).presheaf.stalk x) ∧ ringKrullDim ((affineBlowup m).presheaf.stalk x) = 2 := by
    let j := affineBlowupChartι m a
    have inverseImage : j ⁻¹' ({x} : Set (affineBlowup m)) = {q} := by
      ext z
      exact ⟨fun h => j.isOpenEmbedding.injective ((show j z = x from h).trans hx.symm),
        fun h => (show z = q from h) ▸ hx⟩
    have cq : IsClosed ({q} : Set (Spec (.of (Chart m a)))) := inverseImage ▸ closed.preimage j.continuous
    have : q.asIdeal.IsMaximal := q.isClosed_singleton_iff_isMaximal.mp cq
    have image : PrimeSpectrum.comap (coefficientToChart m a) q = p x :=
      (congrArg (fun (h : Spec (.of (Chart m a)) ⟶ Spec (.of A)) => h q) (affineBlowupChartι_map m a)).symm.trans
        (congrArg p hx)
    have ht : coefficientToChart m a a.val ∈ q.asIdeal :=
      show a.val ∈ (PrimeSpectrum.comap (coefficientToChart m a) q).asIdeal from by
        rw [image,base]
        exact a.property
    obtain ⟨reg,d⟩ := regular_surface_chart_localization dim a b gen q.asIdeal ht
    let e := ((asIso (j.stalkMap q)) ≪≫ Spec.stalkIso (.of (Chart m a)) q).commRingCatIsoToRingEquiv
    have result : IsRegularLocalRing ((affineBlowup m).presheaf.stalk (j q)) ∧
        ringKrullDim ((affineBlowup m).presheaf.stalk (j q)) = 2 :=
      ⟨IsRegularLocalRing.of_ringEquiv e.symm,(ringKrullDim_eq_of_ringEquiv e).trans d⟩
    exact hx ▸ result
  obtain ⟨a,b,gen,-⟩ := regular_surface_maximalIdeal_generators dim
  have opens (v : m) : (affineBlowupChartι m v).opensRange = Proj.basicOpen (homogeneousPart m) (degreeOne m v) :=
    Proj.opensRange_awayι _ _ (degreeOne_mem m v) Nat.zero_lt_one
  have cover : (affineBlowupChartι m a).opensRange ⊔ (affineBlowupChartι m b).opensRange = ⊤ :=
    (congrArg₂ (· ⊔ ·) (opens a) (opens b)).trans (two_generator_blowup_cover a b gen)
  have mem : x ∈ (affineBlowupChartι m a).opensRange ⊔ (affineBlowupChartι m b).opensRange := cover ▸ trivial
  obtain ⟨q,hq⟩ | ⟨q,hq⟩ := mem
  · exact onChart a b gen q hq
  · exact onChart b a (by rw [Set.pair_comm]; exact gen) q hq

end Resolution.Lipman
