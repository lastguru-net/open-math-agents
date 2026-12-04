import research.Resolution.BorderlineMixedContact
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! The two polynomial contact equations contain only finitely many
two-generated prime equimultiple formal curve ideals on a normal mixed
cover in the borderline case. They are branches of the same algebraic locus. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable

theorem formal_variable_span_isPrime {σ k : Type*} [Field k] (j : σ) :
    (Ideal.span {X j} : Ideal (MvPowerSeries σ k)).IsPrime := by
  classical
  let e := Function.Embedding.subtype (fun i : σ => i≠j)
  let π := (killCompl (R := k) e).toRingHom
  have eq : Ideal.span {(X j : MvPowerSeries σ k)}=RingHom.ker π := by
    apply le_antisymm
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact killCompl_X_eq_zero (e := e) (by simp [e])
    · intro f hf
      rw [Ideal.mem_span_singleton,X_dvd_iff]
      intro d hd
      have image : d ∈ Set.range (Finsupp.embDomain e) := by
        apply (Finsupp.mem_range_embDomain_iff e d).mpr
        intro s hs
        exact ⟨⟨s,fun h => (Finsupp.mem_support_iff.mp hs) (h ▸ hd)⟩,rfl⟩
      obtain ⟨u,rfl⟩ := image
      rw [← coeff_killCompl]
      change coeff u (π f)=0
      rw [show π f=0 from hf,map_zero]
  rw [eq]
  let : IsDomain (MvPowerSeries {i : σ // i≠j} k) := NoZeroDivisors.to_isDomain _
  exact RingHom.ker_isPrime _

private theorem contact_pair_minimal {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (H Q : R) (non : H≠0) (prime : (Ideal.span {H}).IsPrime) (miss : ¬ H∣Q)
    (I : Ideal R) [I.IsPrime] (height : I.height≤2) (hm : H∈I) (qm : Q∈I) :
    I ∈ (Ideal.span {H,Q}).minimalPrimes := by
  have contain : Ideal.span {H,Q} ≤ I := Ideal.span_le.mpr (by
    rintro _ (rfl | h); exact hm
    obtain rfl := Set.mem_singleton_iff.mp h; exact qm)
  refine ⟨⟨inferInstance,contain⟩,fun J hJ sub => ?_⟩
  let : J.IsPrime := hJ.1
  by_contra fail
  have ji := lt_of_le_of_ne sub (fun e => fail e.ge)
  have hj : Ideal.span {H} < J := by
    refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr (hJ.2 (Ideal.subset_span (by simp)))) ?_
    intro back
    exact miss (Ideal.mem_span_singleton.mp (back.ge (hJ.2 (Ideal.subset_span (by simp)))))
  have first : 1 ≤ (Ideal.span {H}).height := by
    rw [Order.one_le_iff_ne_zero,Ne,Ideal.height_eq_zero_iff_eq_bot,Ideal.span_singleton_eq_bot]
    exact non
  have second := Ideal.height_add_one_le_of_lt_of_isPrime hj
  have third := Ideal.height_add_one_le_of_lt_of_isPrime ji
  have three : (3:ℕ∞) ≤ I.height := by
    calc
      (3:ℕ∞) = 1+1+1 := by norm_num
      _ ≤ J.height+1 := add_le_add_left ((add_le_add_left first 1).trans second) 1
      _ ≤ _ := third
  exact (by decide : ¬ (3:ℕ∞) ≤ 2) (three.trans height)

private theorem comap_minimal_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (J : Ideal R) (I : Ideal S) (minimal : I∈(J.map (algebraMap R S)).minimalPrimes) :
    I.under R∈J.minimalPrimes := by
  let : I.IsPrime := minimal.1.1
  refine ⟨⟨inferInstance,Ideal.map_le_iff_le_comap.mp minimal.1.2⟩,fun P hp le => ?_⟩
  let : P.IsPrime := hp.1
  obtain ⟨Q,qi,qp,lying⟩ := I.exists_ideal_le_liesOver_of_le (p := P) (q := I.under R) le
  have incl : J.map (algebraMap R S) ≤ Q := Ideal.map_le_iff_le_comap.mpr (hp.2.trans_eq lying.over)
  have iq := minimal.2 ⟨qp,incl⟩ qi
  exact (Ideal.comap_mono (f := algebraMap R S) iq).trans_eq lying.over.symm

variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "Series" => TernarySeries k
local notation "Poly" => MvPolynomial (Fin 3) k

/-- All two-generated formal prime centers occur among the minimal primes
of one polynomial pair after completion. Their contractions are minimal
primes of the polynomial pair before completion. -/
theorem finite_borderline_curve_centers (M F : Poly) (ord : (M:Series).order=(p-1:ℕ))
    [IsDomain (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))]
    [IsIntegrallyClosed (AdjoinRoot (coverPolynomial p (M:Series) (F:Series)))] :
    ∃ (H Q : Poly), let J := Ideal.span {H,Q}
      let K := J.map (algebraMap Poly Series)
      K.minimalPrimes.Finite ∧ ∀ (I : Ideal Series) [I.IsPrime] (t : Series),
        (∃ x y : Series, I=Ideal.span {x,y}) → (M:Series)∈I^(p-1) → (F:Series)-t^p+(M:Series)*t∈I^p →
        I∈K.minimalPrimes ∧ I.under Poly∈J.minimalPrimes := by
  classical
  obtain ⟨H,Q,i,c0,c1,miss,centers⟩ := borderline_contact_equations p M F ord
  obtain ⟨e,_,h,_⟩ := replace_parameter i (H:Series) c0 c1
  have ideal : (Ideal.span {(X i:Series)}).map e.toRingHom=Ideal.span {(H:Series)} := by
    rw [Ideal.map_span,Set.image_singleton]; exact congrArg (fun y : Series => Ideal.span {y}) h
  let : (Ideal.span {(X i:Series)}).IsPrime := formal_variable_span_isPrime i
  have prime : (Ideal.span {(H:Series)}).IsPrime := ideal ▸ Ideal.map_isPrime_of_equiv e
  have hn : (H:Series)≠0 := by intro z; exact c1 (by rw [z,map_zero])
  let J := Ideal.span {H,Q}
  let K := J.map (algebraMap Poly Series)
  have extend : K=Ideal.span {(H:Series),(Q:Series)} := by
    dsimp only [K,J]; rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]; rfl
  let : Module.Flat Poly Series := Module.Flat.of_linearEquiv (toAdicCompletionAlgEquiv (Fin 3) k).toLinearEquiv
  refine ⟨H,Q,K.finite_minimalPrimes_of_isNoetherianRing _,fun I _ t ⟨x,y,gen⟩ ml fc => ?_⟩
  have height : I.height ≤ 2 := by
    let s : Finset Series := {x,y}
    have span : Ideal.span (s : Set Series)=I := by simpa [s] using gen.symm
    have minimal : I∈(Ideal.span (s : Set Series)).minimalPrimes := by rw [span,Ideal.minimalPrimes_eq_subsingleton_self]; simp
    have bound := Ideal.height_le_card_of_mem_minimalPrimes_span_finset minimal
    have count : s.card ≤ 2 := Finset.card_le_two
    exact bound.trans (by exact_mod_cast count)
  obtain ⟨hm,qm⟩ := centers I t ml fc
  let : IsDomain Series := NoZeroDivisors.to_isDomain _
  have minimal : I∈K.minimalPrimes := extend ▸ contact_pair_minimal _ _ hn prime miss I height hm qm
  exact ⟨minimal,comap_minimal_of_flat J I minimal⟩

end Resolution.ArtinSchreier
