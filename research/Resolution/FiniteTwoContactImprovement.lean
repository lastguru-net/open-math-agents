import research.Resolution.TwoDirectionPointTermination
import research.Resolution.PreferredContactPointBlowup

/-! Local order reduction for the two-contact rational mixed point.
Either a finite chain of actual point blowups loses order at the only
possible successive point, or an improving smooth curve is already
available on the original cover. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform Resolution.ContactSurface IsLocalRing MvPolynomial
open scoped Matrix
variable {k : Type*} [Field k]
local notation "A" => MvPolynomial (Fin 3) k
local notation "S" => MvPowerSeries (Fin 3) k

/-- The rational point with base at the origin and ordinate r. -/
abbrev rationalCoverPoint (r : k) : Ideal (Polynomial A) :=
  RingHom.ker (constantCoeff.comp (Polynomial.evalRingHom (C r : A)))

private theorem rational_order_extends (p : ℕ) (g F : A) (r : k)
    (Q : Ideal (Polynomial A)) [Q.IsPrime] (point : Q=rationalCoverPoint r)
    (high : algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g F)∈(maximalIdeal (Localization.AtPrime Q))^p) :
    coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (MvPowerSeries.C r))^p := by
  let : Q.IsMaximal := point ▸ RingHom.ker_isMaximal_of_surjective _ (fun b => ⟨Polynomial.C (C b),by simp⟩)
  let β := algebraMap A S
  let φ := Polynomial.mapRingHom β
  let J := LocalPolynomialOrder.center (maximalIdeal S) (MvPowerSeries.C r)
  have incl : Q.map φ≤J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro w hw
    rw [point] at hw
    change constantCoeff (w.eval (C r))=0 at hw
    change (w.map β).eval (MvPowerSeries.C r)∈maximalIdeal S
    rw [← show β (C r)=MvPowerSeries.C r from MvPolynomial.coe_C r,Polynomial.eval_map_apply,
      mem_maximalIdeal,mem_nonunits_iff,MvPowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]
    change MvPowerSeries.constantCoeff ((w.eval (C r):A):S)=0
    rwa [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]
  have mem := Ideal.mem_map_of_mem φ ((LocalPolynomialOrder.mem_local_pow_iff Q _ p).mp high)
  rw [Ideal.map_pow] at mem
  have res := Ideal.pow_right_mono incl p mem
  change coverPolynomial p (β g) (β F)∈J^p
  have mapped : φ (coverPolynomial p g F)=coverPolynomial p (β g) (β F) := by simp [φ,coverPolynomial]
  rw [← mapped]; exact res

/-- A finite chain with its actual point blowups, the equations of the
successive charts, and the sole possible exceptional full-order prime.
At every step the transverse contacts also give the chart-open coverage
of `full_order_in_preferred_open`. -/
inductive PreferredPointRun (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] :
    ℕ → A → A → k → (Fin 2 → A) → Prop
  | lower {g F r H} (low : ∀ (Q : Ideal (Polynomial A)) [Q.IsPrime], Q=rationalCoverPoint r →
      algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g F)∉(maximalIdeal (Localization.AtPrime Q))^p) :
      PreferredPointRun p 0 g F r H
  | blow {n g F r H g' F' H'} (frame : HasTransverseContacts p g H)
      (point : HasPolynomialPointBlowup p g F r)
      (power : coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (MvPowerSeries.C r))^p)
      (model : IsTranslatedPolynomialPointChart p g F r 2 (contactSlopes H) g' F')
      (linear : Singularity.pointChart 2 (contactSlopes H) g=X 2^(p-1)*g')
      (constant : Singularity.pointChart 2 (contactSlopes H) (F-(-C r)^p+g*(-C r))=X 2^p*F')
      (contacts : ∀ i, Singularity.pointChart 2 (contactSlopes H) (H i)=X 2*H' i)
      (only : ∀ (Q : Ideal (Polynomial A)) [Q.IsPrime], Polynomial.C (X (2:Fin 3))∈Q →
        algebraMap _ (Localization.AtPrime Q) (coverPolynomial p g' F')∈(maximalIdeal (Localization.AtPrime Q))^p →
        Q=rationalCoverPoint ((frobeniusEquiv k p).symm (-constantCoeff F')))
      (rest : PreferredPointRun p n g' F' ((frobeniusEquiv k p).symm (-constantCoeff F')) H') :
      PreferredPointRun p (n+1) g F r H

private abbrev centered (p : ℕ) (g F : A) (r : k) : A := F-(-C r)^p+g*(-C r)

private theorem finite_preferred_points [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : S × S)
    (acc : Acc (fun v u : S × S => IsThirdChartPointTransform p u v) s) :
    ∀ (g F : A) (r : k) (H : Fin 2 → A), HasTransverseContacts p g H → s=((g:S),(centered p g F r:S)) →
      ∃ n, PreferredPointRun p n g F r H := by
  induction acc with
  | intro s _ ih =>
    intro g F r H frame start
    by_cases power : coverPolynomial p (g:S) (F:S)∈(LocalPolynomialOrder.center (maximalIdeal S) (MvPowerSeries.C r))^p
    · obtain ⟨g',F',H',model,lin,con,contact,next,only⟩ := preferred_point_successor p g F r H frame power
      let a := contactSlopes H
      let b := (frobeniusEquiv k p).symm (-constantCoeff F')
      let u := ((g':S),(centered p g' F' b:S))
      have step : IsThirdChartPointTransform p s u := by
        rw [start]
        let t := (-C b:A)
        refine ⟨a,(t:S),?_,?_⟩
        · change MvPowerSeries.subst (pointVariable 2 a) (g:S)=MvPowerSeries.X 2^(p-1)*(g':S)
          rw [← coe_pointChart,lin,MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X]
        · change MvPowerSeries.subst (pointVariable 2 a) ((centered p g F r):S)=MvPowerSeries.X 2^p*
            ((centered p g' F' b:S)+(t:S)^p-(g':S)*(t:S))
          have id : centered p g' F' b+t^p-g'*t=F' := by dsimp [centered,t]; ring
          have eq := congrArg (algebraMap A S) id
          simp only [map_sub,map_add,map_pow,map_mul] at eq
          rw [← coe_pointChart,show Singularity.pointChart 2 a (centered p g F r)=_ from con,
            MvPolynomial.coe_mul,MvPolynomial.coe_pow,MvPolynomial.coe_X]
          apply congrArg (MvPowerSeries.X 2^p*·)
          change (algebraMap A S) F'=(algebraMap A S) (centered p g' F' b)+(algebraMap A S) t^p-(algebraMap A S) g'*(algebraMap A S) t
          simpa only [centered,map_sub,map_add,map_mul,map_pow] using eq.symm
      obtain ⟨n,done⟩ := ih u step g' F' b H' next rfl
      exact ⟨n+1,.blow frame (point_blowup_of_closed_order p g F r power) power model lin con contact only done⟩
    · exact ⟨0,.lower fun Q _ eq high => power (rational_order_extends p g F r Q eq high)⟩

/-- A finite local order reduction from an adapted pair of contacts:
point blowups with a unique possible successor at every stage, or one
smooth curve blowup lowering order on both exceptional charts. -/
theorem finite_two_contact_improvement [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (g F : A)
    (H : Fin 2 → A) (frame : HasTransverseContacts p g H) :
    (∃ n, PreferredPointRun p n g F 0 H) ∨ HasTwoContactCurveBlowup p g F (H 0) (H 1) := by
  let R := fun v u : S × S => IsThirdChartPointTransform p u v
  by_cases acc : Acc R ((g:S),(F:S))
  · exact Or.inl (finite_preferred_points p _ acc g F 0 H frame (by simp [centered,zero_pow (Fact.out : p.Prime).ne_zero]))
  have row (i l : Fin 2) : linearRow (H i:S) l.castSucc=if i=l then 1 else 0 := by
    rw [linearRow,MvPowerSeries.pderiv_coe,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe]
    exact frame.2 i l
  have independent : linearRow (H 0:S) ⨯₃ linearRow (H 1:S)≠0 := by
    intro eq
    have e := congrFun eq 2
    change linearRow (H 0:S) (0:Fin 2).castSucc*linearRow (H 1:S) (1:Fin 2).castSucc-
      linearRow (H 0:S) (1:Fin 2).castSucc*linearRow (H 1:S) (0:Fin 2).castSucc=0 at e
    rw [row 0 0,row 1 1,row 0 1,row 1 0] at e
    simp at e
  obtain ⟨s,start,steps⟩ := not_acc_iff_exists_descending_chain.mp acc
  choose a t lin con using steps
  exact Or.inr (two_contact_curve_of_point_path p g F (H 0) (H 1) (frame.1 0) (frame.1 1) independent a
    (fun n => (s n).1) (fun n => (s n).2) t (congrArg Prod.fst start) (congrArg Prod.snd start) lin con)

/-- Two nonzero pure terms in the diagonal initial form suffice for a
finite local reduction, with arbitrary higher terms allowed. -/
theorem finite_diagonal_two_direction_improvement [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (odd : 3≤p) (g F : A) (c : Fin 3 → k) (non : ∀ i, i≠2 → c i≠0)
    (tail : g-(∑ i, C (c i)*X i^(p-1))∈(idealOfVars (Fin 3) k)^p) :
    ∃ H : Fin 2 → A, HasTransverseContacts p g H ∧
      ((∃ n, PreferredPointRun p n g F 0 H) ∨ HasTwoContactCurveBlowup p g F (H 0) (H 1)) := by
  let J := Ideal.derivativeIter k ((p-1)-1) (Ideal.span {g})
  have rank (i : Fin 2) : X i.castSucc∈J ⊔ (idealOfVars (Fin 3) k)^2 :=
    diagonal_contact_direction p (p-1) (by omega) (by omega) g c i.castSucc (non _ (Fin.castSucc_ne_last i))
      (by rwa [Nat.sub_one_add_one (Fact.out : p.Prime).ne_zero])
  choose H mem rows using fun i => contact_with_coordinate_jet _ _ (rank i)
  have frame : HasTransverseContacts p g H := by
    refine ⟨mem,fun i l => ?_⟩
    have eq := rows i l.castSucc
    rw [linearRow,MvPowerSeries.pderiv_coe,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,MvPolynomial.coeff_coe] at eq
    change constantCoeff (pderiv l.castSucc (H i))=(if (i:Fin 2).castSucc=l.castSucc then 1 else 0) at eq
    simpa only [Fin.castSucc_inj] using eq
  exact ⟨H,frame,finite_two_contact_improvement p g F H frame⟩

end Resolution.ArtinSchreier
