import research.Resolution.MixedCoordinatePersistence
import research.Resolution.PointArcCoordinates
import research.Resolution.CoordinateCurvePrime

/-! A sequence of mixed point blowups with a fixed exceptional chart and
arbitrary translations in both transverse base coordinates defines a
formal smooth curve of full order. -/
noncomputable section
namespace Resolution.ArtinSchreier
open Resolution.Inseparable Resolution.PointTransform MvPowerSeries
variable {k : Type*} [Field k]
local notation "S" => MvPowerSeries (Fin 3) k

/-- The two formal parameters defining the curve and the ordinate over
it, in the coordinates before the first blowup. -/
theorem persistent_mixed_point_curve (p : ℕ) [Fact p.Prime] [CharP k p]
    (a : ℕ → Fin 3 → k) (M F t : ℕ → S)
    (lin : ∀ n, subst (pointVariable 2 (a n)) (M n)=X 2^(p-1)*M (n+1))
    (con : ∀ n, subst (pointVariable 2 (a n)) (F n)=X 2^p*(F (n+1)+(t n)^p-M (n+1)*t n)) :
    ∃ (x y b : S), let J := Ideal.span {x,y}
      J.IsPrime ∧ Nonempty ((S ⧸ J) ≃+* PowerSeries k) ∧ M 0∈J^(p-1) ∧ F 0-b^p+M 0*b∈J^p := by
  let T := other (2:Fin 3)
  let e (n : ℕ) := branchEquiv T 2 (Finset.notMem_erase _ _) (tails a n)
  have changeChart (n : ℕ) (f : S) : subst (chartVariable T 2) (e n f)=e (n+1) (subst (pointVariable 2 (a n)) f) := by
    simpa only [e,branchEquiv_apply] using branch_chart 2 a n f
  have fixAxis (n : ℕ) : e n (X 2)=X 2 := by
    rw [branchEquiv_apply,subst_X (branch_hasSubst _ _ _),branchVariable,if_neg (Finset.notMem_erase _ _)]
  obtain ⟨b,along⟩ := mixed_coordinate_persistence p T (show T.Nonempty from ⟨0,by decide⟩) 2
    (Finset.notMem_erase _ _) (fun n => e n (M n)) (fun n => e n (F n)) (fun n => e (n+1) (t n))
    (fun n => by rw [changeChart,lin,map_mul,map_pow,fixAxis])
    (fun n => by rw [changeChart,con,map_mul,map_pow,fixAxis,map_sub,map_add,map_pow,map_mul])
  let E := (e 0).symm
  let I := coordinateCurveIdeal k
  let J := Ideal.span {E (X 0),E (X 1)}
  have axes : Ideal.span (X '' (T : Set (Fin 3)))=I := by
    rw [show T=insert 0 {1} by decide]
    simp [I,coordinateCurveIdeal,Set.image_insert_eq,Set.image_singleton]
  obtain ⟨_,linear,constant⟩ := along 0
  rw [axes] at linear constant
  have image : I.map E.toRingHom=J := by
    dsimp only [I]; rw [coordinateCurveIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]; rfl
  have L := Ideal.mem_map_of_mem E.toRingHom linear
  have C := Ideal.mem_map_of_mem E.toRingHom constant
  rw [Ideal.map_pow,image] at L C
  have c : F 0+(E (b 0))^p-M 0*E (b 0)∈J^p := by
    change E (e 0 (F 0)+(b 0)^p-e 0 (M 0)*b 0)∈J^p at C
    simpa only [map_sub,map_add,map_pow,map_mul,E,AlgEquiv.symm_apply_apply] using C
  let : CharP S p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  have neg : (-E (b 0))^p= -(E (b 0))^p := by
    simpa only [zero_sub,zero_pow (Fact.out : p.Prime).ne_zero] using sub_pow_char (p := p) (0:S) (E (b 0))
  have prime : J.IsPrime := by rw [← image]; exact Ideal.map_isPrime_of_equiv E.toRingEquiv
  refine ⟨E (X 0),E (X 1),-E (b 0),prime,
    ⟨(Ideal.quotientEquiv I J E.toRingEquiv image.symm).symm.trans coordinateCurveQuotient⟩,?_,?_⟩
  · exact (e 0).symm_apply_apply (M 0) ▸ L
  · simpa only [neg,sub_neg_eq_add,mul_neg,← sub_eq_add_neg] using c

end Resolution.ArtinSchreier
