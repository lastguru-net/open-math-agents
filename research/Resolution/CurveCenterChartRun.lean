import research.Resolution.CurveCenterCriterion
import research.Resolution.RationalCoverArcMaps

/-! Construction and exact length of consecutive curve-center charts from the
initial polygon. The composite acts on the actual local cover rings. -/
noncomputable section
namespace Resolution.ArtinSchreier
open MvPowerSeries Resolution.Inseparable
variable {k : Type*} [Field k] {p : ℕ}

private abbrev Series (k : Type*) [Field k] := MvPowerSeries (Fin 3) k

/-- A finite sequence of genuine coefficient divisions along the coordinate
curve. Every step contains its center-order test. -/
inductive CurveChartRun (p : ℕ) : ℕ → Series k → Series k → Series k → Series k → Prop where
  | nil (M F : Series k) : CurveChartRun p 0 M F M F
  | cons {n : ℕ} {M F m f M' F' : Series k}
      (order : HasCurveCenterOrder p 1 M F)
      (lin : subst (chartVariable {0} 1) M=X 1^(p-1)*m) (con : subst (chartVariable {0} 1) F=X 1^p*f)
      (tail : CurveChartRun p n m f M' F') : CurveChartRun p (n+1) M F M' F'

/-- The composite sends the original cover parameter to u₂ⁿ times the last
cover parameter. On the base it is the n-fold coordinate substitution. -/
theorem CurveChartRun.cover_map [Fact p.Prime] [CharP k p] {n : ℕ} {M F M' F' : Series k}
    (run : CurveChartRun p n M F M' F') :
    let H := coverPolynomial p M F
    let H' := coverPolynomial p M' F'
    let h := (substAlgHom (R := k) (chart_hasSubst (k := k) {0} (1:Fin 3))).toRingHom
    ∃ g : AdjoinRoot H →+* AdjoinRoot H', (∀ b, g (AdjoinRoot.of H b)=AdjoinRoot.of H' (h^[n] b)) ∧
      g (AdjoinRoot.root H)=AdjoinRoot.of H' (X 1)^n*AdjoinRoot.root H' := by
  induction run with
  | nil => exact ⟨RingHom.id _,fun _ => rfl,by simp⟩
  | @cons n M F m f M' F' order lin con tail ih =>
    let h := (substAlgHom (R := k) (chart_hasSubst (k := k) {0} (1:Fin 3))).toRingHom
    obtain ⟨g,base,root⟩ := ih
    have var : h (X 1)=X 1 := by
      change substAlgHom _ (X 1)=_
      rw [substAlgHom_X]; simp [chartVariable]
    have lin' : h M=X 1^(p-1)*m := (substAlgHom_apply _ _).trans lin
    have con' : h F=X 1^p*(f+0^p-m*0) := by
      rw [zero_pow (Fact.out : p.Prime).ne_zero,mul_zero,add_zero,sub_zero]
      exact (substAlgHom_apply _ _).trans con
    obtain ⟨γ,γbase,γroot⟩ := lift_formal_cover_chart p M F m f 0 h lin' con'
    refine ⟨g.comp γ,fun b => ?_,?_⟩
    · change g (γ (AdjoinRoot.of _ b))=_
      rw [show γ (AdjoinRoot.of _ b)=AdjoinRoot.of _ (h b) from RingHom.congr_fun γbase b]
      exact base (h b)
    · change g (γ (AdjoinRoot.root _))=_
      rw [γroot,map_zero,sub_zero,map_mul,base,root]
      change AdjoinRoot.of _ (h^[n] (X 1))*_=_
      have fixed (i : ℕ) : h^[i] (X 1)=X 1 := by
        induction i with
        | zero => rfl
        | succ i ih => rw [Function.iterate_succ_apply,var,ih]
      rw [fixed,pow_succ']
      ring

/-- Initial projection and numerical center-order data construct all n
successive charts. No sequence of divided equations is assumed. -/
theorem exists_curve_chart_run [Fact p.Prime] [CharP k p] [PerfectField k] (n : ℕ)
    (M F : Series k) (D d e : ℝ) (prep : IsPolyhedronPrepared p M F)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1)
    (threshold : ∀ i<n, 1 ≤ D+d+(i:ℝ)*(D-1))
    (bounds : ∀ v ∈ projectedRegion (polyhedron p M F) D d e, (n:ℝ) ≤ v.1 ∧ 0 ≤ v.2) :
    ∃ M' F' : Series k, CurveChartRun p n M F M' F' ∧ IsPolyhedronPrepared p M' F' ∧
      (∀ y ∈ polyhedron p M' F', d+(n:ℝ)*(D-1) ≤ y 1) ∧
      ∀ v : ℝ × ℝ, v ∈ projectedRegion (polyhedron p M' F') D (d+(n:ℝ)*(D-1)) e ↔
        (v.1+n,v.2) ∈ projectedRegion (polyhedron p M F) D d e := by
  induction n generalizing M F d with
  | zero =>
    exact ⟨M,F,.nil M F,prep,by simpa using axis,by simp⟩
  | succ n ih =>
    have first : 1 ≤ D+d := by simpa using threshold 0 (Nat.zero_lt_succ n)
    have one : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨order,m,f,l,c,prepared,axis',shift⟩ := exists_projected_curve_chart p M F D d e prep axis first
      (fun v hv => ⟨one.trans (by exact_mod_cast (bounds v hv).1),(bounds v hv).2⟩)
    have th (i : ℕ) (lt : i<n) : 1 ≤ D+(D+d-1)+(i:ℝ)*(D-1) := by
      have h := threshold (i+1) (by omega)
      push_cast at h
      linarith
    have after (v : ℝ × ℝ) (hv : v ∈ projectedRegion (polyhedron p m f) D (D+d-1) e) :
        (n:ℝ) ≤ v.1 ∧ 0 ≤ v.2 := by
      obtain ⟨a,b⟩ := bounds _ ((shift v).mp hv)
      change ((n+1:ℕ):ℝ) ≤ v.1+1 at a
      exact ⟨by push_cast at a; linarith,b⟩
    obtain ⟨m',f',run,prepared',ax,result⟩ := ih m f (D+d-1) prepared axis' th after
    have newOffset : d+((n+1:ℕ):ℝ)*(D-1)=(D+d-1)+(n:ℝ)*(D-1) := by push_cast; ring
    refine ⟨m',f',.cons order l c run,prepared',newOffset ▸ ax,fun v => ?_⟩
    rw [newOffset,result,shift]
    change ((v.1+n+1,v.2) ∈ _) ↔ ((v.1+((n+1:ℕ):ℝ),v.2) ∈ _)
    rw [Nat.cast_succ,add_assoc]

/-- Run the prescribed curve chart down to abscissa in [0,1). Its length
is the integer part of the original abscissa, and the vertical face at the
endpoint is the original vertical face. -/
theorem curve_chart_run_to_small_abscissa [Fact p.Prime] [CharP k p] [PerfectField k]
    (M F : Series k) (D d e A : ℝ) (prep : IsPolyhedronPrepared p M F)
    (axis : ∀ x ∈ polyhedron p M F, d ≤ x 1) (nonneg : 0 ≤ A)
    (threshold : ∀ i<⌊A⌋₊, 1 ≤ D+d+(i:ℝ)*(D-1)) :
    let P := projectedRegion (polyhedron p M F) D d e
    IsLeast (Prod.fst '' P) A → (∀ v ∈ P, 0 ≤ v.2) →
    ∃ M' F' : Series k, CurveChartRun p ⌊A⌋₊ M F M' F' ∧ IsPolyhedronPrepared p M' F' ∧
      let Q := projectedRegion (polyhedron p M' F') D (d+(⌊A⌋₊:ℝ)*(D-1)) e
      IsLeast (Prod.fst '' Q) (A-⌊A⌋₊) ∧ faceOrdinates Q (A-⌊A⌋₊)=faceOrdinates P A ∧
      0 ≤ A-⌊A⌋₊ ∧ A-⌊A⌋₊ < 1 := by
  intro P least ord
  let n := ⌊A⌋₊
  have fit : (n:ℝ) ≤ A := Nat.floor_le nonneg
  have left (v) (hv : v ∈ P) : A ≤ v.1 := least.2 ⟨v,hv,rfl⟩
  obtain ⟨m,f,run,prepared,_,shift⟩ := exists_curve_chart_run n M F D d e prep axis threshold
    (fun v hv => ⟨fit.trans (left v hv),ord v hv⟩)
  let Q := projectedRegion (polyhedron p m f) D (d+(n:ℝ)*(D-1)) e
  have moved (b : ℝ) : (A-n,b) ∈ Q ↔ (A,b) ∈ P := by simpa [Q,P] using shift (A-n,b)
  obtain ⟨⟨a,b⟩,atLeft,eq⟩ := least.1
  change a=A at eq
  subst a
  refine ⟨m,f,run,prepared,⟨⟨(A-n,b),(moved b).mpr atLeft,rfl⟩,?_⟩,Set.ext moved,sub_nonneg.mpr fit,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    have le : A ≤ v.1+n := left _ ((shift v).mp hv)
    linarith
  · linarith [Nat.lt_floor_add_one A]

end Resolution.ArtinSchreier
