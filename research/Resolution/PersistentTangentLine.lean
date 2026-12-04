import research.Resolution.NondivisiblePointOrder
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Two point directions retaining a non-p-divisible order force a line
of high multiplicity in the plane tangent curve. -/

noncomputable section
namespace Resolution.Inseparable
open MvPolynomial PointTransform
variable {k : Type*} [Field k]
private abbrev P (k : Type*) [Field k] := MvPolynomial (Fin 3) k

private theorem degree_substitution (G : P k) (j l : Fin 3) (y : Fin 3 → P k)
    (each : ∀ i, (y i).degreeOf l ≤ if i=j then 1 else 0) :
    (aeval y G).degreeOf l ≤ G.degreeOf j := by
  classical
  have term (d : Fin 3 →₀ ℕ) (c : k) : (aeval y (monomial d c)).degreeOf l ≤ d j := by
    simp only [aeval_def,eval₂_monomial,algebraMap_eq,Finsupp.prod]
    apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_C,zero_add]
    apply (degreeOf_prod_le _ _ _).trans
    have le := Finset.sum_le_sum (s := d.support) (fun i _ =>
      (degreeOf_pow_le l (y i) (d i)).trans (Nat.mul_le_mul_left (d i) (each i)))
    apply le.trans
    simpa [mul_ite,Finset.sum_ite_eq'] using (show (if j ∈ d.support then d j else 0) ≤ d j by split <;> omega)
  conv_lhs => rw [G.as_sum,map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro d hd
  exact (term d _).trans (monomial_le_degreeOf j hd)

/-- A bound on the exceptional-variable degree in one adapted coordinate
system also bounds the degree along the same direction after an arbitrary
change of transverse linear coordinates. -/
private theorem directional_substitution (H : P k) (j l : Fin 3) (a : Fin 3 → k)
    (B : Fin 3 → P k) (free : ∀ i, (B i).degreeOf l = 0) :
    (aeval (fun i => C (direction j a i)*X l+B i) H).degreeOf l ≤ (shearPoly j a H).degreeOf j := by
  let y (i : Fin 3) : P k := if i=j then X l+B j else B i+C (-a i)*B j
  have eq : (aeval y).comp (shearPoly j a) = aeval (fun i => C (direction j a i)*X l+B i) := by
    apply algHom_ext
    intro i
    by_cases ij : i=j
    · subst i; simp [y,shearPoly,direction]
    · simp [y,shearPoly,direction,ij]; ring
  have each (i : Fin 3) : (y i).degreeOf l ≤ if i=j then 1 else 0 := by
    by_cases ij : i=j
    · subst i
      simpa [y,free] using (degreeOf_add_le l (X l) (B j))
    · rw [show y i = _ from if_neg ij,if_neg ij]
      apply (degreeOf_add_le _ _ _).trans
      have mul := degreeOf_mul_le l (C (-a i)) (B j)
      simp [free] at mul ⊢
      exact mul
  exact (AlgHom.congr_fun eq H) ▸ degree_substitution (shearPoly j a H) j l y each

private def planeCoordinates (v w u : Fin 3 → k) (i : Fin 3) : P k :=
  C (v i)*X 0+C (w i)*X 1+C (u i)*X 2

private theorem coordinate_free_degree (i j : Fin 3) (ij : i ≠ j) (c : k) : (C c*X i : P k).degreeOf j = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa [degreeOf_X,ij,Ne.symm ij] using degreeOf_mul_le j (C c : P k) (X i)

private theorem tangent_coordinate_degrees (H : P k) (j l : Fin 3) (a b u : Fin 3 → k) :
    let z := planeCoordinates (direction j a) (direction l b) u
    (aeval z H).degreeOf 0 ≤ (shearPoly j a H).degreeOf j ∧
    (aeval z H).degreeOf 1 ≤ (shearPoly l b H).degreeOf l := by
  intro z
  let v := direction j a
  let w := direction l b
  have free (i s t : Fin 3) (is : i ≠ s) (it : i ≠ t) (c d : k) :
      (C c*X s+C d*X t : P k).degreeOf i = 0 := Nat.eq_zero_of_le_zero (by
    have h := degreeOf_add_le i (C c*X s : P k) (C d*X t)
    rw [coordinate_free_degree s i is.symm c,coordinate_free_degree t i it.symm d] at h
    exact h)
  constructor
  · have eq : z = (fun i => C (v i)*X 0 + (C (w i)*X 1 + C (u i)*X 2)) :=
      funext fun _ => add_assoc _ _ _
    rw [eq]
    exact directional_substitution H j 0 a _ (fun i => free 0 1 2 (by decide) (by decide) _ _)
  · have eq : z = (fun i => C (w i)*X 1 + (C (v i)*X 0 + C (u i)*X 2)) := by
      funext i
      change _+_+_ = _
      abel
    rw [eq]
    exact directional_substitution H l 1 b _ (fun i => free 1 0 2 (by decide) (by decide) _ _)

/-- Express the plane form in coordinates with its first two axes equal
to the two prescribed directions. The line through them is a component
of multiplicity at least m-2r whenever both adapted degrees are at most r.
The third vector is arbitrary, so it may complete any independent pair
to a basis. -/
theorem tangent_joining_line_power (H : P k) {m r : ℕ} (hom : H.IsHomogeneous m)
    (j l : Fin 3) (a b u : Fin 3 → k) (first : (shearPoly j a H).degreeOf j ≤ r)
    (second : (shearPoly l b H).degreeOf l ≤ r) :
    let z (i : Fin 3) : P k := C (direction j a i)*X 0+C (direction l b i)*X 1+C (u i)*X 2
    (X 2)^(m-2*r) ∣ aeval z H := by
  let z := planeCoordinates (direction j a) (direction l b) u
  let G := aeval z H
  have hz (i : Fin 3) : (z i).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)
  have hg : G.IsHomogeneous m := by
    simpa only [G,aeval_def,algebraMap_eq,Nat.one_mul] using hom.eval₂ (C : k →+* P k) z (fun _ => isHomogeneous_C _ _) hz
  obtain ⟨h₀,h₁⟩ := tangent_coordinate_degrees H j l a b u
  have term (d : Fin 3 →₀ ℕ) (hd : d ∈ G.support) : m-2*r ≤ d 2 := by
    have a₀ := (monomial_le_degreeOf 0 hd).trans (h₀.trans first)
    have a₁ := (monomial_le_degreeOf 1 hd).trans (h₁.trans second)
    have deg : d.degree=m := (hg.degree_eq_sum_deg_support hd).symm
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_three] at deg
    omega
  change (X 2)^(m-2*r) ∣ G
  rw [G.as_sum]
  apply Finset.dvd_sum
  intro d hd
  let v := Finsupp.single (2 : Fin 3) (m-2*r)
  have le : v ≤ d := Finsupp.single_le_iff.mpr (term d hd)
  refine ⟨monomial (d-v) (coeff d G),?_⟩
  rw [X_pow_eq_monomial,monomial_mul,one_mul]
  exact congrArg (fun s => monomial s (coeff d G)) (add_tsub_cancel_of_le le).symm

open Matrix
open scoped Matrix
private def matrixCoordinates (M : Matrix (Fin 3) (Fin 3) k) : P k →ₐ[k] P k :=
  aeval (fun i => ∑ j, C (M i j)*X j)

private theorem matrixCoordinates_comp (M N : Matrix (Fin 3) (Fin 3) k) :
    (matrixCoordinates M).comp (matrixCoordinates N) = matrixCoordinates (N*M) := by
  apply algHom_ext
  intro i
  simp [matrixCoordinates,Matrix.mul_apply,Fin.sum_univ_three]
  ring

private theorem matrixCoordinates_one :
    matrixCoordinates (1 : Matrix (Fin 3) (Fin 3) k) = AlgHom.id k _ := by
  apply algHom_ext
  intro i
  simp [matrixCoordinates,Matrix.one_apply,ite_mul]

private theorem independent_completion (v w : Fin 3 → k) (ind : LinearIndependent k ![v,w]) :
    ∃ u : Fin 3 → k, IsUnit (Matrix.det (Matrix.of fun i => ![v i,w i,u i])) := by
  obtain ⟨l,nz⟩ := Function.ne_iff.mp (crossProduct_ne_zero_iff_linearIndependent.mpr ind)
  refine ⟨Pi.single l 1,isUnit_iff_ne_zero.mpr ?_⟩
  rw [Matrix.det_fin_three]
  fin_cases l <;> simp [Pi.single_apply,cross_apply] at nz ⊢ <;> contrapose! nz <;> linear_combination (norm := ring_nf) nz

/-- Two independent high-multiplicity tangent directions force the
linear form of their joining line to divide the original tangent form
to the power m-2r, over the same coefficient field. -/
theorem joining_line_factor (H : P k) {m r : ℕ} (hom : H.IsHomogeneous m)
    (j l : Fin 3) (a b : Fin 3 → k) (first : (shearPoly j a H).degreeOf j ≤ r)
    (second : (shearPoly l b H).degreeOf l ≤ r)
    (ind : LinearIndependent k ![direction j a,direction l b]) :
    ∃ L : P k, L.IsHomogeneous 1 ∧ ¬ IsUnit L ∧ eval (direction j a) L = 0 ∧
      eval (direction l b) L = 0 ∧ L^(m-2*r) ∣ H := by
  let v := direction j a
  let w := direction l b
  obtain ⟨u,unit⟩ := independent_completion v w ind
  let M : Matrix (Fin 3) (Fin 3) k := Matrix.of fun i => ![v i,w i,u i]
  let A := matrixCoordinates (M : Matrix (Fin 3) (Fin 3) k)
  let B := matrixCoordinates (M : Matrix (Fin 3) (Fin 3) k)⁻¹
  have ba : B.comp A = AlgHom.id k _ := (matrixCoordinates_comp _ _).trans ((Matrix.mul_nonsing_inv M unit) ▸ matrixCoordinates_one)
  have ab : A.comp B = AlgHom.id k _ := (matrixCoordinates_comp _ _).trans ((Matrix.nonsing_inv_mul M unit) ▸ matrixCoordinates_one)
  have eq : A = aeval (planeCoordinates v w u) := by
    apply algHom_ext
    intro i
    simp [A,matrixCoordinates,M,planeCoordinates,Fin.sum_univ_three]
  let L := B (X 2)
  have al : A L = X 2 := AlgHom.congr_fun ab (X 2)
  have atAxis (x : Fin 3) : (eval (Pi.single x 1)).comp A.toRingHom = eval (fun i => M i x) := by
    apply ringHom_ext
    · intro c; simp [A,matrixCoordinates]
    · intro i; simp [A,matrixCoordinates,Pi.single_apply, mul_ite,Finset.sum_ite_eq']
  have value (x : Fin 3) (ne : (2 : Fin 3) ≠ x) : eval (fun i => M i x) L = 0 := by
    have val := (RingHom.congr_fun (atAxis x) L).symm
    change eval (fun i => M i x) L = eval (Pi.single x 1) (A L) at val
    rw [val,al,eval_X,Pi.single_eq_of_ne ne]
  refine ⟨L,?_,fun unit' => MvPolynomial.X_prime.not_isUnit (al ▸ unit'.map A),
    value 0 (by decide),value 1 (by decide),?_⟩
  · change (matrixCoordinates M⁻¹ (X 2)).IsHomogeneous 1
    rw [matrixCoordinates,aeval_X]
    exact IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
  · have dvd : (X 2 : P k)^(m-2*r) ∣ A H := eq ▸ tangent_joining_line_power H hom j l a b u first second
    have pull := map_dvd B dvd
    rwa [map_pow,show B (A H) = H from AlgHom.congr_fun ba H] at pull

/-- At order m>3r one repeated line contains all the high-multiplicity
directions as soon as there are two independent candidates. No reducedness
of the plane tangent curve is required. -/
theorem persistent_directions_on_line (H : P k) {m r : ℕ} (hom : H.IsHomogeneous m)
    (non : H ≠ 0) (gap : 3*r < m) (j l : Fin 3) (a b : Fin 3 → k)
    (first : (shearPoly j a H).degreeOf j ≤ r) (second : (shearPoly l b H).degreeOf l ≤ r)
    (ind : LinearIndependent k ![direction j a,direction l b]) :
    ∃ L : P k, L.IsHomogeneous 1 ∧ ¬ IsUnit L ∧ L^(m-2*r) ∣ H ∧
      ∀ (i : Fin 3) (v : Fin 3 → k), (shearPoly i v H).degreeOf i ≤ r → eval (direction i v) L = 0 := by
  obtain ⟨L,hl,nu,_,_,div⟩ := joining_line_factor H hom j l a b first second ind
  refine ⟨L,hl,nu,div,fun i v small => ?_⟩
  by_contra atPoint
  have hit := homogeneous_axis_coeff_ne_zero _ (homogeneous_shear i v L hl) i ((shear_eval_axis L i v).symm ▸ atPoint)
  have large : 1 ≤ (shearPoly i v L).degreeOf i := by
    simpa using monomial_le_degreeOf i (mem_support_iff.mpr hit)
  have alive : shearPoly i v H ≠ 0 := fun z => non (shearPoly_injective i v (z.trans (map_zero _).symm))
  obtain ⟨Q,hq⟩ := div
  have eq := congrArg (shearPoly i v) hq
  rw [map_mul,map_pow] at eq
  have ln : shearPoly i v L ≠ 0 := fun z => by simp [z] at large
  have qn : shearPoly i v Q ≠ 0 := fun z => alive (by rw [eq,z,mul_zero])
  rw [eq,degreeOf_mul_eq (pow_ne_zero _ ln) qn,degreeOf_pow_eq _ _ _ ln] at small
  have bound := Nat.mul_le_mul_left (m-2*r) large
  omega

/-- Over any coefficient field three candidate directions are collinear
as soon as m>3r, expressed by a vanishing scalar triple product. -/
theorem candidate_triple_product (H : P k) {m r : ℕ} (hom : H.IsHomogeneous m)
    (non : H ≠ 0) (gap : 3*r < m) (i j l : Fin 3) (a b c : Fin 3 → k)
    (first : (shearPoly i a H).degreeOf i ≤ r) (second : (shearPoly j b H).degreeOf j ≤ r)
    (third : (shearPoly l c H).degreeOf l ≤ r) :
    direction l c ⬝ᵥ (direction i a ⨯₃ direction j b) = 0 := by
  let v := direction i a
  let w := direction j b
  let u := direction l c
  let M : Matrix (Fin 3) (Fin 3) k := Matrix.of fun t => ![v t,w t,u t]
  let A := matrixCoordinates M
  let G := A H
  have eq : A = aeval (planeCoordinates v w u) := by
    apply algHom_ext
    intro t; simp [A,matrixCoordinates,M,planeCoordinates,Fin.sum_univ_three]
  have triple : M.det = u ⬝ᵥ (v ⨯₃ w) := by
    rw [Matrix.det_fin_three,cross_apply,vec3_dotProduct]
    simp [M]; ring
  by_contra det
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (triple ▸ det)
  have inv := (matrixCoordinates_comp M⁻¹ M).trans ((M.mul_nonsing_inv unit) ▸ matrixCoordinates_one)
  have alive : G ≠ 0 := fun z => non (by
    have h := congrArg (matrixCoordinates M⁻¹) z
    change ((matrixCoordinates M⁻¹).comp A) H = _ at h
    rw [show (matrixCoordinates M⁻¹).comp A = _ from inv,map_zero] at h
    exact h)
  have div : (X 2 : P k)^(m-2*r) ∣ G := by
    change (X 2 : P k)^(m-2*r) ∣ A H
    rw [eq]
    exact tangent_joining_line_power H hom i j a b u first second
  let B (t : Fin 3) : P k := C (v t)*X 0+C (w t)*X 1
  have free (t : Fin 3) : (B t).degreeOf 2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    have h := degreeOf_add_le 2 (C (v t)*X 0 : P k) (C (w t)*X 1)
    rwa [coordinate_free_degree 0 2 (by decide),coordinate_free_degree 1 2 (by decide)] at h
  have conv : planeCoordinates v w u = (fun t => C (u t)*X 2+B t) := funext fun t => add_comm _ _
  have bound : G.degreeOf 2 ≤ r := by
    change (A H).degreeOf 2 ≤ r
    rw [eq,conv]
    exact (directional_substitution H l 2 c B free).trans third
  obtain ⟨Q,hq⟩ := div
  have qn : Q ≠ 0 := fun z => alive (by rw [hq,z,mul_zero])
  rw [hq,degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero (2 : Fin 3))) qn,degreeOf_X_self_pow] at bound
  omega

/-- Without a linear factor of the stated multiplicity, all candidate
directions are proportional. -/
theorem tangent_unique_of_no_line_factor (H : P k) {m r : ℕ} (hom : H.IsHomogeneous m)
    (noLine : ∀ L : P k, L.IsHomogeneous 1 → ¬ IsUnit L → ¬L^(m-2*r) ∣ H)
    (j l : Fin 3) (a b : Fin 3 → k) (first : (shearPoly j a H).degreeOf j ≤ r)
    (second : (shearPoly l b H).degreeOf l ≤ r) : ∃ c : k, direction l b = c • direction j a := by
  by_contra! fail
  have nv : direction j a ≠ 0 := fun z => (one_ne_zero : (1:k) ≠ 0) (by simpa [direction] using congrFun z j)
  have ind : LinearIndependent k ![direction j a,direction l b] := by
    rw [LinearIndependent.pair_iff' nv]
    intro c eq
    exact fail c eq.symm
  obtain ⟨L,hl,nu,_,_,div⟩ := joining_line_factor H hom j l a b first second ind
  exact noLine L hl nu div

/-- A squarefree plane tangent form has at most one projective direction
with adapted degree at most r whenever m is at least 2r+2. -/
theorem squarefree_tangent_unique_direction (H : P k) {m r : ℕ} (hom : H.IsHomogeneous m)
    (sq : Squarefree H) (gap : 2*r+2 ≤ m) (j l : Fin 3) (a b : Fin 3 → k)
    (first : (shearPoly j a H).degreeOf j ≤ r) (second : (shearPoly l b H).degreeOf l ≤ r) :
    ∃ c : k, direction l b = c • direction j a := by
  apply tangent_unique_of_no_line_factor H hom _ j l a b first second
  intro L _ non div
  exact non (sq L (by simpa only [← pow_two] using (pow_dvd_pow L (by omega : 2 ≤ m-2*r)).trans div))

/-- In positive characteristic the preceding uniqueness applies to any
two weighted point charts of the same germ which retain its old order. -/
theorem nondivisible_squarefree_persistent_unique (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    {m n r : ℕ} (split : m=n+r) (off : ¬p ∣ r) (gap : 2*r+2 ≤ m)
    (h : TernarySeries k) (ord : h.order=m) (sq : Squarefree (initialPolynomial h))
    (j l : Fin 3) (a b : Fin 3 → k) (g₁ g₂ t₁ t₂ : TernarySeries k)
    (p₁ : MvPowerSeries.subst (pointVariable j a) h = MvPowerSeries.X j^n*(g₁+t₁^p))
    (p₂ : MvPowerSeries.subst (pointVariable l b) h = MvPowerSeries.X l^n*(g₂+t₂^p))
    (keep₁ : (m : ℕ∞) ≤ (prepared p g₁).order) (keep₂ : (m : ℕ∞) ≤ (prepared p g₂).order) :
    ∃ c : k, direction l b = c • direction j a :=
  squarefree_tangent_unique_direction _ (initialPolynomial_homogeneous h ord) sq gap j l a b
    (nondivisible_persistent_degree p split off j a h g₁ t₁ ord p₁ keep₁)
    (nondivisible_persistent_degree p split off l b h g₂ t₂ ord p₂ keep₂)

end Resolution.Inseparable
