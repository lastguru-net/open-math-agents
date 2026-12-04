import research.Resolution.ReducedPlaneGraph

/-! Equations of a height-two center in the fixed plane and separation
of a specified graph on the center in its plane coordinates. -/
noncomputable section
namespace Resolution.PlaneBranch
open Polynomial
variable {k : Type*} [Field k]
local notation "A" => Polynomial k
local notation "B" => Polynomial (Polynomial k)
local notation "S" => PowerSeries k
local notation "Poly" => MvPolynomial (Fin 3) k

private def splitYZ (k : Type*) [Field k] : MvPolynomial (Fin 2) k ≃+* Polynomial (Polynomial k) :=
  (MvPolynomial.renameEquiv k (Equiv.swap (0:Fin 2) 1)).toRingEquiv.trans
    ((MvPolynomial.finSuccEquiv k 1).toRingEquiv.trans (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv))

private theorem yz_X (i : Fin 2) : splitYZ k (MvPolynomial.X i)=![C (X:A),(X:B)] i := by
  change Polynomial.map _ (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.rename _ (MvPolynomial.X i)))=_
  rw [MvPolynomial.rename_X]
  fin_cases i
  · change Polynomial.map _ (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X (Equiv.swap (0:Fin 2) 1 0)))=C (X:A)
    rw [Equiv.swap_apply_left]
    change Polynomial.map _ (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X (0:Fin 1).succ))=C (X:A)
    rw [MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C]
    exact congrArg C (MvPolynomial.eval₂_X _ _ _)
  · change Polynomial.map _ (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X (Equiv.swap (0:Fin 2) 1 1)))=(X:B)
    rw [Equiv.swap_apply_right,MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_X]

/-- Write a ternary polynomial as a polynomial in x₀ with coefficients
in k[x₁][x₂]. -/
def splitThree (k : Type*) [Field k] : MvPolynomial (Fin 3) k ≃+* Polynomial (Polynomial (Polynomial k)) :=
  (MvPolynomial.finSuccEquiv k 2).toRingEquiv.trans (Polynomial.mapEquiv (splitYZ k))

/-- Restriction to x₀ = 0 in coordinates y = x₁ and z = x₂. -/
def restrictPlane (k : Type*) [Field k] : MvPolynomial (Fin 3) k →+* Polynomial (Polynomial k) :=
  Polynomial.constantCoeff.comp (splitThree k).toRingHom

theorem splitThree_zero : splitThree k (MvPolynomial.X 0)=X := by
  change Polynomial.map _ (MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X 0))=X
  rw [MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_X]

theorem restrict_vars (i : Fin 3) : restrictPlane k (MvPolynomial.X i)=![0,C (X:A),X] i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change constantCoeff (splitThree k (MvPolynomial.X 0))=0; rw [splitThree_zero]; simp
  · change constantCoeff (Polynomial.map (splitYZ k).toRingHom (MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X j.succ)))=_
    rw [MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C,Polynomial.constantCoeff_apply,Polynomial.coeff_C_zero]
    change splitYZ k (MvPolynomial.X j)=_
    rw [yz_X]; fin_cases j <;> rfl

theorem restrict_C (r : k) : restrictPlane k (MvPolynomial.C r)=C (C r) := by
  have constant (n : ℕ) : MvPolynomial.finSuccEquiv k n (MvPolynomial.C r)=C (MvPolynomial.C r) :=
    (MvPolynomial.finSuccEquiv k n).commutes r
  change constantCoeff (Polynomial.map (splitYZ k).toRingHom (MvPolynomial.finSuccEquiv k 2 (MvPolynomial.C r)))=_
  rw [constant,Polynomial.map_C,Polynomial.constantCoeff_apply,Polynomial.coeff_C_zero]
  change Polynomial.map _ (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.rename _ (MvPolynomial.C r)))=_
  rw [MvPolynomial.rename_C,constant,Polynomial.map_C]
  exact congrArg C (MvPolynomial.eval₂_C _ _ _)

private theorem plane_equation_of_height_two {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsNoetherianRing R]
    (J : Ideal R[X]) [J.IsPrime] (height : J.height=2) (xm : X∈J) :
    ∃ g : R, Prime g ∧ J=(Ideal.span {g}).comap constantCoeff := by
  obtain ⟨eq,shape⟩ := PlanePrime.plane_prime_equation J height.le xm
  rcases shape with zero | ⟨g,pr,gen⟩
  · have principal : J=Ideal.span {X} := by
      rw [eq,zero]
      ext f
      change f.coeff 0=0 ↔ _
      rw [Ideal.mem_span_singleton,X_dvd_iff]
    have low := Ideal.height_span_singleton_le_one (Polynomial.not_isUnit_X (R := R))
    rw [← principal,height] at low
    exact absurd low (by decide)
  · exact ⟨g,pr,eq.trans (congrArg (Ideal.comap constantCoeff) gen)⟩

private theorem plane_equation_under_equiv {R D : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsNoetherianRing R] [CommRing D] (e : D ≃+* R[X])
    (P : Ideal D) [P.IsPrime] (height : P.height=2) (xm : X∈P.map e.toRingHom) :
    ∃ g : R, Prime g ∧ P=(Ideal.span {g}).comap (constantCoeff.comp e.toRingHom) := by
  let J := P.map e.toRingHom
  let : J.IsPrime := Ideal.map_isPrime_of_equiv e
  have hj : J.height=2 := (e.height_map P).trans height
  obtain ⟨g,pr,eq⟩ := plane_equation_of_height_two J hj xm
  refine ⟨g,pr,?_⟩
  calc
    P = J.comap e.toRingHom := (P.comap_map_of_bijective e.toRingHom e.bijective).symm
    _ = _ := congrArg (Ideal.comap e.toRingHom) eq

/-- A height-two prime in the fixed plane is cut out by one prime equation
on that plane. -/
theorem center_equation (P : Ideal Poly) [P.IsPrime] (height : P.height=2)
    (plane : MvPolynomial.X (0:Fin 3)∈P) :
    ∃ g : B, Prime g ∧ P=(Ideal.span {g}).comap (restrictPlane k) := by
  apply plane_equation_under_equiv (splitThree k) P height
  rw [← splitThree_zero]
  exact Ideal.mem_map_of_mem (splitThree k).toRingHom plane

/-- The selected graph is a root of the prime plane equation defining
the algebraic center. -/
theorem center_equation_on_graph (P : Ideal Poly) [P.IsPrime] (height : P.height=2)
    (plane : MvPolynomial.X (0:Fin 3)∈P) (b : S)
    (graph : P≤RingHom.ker ((onGraph b).comp (restrictPlane k))) :
    ∃ g : B, Prime g ∧ P=(Ideal.span {g}).comap (restrictPlane k) ∧ onGraph b g=0 := by
  let e := splitThree k
  obtain ⟨g,pr,presentation⟩ := center_equation P height plane
  have lifts : restrictPlane k (e.symm (C g))=g := by
      change constantCoeff (e (e.symm (C g)))=g
      rw [e.apply_symm_apply]; simp
  have mem : e.symm (C g)∈P := by
      rw [presentation,Ideal.mem_comap,lifts]; exact Ideal.subset_span (by simp)
  have root := graph mem
  change onGraph b (restrictPlane k (e.symm (C g)))=0 at root
  rw [lifts] at root
  exact ⟨g,pr,presentation,root⟩

end Resolution.PlaneBranch
