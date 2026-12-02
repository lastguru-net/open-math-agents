import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Tactic.LinearCombination

/-! Every finite set of points of a projective spectrum lies in one
distinguished affine open. The argument works over finite residue fields. -/

noncomputable section
namespace Resolution.Lipman
open AlgebraicGeometry CategoryTheory

/-- Choose one exponent for finitely many domains. Wherever two residues
have equal positive powers, they already have equal powers at this exponent. -/
private theorem common_exponent {ι : Type*} [Fintype ι] {B : ι → Type*} [∀ j, Monoid (B j)]
    (a b : ∀ j, B j) : ∃ n : ℕ, 0 < n ∧ ∀ j, (∃ k : ℕ, 0 < k ∧ (a j)^k = (b j)^k) → (a j)^n = (b j)^n := by
  classical
  have witness (j : ι) : ∃ n : ℕ, 0 < n ∧ ( (∃ k : ℕ, 0 < k ∧ (a j)^k = (b j)^k) → (a j)^n = (b j)^n) := by
    by_cases eq : ∃ k : ℕ, 0 < k ∧ (a j)^k = (b j)^k
    · obtain ⟨k,pos,hk⟩ := eq
      exact ⟨k,pos,fun _ => hk⟩
    · exact ⟨1,by decide,fun h => (eq h).elim⟩
  choose m hm eq using witness
  refine ⟨∏ j, m j,Finset.prod_pos (fun j _ => hm j),fun j hj => ?_⟩
  obtain ⟨s,hs⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ j)
  rw [hs,pow_mul,pow_mul,eq j hj]

private theorem combine_nonzero {B : Type*} [CommRing B] [IsDomain B]
    (a b : B) {n : ℕ} (hn : 0 < n)
    (powers : (∃ k : ℕ, 0 < k ∧ a^k = b^k) → a^n = b^n) (nz : a ≠ 0 ∨ b ≠ 0) :
    (a^n)^2 - a^n*b^n + (b^n)^2 ≠ 0 := by
  intro h
  have cube : (a^n)^3 + (b^n)^3 = 0 := by linear_combination (a^n+b^n)*h
  have six : (a^n)^6 = (b^n)^6 := by linear_combination ((a^n)^3-(b^n)^3)*cube
  have eq := powers ⟨n*6,by omega,by simpa only [pow_mul] using six⟩
  rw [eq] at h
  have zero : (b^n)^2 = 0 := by linear_combination h
  have nz' : a^n ≠ 0 ∨ b^n ≠ 0 := nz.imp (pow_ne_zero _) (pow_ne_zero _)
  rw [eq,or_self] at nz'
  exact pow_ne_zero 2 nz' zero

variable {R σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Two homogeneous basic opens can be replaced, on any given finite set
of points in their union, by a single homogeneous basic open. -/
private theorem combine_basic_opens {S : Set (Proj 𝒜)} (fin : S.Finite)
    {a b : R} {d e : ℕ} (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 e) (hd : 0 < d) (he : 0 < e)
    (cover : ∀ p ∈ S, p ∈ Proj.basicOpen 𝒜 a ∨ p ∈ Proj.basicOpen 𝒜 b) :
    ∃ (f : R) (m : ℕ), f ∈ 𝒜 m ∧ 0 < m ∧ S ⊆ Proj.basicOpen 𝒜 f := by
  classical
  let := fin.fintype
  let P (p : S) := p.val.asHomogeneousIdeal.toIdeal
  have prime (p : S) : (P p).IsPrime := p.val.isPrime
  let u (p : S) := Ideal.Quotient.mk (P p) (a^e)
  let v (p : S) := Ideal.Quotient.mk (P p) (b^d)
  obtain ⟨n,hn,powers⟩ := common_exponent u v
  let x := (a^e)^n
  let y := (b^d)^n
  have hx : x ∈ 𝒜 (n*(e*d)) := by simpa [x,smul_eq_mul] using SetLike.pow_mem_graded n (SetLike.pow_mem_graded e ha)
  have hy : y ∈ 𝒜 (n*(e*d)) := by simpa [y,smul_eq_mul,Nat.mul_comm d e] using SetLike.pow_mem_graded n (SetLike.pow_mem_graded d hb)
  let k := n*(e*d)
  have hk : 0 < k := Nat.mul_pos hn (Nat.mul_pos he hd)
  refine ⟨x^2-x*y+y^2,k+k,?_,by omega,?_⟩
  · exact add_mem (sub_mem (by simpa [sq] using SetLike.mul_mem_graded hx hx)
      (SetLike.mul_mem_graded hx hy)) (by simpa [sq] using SetLike.mul_mem_graded hy hy)
  · intro p hp
    let j : S := ⟨p,hp⟩
    have transfer {r : R} (k : ℕ) (hr : p ∈ Proj.basicOpen 𝒜 r) : Ideal.Quotient.mk (P j) (r^k) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero k (fun heq => hr ((Ideal.Quotient.eq_zero_iff_mem (I := P j)).mp heq))
    have nz : u j ≠ 0 ∨ v j ≠ 0 := (cover p hp).imp (transfer e) (transfer d)
    intro h
    have zero := (Ideal.Quotient.eq_zero_iff_mem (I := P j)).mpr h
    exact combine_nonzero (u j) (v j) hn (powers j) nz (by simpa only [x,y,map_add,map_sub,map_mul,map_pow,u,v] using zero)

/-- Every finite set of points of Proj belongs to a single basic open cut
out by an element of positive degree. -/
theorem projective_finite_points_basic_open {S : Set (Proj 𝒜)} (fin : S.Finite) :
    ∃ (f : R) (m : ℕ), f ∈ 𝒜 m ∧ 0 < m ∧ S ⊆ Proj.basicOpen 𝒜 f := by
  classical
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨0,1,zero_mem _,by decide,Set.empty_subset _⟩
  | @insert p S hp fin ih =>
    obtain ⟨a,d,ha,hd,hS⟩ := ih
    let C := Proj.affineOpenCover 𝒜
    obtain ⟨j,x,hx⟩ := C.openCover.exists_eq p
    have h : p ∈ Proj.basicOpen 𝒜 j.2.val := by
      rw [← Proj.opensRange_awayι 𝒜 _ j.2.property j.1.property]
      exact ⟨x,hx⟩
    apply combine_basic_opens 𝒜 (fin.insert p) ha j.2.property hd j.1.property
    intro t ht
    rcases ht with eq|mem
    · exact Or.inr (eq ▸ h)
    · exact Or.inl (hS mem)

end Resolution.Lipman
