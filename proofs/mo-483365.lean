-- Credit: @lastguru-net
import OMAStatements.S_mo_483365
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
For the rank-one real form q(x) = x₀², the products of two vectors are not
closed. The affine line 1 + (t e₀ + e₁)e₂ consists of such products for t ≠ 0,
but its point at t = 0 is not a two-vector product.
-/

open Filter Set
open scoped Topology

namespace OMA.Clifford483365

open CliffordAlgebra

private abbrev V := Fin 3 → ℝ
private abbrev q : QuadraticForm ℝ V := QuadraticMap.proj 0 0
private abbrev C := CliffordAlgebra q
private abbrev e (i : Fin 3) : V := Pi.single i 1
private abbrev coord (i : Fin 3) : V →ₗ[ℝ] ℝ := LinearMap.proj i

/-- Kill both radical directions and send e₀ to 1. -/
private noncomputable def axis : C →ₐ[ℝ] ℝ :=
  CliffordAlgebra.lift q ⟨coord 0, fun u => by simp [QuadraticMap.proj_apply]⟩

private theorem axis_ι (u : V) : axis (ι q u) = u 0 := by
  exact CliffordAlgebra.lift_ι_apply (Q := q) (A := ℝ) (coord 0)
    (fun m => by simp [QuadraticMap.proj_apply]) u

/-- Two contractions recover the ordered two-by-two minor of a two-vector product. -/
private noncomputable def minor (i j : Fin 3) (z : C) : ℝ :=
  axis (contractLeft (coord j) (contractLeft (coord i) z))

private theorem minor_add (i j : Fin 3) (x y : C) :
    minor i j (x+y) = minor i j x + minor i j y := by
  simp [minor]

private theorem minor_one (i j : Fin 3) : minor i j 1 = 0 := by
  simp [minor]

private theorem minor_product (i j : Fin 3) (u v : V) :
    minor i j (ι q u * ι q v) = u i * v j - u j * v i := by
  simp only [minor, contractLeft_ι_mul, contractLeft_ι, map_sub, map_smul,
    contractLeft_mul_algebraMap, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, smul_eq_mul, LinearMap.proj_apply]

private noncomputable def line (t : ℝ) : C :=
  1 + ι q (t • e 0 + e 1) * ι q (e 2)

private theorem line_product {t : ℝ} (ht : t ≠ 0) :
    ∃ vectors : List V, vectors.length = 2 ∧ OMA.S_mo_483365.vectorProduct q vectors = line t := by
  let u : V := t • e 0 + e 1
  refine ⟨[u, e 2 + (t*t)⁻¹ • u], rfl, ?_⟩
  have hu : q u = t*t := by simp [u, QuadraticMap.proj_apply, Pi.single_eq_of_ne]
  simp only [OMA.S_mo_483365.vectorProduct, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, map_add, map_smul, mul_add, mul_smul_comm, ι_sq_scalar, hu,
    Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ (mul_ne_zero ht ht), one_smul]
  exact add_comm _ _

private theorem line_zero_not_product :
    ¬ ∃ vectors : List V, vectors.length = 2 ∧ OMA.S_mo_483365.vectorProduct q vectors = line 0 := by
  rintro ⟨vectors, hlen, heq⟩
  obtain ⟨u, v, rfl⟩ : ∃ u v : V, vectors = [u,v] := by
    rcases vectors with _ | ⟨u, _ | ⟨v, _ | ⟨w, ws⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨u,v,rfl⟩
    · simp at hlen
  have h : ι q u * ι q v = 1 + ι q (e 1) * ι q (e 2) := by
    simpa [OMA.S_mo_483365.vectorProduct,line] using heq
  have scalar : u 0 * v 0 = 1 := by
    simpa [map_mul, map_add, axis_ι, Pi.single_eq_of_ne] using congrArg axis h
  have minorEq (i j : Fin 3) :
      u i * v j - u j * v i = e 1 i * e 2 j - e 1 j * e 2 i := by
    simpa only [minor_add, minor_product, minor_one, zero_add] using congrArg (minor i j) h
  have m₀₁ : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [Pi.single_eq_of_ne] using minorEq 0 1
  have m₀₂ : u 0 * v 2 - u 2 * v 0 = 0 := by simpa [Pi.single_eq_of_ne] using minorEq 0 2
  have m₁₂ : u 1 * v 2 - u 2 * v 1 = 1 := by simpa [Pi.single_eq_of_ne] using minorEq 1 2
  have hu : u 0 = 0 := by linear_combination u 1 * m₀₂ - u 2 * m₀₁ - u 0 * m₁₂
  rw [hu,zero_mul] at scalar
  norm_num at scalar

private theorem continuous_coords_line {n : ℕ} (b : Module.Basis (Fin n) ℝ C) :
    Continuous (fun t : ℝ => fun i : Fin n => b.repr (line t) i) := by
  have hl (t : ℝ) : line t = line 0 + t • (ι q (e 0) * ι q (e 2)) := by
    simp [line, add_mul, add_assoc, add_comm]
  apply continuous_pi
  intro i
  have hh : (fun t : ℝ => b.repr (line t) i) =
      fun t : ℝ => b.repr (line 0) i + t * b.repr (ι q (e 0) * ι q (e 2)) i := by
    funext t
    conv_lhs => rw [hl t]
    simp
  rw [hh]
  exact continuous_const.add (continuous_id.mul continuous_const)

private theorem noEquations : ¬ (type_of% @OMA.S_mo_483365.main) := by
  classical
  intro h
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let b := ((Pi.basisFun ℝ (Fin 3)).ExteriorAlgebra.map (CliffordAlgebra.equivExterior q).symm).reindex
      (Fintype.equivFin (Finset (Fin 3)))
  obtain ⟨equations, he⟩ := h ℝ V q _ 2 b (by decide)
  apply line_zero_not_product
  apply (he (line 0)).mp
  intro p hp
  let g (t : ℝ) := MvPolynomial.eval (fun i => b.repr (line t) i) p
  have hg : Continuous g := (MvPolynomial.continuous_eval p).comp (continuous_coords_line b)
  have heq : g =ᶠ[𝓝[≠] (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht
    exact (he (line t)).mpr (line_product (by simpa using ht)) p hp
  exact tendsto_nhds_unique ((hg.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' heq.symm)

end OMA.Clifford483365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483365.main) :=
  OMA.Clifford483365.noEquations
