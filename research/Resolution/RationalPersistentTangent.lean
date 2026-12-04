import research.Resolution.PersistentTangentLine
import research.Resolution.UniqueFieldValue

/-! Descent of high-multiplicity tangent directions to a rational point
or a rational line over the perfect base field. -/

noncomputable section
namespace Resolution.Inseparable
open MvPolynomial PointTransform
universe u v
variable {k : Type u} [Field k]
private abbrev P (k : Type*) [Field k] := MvPolynomial (Fin 3) k

private theorem shear_map {K : Type*} [Field K] (φ : k →+* K) (j : Fin 3) (a : Fin 3 → k) (H : P k) :
    shearPoly j (φ ∘ a) (map φ H) = map φ (shearPoly j a H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [shearPoly]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i ih =>
    simp only [map_mul,map_X,ih]
    by_cases ij : i=j <;> simp [shearPoly,ij]

private theorem homogeneous_map_field {K : Type*} [Field K] (φ : k →+* K) (H : P k) {m : ℕ}
    (hom : H.IsHomogeneous m) : (map φ H).IsHomogeneous m := by
  intro d nz
  apply hom
  intro z
  exact nz (by rw [coeff_map,z,map_zero])

private theorem degree_shear_map {K : Type*} [Field K] (φ : k →+* K) (j : Fin 3) (a : Fin 3 → k) (H : P k) :
    (shearPoly j (φ ∘ a) (map φ H)).degreeOf j = (shearPoly j a H).degreeOf j := by
  rw [shear_map,degreeOf_def,degreeOf_def,degrees_map_of_injective _ φ.injective]

private def UniqueCandidate (H : P k) (r : ℕ) : Prop :=
  ∀ (L : Type v) [Field L] (π : k →+* L) (j l : Fin 3) (a b : Fin 3 → L),
    (shearPoly j a (map π H)).degreeOf j ≤ r → (shearPoly l b (map π H)).degreeOf l ≤ r →
      ∃ c : L, direction l b = c • direction j a

private theorem unique_direction_rational (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (H : P k) {r : ℕ} (unique : UniqueCandidate.{u,v} H r)
    {K : Type v} [Field K] (φ : k →+* K) (j : Fin 3) (a : Fin 3 → K)
    (small : (shearPoly j a (map φ H)).degreeOf j ≤ r) :
    ∃ b : Fin 3 → k, (∀ i, direction j a i = φ (direction j b i)) ∧
      (shearPoly j b H).degreeOf j ≤ r := by
  let : Algebra k K := φ.toAlgebra
  have rational (i : Fin 3) : direction j a i ∈ φ.range := by
    apply scalar_of_unique_embeddings p
    intro L _ f g agree
    have compat : f.comp φ = g.comp φ := agree
    let π := f.comp φ
    have d₁ : (shearPoly j (f ∘ a) (map π H)).degreeOf j ≤ r := by
      rw [show map π H = map f (map φ H) from (map_map φ f H).symm,degree_shear_map]
      exact small
    have d₂ : (shearPoly j (g ∘ a) (map π H)).degreeOf j ≤ r := by
      rw [show map π H = map g (map φ H) from (congrArg (fun τ : k →+* L => map τ H) compat).trans (map_map φ g H).symm,degree_shear_map]
      exact small
    obtain ⟨c,eq⟩ := unique L π j j (f ∘ a) (g ∘ a) d₁ d₂
    have one : c=1 := by simpa [direction] using (congrFun eq j).symm
    rw [one,one_smul] at eq
    by_cases ij : i=j
    · simp [ij,direction]
    · simpa [direction,ij] using (congrFun eq i).symm
  choose b hb using rational
  have value (i : Fin 3) : φ (b i) = direction j a i := hb i
  have same : shearPoly j (φ ∘ b) = shearPoly j a := by
    unfold shearPoly
    congr 1
    funext i
    by_cases ij : i=j <;> simp [ij,value,direction]
  refine ⟨b,fun i => ?_,?_⟩
  · by_cases ij : i=j <;> simp [direction,ij,value]
  · rwa [← degree_shear_map φ j b H,same]

/-- A geometric candidate at any field-valued point is rational over k.
It is enough to impose geometric squarefreeness on the plane tangent
polynomial, and no algebraicity assumption on K is needed. -/
theorem squarefree_tangent_direction_rational (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (H : P k) {m r : ℕ} (hom : H.IsHomogeneous m) (gap : 2*r+2 ≤ m)
    (geo : ∀ (L : Type v) [Field L] (π : k →+* L), Squarefree (map π H))
    {K : Type v} [Field K] (φ : k →+* K) (j : Fin 3) (a : Fin 3 → K)
    (small : (shearPoly j a (map φ H)).degreeOf j ≤ r) :
    ∃ b : Fin 3 → k, (∀ i, direction j a i = φ (direction j b i)) ∧
      (shearPoly j b H).degreeOf j ≤ r := by
  apply unique_direction_rational p H _ φ j a small
  intro L _ π i l b c
  exact squarefree_tangent_unique_direction _ (homogeneous_map_field π H hom) (geo L π) gap i l b c

/-- A single rational projective point contains all persistent geometric
directions once one such direction exists. -/
theorem nondivisible_squarefree_rational_point (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (h : TernarySeries k) {m n r : ℕ} (ord : h.order=m) (split : m=n+r) (off : ¬p ∣ r) (gap : 2*r+2 ≤ m)
    (geo : ∀ (L : Type v) [Field L] (π : k →+* L), Squarefree (map π (initialPolynomial h)))
    {K : Type v} [Field K] [CharP K p] [PerfectField K] (φ : k →+* K)
    (j : Fin 3) (a : Fin 3 → K) (g t : TernarySeries K)
    (pull : MvPowerSeries.subst (pointVariable j a) (MvPowerSeries.map φ h) = MvPowerSeries.X j^n*(g+t^p))
    (keep : (m : ℕ∞) ≤ (prepared p g).order) :
    ∃ b : Fin 3 → k, (∀ i, direction j a i = φ (direction j b i)) ∧
      ∀ (L : Type v) [Field L] [CharP L p] [PerfectField L] (π : k →+* L) (l : Fin 3)
        (v : Fin 3 → L) (g' t' : TernarySeries L),
        MvPowerSeries.subst (pointVariable l v) (MvPowerSeries.map π h) = MvPowerSeries.X l^n*(g'+t'^p) →
        (m : ℕ∞) ≤ (prepared p g').order → ∃ c : L, direction l v = c • (π ∘ direction j b) := by
  let H := initialPolynomial h
  have candidate {L : Type v} [Field L] [CharP L p] [PerfectField L] (π : k →+* L) (l : Fin 3)
      (v : Fin 3 → L) (G T : TernarySeries L)
      (eq : MvPowerSeries.subst (pointVariable l v) (MvPowerSeries.map π h) = MvPowerSeries.X l^n*(G+T^p))
      (persist : (m : ℕ∞) ≤ (prepared p G).order) : (shearPoly l v (map π H)).degreeOf l ≤ r := by
    have val := nondivisible_persistent_degree p split off l v _ G T ((order_map_field π h).trans ord) eq persist
    rwa [initialPolynomial_map_field] at val
  have hom := initialPolynomial_homogeneous h ord
  obtain ⟨b,values,degree⟩ := squarefree_tangent_direction_rational p H hom gap geo φ j a (candidate φ j a g t pull keep)
  refine ⟨b,values,fun L _ _ _ π l v G T eq persist => ?_⟩
  have base : (shearPoly j (π ∘ b) (map π H)).degreeOf j ≤ r := (degree_shear_map π j b H) ▸ degree
  obtain ⟨c,unique⟩ := squarefree_tangent_unique_direction _ (homogeneous_map_field π H hom) (geo L π)
    gap j l (π ∘ b) v base (candidate π l v G T eq persist)
  have comm : direction j (π ∘ b) = π ∘ direction j b := by
    funext i; by_cases ij : i=j <;> simp [direction,ij]
  exact ⟨c,comm ▸ unique⟩

open Matrix
open scoped Matrix

private theorem map_direction {K L : Type*} [Field K] [Field L] (f : K →+* L) (j : Fin 3) (a : Fin 3 → K) :
    direction j (f ∘ a) = f ∘ direction j a := by
  funext i; by_cases ij : i=j <;> simp [direction,ij]

private theorem map_cross {K L : Type*} [Field K] [Field L] (f : K →+* L) (v w : Fin 3 → K) :
    (f ∘ v) ⨯₃ (f ∘ w) = f ∘ (v ⨯₃ w) := by
  ext t; fin_cases t <;> simp [cross_apply,Function.comp_def]

private theorem candidate_map {K L : Type*} [Field K] [Field L] {H : P k} (φ : k →+* K)
    (f : K →+* L) (i : Fin 3) (a : Fin 3 → K) {r : ℕ} (low : (shearPoly i a (map φ H)).degreeOf i ≤ r) :
    (shearPoly i (f ∘ a) (map (f.comp φ) H)).degreeOf i ≤ r := by
  rw [← MvPolynomial.map_map,degree_shear_map]; exact low

/-- If there are two distinct high-multiplicity directions, their joining
line is defined over the original perfect field and contains every
candidate over every extension. In particular this holds without a
squarefreeness hypothesis when the original order is at least 2p and
the nonzero remainder r is taken modulo p. -/
theorem rational_line_of_two_candidates (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (H : P k) {m r : ℕ} (hom : H.IsHomogeneous m) (non : H ≠ 0) (gap : 3*r < m)
    {K : Type v} [Field K] (φ : k →+* K) (i j : Fin 3) (a b : Fin 3 → K)
    (first : (shearPoly i a (map φ H)).degreeOf i ≤ r)
    (second : (shearPoly j b (map φ H)).degreeOf j ≤ r)
    (ind : LinearIndependent K ![direction i a,direction j b]) :
    ∃ N : Fin 3 → k, N ≠ 0 ∧
      ∀ (L : Type v) [Field L] (π : k →+* L) (l : Fin 3) (t : Fin 3 → L),
        (shearPoly l t (map π H)).degreeOf l ≤ r → direction l t ⬝ᵥ (π ∘ N) = 0 := by
  let V := direction i a
  let W := direction j b
  let U := V ⨯₃ W
  obtain ⟨o,uo⟩ := Function.ne_iff.mp (crossProduct_ne_zero_iff_linearIndependent.mpr ind)
  change U o ≠ 0 at uo
  have zero {L E : Type v} [Field L] [Field E] (π : k →+* L) (f : K →+* E) (g : L →+* E)
      (base : f.comp φ=g.comp π) (l : Fin 3) (t : Fin 3 → L) (low : (shearPoly l t (map π H)).degreeOf l ≤ r) :
      (g ∘ direction l t) ⬝ᵥ (f ∘ U) = 0 := by
    have third := candidate_map π g l t low
    rw [← base] at third
    have live : map (f.comp φ) H ≠ 0 := fun z => non (map_injective _ (f.comp φ).injective (z.trans (map_zero _).symm))
    have cut := candidate_triple_product _ (homogeneous_map_field (f.comp φ) H hom) live gap i j l (f ∘ a) (f ∘ b) (g ∘ t)
      (candidate_map φ f i a first) (candidate_map φ f j b second) third
    simpa only [map_direction,map_cross] using cut
  let : Algebra k K := φ.toAlgebra
  have rational (t : Fin 3) : U t / U o ∈ φ.range := by
    apply scalar_of_unique_embeddings p
    intro E _ f g base
    have v0 := zero φ f g base i a first
    have w0 := zero φ f g base j b second
    have cr : (g ∘ U) ⨯₃ (f ∘ U) = 0 := by
      rw [show g ∘ U = (g ∘ V) ⨯₃ (g ∘ W) from (map_cross g V W).symm,
        cross_cross_eq_smul_sub_smul,v0,w0,zero_smul,zero_smul,sub_zero]
    have nu : (g ∘ U) ≠ 0 := fun eq => uo (g.injective ((congrFun eq o).trans g.map_zero.symm))
    have dep : ¬ LinearIndependent E ![g ∘ U,f ∘ U] := fun yes => crossProduct_ne_zero_iff_linearIndependent.mpr yes cr
    rw [LinearIndependent.pair_iff' nu] at dep
    push Not at dep
    obtain ⟨c,hc⟩ := dep
    have ratio (s : Fin 3) : f (U s) = c*g (U s) := (congrFun hc s).symm
    rw [map_div₀,map_div₀,div_eq_div_iff ((map_ne_zero f).mpr uo) ((map_ne_zero g).mpr uo)]
    rw [ratio,ratio]; ring
  choose N hN using rational
  have normalize (i : Fin 3) : φ (N i) = U i/U o := hN i
  refine ⟨N,fun eq => ?_,fun L _ π l t low => ?_⟩
  · have atO := normalize o
    rw [eq,Pi.zero_apply,map_zero,div_self uo] at atO
    exact zero_ne_one atO
  obtain ⟨E,field,f,g,base⟩ := common_field_embeddings φ π
  have z := zero π f g base l t low
  have scale : f ∘ U = f (U o) • (g ∘ (π ∘ N)) := by
    funext s
    change f (U s) = f (U o)*g (π (N s))
    have atN : f (φ (N s)) = g (π (N s)) := RingHom.congr_fun base _
    rw [← atN,normalize,map_div₀]
    field_simp [show f (U o) ≠ 0 from (map_ne_zero f).mpr uo]
  rw [scale,dotProduct_smul,smul_eq_mul,mul_eq_zero] at z
  have eq := z.resolve_left ((map_ne_zero f).mpr uo)
  exact g.injective ((g.map_dotProduct _ _).trans (eq.trans g.map_zero.symm))

/-- A single base-field projective line contains every geometric
direction whose tangent multiplicity is at least m-r when m>3r.
This includes tangents having repeated components. -/
theorem high_multiplicity_directions_on_rational_line (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (H : P k) {m r : ℕ} (hom : H.IsHomogeneous m) (non : H ≠ 0) (gap : 3*r < m) :
    ∃ N : Fin 3 → k, N ≠ 0 ∧
      ∀ (L : Type v) [Field L] (π : k →+* L) (l : Fin 3) (t : Fin 3 → L),
        (shearPoly l t (map π H)).degreeOf l ≤ r → direction l t ⬝ᵥ (π ∘ N) = 0 := by
  classical
  by_cases pair : ∃ (K : Type v) (_ : Field K) (φ : k →+* K) (i j : Fin 3) (a b : Fin 3 → K),
      (shearPoly i a (map φ H)).degreeOf i ≤ r ∧ (shearPoly j b (map φ H)).degreeOf j ≤ r ∧
      LinearIndependent K ![direction i a,direction j b]
  · obtain ⟨K,_,φ,i,j,a,b,first,second,ind⟩ := pair
    exact rational_line_of_two_candidates p H hom non gap φ i j a b first second ind
  have unique : UniqueCandidate.{u,v} H r := by
    intro K _ φ i j a b first second
    have dep : ¬ LinearIndependent K ![direction i a,direction j b] := fun ind =>
      pair ⟨K,_,φ,i,j,a,b,first,second,ind⟩
    have nv : direction i a ≠ 0 := fun z => (one_ne_zero : (1:K) ≠ 0) (by simpa [direction] using congrFun z i)
    rw [LinearIndependent.pair_iff' nv] at dep
    push Not at dep
    obtain ⟨c,eq⟩ := dep
    exact ⟨c,eq.symm⟩
  by_cases any : ∃ (K : Type v) (_ : Field K) (φ : k →+* K) (j : Fin 3) (a : Fin 3 → K),
      (shearPoly j a (map φ H)).degreeOf j ≤ r
  · obtain ⟨K,_,φ,j,a,small⟩ := any
    obtain ⟨b,_,base⟩ := unique_direction_rational p H unique φ j a small
    obtain ⟨i,ij⟩ : ∃ i : Fin 3, i ≠ j := exists_ne j
    let N : Fin 3 → k := Pi.single i 1 - Pi.single j (direction j b i)
    have atI : N i = 1 := by simp [N,ij]
    have nonzero : N ≠ 0 := fun z => (one_ne_zero : (1:k) ≠ 0) (atI.symm.trans (congrFun z i))
    have perp : direction j b ⬝ᵥ N = 0 := by
      simp [N,dotProduct_sub,dotProduct_single,direction]
    refine ⟨N,nonzero,fun L _ π l t low => ?_⟩
    have base' : (shearPoly j (π ∘ b) (map π H)).degreeOf j ≤ r := (degree_shear_map π j b H) ▸ base
    obtain ⟨c,eq⟩ := unique L π j l (π ∘ b) t base' low
    rw [eq,map_direction,smul_dotProduct,← π.map_dotProduct,perp,map_zero,smul_zero]
  · let N : Fin 3 → k := fun _ => 1
    exact ⟨N,fun z => (one_ne_zero : (1:k) ≠ 0) (congrFun z 0),fun K _ φ j a small =>
      (any ⟨K,_,φ,j,a,small⟩).elim⟩

/-- When the old coefficient order is at least 2p and has nonzero
remainder modulo p, every weighted point chart off one rational line
strictly lowers it. The same line works after all perfect field extensions
and all p-th power changes of ordinate. -/
theorem high_order_nondivisible_point_line (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    {m q r : ℕ} (split : m=q*p+r) (qbig : 2 ≤ q) (pos : 0<r) (rem : r<p)
    (h : TernarySeries k) (ord : h.order=m) :
    ∃ N : Fin 3 → k, N ≠ 0 ∧
      ∀ (K : Type v) [Field K] [CharP K p] [PerfectField K] (φ : k →+* K)
        (j : Fin 3) (a : Fin 3 → K), ∃ g : TernarySeries K,
        MvPowerSeries.subst (pointVariable j a) (MvPowerSeries.map φ h) = MvPowerSeries.X j^(q*p)*g ∧
        (∀ t : TernarySeries K, (prepared p (g+t^p)).order < m ∨ direction j a ⬝ᵥ (φ ∘ N) = 0) := by
  have live : initialPolynomial h ≠ 0 := by
    obtain ⟨⟨d,nz,deg⟩,_⟩ := MvPowerSeries.order_eq_nat.mp ord
    intro z
    apply nz
    simpa only [coeff_initialPolynomial,ord,ENat.toNat_natCast,if_pos deg,MvPolynomial.coeff_zero]
      using congrArg (MvPolynomial.coeff d) z
  have gap : 3*r < m := by have hq := Nat.mul_le_mul_right p qbig; omega
  obtain ⟨N,non,all⟩ := high_multiplicity_directions_on_rational_line.{u,v} p _ (initialPolynomial_homogeneous h ord) live gap
  refine ⟨N,non,fun K _ _ _ φ j a => ?_⟩
  have order := (order_map_field φ h).trans ord
  have bound : ((q*p : ℕ) : ℕ∞) ≤ (MvPowerSeries.map φ h).order := by
    rw [order]; exact_mod_cast (show q*p ≤ m by omega)
  obtain ⟨g,div⟩ := exists_point_transform j a (MvPowerSeries.map φ h) (q*p) bound
  refine ⟨g,div,fun t => or_iff_not_imp_left.mpr fun keep => all K φ j a ?_⟩
  have clean : prepared p (g+t^p) = prepared p g := by
    simpa only [add_sub_cancel_right] using (prepared_translate p (g+t^p) t).symm
  rw [clean] at keep
  have eq : MvPowerSeries.subst (pointVariable j a) (MvPowerSeries.map φ h) =
      MvPowerSeries.X j^(q*p)*(g+0^p) := by simpa [(Fact.out : p.Prime).ne_zero] using div
  have val := nondivisible_persistent_degree p split (Nat.not_dvd_of_pos_of_lt pos rem) j a _ g 0
    order eq (le_of_not_gt keep)
  rwa [initialPolynomial_map_field] at val

end Resolution.Inseparable
