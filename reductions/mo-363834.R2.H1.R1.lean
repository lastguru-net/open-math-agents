import OMAReductions.R_mo_363834_R2

-- Reduction mo-363834.R2.H1.R1 of Sun's prime-order case.
-- Credit: @lastguru-net

/-!
For odd sizes we traverse a star in the sorted residues. A primitive root
handles a single missing residue. In the remaining cases the alternating
path construction imposes constraints on every ordered pair of holes.

For n labels and h missing residues we bound the prime in two ways.
A determinant of pair-sum relations gives the sparse bound. Following
the forced ratios between holes around a cycle gives the dense bound.
Reversing the ordered pair of holes eliminates three missing residues.
At five missing residues, the two ordered pairs (0,4) and (4,0) force
four distinct labels. A finite divisibility certificate rules out a fifth.

We also show that every pair sum would have to repeat. The two remaining
cases normalize two elements of the smaller side to zero and one.
-/

namespace SunPrime
open Matrix Finset
private theorem row_bound_real {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (h : ∀ i, ∑ j, (X i j)^2 ≤ d i) :
    X.det ^ 2 ≤ ∏ i, d i := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
    ⟨by rw [finrank_euclideanSpace, Fintype.card_fin]⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i => WithLp.toLp 2 (fun j => X i j)
  have he : b.toBasis.toMatrix v = X.transpose := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp [b, v]
  have hv := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust' b, Module.Basis.det_apply, he,
    det_transpose] at hv
  have hn (i : Fin n) : ‖v i‖ ^ 2 ≤ d i := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact h i
  calc
    X.det ^ 2 = |X.det| ^ 2 := (sq_abs _).symm
    _ ≤ (∏ i, ‖v i‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    _ = ∏ i, ‖v i‖ ^ 2 := (prod_pow ..).symm
    _ ≤ ∏ i, d i := prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => hn i)

/-- Hadamard's inequality with an individual squared norm bound for each row. -/
private theorem row_bound {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (d : ι → ℕ) (h : ∀ i, ∑ j, (M i j)^2 ≤ (d i : ℤ)) :
    M.det.natAbs ^ 2 ≤ ∏ i, d i := by
  let e := (Fintype.equivFin ι).symm
  let X : Matrix ι ι ℝ := M.map (fun x : ℤ => (x : ℝ))
  have hr := row_bound_real (X.submatrix e e) (fun i => (d (e i) : ℝ)) (by
    intro i
    change ∑ j, (M (e i) (e j) : ℝ)^2 ≤ (d (e i) : ℝ)
    rw [e.sum_comp (fun j => (M (e i) j : ℝ)^2)]
    exact_mod_cast h (e i))
  rw [det_submatrix_equiv_self, e.prod_comp (fun i => (d i : ℝ))] at hr
  unfold X at hr
  rw [← Int.cast_det] at hr
  have h' : M.det ^ 2 ≤ (∏ i, (d i : ℤ)) := by exact_mod_cast hr
  rw [← sq_abs, ← Int.natCast_natAbs] at h'
  exact_mod_cast h'

/-- For rows of sum zero and one distinguished coordinate row, filling
the latter with ones multiplies the determinant by the matrix size. -/
private theorem det_ones_row {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (i : ι) (hi : ∀ j, M i j = if i = j then 1 else 0)
    (h : ∀ k, k ≠ i → (∑ j, M k j) = 0) :
    (M.updateRow i (fun _ => 1)).det = (Fintype.card ι : ℤ) * M.det := by
  let u : ι → ℤ := fun _ => 1
  have hc (j : ι) : M.adjugate j i = M.det := by
    have he : M.adjugate *ᵥ (M *ᵥ u) = M.det • u := by
      rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    have hj := congrFun he j
    change (∑ k, M.adjugate j k * (M *ᵥ u) k) = M.det * 1 at hj
    have hui : (M *ᵥ u) i = 1 := by simp [mulVec,dotProduct,u,hi]
    rw [sum_eq_single i, hui,mul_one,mul_one] at hj
    · exact hj
    · intro k _ hki
      simp [mulVec,dotProduct,u,h k hki]
    · simp
  rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,
    ← adjugate_transpose,mulVec_transpose]
  simp [vecMul,dotProduct,hc]

/-- Hadamard's inequality gains a factor of the matrix size by filling
the distinguished row with ones before taking its Euclidean norm. -/
theorem volume {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (i : ι) (hi : ∀ j, M i j = if i = j then 1 else 0)
    (h : ∀ k, k ≠ i → (∑ j, M k j) = 0 ∧ (∑ j, M k j ^ 2) ≤ 4) :
    Fintype.card ι * M.det.natAbs ^ 2 ≤ 4 ^ (Fintype.card ι - 1) := by
  let d (k : ι) := if k = i then Fintype.card ι else 4
  have hd : ∏ k, d k = Fintype.card ι * 4 ^ (Fintype.card ι - 1) := by
    rw [← mul_prod_erase _ d (mem_univ i)]
    have he : ∏ k ∈ univ.erase i, d k = ∏ _k ∈ univ.erase i, (4 : ℕ) :=
      prod_congr rfl fun k hk => if_neg (mem_erase.mp hk).1
    rw [he,prod_const,card_erase_of_mem (mem_univ i),card_univ]
    simp [d]
  have hb := row_bound (M.updateRow i (fun _ => 1)) d (by
    intro k
    by_cases hki : k = i
    · subst k
      simp [d,Matrix.updateRow_self]
    · rw [Matrix.updateRow_ne hki]
      simpa only [d,if_neg hki,Nat.cast_ofNat] using (h k hki).2)
  rw [det_ones_row M i hi (fun k hk => (h k hk).1),Int.natAbs_mul,
    Int.natAbs_natCast,mul_pow, sq (Fintype.card ι),mul_assoc, hd] at hb
  exact Nat.le_of_mul_le_mul_left hb (Fintype.card_pos_iff.mpr ⟨i⟩)

end SunPrime

namespace SunPrime
open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]


private theorem base_unit (a : ι) :
    ∃ B : Matrix ι ι ℤ, B.det ≠ 0 ∧ ∀ i, B i = (if i = a then (Pi.single a (1 : ℤ)) else Pi.single i 1 - Pi.single a 1 : ι → ℤ) := by
  let c : ι → ℤ := fun i => if i = a then 1 else -1
  refine ⟨(1 : Matrix ι ι ℤ).updateCol a c, ?_, ?_⟩
  · rw [← cramer_apply, cramer_eq_adjugate_mulVec, adjugate_one, one_mulVec]
    simp [c]
  · intro i
    ext j
    rw [updateCol_apply, one_apply]
    by_cases h : i = a
    · subst i
      by_cases hj : j = a <;> simp [c, hj]; exact Ne.symm hj
    · by_cases hj : j = a
      · subst j
        simp [c, h, Ne.symm h]
      · simp [c, h, hj, Pi.single_apply, eq_comm]

theorem max_rows {ι : Type} [Fintype ι] [DecidableEq ι] (P : (ι → ℤ) → Prop) (a : ι) :
    ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧
      (∀ i, P (M i) ∨ M i = (if i = a then (Pi.single a (1 : ℤ)) else Pi.single i 1 - Pi.single a 1 : ι → ℤ)) ∧
      ∀ i, ¬ P (M i) → ∀ w, P w → (M.updateRow i w).det = 0 := by
  classical
  let bad (M : Matrix ι ι ℤ) := Finset.univ.filter (fun i => ¬ P (M i))
  have mem_bad (M : Matrix ι ι ℤ) (i : ι) : i ∈ bad M ↔ ¬ P (M i) := by
    simp [bad]
  let valid (M : Matrix ι ι ℤ) :=
    M.det ≠ 0 ∧ ∀ i, P (M i) ∨ M i = (if i = a then (Pi.single a (1 : ℤ)) else Pi.single i 1 - Pi.single a 1 : ι → ℤ)
  have H (M : Matrix ι ι ℤ) (hM : valid M) :
      ∃ N : Matrix ι ι ℤ, valid N ∧
        ∀ i, ¬ P (N i) → ∀ w, P w → (N.updateRow i w).det = 0 := by
    induction hn : (bad M).card using Nat.strong_induction_on generalizing M with
    | h n ih =>
      by_cases done : ∀ i, ¬ P (M i) → ∀ w, P w → (M.updateRow i w).det = 0
      · exact ⟨M,hM,done⟩
      push Not at done
      obtain ⟨i,hi,w,hw,hdet⟩ := done
      let U := M.updateRow i w
      have hui : P (U i) := by simpa only [U,Matrix.updateRow_self] using hw
      have hu (j : ι) (hji : j ≠ i) : U j = M j := Matrix.updateRow_ne hji
      have hv : valid U := by
        refine ⟨hdet,fun j => ?_⟩
        by_cases hji : j = i
        · exact .inl (hji.symm ▸ hui)
        · rw [hu j hji]
          exact hM.2 j
      have hsub : bad U ⊆ bad M := by
        intro j hj
        rw [mem_bad] at hj ⊢
        have hji : j ≠ i := fun e => hj (e.symm ▸ hui)
        rwa [hu j hji] at hj
      have hlt : (bad U).card < n := by
        rw [← hn]
        exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
          ⟨i,(mem_bad M i).mpr hi,fun h => (mem_bad U i).mp h hui⟩)
      exact ih _ hlt U hv rfl
  obtain ⟨B,hB,hbase⟩ := base_unit a
  obtain ⟨M,hM,hmax⟩ := H B ⟨hB,fun i => Or.inr (hbase i)⟩
  exact ⟨M,hM.1,hM.2,hmax⟩

private theorem base_other {a i : ι} (h : i ≠ a) :
    (∑ j, (if i = a then (Pi.single a (1 : ℤ)) else Pi.single i 1 - Pi.single a 1 : ι → ℤ) j) = 0 ∧ (∑ j, (if i = a then (Pi.single a (1 : ℤ)) else Pi.single i 1 - Pi.single a 1 : ι → ℤ) j ^ 2) ≤ 4 := by
  have H (j : ι) : (if i = a then (Pi.single a (1 : ℤ)) else Pi.single i 1 - Pi.single a 1 : ι → ℤ) j ^ 2 = (if j = i then 1 else 0 : ℤ) + (if j = a then 1 else 0 : ℤ) := by
    by_cases hj : j = i
    · subst j
      simp [h]
    · by_cases hh : j = a
      · subst j
        simp [h, Ne.symm h]
      · simp [h, hj, hh]
  constructor
  · simp [h, Pi.single_apply, sum_sub_distrib]
  · simp only [H, sum_add_distrib]
    simp

theorem bounded_lift {p : ℕ} (a : ι) (z : ι → ℤ) (P : (ι → ℤ) → Prop)
    (hP : ∀ w, P w → (∑ j, w j) = 0 ∧ (∑ j, w j ^ 2) ≤ 4)
    (hz : ∀ w, P w → ((w ⬝ᵥ z : ℤ) : ZMod p) = 0) :
    ∃ d : ℤ, d ≠ 0 ∧ Fintype.card ι * d.natAbs ^ 2 ≤ 4 ^ (Fintype.card ι - 1) ∧
      ∃ v : ι → ℤ, (∀ j, (v j : ZMod p) = (d : ZMod p) * z j) ∧
      ∀ w, P w → w ⬝ᵥ v = 0 := by
  classical
  obtain ⟨M,hd,hr,hm⟩ := max_rows P a
  have hh (i : ι) (hi : i ≠ a) :
      (∑ j, M i j) = 0 ∧ (∑ j, M i j ^ 2) ≤ 4 := by
    rcases hr i with h | h
    · exact hP _ h
    rw [h]
    exact base_other hi
  have ha : M a = (if a = a then (Pi.single a (1 : ℤ)) else Pi.single a 1 - Pi.single a 1 : ι → ℤ) := by
    refine (hr a).resolve_left ?_
    intro h
    let u : ι → ℤ := fun _ => 1
    have hu : M *ᵥ u = 0 := by
      ext i
      change ∑ j, M i j * 1 = 0
      simp only [mul_one]
      by_cases hi : i = a
      · subst i; exact (hP _ h).1
      · exact (hh i hi).1
    have hh' : M.adjugate *ᵥ (M *ᵥ u) = M.det • u := by
      rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    rw [hu,mulVec_zero] at hh'
    exact hd (by simpa [u] using (congrFun hh' a).symm)
  have bd := volume M a (by intro j; rw [ha]; simp [Pi.single_apply,eq_comm]) hh
  let b (i : ι) := if P (M i) then (0 : ℤ) else (M *ᵥ z) i
  refine ⟨M.det,hd,bd,M.adjugate *ᵥ b,?_,?_⟩
  · have hb (i : ι) : (b i : ZMod p) = ((M *ᵥ z) i : ZMod p) := by
      unfold b
      split
      · next h => rw [Int.cast_zero]; exact (hz _ h).symm
      · rfl
    intro j
    have e : M.adjugate *ᵥ (M *ᵥ z) = M.det • z := by
      rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    calc
      _ = ((M.adjugate *ᵥ (M *ᵥ z)) j : ZMod p) := by
        change ((∑ i, M.adjugate j i * b i : ℤ) : ZMod p) =
          ((∑ i, M.adjugate j i * (M *ᵥ z) i : ℤ) : ZMod p)
        simp only [Int.cast_sum, Int.cast_mul, hb]
      _ = _ := by rw [e]; simp
  · intro w hw
    rw [dotProduct_mulVec]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : P (M i)
    · simp [b,h]
    have hdet := hm i h w hw
    rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,
        ← adjugate_transpose,mulVec_transpose] at hdet
    rw [hdet,zero_mul]

end SunPrime

namespace SunPrime
open Matrix Finset


private theorem eqn {ι : Type} [Fintype ι] [DecidableEq ι] (a b c d : ι) (v : ι → ℤ) :
    (Pi.single a (1 : ℤ) + Pi.single b 1 - Pi.single c 1 - Pi.single d 1 : _ → ℤ) ⬝ᵥ v = v a + v b - v c - v d := by
  simp [sub_dotProduct,add_dotProduct,single_dotProduct]

private theorem short {ι : Type} [Fintype ι] [DecidableEq ι] (a b c d : ι)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∑ j, (Pi.single a (1 : ℤ) + Pi.single b 1 - Pi.single c 1 - Pi.single d 1 : _ → ℤ) j) = 0 ∧ (∑ j, (Pi.single a (1 : ℤ) + Pi.single b 1 - Pi.single c 1 - Pi.single d 1 : _ → ℤ) j ^ 2) ≤ 4 := by
  have H (j : ι) : (Pi.single a (1 : ℤ) + Pi.single b 1 - Pi.single c 1 - Pi.single d 1 : _ → ℤ) j ^ 2 =
      (if j = a then 1 else 0 : ℤ) + (if j = b then 1 else 0 : ℤ) +
      (if j = c then 1 else 0 : ℤ) + (if j = d then 1 else 0 : ℤ) := by
    simp only [ Pi.sub_apply, Pi.add_apply, Pi.single_apply]
    by_cases ha : j = a
    · subst j; simp [hab,hac,had]
    by_cases hb : j = b
    · subst j; simp [ha,hbc,hbd]
    by_cases hc : j = c
    · subst j; simp [ha,hb,hcd]
    by_cases hd : j = d
    · subst j; simp [ha,hb,hc]
    simp [ha,hb,hc,hd]
  constructor
  · simpa [dotProduct] using eqn a b c d (fun _ => 1)
  · simp only [H,sum_add_distrib]
    simp

theorem obstruction {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hp : (Fintype.card G).Prime) (A : Finset G) (hn : 7 ≤ A.card)
    (hbad : ¬∃ label : A → ℚ, Function.Injective label ∧
        ∀ a b c d : A, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          (a : G) + b = (c : G) + d → label a + label b = label c + label d) :
    A.card * (Fintype.card G)^2 ≤ 4^(A.card-1) := by
  have : Fact (Fintype.card G).Prime := ⟨hp⟩
  have hp' : (Nat.card G).Prime := by rwa [Nat.card_eq_fintype_card]
  have : Fact (Nat.card G).Prime := ⟨hp'⟩
  let e := (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card
    (Nat.card_eq_fintype_card (α := G)))).symm
  let z : A → ℤ := fun i => (e i).val
  have he (i : A) : (z i : ZMod (Nat.card G)) = e i := by simp [z]
  let P (w : A → ℤ) := ∃ a b c d : A, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (a : G) + b = (c : G) + d ∧ w = (Pi.single a (1 : ℤ) + Pi.single b 1 - Pi.single c 1 - Pi.single d 1 : _ → ℤ)
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < A.card)
  have hc : ∀ w, P w → ((w ⬝ᵥ z : ℤ) : ZMod (Nat.card G)) = 0 := by
    rintro w ⟨a,b,c,d,_,_,_,_,_,_,h,rfl⟩
    rw [eqn, Int.cast_sub, Int.cast_sub, Int.cast_add, he, he, he, he,
      ← map_add, h, map_add]
    abel
  obtain ⟨D,hD,bd,v,hv,hw⟩ := bounded_lift (ι := A) ⟨t, ht⟩ z P (by
    rintro w ⟨a,b,c,d,h1,h2,h3,h4,h5,h6,_,rfl⟩
    exact short a b c d h1 h2 h3 h4 h5 h6) hc
  have hd : (D : ZMod (Nat.card G)) = 0 := by
    by_contra h
    apply hbad
    refine ⟨fun i => (v i : ℚ), ?_, ?_⟩
    · intro i j hij
      have hh : v i = v j := Int.cast_injective (α := ℚ) hij
      have hc' := congrArg (fun x : ℤ => (x : ZMod (Nat.card G))) hh
      rw [hv, hv, he, he] at hc'
      exact Subtype.ext (e.injective (mul_left_cancel₀ h hc'))
    · intro a b c d h1 h2 h3 h4 h5 h6 h7
      have h := hw _ ⟨a,b,c,d,h1,h2,h3,h4,h5,h6,h7,rfl⟩
      rw [eqn] at h
      have : v a + v b = v c + v d := by omega
      change (v a : ℚ) + (v b : ℚ) = (v c : ℚ) + (v d : ℚ)
      exact_mod_cast this
  have hpD := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd)
  rw [Int.natAbs_natCast, Nat.card_eq_fintype_card] at hpD
  rw [Fintype.card_coe] at bd
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd
    (Int.natAbs_pos.mpr hD) hpD) 2)) bd

end SunPrime

namespace SunPrime

/-- Two sums spanning the median have the same residue only if their natural
number sums agree, because all such sums lie in an interval of length below p. -/
lemma odd_span {p : ℕ} [NeZero p] {x y u v : ZMod p}
    (h₁ : x.val ≤ v.val) (h₂ : u.val ≤ y.val) (he : x + y = u + v) :
    x.val + y.val = u.val + v.val := by
  have ht := congrArg ZMod.val he
  have hy := y.val_lt
  have hv := v.val_lt
  rcases lt_or_ge (x.val + y.val) p with hxy | hxy
  · rw [ZMod.val_add_of_lt hxy] at ht
    rcases lt_or_ge (u.val + v.val) p with huv | huv
    · rwa [ZMod.val_add_of_lt huv] at ht
    · rw [ZMod.val_add_of_le huv] at ht
      omega
  · rw [ZMod.val_add_of_le hxy] at ht
    rcases lt_or_ge (u.val + v.val) p with huv | huv
    · rw [ZMod.val_add_of_lt huv] at ht
      omega
    · rw [ZMod.val_add_of_le huv] at ht
      omega

/-- The unordered pairs of indices at distances k or k+1 form a chain in the
componentwise order. Every such pair spans index k. -/
lemma odd_pair {p k : ℕ} [NeZero p] {x : Fin (2*k+1) → ZMod p}
    (hx : StrictMono (fun i => (x i).val)) {a b u v : Fin (2*k+1)}
    (hab : a.val + k ≤ b.val ∧ b.val ≤ a.val + k + 1)
    (huv : u.val + k ≤ v.val ∧ v.val ≤ u.val + k + 1)
    (he : x a + x b = x u + x v) : a = u ∧ b = v := by
  have hh := odd_span (hx.monotone (show a ≤ v by omega))
    (hx.monotone (show u ≤ b by omega)) he
  rcases lt_trichotomy a u with hau|hau|hau
  · have hb : b ≤ v := by omega
    exact False.elim ((add_lt_add_of_lt_of_le (hx hau) (hx.monotone hb)).ne hh)
  · subst u
    exact ⟨rfl,hx.injective (Nat.add_left_cancel hh)⟩
  · have hb : v ≤ b := by omega
    exact False.elim ((add_lt_add_of_lt_of_le (hx hau) (hx.monotone hb)).ne hh.symm)

open scoped Fin.CommRing

lemma odd_labels {p k : ℕ} [NeZero p] (hk : 0 < k) (x : Fin (2*k+1) → ZMod p)
    (hx : StrictMono (fun i => (x i).val)) :
    ∃ e : Equiv.Perm (Fin (2*k+1)),
      Function.Injective (fun i => x (e i) + x (e (finRotate _ i))) := by
  let t : Fin (2*k+1) := ⟨k+1, by omega⟩
  have htt : t+t = 1 := by
    apply Fin.ext
    rw [Fin.val_add_eq_ite,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*k+1)]
    dsimp [t]
    split <;> omega
  have hi : Function.Injective (fun i => t*i) := by
    intro i j h
    change t*i = t*j at h
    have hh := congrArg (fun z => z + z) h
    simpa only [← add_mul,htt,one_mul] using hh
  let e := Equiv.ofBijective (fun i => t*i)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  let a := fun i => min i (i+t)
  let b := fun i => max i (i+t)
  have he (i : Fin (2*k+1)) : e (finRotate _ i) = e i + t := by
    change t * finRotate _ i = t*i + t
    rw [finRotate_apply,mul_add,mul_one]
  have hsum (i : Fin (2*k+1)) : x i + x (i+t) = x (a i) + x (b i) := by
    rcases le_total i (i+t) with h|h
    · rw [show a i = i from min_eq_left h,show b i = i+t from max_eq_right h]
    · rw [show a i = i+t from min_eq_right h,show b i = i from max_eq_left h,add_comm]
  have hcoord (i : Fin (2*k+1)) :
      ((a i).val = i.val ∧ (b i).val = i.val+k+1) ∨
      ((a i).val+k = i.val ∧ (b i).val = i.val) := by
    have hu := Fin.val_add_eq_ite i t
    change (i+t).val = if 2*k+1 ≤ i.val+(k+1) then i.val+(k+1)-(2*k+1)
      else i.val+(k+1) at hu
    rcases le_total i (i+t) with h|h
    · rw [show a i = i from min_eq_left h,show b i = i+t from max_eq_right h]
      split at hu <;> omega
    · rw [show a i = i+t from min_eq_right h,show b i = i from max_eq_left h]
      split at hu <;> omega
  have hab (i : Fin (2*k+1)) :
      (a i).val+k ≤ (b i).val ∧ (b i).val ≤ (a i).val+k+1 := by
    have := hcoord i
    omega
  refine ⟨e,?_⟩
  intro i j h
  dsimp only at h
  rw [he i, he j, hsum, hsum] at h
  obtain ⟨ha,hb⟩ := odd_pair hx (hab (e i)) (hab (e j)) h
  apply e.injective
  have hi' := hcoord (e i)
  have hj' := hcoord (e j)
  rw [ha,hb] at hi'
  omega

theorem odd_case {G : Type} [AddCommGroup G] [Fintype G]
    (hp : (Fintype.card G).Prime) (A : Finset G) (hn : 7 ≤ A.card)
    (ho : Odd A.card) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  have : Fact (Fintype.card G).Prime := ⟨hp⟩
  have : NeZero (Nat.card G) := ⟨by rw [Nat.card_eq_fintype_card]; exact hp.ne_zero⟩
  let e := (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card
    (Nat.card_eq_fintype_card (α := G)))).symm
  let : LinearOrder A := LinearOrder.lift' (fun a : A => (e a).val)
    ((ZMod.val_injective _).comp (e.injective.comp Subtype.val_injective))
  obtain ⟨k,hk⟩ := ho
  let s : Fin (2*k+1) ≃o A := Fintype.orderIsoFinOfCardEq A ((Fintype.card_coe A).trans hk)
  obtain ⟨r,hr⟩ := odd_labels (by omega : 0 < k) (fun i => e (s i)) s.strictMono
  rw [hk]
  refine ⟨r.trans s.toEquiv, ?_⟩
  intro i j h
  apply hr
  have h' := congrArg e h
  rw [map_add, map_add] at h'
  exact h'

end SunPrime

namespace SunPrime

/-- Translate the omitted element to zero and cycle through powers of a
generator g of the nonzero residues. Each sum has variable part (1+g)g^i. -/
theorem almost_case {G : Type} [AddCommGroup G] [Fintype G]
    (hp : (Fintype.card G).Prime) (A : Finset G) (hn : 7 ≤ A.card)
    (ho : A.card + 1 = Fintype.card G) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  classical
  have : Fact (Nat.card G).Prime := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  let e := (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card
    (rfl : Nat.card G = Nat.card G))).symm
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp
    (show Aᶜ.card = 1 by rw [Finset.card_compl]; omega)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (Nat.card G))ˣ)
  let g : ZMod (Nat.card G) := u
  have hg : orderOf g = A.card := by
    rw [show g = (u : ZMod (Nat.card G)) from rfl, orderOf_units, hu,
      Nat.card_eq_fintype_card, ZMod.card_units, Nat.card_eq_fintype_card]
    omega
  have hplus : 1 + g ≠ 0 := by
    intro he
    have hne := pow_ne_one_of_lt_orderOf (x := g) (n := 2) (by decide) (by omega)
    rw [← add_eq_zero_iff_neg_eq.mp he] at hne
    exact hne (by ring)
  have hg₀ : g ≠ 0 := u.ne_zero
  have hmem (i : Fin A.card) : e.symm (e m + g^i.val) ∈ A := by
    by_contra h
    have he := Finset.mem_compl.mpr h
    rw [hm, Finset.mem_singleton, e.symm_apply_eq] at he
    exact pow_ne_zero i.val hg₀ (add_left_cancel (he.trans (add_zero _).symm))
  let v : Fin A.card → A := fun i => ⟨e.symm (e m + g^i.val), hmem i⟩
  have hv (i : Fin A.card) : e (v i) = e m + g^i.val := e.apply_symm_apply _
  have unique {i j : Fin A.card} (he : g^i.val = g^j.val) : i = j :=
    Fin.ext (pow_injOn_Iio_orderOf (x := g) (show i.val < orderOf g by rw [hg]; exact i.isLt)
      (show j.val < orderOf g by rw [hg]; exact j.isLt) he)
  have hi : Function.Injective v := by
    intro i j he
    apply unique
    apply add_left_cancel (a := e m)
    rw [← hv, ← hv, he]
  have hrot (i : Fin A.card) : g^(finRotate _ i).val = g^i.val * g := by
    have : NeZero A.card := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < A.card)]
    exact (show g^((i.val+1) % A.card) = g^(i.val+1) by
      simpa only [hg] using pow_mod_orderOf g (i.val+1)).trans (pow_succ _ _)
  have hsum (i : Fin A.card) :
      e ((v i : G) + (v (finRotate _ i) : G)) = e m + e m + g^i.val * (1+g) := by
    rw [map_add, hv, hv, hrot]
    ring
  refine ⟨Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi, by rw [Fintype.card_fin, Fintype.card_coe]⟩), ?_⟩
  intro i j he
  apply unique
  apply mul_right_cancel₀ hplus
  apply add_left_cancel (a := e m + e m)
  rw [← hsum, ← hsum]
  exact congrArg e he

end SunPrime

namespace SunPrime

/-- Edges at distances k−1 and k between the two halves form a chain in
the componentwise order. Their sums distinguish the edges even modulo p. -/
lemma even_pair {p k : ℕ} [NeZero p] {x : Fin (2*k) → ZMod p}
    (hx : StrictMono (fun i => (x i).val)) {a b u v : Fin (2*k)}
    (ha : a.val < k) (hb : k ≤ b.val) (hab : a.val + k ≤ b.val + 1) (hba : b.val ≤ a.val + k)
    (hu : u.val < k) (hv : k ≤ v.val) (huv : u.val + k ≤ v.val + 1) (hvu : v.val ≤ u.val + k)
    (he : x a + x b = x u + x v) : a = u ∧ b = v := by
  have hh := odd_span (hx.monotone (show a ≤ v from ha.le.trans hv))
    (hx.monotone (show u ≤ b from hu.le.trans hb)) he
  rcases lt_trichotomy a u with hau|hau|hau
  · have hb' : b ≤ v := by omega
    exact False.elim ((add_lt_add_of_lt_of_le (hx hau) (hx.monotone hb')).ne hh)
  · subst u
    exact ⟨rfl,hx.injective (Nat.add_left_cancel hh)⟩
  · have hb' : v ≤ b := by omega
    exact False.elim ((add_lt_add_of_lt_of_le (hx hau) (hx.monotone hb')).ne hh.symm)

/-- Alternate the two sorted halves, using the hypothesis on the closing edge. -/
theorem even_labels {p k : ℕ} [NeZero p] (hk : 4 ≤ k) (x : Fin (2*k) → ZMod p)
    (hx : StrictMono (fun i => (x i).val))
    (hne : ∀ a b : Fin (2*k), a.val < k → k ≤ b.val → a.val+k ≤ b.val+1 → b.val ≤ a.val+k →
      x ⟨0, by omega⟩ + x ⟨2*k-1, by omega⟩ ≠ x a + x b) :
    ∃ e : Equiv.Perm (Fin (2*k)),
      Function.Injective (fun i => x (e i) + x (e (finRotate _ i))) := by
  let f : Fin (2*k) → Fin (2*k) := fun i =>
    ⟨if i.val % 2 = 0 then i.val / 2 else i.val / 2 + k, by split <;> omega⟩
  have hf (i : Fin (2*k)) :
      (i.val % 2 = 0 ∧ (f i).val = i.val / 2) ∨
      (i.val % 2 = 1 ∧ (f i).val = i.val / 2 + k) := by
    dsimp [f]
    split <;> omega
  have hi : Function.Injective f := by
    intro i j h
    have := hf i
    have := hf j
    omega
  have hc (i : Fin (2*k)) :
      (i.val+1 = 2*k ∧ x (f i) + x (f (finRotate _ i)) = x ⟨0, by omega⟩ + x ⟨2*k-1, by omega⟩) ∨
      (∃ a b : Fin (2*k), a.val < k ∧ k ≤ b.val ∧ a.val+k ≤ b.val+1 ∧ b.val ≤ a.val+k ∧
        a.val+b.val = k+i.val ∧ x (f i) + x (f (finRotate _ i)) = x a + x b) := by
    have : NeZero (2*k) := ⟨by omega⟩
    have hr : (finRotate _ i).val = if i.val+1 < 2*k then i.val+1 else 0 := by
      rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2*k)]
      split <;> split <;> omega
    have hfi := hf i
    have hfr := hf (finRotate _ i)
    split at hr
    · right
      by_cases h : i.val % 2 = 0
      · exact ⟨f i, f (finRotate _ i), by omega, by omega, by omega, by omega, by omega, rfl⟩
      · exact ⟨f (finRotate _ i), f i, by omega, by omega, by omega, by omega, by omega,
          add_comm _ _⟩
    · left
      refine ⟨by omega, ?_⟩
      rw [add_comm]
      congr 2 <;> apply Fin.ext <;> dsimp only <;> omega
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩),?_⟩
  intro i j h
  change x (f i) + x (f (finRotate _ i)) = x (f j) + x (f (finRotate _ j)) at h
  rcases hc i with ⟨hi',he⟩ | ⟨a,b,ha,hb,hab,hba,hs,he⟩ <;>
    rcases hc j with ⟨hj',he'⟩ | ⟨u,v,hu,hv,huv,hvu,hs',he'⟩
  · omega
  · exact False.elim (hne u v hu hv huv hvu (he.symm.trans (h.trans he')))
  · exact False.elim (hne a b ha hb hab hba (he'.symm.trans (h.symm.trans he)))
  · obtain ⟨rfl,rfl⟩ := even_pair hx ha hb hab hba hu hv huv hvu (he.symm.trans (h.trans he'))
    omega

end SunPrime

namespace SunPrime

/-- Cut immediately after t and translate so the endpoints of the sorted
path are 0 and p−1. The two sides of the wrap give natural sums strictly
below and strictly above p−1, respectively. -/
theorem median_case {p k : ℕ} [NeZero p] (hk : 4 ≤ k)
    (x : Fin (2*k) → ZMod p) (hx : StrictMono (fun i => (x i).val))
    (hu : ∀ i, (x i).val + 3 ≤ p) (t : ℕ)
    (ht : 2*t+2 ≤ p + (x ⟨k-1, by omega⟩).val ∧
      p + (x ⟨k-1, by omega⟩).val ≤ 2*t+3)
    (ha : ∃ i, (x i).val = t) (hb : ∃ i, (x i).val = t+1) :
    ∃ e : Equiv.Perm (Fin (2*k)),
      Function.Injective (fun i => x (e i) + x (e (finRotate _ i))) := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨l,hl⟩ := hb
  let m : Fin (2*k) := ⟨k-1, by omega⟩
  have hm : m.val = k-1 := rfl
  change 2*t+2 ≤ p + (x m).val ∧ p + (x m).val ≤ 2*t+3 at ht
  have hmj : m < j := by
    by_contra! h
    have := hx.monotone h
    have := hu l
    omega
  have hjl : j < l := by
    by_contra! h
    have := hx.monotone h
    omega
  have adj : l.val = j.val+1 := by
    by_contra h
    let z : Fin (2*k) := ⟨j.val+1,by omega⟩
    have hz : z.val = j.val+1 := rfl
    have h1 : (x j).val < (x z).val := hx (show j < z by omega)
    have h2 : (x z).val < (x l).val := hx (show z < l by omega)
    omega
  let s := 2*k-l.val
  have hs : 1 ≤ s ∧ s ≤ k := by unfold s; omega
  let f : Fin (2*k) → Fin (2*k) := fun i =>
    ⟨if i.val < s then i.val+l.val else i.val-s, by unfold s; split <;> omega⟩
  have fl (i : Fin (2*k)) (hi : i.val < s) : (f i).val = i.val+l.val := if_pos hi
  have fr (i : Fin (2*k)) (hi : s ≤ i.val) : (f i).val = i.val-s := if_neg hi.not_gt
  let w (i : Fin (2*k)) := x (f i) - x l
  have hv (i : Fin (2*k)) :
      (w i).val + (t+1) = (x (f i)).val ∨
      (w i).val + (t+1) = p + (x (f i)).val := by
    have he : w i + x l = x (f i) := sub_add_cancel _ _
    have h := congrArg ZMod.val he
    rcases lt_or_ge ((w i).val + (x l).val) p with h'|h'
    · rw [ZMod.val_add_of_lt h',hl] at h
      exact .inl h
    · rw [ZMod.val_add_of_le h',hl] at h
      omega
  have wl (i : Fin (2*k)) (hi : i.val < s) :
      (w i).val + (t+1) = (x (f i)).val := by
    have hle : l ≤ f i := by have := fl i hi; omega
    have := hx.monotone hle
    have := (w i).val_lt
    have := hv i
    omega
  have wr (i : Fin (2*k)) (hi : s ≤ i.val) :
      (w i).val + (t+1) = p + (x (f i)).val := by
    have hlt : f i < l := by have := fr i hi; unfold s at this; omega
    have h1 : (x (f i)).val < (x l).val := hx hlt
    have := hv i
    omega
  have hw : StrictMono (fun i => (w i).val) := by
    intro i u hiu
    change (w i).val < (w u).val
    rcases lt_or_ge u.val s with hu'|hu'
    · have hi : i.val < s := by omega
      have hfi := fl i hi
      have hfu := fl u hu'
      have hlt : (x (f i)).val < (x (f u)).val := hx (show f i < f u by omega)
      have := wl i hi
      have := wl u hu'
      omega
    rcases lt_or_ge i.val s with hi|hi
    · have := wl i hi
      have := wr u hu'
      have := hu (f i)
      omega
    · have hfi := fr i hi
      have hfu := fr u hu'
      have hlt : (x (f i)).val < (x (f u)).val := hx (show f i < f u by omega)
      have := wr i hi
      have := wr u hu'
      omega
  let z : Fin (2*k) := ⟨0,by omega⟩
  let e : Fin (2*k) := ⟨2*k-1,by omega⟩
  have hz : z.val = 0 := rfl
  have he : e.val = 2*k-1 := rfl
  have hz' : (w z).val = 0 := by
    have h0 := fl z (by omega)
    have hf : f z = l := by omega
    simp [w,hf]
  have he' : (w e).val + 1 = p := by
    have he1 := fr e (by omega)
    have hf : f e = j := by unfold s at he1; omega
    have h := wr e (by omega)
    rw [hf,hj] at h
    omega
  have close (a b : Fin (2*k)) (_ : a.val < k) (hb : k ≤ b.val)
      (hab : a.val+k ≤ b.val+1) (hba : b.val ≤ a.val+k) :
      w z + w e ≠ w a + w b := by
    intro eq
    have hsum := odd_span (hw.monotone (show z ≤ b by omega))
      (hw.monotone (show a ≤ e by omega)) eq
    have hbr := fr b (by omega)
    have hbw := wr b (by omega)
    rcases lt_or_ge a.val s with ha|ha
    · have := hx.monotone (show f b ≤ m by omega)
      have := hu (f a)
      have := wl a ha
      omega
    · have := hx.monotone (show m ≤ f b by omega)
      have := wr a ha
      omega
  obtain ⟨g,hg⟩ := even_labels hk w hw close
  have hf : Function.Injective f := by
    intro i u h
    apply hw.injective
    simp only [w,h]
  let q := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,rfl⟩)
  refine ⟨g.trans q,?_⟩
  intro i u h
  change x (f (g i)) + x (f (g (finRotate _ i))) =
    x (f (g u)) + x (f (g (finRotate _ u))) at h
  apply hg
  dsimp only [w]
  rw [sub_add_sub_comm,sub_add_sub_comm,h]

end SunPrime

namespace SunPrime

private theorem indices {n : ℕ} (f : Fin n → ℕ) (hf : StrictMono f)
    (a b : Fin n) (hab : a ≤ b) : f a + b.val ≤ f b + a.val := by
  suffices ∀ d : ℕ, ∀ b : Fin n, b.val = a.val + d → f a + d ≤ f b by
    have := this (b.val - a.val) b (by omega)
    omega
  intro d
  induction d with
  | zero =>
    intro i hi
    rw [show i = a by omega]; simp
  | succ d ih =>
    intro i hi
    let j : Fin n := ⟨a.val+d, by omega⟩
    have h := ih j rfl
    have h' := hf (show j < i by change a.val + d < i.val; omega)
    omega

private theorem force_gap {p k : ℕ} [NeZero p] (hk : 4 ≤ k)
    (x : Fin (2*k) → ZMod p) (hx : StrictMono (fun i => (x i).val))
    (hu : ∀ i, (x i).val + 3 ≤ p)
    (hbad : ¬∃ e : Equiv.Perm (Fin (2*k)),
      Function.Injective (fun i => x (e i) + x (e (finRotate _ i)))) :
    ∃ r : ℕ, r+3 ≤ p ∧ p+2 ≤ 2*(r+2) ∧
        2*k + 2*p ≤ 4*(r+2) ∧ 4*(r+2) ≤ 4*p - 2*k + 2 ∧
        ∀ i, (x i).val ≠ r := by
  let a : Fin (2*k) := ⟨k-1,by omega⟩
  let b : Fin (2*k) := ⟨2*k-1,by omega⟩
  let c : Fin (2*k) := ⟨0,by omega⟩
  have H := indices _ hx a b (by change k-1 ≤ 2*k-1; omega)
  have L := indices _ hx c a (by change 0 ≤ k-1; omega)
  have ub := hu b
  have ha : a.val = k-1 := rfl
  have hb : b.val = 2*k-1 := rfl
  have hc : c.val = 0 := rfl
  let t := (p+(x a).val-2)/2
  have ht : 2*t+2 ≤ p + (x a).val ∧ p + (x a).val ≤ 2*t+3 := by
    dsimp [t]; omega
  by_cases he : ∃ i, (x i).val = t
  · refine ⟨t+1, by omega, by omega, by omega, by omega, ?_⟩
    intro i hi
    exact hbad (median_case hk x hx hu t ht he ⟨i,hi⟩)
  · exact ⟨t, by omega, by omega, by omega, by omega, fun i h => he ⟨i,h⟩⟩

private theorem away {p : ℕ} [NeZero p] (x : ZMod p)
    (h1 : x+1 ≠ 0) (h2 : x+2 ≠ 0) : x.val + 3 ≤ p := by
  have hx := x.val_lt
  by_contra h
  rcases (show x.val + 1 = p ∨ x.val + 2 = p by omega) with e|e
  · apply h1
    have := congrArg (fun n : ℕ => (n : ZMod p)) e
    simpa using this
  · apply h2
    have := congrArg (fun n : ℕ => (n : ZMod p)) e
    simpa using this

theorem ratios {G : Type} [AddCommGroup G] {p k : ℕ} [Fact p.Prime] (hp : Odd p)
    (e : G ≃+ ZMod p) (A : Finset G) (hk : 4 ≤ k) (hA : A.card = 2*k)
    (hbad : ¬∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)))
    (u : ZMod p) (hu : u ∈ (A.image e)ᶜ) (v : ZMod p) (hv : v ∈ (A.image e)ᶜ) (hne : v ≠ u) :
    ∃ w ∈ (A.image e)ᶜ, p + 2 ≤ 2*((w-u)/(v-u)).val ∧ w ≠ u ∧
      (2*p+A.card ≤ 4*((w-u)/(v-u)).val ∧ 4*((w-u)/(v-u)).val ≤ 4*p-A.card+2) ∧
      ∃ d : ℤ, Odd d ∧ d.natAbs ≤ p-A.card+2 ∧ 4*(w-u) = (d : ZMod p)*(v-u) := by
  classical
  have hd := sub_ne_zero.mpr hne
  let g (a : A) := (e a - u)/(v-u)-2
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply e.injective
    exact sub_left_injective (b := u) ((div_left_inj' hd).mp (sub_left_injective (b := 2) hab))
  let : LinearOrder A := LinearOrder.lift' (fun a : A => (g a).val)
    ((ZMod.val_injective _).comp hg)
  let s : Fin (2*k) ≃o A := Fintype.orderIsoFinOfCardEq A ((Fintype.card_coe A).trans hA)
  let x (i : Fin (2*k)) := g (s i)
  have hx : StrictMono (fun i => (x i).val) := s.strictMono
  have h2 (i : Fin (2*k)) : (x i).val + 3 ≤ p := by
    have mem : e (s i) ∈ A.image e := Finset.mem_image_of_mem e (s i).property
    apply away
    · intro he
      change (e (s i) - u)/(v-u) - 2 + 1 = 0 at he
      have hh : (e (s i) - u)/(v-u) = 1 := by linear_combination he
      rw [div_eq_iff hd, one_mul, sub_left_inj] at hh
      exact Finset.mem_compl.mp hv (hh ▸ mem)
    · intro he
      change (e (s i) - u)/(v-u) - 2 + 2 = 0 at he
      rw [sub_add_cancel, div_eq_iff hd,zero_mul,sub_eq_zero] at he
      exact Finset.mem_compl.mp hu (he ▸ mem)
  have hb : ¬∃ f : Equiv.Perm (Fin (2*k)),
      Function.Injective (fun i => x (f i) + x (f (finRotate _ i))) := by
    rintro ⟨f,hf⟩
    apply hbad
    rw [hA]
    refine ⟨f.trans s.toEquiv, ?_⟩
    intro i j he
    have he' := congrArg e he
    rw [map_add,map_add] at he'
    apply hf
    dsimp only [x,g,Equiv.trans_apply,OrderIso.coe_toEquiv] at he' ⊢
    linear_combination he' / (v-u)
  obtain ⟨r,hr,hl,hlo,hhi,hout⟩ := force_gap hk x hx h2 hb
  let w : ZMod p := ((r+2 : ℕ) : ZMod p) * (v-u) + u
  have hw : (w-u)/(v-u) = ((r+2 : ℕ) : ZMod p) := by
    dsimp [w]; rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hd]
  have hw' : ((w-u)/(v-u)).val = r+2 := by rw [hw,ZMod.val_natCast_of_lt (by omega)]
  have hw0 : w ≠ u := by
    intro he
    rw [he, sub_self, zero_div, ZMod.val_zero] at hw'
    omega
  have hmem : w ∈ (A.image e)ᶜ := by
    apply Finset.mem_compl.mpr
    intro hm
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp hm
    obtain ⟨i,hi⟩ := s.surjective ⟨a,ha⟩
    apply hout i
    dsimp only [x,g]
    rw [hi]
    change ((e a-u)/(v-u)-2).val = r
    rw [ha',hw,Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right,ZMod.val_natCast_of_lt (by omega)]
  refine ⟨w,hmem,by rwa [hw'],hw0,by rw [hw']; omega,4*(r+2:ℕ)-(3:ℤ)*p,?_,?_,?_⟩
  · rw [Int.odd_iff]
    rw [Nat.odd_iff] at hp
    omega
  · omega
  · have hh := (div_eq_iff hd).mp hw
    push_cast
    rw [ZMod.natCast_self,hh]
    push_cast
    ring

end SunPrime

namespace SunPrime
open Finset

private theorem ratio_cycle {X : Type} [Fintype X] (g : X → X) (x : X) :
    ∃ (y : X) (k : ℕ), 0 < k ∧ k ≤ Fintype.card X ∧ g^[k] y = y := by
  let f (i : Fin (Fintype.card X + 1)) := g^[i.val] x
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have he' : ∃ i j : Fin (Fintype.card X + 1), i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := he'
  refine ⟨f i, j.val-i.val, by omega, by omega, ?_⟩
  change g^[j.val-i.val] (g^[i.val] x) = f i
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  exact he.symm

/-- On a cycle of length k the product of the odd numerators agrees with
4^k modulo p. Their integer difference cannot vanish by parity. -/
theorem ratio_bound {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p)) (u : ZMod p)
    (hu : u ∈ B) (h : 3 ≤ B.card)
    (H : ∀ v ∈ B, v ≠ u → ∃ w ∈ B, w ≠ u ∧ ∃ d : ℤ, Odd d ∧
      d.natAbs ≤ B.card + 2 ∧ 4 * (w - u) = (d : ZMod p) * (v - u)) :
    p ≤ (B.card+2)^(B.card-1) + 4^(B.card-1) := by
  let X := ↥(B.erase u)
  have hc : Fintype.card X = B.card - 1 := by
    rw [Fintype.card_coe (B.erase u),card_erase_of_mem hu]
  have next (v : X) : ∃ (w : X) (d : ℤ), Odd d ∧ d.natAbs ≤ B.card + 2 ∧
      4 * (w.val-u) = (d : ZMod p) * (v.val-u) := by
    obtain ⟨hne,hB⟩ := mem_erase.mp v.property
    obtain ⟨w,hw,hwu,hd⟩ := H v.val hB hne
    exact ⟨⟨w,mem_erase.mpr ⟨hwu,hw⟩⟩,hd⟩
  choose g d hg using next
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  obtain ⟨y,k,hk,hkn,he⟩ := ratio_cycle g x
  have prod (m : ℕ) : ∃ D : ℤ, Odd D ∧ D.natAbs ≤ (B.card+2)^m ∧
      (4 : ZMod p)^m * ((g^[m] y).val-u) = (D : ZMod p) * (y.val-u) := by
    induction m with
    | zero => exact ⟨1,odd_one,by simp,by simp⟩
    | succ m ih =>
      obtain ⟨D,ho,hD,hEq⟩ := ih
      obtain ⟨hod,hbd,hstep⟩ := hg (g^[m] y)
      refine ⟨D * d (g^[m] y),ho.mul hod,?_,?_⟩
      · rw [Int.natAbs_mul,pow_succ]
        exact Nat.mul_le_mul hD hbd
      · rw [Function.iterate_succ_apply',pow_succ,mul_assoc,hstep,
          mul_left_comm, hEq, Int.cast_mul]
        ring
  obtain ⟨D,ho,hD,hEq⟩ := prod k
  rw [he] at hEq
  have hy : y.val-u ≠ 0 := sub_ne_zero.mpr (mem_erase.mp y.property).1
  have hcast : ((D - 4^k : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.mpr (mul_right_cancel₀ hy hEq.symm)
  have hd : p ∣ (D - 4^k).natAbs := by
    have hh := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast)
    rwa [Int.natAbs_natCast] at hh
  have hne : D - 4^k ≠ 0 := by
    have hEven := (show Even (4 : ℤ) from ⟨2,rfl⟩).pow_of_ne_zero hk.ne'
    intro hh
    exact Int.not_even_iff_odd.mpr ho ((sub_eq_zero.mp hh).symm ▸ hEven)
  have hle : k ≤ B.card - 1 := hkn.trans hc.le
  calc
    p ≤ (D - 4^k).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd
    _ ≤ D.natAbs + ((4 : ℤ)^k).natAbs := Int.natAbs_sub_le _ _
    _ ≤ _ := by
      rw [Int.natAbs_pow]
      exact Nat.add_le_add (hD.trans (Nat.pow_le_pow_right (by omega) hle))
        (Nat.pow_le_pow_right (by decide : 0 < 4) hle)

end SunPrime

namespace SunPrime

/-- Reversing two holes replaces a normalized coordinate t by 1−t.
The same third hole cannot have a large coordinate in both directions. -/
theorem four_holes {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p)) (h : 3 ≤ B.card)
    (H : ∀ u ∈ B, ∀ v ∈ B, v ≠ u → ∃ w ∈ B, p+2 ≤ 2*((w-u)/(v-u)).val) :
    4 ≤ B.card := by
  have hp := (Fact.out : p.Prime).one_lt
  have : Fact (1 < p) := ⟨hp⟩
  have distinct {u v w : ZMod p} (hvu : v ≠ u)
      (hw : p+2 ≤ 2*((w-u)/(v-u)).val) : w ≠ u ∧ w ≠ v := by
    constructor
    · rintro rfl
      rw [sub_self, zero_div, ZMod.val_zero] at hw
      omega
    · rintro rfl
      rw [div_self (sub_ne_zero.mpr hvu), ZMod.val_one] at hw
      omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  obtain ⟨w,hw,hw'⟩ := H u hu v hv huv.symm
  obtain ⟨z,hz,hz'⟩ := H v hv u hu huv
  obtain ⟨hwu,hwv⟩ := distinct huv.symm hw'
  obtain ⟨hzv,hzu⟩ := distinct huv hz'
  have hzw : z ≠ w := by
    rintro rfl
    have hs : (z-u)/(v-u) + (z-v)/(u-v) = 1 := by
      rw [show u-v = -(v-u) by abel, div_neg, ← sub_eq_add_neg, ← sub_div,
        show z-u-(z-v) = v-u by abel, div_self (sub_ne_zero.mpr huv.symm)]
    have he := ZMod.val_add_of_le
      (show p ≤ ((z-u)/(v-u)).val + ((z-v)/(u-v)).val by omega)
    rw [hs,ZMod.val_one] at he
    omega
  have hs : ({z,w,u,v} : Finset (ZMod p)) ⊆ B := by
    simp [Finset.insert_subset_iff,hu,hv,hw,hz]
  have hc := Finset.card_le_card hs
  simpa [Finset.card_insert_of_notMem,hzw,hzu,hzv,hwu,hwv,huv] using hc

end SunPrime

namespace SunPrime
open Finset

/-- Send two holes to 0 and 4. Every ordered pair of normalized holes has
a witness whose scaled coordinate is one of a short list of integers. -/
theorem five_normalize {p : ℕ} [Fact p.Prime] (hp : Odd p) (hl : 13 ≤ p)
    (B : Finset (ZMod p)) (h : B.card = 5)
    (H : ∀ u ∈ B, ∀ v ∈ B, v ≠ u → ∃ w ∈ B,
      2*p + (p-5) ≤ 4*((w-u)/(v-u)).val ∧ 4*((w-u)/(v-u)).val ≤ 4*p - (p-5) + 2) :
    ∃ (L : Finset ℤ) (C : Finset (ZMod p)),
      ((p % 4 = 1 ∧ L = {-3,1,5}) ∨ (p % 4 = 3 ∧ L = {-5,-1,3,7})) ∧
      C.card = 5 ∧ (0 : ZMod p) ∈ C ∧ (4 : ZMod p) ∈ C ∧
      ∀ u ∈ C, ∀ v ∈ C, v ≠ u → ∃ w ∈ C, ∃ d ∈ L, 4*w = 4*u+(d : ZMod p)*(v-u) := by
  obtain ⟨k,hk⟩ := hp
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  let L : Finset ℤ := if p % 4 = 1 then {-3,1,5} else {-5,-1,3,7}
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have h4 : (4 : ZMod p) ≠ 0 := by
    have hh : ¬ p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 4 p).mp hh
  have hba := sub_ne_zero.mpr hab.symm
  let c : ZMod p := 4 / (b-a)
  have hc : c ≠ 0 := div_ne_zero h4 hba
  let f := fun x : ZMod p => c * (x-a)
  have hf : Function.Injective f := by
    intro x y he
    have hs : x-a = y-a := mul_left_cancel₀ hc he
    simpa using congrArg (· + a) hs
  refine ⟨L, B.image f, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hp4 with h₁ | h₃
    · exact .inl ⟨h₁, if_pos h₁⟩
    · exact .inr ⟨h₃, if_neg (by omega)⟩
  · rw [card_image_of_injective B hf,h]
  · exact mem_image.mpr ⟨a,ha,by simp [f]⟩
  · exact mem_image.mpr ⟨b,hb,div_mul_cancel₀ _ hba⟩
  intro u hu v hv hvu
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hu
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
  have hvu' : v ≠ u := fun he => hvu (congrArg f he)
  obtain ⟨w,hw,hlo,hhi⟩ := H u hu' v hv' hvu'
  let r := (w-u)/(v-u)
  let d : ℤ := 4 * (r.val : ℤ) - 3 * p
  refine ⟨f w, mem_image_of_mem f hw, d, ?_, ?_⟩
  · change 2*p+(p-5) ≤ 4*r.val at hlo
    change 4*r.val ≤ 4*p-(p-5)+2 at hhi
    dsimp only [L,d]
    split <;> simp only [mem_insert, mem_singleton] <;> omega
  · have hd : (d : ZMod p) = 4*r := by simp [d]
    have hr : r * (v-u) = w-u := div_mul_cancel₀ _ (sub_ne_zero.mpr hvu')
    rw [hd]
    dsimp only [f]
    calc
      _ = 4 * (c * (u-a)) + 4*c*(w-u) := by ring
      _ = _ := by rw [← hr]; ring

end SunPrime

namespace SunPrime
open Finset

/-- Apply the ratio condition to the ordered pairs (0,4) and (4,0).
The four resulting residues leave room for just one further point in C.
Thus two further witnesses either coincide or one of them is already
among the four named residues. -/
theorem five_forced {p : ℕ} [Fact p.Prime] (hl : 13 ≤ p)
    (L : Finset ℤ) (C : Finset (ZMod p))
    (hL : (p % 4 = 1 ∧ L = {-3,1,5}) ∨ (p % 4 = 3 ∧ L = {-5,-1,3,7}))
    (hC : C.card=5) (h0 : (0 : ZMod p) ∈ C) (h4 : (4 : ZMod p) ∈ C)
    (H : ∀ u ∈ C, ∀ v ∈ C, v ≠ u → ∃ w ∈ C, ∃ d ∈ L,
      4*w = 4*u+(d : ZMod p)*(v-u)) :
    ∃ a ∈ L, ∃ b ∈ L, let X : Finset ℤ := {0,4,a,4-b}
    ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ X, ∀ l ∈ X, i ≠ j → k ≠ l →
      ∃ d ∈ L, ∃ e ∈ L, let u := 4*i+d*(j-i)
                        let v := 4*k+e*(l-k)
                        ((p:ℤ) ∣ u-v) ∨ ∃ x ∈ X, ((p:ℤ) ∣ u-4*x) ∨ ((p:ℤ) ∣ v-4*x) := by
  have hn : (4 : ZMod p) ≠ 0 := by
    have h : ((4 : ℕ) : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff 4 p).mp
        (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega))
    simpa using h
  obtain ⟨r,hr,a,ha,har⟩ := H 0 h0 4 h4 hn
  obtain ⟨s,hs,b,hb,hbs⟩ := H 4 h4 0 h0 hn.symm
  have hra : (a : ZMod p) = r := by
    apply mul_left_cancel₀ hn
    rw [har]
    ring
  have hsb : ((4-b : ℤ) : ZMod p) = s := by
    apply mul_left_cancel₀ hn
    rw [hbs]
    push_cast
    ring
  refine ⟨a,ha,b,hb,?_⟩
  intro X
  have bounds : a ≠ 0 ∧ a ≠ 4 ∧ 4-b ≠ 0 ∧ 4-b ≠ 4 ∧ a ≠ 4-b ∧
      ∀ i ∈ X, ∀ j ∈ X, (j-i).natAbs < p := by
    have small : (a % 4 = 1 ∧ b % 4 = 1 ∧ -3 ≤ a ∧ a ≤ 5 ∧ -3 ≤ b ∧ b ≤ 5) ∨
        (a % 4 = 3 ∧ b % 4 = 3 ∧ -5 ≤ a ∧ a ≤ 7 ∧ -5 ≤ b ∧ b ≤ 7 ∧ 15 ≤ p) := by
      rcases hL with ⟨_,rfl⟩|⟨hp,rfl⟩
      · simp only [mem_insert,mem_singleton] at ha hb
        left
        omega
      · simp only [mem_insert,mem_singleton] at ha hb
        right
        omega
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
    intro i hi j hj
    simp only [X,mem_insert,mem_singleton] at hi hj
    omega
  obtain ⟨ha0,ha4,hb0,hb4,hab,hbound⟩ := bounds
  have hX : X.card = 4 := by
    have hv : (0 : ℤ) ∉ ({4,a,4-b} : Finset ℤ) := by simp; omega
    have hw : (4 : ℤ) ∉ ({a,4-b} : Finset ℤ) := by simp; omega
    have hz : a ∉ ({4-b} : Finset ℤ) := by simpa using hab
    unfold X
    rw [card_insert_of_notMem hv,card_insert_of_notMem hw,card_insert_of_notMem hz,
      card_singleton]
  have hi : Set.InjOn (Int.cast : ℤ → ZMod p) ↑X := by
    intro i hi j hj e
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub i j p).mp e
    have hb' : (j-i).natAbs < (p : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      exact hbound i hi j hj
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hb')).symm
  have hx (x : ℤ) (h : x ∈ X) : (x : ZMod p) ∈ C := by
    simp only [X,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · simpa using h0
    · simpa using h4
    · rwa [hra]
    · rwa [hsb]
  let Y := X.image (Int.cast : ℤ → ZMod p)
  have hc : Y.card = 4 := (card_image_of_injOn hi).trans hX
  have hy : Y ⊆ C := by
    intro z hz
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
    exact hx x hx'
  have hone : (C \ Y).card = 1 := by rw [card_sdiff_of_subset hy,hC,hc]
  obtain ⟨z,hz⟩ := card_eq_one.mp hone
  have div (u v : ℤ) (he : (u : ZMod p) = (v : ZMod p)) : (p : ℤ) ∣ u-v :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub v u p).mp he.symm
  intro i hi' j hj k hk l hl' hij hkl
  obtain ⟨w,hw,d,hd,hd'⟩ := H _ (hx i hi') _ (hx j hj)
    (fun h => hij (hi hi' hj h.symm))
  obtain ⟨y,hy',e,he,he'⟩ := H _ (hx k hk) _ (hx l hl')
    (fun h => hkl (hi hk hl' h.symm))
  refine ⟨d,hd,e,he,?_⟩
  intro u v
  have hu : (u : ZMod p) = 4*w := by unfold u; push_cast; exact hd'.symm
  have hv : (v : ZMod p) = 4*y := by unfold v; push_cast; exact he'.symm
  by_cases hwY : w ∈ Y
  · obtain ⟨x,hx',rfl⟩ := mem_image.mp hwY
    right
    refine ⟨x,hx',Or.inl (div _ _ ?_)⟩
    rw [hu]
    push_cast
    rfl
  by_cases hyY : y ∈ Y
  · obtain ⟨x,hx',rfl⟩ := mem_image.mp hyY
    right
    refine ⟨x,hx',Or.inr (div _ _ ?_)⟩
    rw [hv]
    push_cast
    rfl
  have hwz : w = z := mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨hw,hwY⟩ : w ∈ ({z} : Finset _))
  have hyz : y = z := mem_singleton.mp (hz ▸ mem_sdiff.mpr ⟨hy',hyY⟩ : y ∈ ({z} : Finset _))
  exact Or.inl (div _ _ (by rw [hu,hv,hwz,hyz]))

end SunPrime

namespace SunPrime
open Finset

/- Two certificate integers per residue class suffice. Each integer is
a common multiple of all the differences for a suitable choice of the
two ordered pairs. The prime cannot divide both certificate integers. -/
private theorem five_from_multiples {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p)
    {r : ℕ} (hr : p % 4 = r) (m n : ℕ) (L : Finset ℤ)
    (hg : Nat.gcd m n ≠ 0 ∧
      ∀ q ∈ (Nat.gcd m n).primeFactors, q < 13 ∨ q % 4 ≠ r)
    (hc : ∀ z ∈ ({m,n} : Finset ℕ), ∀ a ∈ L, ∀ b ∈ L,
      let X : Finset ℤ := {0,4,a,4-b}
      ∃ i ∈ X, ∃ j ∈ X, ∃ k ∈ X, ∃ l ∈ X, i ≠ j ∧ k ≠ l ∧
        ∀ d ∈ L, ∀ e ∈ L,
          let u := 4*i+d*(j-i)
          let v := 4*k+e*(l-k)
          (u-v) ∣ (z:ℤ) ∧ ∀ x ∈ X, (u-4*x) ∣ (z:ℤ) ∧ (v-4*x) ∣ (z:ℤ))
    (a b : ℤ) (ha : a ∈ L) (hb : b ∈ L) (X : Finset ℤ)
    (hX : X = {0,4,a,4-b}) :
    ∃ i ∈ X, ∃ j ∈ X, ∃ k ∈ X, ∃ l ∈ X, i ≠ j ∧ k ≠ l ∧
      ∀ d ∈ L, ∀ e ∈ L,
        let u := 4*i+d*(j-i)
        let v := 4*k+e*(l-k)
        ¬ ((p:ℤ) ∣ u-v) ∧ ∀ x ∈ X, (¬ ((p:ℤ) ∣ u-4*x)) ∧ (¬ ((p:ℤ) ∣ v-4*x)) := by
  have good : ∃ z ∈ ({m,n} : Finset ℕ), ¬ p ∣ z := by
    by_cases hm : p ∣ m
    · refine ⟨n,by simp,?_⟩
      intro hn
      rcases hg.2 p (Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_gcd hm hn,hg.1⟩) with h|h
      · exact (not_lt.mpr hl) h
      · exact h hr
    · exact ⟨m,by simp,hm⟩
  obtain ⟨z,hz,hpZ⟩ := good
  have avoid {x : ℤ} (h : x ∣ (z : ℤ)) : ¬ (p : ℤ) ∣ x :=
    fun h' => hpZ (Int.natCast_dvd_natCast.mp (h'.trans h))
  subst X
  obtain ⟨i,hi,j,hj,k,hk,l,hl',hij,hkl,hw⟩ := hc z hz a ha b hb
  refine ⟨i,hi,j,hj,k,hk,l,hl',hij,hkl,?_⟩
  intro d hd e he
  obtain ⟨huv,hx⟩ := hw d hd e he
  exact ⟨avoid huv,fun x h => ⟨avoid (hx x h).1,avoid (hx x h).2⟩⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem five_cert {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) (L : Finset ℤ)
    (hL : (p % 4 = 1 ∧ L = {-3,1,5}) ∨ (p % 4 = 3 ∧ L = {-5,-1,3,7}))
    (a b : ℤ) (ha : a ∈ L) (hb : b ∈ L) (X : Finset ℤ) (hX : X = {0,4,a,4-b}) :
    ∃ i ∈ X, ∃ j ∈ X, ∃ k ∈ X, ∃ l ∈ X, i ≠ j ∧ k ≠ l ∧
      ∀ d ∈ L, ∀ e ∈ L,
        let u := 4*i+d*(j-i)
        let v := 4*k+e*(l-k)
        ¬ ((p:ℤ) ∣ u-v) ∧ ∀ x ∈ X, (¬ ((p:ℤ) ∣ u-4*x)) ∧ (¬ ((p:ℤ) ∣ v-4*x)) := by
  rcases hL with ⟨hr,rfl⟩ | ⟨hr,rfl⟩
  · exact five_from_multiples hp hl hr 1784296774260 169233123074400 {-3,1,5}
      (by decide +kernel) (by decide +kernel) a b ha hb X hX
  · exact five_from_multiples hp hl hr 6008745212957328291450 32615468118399266100 {-5,-1,3,7}
      (by decide +kernel) (by decide +kernel) a b ha hb X hX

end SunPrime

namespace SunPrime

private theorem last_val (q : ℕ) [NeZero q] : (-1 : ZMod q).val = q-1 := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ZMod.val_neg_one n

/-- Prescribe the two endpoints of the alternating path by affine normalization.
Their edge must collide with a disjoint edge in the interior. -/
theorem repeated {G : Type} [AddCommGroup G] {p k : ℕ} [Fact p.Prime]
    (e : G ≃+ ZMod p) (A : Finset G) (hk : 4 ≤ k) (hA : A.card = 2*k)
    (hbad : ¬∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)))
    (u v : A) (hne : u ≠ v) :
    ∃ c d : A, u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d ∧ c ≠ d ∧ (u : G)+v = (c : G)+d := by
  classical
  have hd : e u - e v ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext (e.injective h)))
  let g (a : A) := (e a-e u)/(e u-e v)
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply e.injective
    exact sub_left_injective (b := e u) ((div_left_inj' hd).mp hab)
  let : LinearOrder A := LinearOrder.lift' (fun a : A => (g a).val)
    ((ZMod.val_injective _).comp hg)
  let s : Fin (2*k) ≃o A := Fintype.orderIsoFinOfCardEq A ((Fintype.card_coe A).trans hA)
  let x (i : Fin (2*k)) := g (s i)
  have hx : StrictMono (fun i => (x i).val) := s.strictMono
  let lo : Fin (2*k) := ⟨0, by omega⟩
  let hi : Fin (2*k) := ⟨2*k-1, by omega⟩
  have h0 : s lo = u := by
    have hu := hx.monotone (show lo ≤ s.symm u by change 0 ≤ _; omega)
    change (g (s lo)).val ≤ (g (s (s.symm u))).val at hu
    rw [s.apply_symm_apply, show g u = 0 by simp [g], ZMod.val_zero] at hu
    apply hg
    apply ZMod.val_injective
    simpa [g] using hu
  have h1 : s hi = v := by
    have hv := hx.monotone (show s.symm v ≤ hi by change _ ≤ 2*k-1; omega)
    change (g (s (s.symm v))).val ≤ (g (s hi)).val at hv
    have he : g v = -1 := by
      unfold g
      rw [div_eq_iff hd]
      ring
    rw [s.apply_symm_apply,he,last_val] at hv
    apply hg
    apply ZMod.val_injective
    rw [he,last_val]
    have := (g (s hi)).val_lt
    omega
  by_contra hf
  apply hbad
  have H (a b c d : A) (he : g a + g b = g c + g d) : (a : G)+b = (c : G)+d := by
    unfold g at he
    rw [← add_div,← add_div,div_left_inj' hd] at he
    apply e.injective
    rw [map_add,map_add]
    linear_combination he
  obtain ⟨f,hf'⟩ := even_labels hk x hx (by
    intro a b ha hb h1' h2' he
    change g (s lo)+g (s hi)=g (s a)+g (s b) at he
    rw [h0,h1] at he
    have hne' : u ≠ s a := by
      intro h; have hLo := h0.trans h
      have hh := s.injective hLo
      have : lo.val = 0 := rfl
      have h' := H u v (s a) (s b) he
      rw [← h] at h'
      have := s.injective (h1.trans (Subtype.ext (add_left_cancel h')))
      have : hi.val = 2*k-1 := rfl
      omega
    refine hf ⟨s a, s b, hne', ?_, ?_, ?_, s.injective.ne (by omega), H u v _ _ he⟩
    · rw [← h0]; exact s.injective.ne (by have : lo.val = 0 := rfl; omega)
    · rw [← h1]; exact s.injective.ne (by have : hi.val = 2*k-1 := rfl; omega)
    · intro h
      have h' := H u v (s a) (s b) he
      rw [← h] at h'
      exact hne' (Subtype.ext (add_right_cancel h')))
  rw [hA]
  refine ⟨f.trans s.toEquiv, ?_⟩
  intro i j he
  have he' := congrArg e he
  rw [map_add,map_add] at he'
  apply hf'
  dsimp only [x,g,Equiv.trans_apply,OrderIso.coe_toEquiv] at he' ⊢
  linear_combination he' / (e u-e v)

end SunPrime

namespace SunPrime

/-- An invertible affine change of coordinates preserves both the absence of a
rainbow cycle and the existence of second representations of pair sums. -/
theorem affine {G : Type} [AddCommGroup G] {p : ℕ} [Fact p.Prime] (e : G ≃+ ZMod p)
    (A : Finset G) (t r : ZMod p) (hr : r ≠ 0)
    (hbad : ¬∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)))
    (hrep : ∀ u v : A, u ≠ v → ∃ c d : A, u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d ∧ c ≠ d ∧
      (u : G)+v = (c : G)+d) :
    let S := (A.image e).image (fun x => (x-t)/r)
    (¬∃ f : Fin S.card ≃ S, Function.Injective (fun i => (f i : ZMod p) + (f (finRotate _ i) : ZMod p))) ∧
    (∀ u v : S, u ≠ v → ∃ c d : S, u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d ∧ c ≠ d ∧
      (u : ZMod p)+v = (c : ZMod p)+d) := by
  intro S
  let g := fun x : ZMod p => (x-t)/r
  have hg : Function.Injective g := by
    intro x y he
    have hh : x-t = y-t := (div_left_inj' hr).mp he
    simpa using congrArg (· + t) hh
  have hc : A.card = S.card := by
    change A.card = ((A.image e).image g).card
    rw [Finset.card_image_of_injective _ hg,Finset.card_image_of_injective _ e.injective]
  let a : A → S := fun u => ⟨g (e u),Finset.mem_image_of_mem g (Finset.mem_image_of_mem e u.property)⟩
  have ha : Function.Injective a := by
    intro u v he
    exact Subtype.ext (e.injective (hg (congrArg Subtype.val he)))
  let E := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ha, by rw [Fintype.card_coe,Fintype.card_coe,hc]⟩)
  have heq (u v c d : A) (he : (u : G) + v = (c : G) + d) :
      (E u : ZMod p) + E v = (E c : ZMod p) + E d := by
    change (e u-t)/r + (e v-t)/r = (e c-t)/r + (e d-t)/r
    rw [← add_div, ← add_div, sub_add_sub_comm, sub_add_sub_comm (e c),
      ← map_add, ← map_add, he]
  constructor
  · rintro ⟨f,hf⟩
    rw [hc] at hbad
    apply hbad
    refine ⟨f.trans E.symm, ?_⟩
    intro i j h
    apply hf
    have hh := heq (E.symm (f i)) (E.symm (f (finRotate _ i)))
      (E.symm (f j)) (E.symm (f (finRotate _ j))) h
    simpa only [Equiv.apply_symm_apply] using hh
  · intro u v
    obtain ⟨u,rfl⟩ := E.surjective u
    obtain ⟨v,rfl⟩ := E.surjective v
    intro huv
    obtain ⟨c,d,huc,hud,hvc,hvd,hcd,he⟩ := hrep u v (fun h => huv (congrArg E h))
    exact ⟨E c,E d,E.injective.ne huc,E.injective.ne hud,E.injective.ne hvc,
      E.injective.ne hvd,E.injective.ne hcd,heq u v c d he⟩

end SunPrime

namespace SunPrime
open Finset

theorem scaled {p : ℕ} [Fact p.Prime] (X : Finset (ZMod p)) (a b : ZMod p)
    (hab : b ≠ a) (n : ℕ)
    (H : ∀ u ∈ Xᶜ, ∀ v ∈ Xᶜ, v ≠ u → ∃ w ∈ Xᶜ,
      2*p+n ≤ 4*((w-u)/(v-u)).val ∧ 4*((w-u)/(v-u)).val ≤ 4*p-n+2) :
    let S := X.image (fun z => (z-a)/(b-a))
    S.card = X.card ∧ (0 ∈ S ↔ a ∈ X) ∧ (1 ∈ S ↔ b ∈ X) ∧
    ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, v ≠ u → ∃ w ∈ Sᶜ,
      2*p+n ≤ 4*((w-u)/(v-u)).val ∧ 4*((w-u)/(v-u)).val ≤ 4*p-n+2 := by
  let f := (Equiv.subRight a).trans (Equiv.divRight₀ (b-a) (sub_ne_zero.mpr hab))
  let S := X.image f
  have hmem (z : ZMod p) : f z ∈ S ↔ z ∈ X := by simp [S, f.injective.eq_iff]
  have ha : f a = 0 := by simp [f]
  have hb : f b = 1 := by simp [f, sub_ne_zero.mpr hab]
  have hout (z : ZMod p) : f z ∈ Sᶜ ↔ z ∈ Xᶜ := by simp only [mem_compl,hmem]
  refine ⟨card_image_of_injective X f.injective,ha ▸ hmem a,hb ▸ hmem b,?_⟩
  intro u hu v hv hne
  obtain ⟨x,rfl⟩ := f.surjective u
  obtain ⟨y,rfl⟩ := f.surjective v
  obtain ⟨w,hw,he⟩ := H x ((hout x).mp hu) y ((hout y).mp hv) (fun h => hne (congrArg f h))
  refine ⟨f w,(hout w).mpr hw,?_⟩
  have eq : (f w-f x)/(f y-f x) = (w-x)/(y-x) := by
    simp only [f,Equiv.trans_apply,Equiv.subRight_apply,Equiv.divRight₀_apply]
    rw [← sub_div, ← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr hab)]
  rw [eq]
  exact he

end SunPrime

namespace OMA.R_mo_363834_R2_H1_R1
open SunPrime

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)),
    0 ∈ S → 1 ∈ S → 8 ≤ S.card → Even S.card → S.card + 7 ≤ p →
    2*S.card ≤ p →
    S.card * p^2 ≤ 4^(S.card-1) →
    p ≤ (p-S.card+2)^(p-S.card-1) + 4^(p-S.card-1) →
    (∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, v ≠ u → ∃ w ∈ Sᶜ,
      2*p+S.card ≤ 4*((w-u)/(v-u)).val ∧ 4*((w-u)/(v-u)).val ≤ 4*p-S.card+2) →
    (∀ u v : S, u ≠ v → ∃ c d : S, u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d ∧ c ≠ d ∧
      (u : ZMod p)+v = (c : ZMod p)+d) →
    ∃ f : Fin S.card ≃ S,
      Function.Injective (fun i => (f i : ZMod p) + (f (finRotate _ i) : ZMod p))

def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)),
    0 ∉ S → 1 ∉ S → 8 ≤ S.card → Even S.card → S.card + 7 ≤ p →
    p < 2*S.card →
    S.card * p^2 ≤ 4^(S.card-1) →
    p ≤ (p-S.card+2)^(p-S.card-1) + 4^(p-S.card-1) →
    (∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, v ≠ u → ∃ w ∈ Sᶜ,
      2*p+S.card ≤ 4*((w-u)/(v-u)).val ∧ 4*((w-u)/(v-u)).val ≤ 4*p-S.card+2) →
    (∀ u v : S, u ≠ v → ∃ c d : S, u ≠ c ∧ u ≠ d ∧ v ≠ c ∧ v ≠ d ∧ c ≠ d ∧
      (u : ZMod p)+v = (c : ZMod p)+d) →
    ∃ f : Fin S.card ≃ S,
      Function.Injective (fun i => (f i : ZMod p) + (f (finRotate _ i) : ZMod p))

theorem main : H1 → H2 → OMA.R_mo_363834_R2.H1 := by
  intro sparse dense G _ _ _ hpodd hprime A hn hcount hbad
  rcases Nat.even_or_odd A.card with ev | od
  case inr => exact odd_case hprime A hn od
  by_cases full : A.card+1 = Fintype.card G
  · exact almost_case hprime A hn full
  by_contra hb
  have hc := Finset.card_le_univ A
  obtain ⟨k,hk⟩ := ev
  have hk' : A.card = 2*k := by omega
  have : Fact (Fintype.card G).Prime := ⟨hprime⟩
  let e : G ≃+ ZMod (Fintype.card G) :=
    ((zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card
        (Nat.card_eq_fintype_card (α := G)))).symm).trans
      (ZMod.ringEquivCongr (Nat.card_eq_fintype_card (α := G))).toAddEquiv
  let B := (A.image e)ᶜ
  have hcB : B.card = Fintype.card G - A.card := by
    simp [B, Finset.card_compl, Finset.card_image_of_injective _ e.injective, ZMod.card]
  have hodd := Nat.odd_iff.mp hpodd
  have h3 : 3 ≤ B.card := by omega
  have rat := ratios hpodd e A (by omega : 4 ≤ k) hk' hb
  have h4 := four_holes B h3 (by
    intro u hu v hv hvu
    obtain ⟨w, hw, h, _⟩ := rat u hu v hv hvu
    exact ⟨w,hw,h⟩)
  have h5 : 5 ≤ B.card := by omega
  have hr : ∀ u ∈ B, ∀ v ∈ B, v ≠ u → ∃ w ∈ B,
      2*Fintype.card G+A.card ≤ 4*((w-u)/(v-u)).val ∧
      4*((w-u)/(v-u)).val ≤ 4*Fintype.card G-A.card+2 := by
    intro u hu v hv hvu
    obtain ⟨w,hw,_,_,he,_⟩ := rat u hu v hv hvu
    exact ⟨w,hw,he⟩
  have n5 : B.card ≠ 5 := by
    intro he
    have hl : 13 ≤ Fintype.card G := by omega
    obtain ⟨L,C,hL,hC,h0,h4',H⟩ := five_normalize hpodd hl B he (by
      rw [show Fintype.card G - 5 = A.card by omega]; exact hr)
    obtain ⟨a,ha,b,hb',h⟩ := five_forced hl L C hL hC h0 h4' H
    obtain ⟨i,hi,j,hj,r,hr',l,hl',hij,hrl,havoid⟩ :=
      five_cert hprime hl L hL a b ha hb' _ rfl
    obtain ⟨d,hd,z,hz,hcol⟩ := h i hi j hj r hr' l hl' hij hrl
    obtain ⟨hdz,hX⟩ := havoid d hd z hz
    rcases hcol with hcol | ⟨x,hx,hcol|hcol⟩
    · exact hdz hcol
    · exact (hX x hx).1 hcol
    · exact (hX x hx).2 hcol
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hd := ratio_bound B u hu h3 (by
    intro v hv hne
    obtain ⟨w,hw,_,hwu,_,d,ho,hD,he⟩ := rat u hu v hv hne
    exact ⟨w,hw,hwu,d,ho,by omega,he⟩)
  rw [hcB] at hd
  have hs := obstruction hprime A hn hbad
  have rep := repeated e A (by omega : 4 ≤ k) hk' hb
  let T := if 2*A.card ≤ Fintype.card G then A.image e else B
  have hcT : 1 < T.card := by
    dsimp only [T]
    split
    · rw [Finset.card_image_of_injective _ e.injective]; omega
    · omega
  obtain ⟨a,ha,b,hb',hab⟩ := Finset.one_lt_card.mp hcT
  let S := (A.image e).image (fun z => (z-a)/(b-a))
  obtain ⟨hS,hrep⟩ := affine e A a (b-a) (sub_ne_zero.mpr hab.symm) hb rep
  obtain ⟨hsize,h0,h1,hr'⟩ := scaled (A.image e) a b hab.symm A.card hr
  rw [Finset.card_image_of_injective _ e.injective] at hsize
  change S.card = A.card at hsize
  rw [← hsize] at hs hd hr'
  have heven : Even S.card := by rw [hsize]; exact ⟨k,hk⟩
  dsimp only [T] at ha hb'
  by_cases h : 2*A.card ≤ Fintype.card G
  · rw [if_pos h] at ha hb'
    exact hS (sparse (Fintype.card G) S (h0.mpr ha) (h1.mpr hb') (by omega) heven
      (by omega) (by omega) hs hd hr' hrep)
  · rw [if_neg h] at ha hb'
    exact hS (dense (Fintype.card G) S (mt h0.mp (Finset.mem_compl.mp ha))
      (mt h1.mp (Finset.mem_compl.mp hb')) (by omega) heven (by omega) (by omega) hs hd hr' hrep)

end OMA.R_mo_363834_R2_H1_R1
