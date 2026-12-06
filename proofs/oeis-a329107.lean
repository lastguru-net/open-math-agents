import OMAStatements.S_oeis_a329107

/-!
A standalone proof of Sun's positive-integrality conjecture for OEIS A329107.

The Hecke and Cartier divisibility argument is adapted from @MK-Henry, PR #191684.
The positivity estimate is adapted from @MK-Henry, PR #192145, following @follperson
and @i-qedaudit. The extraction of the power of five and final assembly follow
@perturbedmuffin's reduction, PR #133488.
-/

-- Reduction oeis-a329107.R1 of A329107: a(n) = (Sum{k=0..n-1}(840*k+197)(-1)^k*2430^(n-1-k)*Tk(8,1)*Tk(5,-5)^2)/(n*5^(n-1)), where Tk(b,c) denotes the coefficient of x^k
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is Z.-W. Sun's Conjecture 3.11(i) (arXiv 1911.05456, Electron. Res. Arch. 28 (2020)).
-- This file proves the 5-adic part of the integrality: since X^2 + 5X - 5 = X^2 + 5 (X - 1),
-- 5^ceil(k/2) divides T_k(5,-5), so 5^k divides T_k(5,-5)^2 and every term of the numerator has
-- the factor 5^(n-1-k) * 5^k = 5^(n-1). What is left is the divisibility by n (H1, the arithmetic
-- core of the conjecture) and the positivity of the numerator (H2, an analytic estimate: the
-- normalized partial sums are 197, 111.65, 116.37, 116.30, ... and tend to 189 sqrt(15)/(2 pi)).

namespace OMA.R_oeis_a329107_R1

open OMA.S_oeis_a329107 Polynomial

/-- The core divisibility: after the factor `5^(n-1)` is removed (this file proves it divides
the numerator), `n` divides `∑_{k<n} (840k+197) (-1)^k 486^(n-1-k) T_k(8,1) (T_k(5,-5)^2 / 5^k)`.
The division by `5^k` is exact (`five_pow_dvd_T_sq`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n : ℤ) ∣ ∑ k ∈ Finset.range n,
      (840 * k + 197) * (-1 : ℤ) ^ k * 486 ^ (n - 1 - k) * T k 8 1 * (T k 5 (-5) ^ 2 / 5 ^ k)

/-- The numerator of `a n` is positive for every `n ≥ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    0 < ∑ k ∈ Finset.range n,
      ((840 * k + 197) * (-1 : ℤ) ^ k * 2430 ^ (n - 1 - k) * T k 8 1 * T k 5 (-5) ^ 2 : ℤ)

/-- `5^⌈k/2⌉` divides `T_k(5,-5)`: write `X^2 + 5X - 5 = X^2 + 5 (X - 1)` and expand; the
term `X^(2i) (5 (X - 1))^(k-i)` meets `X^k` only when `2i ≤ k`, and then `k - i ≥ k - k/2`. -/
theorem five_pow_dvd_T (k : ℕ) : (5 : ℤ) ^ (k - k / 2) ∣ T k 5 (-5) := by
  unfold T
  have hP : (X ^ 2 + C (5 : ℤ) * X + C (-5) : ℤ[X]) = X ^ 2 + C 5 * (X - 1) := by
    rw [map_neg]; ring
  rw [hP, add_pow, finsetSum_coeff]
  apply Finset.dvd_sum
  intro i _
  have hterm : (X ^ 2) ^ i * (C (5 : ℤ) * (X - 1)) ^ (k - i) * ((k.choose i : ℕ) : ℤ[X]) =
      X ^ (2 * i) * (C ((5 : ℤ) ^ (k - i)) * ((X - 1) ^ (k - i) * ((k.choose i : ℕ) : ℤ[X]))) := by
    rw [mul_pow, C_pow]; ring
  rw [hterm, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with h
  · exact Dvd.dvd.mul_right (pow_dvd_pow 5 (by omega)) _
  · exact dvd_zero _

/-- `5^k` divides `T_k(5,-5)^2`. -/
theorem five_pow_dvd_T_sq (k : ℕ) : (5 : ℤ) ^ k ∣ T k 5 (-5) ^ 2 := by
  have h := pow_dvd_pow_of_dvd (five_pow_dvd_T k) 2
  rw [← pow_mul] at h
  exact (pow_dvd_pow 5 (by omega)).trans h

/-- The numerator of `a n` is `5^(n-1)` times the sum of `H1`. -/
theorem numerator_eq (n : ℕ) :
    (∑ k ∈ Finset.range n,
      ((840 * k + 197) * (-1 : ℤ) ^ k * 2430 ^ (n - 1 - k) * T k 8 1 * T k 5 (-5) ^ 2 : ℤ)) =
    5 ^ (n - 1) * ∑ k ∈ Finset.range n,
      (840 * k + 197) * (-1 : ℤ) ^ k * 486 ^ (n - 1 - k) * T k 8 1 * (T k 5 (-5) ^ 2 / 5 ^ k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
  obtain ⟨q, hq⟩ := five_pow_dvd_T_sq k
  rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
  have h2430 : (2430 : ℤ) ^ (n - 1 - k) = 486 ^ (n - 1 - k) * 5 ^ (n - 1 - k) := by
    rw [← mul_pow]; norm_num
  have h5 : (5 : ℤ) ^ (n - 1) = 5 ^ (n - 1 - k) * 5 ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [h2430, h5]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329107.main := by
  intro h1 h2 n hn
  obtain ⟨q, hq⟩ := h1 n hn
  have hS := numerator_eq n
  rw [hq] at hS
  have hpos := h2 n hn
  rw [hS] at hpos
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by
    by_contra hneg
    push Not at hneg
    have h5 : (0 : ℤ) < 5 ^ (n - 1) := by positivity
    nlinarith [mul_nonneg (mul_nonneg h5.le hn0.le) (neg_nonneg.mpr hneg)]
  refine ⟨q.toNat, by omega, ?_⟩
  have hqn : ((q.toNat : ℕ) : ℚ) = (q : ℚ) := by
    have : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq0.le
    exact_mod_cast this
  rw [hqn]
  unfold a
  rw [hS]
  have hn0' : (n : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

end OMA.R_oeis_a329107_R1

/- Reuses the A329105 period and Cartier approach and the A328786 diagonal method. -/
/- Hecke7Data -/
section
namespace A329107.HeckeData
def terms:List (ℕ × ℕ × ℤ):=[
 (0,0,22325625),
 (0,1,-18852750),
 (0,2,6824475),
 (0,3,-1267140),
 (0,4,127981),
 (0,5,-8204),
 (0,6,651),
 (0,7,-14),
 (0,8,1),
 (1,0,-18852750),
 (1,1,-14351625),
 (1,2,12330570),
 (1,3,-2635668),
 (1,4,282870),
 (1,5,-1302),
 (1,6,-4284),
 (1,7,189),
 (2,0,6824475),
 (2,1,12330570),
 (2,2,3272983),
 (2,3,-2853494),
 (2,4,284095),
 (2,5,3262),
 (2,6,2107),
 (2,7,-98),
 (3,0,-1267140),
 (3,1,-2635668),
 (3,2,-2853494),
 (3,3,-208579),
 (3,4,301336),
 (3,5,-28133),
 (3,6,980),
 (3,7,-182),
 (4,0,127981),
 (4,1,282870),
 (4,2,284095),
 (4,3,301336),
 (4,4,-3493),
 (4,5,-26936),
 (4,6,1659),
 (4,7,14),
 (5,0,-8204),
 (5,1,-1302),
 (5,2,3262),
 (5,3,-28133),
 (5,4,-26936),
 (5,5,-1883),
 (5,6,1344),
 (5,7,28),
 (6,0,651),
 (6,1,-4284),
 (6,2,2107),
 (6,3,980),
 (6,4,1659),
 (6,5,1344),
 (6,6,259),
 (7,0,-14),
 (7,1,189),
 (7,2,-98),
 (7,3,-182),
 (7,4,14),
 (7,5,28),
 (7,7,-1),
 (8,0,1)
]
end A329107.HeckeData
end
/- Hecke7Checks -/
section
namespace A329107.HeckeData
def diagonalFactor:ℤ:=2^15*3^4*5^4*7*37
set_option maxRecDepth 10000 in
theorem newton_data :
   ((terms.filter fun (i,_,_) => i=8)=[(8,0,1)]) ∧
   ((terms.filter fun (_,j,_) => j=8)=[(0,8,1)]) ∧
   terms.all (fun (i,j,_) => decide (i≤ 8 ∧ j≤ 8 ∧ i+7*j≤ 56 ∧ 7*i+j≤ 56))=true ∧
   ((terms.filter fun (i,j,_) => i+7*j=56)=[(0,8,1),(7,7,-1)]) ∧
   ((terms.filter fun (i,j,_) => 7*i+j=56)=[(7,7,-1),(8,0,1)]):=by decide +kernel
def high:List ℤ:=[1,0,-28,-14,182,98,-189,14,-259]
def mulTrunc (a b:List ℤ):List ℤ:=(List.range 9).map fun n =>
 ((List.range (n+1)).map fun i => a[i]?.getD 0*b[n-i]?.getD 0).sum
def powers (z:List ℤ):ℕ → List ℤ
 | 0 => [1]
 | n+1 => mulTrunc z (powers z n)
def highResidual (z:List ℤ):List ℤ :=
 let ps:=(List.range 9).map (powers z)
 (List.range 9).map fun n => (terms.map fun (i,j,a) =>
   let shift:=56-i-7*j
   if shift≤ n then a*(ps[j]?.getD [])[n-shift]?.getD 0 else 0).sum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem high_branch_jet:highResidual high=List.replicate 9 0 ∧ high[8]?.getD 0= -259:=by decide +kernel
end A329107.HeckeData
end
/- Hecke7Cusp -/
section
namespace A329107.HeckeCusp
open Polynomial
open A329107.HeckeData
noncomputable section
abbrev PS (R:Type*):=PowerSeries R
variable {R:Type*} [CommRing R]
def qterm (e:ℕ×ℕ×ℤ):(PS R)[X] :=
 monomial e.2.1 (PowerSeries.C (e.2.2:R)*PowerSeries.X^(56-e.1-7*e.2.1))
private def lowTest (e:ℕ×ℕ×ℤ):Bool:=decide (e.2.1 < 8)
def lower:List (ℕ×ℕ×ℤ):=terms.filter lowTest
def highEq:(PS R)[X]:=X^8+(lower.map (qterm (R:=R))).sum
set_option maxRecDepth 10000 in
private lemma qterm_degree (e:ℕ×ℕ×ℤ) (he:e ∈ lower):(qterm (R:=R) e).degree < ((8:ℕ):WithBot ℕ):=by
 have h:e.2.1 < 8:=of_decide_eq_true (List.mem_filter.mp he).2
 exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast h)
set_option maxRecDepth 10000 in
private lemma lower_degree:((lower.map (qterm (R:=R))).sum).degree < ((8:ℕ):WithBot ℕ):=by
 generalize he:lower=es
 have hs:∀ e∈es,(qterm (R:=R) e).degree < ((8:ℕ):WithBot ℕ):=by
   intro e hh
   exact qterm_degree e (he.symm ▸ hh)
 clear he
 induction es with
 | nil => rw [List.map_nil,List.sum_nil,degree_zero]
          exact bot_lt_iff_ne_bot.mpr (by decide)
 | cons e es ih =>
   rw [List.map_cons,List.sum_cons]
   exact (degree_add_le _ _).trans_lt (max_lt (hs e (by simp)) (ih fun a ha => hs a (by simp [ha])))
set_option maxRecDepth 10000 in
private lemma high_monic [Nontrivial R]:(highEq (R:=R)).Monic:=by
 have h:=lower_degree (R:=R)
 rw [←degree_X_pow (R:=PS R)] at h
 unfold highEq
 exact Monic.add_of_left (p:=(X:(PS R)[X])^8) (q:=(lower.map (qterm (R:=R))).sum) (monic_X_pow 8) h
set_option maxRecDepth 10000 in
private lemma total_bound (e:ℕ×ℕ×ℤ) (he:e ∈ terms):e.1+7*e.2.1≤ 56 :=
 (of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ he)).2.2.1
set_option maxRecDepth 10000 in
private lemma qterm_map (e:ℕ×ℕ×ℤ) (he:e ∈ terms) :
   (qterm (R:=R) e).map PowerSeries.constantCoeff =
     if e.1+7*e.2.1=56 then monomial e.2.1 (e.2.2:R) else 0:=by
 have hB:=total_bound e he
 by_cases h:e.1+7*e.2.1=56
 · have hh:56-e.1-7*e.2.1=0:=by omega
   simp [qterm,h,hh]
 · have hh:56-e.1-7*e.2.1≠0:=by omega
   simp [qterm,h,PowerSeries.constantCoeff_X,zero_pow hh]
set_option maxRecDepth 10000 in
private lemma map_lower (es:List (ℕ×ℕ×ℤ)) (hs:∀ e∈es,e∈terms) :
   ((es.map (qterm (R:=R))).sum).map PowerSeries.constantCoeff =
     ((es.filter (fun e => e.1+7*e.2.1=56)).map (fun e => monomial e.2.1 (e.2.2:R))).sum:=by
 induction es with
 | nil => simp
 | cons e es ih =>
   have he:=hs e (by simp)
   have H:=ih fun f hf => hs f (by simp [hf])
   by_cases h:e.1+7*e.2.1=56 <;>
     simp [h,qterm_map e he,H,Polynomial.map_add]
set_option maxRecDepth 10000 in
private theorem top_lower:lower.filter (fun (e:ℕ×ℕ×ℤ) => e.1+7*e.2.1=56)=[(7,7,-1)]:=by decide +kernel
set_option maxRecDepth 10000 in
theorem high_mod:(highEq (R:=R)).map PowerSeries.constantCoeff=X^8-X^7:=by
 unfold highEq
 have h:=map_lower (R:=R) lower (fun e he => (List.mem_filter.mp he).1)
 rw [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,h,top_lower]
 simp [monomial_one_right_eq_X_pow,sub_eq_add_neg]
set_option maxRecDepth 10000 in
theorem integral_root:∃ Z:PS ℤ,(highEq (R:=ℤ)).IsRoot Z ∧ PowerSeries.constantCoeff Z=1:=by
 let I:Ideal (PS ℤ):=Ideal.span {PowerSeries.X}
 have hI:∀ z:PS ℤ,z ∈ I ↔ PowerSeries.constantCoeff z=0:=by
   intro z
   change z ∈ Ideal.span {PowerSeries.X} ↔ _
   rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
 have he (f:(PS ℤ)[X]):PowerSeries.constantCoeff (f.eval 1)=(f.map PowerSeries.constantCoeff).eval 1:=by
   rw [Polynomial.eval_map]
   exact (eval₂_at_one (p:=f) PowerSeries.constantCoeff).symm
 have h₀:(highEq (R:=ℤ)).eval 1 ∈ I:=by rw [hI,he,high_mod]; simp
 have hd:PowerSeries.constantCoeff ((highEq (R:=ℤ)).derivative.eval 1)=1:=by
   rw [he,←derivative_map,high_mod,derivative_sub,derivative_X_pow,derivative_X_pow]
   norm_num
 have hu:IsUnit (Ideal.Quotient.mk I ((highEq (R:=ℤ)).derivative.eval 1)):=by
   have H:((highEq (R:=ℤ)).derivative.eval 1)-1 ∈ I:=by rw [hI,map_sub,map_one,hd,sub_self]
   have h:=Ideal.Quotient.eq.mpr H
   rw [h,map_one]
   exact isUnit_one
 obtain ⟨Z,hZ,h1⟩:=HenselianRing.is_henselian (I:=I) _ high_monic 1 h₀ hu
 rw [hI,map_sub,map_one,sub_eq_zero] at h1
 exact ⟨Z,hZ,h1⟩
set_option maxRecDepth 10000 in
private theorem complementary:terms.filter (fun e => !lowTest e)=[(0,8,1)]:=by decide +kernel
set_option maxRecDepth 10000 in
lemma sum_partition {S T:Type*} [AddCommMonoid T] (f:S → T) (r:S → Bool) (ts:List S)
   (t:S) (h:ts.filter (fun e => !r e)=[t]):(ts.map f).sum=( (ts.filter r).map f).sum+f t:=by
 have p:=List.filter_append_perm r ts
 rw [h] at p
 simpa only [List.map_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.sum_append,add_zero] using
   (p.map f).sum_eq.symm
set_option maxRecDepth 10000 in
theorem high_eq_sum:highEq (R:=R)=(terms.map (qterm (R:=R))).sum:=by
 have H:=sum_partition (qterm (R:=R)) lowTest terms (0,8,1) complementary
 have he:qterm (R:=R) (0,8,1)=(X:(PS R)[X])^8:=by
   simp [qterm,monomial_one_right_eq_X_pow]
 have h₂:(lower.map (qterm (R:=R))).sum+qterm (R:=R) (0,8,1)=(terms.map (qterm (R:=R))).sum:=by
   unfold lower
   exact H.symm
 calc
   _=(lower.map (qterm (R:=R))).sum+(X:(PS R)[X])^8:=add_comm _ _
   _=(lower.map (qterm (R:=R))).sum+qterm (0,8,1):=congrArg (fun u => (lower.map (qterm (R:=R))).sum+u) he.symm
   _=_:=h₂
set_option maxRecDepth 10000 in
theorem high_map {S:Type*} [CommRing S] (f:R →+* S) :
   (highEq (R:=R)).map (PowerSeries.map f)=highEq (R:=S):=by
 rw [high_eq_sum,high_eq_sum]
 generalize terms=ts
 induction ts with
 | nil => simp
 | cons e ts ih =>
   simp [qterm,Polynomial.map_add,map_mul,map_pow,PowerSeries.map_C,PowerSeries.map_X,ih]
end
end A329107.HeckeCusp
end
/- Hecke7Jet -/
section
namespace A329107.HeckeJet
open Polynomial A329107.HeckeData A329107.HeckeCusp
open PowerSeries (coeff)
noncomputable section
abbrev candidate:PS ℤ:=PowerSeries.mk (fun n => high[n]?.getD 0)
private lemma sum_range_list (n:ℕ) (f:ℕ → ℤ) :
   ((List.range n).map f).sum=∑ i ∈ Finset.range n,f i:=by
 induction n with
 | zero => simp
 | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp
private lemma mulTrunc_coeff (u v:PS ℤ) (a b:List ℤ)
   (ha:∀ i < 9,coeff i u=a[i]?.getD 0) (hb:∀ i < 9,coeff i v=b[i]?.getD 0)
   (n:ℕ) (hn:n < 9):coeff n (u*v)=(mulTrunc a b)[n]?.getD 0:=by
 rw [mulTrunc,List.getElem?_map,List.getElem?_range]
 simp only [Option.map_some,Option.getD_some]
 rw [sum_range_list,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 apply Finset.sum_congr rfl
 intro i hi
 have h:=Finset.mem_range.mp hi
 rw [ha i (by omega),hb (n-i) (by omega)]
 assumption
private lemma powers_coeff (j n:ℕ) (hn:n < 9) :
   coeff n (candidate^j)=(powers high j)[n]?.getD 0:=by
 induction j generalizing n with
 | zero => cases n <;> simp [powers,PowerSeries.coeff_one]
 | succ j ih =>
   rw [pow_succ',powers]
   exact mulTrunc_coeff _ _ _ _ (by intro i _; exact PowerSeries.coeff_mk _ _) ih n hn
private lemma qterm_coeff (e:ℕ×ℕ×ℤ) (n:ℕ) (hn:n < 9) :
   coeff n ((qterm (R:=ℤ) e).eval candidate) =
     let shift:=56-e.1-7*e.2.1
     if shift≤ n then e.2.2*(powers high e.2.1)[n-shift]?.getD 0 else 0:=by
 let shift:=56-e.1-7*e.2.1
 rw [qterm,eval_monomial]
 change PowerSeries.coeff n (PowerSeries.C e.2.2*PowerSeries.X^shift*candidate^e.2.1)=
   if shift≤ n then e.2.2*(powers high e.2.1)[n-shift]?.getD 0 else 0
 rw [mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
 split_ifs with h
 · rw [powers_coeff _ _ (by omega)]
 · simp
private lemma coeff_list (es:List (ℕ×ℕ×ℤ)) (n:ℕ) :
   coeff n (((es.map (qterm (R:=ℤ))).sum).eval candidate) =
     (es.map fun e => coeff n ((qterm (R:=ℤ) e).eval candidate)).sum:=by
 induction es with
 | nil => simp
 | cons e es ih => simp only [List.map_cons,List.sum_cons,eval_add,map_add,ih]
theorem residual_coeff (n:ℕ) (hn:n < 9) :
   coeff n ((highEq (R:=ℤ)).eval candidate)=(highResidual high)[n]?.getD 0:=by
 rw [high_eq_sum,coeff_list,highResidual,List.getElem?_map,List.getElem?_range]
 simp only [Option.map_some,Option.getD_some]
 apply congrArg List.sum
 apply List.map_congr_left
 intro e hmem
 have h:=(of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ hmem)).2.1
 rw [qterm_coeff e n hn]
 rcases e with ⟨i,j,a⟩
 change j≤ 8 at h
 have hl:j < 9:=by omega
 dsimp only
 rw [List.getElem?_map,List.getElem?_range]
 · rfl
 · exact hl
 · exact hn
theorem high_approximation:(PowerSeries.X:PS ℤ)^9 ∣ (highEq (R:=ℤ)).eval candidate:=by
 apply PowerSeries.X_pow_dvd_iff.mpr
 intro n hn
 rw [residual_coeff n hn,high_branch_jet.1]
 rw [List.getElem?_replicate]
 simp [hn]
private lemma taylor_factor {R:Type*} [CommRing R] (p:R[X]) (u v:R) :
   p.eval u-p.eval v=(u-v)*(p.derivative.eval v+(u-v)*((taylor v p).divX.divX).eval (u-v)):=by
 let q:=taylor v p
 have h:=congrArg (eval (u-v)) q.X_mul_divX_add
 have h':=congrArg (eval (u-v)) q.divX.X_mul_divX_add
 simp only [eval_add,eval_mul,eval_C,eval_X,coeff_divX,zero_add] at h h'
 have he:q.eval (u-v)=p.eval u:=taylor_eval_sub _ _ _
 have h0:q.coeff 0=p.eval v:=taylor_coeff_zero _ _
 have h1:q.coeff 1=p.derivative.eval v:=taylor_coeff_one _ _
 rw [h0,he] at h
 rw [h1] at h'
 linear_combination -h-(u-v)*h'
theorem deriv_const {R:Type*} [CommRing R] (v:PS R) (hv:PowerSeries.constantCoeff v=1) :
   PowerSeries.constantCoeff ((highEq (R:=R)).derivative.eval v)=1:=by
 rw [←eval₂_at_apply,hv, ←eval_map,←derivative_map,high_mod,derivative_sub,derivative_X_pow,derivative_X_pow]
 norm_num
theorem root_jet (Z:PS ℤ) (hZ:(highEq (R:=ℤ)).IsRoot Z)
   (h1:PowerSeries.constantCoeff Z=1):coeff 8 Z= -259:=by
 have hC:PowerSeries.constantCoeff candidate=1:=by
   rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk]
   rfl
 have H:=taylor_factor (highEq (R:=ℤ)) candidate Z
 change (highEq (R:=ℤ)).eval Z=0 at hZ
 rw [hZ,sub_zero] at H
 have HD:=high_approximation
 rw [H] at HD
 let A:=(highEq (R:=ℤ)).derivative.eval Z +
   (candidate-Z)*((taylor Z (highEq (R:=ℤ))).divX.divX).eval (candidate-Z)
 change (PowerSeries.X:PS ℤ)^9∣(candidate-Z)*A at HD
 have ha:IsUnit A:=by
   apply PowerSeries.isUnit_iff_constantCoeff.mpr
   dsimp [A]
   rw [map_add,map_mul,map_sub,hC,h1,sub_self,zero_mul,add_zero,deriv_const _ h1]
   exact isUnit_one
 have HH:(PowerSeries.X:PS ℤ)^9 ∣ candidate-Z:=ha.dvd_mul_right.mp HD
 have hx:=PowerSeries.X_pow_dvd_iff.mp HH 8 (by decide)
 rw [map_sub,sub_eq_zero,PowerSeries.coeff_mk,high_branch_jet.2] at hx
 exact hx.symm
end
end A329107.HeckeJet
end
/- Hecke7Eisenstein -/
section
namespace A329107.HeckeCusp
open Polynomial
noncomputable section
variable {K:Type*} [Field K]
theorem cusp_eisenstein (f:(PS K)[X]) (hf:f.Monic)
   (hm:f.map (PowerSeries.constantCoeff:PS K →+* K)=X^8) (u:PS K) (hu:(PowerSeries.constantCoeff:PS K →+* K) u=0) (huu:u≠0)
   (hroot:f.IsRoot u) (c:PS K) (hc:IsUnit c)
   (h₀:f.coeff 0=-(u*((PowerSeries.X:PS K)*c))) :
   ∃ g:(PS K)[X],f=(X-C u)*g ∧ g.Monic ∧ g.natDegree=7 ∧
     Irreducible (g.map (algebraMap (PS K) (LaurentSeries K))):=by
 have hdiv:X-C u ∣ f:=dvd_iff_isRoot.mpr hroot
 obtain ⟨g,hg⟩:=hdiv
 have hgM:g.Monic:=(monic_X_sub_C u).of_mul_monic_left (hg ▸ hf)
 have hgel:g.map (PowerSeries.constantCoeff:PS K →+* K)=X^7:=by
   have H:=congrArg (Polynomial.map (PowerSeries.constantCoeff:PS K →+* K)) hg
   rw [hm,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,hu,map_zero,sub_zero] at H
   rw [show (X:K[X])^8=X*X^7 by ring] at H
   exact mul_left_cancel₀ X_ne_zero H.symm
 have hd:g.natDegree=7:=by
   rw [←hgM.natDegree_map (PowerSeries.constantCoeff:PS K →+* K),hgel,natDegree_X_pow]
 have hh:g.coeff 0=(PowerSeries.X:PS K)*c:=by
   have H:=congrArg (fun q:(PS K)[X] => q.coeff 0) hg
   rw [h₀,mul_coeff_zero,coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub,neg_mul] at H
   exact (mul_left_cancel₀ huu (neg_injective H)).symm
 let I:Ideal (PS K):=Ideal.span {(PowerSeries.X:PS K)}
 have hI:I.IsPrime:=PowerSeries.span_X_isPrime
 have hI_mem (z:PS K):z∈I ↔ (PowerSeries.constantCoeff:PS K →+* K) z=0:=by
   change z∈Ideal.span {(PowerSeries.X:PS K)} ↔ _
   rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
 have heis:g.IsEisensteinAt I:=by
   apply hgM.isEisensteinAt_of_mem_of_notMem hI.ne_top
   · intro n hn
     rw [hd] at hn
     rw [hI_mem,←Polynomial.coeff_map,hgel,coeff_X_pow]
     simp [show n≠7 by omega]
   · rw [hh]
     change _∉Ideal.span {(PowerSeries.X:PS K)}^2
     rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_two,mul_dvd_mul_iff_left PowerSeries.X_ne_zero]
     intro he
     have hn:=(isUnit_of_dvd_unit he hc).map (PowerSeries.constantCoeff:PS K →+* K)
     rw [PowerSeries.constantCoeff_X] at hn
     exact not_isUnit_zero hn
 have hG:=heis.irreducible hI hgM.isPrimitive (by omega)
 exact ⟨g,hg,hgM,hd,(hgM.irreducible_iff_irreducible_map_fraction_map).mp hG⟩
theorem small_factor (f h g:K[X]) (u w:K) (hw:w≠0) (hg:Irreducible g)
   (hd:g.natDegree=7) (hf:f=C w*(X-C u)*g) (hh:h∣f)
   (hpos:0 < h.natDegree) (hlt:h.natDegree < 7):h.natDegree=1:=by
 obtain ⟨q,hq⟩:=hh
 have hC:IsUnit (C w:K[X]):=(isUnit_iff_ne_zero.mpr hw).map C
 have hF0:f≠0:=by rw [hf]; exact mul_ne_zero (mul_ne_zero hC.ne_zero (X_sub_C_ne_zero u)) hg.ne_zero
 have hH0:h≠0:=left_ne_zero_of_mul (hq ▸ hF0)
 have hQ0:q≠0:=right_ne_zero_of_mul (hq ▸ hF0)
 have hX0:(X:K[X])-C u≠0:=X_sub_C_ne_zero u
 have hD:f.natDegree=8:=by
   rw [hf,natDegree_mul (mul_ne_zero hC.ne_zero hX0) hg.ne_zero,
     natDegree_mul hC.ne_zero hX0,natDegree_C,natDegree_X_sub_C,hd]
 have hS:h.natDegree+q.natDegree=8:=by rwa [hq,natDegree_mul hH0 hQ0] at hD
 have hPr:=hg.prime
 have hdiv:g ∣ h*q:=hq ▸ hf ▸ dvd_mul_left _ _
 rcases hPr.dvd_mul.mp hdiv with hbad|hok
 · have:=natDegree_le_of_dvd hbad hH0
   omega
 · have:=natDegree_le_of_dvd hok hQ0
   omega
theorem only_root (f g:K[X]) (u w x:K) (hw:w≠0) (hg:Irreducible g)
   (hd:g.natDegree=7) (hf:f=C w*(X-C u)*g) (hx:f.IsRoot x):x=u:=by
 change f.eval x=0 at hx
 rw [hf,eval_mul,eval_mul,eval_C,eval_sub,eval_X,eval_C] at hx
 rcases mul_eq_zero.mp hx with hh|hh
 · exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hw)
 · have hdiv:X-C x ∣ g:=dvd_iff_isRoot.mpr hh
   obtain ⟨b,hb⟩:=hdiv
   rcases hg.2 hb with h|h
   · have h₀:=isUnit_iff_degree_eq_zero.mp h
     rw [degree_X_sub_C] at h₀
     exact False.elim (by exact one_ne_zero h₀)
   · have h₀:=isUnit_iff_degree_eq_zero.mp h
     have hd':=natDegree_eq_of_degree_eq (q:=(1:K[X])) (by simpa using h₀)
     rw [hb,natDegree_mul (X_sub_C_ne_zero x) h.ne_zero,natDegree_X_sub_C,hd',natDegree_one] at hd
     omega
end
end A329107.HeckeCusp
end
/- Hecke7Reciprocal -/
section
namespace A329107.HeckeCusp
open Polynomial A329107.HeckeData
noncomputable section
variable {K:Type*} [Field K]
def reciprocalTerm (e:ℕ×ℕ×ℤ):(PS K)[X] :=
 monomial (8-e.2.1) (PowerSeries.C (e.2.2:K)*(PowerSeries.X:PS K)^(8-e.1))
def reciprocal:(PS K)[X]:=(terms.map (reciprocalTerm (K:=K))).sum
private def edge (i:ℕ) (e:ℕ×ℕ×ℤ):Bool:=decide (e.1=i)
private def slice (j:ℕ) (e:ℕ×ℕ×ℤ):Bool:=decide (e.2.1=j)
set_option maxRecDepth 10000 in
private theorem atEdge:terms.filter (edge 8)=[(8,0,1)]:=newton_data.1
set_option maxRecDepth 10000 in
private theorem atSlice:terms.filter (slice 8)=[(0,8,1)]:=newton_data.2.1
set_option maxRecDepth 10000 in
private lemma indices (e:ℕ×ℕ×ℤ) (he:e ∈ terms):e.1≤ 8 ∧ e.2.1≤ 8:=by
 have H:=of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ he)
 exact ⟨H.1,H.2.1⟩
set_option maxRecDepth 10000 in
private lemma sum_filter {α β} [AddMonoid β] (l:List α) (s:α → Bool) (f:α → β)
   (hf:∀ a ∈ l,s a=false → f a=0):(l.map f).sum=((l.filter s).map f).sum:=by
 induction l with
 | nil => simp
 | cons a l ih =>
   have h:=ih (fun a ha => hf a (by simp [ha]))
   cases H:s a with
   | false => simp [H,h,hf a (by simp) H]
   | true => simp [H,h]
set_option maxRecDepth 10000 in
private lemma mapped_sum {α β γ} [AddMonoid β] [AddMonoid γ] (f:β →+ γ) (g:α → β) (l:List α) :
   f (l.map g).sum=(l.map (fun x => f (g x))).sum:=by
 induction l with
 | nil => simp
 | cons x l ih => simp [ih]
set_option maxRecDepth 10000 in
private lemma term_mod (e:ℕ×ℕ×ℤ) (he:e ∈ terms) (h:edge 8 e=false) :
   (reciprocalTerm (K:=K) e).map (PowerSeries.constantCoeff:PS K →+* K)=0:=by
 have he':e.1≠8:=fun H => by simp [edge,H] at h
 have hh:8-e.1≠0:=by have H:=(indices e he).1; omega
 simp [reciprocalTerm,PowerSeries.constantCoeff_X,zero_pow hh]
set_option maxRecDepth 10000 in
theorem reciprocal_mod:(reciprocal (K:=K)).map (PowerSeries.constantCoeff:PS K →+* K)=X^8:=by
 have H:=mapped_sum (Polynomial.mapRingHom (PowerSeries.constantCoeff:PS K →+* K)).toAddMonoidHom (reciprocalTerm (K:=K)) terms
 change (reciprocal (K:=K)).map (PowerSeries.constantCoeff:PS K →+* K)=(terms.map (fun e => (reciprocalTerm (K:=K) e).map (PowerSeries.constantCoeff:PS K →+* K))).sum at H
 exact H.trans ((sum_filter terms (edge 8) (fun e => (reciprocalTerm (K:=K) e).map (PowerSeries.constantCoeff:PS K →+* K)) term_mod).trans (by
   rw [atEdge]
   simp [reciprocalTerm,monomial_one_right_eq_X_pow]))
set_option maxRecDepth 10000 in
private lemma term_coeff_zero (e:ℕ×ℕ×ℤ) (he:e ∈ terms) (h:slice 8 e=false) :
   (reciprocalTerm (K:=K) e).coeff 0=0:=by
 have he':e.2.1≠8:=fun H => by simp [slice,H] at h
 have hh:8-e.2.1≠0:=by have H:=(indices e he).2; omega
 simp [reciprocalTerm,coeff_monomial,hh]
set_option maxRecDepth 10000 in
theorem reciprocal_const:(reciprocal (K:=K)).coeff 0=(PowerSeries.X:PS K)^8:=by
 have H:=mapped_sum (Polynomial.constantCoeff (R:=PS K)).toAddMonoidHom (reciprocalTerm (K:=K)) terms
 change (reciprocal (K:=K)).coeff 0=(terms.map (fun e => (reciprocalTerm (K:=K) e).coeff 0)).sum at H
 exact H.trans ((sum_filter terms (slice 8) (fun e => (reciprocalTerm (K:=K) e).coeff 0) term_coeff_zero).trans (by
   rw [atSlice]
   simp [reciprocalTerm]
   rw [← C_pow,coeff_C_zero]))
set_option maxRecDepth 10000 in
private lemma sum_degree_le {R S:Type*} [Semiring R] (f:S → R[X]) (l:List S) (d:ℕ)
   (hf:∀ a ∈ l,(f a).degree≤ d):(l.map f).sum.degree≤ d:=by
 induction l with
 | nil => simp
 | cons a l ih =>
   simp only [List.map_cons,List.sum_cons]
   exact (degree_add_le ..).trans (max_le (hf a (by simp)) (ih fun a ha => hf a (by simp [ha])))
set_option maxRecDepth 10000 in
theorem reciprocal_degree:(reciprocal (K:=K)).natDegree=8:=by
 have hu:(reciprocal (K:=K)).degree≤ (8:ℕ):=by
   apply sum_degree_le
   intro a _
   exact (degree_monomial_le ..).trans (by exact_mod_cast Nat.sub_le 8 a.2.1)
 have hl:=degree_map_le (p:=reciprocal (K:=K)) (f:=(PowerSeries.constantCoeff:PS K →+* K))
 rw [reciprocal_mod,degree_X_pow] at hl
 exact (natDegree_eq_of_degree_eq (q:=(X:(PS K)[X])^8) ((le_antisymm hu hl).trans (degree_X_pow 8).symm)).trans (natDegree_X_pow 8)
set_option maxRecDepth 10000 in
private lemma term_scale (e:ℕ×ℕ×ℤ) (he:e ∈ terms) (z u:PS K) (hu:z*u=(PowerSeries.X:PS K)^7) :
   z^8*(reciprocalTerm e).eval u=(PowerSeries.X:PS K)^8*(qterm e).eval z:=by
 rcases e with ⟨i,j,a⟩
 let e:ℕ×ℕ×ℤ:=(i,j,a)
 change e ∈ terms at he
 obtain ⟨hi,hj⟩:=indices e he
 have hw:=(of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ he)).2.2.1
 change i≤ 8 at hi
 change j≤ 8 at hj
 change i+7*j≤ 56 at hw
 have ha:e.2.1+(8-e.2.1)=8:=by
   change j+(8-j)=8
   omega
 have hb:(8-e.1)+7*(8-e.2.1)=8+(56-e.1-7*e.2.1):=by
   change (8-i)+7*(8-j)=8+(56-i-7*j)
   omega
 rw [reciprocalTerm,qterm,eval_monomial,eval_monomial]
 calc
   _=PowerSeries.C (e.2.2:K)*(PowerSeries.X:PS K)^(8-e.1)*(z^(e.2.1+(8-e.2.1))*u^(8-e.2.1)):=by rw [ha]; ring
   _=PowerSeries.C (e.2.2:K)*((PowerSeries.X:PS K)^((8-e.1)+7*(8-e.2.1))*z^e.2.1):=by
     rw [pow_add z,pow_add (PowerSeries.X:PS K),pow_mul (PowerSeries.X:PS K), ←hu,mul_pow]; ring
   _=_:=by rw [hb,pow_add]; ring
set_option maxRecDepth 10000 in
private lemma scaled_sum {α R} [CommRing R] (l:List α) (f g:α → R[X]) (a b k l':R)
   (h:∀ e∈l,a*(f e).eval k=b*(g e).eval l') :
   a*((l.map f).sum).eval k=b*((l.map g).sum).eval l':=by
 induction l with
 | nil => simp
 | cons e l ih =>
   simp only [List.map_cons,List.sum_cons,eval_add,mul_add]
   rw [h e (by simp),ih (fun a ha => h a (by simp [ha]))]
set_option maxRecDepth 10000 in
theorem reciprocal_roots (z u:PS K) (hZ:(highEq (R:=K)).IsRoot z)
   (hz:z≠0) (hu:z*u=(PowerSeries.X:PS K)^7):(reciprocal (K:=K)).IsRoot u:=by
 have hh:=scaled_sum terms (reciprocalTerm (K:=K)) (qterm (R:=K)) (z^8) ((PowerSeries.X:PS K)^8) u z
   (fun e he => term_scale e he z u hu)
 change z^8*(reciprocal (K:=K)).eval u=(PowerSeries.X:PS K)^8*((terms.map (qterm (R:=K))).sum).eval z at hh
 rw [←high_eq_sum,hZ,mul_zero] at hh
 exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hz)
set_option maxRecDepth 10000 in
theorem reciprocal_factor (z:PS K) (hZ:(highEq (R:=K)).IsRoot z) (hz:(PowerSeries.constantCoeff:PS K →+* K) z=1) :
   ∃ (u:PS K) (w:(PS K)ˣ) (g:(PS K)[X]),
     z*u=(PowerSeries.X:PS K)^7 ∧ reciprocal (K:=K)=C (w:PS K)*(X-C u)*g ∧ g.Monic ∧ g.natDegree=7 ∧
     Irreducible (g.map (algebraMap (PS K) (LaurentSeries K))):=by
 let r:=reciprocal (K:=K)
 have hL:(PowerSeries.constantCoeff:PS K →+* K) r.leadingCoeff=1:=by
   change (PowerSeries.constantCoeff:PS K →+* K) (r.coeff r.natDegree)=1
   have H:=reciprocal_degree (K:=K)
   change r.natDegree=8 at H
   rw [H,←Polynomial.coeff_map,reciprocal_mod,coeff_X_pow_self]
 have hU:IsUnit r.leadingCoeff:=PowerSeries.isUnit_iff_constantCoeff.mpr (hL ▸ isUnit_one)
 obtain ⟨w,hw⟩:=hU
 let f:(PS K)[X]:=C (↑w⁻¹:PS K)*r
 have hMonic:f.Monic:=by
   change leadingCoeff (C (↑w⁻¹:PS K)*r)=1
   rw [leadingCoeff_mul,leadingCoeff_C,←hw,Units.inv_mul]
 have hw1:(PowerSeries.constantCoeff:PS K →+* K) (w:PS K)=1:=hw.trans rfl ▸ hL
 have hwi:(PowerSeries.constantCoeff:PS K →+* K) (↑w⁻¹:PS K)=1:=by
   have H:=congrArg (PowerSeries.constantCoeff:PS K →+* K) (Units.inv_mul w)
   simpa only [map_mul,hw1,mul_one,map_one] using H
 have hm:f.map (PowerSeries.constantCoeff:PS K →+* K)=X^8:=by
   simp only [f,Polynomial.map_mul,Polynomial.map_C,hwi,Polynomial.C_1,one_mul,r,reciprocal_mod]
 have huZ:IsUnit z:=PowerSeries.isUnit_iff_constantCoeff.mpr (hz ▸ isUnit_one)
 obtain ⟨zw,hzw⟩:=huZ
 let u:=(↑zw⁻¹:PS K)*(PowerSeries.X:PS K)^7
 have hu:z*u=(PowerSeries.X:PS K)^7:=by
   change z*((↑zw⁻¹:PS K)*(PowerSeries.X:PS K)^7)=_
   rw [←hzw,←mul_assoc,Units.mul_inv,one_mul]
 have hZ0:z≠0:=by intro H; rw [H,map_zero] at hz; exact zero_ne_one hz
 have hU0:u≠0:=by intro H; rw [H,mul_zero] at hu; exact pow_ne_zero 7 PowerSeries.X_ne_zero hu.symm
 have hur:(PowerSeries.constantCoeff:PS K →+* K) u=0:=by simp [u,PowerSeries.constantCoeff_X]
 have hroot:f.IsRoot u:=by
   change (C (↑w⁻¹:PS K)*r).eval u=0
   rw [eval_mul,reciprocal_roots z u hZ hZ0 hu,mul_zero]
 let c:PS K:=-(↑w⁻¹:PS K)*z
 have hCU:IsUnit c:=(w⁻¹.isUnit.neg).mul (hzw ▸ zw.isUnit)
 have h₀:f.coeff 0= -(u*((PowerSeries.X:PS K)*c)):=by
   change (C (↑w⁻¹:PS K)*r).coeff 0=_
   rw [coeff_C_mul,reciprocal_const]
   calc
     _=(↑w⁻¹:PS K)*((PowerSeries.X:PS K)*(z*u)):=by rw [hu]; ring
     _=_:=by dsimp [c]; ring
 obtain ⟨g,hg,hmg,hdg,hig⟩:=cusp_eisenstein f hMonic hm u hur hU0 hroot c hCU h₀
 refine ⟨u,w,g,hu,?_,hmg,hdg,hig⟩
 calc
   _=C (w:PS K)*f:=by simp [f,←mul_assoc,←C_mul,r]
   _=_:=by rw [hg,mul_assoc]
end
end A329107.HeckeCusp
end
/- LaurentDerivative -/
section
namespace A329105.LaurentDerivative
variable {R:Type*} [CommRing R]
noncomputable def euler (s:LaurentSeries R):LaurentSeries R :=
 HahnSeries.ofSuppBddBelow (fun n => n • s.coeff n) ⟨s.order,fun n h => by
   exact le_of_not_gt (fun hl => h (by dsimp only; rw [HahnSeries.coeff_eq_zero_of_lt_order hl,smul_zero]))⟩
@[simp] theorem coeff_euler (s:LaurentSeries R) (n:ℤ):(euler s).coeff n=n • s.coeff n:=rfl
private theorem supp_euler (s:LaurentSeries R):(euler s).support ⊆ s.support:=by
 intro n hn
 contrapose! hn
 simp only [HahnSeries.mem_support,ne_eq,not_not] at hn ⊢
 simp [hn]
private noncomputable def eulerAdd:LaurentSeries R →+ LaurentSeries R where
 toFun:=euler
 map_zero':=by ext1; funext n; simp only [coeff_euler,HahnSeries.coeff_zero,smul_zero]
 map_add' s t:=by ext1; funext n; simp only [coeff_euler,HahnSeries.coeff_add,smul_add]
noncomputable def eulerDeriv [Algebra ℤ (LaurentSeries R)]:Derivation ℤ (LaurentSeries R) (LaurentSeries R) where
 toFun:=eulerAdd
 map_add':=map_add eulerAdd
 map_smul' c s:=by
   rw [Algebra.smul_def c s,eq_intCast (algebraMap ℤ (LaurentSeries R)) c, ← zsmul_eq_mul]
   exact map_zsmul eulerAdd c s
 map_one_eq_zero':=by
   ext1; funext n
   change (euler 1).coeff n=_
   simp only [coeff_euler,HahnSeries.coeff_zero,HahnSeries.coeff_one]
   split_ifs with h
   · subst n; simp
   · simp
 leibniz' s t:=by
   change euler (s*t)=s*euler t+t*euler s
   rw [mul_comm t]
   ext1; funext n
   simp only [coeff_euler,HahnSeries.coeff_add',Pi.add_apply]
   rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul_right' t.isPWO_support (supp_euler t),
     HahnSeries.coeff_mul_left' s.isPWO_support (supp_euler s),Finset.smul_sum,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro ij hij
   rw [← (Finset.mem_antidiagonal.mp hij).2.2]
   simp only [coeff_euler,add_smul,zsmul_eq_mul]
   ring
open scoped PowerSeries
noncomputable def ins:R⟦X⟧ →+* LaurentSeries R:=HahnSeries.ofPowerSeries ℤ R
noncomputable def v:LaurentSeries R:=HahnSeries.single 1 1
noncomputable def vneg:LaurentSeries R:=HahnSeries.single (-1) 1
@[simp] theorem ins_X:ins (PowerSeries.X:R⟦X⟧)=v:=HahnSeries.ofPowerSeries_X
theorem v_mul_vneg:(v:LaurentSeries R)*vneg=1:=by
 simp [v,vneg,HahnSeries.single_mul_single]
variable [Algebra ℤ (LaurentSeries R)]
noncomputable def diff:Derivation ℤ (LaurentSeries R) (LaurentSeries R):=(vneg:LaurentSeries R) • (eulerDeriv (R:=R))
@[simp] theorem diff_coeff (f:LaurentSeries R) (n:ℤ) :
   (diff f).coeff n=(n+1) • f.coeff (n+1):=by
 rw [diff,Derivation.smul_apply,smul_eq_mul]
 change (vneg*euler f).coeff n=_
 simp [vneg,HahnSeries.coeff_single_mul,sub_neg_eq_add,coeff_euler]
@[simp] theorem diff_v:diff (v:LaurentSeries R)=1:=by
 ext1; funext n
 simp only [diff_coeff,v,HahnSeries.coeff_single,HahnSeries.coeff_one]
 by_cases hn:n=0
 · subst n; simp
 · have h:n+1≠1:=by omega
   simp [h,hn]
@[simp] theorem ins_coeff_neg (f:R⟦X⟧) (n:ℤ) (hn:n < 0):(ins f).coeff n=0:=by
 change (HahnSeries.ofPowerSeries ℤ R f).coeff n=0
 rw [HahnSeries.ofPowerSeries_apply]
 apply HahnSeries.embDomain_notin_image_support
 intro h
 rcases h with ⟨j,_,hj⟩
 change (j:ℤ)=n at hj
 omega
@[simp] theorem diff_ins (F:R⟦X⟧):diff (ins F)=ins (PowerSeries.derivative R F):=by
 ext1; funext n
 rw [diff_coeff]
 by_cases hn:0≤ n
 · lift n to ℕ using hn
   rw [← Int.natCast_succ]
   rw [ins,HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_derivative]
   simp only [zsmul_eq_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.succ_eq_add_one,Nat.cast_succ]
   ring
 · rw [ins_coeff_neg (PowerSeries.derivative R F) n (by omega)]
   by_cases h:n+1=0
   · rw [h,zero_smul]
   · rw [ins_coeff_neg _ _ (by omega),smul_zero]
end A329105.LaurentDerivative
end
/- Hecke7Irreducible -/
section
namespace A329107.HeckeIrreducible
open A329105 LaurentDerivative HeckeData HeckeCusp Polynomial
noncomputable section
variable {K:Type*}
section Generic
variable [CommRing K]
def term (e:ℕ×ℕ×ℤ):(K[X])[X]:=monomial e.2.1 (monomial e.1 (e.2.2:K))
def curve:(K[X])[X]:=(terms.map (term (K:=K))).sum
def infEval:K[X] →+* LaurentSeries K:=eval₂RingHom HahnSeries.C (LaurentDerivative.vneg:LaurentSeries K)
def cuspEval (z:PS K):(K[X])[X] →+* LaurentSeries K:=eval₂RingHom infEval ((LaurentDerivative.vneg:LaurentSeries K)^7*(LaurentDerivative.ins (R:=K)) z)
private def lt8 (e:ℕ×ℕ×ℤ):Bool:=decide (e.2.1 < 8)
set_option maxRecDepth 10000 in
private lemma upper_edge:terms.filter (fun e => !lt8 e)=[(0,8,1)]:=by decide +kernel
set_option maxRecDepth 10000 in
private lemma indices (e:ℕ×ℕ×ℤ) (he:e ∈ terms):e.1≤ 8 ∧ e.2.1≤ 8:=by
 have H:=of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ he)
 exact ⟨H.1,H.2.1⟩
set_option maxRecDepth 10000 in
private lemma small_terms:((terms.filter lt8).map (term (K:=K))).sum.degree < ((8:ℕ):WithBot ℕ):=by
 let l:=terms.filter lt8
 have h (e) (he:e ∈ l):(term (K:=K) e).degree < ((8:ℕ):WithBot ℕ):=by
   have H:=of_decide_eq_true (List.mem_filter.mp he).2
   exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast H)
 change (l.map (term (K:=K))).sum.degree < _
 clear_value l
 induction l with
 | nil => rw [List.map_nil,List.sum_nil,degree_zero]; exact bot_lt_iff_ne_bot.mpr (by decide)
 | cons a l ih =>
   rw [List.map_cons,List.sum_cons]
   exact (degree_add_le ..).trans_lt (max_lt (h a (by simp)) (ih fun a ha => h a (by simp [ha])))
set_option maxRecDepth 10000 in
theorem curve_monic [Nontrivial K]:(curve (K:=K)).Monic:=by
 have he:=sum_partition (term (K:=K)) lt8 terms (0,8,1) upper_edge
 have H:term (K:=K) (0,8,1)=X^8:=by
   simp [term,monomial_one_right_eq_X_pow]
 change (curve (K:=K))=_ at he
 rw [he,H,add_comm]
 have hd:=small_terms (K:=K)
 rw [←degree_X_pow (R:=K[X])] at hd
 exact (monic_X_pow 8).add_of_left hd
set_option maxRecDepth 10000 in
theorem curve_degree [Nontrivial K]:(curve (K:=K)).natDegree=8:=by
 have he:=sum_partition (term (K:=K)) lt8 terms (0,8,1) upper_edge
 have H:term (K:=K) (0,8,1)=X^8:=by simp [term,monomial_one_right_eq_X_pow]
 change (curve (K:=K))=_ at he
 have hd:=small_terms (K:=K)
 rw [←degree_X_pow (R:=K[X])] at hd
 rw [he,H,add_comm,natDegree_add_eq_left_of_degree_lt hd,natDegree_X_pow]
set_option maxRecDepth 10000 in
@[simp] theorem inf_monomial (i:ℕ) (c:K):infEval (monomial i c)=HahnSeries.C c*(LaurentDerivative.vneg:LaurentSeries K)^i :=
 eval₂_monomial ..
set_option maxRecDepth 10000 in
private lemma ins_C (a:K):(LaurentDerivative.ins (R:=K)) (PowerSeries.C a)=HahnSeries.C a:=HahnSeries.ofPowerSeries_C _
set_option maxRecDepth 10000 in
private lemma v_cancel [Nontrivial K] (i:ℕ) (hi:i≤ 8):(LaurentDerivative.v:LaurentSeries K)^8*(LaurentDerivative.vneg:LaurentSeries K)^i=(LaurentDerivative.v:LaurentSeries K)^(8-i):=by
 have H:(LaurentDerivative.v:LaurentSeries K)^i*(LaurentDerivative.vneg:LaurentSeries K)^i=1:=by rw [←mul_pow,v_mul_vneg,one_pow]
 calc
   _=(LaurentDerivative.v:LaurentSeries K)^((8-i)+i)*(LaurentDerivative.vneg:LaurentSeries K)^i:=by rw [Nat.sub_add_cancel hi]
   _=_:=by rw [pow_add,mul_assoc,H,mul_one]
set_option maxRecDepth 10000 in
private lemma vneg_pow_generic (n:ℕ):((LaurentDerivative.vneg:LaurentSeries K):LaurentSeries K)^n=HahnSeries.single (-(n:ℤ)) 1:=by
 induction n with
 | zero => simp [HahnSeries.single_zero_one]
 | succ n ih =>
   rw [pow_succ,ih,LaurentDerivative.vneg,HahnSeries.single_mul_single,mul_one,Nat.cast_succ,neg_add_rev,add_comm]
set_option maxRecDepth 10000 in
private lemma inf_coeff (p:K[X]) (n:ℕ):(infEval p).coeff (-(n:ℤ))=p.coeff n:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp [map_add,HahnSeries.coeff_add,hp,hq]
 | monomial j c =>
   rw [inf_monomial,vneg_pow_generic,mul_comm,HahnSeries.coeff_single_mul,coeff_monomial]
   by_cases h:j=n
   · subst j; simp [HahnSeries.C]
   · have h':(-(n:ℤ))-(-(j:ℤ))≠0:=by omega
     rw [if_neg h,one_mul]
     change (HahnSeries.single 0 c).coeff (-(n:ℤ)-(-(j:ℤ)))=0
     rw [HahnSeries.coeff_single,if_neg h']
set_option maxRecDepth 10000 in
theorem inf_injective:Function.Injective (infEval (K:=K)):=by
 intro p q h
 ext n
 rw [←inf_coeff p,←inf_coeff q,h]
set_option maxRecDepth 10000 in
private lemma cusp_term (z:PS K) (e:ℕ×ℕ×ℤ) (he:e ∈ terms) :
   (LaurentDerivative.v:LaurentSeries K)^56*cuspEval z (term e)=(LaurentDerivative.ins (R:=K)) ((qterm (R:=K) e).eval z):=by
 rcases e with ⟨i,j,a⟩
 have hh:=(of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ he)).2.2.1
 change i+7*j≤ 56 at hh
 have hsum:(56-i-7*j)+(i+7*j)=56:=by omega
 have hpow:(LaurentDerivative.v:LaurentSeries K)^56=((LaurentDerivative.v:LaurentSeries K):LaurentSeries K)^(56-i-7*j)*(LaurentDerivative.v:LaurentSeries K)^(i+7*j):=by rw [←pow_add,hsum]
 have hcancel:(LaurentDerivative.v:LaurentSeries K)^(i+7*j)*(LaurentDerivative.vneg:LaurentSeries K)^(i+7*j)=1:=by rw [←mul_pow,v_mul_vneg,one_pow]
 change (LaurentDerivative.v:LaurentSeries K)^56*eval₂ infEval ((LaurentDerivative.vneg:LaurentSeries K)^7*(LaurentDerivative.ins (R:=K)) z) (term (i,j,a))=_
 simp only [term,qterm,eval₂_monomial,inf_monomial,eval_monomial,map_mul,map_pow,ins_C,ins_X,mul_pow,←pow_mul]
 rw [hpow]
 have H:=hcancel
 rw [pow_add (LaurentDerivative.vneg:LaurentSeries K)] at H
 linear_combination HahnSeries.C (a:K)*(LaurentDerivative.v:LaurentSeries K)^(56-i-7*j)*((LaurentDerivative.ins (R:=K)) z)^j*(H)
set_option maxRecDepth 10000 in
theorem cusp_curve (z:PS K) (hZ:(highEq (R:=K)).IsRoot z):cuspEval z (curve (K:=K))=0:=by
 have h (l:List (ℕ×ℕ×ℤ)) (hl:∀ a∈l,a∈terms) :
     (LaurentDerivative.v:LaurentSeries K)^56*cuspEval z (l.map (term (K:=K))).sum=(LaurentDerivative.ins (R:=K)) (((l.map (qterm (R:=K))).sum).eval z):=by
   induction l with
   | nil => simp
   | cons a l ih =>
     simp only [List.map_cons,List.sum_cons,eval_add,map_add,mul_add]
     rw [cusp_term z a (hl a (by simp)),ih (fun a ha => hl a (by simp [ha]))]
 have he:=h terms (fun _ h => h)
 rw [←high_eq_sum,hZ,map_zero] at he
 have hu:IsUnit ((LaurentDerivative.v:LaurentSeries K):LaurentSeries K):=⟨⟨(LaurentDerivative.v:LaurentSeries K),(LaurentDerivative.vneg:LaurentSeries K),v_mul_vneg,by rw [mul_comm,v_mul_vneg]⟩,rfl⟩
 change (LaurentDerivative.v:LaurentSeries K)^56*cuspEval z (curve (K:=K))=0 at he
 exact (hu.pow 56).mul_left_cancel (by simpa only [mul_zero] using he)
end Generic
variable [Field K]
set_option maxRecDepth 10000 in
private lemma term_reflect (e:ℕ×ℕ×ℤ) (he:e ∈ terms) :
   (reciprocalTerm (K:=K) e).map (LaurentDerivative.ins (R:=K))=C ((LaurentDerivative.v:LaurentSeries K)^8)*((term (K:=K) e).map infEval).reflect 8:=by
 obtain ⟨hi,hj⟩:=indices e he
 rw [reciprocalTerm,term,Polynomial.map_monomial,Polynomial.map_monomial,
   ←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial,reflect_C_mul_X_pow,revAt_le hj,←mul_assoc,←C_mul,inf_monomial]
 simp only [map_mul,map_pow,ins_C,ins_X]
 simp only [←C_pow,←C_mul]
 apply congrArg (fun x:LaurentSeries K => C x*X^(8-e.2.1))
 rw [mul_left_comm ((LaurentDerivative.v:LaurentSeries K)^8),v_cancel _ hi]
set_option maxRecDepth 10000 in
private lemma sum_reflect (l:List (ℕ×ℕ×ℤ)) (hl:∀ a∈l,a∈terms) :
   ((l.map (reciprocalTerm (K:=K))).sum).map (LaurentDerivative.ins (R:=K)) =
     C ((LaurentDerivative.v:LaurentSeries K)^8)*(((l.map (term (K:=K))).sum).map infEval).reflect 8:=by
 induction l with
 | nil => simp
 | cons a l ih =>
   simp only [List.map_cons,List.sum_cons,Polynomial.map_add,reflect_add,mul_add]
   rw [term_reflect a (hl a (by simp)),ih (fun a ha => hl a (by simp [ha]))]
set_option maxRecDepth 10000 in
theorem reverse_equation:(reciprocal (K:=K)).map (LaurentDerivative.ins (R:=K)) =
     C ((LaurentDerivative.v:LaurentSeries K)^8)*((curve (K:=K)).map infEval).reverse:=by
 have hm:=(curve_monic (K:=K)).natDegree_map (f:=infEval)
 rw [curve_degree] at hm
 unfold reverse
 rw [hm]
 exact sum_reflect terms (fun _ h => h)
set_option maxRecDepth 10000 in
private lemma v₀_ne:((LaurentDerivative.v:LaurentSeries K):LaurentSeries K)≠0:=left_ne_zero_of_mul (by rw [v_mul_vneg]; exact one_ne_zero)
set_option maxRecDepth 10000 in
private lemma inf_coeff_one (p:K[X]):(infEval p).coeff 1=0:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp [map_add,HahnSeries.coeff_add,hp,hq]
 | monomial n c =>
   rw [inf_monomial,vneg_pow_generic,mul_comm,HahnSeries.coeff_single_mul]
   have h:(1:ℤ)+(n:ℤ)≠0:=by omega
   simp [HahnSeries.C,h]
set_option maxRecDepth 10000 in
private lemma high_coeff_one (z:PS K):(((LaurentDerivative.vneg:LaurentSeries K):LaurentSeries K)^7*(LaurentDerivative.ins (R:=K)) z).coeff 1=PowerSeries.coeff 8 z:=by
 rw [vneg_pow_generic,HahnSeries.coeff_single_mul,one_mul]
 change ((LaurentDerivative.ins (R:=K)) z).coeff ((8:ℕ):ℤ)=_
 exact LaurentSeries.coeff_coe_powerSeries z 8
set_option maxRecDepth 10000 in
private lemma const_ne:((curve (K:=K)).map infEval).coeff 0≠0:=by
 have hm:((curve (K:=K)).map infEval).natDegree=8 :=
   ((curve_monic (K:=K)).natDegree_map (f:=infEval)).trans curve_degree
 have hh:=natDegree_map_eq_of_injective (HahnSeries.ofPowerSeries_injective (Γ:=ℤ) (R:=K)) (reciprocal (K:=K))
 change ((reciprocal (K:=K)).map (LaurentDerivative.ins (R:=K))).natDegree=_ at hh
 rw [reciprocal_degree,reverse_equation,natDegree_C_mul (pow_ne_zero _ v₀_ne)] at hh
 have H:=leadingCoeff_ne_zero.mpr (fun he => by rw [he,natDegree_zero] at hh; contradiction :
   ((curve (K:=K)).map infEval).reverse≠0)
 rwa [leadingCoeff,hh,coeff_reverse,hm,revAt_le le_rfl,Nat.sub_self] at H
set_option maxRecDepth 10000 in
private lemma map_factor (z:PS K) (hZ:(highEq (R:=K)).IsRoot z) (hz:PowerSeries.constantCoeff z=1) :
   ∃ (u:PS K) (w:LaurentSeries K) (g:(LaurentSeries K)[X]),w≠0 ∧ g.natDegree=7 ∧ Irreducible g ∧
     z*u=PowerSeries.X^7 ∧ (reciprocal (K:=K)).map (LaurentDerivative.ins (R:=K))=C w*(X-C ((LaurentDerivative.ins (R:=K)) u))*g:=by
 obtain ⟨u,w,g,hu,h,wM,hd,hI⟩:=reciprocal_factor z hZ hz
 change Irreducible (g.map (LaurentDerivative.ins (R:=K))) at hI
 refine ⟨u,(LaurentDerivative.ins (R:=K)) (w:PS K),g.map (LaurentDerivative.ins (R:=K)),(w.isUnit.map (LaurentDerivative.ins (R:=K))).ne_zero,?_,hI,hu,?_⟩
 · rwa [wM.natDegree_map]
 · exact (by simpa only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X] using congrArg (Polynomial.map (LaurentDerivative.ins (R:=K))) h)
set_option maxRecDepth 10000 in
private theorem no_polynomial_root (z:PS K) (hZ:(highEq (R:=K)).IsRoot z)
   (hz:PowerSeries.constantCoeff z=1) (h8:PowerSeries.coeff 8 z≠0) (p:K[X]) :
   ¬ ((curve (K:=K)).map infEval).IsRoot (infEval p):=by
 let P:=(curve (K:=K)).map infEval
 let a:=infEval p
 intro ha
 have h0:a≠0:=by
   intro H
   change P.eval a=0 at ha
   rw [H,←coeff_zero_eq_eval_zero] at ha
   exact const_ne ha
 let:Invertible a:=invertibleOfNonzero h0
 have hr:P.reverse.IsRoot a⁻¹:=by
   change P.reverse.eval a⁻¹=0
   rw [← invOf_eq_inv a,←Polynomial.eval₂_id]
   exact (eval₂_reverse_eq_zero_iff (RingHom.id _) a P).mpr (by rw [eval₂_id]; exact ha)
 have h:((reciprocal (K:=K)).map (LaurentDerivative.ins (R:=K))).IsRoot a⁻¹:=by
   change ((reciprocal (K:=K)).map (LaurentDerivative.ins (R:=K))).eval a⁻¹=0
   rw [reverse_equation,eval_mul,hr,mul_zero]
 obtain ⟨u,w,g,hw,hd,hg,hu,hf⟩:=map_factor z hZ hz
 have hh:=only_root _ g ((LaurentDerivative.ins (R:=K)) u) w a⁻¹ hw hg hd hf h
 have hmul:=congrArg (LaurentDerivative.ins (R:=K)) hu
 simp only [map_mul,map_pow,ins_X,←hh] at hmul
 have H:a=((LaurentDerivative.vneg:LaurentSeries K):LaurentSeries K)^7*(LaurentDerivative.ins (R:=K)) z:=by
   apply mul_right_cancel₀ (inv_ne_zero h0)
   rw [mul_inv_cancel₀ h0,mul_assoc,hmul,←mul_pow,mul_comm (LaurentDerivative.vneg:LaurentSeries K) (LaurentDerivative.v:LaurentSeries K),v_mul_vneg,one_pow]
 exact h8 (by rw [←high_coeff_one,←H,inf_coeff_one])
set_option maxRecDepth 10000 in
private lemma monic_linear_root (f:(K[X])[X]) (hf:f.Monic) (hd:f.natDegree=1) :
   ∃ p:K[X],f.IsRoot p:=by
 have h:=congrArg (eval (-f.coeff 0)) f.as_sum_range_C_mul_X_pow
 rw [hd] at h
 use -f.coeff 0
 have hh:f.coeff 1=1:=hd ▸ hf.coeff_natDegree
 change f.eval (-f.coeff 0)=0
 rw [h,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
 simp [hh]
set_option maxRecDepth 10000 in
theorem irreducible (z:PS K) (hZ:(highEq (R:=K)).IsRoot z)
   (hz:PowerSeries.constantCoeff z=1) (h8:PowerSeries.coeff 8 z≠0) :
   Irreducible (curve (K:=K)):=by
 have hM:=curve_monic (K:=K)
 refine hM.irreducible_iff_natDegree'.mpr ⟨fun h => by have H:=curve_degree (K:=K); rw [h,natDegree_one] at H; contradiction,?_⟩
 intro f g hf hg he hdeg
 have hp:=curve_degree (K:=K)
 have hn:=Finset.mem_Ioc.mp hdeg
 rw [hp] at hn
 let A:=f.map infEval
 let B:=g.map infEval
 let P:=(curve (K:=K)).map infEval
 have he':P=A*B:=by simpa only [map_mul,Polynomial.map_mul] using congrArg (Polynomial.map infEval) he.symm
 have hB:B.natDegree=g.natDegree:=hg.natDegree_map infEval
 have hc:B.coeff 0≠0:=by
   intro H
   apply const_ne (K:=K)
   change P.coeff 0=0
   rw [he',mul_coeff_zero,H,mul_zero]
 have hr:B.reverse.natDegree=B.natDegree:=by
   rw [reverse_natDegree,(natTrailingDegree_eq_zero.mpr (Or.inr hc)),Nat.sub_zero]
 have hdiv:B.reverse ∣ (reciprocal (K:=K)).map (LaurentDerivative.ins (R:=K)):=by
   rw [reverse_equation,show P.reverse=A.reverse*B.reverse by rw [he',reverse_mul_of_domain]]
   exact ⟨C ((LaurentDerivative.v:LaurentSeries K)^8)*A.reverse,by ring⟩
 obtain ⟨u,w,G,hw,hG,hGI,_,hF⟩:=map_factor z hZ hz
 have h₁:=small_factor _ B.reverse G ((LaurentDerivative.ins (R:=K)) u) w hw hGI hG hF hdiv
   (by rw [hr,hB]; exact hn.1) (by rw [hr,hB]; have:=hn.2; omega)
 rw [hr,hB] at h₁
 obtain ⟨p,hp⟩:=monic_linear_root g hg h₁
 apply no_polynomial_root z hZ hz h8 p
 change P.eval (infEval p)=0
 rw [he',eval_mul,show B.eval (infEval p)=0 by
   dsimp [B]; rw [eval_map,eval₂_at_apply,hp,map_zero],mul_zero]
set_option maxRecDepth 10000 in
theorem expansion_kernel (z:PS K) (hz:PowerSeries.constantCoeff z=1)
   (hZ:(highEq (R:=K)).IsRoot z) (h8:PowerSeries.coeff 8 z≠0) (f:(K[X])[X]) :
   cuspEval z f=0 ↔ curve (K:=K) ∣ f:=by
 constructor
 · intro hf
   let F:=FractionRing K[X]
   let ρ:F →+* LaurentSeries K:=IsFractionRing.lift (K:=F) inf_injective
   let:Algebra F (LaurentSeries K):=ρ.toAlgebra
   let i:=algebraMap K[X] F
   let y:LaurentSeries K:=(LaurentDerivative.vneg:LaurentSeries K)^7*(LaurentDerivative.ins (R:=K)) z
   have H:(algebraMap F (LaurentSeries K)).comp i=infEval:=by
     apply RingHom.ext
     intro g
     change ρ (algebraMap K[X] F g)=infEval g
     exact IsFractionRing.lift_algebraMap inf_injective g
   have he (f:(K[X])[X]):aeval y (f.map i)=cuspEval z f:=by
     rw [aeval_def,eval₂_map,H]
     rfl
   let P:=curve (K:=K)
   have hp:Irreducible (P.map i):=(curve_monic (K:=K)).irreducible_iff_irreducible_map_fraction_map.mp
     (irreducible z hZ hz h8)
   have hP:minpoly F y=P.map i:=(minpoly.eq_of_irreducible_of_monic hp
     (by rw [he]; exact cusp_curve z hZ) ((curve_monic (K:=K)).map i)).symm
   have Hf:=minpoly.dvd F y (by rw [he,hf]:aeval y (f.map i)=0)
   rw [hP] at Hf
   exact (map_dvd_map i (IsFractionRing.injective K[X] F) (curve_monic (K:=K))).mp Hf
 · rintro ⟨g,rfl⟩
   rw [map_mul,cusp_curve z hZ,zero_mul]
end
end A329107.HeckeIrreducible
end
/- Hecke7Detection -/
section
namespace A329107.HeckeDetection
open A329105 LaurentDerivative HeckeCusp HeckeIrreducible Polynomial
noncomputable section
abbrev BP (R:Type*) [CommRing R]:=(R[X])[X]
variable {R S:Type*} [CommRing R] [CommRing S]
def mapL (f:R →+* S):LaurentSeries R →+* LaurentSeries S where
 toFun x:=x.map f
 map_zero':=by ext1; funext n; simp
 map_one':=HahnSeries.map_one f.toMonoidWithZeroHom
 map_add' _ _:=HahnSeries.map_add f.toAddMonoidHom
 map_mul' _ _:=HahnSeries.map_mul f.toNonUnitalRingHom
set_option maxRecDepth 10000 in
@[simp] theorem mapL_coeff (f:R →+* S) (x:LaurentSeries R) (n:ℤ) :
   (mapL f x).coeff n=f (x.coeff n):=rfl
set_option maxRecDepth 10000 in
private lemma mapL_single (f:R →+* S) (n:ℤ) (c:R) :
   mapL f (HahnSeries.single n c)=HahnSeries.single n (f c):=HahnSeries.map_single f.toZeroHom
set_option maxRecDepth 10000 in
@[simp] theorem mapL_C (f:R →+* S) (c:R):mapL f (HahnSeries.C c)=HahnSeries.C (f c):=mapL_single f 0 c
set_option maxRecDepth 10000 in
@[simp] theorem mapL_vneg (f:R →+* S):mapL f vneg=vneg:=by simp [vneg,mapL_single]
set_option maxRecDepth 10000 in
@[simp] theorem mapL_ins (f:R →+* S) (x:PS R) :
   mapL f (ins x)=ins (PowerSeries.map f x):=by
 ext1; funext n
 rw [mapL_coeff]
 change f ((x:LaurentSeries R).coeff n)=((PowerSeries.map f x:PS S):LaurentSeries S).coeff n
 simp only [PowerSeries.coeff_coe]
 split_ifs <;> simp [PowerSeries.coeff_map]
def mapB (f:R →+* S):BP R →+* BP S:=Polynomial.mapRingHom (Polynomial.mapRingHom f)
set_option maxRecDepth 10000 in
@[simp] theorem mapB_curve (f:R →+* S):mapB f (curve (K:=R))=curve (K:=S):=by
 unfold curve
 generalize HeckeData.terms=l
 induction l with
 | nil => simp
 | cons a l ih =>
   simp only [List.map_cons,List.sum_cons,map_add,ih]
   change (term (K:=R) a).map (Polynomial.mapRingHom f)+_=_
   simp [term,Polynomial.map_monomial]
set_option maxRecDepth 10000 in
private lemma mapL_inf (f:R →+* S) (x:R[X]):mapL f (infEval x)=infEval (x.map f):=by
 induction x using Polynomial.induction_on' with
 | add x y hx hy => simp only [map_add,Polynomial.map_add,hx,hy]
 | monomial n c => simp only [inf_monomial,Polynomial.map_monomial,map_mul,map_pow,mapL_C,mapL_vneg]
set_option maxRecDepth 10000 in
@[simp] theorem mapL_cusp (f:R →+* S) (z:PS R) (g:BP R) :
   mapL f (cuspEval z g)=cuspEval (PowerSeries.map f z) (mapB f g):=by
 induction g using Polynomial.induction_on' with
 | add a b ha hb => simp only [map_add,ha,hb]
 | monomial n c =>
   change mapL f ((monomial n c).eval₂ infEval (vneg^7*ins z))=
     ((monomial n c).map (Polynomial.mapRingHom f)).eval₂ infEval (vneg^7*ins (PowerSeries.map f z))
   rw [Polynomial.map_monomial,eval₂_monomial,eval₂_monomial]
   simp only [map_mul,map_pow,mapL_inf,mapL_vneg,mapL_ins,Polynomial.coe_mapRingHom]
set_option maxRecDepth 10000 in
private lemma map_root (f:R →+* S) (z:PS R) (hZ:(highEq (R:=R)).IsRoot z) :
   (highEq (R:=S)).IsRoot (PowerSeries.map f z):=by
 change (highEq (R:=R)).eval z=0 at hZ
 change (highEq (R:=S)).eval (PowerSeries.map f z)=0
 rw [←high_map f,eval_map,eval₂_at_apply,hZ,map_zero]
set_option maxRecDepth 10000 in
private lemma lead_mod (p:ℕ) [Fact p.Prime] (h:¬p∣259) (z:PS ℤ)
   (hz:PowerSeries.constantCoeff z=1) (hZ:(highEq (R:=ℤ)).IsRoot z) :
   PowerSeries.coeff 8 (PowerSeries.map (Int.castRingHom (ZMod p)) z)≠0:=by
 rw [PowerSeries.coeff_map,HeckeJet.root_jet z hZ hz]
 change ((-259:ℤ):ZMod p)≠0
 rw [Int.cast_neg,neg_ne_zero]
 rw [show (259:ℤ)=((259:ℕ):ℤ) by decide,Int.cast_natCast]
 exact fun H => h ((ZMod.natCast_eq_zero_iff 259 p).mp H)
set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
theorem kernel_mod_prime (p:ℕ) [Fact p.Prime] (h:¬p∣259) (z:PS ℤ)
   (hz:PowerSeries.constantCoeff z=1) (hZ:(highEq (R:=ℤ)).IsRoot z) (f:BP (ZMod p)) :
   cuspEval (PowerSeries.map (Int.castRingHom (ZMod p)) z) f=0 ↔ curve (K:=ZMod p) ∣ f:=by
 let r:=Int.castRingHom (ZMod p)
 have hc:PowerSeries.constantCoeff (PowerSeries.map r z)=1:=by
   rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
     PowerSeries.coeff_zero_eq_constantCoeff_apply,hz,map_one]
 have he:=map_root r z hZ
 have hd:=lead_mod p h z hz hZ
 exact expansion_kernel (PowerSeries.map r z) hc he hd f
set_option maxRecDepth 10000 in
private lemma div_coeff (p:ℕ) (g:BP ℤ) (hg:mapB (Int.castRingHom (ZMod p)) g=0) :
   (p:BP ℤ)∣g:=by
 have hw:(p:BP ℤ)=C (C (p:ℤ)):=by rw [map_natCast,map_natCast]
 rw [hw,C_dvd_iff_dvd_coeff]
 intro j
 rw [C_dvd_iff_dvd_coeff]
 intro i
 have H:=congrArg (fun q:BP (ZMod p) => (q.coeff j).coeff i) hg
 change (((g.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))).coeff j).coeff i)=_ at H
 rw [Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,Polynomial.coeff_zero,Polynomial.coeff_zero] at H
 exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H
set_option maxRecDepth 10000 in
private lemma div_one (p:ℕ) [Fact p.Prime] (hp:¬p∣259) (z:PS ℤ)
   (hz:PowerSeries.constantCoeff z=1) (hZ:(highEq (R:=ℤ)).IsRoot z) (f:BP ℤ)
   (hf:(p:LaurentSeries ℤ)∣cuspEval z f) :
   ∃ a b:BP ℤ,f=curve*a+(p:BP ℤ)*b:=by
 let ρ:=Int.castRingHom (ZMod p)
 obtain ⟨u,hu⟩:=hf
 have hh:=congrArg (mapL ρ) hu
 have hp0:(p:LaurentSeries (ZMod p))=0:=by
   rw [←map_natCast (HahnSeries.C:ZMod p →+* LaurentSeries (ZMod p)),ZMod.natCast_self,map_zero]
 rw [mapL_cusp,map_mul,map_natCast,hp0,zero_mul] at hh
 have hdiv:=(kernel_mod_prime p hp z hz hZ _).mp hh
 let Φ:=curve (K:=ℤ)
 have he:mapB ρ (f %ₘ Φ)=0:=by
   change (f %ₘ Φ).map (Polynomial.mapRingHom ρ)=0
   rw [map_modByMonic _ (curve_monic (K:=ℤ))]
   change mapB ρ f %ₘ mapB ρ Φ=0
   rw [mapB_curve]
   exact (modByMonic_eq_zero_iff_dvd (curve_monic (K:=ZMod p))).mpr hdiv
 obtain ⟨b,hb⟩:=div_coeff p (f %ₘ Φ) he
 refine ⟨f /ₘ Φ,b,?_⟩
 have H:=modByMonic_add_div f Φ
 rw [hb,add_comm] at H
 exact H.symm
set_option maxRecDepth 10000 in
theorem precision (p:ℕ) [Fact p.Prime] (hp:¬p∣259) (z:PS ℤ)
   (hz:PowerSeries.constantCoeff z=1) (hZ:(highEq (R:=ℤ)).IsRoot z) (f:BP ℤ) (r:ℕ)
   (hf:(p:LaurentSeries ℤ)^r∣cuspEval z f):∃ a b:BP ℤ,f=curve*a+(p:BP ℤ)^r*b:=by
 induction r generalizing f with
 | zero => exact ⟨0,f,by simp⟩
 | succ r ih =>
   obtain ⟨a,b,hab⟩:=div_one p hp z hz hZ f ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hf)
   rw [hab,map_add,map_mul,map_mul,cusp_curve z hZ,zero_mul,zero_add,map_natCast,pow_succ'] at hf
   have hpn:(p:LaurentSeries ℤ)≠0:=by
     rw [←map_natCast (HahnSeries.C:ℤ →+* LaurentSeries ℤ)]
     exact fun he => (Nat.Prime.ne_zero (Fact.out:p.Prime)) (Int.ofNat_eq_zero.mp
       (HahnSeries.C_injective (he.trans (map_zero HahnSeries.C).symm)))
   rw [mul_dvd_mul_iff_left hpn] at hf
   obtain ⟨c,d,hcd⟩:=ih b hf
   refine ⟨a+(p:BP ℤ)*c,d,?_⟩
   rw [hab,hcd,pow_succ']
   ring
set_option maxRecDepth 10000 in
theorem dvd_laurent_of_map_zero (p:ℕ) (f:LaurentSeries ℤ)
   (hf:mapL (Int.castRingHom (ZMod p)) f=0):(p:LaurentSeries ℤ)∣f:=by
 have h (n:ℤ):(p:ℤ)∣f.coeff n:=by
   have H:=congrArg (fun x:LaurentSeries (ZMod p) => x.coeff n) hf
   rw [mapL_coeff,HahnSeries.coeff_zero] at H
   exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H
 let q:LaurentSeries ℤ:=HahnSeries.ofSuppBddBelow (fun n => f.coeff n / p) ⟨f.order,fun n hn => by
   apply le_of_not_gt
   intro H
   exact hn (by change f.coeff n / (p:ℤ)=0; rw [HahnSeries.coeff_eq_zero_of_lt_order H,Int.zero_ediv])⟩
 refine ⟨q,?_⟩
 ext1; funext n
 rw [←map_natCast (HahnSeries.C:ℤ →+* LaurentSeries ℤ)]
 change f.coeff n=(HahnSeries.single 0 (p:ℤ)*q).coeff n
 rw [HahnSeries.coeff_single_mul,sub_zero]
 change f.coeff n=(p:ℤ)*(f.coeff n / (p:ℤ))
 exact (Int.mul_ediv_cancel' (h n)).symm
end
end A329107.HeckeDetection
end
/- Hecke7Localization -/
section
namespace A329107.HeckeLocalization
open A329105 LaurentDerivative Polynomial HeckeCusp HeckeIrreducible HeckeDetection
noncomputable section
abbrev P:=BP ℤ
abbrev L:=LaurentSeries ℤ
abbrev x₀:P:=C X
abbrev y₀:P:=X
abbrev φ:P:=curve
private scoped instance:Differential ℤ[X] where
 deriv:=derivative'.restrictScalars ℤ
def dx:Derivation ℤ P P:=Differential.mapCoeffs
def dy:Derivation ℤ P P:=derivative'.restrictScalars ℤ
set_option maxRecDepth 10000 in
theorem dx_monomial (n:ℕ) (g:ℤ[X]):dx (monomial n g)=monomial n g.derivative :=
 Differential.mapCoeffs_monomial n g
abbrev a:P:=dy φ
abbrev b:P:=-dx φ
def w:P:=x₀*y₀*a
abbrev A:=Localization.Away w
abbrev j:=algebraMap P A
variable {R:Type*} [CommRing R]
def Biv (f:P →+* R) (hw:IsUnit (f w)):A →+* R:=IsLocalization.Away.lift w hw
set_option maxRecDepth 10000 in
@[simp] theorem Biv_poly (f:P →+* R) (hw:IsUnit (f w)) (p:P):Biv f hw (j p)=f p :=
 IsLocalization.Away.lift_eq _ _ _
set_option maxRecDepth 10000 in
private lemma xUnit:IsUnit (j x₀):=IsLocalization.Away.isUnit_of_dvd w ⟨y₀*a,by unfold w; ring⟩
set_option maxRecDepth 10000 in
private lemma yUnit:IsUnit (j y₀):=IsLocalization.Away.isUnit_of_dvd w ⟨x₀*a,by unfold w; ring⟩
set_option maxRecDepth 10000 in
private lemma aUnit:IsUnit (j a):=IsLocalization.Away.isUnit_of_dvd w ⟨x₀*y₀,by unfold w; ring⟩
def T:A:=↑xUnit.unit⁻¹
def S:A:=↑yUnit.unit⁻¹
def ai:A:=↑aUnit.unit⁻¹
set_option maxRecDepth 10000 in
theorem T_spec:j x₀*T=1:=by rw [←xUnit.unit_spec,T,Units.mul_inv]
set_option maxRecDepth 10000 in
theorem S_spec:j y₀*S=1:=by rw [←yUnit.unit_spec,S,Units.mul_inv]
set_option maxRecDepth 10000 in
theorem ai_spec:j a*ai=1:=by rw [←aUnit.unit_spec,ai,Units.mul_inv]
def slope:A:=j b*ai
def accel:A:=(j (dx b)+slope*j (dy b)-slope*(j (dx a)+slope*j (dy a)))*ai
set_option maxRecDepth 10000 in
private lemma dMul {K:Type*} [CommRing K] [Algebra ℤ K] (D:Derivation ℤ K K) (u v:K):D (u*v)=u*D v+v*D u:=by
 simpa only [smul_eq_mul] using D.leibniz u v
set_option maxRecDepth 10000 in
theorem chain [Algebra ℤ R] (f:ℤ →+* R) (D:Derivation ℤ R R) (x y:R) (g:P) :
   let ev:=eval₂RingHom (eval₂RingHom f x) y
   D (ev g)=D x*ev (dx g)+D y*ev (dy g):=by
 let E:=eval₂RingHom (eval₂RingHom f x) y
 have dI (k:ℤ[X]):D (eval₂ f x k)=D x*eval₂ f x (derivative k):=by
   induction k using Polynomial.induction_on' with
   | add f₁ f₂ h₁ h₂ => simp only [eval₂_add,map_add,h₁,h₂,mul_add]
   | monomial n c =>
     simp only [eval₂_monomial,dMul,derivative_monomial,map_mul,map_natCast]
     have hn:D (x^n)=(n:R)*x^(n-1)*D x:=by rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,mul_assoc]
     have hc:D (f c)=0:=by rw [eq_intCast f,D.map_intCast]
     rw [hn,hc]
     ring
 change D (E g)=D x*E (dx g)+D y*E (dy g)
 induction g using Polynomial.induction_on' with
 | add g₁ g₂ h₁ h₂ => simp only [map_add,h₁,h₂,mul_add]; ring
 | monomial n c =>
   change D ((monomial n c).eval₂ (eval₂RingHom f x) y)=
     D x*(dx (monomial n c)).eval₂ (eval₂RingHom f x) y+D y*(derivative (monomial n c)).eval₂ (eval₂RingHom f x) y
   have H:dx (monomial n c)=monomial n (derivative c):=by exact Differential.mapCoeffs_monomial n c
   rw [H,derivative_monomial,eval₂_monomial,eval₂_monomial,eval₂_monomial,dMul]
   simp only [coe_eval₂RingHom,map_mul,map_natCast,dI]
   rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
   ring
set_option maxRecDepth 10000 in
theorem transfer (p:ℕ) [Fact p.Prime] (hp:¬p∣259) (z:PS ℤ)
   (hz:PowerSeries.constantCoeff z=1) (hZ:(highEq (R:=ℤ)).IsRoot z)
   (hu:IsUnit (cuspEval z w)) (f:P →+* R) (hf:IsUnit (f w)) (hfφ:f φ=0)
   (r:ℕ) (g:A) (hg:(p:L)^r∣Biv (cuspEval z) hu g):(p:R)^r∣Biv f hf g:=by
 obtain ⟨⟨d,k⟩,hk⟩:=IsLocalization.surj (Submonoid.powers w) g
 have he:=congrArg (Biv (cuspEval z) hu) hk
 simp only [map_mul,Biv_poly] at he
 have hdiv:=dvd_mul_of_dvd_left hg (cuspEval z (k:P))
 rw [he] at hdiv
 obtain ⟨a,b,hd⟩:=precision p hp z hz hZ d r hdiv
 have hT:=congrArg (Biv f hf) hk
 simp only [map_mul,Biv_poly] at hT
 rw [hd,map_add,map_mul,map_mul,hfφ,zero_mul,zero_add,map_pow,map_natCast] at hT
 have hunit:IsUnit (f (k:P)):=by
   obtain ⟨n,hn⟩:=k.2
   rw [←hn,map_pow]
   exact hf.pow n
 exact hunit.dvd_mul_right.mp ⟨f b,hT⟩
set_option maxRecDepth 10000 in
@[simp] theorem cusp_x (z:PS ℤ):cuspEval z x₀=(LaurentDerivative.vneg:L):=by simp [cuspEval,infEval]
set_option maxRecDepth 10000 in
@[simp] theorem cusp_y (z:PS ℤ):cuspEval z y₀=(LaurentDerivative.vneg:L)^7*ins z:=by simp [cuspEval]
set_option maxRecDepth 10000 in
private lemma cusp_term_dy (z:PS ℤ) (e:ℕ×ℕ×ℤ) (he:e ∈ HeckeData.terms) :
   (LaurentDerivative.v:L)^49*cuspEval z (dy (term e))=ins (((qterm (R:=ℤ) e).derivative).eval z):=by
 rcases e with ⟨i,k,c⟩
 have hh:=(of_decide_eq_true (List.all_eq_true.mp HeckeData.newton_data.2.2.1 _ he)).2.2.1
 change i+7*k≤ 56 at hh
 change (LaurentDerivative.v:L)^49*eval₂ infEval ((LaurentDerivative.vneg:L)^7*ins z) ((term (i,k,c)).derivative)=_
 by_cases hk:k=0
 · subst k
   simp only [term,qterm,derivative_monomial,Nat.cast_zero,mul_zero,eval₂_zero,mul_zero,eval_zero,map_zero]
 · have hsum:(56-i-7*k)+(i+7*(k-1))=49:=by omega
   have hpow:(LaurentDerivative.v:L)^49=(LaurentDerivative.v:L)^(56-i-7*k)*(LaurentDerivative.v:L)^(i+7*(k-1)):=by rw [←pow_add,hsum]
   have hcancel:(LaurentDerivative.v:L)^(i+7*(k-1))*(LaurentDerivative.vneg:L)^(i+7*(k-1))=1:=by rw [←mul_pow,v_mul_vneg,one_pow]
   simp only [term,qterm,derivative_monomial,eval₂_monomial,inf_monomial,eval_monomial,map_mul,map_natCast,
     map_pow,LaurentDerivative.ins_X,mul_pow,←pow_mul]
   simp only [Int.cast_id]
   rw [show ins (PowerSeries.C c)=HahnSeries.C c from HahnSeries.ofPowerSeries_C c]
   change (LaurentDerivative.v:L)^49*(HahnSeries.C c*(LaurentDerivative.vneg:L)^i*(k:L)*((LaurentDerivative.vneg:L)^(7*(k-1))*(ins z)^(k-1)))=
     HahnSeries.C c*(LaurentDerivative.v:L)^(56-i-7*k)*(k:L)*(ins z)^(k-1)
   rw [hpow]
   have H:=hcancel
   rw [pow_add (LaurentDerivative.vneg:L)] at H
   linear_combination HahnSeries.C c*(k:L)*(LaurentDerivative.v:L)^(56-i-7*k)*(ins z)^(k-1)*H
set_option maxRecDepth 10000 in
private lemma cusp_scale_a (z:PS ℤ) :
   (LaurentDerivative.v:L)^49*cuspEval z a=ins (((highEq (R:=ℤ)).derivative).eval z):=by
 have h (l:List (ℕ×ℕ×ℤ)) (hl:∀ a∈l,a∈HeckeData.terms) :
     (LaurentDerivative.v:L)^49*cuspEval z (dy (l.map (term (K:=ℤ))).sum)=ins (((l.map (qterm (R:=ℤ))).sum).derivative.eval z):=by
   induction l with
   | nil => simp
   | cons a l ih =>
     simp only [List.map_cons,List.sum_cons,eval_add,map_add,mul_add]
     rw [cusp_term_dy z a (hl a (by simp)),ih (fun a ha => hl a (by simp [ha]))]
 have H:=h HeckeData.terms (fun _ h => h)
 rw [←high_eq_sum] at H
 exact H
set_option maxRecDepth 10000 in
private lemma vn_isUnit:IsUnit (LaurentDerivative.vneg:L):=⟨⟨(LaurentDerivative.vneg:L),(LaurentDerivative.v:L),by rw [mul_comm,v_mul_vneg],v_mul_vneg⟩,rfl⟩
set_option maxRecDepth 10000 in
private lemma a_cusp_unit (z:PS ℤ) (hz:PowerSeries.constantCoeff z=1):IsUnit (cuspEval z a):=by
 have h:IsUnit (((highEq (R:=ℤ)).derivative).eval z):=by
   rw [PowerSeries.isUnit_iff_constantCoeff,HeckeJet.deriv_const _ hz]
   exact isUnit_one
 have H:=h.map (LaurentDerivative.ins (R:=ℤ))
 exact isUnit_of_mul_isUnit_right ((cusp_scale_a z).symm ▸ H)
set_option maxRecDepth 10000 in
private lemma y_cusp_unit (z:PS ℤ) (hz:PowerSeries.constantCoeff z=1):IsUnit (cuspEval z y₀):=by
 have hZ:IsUnit z:=PowerSeries.isUnit_iff_constantCoeff.mpr (hz ▸ isUnit_one)
 exact (cusp_y z).symm ▸ ((vn_isUnit.pow 7).mul (hZ.map LaurentDerivative.ins))
set_option maxRecDepth 10000 in
theorem cusp_units (z:PS ℤ) (hz:PowerSeries.constantCoeff z=1):IsUnit (cuspEval z w):=by
 have hX:IsUnit (cuspEval z x₀):=(cusp_x z).symm ▸ vn_isUnit
 have hW:cuspEval z w=(cuspEval z x₀*cuspEval z y₀)*cuspEval z a:=by
   change cuspEval z ((x₀*y₀)*a)=_
   rw [map_mul,map_mul]
 exact hW.symm ▸ ((hX.mul (y_cusp_unit z hz)).mul (a_cusp_unit z hz))
abbrev Cusp (z:PS ℤ) (hz:PowerSeries.constantCoeff z=1):=Biv (cuspEval z) (cusp_units z hz)
def Dx:Derivation ℤ L L:=(-((LaurentDerivative.v:L)^2)) • LaurentDerivative.diff
set_option maxRecDepth 10000 in
theorem Dx_x:Dx (LaurentDerivative.vneg:L)=1:=by
 have H:=LaurentDerivative.diff.leibniz_of_mul_eq_one (v_mul_vneg (R:=ℤ))
 rw [diff_v,smul_eq_mul] at H
 exact H.symm
set_option maxRecDepth 10000 in
private lemma cusp_chain (z:PS ℤ) (g:P) :
   Dx (cuspEval z g)=cuspEval z (dx g)+Dx (cuspEval z y₀)*cuspEval z (dy g):=by
 have H:=chain HahnSeries.C Dx (LaurentDerivative.vneg:L) ((LaurentDerivative.vneg:L)^7*ins z) g
 change Dx (cuspEval z g)=Dx (LaurentDerivative.vneg:L)*cuspEval z (dx g)+Dx ((LaurentDerivative.vneg:L)^7*ins z)*cuspEval z (dy g) at H
 rwa [Dx_x,one_mul,←cusp_y z] at H
set_option maxRecDepth 10000 in
theorem cusp_slope (z:PS ℤ) (hz:PowerSeries.constantCoeff z=1) (hZ:(highEq (R:=ℤ)).IsRoot z) :
   Dx (cuspEval z y₀)=Cusp z hz slope:=by
 have H:=cusp_chain z φ
 rw [cusp_curve z hZ,map_zero] at H
 have hspec:=congrArg (Cusp z hz) ai_spec
 simp only [map_mul,Biv_poly,map_one] at hspec
 change Dx (cuspEval z y₀)=Cusp z hz (j b*ai)
 simp only [map_mul,Biv_poly,map_neg]
 linear_combination -(Cusp z hz ai)*H - Dx (cuspEval z y₀)*(hspec)
end
end A329107.HeckeLocalization
end
/- Hecke7Derivation -/
section
namespace A329107.HeckeDerivation
open A329105 LaurentDerivative Polynomial HeckeIrreducible HeckeLocalization
noncomputable section
variable {R R':Type*} [CommRing R] [CommRing R']
private def jetMap (f:R →+* R'):DualNumber R →+* DualNumber R' where
 toFun x:=⟨f x.fst,f x.snd⟩
 map_zero':=by ext <;> simp
 map_one':=by ext <;> simp
 map_add' x y:=by
   apply TrivSqZeroExt.ext
   · exact map_add f x.fst y.fst
   · exact map_add f x.snd y.snd
 map_mul' x y:=by
   apply TrivSqZeroExt.ext
   · exact map_mul f x.fst y.fst
   · change f (x.fst*y.snd+x.snd*y.fst)=_
     rw [map_add,map_mul,map_mul]
     rfl
private def jetD [Algebra ℤ R] (D:Derivation ℤ R R):R →+* DualNumber R where
 toFun x:=⟨x,D x⟩
 map_zero':=by ext <;> simp
 map_one':=by ext <;> simp
 map_add' x y:=by
   apply TrivSqZeroExt.ext
   · rfl
   · exact map_add D x y
 map_mul' x y:=by
   apply TrivSqZeroExt.ext
   · rfl
   · change D (x*y)=x*D y+D x*y
     simpa only [smul_eq_mul,mul_comm y] using D.leibniz x y
private def jetPoly (x y:DualNumber R):P →+* DualNumber R :=
 eval₂RingHom (eval₂RingHom (Int.castRingHom _) x) y
private def xx:DualNumber A:=⟨j x₀,1⟩
private def yy:DualNumber A:=⟨j y₀,HeckeLocalization.slope⟩
private abbrev J0:=jetPoly xx yy
private abbrev fstR (K:Type*) [CommRing K]:DualNumber K →+* K :=
 (TrivSqZeroExt.fstHom K K K).toRingHom
private theorem poly_ext (f g:P →+* R) (hx:f x₀=g x₀) (hy:f y₀=g y₀):f=g:=by
 refine Polynomial.ringHom_ext ?_ hy
 intro x
 have he:f.comp Polynomial.C=g.comp Polynomial.C:=by
   apply Polynomial.ringHom_ext
   · intro c
     change f (C (C c))=g (C (C c))
     have hc:C (C c)=(c:P):=by
       change (C:ℤ[X] →+* P) ((C:ℤ →+* ℤ[X]) c)=_
       exact map_intCast ((C:ℤ[X] →+* P).comp (C:ℤ →+* ℤ[X])) c
     rw [hc,map_intCast,map_intCast]
   · exact hx
 exact RingHom.congr_fun he x
private lemma J0_x:J0 x₀=xx:=by simp [jetPoly,x₀,coe_eval₂RingHom]
private lemma J0_y:J0 y₀=yy:=by simp [jetPoly,y₀,coe_eval₂RingHom]
private theorem fstJ0:(fstR A).comp J0=j:=by
 apply poly_ext
 · change (J0 x₀).fst=j x₀; rw [J0_x]; rfl
 · change (J0 y₀).fst=j y₀; rw [J0_y]; rfl
private lemma ju:IsUnit (J0 w):=TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by
 change IsUnit (((fstR A).comp J0) w)
 rw [fstJ0]
 exact IsLocalization.Away.algebraMap_isUnit w)
private abbrev J:=Biv J0 ju
private theorem fstJ (g:A):(J g).fst=g:=by
 have h:(fstR A).comp J=RingHom.id A:=by
   apply IsLocalization.ringHom_ext (Submonoid.powers w)
   apply RingHom.ext
   intro g
   change (fstR A) (J (j g))=j g
   rw [Biv_poly]
   exact RingHom.congr_fun fstJ0 g
 exact RingHom.congr_fun h g
def d:Derivation ℤ A A where
 toFun g:=(J g).snd
 map_add' x y:=by change (J (x+y)).snd=_; rw [map_add,TrivSqZeroExt.snd_add]
 map_smul' k x:=by
   rw [Algebra.smul_def]
   simp only [zsmul_eq_mul,eq_intCast]
   change (J ((k:A)*x)).snd=(k:A)*(J x).snd
   rw [map_mul,map_intCast,DualNumber.snd_mul]
   simp
 map_one_eq_zero':=by change (J 1).snd=0; rw [map_one,TrivSqZeroExt.snd_one]
 leibniz' x y:=by
   change (J (x*y)).snd=x*(J y).snd+y*(J x).snd
   rw [map_mul,DualNumber.snd_mul,fstJ,fstJ,mul_comm y]
@[simp] theorem d_x:d (j x₀)=1:=by
 change (J (j x₀)).snd=1
 rw [Biv_poly,J0_x]
 rfl
@[simp] theorem d_y:d (j y₀)=HeckeLocalization.slope:=by
 change (J (j y₀)).snd=HeckeLocalization.slope
 rw [Biv_poly,J0_y]
 rfl
theorem cusp_d (z:HeckeCusp.PS ℤ) (hz:PowerSeries.constantCoeff z=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot z) (g:A):Cusp z hz (d g)=Dx (Cusp z hz g):=by
 let E:=Cusp z hz
 have h:(jetMap E).comp J=(jetD Dx).comp E:=by
   apply IsLocalization.ringHom_ext (Submonoid.powers w)
   apply poly_ext
   · change (jetMap E) (J (j x₀))=jetD Dx (Biv (cuspEval z) (cusp_units z hz) (j x₀))
     rw [Biv_poly,Biv_poly]
     have hx:Dx (cuspEval z x₀)=1:=by rw [cusp_x,HeckeLocalization.Dx_x]
     rw [J0_x]
     ext1
     · exact Biv_poly _ _ _
     · change E 1=Dx (cuspEval z x₀)
       rw [map_one,hx]
   · change (jetMap E) (J (j y₀))=jetD Dx (Biv (cuspEval z) (cusp_units z hz) (j y₀))
     rw [Biv_poly,Biv_poly]
     have hy:=cusp_slope z hz hZ
     rw [J0_y]
     ext1
     · exact Biv_poly _ _ _
     · exact hy.symm
 exact congrArg TrivSqZeroExt.snd (RingHom.congr_fun h g)
theorem d_T:d HeckeLocalization.T= -HeckeLocalization.T^2:=by
 have h:=d.leibniz_of_mul_eq_one T_spec
 rw [smul_eq_mul,d_x] at h
 have hh:HeckeLocalization.T^2*(j x₀)^2=1:=by rw [←mul_pow,mul_comm HeckeLocalization.T,T_spec,one_pow]
 linear_combination HeckeLocalization.T^2*h - d HeckeLocalization.T*hh
theorem d_S:d HeckeLocalization.S= -HeckeLocalization.S^2*HeckeLocalization.slope:=by
 have h:=d.leibniz_of_mul_eq_one S_spec
 rw [smul_eq_mul,d_y] at h
 have hh:HeckeLocalization.S^2*(j y₀)^2=1:=by rw [←mul_pow,mul_comm HeckeLocalization.S,S_spec,one_pow]
 linear_combination HeckeLocalization.S^2*h - d HeckeLocalization.S*hh
theorem d_poly (g:P):d (j g)=j (dx g)+HeckeLocalization.slope*j (dy g):=by
 let E:=eval₂RingHom (eval₂RingHom (Int.castRingHom A) (j x₀)) (j y₀)
 have he:E=j:=by apply poly_ext <;> simp [E,coe_eval₂RingHom]
 have h:=chain (Int.castRingHom A) d (j x₀) (j y₀) g
 change d (E g)=d (j x₀)*E (dx g)+d (j y₀)*E (dy g) at h
 rwa [he,d_x,d_y,one_mul] at h
private theorem d_ai:d ai= -ai^2*d (j a):=by
 have h:=d.leibniz_of_mul_eq_one ai_spec
 rw [smul_eq_mul] at h
 have hh:ai^2*(j a)^2=1:=by rw [←mul_pow,mul_comm ai,ai_spec,one_pow]
 linear_combination ai^2*h - d ai*hh
theorem d_slope:d HeckeLocalization.slope=accel:=by
 simp only [HeckeLocalization.slope,d.leibniz,smul_eq_mul,d_ai,d_poly,accel]
 ring
end
end A329107.HeckeDerivation
end
/- CurveCusp -/
section
namespace A329105.CurveCusp
open PowerSeries
open scoped PowerSeries
noncomputable section
section Root
variable {R:Type*} [CommRing R]
def rootCoeff (q:R⟦X⟧) (half:R) (n:ℕ):R :=
 match n with
 | 0 => 1
 | n+1 => half*(coeff (n+1) q-
     ∑ i ∈ Finset.range n,
       if hi:i < n then rootCoeff q half (i+1)*rootCoeff q half (n-i) else 0)
termination_by n
decreasing_by all_goals omega
def root (q:R⟦X⟧) (half:R):R⟦X⟧:=mk (rootCoeff q half)
@[simp] theorem coeff_root (q:R⟦X⟧) (half:R) (n:ℕ) :
   coeff n (root q half)=rootCoeff q half n:=coeff_mk ..
@[simp] theorem root_const (q:R⟦X⟧) (half:R):constantCoeff (root q half)=1:=by
 rw [← coeff_zero_eq_constantCoeff_apply,coeff_root,rootCoeff]
theorem root_sq (q:R⟦X⟧) (h0:constantCoeff q=1) (half:R) (hh:2*half=1) :
   (root q half)^2=q:=by
 ext n
 cases n with
 | zero => simp [coeff_zero_eq_constantCoeff_apply,h0]
 | succ n =>
   rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ',Finset.sum_range_succ]
   simp only [coeff_root,Nat.sub_zero,Nat.sub_self,rootCoeff.eq_1,one_mul,mul_one]
   have he (i:ℕ) (hi:i ∈ Finset.range n):n+1-(i+1)=n-i:=by omega
   have he':(∑ i ∈ Finset.range n,rootCoeff q half (i+1)*rootCoeff q half (n+1-(i+1))) =
       ∑ i ∈ Finset.range n,if hi:i < n then rootCoeff q half (i+1)*rootCoeff q half (n-i) else 0:=by
     apply Finset.sum_congr rfl
     intro i hi
     rw [dif_pos (Finset.mem_range.mp hi),he i hi]
   rw [he',rootCoeff.eq_2]
   linear_combination (coeff (n+1) q -
     ∑ i ∈ Finset.range n,if hi:i < n then rootCoeff q half (i+1)*rootCoeff q half (n-i) else 0)*hh
end Root
section Branch
variable {R:Type*} [CommRing R]
end Branch
end
end A329105.CurveCusp
end
/- CartierResidue -/
section
namespace A329105.CartierResidue
open scoped BigOperators
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
abbrev Laurent (G:Type*):=AddMonoidAlgebra ℤ G
noncomputable def act (f:Laurent G) (v:G → ℤ) (e:G):ℤ :=
 f.coeff.sum fun a c => c*v (e - a)
@[simp] lemma act_single (a:G) (c:ℤ) (v:G → ℤ) (e:G) :
   act (single a c:Laurent G) v e=c*v (e - a):=by
 simp [act,Finsupp.sum_single_index]
@[simp] lemma act_add (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f+g) v e=act f v e+act g v e:=by
 classical
 simp only [act,coeff_add]
 exact Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _)
@[simp] lemma act_add_right (f:Laurent G) (v w:G → ℤ) (e:G) :
   act f (v+w) e=act f v e+act f w e:=by
 simp only [act,Finsupp.sum,Pi.add_apply,mul_add,Finset.sum_add_distrib]
@[simp] lemma act_one (v:G → ℤ) (e:G):act (1:Laurent G) v e=v e:=by
 change act (single 0 1:Laurent G) v e=_
 simp
lemma induction_single_add {R:Type*} [Semiring R] {P:AddMonoidAlgebra R G → Prop} (f:AddMonoidAlgebra R G)
   (hs:∀ a c,P (single a c))
   (ha:∀ a b,P a → P b → P (a+b)):P f:=by
 have h:∀ fc:G →₀ R,P (ofCoeff fc):=by
   intro fc
   induction fc using Finsupp.induction_linear with
   | zero => simpa using hs 0 0
   | add f g hf hg => exact ha (ofCoeff f) (ofCoeff g) hf hg
   | single a c => exact hs a c
 exact h f.coeff
lemma act_mul (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f*g) v e=act f (act g v) e:=by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp [single_mul_single,mul_assoc,sub_sub]
   | ha f g hf hg => simp [mul_add,hf,hg,mul_add]
 | ha f g hf hg => simp [add_mul,hf,hg]
lemma act_coeff (f g:Laurent G) (e:G):act f g.coeff e=(f*g).coeff e:=by
 rw [coeff_mul_apply_left]
 simp only [act,sub_eq_add_neg,add_comm e]
@[simp] lemma act_zsmul_left (f:Laurent G) (k:ℤ) (v:G → ℤ) (e:G) :
   act (k • f) v e=k*act f v e:=by
 induction f using induction_single_add with
 | hs a c => simp [smul_single,mul_assoc]
 | ha f g hf hg => simp only [smul_add,act_add,hf,hg,mul_add]
lemma coeff_int_mul (f:Laurent G) (z:ℤ) (a:G) :
   ((z:Laurent G)*f).coeff a=z*f.coeff a:=by
 have hz:(z:Laurent G)=z • (1:Laurent G):=by simp [zsmul_eq_mul]
 rw [hz, ← act_coeff,act_zsmul_left,act_one]
@[simp] lemma act_int_mul (f:Laurent G) (k:ℤ) (v:G → ℤ) (e:G) :
   act f (fun a => k*v a) e=k*act f v e:=by
 simp only [act,Finsupp.sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro a _
 ring
noncomputable def logPolyOver {R:Type*} [CommRing R] (w:G →+ ℤ) (f:AddMonoidAlgebra R G):AddMonoidAlgebra R G :=
 ofCoeff (Finsupp.onFinset f.coeff.support (fun a => (w a:R)*f.coeff a) (by
   intro a ha
   exact Finsupp.mem_support_iff.mpr (fun h => ha (by rw [h,mul_zero]))))
@[simp] lemma logPolyOver_coeff {R:Type*} [CommRing R] (w:G →+ ℤ) (f:AddMonoidAlgebra R G) (a:G) :
   (logPolyOver w f).coeff a=(w a:R)*f.coeff a:=rfl
lemma logPolyOver_add {R:Type*} [CommRing R] (w:G →+ ℤ) (f g:AddMonoidAlgebra R G) :
   logPolyOver w (f+g)=logPolyOver w f+logPolyOver w g:=by
 ext e
 simp [mul_add]
lemma logPolyOver_single {R:Type*} [CommRing R] (w:G →+ ℤ) (a:G) (c:R) :
   logPolyOver w (single a c)=single a ((w a:R)*c):=by
 classical
 ext e
 by_cases h:a=e
 · subst e; simp
 · simp [coeff_single,h]
lemma logPolyOver_mul {R:Type*} [CommRing R] (w:G →+ ℤ) (f g:AddMonoidAlgebra R G) :
   logPolyOver w (f*g)=logPolyOver w f*g+f*logPolyOver w g:=by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp only [single_mul_single,logPolyOver_single,map_add,Int.cast_add, ← single_add]; congr 1; ring
   | ha f g hf hg => simp only [mul_add,logPolyOver_add,hf,hg]; abel
 | ha f g hf hg => simp only [add_mul,logPolyOver_add,hf,hg]; abel
noncomputable abbrev logPoly (w:G →+ ℤ) (f:Laurent G):Laurent G:=logPolyOver w f
@[simp] lemma logPoly_coeff (w:G →+ ℤ) (f:Laurent G) (a:G) :
   (logPoly w f).coeff a=w a*f.coeff a:=by
 simpa only [Int.cast_id] using logPolyOver_coeff w f a
lemma logPoly_add (w:G →+ ℤ) (f g:Laurent G) :
   logPoly w (f+g)=logPoly w f+logPoly w g:=logPolyOver_add w f g
lemma logPoly_single (w:G →+ ℤ) (a:G) (c:ℤ) :
   logPoly w (single a c)=single a (w a*c):=by
 simpa only [Int.cast_id] using logPolyOver_single w a c
lemma logPoly_mul (w:G →+ ℤ) (f g:Laurent G) :
   logPoly w (f*g)=logPoly w f*g+f*logPoly w g:=logPolyOver_mul w f g
lemma logPoly_pow_succ (w:G →+ ℤ) (f:Laurent G) (n:ℕ) :
   logPoly w (f^(n+1))=(n+1:ℤ) • (f^n*logPoly w f):=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [pow_succ f (n+1),logPoly_mul,ih,smul_mul_assoc,Nat.cast_succ,add_smul,one_smul]
   have h:f^n*logPoly w f*f=f^(n+1)*logPoly w f:=by
     rw [mul_assoc,mul_comm (logPoly w f) f, ← mul_assoc, ← pow_succ]
   rw [h,add_smul,add_smul,one_smul]
lemma act_log_zero (w:G →+ ℤ) (f:Laurent G) (v:G → ℤ) :
   act f (fun a => w a*v a) 0=-act (logPoly w f) v 0:=by
 classical
 induction f using induction_single_add with
 | hs a c => simp [logPoly_single]; ring
 | ha f g hf hg => simp only [act_add,logPoly_add,hf,hg]; ring
lemma dvd_act_log (w:G →+ ℤ) (f:Laurent G) (v:G → ℤ) (n:ℕ) :
   (n+1:ℤ) ∣ act (f^(n+1)) (fun a => w a*v a) 0:=by
 rw [act_log_zero,logPoly_pow_succ]
 refine ⟨-act (f^n*logPoly w f) v 0, ?_⟩
 rw [act_zsmul_left,mul_neg]
@[simp] lemma act_sub_right (f:Laurent G) (v w:G → ℤ) (e:G) :
   act f (v - w) e=act f v e - act f w e:=by
 simp only [act,Finsupp.sum,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma dvd_act_of_pointwise (f:Laurent G) (v:G → ℤ) (e:G) (m:ℤ)
   (h:∀ a,m ∣ v a):m ∣ act f v e:=by
 exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (h (e-a)) _
abbrev XYZ:=ℤ × ℤ × ℤ
def xExp:XYZ →+ ℤ where
 toFun:=Prod.fst
 map_zero':=rfl
 map_add' _ _:=rfl
def yExp:XYZ →+ ℤ where
 toFun e:=e.2.1
 map_zero':=rfl
 map_add' _ _:=rfl
def zExp:XYZ →+ ℤ where
 toFun e:=e.2.2
 map_zero':=rfl
 map_add' _ _:=rfl
def CartierCondition (p r:ℕ) (W:XYZ → ℤ):Prop :=
 ∀ s ≤ r, ∀ e:XYZ,(p:ℤ)^s ∣ e.1 → (p:ℤ)^s ∣ e.2.1 →
   (p:ℤ)^s ∣ e.2.2 → (p:ℤ)^s ∣ W e
lemma cartier_decompose (p r:ℕ) (hp:p.Prime) (W:XYZ → ℤ)
   (hw:CartierCondition p r W) :
   ∃ Vx Vy Vz R:XYZ → ℤ,
     ∀ e,W e=e.1*Vx e+e.2.1*Vy e+e.2.2*Vz e+(p:ℤ)^r*R e:=by
 have hv:∀ e:XYZ, ∃ vx vy vz R:ℤ,
     W e=e.1*vx+e.2.1*vy+e.2.2*vz+(p:ℤ)^r*R:=by
   intro e
   let m:ℤ:=(p:ℤ)^r
   let g₁:=Int.gcd e.2.2 m
   let g₂:=Int.gcd e.2.1 (g₁:ℤ)
   let g:=Int.gcd e.1 (g₂:ℤ)
   have hg₁z:(g₁:ℤ) ∣ e.2.2:=Int.gcd_dvd_left _ _
   have hg₁m:(g₁:ℤ) ∣ m:=Int.gcd_dvd_right _ _
   have hg₂y:(g₂:ℤ) ∣ e.2.1:=Int.gcd_dvd_left _ _
   have hg₂₁:(g₂:ℤ) ∣ (g₁:ℤ):=Int.gcd_dvd_right _ _
   have hgx:(g:ℤ) ∣ e.1:=Int.gcd_dvd_left _ _
   have hg₂:(g:ℤ) ∣ (g₂:ℤ):=Int.gcd_dvd_right _ _
   have hgm:g ∣ p^r:=by
     have hd:(g:ℤ) ∣ (p:ℤ)^r:=hg₂.trans (hg₂₁.trans hg₁m)
     exact_mod_cast hd
   obtain ⟨s,hs,he⟩:=(Nat.dvd_prime_pow hp).1 hgm
   have hg':(g:ℤ)=(p:ℤ)^s:=by exact_mod_cast he
   have hf:(g:ℤ) ∣ W e:=by
     rw [hg'] at hgx hg₂ ⊢
     exact hw s hs e hgx (hg₂.trans hg₂y) (hg₂.trans (hg₂₁.trans hg₁z))
   obtain ⟨k,hk⟩:=hf
   refine ⟨Int.gcdA e.1 (g₂:ℤ)*k,
     Int.gcdA e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k,
     Int.gcdA e.2.2 m*Int.gcdB e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k,
     Int.gcdB e.2.2 m*Int.gcdB e.2.1 (g₁:ℤ)*Int.gcdB e.1 (g₂:ℤ)*k, ?_⟩
   change W e=_+m*_
   rw [hk]
   have h₀:(g:ℤ)=_:=Int.gcd_eq_gcd_ab e.1 (g₂:ℤ)
   have h₁:(g₂:ℤ)=_:=Int.gcd_eq_gcd_ab e.2.1 (g₁:ℤ)
   have h₂:(g₁:ℤ)=_:=Int.gcd_eq_gcd_ab e.2.2 m
   linear_combination k*h₀+k*(Int.gcdB e.1 (g₂:ℤ))*h₁ +
     k*(Int.gcdB e.1 (g₂:ℤ))*(Int.gcdB e.2.1 (g₁:ℤ))*h₂
 choose vx vy vz rem h using hv
 exact ⟨vx,vy,vz,rem,h⟩
theorem dvd_const_of_cartier (p r k:ℕ) (hp:p.Prime) (hn:p^r ∣ k+2)
   (F H:Laurent XYZ) (W:XYZ → ℤ) (hw:CartierCondition p r W)
   (hW:∀ e,(p:ℤ)^r ∣ act (F^2) W e - H.coeff e) :
   (p:ℤ)^r ∣ (F^k*H).coeff 0:=by
 have hn':(p:ℤ)^r ∣ (k:ℤ)+1+1:=by
   exact_mod_cast hn
 obtain ⟨vx,vy,vz,rem,h⟩:=cartier_decompose p r hp W hw
 let vx':XYZ → ℤ:=fun e => xExp e*vx e
 let vy':XYZ → ℤ:=fun e => yExp e*vy e
 let vz':XYZ → ℤ:=fun e => zExp e*vz e
 have he:W=vx'+vy'+vz'+fun e => (p:ℤ)^r*rem e:=funext h
 have d1:=hn'.trans (dvd_act_log xExp F vx (k+1))
 have d2:=hn'.trans (dvd_act_log yExp F vy (k+1))
 have d3:=hn'.trans (dvd_act_log zExp F vz (k+1))
 have dW:(p:ℤ)^r ∣ act (F^(k+2)) W 0:=by
   rw [he,act_add_right,act_add_right,act_add_right,act_int_mul]
   exact dvd_add (dvd_add (dvd_add d1 d2) d3) (dvd_mul_right _ _)
 have hd:=dvd_act_of_pointwise (F^k) (act (F^2) W - H.coeff) 0 ((p:ℤ)^r) hW
 rw [act_sub_right, ← act_mul, ← pow_add,act_coeff] at hd
 exact (dvd_sub dW hd).trans (by rw [sub_sub_cancel])
end A329105.CartierResidue
end
/- SparseLaurent -/
section
namespace A329105.SparseLaurent
open AddMonoidAlgebra A329105.CartierResidue
abbrev Exp:=ℤ × ℤ × ℤ × ℤ
abbrev Term:=Exp × ℤ
abbrev Data:=List Term
noncomputable def eval (xs:Data):Laurent Exp :=
 (xs.map (fun t => single t.1 t.2)).sum
@[simp] lemma eval_nil:eval []=0:=rfl
@[simp] lemma eval_cons (t:Term) (xs:Data) :
   eval (t::xs)=single t.1 t.2+eval xs:=rfl
@[simp] lemma eval_append (xs ys:Data):eval (xs++ys)=eval xs+eval ys:=by
 simp [eval]
def insertHead (t:Term):Data → Data
 | [] => if t.2=0 then [] else [t]
 | u::us => if t.1=u.1 then
     if t.2+u.2=0 then us else (t.1,t.2+u.2)::us
   else if t.2=0 then u::us else t::u::us
private lemma eval_insert (t:Term) (xs:Data):eval (insertHead t xs)=single t.1 t.2+eval xs:=by
 rcases xs with _|⟨u,us⟩
 · simp only [insertHead]; split <;> simp_all
 · simp only [insertHead]; split
   · rename_i h
     simp only [eval_cons,← h]
     split <;> rename_i hh
     · have hz:single t.1 t.2+(single t.1 u.2:Laurent Exp)=0:=by
         rw [← single_add,hh,single_zero]
       simp only [← add_assoc,hz,zero_add]
     · rw [eval_cons,← add_assoc,← single_add]
   · split <;> simp_all
def squash:Data → Data
 | [] => []
 | t::ts => insertHead t (squash ts)
lemma eval_squash (xs:Data):eval (squash xs)=eval xs:=by
 induction xs with
 | nil => rfl
 | cons _ xs h => simp [squash,eval_insert,h]
def leExp (a b:Exp):Bool :=
 if a.1≠b.1 then decide (a.1 < b.1)
 else if a.2.1≠b.2.1 then decide (a.2.1 < b.2.1)
 else if a.2.2.1≠b.2.2.1 then decide (a.2.2.1 < b.2.2.1)
 else decide (a.2.2.2≤ b.2.2.2)
def mergeFuel:ℕ → Data → Data → Data
 | 0,xs,ys => xs++ys
 | _+1, [],ys => ys
 | _+1,xs, [] => xs
 | n+1,x::xs,y::ys =>
   if x.1=y.1 then insertHead (x.1,x.2+y.2) (mergeFuel n xs ys)
   else if leExp x.1 y.1 then x::mergeFuel n xs (y::ys) else y::mergeFuel n (x::xs) ys
private lemma eval_mergeFuel (n:ℕ) (xs ys:Data):eval (mergeFuel n xs ys)=eval xs+eval ys:=by
 induction n generalizing xs ys with
 | zero => simp [mergeFuel]
 | succ n ih =>
   cases xs with
   | nil => simp [mergeFuel]
   | cons x xs =>
     cases ys with
     | nil => simp [mergeFuel]
     | cons y ys =>
       simp only [mergeFuel]
       split
       · rename_i h
         simp only [eval_insert,ih,eval_cons,← h,single_add]
         abel
       · split <;> simp only [eval_cons,ih] <;> abel
def merge (xs ys:Data):Data:=mergeFuel (xs.length+ys.length) xs ys
@[simp] theorem eval_merge (xs ys:Data):eval (merge xs ys)=eval xs+eval ys:=eval_mergeFuel _ xs ys
private def sortFuel:ℕ → Data → Data
 | 0,xs => xs
 | n+1,xs =>
   if xs.length≤ 1 then squash xs else
     let cut:=xs.length/2
     merge (sortFuel n (xs.take cut)) (sortFuel n (xs.drop cut))
private lemma eval_sortFuel (n:ℕ) (xs:Data):eval (sortFuel n xs)=eval xs:=by
 induction n generalizing xs with
 | zero => rfl
 | succ n ih =>
   simp only [sortFuel]
   split
   · exact eval_squash xs
   · rw [merge,eval_mergeFuel,ih,ih,← eval_append,List.take_append_drop]
def normalize (xs:Data):Data:=sortFuel xs.length xs
@[simp] lemma eval_normalize (xs:Data):eval (normalize xs)=eval xs:=by
 exact eval_sortFuel _ _
def sum (xs:List Data):Data:=normalize xs.flatten
def mulTerm (t u:Term):Term:=(t.1+u.1,t.2*u.2)
@[simp] lemma eval_sum (xs:List Data):eval (sum xs)=(xs.map eval).sum:=by
 rw [sum,eval_normalize]
 induction xs with
 | nil => rfl
 | cons _ xs h => simp [h]
def paramExp:Exp →+ ℤ :=
 { toFun:=fun e => e.2.2.2
   map_zero':=rfl
   map_add':=fun _ _ => rfl }
def xExp:Exp →+ ℤ :=
 { toFun:=Prod.fst
   map_zero':=rfl
   map_add':=fun _ _ => rfl }
def yExp:Exp →+ ℤ :=
 { toFun:=fun e => e.2.1
   map_zero':=rfl
   map_add':=fun _ _ => rfl }
end A329105.SparseLaurent
end
/- PackedLaurent -/
section
namespace A329105.PackedLaurent
open AddMonoidAlgebra A329105.CartierResidue
open scoped Pointwise
open SparseLaurent (Exp)
inductive Form where
 | atom (e:Exp) (n:ℤ)
 | add (x y:Form)
 | mul (x y:Form)
namespace Form
def constant (n:ℤ):=Form.atom 0 n
def scale (n:ℤ) (x:Form):=Form.mul (constant n) x
def sub (x y:Form):=Form.add x (scale (-1) y)
def pow (x:Form):ℕ → Form
 | 0 => constant 1
 | n+1 => Form.mul x (pow x n)
def sum (xs:List Form):Form:=xs.foldr Form.add (constant 0)
def subst (f:Exp →+ Exp):Form → Form
 | .atom e n => .atom (f e) n
 | .add x y => .add (subst f x) (subst f y)
 | .mul x y => .mul (subst f x) (subst f y)
def logDiff (f:Exp →+ ℤ):Form → Form
 | .atom e n => .atom e (f e*n)
 | .add x y => .add (logDiff f x) (logDiff f y)
 | .mul x y => .add (.mul (logDiff f x) y) (.mul x (logDiff f y))
noncomputable def denotation:Form → Laurent Exp
 | .atom e n => single e n
 | .add x y => denotation x+denotation y
 | .mul x y => denotation x*denotation y
@[simp] theorem denote_subst (f:Exp →+ Exp) (x:Form) :
   denotation (subst f x)=mapDomainRingHom ℤ f (denotation x):=by
 induction x with
 | atom e n => change _=mapDomain f (single e n:Laurent Exp); rw [mapDomain_single]; rfl
 | add x y hx hy => simp only [subst,denotation,hx,hy,map_add]
 | mul x y hx hy => simp only [subst,denotation,hx,hy,map_mul]
@[simp] theorem denote_logDiff (f:Exp →+ ℤ) (x:Form) :
   denotation (logDiff f x)=logPoly f (denotation x):=by
 induction x <;> simp only [logDiff,denotation,logPoly_add,logPoly_mul,logPoly_single, *]
def boundCoord (w:Exp →+ ℤ):Form → ℕ
 | .atom e _ => (w e).natAbs
 | .add x y => max (boundCoord w x) (boundCoord w y)
 | .mul x y => boundCoord w x+boundCoord w y
def zExp:Exp →+ ℤ where
 toFun e:=e.2.2.1
 map_zero':=rfl
 map_add' _ _:=rfl
def radius (x:Form):=max (boundCoord SparseLaurent.xExp x)
 (max (boundCoord SparseLaurent.yExp x) (boundCoord zExp x))
def box (n:ℕ):Set Exp:={e | e.1.natAbs≤ n ∧ e.2.1.natAbs≤ n ∧ e.2.2.1.natAbs≤ n}
private lemma support_coord (w:Exp →+ ℤ) (x:Form) {e:Exp}
   (he:e ∈ (denotation x).coeff.support):(w e).natAbs ≤ boundCoord w x:=by
 classical
 induction x generalizing e with
 | atom v c =>
   have hv:e=v:=Finset.mem_singleton.mp (Finsupp.support_single_subset he)
   subst e
   rfl
 | add x y hx hy =>
   change e ∈ ((denotation x).coeff+(denotation y).coeff).support at he
   rcases Finset.mem_union.mp (Finsupp.support_add he) with h|h
   · exact (hx h).trans (le_max_left ..)
   · exact (hy h).trans (le_max_right ..)
 | mul x y hx hy =>
   have hm:=support_coeff_mul_subset (denotation x) (denotation y) he
   obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hm
   rw [map_add]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hx ha) (hy hb))
lemma support_denotation (x:Form):↑(denotation x).coeff.support ⊆ box (radius x):=by
 intro e he
 exact ⟨(support_coord SparseLaurent.xExp x he).trans (le_max_left ..),
   (support_coord SparseLaurent.yExp x he).trans ((le_max_left ..).trans (le_max_right ..)),
   (support_coord zExp x he).trans ((le_max_right ..).trans (le_max_right ..))⟩
def weight:Exp →+ ℤ where
 toFun e:=e.1+9*e.2.1+81*e.2.2.1+729*e.2.2.2
 map_zero':=by decide
 map_add' a b:=by
   rcases a with ⟨a₁,a₂,a₃,a₄⟩
   rcases b with ⟨b₁,b₂,b₃,b₄⟩
   change (a₁+b₁)+9*(a₂+b₂)+81*(a₃+b₃)+729*(a₄+b₄)=_
   change _=(a₁+9*a₂+81*a₃+729*a₄)+(b₁+9*b₂+81*b₃+729*b₄)
   ring
lemma weight_inj:Set.InjOn weight (box 4):=by
 rintro ⟨a,b,c,d⟩ ha ⟨e,f,g,h⟩ hb hw
 change a+9*b+81*c+729*d=e+9*f+81*g+729*h at hw
 change a.natAbs≤ 4 ∧ b.natAbs≤ 4 ∧ c.natAbs≤ 4 at ha
 change e.natAbs≤ 4 ∧ f.natAbs≤ 4 ∧ g.natAbs≤ 4 at hb
 have h₁:a=e:=by
   have hh:a-e=9*((f-b)+9*(g-c)+81*(h-d)):=by linarith
   omega
 have h₂:b=f:=by
   have hh:b-f=9*((g-c)+9*(h-d)):=by linarith
   omega
 have h₃:c=g:=by
   have hh:c-g=9*(h-d):=by linarith
   omega
 have h₄:d=h:=by linarith
 cases h₁; cases h₂; cases h₃; cases h₄; rfl
def lowest:Form → ℤ
 | .atom e _ => weight e
 | .add x y => min (lowest x) (lowest y)
 | .mul x y => lowest x+lowest y
def pack {S:Type*} [Ring S] (t:S):Form → S
 | .atom _ n => n
 | .add x y =>
   let l:=min (lowest x) (lowest y)
   t^((lowest x-l).toNat)*pack t x+t^((lowest y-l).toNat)*pack t y
 | .mul x y => pack t x*pack t y
def pack2 (bits:ℕ):Form → ℤ
 | .atom _ n => n
 | .add x y =>
   let l:=min (lowest x) (lowest y)
   (pack2 bits x <<< (bits*(lowest x-l).toNat)) +
     (pack2 bits y <<< (bits*(lowest y-l).toNat))
 | .mul x y => pack2 bits x*pack2 bits y
lemma pack2_eq (bits:ℕ) (x:Form):pack2 bits x=pack ((2:ℤ)^bits) x:=by
 induction x with
 | atom e n => rfl
 | add x y hx hy =>
   simp only [pack2,pack,Int.shiftLeft_eq',Int.natCast_pow,hx,hy,pow_mul]
   ring
 | mul x y hx hy => simp only [pack2,pack,hx,hy]
def mass:Form → ℕ
 | .atom _ n => n.natAbs
 | .add x y => mass x+mass y
 | .mul x y => mass x*mass y
noncomputable def majorant (t:Polynomial ℕ):Form → Polynomial ℕ
 | .atom _ n => Polynomial.C n.natAbs
 | .add x y =>
   let l:=min (lowest x) (lowest y)
   t^((lowest x-l).toNat)*majorant t x+t^((lowest y-l).toNat)*majorant t y
 | .mul x y => majorant t x*majorant t y
lemma eval_pack (B:ℤ) (x:Form):(pack (Polynomial.X:Polynomial ℤ) x).eval B=pack B x:=by
 induction x <;> simp [pack, *]
lemma eval_majorant (x:Form):(majorant Polynomial.X x).eval 1=mass x:=by
 induction x <;> simp [majorant,mass, *]
private def Dominated (p:Polynomial ℤ) (q:Polynomial ℕ) :=
 ∀ n,(p.coeff n).natAbs ≤ q.coeff n
private lemma Dominated.add {p p':Polynomial ℤ} {q q':Polynomial ℕ}
   (h:Dominated p q) (h':Dominated p' q'):Dominated (p+p') (q+q'):=by
 intro n
 rw [Polynomial.coeff_add,Polynomial.coeff_add]
 exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h n) (h' n))
private lemma abs_sum_le {ι:Type*} (s:Finset ι) (f:ι → ℤ) :
   (∑ i ∈ s,f i).natAbs ≤ ∑ i ∈ s,(f i).natAbs:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)
private lemma Dominated.mul {p p':Polynomial ℤ} {q q':Polynomial ℕ}
   (h:Dominated p q) (h':Dominated p' q'):Dominated (p*p') (q*q'):=by
 intro n
 rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
 apply (abs_sum_le _ _).trans
 apply Finset.sum_le_sum
 intro i _
 rw [Int.natAbs_mul]
 exact Nat.mul_le_mul (h i.1) (h' i.2)
private lemma Dominated.shift {p:Polynomial ℤ} {q:Polynomial ℕ} (h:Dominated p q) (a:ℕ) :
   Dominated (Polynomial.X^a*p) (Polynomial.X^a*q):=by
 intro n
 rw [Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_pow_mul']
 split_ifs with h₀
 · exact h _
 · simp
private lemma pack_dominated (x:Form):Dominated (pack Polynomial.X x) (majorant Polynomial.X x):=by
 induction x with
 | atom e c =>
   intro n
   simp only [pack,majorant,← Polynomial.C_eq_intCast c,Polynomial.coeff_C]
   split_ifs <;> simp
 | add x y hx hy => exact (hx.shift _).add (hy.shift _)
 | mul x y hx hy => exact hx.mul hy
lemma pack_coeff_le (x:Form) (n:ℕ):((pack (Polynomial.X:Polynomial ℤ) x).coeff n).natAbs ≤ mass x:=by
 apply (pack_dominated x n).trans
 rw [← eval_majorant x]
 by_cases hn:n ≤ (majorant Polynomial.X x).natDegree
 · simp only [Polynomial.eval_eq_sum_range,one_pow,mul_one]
   exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hn)
 · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   exact Nat.zero_le _
private lemma polynomial_zero_of_eval (B:ℤ) (hB:B≠0) (p:Polynomial ℤ)
   (h:p.eval B=0) (hb:∀ n,(p.coeff n).natAbs < B.natAbs):p=0:=by
 ext n
 rw [Polynomial.coeff_zero]
 induction n generalizing p with
 | zero =>
   have he:=congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd:B ∣ p.coeff 0:=⟨-p.divX.eval B,by linear_combination he⟩
   by_contra hn
   exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
 | succ n ih =>
   have he:=congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd:B ∣ p.coeff 0:=⟨-p.divX.eval B,by linear_combination he⟩
   have h₀:p.coeff 0=0:=by
     by_contra hn
     exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
   rw [h₀,add_zero] at he
   rw [← Polynomial.coeff_divX]
   exact ih p.divX ((mul_eq_zero.mp he).resolve_left hB) (by intro j; rw [Polynomial.coeff_divX]; exact hb _)
lemma pack_correct (x:Form) :
   LaurentPolynomial.T (lowest x)*Polynomial.toLaurent (pack Polynomial.X x) =
     mapDomainRingHom ℤ weight (denotation x):=by
 induction x with
 | atom e c =>
   simp only [lowest,pack,denotation,← Polynomial.C_eq_intCast c,Polynomial.toLaurent_C]
   change (single (weight e) 1:Laurent ℤ)*single 0 c=mapDomain weight (single e c:Laurent Exp)
   simp [mapDomain_single]
 | add x y hx hy =>
   let m:=min (lowest x) (lowest y)
   have hm₁:m+(((lowest x-m).toNat:ℕ):ℤ)=lowest x:=by dsimp [m]; omega
   have hm₂:m+(((lowest y-m).toNat:ℕ):ℤ)=lowest y:=by dsimp [m]; omega
   simp only [lowest,pack,denotation,map_add,map_mul,Polynomial.toLaurent_X_pow,mul_add]
   change LaurentPolynomial.T m*(LaurentPolynomial.T ((lowest x-m).toNat:ℕ)*_) +
     LaurentPolynomial.T m*(LaurentPolynomial.T ((lowest y-m).toNat:ℕ)*_)=_
   rw [← mul_assoc,← LaurentPolynomial.T_add,hm₁,hx,← mul_assoc,← LaurentPolynomial.T_add,hm₂,hy]
 | mul x y hx hy =>
   simp only [lowest,pack,denotation,map_mul,LaurentPolynomial.T_add,← hx,← hy]
   ring
theorem zero_of_pack_zero_inBox (B:ℤ) (hB:B≠0) (x:Form)
   (hx:↑(denotation x).coeff.support ⊆ box 4)
   (hm:mass x < B.natAbs) (h:pack B x=0):denotation x=0:=by
 have hp:pack Polynomial.X x=0:=polynomial_zero_of_eval B hB _ (by rwa [eval_pack])
   (fun n => (pack_coeff_le x n).trans_lt hm)
 have he:=pack_correct x
 rw [hp,map_zero,mul_zero] at he
 have hz:(Finsupp.mapDomain weight (denotation x).coeff)=Finsupp.mapDomain weight (0:(Exp →₀ ℤ)):=by
   have h:=congrArg (fun P:Laurent ℤ => P.coeff) he.symm
   change Finsupp.mapDomain weight (denotation x).coeff=0 at h
   rwa [Finsupp.mapDomain_zero]
 exact AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn (box 4) weight_inj hx (by simp) hz)
theorem zero_of_pack_zero (B:ℤ) (hB:B≠0) (x:Form) (hr:radius x ≤ 4)
   (hm:mass x < B.natAbs) (h:pack B x=0):denotation x=0:=by
 apply zero_of_pack_zero_inBox B hB x _ hm h
 intro e he
 have ⟨a,b,c⟩:=support_denotation x he
 exact ⟨a.trans hr,b.trans hr,c.trans hr⟩
end Form
end A329105.PackedLaurent
end
/- PeriodEquation -/
section
namespace A329105
open PowerSeries
open scoped BigOperators
namespace PeriodEquation
variable {R:Type*} [CommRing R]
def operator:Fin 7 → Fin 4 → ℤ :=
 ![![0,0,0,1], ![-1,-3,-3,7], ![-24,-80,-84,-10], ![-102,-428,-504,-178],
   ![-36,-414,-810,-387], ![999,1863,891,27], ![1620,3510,2430,540]]
noncomputable def euler (H:PowerSeries R):PowerSeries R:=X*derivative R H
@[simp] lemma coeff_euler (H:PowerSeries R) (n:ℕ) :
   coeff n (euler H)=(n:R)*coeff n H:=by
 cases n with
 | zero => simp [euler]
 | succ n =>
   rw [euler,← pow_one (X:PowerSeries R),coeff_X_pow_mul',
     if_pos (by omega:1≤ n+1),Nat.add_sub_cancel,coeff_derivative]
   push_cast
   ring
@[simp] lemma coeff_iterate_euler (H:PowerSeries R) (k n:ℕ) :
   coeff n ((euler (R:=R))^[k] H)=(n:R)^k*coeff n H:=by
 induction k with
 | zero => simp
 | succ k ih => rw [Function.iterate_succ_apply',coeff_euler,ih,pow_succ',mul_assoc]
noncomputable def row (j:Fin 7) (H:PowerSeries R):PowerSeries R :=
 ∑ k:Fin 4,C (operator j k:R)*((euler (R:=R))^[k.val] H)
noncomputable def applyOperator (H:PowerSeries R):PowerSeries R :=
 ∑ j:Fin 7,X^j.val*row j H
end PeriodEquation
end A329105
end
/- PeriodPullback -/
section
namespace A329105.PeriodPullback
variable {K:Type*} [Field K] [Algebra ℤ K]
variable (D:Derivation ℤ K K)
private lemma dMul (a b:K):D (a*b)=a*D b+b*D a:=by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dDiv (a b:K):D (a/b)=(b*D a-a*D b)/b^2:=by
 rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,inv_pow,mul_comm]
private lemma dSq (a:K):D (a^2)=2*a*D a:=by
 rw [pow_two,dMul]
 ring
private lemma dTwo:D (2:K)=0:=D.map_natCast 2
private lemma dThree:D (3:K)=0:=D.map_natCast 3
private lemma dFour:D (4:K)=0:=D.map_natCast 4
noncomputable def normal (I f:K):K:=D (D (D f))+4*I*D f+2*D I*f
noncomputable def gauge (P Q:K):K:=Q-D P/2-P^2/4
theorem normal_gauge (h₂:(2:K)≠0) (P Q G H:K) (hG:D G=P*G) :
   normal D (gauge D P Q) (G*H)=G*(D (D (D H))+3*P*D (D H)+
     (D P+4*Q+2*P^2)*D H+(2*D Q+4*P*Q)*H):=by
 have h₄:(4:K)≠0:=by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ h₂
 simp only [normal,gauge,dMul,dDiv,dSq,map_sub,map_add,dTwo,dFour,mul_zero,sub_zero,hG]
 field_simp [h₂,h₄]
 ring
noncomputable def halfSchwarzian (u:K):K :=
 (D (D u)/u-(3/2)*(D u/u)^2)/2
theorem normal_pullback (h₂:(2:K)≠0) (u I I₁ f f₁ f₂ f₃:K) (hu:u≠0)
   (hf₀:D f=u*f₁) (hf₁:D f₁=u*f₂) (hf₂:D f₂=u*f₃) (hI:D I=u*I₁) :
   normal D (u^2*I+halfSchwarzian D u) (f/u)=u^2*(f₃+4*I*f₁+2*I₁*f):=by
 simp only [normal,halfSchwarzian,dMul,dDiv,dSq,map_sub,map_add,dTwo,dThree,
   mul_zero,sub_zero,add_zero,zero_div,hf₀,hf₁,hf₂,hI]
 field_simp [hu,h₂]
 ring
noncomputable def rebase (t:K):Derivation ℤ K K:=(D t)⁻¹ • D
theorem rebase_apply (t f:K):rebase D t f=(D t)⁻¹*D f:=by
 rw [rebase,Derivation.smul_apply,smul_eq_mul]
theorem rebase_chain (t f:K) (ht:D t≠0):D f=D t*(rebase D t) f:=by
 rw [rebase_apply,← mul_assoc,mul_inv_cancel₀ ht,one_mul]
theorem normal_rebase (h₂:(2:K)≠0) (t I f:K) (ht:D t≠0) :
   normal D ((D t)^2*I+halfSchwarzian D (D t)) (f/D t) =
     (D t)^2*normal (rebase D t) I f :=
 normal_pullback D h₂ _ _ _ _ _ _ _ ht
   (rebase_chain D t f ht) (rebase_chain D t _ ht)
   (rebase_chain D t _ ht) (rebase_chain D t I ht)
end A329105.PeriodPullback
end
/- PeriodOperator -/
section
namespace A329105.PeriodOperator
open PeriodEquation
variable {K:Type*} [Field K] [Algebra ℤ K]
def discriminant (z:K):=(1-z)*(1+4*z)*(1-5*z)
def P (z:K):=(50*z^3-38*z^2-3*z+1)/(z*discriminant z)
def Q (z:K):=(360*z^4+33*z^3-68*z^2-27*z-2)/(4*z*discriminant z*(3*z+1)^2)
def I (z:K) :=
 (2700*z^8-2340*z^7+2613*z^6+1386*z^5+311*z^4+112*z^3+15*z^2+2*z+1)/
   (4*z^2*(discriminant z)^2*(3*z+1)^2)
noncomputable def col (z:K) (k:Fin 4):K :=
 ∑ j:Fin 7,(operator j k:K)*z^j.val
private lemma dMul (D:Derivation ℤ K K) (a b:K):D (a*b)=a*D b+b*D a:=by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dDiv (D:Derivation ℤ K K) (a b:K) :
   D (a/b)=(b*D a-a*D b)/b^2:=by
 rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,inv_pow,mul_comm]
private lemma dPow (D:Derivation ℤ K K) (a:K) (n:ℕ) :
   D (a^n)=n*a^(n-1)*D a:=by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
private lemma d1 (D:Derivation ℤ K K):D 1=0:=D.map_one_eq_zero
private lemma d2 (D:Derivation ℤ K K):D 2=0:=D.map_natCast 2
private lemma d3 (D:Derivation ℤ K K):D 3=0:=D.map_natCast 3
private lemma d4 (D:Derivation ℤ K K):D 4=0:=D.map_natCast 4
private lemma d5 (D:Derivation ℤ K K):D 5=0:=D.map_natCast 5
private lemma d27 (D:Derivation ℤ K K):D 27=0:=D.map_natCast 27
private lemma d33 (D:Derivation ℤ K K):D 33=0:=D.map_natCast 33
private lemma d38 (D:Derivation ℤ K K):D 38=0:=D.map_natCast 38
private lemma d50 (D:Derivation ℤ K K):D 50=0:=D.map_natCast 50
private lemma d68 (D:Derivation ℤ K K):D 68=0:=D.map_natCast 68
private lemma d360 (D:Derivation ℤ K K):D 360=0:=D.map_natCast 360
private lemma dR (D:Derivation ℤ K K) (z:K) (hz:D z=1) :
   D (discriminant z)=60*z^2-38*z-2:=by
 simp only [discriminant,dMul,map_add,map_sub,hz,d1,d4,d5]
 ring
private lemma col0 (z:K):col z 0 =
   (0:K)*z^0+(-1:K)*z^1+(-24:K)*z^2+(-102:K)*z^3+(-36:K)*z^4+(999:K)*z^5+(1620:K)*z^6:=by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((0:ℤ):K)*z^0+(((-1:ℤ):K)*z^1+(((-24:ℤ):K)*z^2+(((-102:ℤ):K)*z^3+(((-36:ℤ):K)*z^4+(((999:ℤ):K)*z^5+(((1620:ℤ):K)*z^6)))))))=_
 push_cast
 ring
private lemma col1 (z:K):col z 1 =
   (0:K)*z^0+(-3:K)*z^1+(-80:K)*z^2+(-428:K)*z^3+(-414:K)*z^4+(1863:K)*z^5+(3510:K)*z^6:=by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((0:ℤ):K)*z^0+(((-3:ℤ):K)*z^1+(((-80:ℤ):K)*z^2+(((-428:ℤ):K)*z^3+(((-414:ℤ):K)*z^4+(((1863:ℤ):K)*z^5+(((3510:ℤ):K)*z^6)))))))=_
 push_cast
 ring
private lemma col2 (z:K):col z 2 =
   (0:K)*z^0+(-3:K)*z^1+(-84:K)*z^2+(-504:K)*z^3+(-810:K)*z^4+(891:K)*z^5+(2430:K)*z^6:=by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((0:ℤ):K)*z^0+(((-3:ℤ):K)*z^1+(((-84:ℤ):K)*z^2+(((-504:ℤ):K)*z^3+(((-810:ℤ):K)*z^4+(((891:ℤ):K)*z^5+(((2430:ℤ):K)*z^6)))))))=_
 push_cast
 ring
private lemma col3 (z:K):col z 3 =
   (1:K)*z^0+(7:K)*z^1+(-10:K)*z^2+(-178:K)*z^3+(-387:K)*z^4+(27:K)*z^5+(540:K)*z^6:=by
 simp only [col,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 change (((1:ℤ):K)*z^0+(((7:ℤ):K)*z^1+(((-10:ℤ):K)*z^2+(((-178:ℤ):K)*z^3+(((-387:ℤ):K)*z^4+(((27:ℤ):K)*z^5+(((540:ℤ):K)*z^6)))))))=_
 push_cast
 ring
variable [CharZero K]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem symmetric_square (D:Derivation ℤ K K) (z:K) (hz:D z=1)
   (hnz:z≠0) (hR:discriminant z≠0) (h3:3*z+1≠0) :
   let c₀:=col z 0
   let c₁:=col z 1
   let c₂:=col z 2
   let c₃:=col z 3
   c₃=(3*z+1)^3*discriminant z ∧
   (3*c₃+c₂)*z^2=z^3*c₃*(3*P z) ∧
   (c₃+c₂+c₁)*z=z^3*c₃*(D (P z)+4*Q z+2*(P z)^2) ∧
   c₀=z^3*c₃*(2*D (Q z)+4*P z*Q z):=by
 have h2₀:(2:K)≠0:=by norm_num
 have h4₀:(4:K)≠0:=by norm_num
 dsimp only
 refine ⟨?_,?_,?_,?_⟩ <;>
   simp only [col0,col1,col2,col3,P,Q,dDiv,dMul,dPow,map_add,map_sub,dR D z hz,
     hz,d1,d2,d3,d4,d27,d33,d38,d50,d68,d360] <;>
   generalize hb:(3*z+1)=b at*<;>
   field_simp [hnz,h3,hR,h2₀,h4₀] <;> (try rw [← hb]) <;> unfold discriminant <;> ring
theorem gauge_identity (D:Derivation ℤ K K) (z:K) (hz:D z=1)
   (hnz:z≠0) (hR:discriminant z≠0) (h3:3*z+1≠0) :
   P z=1/z+D (discriminant z)/(2*discriminant z) ∧
   PeriodPullback.gauge D (P z) (Q z)=I z:=by
 have h2₀:(2:K)≠0:=by norm_num
 have h4₀:(4:K)≠0:=by norm_num
 constructor <;>
   simp only [PeriodPullback.gauge,P,Q,I,dDiv,dMul,dPow,map_add,map_sub,dR D z hz,
     hz,d1,d3,d38,d50] <;>
   generalize hb:(3*z+1)=b at*<;>
   field_simp [hnz,h3,hR,h2₀,h4₀] <;> (try rw [← hb]) <;> unfold discriminant <;> ring
theorem gauge_derivative (D:Derivation ℤ K K) (z G:K) (hz:D z=1)
   (hnz:z≠0) (hR:discriminant z≠0) (h3:3*z+1≠0)
   (hG:G^2=z^2*discriminant z):D G=P z*G:=by
 have h2:(2:K)≠0:=by norm_num
 have hG0:G≠0:=by
   intro h
   rw [h,zero_pow (by decide:2≠0)] at hG
   exact (mul_ne_zero (pow_ne_zero _ hnz) hR) hG.symm
 have hd:=congrArg D hG
 simp only [dMul,dPow,hz,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hd
 rw [(gauge_identity D z hz hnz hR h3).1]
 apply mul_left_cancel₀ (mul_ne_zero h2 hG0)
 calc
   _=z^2*D (discriminant z)+discriminant z*(2*z):=hd
   _=_:=by
     field_simp [hnz,hR,h2]
     linear_combination -(z*D (discriminant z)+2*discriminant z)*hG
theorem normal_of_operator {R:Type*} [CommRing R]
   (ev:PowerSeries R →+* K) (D:Derivation ℤ K K)
   (hder:∀ F,D (ev F)=ev (PowerSeries.derivative R F))
   (F:PowerSeries R) (hF:applyOperator F=0)
   (z G:K) (hz:ev PowerSeries.X=z) (hnz:z≠0)
   (hR:discriminant z≠0) (h3:3*z+1≠0) (hG:G^2=z^2*discriminant z) :
   PeriodPullback.normal D (I z) (G*ev F)=0:=by
 have hd:D z=1:=by rw [←hz,hder,PowerSeries.derivative_X,map_one]
 have he (f:PowerSeries R):ev (euler f)=z*D (ev f):=by
   rw [euler,map_mul,hz,← hder]
 have hem (n:ℕ):ev ((euler (R:=R))^[n] F)=((fun q:K => z*D q)^[n]) (ev F):=by
   induction n with
   | zero => rfl
   | succ n ih => rw [Function.iterate_succ_apply',he,ih,Function.iterate_succ_apply']
 have hE:=congrArg ev hF
 have hC (a:ℤ):ev (PowerSeries.C (a:R))=(a:K):=by
   rw [map_intCast (PowerSeries.C:R →+* PowerSeries R) a,map_intCast]
 simp only [applyOperator,row,map_sum,map_mul,map_pow,hC,
   hz,hem,map_zero,Finset.mul_sum,mul_comm (z^_) _,mul_assoc] at hE
 have hE':(∑ k:Fin 4,col z k*((fun q:K => z*D q)^[k.val]) (ev F))=0:=by
   unfold PeriodOperator.col
   simp only [Finset.sum_mul]
   rw [Finset.sum_comm]
   simpa only [mul_assoc,mul_left_comm,mul_comm] using hE
 have hD₁:∀ q:K,D (z*q)=z*D q+q:=by intro q; simp only [dMul,hd,mul_one]
 have hD₂:∀ q:K,D (z*(z*D (D q)+D q))=z^2*D (D (D q))+3*z*D (D q)+D q:=by
   intro q
   simp only [hD₁,map_add]
   ring
 have hform:col z 3*z^3*D (D (D (ev F)))+
     (3*col z 3+col z 2)*z^2*D (D (ev F))+
     (col z 3+col z 2+col z 1)*z*D (ev F)+col z 0*ev F=0:=by
   simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Fin.sum_univ_zero,add_zero] at hE'
   let E:=fun q:K => z*D q
   change col z 0*(E^[0]) (ev F)+(col z 1*(E^[1]) (ev F)+
     (col z 2*(E^[2]) (ev F)+col z 3*(E^[3]) (ev F)))=0 at hE'
   have h1 (q:K):(E^[1]) q=z*D q:=rfl
   have h2 (q:K):(E^[2]) q=z*(z*D (D q)+D q):=by
     change z*D (z*D q)=_
     rw [hD₁]
   have h3' (q:K):(E^[3]) q=z*(z^2*D (D (D q))+3*z*D (D q)+D q):=by
     rw [Function.iterate_succ_apply',h2]
     change z*D (z*(z*D (D q)+D q))=_
     rw [hD₂]
   rw [Function.iterate_zero_apply,h1,h2,h3'] at hE'
   linear_combination hE'
 obtain ⟨hc3,hc2,hc1,hc0⟩:=symmetric_square D z hd hnz hR h3
 have hn:z^3*col z 3≠0:=mul_ne_zero (pow_ne_zero _ hnz) (by rw [hc3]; exact mul_ne_zero (pow_ne_zero _ h3) hR)
 rw [hc2,hc1,hc0] at hform
 have hs:D (D (D (ev F)))+3*P z*D (D (ev F))+
     (D (P z)+4*Q z+2*(P z)^2)*D (ev F)+(2*D (Q z)+4*P z*Q z)*ev F=0:=by
   apply (mul_eq_zero.mp ?_).resolve_left hn
   linear_combination hform
 rw [← (gauge_identity D z hd hnz hR h3).2,
   PeriodPullback.normal_gauge D (by norm_num) _ _ _ _ (gauge_derivative D z G hd hnz hR h3 hG),hs,mul_zero]
end A329105.PeriodOperator
end
/- CurveCoordinates -/
section
namespace A329105.CurveCoordinates
open LaurentDerivative
open scoped PowerSeries
noncomputable section
abbrev L:=LaurentSeries ℚ
abbrev S:=PowerSeries ℚ
abbrev inL:=LaurentDerivative.ins (R:=ℚ)
instance:CharZero L:=charZero_of_injective_ringHom
 (f:=(HahnSeries.C:ℚ →+* L)) HahnSeries.C_injective
abbrev v₀:L:=v
def h:L:=v₀⁻¹
lemma v_ne:v₀≠0:=by
 intro he
 have heq:=congrArg (fun f:L => f.coeff 1) he
 simpa [v] using heq
lemma h_ne:h≠0:=inv_ne_zero v_ne
lemma inv_ins (f:S) (hf:PowerSeries.constantCoeff f≠0):inL f⁻¹=(inL f)⁻¹:=by
 have hu:IsUnit f:=PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf)
 have he:f*f⁻¹=1:=by
   rw [← PowerSeries.invOfUnit_eq f hf]
   exact PowerSeries.mul_invOfUnit f _ rfl
 have hz:inL f≠0:=fun h => hf (by rw [HahnSeries.ofPowerSeries_injective (show inL f=inL 0 by simpa using h),map_zero])
 apply mul_right_cancel₀ hz
 rw [inv_mul_cancel₀ hz,← map_mul,mul_comm f⁻¹ f,he,map_one]
lemma inL_ne_const (f:S) (hf:PowerSeries.constantCoeff f≠0):inL f≠0:=by
 intro h
 have he:=HahnSeries.ofPowerSeries_injective (show inL f=inL 0 by simpa using h)
 exact hf (by rw [he,map_zero])
end
end A329105.CurveCoordinates
end
/- CuspUniqueness -/
section
namespace A329105.CuspUniqueness
open PowerSeries
open scoped PowerSeries
variable {R:Type*} [CommRing R]
noncomputable def regularNormal (J f:R⟦X⟧):R⟦X⟧ :=
 euler (euler (euler f))-3*euler (euler f)+2*euler f+
   (4*J)*euler f+(2*euler J-4*J)*f
where euler:=PeriodEquation.euler
theorem unique [IsDomain R] [CharZero R] (J f g:R⟦X⟧)
   (hj:4*constantCoeff J=1) (hf:regularNormal J f=0) (hg:regularNormal J g=0)
   (h₁:coeff 1 f=coeff 1 g):f=g:=by
 have ce (F:R⟦X⟧) (n:ℕ):coeff n (regularNormal J F) =
     (n:R)^3*coeff n F-3*((n:R)^2*coeff n F)+2*((n:R)*coeff n F)+
     ∑ i ∈ Finset.range (n+1),(4*(((n-i:ℕ):R)-1)+2*(i:R))*coeff i J*coeff (n-i) F:=by
   simp only [regularNormal,regularNormal.euler,map_add,map_sub,PeriodEquation.coeff_euler]
   have cN (m:ℕ) (H:R⟦X⟧) (i:ℕ):coeff i ((m:R⟦X⟧)*H)=(m:R)*coeff i H:=by
     rw [← map_natCast (PowerSeries.C:R →+* R⟦X⟧),coeff_C_mul]
   have c2 (H:R⟦X⟧) (i:ℕ):=cN 2 H i
   have c3 (H:R⟦X⟧) (i:ℕ):=cN 3 H i
   have c4 (H:R⟦X⟧) (i:ℕ):=cN 4 H i
   simp only [Nat.cast_ofNat] at c2 c3 c4
   rw [c3,c2,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
     Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,add_assoc,← Finset.sum_add_distrib]
   have he:(∑ i ∈ Finset.range (n+1),
       ((coeff i (4*J))*(coeff (n-i) (PeriodEquation.euler F))+
       (coeff i (2*PeriodEquation.euler J-4*J))*(coeff (n-i) F))) =
       ∑ i ∈ Finset.range (n+1),(4*(((n-i:ℕ):R)-1)+2*(i:R))*coeff i J*coeff (n-i) F:=by
     apply Finset.sum_congr rfl
     intro i hi
     simp only [c2,c4,map_sub,PeriodEquation.coeff_euler]
     ring
   rw [he]
   simp only [PeriodEquation.coeff_euler]
   ring
 ext n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn:n=1
   · simpa only [hn] using h₁
   have he:=congrArg (coeff n) (hf.trans hg.symm)
   simp only [ce,Finset.sum_range_succ',Nat.sub_zero,Nat.cast_zero,mul_zero,add_zero,sub_zero,
     coeff_zero_eq_constantCoeff_apply] at he
   have ht:(∑ i ∈ Finset.range n,(4*(((n-(i+1):ℕ):R)-1)+2*((i+1:ℕ):R))*coeff (i+1) J*coeff (n-(i+1)) f)=
       ∑ i ∈ Finset.range n,(4*(((n-(i+1):ℕ):R)-1)+2*((i+1:ℕ):R))*coeff (i+1) J*coeff (n-(i+1)) g:=by
     apply Finset.sum_congr rfl
     intro i hi
     rw [ih _ (by have:=Finset.mem_range.mp hi; omega)]
   rw [ht] at he
   have hne:(n:R)-1≠0:=by
     intro hh
     apply hn
     exact Nat.cast_injective (R:=R) (by simpa using sub_eq_zero.mp hh)
   have hprod:((n:R)-1)^3*(coeff n f-coeff n g)=0:=by
     linear_combination he - ((n:R)-1)*(coeff n f-coeff n g)*hj
   exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hne))
end A329105.CuspUniqueness
end
/- CurveConnection -/
section
namespace A329105.CurveConnection
open LaurentDerivative CurveCoordinates PeriodPullback PeriodOperator CuspUniqueness
open scoped PowerSeries
noncomputable section
abbrev E:=LaurentDerivative.eulerDeriv (R:=ℚ)
def dh:Derivation ℤ L L:=(-v₀) • E
private lemma dMul (D:Derivation ℤ L L) (x y:L):D (x*y)=x*D y+y*D x:=by
 simpa only [smul_eq_mul] using D.leibniz x y
private lemma Ev:E v₀=v₀:=by
 ext1; funext n
 change (LaurentDerivative.euler v₀).coeff n=v₀.coeff n
 simp only [coeff_euler,v,HahnSeries.coeff_single]
 split_ifs with h
 · subst n; simp
 · simp
private lemma Eh:E h= -h:=by
 have hz:h*v₀=1:=inv_mul_cancel₀ v_ne
 rw [E.leibniz_of_mul_eq_one hz,Ev,smul_eq_mul]
 calc
   _=-(h*(h*v₀)):=by ring
   _=_:=by rw [hz,mul_one]
@[simp] theorem dh_h:dh h=1:=by
 rw [dh,Derivation.smul_apply,smul_eq_mul,Eh,neg_mul_neg,h,mul_inv_cancel₀ v_ne]
private lemma E_ins (f:S):E (inL f)=inL (PeriodEquation.euler f):=by
 have he:v₀*diff (inL f)=E (inL f):=by
   rw [diff,Derivation.smul_apply,smul_eq_mul,←mul_assoc,v_mul_vneg,one_mul]
 rw [←he,diff_ins,PeriodEquation.euler,map_mul,ins_X]
@[simp] theorem dh_eq (f:L):dh f= -(v₀^2)*diff f:=by
 rw [dh,diff,Derivation.smul_apply,Derivation.smul_apply,smul_eq_mul,smul_eq_mul,←mul_assoc]
 have he:(vneg:L)=h:=by
   apply mul_right_cancel₀ v_ne
   rw [h,inv_mul_cancel₀ v_ne,mul_comm,v_mul_vneg]
 rw [he,h]
 field_simp [v_ne]
theorem regularization (g J:S) :
   normal dh (v₀^2*inL J) (h^2*inL g)= -v₀*inL (regularNormal J g):=by
 have hD (f:L):dh f= -v₀*E f:=by rw [dh,Derivation.smul_apply,smul_eq_mul]
 have heh:E (h^2)=(-2:L)*h^2:=by rw [pow_two,dMul,Eh]; ring
 have hev:E (v₀^2)=2*v₀^2:=by rw [pow_two,dMul,Ev]; ring
 have vh:v₀*h=1:=mul_inv_cancel₀ v_ne
 have h₁:dh (h^2*inL g)=h*(2*inL g-E (inL g)):=by
   rw [hD,dMul,heh]
   rw [show -v₀*(h^2*E (inL g)+inL g*(-2*h^2))=(v₀*h)*(h*(2*inL g-E (inL g))) by ring,vh,one_mul]
 have h₂:dh (dh (h^2*inL g))=2*inL g-3*E (inL g)+E (E (inL g)):=by
   rw [h₁,hD,dMul,Eh,map_sub,dMul,show E (2:L)=0 from E.map_natCast 2,mul_zero,add_zero]
   rw [show -v₀*(h*(2*E (inL g)-E (E (inL g)))+(2*inL g-E (inL g))*(-h)) =
       (v₀*h)*(2*inL g-3*E (inL g)+E (E (inL g))) by ring,vh,one_mul]
 rw [normal,h₂,hD (2*inL g-3*E (inL g)+E (E (inL g))),h₁,hD (v₀^2*inL J)]
 simp only [regularNormal,regularNormal.euler,map_add,map_sub,map_mul,map_ofNat,
   dMul,hev,show E (2:L)=0 from E.map_natCast 2,show E (3:L)=0 from E.map_natCast 3,
   mul_zero,add_zero,←E_ins]
 unfold h
 field_simp [v_ne]
 ring
def ev (q:S) (hq:PowerSeries.HasSubst q):S →+* L :=
 inL.comp (PowerSeries.substAlgHom hq).toRingHom
private lemma ev_X (q:S) (hq:PowerSeries.HasSubst q):ev q hq PowerSeries.X=inL q:=by
 change inL ((PowerSeries.substAlgHom hq) PowerSeries.X)=inL q
 rw [PowerSeries.substAlgHom_X]
private lemma ev_apply (q:S) (hq:PowerSeries.HasSubst q) (F:S) :
   ev q hq F=inL (PowerSeries.subst q F):=by
 change inL (PowerSeries.substAlgHom hq F)=_
 rw [PowerSeries.coe_substAlgHom hq]
private lemma ev_chain (q:S) (hq:PowerSeries.HasSubst q) (hd:dh (inL q)≠0) (F:S) :
   rebase dh (inL q) (ev q hq F)=ev q hq (PowerSeries.derivative ℚ F):=by
 rw [rebase_apply,ev_apply,ev_apply,dh_eq,dh_eq,diff_ins,diff_ins,PowerSeries.derivative_subst hq,map_mul]
 have he:-(v₀^2)*inL (PowerSeries.derivative ℚ q)≠0:=by
   simpa only [dh_eq,diff_ins] using hd
 rw [mul_comm (inL _) (inL (PowerSeries.derivative ℚ q)),
   ←mul_assoc (-(v₀^2)),inv_mul_cancel_left₀ he]
theorem branch_solution_for (J₀ F:S) (hF:PeriodEquation.applyOperator F=0)
   (q G quot:S) (hq:PowerSeries.HasSubst q)
   (hd:dh (inL q)≠0) (hqn:inL q≠0) (hR:discriminant (inL q)≠0)
   (h3:3*inL q+1≠0) (hG:(inL G)^2=(inL q)^2*discriminant (inL q))
   (hi:inL quot=inL G/diff (inL q))
   (hp:I (inL q)*(dh (inL q))^2+halfSchwarzian dh (dh (inL q))=v₀^2*inL J₀) :
   regularNormal J₀ (-quot*PowerSeries.subst q F)=0:=by
 have hn:=normal_of_operator (ev q hq) (rebase dh (inL q)) (ev_chain q hq hd)
   F hF (inL q) (inL G) (ev_X q hq) hqn hR h3 hG
 have he:=normal_rebase dh (by norm_num) (inL q) (I (inL q)) (inL G*ev q hq F) hd
 rw [hn,mul_zero,mul_comm ((dh (inL q))^2) (I (inL q)),hp] at he
 have heq:inL G*ev q hq F/dh (inL q)=h^2*inL (-quot*PowerSeries.subst q F):=by
   simp only [ev_apply,
     dh_eq,map_mul,map_neg,hi,h]
   have hdn:diff (inL q)≠0:=by intro hl; apply hd; rw [dh_eq,hl,mul_zero]
   field_simp [v_ne,hdn]
 rw [heq,regularization] at he
 have hp₀:=(mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr v_ne)
 exact HahnSeries.ofPowerSeries_injective (Γ:=ℤ) (hp₀.trans (map_zero inL).symm)
end
end A329105.CurveConnection
end
/- CurveRelation -/
section
namespace A329105.CurveRelation
open LaurentDerivative CurveCoordinates CurveConnection PeriodOperator PeriodPullback
open PowerSeries
open scoped PowerSeries
noncomputable section
def rad (q:S):S:=(1-q)*(1+4*q)*(1-5*q)
def G (q:S):S:=q*CurveCusp.root (rad q) (1/2:ℚ)
end
end A329105.CurveRelation
end
/- HeckePeriod -/
section
namespace A328786.HeckePeriod
open A329105 LaurentDerivative CurveCoordinates CurveConnection PeriodOperator PeriodPullback
open PowerSeries
noncomputable section
abbrev dot:=PowerSeries.derivative ℚ
abbrev gauge:=CurveRelation.G
def rad (f:CurveCoordinates.S):CurveCoordinates.S:=CurveRelation.rad f
def J:CurveCoordinates.S :=
 (2700*X^8-2340*X^7+2613*X^6+1386*X^5+311*X^4+112*X^3+15*X^2+2*X+1)*
   (4*(rad X)^2*(3*X+1)^2)⁻¹
theorem J_const:4*constantCoeff J=1:=by
 simp [J,rad,CurveRelation.rad,constantCoeff_inv,map_ofNat]
private lemma gauge_sq (q:CurveCoordinates.S) (h0:constantCoeff q=0) :
   (inL (gauge q))^2=(inL q)^2*discriminant (inL q):=by
 have hr:constantCoeff (CurveRelation.rad q)=1:=by simp [CurveRelation.rad,h0]
 change (inL (q*CurveCusp.root (CurveRelation.rad q) (1/2:ℚ)))^2=_
 rw [map_mul,mul_pow,←map_pow inL (CurveCusp.root (CurveRelation.rad q) (1/2:ℚ)) 2,
   CurveCusp.root_sq _ hr _ (by norm_num)]
 simp only [CurveRelation.rad,discriminant,map_mul,map_sub,map_add,map_one,map_ofNat]
private lemma params (q:CurveCoordinates.S) (h0:constantCoeff q=0):discriminant (inL q)≠0 ∧ 3*inL q+1≠0:=by
 constructor
 · have hh:inL (rad q)=discriminant (inL q):=by simp [rad,CurveRelation.rad,discriminant,map_ofNat]
   rw [←hh]
   exact inL_ne_const _ (by simp [rad,CurveRelation.rad,h0])
 · have hh:inL (3*q+1)=3*inL q+1:=by simp [map_ofNat]
   rw [←hh]
   exact inL_ne_const _ (by simp [h0])
theorem pot_base:I (inL X)*(dh (inL X))^2+halfSchwarzian dh (dh (inL X))=v₀^2*inL J:=by
 have H:=params X (constantCoeff_X)
 have hd:dh (inL X)= -(v₀^2):=by rw [dh_eq,ins_X,diff_v,mul_one]
 have hD (q:CurveCoordinates.L):dh q= -(v₀^2)*diff q:=dh_eq q
 have dMul (x y:CurveCoordinates.L):diff (x*y)=x*diff y+y*diff x:=by simpa only [smul_eq_mul] using diff.leibniz x y
 have hs:halfSchwarzian dh (dh (inL X))=0:=by
   rw [hd]
   simp only [halfSchwarzian,hD,map_neg,pow_two,dMul,diff_v,mul_one,map_add]
   field_simp [v_ne]
   ring
 rw [hs,add_zero,hd,neg_sq,J,map_mul,inv_ins]
 · simp only [rad,CurveRelation.rad,discriminant,I,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,ins_X] at H ⊢
   have hh:=mul_ne_zero (mul_ne_zero (by norm_num:(4:CurveCoordinates.L)≠0) (pow_ne_zero 2 H.1)) (pow_ne_zero 2 H.2)
   field_simp [v_ne,H.1,H.2,hh]
 · simp [rad,CurveRelation.rad,map_ofNat]
private lemma subst_c (F q:CurveCoordinates.S) (hF:constantCoeff F=1) (hq:constantCoeff q=0) :
   constantCoeff (subst q F)=1:=by
 let r:HasSubst q:=HasSubst.of_constantCoeff_zero' hq
 have he:constantCoeff (subst q (F-1))=0 :=
   constantCoeff_subst_eq_zero hq _ (by rw [map_sub,map_one,hF,sub_self])
 rw [subst_sub r,map_sub,←coe_substAlgHom r,map_one,map_one] at he
 rw [←coe_substAlgHom r]
 exact sub_eq_zero.mp he
theorem derivative_power (n:ℕ) (u:CurveCoordinates.S):dot (X^(n+1)*u)=X^n*(C (n+1:ℚ)*u+X*dot u):=by
 rw [dot.leibniz,dot.leibniz_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,derivative_X,mul_one,pow_succ]
 rw [map_add,map_natCast,map_one,Nat.cast_succ]
 ring
set_option maxHeartbeats 1500000 in
theorem compare (F:CurveCoordinates.S) (hF:PeriodEquation.applyOperator F=0) (hF₀:constantCoeff F=1)
   (n:ℕ) (u:CurveCoordinates.S) (hu:constantCoeff u=1)
   (hp:let q:CurveCoordinates.S:=X^(n+1)*u
     I (inL q)*(dh (inL q))^2+halfSchwarzian dh (dh (inL q))=v₀^2*inL J) :
   let q:CurveCoordinates.S:=X^(n+1)*u
   gauge X*F*dot q=C (n+1:ℚ)*gauge q*subst q F:=by
 let q:CurveCoordinates.S:=X^(n+1)*u
 let w:CurveCoordinates.S:=C (n+1:ℚ)*u+X*dot u
 have hw:constantCoeff w=(n+1:ℚ):=by simp [w,hu]
 have hwn:constantCoeff w≠0:=by rw [hw]; positivity
 have hD:dot q=X^n*w:=derivative_power n u
 have h0:constantCoeff q=0:=by simp [q]
 have hs:HasSubst q:=HasSubst.of_constantCoeff_zero' h0
 have ht:HasSubst (X:CurveCoordinates.S):=HasSubst.of_constantCoeff_zero' constantCoeff_X
 have hdn:diff (inL q)≠0:=by
   rw [diff_ins,hD,map_mul,map_pow,ins_X]
   exact mul_ne_zero (pow_ne_zero _ v_ne) (inL_ne_const _ hwn)
 have hd:dh (inL q)≠0:=by rw [dh_eq]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ v_ne)) hdn
 have hqn:inL q≠0:=by intro H; exact hdn (by rw [H,map_zero])
 have hdx:dh (inL X)≠0:=by simp [v_ne]
 have hQ:inL (gauge X)=inL (gauge X)/diff (inL X):=by rw [ins_X,diff_v,div_one]
 obtain ⟨hRx,h₃x⟩:=params X constantCoeff_X
 obtain ⟨hRq,h₃q⟩:=params q h0
 let quot:CurveCoordinates.S:=X*(u*CurveCusp.root (rad q) (1/2:ℚ)*w⁻¹)
 have hquot:inL quot=inL (gauge q)/diff (inL q):=by
   change inL (X*(u*CurveCusp.root (rad q) (1/2:ℚ)*w⁻¹))=inL (q*CurveCusp.root (rad q) (1/2:ℚ))/diff (inL q)
   rw [diff_ins,hD]
   simp only [map_mul,map_pow,inv_ins _ hwn,ins_X]
   rw [show inL q=v₀^(n+1)*inL u by simp [q],pow_succ]
   change v₀*(inL u*inL (CurveCusp.root (rad q) (1/2:ℚ))*(inL w)⁻¹)=_
   field_simp [pow_ne_zero n v_ne,inL_ne_const _ hwn]
 let A:=-gauge X*subst X F
 let B:=-quot*subst q F
 have hA:CuspUniqueness.regularNormal J A=0 :=
   branch_solution_for J F hF X (gauge X) (gauge X) ht hdx (by simpa using v_ne) hRx h₃x
     (gauge_sq X constantCoeff_X) hQ pot_base
 have hB:CuspUniqueness.regularNormal J B=0 :=
   branch_solution_for J F hF q (gauge q) quot hs hd hqn hRq h₃q (gauge_sq q h0) hquot hp
 have hc:CuspUniqueness.regularNormal J (C (n+1:ℚ)*B)=0:=by
   have hl:∀ s:CurveCoordinates.S,PeriodEquation.euler (C (n+1:ℚ)*s)=C (n+1:ℚ)*PeriodEquation.euler s:=by
     intro s
     simp [PeriodEquation.euler,dot.leibniz,smul_eq_mul]
     ring
   have hL:CuspUniqueness.regularNormal J (C (n+1:ℚ)*B)=C (n+1:ℚ)*CuspUniqueness.regularNormal J B:=by
     simp only [CuspUniqueness.regularNormal,CuspUniqueness.regularNormal.euler,hl]
     ring
   rw [hL,hB,mul_zero]
 have ha₁:coeff 1 A= -1:=by
   rw [show A=X*(-CurveCusp.root (rad X) (1/2:ℚ)*subst X F) by
       change -(X*CurveCusp.root (rad X) (1/2:ℚ))*subst X F=_
       ring,
     coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
   simp [hF₀]
 have hb₁:coeff 1 (C (n+1:ℚ)*B)= -1:=by
   rw [show C (n+1:ℚ)*B=X*(-(C (n+1:ℚ)*u*CurveCusp.root (rad q) (1/2:ℚ)*w⁻¹)*subst q F) by unfold B quot; ring,
     coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
   simp [hw,hu,constantCoeff_inv,subst_c F q hF₀ h0,mul_inv_cancel₀ (show (n+1:ℚ)≠0 by positivity)]
 have hAB:=CuspUniqueness.unique J _ _ J_const hA hc (ha₁.trans hb₁.symm)
 have h:=congrArg inL hAB
 have hsub:subst (X:CurveCoordinates.S) F=F:=PowerSeries.X_subst F
 simp only [A,B,map_mul,map_neg,hsub,hquot] at h
 apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
 change inL (gauge X*F*dot q)=inL (C (n+1:ℚ)*gauge q*subst q F)
 simp only [map_mul]
 rw [←diff_ins]
 field_simp [hdn] at h
 exact neg_injective h
end
end A328786.HeckePeriod
end
/- ParamPacked -/
section
namespace A328786.ParamPacked
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation mass)
open AddMonoidAlgebra A329105.CartierResidue
open SparseLaurent (Exp)
variable (weight:Exp →+ ℤ)
def lowest:Form → ℤ
 | .atom e _ => weight e
 | .add x y => min (lowest x) (lowest y)
 | .mul x y => lowest x+lowest y
def pack {S:Type*} [Ring S] (t:S):Form → S
 | .atom _ n => n
 | .add x y =>
   let l:=min (lowest weight x) (lowest weight y)
   t^((lowest weight x-l).toNat)*pack t x+t^((lowest weight y-l).toNat)*pack t y
 | .mul x y => pack t x*pack t y
def pack2 (bits:ℕ):Form → ℤ
 | .atom _ n => n
 | .add x y =>
   let l:=min (lowest weight x) (lowest weight y)
   (pack2 bits x <<< (bits*(lowest weight x-l).toNat)) +
     (pack2 bits y <<< (bits*(lowest weight y-l).toNat))
 | .mul x y => pack2 bits x*pack2 bits y
def pack2WithLowest (bits:ℕ):Form → ℤ × ℤ
 | .atom e n => (weight e,n)
 | .add x y =>
   let (a,A):=pack2WithLowest bits x
   let (b,B):=pack2WithLowest bits y
   let l:=min a b
   (l,(A <<< (bits*(a-l).toNat))+(B <<< (bits*(b-l).toNat)))
 | .mul x y =>
   let (a,A):=pack2WithLowest bits x
   let (b,B):=pack2WithLowest bits y
   (a+b,A*B)
theorem pack2WithLowest_correct (bits:ℕ) (f:Form):pack2WithLowest weight bits f=(lowest weight f,pack2 weight bits f):=by
 induction f with
 | atom e n => rfl
 | add x y hx hy => simp only [pack2WithLowest,hx,hy,lowest,pack2]
 | mul x y hx hy => simp only [pack2WithLowest,hx,hy,lowest,pack2]
lemma pack2_eq (bits:ℕ) (x:Form):pack2 weight bits x=pack weight ((2:ℤ)^bits) x:=by
 induction x with
 | atom e n => rfl
 | add x y hx hy =>
   simp only [pack2,pack,Int.shiftLeft_eq',Int.natCast_pow,hx,hy,pow_mul]
   ring
 | mul x y hx hy => simp only [pack2,pack,hx,hy]
noncomputable def majorant (t:Polynomial ℕ):Form → Polynomial ℕ
 | .atom _ n => Polynomial.C n.natAbs
 | .add x y =>
   let l:=min (lowest weight x) (lowest weight y)
   t^((lowest weight x-l).toNat)*majorant t x+t^((lowest weight y-l).toNat)*majorant t y
 | .mul x y => majorant t x*majorant t y
lemma eval_pack (B:ℤ) (x:Form):(pack weight (Polynomial.X:Polynomial ℤ) x).eval B=pack weight B x:=by
 induction x <;> simp [pack, *]
lemma eval_majorant (x:Form):(majorant weight Polynomial.X x).eval 1=mass x:=by
 induction x <;> simp [majorant,mass, *]
private def Dominated (p:Polynomial ℤ) (q:Polynomial ℕ) :=
 ∀ n,(p.coeff n).natAbs ≤ q.coeff n
private lemma Dominated.add {p p':Polynomial ℤ} {q q':Polynomial ℕ}
   (h:Dominated p q) (h':Dominated p' q'):Dominated (p+p') (q+q'):=by
 intro n
 rw [Polynomial.coeff_add,Polynomial.coeff_add]
 exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h n) (h' n))
private lemma abs_sum_le {ι:Type*} (s:Finset ι) (f:ι → ℤ) :
   (∑ i ∈ s,f i).natAbs ≤ ∑ i ∈ s,(f i).natAbs:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)
private lemma Dominated.mul {p p':Polynomial ℤ} {q q':Polynomial ℕ}
   (h:Dominated p q) (h':Dominated p' q'):Dominated (p*p') (q*q'):=by
 intro n
 rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
 apply (abs_sum_le _ _).trans
 apply Finset.sum_le_sum
 intro i _
 rw [Int.natAbs_mul]
 exact Nat.mul_le_mul (h i.1) (h' i.2)
private lemma Dominated.shift {p:Polynomial ℤ} {q:Polynomial ℕ} (h:Dominated p q) (a:ℕ) :
   Dominated (Polynomial.X^a*p) (Polynomial.X^a*q):=by
 intro n
 rw [Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_pow_mul']
 split_ifs with h₀
 · exact h _
 · simp
private lemma pack_dominated (x:Form):Dominated (pack weight Polynomial.X x) (majorant weight Polynomial.X x):=by
 induction x with
 | atom e c =>
   intro n
   simp only [pack,majorant,← Polynomial.C_eq_intCast c,Polynomial.coeff_C]
   split_ifs <;> simp
 | add x y hx hy => exact (hx.shift _).add (hy.shift _)
 | mul x y hx hy => exact hx.mul hy
lemma pack_coeff_le (x:Form) (n:ℕ):((pack weight (Polynomial.X:Polynomial ℤ) x).coeff n).natAbs ≤ mass x:=by
 apply (pack_dominated weight x n).trans
 rw [← eval_majorant weight x]
 by_cases hn:n ≤ (majorant weight Polynomial.X x).natDegree
 · simp only [Polynomial.eval_eq_sum_range,one_pow,mul_one]
   exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hn)
 · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   exact Nat.zero_le _
private lemma polynomial_zero_of_eval (B:ℤ) (hB:B≠0) (p:Polynomial ℤ)
   (h:p.eval B=0) (hb:∀ n,(p.coeff n).natAbs < B.natAbs):p=0:=by
 ext n
 rw [Polynomial.coeff_zero]
 induction n generalizing p with
 | zero =>
   have he:=congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd:B ∣ p.coeff 0:=⟨-p.divX.eval B,by linear_combination he⟩
   by_contra hn
   exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
 | succ n ih =>
   have he:=congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd:B ∣ p.coeff 0:=⟨-p.divX.eval B,by linear_combination he⟩
   have h₀:p.coeff 0=0:=by
     by_contra hn
     exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
   rw [h₀,add_zero] at he
   rw [← Polynomial.coeff_divX]
   exact ih p.divX ((mul_eq_zero.mp he).resolve_left hB) (by intro j; rw [Polynomial.coeff_divX]; exact hb _)
lemma pack_correct (x:Form) :
   LaurentPolynomial.T (lowest weight x)*Polynomial.toLaurent (pack weight Polynomial.X x) =
     mapDomainRingHom ℤ weight (denotation x):=by
 induction x with
 | atom e c =>
   simp only [lowest,pack,denotation,← Polynomial.C_eq_intCast c,Polynomial.toLaurent_C]
   change (single (weight e) 1:Laurent ℤ)*single 0 c=mapDomain weight (single e c:Laurent Exp)
   simp [mapDomain_single]
 | add x y hx hy =>
   let m:=min (lowest weight x) (lowest weight y)
   have hm₁:m+(((lowest weight x-m).toNat:ℕ):ℤ)=lowest weight x:=by dsimp [m]; omega
   have hm₂:m+(((lowest weight y-m).toNat:ℕ):ℤ)=lowest weight y:=by dsimp [m]; omega
   simp only [lowest,pack,denotation,map_add,map_mul,Polynomial.toLaurent_X_pow,mul_add]
   change LaurentPolynomial.T m*(LaurentPolynomial.T ((lowest weight x-m).toNat:ℕ)*_) +
     LaurentPolynomial.T m*(LaurentPolynomial.T ((lowest weight y-m).toNat:ℕ)*_)=_
   rw [← mul_assoc,← LaurentPolynomial.T_add,hm₁,hx,← mul_assoc,← LaurentPolynomial.T_add,hm₂,hy]
 | mul x y hx hy =>
   simp only [lowest,pack,denotation,map_mul,LaurentPolynomial.T_add,← hx,← hy]
   ring
theorem zero_of_pack_zero (B:ℤ) (hB:B≠0) (x:Form) (box:Set Exp)
   (hi:Set.InjOn weight box) (hx:↑(denotation x).coeff.support ⊆ box)
   (hm:mass x < B.natAbs) (h:pack weight B x=0):denotation x=0:=by
 have hp:pack weight Polynomial.X x=0:=polynomial_zero_of_eval B hB _ (by rwa [eval_pack])
   (fun n => (pack_coeff_le weight x n).trans_lt hm)
 have he:=pack_correct weight x
 rw [hp,map_zero,mul_zero] at he
 have hz:(Finsupp.mapDomain weight (denotation x).coeff)=Finsupp.mapDomain weight (0:(Exp →₀ ℤ)):=by
   have h:=congrArg (fun P:Laurent ℤ => P.coeff) he.symm
   change Finsupp.mapDomain weight (denotation x).coeff=0 at h
   rwa [Finsupp.mapDomain_zero]
 exact AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn box hi hx (by simp) hz)
end A328786.ParamPacked
end
/- Schwarz7Certificate -/
section
namespace A329107.SchwarzCertificate
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation mass sum mul add sub scale pow constant logDiff boundCoord zExp)
open A328786.ParamPacked
open CartierResidue AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
abbrev X:Form:=.atom (1,0,0,0) 1
abbrev Y:Form:=.atom (0,1,0,0) 1
def phi:Form:=sum (HeckeData.terms.map fun (i,j,c) => .atom (i,j,0,0) c)
def dx (f:Form):=mul (.atom (-1,0,0,0) 1) (logDiff SparseLaurent.xExp f)
def dy (f:Form):=mul (.atom (0,-1,0,0) 1) (logDiff SparseLaurent.yExp f)
def a:=dy phi
def b:=scale (-1) (dx phi)
def d (f:Form):=add (mul a (dx f)) (mul b (dy f))
def normalNum (z:Form):Form :=
 [1,2,15,112,311,1386,2613,-2340,2700].foldl (fun u c => add (mul u z) (constant c)) (constant 0)
def normalDen (z:Form):Form :=
 pow (mul (mul (mul (mul z (sub z (constant 1))) (add z (constant 3))) (add z (constant 4))) (sub z (constant 5))) 2
def cleared:Form :=
 let A:=pow a 2
 let B:=pow b 2
 let C:=sub (mul (mul (normalNum X) A) (normalDen Y)) (mul (mul (normalNum Y) B) (normalDen X))
 let S:=mul (sub (scale 2 (mul (d (d a)) a)) (scale 3 (pow (d a) 2))) B
 let T:=mul (sub (scale 2 (mul (d (d b)) b)) (scale 3 (pow (d b) 2))) A
 add (mul C (mul A B)) (mul (sub S T) (mul (normalDen X) (normalDen Y)))
def encode:Exp →+ ℤ where
 toFun e:=e.1+257*e.2.1
 map_zero':=rfl
 map_add' e f:=by
   rcases e with ⟨a,b,c,d⟩
   rcases f with ⟨u,v,w,s⟩
   change (a+u)+257*(b+v)=(a+257*b)+(u+257*v)
   ring
abbrev bits:ℕ:=384
abbrev B:ℤ:=2^bits
def certWord:ℤ:=(pack2WithLowest encode bits cleared).2 / (pack2WithLowest encode bits phi).2
def digitAt (e:ℤ):Exp:=(((e+128)%257)-128,(e+128)/257,0,0)
def takeDigits:ℕ → ℤ → ℤ → Form
 | 0,v,e => Form.atom (digitAt e) v
 | n+1,v,e =>
   if v=0 then Form.atom (digitAt e) 0 else
     let len:ℕ:=2^n
     let places:=bits*len
     let radix:=(1:ℤ) <<< places
     let lo:=v % radix
     let lo':=if lo < radix/2 then lo else lo-radix
     let hi:=(v / radix)+(if lo=lo' then 0 else 1)
     add (takeDigits n lo' e) (takeDigits n hi (e+len))
def quotient:Form:=takeDigits 15 certWord (lowest encode cleared-lowest encode phi)
def residual:Form:=sub cleared (mul phi quotient)
def box2:Set Exp:={e | e.1.natAbs≤ 128 ∧ e.2.2.1=0 ∧ e.2.2.2=0}
private lemma encode_inj:Set.InjOn encode box2:=by
 rintro ⟨i,j,k,l⟩ hi ⟨a,b,c,d⟩ hj hj'
 change i+257*j=a+257*b at hj'
 have he:=hj'
 change i.natAbs≤ 128 ∧ k=0 ∧ l=0 at hi
 change a.natAbs≤ 128 ∧ c=0 ∧ d=0 at hj
 have h:i=a:=by
   have H:i-a=257*(b-j):=by linarith
   omega
 have h':j=b:=by omega
 rw [h,h',hi.2.1,hi.2.2,hj.2.1,hj.2.2]
private def lastWeight:Exp →+ ℤ where
 toFun e:=e.2.2.2
 map_zero':=rfl
 map_add' _ _:=rfl
private def nzBound (w:Exp →+ ℤ):Form → ℕ
 | .atom e n => if n=0 then 0 else (w e).natAbs
 | .add a b => max (nzBound w a) (nzBound w b)
 | .mul a b => nzBound w a+nzBound w b
private lemma bound_coord (w:Exp →+ ℤ) (f:Form) (e:Exp)
   (he:e ∈ (denotation f).coeff.support):(w e).natAbs≤ nzBound w f:=by
 classical
 induction f generalizing e with
 | atom a n =>
   have he':e=a:=Finset.mem_singleton.mp (Finsupp.support_single_subset he)
   subst e
   have hn:n≠0:=by
     intro hn
     subst n
     simp [denotation] at he
   simp [nzBound,hn]
 | add a b ha hb =>
   change e ∈ ((denotation a).coeff+(denotation b).coeff).support at he
   change _≤ max (nzBound w a) (nzBound w b)
   rcases Finset.mem_union.mp (Finsupp.support_add he) with h|h
   · exact (ha _ h).trans (le_max_left ..)
   · exact (hb _ h).trans (le_max_right ..)
 | mul a b ha hb =>
   obtain ⟨s,hs,t,ht,rfl⟩:=Finset.mem_add.mp (support_coeff_mul_subset (denotation a) (denotation b) he)
   change _≤ nzBound w a+nzBound w b
   rw [map_add]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (ha _ hs) (hb _ ht))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bounds:nzBound SparseLaurent.xExp residual≤ 128 ∧
   nzBound zExp residual=0 ∧ nzBound lastWeight residual=0:=by decide +kernel
private theorem boxed:↑(denotation residual).coeff.support ⊆ box2:=by
 intro e he
 have h₁:=(bound_coord SparseLaurent.xExp residual e he).trans bounds.1
 have h₂:=bound_coord zExp residual e he
 have h₃:=bound_coord lastWeight residual e he
 rw [bounds.2.1] at h₂
 rw [bounds.2.2] at h₃
 exact ⟨h₁,Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h₂),Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h₃)⟩
private lemma digitAt_weight (e:ℤ):encode (digitAt e)=e:=by
 change (e+128)%257-128+257*((e+128)/257)=e
 have h:=Int.emod_add_mul_ediv (e+128) 257
 linarith
private lemma digits_lowest (n:ℕ) (v e:ℤ):lowest encode (takeDigits n v e)=e:=by
 induction n generalizing v e with
 | zero => exact digitAt_weight e
 | succ n ih =>
   by_cases h:v=0
   · simp [takeDigits,h,lowest,digitAt_weight]
   · simp only [takeDigits,h,if_false,lowest,ih]
     have hn:0 ≤ ((2^n:ℕ):ℤ):=Int.natCast_nonneg _
     omega
private lemma pack_digits (n:ℕ) (v e:ℤ):pack encode B (takeDigits n v e)=v:=by
 induction n generalizing v e with
 | zero => rfl
 | succ n ih =>
   by_cases hz:v=0
   · simp [takeDigits,hz,pack]
   · let len:ℕ:=2^n
     let radix:=(1:ℤ) <<< (bits*len)
     let lo:=v % radix
     let lo':=if lo < radix/2 then lo else lo-radix
     let hi:=(v / radix)+(if lo=lo' then 0 else 1)
     have he:pack encode B (takeDigits (n+1) v e)=lo'+radix*hi:=by
       simp only [takeDigits,hz,if_false,pack,digits_lowest]
       have hn:0 ≤ ((2^n:ℕ):ℤ):=Int.natCast_nonneg _
       rw [show min e (e+((2^n:ℕ):ℤ))=e by omega]
       rw [show (e+((2^n:ℕ):ℤ)-e).toNat=(2^n:ℕ) by rw [add_sub_cancel_left,Int.toNat_natCast]]
       simp only [sub_self,Int.toNat_zero,pow_zero,one_mul,ih]
       have hr:B^len=radix:=by simp [radix,Int.shiftLeft_eq',pow_mul]
       rw [hr]
     rw [he]
     have h:=Int.emod_add_mul_ediv v radix
     change lo+radix*(v/radix)=v at h
     by_cases hl:lo < radix/2
     · have hk:lo'=lo:=if_pos hl
       simpa [hi,hk] using h
     · have hk:lo'=lo-radix:=if_neg hl
       have hr:radix≠0:=by simp [radix,Int.shiftLeft_eq']
       have he:lo≠lo-radix:=by omega
       simp only [hi,hk,if_neg he,mul_add,mul_one]
       linarith
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hMass:mass residual < B.natAbs:=by decide +kernel
private def numerical:Bool :=
 ((pack2WithLowest encode bits cleared).2 % (pack2WithLowest encode bits phi).2 == 0) &&
 (lowest encode phi+(lowest encode cleared-lowest encode phi) == lowest encode cleared)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hNumeric:numerical=true:=by rfl
private lemma pack_sub (x y:Form) (h:lowest encode x=lowest encode y) :
   pack encode B (sub x y)=pack encode B x-pack encode B y:=by
 simp only [sub,scale,constant,pack,lowest,map_zero,zero_add,←h,min_self,sub_self,Int.toNat_zero,
   pow_zero,one_mul,Int.cast_id,neg_one_mul,sub_eq_add_neg]
private lemma packed:pack encode B residual=0:=by
 have H:=hNumeric
 simp only [numerical,Bool.and_eq_true,beq_iff_eq,pack2WithLowest_correct,pack2_eq] at H
 have hL:lowest encode (mul phi quotient)=lowest encode cleared:=by
   change lowest encode phi+lowest encode (takeDigits 15 certWord (lowest encode cleared-lowest encode phi))=_
   rw [digits_lowest]
   exact H.2
 rw [residual,pack_sub _ _ hL.symm]
 change pack encode B cleared - pack encode B phi*pack encode B quotient=0
 rw [quotient,pack_digits]
 change pack encode B cleared - pack encode B phi*certWord=0
 have hw:certWord=pack encode B cleared / pack encode B phi:=by
   simp only [certWord,pack2WithLowest_correct,pack2_eq]
 rw [hw]
 have he:=Int.emod_add_mul_ediv (pack encode B cleared) (pack encode B phi)
 change pack encode B cleared % pack encode B phi+pack encode B phi *(pack encode B cleared/pack encode B phi)=_ at he
 rw [H.1,zero_add] at he
 exact sub_eq_zero.mpr he.symm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_quotient:denotation cleared=denotation phi*denotation quotient:=by
 have hR:denotation residual=0:=A328786.ParamPacked.zero_of_pack_zero encode B (pow_ne_zero bits (by decide:(2:ℤ)≠0))
   residual box2 encode_inj boxed hMass packed
 have hneg:(single (0:Exp) (-1):Laurent Exp)= -1:=by
   change (AddMonoidAlgebra.singleZeroRingHom:ℤ →+* Laurent Exp) (-1)=_
   rw [map_neg,map_one]
 change denotation cleared+single (0:Exp) (-1)*(denotation phi*denotation quotient)=0 at hR
 rw [hneg,neg_one_mul,←sub_eq_add_neg,sub_eq_zero] at hR
 exact hR
end
end A329107.SchwarzCertificate
end
/- Schwarz7Evaluation -/
section
namespace A329107.SchwarzEvaluation
open A329105 CartierResidue AddMonoidAlgebra SchwarzCertificate PeriodPullback
open PackedLaurent (Form)
open PackedLaurent.Form (denotation sum mul add sub scale pow constant logDiff)
open SparseLaurent (Exp)
noncomputable section
variable {K:Type*} [Field K]
variable (x y:K) (hx:x≠0) (hy:y≠0)
private def mono:Multiplicative Exp →* K where
 toFun e:=x^((Multiplicative.toAdd e).1)*y^((Multiplicative.toAdd e).2.1)
 map_one':=by change x^(0:ℤ)*y^(0:ℤ)=1; simp
 map_mul' e f:=by
   change x^((e.toAdd).1+(f.toAdd).1)*y^((e.toAdd).2.1+(f.toAdd).2.1)=_
   rw [zpow_add₀ hx,zpow_add₀ hy]
   change _=(x^(e.toAdd.1)*y^(e.toAdd.2.1))*(x^(f.toAdd.1)*y^(f.toAdd.2.1))
   ring
def evRing:Laurent Exp →+* K :=
 liftNCRingHom (Int.castRingHom K) (mono x y hx hy) (fun _ _ => Commute.all ..)
def ev (f:Form):K:=evRing x y hx hy (denotation f)
@[simp] lemma ev_atom (e:Exp) (c:ℤ):(ev x y hx hy) (.atom e c)=(c:K)*x^e.1*y^e.2.1:=by
 change (evRing x y hx hy) (single e c)=_
 rw [evRing,liftNCRingHom_single]
 change (c:K)*(x^e.1*y^e.2.1)=_
 ring
@[simp] lemma ev_X:(ev x y hx hy) SchwarzCertificate.X=x:=by simp
@[simp] lemma ev_Y:(ev x y hx hy) SchwarzCertificate.Y=y:=by simp
@[simp] lemma ev_constant (c:ℤ):(ev x y hx hy) (constant c)=(c:K):=by simp [constant]
@[simp] lemma ev_add (a b:Form):(ev x y hx hy) (add a b)=(ev x y hx hy) a+(ev x y hx hy) b:=map_add (evRing x y hx hy) ..
@[simp] lemma ev_mul (a b:Form):(ev x y hx hy) (mul a b)=(ev x y hx hy) a*(ev x y hx hy) b:=map_mul (evRing x y hx hy) ..
@[simp] lemma ev_scale (c:ℤ) (f:Form):(ev x y hx hy) (scale c f)=(c:K)*(ev x y hx hy) f:=by simp [scale]
@[simp] lemma ev_sub (a b:Form):(ev x y hx hy) (sub a b)=(ev x y hx hy) a-(ev x y hx hy) b:=by simp [sub,sub_eq_add_neg]
@[simp] lemma ev_pow (f:Form) (n:ℕ):(ev x y hx hy) (pow f n)=((ev x y hx hy) f)^n:=by
 induction n with
 | zero => simp [pow]
 | succ n ih => simp only [pow,ev_mul,ih,pow_succ']
@[simp] lemma ev_sum (l:List Form):(ev x y hx hy) (sum l)=(l.map (ev x y hx hy)).sum:=by
 induction l with
 | nil => simp [sum]
 | cons a l ih => change (ev x y hx hy) (add a (sum l))=_; rw [ev_add,ih,List.map_cons,List.sum_cons]
variable [Algebra ℤ K]
private lemma dMul (D:Derivation ℤ K K) (r s:K):D (r*s)=r*D s+s*D r:=by
 simpa only [smul_eq_mul] using D.leibniz r s
private lemma D_zpow (D:Derivation ℤ K K) (t:K) (m:ℤ):D (t^m)=(m:K)*t^(m-1)*D t:=by
 rw [D.leibniz_zpow,smul_eq_mul,zsmul_eq_mul,mul_assoc]
theorem ev_chain (D:Derivation ℤ K K) (f:Form) :
   D ((ev x y hx hy) f)=D x*(ev x y hx hy) (dx f)+D y*(ev x y hx hy) (dy f):=by
 induction f with
 | atom e c =>
   rcases e with ⟨i,j,k,l⟩
   have ex:x^(i-1)=x^(-1:ℤ)*x^i:=by rw [←zpow_add₀ hx]; congr 1; omega
   have ey:y^(j-1)=y^(-1:ℤ)*y^j:=by rw [←zpow_add₀ hy]; congr 1; omega
   simp only [dx,dy,logDiff,ev_mul,ev_atom,SparseLaurent.xExp,SparseLaurent.yExp,
     AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_mul,Int.cast_one,zpow_zero,mul_one,one_mul,
     dMul,D.map_intCast,D_zpow,ex,ey,mul_zero,add_zero]
   ring
 | add a b ha hb => simp only [dx,dy,logDiff,ev_mul,ev_add,map_add] at ha hb ⊢; rw [ha,hb]; ring
 | mul a b ha hb => simp only [dx,dy,logDiff,ev_mul,ev_add,dMul] at ha hb ⊢; rw [ha,hb]; ring
theorem ev_tangent (D:Derivation ℤ K K) (hX:D x=(ev x y hx hy) a) (hY:D y=(ev x y hx hy) b) (f:Form) :
   (ev x y hx hy) (d f)=D ((ev x y hx hy) f):=by rw [ev_chain _ _ _ _ D f,hX,hY]; simp [d]
private lemma normal_den_eval (z:Form):(ev x y hx hy) (normalDen z)=
   ((ev x y hx hy) z*((ev x y hx hy) z-1)*((ev x y hx hy) z+3)*((ev x y hx hy) z+4)*((ev x y hx hy) z-5))^2:=by simp [normalDen]
private lemma normal_num_eval (z:Form):(ev x y hx hy) (normalNum z)=
   ((ev x y hx hy) z)^8+2*((ev x y hx hy) z)^7+15*((ev x y hx hy) z)^6+112*((ev x y hx hy) z)^5+311*((ev x y hx hy) z)^4+1386*((ev x y hx hy) z)^3+2613*((ev x y hx hy) z)^2-2340*((ev x y hx hy) z)+2700:=by
 simp only [normalNum,List.foldl_cons,List.foldl_nil,ev_add,ev_mul,ev_constant,Int.cast_ofNat,Int.cast_neg,Int.cast_zero]
 ring
def pot (D:Derivation ℤ K K) (t:K):K :=
 PeriodOperator.I (1/t)*(D (1/t))^2+halfSchwarzian D (D (1/t))
variable [CharZero K]
private lemma reciprocal (D:Derivation ℤ K K) (f:K) (hf:f≠0) (hg:D f≠0) :
   halfSchwarzian D (D (1/f))=halfSchwarzian D (D f):=by
 have h2:(2:K)≠0:=by norm_num
 have dDiv (a b:K):D (a/b)=(b*D a-a*D b)/b^2:=by
   rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,inv_pow,mul_comm]
 have dp (a:K) (n:ℕ):D (a^n)=(n:K)*a^(n-1)*D a:=by
   rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
 have h1:D (1/f)= -D f/f^2:=by rw [dDiv,D.map_one_eq_zero,mul_zero,one_mul,zero_sub]
 rw [h1]
 have h2d:D (2:K)=0:=D.map_natCast 2
 simp only [halfSchwarzian,dDiv,dp,dMul,map_neg,map_sub,Nat.cast_ofNat,Nat.reduceSub,pow_one,h2d,mul_zero]
 field_simp [hf,hg,h2]
 ring
private lemma pot_eval (D:Derivation ℤ K K) (z:Form) (hz:(ev x y hx hy) z≠0) (hd:D ((ev x y hx hy) z)≠0)
   (hden:(ev x y hx hy) (normalDen z)≠0):pot D ((ev x y hx hy) z)=
   (ev x y hx hy) (normalNum z)*(D ((ev x y hx hy) z))^2/(4*(ev x y hx hy) (normalDen z))+halfSchwarzian D (D ((ev x y hx hy) z)):=by
 rw [pot,reciprocal D _ hz hd,add_left_inj,normal_num_eval,normal_den_eval] at *
 generalize he:(ev x y hx hy) z=t at *
 have h1:t-1≠0:=by intro h0; simp [h0] at hden
 have h3:t+3≠0:=by intro h0; simp [h0] at hden
 have h4:t+4≠0:=by intro h0; simp [h0] at hden
 have h5:t-5≠0:=by intro h0; simp [h0] at hden
 have d:D (1/t)= -D t/t^2:=by
   rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,D.map_one_eq_zero,mul_zero,one_mul,zero_sub,inv_pow,div_eq_mul_inv,mul_comm]
 change PeriodOperator.I (1/t)*(D (1/t))^2=_
 rw [d]
 unfold PeriodOperator.I PeriodOperator.discriminant
 have g1:1-1/t=(t-1)/t:=by field_simp
 have g3:3*(1/t)+1=(t+3)/t:=by field_simp; ring
 have g4:1+4*(1/t)=(t+4)/t:=by field_simp
 have g5:1-5*(1/t)=(t-5)/t:=by field_simp
 rw [g1,g3,g4,g5]
 field_simp [hz,h1,h3,h4,h5]
 ring
theorem tangent_potential (D:Derivation ℤ K K) (hphi:(ev x y hx hy) phi=0)
   (hX:D x=(ev x y hx hy) a) (hY:D y=(ev x y hx hy) b) (ha:(ev x y hx hy) a≠0) (hb:(ev x y hx hy) b≠0)
   (hnx:(ev x y hx hy) (normalDen SchwarzCertificate.X)≠0) (hny:(ev x y hx hy) (normalDen SchwarzCertificate.Y)≠0) :
   pot D x=pot D y:=by
 have Q:=congrArg (evRing x y hx hy) exact_quotient
 change (ev x y hx hy) cleared=(evRing x y hx hy) (denotation phi*denotation quotient) at Q
 rw [map_mul,show (evRing x y hx hy) (denotation phi)=0 from hphi,zero_mul] at Q
 have Ha:D ((ev x y hx hy) a)=(ev x y hx hy) (d a):=(ev_tangent _ _ _ _ D hX hY a).symm
 have Hb:D ((ev x y hx hy) b)=(ev x y hx hy) (d b):=(ev_tangent _ _ _ _ D hX hY b).symm
 have Haa:D (D ((ev x y hx hy) a))=(ev x y hx hy) (d (d a)):=by rw [Ha,←ev_tangent _ _ _ _ D hX hY]
 have Hbb:D (D ((ev x y hx hy) b))=(ev x y hx hy) (d (d b)):=by rw [Hb,←ev_tangent _ _ _ _ D hX hY]
 simp only [cleared,ev_add,ev_sub,ev_mul,ev_pow,ev_scale,Int.cast_ofNat] at Q
 have hp:=pot_eval x y hx hy D SchwarzCertificate.X (by simpa using hx) (by simpa [hX] using ha) hnx
 have hp':=pot_eval x y hx hy D SchwarzCertificate.Y (by simpa using hy) (by simpa [hY] using hb) hny
 rw [ev_X,hX,halfSchwarzian,Haa,Ha] at hp
 rw [ev_Y,hY,halfSchwarzian,Hbb,Hb] at hp'
 rw [hp,hp']
 field_simp [ha,hb,hnx,hny]
 linear_combination 4*Q
private lemma schwarzian_scale (D:Derivation ℤ K K) (c u:K) (hc:c≠0) (hu:u≠0) :
   halfSchwarzian (c • D) (c*u)=c^2*halfSchwarzian D u+c*D (D c)/2-(D c)^2/4:=by
 have h2:(2:K)≠0:=by norm_num
 have h4:(4:K)≠0:=by norm_num
 simp only [halfSchwarzian,Derivation.smul_apply,smul_eq_mul,dMul,map_add]
 field_simp [hc,hu,h2,h4]
 ring
private lemma pot_scale (D:Derivation ℤ K K) (c t:K) (hc:c≠0) (ht:D (1/t)≠0) :
   pot (c • D) t=c^2*pot D t+c*D (D c)/2-(D c)^2/4:=by
 unfold pot
 have h:(c • D) (1/t)=c*D (1/t):=rfl
 rw [h,schwarzian_scale D c (D (1/t)) hc ht]
 ring
theorem base_potential (D:Derivation ℤ K K) (hphi:(ev x y hx hy) phi=0)
   (hX:D x=1) (ha:(ev x y hx hy) a≠0) (hdY:D y≠0)
   (hnx:(ev x y hx hy) (normalDen SchwarzCertificate.X)≠0) (hny:(ev x y hx hy) (normalDen SchwarzCertificate.Y)≠0) :
   pot D x=pot D y:=by
 let c:=(ev x y hx hy) a
 let E:Derivation ℤ K K:=c • D
 have dh:=ev_chain x y hx hy D phi
 rw [hphi,map_zero,hX,one_mul] at dh
 have hb:(ev x y hx hy) b=c*D y:=by
   change (ev x y hx hy) (scale (-1) (dx phi))=_
   rw [ev_scale,Int.cast_neg,Int.cast_one]
   change -1*(ev x y hx hy) (dx phi)=(ev x y hx hy) (dy phi)*D y
   change 0=(ev x y hx hy) (dx phi)+D y*(ev x y hx hy) (dy phi) at dh
   linear_combination dh
 have hEX:E x=(ev x y hx hy) a:=by rw [show E x=c*D x from rfl,hX,mul_one]
 have hEY:E y=(ev x y hx hy) b:=hb.symm
 have ht:=tangent_potential x y hx hy E hphi hEX hEY ha (hb.symm ▸ mul_ne_zero ha hdY) hnx hny
 have dInv (t:K) (ht:t≠0) (hd:D t≠0):D (1/t)≠0:=by
   rw [one_div,D.leibniz_inv,smul_eq_mul]
   exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ht))) hd
 have hxD:=dInv x hx (hX ▸ one_ne_zero)
 have hyD:=dInv y hy hdY
 have ht':pot (c • D) x=pot (c • D) y:=ht
 rw [pot_scale D c x ha hxD,pot_scale D c y ha hyD,sub_left_inj,add_left_inj] at ht'
 exact mul_left_cancel₀ (pow_ne_zero 2 ha) ht'
end
end A329107.SchwarzEvaluation
end
/- Hecke7Identity -/
section
namespace A329107.HeckeIdentity
open A329105 LaurentDerivative CurveCoordinates CurveConnection
open SchwarzCertificate SchwarzEvaluation
open PackedLaurent (Form)
open PackedLaurent.Form (sum logDiff)
open A329107.HeckeCusp A329107.HeckeData
noncomputable section
abbrev Zpos (z:CurveCoordinates.S):=(CurveCoordinates.h)^7*inL z
set_option maxRecDepth 10000 in
private lemma Zpos_ne (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1):Zpos z≠0 :=
 mul_ne_zero (pow_ne_zero _ h_ne) (inL_ne_const _ (by rw [hz]; norm_num))
private def atom (e:ℕ×ℕ×ℤ):Form:=.atom (e.1,e.2.1,0,0) e.2.2
set_option maxRecDepth 10000 in
private lemma term_eq (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1) (e:ℕ×ℕ×ℤ)
   (he:e ∈ terms) :
   v₀^56*ev h (Zpos z) h_ne (Zpos_ne _ hz) (atom e)=inL ((qterm (R:=ℚ) e).eval z):=by
 rcases e with ⟨i,j,a⟩
 have hd:=(of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ he)).2.2.1
 change i+7*j≤ 56 at hd
 have hsum:(56-i-7*j)+i+7*j=56:=by omega
 rw [atom,ev_atom]
 simp only [qterm,Polynomial.eval_monomial,map_mul,map_pow,ins_X,zpow_natCast,
   Zpos,h,inv_pow,mul_pow,←pow_mul]
 have hcoe:inL (PowerSeries.C (a:ℚ))=(a:CurveCoordinates.L):=by
   exact (congrArg inL (map_intCast (PowerSeries.C:ℚ →+* CurveCoordinates.S) a)).trans (map_intCast inL a)
 have hpow:v₀^56=v₀^(56-i-7*j)*v₀^i*v₀^(7*j):=by rw [←pow_add,←pow_add,hsum]
 rw [hcoe,hpow]
 field_simp [v_ne]
set_option maxRecDepth 10000 in
private lemma scale_sum {α R S} [CommRing R] [CommRing S] (l:List α) (f:α → R) (g:α → S)
   (M:R →+* S) (c:S) (hf:∀ a∈l,c*g a=M (f a)) :
   c*(l.map g).sum=M ((l.map f).sum):=by
 induction l with
 | nil => simp
 | cons a l ih =>
   simp only [List.map_cons,List.sum_cons,mul_add,map_add]
   rw [hf a (by simp),ih (fun a ha => hf a (by simp [ha]))]
set_option maxRecDepth 10000 in
private lemma phi_vanish (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1) (hZ:(highEq (R:=ℚ)).IsRoot z) :
   ev h (Zpos z) h_ne (Zpos_ne _ hz) phi=0:=by
 let E:=ev h (Zpos z) h_ne (Zpos_ne _ hz)
 have hh:=scale_sum terms (fun e => ((qterm (R:=ℚ) e).eval z)) (fun e => E (atom e))
   inL (v₀^56) (fun e he => term_eq z hz e he)
 have H (l:List (ℕ×ℕ×ℤ)):((l.map fun e => (qterm (R:=ℚ) e).eval z).sum)=
     ((l.map (qterm (R:=ℚ))).sum).eval z:=by
   induction l with
   | nil => simp
   | cons a l ih => simp only [List.map_cons,List.sum_cons,Polynomial.eval_add,ih]
 rw [H,←high_eq_sum,hZ,map_zero] at hh
 have hp:E phi= (terms.map fun e => E (atom e)).sum:=by
   simp only [E,phi,ev_sum,List.map_map]
   rfl
 rw [←hp] at hh
 exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ v_ne)
set_option maxRecDepth 10000 in
private lemma dy_add (f g:Form) (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1) :
   ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy (PackedLaurent.Form.add f g))=
     ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy f)+ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy g):=by
 simp [dy,logDiff,mul_add]
set_option maxRecDepth 10000 in
private lemma dy_list (l:List (ℕ×ℕ×ℤ)) (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1) :
   ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy (sum (l.map atom)))=
     (l.map fun e => ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy (atom e))).sum:=by
 induction l with
 | nil => simp [sum,dy,logDiff,PackedLaurent.Form.constant]
 | cons a l ih =>
   change ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy (PackedLaurent.Form.add (atom a) (sum (l.map atom))))=_
   rw [dy_add _ _ _ hz,ih,List.map_cons,List.sum_cons]
set_option maxRecDepth 10000 in
private lemma term_dy (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1) (e:ℕ×ℕ×ℤ)
   (he:e ∈ terms) :
   v₀^49*ev h (Zpos z) h_ne (Zpos_ne _ hz) (dy (atom e))=inL (((qterm (R:=ℚ) e).derivative).eval z):=by
 rcases e with ⟨i,j,a⟩
 have hd:=(of_decide_eq_true (List.all_eq_true.mp newton_data.2.2.1 _ he)).2.2.1
 change i+7*j≤ 56 at hd
 have hh:Zpos z≠0:=Zpos_ne _ hz
 have hcoe:inL (PowerSeries.C (a:ℚ))=(a:CurveCoordinates.L):=by
   exact (congrArg inL (map_intCast (PowerSeries.C:ℚ →+* CurveCoordinates.S) a)).trans (map_intCast inL a)
 by_cases hj:j=0
 · subst j
   have H:(qterm (R:=ℚ) (i,0,a)).derivative=0:=by
     rw [qterm,Polynomial.derivative_monomial]
     simp
   rw [H,Polynomial.eval_zero,map_zero]
   simp [dy,atom,logDiff,SparseLaurent.yExp]
 · have hh':(j:ℤ)+(-1)=((j-1:ℕ):ℤ):=by omega
   have hsum:(56-i-7*j)+i+7*(j-1)=49:=by omega
   simp only [qterm,Polynomial.derivative_monomial,Polynomial.eval_monomial,map_mul,map_pow,ins_X,
     dy,atom,logDiff,ev_mul,ev_atom,SparseLaurent.yExp,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
     Int.cast_one,Int.cast_mul,Int.cast_natCast,zpow_zero,zpow_neg_one,zpow_natCast,one_mul,mul_one,map_natCast]
   rw [hcoe]
   have he:(Zpos z)⁻¹*(Zpos z)^j=(Zpos z)^(j-1):=by
     rw [←zpow_neg_one,←zpow_natCast,←zpow_add₀ hh,show (-1:ℤ)+j=((j-1:ℕ):ℤ) by omega,zpow_natCast]
   have hL:(Zpos z)⁻¹*((j:CurveCoordinates.L)*(a:CurveCoordinates.L)*h^i*(Zpos z)^j) =
       (j:CurveCoordinates.L)*(a:CurveCoordinates.L)*h^i*((Zpos z)⁻¹*(Zpos z)^j):=by ring
   rw [hL,he]
   simp only [Zpos,h,inv_pow,mul_pow,←pow_mul]
   have hpow:v₀^49=v₀^(56-i-7*j)*v₀^i*v₀^(7*(j-1)):=by rw [←pow_add,←pow_add,hsum]
   rw [hpow]
   field_simp [v_ne]
set_option maxRecDepth 10000 in
private lemma a_nonzero (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1) :
   ev h (Zpos z) h_ne (Zpos_ne _ hz) SchwarzCertificate.a≠0:=by
 let E:=ev h (Zpos z) h_ne (Zpos_ne _ hz)
 have hh:=scale_sum terms (fun e => ((qterm (R:=ℚ) e).derivative.eval z)) (fun e => E (dy (atom e)))
   inL (v₀^49) (fun e he => term_dy z hz e he)
 have H (l:List (ℕ×ℕ×ℤ)):((l.map fun e => (qterm (R:=ℚ) e).derivative.eval z).sum)=
     ((l.map (qterm (R:=ℚ))).sum).derivative.eval z:=by
   induction l with
   | nil => simp
   | cons a l ih => simp only [List.map_cons,List.sum_cons,Polynomial.derivative_add,Polynomial.eval_add,ih]
 rw [H,←high_eq_sum] at hh
 have hp:E SchwarzCertificate.a= (terms.map fun e => E (dy (atom e))).sum:=dy_list terms z hz
 rw [←hp] at hh
 apply right_ne_zero_of_mul
 exact hh.symm ▸ inL_ne_const _ (by
   have hh:=HeckeJet.deriv_const z hz
   rw [hh]; norm_num)
set_option maxRecDepth 10000 in
private lemma den_ne (x y:CurveCoordinates.L) (hx:x≠0) (hy:y≠0) (q:CurveCoordinates.S) (hq:PowerSeries.constantCoeff q=0)
   (t:CurveCoordinates.L) (ht:t≠0) (hyq:t*inL q=1) (zm:Form) (hV:ev x y hx hy zm=t) :
   ev x y hx hy (normalDen zm)≠0:=by
 have h (c:ℤ):t-(c:CurveCoordinates.L)≠0:=by
   intro H
   have H':=sub_eq_zero.mp H
   have hC:(c:CurveCoordinates.L)*inL q=1:=H' ▸ hyq
   have hI:inL ((c:CurveCoordinates.S)*q)=inL 1:=by rw [map_mul,map_intCast,map_one,hC]
   have he:=HahnSeries.ofPowerSeries_injective (Γ:=ℤ) hI
   have hc:=congrArg PowerSeries.constantCoeff he
   simp [hq] at hc
 change ev x y hx hy (normalDen zm)≠0
 simp only [normalDen,ev_pow,ev_mul,ev_sub,ev_add,ev_constant,hV,Int.cast_ofNat,Int.cast_one]
 have t3:t+3≠0:=by simpa only [Int.cast_neg,Int.cast_ofNat,sub_neg_eq_add] using h (-3)
 have t4:t+4≠0:=by simpa only [Int.cast_neg,Int.cast_ofNat,sub_neg_eq_add] using h (-4)
 exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht (by simpa using h 1)) t3) t4)
   (by simpa using h 5))
set_option maxRecDepth 10000 in
private lemma q_inverse (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1) :
   Zpos z*inL ((PowerSeries.X:CurveCoordinates.S)^7*z⁻¹)=1:=by
 have hz0:PowerSeries.constantCoeff z≠0:=by rw [hz]; norm_num
 rw [Zpos,map_mul,map_pow,ins_X,inv_ins _ hz0,h]
 have hz1:=inL_ne_const _ hz0
 field_simp [v_ne,hz1]
set_option maxRecDepth 10000 in
private lemma q_deriv_nonzero (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1) :
   dh (Zpos z)≠0:=by
 let q:CurveCoordinates.S:=PowerSeries.X^7*z⁻¹
 have Hr:=q_inverse z hz
 have q_inv:inL q=(Zpos z)⁻¹:=by
   apply mul_left_cancel₀ (Zpos_ne _ hz)
   rw [mul_inv_cancel₀ (Zpos_ne _ hz)]
   exact Hr
 have qd:dh (inL q)≠0:=by
   have ht:PowerSeries.derivative ℚ q=PowerSeries.X^6*(PowerSeries.C 7*z⁻¹+PowerSeries.X*PowerSeries.derivative ℚ z⁻¹) :=
     by simpa only [q,Nat.reduceAdd,Nat.cast_ofNat,show (6:ℚ)+1=7 by norm_num] using
       A328786.HeckePeriod.derivative_power 6 z⁻¹
   rw [dh_eq,diff_ins,ht,map_mul,map_pow,ins_X]
   have h₀:PowerSeries.constantCoeff (PowerSeries.C 7*z⁻¹+PowerSeries.X*PowerSeries.derivative ℚ z⁻¹)≠0:=by
     simp [PowerSeries.constantCoeff_inv,hz]
   exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ v_ne))
     (mul_ne_zero (pow_ne_zero _ v_ne) (inL_ne_const _ h₀))
 intro hh
 apply qd
 rw [q_inv,dh.leibniz_inv,hh,smul_zero]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
theorem high_potential (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1) (hZ:(highEq (R:=ℚ)).IsRoot z) :
   let q:CurveCoordinates.S:=PowerSeries.X^7*z⁻¹
   PeriodOperator.I (inL q)*(dh (inL q))^2+PeriodPullback.halfSchwarzian dh (dh (inL q))=v₀^2*inL A328786.HeckePeriod.J:=by
 let q:CurveCoordinates.S:=PowerSeries.X^7*z⁻¹
 let y:=Zpos z
 have yn:y≠0:=Zpos_ne _ hz
 have q₀:PowerSeries.constantCoeff q=0:=by simp [q]
 have q_inv:1/y=inL q:=by
   apply mul_left_cancel₀ yn
   rw [one_div,mul_inv_cancel₀ yn]
   exact (q_inverse z hz).symm
 have ht:=base_potential h y h_ne yn dh (phi_vanish z hz hZ) dh_h (a_nonzero z hz) (q_deriv_nonzero z hz)
   (den_ne h y h_ne yn PowerSeries.X PowerSeries.constantCoeff_X h h_ne (by
     rw [ins_X,h,inv_mul_cancel₀ v_ne]) SchwarzCertificate.X (ev_X ..))
   (den_ne h y h_ne yn q q₀ y yn (q_inverse z hz) SchwarzCertificate.Y (ev_Y ..))
 have h1:1/h=inL PowerSeries.X:=by rw [one_div,h,inv_inv,ins_X]
 rw [pot,pot,h1,q_inv] at ht
 exact ht.symm.trans A328786.HeckePeriod.pot_base
set_option maxRecDepth 10000 in
theorem period_identity (F:CurveCoordinates.S) (hF:PeriodEquation.applyOperator F=0) (hF₀:PowerSeries.constantCoeff F=1)
   (z:CurveCoordinates.S) (hz:PowerSeries.constantCoeff z=1) (hZ:(highEq (R:=ℚ)).IsRoot z) :
   let q:CurveCoordinates.S:=PowerSeries.X^7*z⁻¹
   A328786.HeckePeriod.gauge PowerSeries.X*F*PowerSeries.derivative ℚ q =
     PowerSeries.C 7*A328786.HeckePeriod.gauge q*PowerSeries.subst q F:=by
 simpa only [Nat.reduceAdd,Nat.cast_ofNat,show (6:ℚ)+1=7 by norm_num] using
   A328786.HeckePeriod.compare F hF hF₀ 6 z⁻¹ (by simp [PowerSeries.constantCoeff_inv,hz]) (high_potential z hz hZ)
end
end A329107.HeckeIdentity
end
/- PFCertificate -/
section
namespace A329105.PFCertificate
open SparseLaurent (Exp paramExp xExp yExp)
open PackedLaurent (Form)
open PackedLaurent.Form
def parameter:Form:=atom (0,0,0,1) 1
def derivParam (x:Form):Form:=mul (atom (0,0,0,-1) 1) (logDiff paramExp x)
abbrev Lxyz:=ℤ × ℤ × ℤ
abbrev Witness:=ℕ × Lxyz × Bool × List ℤ
set_option maxHeartbeats 0 in
def witnesses:List Witness:=[
 (1,(0,1,0),true,[1656,-1524,-2054,689,1374,517,-226,-309,-110,-13]),
 (1,(0,1,1),true,[432,-648,-324,586,178,-164,-64,2,2]),
 (2,(0,1,0),true,[111888,-150120,-191412,188110,223148,-56765,-154248,-37354,43810,27174,464,-3560,-1042,-93]),
 (2,(0,1,1),true,[33696,-74880,-16944,91976,21190,-44758,-28053,3223,11468,4224,-509,-553,-80]),
 (2,(0,1,2),true,[0,-3888,4536,4860,-4302,-3360,942,1068,174,-24,-6]),
 (2,(0,2,0),true,[10944,-20568,-10772,28674,6969,-12987,-4872,342,921,921,378,50]),
 (2,(0,2,1),true,[5472,-16800,4112,19808,-4474,-10918,-748,2420,974,146,8]),
 (2,(0,2,2),true,[0,-1296,1944,972,-1758,-534,492,192,-6,-6]),
 (2,(1,0,0),false,[271296,-257472,-515232,334912,462924,-120676,-215400,-10652,43864,11156,-2760,-1668,-276,-16]),
 (2,(1,1,0),false,[177120,-184608,-313944,244492,269824,-102285,-122830,6553,25236,3269,-2102,-669,-56]),
 (2,(1,1,0),true,[-10800,25560,-3300,-32834,15012,20299,-9484,-8403,1822,2021,204,-83,-14]),
 (2,(1,1,1),false,[109440,-120000,-187904,165232,153944,-76664,-67048,11112,13256,24,-1208,-184]),
 (2,(1,1,1),true,[0,11520,-15648,-16352,22032,11504,-10994,-4890,1964,940,-42,-34]),
 (2,(1,2,0),false,[5184,-6048,-6480,5736,4480,-1256,-1424,-232,32,8]),
 (2,(1,2,0),true,[-4176,4920,4492,-3386,-3434,-137,1201,604,-8,-65,-11]),
 (2,(1,2,1),false,[2592,-3024,-3240,2868,2240,-628,-712,-116,16,4]),
 (3,(0,1,0),true,[-1026432,-2906496,2847744,8448912,-416360,-9334160,-3835804,4106873,3519323,-207102,-1096465,-284979,118497,68995,3377,-4658,-1176,-89]),
 (3,(0,1,1),true,[-1589760,-1088640,4211712,3949216,-3056896,-4998008,-506720,2417318,1363730,-226696,-437994,-94456,38710,18664,682,-758,-104]),
 (3,(0,1,2),true,[-556416,244800,1182720,-9248,-1031448,-410220,321740,300492,36972,-53992,-26544,-1620,2068,636,60]),
 (3,(0,1,3),true,[-41472,38016,74304,-42432,-63296,9320,25732,4432,-3268,-1304,-68,32,4]),
 (3,(0,2,0),true,[-1067904,-193536,2535840,1521120,-2028616,-2221072,152126,1103870,466474,-96310,-144178,-40226,5174,5790,1340,108]),
 (3,(0,2,1),true,[-1022976,123264,2457024,585984,-2163936,-1315240,581580,809700,160000,-139380,-79296,-5156,6384,1884,164]),
 (3,(0,2,2),true,[-289152,211008,566528,-187936,-500824,-40684,196412,84460,-15940,-20956,-4364,900,492,56]),
 (3,(0,2,3),true,[-20736,24192,31104,-28992,-24400,10760,10176,-328,-1552,-264,32,8]),
 (3,(0,3,0),true,[-252288,179712,512064,-196688,-440984,22568,165248,30495,-15982,-3163,108,-727,-326,-37]),
 (3,(0,3,1),true,[-220032,194880,408896,-235648,-337848,66100,127792,12918,-12986,-3056,-612,-346,-58]),
 (3,(0,3,2),true,[-51840,60480,77760,-72480,-61000,26900,25440,-820,-3880,-660,80,20]),
 (3,(0,3,3),true,[-3456,5184,3456,-5984,-2072,2484,868,-344,-144,4,4]),
 (3,(1,0,0),false,[3960576,-7959168,-5800896,16411776,5522576,-15195496,-5304836,7515820,3667296,-1728224,-1358264,18568,212128,48968,-6052,-4116,-624,-32]),
 (3,(1,1,0),false,[2488320,-5294592,-3103488,10941696,2066432,-10157728,-1865584,5194368,1503824,-1384384,-630496,126848,112160,10080,-5808,-1536,-112]),
 (3,(1,1,0),true,[145152,-62208,-606528,144192,1097616,-96720,-1028636,-71828,524700,121704,-132240,-53568,9936,7848,780,-172,-28]),
 (3,(1,1,1),false,[1437696,-3241728,-1469952,6770560,246016,-6261808,-59232,3251536,310144,-947552,-203840,130720,45696,-4464,-3424,-368]),
 (3,(1,1,1),true,[82944,-34560,-366336,114240,677056,-161104,-623376,73996,315856,7744,-84752,-13544,9520,2544,-160,-68]),
 (3,(1,1,2),true,[0,0,9216,-21504,256,27392,-6976,-15040,3248,4304,-352,-544,-16,16]),
 (3,(1,2,0),false,[58752,-136512,-14112,171232,34312,-120484,-75990,50424,56640,-5424,-18348,-3288,1928,788,82]),
 (3,(2,1,0),true,[0,34560,-62208,-39744,97856,28688,-63504,-19644,18876,8100,-1668,-1236,-108,28,4]),
 (3,(2,1,1),true,[0,27648,-55296,-20736,82432,6464,-52096,-5296,16160,3248,-1984,-592,32,16]),
 (3,(2,1,2),true,[0,4608,-10752,128,13696,-3488,-7520,1624,2152,-176,-272,-8,8])
]
def lambda:Form:=mul (mul parameter (pow (sub parameter (constant 4)) 2)) (sub parameter (constant 1))
def family:Form :=
 sub (mul (mul (sum [atom (1,0,0,0) 1,atom (-1,0,0,0) 1,parameter,constant (-3)])
   (sum [atom (0,1,0,0) 1,parameter,atom (0,-1,0,1) 1]))
   (sum [atom (0,0,1,0) 1,parameter,atom (0,0,-1,1) 1])) lambda
def thetaNumerator:ℕ → Form
 | 0 => scale (-1) lambda
 | k+1 =>
   let b:=thetaNumerator k
   mul (sub (constant 4) parameter)
     (sub (mul (derivParam b) family) (scale (k+1:ℤ) (mul b (derivParam family))))
def thetaTarget:Form:=sum <| (List.ofFn fun j:Fin 7 => (List.ofFn fun k:Fin 4 =>
 let r:=PeriodEquation.operator j k
 if r=0 then constant 0 else scale r (mul (mul (thetaNumerator k) (pow family (3-k.val)))
   (pow (sub parameter (constant 4)) (6-j.val))))).flatten
def sg (b:Bool):ℤ:=if b then -1 else 1
def flip (x y z:Bool):Exp →+ Exp where
 toFun e:=(sg x*e.1,sg y*e.2.1,sg z*e.2.2.1,
   e.2.2.2+(if y then e.2.1 else 0)+(if z then e.2.2.1 else 0))
 map_zero':=by simp
 map_add' e f:=by
   rcases e with ⟨a,b,c,d⟩
   rcases f with ⟨e,f,g,h⟩
   cases y <;> cases z <;> simp [sg,Prod.ext_iff,mul_add] <;> ring
def swapYZ:Exp →+ Exp where
 toFun e:=(e.1,e.2.2.1,e.2.1,e.2.2.2)
 map_zero':=rfl
 map_add' _ _:=rfl
def signs:List (Bool × Bool × Bool) :=
 [false,true].flatMap fun x => [false,true].flatMap fun y => [false,true].map fun z => (x,y,z)
def symSum (p:Form):Form :=
 let r:=sum (signs.map fun (x,y,z) => subst (flip x y z) p)
 add r (subst swapYZ r)
def equivariant (e:Lxyz) (i:Bool):Form :=
 sum <| signs.map fun (x,y,z) => atom (flip x y z (e.1,e.2.1,e.2.2,0)) (sg (if i then y else x))
def column (k:ℕ) (e:Lxyz) (i:Bool):Form :=
 let p:=equivariant e i
 let deriv:=logDiff (if i then yExp else xExp)
 let b:=sub (mul (deriv p) family) (scale k (mul p (deriv family)))
 let v:=if i || e.2.1 != e.2.2 then add b (subst swapYZ b) else b
 mul v (pow family (3-k))
def polynomialAt (p:Form) (cs:List ℤ):Form :=
 cs.foldr (fun a s => add (constant a) (mul p s)) (constant 0)
def leftSide:Form:=mul parameter (symSum thetaTarget)
def rightSide:Form:=scale 2 (sum <| witnesses.map fun (k,e,i,cs) =>
 mul (polynomialAt (sub parameter (constant 3)) cs) (column k e i))
def difference:Form:=sub leftSide rightSide
def bits:ℕ:=62
def checkOK:Bool:=pack2 bits difference == 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem radius_bound:radius difference ≤ 4:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem mass_bound:mass difference < ((2:ℤ)^bits).natAbs:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem check:checkOK=true:=by rfl
theorem identity:denotation leftSide=denotation rightSide:=by
 have h:pack2 bits difference=0:=eq_of_beq check
 rw [pack2_eq] at h
 have hz:=zero_of_pack_zero _ (pow_ne_zero _ (by norm_num)) difference radius_bound mass_bound h
 have hr:(AddMonoidAlgebra.single 0 (-1):A329105.CartierResidue.Laurent Exp)=-1:=by
   rw [AddMonoidAlgebra.single_neg]
   rfl
 change denotation leftSide+AddMonoidAlgebra.single 0 (-1)*denotation rightSide=0 at hz
 rw [hr,neg_one_mul,← sub_eq_add_neg] at hz
 exact sub_eq_zero.mp hz
end A329105.PFCertificate
end
/- CuspSeries -/
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open PackedLaurent (Form)
open PackedLaurent.Form PFCertificate
open SparseLaurent (Exp)
open scoped PowerSeries
abbrev Coeff:=Laurent XYZ
abbrev Series:=LaurentSeries Coeff
noncomputable def ins:Coeff⟦X⟧ →+* Series:=HahnSeries.ofPowerSeries ℤ Coeff
noncomputable def logAdd (w:XYZ →+ ℤ):Coeff →+ Coeff where
 toFun:=logPoly w
 map_zero':=by ext; simp
 map_add':=logPoly_add w
lemma log_one (w:XYZ →+ ℤ):logPoly w (1:Coeff)=0:=by
 change logPoly w (single 0 1)=0
 rw [logPoly_single,map_zero,zero_mul,single_zero]
private noncomputable def logSeriesAdd (w:XYZ →+ ℤ):Series →+ Series where
 toFun s:=s.map (logAdd w)
 map_zero':=by ext1; funext n; simp only [HahnSeries.map_coeff,HahnSeries.coeff_zero,map_zero]
 map_add' s t:=by ext1; funext n; simp only [HahnSeries.map_coeff,HahnSeries.coeff_add,map_add]
noncomputable def logTorus (w:XYZ →+ ℤ):Derivation ℤ Series Series where
 toFun:=logSeriesAdd w
 map_add':=map_add (logSeriesAdd w)
 map_smul' c s:=by
   change logSeriesAdd w ((algebraMap ℤ Series c)*s)=c • logSeriesAdd w s
   rw [eq_intCast (algebraMap ℤ Series) c,← zsmul_eq_mul,map_zsmul]
 map_one_eq_zero':=by
   ext1; funext n
   change ((1:Series).map (logAdd w)).coeff n=_
   simp only [HahnSeries.map_coeff,HahnSeries.coeff_zero,HahnSeries.coeff_one]
   split_ifs with h
   · exact log_one w
   · exact map_zero (logAdd w)
 leibniz' s t:=by
   change (s*t).map (logAdd w)=s*t.map (logAdd w)+t*s.map (logAdd w)
   rw [mul_comm t]
   ext1; funext n
   simp only [HahnSeries.map_coeff,HahnSeries.coeff_add',Pi.add_apply]
   rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul_right' t.isPWO_support,
     HahnSeries.coeff_mul_left' s.isPWO_support]
   · simp only [HahnSeries.map_coeff,map_sum,← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl
     intro ij _
     exact (logPoly_mul w _ _).trans (add_comm _ _)
   all_goals exact Function.support_comp_subset (map_zero (logAdd w)) _
@[simp] theorem coeff_logTorus (w:XYZ →+ ℤ) (s:Series) (n:ℤ) :
   (logTorus w s).coeff n=logPoly w (s.coeff n):=rfl
noncomputable abbrev euler:=LaurentDerivative.euler (R:=Coeff)
noncomputable abbrev eulerDeriv:Derivation ℤ Series Series:=LaurentDerivative.eulerDeriv
@[simp] theorem coeff_euler (s:Series) (n:ℤ):(euler s).coeff n=n • s.coeff n :=
 LaurentDerivative.coeff_euler s n
noncomputable def ctCoeff:Coeff →+ ℤ where
 toFun f:=f.coeff 0
 map_zero':=rfl
 map_add' _ _:=rfl
noncomputable def ct:Series →+ LaurentSeries ℤ where
 toFun s:=s.map ctCoeff
 map_zero':=by ext; rfl
 map_add' _ _:=by ext; rfl
@[simp] theorem coeff_ct (s:Series) (n:ℤ):(ct s).coeff n=(s.coeff n).coeff 0:=rfl
@[simp] theorem ct_logTorus (w:XYZ →+ ℤ) (s:Series):ct (logTorus w s)=0:=by
 ext1; funext n
 simp
noncomputable def t:Seriesˣ where
 val:=HahnSeries.single 1 1
 inv:=HahnSeries.single (-1) 1
 val_inv:=by simp [HahnSeries.single_mul_single]
 inv_val:=by simp [HahnSeries.single_mul_single]
@[simp] theorem ins_X:ins PowerSeries.X=(t:Series):=HahnSeries.ofPowerSeries_X ..
noncomputable def cPlus:Coeff⟦X⟧:=1+4*PowerSeries.X
noncomputable def cMinus:Coeff⟦X⟧:=1+3*PowerSeries.X
private lemma unit_cPlus:IsUnit cPlus:=by
 rw [PowerSeries.isUnit_iff_constantCoeff]
 simp [cPlus]
private lemma unit_cMinus:IsUnit cMinus:=by
 rw [PowerSeries.isUnit_iff_constantCoeff]
 simp [cMinus]
noncomputable def cUnit:Seriesˣ:=t⁻¹*Units.map ins.toMonoidHom unit_cPlus.unit
@[simp] theorem val_cUnit:(cUnit:Series)=(↑t⁻¹:Series)*ins cPlus:=by
 simp [cUnit,IsUnit.unit_spec]
private noncomputable def monomial:Multiplicative Exp →* Series where
 toFun e :=
   let x:=Multiplicative.toAdd e
   HahnSeries.C (single (x.1,x.2.1,x.2.2.1) (1:ℤ))*(↑(cUnit^x.2.2.2):Series)
 map_one':=by simp; rfl
 map_mul' e f:=by
   change HahnSeries.C (single _ (1:ℤ))*(↑(cUnit^((Multiplicative.toAdd e).2.2.2+(Multiplicative.toAdd f).2.2.2)):Series)=_
   rw [zpow_add,Units.val_mul]
   rw [show (single ((Multiplicative.toAdd (e*f)).1,(Multiplicative.toAdd (e*f)).2.1,(Multiplicative.toAdd (e*f)).2.2.1) (1:ℤ):Coeff) =
     single ((Multiplicative.toAdd e).1,(Multiplicative.toAdd e).2.1,(Multiplicative.toAdd e).2.2.1) 1 *
     single ((Multiplicative.toAdd f).1,(Multiplicative.toAdd f).2.1,(Multiplicative.toAdd f).2.2.1) 1 by simp [single_mul_single]]
   rw [map_mul]
   change _=(HahnSeries.C (single _ (1:ℤ))*(↑(cUnit^((Multiplicative.toAdd e).2.2.2)):Series)) *
     (HahnSeries.C (single _ (1:ℤ))*(↑(cUnit^((Multiplicative.toAdd f).2.2.2)):Series))
   ring
noncomputable def specialize:Laurent Exp →+* Series :=
 liftNCRingHom (Int.castRingHom Series) monomial (fun _ _ => Commute.all _ _)
noncomputable def value (f:Form):=specialize (denotation f)
@[simp] theorem atom_value (e:Exp) (n:ℤ):value (atom e n) =
   (n:Series)* (HahnSeries.C (single (e.1,e.2.1,e.2.2.1) (1:ℤ))*(↑(cUnit^e.2.2.2):Series)):=by
 simp [value,specialize,denotation,liftNCRingHom_single,monomial]
@[simp] theorem value_add (f g:Form):value (Form.add f g)=value f+value g:=map_add ..
@[simp] theorem value_mul (f g:Form):value (Form.mul f g)=value f*value g:=map_mul ..
private lemma origin_one:(single ((0,0,0):XYZ) (1:ℤ):Coeff)=1:=rfl
@[simp] theorem value_constant (n:ℤ):value (constant n)=(n:Series):=by
 rw [constant,atom_value]
 simp [origin_one]
@[simp] theorem value_scale (n:ℤ) (f:Form):value (scale n f)=(n:Series)*value f:=by
 simp [scale]
@[simp] theorem value_sub (f g:Form):value (PackedLaurent.Form.sub f g)=value f-value g:=by
 simp only [PackedLaurent.Form.sub,value_add,value_scale,Int.cast_neg,Int.cast_one,sub_eq_add_neg]
 ring
@[simp] theorem value_pow (f:Form) (k:ℕ):value (PackedLaurent.Form.pow f k)=value f^k:=by
 induction k with
 | zero => simp [PackedLaurent.Form.pow]
 | succ k ih => simp [PackedLaurent.Form.pow,ih,pow_succ']
@[simp] theorem value_sum (fs:List Form):value (PackedLaurent.Form.sum fs)=(fs.map value).sum:=by
 induction fs with
 | nil => simp [PackedLaurent.Form.sum]
 | cons f fs ih =>
   change value (Form.add f (PackedLaurent.Form.sum fs))=_
   rw [value_add,ih,List.map_cons,List.sum_cons]
@[simp] theorem value_parameter:value PFCertificate.parameter=(cUnit:Series):=by
 simp [PFCertificate.parameter,origin_one]
@[simp] theorem ins_C (r:Coeff):ins (PowerSeries.C r)=HahnSeries.C r:=HahnSeries.ofPowerSeries_C _
noncomputable def axis (v:XYZ):Coeff:=single v 1
noncomputable def PA:Coeff⟦X⟧ :=
 1+PowerSeries.X*(1+PowerSeries.C (axis (1,0,0))+PowerSeries.C (axis (-1,0,0)))
noncomputable def PB (v:XYZ):Coeff⟦X⟧ :=
 cPlus+PowerSeries.X*PowerSeries.C (axis v)+cPlus*PowerSeries.C (axis (-v))
noncomputable def lambdaBar:Coeff⟦X⟧:=cPlus*cMinus
noncomputable def familyBar:Coeff⟦X⟧ :=
 PowerSeries.X*PA*PB (0,1,0)*PB (0,0,1)-lambdaBar
private lemma tc:(t:Series)*(cUnit:Series)=ins cPlus:=by
 rw [val_cUnit,← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
lemma tc4:(t:Series)*((cUnit:Series)-4)=1:=by
 rw [mul_sub,tc,cPlus,map_add,map_mul,ins_X,map_one,map_ofNat]
 ring
private lemma tc1:(t:Series)*((cUnit:Series)-1)=ins cMinus:=by
 rw [mul_sub,tc]
 simp only [cPlus,cMinus,map_add,map_mul,ins_X,map_one,map_ofNat]
 ring
theorem scaled_lambda:(t:Series)^4*value PFCertificate.lambda=ins lambdaBar:=by
 simp only [PFCertificate.lambda,value_mul,value_pow,value_sub,value_parameter,value_constant,Int.cast_ofNat]
 calc
   _=((t:Series)*(cUnit:Series))*((t:Series)*((cUnit:Series)-4))^2*
     ((t:Series)*((cUnit:Series)-1)):=by ring
   _=_:=by rw [tc,tc4,tc1,one_pow,mul_one,lambdaBar,map_mul]
theorem scaled_family:(t:Series)^4*value PFCertificate.family=ins familyBar:=by
 have hx:(t:Series)*(HahnSeries.C (axis (1,0,0))+HahnSeries.C (axis (-1,0,0))+
     (cUnit:Series)-3)=ins PA:=by
   rw [mul_sub,mul_add,mul_add,tc]
   simp only [PA,map_add,map_mul,map_one,ins_X,ins_C,cPlus,map_ofNat]
   ring
 have hy (v:XYZ):(t:Series)*(HahnSeries.C (axis v)+(cUnit:Series)+
     HahnSeries.C (axis (-v))*(cUnit:Series))=ins (PB v):=by
   rw [mul_add,mul_add,tc,show (t:Series)*(HahnSeries.C (axis (-v))*(cUnit:Series)) =
     ((t:Series)*(cUnit:Series))*HahnSeries.C (axis (-v)) by ring,tc]
   simp only [PB,map_add,map_mul,ins_X,ins_C]
   ring
 simp only [PFCertificate.family,value_sub,value_mul,value_sum,value_parameter,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,atom_value,value_constant,Int.cast_one,
   Int.cast_neg,Int.cast_ofNat,zpow_zero,zpow_one,Units.val_one,one_mul,mul_one,add_zero]
 have hy₁:=hy (0,1,0)
 have hy₂:=hy (0,0,1)
 clear hy
 simp only [show -((0,1,0):XYZ)=(0,-1,0) by rfl,show -((0,0,1):XYZ)=(0,0,-1) by rfl,axis] at hx hy₁ hy₂
 rw [mul_sub,scaled_lambda,familyBar,map_sub,map_mul,map_mul,map_mul,ins_X, ← hx, ← hy₁, ← hy₂]
 ring
theorem constant_family:PowerSeries.constantCoeff familyBar=-1:=by
 simp [familyBar,lambdaBar,cPlus,cMinus]
private theorem unit_family:IsUnit familyBar:=by
 rw [PowerSeries.isUnit_iff_constantCoeff,constant_family]
 simp
theorem value_family_isUnit:IsUnit (value PFCertificate.family):=by
 have h:=unit_family.map ins
 rw [← scaled_family] at h
 exact isUnit_of_mul_isUnit_right h
noncomputable def psi:Coeff⟦X⟧:=-lambdaBar*(↑unit_family.unit⁻¹:Coeff⟦X⟧)
theorem psi_mul_family:psi*familyBar=-lambdaBar:=by
 have h:(↑unit_family.unit⁻¹:Coeff⟦X⟧)*familyBar=1:=by
   calc
     _=(↑unit_family.unit⁻¹:Coeff⟦X⟧)*(↑unit_family.unit:Coeff⟦X⟧):=congrArg _ unit_family.unit_spec.symm
     _=1:=by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 rw [psi,mul_assoc,h,mul_one]
theorem psi_constant:PowerSeries.constantCoeff psi=1:=by
 have h:=congrArg PowerSeries.constantCoeff psi_mul_family
 rw [map_mul,constant_family,map_neg] at h
 simpa [lambdaBar,cPlus,cMinus] using h
theorem psi_matches_certificate:ins psi*value PFCertificate.family=-value PFCertificate.lambda:=by
 have he:=congrArg ins psi_mul_family
 rw [map_mul,map_neg,← scaled_family,← scaled_lambda] at he
 apply (t^4).isUnit.mul_left_cancel
 push_cast
 linear_combination he
private theorem unit_lambda:IsUnit lambdaBar:=unit_cPlus.mul unit_cMinus
noncomputable def f:Coeff⟦X⟧:=-familyBar*(↑unit_lambda.unit⁻¹:Coeff⟦X⟧)
theorem f_mul_lambda:f*lambdaBar=-familyBar:=by
 have h:(↑unit_lambda.unit⁻¹:Coeff⟦X⟧)*lambdaBar=1:=by
   calc
     _=(↑unit_lambda.unit⁻¹:Coeff⟦X⟧)*(↑unit_lambda.unit:Coeff⟦X⟧):=congrArg _ unit_lambda.unit_spec.symm
     _=1:=by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 rw [f,mul_assoc,h,mul_one]
theorem f_mul_psi:f*psi=1:=by
 apply unit_lambda.mul_right_cancel
 calc
   (f*psi)*lambdaBar=psi*(f*lambdaBar):=by ring
   _=-(psi*familyBar):=by rw [f_mul_lambda,mul_neg]
   _=1*lambdaBar:=by rw [psi_mul_family,neg_neg,one_mul]
theorem f_constant:PowerSeries.constantCoeff f=1:=by
 have h:=congrArg PowerSeries.constantCoeff f_mul_psi
 rwa [map_mul,psi_constant,mul_one,map_one] at h
noncomputable def ctPS:Coeff⟦X⟧ →+ ℤ⟦X⟧ where
 toFun g:=PowerSeries.mk fun n => (PowerSeries.coeff n g).coeff 0
 map_zero':=by apply PowerSeries.ext; intro n; simp
 map_add' g h:=by
   apply PowerSeries.ext
   intro n
   simp only [PowerSeries.coeff_mk,map_add,coeff_add,Finsupp.add_apply]
@[simp] theorem coeff_ctPS (g:Coeff⟦X⟧) (n:ℕ) :
   PowerSeries.coeff n (ctPS g)=(PowerSeries.coeff n g).coeff 0:=by
 simp [ctPS]
noncomputable def period:ℤ⟦X⟧:=ctPS psi
theorem constant_period:PowerSeries.constantCoeff period=1:=by
 rw [← PowerSeries.coeff_zero_eq_constantCoeff,period,coeff_ctPS,
   PowerSeries.coeff_zero_eq_constantCoeff,psi_constant]
 simp
end A329105.CuspSeries
end
/- CuspDerivatives -/
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open PackedLaurent (Form)
open PackedLaurent.Form PFCertificate
open SparseLaurent (Exp paramExp)
private lemma dMul (D:Derivation ℤ Series Series) (a b:Series):D (a*b)=a*D b+b*D a:=by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dPow (D:Derivation ℤ Series Series) (a:Series) (n:ℕ) :
   D (a^n)=(n:Series)*a^(n-1)*D a:=by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
private theorem dUnit (D:Derivation ℤ Series Series) (u:Seriesˣ) (z:ℤ) :
   D (↑(u^z):Series)=(z:Series)*(↑(u^z):Series)*(↑u⁻¹:Series)*D (u:Series):=by
 let L:ℤ →+ Series:={
   toFun:=fun n => D (↑(u^n):Series)*(↑((u^n)⁻¹):Series)
   map_zero':=by simp [Derivation.map_one_eq_zero]
   map_add':=fun a b => by
     simp only [zpow_add,mul_inv_rev,Units.val_mul,dMul]
     have ha:(↑(u^a):Series)*(↑((u^a)⁻¹):Series)=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
     have hb:(↑(u^b):Series)*(↑((u^b)⁻¹):Series)=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
     linear_combination D (↑(u^b):Series)*(↑((u^b)⁻¹):Series)*ha +
       D (↑(u^a):Series)*(↑((u^a)⁻¹):Series)*hb
 }
 have he:L z=z • L 1:=by
   rw [← map_zsmul,zsmul_eq_mul,Int.cast_id,mul_one]
 change D (↑(u^z):Series)*(↑((u^z)⁻¹):Series)=z • (D (↑(u^(1:ℤ)):Series)*(↑((u^(1:ℤ))⁻¹):Series)) at he
 have h:=congrArg (fun x:Series => x*(↑(u^z):Series)) he
 simp only [zpow_one,zsmul_eq_mul,mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one] at h
 rw [Units.val_mul] at h
 linear_combination h
private lemma euler_C (c:Coeff):eulerDeriv (HahnSeries.C c)=0:=by
 ext1; funext n
 change (euler _).coeff n=_
 simp only [coeff_euler,HahnSeries.C_apply,HahnSeries.coeff_single,HahnSeries.coeff_zero]
 split_ifs with h
 · subst n; simp
 · simp
private lemma euler_t_inv:eulerDeriv (↑t⁻¹:Series)=-(↑t⁻¹:Series):=by
 ext1; funext n
 change (euler (HahnSeries.single (-1) 1:Series)).coeff n =
   (-(HahnSeries.single (-1) 1:Series)).coeff n
 simp only [coeff_euler,HahnSeries.coeff_neg,HahnSeries.coeff_single]
 split_ifs with h
 · subst n; simp
 · simp
private lemma c_eq:(cUnit:Series)=4+(↑t⁻¹:Series):=by
 apply t.isUnit.mul_left_cancel
 have h:=tc4
 have he:(t:Series)*(↑t⁻¹:Series)=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
 linear_combination h-he
private lemma euler_c:eulerDeriv (cUnit:Series)=4-(cUnit:Series):=by
 rw [c_eq,map_add,(show eulerDeriv (4:Series)=0 from eulerDeriv.map_natCast 4),euler_t_inv]
 ring
private lemma log_C (w:XYZ →+ ℤ) (c:Coeff) :
   logTorus w (HahnSeries.C c)=HahnSeries.C (logPoly w c):=by
 ext1; funext n
 simp only [coeff_logTorus,HahnSeries.C_apply,HahnSeries.coeff_single]
 split_ifs
 · rfl
 · exact map_zero (logAdd w)
private lemma log_t_inv (w:XYZ →+ ℤ):logTorus w (↑t⁻¹:Series)=0:=by
 ext1; funext n
 simp only [coeff_logTorus,HahnSeries.coeff_zero]
 change logPoly w ((HahnSeries.single (-1) (1:Coeff)).coeff n)=0
 simp only [HahnSeries.coeff_single]
 split_ifs
 · exact log_one w
 · exact map_zero (logAdd w)
lemma log_c (w:XYZ →+ ℤ):logTorus w (cUnit:Series)=0:=by
 rw [c_eq,map_add,(show logTorus w (4:Series)=0 from (logTorus w).map_natCast 4),log_t_inv,add_zero]
def xyz:Exp →+ XYZ where
 toFun e:=(e.1,e.2.1,e.2.2.1)
 map_zero':=rfl
 map_add' _ _:=rfl
theorem log_value (w:XYZ →+ ℤ) (g:Form) :
   logTorus w (value g)=value (logDiff (w.comp xyz) g):=by
 induction g with
 | atom e n =>
   rw [logDiff,atom_value,atom_value,dMul,(logTorus w).map_intCast,mul_zero,add_zero,dMul,
     dUnit,log_c,mul_zero,mul_zero,zero_add,log_C,logPoly_single,mul_one]
   have he:(single (xyz e) (w (xyz e)):Coeff)=((w (xyz e):ℤ):Coeff)*single (xyz e) 1:=by
     ext i
     simp only [coeff_int_mul,coeff_single,Finsupp.single_apply]
     split_ifs <;> ring
   change (n:Series)*((↑(cUnit^e.2.2.2):Series)*HahnSeries.C (single (xyz e) (w (xyz e)))) =
     (↑(w (xyz e)*n):Series)*(HahnSeries.C (single (xyz e) (1:ℤ))*(↑(cUnit^e.2.2.2):Series))
   rw [he,map_mul,map_intCast,Int.cast_mul]
   ring
 | add g h hg hh => simp only [value_add,map_add,logDiff,hg,hh]
 | mul g h hg hh => simp only [value_mul,dMul,logDiff,value_add,hg,hh]; ring
theorem euler_value (g:Form):eulerDeriv (value g) =
   (4-(cUnit:Series))*(↑cUnit⁻¹:Series)*value (logDiff paramExp g):=by
 induction g with
 | atom e n =>
   rw [logDiff,atom_value,atom_value,dMul,eulerDeriv.map_intCast,mul_zero,add_zero,dMul,
     euler_C,mul_zero,add_zero,dUnit,euler_c]
   rw [show paramExp e=e.2.2.2 from rfl,Int.cast_mul]
   ring
 | add g h hg hh => simp only [value_add,map_add,logDiff,hg,hh,mul_add]
 | mul g h hg hh => simp only [value_mul,dMul,logDiff,value_add,hg,hh]; ring
open scoped BigOperators
noncomputable def seriesOperator (q:Series):Series :=
 ∑ j:Fin 7, ∑ k:Fin 4,
   (PeriodEquation.operator j k:Series)*(t:Series)^j.val*(eulerDeriv^[k.val] q)
noncomputable def familyUnit:Seriesˣ:=value_family_isUnit.unit
@[simp] theorem familyUnit_val:(familyUnit:Series)=value family:=value_family_isUnit.unit_spec
private lemma value_atom_zero (n:ℤ):value (atom 0 n)=(n:Series):=value_constant n
private lemma swap_family:value (subst swapYZ family)=value family:=by
 let x:=Form.sum [atom (1,0,0,0) 1,atom (-1,0,0,0) 1,parameter,constant (-3)]
 let y:=Form.sum [atom (0,1,0,0) 1,parameter,atom (0,-1,0,1) 1]
 let z:=Form.sum [atom (0,0,1,0) 1,parameter,atom (0,0,-1,1) 1]
 change value (Form.sub (Form.mul (Form.mul x z) y) lambda) =
   value (Form.sub (Form.mul (Form.mul x y) z) lambda)
 simp only [value_sub,value_mul]
 ring
private lemma swap_deriv (i:Bool) (g:Form) :
   subst swapYZ (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) g) =
   logDiff ((if i then CartierResidue.zExp else CartierResidue.xExp).comp xyz) (subst swapYZ g):=by
 induction g with
 | atom e n => cases i <;> rfl
 | add g h hg hh => simp only [subst,logDiff,hg,hh]
 | mul g h hg hh => simp only [subst,logDiff,hg,hh]
private lemma value_polynomialAt (w:XYZ →+ ℤ) (cs:List ℤ) :
   logTorus w (value (polynomialAt (Form.sub parameter (constant 3)) cs))=0:=by
 induction cs with
 | nil => simp [polynomialAt,Derivation.map_zero]
 | cons a cs ih =>
   change logTorus w (value (Form.add (constant a)
     (Form.mul (Form.sub parameter (constant 3)) (polynomialAt (Form.sub parameter (constant 3)) cs))))=0
   simp only [value_add,value_mul,value_constant,value_sub,value_parameter,map_add,dMul,ih,
     Derivation.map_intCast,map_sub,log_c,mul_zero,sub_zero,add_zero]
private lemma exact_pole (D:Derivation ℤ Series Series) (a u:Series) (ha:D a=0)
   (k:ℕ) (hk:k≤ 3) :
   a*(D u*value family-(k:Series)*u*D (value family))*value family^(3-k)*((↑familyUnit⁻¹:Series)^4) =
     D (a*u*(↑familyUnit⁻¹:Series)^k):=by
 let F:Series:=value family
 let v:Series:=↑familyUnit⁻¹
 have hv:F*v=1:=by
   change value family*(↑familyUnit⁻¹:Series)=1
   rw [← familyUnit_val,← Units.val_mul,mul_inv_cancel,Units.val_one]
 have hdv:D v=-v^2*D F:=by
   rw [D.leibniz_of_mul_eq_one (by rw [mul_comm,hv]:v*F=1),smul_eq_mul]
 have hp:D (v^k)=-(k:Series)*v^(k+1)*D F:=by
   cases k with
   | zero => simp [Derivation.map_one_eq_zero]
   | succ k => rw [dPow,Nat.add_sub_cancel,hdv,show k+1+1=k+2 by omega,pow_add]; ring
 have hcancel:F^(3-k)*v^4=v^(k+1):=by
   conv_lhs => rw [show (4:ℕ)=3-k+(k+1) by omega,pow_add,← mul_assoc,← mul_pow,hv,one_pow,one_mul]
 change a*(D u*F-(k:Series)*u*D F)*F^(3-k)*v^4=D (a*u*v^k)
 rw [mul_assoc (a*(D u*F-(k:Series)*u*D F)),hcancel,dMul,dMul,ha,hp,mul_zero,add_zero,pow_succ]
 linear_combination a*D u*v^k*hv
private lemma column_ct (a:Series) (ha:∀ w,logTorus w a=0)
   (k:ℕ) (hk:k≤ 3) (e:Lxyz) (i:Bool) :
   ct (a*value (column k e i)*(↑familyUnit⁻¹:Series)^4)=0:=by
 let p:=equivariant e i
 let w:=if i then CartierResidue.yExp else CartierResidue.xExp
 let w':=if i then CartierResidue.zExp else CartierResidue.xExp
 let b:=Form.sub (Form.mul (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) p) family)
   (Form.scale k (Form.mul p (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) family)))
 have hlog:w.comp xyz=if i then SparseLaurent.yExp else SparseLaurent.xExp:=by cases i <;> rfl
 have hb:value b=logTorus w (value p)*value family-
     (k:Series)*value p*logTorus w (value family):=by
   simp only [b,value_sub,value_mul,value_scale,Int.cast_natCast,log_value,hlog]
   ring
 have hb':value (subst swapYZ b)=logTorus w' (value (subst swapYZ p))*value family-
     (k:Series)*value (subst swapYZ p)*logTorus w' (value family):=by
   simp only [b,Form.sub,Form.scale,Form.constant,subst,map_zero,value_add,value_mul,value_atom_zero,
     Int.cast_natCast,swap_deriv,swap_family,← log_value,w']
   ring
 change ct (a*value (Form.mul (if i || e.2.1 != e.2.2 then Form.add b (subst swapYZ b) else b)
   (Form.pow family (3-k)))*(↑familyUnit⁻¹:Series)^4)=0
 split_ifs
 · simp only [value_mul,value_pow,value_add,mul_add,add_mul,map_add,hb,hb',← mul_assoc]
   rw [exact_pole _ _ _ (ha w) k hk,exact_pole _ _ _ (ha w') k hk,ct_logTorus,ct_logTorus,add_zero]
 · simp only [value_mul,value_pow,hb]
   have he:=congrArg ct (exact_pole (logTorus w) a (value p) (ha w) k hk)
   rw [ct_logTorus] at he
   simpa only [mul_assoc] using he
private lemma witness_bound:∀ x ∈ witnesses,x.1≤ 3:=by decide +kernel
theorem right_residue_zero (a:Series) (ha:∀ w,logTorus w a=0) :
   ct (a*value rightSide*(↑familyUnit⁻¹:Series)^4)=0:=by
 let I:Series →+ LaurentSeries ℤ:={
   toFun x:=ct ((a*2)*x*(↑familyUnit⁻¹:Series)^4)
   map_zero':=by simp
   map_add' x y:=by simp [mul_add,add_mul]
 }
 simp only [rightSide,value_scale,Int.cast_ofNat,value_sum,List.map_map,← mul_assoc]
 change I (List.map _ witnesses).sum=0
 rw [map_list_sum,List.map_map]
 apply List.sum_eq_zero
 intro y hy
 obtain ⟨⟨k,e,i,cs⟩,hx,rfl⟩:=List.mem_map.mp hy
 change ct ((a*2)*value (Form.mul (polynomialAt (Form.sub parameter (constant 3)) cs) (column k e i))*_)=0
 rw [value_mul,← mul_assoc]
 apply column_ct _ _ k (witness_bound _ hx) e i
 intro w
 have h2:logTorus w (2:Series)=0:=(logTorus w).map_natCast 2
 simp only [dMul,h2,ha,value_polynomialAt,mul_zero,add_zero]
theorem symmetrized_residue_zero :
   ct ((t:Series)^6*value (symSum thetaTarget)*(↑familyUnit⁻¹:Series)^4)=0:=by
 let a:Series:=(t:Series)^6*(↑cUnit⁻¹:Series)
 have ha (w:XYZ →+ ℤ):logTorus w a=0:=by
   have ht:logTorus w (t:Series)=0:=by
     have h:=(logTorus w).leibniz_of_mul_eq_one
       (show (t:Series)*(↑t⁻¹:Series)=1 by rw [← Units.val_mul,mul_inv_cancel,Units.val_one])
     rw [h,log_t_inv,smul_zero]
   have hc:logTorus w (↑cUnit⁻¹:Series)=0:=by
     have h:=(logTorus w).leibniz_of_mul_eq_one
       (show (↑cUnit⁻¹:Series)*(cUnit:Series)=1 by rw [← Units.val_mul,inv_mul_cancel,Units.val_one])
     rw [h,log_c,smul_zero]
   simp only [a,dMul,dPow,ht,hc,mul_zero,add_zero]
 have hr:=right_residue_zero a ha
 have he:value leftSide=value rightSide:=congrArg specialize PFCertificate.identity
 rw [←he,leftSide,value_mul,value_parameter] at hr
 have hc:(↑cUnit⁻¹:Series)*(cUnit:Series)=1:=by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 have hac:a*(cUnit:Series)=(t:Series)^6:=by
   change ((t:Series)^6*(↑cUnit⁻¹:Series))*(cUnit:Series)=_
   rw [mul_assoc,hc,mul_one]
 rwa [← mul_assoc a (cUnit:Series),hac] at hr
end A329105.CuspSeries
end
/- CuspOperator -/
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open scoped PowerSeries
private lemma coeff_lower (q:Coeff⟦X⟧) (n:ℤ) (hn:n < 0):(ins q).coeff n=0:=by
 rw [ins,HahnSeries.ofPowerSeries_apply,HahnSeries.embDomain_notin_image_support]
 rintro ⟨i,hi,he⟩
 change (i:ℤ)=n at he
 omega
private lemma coeff_iterate (q:Series) (k:ℕ) (n:ℤ) :
   ((eulerDeriv^[k] q).coeff n).coeff 0=n^k*(q.coeff n).coeff 0:=by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [Function.iterate_succ_apply']
   change ((euler (eulerDeriv^[k] q)).coeff n).coeff 0=_
   rw [coeff_euler,zsmul_eq_mul,coeff_int_mul,ih,pow_succ',mul_assoc]
lemma coeff_times_t (q:Series) (j:ℕ) (a:ℤ) (n:ℤ) :
   ((((a:Series)*(t:Series)^j*q).coeff n).coeff 0)=a*(q.coeff (n-j)).coeff 0:=by
 have ha:(a:Series)=HahnSeries.single 0 (a:Coeff) :=
   (map_intCast (HahnSeries.C:Coeff →+* Series) a).symm
 have ht:(t:Series)^j=HahnSeries.single (j:ℤ) (1:Coeff):=by
   rw [← ins_X,← map_pow]
   exact HahnSeries.ofPowerSeries_X_pow _
 rw [ha,ht,mul_assoc,HahnSeries.coeff_single_zero_mul,HahnSeries.coeff_single_mul,one_mul,coeff_int_mul]
theorem operator_constant_term (q:Coeff⟦X⟧) (n:ℕ) :
   (ct (seriesOperator (ins q))).coeff n=PowerSeries.coeff n (PeriodEquation.applyOperator (ctPS q)):=by
 simp only [coeff_ct,seriesOperator,HahnSeries.coeff_sum,map_sum,
   PeriodEquation.applyOperator,PeriodEquation.row]
 apply Finset.sum_congr rfl
 intro j _
 rw [PowerSeries.coeff_X_pow_mul']
 by_cases hj:j.val≤ n
 · rw [if_pos hj,map_sum]
   apply Finset.sum_congr rfl
   intro k _
   rw [coeff_times_t,coeff_iterate,PowerSeries.coeff_C_mul,PeriodEquation.coeff_iterate_euler,coeff_ctPS]
   have he:(n:ℤ)-(j.val:ℤ)=(↑(n-j.val):ℤ):=(Int.natCast_sub hj).symm
   rw [he,show (ins q).coeff (↑(n-j.val):ℤ)=PowerSeries.coeff (n-j.val) q from HahnSeries.ofPowerSeries_apply_coeff _ _]
   simp only [Int.cast_id]
 · rw [if_neg hj]
   apply Finset.sum_eq_zero
   intro k _
   rw [coeff_times_t,coeff_iterate,coeff_lower q _ (by omega)]
   simp
theorem period_equation_of_cusp_operator (h:ct (seriesOperator (ins psi))=0) :
   PeriodEquation.applyOperator period=0:=by
 apply PowerSeries.ext
 intro n
 rw [period,← operator_constant_term,h,HahnSeries.coeff_zero,map_zero]
theorem period_equation_of_symmetry
   (h:ct ((t:Series)^6*value (PFCertificate.symSum PFCertificate.thetaTarget)*
       (↑familyUnit⁻¹:Series)^4)=(16:ℕ) • ct (seriesOperator (ins psi))) :
   PeriodEquation.applyOperator period=0:=by
 apply period_equation_of_cusp_operator
 rw [symmetrized_residue_zero] at h
 ext1; funext n
 have he:=congrArg (HahnSeries.coeff.addMonoidHom (R:=ℤ) n) h
 rw [map_zero,map_nsmul,nsmul_eq_mul] at he
 have hn:(16:ℤ)≠0:=by decide
 exact (mul_eq_zero.mp he.symm).resolve_left hn
end A329105.CuspSeries
end
/- CuspSymmetry -/
section
namespace A329105.CuspSymmetry
open AddMonoidAlgebra CartierResidue CuspSeries PFCertificate
open PackedLaurent (Form)
open PackedLaurent.Form
open SparseLaurent (Exp paramExp)
private def error (s:Exp →+ Exp):=Form.sub (subst s family) family
private theorem equal_of_bounds (s:Exp →+ Exp) (hr:radius (error s) ≤ 4)
   (hm:mass (error s) < ((2:ℤ)^bits).natAbs) (hp:pack2 bits (error s)=0) :
   denotation (subst s family)=denotation family:=by
 rw [pack2_eq] at hp
 have hz:=zero_of_pack_zero _ (pow_ne_zero _ (by norm_num)) _ hr hm hp
 change denotation (subst s family)+(single 0 (-1):Laurent Exp)*denotation family=0 at hz
 have h:(single 0 (-1):Laurent Exp)= -1:=by rw [single_neg]; rfl
 rw [h,neg_one_mul,← sub_eq_add_neg] at hz
 exact sub_eq_zero.mp hz
private lemma flip_denotation (x y z:Bool):denotation (subst (flip x y z) family)=denotation family:=by
 cases x <;> cases y <;> cases z <;> apply equal_of_bounds <;> decide +kernel
theorem flip_family (x y z:Bool):value (subst (flip x y z) family)=value family :=
 congrArg specialize (flip_denotation x y z)
private lemma subst_logDiff (s:Exp →+ Exp) (w:Exp →+ ℤ) (g:Form) :
   subst s (logDiff (w.comp s) g)=logDiff w (subst s g):=by
 induction g with
 | atom e n => rfl
 | add g h hg hh => simp only [subst,logDiff,hg,hh]
 | mul g h hg hh => simp only [subst,logDiff,hg,hh]
private lemma logPoly_sub (u v:Exp →+ ℤ) (g:Laurent Exp) :
   logPoly (u-v) g=logPoly u g-logPoly v g:=by
 ext e
 simp [sub_mul,coeff_sub,Finsupp.sub_apply]
theorem parameter_chain_rule_shifted (s:Exp →+ Exp) (w:XYZ →+ ℤ)
   (hs:paramExp.comp s=paramExp-(w.comp xyz).comp s) (g:Form) :
   value (logDiff paramExp (subst s g)) =
     value (subst s (logDiff paramExp g))-logTorus w (value (subst s g)):=by
 rw [← subst_logDiff s paramExp,log_value,← subst_logDiff s (w.comp xyz),hs]
 simp only [value,denote_subst,denote_logDiff,logPoly_sub,map_sub]
private noncomputable def factor:Series:=(4-(cUnit:Series))*(↑cUnit⁻¹:Series)
private lemma log_factor (w:XYZ →+ ℤ):logTorus w factor=0:=by
 have h:logTorus w (↑cUnit⁻¹:Series)=0:=by
   rw [(logTorus w).leibniz_of_mul_eq_one
     (show (↑cUnit⁻¹:Series)*(cUnit:Series)=1 by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]),log_c,smul_zero]
 have h4:logTorus w (4:Series)=0:=(logTorus w).map_natCast 4
 simp only [factor,Derivation.leibniz,smul_eq_mul,h,h4,map_sub,log_c,mul_zero,add_zero,sub_zero]
noncomputable def transformedEuler (w:XYZ →+ ℤ):Derivation ℤ Series Series :=
 eulerDeriv+factor • logTorus w
theorem transformedEuler_value (s:Exp →+ Exp) (w:XYZ →+ ℤ)
   (hs:paramExp.comp s=paramExp-(w.comp xyz).comp s) (g:Form) :
   transformedEuler w (value (subst s g))=factor*value (subst s (logDiff paramExp g)):=by
 simp only [transformedEuler,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,
   euler_value,parameter_chain_rule_shifted s w hs,factor]
 ring
@[simp] private lemma val_mul_subst (s:Exp →+ Exp) (g h:Form) :
   value (subst s (Form.mul g h))=value (subst s g)*value (subst s h):=by
 rw [subst,value_mul]
@[simp] private lemma val_constant_subst (s:Exp →+ Exp) (n:ℤ) :
   value (subst s (Form.constant n))=(n:Series):=by
 rw [Form.constant,subst,map_zero]
 exact value_constant n
@[simp] private lemma val_scale_subst (s:Exp →+ Exp) (n:ℤ) (g:Form) :
   value (subst s (Form.scale n g))=(n:Series)*value (subst s g):=by
 simp only [Form.scale,val_mul_subst,val_constant_subst]
@[simp] private lemma val_sub_subst (s:Exp →+ Exp) (g h:Form) :
   value (subst s (Form.sub g h))=value (subst s g)-value (subst s h):=by
 simp only [Form.sub,subst,value_add,val_scale_subst]
 ring
@[simp] private lemma val_pow_subst (s:Exp →+ Exp) (g:Form) (k:ℕ) :
   value (subst s (Form.pow g k))=value (subst s g)^k:=by
 induction k with
 | zero => simp [Form.pow]
 | succ k ih => simp only [Form.pow,val_mul_subst,ih,pow_succ']
private lemma val_param_subst (s:Exp →+ Exp) (hs:∀ j:ℤ,s (0,0,0,j)=(0,0,0,j)) :
   value (subst s parameter)=(cUnit:Series):=by
 rw [show subst s parameter=parameter by simp only [parameter,subst,hs],value_parameter]
private lemma val_deriv_subst (s:Exp →+ Exp) (hs:∀ j:ℤ,s (0,0,0,j)=(0,0,0,j)) (g:Form) :
   value (subst s (derivParam g))=(↑cUnit⁻¹:Series)*value (subst s (logDiff paramExp g)):=by
 have ho:(single ((0,0,0):XYZ) (1:ℤ):Coeff)=1:=rfl
 have hc:=map_one (HahnSeries.C:Coeff →+* Series)
 simp only [derivParam,subst,hs,value_mul,atom_value,Int.cast_one,one_mul,zpow_neg_one,ho,hc]
private lemma dMul (D:Derivation ℤ Series Series) (a b:Series):D (a*b)=a*D b+b*D a:=by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dPow (D:Derivation ℤ Series Series) (a:Series) (n:ℕ) :
   D (a^n)=(n:Series)*a^(n-1)*D a:=by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
theorem transformed_numerator (s:Exp →+ Exp) (w:XYZ →+ ℤ)
   (hs:paramExp.comp s=paramExp-(w.comp xyz).comp s)
   (hc:∀ j:ℤ,s (0,0,0,j)=(0,0,0,j))
   (hf:value (subst s family)=value family) (n:ℕ) :
   value (subst s (thetaNumerator n))=value family^(n+1)*((transformedEuler w)^[n] (ins psi)):=by
 have hl:value (subst s lambda)=value lambda:=by
   simp only [lambda,val_mul_subst,val_pow_subst,val_sub_subst,val_param_subst s hc,val_constant_subst,
     value_mul,value_pow,value_sub,value_parameter,value_constant]
 induction n with
 | zero =>
   simp only [thetaNumerator,val_scale_subst,hl,Nat.zero_add,pow_one,Function.iterate_zero_apply]
   linear_combination -psi_matches_certificate
 | succ n ih =>
   have h₀ (g:Form):(4-(cUnit:Series))*value (subst s (derivParam g)) =
       transformedEuler w (value (subst s g)):=by
     rw [val_deriv_subst s hc,transformedEuler_value s w hs,factor,mul_assoc]
   simp only [thetaNumerator,val_mul_subst,val_sub_subst,val_constant_subst,
     val_param_subst s hc,val_scale_subst,Int.cast_ofNat]
   push_cast
   calc
     _=transformedEuler w (value (subst s (thetaNumerator n)))*value family-
         ((n:Series)+1)*value (subst s (thetaNumerator n))*transformedEuler w (value family):=by
       rw [←hf]
       linear_combination value (subst s family)*h₀ (thetaNumerator n) -
         ((n:Series)+1)*value (subst s (thetaNumerator n))*h₀ family
     _=_:=by
       rw [ih,dMul,dPow,Nat.add_sub_cancel,Function.iterate_succ_apply',pow_succ (value family) (n+1)]
       push_cast
       ring
@[simp] theorem ct_euler_coeff (s:Series) (n:ℤ) :
   (ct (eulerDeriv s)).coeff n=n*(ct s).coeff n:=by
 change ((euler s).coeff n).coeff 0=n*(s.coeff n).coeff 0
 rw [coeff_euler,zsmul_eq_mul,coeff_int_mul]
theorem ct_iterate_transformed (w:XYZ →+ ℤ) (r:ℕ) (g:Series) :
   ct (((transformedEuler w)^[r]) g)=ct (eulerDeriv^[r] g):=by
 have hz (q:Series):ct (factor*logTorus w q)=0:=by
   have h:=(logTorus w).leibniz factor q
   rw [log_factor,smul_zero,add_zero,smul_eq_mul] at h
   rw [←h,ct_logTorus]
 induction r with
 | zero => rfl
 | succ r ih =>
   rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
   ext1; funext n
   simp only [transformedEuler,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,
     map_add,hz,add_zero,ct_euler_coeff]
   exact congrArg (fun q:LaurentSeries ℤ => n*q.coeff n) ih
private lemma subst_comp (s u:Exp →+ Exp) (g:Form):subst s (subst u g)=subst (s.comp u) g:=by
 induction g with
 | atom e n => rfl
 | add g h hg hh => simp only [subst,hg,hh]
 | mul g h hg hh => simp only [subst,hg,hh]
private lemma val_sum_subst (s:Exp →+ Exp) (gs:List Form) :
   value (subst s (Form.sum gs))=(gs.map fun g=>value (subst s g)).sum:=by
 induction gs with
 | nil => simp [Form.sum]
 | cons g gs ih =>
   change value (Form.add (subst s g) (subst s (Form.sum gs)))=_
   rw [value_add,ih,List.map_cons,List.sum_cons]
private lemma transformed_term (s:Exp →+ Exp) (w:XYZ →+ ℤ)
   (hs:paramExp.comp s=paramExp-(w.comp xyz).comp s)
   (hc:∀ j:ℤ,s (0,0,0,j)=(0,0,0,j))
   (hf:value (subst s family)=value family) :
   ct ((t:Series)^6*value (subst s thetaTarget)*(↑familyUnit⁻¹:Series)^4) =
     ct (seriesOperator (ins psi)):=by
 have h₀ (j:Fin 7):(t:Series)^6*((cUnit:Series)-4)^(6-j.val)=(t:Series)^j.val:=by
   have hj:j.val≤ 6:=by omega
   rw [show (6:ℕ)=j.val+(6-j.val) by omega,pow_add,
     show j.val+(6-j.val)-j.val=6-j.val by omega,mul_assoc,←mul_pow,tc4,one_pow,mul_one]
 have huv:value family*(↑familyUnit⁻¹:Series)=1:=by
   rw [← familyUnit_val,← Units.val_mul,mul_inv_cancel,Units.val_one]
 have h₁ (k:Fin 4):value family^(k.val+1)*value family^(3-k.val)*(↑familyUnit⁻¹:Series)^4=1:=by
   rw [← pow_add,show k.val+1+(3-k.val)=4 by omega,←mul_pow,huv,one_pow]
 ext1; funext n
 simp only [coeff_ct,thetaTarget,val_sum_subst,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
   seriesOperator,Finset.mul_sum,Finset.sum_mul,HahnSeries.coeff_sum,map_sum]
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro k _
 split_ifs with h
 · simp [h]
 · simp only [val_scale_subst,val_mul_subst,val_pow_subst,val_param_subst s hc,val_sub_subst,val_constant_subst,Int.cast_ofNat,
     hf,transformed_numerator s w hs hc hf]
   have he:(t:Series)^6*((PeriodEquation.operator j k:Series)*
       (value family^(k.val+1)*((transformedEuler w)^[k.val] (ins psi))*value family^(3-k.val)*
         ((cUnit:Series)-4)^(6-j.val)))*(↑familyUnit⁻¹:Series)^4 =
       (PeriodEquation.operator j k:Series)*(t:Series)^j.val*((transformedEuler w)^[k.val] (ins psi)):=by
     calc
       _=((t:Series)^6*((cUnit:Series)-4)^(6-j.val)) *
           (value family^(k.val+1)*value family^(3-k.val)*(↑familyUnit⁻¹:Series)^4) *
           ((PeriodEquation.operator j k:Series)*((transformedEuler w)^[k.val] (ins psi))):=by ring
       _=_:=by rw [h₀,h₁]; ring
   rw [he,coeff_times_t,coeff_times_t]
   exact congrArg (fun q:LaurentSeries ℤ => PeriodEquation.operator j k*q.coeff (n-j.val))
     (ct_iterate_transformed w k.val (ins psi))
private lemma transformed_term_concrete (sw x y z:Bool) :
   ct ((t:Series)^6*value (subst (if sw then swapYZ.comp (flip x y z) else flip x y z) thetaTarget)*
       (↑familyUnit⁻¹:Series)^4)=ct (seriesOperator (ins psi)):=by
 let w:=(if y then (if sw then CartierResidue.zExp else CartierResidue.yExp) else 0)+
   (if z then (if sw then CartierResidue.yExp else CartierResidue.zExp) else 0)
 apply transformed_term _ w
 · ext e
   cases sw <;> cases y <;> cases z <;>
     simp [w,paramExp,PFCertificate.flip,sg,swapYZ,xyz,CartierResidue.yExp,CartierResidue.zExp,sub_eq_add_neg,add_assoc] <;> ring
 · intro j
   cases sw <;> cases x <;> cases y <;> cases z <;> simp [PFCertificate.flip,sg,swapYZ]
 · cases sw
   · exact flip_family x y z
   · change value (subst (swapYZ.comp (flip x y z)) family)=value family
     rw [← subst_comp]
     apply congrArg specialize
     rw [denote_subst,flip_denotation x y z,← denote_subst]
     apply equal_of_bounds <;> decide +kernel
theorem period_equation:PeriodEquation.applyOperator period=0:=by
 apply period_equation_of_symmetry
 let M:Series →+ LaurentSeries ℤ:={
   toFun x:=ct ((t:Series)^6*x*(↑familyUnit⁻¹:Series)^4)
   map_zero':=by simp
   map_add' x y:=by simp [mul_add,add_mul]
 }
 change M (value (symSum thetaTarget))=_
 simp only [symSum,value_add,map_add,value_sum,val_sum_subst,map_list_sum,List.map_map]
 have h (sw x y z:Bool):M (value (subst (if sw then swapYZ.comp (flip x y z) else flip x y z) thetaTarget))=
     ct (seriesOperator (ins psi)):=transformed_term_concrete sw x y z
 have h₀ (x y z:Bool):=h false x y z
 have h₁ (x y z:Bool):=h true x y z
 simp only [Bool.false_eq_true,if_false] at h₀
 simp only [if_true] at h₁
 simp only [Function.comp_apply,subst_comp,h₀,h₁,signs,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
   List.nil_append,List.cons_append,List.append_nil,List.sum_cons,List.sum_nil]
 abel
end A329105.CuspSymmetry
end
/- OrdinaryRatios -/
section
namespace A329105.OrdinaryRatios
open scoped BigOperators
variable {R:Type*} [CommRing R]
def twist (σ:R →+* R):ℕ → R →+* R
 | 0 => RingHom.id R
 | i+1 => σ.comp (twist σ i)
@[simp] lemma twist_zero (σ:R →+* R) (x:R):twist σ 0 x=x:=rfl
@[simp] lemma twist_succ (σ:R →+* R) (i:ℕ) (x:R) :
   twist σ (i+1) x=σ (twist σ i x):=rfl
private lemma ratios_map_dvd {S:Type*} [CommRing S] {x y:R}
   (σ:R →+* S) (h:x ∣ y):σ x ∣ σ y:=by
 obtain ⟨z,hz⟩:=h
 exact ⟨σ z,by rw [hz,map_mul]⟩
private lemma twist_dvd (q:R) (σ:R →+* R) (hq:σ q=q)
   {r:ℕ} {x:R} (hd:q^r ∣ x):q^r ∣ σ x:=by
 simpa only [map_pow,hq] using ratios_map_dvd σ hd
lemma telescope (q:R) (σ:R →+* R) (hq:σ q=q) (X:ℕ → R)
   (n m:ℕ) (hm:m≤ n)
   (h:∀ k,0 < k → k≤ n → q^k ∣ X k-σ (X (k-1))) :
   q^(m+1) ∣ X n-twist σ (n-m) (X m):=by
 induction n with
 | zero =>
   have hm':m=0:=by omega
   simp [hm']
 | succ n ih =>
   by_cases he:m=n+1
   · simp [he]
   have hmn:m≤ n:=by omega
   have h₁:=(pow_dvd_pow q (show m+1 ≤ n+1 by omega)).trans (h (n+1) (by omega) (by omega))
   have h₂:=twist_dvd q σ hq (ih hmn (fun k hk hkn => h k hk (by omega)))
   rw [map_sub] at h₂
   rw [show n+1-m=(n-m)+1 by omega,twist_succ]
   convert dvd_add h₁ h₂ using 1
   simp only [Nat.add_sub_cancel]
   ring
theorem normalized_step (q:R) (σ:R →+* R) (hq:σ q=q)
   (U A B V:ℕ → R) (hV:∀ n,A n*V n=1)
   (hU:∀ j,q^j ∣ U j)
   (hA:∀ n > 0,A n=∑ j ∈ Finset.range n,U j*twist σ (j+1) (A (n-1-j)))
   (hB:∀ n > 0,q^n ∣ B n - ∑ j ∈ Finset.range n,U j*twist σ (j+1) (B (n-1-j))) :
   ∀ n > 0,q^n ∣ V n*B n - σ (V (n-1)*B (n-1)):=by
 let X:=fun n => V n*B n
 have hX:∀ n,A n*X n=B n:=fun n => by rw [show X n=V n*B n from rfl,← mul_assoc,hV,one_mul]
 change ∀ n > 0,q^n ∣ X n - σ (X (n-1))
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro hn
   have hsum:q^n ∣ ∑ j ∈ Finset.range n,
       U j*(twist σ (j+1) (A (n-1-j))*(twist σ (j+1) (X (n-1-j))-σ (X (n-1)))):=by
     apply Finset.dvd_sum
     intro j hj
     have hjn:=Finset.mem_range.mp hj
     by_cases hj0:j=0
     · simp [hj0]
     have hk:=telescope q σ hq X (n-1) (n-1-j) (Nat.sub_le ..)
       (fun k hk hkn => ih k (by omega) hk)
     rw [show n-1-(n-1-j)=j by omega] at hk
     have hd:=twist_dvd q σ hq hk
     rw [map_sub] at hd
     have hd':q^(n-j) ∣ (twist σ (j+1) (X (n-1-j))-σ (X (n-1))):=by
       rw [show n-j=n-1-j+1 by omega,twist_succ,← neg_sub]
       exact dvd_neg.mpr hd
     have hh:=mul_dvd_mul (hU j) (dvd_mul_of_dvd_right hd' (twist σ (j+1) (A (n-1-j))))
     rwa [← pow_add,show j+(n-j)=n by omega] at hh
   have heq:A n*(X n-σ (X (n-1))) =
       (B n-∑ j ∈ Finset.range n,U j*twist σ (j+1) (B (n-1-j))) +
         ∑ j ∈ Finset.range n,U j*(twist σ (j+1) (A (n-1-j)) *
           (twist σ (j+1) (X (n-1-j))-σ (X (n-1)))):=by
     have hs:(∑ j ∈ Finset.range n,U j*(twist σ (j+1) (A (n-1-j)) *
         (twist σ (j+1) (X (n-1-j))-σ (X (n-1))))) =
         (∑ j ∈ Finset.range n,U j*twist σ (j+1) (B (n-1-j))) - A n*σ (X (n-1)):=by
       rw [hA n hn,Finset.sum_mul,← Finset.sum_sub_distrib]
       apply Finset.sum_congr rfl
       intro j _
       have ht:twist σ (j+1) (B (n-1-j)) =
           twist σ (j+1) (A (n-1-j))*twist σ (j+1) (X (n-1-j)) :=
         (congrArg (twist σ (j+1)) (hX _)).symm.trans (map_mul _ _ _)
       rw [ht]
       ring
     rw [hs,mul_sub,hX]
     abel
   have hh:=dvd_add (hB n hn) hsum
   rw [← heq] at hh
   have hh':=dvd_mul_of_dvd_right hh (V n)
   rwa [mul_left_comm,← mul_assoc,hV n,one_mul] at hh'
variable [Algebra ℤ R]
variable (D:Derivation ℤ R R)
private lemma deriv_mul (x y:R):D (x*y)=x*D y+y*D x:=by
 simpa only [smul_eq_mul] using D.leibniz x y
private lemma deriv_dvd (q x:R) (hq:D q=0) (n:ℕ) (hd:q^n ∣ x):q^n ∣ D x:=by
 obtain ⟨z,hz⟩:=hd
 rw [hz,deriv_mul,D.leibniz_pow,hq,smul_zero,smul_zero,mul_zero,add_zero]
 exact dvd_mul_right _ _
theorem derivative_ratio (q:R) (σ:R →+* R) (hq:σ q=q) (hDq:D q=0)
   (κ:R) (hκ:q ∣ κ) (hDσ:∀ x,D (σ x)=κ*σ (D x))
   (X:ℕ → R) (hX:∀ n > 0,q^n ∣ X n-σ (X (n-1))) :
   ∀ n,q^n ∣ D (X n):=by
 intro n
 induction n with
 | zero => simp
 | succ n ih =>
   have h₁:=deriv_dvd D q _ hDq (n+1) (hX (n+1) (Nat.succ_pos n))
   rw [map_sub,hDσ,Nat.add_sub_cancel] at h₁
   have h₂:q^(n+1) ∣ κ*σ (D (X n)):=by
     rw [pow_succ']
     exact mul_dvd_mul hκ (twist_dvd q σ hq ih)
   simpa only [sub_add_cancel] using dvd_add h₁ h₂
theorem derivative_of_moments (q:R) (σ:R →+* R) (hq:σ q=q) (hDq:D q=0)
   (κ:R) (hκ:q ∣ κ) (hDσ:∀ x,D (σ x)=κ*σ (D x))
   (U A B V:ℕ → R) (hV:∀ n,A n*V n=1) (hU:∀ j,q^j ∣ U j)
   (hA:∀ n > 0,A n=∑ j ∈ Finset.range n,U j*twist σ (j+1) (A (n-1-j)))
   (hB:∀ n > 0,q^n ∣ B n - ∑ j ∈ Finset.range n,U j*twist σ (j+1) (B (n-1-j))) (n:ℕ) :
   q^n ∣ D (B n)-(D (A n)*V n)*B n:=by
 have hX:A n*(V n*B n)=B n:=by rw [← mul_assoc,hV,one_mul]
 have hd:=derivative_ratio D q σ hq hDq κ hκ hDσ (fun k => V k*B k)
   (normalized_step q σ hq U A B V hV hU hA hB) n
 have h:=congrArg D hX
 rw [deriv_mul] at h
 rw [← h]
 convert dvd_mul_of_dvd_right hd (A n) using 1
 ring
theorem pure_connection_step (q:R) (σ:R →+* R) (hq:σ q=q) (hDq:D q=0)
   (κ:R) (hκ:q ∣ κ) (hDσ:∀ x,D (σ x)=κ*σ (D x))
   (U A V:ℕ → R) (hV:∀ n,A n*V n=1) (hU:∀ j,q^j ∣ U j)
   (hA:∀ n > 0,A n=∑ j ∈ Finset.range n,U j*twist σ (j+1) (A (n-1-j))) (n:ℕ) :
   q^n ∣ D (A (n+1))*V (n+1)-D (A n)*V n:=by
 have hB (k:ℕ) (_:0 < k):q^k ∣ A (k+1) -
     ∑ j ∈ Finset.range k,U j*twist σ (j+1) (A ((k-1-j)+1)):=by
   have hsum:(∑ j ∈ Finset.range k,U j*twist σ (j+1) (A ((k-1-j)+1))) =
       ∑ j ∈ Finset.range k,U j*twist σ (j+1) (A (k-j)):=by
     apply Finset.sum_congr rfl
     intro j hj
     have hjk:=Finset.mem_range.mp hj
     rw [show (k-1-j)+1=k-j by omega]
   rw [hsum,hA (k+1) (by omega),Finset.sum_range_succ,Nat.add_sub_cancel,add_sub_cancel_left]
   exact dvd_mul_of_dvd_left (hU _) _
 have hh:=derivative_of_moments D q σ hq hDq κ hκ hDσ U A (fun k => A (k+1)) V hV hU hA hB n
 have hz:=dvd_mul_of_dvd_left hh (V (n+1))
 rw [sub_mul,mul_assoc,hV,mul_one] at hz
 exact hz
end A329105.OrdinaryRatios
end
/- PaddedBlocks -/
section
namespace A329105.PaddedBlocks
open OrdinaryRatios (twist telescope)
open scoped BigOperators
variable {R:Type*} [CommRing R]
def digits (Q:ℕ → R):ℕ → R
 | 0 => 1
 | n+1 => digits Q n*Q n
def block (σ:R →+* R) (Q:ℕ → R) (n:ℕ):R :=
 digits Q (n+1) - ∑ j ∈ Finset.range n,
   if hj:j < n then block σ Q j*twist σ (j+1) (digits Q (n-j)) else 0
termination_by n
decreasing_by omega
private theorem cut (σ:R →+* R) (Q:ℕ → R) (n:ℕ) :
   ∑ j ∈ Finset.range n,(if _hj:j < n then block σ Q j*twist σ (j+1) (digits Q (n-j)) else 0) =
     ∑ j ∈ Finset.range n,block σ Q j*twist σ (j+1) (digits Q (n-j)):=by
 apply Finset.sum_congr rfl
 intro j hj
 rw [dif_pos (Finset.mem_range.mp hj)]
theorem block_eq (σ:R →+* R) (Q:ℕ → R) (n:ℕ) :
   block σ Q n=digits Q (n+1) - ∑ j ∈ Finset.range n,
     block σ Q j*twist σ (j+1) (digits Q (n-j)):=by
 rw [block.eq_1,cut]
theorem digits_cut (σ:R →+* R) (Q:ℕ → R) (n:ℕ) (hn:0 < n) :
   digits Q n=∑ j ∈ Finset.range n,block σ Q j*twist σ (j+1) (digits Q (n-1-j)):=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
 rw [Finset.sum_range_succ]
 simp only [Nat.succ_sub_one,Nat.sub_self,digits.eq_1,map_one,mul_one]
 rw [block_eq]
 ring
theorem block_step (σ:R →+* R) (Q:ℕ → R) (n:ℕ) (hn:0 < n) :
   block σ Q n=∑ j ∈ Finset.range n,
     block σ Q j*twist σ (j+1) (digits Q (n-1-j)) *
       (Q n - twist σ (j+1) (Q (n-1-j))):=by
 rw [block_eq,digits,digits_cut σ Q n hn,Finset.sum_mul,← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro j hj
 have h:=Finset.mem_range.mp hj
 have hn':digits Q (n-j)=digits Q (n-1-j)*Q (n-1-j):=by
   rw [show n-j=(n-1-j)+1 by omega,digits]
 rw [hn',map_mul]
 ring
theorem block_precision (q:R) (σ:R →+* R) (hq:σ q=q) (Q:ℕ → R)
   (hQ:∀ n > 0,q^n ∣ Q n - σ (Q (n-1))) (n:ℕ):q^n ∣ block σ Q n:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn:n=0
   · simp [hn]
   rw [block_step σ Q n (Nat.pos_of_ne_zero hn)]
   apply Finset.dvd_sum
   intro j hj
   have hjn:=Finset.mem_range.mp hj
   have hd:=telescope q σ hq Q n (n-1-j) (by omega) (fun k hk _ => hQ k hk)
   rw [show n - (n-1-j)=j+1 by omega,show n-1-j+1=n-j by omega] at hd
   have hp:=mul_dvd_mul (dvd_mul_of_dvd_left (ih j hjn) (twist σ (j+1) (digits Q (n-1-j)))) hd
   rwa [← pow_add,show j+(n-j)=n by omega] at hp
theorem padded_precision (q:R) (σ:R →+* R) (hq:σ q=q) (Q T:ℕ → R)
   (hQ:∀ n > 0,q^n ∣ Q n - σ (Q (n-1)))
   (hT:∀ n > 0,q^n ∣ T n - σ (T (n-1))) (n:ℕ) (hn:0 < n) :
   q^n ∣ digits Q n*T n - ∑ j ∈ Finset.range n,block σ Q j *
     twist σ (j+1) (digits Q (n-1-j)*T (n-1-j)):=by
 rw [digits_cut σ Q n hn,Finset.sum_mul,← Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro j hj
 have hjn:=Finset.mem_range.mp hj
 rw [map_mul,← mul_assoc,← mul_sub]
 have hd:=telescope q σ hq T n (n-1-j) (by omega) (fun k hk _ => hT k hk)
 rw [show n - (n-1-j)=j+1 by omega,show n-1-j+1=n-j by omega] at hd
 have hp:=mul_dvd_mul (dvd_mul_of_dvd_left (block_precision q σ hq Q hQ j) (twist σ (j+1) (digits Q (n-1-j)))) hd
 rwa [← pow_add,show j+(n-j)=n by omega] at hp
theorem raise_precision (p:ℕ) (hp:p.Prime) (x y:R) (r:ℕ) (hr:0 < r)
   (h:(p:R)^r ∣ x-y):(p:R)^(r+1) ∣ x^p-y^p:=by
 have h₁:(p:R)^(r+1) ∣ (x-y)^p:=by
   apply (pow_dvd_pow (p:R) (show r+1≤ r*p by have:=hp.two_le; nlinarith)).trans
   rw [pow_mul]
   exact pow_dvd_pow_of_dvd h p
 have h₂:(p:R)^(r+1) ∣ (p:R)*(x-y):=by
   rw [pow_succ']
   exact mul_dvd_mul_left _ h
 have he:=hp.dvd_add_pow_sub_pow_of_dvd (x-y) y h₁ h₂
 rwa [sub_add_cancel] at he
theorem power_precision (p:ℕ) (hp:p.Prime) (σ:R →+* R) (g:R)
   (hg:(p:R) ∣ g^p-σ g) (n:ℕ) (hn:0 < n) :
   (p:R)^n ∣ g^(p^n)-σ (g^(p^(n-1))):=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
 simp only [Nat.succ_sub_one]
 induction k with
 | zero => simpa using hg
 | succ k ih =>
   have he (j:ℕ):g^(p^(j+1))=(g^(p^j))^p:=by rw [pow_succ p j,pow_mul]
   change (p:R)^((k+1)+1) ∣ g^(p^((k+1)+1))-σ (g^(p^(k+1)))
   have h:=raise_precision p hp _ _ (k+1) (by omega) (ih (Nat.succ_pos k))
   rwa [← he (k+1),← map_pow,← he k] at h
lemma mul_sub_one (a b:ℕ) (ha:1≤ a) (hb:1≤ b):(a-1)+(b-1)*a=a*b-1:=by
 have hle:a≤ a*b:=by simpa only [mul_one] using Nat.mul_le_mul_left a hb
 rw [Nat.sub_mul,one_mul,Nat.mul_comm b a]
 omega
theorem digits_powers (p:ℕ) (hp:0 < p) (f:R) (n:ℕ) :
   digits (fun j => (f^(p-1))^(p^j)) n=f^(p^n-1):=by
 induction n with
 | zero => simp [digits]
 | succ n ih =>
   rw [digits,ih,← pow_mul,← pow_add,pow_succ]
   rw [mul_sub_one _ _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n (Nat.ne_of_gt hp))) hp]
theorem append_powers (p:ℕ) (hp:0 < p) (f:R) (m n:ℕ) (hm:0 < m) :
   digits (fun j => (f^(p-1))^(p^j)) n*((f^(m-1))^(p^n))=f^(p^n*m-1):=by
 rw [digits_powers p hp,← pow_mul,← pow_add,
   mul_sub_one _ _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n (Nat.ne_of_gt hp))) hm]
end A329105.PaddedBlocks
end
/- CuspPrecision -/
section
namespace A329105.CuspPrecision
open PowerSeries
open scoped PowerSeries
variable {R:Type*} [CommRing R]
private lemma first_precision (p:ℕ) (hp:p.Prime) (x:R) (n:ℕ) :
   (p:R) ∣ x^(p^n)-1-(x-1)^(p^n):=by
 obtain ⟨z,hz⟩:=exists_add_pow_prime_pow_eq hp (x-1) (1:R) n
 rw [sub_add_cancel,one_pow,mul_one] at hz
 exact ⟨(x-1)*z,by linear_combination hz⟩
private lemma raise_precision (p:ℕ) (hp:p.Prime) (x:R) (r:ℕ) (hr:0 < r)
   (h:(p:R)^r ∣ x-1):(p:R)^(r+1) ∣ x^p-1:=by
 have h₁:(p:R)^(r+1) ∣ (x-1)^p:=by
   apply (pow_dvd_pow (p:R) (show r+1≤ r*p by have:=hp.two_le; nlinarith)).trans
   rw [pow_mul]
   exact pow_dvd_pow_of_dvd h p
 have h₂:(p:R)^(r+1) ∣ (p:R)*(x-1):=by
   rw [pow_succ']
   exact mul_dvd_mul_left _ h
 have he:=hp.dvd_add_pow_sub_pow_of_dvd (x-1) (1:R) h₁ h₂
 rwa [sub_add_cancel,one_pow] at he
theorem nilpotent_precision (p:ℕ) (hp:p.Prime) (x t:R) (d:ℕ)
   (ht:t^(d+1)=0) (hx:t ∣ x-1) (h:ℕ):(p:R)^h ∣ x^(p^(d+h))-1:=by
 have hbound:d+1 ≤ p^d:=by
   clear ht
   induction d with
   | zero => simp
   | succ d ih =>
     rw [pow_succ]
     have:=hp.two_le
     nlinarith
 have hzero:(x-1)^(p^d)=0:=by
   obtain ⟨u,hu⟩:=hx
   rw [hu,mul_pow,← Nat.add_sub_of_le hbound,pow_add,ht,zero_mul,zero_mul]
 have hone:=first_precision p hp x d
 rw [hzero,sub_zero] at hone
 cases h with
 | zero => simp
 | succ h =>
   induction h with
   | zero =>
     rw [pow_one,Nat.zero_add,pow_succ,pow_mul]
     exact hone.trans (by simpa only [one_pow] using sub_dvd_pow_sub_pow (x^(p^d)) (1:R) p)
   | succ h ih =>
     rw [show d+(h+1+1)=(d+(h+1))+1 by omega,pow_succ p,pow_mul]
     exact raise_precision p hp _ _ (by omega) ih
theorem coeff_power_precision (p:ℕ) (hp:p.Prime) (f psi:R⟦X⟧)
   (h₀:constantCoeff f=1) (d h:ℕ) :
   (p:R)^h ∣ coeff d ((f^(p^(d+h))-1)*psi):=by
 let I:=Ideal.span ({(X:R⟦X⟧)^(d+1)}:Set (R⟦X⟧))
 let q:=Ideal.Quotient.mk I
 have ht:(q X)^(d+1)=0:=by
   rw [← map_pow]
   exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
 have hx:(X:R⟦X⟧) ∣ f-1:=by
   rw [X_dvd_iff,map_sub,h₀,map_one,sub_self]
 have hqx:q X ∣ q f-1:=by simpa only [map_sub,map_one] using map_dvd q hx
 obtain ⟨v,hv⟩:=nilpotent_precision p hp (q f) (q X) d ht hqx h
 obtain ⟨u,rfl⟩:=Ideal.Quotient.mk_surjective v
 change q f^(p^(d+h))-1=(p:_)^h*q u at hv
 have hmem:f^(p^(d+h))-1-(↑p:R⟦X⟧)^h*u ∈ I:=by
   apply Ideal.Quotient.eq_zero_iff_mem.mp
   change q _=0
   simp only [map_sub,map_pow,map_one,map_mul,map_natCast,hv,sub_self]
 obtain ⟨w,hw⟩:=Ideal.mem_span_singleton.mp hmem
 have hf:(f^(p^(d+h))-1)*psi=(↑p:R⟦X⟧)^h*(u*psi)+X^(d+1)*(w*psi):=by
   linear_combination psi*hw
 rw [hf,map_add,coeff_X_pow_mul',if_neg (by omega),add_zero]
 rw [← map_natCast C,← map_pow,coeff_C_mul]
 exact dvd_mul_right _ _
open CuspSeries CartierResidue
noncomputable def cuspMoment (n:ℕ):ℤ⟦X⟧:=ctPS (f^(n-1))
theorem cuspMoment_approx (p:ℕ) (hp:p.Prime) (d h:ℕ) :
   (p:ℤ)^h ∣ coeff d (cuspMoment (p^(d+h)))-coeff d period:=by
 have hn:1≤ p^(d+h):=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
 have hf:f^(p^(d+h))=f^(p^(d+h)-1)*f:=by
   rw [← pow_succ,Nat.sub_add_cancel hn]
 have hdiv:=coeff_power_precision p hp f psi f_constant d h
 rw [sub_mul,one_mul,hf,mul_assoc,f_mul_psi,mul_one,map_sub] at hdiv
 obtain ⟨z,hz⟩:=hdiv
 have he:=congrArg (fun q:Coeff => q.coeff 0) hz
 simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at he
 rw [show (p:Coeff)^h=(↑((p:ℤ)^h):Coeff) by push_cast; rfl,coeff_int_mul] at he
 exact ⟨z.coeff 0,by simpa only [cuspMoment,period,coeff_ctPS] using he⟩
theorem cuspMoment_approx_ge (p:ℕ) (hp:p.Prime) (d h n:ℕ) (hn:d+h≤ n) :
   (p:ℤ)^h ∣ coeff d (cuspMoment (p^n))-coeff d period:=by
 have hd:d+(n-d)=n:=by omega
 rw [←hd]
 exact (pow_dvd_pow (p:ℤ) (by omega:h≤ n-d)).trans (cuspMoment_approx p hp d (n-d))
end A329105.CuspPrecision
end
/- CartierAction -/
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
noncomputable def dilate {R:Type*} [CommSemiring R] (p:ℕ) :
   AddMonoidAlgebra R G →+* AddMonoidAlgebra R G :=
 AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom p)
def select (p:ℕ) (v:G → ℤ) (e:G):ℤ:=v (p • e)
theorem cartierCondition_iff_select (p r:ℕ) (W:XYZ → ℤ) :
   CartierCondition p r W ↔ ∀ s ≤ r, ∀ e:XYZ,(p:ℤ)^s ∣ select (p^s) W e:=by
 constructor
 · intro h s hs e
   apply h s hs (p^s • e)
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.1
     simp
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.2.1
     simp
   · change (p:ℤ)^s ∣ (p^s:ℕ) • e.2.2
     simp
 · intro h s hs e hx hy hz
   obtain ⟨x,hx⟩:=hx
   obtain ⟨y,hy⟩:=hy
   obtain ⟨z,hz⟩:=hz
   have he:e=(p^s:ℕ) • (x,y,z):=by
     apply Prod.ext
     · change e.1=(p^s:ℕ) • x
       simpa only [nsmul_eq_mul,Nat.cast_pow] using hx
     · apply Prod.ext
       · change e.2.1=(p^s:ℕ) • y
         simpa only [nsmul_eq_mul,Nat.cast_pow] using hy
       · change e.2.2=(p^s:ℕ) • z
         simpa only [nsmul_eq_mul,Nat.cast_pow] using hz
   rw [he]
   exact h s hs (x,y,z)
lemma select_act (p:ℕ) (f:Laurent G) (v:G → ℤ) (e:G) :
   select p (act (dilate p f) v) e=act f (select p v) e:=by
 induction f using induction_single_add with
 | hs a c => simp [dilate,mapDomain_single,select,smul_sub]
 | ha f g hf hg => simp only [map_add,select,act_add] at hf hg ⊢; rw [hf,hg]
lemma dilate_frobenius_zmod (p:ℕ) [Fact p.Prime] (f:Laurent G) :
   AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (f^p) =
     AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (dilate p f):=by
 have:CharP (AddMonoidAlgebra (ZMod p) G) p :=
   charP_of_injective_algebraMap' (ZMod p) p
 induction f using induction_single_add with
 | hs a c => simp [dilate,mapDomain_single,single_pow,ZMod.pow_card]
 | ha f g hf hg =>
   simp only [map_add,map_pow] at hf hg ⊢
   rw [add_pow_char,hf,hg]
lemma dvd_frobenius_coeff (p:ℕ) (hp:p.Prime) (f:Laurent G) (e:G) :
   (p:ℤ) ∣ (dilate p f - f^p).coeff e:=by
 have:Fact p.Prime:=⟨hp⟩
 have he:=congrArg (fun f:AddMonoidAlgebra (ZMod p) G => f.coeff e)
   (dilate_frobenius_zmod p f)
 simp only [coeff_mapRingHom,Int.coe_castRingHom] at he
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
 simpa only [coeff_sub,Finsupp.sub_apply,Int.cast_sub,sub_eq_zero] using he.symm
@[simp] lemma act_sub_left (f g:Laurent G) (v:G → ℤ) (e:G) :
   act (f-g) v e=act f v e - act g v e:=by
 have h:=act_add (f-g) g v e
 rw [sub_add_cancel] at h
 omega
open scoped Pointwise
def InBox (f:Laurent XYZ) (r:ℕ):Prop :=
 ∀ e,f.coeff e ≠ 0 → e.1.natAbs ≤ r ∧ e.2.1.natAbs ≤ r ∧ e.2.2.natAbs ≤ r
lemma InBox.mul {f g:Laurent XYZ} {r s:ℕ} (hf:InBox f r) (hg:InBox g s) :
   InBox (f*g) (r+s):=by
 intro e hne
 have h:=support_coeff_mul_subset f g (Finsupp.mem_support_iff.mpr hne)
 obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.1 h
 obtain ⟨a₁,a₂,a₃⟩:=hf a (Finsupp.mem_support_iff.mp ha)
 obtain ⟨b₁,b₂,b₃⟩:=hg b (Finsupp.mem_support_iff.mp hb)
 exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add a₁ b₁),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₂ b₂),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₃ b₃)⟩
lemma InBox.pow {f:Laurent XYZ} (h:InBox f 1) (k:ℕ):InBox (f^k) k:=by
 induction k with
 | zero =>
   intro e hn
   by_cases hz:e=0
   · subst e; simp
   · exfalso
     apply hn
     rw [pow_zero]
     change (single (0:XYZ) 1:Laurent XYZ).coeff e=0
     simp [coeff_single,Ne.symm hz]
 | succ k ih => simpa only [pow_succ] using ih.mul h
lemma select_scalar_of_box {f:Laurent XYZ} {k p:ℕ} (hb:InBox f k) (hk:k < p) :
   select p f.coeff=(single (0:XYZ) (f.coeff 0):Laurent XYZ).coeff:=by
 classical
 funext e
 by_cases he:e=0
 · subst e; simp [select]
 · have hh:f.coeff (p • e)=0:=by
     by_contra hn
     have h:=hb (p • e) hn
     change (p • e.1).natAbs ≤ k ∧ (p • e.2.1).natAbs ≤ k ∧ (p • e.2.2).natAbs ≤ k at h
     simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at h
     have hvan:∀ a:ℤ,p*a.natAbs ≤ k → a=0:=by
       intro a ha
       by_contra hne
       have h₀:1 ≤ a.natAbs:=by
         have h₀:a.natAbs ≠ 0:=fun h₀ => hne (Int.natAbs_eq_zero.mp h₀)
         omega
       have h₁:=Nat.mul_le_mul_left p h₀
       omega
     exact he (Prod.ext (hvan _ h.1) (Prod.ext (hvan _ h.2.1) (hvan _ h.2.2)))
   rw [select,hh]
   simp [coeff_single,Ne.symm he]
end A329105.CartierResidue
end
/- CartierInverse -/
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G:Type*} [AddCommGroup G]
def AtMost (w:G →+ ℤ) (b:ℤ) (v:G → ℤ):Prop :=
 ∀ e,b < w e → v e=0
lemma AtMost.mono {w:G →+ ℤ} {b c:ℤ} {v:G → ℤ}
   (h:AtMost w b v) (hbc:b ≤ c):AtMost w c v :=
 fun e he => h e (hbc.trans_lt he)
lemma AtMost.sub {w:G →+ ℤ} {b:ℤ} {v v':G → ℤ}
   (h:AtMost w b v) (h':AtMost w b v'):AtMost w b (v-v'):=by
 intro e he
 simp [h e he,h' e he]
lemma AtMost.act {w:G →+ ℤ} {a b:ℤ} {f:Laurent G} {v:G → ℤ}
   (hf:AtMost w a f.coeff) (hv:AtMost w b v):AtMost w (a+b) (act f v):=by
 classical
 intro e he
 apply Finset.sum_eq_zero
 intro t ht
 have hta:w t ≤ a:=by
   by_contra! h
   exact (Finsupp.mem_support_iff.mp ht) (hf t h)
 have het:b < w (e-t):=by rw [map_sub]; omega
 change f.coeff t*v (e-t)=0
 rw [hv _ het,mul_zero]
lemma AtMost.single (w:G →+ ℤ) (t:G) (c:ℤ) :
   AtMost w (w t) (single t c:Laurent G).coeff:=by
 classical
 intro e he
 have ht:t ≠ e:=by intro h; rw [h] at he; exact (lt_irrefl _ he)
 simp only [coeff_single,Finsupp.single_apply,ht,if_false]
lemma AtMost.one (w:G →+ ℤ):AtMost w 0 (1:Laurent G).coeff:=by
 change AtMost w 0 (AddMonoidAlgebra.single 0 1:Laurent G).coeff
 simpa only [map_zero] using AtMost.single w 0 1
lemma AtMost.pow {w:G →+ ℤ} {a:ℤ} {f:Laurent G}
   (hf:AtMost w a f.coeff) (n:ℕ):AtMost w ((n:ℤ)*a) (f^n).coeff:=by
 induction n with
 | zero => simpa only [Nat.cast_zero,zero_mul,pow_zero] using AtMost.one w
 | succ n ih =>
   have h:=ih.act hf
   simp only [Nat.cast_succ,add_mul,one_mul,pow_succ]
   exact fun e he => (act_coeff (f^n) f e).symm.trans (h e he)
lemma act_sum_left {ι:Type*} (s:Finset ι) (f:ι → Laurent G) (v:G → ℤ) (e:G) :
   act (∑ i ∈ s,f i) v e=∑ i ∈ s,act (f i) v e:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [act]
 | @insert a s ha ih => simp [ha,ih]
noncomputable def geomInverse (w:G →+ ℤ) (R:Laurent G) (b:ℤ)
   (v:G → ℤ) (e:G):ℤ :=
 ∑ i ∈ Finset.range ((b-w e).toNat+1),act (R^i) v e
private lemma geom_term_vanish {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) {e:G} {i:ℕ}
   (hi:b - w e < i):act (R^i) v e=0:=by
 apply (hR.pow i).act hv
 omega
lemma geomInverse_truncate {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) {e:G} {n:ℕ}
   (hn:b - w e < n) :
   geomInverse w R b v e=act (∑ i ∈ Finset.range n,R^i) v e:=by
 rw [act_sum_left,geomInverse]
 let m:=(b-w e).toNat+1
 have hm:b-w e < m:=by dsimp [m]; omega
 rcases le_total m n with h | h
 · apply Finset.sum_subset (Finset.range_subset_range.mpr h)
   intro i _ hi
   apply geom_term_vanish hR hv
   have hi':m ≤ i:=by simpa only [Finset.mem_range,not_lt] using hi
   omega
 · symm
   apply Finset.sum_subset (Finset.range_subset_range.mpr h)
   intro i _ hi
   apply geom_term_vanish hR hv
   have hi':n ≤ i:=by simpa only [Finset.mem_range,not_lt] using hi
   omega
lemma geomInverse_bound {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) :
   AtMost w b (geomInverse w R b v):=by
 intro e he
 rw [geomInverse_truncate hR hv (n:=1) (by omega)]
 simp [hv _ he]
theorem act_geomInverse {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v) :
   act (1-R) (geomInverse w R b v)=v:=by
 classical
 funext e
 let n:=(b-w e).toNat+1
 let S:Laurent G:=∑ i ∈ Finset.range n,R^i
 have hn:b-w e < n:=by dsimp [n]; omega
 have h0:=(AtMost.one w).sub (hR.mono (by decide:(-1:ℤ) ≤ 0))
 have htr:act (1-R) (geomInverse w R b v) e=act (1-R) (act S v) e:=by
   change (1-R).coeff.sum (fun a c => c*geomInverse w R b v (e-a)) =
     (1-R).coeff.sum (fun a c => c*act S v (e-a))
   apply Finset.sum_congr rfl
   intro a ha
   change (1-R).coeff a*geomInverse w R b v (e-a)=(1-R).coeff a*act S v (e-a)
   congr 1
   have ha':w a ≤ 0:=by
     by_contra! hh
     exact (Finsupp.mem_support_iff.mp ha) (h0 a hh)
   exact geomInverse_truncate hR hv (show b-w (e-a) < n by rw [map_sub]; omega)
 rw [htr, ← act_mul,mul_comm (1-R) S,show S*(1-R)=1-R^n from geom_sum_mul_neg R n,
   act_sub_left,act_one,geom_term_vanish hR hv hn,sub_zero]
lemma bounded_solution_unique {w:G →+ ℤ} {R:Laurent G} {b:ℤ} {v:G → ℤ}
   (hR:AtMost w (-1) R.coeff) (hv:AtMost w b v)
   (h0:act (1-R) v=0):v=0:=by
 have h:∀ e,v e=act R v e:=by
   intro e
   have he:=congrFun h0 e
   rw [act_sub_left,act_one,Pi.zero_apply] at he
   omega
 have hn:∀ n:ℕ, ∀ e,v e=act (R^n) v e:=by
   intro n
   induction n with
   | zero => simp
   | succ n ih =>
     intro e
     rw [pow_succ,act_mul,show act R v=v from (funext h).symm]
     exact ih e
 funext e
 let n:=(b-w e).toNat+1
 rw [hn n e,geom_term_vanish hR hv (show b-w e < n by dsimp [n]; omega)]
 rfl
def Bounded (w:G →+ ℤ) (v:G → ℤ):Prop:=∃ b,AtMost w b v
lemma Bounded.sub {w:G →+ ℤ} {v v':G → ℤ}
   (hv:Bounded w v) (hv':Bounded w v'):Bounded w (v-v'):=by
 obtain ⟨a,ha⟩:=hv
 obtain ⟨b,hb⟩:=hv'
 exact ⟨max a b,(ha.mono (le_max_left ..)).sub (hb.mono (le_max_right ..))⟩
structure MonicVertex (w:G →+ ℤ) (F:Laurent G) where
 u:G
 R:Laurent G
 lower:AtMost w (-1) R.coeff
 factor:F=single u 1*(1-R)
noncomputable def MonicVertex.of_top (w:G →+ ℤ) (F:Laurent G) (u:G)
   (hu:F.coeff u=1) (htop:∀ e,w u ≤ w e → e ≠ u → F.coeff e=0) :
   MonicVertex w F:=by
 classical
 let R:Laurent G:=1 - single (-u) 1*F
 refine ⟨u,R, ?_, ?_⟩
 · intro e he
   have hprod:(single (-u) 1*F).coeff e=F.coeff (u+e):=by
     rw [coeff_single_mul_apply,neg_neg,one_mul]
   change (1 - single (-u) 1*F).coeff e=0
   rw [coeff_sub,Finsupp.sub_apply,hprod]
   change (single 0 1:Laurent G).coeff e - _=0
   by_cases hz:e=0
   · subst e; simp [hu]
   · rw [show F.coeff (u+e)=0 from htop _ (by rw [map_add]; omega) (by simpa using hz)]
     simp [coeff_single,Ne.symm hz]
 · dsimp [R]
   rw [sub_sub_cancel, ← mul_assoc,single_mul_single,add_neg_cancel,one_mul]
   change F=1*F
   rw [one_mul]
lemma Bounded.coeff (w:G →+ ℤ) (F:Laurent G):Bounded w F.coeff:=by
 classical
 refine ⟨(∑ e ∈ F.coeff.support,(w e).natAbs:ℕ), ?_⟩
 intro e he
 by_contra hn
 have h:=Finset.single_le_sum (f:=fun a => (w a).natAbs)
   (fun a _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn)
 omega
lemma Bounded.act {w:G →+ ℤ} {v:G → ℤ} (f:Laurent G) (hv:Bounded w v) :
   Bounded w (act f v):=by
 obtain ⟨a,ha⟩:=Bounded.coeff w f
 obtain ⟨b,hb⟩:=hv
 exact ⟨a+b,ha.act hb⟩
theorem MonicVertex.solve {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) :
   ∃ V,Bounded w V ∧ act F V=v:=by
 let T:Laurent G:=single (-hF.u) 1
 obtain ⟨b,hb⟩:=hv.act T
 refine ⟨geomInverse w hF.R b (act T v),⟨b,geomInverse_bound hF.lower hb⟩, ?_⟩
 funext e
 calc
   act F (geomInverse w hF.R b (act T v)) e =
       act (single hF.u 1*(1-hF.R)) (geomInverse w hF.R b (act T v)) e :=
     congrArg (fun Q => act Q (geomInverse w hF.R b (act T v)) e) hF.factor
   _=v e:=by
     rw [act_mul,act_geomInverse hF.lower hb, ← act_mul]
     simp [T,single_mul_single]
theorem MonicVertex.cancel_dvd {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (m:ℤ)
   (hd:∀ e,m ∣ act F v e):∀ e,m ∣ v e:=by
 let S:=act (1-hF.R) v
 have hS:∀ e,m ∣ S e:=by
   intro e
   have h:=hd (e+hF.u)
   have he:=congrArg (fun Q => act Q v (e+hF.u)) hF.factor
   rw [act_mul,act_single,one_mul,add_sub_cancel_right] at he
   rw [he] at h
   exact h
 obtain ⟨a,ha⟩:=hv.act (1-hF.R)
 let V:=geomInverse w hF.R a S
 have hV:Bounded w V:=⟨a,geomInverse_bound hF.lower ha⟩
 have hvV:Bounded w (v-V):=hv.sub hV
 have hV0:act (1-hF.R) (v-V)=0:=by
   funext e
   rw [act_sub_right,show act (1-hF.R) V=S from act_geomInverse hF.lower ha]
   exact sub_self _
 obtain ⟨b,hb⟩:=hvV
 have hv':v=V:=sub_eq_zero.mp (bounded_solution_unique hF.lower hb hV0)
 intro e
 rw [hv',show V e=geomInverse w hF.R a S e from rfl,geomInverse]
 exact Finset.dvd_sum fun n _ => dvd_act_of_pointwise (hF.R^n) S e m hS
theorem MonicVertex.solve_pow {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (k:ℕ) :
   ∃ V,Bounded w V ∧ act (F^k) V=v:=by
 induction k with
 | zero => exact ⟨v,hv,by funext e; simp⟩
 | succ k ih =>
   obtain ⟨V,hV,hk⟩:=ih
   obtain ⟨Z,hZ,hz⟩:=hF.solve hV
   exact ⟨Z,hZ,by funext e; rw [pow_succ,act_mul,hz,hk]⟩
theorem MonicVertex.cancel_pow_dvd {w:G →+ ℤ} {F:Laurent G}
   (hF:MonicVertex w F) {v:G → ℤ} (hv:Bounded w v) (m:ℤ) (k:ℕ)
   (hd:∀ e,m ∣ act (F^k) v e):∀ e,m ∣ v e:=by
 induction k with
 | zero => simpa only [pow_zero,act_one] using hd
 | succ k ih =>
   have h:∀ e,m ∣ act F (act (F^k) v) e:=by
     intro e
     rw [← act_mul, ← pow_succ']
     exact hd e
   exact ih (hF.cancel_dvd (hv.act _) m h)
end A329105.CartierResidue
end
/- CartierLifting -/
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {G:Type*} [AddCommGroup G]
noncomputable def pole {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):G → ℤ :=
 Classical.choose (hF.solve_pow (Bounded.coeff w H) k)
lemma pole_bounded {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):Bounded w (pole hF k H) :=
 (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).1
@[simp] lemma act_pole {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   (k:ℕ) (H:Laurent G):act (F^k) (pole hF k H)=H.coeff :=
 (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).2
lemma act_pole_of_le {w:G →+ ℤ} {F:Laurent G} (hF:MonicVertex w F)
   {k n:ℕ} (hkn:k ≤ n) (H:Laurent G) :
   act (F^n) (pole hF k H)=(F^(n-k)*H).coeff:=by
 funext e
 have he:F^n=F^(n-k)*F^k:=by rw [← pow_add,Nat.sub_add_cancel hkn]
 rw [he,act_mul,act_pole,act_coeff]
lemma Bounded.select {w:G →+ ℤ} {v:G → ℤ} (h:Bounded w v) {p:ℕ} (hp:0 < p) :
   Bounded w (select p v):=by
 obtain ⟨b,hb⟩:=h
 refine ⟨max b 0,fun e he => hb _ ?_⟩
 rw [map_nsmul,nsmul_eq_mul]
 have he0:0 ≤ w e:=(le_max_right b 0).trans he.le
 have hep:1 ≤ (p:ℤ):=by exact_mod_cast hp
 exact ((le_max_left b 0).trans_lt he).trans_le (by
   simpa using mul_le_mul_of_nonneg_right hep he0)
lemma Bounded.sum {ι:Type*} (s:Finset ι) {w:G →+ ℤ} (f:ι → G → ℤ)
   (hf:∀ i ∈ s,Bounded w (f i)):Bounded w (∑ i ∈ s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨0,by simp [AtMost]⟩
 | @insert a s ha ih =>
   rw [Finset.sum_insert ha]
   obtain ⟨b,hb⟩:=hf a (Finset.mem_insert_self _ _)
   obtain ⟨c,hc⟩:=ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
   refine ⟨max b c,fun e he => ?_⟩
   simp only [Pi.add_apply,hb e ((le_max_left b c).trans_lt he),
     hc e ((le_max_right b c).trans_lt he),zero_add]
lemma Bounded.const_mul {w:G →+ ℤ} {v:G → ℤ} (h:Bounded w v) (c:ℤ) :
   Bounded w (fun e => c*v e):=by
 obtain ⟨b,hb⟩:=h
 exact ⟨b,fun e he => by change c*v e=0; rw [hb e he,mul_zero]⟩
lemma act_sum_right {ι:Type*} (s:Finset ι) (f:Laurent G) (v:ι → G → ℤ) (e:G) :
   act f (∑ i ∈ s,v i) e=∑ i ∈ s,act f (v i) e:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [act]
 | @insert a s ha ih => simp only [Finset.sum_insert ha,act_add_right,ih]
lemma coeff_select_poly (p:ℕ) (hp:p ≠ 0):Function.Injective (fun e:XYZ => p • e):=by
 intro a b hab
 rcases a with ⟨a₁,a₂,a₃⟩
 rcases b with ⟨b₁,b₂,b₃⟩
 have hx:p • a₁=p • b₁:=congrArg Prod.fst hab
 have hy:p • a₂=p • b₂:=congrArg (fun e:XYZ => e.2.1) hab
 have hz:p • a₃=p • b₃:=congrArg (fun e:XYZ => e.2.2) hab
 simp only [nsmul_eq_mul] at hx hy hz
 have hpn:(p:ℤ) ≠ 0:=by exact_mod_cast hp
 exact Prod.ext (mul_left_cancel₀ hpn hx) (Prod.ext (mul_left_cancel₀ hpn hy) (mul_left_cancel₀ hpn hz))
noncomputable def stride (p:ℕ) (hp:p ≠ 0) (f:Laurent XYZ):Laurent XYZ :=
 ofCoeff (Finsupp.comapDomain (fun e => p • e) f.coeff (coeff_select_poly p hp).injOn)
@[simp] lemma stride_coeff (p:ℕ) (hp:p ≠ 0) (f:Laurent XYZ) :
   (stride p hp f).coeff=select p f.coeff:=rfl
lemma InBox.stride {p m:ℕ} (hp:0 < p) (hm:0 < m) {F:Laurent XYZ}
   (hb:InBox F (p*m-1)):InBox (stride p hp.ne' F) (m-1):=by
 intro e he
 have hh:=hb (p • e) he
 change (p • e.1).natAbs ≤ p*m-1 ∧ (p • e.2.1).natAbs ≤ p*m-1 ∧
   (p • e.2.2).natAbs ≤ p*m-1 at hh
 simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at hh
 have bound:∀ a:ℕ,p*a ≤ p*m-1 → a ≤ m-1:=by
   intro a ha
   by_contra! h
   have hl:=Nat.mul_le_mul_left p (show m ≤ a by omega)
   have hp0:0 < p*m:=Nat.mul_pos hp hm
   omega
 exact ⟨bound _ hh.1,bound _ hh.2.1,bound _ hh.2.2⟩
noncomputable def correction (p:ℕ) (F:Laurent G):Laurent G :=
 ofCoeff ((dilate p F - F^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
lemma correction_eq (p:ℕ) (hp:p.Prime) (F:Laurent G) :
   F^p=dilate p F - ((p:ℤ):Laurent G)*correction p F:=by
 ext e
 have hd:=dvd_frobenius_coeff p hp F e
 have hh:(correction p F).coeff e=(dilate p F - F^p).coeff e / (p:ℤ) :=
   Finsupp.mapRange_apply (hf:=by simp)
 simp only [coeff_sub,Finsupp.sub_apply,coeff_int_mul,hh] at hd ⊢
 rw [Int.mul_ediv_cancel' hd]
 ring
def shiftSum {l r:ℕ} (a:Fin l → Fin r):ℕ:=∑ i,(a i).val
lemma shiftSum_le {l r:ℕ} (a:Fin l → Fin r):shiftSum a ≤ l*(r-1):=by
 unfold shiftSum
 simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _:Fin l => r-1)
   (fun i _ => show (a i).val ≤ r-1 by have:=(a i).isLt; omega)
lemma homogeneous_geom_pow {R:Type*} [CommRing R] (T D:R) (l r:ℕ) :
   (∑ i:Fin r,T^(i.val)*D^(r-1-i.val))^l =
     ∑ a:Fin l → Fin r,T^(shiftSum a)*D^(l*(r-1)-shiftSum a):=by
 rw [Fintype.sum_pow]
 apply Finset.sum_congr rfl
 intro a _
 simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,shiftSum]
 have hsum:(∑ i,(r-1-(a i).val))=l*(r-1) - (∑ i,(a i).val):=by
   rw [Finset.sum_tsub_distrib]
   · simp
   · intro i _; have:=(a i).isLt; omega
 rw [hsum]
lemma dvd_act_polynomial (m:ℤ) (R:Laurent G) (V:G → ℤ) (e:G)
   (h:(m:Laurent G) ∣ R):m ∣ act R V e:=by
 obtain ⟨Q,hQ⟩:=h
 rw [hQ, ← zsmul_eq_mul,act_zsmul_left]
 exact dvd_mul_right _ _
theorem pole_cartier_expansion {w:XYZ →+ ℤ} {F:Laurent XYZ} (hF:MonicVertex w F)
   (p:ℕ) (hp:p.Prime) (k l r:ℕ) (hkl:k ≤ p*l) (hr:0 < r)
   (H:Laurent XYZ) (e:XYZ) :
   (p:ℤ)^r ∣ select p (pole hF k H) e -
     ∑ a:Fin l → Fin r,(p:ℤ)^(shiftSum a) *
       pole hF (l+shiftSum a)
         (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H))) e:=by
 classical
 let D:=dilate p F
 let E:=correction p F
 let T:Laurent XYZ:=((p:ℤ):Laurent XYZ)*E
 let A:=F^(p*l-k)*H
 let n:=l*(r-1)
 let N:=l+n
 let S:Laurent XYZ:=∑ i:Fin r,T^(i.val)*D^(r-1-i.val)
 let V:=pole hF k H
 let term (a:Fin l → Fin r):XYZ → ℤ :=
   fun e => (p:ℤ)^shiftSum a*pole hF (l+shiftSum a)
     (stride p hp.ne_zero (E^shiftSum a*A)) e
 let W:XYZ → ℤ:=∑ a,term a
 have hDN:N=r*l:=by
   dsimp [N,n]
   rw [Nat.add_comm l, ← Nat.mul_succ,show (r-1).succ=r by omega,Nat.mul_comm]
 have hSt:(D-T)*S=D^r-T^r:=by
   dsimp only [S]
   rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => T^i*D^(r-1-i))]
   exact (Commute.all T D).mul_neg_geom_sum₂ r
 have hfd:((↑((p:ℤ)^r)):Laurent XYZ) ∣ D^N - (F^(p*l))*S^l:=by
   rw [hDN,pow_mul D,pow_mul F p l,correction_eq p hp F, ← mul_pow,hSt]
   apply Dvd.dvd.trans _ ((Commute.all (D^r) (D^r-T^r)).sub_dvd_pow_sub_pow l)
   rw [sub_sub_cancel,show T^r=((↑((p:ℤ)^r)):Laurent XYZ)*E^r from by
     simp [T,mul_pow]]
   exact dvd_mul_right _ _
 have hnum:∀ x,(p:ℤ)^r ∣ act (D^N) V x - (S^l*A).coeff x:=by
   intro x
   have hh:=dvd_act_polynomial _ _ V x hfd
   rw [act_sub_left,mul_comm (F^(p*l)) (S^l),act_mul,act_pole_of_le hF hkl H,
     act_coeff] at hh
   exact hh
 have hb:Bounded w (select p V - W) :=
   ((pole_bounded hF k H).select hp.pos).sub (Bounded.sum Finset.univ term (fun a _ =>
     (pole_bounded hF _ _).const_mul _))
 have hd:∀ x,(p:ℤ)^r ∣ act (F^N) (select p V - W) x:=by
   intro x
   have h:=hnum (p • x)
   have hL:act (D^N) V (p • x)=act (F^N) (select p V) x:=by
     change select p (act ((dilate p F)^N) V) x=_
     rw [← map_pow,select_act]
   have hR:(S^l*A).coeff (p • x)=act (F^N) W x:=by
     change (S^l*A).coeff (p • x)=act (F^N) (∑ a,term a) x
     have hS:S^l=∑ a:Fin l → Fin r,T^(shiftSum a)*D^(n-shiftSum a) :=
       homogeneous_geom_pow T D l r
     rw [hS,Finset.sum_mul,coeff_sum,
       Finsupp.finsetSum_apply,act_sum_right]
     apply Finset.sum_congr rfl
     intro a _
     let j:=shiftSum a
     have hj:j ≤ n:=shiftSum_le a
     have hjN:l+j ≤ N:=by dsimp [N]; omega
     have heN:N-(l+j)=n-j:=by dsimp [N]; omega
     have hrearrange:T^j*D^(n-j)*A =
         ((↑((p:ℤ)^j)):Laurent XYZ)*(D^(n-j)*(E^j*A)):=by
       simp only [T,mul_pow,Int.cast_pow]
       ring
     change (T^j*D^(n-j)*A).coeff (p • x) =
       act (F^N) (fun y => (p:ℤ)^j*pole hF (l+j) (stride p hp.ne_zero (E^j*A)) y) x
     rw [hrearrange,coeff_int_mul, ← act_coeff,act_int_mul,act_pole_of_le hF hjN,
       heN, ← act_coeff,stride_coeff]
     congr 1
     change select p (act ((dilate p F)^(n-j)) (E^j*A).coeff) x=_
     rw [← map_pow,select_act]
   rwa [hL,hR, ← act_sub_right] at h
 have h:=hF.cancel_pow_dvd hb ((p:ℤ)^r) N hd e
 simpa only [Pi.sub_apply,V,W,Finset.sum_apply,term,E,A] using h
end A329105.CartierResidue
end
/- CartierWeights -/
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {w:XYZ →+ ℤ} {F:Laurent XYZ}
lemma InBox.mono {f:Laurent XYZ} {a b:ℕ} (h:InBox f a) (hab:a ≤ b):InBox f b:=by
 intro e he
 obtain ⟨h₁,h₂,h₃⟩:=h e he
 exact ⟨h₁.trans hab,h₂.trans hab,h₃.trans hab⟩
lemma InBox.pow_support {f:Laurent XYZ} {a:ℕ} (h:InBox f a) (k:ℕ) :
   InBox (f^k) (k*a):=by
 induction k with
 | zero => simpa only [zero_mul,pow_zero] using InBox.pow (f:=(0:Laurent XYZ)) (by
     intro e he
     exact (he (by rfl)).elim) 0
 | succ k ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul h
lemma InBox.sub {f g:Laurent XYZ} {r:ℕ} (hf:InBox f r) (hg:InBox g r) :
   InBox (f-g) r:=by
 intro e he
 by_cases h:f.coeff e=0
 · apply hg
   intro h'
   apply he
   rw [coeff_sub,Finsupp.sub_apply,h,h',sub_zero]
 · exact hf e h
lemma InBox.dilate {f:Laurent XYZ} {p a:ℕ} (hp:p ≠ 0) (h:InBox f a) :
   InBox (dilate p f) (p*a):=by
 intro e he
 let E:XYZ ↪ XYZ:=⟨fun e => p • e,coeff_select_poly p hp⟩
 have he':e ∈ (f.coeff.mapDomain E).support:=Finsupp.mem_support_iff.mpr he
 rw [Finsupp.support_mapDomain_embedding] at he'
 obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp he'
 obtain ⟨h₁,h₂,h₃⟩:=h u (Finsupp.mem_support_iff.mp hu)
 change (p • u.1).natAbs ≤ p*a ∧ (p • u.2.1).natAbs ≤ p*a ∧ (p • u.2.2).natAbs ≤ p*a
 simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
 exact ⟨Nat.mul_le_mul_left p h₁,Nat.mul_le_mul_left p h₂,Nat.mul_le_mul_left p h₃⟩
lemma InBox.correction {f:Laurent XYZ} {p:ℕ} (hp:p ≠ 0) (h:InBox f 1) :
   InBox (correction p f) p:=by
 intro e he
 have hD:InBox (CartierResidue.dilate p f) p:=by simpa only [mul_one] using h.dilate hp
 have hd:=hD.sub (h.pow p)
 apply hd
 intro he'
 apply he
 change ((CartierResidue.dilate p f - f^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp):XYZ →₀ ℤ) e=0
 rw [Finsupp.mapRange_apply,he',Int.zero_ediv]
lemma lift_numerator_box {p k l j:ℕ} (hp:p.Prime) (hk:0 < k) (hl:0 < l)
   (hkl:k ≤ p*l) (hf:InBox F 1) {H:Laurent XYZ} (hH:InBox H (k-1)) :
   InBox (stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))) (l+j-1):=by
 apply InBox.stride hp.pos (by omega)
 have hb:=((hf.correction hp.ne_zero).pow_support j).mul ((hf.pow (p*l-k)).mul hH)
 rw [Nat.mul_add]
 have he:j*p+(p*l-k+(k-1))=p*l+p*j-1:=by
   rw [Nat.mul_comm j p]
   omega
 rwa [← he]
def poleWeight (k:ℕ):ℕ:=(k-1)/3
def firstPole (p k:ℕ):ℕ:=(k-1)/p+1
lemma firstPole_bound {p k:ℕ} (hp:0 < p) (hk:0 < k):k ≤ p*firstPole p k:=by
 have hd:=Nat.mod_add_div (k-1) p
 have hm:=Nat.mod_lt (k-1) hp
 unfold firstPole
 rw [Nat.mul_add,mul_one]
 omega
lemma firstPole_pos (p k:ℕ):0 < firstPole p k:=Nat.succ_pos _
lemma weight_large_pole {p k:ℕ} (hp:5 ≤ p) (hl:1 < firstPole p k) :
   poleWeight (firstPole p k)+1 ≤ poleWeight k:=by
 have h:=Nat.div_mul_le_self (k-1) p
 have h':=Nat.mul_le_mul_left ((k-1)/p) hp
 unfold firstPole at hl ⊢
 unfold poleWeight
 omega
lemma weight_correction {p k j:ℕ} (hp:5 ≤ p) (hk:0 < k) (hj:0 < j) :
   poleWeight (firstPole p k+j)+1 ≤ j+poleWeight k:=by
 have h:=Nat.div_mul_le_self (k-1) p
 have h':=Nat.mul_le_mul_left ((k-1)/p) hp
 rcases Nat.eq_or_lt_of_le hk with h₁ | h₂
 · subst k
   simp [firstPole,poleWeight]
   omega
 · have hl:firstPole p k+1 ≤ k:=by unfold firstPole; omega
   unfold poleWeight
   omega
lemma weight_low_remainder {j:ℕ} (hj:2 ≤ j):poleWeight (1+j)+2 ≤ j:=by
 unfold poleWeight
 omega
lemma pole_eq {hF:MonicVertex w F} {k:ℕ} {H:Laurent XYZ} {V:XYZ → ℤ}
   (hV:Bounded w V) (he:act (F^k) V=H.coeff):V=pole hF k H:=by
 have hb:=hV.sub (pole_bounded hF k H)
 have hd:∀ e,(0:ℤ) ∣ act (F^k) (V-pole hF k H) e:=by
   intro e
   rw [act_sub_right,he,act_pole,sub_self]
 funext e
 exact sub_eq_zero.mp (zero_dvd_iff.mp (hF.cancel_pow_dvd hb 0 k hd e))
lemma pole_const_mul (hF:MonicVertex w F) (k:ℕ) (H:Laurent XYZ) (z:ℤ) :
   pole hF k ((z:Laurent XYZ)*H)=fun e => z*pole hF k H e:=by
 symm
 apply pole_eq ((pole_bounded hF k H).const_mul z)
 funext e
 rw [act_int_mul,act_pole,coeff_int_mul]
lemma pole_over_one (hF:MonicVertex w F):pole hF 2 F=pole hF 1 1:=by
 symm
 apply pole_eq (pole_bounded hF 1 1)
 simpa using act_pole_of_le hF (by decide:1≤ 2) (1:Laurent XYZ)
end A329105.CartierResidue
end
/- CuspMomentCuts -/
section
namespace A329105.CuspMomentCuts
open PowerSeries CartierResidue CuspSeries PaddedBlocks OrdinaryRatios
open scoped PowerSeries
noncomputable section
abbrev L:=Coeff⟦X⟧
def sigma (p:ℕ) (hp:p≠0):L →+* L:=(PowerSeries.map (dilate (G:=XYZ) p)).comp (PowerSeries.expand p hp).toRingHom
def tau (p:ℕ) (hp:p≠0):ℤ⟦X⟧ →+* ℤ⟦X⟧:=(PowerSeries.expand p hp).toRingHom
lemma coeff_sigma (p:ℕ) (hp:p≠0) (f:L) (n:ℕ) :
   coeff n (sigma p hp f)=if p∣n then dilate p (coeff (n/p) f) else 0:=by
 change coeff n (PowerSeries.map (dilate p) (PowerSeries.expand p hp f))=_
 rw [coeff_map,coeff_expand]
 split_ifs <;> simp
private lemma map_twice {A B C:Type*} [CommRing A] [CommRing B] [CommRing C]
   (r:A→+*B) (s:B→+*C) (f:A⟦X⟧) :
   PowerSeries.map s (PowerSeries.map r f)=PowerSeries.map (s.comp r) f:=by
 apply PowerSeries.ext
 intro n
 simp only [PowerSeries.coeff_map,RingHom.comp_apply]
lemma sigma_mul (p q:ℕ) (hp:p≠0) (hq:q≠0) (f:L) :
   sigma p hp (sigma q hq f)=sigma (p*q) (Nat.mul_ne_zero hp hq) f:=by
 have hd:(dilate (G:=XYZ) (R:=ℤ) p).comp (dilate q)=dilate (p*q):=by
   apply RingHom.ext
   intro F
   induction F using induction_single_add with
   | hs e c => simp [dilate,AddMonoidAlgebra.mapDomain_single,smul_smul,mul_assoc]
   | ha f g hf hg => simp only [map_add,hf,hg]
 change PowerSeries.map (dilate p) (PowerSeries.expand p hp (PowerSeries.map (dilate q) (PowerSeries.expand q hq f)))=_
 rw [← PowerSeries.map_expand,← PowerSeries.expand_mul,map_twice,hd]
 rfl
lemma twist_sigma (p:ℕ) (hp:p≠0) (n:ℕ) (f:L) :
   twist (sigma p hp) n f=sigma (p^n) (pow_ne_zero n hp) f:=by
 induction n with
 | zero =>
   simp only [twist_zero,pow_zero]
   have he:dilate (G:=XYZ) (R:=ℤ) 1=RingHom.id Coeff:=by
     apply RingHom.ext
     intro F
     induction F using induction_single_add with
     | hs e c => simp [dilate,AddMonoidAlgebra.mapDomain_single]
     | ha f g hf hg => simp only [map_add,hf,hg]
   simp [sigma,he,PowerSeries.map_id]
 | succ n ih =>
   rw [twist_succ,ih,sigma_mul]
   simp only [pow_succ' p n]
lemma twist_tau (p:ℕ) (hp:p≠0) (n:ℕ) (f:ℤ⟦X⟧) :
   twist (tau p hp) n f=tau (p^n) (pow_ne_zero n hp) f:=by
 induction n with
 | zero => simp [tau,PowerSeries.expand_one_apply]
 | succ n ih =>
   rw [twist_succ,ih]
   change PowerSeries.expand p hp (PowerSeries.expand (p^n) (pow_ne_zero n hp) f)=_
   rw [← PowerSeries.expand_mul]
   simp only [tau,pow_succ' p n,AlgHom.toRingHom_eq_coe]
   rfl
def Bounded (f:L) (r:ℕ):=∀ n:ℕ,InBox (coeff n f) r
private lemma box_zero (r:ℕ):InBox (0:Coeff) r:=by intro e he; exact (he rfl).elim
private lemma box_add (a b:Coeff) (r:ℕ) (ha:InBox a r) (hb:InBox b r):InBox (a+b) r:=by
 intro e he
 by_cases hn:a.coeff e=0
 · apply hb
   intro H
   exact he (by simp [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hn,H])
 · exact ha e hn
private lemma box_sum {ι:Type*} (s:Finset ι) (g:ι → Coeff) (r:ℕ)
   (h:∀ i∈s,InBox (g i) r):InBox (∑ i∈s,g i) r:=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa only [Finset.sum_empty] using box_zero r
 | @insert j s hj ih =>
   rw [Finset.sum_insert hj]
   exact box_add _ _ _ (h _ (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma Bounded.one:Bounded (1:L) 0:=by
 intro n
 rw [coeff_one]
 split_ifs <;> rename_i h
 · exact InBox.pow (f:=(0:Coeff)) (box_zero 1) 0
 · exact box_zero 0
lemma Bounded.sub {f g:L} {r:ℕ} (hf:Bounded f r) (hg:Bounded g r):Bounded (f-g) r:=by
 intro n; rw [map_sub]; exact (hf n).sub (hg n)
lemma Bounded.mul {f g:L} {r s:ℕ} (hf:Bounded f r) (hg:Bounded g s):Bounded (f*g) (r+s):=by
 intro n
 rw [coeff_mul]
 exact box_sum _ _ _ (fun i _ => (hf i.1).mul (hg i.2))
lemma Bounded.pow {f:L} (hf:Bounded f 1) (k:ℕ):Bounded (f^k) k:=by
 induction k with
 | zero => simpa only [pow_zero] using Bounded.one
 | succ k ih => simpa only [pow_succ] using ih.mul hf
lemma Bounded.sigma {f:L} {r:ℕ} (hf:Bounded f r) (p:ℕ) (hp:p≠0):Bounded (sigma p hp f) (p*r):=by
 intro n
 rw [coeff_sigma]
 split_ifs
 · exact (hf (n/p)).dilate hp
 · exact box_zero _
lemma Bounded.sum {ι:Type*} (s:Finset ι) (g:ι → L) (r:ℕ)
   (h:∀ i∈s,Bounded (g i) r):Bounded (∑ i∈s,g i) r:=by
 intro n
 rw [map_sum]
 exact box_sum _ _ _ (fun i hi => h i hi n)
private lemma ct_cut_poly (p k:ℕ) (hk:k < p) {f g:Coeff} (hf:InBox f k) :
   (f*dilate p g).coeff 0=f.coeff 0*g.coeff 0:=by
 have h:act (dilate p g) f.coeff 0=act g (select p f.coeff) 0:=by
   simpa only [select,smul_zero] using select_act p g f.coeff 0
 rw [select_scalar_of_box hf hk,act_coeff,act_coeff,AddMonoidAlgebra.coeff_mul_single_apply,neg_zero,add_zero] at h
 simpa only [mul_comm] using h
lemma ct_cut (p k:ℕ) (hp:p≠0) (hk:k < p) {f:L} (hf:Bounded f k) (g:L) :
   ctPS (f*sigma p hp g)=ctPS f*tau p hp (ctPS g):=by
 ext n
 rw [coeff_ctPS]
 change ctCoeff (coeff n (f*sigma p hp g))=_
 rw [coeff_mul,coeff_mul,map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw [coeff_ctPS]
 change ((coeff i.1 f)*(coeff i.2 (sigma p hp g))).coeff 0 =
   ((coeff i.1 f).coeff 0)*coeff i.2 (PowerSeries.expand p hp (ctPS g))
 rw [coeff_sigma,coeff_expand]
 split_ifs
 · rw [ct_cut_poly p k hk (hf i.1),coeff_ctPS]
 · simp
private lemma padded_index (p a b:ℕ) (hp:0 < p) :
   (p^a-1)+p^a*(p^b-1)=p^(a+b)-1:=by
 rw [pow_add,Nat.mul_sub,mul_one]
 have hp0:1≤ p^a:=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hp))
 have hle:p^a≤ p^a*p^b:=by
   have hb:1≤ p^b:=Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hp))
   simpa only [mul_one] using Nat.mul_le_mul_left (p^a) hb
 omega
abbrev low (p:ℕ) (f:L):=fun j => (f^(p-1))^(p^j)
lemma block_bound (p:ℕ) (hp:0 < p) (f:L) (hf:Bounded f 1) (n:ℕ) :
   Bounded (block (sigma p (Nat.ne_of_gt hp)) (low p f) n) (p^(n+1)-1):=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
   rw [block_eq,digits_powers p hp]
   apply (hf.pow _).sub
   apply Bounded.sum
   intro j hj
   have jn:=Finset.mem_range.mp hj
   rw [twist_sigma,digits_powers p hp]
   have hb:=(ih j jn).mul (Bounded.sigma (hf.pow (p^(n-j)-1)) (p^(j+1)) (pow_ne_zero (j+1) (Nat.ne_of_gt hp)))
   rwa [padded_index p (j+1) (n-j) hp,show j+1+(n-j)=n+1 by omega] at hb
lemma ct_dvd {m:ℤ} {f:L} (hf:(m:L) ∣ f):(m:ℤ⟦X⟧) ∣ ctPS f:=by
 obtain ⟨g,rfl⟩:=hf
 refine ⟨ctPS g,?_⟩
 ext n
 rw [← map_intCast (PowerSeries.C:Coeff →+* L),coeff_ctPS,coeff_C_mul,coeff_int_mul]
 rw [← map_intCast (PowerSeries.C:ℤ →+* ℤ⟦X⟧),coeff_C_mul,coeff_ctPS]
 rfl
theorem pure_recurrence (p:ℕ) (hp:p.Prime) (f:L) (hf:Bounded f 1) (n:ℕ) (hn:0 < n) :
   ctPS (f^(p^n-1))=∑ j ∈ Finset.range n,
     ctPS (block (sigma p hp.ne_zero) (low p f) j)*
       twist (tau p hp.ne_zero) (j+1) (ctPS (f^(p^(n-1-j)-1))):=by
 rw [← digits_powers p hp.pos,digits_cut _ _ n hn,map_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have hnum:=pow_ne_zero (j+1) hp.ne_zero
 rw [twist_sigma,twist_tau,digits_powers p hp.pos,ct_cut _ _ hnum (by omega) (block_bound p hp.pos f hf j)]
private lemma dvd_of_coeff (m:ℤ) (f:L) (hf:∀ n e,m ∣ (coeff n f).coeff e):(m:L) ∣ f:=by
 refine ⟨PowerSeries.mk (fun n => AddMonoidAlgebra.ofCoeff ((coeff n f).coeff.mapRange (fun c => c/m) (by simp))),?_⟩
 apply PowerSeries.ext
 intro n
 rw [← map_intCast (PowerSeries.C:Coeff →+* L),coeff_C_mul,coeff_mk]
 apply AddMonoidAlgebra.coeff_injective
 ext e
 rw [coeff_int_mul]
 change _=m*((coeff n f).coeff e/m)
 exact (Int.mul_ediv_cancel' (hf n e)).symm
theorem frobenius_precision (p:ℕ) (hp:p.Prime) (g:L) :
   (p:L) ∣ g^p-sigma p hp.ne_zero g:=by
 letI:Fact p.Prime:=⟨hp⟩
 let A:=AddMonoidAlgebra (ZMod p) XYZ
 letI:CharP A p:=charP_of_injective_algebraMap' (ZMod p) p
 let ρ:Coeff →+* A:=AddMonoidAlgebra.mapRingHom XYZ (Int.castRingHom (ZMod p))
 have he:(frobenius A p).comp ρ=ρ.comp (dilate (G:=XYZ) p):=by
   apply RingHom.ext
   intro a
   change (ρ a)^p=ρ (dilate p a)
   rw [← map_pow]
   exact dilate_frobenius_zmod p a
 have hz:PowerSeries.map ρ (g^p)=PowerSeries.map ρ (sigma p hp.ne_zero g):=by
   rw [map_pow]
   have ht:PowerSeries.map (frobenius A p) (PowerSeries.expand p hp.ne_zero (PowerSeries.map ρ g))=(PowerSeries.map ρ g)^p :=
     MvPowerSeries.map_frobenius_expand p hp.ne_zero
   rw [← ht,← PowerSeries.map_expand,map_twice,he,← map_twice]
   rfl
 have hzero:PowerSeries.map ρ (g^p-sigma p hp.ne_zero g)=0:=by rw [map_sub,hz,sub_self]
 have hd:((p:ℤ):L) ∣ g^p-sigma p hp.ne_zero g:=by
   apply dvd_of_coeff
   intro n e
   have H:=congrArg (fun q:A⟦X⟧ => (PowerSeries.coeff n q).coeff e) hzero
   rw [PowerSeries.coeff_map,map_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at H
   change ((AddMonoidAlgebra.mapRingHom XYZ (Int.castRingHom (ZMod p))) _).coeff e=0 at H
   rw [AddMonoidAlgebra.coeff_mapRingHom] at H
   have hZ:(↑((coeff n (g^p-sigma p hp.ne_zero g)).coeff e):ZMod p)=0:=H
   exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
 simpa only [Int.cast_natCast] using hd
theorem multiple_recurrence (p:ℕ) (hp:p.Prime) (f:L) (hf:Bounded f 1) (m n:ℕ)
   (hm:0 < m) (hn:0 < n) :
   (p:ℤ⟦X⟧)^n ∣ ctPS (f^(p^n*m-1)) - ∑ j ∈ Finset.range n,
     ctPS (block (sigma p hp.ne_zero) (low p f) j)*
       twist (tau p hp.ne_zero) (j+1) (ctPS (f^(p^(n-1-j)*m-1))):=by
 have hd:=padded_precision (p:L) (sigma p hp.ne_zero) (map_natCast _ _) (low p f)
   (fun j => (f^(m-1))^(p^j))
   (fun j hj => power_precision p hp _ _ (frobenius_precision p hp _) j hj)
   (fun j hj => power_precision p hp _ _ (frobenius_precision p hp _) j hj) n hn
 simp only [low,append_powers p hp.pos f m _ hm] at hd
 have hc:(p:L)^n=(↑((p:ℤ)^n):L):=by push_cast; rfl
 rw [hc] at hd
 have H:=ct_dvd hd
 simp only [Int.cast_pow,Int.cast_natCast,map_sub,map_sum] at H
 convert H using 2
 apply Finset.sum_congr rfl
 intro j hj
 rw [twist_sigma,twist_tau,ct_cut (p^(j+1)) (p^(j+1)-1) (pow_ne_zero _ hp.ne_zero)
   (by have:=pow_pos hp.pos (j+1); omega) (block_bound p hp.pos f hf j)]
end
end A329105.CuspMomentCuts
end
/- CuspFamilySupport -/
section
namespace A329105.CuspFamilySupport
open PowerSeries CartierResidue CuspSeries CuspMomentCuts
open scoped PowerSeries Pointwise
noncomputable section
private def CBound (w:XYZ →+ ℤ) (f:Coeff) (r:ℕ) :=
 ∀ e,f.coeff e≠0 → (w e).natAbs ≤ r
private def WBound (w:XYZ →+ ℤ) (F:L) (r:ℕ):=∀ n:ℕ,CBound w (coeff n F) r
private lemma cb_zero (w:XYZ →+ ℤ) (r:ℕ):CBound w 0 r:=by intro e he; exact (he rfl).elim
private lemma cb_add {w:XYZ →+ ℤ} {r:ℕ} {a b:Coeff} (ha:CBound w a r) (hb:CBound w b r) :
   CBound w (a+b) r:=by
 intro e he
 by_cases hn:a.coeff e=0
 · apply hb
   intro H
   exact he (by simp [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hn,H])
 · exact ha e hn
private lemma cb_mul {w:XYZ →+ ℤ} {r s:ℕ} {a b:Coeff} (ha:CBound w a r) (hb:CBound w b s) :
   CBound w (a*b) (r+s):=by
 intro e he
 have h:=AddMonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.mpr he)
 obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.1 h
 rw [map_add]
 exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ha x (Finsupp.mem_support_iff.mp hx)) (hb y (Finsupp.mem_support_iff.mp hy)))
private lemma cb_sum {ι:Type*} (w:XYZ →+ ℤ) (r:ℕ) (s:Finset ι) (g:ι → Coeff)
   (h:∀ i∈s,CBound w (g i) r):CBound w (∑ i∈s,g i) r:=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa only [Finset.sum_empty] using cb_zero w r
 | @insert j s hj ih =>
   rw [Finset.sum_insert hj]
   exact cb_add (h _ (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private lemma WBound.mono {w:XYZ →+ ℤ} {r s:ℕ} {F:L} (h:WBound w F r) (hr:r ≤ s):WBound w F s :=
 fun n e he => (h n e he).trans hr
private lemma WBound.add {w:XYZ →+ ℤ} {r:ℕ} {F G:L} (hF:WBound w F r) (hG:WBound w G r) :
   WBound w (F+G) r:=by intro n; rw [map_add]; exact cb_add (hF n) (hG n)
private lemma WBound.neg {w:XYZ →+ ℤ} {r:ℕ} {F:L} (hF:WBound w F r):WBound w (-F) r:=by
 intro n e he
 simp only [map_neg,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,neg_ne_zero] at he
 exact hF n e he
private lemma WBound.mul {w:XYZ →+ ℤ} {r s:ℕ} {F G:L} (hF:WBound w F r) (hG:WBound w G s) :
   WBound w (F*G) (r+s):=by
 intro n; rw [coeff_mul]
 exact cb_sum _ _ _ _ (fun i _ => cb_mul (hF i.1) (hG i.2))
private lemma WBound.scalar (w:XYZ →+ ℤ) (a:ℤ⟦X⟧):WBound w (a.map (Int.castRingHom Coeff)) 0:=by
 intro n e hn
 rw [coeff_map] at hn
 have h₀:e=0:=by
   by_contra he
   apply hn
   have H:=coeff_int_mul (1:Coeff) (coeff n a) e
   rw [mul_one] at H
   change (↑(coeff n a):Coeff).coeff e=0
   rw [H]
   change coeff n a*(AddMonoidAlgebra.single (0:XYZ) (1:ℤ)).coeff e=0
   simp [AddMonoidAlgebra.coeff_single,Ne.symm he]
 simp [h₀]
private lemma WBound.axis (w:XYZ →+ ℤ) (v:XYZ) (r:ℕ) (h:(w v).natAbs ≤ r) :
   WBound w (PowerSeries.C (CuspSeries.axis v)) r:=by
 intro n e he
 rw [PowerSeries.coeff_C] at he
 split_ifs at he with hn
 · have H:e=v:=by
     by_contra hn
     exact he (by simp [CuspSeries.axis,AddMonoidAlgebra.coeff_single,Ne.symm hn])
   simpa only [H] using h
 · exact (he rfl).elim
private lemma WBound.one (w:XYZ →+ ℤ):WBound w (1:L) 0:=by
 simpa only [map_one] using WBound.scalar w (1:ℤ⟦X⟧)
private lemma WBound.X (w:XYZ →+ ℤ):WBound w (PowerSeries.X:L) 0:=by
 simpa only [map_X] using WBound.scalar w (PowerSeries.X:ℤ⟦X⟧)
private lemma WBound.cPlus (w:XYZ →+ ℤ):WBound w CuspSeries.cPlus 0:=by
 have he:PowerSeries.map (Int.castRingHom Coeff) (1+4*PowerSeries.X:ℤ⟦X⟧)=CuspSeries.cPlus:=by
   simp only [CuspSeries.cPlus,map_add,map_one,map_mul,map_ofNat,map_X]
 rw [←he]
 exact WBound.scalar w _
private lemma WBound.PA (w:XYZ →+ ℤ) (r:ℕ) (h:(w (1,0,0)).natAbs ≤ r):WBound w CuspSeries.PA r:=by
 have hn:(w (-1,0,0)).natAbs ≤ r:=by
   change (w (-((1,0,0):XYZ))).natAbs ≤ r
   rwa [map_neg,Int.natAbs_neg]
 have hone:=(WBound.one w).mono (Nat.zero_le r)
 exact hone.add (by simpa only [zero_add] using (WBound.X w).mul ((hone.add (WBound.axis w _ _ h)).add (WBound.axis w _ _ hn)))
private lemma WBound.PB (w:XYZ →+ ℤ) (v:XYZ) (r:ℕ) (h:(w v).natAbs ≤ r):WBound w (CuspSeries.PB v) r:=by
 have hn:(w (-v)).natAbs ≤ r:=by rwa [map_neg,Int.natAbs_neg]
 have h1:=(WBound.cPlus w).mono (Nat.zero_le r)
 have h2:=(WBound.X w).mul (WBound.axis w _ _ h)
 have h3:=(WBound.cPlus w).mul (WBound.axis w _ _ hn)
 simpa only [CuspSeries.PB,zero_add] using (h1.add (by simpa only [zero_add] using h2)).add (by simpa only [zero_add] using h3)
private def scale:ℤ⟦X⟧:=(1+4*PowerSeries.X)*(1+3*PowerSeries.X)
private theorem scale_unit:IsUnit scale:=by rw [isUnit_iff_constantCoeff]; simp [scale]
private lemma scale_map:PowerSeries.map (Int.castRingHom Coeff) scale=lambdaBar:=by
 simp only [scale,lambdaBar,cPlus,cMinus,map_mul,map_add,map_one,map_ofNat,map_X]
private lemma bound_f (w:XYZ →+ ℤ) (r s t:ℕ) (h₁:(w (1,0,0)).natAbs ≤ r)
   (h₂:(w (0,1,0)).natAbs ≤ s) (h₃:(w (0,0,1)).natAbs ≤ t):WBound w CuspSeries.f (r+s+t):=by
 let inv:ℤ⟦X⟧:=(↑(scale_unit.unit⁻¹):ℤ⟦X⟧)
 have hInv:(PowerSeries.map (Int.castRingHom Coeff) inv)*lambdaBar=1:=by
   rw [←scale_map,←map_mul,←scale_unit.unit_spec]
   change PowerSeries.map (Int.castRingHom Coeff) (((↑(scale_unit.unit⁻¹):ℤ⟦X⟧))*↑scale_unit.unit)=1
   rw [←Units.val_mul,inv_mul_cancel,Units.val_one,map_one]
 have he:CuspSeries.f=(-familyBar)*PowerSeries.map (Int.castRingHom Coeff) inv:=by
   calc
     _=CuspSeries.f*lambdaBar*(PowerSeries.map (Int.castRingHom Coeff) inv):=by rw [mul_assoc,mul_comm lambdaBar,hInv,mul_one]
     _=_:=by rw [f_mul_lambda]
 have hScale:=(WBound.scalar w scale).mono (Nat.zero_le (r+s+t))
 rw [scale_map] at hScale
 have hfamily:WBound w familyBar (r+s+t):=by
   have hm:WBound w (PowerSeries.X*CuspSeries.PA*CuspSeries.PB (0,1,0)*CuspSeries.PB (0,0,1)) (r+s+t):=by
     simpa only [zero_add] using (((WBound.X w).mul (WBound.PA w r h₁)).mul (WBound.PB w _ s h₂)).mul (WBound.PB w _ t h₃)
   simpa only [familyBar,sub_eq_add_neg] using hm.add hScale.neg
 rw [he]
 simpa only [add_zero] using hfamily.neg.mul (WBound.scalar w inv)
private def wx:XYZ →+ ℤ where
 toFun e:=e.1
 map_zero':=rfl
 map_add' _ _:=rfl
private def wy:XYZ →+ ℤ where
 toFun e:=e.2.1
 map_zero':=rfl
 map_add' _ _:=rfl
private def wz:XYZ →+ ℤ where
 toFun e:=e.2.2
 map_zero':=rfl
 map_add' _ _:=rfl
theorem bounded_f:Bounded CuspSeries.f 1:=by
 have Hx:=bound_f wx 1 0 0 (by decide) (by decide) (by decide)
 have Hy:=bound_f wy 0 1 0 (by decide) (by decide) (by decide)
 have Hz:=bound_f wz 0 0 1 (by decide) (by decide) (by decide)
 intro n e he
 exact ⟨Hx n e he,Hy n e he,Hz n e he⟩
end
end A329105.CuspFamilySupport
end
/- CuspMomentConnection -/
section
namespace A329105.CuspMomentConnection
open PowerSeries CuspSeries CuspPrecision CuspMomentCuts OrdinaryRatios
open scoped PowerSeries
noncomputable section
abbrev S:=ℤ⟦X⟧
abbrev D:=PowerSeries.derivative ℤ
def U (p:ℕ) (hp:p.Prime) (j:ℕ):S :=
 ctPS (PaddedBlocks.block (sigma p hp.ne_zero) (low p CuspSeries.f) j)
def A (p n:ℕ):S:=cuspMoment (p^n)
def B (p m n:ℕ):S:=cuspMoment (p^n*m)
lemma U_dvd (p:ℕ) (hp:p.Prime) (j:ℕ):(p:S)^j ∣ U p hp j:=by
 have hd:=PaddedBlocks.block_precision (p:L) (sigma p hp.ne_zero) (map_natCast _ _)
   (low p CuspSeries.f) (fun n hn => PaddedBlocks.power_precision p hp _ _ (frobenius_precision p hp _) n hn) j
 have hc:(p:L)^j=(↑((p:ℤ)^j):L):=by push_cast; rfl
 rw [hc] at hd
 simpa only [U,Int.cast_pow,Int.cast_natCast] using ct_dvd hd
lemma U_zero (p:ℕ) (hp:p.Prime):U p hp 0=cuspMoment p:=by
 rw [U,PaddedBlocks.block_eq,Finset.range_zero,Finset.sum_empty,sub_zero,PaddedBlocks.digits_powers p hp.pos]
 simp [cuspMoment]
lemma A_rec (p:ℕ) (hp:p.Prime) (n:ℕ) (hn:0 < n) :
   A p n=∑ j ∈ Finset.range n,U p hp j*twist (tau p hp.ne_zero) (j+1) (A p (n-1-j)) :=
 pure_recurrence p hp _ CuspFamilySupport.bounded_f n hn
lemma B_rec (p:ℕ) (hp:p.Prime) (m n:ℕ) (hm:0 < m) (hn:0 < n) :
   (p:S)^n ∣ B p m n-∑ j ∈ Finset.range n,U p hp j*twist (tau p hp.ne_zero) (j+1) (B p m (n-1-j)) :=
 multiple_recurrence p hp _ CuspFamilySupport.bounded_f m n hm hn
lemma const_moment (m:ℕ):constantCoeff (cuspMoment m)=1:=by
 rw [← coeff_zero_eq_constantCoeff_apply,cuspMoment,coeff_ctPS,coeff_zero_eq_constantCoeff_apply,map_pow,f_constant,one_pow]
 simp
private theorem unit_A (p n:ℕ):IsUnit (A p n):=by rw [isUnit_iff_constantCoeff,A,const_moment]; simp
def V (p n:ℕ):S:=↑((unit_A p n).unit⁻¹)
theorem A_mul_V (p n:ℕ):A p n*V p n=1:=by
 let u:=(unit_A p n).unit
 change A p n*(↑u⁻¹:S)=1
 calc
   _=(u:S)*(↑u⁻¹:S):=congrArg (fun x:S => x*(↑u⁻¹:S)) (unit_A p n).unit_spec.symm
   _=1:=by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
def connection (p n:ℕ):S:=D (A p n)*V p n
private lemma tau_derivative (p:ℕ) (hp:p.Prime) (G:S) :
   D (tau p hp.ne_zero G)=((p:S)*X^(p-1))*tau p hp.ne_zero (D G):=by
 unfold tau
 change D (PowerSeries.expand p hp.ne_zero G)=((p:S)*X^(p-1))*PowerSeries.expand p hp.ne_zero (D G)
 rw [PowerSeries.expand_apply,PowerSeries.expand_apply,
   PowerSeries.derivative_subst (HasSubst.X_pow hp.ne_zero),D.leibniz_pow,
   PowerSeries.derivative_X,smul_eq_mul,mul_one,nsmul_eq_mul,mul_comm]
theorem multiple_derivative (p:ℕ) (hp:p.Prime) (m n:ℕ) (hm:0 < m) :
   (p:S)^n ∣ D (B p m n)-connection p n*B p m n :=
 derivative_of_moments D (p:S) (tau p hp.ne_zero) (map_natCast _ _) (D.map_natCast p)
   ((p:S)*X^(p-1)) (dvd_mul_right _ _) (tau_derivative p hp) (U p hp) (A p) (B p m) (V p)
   (A_mul_V p) (U_dvd p hp) (A_rec p hp) (fun j hj => B_rec p hp m j hm hj) n
theorem connection_step (p:ℕ) (hp:p.Prime) (n:ℕ) :
   (p:S)^n ∣ connection p (n+1)-connection p n :=
 pure_connection_step D (p:S) (tau p hp.ne_zero) (map_natCast _ _) (D.map_natCast p)
   ((p:S)*X^(p-1)) (dvd_mul_right _ _) (tau_derivative p hp) (U p hp) (A p) (V p)
   (A_mul_V p) (U_dvd p hp) (A_rec p hp) n
theorem connection_stable (p:ℕ) (hp:p.Prime) (r n N:ℕ) (hr:r≤ n) (hn:n≤ N) :
   (p:S)^r ∣ connection p N-connection p n:=by
 induction N with
 | zero => simp [show n=0 by omega]
 | succ N ih =>
   by_cases h:n=N+1
   · simp [h]
   have he:=(pow_dvd_pow (p:S) (show r≤ N by omega)).trans (connection_step p hp N)
   simpa only [sub_add_sub_cancel] using dvd_add he (ih (by omega))
private lemma series_dvd (a:ℤ) (F:S) (h:∀ i,a ∣ coeff i F):(a:S) ∣ F:=by
 refine ⟨PowerSeries.mk (fun n => coeff n F/a),?_⟩
 ext n
 rw [← map_intCast (PowerSeries.C:ℤ →+* S),coeff_C_mul,coeff_mk]
 exact (Int.mul_ediv_cancel' (h n)).symm
private lemma extract (a:ℤ) (F:S) (h:(a:S) ∣ F) (i:ℕ):a ∣ coeff i F:=by
 obtain ⟨g,rfl⟩:=h
 rw [← map_intCast (PowerSeries.C:ℤ →+* S),coeff_C_mul]
 exact dvd_mul_right _ _
private lemma mul_coeff_precision (a:ℤ) (A B:S) (j:ℕ) (h:∀ i≤ j,a ∣ coeff i B) :
   a ∣ coeff j (A*B):=by
 rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 apply Finset.dvd_sum
 intro i hi
 exact dvd_mul_of_dvd_right (h (j-i) (Nat.sub_le _ _)) _
private lemma connection_mul_A (p n:ℕ):connection p n*A p n=D (A p n):=by
 rw [connection,mul_assoc,mul_comm (V p n),A_mul_V,mul_one]
theorem period_connection (p:ℕ) (hp:p.Prime) (r n:ℕ) (hr:r≤ n) :
   (p:S)^r ∣ connection p n*period-D period:=by
 have hc:(p:S)^r=(↑((p:ℤ)^r):S):=by push_cast; rfl
 rw [hc]
 apply series_dvd
 intro j
 let N:=n+j+1+r
 have hN:n≤ N:=by dsimp [N]; omega
 have sd:=connection_stable p hp r n N hr hN
 rw [hc] at sd
 have hprec (k:ℕ) (hk:k≤ j+1):(p:ℤ)^r ∣ coeff k (A p N)-coeff k period :=
   cuspMoment_approx_ge p hp k r N (by dsimp [N]; omega)
 have he:connection p n*period-D period=(connection p n-connection p N)*period+
     (connection p N*(period-A p N)+(D (A p N)-D period)):=by
   linear_combination (connection_mul_A p N)
 rw [he,map_add,map_add]
 apply dvd_add
 · exact extract _ _ (dvd_mul_of_dvd_left (by rw [←neg_sub]; exact dvd_neg.mpr sd) _) j
 · apply dvd_add
   · apply mul_coeff_precision
     intro i hi
     rw [map_sub,← neg_sub]
     exact dvd_neg.mpr (hprec i (by omega))
   · rw [map_sub,coeff_derivative,coeff_derivative,← sub_mul]
     exact dvd_mul_of_dvd_left (hprec (j+1) le_rfl) _
theorem finite_period_congruence (p:ℕ) (hp:p.Prime) (r n:ℕ) (hr:r≤ n) :
   (p:S)^r ∣ D (A p n)*period-D period*A p n:=by
 have h:=dvd_mul_of_dvd_left (period_connection p hp r n hr) (A p n)
 convert h using 1
 rw [sub_mul,mul_right_comm (connection p n),connection_mul_A]
lemma digit_step (p:ℕ) (hp:p.Prime) (n:ℕ) :
   (p:S) ∣ A p (n+1)-cuspMoment p*tau p hp.ne_zero (A p n):=by
 rw [A_rec p hp (n+1) (by omega),Finset.sum_range_succ']
 simp only [Nat.add_sub_cancel,Nat.sub_zero,U_zero,twist_succ,twist_zero,add_sub_cancel_right]
 apply Finset.dvd_sum
 intro j hj
 exact dvd_mul_of_dvd_left ((dvd_pow_self (p:S) (Nat.succ_ne_zero j)).trans (U_dvd p hp (j+1))) _
theorem period_digit (p:ℕ) (hp:p.Prime) :
   (p:S) ∣ period-cuspMoment p*tau p hp.ne_zero period:=by
 rw [← Int.cast_natCast]
 apply series_dvd
 intro d
 let n:=d+1
 have he:period-cuspMoment p*tau p hp.ne_zero period =
     (period-A p (n+1))+(A p (n+1)-cuspMoment p*tau p hp.ne_zero (A p n))+
       cuspMoment p*tau p hp.ne_zero (A p n-period):=by
   rw [map_sub]
   ring
 rw [he,map_add,map_add]
 have hap (j:ℕ) (hj:j≤ d):(p:ℤ) ∣ coeff j (A p n)-coeff j period:=by
   simpa only [A,pow_one] using cuspMoment_approx_ge p hp j 1 n (by dsimp [n]; omega)
 have hap':(p:ℤ) ∣ coeff d (A p (n+1))-coeff d period:=by
   simpa only [A,pow_one] using cuspMoment_approx_ge p hp d 1 (n+1) (by dsimp [n]; omega)
 apply dvd_add
 · apply dvd_add
   · rw [map_sub,← neg_sub]
     exact dvd_neg.mpr hap'
   · exact extract (p:ℤ) _ (by simpa only [Int.cast_natCast] using digit_step p hp n) d
 · apply mul_coeff_precision
   intro j hj
   change (p:ℤ) ∣ coeff j (PowerSeries.expand p hp.ne_zero (A p n-period))
   rw [coeff_expand]
   split_ifs
   · rw [map_sub]
     exact hap _ ((Nat.div_le_self _ _).trans hj)
   · exact dvd_zero _
private lemma red_tau (p:ℕ) (hp:p.Prime) (G:S) :
   let red:=PowerSeries.map (Int.castRingHom (ZMod p))
   red (tau p hp.ne_zero G)=(red G)^p:=by
 let _:Fact p.Prime:=⟨hp⟩
 let red:=PowerSeries.map (Int.castRingHom (ZMod p))
 change PowerSeries.map (Int.castRingHom (ZMod p)) (PowerSeries.expand p hp.ne_zero G)=_
 rw [PowerSeries.map_expand]
 have hf:PowerSeries.map (frobenius (ZMod p) p) (PowerSeries.expand p hp.ne_zero (red G))=(red G)^p :=
   MvPowerSeries.map_frobenius_expand p hp.ne_zero
 rw [ZMod.frobenius_zmod,PowerSeries.map_id] at hf
 exact hf
private lemma red_step (p:ℕ) (hp:p.Prime) (G T:S)
   (h:(p:S) ∣ G - cuspMoment p*tau p hp.ne_zero T) :
   let red:=PowerSeries.map (Int.castRingHom (ZMod p))
   red G=red (cuspMoment p)*(red T)^p:=by
 let red:=PowerSeries.map (Int.castRingHom (ZMod p))
 have he:=map_dvd red h
 have hz:red (p:S)=0:=by
   rw [map_natCast,← map_natCast (PowerSeries.C:ZMod p →+* PowerSeries (ZMod p)),ZMod.natCast_self,map_zero]
 rw [hz,zero_dvd_iff,map_sub,map_mul,sub_eq_zero,red_tau p hp] at he
 exact he
theorem period_frobenius (p:ℕ) (hp:p.Prime) :
   let red:=PowerSeries.map (Int.castRingHom (ZMod p))
   red period=red (cuspMoment p)*(red period)^p :=
 red_step p hp _ _ (period_digit p hp)
theorem finite_frobenius (p:ℕ) (hp:p.Prime) (n:ℕ) :
   let red:=PowerSeries.map (Int.castRingHom (ZMod p))
   red (A p (n+1))=red (cuspMoment p)*(red (A p n))^p :=
 red_step p hp _ _ (digit_step p hp n)
end
end A329105.CuspMomentConnection
end
/- MomentPolynomials -/
section
namespace A329105.MomentPolynomials
open PowerSeries CuspSeries CuspPrecision CuspMomentCuts
open scoped PowerSeries
noncomputable section
abbrev ZP:=Polynomial ℤ
abbrev LP:=Polynomial Coeff
abbrev S:=PowerSeries ℤ
def scale:ZP:=(1+4*Polynomial.X)*(1+3*Polynomial.X)
def ca:LP:=1+Polynomial.X*(1+Polynomial.C (axis (1,0,0))+Polynomial.C (axis (-1,0,0)))
def c4:LP:=1+4*Polynomial.X
def cb (v:CartierResidue.XYZ):LP:=c4+Polynomial.X*Polynomial.C (axis v)+c4*Polynomial.C (axis (-v))
def negFamily:LP:=scale.map (Int.castRingHom Coeff)-Polynomial.X*ca*cb (0,1,0)*cb (0,0,1)
def ctPoly (f:LP):ZP :=
 ⟨AddMonoidAlgebra.ofCoeff (f.toFinsupp.coeff.mapRange ctCoeff (map_zero ctCoeff))⟩
@[simp] theorem ctPoly_coeff (f:LP) (n:ℕ):(ctPoly f).coeff n=ctCoeff (f.coeff n):=by
 rw [ctPoly,Polynomial.coeff_ofFinsupp]
 change (Finsupp.mapRange ctCoeff (map_zero ctCoeff) f.toFinsupp.coeff) n=ctCoeff (f.coeff n)
 rw [Finsupp.mapRange_apply,Polynomial.toFinsupp_apply]
def numerator (m:ℕ):ZP:=ctPoly (negFamily^(m-1))
private lemma ct_swap (s:S) (F:L):ctPS (PowerSeries.map (Int.castRingHom Coeff) s*F)=s*ctPS F:=by
 apply PowerSeries.ext
 intro n
 rw [coeff_ctPS]
 change ctCoeff (coeff n (PowerSeries.map (Int.castRingHom Coeff) s*F))=_
 rw [coeff_mul,coeff_mul,map_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw [coeff_map,coeff_ctPS]
 exact CartierResidue.coeff_int_mul (coeff i.2 F) (coeff i.1 s) 0
private lemma coe_nat {R:Type*} [Semiring R] (n:ℕ):((n:Polynomial R):PowerSeries R)=(n:PowerSeries R) :=
 map_natCast Polynomial.coeToPowerSeries.ringHom n
private lemma mapScale:PowerSeries.map (Int.castRingHom Coeff) (scale: S)=lambdaBar:=by
 have h4:=coe_nat (R:=ℤ) 4
 have h3:=coe_nat (R:=ℤ) 3
 simp only [Nat.cast_ofNat] at h4 h3
 have he:(scale:S)=(1+4*X)*(1+3*X):=by
   simp only [scale,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_X,h4,h3]
 rw [he]
 simp only [lambdaBar,cPlus,cMinus,map_mul,map_add,map_one,map_ofNat,map_X]
private lemma family_eq:(negFamily:L)= -familyBar:=by
 have hσ:((scale.map (Int.castRingHom Coeff):LP):L)=lambdaBar:=by
   rw [Polynomial.polynomial_map_coe,mapScale]
 have ha:(ca:L)=PA:=by simp [ca,PA]
 have h4:=coe_nat (R:=Coeff) 4
 simp only [Nat.cast_ofNat] at h4
 have hc:(c4:L)=cPlus:=by
   simp only [c4,cPlus,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_one,Polynomial.coe_X,h4]
 have hb (v:CartierResidue.XYZ):(cb v:L)=PB v:=by
   simp only [cb,PB,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,hc]
 simp only [negFamily,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_X,hσ,ha,hb,familyBar,neg_sub]
theorem moment_numerator (m:ℕ):(scale:S)^(m-1)*cuspMoment m=(numerator m:S):=by
 rw [cuspMoment,← ct_swap,map_pow,mapScale,← mul_pow,mul_comm lambdaBar,f_mul_lambda,← family_eq]
 apply PowerSeries.ext
 intro n
 rw [← Polynomial.coe_pow,coeff_ctPS,Polynomial.coeff_coe,Polynomial.coeff_coe]
 rw [numerator,ctPoly_coeff]
 rfl
def derivativeNumerator (m:ℕ):ZP :=
 (numerator m).derivative*scale-((m-1:ℕ):ZP)*numerator m*scale.derivative
private lemma scaled_diff (s B N:S) (k:ℕ) (h:s^k*B=N) :
   s^(k+1)*PowerSeries.derivative ℤ B=PowerSeries.derivative ℤ N*s-(k:S)*N*PowerSeries.derivative ℤ s:=by
 have he:=congrArg (PowerSeries.derivative ℤ) h
 cases k with
 | zero =>
   simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,sub_zero] at he ⊢
   rw [Nat.zero_add,pow_one,he,mul_comm]
 | succ k =>
   simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one] at he
   rw [pow_succ s (k+1)]
   push_cast at he ⊢
   linear_combination s*he - (( (k:ℕ):S)+1)*PowerSeries.derivative ℤ s*h
theorem derivative_numerator (m:ℕ) (hm:0 < m) :
   (scale:S)^m*PowerSeries.derivative ℤ (cuspMoment m)=(derivativeNumerator m:S):=by
 have hn:=scaled_diff (scale:S) (cuspMoment m) (numerator m:S) (m-1) (moment_numerator m)
 rwa [Nat.sub_add_cancel hm,PowerSeries.derivative_coe,PowerSeries.derivative_coe,←coe_nat,
   ← Polynomial.coe_mul,← Polynomial.coe_mul,← Polynomial.coe_mul,← Polynomial.coe_sub] at hn
theorem scaled_moment (m:ℕ) (hm:0 < m):(scale:S)^m*cuspMoment m=(scale:S)*(numerator m:S):=by
 have hk:m=m-1+1:=(Nat.sub_add_cancel hm).symm
 calc
   _=(scale:S)*((scale:S)^(m-1)*cuspMoment m):=by
     conv_lhs => lhs; arg 2; rw [hk]
     rw [pow_succ',mul_assoc]
   _=_:=congrArg (fun x:S => (scale:S)*x) (moment_numerator m)
theorem polynomial_period (p:ℕ) (hp:p.Prime) (r n:ℕ) (hr:r≤ n) :
   (p:S)^r ∣ (derivativeNumerator (p^n):S)*period-
     (scale:S)*(numerator (p^n):S)*PowerSeries.derivative ℤ period:=by
 have hm:0 < p^n:=pow_pos hp.pos n
 let m:=p^n
 change (p:S)^r ∣ (derivativeNumerator m:S)*period-
   (scale:S)*(numerator m:S)*PowerSeries.derivative ℤ period
 have h:=CuspMomentConnection.finite_period_congruence p hp r n hr
 change (p:S)^r ∣ PowerSeries.derivative ℤ (cuspMoment m)*period-
   PowerSeries.derivative ℤ period*cuspMoment m at h
 have he:=scaled_moment m hm
 have heq:(derivativeNumerator m:S)*period-(scale:S)*(numerator m:S)*PowerSeries.derivative ℤ period =
     (scale:S)^m*(PowerSeries.derivative ℤ (cuspMoment m)*period-PowerSeries.derivative ℤ period*cuspMoment m):=by
   rw [← derivative_numerator m hm,← he]
   ring
 rw [heq]
 exact dvd_mul_of_dvd_right h _
end
end A329105.MomentPolynomials
end
/- MomentTransport -/
section
namespace A329105.MomentTransport
open PowerSeries CuspSeries CuspPrecision MomentPolynomials
theorem clear_relation {R:Type*} [CommRing R] (q α β γ as at' bs bt hs ht ds dt:R)
   (hhs:IsUnit hs) (hht:IsUnit ht)
   (hS:q ∣ bs*hs-as*ds) (hT:q ∣ bt*ht-at'*dt)
   (h:α*ds*ht-β*dt*hs-γ*hs*ht=0) :
   q ∣ α*bs*at'-β*bt*as-γ*as*at':=by
 obtain ⟨u,rfl⟩:=hhs
 obtain ⟨v,rfl⟩:=hht
 have hdiv:=dvd_sub (dvd_mul_of_dvd_right hS (α*at'*(v:R)))
   (dvd_mul_of_dvd_right hT (β*as*(u:R)))
 have he:α*at'*(v:R)*(bs*(u:R)-as*ds)-β*as*(u:R)*(bt*(v:R)-at'*dt) =
     (α*bs*at'-β*bt*as-γ*as*at')*((u:R)*(v:R)):=by
   linear_combination -(as*at')*h
 rw [he] at hdiv
 have hd:=dvd_mul_of_dvd_left hdiv (↑((u*v)⁻¹):R)
 rw [mul_assoc, ← Units.val_mul u v] at hd
 change q ∣ (α*bs*at'-β*bt*as-γ*as*at')*((↑(u*v):R)*(↑((u*v)⁻¹):R)) at hd
 simpa only [← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] using hd
theorem polynomial_curve {R:Type*} [CommRing R] (p:ℕ) (hp:p.Prime) (r n:ℕ) (hr:r≤ n)
   (evS evT:S →+* R) (α β γ:R) (hS:IsUnit (evS period)) (hT:IsUnit (evT period))
   (h:α*evS (derivative ℤ period)*evT period-β*evT (derivative ℤ period)*evS period-
     γ*evS period*evT period=0) :
   (p:R)^r ∣ α*evS (derivativeNumerator (p^n))*evT ((scale:S)*(numerator (p^n):S))-
     β*evT (derivativeNumerator (p^n))*evS ((scale:S)*(numerator (p^n):S))-
     γ*evS ((scale:S)*(numerator (p^n):S))*evT ((scale:S)*(numerator (p^n):S)):=by
 have h1:=map_dvd evS (polynomial_period p hp r n hr)
 have h2:=map_dvd evT (polynomial_period p hp r n hr)
 simp only [map_pow,map_natCast,map_sub,map_mul] at h1 h2
 simp only [map_mul]
 exact clear_relation _ α β γ _ _ _ _ _ _ _ _ hS hT h1 h2 h
end A329105.MomentTransport
end
/- CurveIntegralChart -/
section
namespace A329105.CurveIntegralChart
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R S:Type*} [CommRing R] [CommRing S]
def atBranch (x:R⟦X⟧) (hx:constantCoeff x=0):ℤ⟦X⟧ →+* R⟦X⟧ :=
 (substAlgHom (HasSubst.of_constantCoeff_zero' hx)).toRingHom.comp (PowerSeries.map (Int.castRingHom R))
lemma atBranch_apply (x:R⟦X⟧) (hx:constantCoeff x=0) (f:ℤ⟦X⟧) :
   atBranch x hx f=subst x (PowerSeries.map (Int.castRingHom R) f):=by
 simp only [atBranch,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,coe_substAlgHom]
lemma unit_period (x:R⟦X⟧) (hx:constantCoeff x=0):IsUnit (atBranch x hx CuspSeries.period):=by
 have H:IsUnit CuspSeries.period:=by rw [isUnit_iff_constantCoeff,CuspSeries.constant_period]; exact isUnit_one
 exact H.map (atBranch x hx)
end
end A329105.CurveIntegralChart
end
/- IntegralCorrespondence -/
section
namespace A329105.IntegralCorrespondence
open PowerSeries CurveIntegralChart
open scoped PowerSeries
noncomputable section
variable {R S:Type*} [CommRing R] [CommRing S]
def rad {U:Type*} [CommRing U] (x:U):=(1-x)*(1+4*x)*(1-5*x)
def gauge (half:R) (x:R⟦X⟧):R⟦X⟧:=x*CurveCusp.root (rad x) half
lemma gauge_sq (half:R) (hh:(2:R)*half=1) (x:R⟦X⟧) (hx:constantCoeff x=0) :
   gauge half x^2=x^2*rad x:=by
 rw [gauge,mul_pow,CurveCusp.root_sq _ (by simp [rad,hx]) _ hh]
lemma map_derivative (φ:R →+* S) (f:R⟦X⟧) :
   map φ (derivative R f)=derivative S (map φ f):=by
 ext n; simp only [coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]
private lemma map_chart_const (φ:R →+* S) (x:R⟦X⟧) (hx:constantCoeff x=0):constantCoeff (map φ x)=0:=by
 rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hx,map_zero]
lemma map_atBranch (φ:R →+* S) (x:R⟦X⟧) (hx:constantCoeff x=0) (f:ℤ⟦X⟧) :
   map φ (atBranch x hx f)=atBranch (map φ x) (map_chart_const φ x hx) f:=by
 unfold atBranch
 simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
 rw [coe_substAlgHom,coe_substAlgHom]
 have he:=PowerSeries.map_subst (h:=φ) (HasSubst.of_constantCoeff_zero' hx) (PowerSeries.map (Int.castRingHom R) f)
 change (map φ) (subst x ((map (Int.castRingHom R)) f))=subst ((map φ) x) ((map φ) ((map (Int.castRingHom R)) f)) at he
 rw [he]
 congr 1
 ext n
 simp only [coeff_map,Int.coe_castRingHom,map_intCast]
lemma atBranch_derivative (x:R⟦X⟧) (hx:constantCoeff x=0) (f:ℤ⟦X⟧) :
   derivative R (atBranch x hx f)=derivative R x*atBranch x hx (derivative ℤ f):=by
 simp only [atBranch_apply,derivative_subst (HasSubst.of_constantCoeff_zero' hx),map_derivative]
 ring
def num (t' s':R⟦X⟧):=t'^2*rad t'*(derivative R s')^2
lemma squared_derivative {K:Type*} [CommRing K]
   (D:K → K) (hD:∀ a b,D (a*b)=a*D b+b*D a) (N Q Ht Hs:K) (hu:IsUnit Ht)
   (h:N*Ht^2=Q*Hs^2) :
   2*N*Q*(D Hs*Ht-D Ht*Hs)-(D N*Q-D Q*N)*Hs*Ht=0:=by
 have hd:=congrArg D h
 simp only [pow_two,hD] at hd
 apply hu.mul_right_cancel
 rw [zero_mul]
 linear_combination -(Q*Hs)*hd+(2*Q*D Hs+Hs*D Q)*h
lemma compare_hasse {K:Type*} [CommRing K] (p m:ℕ) (hm:p=2*m+1)
   (N Q Ht Hs Bt Bs:K) (hHt:IsUnit Ht) (hHs:IsUnit Hs)
   (h:N*Ht^2=Q*Hs^2) (ht:Ht=Bt*Ht^p) (hs:Hs=Bs*Hs^p):Bs*N^m=Bt*Q^m:=by
 have he:=congrArg (·^m) h
 simp only [mul_pow,←pow_mul] at he
 have hx:Ht^p=Ht^(2*m)*Ht:=by rw [hm,pow_succ]
 have hy:Hs^p=Hs^(2*m)*Hs:=by rw [hm,pow_succ]
 apply ((hHt.pow p).mul hHs).mul_right_cancel
 calc
   _=Bs*(N^m*Ht^(2*m))*Ht*Hs:=by rw [hx]; ring
   _=Bs*(Q^m*Hs^(2*m))*Ht*Hs:=by rw [he]
   _=Q^m*Ht*(Bs*Hs^p):=by rw [hy]; ring
   _=Q^m*Ht*Hs:=by rw [← hs]
   _=_:=by nth_rw 1 [ht]; ring
end
end A329105.IntegralCorrespondence
end
/- IntegralHecke7 -/
section
namespace A329107.IntegralHecke
open A329105 PowerSeries IntegralCorrespondence CurveIntegralChart
open HeckeCusp
noncomputable section
abbrev ZS:=PowerSeries ℤ
abbrev RS:=PowerSeries ℚ
abbrev castQ:ℤ →+* ℚ:=Int.castRingHom ℚ
variable {R:Type*} [CommRing R]
def branch (z:(PowerSeries R)ˣ):PowerSeries R:=X^7*(↑z⁻¹:PowerSeries R)
@[simp] theorem branch_const (z:(PowerSeries R)ˣ):constantCoeff (branch z)=0:=by simp [branch]
def branchDen (q:PowerSeries R):=49*q^2*rad q
private lemma map_euler (ρ:ℤ →+* R) (f:ZS) :
   PowerSeries.map ρ (PeriodEquation.euler f)=PeriodEquation.euler (PowerSeries.map ρ f):=by
 ext n
 simp [PeriodEquation.coeff_euler]
private lemma map_iterate_euler (ρ:ℤ →+* R) (f:ZS) (k:ℕ) :
   PowerSeries.map ρ ((PeriodEquation.euler (R:=ℤ))^[k] f)=
     (PeriodEquation.euler (R:=R))^[k] (PowerSeries.map ρ f):=by
 induction k with
 | zero => rfl
 | succ k ih => rw [Function.iterate_succ_apply',map_euler,ih,Function.iterate_succ_apply']
private lemma map_operator (ρ:ℤ →+* R) (f:ZS) :
   PowerSeries.map ρ (PeriodEquation.applyOperator f)=PeriodEquation.applyOperator (PowerSeries.map ρ f):=by
 simp only [PeriodEquation.applyOperator,PeriodEquation.row,map_sum,map_mul,map_pow,map_X,map_intCast,map_iterate_euler]
private lemma constantCoeff_map {S:Type*} [CommRing S] (ρ:R →+* S) (f:PowerSeries R) :
   constantCoeff (PowerSeries.map ρ f)=ρ (constantCoeff f):=by
 rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]
private lemma cast_q_inv (z:ZSˣ) (hz:constantCoeff (z:ZS)=1) :
   PowerSeries.map castQ (↑z⁻¹:ZS)=(PowerSeries.map castQ (z:ZS))⁻¹:=by
 let Z:RS:=PowerSeries.map castQ (z:ZS)
 have hz0:constantCoeff Z≠0:=by
   change constantCoeff (PowerSeries.map castQ (z:ZS))≠0
   rw [constantCoeff_map,hz,map_one]; norm_num
 have hu:IsUnit Z:=isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hz0)
 apply hu.mul_left_cancel
 rw [← PowerSeries.invOfUnit_eq Z hz0,PowerSeries.mul_invOfUnit Z _ rfl]
 change (PowerSeries.map castQ (z:ZS))*PowerSeries.map castQ (↑z⁻¹:ZS)=1
 rw [←map_mul,Units.mul_inv,map_one]
theorem numerator_map {S:Type*} [CommRing S] (ρ:R →+* S) (q:PowerSeries R) :
   PowerSeries.map ρ (num X q)=num X (PowerSeries.map ρ q):=by
 simp only [num,rad,map_mul,map_pow,map_sub,map_add,map_ofNat,map_one,map_X,map_derivative]
theorem denominator_map {S:Type*} [CommRing S] (ρ:R →+* S) (q:PowerSeries R) :
   PowerSeries.map ρ (branchDen q)=branchDen (PowerSeries.map ρ q):=by
 simp only [branchDen,rad,map_mul,map_pow,map_sub,map_add,map_ofNat,map_one]
theorem relation (z:ZSˣ) (hz:constantCoeff (z:ZS)=1) (hZ:(highEq (R:=ℤ)).IsRoot (z:ZS)) :
   num X (branch z)*CuspSeries.period^2 =
     branchDen (branch z)*(atBranch (branch z) (branch_const z) CuspSeries.period)^2:=by
 let Z:=PowerSeries.map castQ (z:ZS)
 let F:=PowerSeries.map castQ CuspSeries.period
 let q:RS:=X^7*Z⁻¹
 have hOp:PeriodEquation.applyOperator F=0:=by
   rw [←map_operator,CuspSymmetry.period_equation,map_zero]
 have hf:constantCoeff F=1:=by rw [constantCoeff_map,CuspSeries.constant_period,map_one]
 have hz₀:constantCoeff Z=1:=by rw [constantCoeff_map,hz,map_one]
 have hroot:(highEq (R:=ℚ)).IsRoot Z:=by
   change (highEq (R:=ℚ)).eval Z=0
   change (highEq (R:=ℤ)).eval (z:ZS)=0 at hZ
   rw [←high_map castQ,Polynomial.eval_map]
   change (highEq (R:=ℤ)).eval₂ (PowerSeries.map castQ) (PowerSeries.map castQ (z:ZS))=0
   rw [Polynomial.eval₂_at_apply,hZ,map_zero]
 have hrel:=HeckeIdentity.period_identity F hOp hf Z hz₀ hroot
 change A328786.HeckePeriod.gauge X*F*derivative ℚ q=C 7*A328786.HeckePeriod.gauge q*subst q F at hrel
 have hq:constantCoeff q=0:=by simp [q]
 have he:=congrArg (·^2) hrel
 have hG (x:RS) (h0:constantCoeff x=0):A328786.HeckePeriod.gauge x^2=x^2*rad x :=
   gauge_sq (1/2:ℚ) (by norm_num) x h0
 simp only [mul_pow,hG X constantCoeff_X,hG q hq] at he
 have hm:PowerSeries.map castQ (branch z)=q:=by
   simp only [branch,map_mul,map_pow,map_X,cast_q_inv z hz,Z,q]
 apply PowerSeries.map_injective castQ (Int.cast_injective (α:=ℚ))
 simp only [map_mul,map_pow,numerator_map,denominator_map,map_atBranch,hm]
 rw [atBranch_apply]
 change num X q*F^2=branchDen q*(subst q F)^2
 unfold num branchDen
 rw [map_ofNat] at he
 linear_combination he
theorem relation_map (ρ:ℤ →+* R) (z:ZSˣ) (hz:constantCoeff (z:ZS)=1)
   (hZ:(highEq (R:=ℤ)).IsRoot (z:ZS)) :
   let q:=PowerSeries.map ρ (branch z)
   num X q*(PowerSeries.map ρ CuspSeries.period)^2 =
     branchDen q*(atBranch q (by rw [constantCoeff_map,branch_const,map_zero]) CuspSeries.period)^2:=by
 dsimp only
 have h:=congrArg (PowerSeries.map ρ) (relation z hz hZ)
 simpa only [map_mul,map_pow,numerator_map,denominator_map,map_atBranch] using h
theorem hasse_cusp (z:ZSˣ) (hz:constantCoeff (z:ZS)=1) (hZ:(highEq (R:=ℤ)).IsRoot (z:ZS))
   (p m:ℕ) (hp:p.Prime) (hm:p=2*m+1) :
   let ρ:=Int.castRingHom (ZMod p)
   let q:=PowerSeries.map ρ (branch z)
   let E:=atBranch q (by rw [constantCoeff_map,branch_const,map_zero])
   let B:=CuspPrecision.cuspMoment p
   E B*(num X q)^m=(PowerSeries.map ρ B)*(branchDen q)^m:=by
 dsimp only
 let ρ:=Int.castRingHom (ZMod p)
 let q:=PowerSeries.map ρ (branch z)
 have hq:constantCoeff q=0:=by rw [constantCoeff_map,branch_const,map_zero]
 let E:=atBranch q hq
 have hT:IsUnit (PowerSeries.map ρ CuspSeries.period):=by
   rw [isUnit_iff_constantCoeff,constantCoeff_map,CuspSeries.constant_period,map_one]
   exact isUnit_one
 have hS:IsUnit (E CuspSeries.period):=unit_period _ _
 have hd:=CuspMomentConnection.period_frobenius p hp
 have hs:=congrArg (substAlgHom (HasSubst.of_constantCoeff_zero' hq)) hd
 have hh:E CuspSeries.period=E (CuspPrecision.cuspMoment p)*(E CuspSeries.period)^p:=by
   simpa only [E,atBranch,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_mul,map_pow] using hs
 exact compare_hasse p m hm _ _ _ _ _ _ hT hS (relation_map ρ z hz hZ) hd hh
end
end A329107.IntegralHecke
end
/- Hecke7CuspTransfer -/
section
namespace A329107.HeckeCuspTransfer
open A329105 LaurentDerivative Polynomial HeckeLocalization HeckeDerivation IntegralCorrespondence CurveIntegralChart
noncomputable section
abbrev ZS:=PowerSeries ℤ
abbrev U:=ZSˣ
abbrev dot:=PowerSeries.derivative ℤ
def N:A:=HeckeLocalization.T^2*rad HeckeLocalization.T*(d HeckeLocalization.S)^2
def Q:A:=49*HeckeLocalization.S^2*rad HeckeLocalization.S*(d HeckeLocalization.T)^2
def At (t:A):ℤ[X] →+* A:=eval₂RingHom (Int.castRingHom A) t
def ordinary (n:ℕ):A :=
 let W:=MomentPolynomials.scale*MomentPolynomials.numerator n
 let B:=MomentPolynomials.derivativeNumerator n
 (2*N*Q*d HeckeLocalization.S)*At HeckeLocalization.S B*At HeckeLocalization.T W-(2*N*Q*d HeckeLocalization.T)*At HeckeLocalization.T B*At HeckeLocalization.S W-(d N*Q-d Q*N)*At HeckeLocalization.S W*At HeckeLocalization.T W
private def c:HeckeLocalization.L:=-((LaurentDerivative.v:HeckeLocalization.L)^2)
set_option maxRecDepth 10000 in
private lemma Dx_ins (f:ZS):Dx (ins f)=c*ins (dot f):=by
 change c*LaurentDerivative.diff (ins f)=_
 rw [diff_ins]
set_option maxRecDepth 10000 in
@[simp] theorem eval_T (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1):Cusp z hz HeckeLocalization.T=(LaurentDerivative.v:HeckeLocalization.L):=by
 have h:=congrArg (Cusp (z:ZS) hz) T_spec
 simp only [map_mul,Biv_poly,cusp_x,map_one] at h
 have hh:(LaurentDerivative.vneg:HeckeLocalization.L)*(LaurentDerivative.v:HeckeLocalization.L)=1:=by rw [mul_comm,v_mul_vneg]
 exact mul_left_cancel₀ (left_ne_zero_of_mul (hh ▸ one_ne_zero)) (h.trans hh.symm)
set_option maxRecDepth 10000 in
@[simp] theorem eval_S (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1):Cusp z hz HeckeLocalization.S=ins (IntegralHecke.branch z):=by
 have h:=congrArg (Cusp (z:ZS) hz) S_spec
 simp only [map_mul,Biv_poly,cusp_y,map_one] at h
 have hh:(LaurentDerivative.vneg:HeckeLocalization.L)^7*ins (z:ZS)*ins (IntegralHecke.branch z)=1:=by
   change (LaurentDerivative.vneg:HeckeLocalization.L)^7*ins (z:ZS)*ins (PowerSeries.X^7*(↑z⁻¹:ZS))=1
   rw [map_mul,map_pow,ins_X]
   calc
     _=((LaurentDerivative.v:HeckeLocalization.L)*(LaurentDerivative.vneg:HeckeLocalization.L))^7*(ins ((z:ZS)*(↑z⁻¹:ZS))):=by simp only [mul_pow,map_mul]; ring
     _=_:=by rw [Units.mul_inv,map_one,v_mul_vneg,one_pow,mul_one]
 exact mul_left_cancel₀ (left_ne_zero_of_mul (hh ▸ one_ne_zero)) (h.trans hh.symm)
set_option maxRecDepth 10000 in
private lemma eval_T_poly (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1) (f:ℤ[X]) :
   Cusp z hz (At HeckeLocalization.T f)=ins (f:ZS):=by
 rw [At,coe_eval₂RingHom,hom_eval₂,eval_T]
 induction f using Polynomial.induction_on' with
 | add p q' hp hq => simp only [eval₂_add,Polynomial.coe_add,map_add,hp,hq]
 | monomial n a =>
   simp only [eval₂_monomial,RingHom.comp_apply,Polynomial.coe_monomial,
     PowerSeries.monomial_eq_C_mul_X_pow,map_mul,map_pow,ins_X]
   have hc:PowerSeries.C a=(a:ZS):=by simpa only [Int.cast_id] using map_intCast (PowerSeries.C:ℤ →+* ZS) a
   rw [hc,map_intCast,eq_intCast (Int.castRingHom A),map_intCast]
set_option maxRecDepth 10000 in
private lemma eval_S_poly (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1) (f:ℤ[X]) :
   Cusp z hz (At HeckeLocalization.S f)=ins (atBranch (IntegralHecke.branch z) (IntegralHecke.branch_const z) (f:ZS)):=by
 rw [At,coe_eval₂RingHom,hom_eval₂,eval_S]
 induction f using Polynomial.induction_on' with
 | add p q' hp hq => simp only [eval₂_add,Polynomial.coe_add,map_add,hp,hq]
 | monomial n a =>
   have he:atBranch (IntegralHecke.branch z) (IntegralHecke.branch_const z) PowerSeries.X=IntegralHecke.branch z:=by
     rw [atBranch_apply,PowerSeries.map_X,PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (IntegralHecke.branch_const z))]
   simp only [eval₂_monomial,RingHom.comp_apply,Polynomial.coe_monomial,
     PowerSeries.monomial_eq_C_mul_X_pow,map_mul,map_pow,he]
   have hc:PowerSeries.C a=(a:ZS):=by simpa only [Int.cast_id] using map_intCast (PowerSeries.C:ℤ →+* ZS) a
   rw [hc,map_intCast,map_intCast,eq_intCast (Int.castRingHom A),map_intCast]
set_option maxRecDepth 10000 in
@[simp] theorem eval_dT (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot (z:ZS)):Cusp z hz (d HeckeLocalization.T)=c:=by
 rw [cusp_d (z:ZS) hz hZ,eval_T]
 change c*LaurentDerivative.diff (LaurentDerivative.v:HeckeLocalization.L)=c
 rw [diff_v,mul_one]
set_option maxRecDepth 10000 in
@[simp] theorem eval_dS (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot (z:ZS)):Cusp z hz (d HeckeLocalization.S)=c*ins (dot (IntegralHecke.branch z)):=by
 rw [cusp_d (z:ZS) hz hZ,eval_S,Dx_ins]
set_option maxRecDepth 10000 in
private lemma map_rad (E:A →+* HeckeLocalization.L) (x:A):E (rad x)=rad (E x):=by simp [rad,map_ofNat]
set_option maxRecDepth 10000 in
private lemma eval_N (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot (z:ZS)) :
   Cusp z hz N=c^2*ins (num PowerSeries.X (IntegralHecke.branch z)):=by
 rw [N,map_mul,map_mul,map_pow,map_rad,eval_T,map_pow,eval_dS z hz hZ]
 simp only [num,rad,map_mul,map_pow,map_sub,map_add,map_ofNat,map_one,ins_X]
 ring
set_option maxRecDepth 10000 in
private lemma eval_Q (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot (z:ZS)) :
   Cusp z hz Q=c^2*ins (IntegralHecke.branchDen (IntegralHecke.branch z)):=by
 rw [Q,map_mul,map_mul,map_mul,map_pow,map_pow,map_rad,eval_S,eval_dT z hz hZ]
 simp only [IntegralHecke.branchDen,rad,map_mul,map_pow,map_sub,map_add,map_ofNat,map_one]
 ring
set_option maxRecDepth 10000 in
private lemma relation_L (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot (z:ZS)) :
   Cusp z hz N*(ins CuspSeries.period)^2 =
     Cusp z hz Q*(ins (atBranch (IntegralHecke.branch z) (IntegralHecke.branch_const z) CuspSeries.period))^2:=by
 rw [eval_N z hz hZ,eval_Q z hz hZ,mul_assoc,mul_assoc,← map_pow,←map_pow,←map_mul,←map_mul,IntegralHecke.relation z hz hZ]
set_option maxRecDepth 10000 in
theorem ordinary_cusp (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot (z:ZS)) (p r:ℕ) (hp:p.Prime) :
   (p:HeckeLocalization.L)^r∣Cusp z hz (ordinary (p^r)):=by
 let E:=Cusp (z:ZS) hz
 let S_ev:=atBranch (IntegralHecke.branch z) (IntegralHecke.branch_const z)
 let V:=LaurentDerivative.ins (R:=ℤ)
 have unitT:IsUnit (V CuspSeries.period):=(by
   rw [PowerSeries.isUnit_iff_constantCoeff,CuspSeries.constant_period]; exact isUnit_one:IsUnit CuspSeries.period).map V
 have unitS:IsUnit ((V.comp S_ev) CuspSeries.period):=(unit_period _ _).map V
 have hD (a b:HeckeLocalization.L):Dx (a*b)=a*Dx b+b*Dx a:=by
   simpa only [smul_eq_mul] using Dx.leibniz a b
 have h:=squared_derivative Dx hD (E N) (E Q) _ _ unitT (relation_L z hz hZ)
 have h₁:Dx (V CuspSeries.period)=E (d HeckeLocalization.T)*V (dot CuspSeries.period):=by
   rw [eval_dT z hz hZ,Dx_ins]
 have h₂:Dx (V (S_ev CuspSeries.period))=E (d HeckeLocalization.S)*V (S_ev (dot CuspSeries.period)):=by
   rw [eval_dS z hz hZ,Dx_ins,atBranch_derivative,map_mul,mul_assoc]
 rw [h₁,h₂,←cusp_d (z:ZS) hz hZ N,←cusp_d (z:ZS) hz hZ Q] at h
 have he:=MomentTransport.polynomial_curve p hp r r le_rfl (V.comp S_ev) V
   (2*E N*E Q*E (d HeckeLocalization.S)) (2*E N*E Q*E (d HeckeLocalization.T)) (E (d N)*E Q-E (d Q)*E N) unitS unitT (by
     simp only [RingHom.comp_apply]
     dsimp only [V,S_ev,E] at h ⊢
     linear_combination h)
 simpa only [ordinary,map_mul,map_sub,map_ofNat,eval_S_poly z hz,eval_T_poly z hz,RingHom.comp_apply,
   Polynomial.coe_mul] using he
def hasse (p m:ℕ):A :=
 At HeckeLocalization.S (MomentPolynomials.numerator p)*N^m*(At HeckeLocalization.T MomentPolynomials.scale)^(p-1)-
 At HeckeLocalization.T (MomentPolynomials.numerator p)*Q^m*(At HeckeLocalization.S MomentPolynomials.scale)^(p-1)
set_option maxRecDepth 10000 in
theorem hasse_cusp (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot (z:ZS)) (p m:ℕ) (hp:p.Prime) (hm:p=2*m+1) :
   (p:HeckeLocalization.L)∣Cusp z hz (hasse p m):=by
 let E:=atBranch (IntegralHecke.branch z) (IntegralHecke.branch_const z)
 let ρ:=Int.castRingHom (ZMod p)
 let r:=PowerSeries.map ρ
 let B:=CuspPrecision.cuspMoment p
 let P:=(MomentPolynomials.scale:ZS)
 let U₀:=num PowerSeries.X (IntegralHecke.branch z)
 let V₀:=IntegralHecke.branchDen (IntegralHecke.branch z)
 have he:=IntegralHecke.hasse_cusp z hz hZ p m hp hm
 have he':r (E B)*r U₀^m=r B*r V₀^m:=by
   simp only [E,U₀,V₀,r,IntegralHecke.numerator_map,IntegralHecke.denominator_map,map_atBranch]
   exact he
 have hm':P^(p-1)*B=(MomentPolynomials.numerator p:ZS):=MomentPolynomials.moment_numerator p
 apply HeckeDetection.dvd_laurent_of_map_zero p
 have hE:Cusp z hz (hasse p m)= ins (E (MomentPolynomials.numerator p:ZS))*(c^2*ins U₀)^m*ins P^(p-1)-
   ins (MomentPolynomials.numerator p:ZS)*(c^2*ins V₀)^m*ins (E P)^(p-1):=by
   simp only [hasse,map_sub,map_mul,map_pow,eval_S_poly z hz,eval_T_poly z hz,eval_N z hz hZ,eval_Q z hz hZ,E,P,U₀,V₀]
 rw [hE]
 simp only [←hm',map_mul,map_pow,map_sub,HeckeDetection.mapL_ins]
 change (ins (r (E P)))^(p-1)*ins (r (E B))*((HeckeDetection.mapL ρ c)^2*ins (r U₀))^m*(ins (r P))^(p-1)-
   (ins (r P))^(p-1)*ins (r B)*((HeckeDetection.mapL ρ c)^2*ins (r V₀))^m*(ins (r (E P)))^(p-1)=0
 have h:=congrArg (LaurentDerivative.ins (R:=ZMod p)) he'
 simp only [map_mul,map_pow] at h
 simp only [mul_pow]
 linear_combination ((ins (r (E P)))^(p-1)*(ins (r P))^(p-1)*((HeckeDetection.mapL ρ c)^2)^m)*h
set_option maxRecDepth 10000 in
theorem hasse_derivative_cusp (z:U) (hz:PowerSeries.constantCoeff (z:ZS)=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot (z:ZS)) (p m:ℕ) (hp:p.Prime) (hm:p=2*m+1) :
   (p:HeckeLocalization.L)∣Cusp z hz (d (hasse p m)):=by
 obtain ⟨g,hg⟩:=hasse_cusp z hz hZ p m hp hm
 rw [cusp_d (z:ZS) hz hZ,hg,Dx.leibniz,smul_eq_mul,smul_eq_mul,Dx.map_natCast,mul_zero,add_zero]
 exact dvd_mul_right _ _
end
end A329107.HeckeCuspTransfer
end
/- BiquadraticCertificate -/
section
namespace A329105.BiquadraticCertificate
open PackedLaurent.Form CartierResidue AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
abbrev LF (R:Type*) [CommRing R]:=AddMonoidAlgebra R Exp
abbrev evalF {R:Type*} [CommRing R] (f:PackedLaurent.Form):LF R :=
 AddMonoidAlgebra.mapRingHom _ (Int.castRingHom R) (denotation f)
private lemma eval_form_scale {R:Type*} [CommRing R] (n:ℤ) (f:PackedLaurent.Form) :
   evalF (R:=R) (scale n f)=(n:LF R)*evalF f:=by
 have h:(single (0:Exp) n:Laurent Exp)=(n:Laurent Exp):=rfl
 simp only [evalF,scale,constant,denotation,map_mul,h,map_intCast]
structure Pair where
 re:PackedLaurent.Form
 im:PackedLaurent.Form
namespace Pair
def zero:Pair:=⟨constant 0,constant 0⟩
def add (a b:Pair):Pair:=⟨PackedLaurent.Form.add a.re b.re,PackedLaurent.Form.add a.im b.im⟩
def smul (n:ℤ) (a:Pair):Pair:=⟨scale n a.re,scale n a.im⟩
def mul (k:ℤ) (a b:Pair):Pair :=
 ⟨PackedLaurent.Form.add (.mul a.re b.re) (scale k (.mul a.im b.im)),
   PackedLaurent.Form.add (.mul a.re b.im) (.mul a.im b.re)⟩
variable {R:Type*} [CommRing R]
def eval (r:LF R) (p:Pair):LF R:=evalF p.re+r*evalF p.im
lemma eval_zero (r:LF R):eval r zero=0:=by
 simp only [evalF,eval,zero,constant,denotation,single_zero,map_zero,mul_zero,add_zero]
lemma eval_add (r:LF R) (a b:Pair):eval r (add a b)=eval r a+eval r b:=by
 simp only [evalF,eval,add,denotation,map_add]
 ring
lemma eval_smul (r:LF R) (n:ℤ) (a:Pair):eval r (smul n a)=(n:LF R)*eval r a:=by
 simp only [eval,smul,eval_form_scale]
 ring
lemma eval_mul (r:LF R) (n:ℤ) (hn:r^2=(n:LF R)) (a b:Pair):eval r (mul n a b)=eval r a*eval r b:=by
 simp only [mul,eval,eval_form_scale,evalF,denotation,map_add,map_mul]
 linear_combination -(evalF a.im*evalF b.im)*hn
end Pair
structure BiForm where
 re:Pair
 im:Pair
namespace BiForm
def zero:BiForm:=⟨Pair.zero,Pair.zero⟩
def atom (e:Exp) (a b c d:ℤ):BiForm:=⟨⟨.atom e a,.atom e b⟩,⟨.atom e c,.atom e d⟩⟩
def const (a b c d:ℤ):BiForm:=atom 0 a b c d
def add (a b:BiForm):BiForm:=⟨Pair.add a.re b.re,Pair.add a.im b.im⟩
def scale (n:ℤ) (a:BiForm):BiForm:=⟨Pair.smul n a.re,Pair.smul n a.im⟩
def sub (a b:BiForm):BiForm:=add a (scale (-1) b)
def sum (xs:List BiForm):BiForm:=xs.foldr add zero
def mapForm (f:PackedLaurent.Form → PackedLaurent.Form) (a:BiForm):BiForm :=
 ⟨⟨f a.re.re,f a.re.im⟩,⟨f a.im.re,f a.im.im⟩⟩
def logDiff (f:Exp →+ ℤ):=mapForm (PackedLaurent.Form.logDiff f)
variable {R:Type*} [CommRing R]
def eval (r₃ r₅:LF R) (a:BiForm):LF R:=Pair.eval r₃ a.re+r₅*Pair.eval r₃ a.im
@[simp] theorem eval_zero (r₃ r₅:LF R):eval r₃ r₅ zero=0:=by simp [zero,eval,Pair.eval_zero]
@[simp] theorem eval_add (r₃ r₅:LF R) (a b:BiForm) :
   eval r₃ r₅ (add a b)=eval r₃ r₅ a+eval r₃ r₅ b:=by
 simp only [eval,add,Pair.eval_add]
 ring
@[simp] theorem eval_scale (r₃ r₅:LF R) (n:ℤ) (a:BiForm) :
   eval r₃ r₅ (scale n a)=(n:LF R)*eval r₃ r₅ a:=by
 simp only [eval,scale,Pair.eval_smul]
 ring
@[simp] theorem eval_sub (r₃ r₅:LF R) (a b:BiForm) :
   eval r₃ r₅ (sub a b)=eval r₃ r₅ a-eval r₃ r₅ b:=by
 simp [sub,sub_eq_add_neg]
end BiForm
end
end A329105.BiquadraticCertificate
end
/- Sun107GraphData -/
section
namespace A329107.GraphData
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
def h0:BiForm:=sum [
 atom (0,0,0,0) 20 15 6 5,
 atom (0,1,0,0) 19 15 9 7,
 atom (1,0,0,0) (-5) (-30) 21 0,
 atom (1,1,0,0) 2 0 0 0
]
def h1:BiForm:=sum [
 atom (0,0,0,0) (-100) 1125 (-870) 25,
 atom (0,0,1,0) (-2530) 1125 (-60) 25,
 atom (0,0,2,0) 20 (-225) (-150) (-5),
 atom (0,1,0,0) 40 0 0 (-10),
 atom (0,1,1,0) 175 135 81 35,
 atom (0,1,2,0) (-62) 0 0 (-16),
 atom (1,0,0,0) 25 (-150) 105 0,
 atom (1,0,1,0) 25 (-150) 105 0,
 atom (1,0,2,0) (-5) 30 (-21) 0,
 atom (1,1,0,0) (-10) 0 0 0,
 atom (1,1,1,0) (-10) 0 0 0,
 atom (1,1,2,0) 2 0 0 0
]
def h2:BiForm:=sum [
 atom (0,0,0,0) 20 (-15) 12 (-5),
 atom (0,0,1,0) 181 105 81 47,
 atom (1,0,0,0) (-5) 0 (-3) 0,
 atom (1,0,1,0) 2 0 0 0
]
def h3:BiForm:=sum [
 atom (0,0,0,0) 675 675 (-405) (-225),
 atom (0,0,1,0) (-270) 0 0 90,
 atom (0,1,0,0) (-405) 75 45 45,
 atom (0,1,1,0) (-270) 240 (-18) 0,
 atom (0,2,0,0) 0 (-30) (-18) 0,
 atom (0,2,1,0) 27 (-15) (-9) 9,
 atom (1,0,0,0) (-6075) (-4725) 3645 1575,
 atom (1,0,1,0) 2430 0 0 (-630)
]
end A329107.GraphData
end
/- IntegralTransform -/
section
namespace A329105.IntegralTransform
open PackedLaurent.Form AddMonoidAlgebra
open PackedLaurent (Form)
open SparseLaurent (Exp)
noncomputable section
abbrev LF (R:Type*) [CommRing R]:=AddMonoidAlgebra R Exp
abbrev castForm (R:Type*) [CommRing R] (f:Form):LF R :=
 mapRingHom _ (Int.castRingHom R) (denotation f)
variable {R:Type*} [CommRing R]
@[simp] theorem cast_atom (e:Exp) (a:ℤ):castForm R (.atom e a)=single e (a:R):=by
 simp only [castForm,denotation,mapRingHom_single,Int.coe_castRingHom]
@[simp] theorem cast_add (f g:Form):castForm R (.add f g)=castForm R f+castForm R g:=by
 simp only [castForm,denotation,map_add]
@[simp] theorem cast_mul (f g:Form):castForm R (.mul f g)=castForm R f*castForm R g:=by
 simp only [castForm,denotation,map_mul]
end
end A329105.IntegralTransform
end
/- GraphMoment -/
section
namespace A329105.GraphMoment
variable {R M:Type*} [CommRing R] [AddCommGroup M]
abbrev Vec (R:Type*):=R×R×R
def det (u v w:Vec R):R:=u.1*(v.2.1*w.2.2-v.2.2*w.2.1)-
 u.2.1*(v.1*w.2.2-v.2.2*w.1)+u.2.2*(v.1*w.2.1-v.2.1*w.1)
variable (d₁ d₂ d₃:Derivation ℤ R R)
def closed (v:Vec R):Prop:=d₁ v.2.1=d₂ v.1 ∧ d₁ v.2.2=d₃ v.1 ∧ d₂ v.2.2=d₃ v.2.1
def grad (a:R):Vec R:=(d₁ a,d₂ a,d₃ a)
def weighted (k:ℕ) (a:R):Vec R:=(a^k*d₁ a,a^k*d₂ a,a^k*d₃ a)
private lemma weighted_symm (d e:Derivation ℤ R R) (h:∀ x,d (e x)=e (d x)) (a:R) (k:ℕ) :
   d (a^k*e a)=e (a^k*d a):=by
 simp only [d.leibniz,e.leibniz,d.leibniz_pow,e.leibniz_pow,smul_eq_mul,nsmul_eq_mul,h]
 ring
lemma weighted_closed (h₁₂:∀ x,d₁ (d₂ x)=d₂ (d₁ x)) (h₁₃:∀ x,d₁ (d₃ x)=d₃ (d₁ x))
   (h₂₃:∀ x,d₂ (d₃ x)=d₃ (d₂ x)) (a:R) (k:ℕ):closed d₁ d₂ d₃ (weighted d₁ d₂ d₃ k a) :=
 ⟨weighted_symm d₁ d₂ h₁₂ a k,weighted_symm d₁ d₃ h₁₃ a k,weighted_symm d₂ d₃ h₂₃ a k⟩
lemma det_grad (L:R →+ M) (h₁:∀ x,L (d₁ x)=0) (h₂:∀ x,L (d₂ x)=0) (h₃:∀ x,L (d₃ x)=0)
   (a:R) (v w:Vec R) (hv:closed d₁ d₂ d₃ v) (hw:closed d₁ d₂ d₃ w) :
   L (det (grad d₁ d₂ d₃ a) v w)=0:=by
 obtain ⟨v12,v13,v23⟩:=hv
 obtain ⟨w12,w13,w23⟩:=hw
 have he:det (grad d₁ d₂ d₃ a) v w =
     d₁ (a*(v.2.1*w.2.2-v.2.2*w.2.1))-d₂ (a*(v.1*w.2.2-v.2.2*w.1))+
     d₃ (a*(v.1*w.2.1-v.2.1*w.1)):=by
   simp only [det,grad,d₁.leibniz,d₂.leibniz,d₃.leibniz,smul_eq_mul,map_sub,v12,v13,v23,w12,w13,w23]
   ring
 rw [he,map_add,map_sub,h₁,h₂,h₃,sub_zero,add_zero]
def numerator (a b c d:R):R :=
 a*det (grad d₁ d₂ d₃ b) (grad d₁ d₂ d₃ c) (grad d₁ d₂ d₃ d)-
 b*det (grad d₁ d₂ d₃ a) (grad d₁ d₂ d₃ c) (grad d₁ d₂ d₃ d)+
 c*det (grad d₁ d₂ d₃ a) (grad d₁ d₂ d₃ b) (grad d₁ d₂ d₃ d)-
 d*det (grad d₁ d₂ d₃ a) (grad d₁ d₂ d₃ b) (grad d₁ d₂ d₃ c)
private lemma grad_prod (a b:R) (i j:ℕ) (d:Derivation ℤ R R) :
   d (a^(i+1)*b^(j+1))=(i+1:R)*b^(j+1)*(a^i*d a)+(j+1:R)*a^(i+1)*(b^j*d b):=by
 simp only [d.leibniz,d.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel]
 push_cast
 ring
private lemma cofactor_scaling (L:R →+ M) (h₁:∀ x,L (d₁ x)=0) (h₂:∀ x,L (d₂ x)=0) (h₃:∀ x,L (d₃ x)=0)
   (h₁₂:∀ x,d₁ (d₂ x)=d₂ (d₁ x)) (h₁₃:∀ x,d₁ (d₃ x)=d₃ (d₁ x)) (h₂₃:∀ x,d₂ (d₃ x)=d₃ (d₂ x))
   (a b c d:R) (i j:ℕ) (hz:(i+1:R)+(j+1:R)=0) :
   L ((i+1:R)*((a*b)^i*(c*d)^j*numerator d₁ d₂ d₃ a b c d))=0:=by
 let wa:=weighted d₁ d₂ d₃ i a
 let wb:=weighted d₁ d₂ d₃ i b
 let wc:=weighted d₁ d₂ d₃ j c
 let wd:=weighted d₁ d₂ d₃ j d
 let A:=a^(i+1)*det wb wc wd
 let B:=-b^(i+1)*det wa wc wd
 let C:=c^(j+1)*det wa wb wd
 let D:=-d^(j+1)*det wa wb wc
 have hc:closed d₁ d₂ d₃ wc:=weighted_closed d₁ d₂ d₃ h₁₂ h₁₃ h₂₃ c j
 have hd:closed d₁ d₂ d₃ wd:=weighted_closed d₁ d₂ d₃ h₁₂ h₁₃ h₂₃ d j
 have hb:closed d₁ d₂ d₃ wb:=weighted_closed d₁ d₂ d₃ h₁₂ h₁₃ h₂₃ b i
 have pB:det (grad d₁ d₂ d₃ (a^(i+1)*b^(i+1))) wc wd=(i+1:R)*A-(i+1:R)*B:=by
   simp only [A,B,wa,wb,wc,wd,det,grad,weighted,grad_prod]
   ring
 have pC:det (grad d₁ d₂ d₃ (a^(i+1)*c^(j+1))) wb wd=(i+1:R)*C-(j+1:R)*A:=by
   simp only [A,C,wa,wb,wc,wd,det,grad,weighted,grad_prod]
   ring
 have pD:det (grad d₁ d₂ d₃ (a^(i+1)*d^(j+1))) wb wc=(j+1:R)*A-(i+1:R)*D:=by
   simp only [A,D,wa,wb,wc,wd,det,grad,weighted,grad_prod]
   ring
 have hB:=det_grad d₁ d₂ d₃ L h₁ h₂ h₃ (a^(i+1)*b^(i+1)) wc wd hc hd
 have hC:=det_grad d₁ d₂ d₃ L h₁ h₂ h₃ (a^(i+1)*c^(j+1)) wb wd hb hd
 have hD:=det_grad d₁ d₂ d₃ L h₁ h₂ h₃ (a^(i+1)*d^(j+1)) wb wc hb hc
 rw [pB] at hB
 rw [pC] at hC
 rw [pD] at hD
 have he:(a*b)^i*(c*d)^j*numerator d₁ d₂ d₃ a b c d=A+B+C+D:=by
   simp only [numerator,A,B,C,D,wa,wb,wc,wd,det,grad,weighted,pow_succ,mul_pow]
   ring
 rw [he]
 have he':(i+1:R)*(A+B+C+D)= -((i+1:R)*A-(i+1:R)*B)+((i+1:R)*C-(j+1:R)*A)-((j+1:R)*A-(i+1:R)*D):=by
   linear_combination 2*A*hz
 rw [he',map_sub,map_add,map_neg,hB,hC,hD,neg_zero,add_zero,sub_zero]
theorem graph_vanish (L:R →+ M) (h₁:∀ x,L (d₁ x)=0) (h₂:∀ x,L (d₂ x)=0) (h₃:∀ x,L (d₃ x)=0)
   (h₁₂:∀ x,d₁ (d₂ x)=d₂ (d₁ x)) (h₁₃:∀ x,d₁ (d₃ x)=d₃ (d₁ x)) (h₂₃:∀ x,d₂ (d₃ x)=d₃ (d₂ x))
   (a b c d:R) (k:ℕ) (hz:(k+2:R)=0) :
   L ((a*b+c*d)^k*numerator d₁ d₂ d₃ a b c d)=0:=by
 rw [add_pow,Finset.sum_mul,map_sum]
 apply Finset.sum_eq_zero
 intro i hi
 have hi':i≤ k:=by have:=Finset.mem_range.mp hi; omega
 let j:=k-i
 have eq:(i+1:R)+(j+1:R)=(k+2:R):=by
   have H:(i+1)+(j+1)=k+2:=by dsimp [j]; omega
   simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun x:ℕ => (x:R)) H
 have hh:=cofactor_scaling d₁ d₂ d₃ L h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ a b c d i j (eq.trans hz)
 let F:=(a*b)^i*(c*d)^j*numerator d₁ d₂ d₃ a b c d
 have H:=congrArg (fun x:ℕ => (x:R)) (Nat.add_one_mul_choose_eq k i)
 simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at H
 have hn:(k+1:R)= -1:=by linear_combination hz
 have hy:(-(k.choose i:R))*F=((k+1).choose (i+1):R)*((i+1:R)*F):=by
   rw [hn] at H
   linear_combination F*H
 have h':=congrArg L hy
 rw [← nsmul_eq_mul,map_nsmul] at h'
 change _=_ • L ((i+1:R)*F) at h'
 rw [hh,smul_zero,neg_mul,map_neg,neg_eq_zero] at h'
 convert h' using 1
 dsimp only [F,j]
 ring
end A329105.GraphMoment
end
/- ToricGraphMoment -/
section
namespace A329105.ToricGraphMoment
open AddMonoidAlgebra CartierResidue
noncomputable section
variable {R G:Type*} [CommRing R] [AddCommGroup G]
abbrev LA (R G:Type*) [Semiring R] [AddMonoid G]:=AddMonoidAlgebra R G
def coefficient (e:G):LA R G →+ R where
 toFun f:=f.coeff e
 map_zero':=rfl
 map_add' _ _:=rfl
private def logAdd (w:G →+ ℤ):LA R G →+ LA R G where
 toFun:=logPolyOver w
 map_zero':=by ext e; simp
 map_add':=logPolyOver_add w
def logDer (w:G →+ ℤ):Derivation ℤ (LA R G) (LA R G) where
 toFun:=logAdd w
 map_add':=map_add (logAdd w)
 map_smul' a s:=by
   change logAdd w (a • s)=a • logAdd w s
   exact map_zsmul (logAdd w) a s
 map_one_eq_zero':=by
   change logPolyOver w (single 0 1:LA R G)=0
   rw [logPolyOver_single,map_zero,Int.cast_zero,zero_mul,single_zero]
 leibniz' x y:=by
   change logPolyOver w (x*y)=x*logPolyOver w y+y*logPolyOver w x
   rw [logPolyOver_mul,mul_comm (logPolyOver w x) y,add_comm]
@[simp] lemma logDer_coeff (w:G →+ ℤ) (f:LA R G) (e:G) :
   (logDer w f).coeff e=(w e:R)*f.coeff e:=rfl
lemma logDer_comm (w u:G →+ ℤ) (f:LA R G):logDer w (logDer u f)=logDer u (logDer w f):=by
 ext e
 simp only [logDer_coeff]
 ring
lemma char_laurent (n:ℕ) (h:(n:R)=0):(n:LA R G)=0:=by
 rw [← map_natCast (AddMonoidAlgebra.singleZeroRingHom:R →+* LA R G),h,map_zero]
theorem exact_vanish (w:G →+ ℤ) (F M:LA R G) (k:ℕ) (hz:(k+2:R)=0) :
   (F^k*(F*logDer w M-M*logDer w F)).coeff 0=0:=by
 have hz':(k+2:LA R G)=0:=by
   simpa only [Nat.cast_add,Nat.cast_ofNat] using char_laurent (R:=R) (G:=G) (k+2) (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hz)
 have he:(k+1:LA R G)= -1:=by linear_combination hz'
 have hp:=(logDer w).leibniz_pow F (k+1)
 simp only [nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,he] at hp
 have hh:logDer w (F^(k+1)*M)=F^k*(F*logDer w M-M*logDer w F):=by
   rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hp,pow_succ F k]
   ring
 rw [←hh,logDer_coeff,map_zero,Int.cast_zero,zero_mul]
abbrev XYZ:=CartierResidue.XYZ
def xWeight:XYZ →+ ℤ where
 toFun:=Prod.fst
 map_zero':=rfl
 map_add' _ _:=rfl
def yWeight:XYZ →+ ℤ where
 toFun e:=e.2.1
 map_zero':=rfl
 map_add' _ _:=rfl
def zWeight:XYZ →+ ℤ where
 toFun e:=e.2.2
 map_zero':=rfl
 map_add' _ _:=rfl
theorem graph_vanish (a b c d:LA R XYZ) (k:ℕ) (hz:(k+2:R)=0) :
   ((a*b+c*d)^k*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d).coeff
     ((k+2:ℤ),(k+2:ℤ),(k+2:ℤ))=0:=by
 let e:XYZ:=((k+2:ℤ),(k+2:ℤ),(k+2:ℤ))
 let L:LA R XYZ →+ R:=coefficient e
 have hL (w:XYZ →+ ℤ) (hw:w e=(k+2:ℤ)) (x:LA R XYZ):L (logDer w x)=0:=by
   change (logDer w x).coeff e=0
   rw [logDer_coeff,hw,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,hz,zero_mul]
 have h0:(k+2:LA R XYZ)=0:=by
   simpa only [Nat.cast_add,Nat.cast_ofNat] using char_laurent (R:=R) (G:=XYZ) (k+2) (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hz)
 exact GraphMoment.graph_vanish (logDer xWeight) (logDer yWeight) (logDer zWeight) L
   (hL xWeight rfl) (hL yWeight rfl) (hL zWeight rfl) (logDer_comm _ _) (logDer_comm _ _) (logDer_comm _ _) a b c d k h0
def inverseVolume:LA R XYZ:=single (-1,-1,-1) 1
theorem graph_laurent_vanish (a b c d:LA R XYZ) (k:ℕ) (hz:(k+2:R)=0) :
   (((inverseVolume*(a*b+c*d))^k)*
     (inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d)).coeff 0=0:=by
 have he:(inverseVolume*(a*b+c*d))^k*
     (inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d) =
     inverseVolume^(k+2)*((a*b+c*d)^k*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight) a b c d):=by
   rw [mul_pow,pow_add]
   ring
 rw [he,inverseVolume,single_pow,one_pow,coeff_single_mul_apply,one_mul]
 convert graph_vanish a b c d k hz using 2
 ext <;> simp [Prod.smul_mk,Nat.cast_add]
end
end A329105.ToricGraphMoment
end
/- ToricSymmetries -/
section
namespace A329105.ToricSymmetries
open AddMonoidAlgebra CartierResidue ToricGraphMoment
noncomputable section
variable {R G:Type*} [CommRing R] [AddCommGroup G]
private def exponentMap (α:G →+ G) (w:G →+ ℤ) (u:Rˣ):Multiplicative G →* LA R G where
 toFun e:=single (α e.toAdd) (↑(u^(w e.toAdd)))
 map_one':=by change single (α 0) (↑(u^(w 0)):R)=1; simp only [map_zero,zpow_zero,Units.val_one]; rfl
 map_mul' a b:=by
   change single (α (a.toAdd+b.toAdd)) (↑(u^(w (a.toAdd+b.toAdd))):R) =
     single (α a.toAdd) (↑(u^(w a.toAdd)):R)*single (α b.toAdd) (↑(u^(w b.toAdd)):R)
   rw [single_mul_single,map_add,map_add,zpow_add,Units.val_mul]
def transform (α:G →+ G) (w:G →+ ℤ) (u:Rˣ):LA R G →+* LA R G :=
 AddMonoidAlgebra.liftNCRingHom AddMonoidAlgebra.singleZeroRingHom (exponentMap α w u) (fun _ _ => Commute.all ..)
@[simp] theorem transform_single (α:G →+ G) (w:G →+ ℤ) (u:Rˣ) (e:G) (a:R) :
   transform α w u (single e a)=single (α e) (a*(↑(u^(w e)):R)):=by
 rw [transform,AddMonoidAlgebra.liftNCRingHom_single]
 change single 0 a*single (α e) (↑(u^(w e)):R)=_
 rw [single_mul_single,zero_add]
theorem ct_transform (α:G →+ G) (hα:Function.Injective α) (w:G →+ ℤ) (u:Rˣ) (a:LA R G) :
   (transform α w u a).coeff 0=a.coeff 0:=by
 induction a using induction_single_add with
 | hs e c =>
   rw [transform_single,coeff_single,coeff_single]
   by_cases hz:e=0
   · subst e; simp
   · have he:α e≠0:=by intro H; exact hz (hα (H.trans (map_zero α).symm))
     simp [Ne.symm hz,Ne.symm he]
 | ha a b ha hb => simp only [map_add,coeff_add,Finsupp.add_apply,ha,hb]
theorem ct_weighted (α:G →+ G) (hα:Function.Injective α) (w:G →+ ℤ) (u:Rˣ)
   (F b:LA R G) (hF:transform α w u F=F) (k:ℕ) :
   (F^k*transform α w u b).coeff 0=(F^k*b).coeff 0:=by
 have he:=ct_transform α hα w u (F^k*b)
 simpa only [map_mul,map_pow,hF] using he
end
end A329105.ToricSymmetries
end
/- FiniteMomentEvaluation -/
section
namespace A329105.FiniteMomentEvaluation
open Polynomial CuspSeries MomentPolynomials ToricGraphMoment
noncomputable section
variable {R:Type*} [CommRing R]
abbrev Torus (R:Type*) [CommRing R]:=LA R XYZ
abbrev scalar (R:Type*) [CommRing R]:R →+* Torus R:=AddMonoidAlgebra.singleZeroRingHom
abbrev coeffMap (R:Type*) [CommRing R]:Coeff →+* Torus R:=AddMonoidAlgebra.mapRingHom _ (Int.castRingHom R)
def evaluate (t:R):LP →+* Torus R:=Polynomial.eval₂RingHom (coeffMap R) (scalar R t)
private lemma ctPoly_add (f g:LP):ctPoly (f+g)=ctPoly f+ctPoly g:=by
 ext n
 simp only [ctPoly_coeff,Polynomial.coeff_add,map_add]
private lemma ctPoly_mono (k:ℕ) (u:Coeff):ctPoly (monomial k u)=monomial k (ctCoeff u):=by
 ext n
 simp only [ctPoly_coeff,coeff_monomial]
 split_ifs <;> simp
lemma coeff_scal_mul (a:R) (F:Torus R) (e:XYZ):(scalar R a*F).coeff e=a*F.coeff e:=by
 change (AddMonoidAlgebra.single (0:XYZ) a*F).coeff e=_
 rw [AddMonoidAlgebra.coeff_single_mul_apply]
 simp
lemma coeff_at (t:R) (f:LP):(evaluate t f).coeff 0=(ctPoly f).eval₂ (Int.castRingHom R) t:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ctPoly_add,eval₂_add,hf,hg]
 | monomial n a =>
   rw [evaluate,Polynomial.coe_eval₂RingHom,eval₂_monomial,←map_pow,mul_comm,coeff_scal_mul,
     ctPoly_mono,eval₂_monomial,AddMonoidAlgebra.coeff_mapRingHom]
   change t^n*(Int.castRingHom R (a.coeff 0))=(Int.castRingHom R (a.coeff 0))*t^n
   exact mul_comm _ _
theorem numerator_at (t:R) (m:ℕ) :
   (numerator m).eval₂ (Int.castRingHom R) t=((evaluate t negFamily)^(m-1)).coeff 0:=by
 rw [numerator,←coeff_at,map_pow]
lemma derivative_at (t:R) (k:ℕ) :
   (derivativeNumerator (k+2)).eval₂ (Int.castRingHom R) t =
     (scale.eval₂ (Int.castRingHom R) t)*((k+1:R)*
       ((evaluate t negFamily)^k*(evaluate t negFamily.derivative)).coeff 0)-
     (k+1:R)*((evaluate t negFamily)^(k+1)).coeff 0*(scale.derivative.eval₂ (Int.castRingHom R) t):=by
 have cdiff (a:LP):(ctPoly a).derivative=ctPoly a.derivative:=by
   ext n
   simp only [coeff_derivative,ctPoly_coeff]
   simpa only [nsmul_eq_mul,Nat.cast_succ,mul_comm] using (map_nsmul ctCoeff (n+1) (a.coeff (n+1))).symm
 have cd:(numerator (k+2)).derivative=ctPoly ((negFamily^(k+1)).derivative):=by
   rw [numerator,cdiff,show k+2-1=k+1 by omega]
 have hnum:=(coeff_at t ((negFamily^(k+1)).derivative)).symm
 have hc:evaluate t (C ((k+1:ℕ):Coeff))=scalar R ((k+1:ℕ):R):=by simp only [map_natCast]
 conv_rhs at hnum =>
   rw [derivative_pow,map_mul,map_mul,hc,map_pow,Nat.add_sub_cancel,
     mul_assoc (scalar R ((k+1:ℕ):R)),coeff_scal_mul]
 rw [derivativeNumerator,eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,eval₂_natCast,
   cd,hnum,numerator_at,show k+2-1=k+1 by omega]
 push_cast
 ring
end
end A329105.FiniteMomentEvaluation
end
/- FixedToricSymmetries -/
section
namespace A329105.FixedToricSymmetries
open ToricSymmetries FiniteMomentEvaluation ToricGraphMoment
open AddMonoidAlgebra
noncomputable section
variable {R:Type*} [CommRing R]
def flip (l m n:Bool):XYZ →+ XYZ where
 toFun e:=(if l then -e.1 else e.1,if m then -e.2.1 else e.2.1,if n then -e.2.2 else e.2.2)
 map_zero':=by cases l <;> cases m <;> cases n <;> simp
 map_add' a b:=by cases l <;> cases m <;> cases n <;> simp [Prod.ext_iff,add_comm]
def weight (m n:Bool):XYZ →+ ℤ:=(if m then yWeight else 0)+(if n then zWeight else 0)
def swap:XYZ →+ XYZ where
 toFun e:=(e.1,e.2.2,e.2.1)
 map_zero':=rfl
 map_add' _ _:=rfl
private abbrev θ (u:Rˣ) (l m n:Bool):=transform (flip l m n) (weight m n) u
private abbrev τ (u:Rˣ):=transform swap 0 u
def project (u:Rˣ) (a:Torus R):Torus R :=
 let b:=(PFCertificate.signs.map fun (l,m,n) => θ u l m n a).sum
 b+τ u b
end
end A329105.FixedToricSymmetries
end
/- ConcreteGraphMoments -/
section
namespace A329105.ConcreteGraphMoments
open BiquadraticCertificate BiquadraticCertificate.BiForm
open ToricGraphMoment FiniteMomentEvaluation AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
def exponent:Exp →+ XYZ where
 toFun e:=(e.1,e.2.1,e.2.2.1)
 map_zero':=rfl
 map_add' _ _:=rfl
abbrev dropParam (R:Type*) [CommRing R]:LF R →+* Torus R:=mapDomainRingHom R exponent
lemma drop_single {R:Type*} [CommRing R] (e:Exp) (c:R) :
   dropParam R (single e c)=single (exponent e) c:=by
 change mapDomain exponent (single e c)=_
 rw [mapDomain_single]
variable {R:Type*} [CommRing R]
abbrev graphPart (r₃ r₅:LF R) (h:BiForm):Torus R:=dropParam R (eval r₃ r₅ h)
end
end A329105.ConcreteGraphMoments
end
/- ProjectedCertificate -/
section
namespace A329105.ProjectedCertificate
open BiquadraticCertificate BiquadraticCertificate.BiForm ConcreteGraphMoments
open ToricSymmetries
open FixedToricSymmetries (project swap weight)
open CartierResidue (induction_single_add)
open FiniteMomentEvaluation ToricGraphMoment AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
set_option maxHeartbeats 1200000 in
abbrev Form:=PackedLaurent.Form
set_option maxHeartbeats 1200000 in
def extendExp (f:XYZ →+ XYZ):Exp →+ Exp where
 toFun e:=let xyz:=f (exponent e); (xyz.1,xyz.2.1,xyz.2.2,e.2.2.2)
 map_zero':=by
   change ((f (exponent 0)).1,(f (exponent 0)).2.1,(f (exponent 0)).2.2,(0:ℤ))=0
   rw [map_zero,map_zero]
   rfl
 map_add' a b:=by
   change ((f (exponent (a+b))).1,(f (exponent (a+b))).2.1,(f (exponent (a+b))).2.2,(a+b).2.2.2)=_
   rw [map_add,map_add]
   rfl
set_option maxHeartbeats 1200000 in
theorem drop_transform {R:Type*} [CommRing R] (α:XYZ →+ XYZ) (w:XYZ →+ ℤ) (u:Rˣ) (a:LF R) :
   dropParam R (transform (extendExp α) (w.comp exponent) u a)=transform α w u (dropParam R a):=by
 induction a using induction_single_add with
 | hs e c =>
   rw [transform_single,drop_single,drop_single,transform_single]
   rfl
 | ha a b ha hb => simp only [map_add,ha,hb]
set_option maxHeartbeats 1200000 in
theorem transform_scalar {R:Type*} [CommRing R] (α:Exp →+ Exp) (w:Exp →+ ℤ) (u:Rˣ) (s:R) :
   transform α w u ((singleZeroRingHom:R →+* LF R) s)=singleZeroRingHom s:=by
 change transform α w u (single 0 s)=single 0 s
 rw [transform_single,map_zero,map_zero,zpow_zero,Units.val_one,mul_one]
set_option maxHeartbeats 1200000 in
abbrev Spec:=(XYZ →+ XYZ) × (XYZ →+ ℤ)
set_option maxHeartbeats 1200000 in
def masks:List Spec:=PFCertificate.signs.flatMap fun (l,m,n) =>
 [(FixedToricSymmetries.flip l m n,weight m n),(swap.comp (FixedToricSymmetries.flip l m n),weight m n)]
set_option maxHeartbeats 1200000 in
private lemma swap_transform {R:Type*} [CommRing R] (α:XYZ →+ XYZ) (w:XYZ →+ ℤ) (u:Rˣ) (a:Torus R) :
   transform (swap.comp α) w u a=transform swap 0 u (transform α w u a):=by
 induction a using induction_single_add with
 | hs e c => simp only [transform_single,AddMonoidHom.comp_apply,AddMonoidHom.zero_apply,zpow_zero,Units.val_one,mul_one]
 | ha a b ha hb => simp only [map_add,ha,hb]
set_option maxHeartbeats 1200000 in
theorem sum_masks {R:Type*} [CommRing R] (u:Rˣ) (a:Torus R) :
   (masks.map fun q => transform q.1 q.2 u a).sum=project u a:=by
 unfold masks project
 generalize PFCertificate.signs=xs
 induction xs with
 | nil => simp
 | cons t xs ih =>
   obtain ⟨l,m,n⟩:=t
   simp only [List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
     List.sum_append,add_zero,swap_transform,ih,map_add]
   abel
end
end A329105.ProjectedCertificate
end
/- SparseCheck -/
section
namespace A329105.SparseCheck
open PackedLaurent (Form)
open PackedLaurent.Form (denotation)
open SparseLaurent AddMonoidAlgebra
noncomputable section
private theorem eval_shift (t:Term) (xs:Data) :
   eval (xs.map (mulTerm t))=single t.1 t.2*eval xs:=by
 induction xs with
 | nil => simp
 | cons _ xs ih => simp [mulTerm,single_mul_single,mul_add,ih]
private def convolution (a b:Data):Data :=
 a.foldr (fun t rest => merge (b.map (mulTerm t)) rest) []
private theorem eval_convolution (a b:Data):eval (convolution a b)=eval a*eval b:=by
 induction a with
 | nil => simp [convolution]
 | cons t ts ih =>
   change eval (merge (b.map (mulTerm t)) (convolution ts b))=_
   rw [eval_merge,eval_shift,eval_cons,ih,add_mul]
def collect:Form → Data
 | .atom e a => if a=0 then [] else [(e,a)]
 | .add a b => merge (collect a) (collect b)
 | .mul a b => convolution (collect a) (collect b)
@[simp] theorem eval_collect (f:Form):eval (collect f)=denotation f:=by
 induction f with
 | atom e a => by_cases h:a=0 <;> simp [collect,denotation,h]
 | add a b ha hb => rw [collect,eval_merge,ha,hb,denotation]
 | mul a b ha hb => rw [collect,eval_convolution,ha,hb,denotation]
def asForm (xs:Data):Form:=xs.foldr (fun t rest => .add (.atom t.1 t.2) rest) (.atom 0 0)
@[simp] theorem denote_asForm (xs:Data):denotation (asForm xs)=eval xs:=by
 induction xs with
 | nil => simp [asForm,denotation]
 | cons a xs ih =>
   change AddMonoidAlgebra.single a.1 a.2+denotation (asForm xs)=_
   rw [ih,eval_cons]
end
end A329105.SparseCheck
end
/- Sun107Projection -/
section
namespace A329107.Projection
open A329105
open ProjectedCertificate ToricSymmetries ConcreteGraphMoments
open AddMonoidAlgebra BiquadraticCertificate BiquadraticCertificate.BiForm
open FiniteMomentEvaluation
open SparseLaurent (Exp Term Data)
noncomputable section
abbrev bound:ℕ:=4
def shifted (q:Spec) (xs:Data):Data :=
 xs.map fun (e,c) => (extendExp q.1 e,((-5):ℤ)^((bound:ℤ)+q.2 (exponent e)).toNat*c)
def fits (q:Spec) (xs:Data):Bool:=xs.all fun t => decide (-(bound:ℤ)≤ q.2 (exponent t.1))
def fitsForm (f:Form):Bool:=masks.all fun q => fits q (SparseCheck.collect f)
def normalized (f:Form):Form :=
 let a:=SparseCheck.collect f
 SparseCheck.asForm (SparseLaurent.sum (masks.map fun q => shifted q a))
def projectTight (f:BiForm):BiForm:=mapForm normalized f
def fitsBi (f:BiForm):Bool:=fitsForm f.re.re && fitsForm f.re.im && fitsForm f.im.re && fitsForm f.im.im
variable {R:Type*} [CommRing R]
private abbrev castData (R:Type*) [CommRing R] (xs:Data):LF R :=
 mapRingHom _ (Int.castRingHom R) (SparseLaurent.eval xs)
private theorem coeff_scale (u:Rˣ) (hu:(u:R)=(-5)) (k:ℤ) (hk:-(bound:ℤ)≤ k) :
   ((-5):R)^((bound:ℤ)+k).toNat=((-5):R)^bound*(↑(u^k):R):=by
 have he:(((bound:ℤ)+k).toNat:ℤ)=(bound:ℤ)+k:=Int.toNat_of_nonneg (by omega)
 have huv (m:ℕ):((u^m:Rˣ):R)=((-5):R)^m:=by
   change Units.coeHom R (u^m)=((-5):R)^m
   rw [map_pow]
   change (u:R)^m=(-5)^m
   rw [hu]
 calc
   _=↑(u^((bound:ℤ)+k).toNat):=(huv _).symm
   _=_:=by rw [← zpow_natCast,he,zpow_add,Units.val_mul,zpow_natCast,huv]
private theorem shifted_correct (u:Rˣ) (hu:(u:R)=(-5)) (q:Spec) (xs:Data) (hf:fits q xs=true) :
   castData R (shifted q xs)=((-5):LF R)^bound*transform (extendExp q.1) (q.2.comp exponent) u (castData R xs):=by
 induction xs with
 | nil => simp [shifted,castData]
 | cons t xs ih =>
   obtain ⟨e,c⟩:=t
   have hb:=List.all_eq_true.mp hf (e,c) (by simp)
   have hp:-(bound:ℤ)≤ q.2 (exponent e):=of_decide_eq_true hb
   have htail:fits q xs=true:=by
     apply List.all_eq_true.mpr
     intro t ht
     exact List.all_eq_true.mp hf t (by simp [ht])
   change castData R ((extendExp q.1 e,((-5):ℤ)^((bound:ℤ)+q.2 (exponent e)).toNat*c)::shifted q xs)=_
   simp only [castData,SparseLaurent.eval_cons,map_add,mapRingHom_single,transform_single,AddMonoidHom.comp_apply,
     Int.coe_castRingHom,Int.cast_mul,Int.cast_pow,mul_add]
   rw [show (mapRingHom _ (Int.castRingHom R)) (SparseLaurent.eval (shifted q xs))=_ from ih htail]
   have hn:(singleZeroRingHom:R →+* LF R) (-5)=(-5:LF R):=by rw [map_neg,map_ofNat]
   rw [Int.cast_neg,Int.cast_ofNat,←hn,←map_pow]
   change single (extendExp q.1 e) (((-5):R)^((bound:ℤ)+q.2 (exponent e)).toNat*(c:R))+_=
     single 0 (((-5):R)^bound)*single (extendExp q.1 e) ((c:R)*↑(u^(q.2 (exponent e))))+_
   rw [single_mul_single,zero_add,coeff_scale u hu _ hp]
   congr 2
   ring
private theorem transfer_one (u:Rˣ) (hu:(u:R)=(-5)) (f:Form) (hf:fitsForm f=true) :
   evalF (R:=R) (normalized f)=((-5):LF R)^bound*
     ((masks.map fun q => transform (extendExp q.1) (q.2.comp exponent) u (evalF f)).sum):=by
 let ds:=SparseCheck.collect f
 let target (q:Spec):=transform (extendExp q.1) (q.2.comp exponent) u (evalF (R:=R) f)
 have he (q:Spec) (hq:q∈masks):castData R (shifted q ds)=((-5):LF R)^bound*target q:=by
   have h:=shifted_correct u hu q ds (List.all_eq_true.mp hf q hq)
   simpa only [ds,castData,evalF,SparseCheck.eval_collect] using h
 let ρ:LF ℤ →+* LF R:=mapRingHom _ (Int.castRingHom R)
 have hsum (xs:List (LF ℤ)):ρ xs.sum=(xs.map ρ).sum:=by
   induction xs with
   | nil => simp only [List.sum_nil,List.map_nil,map_zero]
   | cons h xs ih => rw [List.sum_cons,List.map_cons,List.sum_cons,map_add,ih]
 change ρ (PackedLaurent.Form.denotation (normalized f))=_
 simp only [normalized,SparseCheck.denote_asForm,SparseLaurent.eval_sum,hsum,List.map_map]
 change (masks.map (fun q => castData R (shifted q ds))).sum=((-5):LF R)^bound*(masks.map target).sum
 rw [List.map_congr_left he]
 let K:LF R:=((-5):LF R)^bound
 change (masks.map fun q => K*target q).sum=K*(masks.map target).sum
 generalize masks=xs
 induction xs <;> simp [mul_add, *]
theorem projectTight_correct (u:Rˣ) (hu:(u:R)=(-5)) (x y:R) (f:BiForm) (hf:fitsBi f=true) :
   graphPart (singleZeroRingHom x) (singleZeroRingHom y) (projectTight f) =
     ((-5):Torus R)^bound*FixedToricSymmetries.project u (graphPart (singleZeroRingHom x) (singleZeroRingHom y) f):=by
 simp only [fitsBi,Bool.and_eq_true] at hf
 have h₀:=transfer_one u hu f.re.re hf.1.1.1
 have h₁:=transfer_one u hu f.re.im hf.1.1.2
 have h₂:=transfer_one u hu f.im.re hf.1.2
 have h₃:=transfer_one u hu f.im.im hf.2
 let s:R →+* LF R:=singleZeroRingHom
 let ρ:=dropParam R
 let T (q:Spec):=transform (extendExp q.1) (q.2.comp exponent) u
 let K:LF R:=((-5):LF R)^bound
 have hl (xs:List Spec) :
     K*(xs.map fun q => T q (evalF f.re.re)).sum+s x*(K*(xs.map fun q => T q (evalF f.re.im)).sum)+
     s y*(K*(xs.map fun q => T q (evalF f.im.re)).sum+s x*(K*(xs.map fun q => T q (evalF f.im.im)).sum)) =
     K*(xs.map fun q => T q (eval (s x) (s y) f)).sum:=by
   induction xs with
   | nil => simp
   | cons q qs ih =>
     simp only [List.map_cons,List.sum_cons,eval,Pair.eval,map_add,map_mul,T,s,transform_scalar] at ih ⊢
     linear_combination ih
 have hs (xs:List (LF R)):ρ xs.sum=(xs.map ρ).sum:=by
   induction xs with
   | nil => simp only [List.sum_nil,List.map_nil,map_zero]
   | cons h xs ih => rw [List.sum_cons,List.map_cons,List.sum_cons,map_add,ih]
 change ρ (eval (s x) (s y) (projectTight f))=_
 simp only [projectTight,mapForm,eval,Pair.eval,h₀,h₁,h₂,h₃]
 rw [hl,map_mul,hs,List.map_map]
 have he (q:Spec) (_:q∈masks):ρ (T q (eval (s x) (s y) f))=
     transform q.1 q.2 u (ρ (eval (s x) (s y) f)):=drop_transform q.1 q.2 u _
 change ρ K*(masks.map (fun q => ρ (T q (eval (s x) (s y) f)))).sum=_
 rw [List.map_congr_left he,sum_masks]
 simp only [ρ,K,map_pow,map_neg,map_ofNat]
 rfl
end
end A329107.Projection
end
/- Sun107LaurentGraph -/
section
namespace A329107.LaurentGraph
open A329105
open BiquadraticCertificate BiquadraticCertificate.BiForm ConcreteGraphMoments
open ToricGraphMoment FiniteMomentEvaluation AddMonoidAlgebra
open IntegralTransform (castForm)
open SparseLaurent (Exp)
open CartierResidue (induction_single_add logPolyOver_single logPolyOver_add)
open GraphData
noncomputable section
abbrev Form:=PackedLaurent.Form
def inverseForm:BiForm:=atom (-1,-1,-1,0) 1 0 0 0
def mul5 (a b:BiForm):BiForm :=
 ⟨Pair.add (Pair.mul 3 a.re b.re) (Pair.smul 5 (Pair.mul 3 a.im b.im)),
   Pair.add (Pair.mul 3 a.re b.im) (Pair.mul 3 a.im b.re)⟩
variable {R:Type*} [CommRing R]
@[simp] theorem eval_mul5 (r₃ r₅:LF R) (h₃:r₃^2=3) (h₅:r₅^2=5) (a b:BiForm) :
   eval r₃ r₅ (mul5 a b)=eval r₃ r₅ a*eval r₃ r₅ b:=by
 have h3:r₃^2=((3:ℤ):LF R):=by simpa only [Int.cast_ofNat] using h₃
 simp only [mul5,eval,Pair.eval_add,Pair.eval_smul,Pair.eval_mul r₃ 3 h3,Int.cast_ofNat]
 linear_combination -(Pair.eval r₃ a.im*Pair.eval r₃ b.im)*h₅
def mono (a b c n:ℤ):=atom (a,b,c,0) n 0 0 0
def XForm:=sum [mono 1 0 0 1,mono 0 0 0 (-8),mono (-1) 0 0 1]
def BForm (y:Bool):=if y then sum [mono 0 1 0 1,mono 0 0 0 (-5),mono 0 (-1) 0 (-5)]
 else sum [mono 0 0 1 1,mono 0 0 0 (-5),mono 0 0 (-1) (-5)]
def FForm:BiForm:=sub (mul5 (mul5 XForm (BForm true)) (BForm false)) (mono 0 0 0 2430)
def dxForm (w:XYZ →+ ℤ) (e:XYZ):BiForm :=
 let m:=mono e.1 e.2.1 e.2.2 1
 let w':=w.comp exponent
 sub (mul5 FForm (logDiff w' m)) (mul5 m (logDiff w' FForm))
def volumeForm:BiForm:=mono 1 1 1 1
def Sp (s t:ℤ) (h:BiForm):BiForm :=
 ⟨⟨h.re.re,PackedLaurent.Form.scale s h.re.im⟩,
   Pair.smul t ⟨h.im.re,PackedLaurent.Form.scale s h.im.im⟩⟩
private abbrev Vec:=BiForm×BiForm×BiForm
private def det (u v w:Vec):BiForm :=
 add (sub (mul5 u.1 (sub (mul5 v.2.1 w.2.2) (mul5 v.2.2 w.2.1)))
   (mul5 u.2.1 (sub (mul5 v.1 w.2.2) (mul5 v.2.2 w.1))))
   (mul5 u.2.2 (sub (mul5 v.1 w.2.1) (mul5 v.2.1 w.1)))
private def grad (f:BiForm):Vec :=
 (logDiff (xWeight.comp exponent) f,logDiff (yWeight.comp exponent) f,logDiff (zWeight.comp exponent) f)
def graphForm (s t:ℤ):BiForm :=
 let a:=Sp s t h0
 let c:=Sp s t h1
 let e:=Sp s t h2
 let f:=Sp s t h3
 let ga:=grad a
 let gc:=grad c
 let ge:=grad e
 let gf:=grad f
 mul5 (mul5 inverseForm inverseForm)
   (sub (add (sub (mul5 a (det gc ge gf)) (mul5 c (det ga ge gf))) (mul5 e (det ga gc gf))) (mul5 f (det ga gc ge)))
private lemma log_single {G:Type*} [AddCommGroup G] (w:G →+ ℤ) (e:G) (a:R) :
   logDer w (single e a)=single e ((w e:R)*a):=logPolyOver_single w e a
private lemma cast_log (w:Exp →+ ℤ) (f:Form) :
   castForm R (PackedLaurent.Form.logDiff w f)=logDer w (castForm R f):=by
 induction f with
 | atom e a => simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_atom,Int.cast_mul,log_single]
 | add a b ha hb => simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_add,map_add,ha,hb]
 | mul a b ha hb =>
   simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_add,IntegralTransform.cast_mul,ha,hb,Derivation.leibniz,smul_eq_mul]
   ring
private lemma drop_log (w:XYZ →+ ℤ) (a:LF R) :
   dropParam R (logDer (w.comp exponent) a)=logDer w (dropParam R a):=by
 induction a using induction_single_add with
 | hs e c => rw [log_single,drop_single,drop_single,log_single]; rfl
 | ha a b ha hb => simp only [map_add,ha,hb]
abbrev value (x y:R) (a:BiForm):Torus R:=graphPart (singleZeroRingHom x) (singleZeroRingHom y) a
private lemma root_sq (x:R) (n:ℕ) (h:x^2=(n:R)):((singleZeroRingHom:R →+* LF R) x)^2=(n:LF R):=by
 rw [← map_pow,h,map_natCast]
variable (x y:R)
@[simp] theorem value_atom (e:Exp) (n:ℤ):value x y (atom e n 0 0 0)=single (exponent e) (n:R):=by
 simp only [value,graphPart,eval,Pair.eval,atom,IntegralTransform.cast_atom,
   Int.cast_zero,single_zero,mul_zero,add_zero,drop_single]
@[simp] theorem value_add (a b:BiForm):value x y (add a b)=value x y a+value x y b:=by simp only [value,graphPart,eval_add,map_add]
@[simp] theorem value_sub (a b:BiForm):value x y (sub a b)=value x y a-value x y b:=by simp only [value,graphPart,eval_sub,map_sub]
@[simp] theorem value_mul5 (hx:x^2=3) (hy:y^2=5) (a b:BiForm):value x y (mul5 a b)=value x y a*value x y b:=by
 have h₃:((singleZeroRingHom:R →+* LF R) x)^2=3:=root_sq x 3 hx
 have h₅:((singleZeroRingHom:R →+* LF R) y)^2=5:=root_sq y 5 hy
 simp only [value,graphPart,eval_mul5 _ _ h₃ h₅,map_mul]
@[simp] theorem value_scale (n:ℤ) (a:BiForm):value x y (scale n a)=(n:Torus R)*value x y a:=by
 simp only [value,graphPart,eval_scale,map_mul,map_intCast]
@[simp] theorem value_sum (l:List BiForm):value x y (sum l)=(l.map (value x y)).sum:=by
 induction l with
 | nil => simp [sum,value,graphPart,eval_zero]
 | cons a l ih => change value x y (add a (sum l))=value x y a+(l.map (value x y)).sum; rw [value_add,ih]
@[simp] theorem value_log (w:XYZ →+ ℤ) (a:BiForm) :
   value x y (logDiff (w.comp exponent) a)=logDer w (value x y a):=by
 unfold value graphPart
 rw [← drop_log]
 have hs (r:R):logDer (w.comp exponent) ((singleZeroRingHom:R →+* LF R) r)=0:=by
   change logDer (w.comp exponent) (single 0 r)=0
   rw [log_single,map_zero,Int.cast_zero,zero_mul,single_zero]
 apply congrArg (dropParam R)
 simp only [logDiff,mapForm,eval,Pair.eval,cast_log,map_add,
   Derivation.leibniz,smul_eq_mul,hs,mul_zero,add_zero]
private lemma vol_eval:value x y inverseForm=(inverseVolume:Torus R):=by
 rw [inverseForm,value_atom,Int.cast_one]
 rfl
def XPoly:Torus R:=single (1,0,0) 1-8+single (-1,0,0) 1
def BPoly (y:Bool):Torus R:=if y then single (0,1,0) 1-5-5*single (0,-1,0) 1
 else single (0,0,1) 1-5-5*single (0,0,-1) 1
def FL:Torus R:=XPoly*BPoly true*BPoly false-2430
lemma mono_zero (n:ℤ):(single (0:XYZ) (n:R):Torus R)=(n:Torus R):=by
 change scalar R (n:R)=(n:Torus R)
 exact map_intCast _ _
lemma mono_mul (e:XYZ) (n:ℤ):(single e (n:R):Torus R)=(n:Torus R)*single e 1:=by
 rw [←map_intCast (scalar R) n]
 change single e (n:R)=single 0 (n:R)*single e 1
 rw [single_mul_single,zero_add,mul_one]
@[simp] theorem F_eval (hx:x^2=3) (hy:y^2=5):value x y FForm=(FL:Torus R):=by
 simp only [FForm,XForm,BForm,FL,XPoly,BPoly,if_true,Bool.false_eq_true,if_false,value_sum,value_add,value_sub,
   value_mul5 x y hx hy,value_scale,mono,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
   add_zero,value_atom,exponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mono_zero,Int.cast_one]
 rw [mono_mul (0,-1,0) (-5),mono_mul (0,0,-1) (-5)]
 rw [show (single (0,0,0) ((-8:ℤ):R):Torus R)=(-8:ℤ) from mono_zero (-8),
     show (single (0,0,0) ((-5:ℤ):R):Torus R)=(-5:ℤ) from mono_zero (-5),
     show (single (0,0,0) ((2430:ℤ):R):Torus R)=(2430:ℤ) from mono_zero 2430]
 push_cast
 ring
def EForm (y:Bool):BiForm:=if y then add (mono 0 0 0 1) (mono 0 (-1) 0 1)
 else add (mono 0 0 0 1) (mono 0 0 (-1) 1)
def TForm:BiForm:=add (add (mul5 (BForm true) (BForm false))
 (mul5 XForm (add (mul5 (EForm true) (BForm false)) (mul5 (BForm true) (EForm false))))) (mono 0 0 0 1431)
def WForm:BiForm:=add (scale 630 TForm) (scale 331 FForm)
def UForm:BiForm:=add (scale 643 FForm) (mono 0 0 0 2041200)
@[simp] theorem value_mono (a b c n:ℤ):value x y (mono a b c n)=single (a,b,c) (n:R):=by
 rw [mono,value_atom]; rfl
@[simp] theorem value_const (a b c d:ℤ):value x y (const a b c d)=scalar R ((a:R)+x*(b:R)+y*((c:R)+x*(d:R))):=by
 change dropParam R (eval (singleZeroRingHom x) (singleZeroRingHom y) (atom 0 a b c d))=_
 simp only [eval,Pair.eval,atom,IntegralTransform.cast_atom]
 change dropParam R ((single (0:Exp) (a:R))+single 0 x*single 0 (b:R)+single 0 y*(single 0 (c:R)+single 0 x*single 0 (d:R)))=_
 simp only [map_add,map_mul,drop_single]
 rfl
@[simp] theorem dx_eval (hx:x^2=3) (hy:y^2=5) (w:XYZ →+ ℤ) (e:XYZ) :
   value x y (dxForm w e)=FL*logDer w (single e 1)-single e 1*logDer w (FL:Torus R):=by
 rcases e with ⟨i,j,k⟩
 simp only [dxForm,value_sub,value_mul5 x y hx hy,value_log,F_eval x y hx hy,value_mono,Int.cast_one]
@[simp] theorem vol_pos_eval:value x y volumeForm=(single (1,1,1) 1:Torus R):=by
 rw [volumeForm,mono,value_atom,Int.cast_one]
 rfl
lemma inverse_pos:(inverseVolume:Torus R)*single (1,1,1) 1=1:=by
 rw [inverseVolume,single_mul_single,one_mul]
 change (single (0:XYZ) 1:Torus R)=1
 rfl
private def decomp:BiForm :=
 sub (add (mul5 h0 h1) (mul5 h2 h3)) (scale 4 (mul5 volumeForm FForm))
def check (h:BiForm):Bool :=
 (SparseCheck.collect h.re.re).isEmpty && (SparseCheck.collect h.re.im).isEmpty &&
 (SparseCheck.collect h.im.re).isEmpty && (SparseCheck.collect h.im.im).isEmpty
private theorem checked_component (f:Form) (h:(SparseCheck.collect f).isEmpty=true):evalF (R:=R) f=0:=by
 have hz:SparseCheck.collect f=[]:=List.isEmpty_iff.mp h
 have h0:=SparseCheck.eval_collect f
 rw [hz,SparseLaurent.eval_nil] at h0
 simp [evalF,←h0]
theorem checked (h:BiForm) (hh:check h=true):value x y h=0:=by
 simp only [check,Bool.and_eq_true] at hh
 simp only [value,graphPart,eval,Pair.eval,checked_component _ hh.1.1.1,checked_component _ hh.1.1.2,
   checked_component _ hh.1.2,checked_component _ hh.2,map_zero,add_zero,mul_zero]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem decomp_checked:check decomp=true:=by decide +kernel
theorem decomp_eval (hx:x^2=3) (hy:y^2=5) :
   value x y h0*value x y h1+value x y h2*value x y h3=(4:Torus R)*(single (1,1,1) 1*FL):=by
 have hz:=checked x y decomp decomp_checked
 simpa only [decomp,value_sub,value_add,value_mul5 x y hx hy,value_scale,vol_pos_eval,F_eval x y hx hy,
   Int.cast_ofNat,sub_eq_zero] using hz
private lemma eval_scaleF (s:ℤ) (f:Form) :
   evalF (R:=R) (PackedLaurent.Form.scale s f)=(s:LF R)*evalF f:=by
 have he:(single (0:Exp) s:CartierResidue.Laurent Exp)=(s:CartierResidue.Laurent Exp):=rfl
 simp only [evalF,PackedLaurent.Form.scale,PackedLaurent.Form.constant,PackedLaurent.Form.denotation,map_mul,he,map_intCast]
theorem rootSp (s t:ℤ) (h:BiForm) :
   value x y (Sp s t h)=value ((s:R)*x) ((t:R)*y) h:=by
 change dropParam R (eval (singleZeroRingHom x) (singleZeroRingHom y) (Sp s t h))=_
 apply congrArg (dropParam R)
 simp only [value,graphPart,Sp,eval,Pair.eval,Pair.smul,eval_scaleF,map_mul,map_intCast]
 ring
@[simp] theorem graph_eval (hx:x^2=3) (hy:y^2=5) (s t:ℤ) :
   value x y (graphForm s t)=
     inverseVolume^2*GraphMoment.numerator (logDer xWeight) (logDer yWeight) (logDer zWeight)
       (value ((s:R)*x) ((t:R)*y) h0) (value ((s:R)*x) ((t:R)*y) h1)
       (value ((s:R)*x) ((t:R)*y) h2) (value ((s:R)*x) ((t:R)*y) h3):=by
 simp only [graphForm,det,grad,value_mul5 x y hx hy,value_add,value_sub,value_log,vol_eval,pow_two,rootSp,
   GraphMoment.numerator,GraphMoment.det,GraphMoment.grad]
 rfl
theorem graph_moment (hx:x^2=3) (hy:y^2=5) (s t:ℤ) (hs:s^2=1) (ht:t^2=1)
   (k:ℕ) (hz:(k+2:R)=0) (h4:IsUnit (4:R)):((FL^k*value x y (graphForm s t)):Torus R).coeff 0=0:=by
 have ht':((t:R)*y)^2=5:=by rw [mul_pow,hy,←Int.cast_pow,ht,Int.cast_one,one_mul]
 have hs':((s:R)*x)^2=3:=by rw [mul_pow,hx,←Int.cast_pow,hs,Int.cast_one,one_mul]
 rw [graph_eval x y hx hy]
 let a:=value ((s:R)*x) ((t:R)*y) h0
 let b:=value ((s:R)*x) ((t:R)*y) h1
 let c:=value ((s:R)*x) ((t:R)*y) h2
 let d:=value ((s:R)*x) ((t:R)*y) h3
 have hd:a*b+c*d=(4:Torus R)*(single (1,1,1) 1*FL):=decomp_eval _ _ hs' ht'
 have he:inverseVolume*(a*b+c*d)=(4:Torus R)*FL:=by
   rw [hd,mul_left_comm inverseVolume 4,←mul_assoc inverseVolume,inverse_pos,one_mul]
 have hm:=graph_laurent_vanish a b c d k hz
 rw [he,mul_pow,mul_assoc (4^k:Torus R),←map_ofNat (scalar R) 4,←map_pow,coeff_scal_mul] at hm
 exact (h4.pow k).mul_left_cancel (hm.trans (mul_zero _).symm)
end
end A329107.LaurentGraph
end
/- Sun107LaurentSymmetry -/
section
namespace A329107.LaurentSymmetry
open A329105
open ToricSymmetries FiniteMomentEvaluation ToricGraphMoment AddMonoidAlgebra LaurentGraph
open FixedToricSymmetries (weight swap project)
noncomputable section
variable {R:Type*} [CommRing R]
private lemma flip_inj (l m n:Bool):Function.Injective (FixedToricSymmetries.flip l m n):=by
 intro a b h
 cases l <;> cases m <;> cases n <;> simpa [FixedToricSymmetries.flip,Prod.ext_iff] using h
private lemma swap_inj:Function.Injective swap:=by
 intro a b h
 have h₁:=congrArg Prod.fst h
 have h₂:=congrArg (fun e:XYZ => e.2.2) h
 have h₃:=congrArg (fun e:XYZ => e.2.1) h
 exact Prod.ext h₁ (Prod.ext h₂ h₃)
private abbrev θ (u:Rˣ) (l m n:Bool):=transform (FixedToricSymmetries.flip l m n) (weight m n) u
private abbrev τ (u:Rˣ):=transform swap 0 u
private lemma FL_flip (u:Rˣ) (hu:(u:R)=(-5)) (l m n:Bool):θ u l m n (FL:Torus R)=FL:=by
 have hi:(5:R)*(↑u⁻¹:R)= -1:=by
   have H:((-5):R)*(↑u⁻¹:R)=1:=by rw [←hu,←Units.val_mul,mul_inv_cancel,Units.val_one]
   linear_combination -H
 have au (e:XYZ):(5:Torus R)*single e (↑u⁻¹:R)= -single e 1:=by
   rw [←map_ofNat (scalar R) 5]
   change single 0 5*single e (↑u⁻¹:R)=_
   rw [single_mul_single,zero_add,hi,←single_neg]
 have he (e:XYZ):(single e (-5:R):Torus R)= -5*single e 1:=by
   simpa only [Int.cast_neg,Int.cast_ofNat] using (mono_mul (R:=R) e (-5))
 cases l <;> cases m <;> cases n <;>
   simp [FL,XPoly,BPoly,FixedToricSymmetries.flip,weight,yWeight,zWeight,hu,map_ofNat,au,he] <;> ring
private lemma FL_swap (u:Rˣ):τ u (FL:Torus R)=FL:=by
 simp [FL,XPoly,BPoly,swap,map_ofNat]
 ring
theorem project_moment (u:Rˣ) (hu:(u:R)=(-5)) (a:Torus R) (k:ℕ) :
   ((FL^k*project u a):Torus R).coeff 0=16*((FL^k*a):Torus R).coeff 0:=by
 have ha (l m n:Bool):((FL^k*θ u l m n a):Torus R).coeff 0=((FL^k*a):Torus R).coeff 0 :=
   ct_weighted _ (flip_inj l m n) _ _ _ a (FL_flip u hu l m n) k
 have hs (b:Torus R):((FL^k*τ u b):Torus R).coeff 0=((FL^k*b):Torus R).coeff 0 :=
   ct_weighted _ swap_inj _ _ _ b (FL_swap u) k
 have hm (xs:List (Bool×Bool×Bool)) :
     ((FL^k*(xs.map fun (l,m,n) => θ u l m n a).sum):Torus R).coeff 0=xs.length*((FL^k*a):Torus R).coeff 0:=by
   induction xs with
   | nil => simp
   | cons h xs ih =>
     rcases h with ⟨l,m,n⟩
     simp only [List.map_cons,List.sum_cons,mul_add,coeff_add,Finsupp.add_apply,ha,ih,List.length_cons,Nat.cast_succ]
     ring
 simp only [project,mul_add,coeff_add,Finsupp.add_apply,hs,hm]
 rw [show PFCertificate.signs.length=8 by decide]
 push_cast
 ring
def moment (k:ℕ):Torus R →ₗ[R] R where
 toFun a:=((FL^k*a):Torus R).coeff 0
 map_add' a b:=by simp [mul_add,coeff_add,Finsupp.add_apply]
 map_smul' a b:=by
   change ((FL^k*(a • b)):Torus R).coeff 0=a*((FL^k*b):Torus R).coeff 0
   rw [mul_smul_comm]
   rfl
theorem cube_moment (u:Rˣ) (hu:(u:R)=(-5)) (k:ℕ)
   (hr:∀ x y z:ℤ,0≤ x → x≤ 1 → 0≤ z → z≤ y → y≤ 1 →
     ((FL^k*single (x,y,z) 1):Torus R).coeff 0=0)
   (H:Torus R) (hH:∀ e,H.coeff e≠0 →
     e.1.natAbs≤ 1 ∧ e.2.1.natAbs≤ 1 ∧ e.2.2.natAbs≤ 1) :
   ((FL^k*H):Torus R).coeff 0=0:=by
 have hm (e:XYZ) (he:H.coeff e≠0):moment (R:=R) k (single e 1)=0:=by
   obtain ⟨hx,hy,hz⟩:=hH e he
   let l:=decide (e.1 < 0)
   let m:=decide (e.2.1 < 0)
   let n:=decide (e.2.2 < 0)
   have ha (a:ℤ):(if decide (a < 0) then -a else a)=(a.natAbs:ℤ):=by
     by_cases h:a < 0 <;> simp [h,abs_of_neg,abs_of_nonneg,show ¬ a < 0 → 0≤ a by omega]
   have hf:FixedToricSymmetries.flip l m n e=((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)):=by
     simp only [l,m,n,FixedToricSymmetries.flip,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ha]
   have hflip:=ct_weighted _ (flip_inj l m n) _ u _ (single e (1:R)) (FL_flip u hu l m n) k
   rw [transform_single,hf,one_mul] at hflip
   change _=moment (R:=R) k (single e 1) at hflip
   rw [← hflip]
   have hz':((FL^k*single ((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)) 1):Torus R).coeff 0=0:=by
     by_cases hb:e.2.2.natAbs≤ e.2.1.natAbs
     · exact hr _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
     · let a:Torus R:=single ((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)) 1
       have hs:=ct_weighted _ swap_inj _ u _ a (FL_swap u) k
       change ((FL^k*τ u a):Torus R).coeff 0=_ at hs
       rw [← hs]
       simpa [a,swap] using hr (↑e.1.natAbs) (↑e.2.2.natAbs) (↑e.2.1.natAbs)
         (by omega) (by omega) (by omega) (by omega) (by omega)
   have heq:(((FL^k)*single ((e.1.natAbs:ℤ),(e.2.1.natAbs:ℤ),(e.2.2.natAbs:ℤ)) (↑(u^(weight m n e)):R)):Torus R).coeff 0=0:=by
     have hs (a:R) (v:XYZ):(single v a:Torus R)=scalar R a*single v 1:=by
       change single v a=single 0 a*single v 1
       rw [single_mul_single,zero_add,mul_one]
     rw [hs,mul_left_comm,coeff_scal_mul,hz',mul_zero]
   exact heq
 change moment k H=0
 rw [← sum_coeff_single H,Finsupp.sum,map_sum]
 refine Finset.sum_eq_zero (fun e he => ?_)
 have he':=hm e (Finsupp.mem_support_iff.mp he)
 change ((FL^k*single e (H.coeff e)):Torus R).coeff 0=0
 have hs:(single e (H.coeff e):Torus R)=scalar R (H.coeff e)*single e 1:=by
   change single e (H.coeff e)=single 0 (H.coeff e)*single e 1
   rw [single_mul_single,zero_add,mul_one]
 rw [hs,mul_left_comm,coeff_scal_mul]
 change moment (R:=R) k (single e 1)=0 at he'
 change H.coeff e*moment k (single e 1)=0
 rw [he',mul_zero]
end
end A329107.LaurentSymmetry
end
/- Sun107ProjectedData -/
section
namespace A329107.ProjectedGraphData
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
def rawGraph:BiForm:=sum [
 atom (-1,-1,-1,0) (-14850000) (-6570000) (-4770000) (-1890000),
 atom (-1,-1,0,0) (-270000) 2214000 1738800 1998000,
 atom (-1,-1,1,0) 18230400 10098000 7754400 4266000,
 atom (-1,-1,2,0) (-3013200) (-1756800) (-1360080) (-777600),
 atom (-1,0,-1,0) (-40689000) (-3921000) (-18815400) (-1881000),
 atom (-1,0,0,0) (-325792800) 19134000 (-143283600) 10209600,
 atom (-1,0,1,0) 217733400 117696600 97622280 52691400,
 atom (-1,0,2,0) (-4050000) (-2272800) (-1813680) (-1015200),
 atom (-1,1,-1,0) (-8834400) (-7890000) (-3906000) (-3585600),
 atom (-1,1,0,0) (-169722000) (-100281600) (-76319280) (-45151200),
 atom (-1,1,1,0) 58772520 34536600 26264520 15472440,
 atom (-1,1,2,0) (-297000) (-178680) (-129096) (-81720),
 atom (-1,2,-1,0) 2683800 1543800 1208520 693000,
 atom (-1,2,0,0) 1756080 1011600 797040 452880,
 atom (-1,2,1,0) (-1454760) (-833400) (-648648) (-375480),
 atom (-1,2,2,0) 183600 105360 81648 47376,
 atom (0,-1,-1,0) (-73980000) 59040000 (-44640000) 18036000,
 atom (0,-1,0,0) (-992952000) 765072000 (-593848800) 254232000,
 atom (0,-1,1,0) 51105600 (-14364000) 24256800 (-4968000),
 atom (0,-1,2,0) 86400 511200 83520 194400,
 atom (0,0,-1,0) 32832000 (-1356000) 3520800 (-8820000),
 atom (0,0,0,0) 35056800 (-24768000) 20476800 (-7912800),
 atom (0,0,1,0) (-8424000) 1072800 (-7711200) 1634400,
 atom (0,0,2,0) 1265760 556800 548640 259200,
 atom (0,1,-1,0) 1263600 750000 226800 442800,
 atom (0,1,0,0) 5022000 4338000 2754000 1558800,
 atom (0,1,1,0) (-2890080) (-633600) (-311040) (-923040),
 atom (0,1,2,0) 64800 55680 28512 23040,
 atom (0,2,-1,0) (-712800) (-427200) (-326880) (-187200),
 atom (0,2,0,0) (-406080) (-252000) (-198720) (-102240),
 atom (0,2,1,0) 371520 200160 157248 96480,
 atom (0,2,2,0) (-45792) (-26400) (-20448) (-11808),
 atom (1,-1,-1,0) 9450000 (-7290000) 5670000 (-2430000),
 atom (1,-1,0,0) 9558000 (-7290000) 5216400 (-2430000),
 atom (1,-1,1,0) (-2462400) 1458000 (-1296000) 486000,
 atom (1,-1,2,0) 75600 0 32400 0,
 atom (1,0,-1,0) (-3969000) 3063000 (-2341800) 1035000,
 atom (1,0,0,0) 2894400 3042000 (-2257200) (-698400),
 atom (1,0,1,0) 804600 (-671400) 530280 (-207000),
 atom (1,0,2,0) (-41040) 9600 (-13680) 0,
 atom (1,1,-1,0) 86400 (-42000) 39600 (-21600),
 atom (1,1,0,0) 10800 7200 (-2160) (-7200),
 atom (1,1,1,0) (-5400) 19800 (-14040) 2520,
 atom (1,1,2,0) 5400 (-4440) (-72) 360,
 atom (1,2,-1,0) 5400 3000 1800 1800,
 atom (1,2,0,0) (-2160) (-3600) (-2160) (-720),
 atom (1,2,1,0) 1080 360 216 360,
 atom (1,2,2,0) (-432) 240 144 (-144)
]
def projectedGraph:BiForm:=sum [
 atom (-1,-2,-2,0) 143100000000 82500000000 63900000000 36900000000,
 atom (-1,-2,-1,0) 132468750000 76106250000 58916250000 34368750000,
 atom (-1,-2,0,0) (-73035000000) (-39225000000) (-32265000000) (-17595000000),
 atom (-1,-2,1,0) (-26493750000) (-15221250000) (-11783250000) (-6873750000),
 atom (-1,-2,2,0) 5724000000 3300000000 2556000000 1476000000,
 atom (-1,-1,-2,0) 132468750000 76106250000 58916250000 34368750000,
 atom (-1,-1,-1,0) 1785847500000 1039912500000 805252500000 471037500000,
 atom (-1,-1,0,0) (-349380000000) (-112110000000) (-154197000000) (-47385000000),
 atom (-1,-1,1,0) (-357169500000) (-207982500000) (-161050500000) (-94207500000),
 atom (-1,-1,2,0) 5298750000 3044250000 2356650000 1374750000,
 atom (-1,0,-2,0) (-73035000000) (-39225000000) (-32265000000) (-17595000000),
 atom (-1,0,-1,0) (-349380000000) (-112110000000) (-154197000000) (-47385000000),
 atom (-1,0,0,0) (-1614492000000) 110880000000 (-727704000000) 47556000000,
 atom (-1,0,1,0) 69876000000 22422000000 30839400000 9477000000,
 atom (-1,0,2,0) (-2921400000) (-1569000000) (-1290600000) (-703800000),
 atom (-1,1,-2,0) (-26493750000) (-15221250000) (-11783250000) (-6873750000),
 atom (-1,1,-1,0) (-357169500000) (-207982500000) (-161050500000) (-94207500000),
 atom (-1,1,0,0) 69876000000 22422000000 30839400000 9477000000,
 atom (-1,1,1,0) 71433900000 41596500000 32210100000 18841500000,
 atom (-1,1,2,0) (-1059750000) (-608850000) (-471330000) (-274950000),
 atom (-1,2,-2,0) 5724000000 3300000000 2556000000 1476000000,
 atom (-1,2,-1,0) 5298750000 3044250000 2356650000 1374750000,
 atom (-1,2,0,0) (-2921400000) (-1569000000) (-1290600000) (-703800000),
 atom (-1,2,1,0) (-1059750000) (-608850000) (-471330000) (-274950000),
 atom (-1,2,2,0) 228960000 132000000 102240000 59040000,
 atom (0,-2,-2,0) (-71550000000) (-41250000000) (-31950000000) (-18450000000),
 atom (0,-2,-1,0) (-87750000000) (-37350000000) (-36630000000) (-18450000000),
 atom (0,-2,0,0) 53730000000 19050000000 21870000000 9810000000,
 atom (0,-2,1,0) 17550000000 7470000000 7326000000 3690000000,
 atom (0,-2,2,0) (-2862000000) (-1650000000) (-1278000000) (-738000000),
 atom (0,-1,-2,0) (-87750000000) (-37350000000) (-36630000000) (-18450000000),
 atom (0,-1,-1,0) (-1020195000000) 278175000000 (-437085000000) 43965000000,
 atom (0,-1,0,0) (-2357775000000) 1841655000000 (-1413855000000) 573615000000,
 atom (0,-1,1,0) 204039000000 (-55635000000) 87417000000 (-8793000000),
 atom (0,-1,2,0) (-3510000000) (-1494000000) (-1465200000) (-738000000),
 atom (0,0,-2,0) 53730000000 19050000000 21870000000 9810000000,
 atom (0,0,-1,0) (-2357775000000) 1841655000000 (-1413855000000) 573615000000,
 atom (0,0,0,0) 350568000000 (-247680000000) 204768000000 (-79128000000),
 atom (0,0,1,0) 471555000000 (-368331000000) 282771000000 (-114723000000),
 atom (0,0,2,0) 2149200000 762000000 874800000 392400000,
 atom (0,1,-2,0) 17550000000 7470000000 7326000000 3690000000,
 atom (0,1,-1,0) 204039000000 (-55635000000) 87417000000 (-8793000000),
 atom (0,1,0,0) 471555000000 (-368331000000) 282771000000 (-114723000000),
 atom (0,1,1,0) (-40807800000) 11127000000 (-17483400000) 1758600000,
 atom (0,1,2,0) 702000000 298800000 293040000 147600000,
 atom (0,2,-2,0) (-2862000000) (-1650000000) (-1278000000) (-738000000),
 atom (0,2,-1,0) (-3510000000) (-1494000000) (-1465200000) (-738000000),
 atom (0,2,0,0) 2149200000 762000000 874800000 392400000,
 atom (0,2,1,0) 702000000 298800000 293040000 147600000,
 atom (0,2,2,0) (-114480000) (-66000000) (-51120000) (-29520000),
 atom (1,-2,-2,0) 143100000000 82500000000 63900000000 36900000000,
 atom (1,-2,-1,0) 132468750000 76106250000 58916250000 34368750000,
 atom (1,-2,0,0) (-73035000000) (-39225000000) (-32265000000) (-17595000000),
 atom (1,-2,1,0) (-26493750000) (-15221250000) (-11783250000) (-6873750000),
 atom (1,-2,2,0) 5724000000 3300000000 2556000000 1476000000,
 atom (1,-1,-2,0) 132468750000 76106250000 58916250000 34368750000,
 atom (1,-1,-1,0) 1785847500000 1039912500000 805252500000 471037500000,
 atom (1,-1,0,0) (-349380000000) (-112110000000) (-154197000000) (-47385000000),
 atom (1,-1,1,0) (-357169500000) (-207982500000) (-161050500000) (-94207500000),
 atom (1,-1,2,0) 5298750000 3044250000 2356650000 1374750000,
 atom (1,0,-2,0) (-73035000000) (-39225000000) (-32265000000) (-17595000000),
 atom (1,0,-1,0) (-349380000000) (-112110000000) (-154197000000) (-47385000000),
 atom (1,0,0,0) (-1614492000000) 110880000000 (-727704000000) 47556000000,
 atom (1,0,1,0) 69876000000 22422000000 30839400000 9477000000,
 atom (1,0,2,0) (-2921400000) (-1569000000) (-1290600000) (-703800000),
 atom (1,1,-2,0) (-26493750000) (-15221250000) (-11783250000) (-6873750000),
 atom (1,1,-1,0) (-357169500000) (-207982500000) (-161050500000) (-94207500000),
 atom (1,1,0,0) 69876000000 22422000000 30839400000 9477000000,
 atom (1,1,1,0) 71433900000 41596500000 32210100000 18841500000,
 atom (1,1,2,0) (-1059750000) (-608850000) (-471330000) (-274950000),
 atom (1,2,-2,0) 5724000000 3300000000 2556000000 1476000000,
 atom (1,2,-1,0) 5298750000 3044250000 2356650000 1374750000,
 atom (1,2,0,0) (-2921400000) (-1569000000) (-1290600000) (-703800000),
 atom (1,2,1,0) (-1059750000) (-608850000) (-471330000) (-274950000),
 atom (1,2,2,0) 228960000 132000000 102240000 59040000
]
end A329107.ProjectedGraphData
end
/- Sun107RowCertificate -/
section
namespace A329107.RowCertificate
open A329105
open BiquadraticCertificate BiquadraticCertificate.BiForm
open ToricGraphMoment FiniteMomentEvaluation AddMonoidAlgebra LaurentGraph LaurentSymmetry
open Projection
open ProjectedGraphData (projectedGraph rawGraph)
open ConcreteGraphMoments (graphPart)
noncomputable section
inductive Axis where | x | y | z
def Axis.weight:Axis → XYZ →+ ℤ
 | .x => xWeight
 | .y => yWeight
 | .z => zWeight
structure Row where
 target:BiForm
 multiplier:ℤ
 exacts:List (ℤ × XYZ × Axis)
 graph0:ℤ
 graph1:ℤ
 f:ℤ
 w:ℤ
private def sign (a:Bool):ℤ:=if a then -1 else 1
private def graphs:List (Bool×Bool):=[(false,false),(false,true),(true,false),(true,true)]
def graphTerm (a b:Bool) (g h:ℤ) :=
 mul5 (const g 0 0 (sign a*sign b*h)) (Sp (sign a) (sign b) projectedGraph)
def exactTerm (q:ℤ × XYZ × Axis):=scale q.1 (projectTight (dxForm q.2.2.weight q.2.1))
def residual (r:Row):BiForm:=sub (scale r.multiplier (projectTight r.target))
 (add (sum (r.exacts.map exactTerm))
   (add (sum (graphs.map (fun (a,b) => graphTerm a b r.graph0 r.graph1)))
     (add (scale r.f (projectTight FForm)) (scale r.w (projectTight WForm)))))
def valid (r:Row):Bool:=fitsBi r.target &&
 (r.exacts.all (fun (_,e,a) => fitsBi (dxForm a.weight e))) && check (residual r)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem fits_graph:fitsBi rawGraph=true:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked_graph:check (sub (projectTight rawGraph) projectedGraph)=true:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked_raw:check (sub (graphForm 1 1) rawGraph)=true:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem fits_F:fitsBi FForm=true:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem fits_W:fitsBi WForm=true:=by decide +kernel
variable {R:Type*} [CommRing R]
private lemma of_mul_ct (k:ℕ) (s:R) (a:Torus R):moment k (scalar R s*a)=s*moment k a:=by
 change ((FL^k*(scalar R s*a)):Torus R).coeff 0=s*((FL^k*a):Torus R).coeff 0
 rw [mul_left_comm,coeff_scal_mul]
private lemma of_int_mul_ct (k:ℕ) (s:ℤ) (a:Torus R):moment k ((s:Torus R)*a)=(s:R)*moment k a:=by
 rw [←map_intCast (scalar R) s,of_mul_ct]
private lemma project_ct (u:Rˣ) (hu:(u:R)=(-5)) (x y:R) (a:BiForm) (hf:fitsBi a=true) (k:ℕ) :
   moment k (value x y (projectTight a))=((-5:R)^bound*16)*moment k (value x y a):=by
 have hp:value x y (projectTight a)=(-5:Torus R)^bound*FixedToricSymmetries.project u (value x y a) :=
   projectTight_correct u hu x y a hf
 rw [hp]
 have he:(((-5):Torus R)^bound)=scalar R ((-5:R)^bound):=by rw [map_pow,map_neg,map_ofNat]
 rw [he,of_mul_ct]
 change (-5:R)^bound*((FL^k*FixedToricSymmetries.project u (value x y a)):Torus R).coeff 0= _
 rw [project_moment u hu,mul_assoc]
 rfl
private lemma zero_exacts (u:Rˣ) (hu:(u:R)=(-5)) (x y:R) (hx:x^2=3) (hy:y^2=5)
   (k:ℕ) (hz:(k+2:R)=0) (xs:List (ℤ × XYZ × Axis))
   (hxs:(xs.all fun (_,e,a) => fitsBi (dxForm a.weight e))=true) :
   moment k (value x y (sum (xs.map exactTerm)))=0:=by
 induction xs with
 | nil => simp [sum,value,graphPart,eval_zero]
 | cons q qs ih =>
   rcases q with ⟨a,e,w⟩
   simp only [List.all_cons,Bool.and_eq_true] at hxs
   have H:=exact_vanish (R:=R) w.weight FL (single e 1) k hz
   change moment k _=0 at H
   change moment k (value x y (add (exactTerm (a,e,w)) (sum (qs.map exactTerm))))=0
   rw [value_add,map_add,ih hxs.2,add_zero,exactTerm,value_scale,of_int_mul_ct,project_ct u hu _ _ _ hxs.1,dx_eval x y hx hy,H,mul_zero,mul_zero]
private lemma zero_graphs (u:Rˣ) (hu:(u:R)=(-5)) (x y:R) (hx:x^2=3) (hy:y^2=5)
   (k:ℕ) (hz:(k+2:R)=0) (h4:IsUnit (4:R)) (a b:ℤ) :
   moment k (value x y (sum (graphs.map (fun (s,t) => graphTerm s t a b))))=0:=by
 generalize graphs=xs
 induction xs with
 | nil => simp [sum,value,graphPart,eval_zero]
 | cons q qs ih =>
   rcases q with ⟨c,d⟩
   let x':=((sign c:R)*x)
   let y':=((sign d:R)*y)
   have hs (a:Bool):sign a^2=1:=by cases a <;> decide
   have Hx:x'^2=3:=by dsimp [x']; rw [mul_pow,hx,←Int.cast_pow,hs,Int.cast_one,one_mul]
   have Hy:y'^2=5:=by dsimp [y']; rw [mul_pow,hy,←Int.cast_pow,hs,Int.cast_one,one_mul]
   have H:=graph_moment x' y' Hx Hy 1 1 (by decide) (by decide) k hz h4
   change moment k (value x' y' (graphForm 1 1))=0 at H
   have hraw:=checked x' y' _ checked_raw
   rw [value_sub,sub_eq_zero] at hraw
   have hg:=checked x' y' _ checked_graph
   rw [value_sub,sub_eq_zero] at hg
   have hz':moment k (value x' y' projectedGraph)=0:=by
     rw [←hg,project_ct u hu _ _ _ fits_graph,←hraw,H,mul_zero]
   change moment k (value x y (add (graphTerm c d a b) (sum _)))=0
   rw [value_add,map_add,ih,add_zero,graphTerm,value_mul5 x y hx hy,value_const,of_mul_ct,rootSp,hz',mul_zero]
theorem row_moment (u:Rˣ) (hu:(u:R)=(-5)) (x y:R) (hx:x^2=3) (hy:y^2=5)
   (k:ℕ) (hz:(k+2:R)=0) (h4:IsUnit (4:R)) (r:Row) (hr:valid r=true)
   (hm:IsUnit (r.multiplier:R)) (hF:(r.f:R)*moment k FL=0)
   (hW:moment k (value x y WForm)=0):moment k (value x y r.target)=0:=by
 simp only [valid,Bool.and_eq_true] at hr
 have ht:=checked x y _ hr.2
 rw [residual,value_sub,sub_eq_zero] at ht
 have hv:=congrArg (moment (R:=R) k) ht
 simp only [value_scale,value_add,map_add,of_int_mul_ct] at hv
 rw [zero_exacts u hu x y hx hy k hz _ hr.1.2,zero_graphs u hu x y hx hy k hz h4,
     project_ct u hu _ _ _ fits_F,F_eval x y hx hy,
     project_ct u hu _ _ _ fits_W,hW,mul_zero,mul_zero,
     project_ct u hu _ _ _ hr.1.1] at hv
 generalize he:(-5:R)^bound*16=v at hv
 rw [mul_left_comm (r.f:R) v,hF,mul_zero] at hv
 simp only [add_zero] at hv
 have h16:IsUnit (16:R):=by simpa only [show (16:R)=(4:R)^2 by ring] using h4.pow 2
 have hh:IsUnit v:=he ▸ ((hu ▸ u.isUnit).pow bound).mul h16
 exact (hm.mul hh).mul_left_cancel (by rw [mul_assoc,hv,mul_zero])
end
end A329107.RowCertificate
end
/- Sun107Rows -/
section
namespace A329107.Rows
open A329105 A329107.LaurentGraph A329107.RowCertificate
def ordinary:Row:=⟨UForm,8640,[((-107006400),(-1,-1,-1),.x),(9720000,(-1,-1,0),.x),(18891360,(-1,0,0),.x),(14968800,(0,-1,-1),.y),(50479200,(0,-1,0),.y)],39,2,0,30240⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ordinary_valid:valid ordinary=true:=by decide +kernel
def cube000:Row:=⟨mono 0 0 0 1,17635968000,[((-107006400),(-1,-1,-1),.x),(9720000,(-1,-1,0),.x),(18891360,(-1,0,0),.x),(14968800,(0,-1,-1),.y),(50479200,(0,-1,0),.y)],39,2,(-5555520),30240⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cube000_valid:valid cube000=true:=by decide +kernel
def cube010:Row:=⟨mono 0 1 0 1,1763596800,[((-51148800),(-1,-1,-1),.x),(3888000,(-1,-1,0),.x),(825120,(-1,0,0),.x),(2721600,(0,-1,-1),.y),((-26438400),(0,-1,0),.y)],3,5,(-203040),(-8640)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cube010_valid:valid cube010=true:=by decide +kernel
def cube011:Row:=⟨mono 0 1 1 1,3527193600,[(471700800,(-1,-1,-1),.x),((-91368000),(-1,-1,0),.x),((-608389920),(-1,0,0),.x),((-349725600),(0,-1,-1),.y),((-3262874400),(0,-1,0),.y)],(-1173),250,(-7508160),(-211680)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cube011_valid:valid cube011=true:=by decide +kernel
def cube100:Row:=⟨mono 1 0 0 1,17635968000,[(218289600,(-1,-1,-1),.x),((-9720000),(-1,-1,0),.x),(78118560,(-1,0,0),.x),(28576800,(0,-1,-1),.y),(522871200,(0,-1,0),.y)],129,(-58),(-3741120),(-99360)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cube100_valid:valid cube100=true:=by decide +kernel
def cube110:Row:=⟨mono 1 1 0 1,1763596800,[(2060294400,(-1,-1,-1),.x),((-167184000),(-1,-1,0),.x),((-145856160),(-1,0,0),.x),((-171460800),(0,-1,-1),.y),(249609600,(0,-1,0),.y)],(-339),(-145),(-2198880),(-60480)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cube110_valid:valid cube110=true:=by decide +kernel
def cube111:Row:=⟨mono 1 1 1 1,3527193600,[(17227166400,(-1,-1,-1),.x),((-1541592000),(-1,-1,0),.x),((-2780667360),(-1,0,0),.x),((-2273896800),(0,-1,-1),.y),((-6832447200),(0,-1,0),.y)],(-5799),(-446),36400320,1006560⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cube111_valid:valid cube111=true:=by decide +kernel
end A329107.Rows
end
/- CartierIterates -/
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
open scoped BigOperators
variable {w:XYZ →+ ℤ} {F:Laurent XYZ}
lemma pole_add (hF:MonicVertex w F) (k:ℕ) (H J:Laurent XYZ) :
   pole hF k (H+J)=pole hF k H+pole hF k J:=by
 symm
 apply pole_eq
 · obtain ⟨a,ha⟩:=pole_bounded hF k H
   obtain ⟨b,hb⟩:=pole_bounded hF k J
   refine ⟨max a b,fun e he => ?_⟩
   simp only [Pi.add_apply,ha e ((le_max_left a b).trans_lt he),
     hb e ((le_max_right a b).trans_lt he),add_zero]
 · funext e
   rw [act_add_right,act_pole,act_pole,coeff_add,Finsupp.add_apply]
lemma InBox.zero_eq_cast {H:Laurent XYZ} (h:InBox H 0) :
   H=((H.coeff 0:ℤ):Laurent XYZ):=by
 classical
 ext e
 change H.coeff e=(single (0:XYZ) (H.coeff 0):Laurent XYZ).coeff e
 by_cases he:e=0
 · subst e; simp
 · rw [coeff_single,Finsupp.single_apply,if_neg (Ne.symm he)]
   by_contra hn
   obtain ⟨hx,hy,hz⟩:=h e hn
   exact he (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hx))
     (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hy))
       (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hz))))
lemma cube_first_term {p k:ℕ} (hp:p.Prime) (hk:0 < k) (hkp:k ≤ p)
   (hf:InBox F 1) {H:Laurent XYZ} (hH:InBox H (k-1)) :
   stride p hp.ne_zero (F^(p-k)*H) =
     ((F^(p-k)*H).coeff 0:Laurent XYZ):=by
 have hb:=(hf.pow (p-k)).mul hH
 have hb':InBox (F^(p-k)*H) (p*1-1):=by
   simpa only [mul_one,show p-k+(k-1)=p-1 by omega] using hb
 have hs:=(InBox.stride hp.pos (by decide:0 < 1) hb').zero_eq_cast
 simpa only [stride_coeff,select,smul_zero] using hs
lemma pow_dvd_mul_of_weighted (P:ℤ) {u v s t:ℕ} {x:ℤ}
   (huv:u ≤ v) (hst:t ≤ (v-u)+s) (h:P^s ∣ P^u*x):P^t ∣ P^v*x:=by
 apply (pow_dvd_pow P hst).trans
 have hh:=mul_dvd_mul (dvd_refl (P^(v-u))) h
 rw [← pow_add, ← mul_assoc, ← pow_add,Nat.sub_add_cancel huv] at hh
 exact hh
lemma pole_iterate_expansion (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (k l r n:ℕ) (hkl:k ≤ p*l) (hr:0 < r) (H:Laurent XYZ) (e:XYZ) :
   (p:ℤ)^r ∣ select (p^(n+1)) (pole hF k H) e -
     ∑ a:Fin l → Fin r,(p:ℤ)^shiftSum a *
       select (p^n) (pole hF (l+shiftSum a)
         (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e:=by
 simpa only [select,smul_smul,pow_succ' p n] using
   pole_cartier_expansion hF p hp k l r hkl hr H ((p^n) • e)
theorem iterates_of_pole_two_certificate (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (hp5:5 ≤ p) (hbox:InBox F 1) (S:Laurent XYZ → Prop)
   (hseed:S F) (hS:∀ H,S H → InBox H 1)
   (hzero:∀ H,S H → (p:ℤ) ∣ (F^(p-2)*H).coeff 0)
   (hstep:∀ H,S H → ∃ J Q:Laurent XYZ,S J ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*H))=J+((p:ℤ):Laurent XYZ)*Q)
   (n:ℕ) :
   (∀ H,S H → ∀ e,(p:ℤ)^n ∣ select (p^n) (pole hF 2 H) e) ∧
   (∀ k:ℕ,0 < k → ∀ H,InBox H (k-1) → ∀ e,
     (p:ℤ)^(n-1) ∣ (p:ℤ)^poleWeight k*select (p^n) (pole hF k H) e):=by
 induction n with
 | zero => simp
 | succ n ih =>
   constructor
   · intro H hH e
     have hex:=pole_iterate_expansion hF p hp 2 1 (n+1) n (by omega) (by omega) H e
     refine dvd_add hex (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
     let j:=shiftSum a
     let K:=stride p hp.ne_zero (correction p F^j*(F^(p*1-2)*H))
     have hK:InBox K (1+j-1):=lift_numerator_box hp (by decide) (by decide)
       (by omega) hbox (hS H hH)
     change (p:ℤ)^(n+1) ∣ (p:ℤ)^j*select (p^n) (pole hF (1+j) K) e
     by_cases hj:j=0
     · have hb:=cube_first_term hp (by decide:0 < 2) (by omega:2≤ p) hbox (hS H hH)
       obtain ⟨b,hb0⟩:=hzero H hH
       have hK0:K=((F^(p-2)*H).coeff 0:Laurent XYZ):=by
         simpa only [K,hj,pow_zero,one_mul,mul_one] using hb
       rw [hj,pow_zero,one_mul,add_zero,hK0]
       rw [← mul_one ((F^(p-2)*H).coeff 0:Laurent XYZ),pole_const_mul, ← pole_over_one hF]
       change (p:ℤ)^(n+1) ∣ (F^(p-2)*H).coeff 0*select (p^n) (pole hF 2 F) e
       rw [hb0,mul_assoc,pow_succ']
       exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih.1 F hseed e) _)
     by_cases hj1:j=1
     · obtain ⟨J,Q,hJ,hQ,hK1⟩:=hstep H hH
       have heK:K=J+((p:ℤ):Laurent XYZ)*Q:=by
         simpa only [K,hj1,pow_one,mul_one] using hK1
       rw [hj1,pow_one,heK,pole_add,pole_const_mul]
       change (p:ℤ)^(n+1) ∣ (p:ℤ)*(select (p^n) (pole hF 2 J) e +
         (p:ℤ)*select (p^n) (pole hF 2 Q) e)
       rw [mul_add]
       apply dvd_add
       · rw [pow_succ']; exact mul_dvd_mul (dvd_refl _) (ih.1 J hJ e)
       · rw [← mul_assoc, ← pow_two]
         apply pow_dvd_mul_of_weighted (u:=poleWeight 2) (s:=n-1)
         · decide
         · have:poleWeight 2=0:=rfl
           omega
         · exact ih.2 2 (by decide) Q hQ e
     · apply pow_dvd_mul_of_weighted (u:=poleWeight (1+j)) (s:=n-1)
       · have hh:=weight_low_remainder (j:=j) (by omega); omega
       · have hh:=weight_low_remainder (j:=j) (by omega); omega
       · exact ih.2 _ (by omega) K hK e
   · intro k hk H hH e
     by_cases hn:n=0
     · simp [hn]
     let l:=firstPole p k
     have hl:0 < l:=firstPole_pos p k
     have hkl:k≤ p*l:=firstPole_bound hp.pos hk
     have hex:=pole_iterate_expansion hF p hp k l (n+1) n hkl (by omega) H e
     have hex':(p:ℤ)^n ∣ (p:ℤ)^poleWeight k *
         (select (p^(n+1)) (pole hF k H) e -
           ∑ a:Fin l → Fin (n+1),(p:ℤ)^shiftSum a *
             select (p^n) (pole hF (l+shiftSum a)
               (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e) :=
       dvd_mul_of_dvd_right ((pow_dvd_pow (p:ℤ) (Nat.le_succ n)).trans hex) _
     rw [mul_sub,Finset.mul_sum] at hex'
     refine dvd_add hex' (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
     let j:=shiftSum a
     let K:=stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))
     have hK:InBox K (l+j-1):=lift_numerator_box hp hk hl hkl hbox hH
     change (p:ℤ)^n ∣ (p:ℤ)^poleWeight k*((p:ℤ)^j*select (p^n) (pole hF (l+j) K) e)
     by_cases hj:j=0
     · by_cases hl1:l=1
       · have hb:=cube_first_term hp hk (by simpa only [hl1,mul_one] using hkl) hbox hH
         have heK:K=((F^(p-k)*H).coeff 0:Laurent XYZ):=by
           simpa only [K,hj,hl1,pow_zero,one_mul,mul_one] using hb
         rw [hj,hl1,add_zero,pow_zero,one_mul,heK,
           ← mul_one ((F^(p-k)*H).coeff 0:Laurent XYZ),pole_const_mul, ← pole_over_one hF]
         exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (ih.1 F hseed e) _) _
       · rw [← mul_assoc, ← pow_add]
         have hh:=weight_large_pole hp5 (show 1 < firstPole p k by change 1 < l; omega)
         apply pow_dvd_mul_of_weighted (u:=poleWeight (l+j)) (s:=n-1)
         · simpa only [hj,add_zero] using (Nat.le_of_succ_le hh)
         · simp only [hj,add_zero]; change poleWeight l+1 ≤ poleWeight k at hh; omega
         · exact ih.2 _ (by omega) K hK e
     · rw [← mul_assoc, ← pow_add]
       have hh:=weight_correction hp5 hk (show 0 < j by omega)
       change poleWeight (l+j)+1≤ j+poleWeight k at hh
       apply pow_dvd_mul_of_weighted (u:=poleWeight (l+j)) (s:=n-1)
       · omega
       · omega
       · exact ih.2 _ (by omega) K hK e
theorem cartier_of_cube_vanishing (hF:MonicVertex w F) (p:ℕ) (hp:p.Prime)
   (hp5:5 ≤ p) (hbox:InBox F 1)
   (hzero:∀ H,InBox H 1 → (p:ℤ) ∣ (F^(p-2)*H).coeff 0)
   (H:Laurent XYZ) (hH:InBox H 1) (r:ℕ) :
   CartierCondition p r (pole hF 2 H):=by
 apply (cartierCondition_iff_select ..).2
 intro s _ e
 have hstep:∀ A,InBox A 1 → ∃ J Q:Laurent XYZ,InBox J 1 ∧ InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*A))=J+((p:ℤ):Laurent XYZ)*Q:=by
   intro A hA
   have hb:=lift_numerator_box (F:=F) (k:=2) (l:=1) (j:=1) hp
     (by decide) (by decide) (by omega) hbox hA
   refine ⟨stride p hp.ne_zero (correction p F*(F^(p-2)*A)),0,?_,?_,by rw [mul_zero,add_zero]⟩
   · simpa only [pow_one,mul_one] using hb
   · intro a ha; exact (ha (by rfl)).elim
 exact (iterates_of_pole_two_certificate hF p hp hp5 hbox (fun A => InBox A 1)
   hbox (fun _ h => h) hzero hstep s).1 H hH e
private lemma stride_dilate_mul (p:ℕ) (hp:p ≠ 0) (f g:Laurent XYZ) :
   stride p hp (dilate p f*g)=f*stride p hp g:=by
 ext e
 simp only [stride_coeff, ← act_coeff]
 have h:(dilate p f*g).coeff=act (dilate p f) g.coeff :=
   funext fun a => (act_coeff (dilate p f) g a).symm
 rw [h,select_act]
lemma stride_const_mul (p:ℕ) (hp:p ≠ 0) (c:ℤ) (f:Laurent XYZ) :
   stride p hp ((c:Laurent XYZ)*f)=(c:Laurent XYZ)*stride p hp f:=by
 ext e
 rw [coeff_int_mul]
 change (((c:Laurent XYZ)*f).coeff (p • e))=c*f.coeff (p • e)
 exact coeff_int_mul _ _ _
theorem correction_balance (p:ℕ) (hp:p.Prime) (hbox:InBox F 1)
   (H:Laurent XYZ) (hH:InBox H 1) :
   ((p:ℤ):Laurent XYZ)*stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
     (((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F - stride p hp.ne_zero (F^(2*p-2)*H):=by
 have hP:F^p*(F^(p-2)*H)=F^(2*p-2)*H:=by
   rw [← mul_assoc, ← pow_add,show p+(p-2)=2*p-2 by have:=hp.two_le; omega]
 have heq:((p:ℤ):Laurent XYZ)*(correction p F*(F^(p-2)*H)) =
     dilate p F*(F^(p-2)*H)-F^(2*p-2)*H:=by
   rw [← hP, ← sub_mul,correction_eq p hp F,sub_sub_cancel,mul_assoc]
 have hs:∀ A B:Laurent XYZ,
     stride p hp.ne_zero (A-B)=stride p hp.ne_zero A-stride p hp.ne_zero B:=by
   intro A B
   ext e
   rfl
 rw [← stride_const_mul,heq,hs,stride_dilate_mul,
   cube_first_term hp (by decide:0 < 2) hp.two_le hbox hH,mul_comm F]
lemma InBox.const_mul {H:Laurent XYZ} {r:ℕ} (h:InBox H r) (z:ℤ) :
   InBox ((z:Laurent XYZ)*H) r:=by
 intro e he
 apply h
 intro hh
 exact he (by rw [coeff_int_mul,hh,mul_zero])
theorem correction_of_mod_square (p:ℕ) (hp:p.Prime) (hbox:InBox F 1)
   (H J:Laurent XYZ) (hH:InBox H 1) (hJ:InBox J 1) (b:ℤ)
   (hb:(F^(p-2)*H).coeff 0=(p:ℤ)*b)
   (hN:∀ e,(p:ℤ)^2 ∣
     (2*((((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F) -
       stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J).coeff e) :
   ∃ Q:Laurent XYZ,InBox Q 1 ∧
     stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
       (J-(b:Laurent XYZ)*F)+((p:ℤ):Laurent XYZ)*Q:=by
 let K:=stride p hp.ne_zero (correction p F*(F^(p-2)*H))
 let J':=J-(b:Laurent XYZ)*F
 let R:=K-J'
 have hK:InBox K 1:=by
   have h:=lift_numerator_box (F:=F) (k:=2) (l:=1) (j:=1)
     hp (by decide) (by decide) (by simpa using hp.two_le) hbox hH
   simpa only [K,pow_one,mul_one] using h
 have hR:InBox R 1:=hK.sub (hJ.sub (hbox.const_mul b))
 have hd:∀ e,(p:ℤ) ∣ R.coeff e:=by
   intro e
   have heq:((p:ℤ):Laurent XYZ)*R =
       2*((((F^(p-2)*H).coeff 0:ℤ):Laurent XYZ)*F) -
         stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J:=by
     have h:=correction_balance p hp hbox H hH
     change ((p:ℤ):Laurent XYZ)*K=_ at h
     dsimp only [R,J']
     rw [mul_sub,h,hb,Int.cast_mul,mul_sub]
     ring
   have h:=hN e
   rw [← heq,coeff_int_mul,pow_two] at h
   have hp0:(p:ℤ) ≠ 0:=by exact_mod_cast hp.ne_zero
   exact (mul_dvd_mul_iff_left hp0).mp h
 let Q:Laurent XYZ:=ofCoeff (R.coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
 have hq:∀ e,Q.coeff e=R.coeff e/(p:ℤ) :=
   fun _ => Finsupp.mapRange_apply (hf:=by simp)
 refine ⟨Q, ?_, ?_⟩
 · intro e he
   apply hR
   intro hr
   exact he (by rw [hq,hr,Int.zero_ediv])
 · have hqeq:((p:ℤ):Laurent XYZ)*Q=R:=by
     ext e
     rw [coeff_int_mul,hq,Int.mul_ediv_cancel' (hd e)]
   rw [hqeq]
   change K=J'+R
   dsimp only [R]
   abel
end A329105.CartierResidue
end
/- Normalize -/
section
namespace A329105
open Polynomial
noncomputable def T (k:ℕ) (b c:ℤ):ℤ :=
 ((Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c)^k).coeff k
end A329105
end
/- Carry -/
section
namespace A329105
lemma central_carries {p r n j:ℕ} [hp:Fact p.Prime]
   (hn:p^r ∣ n) (hj:j < n) :
   p^(r-(n-j-1)) ∣ (j+j).choose j:=by
 let e:=n-j
 let b:=Nat.log p (j+j)+r+2
 have he:0 < e:=by dsimp [e]; omega
 have hje:j+e=n:=by dsimp [e]; omega
 rw [Nat.pow_dvd_iff_le_padicValNat hp.out.ne_one (Nat.choose_ne_zero (by omega)),
   padicValNat_choose' (n:=j) (k:=j) (b:=b) (by dsimp [b]; omega)]
 have sub:Finset.Ico e (r+1) ⊆
     (Finset.Ico 1 b).filter (fun i => p^i ≤ j%p^i+j%p^i):=by
   intro i hi
   obtain ⟨hei,hir⟩:=Finset.mem_Ico.mp hi
   have hir':i ≤ r:=by omega
   have hnd:p^i ∣ n:=(pow_dvd_pow p hir').trans hn
   have hpow:2*e ≤ p^i:=by
     calc
       2*e ≤ 2*i:=Nat.mul_le_mul_left 2 hei
       _ ≤ 2^i:=by
         cases i with
         | zero => simp
         | succ t =>
           have h:=Nat.lt_pow_self (n:=t) (by decide:1 < 2)
           rw [pow_succ]
           omega
       _ ≤ p^i:=Nat.pow_le_pow_left hp.out.two_le _
   have hp0:0 < p^i:=pow_pos hp.out.pos _
   have hm:(j%p^i+e)%p^i=0:=by
     rw [Nat.mod_add_mod,hje,Nat.mod_eq_zero_of_dvd hnd]
   have hlt:j%p^i < p^i:=Nat.mod_lt _ hp0
   have hh:j%p^i+e=p^i:=by
     have hh':=Nat.mod_add_div (j%p^i+e) (p^i)
     have hq:(j%p^i+e)/p^i ≤ 1:=by
       apply Nat.le_of_lt_succ
       rw [Nat.div_lt_iff_lt_mul hp0]
       omega
     have hle:p^i ≤ j%p^i+e:=by
       by_contra! h
       have hz:j%p^i+e=0:=(Nat.mod_eq_of_lt h).symm.trans hm
       exact (Nat.ne_of_gt (Nat.add_pos_right _ he)) hz
     have hq':0 < (j%p^i+e)/p^i:=(Nat.le_div_iff_mul_le hp0).2 (by simpa using hle)
     rw [show (j%p^i+e)/p^i=1 by omega,hm] at hh'
     simpa using hh'.symm
   apply Finset.mem_filter.mpr
   exact ⟨Finset.mem_Ico.mpr ⟨by omega,by dsimp [b]; omega⟩,by omega⟩
 have H:=Finset.card_le_card sub
 rw [Nat.card_Ico] at H
 dsimp only [e] at H
 omega
end A329105
end
/- TranslatedMoments -/
section
namespace A329105
noncomputable def bt (g:ℤ) (D:ℕ → ℤ) (n:ℕ):ℤ :=
 ∑ j ∈ Finset.range (n+1),(n.choose j:ℤ)*g^(n-j)*D j
noncomputable def adjacent (g α β:ℤ) (D:ℕ → ℤ) (j:ℕ):ℤ :=
 (α*j+β)*D j+α*g*j*D (j-1)
lemma bt_weighted (g α β:ℤ) (D:ℕ → ℤ) (n:ℕ) :
   bt g (adjacent g α β D) n=(α*n+β)*bt g D n:=by
 have shift:(∑ j ∈ Finset.range (n+1),(n.choose j:ℤ)*g^(n-j)*(α*g*j*D (j-1))) =
     ∑ j ∈ Finset.range (n+1),(n.choose j:ℤ)*g^(n-j)*(α*((n:ℤ)-j)*D j):=by
   rw [Finset.sum_range_succ',Finset.sum_range_succ (f:=fun j =>
     (n.choose j:ℤ)*g^(n-j)*(α*((n:ℤ)-j)*D j))]
   simp only [Nat.cast_zero,mul_zero,zero_mul,sub_self,add_zero,Nat.add_sub_cancel]
   apply Finset.sum_congr rfl
   intro j hj
   have hjn:=Finset.mem_range.mp hj
   have hC:(n.choose (j+1):ℤ)*((j:ℤ)+1)=(n.choose j:ℤ)*((n:ℤ)-j):=by
     rw [← Int.ofNat_sub hjn.le]
     exact_mod_cast (Nat.choose_succ_right_eq n j)
   have he:n-j=(n-(j+1))+1:=by omega
   push_cast
   conv_rhs => rw [he,pow_succ]
   linear_combination α*g^(n-(j+1))*g*D j*hC
 unfold bt adjacent
 simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
 rw [shift, ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro j _
 ring
noncomputable def geoBT (g:ℤ) (H:ℕ → ℤ) (n:ℕ):ℤ :=
 ∑ j ∈ Finset.range n,(n.choose (j+1):ℤ)*g^(n-1-j)*H j
lemma geoBT_succ (g:ℤ) (H:ℕ → ℤ) (n:ℕ) :
   geoBT g H (n+1)=g*geoBT g H n+bt g H n:=by
 unfold geoBT bt
 simp only [Nat.add_sub_cancel,Nat.choose_succ_succ,Nat.cast_add,add_mul,Finset.sum_add_distrib]
 rw [add_comm]
 congr 1
 rw [Finset.sum_range_succ (f:=fun j => (n.choose (j+1):ℤ)*g^(n-j)*H j)]
 simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),Nat.cast_zero,zero_mul,add_zero,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have hjn:=Finset.mem_range.mp hj
 have he:n-j=(n-1-j)+1:=by omega
 rw [he,pow_succ]
 ring
end A329105
end
/- LaurentMoments -/
section
namespace A329105
open CartierResidue AddMonoidAlgebra
section Tensor
variable {A B:Type*} [AddCommGroup A] [AddCommGroup B]
private noncomputable def leftEmbed:Laurent A →+* Laurent (A × B) :=
 AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inl A B)
private noncomputable def rightEmbed:Laurent B →+* Laurent (A × B) :=
 AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inr A B)
noncomputable def tensor (f:Laurent A) (g:Laurent B):Laurent (A × B) :=
 leftEmbed f*rightEmbed g
lemma tensor_pow (f:Laurent A) (g:Laurent B) (k:ℕ) :
   tensor f g^k=tensor (f^k) (g^k):=by
 simp [tensor,mul_pow]
lemma tensor_mul (f h:Laurent A) (g j:Laurent B) :
   tensor f g*tensor h j=tensor (f*h) (g*j):=by
 simp only [tensor,map_mul]
 ring
@[simp] lemma tensor_add_left (f g:Laurent A) (h:Laurent B) :
   tensor (f+g) h=tensor f h+tensor g h:=by simp [tensor,add_mul]
@[simp] lemma tensor_add_right (f:Laurent A) (g h:Laurent B) :
   tensor f (g+h)=tensor f g+tensor f h:=by simp [tensor,mul_add]
lemma tensor_coeff (f:Laurent A) (g:Laurent B) (a:A) (b:B) :
   (tensor f g).coeff (a,b)=f.coeff a*g.coeff b:=by
 classical
 induction f using induction_single_add with
 | hs i c =>
   induction g using induction_single_add with
   | hs j d =>
     by_cases hi:i=a <;> by_cases hj:j=b <;>
       simp [tensor,leftEmbed,rightEmbed,mapDomain_single,single_mul_single,
         coeff_single,hi,hj]
   | ha f g hf hg => simp only [tensor_add_right,coeff_add,Finsupp.add_apply,hf,hg,mul_add]
 | ha f g hf hg => simp only [tensor_add_left,coeff_add,Finsupp.add_apply,hf,hg,add_mul]
end Tensor
noncomputable def shiftedTri (b c:ℤ):Laurent ℤ :=
 LaurentPolynomial.T (-1)*(Polynomial.toLaurent
   (Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c))
lemma shiftedTri_explicit (b c:ℤ):shiftedTri b c =
   single 1 1+single 0 b+single (-1) c:=by
 simp only [shiftedTri,map_add,map_mul,Polynomial.toLaurent_X_pow,
   Polynomial.toLaurent_X,Polynomial.toLaurent_C,LaurentPolynomial.T,LaurentPolynomial.C,
   mul_add,single_mul_single]
 norm_num
lemma shiftedTri_moment (b c:ℤ) (k:ℕ):(shiftedTri b c^k).coeff 0=T k b c:=by
 rw [shiftedTri,mul_pow,LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply,one_mul]
 simp only [mul_neg,mul_one,neg_neg,add_zero,LaurentPolynomial.coeff_toLaurent]
 exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ k
lemma shiftedTri_bound (b c e:ℤ) (h:(shiftedTri b c).coeff e ≠ 0) :
   e.natAbs ≤ 1:=by
 classical
 by_contra! hne
 have h1:(1:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 have h0:(0:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 have hm:(-1:ℤ) ≠ e:=by intro hh; subst e; simp at hne
 exact h (by simp only [shiftedTri_explicit,coeff_add,Finsupp.add_apply,
   coeff_single,Finsupp.single_apply,h1,h0,hm,if_false,add_zero])
@[simp] lemma const_coeff_off_zero {A:Type*} [AddCommGroup A] (z:ℤ) (e:A) (he:e ≠ 0) :
   (z:Laurent A).coeff e=0:=by
 have h:((1:Laurent A).coeff e)=0:=by
   change (single (0:A) 1:Laurent A).coeff e=0
   simp [coeff_single,Ne.symm he]
 simpa only [mul_one,h,mul_zero] using coeff_int_mul (1:Laurent A) z e
end A329105
end
/- CartierBridge -/
section
namespace A329105
open CartierResidue AddMonoidAlgebra
def vertexWeight:XYZ →+ ℤ:=xExp+yExp+zExp
noncomputable def cubeVertex (F:Laurent XYZ) (hF:InBox F 1)
   (hTop:F.coeff (1,1,1)=1):MonicVertex vertexWeight F :=
 MonicVertex.of_top vertexWeight F (1,1,1) hTop (by
   intro e he ht
   by_contra hn
   obtain ⟨hx,hy,hz⟩:=hF e hn
   change 3 ≤ e.1+e.2.1+e.2.2 at he
   have hx':e.1 ≤ (e.1.natAbs:ℤ):=Int.le_natAbs
   have hy':e.2.1 ≤ (e.2.1.natAbs:ℤ):=Int.le_natAbs
   have hz':e.2.2 ≤ (e.2.2.natAbs:ℤ):=Int.le_natAbs
   exact ht (Prod.ext (by change e.1=(1:ℤ); omega)
     (Prod.ext (by change e.2.1=(1:ℤ); omega) (by change e.2.2=(1:ℤ); omega))))
end A329105
end
/- CartierSingleSeed -/
section
namespace A329105
open CartierResidue AddMonoidAlgebra
lemma boxedAdd {H J:Laurent XYZ} (hH:InBox H 1) (hJ:InBox J 1) :
   InBox (H+J) 1:=by
 intro e he
 by_cases hh:H.coeff e=0
 · apply hJ
   intro hj
   exact he (by simp only [coeff_add,Finsupp.add_apply,hh,hj,add_zero])
 · exact hH e hh
lemma boxedZero:InBox (0:Laurent XYZ) 1:=by
 intro e he
 exact (he (by rfl)).elim
lemma boxedScalar (c:ℤ):InBox (c:Laurent XYZ) 1:=by
 classical
 intro e he
 change (single (0:XYZ) c:Laurent XYZ).coeff e ≠ 0 at he
 have h:e=0:=by
   by_contra hn
   exact he (by simp only [coeff_single,Finsupp.single_apply,Ne.symm hn,if_false])
 subst e
 simp
lemma stride_add (p:ℕ) (hp:p ≠ 0) (H J:Laurent XYZ) :
   stride p hp (H+J)=stride p hp H+stride p hp J:=by
 ext e
 rfl
end A329105
end
/- CartierNumeric -/
section
namespace A329105
open Polynomial CartierResidue AddMonoidAlgebra
open scoped BigOperators
private noncomputable def triP (b c:ℤ):ℤ[X]:=X^2+C b*X+C c
private lemma triP_coeff_succ (b c:ℤ) (n k:ℕ) :
   ((triP b c)^(n+1)).coeff k =
     (if 2≤ k then ((triP b c)^n).coeff (k-2) else 0)+
     b*(if 1≤ k then ((triP b c)^n).coeff (k-1) else 0)+c*((triP b c)^n).coeff k:=by
 rw [pow_succ',triP,add_mul,add_mul,Polynomial.coeff_add,Polynomial.coeff_add,mul_assoc,
   coeff_C_mul,coeff_C_mul,coeff_X_pow_mul', ← pow_one X,coeff_X_pow_mul']
def denseStep (b c:ℤ) (xs:List ℤ):List ℤ :=
 List.ofFn fun k:Fin (xs.length+2) =>
   (if 2≤ k.val then xs[k.val-2]?.getD 0 else 0)+
   b*(if 1≤ k.val then xs[k.val-1]?.getD 0 else 0)+c*xs[k.val]?.getD 0
def denseRow (b c:ℤ):ℕ → List ℤ
 | 0 => [1]
 | n+1 => denseStep b c (denseRow b c n)
lemma denseRow_length (b c:ℤ) (n:ℕ):(denseRow b c n).length=2*n+1:=by
 induction n with
 | zero => rfl
 | succ n ih => simp only [denseRow,denseStep,List.length_ofFn,ih]; omega
private lemma denseRow_eq (b c:ℤ) (n k:ℕ) :
   (denseRow b c n)[k]?.getD 0=((triP b c)^n).coeff k:=by
 induction n generalizing k with
 | zero => cases k <;> simp [denseRow,Polynomial.coeff_one]
 | succ n ih =>
   by_cases hk:k < (denseRow b c (n+1)).length
   · have h':k < (denseRow b c n).length+2:=by
       simpa only [denseRow,denseStep,List.length_ofFn] using hk
     simp only [denseRow,denseStep,List.getElem?_ofFn,h',dif_pos,Option.getD_some,ih]
     exact (triP_coeff_succ b c n k).symm
   · rw [List.getElem?_eq_none (Nat.le_of_not_gt hk),Option.getD_none]
     symm
     apply Polynomial.coeff_eq_zero_of_natDegree_lt
     rw [denseRow_length] at hk
     have hd:(triP b c).natDegree ≤ 2:=by unfold triP; compute_degree!
     have hn:((triP b c)^(n+1)).natDegree ≤ (n+1)*2 :=
       Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd)
     omega
def fastDenseStep (b c:ℤ) (xs:List ℤ):List ℤ :=
 (List.zipWith (fun x y => x+b*y) ([0,0]++xs) ([0]++xs++[0])).zipWith
   (fun x y => x+c*y) (xs++[0,0])
private lemma padded_entry (xs:List ℤ) (a b k:ℕ) (hk:k < a+xs.length+b) :
   (List.replicate a 0 ++ xs ++ List.replicate b 0)[k]? =
     some (if a≤ k then xs[k-a]?.getD 0 else 0):=by
 by_cases ha:a≤ k
 · by_cases hx:k < a+xs.length
   · have h':k-a < xs.length:=by omega
     simp [List.getElem?_append,h',Nat.not_lt_of_ge ha,ha]
   · have h':xs.length≤ k-a:=by omega
     have h'':k-a-xs.length < b:=by omega
     simp [List.getElem?_append,h',h'',ha]
 · have h':k < a:=by omega
   simp [List.getElem?_append,h',ha]
private lemma fastDenseStep_eq (b c:ℤ) (xs:List ℤ):fastDenseStep b c xs=denseStep b c xs:=by
 apply List.ext_getElem?
 intro k
 by_cases hk:k < xs.length+2
 · have h₁:=padded_entry xs 2 0 k (by omega)
   have h₂:=padded_entry xs 1 1 k (by omega)
   have h₀:=padded_entry xs 0 2 k (by omega)
   simp only [List.replicate,List.append_nil,List.nil_append,zero_le, ↓reduceIte,Nat.sub_zero] at h₁ h₂ h₀
   simp only [fastDenseStep,denseStep,List.getElem?_zipWith,List.getElem?_ofFn,hk,dif_pos]
   rw [h₁,h₂,h₀]
 · have h₁:k ≥ (fastDenseStep b c xs).length:=by
     simp [fastDenseStep,List.length_zipWith,Nat.add_comm,Nat.add_left_comm]
     omega
   have h₂:k ≥ (denseStep b c xs).length:=by simp only [denseStep,List.length_ofFn]; omega
   rw [List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]
def fastDenseRow (b c:ℤ):ℕ → List ℤ
 | 0 => [1]
 | n+1 => fastDenseStep b c (fastDenseRow b c n)
lemma fastDenseRow_eq (b c:ℤ) (n:ℕ):fastDenseRow b c n=denseRow b c n:=by
 induction n with
 | zero => rfl
 | succ n ih => rw [fastDenseRow,ih,fastDenseStep_eq,denseRow]
def fastTri (b c:ℤ) (n:ℕ) (e:ℤ):ℤ :=
 if 0≤ e+n then (fastDenseRow b c n)[(e+n).toNat]?.getD 0 else 0
lemma shiftedTri_coeff_formula (b c:ℤ) (n:ℕ) (e:ℤ) :
   (shiftedTri b c^n).coeff e=fastTri b c n e:=by
 rw [shiftedTri,mul_pow,LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply,one_mul]
 simp only [mul_neg,mul_one,neg_neg,add_comm (n:ℤ) e]
 unfold fastTri
 split_ifs with h
 · rw [fastDenseRow_eq,denseRow_eq]
   have he:(((e+(n:ℤ)).toNat:ℕ):ℤ)=e+n:=Int.toNat_of_nonneg h
   rw [← he]
   rw [LaurentPolynomial.coeff_toLaurent]
   exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ (e+n).toNat
 · by_contra hn
   have hs:=Finsupp.mem_support_iff.mpr hn
   rw [LaurentPolynomial.support_coeff_toLaurent] at hs
   obtain ⟨k,_,hk⟩:=Finset.mem_map.mp hs
   change (k:ℤ)=e+n at hk
   omega
end A329105
end
/- CartierExceptional -/
section
namespace A329105
open CartierResidue AddMonoidAlgebra
def grid (a b c:Fin 3):XYZ:=((a.val:ℤ)-1,(b.val:ℤ)-1,(c.val:ℤ)-1)
private lemma grid_one (u:ℤ) (hu:u.natAbs ≤ 1):∃ i:Fin 3,u=(i.val:ℤ)-1:=by
 have h₁:u ≤ (u.natAbs:ℤ):=Int.le_natAbs
 have h₂:-u ≤ ((-u).natAbs:ℤ):=Int.le_natAbs
 rw [Int.natAbs_neg] at h₂
 refine ⟨⟨(u+1).toNat,by omega⟩,?_⟩
 change u=((u+1).toNat:ℤ)-1
 omega
lemma grid_covers (e:XYZ) (he:e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1) :
   ∃ a b c:Fin 3,e=grid a b c:=by
 obtain ⟨a,ha⟩:=grid_one _ he.1
 obtain ⟨b,hb⟩:=grid_one _ he.2.1
 obtain ⟨c,hc⟩:=grid_one _ he.2.2
 exact ⟨a,b,c,Prod.ext ha (Prod.ext hb hc)⟩
end A329105
end
/- LocalMoments -/
section
namespace A329107
open A329105 CartierResidue AddMonoidAlgebra
noncomputable def L0:Laurent XYZ:=tensor (shiftedTri (-8) 1) (tensor (shiftedTri (-5) (-5)) (shiftedTri (-5) (-5)))
noncomputable def L:Laurent XYZ:=L0+(((-2430):ℤ):Laurent XYZ)
noncomputable def U:Laurent XYZ:=(643:ℤ)*L+(2041200:ℤ)
def calcL (n:ℕ) (e:XYZ):ℤ :=
 ∑ k ∈ Finset.range (n+1),(n.choose k:ℤ)*(-2430)^(n-k)*
   fastTri (-8) 1 k e.1*fastTri (-5) (-5) k e.2.1*fastTri (-5) (-5) k e.2.2
theorem calcL_eq (n:ℕ) (e:XYZ):(L^n).coeff e=calcL n e:=by
 rw [L,add_pow,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,calcL]
 apply Finset.sum_congr rfl
 intro k _
 have he:L0^k*(((-2430):ℤ):Laurent XYZ)^(n-k)*(n.choose k:Laurent XYZ) =
     ((((n.choose k:ℤ)*(-2430)^(n-k)):ℤ):Laurent XYZ)*L0^k:=by
   push_cast
   ring
 rw [he,coeff_int_mul]
 rcases e with ⟨x,y,z⟩
 rw [L0,tensor_pow,tensor_coeff,tensor_pow,tensor_coeff]
 simp only [shiftedTri_coeff_formula,mul_assoc]
lemma L_box:InBox L 1:=by
 apply boxedAdd _ (boxedScalar (-2430))
 rintro ⟨x,y,z⟩ hs
 rw [L0,tensor_coeff,tensor_coeff] at hs
 exact ⟨shiftedTri_bound (-8) 1 x (left_ne_zero_of_mul hs),
   shiftedTri_bound (-5) (-5) y (left_ne_zero_of_mul (right_ne_zero_of_mul hs)),
   shiftedTri_bound (-5) (-5) z (right_ne_zero_of_mul (right_ne_zero_of_mul hs))⟩
lemma U_box:InBox U 1:=boxedAdd (L_box.const_mul 643) (boxedScalar 2041200)
noncomputable def L_vertex:MonicVertex vertexWeight L:=cubeVertex L L_box (by
 rw [← pow_one L,calcL_eq]
 decide +kernel)
theorem dvd_moment_of_cube (p r k:ℕ) (hp:p.Prime) (hp5:5 ≤ p) (hk:p^r ∣ k+2)
   (hc:∀ a b c:Fin 3,(p:ℤ) ∣ calcL (p-2) (grid a b c)) :
   (p:ℤ)^r ∣ (L^k*U).coeff 0:=by
 refine dvd_const_of_cartier p r k hp hk L U (pole L_vertex 2 U)
   (cartier_of_cube_vanishing L_vertex p hp hp5 L_box ?_ U U_box r) ?_
 · intro H hH
   rw [mul_comm]
   simp only [← act_coeff,act]
   apply Finset.dvd_sum
   intro e he
   obtain ⟨a,b,c,h⟩:=grid_covers (-e) (by
     obtain ⟨hx,hy,hz⟩:=hH e (Finsupp.mem_support_iff.mp he)
     simpa only [Prod.fst_neg,Prod.snd_neg,Int.natAbs_neg] using And.intro hx (And.intro hy hz))
   have he':(p:ℤ) ∣ (L^(p-2)).coeff (0-e):=by rw [zero_sub,h,calcL_eq]; exact hc a b c
   exact dvd_mul_of_dvd_right he' _
 · intro e
   rw [act_pole,sub_self]
   exact dvd_zero _
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem cube37:∀ a b c:Fin 3,(37:ℤ) ∣ calcL 35 (grid a b c):=by decide +kernel
theorem dvd_moment_37 (r k:ℕ) (hk:37^r ∣ k+2):(37:ℤ)^r ∣ (L^k*U).coeff 0 :=
 dvd_moment_of_cube 37 r k (by decide) (by decide) hk cube37
theorem single_seed (p r:ℕ) (hp:p.Prime) (hp5:5 < p)
   (hm:(p:ℤ) ∣ 2041200) (c:ℤ)
   (hb:(p:ℤ) ∣ (L^(p-1)).coeff 0)
   (hN:∀ e,(p:ℤ)^2 ∣
     (2*((((L^(p-1)).coeff 0:ℤ):Laurent XYZ)*L) -
       stride p hp.ne_zero (L^(2*p-1))-((p:ℤ):Laurent XYZ)*((c:Laurent XYZ)*L)).coeff e) :
   ∃ W:XYZ → ℤ,CartierCondition p r W ∧
     ∀ e,(p:ℤ)^r ∣ act (L^2) W e - U.coeff e:=by
 let P:=L^(p-2)
 let C:=correction p L*P
 let S:Laurent XYZ → Prop:=fun H => ∃ a:ℤ, ∃ Q:Laurent XYZ,
   InBox Q 1 ∧ H=(a:Laurent XYZ)*L+((p:ℤ):Laurent XYZ)*Q
 have hp1:P*L=L^(p-1):=by
   dsimp [P]
   rw [← pow_succ,show p-2+1=p-1 by omega]
 have hp2:L^(2*p-2)*L=L^(2*p-1):=by
   rw [← pow_succ,show 2*p-2+1=2*p-1 by omega]
 obtain ⟨b,hb0⟩:=hb
 have hb':(P*L).coeff 0=(p:ℤ)*b:=by rwa [hp1]
 obtain ⟨Q0,hQ0,hK0⟩:=correction_of_mod_square p hp L_box L
   ((c:Laurent XYZ)*L) L_box (L_box.const_mul c) b hb' (by
     intro e; change _ ∣ (2*((((P*L).coeff 0:ℤ):Laurent XYZ)*L) -
       stride p hp.ne_zero (L^(2*p-2)*L)-((p:ℤ):Laurent XYZ)*((c:Laurent XYZ)*L)).coeff e
     rw [hp1,hp2]
     exact hN e)
 have hK:stride p hp.ne_zero (C*L)=((c-b:ℤ):Laurent XYZ)*L+((p:ℤ):Laurent XYZ)*Q0:=by
   have h:correction p L*(P*L)=C*L:=by simp [C,mul_assoc]
   rw [← h,hK0]
   push_cast
   ring
 suffices hh:CartierCondition p r (pole L_vertex 2 U) by
   refine ⟨pole L_vertex 2 U,hh,fun e => ?_⟩
   rw [act_pole,sub_self]
   exact dvd_zero _
 apply (cartierCondition_iff_select ..).2
 intro j _ e
 refine (iterates_of_pole_two_certificate L_vertex p hp (by omega) L_box S ?_ ?_ ?_ ?_ j).1 U ?_ e
 · refine ⟨1,0,boxedZero,?_⟩
   simp
 · rintro H ⟨a,Q,hQ,rfl⟩
   exact boxedAdd (L_box.const_mul a) (hQ.const_mul p)
 · rintro H ⟨a,Q,_,rfl⟩
   change (p:ℤ) ∣ (P*((a:Laurent XYZ)*L+((p:ℤ):Laurent XYZ)*Q)).coeff 0
   have he:P*((a:Laurent XYZ)*L+((p:ℤ):Laurent XYZ)*Q) =
       (a:Laurent XYZ)*(P*L)+((p:ℤ):Laurent XYZ)*(P*Q):=by ring
   rw [he,coeff_add,Finsupp.add_apply,coeff_int_mul,coeff_int_mul,hp1]
   exact dvd_add (dvd_mul_of_dvd_right ⟨b,hb0⟩ _) (dvd_mul_right _ _)
 · rintro H ⟨a,Q,hQ,rfl⟩
   let A:=stride p hp.ne_zero (C*Q)
   have hA:InBox A 1:=by
     have hh:=lift_numerator_box (F:=L) (k:=2) (l:=1) (j:=1) hp
       (by decide) (by decide) (by omega) L_box hQ
     simpa only [A,C,P,pow_one,mul_one,mul_assoc] using hh
   let J:Laurent XYZ:=((a*(c-b):ℤ):Laurent XYZ)*L
   refine ⟨J,(a:Laurent XYZ)*Q0+A,⟨a*(c-b),0,boxedZero,by simp [J]⟩,
     boxedAdd (hQ0.const_mul a) hA,?_⟩
   have he:correction p L*(P*((a:Laurent XYZ)*L+((p:ℤ):Laurent XYZ)*Q)) =
       (a:Laurent XYZ)*(C*L)+((p:ℤ):Laurent XYZ)*(C*Q):=by dsimp [C]; ring
   change stride p hp.ne_zero _=_
   rw [he,stride_add,stride_const_mul,stride_const_mul,hK]
   dsimp only [A,J]
   push_cast
   ring
 · obtain ⟨a,ha⟩:=hm
   refine ⟨643,((a:ℤ):Laurent XYZ),boxedScalar a, ?_⟩
   dsimp [U]
   rw [ha]
   push_cast
   ring
def stepL (p:ℕ) (c₀:ℤ):Prop :=
 (p:ℤ) ∣ calcL (p-1) 0 ∧ ∀ a b c:Fin 3,
   (p:ℤ)^2 ∣ 2*calcL (p-1) 0*calcL 1 (grid a b c) - calcL (2*p-1) (p • grid a b c) - (p:ℤ)*c₀*calcL 1 (grid a b c)
theorem step (p r:ℕ) (c₀:ℤ) (hp:p.Prime) (hp5:5 < p)
   (hm:(p:ℤ) ∣ 2041200) (ht:stepL p c₀) :
   ∃ W:XYZ → ℤ,CartierCondition p r W ∧
     ∀ e,(p:ℤ)^r ∣ act (L^2) W e - U.coeff e:=by
 apply single_seed p r hp hp5 hm c₀
 · rw [calcL_eq]
   exact ht.1
 · intro e
   have hb:InBox (stride p hp.ne_zero (L^(2*p-1))) 1 :=
     InBox.stride hp.pos (by decide:0 < 2) (by simpa only [Nat.mul_comm p 2] using L_box.pow (2*p-1))
   change (p:ℤ)^2 ∣ ((((2:ℤ):Laurent XYZ)*((((L^(p-1)).coeff 0:ℤ):Laurent XYZ)*L)) -
     stride p hp.ne_zero (L^(2*p-1))-((p:ℤ):Laurent XYZ)*((c₀:Laurent XYZ)*L)).coeff e
   simp only [coeff_sub,Finsupp.sub_apply,coeff_int_mul]
   by_cases h:e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1
   · obtain ⟨a,b,c,rfl⟩:=grid_covers e h
     have he:L.coeff (grid a b c)=calcL 1 (grid a b c):=by simpa only [pow_one] using calcL_eq 1 _
     rw [he,calcL_eq,stride_coeff,select,calcL_eq, ← mul_assoc]
     simpa only [mul_assoc] using ht.2 a b c
   · have hF:L.coeff e=0:=by by_contra hn; exact h (L_box e hn)
     have hB:(stride p hp.ne_zero (L^(2*p-1))).coeff e=0:=by
       by_contra hn
       exact h (hb e hn)
     simp [hF,hB]
private theorem sevenTest:stepL 7 1:=by
 unfold stepL
 decide +kernel
theorem dvd_moment_7 (r k:ℕ) (hk:7^r ∣ k+2):(7:ℤ)^r ∣ (L^k*U).coeff 0:=by
 obtain ⟨W,hw,hW⟩:=step 7 r 1 (by decide) (by decide) (by decide) sevenTest
 exact dvd_const_of_cartier 7 r k (by decide) hk L U W hw hW
end A329107
end
/- Trinomial -/
section
namespace A328786.Trinomial
open Polynomial
open OMA.S_oeis_a329107 (T)
lemma central {R:Type*} [CommRing R] (b:R) (k:ℕ) :
   (((X:R[X])^2+C b*X+1)^k).coeff k =
     ∑ j ∈ Finset.range (k+1),(k.choose j:R)*(b-2)^j*((2*(k-j)).choose (k-j):R):=by
 have h:(X:R[X])^2+C b*X+1=(C (b-2)*X)+(X+1)^2:=by
   rw [map_sub,C_ofNat]; ring
 rw [h,add_pow,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j hj
 have hjk:j≤ k:=by simpa using Finset.mem_range.mp hj
 have he:(C (b-2)*X)^j*((X+1)^2)^(k-j)*(k.choose j:R[X]) =
     X^j*(C ((k.choose j:R)*(b-2)^j)*(X+1)^(2*(k-j))):=by
   rw [mul_pow,pow_mul,C_mul,C_pow,C_eq_natCast]; ring
 rw [he,coeff_X_pow_mul',if_pos hjk,coeff_C_mul,coeff_X_add_one_pow]
lemma evenTerms (k:ℕ) (b c:ℤ):T k b c =
   ∑ j ∈ Finset.range (k+1),
     if 2∣k-j then (k.choose j:ℤ)*b^j*c^((k-j)/2)*((k-j).choose ((k-j)/2):ℤ) else 0:=by
 have h:(X:ℤ[X])^2+C b*X+C c=C b*X+expand ℤ 2 (X+C c):=by
   simp only [map_add,expand_X,expand_C]
   ring
 rw [T,h,add_pow,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j hj
 have hjk:j≤ k:=by simpa using Finset.mem_range.mp hj
 have he:(C b*X)^j*(expand ℤ 2 (X+C c))^(k-j)*(k.choose j:ℤ[X]) =
     X^j*(C ((k.choose j:ℤ)*b^j)*expand ℤ 2 ((X+C c)^(k-j))):=by
   rw [mul_pow,map_pow,C_mul,C_pow,C_eq_natCast]; ring
 rw [he,coeff_X_pow_mul',if_pos hjk,coeff_C_mul,coeff_expand (by decide:0 < 2)]
 split_ifs with h2
 · rw [coeff_X_add_C_pow,show k-j-(k-j)/2=(k-j)/2 by omega]
   ring
 · ring
end A328786.Trinomial
end
/- H1Bridge -/
section
namespace A329107
open A329105 CartierResidue AddMonoidAlgebra
open OMA.S_oeis_a329107 (a)
noncomputable def F:Laurent XYZ:=L
noncomputable def V:Laurent XYZ:=U
noncomputable def D (k:ℕ):ℤ:=(F^k).coeff 0
noncomputable def c (k:ℕ):ℤ :=
 OMA.S_oeis_a329107.T k (-8) 1*OMA.S_oeis_a329107.T k (-5) (-5)^2
noncomputable def S (n:ℕ):ℤ :=
 ∑ k ∈ Finset.range n,2430^(n-1-k)*((840*k+197)*c k)
lemma bt_D (k:ℕ):bt 2430 D k=c k:=by
 have h:L0=F+((2430:ℤ):Laurent XYZ):=by simp [F,L]
 have hC:(L0^k).coeff 0=c k:=by
   change (L0^k).coeff (0,(0,0))=_
   rw [L0,tensor_pow,tensor_coeff,tensor_pow,tensor_coeff]
   simp only [shiftedTri_moment,c,pow_two,A329105.T,OMA.S_oeis_a329107.T]
 rw [← hC,h,add_pow,coeff_sum,Finsupp.finsetSum_apply,bt]
 apply Finset.sum_congr rfl
 intro j _
 have hj:F^j*((2430:ℤ):Laurent XYZ)^(k-j)*(k.choose j:Laurent XYZ) =
     ((((k.choose j:ℤ)*2430^(k-j)):ℤ):Laurent XYZ)*F^j:=by
   push_cast
   ring
 rw [hj,coeff_int_mul,D]
lemma weighted_as_geo (g:ℤ) (C D:ℕ → ℤ) (hbt:∀ k,bt g D k=C k) (n:ℕ) :
   (∑ k ∈ Finset.range n,g^(n-1-k)*((840*k+197)*C k))=geoBT g (adjacent g 840 197 D) n:=by
 induction n with
 | zero => simp [geoBT]
 | succ n ih =>
   rw [geoBT_succ,← ih,bt_weighted,hbt]
   rw [Finset.sum_range_succ,Finset.mul_sum]
   simp only [Nat.succ_sub_one,Nat.sub_self,pow_zero,one_mul]
   congr 1
   apply Finset.sum_congr rfl
   intro j hj
   have hl:=Finset.mem_range.mp hj
   rw [show n-j=(n-1-j)+1 by omega,pow_succ]
   ring
lemma S_as_geo (n:ℕ):S n=geoBT 2430 (adjacent 2430 840 197 D) n:=weighted_as_geo 2430 c D bt_D n
lemma shifted (k:ℕ) :
   adjacent 2430 840 197 D (k+1)+(F^k*V).coeff 0 =
     ((k:ℤ)+2)*(840*D (k+1)+2041200*D k):=by
 have h:F^k*V=((643:ℤ):Laurent XYZ)*F^(k+1)+((2041200:ℤ):Laurent XYZ)*F^k:=by
   unfold V U F
   push_cast
   rw [pow_succ]
   ring
 rw [h,coeff_add,Finsupp.add_apply,coeff_int_mul,coeff_int_mul]
 simp only [adjacent,Nat.add_sub_cancel,Nat.cast_succ,D]
 ring
theorem geo_dvd (g:ℤ) (D E:ℕ → ℤ) (p r n:ℕ) (hp:p.Prime) (hn:p^r ∣ n)
   (hshift:∀ k,adjacent g 840 197 D (k+1)+E k =
     ((k:ℤ)+2)*(840*D (k+1)+840*g*D k))
   (hLocal:∀ s k:ℕ,p^s ∣ k+2 → (p:ℤ)^s ∣ E k) :
   (p:ℤ)^r ∣ geoBT g (adjacent g 840 197 D) n:=by
 rw [geoBT]
 apply Finset.dvd_sum
 intro j hj
 let d:=(p^r).gcd (j+1)
 have hjn:=Finset.mem_range.mp hj
 have hc:n*(n-1).choose j=n.choose (j+1)*(j+1):=by
   obtain ⟨i,rfl⟩:∃ i,n=i+1:=⟨n-1,by omega⟩
   simpa using Nat.add_one_mul_choose_eq i j
 have ht:p^r ∣ n.choose (j+1)*d:=by
   have h1:p^r ∣ n.choose (j+1)*(p^r):=dvd_mul_left _ _
   have h2:p^r ∣ n.choose (j+1)*(j+1):=hc ▸ hn.trans (dvd_mul_right _ _)
   simpa only [d,Nat.gcd_mul_left] using Nat.dvd_gcd h1 h2
 obtain ⟨s,_,he⟩:=(Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^r) (j+1))
 have hd:(d:ℤ) ∣ (j:ℤ)+1:=by exact_mod_cast Nat.gcd_dvd_right (p^r) (j+1)
 have hdj:(d:ℤ) ∣ adjacent g 840 197 D j:=by
   cases j with
   | zero => have hd1:d=1:=Nat.dvd_one.mp (Nat.gcd_dvd_right (p^r) (0+1)); simp [hd1]
   | succ k =>
     have hn':p^s ∣ k+2:=he ▸ Nat.gcd_dvd_right (p^r) (k+1+1)
     have hm:(d:ℤ) ∣ E k:=by
       change ((p^r).gcd (k+1+1):ℤ) ∣ _
       rw [he,Nat.cast_pow]
       exact hLocal s k hn'
     have hh:=hd.trans (dvd_mul_right ((k:ℤ)+1+1) (840*D (k+1)+840*g*D k))
     rw [show (k:ℤ)+1+1=(k:ℤ)+2 by ring, ← hshift k] at hh
     simpa only [add_sub_cancel_right] using dvd_sub hh hm
 have hm:=(show (p:ℤ)^r ∣ (n.choose (j+1):ℤ)*(d:ℤ) by exact_mod_cast ht).trans
   (mul_dvd_mul (dvd_refl (n.choose (j+1):ℤ)) hdj)
 simpa only [mul_assoc,mul_comm,mul_left_comm] using dvd_mul_of_dvd_left hm (g^(n-1-j))
theorem numerator_dvd (p r n:ℕ) (hp:p.Prime) (hn:p^r ∣ n)
   (hLocal:∀ s k:ℕ,p^s ∣ k+2 → (p:ℤ)^s ∣ (F^k*V).coeff 0):(p:ℤ)^r ∣ S n:=by
 rw [S_as_geo]
 exact geo_dvd 2430 D (fun k => (F^k*V).coeff 0) p r n hp hn (by simpa only [show (840:ℤ)*2430=2041200 by decide] using shifted) hLocal
private theorem T_neg (k:ℕ) (b c:ℤ):OMA.S_oeis_a329107.T k (-b) c=(-1)^k*OMA.S_oeis_a329107.T k b c:=by
 change OMA.S_oeis_a329107.T k (-b) c=(-1)^k*OMA.S_oeis_a329107.T k b c
 rw [A328786.Trinomial.evenTerms,A328786.Trinomial.evenTerms,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have h:j≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
 split_ifs with he
 · obtain ⟨q,hq⟩:=he
   have hk:k=j+2*q:=by omega
   have hm:(-1:ℤ)^k=(-1:ℤ)^j:=by rw [hk,pow_add,pow_mul]; norm_num
   rw [hm,neg_pow]
   ring
 · simp
private theorem numerator_raw (n:ℕ):S n =
   ∑ k ∈ Finset.range n,((840*k+197)*(-1:ℤ)^k*2430^(n-1-k)*OMA.S_oeis_a329107.T k 8 1*OMA.S_oeis_a329107.T k 5 (-5)^2:ℤ):=by
 unfold S
 apply Finset.sum_congr rfl
 intro k _
 unfold c
 have h8:OMA.S_oeis_a329107.T k (-8) 1=(-1)^k*OMA.S_oeis_a329107.T k 8 1:=T_neg k 8 1
 have h5:OMA.S_oeis_a329107.T k (-5) (-5)=(-1)^k*OMA.S_oeis_a329107.T k 5 (-5):=T_neg k 5 (-5)
 have h:(((-1:ℤ)^k)^2)=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
 rw [h8,h5,mul_pow,h,one_mul]
 ring
noncomputable def normSum (n:ℕ):ℤ :=
 ∑ k ∈ Finset.range n,
   (840*k+197)*(-1:ℤ)^k*486^(n-1-k)*OMA.S_oeis_a329107.T k 8 1*(OMA.S_oeis_a329107.T k 5 (-5)^2/5^k)
lemma normalized_eq (n:ℕ):S n=5^(n-1)*normSum n:=by
 rw [numerator_raw]
 exact OMA.R_oeis_a329107_R1.numerator_eq n
theorem normalized_of_raw (p r n:ℕ) (hp:p.Prime) (h5:p≠5)
   (h:(p:ℤ)^r ∣ S n):(p:ℤ)^r ∣ normSum n:=by
 have hf:Nat.Coprime p 5:=(hp.coprime_iff_not_dvd).mpr (fun H => h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp H))
 have hh:IsCoprime (p:ℤ) (5:ℤ):=hf.isCoprime
 rw [normalized_eq] at h
 exact ((hh.pow_left (m:=r)).pow_right (n:=n-1)).dvd_of_dvd_mul_left h
theorem exceptional (p r n:ℕ) (hn:p^r∣n) (hp:p=7 ∨ p=37) :
   (p:ℤ)^r ∣ normSum n:=by
 rcases hp with rfl|rfl
 · apply normalized_of_raw _ r n (by decide) (by decide)
   exact numerator_dvd 7 r n (by decide) hn dvd_moment_7
 · apply normalized_of_raw _ r n (by decide) (by decide)
   exact numerator_dvd 37 r n (by decide) hn dvd_moment_37
end A329107
end
/- Sun107Bridge -/
section
namespace A329107.LaurentBridge
open A329105 A329105.CartierResidue AddMonoidAlgebra
open LaurentGraph FiniteMomentEvaluation
noncomputable section
private lemma tensor_single' {A B:Type*} [AddCommGroup A] [AddCommGroup B] (a:A) (b:B) (s t:ℤ) :
   tensor (single a s) (single b t)=single (a,b) (s*t):=by
 ext e
 rcases e with ⟨i,j⟩
 rw [tensor_coeff]
 classical
 by_cases h:a=i <;> by_cases l:b=j <;> simp [coeff_single,Prod.ext_iff,h,l]
theorem F_int:A329107.F=(FL:Torus ℤ):=by
 simp only [A329107.F,L,L0,shiftedTri_explicit,tensor_add_left,tensor_add_right,
   tensor_single',FL,XPoly,BPoly,if_true,Bool.false_eq_true,if_false,neg_add,sub_eq_add_neg,add_mul,mul_add,
   neg_mul,mul_neg,one_mul,mul_one,single_mul_single,Prod.mk_add_mk]
 have h8:(8:Torus ℤ)=single 0 8:=rfl
 have h5:(5:Torus ℤ)=single 0 5:=rfl
 simp only [h8,h5,add_mul,mul_add,neg_mul,mul_neg,single_mul_single,Prod.mk_add_mk,←single_neg]
 norm_num
 abel
theorem F_map {R:Type*} [CommRing R]:coeffMap R A329107.F=(FL:Torus R):=by
 rw [F_int]
 simp only [FL,XPoly,BPoly,if_true,Bool.false_eq_true,if_false,map_sub,map_neg,map_mul,map_add,map_ofNat,
   mapRingHom_single,Int.coe_castRingHom,Int.cast_one]
theorem V_map {R:Type*} [CommRing R] (x y:R) (hx:x^2=3) (hy:y^2=5) :
   coeffMap R A329107.V=value x y UForm:=by
 have h:A329107.V=643*A329107.F+2041200:=by unfold A329107.V U A329107.F; push_cast; ring
 rw [h]
 simp only [map_add,map_mul,map_ofNat,F_map,UForm,value_add,value_scale,F_eval x y hx hy,value_mono]
 push_cast
 rw [show (single (0,0,0) (2041200:R):Torus R)=2041200 from
   (show scalar R 2041200=2041200 from map_ofNat _ _)]
end
end A329107.LaurentBridge
end
/- Sun107Diagonal -/
section
namespace A329107.Diagonal
open A329105
open LaurentGraph FiniteMomentEvaluation ToricGraphMoment ToricSymmetries
open LaurentGraph (value_add value_sub value_scale value_sum value_mono value_mul5 F_eval)
open Polynomial MomentPolynomials CuspSeries AddMonoidAlgebra
noncomputable section
variable {R:Type*} [CommRing R]
abbrev yv:XYZ:=(0,1,0)
abbrev zv:XYZ:=(0,0,1)
def E (v:XYZ):Torus R:=1+single (-v) 1
def TP:Torus R:=BPoly true*BPoly false+XPoly*(E yv*BPoly false+BPoly true*E zv)+1431
def WP:Torus R:=630*TP+331*FL
lemma map_WP {S:Type*} [CommRing S] (f:R →+* S) :
   mapRingHom _ f (WP:Torus R)=(WP:Torus S):=by
 simp only [WP,TP,FL,XPoly,BPoly,if_true,Bool.false_eq_true,if_false,E,map_add,map_mul,map_sub,map_neg,map_ofNat,
   mapRingHom_single,map_one]
lemma W_value (x y:R) (hx:x^2=3) (hy:y^2=5):value x y WForm=WP:=by
 rw [WForm,LaurentGraph.value_add,LaurentGraph.value_scale,LaurentGraph.value_scale,LaurentGraph.F_eval x y hx hy,TForm]
 simp only [WP,TP,EForm,E,XForm,XPoly,BForm,BPoly,if_true,Bool.false_eq_true,if_false,
   LaurentGraph.value_sum,LaurentGraph.value_add,LaurentGraph.value_sub,LaurentGraph.value_mul5 x y hx hy,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,value_mono,Int.cast_one]
 rw [mono_mul (0,-1,0) (-5),mono_mul (0,0,-1) (-5)]
 have he (n:ℤ):(single (0,0,0) (n:R):Torus R)=(n:Torus R):=mono_zero n
 rw [he (-8),he (-5),he 1431]
 have h1:(single (0,0,0) (1:R):Torus R)=1:=rfl
 have hY:(-yv)=((0,-1,0):XYZ):=rfl
 have hZ:(-zv)=((0,0,-1):XYZ):=rfl
 rw [h1,hY,hZ]
 push_cast
 ring
private lemma evX (t:R):evaluate t X=scalar R t:=by rw [evaluate,Polynomial.coe_eval₂RingHom,eval₂_X]
private lemma evAxis (t:R) (v:XYZ):evaluate t (C (axis v))=single v 1:=by
 rw [evaluate,Polynomial.coe_eval₂RingHom,eval₂_C,axis,mapRingHom_single,map_one]
private lemma pal (t:R) (h:9*t+1=0):(9:Torus R)*scalar R t+1=0:=by
 simpa only [map_add,map_mul,map_ofNat,map_one,map_zero] using congrArg (scalar R) h
private lemma ea (t:R) (ht:9*t+1=0):evaluate t ca=scalar R t*XPoly:=by
 simp only [ca,map_add,map_mul,map_one,evX,evAxis,XPoly]
 linear_combination pal t ht
private lemma bb (a:Bool):(BPoly a:Torus R)=
   single (if a then yv else zv) 1-5-5*single (-(if a then yv else zv)) 1:=by cases a <;> rfl
private lemma eb (t:R) (ht:9*t+1=0) (a:Bool) :
   evaluate t (cb (if a then yv else zv))=scalar R t*BPoly a:=by
 simp only [cb,c4,map_add,map_mul,map_one,map_ofNat,evX,evAxis,bb]
 linear_combination (1+single (-(if a then yv else zv)) 1)*pal t ht
private lemma derA (t:R):evaluate t ca.derivative=XPoly+9:=by
 simp only [ca,derivative_add,derivative_mul,derivative_X,derivative_one,derivative_C,add_zero,mul_zero,zero_mul,one_mul,
   map_add,map_one,map_zero,evAxis,XPoly]
 ring
private lemma derB (t:R) (a:Bool):evaluate t (cb (if a then yv else zv)).derivative=
   BPoly a+9*E (if a then yv else zv):=by
 simp only [cb,c4,derivative_add,derivative_mul,derivative_X,derivative_one,derivative_C,derivative_ofNat,
   add_zero,zero_add,mul_zero,zero_mul,one_mul,mul_one,map_add,map_mul,map_one,map_ofNat,evAxis,bb,E]
 ring
private abbrev scaleC:LP:=scale.map (Int.castRingHom Coeff)
private lemma scaleC_eq:scaleC=(1+4*X)*(1+3*X):=by
 change Polynomial.map (Int.castRingHom Coeff) scale=_
 simp only [scale,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,Polynomial.map_ofNat,Polynomial.map_X]
private lemma scaleEval (t:R):scale.eval₂ (Int.castRingHom R) t=(1+4*t)*(1+3*t):=by
 change (Polynomial.eval₂RingHom (Int.castRingHom R) t) scale=_
 simp only [scale,map_mul,map_add,map_one,map_ofNat,Polynomial.coe_eval₂RingHom,eval₂_X]
private lemma scaleDeriv (t:R):scale.derivative.eval₂ (Int.castRingHom R) t=7+24*t:=by
 change (Polynomial.eval₂RingHom (Int.castRingHom R) t) scale.derivative=_
 simp only [scale,derivative_mul,derivative_X,derivative_ofNat,derivative_one,mul_zero,zero_mul,add_zero,zero_add,mul_one,
   map_mul,map_add,map_ofNat,map_one,Polynomial.coe_eval₂RingHom,eval₂_X]
 ring
lemma scale_at_neg (t:R) (ht:9*t+1=0):scale.eval₂ (Int.castRingHom R) t=2430*t^4:=by
 rw [scaleEval]
 linear_combination (-270*t^3+30*t^2-2*t+1)*ht
private lemma scaleF (t:R) (ht:9*t+1=0):evaluate t scaleC=2430*(scalar R t)^4:=by
 rw [scaleC_eq]
 simp only [map_mul,map_add,map_one,map_ofNat,evX]
 let u:=scalar R t
 change (1+4*u)*(1+3*u)=2430*u^4
 have h:=pal t ht
 linear_combination (-270*u^3+30*u^2-2*u+1)*h
private lemma scaleD (t:R):evaluate t scaleC.derivative=7+24*scalar R t:=by
 rw [scaleC_eq]
 simp only [derivative_mul,derivative_add,derivative_one,derivative_ofNat,derivative_X,mul_zero,zero_mul,add_zero,zero_add,
   mul_one,map_add,map_mul,map_one,map_ofNat,evX]
 ring
private lemma flip_F (t:R) (ht:9*t+1=0):evaluate t negFamily=scalar R (-t^4)*FL:=by
 have hy:evaluate t (cb yv)=scalar R t*BPoly true:=eb t ht true
 have hz:evaluate t (cb zv)=scalar R t*BPoly false:=eb t ht false
 simp only [negFamily,map_sub,map_mul,evX,ea t ht,hy,hz,scaleF t ht,map_neg,map_pow,FL]
 ring
private lemma flip_F_derivative (t:R) (ht:9*t+1=0) :
   evaluate t negFamily.derivative=scalar R (-(4*t^3))*FL+scalar R (t^2)*TP:=by
 have hy:evaluate t (cb yv)=scalar R t*BPoly true:=eb t ht true
 have hz:evaluate t (cb zv)=scalar R t*BPoly false:=eb t ht false
 have hy':evaluate t (cb yv).derivative= BPoly true+9*E yv:=derB t true
 have hz':evaluate t (cb zv).derivative= BPoly false+9*E zv:=derB t false
 simp only [negFamily,derivative_sub,derivative_mul,derivative_X,map_sub,map_add,map_mul,map_one,map_pow,map_neg,map_ofNat,
   evX,ea t ht,hy,hz,derA,hy',hz',scaleD,FL,TP]
 let u:=scalar R t
 have h:9*u+1=0:=pal t ht
 linear_combination (-u^2*(BPoly true*BPoly false+XPoly*(E yv*BPoly false+BPoly true*E zv))-1080*u^2-39*u+7)*h
lemma moment_at_neg (t:R) (ht:9*t+1=0) (m:ℕ) :
   (numerator m).eval₂ (Int.castRingHom R) t=(-t^4)^(m-1)*((FL:Torus R)^(m-1)).coeff 0:=by
 rw [numerator_at,flip_F t ht,mul_pow,←map_pow,coeff_scal_mul]
private lemma tangent_at (t:R) (ht:9*t+1=0) (k:ℕ) :
   ((evaluate t negFamily)^k*evaluate t negFamily.derivative).coeff 0 =
     (-t^4)^k*(-(4*t^3)*((FL:Torus R)^(k+1)).coeff 0+t^2*((FL^k*TP):Torus R).coeff 0):=by
 rw [flip_F t ht,flip_F_derivative t ht,mul_pow,←map_pow,mul_assoc,coeff_scal_mul,mul_add]
 have he (v:R) (x:Torus R):FL^k*(scalar R v*x)=scalar R v*(FL^k*x):=by ring
 rw [he,he,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_scal_mul,coeff_scal_mul,←pow_succ (FL:Torus R) k]
theorem weighted_at_neg (t:R) (ht:9*t+1=0) (k:ℕ) (hz:(k+2:R)=0) :
   630*(7*(derivativeNumerator (k+2)).eval₂ (Int.castRingHom R) t-
       36*(scale*numerator (k+2)).eval₂ (Int.castRingHom R) t) =
     -7*scale.eval₂ (Int.castRingHom R) t*t^2*(-t^4)^k*((FL^k*WP):Torus R).coeff 0:=by
 have hn:(k+1:R)= -1:=by linear_combination hz
 have hw:((FL^k*WP):Torus R).coeff 0 =
     630*((FL^k*TP):Torus R).coeff 0+331*((FL:Torus R)^(k+1)).coeff 0:=by
   rw [WP,mul_add]
   have he (v:R) (x:Torus R):FL^k*(scalar R v*x)=scalar R v*(FL^k*x):=by ring
   rw [←map_ofNat (scalar R) 630,←map_ofNat (scalar R) 331,he,he]
   simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_scal_mul,←pow_succ]
 have hM:((evaluate t negFamily)^(k+1)).coeff 0=(-t^4)^(k+1)*((FL:Torus R)^(k+1)).coeff 0:=by
   rw [flip_F t ht,mul_pow,←map_pow,coeff_scal_mul]
 rw [hw,derivative_at,tangent_at t ht,hM,hn,Polynomial.eval₂_mul,moment_at_neg t ht,
   show k+2-1=k+1 by omega,pow_succ (-t^4) k,scaleEval,scaleDeriv]
 linear_combination (-t^4)^k*((FL:Torus R)^(k+1)).coeff 0*(30240*t^5+26040*t^4+13006*t^3+2317*t^2)*ht
end
end A329107.Diagonal
end
/- ClausenMatrix -/
section
namespace A329105
open Polynomial
open scoped BigOperators
section Quadratic
variable {R:Type*} [CommRing R]
private noncomputable def tri (a b c:R):R[X]:=C a*X^2+C b*X+C c
noncomputable def mid (n:ℕ) (a b c:R):R:=(tri a b c^n).coeff n
private lemma coeff_linear (a b:R) (n k:ℕ) (hk:k≤ n) :
   ((C a*X+C b)^n).coeff k=(n.choose k:R)*a^k*b^(n-k):=by
 rw [add_pow,finsetSum_coeff,Finset.sum_eq_single k]
 · rw [mul_pow,← C_pow,← C_pow,← C_eq_natCast]
   have h:C (a^k)*X^k*C (b^(n-k))*C (n.choose k:R) =
     C ((n.choose k:R)*a^k*b^(n-k))*X^k:=by simp only [map_mul]; ring
   rw [h,coeff_C_mul_X_pow,if_pos rfl]
 · intro j _ hj
   rw [mul_pow,← C_pow,← C_pow,← C_eq_natCast]
   have h:C (a^j)*X^j*C (b^(n-j))*C (n.choose j:R) =
     C ((n.choose j:R)*a^j*b^(n-j))*X^j:=by simp only [map_mul]; ring
   rw [h,coeff_C_mul_X_pow]
   simp [Ne.symm hj]
 · intro hn
   exact (hn (Finset.mem_range_succ_iff.mpr hk)).elim
private lemma middleExpansion (n:ℕ) (a b c:R):mid n a b c =
   ∑ j ∈ Finset.range (n+1),if 2∣j then
     (n.choose j:R)*(j.choose (j/2):R)*b^(n-j)*(a*c)^(j/2) else 0:=by
 unfold mid tri
 rw [show C a*X^2+C b*X+C c=(C a*X^2+C c)+C b*X by ring,add_pow,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j hj
 have hjn:=Finset.mem_range_succ_iff.mp hj
 rw [show (C a*X^2+C c)^j*(C b*X)^(n-j)*(n.choose j:R[X]) =
     C ((n.choose j:R)*b^(n-j))*expand R 2 ((C a*X+C c)^j)*X^(n-j) by
   simp only [map_pow,map_add,map_mul,expand_C,expand_X,mul_pow,← C_eq_natCast]
   simp only [← C_pow]
   ring]
 rw [coeff_mul_X_pow',if_pos (Nat.sub_le n j),coeff_C_mul,show n-(n-j)=j by omega,
   coeff_expand (by decide:0 < 2)]
 split_ifs with h
 · rw [coeff_linear _ _ _ _ (Nat.div_le_self _ _)]
   have he:j-j/2=j/2:=by obtain ⟨k,hk⟩:=h; omega
   rw [he,mul_pow]
   ring
 · simp
private lemma mid_eq (n:ℕ) {a b c a' c':R} (h:a*c=a'*c') :
   mid n a b c=mid n a' b c':=by simp only [middleExpansion,h]
private lemma mid_hom (n:ℕ) (a b c t u:R) :
   mid n (a*t^2) (b*(t*u)) (c*u^2)=(t*u)^n*mid n a b c:=by
 rw [middleExpansion,middleExpansion,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have hjn:=Finset.mem_range_succ_iff.mp hj
 split_ifs with h
 · have he:2*(j/2)=j:=by obtain ⟨k,hk⟩:=h; omega
   have ht:(a*t^2)*(c*u^2)=(a*c)*(t*u)^2:=by ring
   have hs:(t*u)^(n-j)*(t*u)^j=(t*u)^n:=by rw [← pow_add]; congr 1; omega
   simp only [ht,mul_pow,← pow_mul,he]
   linear_combination ((n.choose j:R)*(j.choose (j/2):R)*b^(n-j)*(a*c)^(j/2))*hs
 · simp
private lemma double_swap (p:Polynomial (Polynomial R)) (i j:ℕ) :
   ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp [hp,hq]
 | monomial n p =>
   induction p using Polynomial.induction_on' with
   | add f g hf hg => simp [map_add,hf,hg]
   | monomial m a =>
     rw [Bivariate.swap_monomial_monomial]
     by_cases h₁:i=m <;> by_cases h₂:j=n <;> simp [coeff_monomial,h₁,h₂,eq_comm]
private lemma centralScaled (a b c:R) (n:ℕ) :
   ((tri a b c)^n).coeff n=((tri 1 b (a*c))^n).coeff n :=
 mid_eq n (by simp)
set_option maxHeartbeats 300000 in
theorem square_mid (n:ℕ) (a b:R):mid n 1 (a+b) (a*b)^2 =
   ∑ j ∈ Finset.range (n+1),(n.choose j:R)*((n+j).choose j:R)*
     ((j+j).choose j:R)*((b-a)^2)^(n-j)*(a*b)^j:=by
 let aa:R[X]:=C b*X-C a
 let bb:R[X]:=1-X
 let cc:R[X]:=C (a*b)*(X-1)
 let dd:R[X]:=C b-C a*X
 let P:Polynomial (R[X]):=(C aa*X+C bb)*(C cc*X+C dd)
 let L:R[X]:=C b*X-1
 let M:R[X]:=1-C a*X
 let V:=mid n 1 (a+b) (a*b)
 have hSwap:Bivariate.swap P=tri (C a*L^2) (C (a+b)*(L*M)) (C b*M^2):=by
   simp only [P,aa,bb,cc,dd,L,M,tri,Bivariate.swap_C,Bivariate.swap_Y,
     Polynomial.map_C,Polynomial.map_X,map_mul,map_pow,map_one,map_add,map_sub]
   ring
 have hleft:((P^n).coeff n).coeff n=V^2:=by
   rw [← double_swap (P^n) n n,map_pow,hSwap]
   change (mid n (C a*L^2) (C (a+b)*(L*M)) (C b*M^2)).coeff n=_
   rw [mid_hom]
   have hV:mid n (C a) (C (a+b)) (C b)=C V:=by
     have hs:(tri a (a+b) b^n).map (C:R →+* R[X])=tri (C a) (C (a+b)) (C b)^n:=by
       simp only [tri,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,map_C,map_X]
     rw [mid, ← hs,coeff_map]
     exact congrArg (C:R →+* R[X]) (mid_eq (b:=a+b) n (show a*b=1*(a*b) by simp))
   rw [hV,mul_comm,coeff_C_mul]
   have hLM:L*M=tri (-(a*b)) (a+b) (-1):=by simp [L,M,tri]; ring
   rw [hLM,centralScaled]
   have h1:-(a*b)*(-1)=a*b:=by ring
   rw [h1]
   change V*V=V^2
   ring
 let D:R[X]:=C ((b-a)^2)*X
 let E:R[X]:=C (-(a*b))*(X-1)^2
 have hD:aa*dd-bb*cc=D:=by simp [aa,bb,cc,dd,D]; ring
 have hE:bb*cc=E:=by simp [bb,cc,E]; ring
 have hr:(P^n).coeff n=(((X+1)*(C (D+E)*X+C E))^n).coeff n:=by
   have hP:P=tri (aa*cc) (aa*dd+bb*cc) (bb*dd):=by simp only [P,tri,map_mul,map_add]; ring
   have hQ:(X+1)*(C (D+E)*X+C E)=tri (D+E) (aa*dd+bb*cc) E:=by
     simp only [tri,map_add,← hD,← hE,map_sub]
     ring
   rw [hP,hQ]
   exact mid_eq n (by rw [← hD,← hE]; ring)
 have hrhs:((((X+1)*(C (D+E)*X+C E))^n).coeff n).coeff n =
     ∑ j ∈ Finset.range (n+1),(n.choose j:R)*((n+j).choose j:R)*
       ((j+j).choose j:R)*((b-a)^2)^(n-j)*(a*b)^j:=by
   rw [show (X+1)*(C (D+E)*X+C E)=C E*(X+1)^2+C D*X*(X+1) by simp only [map_add]; ring,
     add_pow,finsetSum_coeff,finsetSum_coeff]
   apply Finset.sum_congr rfl
   intro j hj
   have hjn:=Finset.mem_range_succ_iff.mp hj
   rw [show (C E*(X+1)^2)^j*(C D*X*(X+1))^(n-j)* (n.choose j:Polynomial (R[X])) =
     C ((n.choose j:R[X])*E^j*D^(n-j))*(X+1)^(n+j)*X^(n-j) by
       rw [← C_eq_natCast]
       simp only [mul_pow,← C_pow]
       have he:(X+1:Polynomial (R[X]))^(2*j)*(X+1)^(n-j)=(X+1)^(n+j):=by
         rw [← pow_add]; congr 1; omega
       simp only [← mul_assoc]
       calc
         _=C (n.choose j:R[X])*C (E^j)*C (D^(n-j))*X^(n-j) *
             ((X+1)^(2*j)*(X+1)^(n-j)):=by rw [pow_mul]; ring
         _=_:=by rw [he]; simp only [map_mul]; ring]
   rw [coeff_mul_X_pow',if_pos (Nat.sub_le n j),coeff_C_mul,show n-(n-j)=j by omega,
     coeff_X_add_one_pow]
   simp only [D,E,mul_pow,← C_pow,← C_eq_natCast,← mul_assoc]
   rw [← pow_mul (X-1:R[X]),show 2*j=j+j by omega]
   have he:C (n.choose j:R)*C ((-(a*b))^j)*(X-1)^(j+j) *
       C (((b-a)^2)^(n-j))*X^(n-j)*C ((n+j).choose j:R) =
     C ((n.choose j:R)*((n+j).choose j:R)* (-(a*b))^j*((b-a)^2)^(n-j)) *
       (X+C (-1))^(j+j)*X^(n-j):=by simp only [C_neg,C_1,sub_eq_add_neg,map_mul]; ring
   rw [he,coeff_mul_X_pow',if_pos (Nat.sub_le n j),coeff_C_mul,show n-(n-j)=j by omega,
     coeff_X_add_C_pow,show j+j-j=j by omega]
   have hsign:(-(a*b))^j*(-1)^j=a^j*b^j:=by
     rw [← mul_pow, ← mul_pow a b]
     congr 1
     ring
   calc
     _=((n.choose j:R)*((n+j).choose j:R)*((j+j).choose j:R)*((b-a)^2)^(n-j)) *
         ((-(a*b))^j*(-1)^j):=by ring
     _=_:=by rw [hsign]; ring
 exact hleft.symm.trans ((congrArg (fun q:R[X] => q.coeff n) hr).trans hrhs)
end Quadratic
lemma cast_mid (k:ℕ) {A:Type*} [CommRing A] (b c:ℤ) :
   (T k b c:A)=mid k (1:A) (b:A) (c:A):=by
 change (Int.castRingHom A) (((X^2+C b*X+C c)^k).coeff k)=_
 rw [← coeff_map]
 simp [mid,tri,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul]
end A329105
end
/- FiveModel -/
section
namespace A329107.FiveModel
open A329105
open CartierResidue AddMonoidAlgebra
open scoped BigOperators
private noncomputable def plusX:Laurent ℤ:=LaurentPolynomial.T 1+1
private noncomputable def minusX:Laurent ℤ:=LaurentPolynomial.T (-1)+1
private lemma power_plusX (n:ℕ) (e:ℤ):(plusX^n).coeff e =
   if 0 ≤ e then (n.choose e.toNat:ℤ) else 0:=by
 have h:plusX=Polynomial.toLaurent ((Polynomial.X:Polynomial ℤ)+1):=by
   rw [map_add,Polynomial.toLaurent_X,map_one,plusX]
 rw [h, ← map_pow,LaurentPolynomial.coeff_toLaurent]
 split_ifs with he
 · have hin:=Int.toNat_of_nonneg he
   nth_rw 1 [← hin]
   rw [show (↑e.toNat:ℤ)=Nat.castEmbedding (R:=ℤ) e.toNat by rfl,
     Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective]
   exact Polynomial.coeff_X_add_one_pow ℤ n e.toNat
 · by_contra hn
   rw [← LaurentPolynomial.coeff_toLaurent] at hn
   have hs:=Finsupp.mem_support_iff.mpr hn
   rw [LaurentPolynomial.support_coeff_toLaurent] at hs
   obtain ⟨k,_,hk⟩:=Finset.mem_map.mp hs
   change (k:ℤ)=e at hk
   omega
private lemma mixed_power (k j:ℕ):plusX^k*minusX^j =
   LaurentPolynomial.T (-(j:ℤ))*plusX^(k+j):=by
 have h:minusX=LaurentPolynomial.T (-1)*plusX:=by
   simp only [minusX,plusX,mul_add,mul_one,← LaurentPolynomial.T_add]
   rw [show (-1:ℤ)+1=0 by decide,LaurentPolynomial.T_zero,add_comm]
 rw [h,mul_pow,LaurentPolynomial.T_pow,pow_add]
 simp only [Int.reduceNeg,mul_neg,mul_one]
 ring
noncomputable def fiveL:Laurent (ℤ × ℤ) :=
 tensor plusX (1:Laurent ℤ)*(((-9:ℤ):Laurent (ℤ × ℤ))+tensor minusX (shiftedTri 2 1))
noncomputable def fiveF:Laurent XYZ:=tensor (shiftedTri 8 1) fiveL - 486
noncomputable def fiveH:Laurent XYZ:=643*fiveF+408240
def quickChoose (n k:ℕ):ℕ:=n.descFactorial k / k.factorial
private theorem quickChoose_eq (n k:ℕ):quickChoose n k=n.choose k :=
 (Nat.choose_eq_descFactorial_div_factorial n k).symm
private def calcL (k:ℕ) (x y:ℤ):ℤ :=
 ∑ j ∈ Finset.range (k+1),(quickChoose k j:ℤ)*(-9)^(k-j) *
   (if 0 ≤ x+j then (quickChoose (k+j) (x+j).toNat:ℤ) else 0)*fastTri 2 1 j y
private lemma calcL_eq (k:ℕ) (x y:ℤ):(fiveL^k).coeff (x,y)=calcL k x y:=by
 rw [fiveL,mul_pow,tensor_pow,one_pow,add_comm (((-9:ℤ):Laurent (ℤ × ℤ))),add_pow,
   Finset.mul_sum,coeff_sum,Finsupp.finsetSum_apply,calcL]
 simp only [quickChoose_eq]
 apply Finset.sum_congr rfl
 intro j _
 have h:tensor minusX (shiftedTri 2 1)^j*((-9:ℤ):Laurent (ℤ × ℤ))^(k-j)*(k.choose j:Laurent (ℤ × ℤ)) =
     ((((k.choose j:ℤ)*(-9)^(k-j)):ℤ):Laurent (ℤ × ℤ)) *
       tensor (minusX^j) (shiftedTri 2 1^j):=by
   rw [tensor_pow]
   push_cast
   ring
 rw [h,mul_left_comm,coeff_int_mul,tensor_mul,one_mul,tensor_coeff,mixed_power]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply,one_mul,neg_neg,add_comm (j:ℤ) x,
   power_plusX,shiftedTri_coeff_formula]
 ring
def calcFiveF (k:ℕ) (e:XYZ):ℤ :=
 ∑ i ∈ Finset.range (k+1),(quickChoose k i:ℤ)*(-486)^(k-i)*fastTri 8 1 i e.1*calcL i e.2.1 e.2.2
lemma calcFiveF_eq (n:ℕ) (e:XYZ):(fiveF^n).coeff e=calcFiveF n e:=by
 rw [show fiveF=tensor (shiftedTri 8 1) fiveL+((-486:ℤ):Laurent XYZ) by simp [fiveF,sub_eq_add_neg],
   add_pow,coeff_sum,Finsupp.finsetSum_apply,calcFiveF]
 simp only [quickChoose_eq]
 apply Finset.sum_congr rfl
 intro k _
 have he:tensor (shiftedTri 8 1) fiveL^k*((-486:ℤ):Laurent XYZ)^(n-k)*(n.choose k:Laurent XYZ) =
     ((((n.choose k:ℤ)*(-486)^(n-k)):ℤ):Laurent XYZ) *
       tensor (shiftedTri 8 1^k) (fiveL^k):=by
   rw [tensor_pow]
   push_cast
   ring
 rcases e with ⟨x,y,z⟩
 rw [he,coeff_int_mul,tensor_coeff,calcL_eq,shiftedTri_coeff_formula]
 ring
private lemma T_two_one (k:ℕ):T k 2 1=((k+k).choose k:ℤ):=by
 unfold T
 rw [show (Polynomial.X^2+Polynomial.C (2:ℤ)*Polynomial.X+Polynomial.C 1) =
     (Polynomial.X+1)^2 by simp only [map_one,map_ofNat]; ring,
   ← pow_mul,show 2*k=k+k by omega,Polynomial.coeff_X_add_one_pow]
def clausen (k:ℕ):ℤ :=
 ∑ j ∈ Finset.range (k+1),(k.choose j:ℤ)*((k+j).choose j:ℤ)*((j+j).choose j:ℤ)*(-9)^(k-j)
lemma fiveL_moment (k:ℕ):(fiveL^k).coeff (0,0)=clausen k:=by
 rw [calcL_eq,calcL,clausen]
 simp only [quickChoose_eq]
 apply Finset.sum_congr rfl
 intro j _
 rw [← shiftedTri_coeff_formula,shiftedTri_moment,T_two_one]
 simp only [zero_add,Nat.cast_nonneg,if_true,Int.toNat_natCast]
 ring
theorem fifth_normalization (k:ℕ):(OMA.S_oeis_a329107.T k 5 (-5))^2 / 5^k=(-1)^k*clausen k:=by
 let K:=QuadraticAlgebra ℤ 5 5
 let u:K:=⟨0,1⟩
 let v:K:=⟨5,-1⟩
 have huv:u*v=(-5:K):=by decide
 have hs:u+v=(5:K):=by decide
 have hd:(v-u)^2=(45:K):=by decide
 have h:=A329105.square_mid k u v
 rw [huv,hs,hd] at h
 have ht:(A329105.T k 5 (-5):K)=A329105.mid k 1 (5:K) (-5):=by
   simpa only [Int.cast_ofNat,Int.cast_neg] using A329105.cast_mid k (A:=K) 5 (-5)
 rw [←ht] at h
 let ρ:=Int.castRingHom K
 have h9:ρ (-9)=(-9:K):=by decide
 have h5:ρ 5=(5:K):=by decide
 have h1:ρ (-1)=(-1:K):=by decide
 have castN (m:ℕ):ρ (m:ℤ)=(m:K):=map_natCast ρ m
 have he:(A329105.T k 5 (-5):K)^2=(5:K)^k*(-1)^k*(clausen k:K):=by
   rw [h,clausen,Int.cast_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro j hj
   have hjk:=Finset.mem_range_succ_iff.mp hj
   have e:(45:K)^(k-j)*(-5)^j=5^k*(-1)^k*(-9)^(k-j):=by
     rw [show (45:K)=5*((-1)*(-9)) by decide,show (-5:K)=5*(-1) by decide]
     simp only [mul_pow]
     calc
       _=(5:K)^(k-j)*5^j*((-1)^(k-j)*(-1)^j)*(-9)^(k-j):=by ring
       _=_:=by rw [←pow_add (5:K),←pow_add (-1:K),Nat.sub_add_cancel hjk]
   change _=_*ρ (((k.choose j:ℤ)*((k+j).choose j:ℤ)*((j+j).choose j:ℤ))*(-9)^(k-j))
   rw [map_mul ρ,map_mul ρ,map_mul ρ,map_pow ρ,castN,castN,castN,h9]
   linear_combination ((k.choose j:K)*((k+j).choose j:K)*((j+j).choose j:K))*e
 have he':(A329105.T k 5 (-5))^2=(5:ℤ)^k*((-1)^k*clausen k):=by
   have H:((A329105.T k 5 (-5)^2:ℤ):K)=(((5:ℤ)^k*((-1)^k*clausen k):ℤ):K):=by
     change ρ (A329105.T k 5 (-5)^2)=ρ ((5:ℤ)^k*((-1)^k*clausen k))
     rw [map_pow ρ,map_mul ρ,map_mul ρ,map_pow ρ,map_pow ρ,h5,h1,←mul_assoc]
     exact he
   exact_mod_cast congrArg (fun q:K => q.re) H
 change A329105.T k 5 (-5)^2 / 5^k=_
 rw [he',Int.mul_ediv_cancel_left _ (by positivity)]
private lemma fiveL_box (x y:ℤ) (h:fiveL.coeff (x,y) ≠ 0) :
   x.natAbs ≤ 1 ∧ y.natAbs ≤ 1:=by
 have hxy:(fiveL^1).coeff (x,y)=calcL 1 x y:=calcL_eq 1 x y
 rw [pow_one] at hxy
 rw [hxy,calcL,Finset.sum_range_succ,Finset.sum_range_one] at h
 simp only [quickChoose_eq] at h
 rw [← shiftedTri_coeff_formula, ← shiftedTri_coeff_formula,pow_zero,pow_one] at h
 norm_num only [Nat.choose_zero_right,Nat.choose_self,Nat.sub_zero,Nat.sub_self,
   Nat.add_zero,Nat.cast_zero,add_zero,Nat.cast_one,one_mul,pow_one,pow_zero] at h
 constructor
 · by_contra! hx
   have h₀:(if 0≤ x then (Nat.choose 1 x.toNat:ℤ) else 0)=0:=by
     split_ifs with hp
     · rw [Nat.choose_eq_zero_of_lt (by omega)]
       rfl
     · rfl
   have h₁:(if 0≤ x+1 then (Nat.choose 2 (x+1).toNat:ℤ) else 0)=0:=by
     split_ifs with hp
     · rw [Nat.choose_eq_zero_of_lt (by omega)]
       rfl
     · rfl
   exact h (by simp [h₀,h₁])
 · by_contra! hy
   have h₀:(1:Laurent ℤ).coeff y=0:=by
     have hy0:y≠0:=by intro hh; subst y; simp at hy
     simpa using const_coeff_off_zero 1 y hy0
   have h₁:(shiftedTri 2 1).coeff y=0:=by
     by_contra hn
     exact (not_le_of_gt hy) (shiftedTri_bound 2 1 _ hn)
   exact h (by simp [h₀,h₁])
lemma fiveF_box:InBox fiveF 1:=by
 intro e h
 by_cases h0:e=0
 · simp [h0]
 · have hh:(tensor (shiftedTri 8 1) fiveL).coeff e ≠ 0:=by
     simpa only [fiveF,coeff_sub,Finsupp.sub_apply,
       show (486:Laurent XYZ).coeff e=0 from const_coeff_off_zero 486 e h0,sub_zero] using h
   rcases e with ⟨z,x,y⟩
   rw [tensor_coeff] at hh
   exact ⟨shiftedTri_bound 8 1 _ (left_ne_zero_of_mul hh),
     fiveL_box _ _ (right_ne_zero_of_mul hh)⟩
noncomputable def fiveF_vertex:MonicVertex vertexWeight fiveF :=
 cubeVertex fiveF fiveF_box (by
   rw [← pow_one fiveF,calcFiveF_eq]
   decide +kernel)
end A329107.FiveModel
end
/- FiveCertificate -/
section
namespace A329107.FiveModel
open A329105
open CartierResidue AddMonoidAlgebra
open scoped BigOperators
private abbrev GridIdx:=Fin 3 × Fin 3 × Fin 3
private def gridAt (i:GridIdx):XYZ:=grid i.1 i.2.1 i.2.2
private def vals:List ℤ :=
 [2,4,2,3,0,3,1,3,1,1,2,1,4,1,4,3,4,3,2,4,2,3,0,3,1,3,1]
private def gval (i:GridIdx):ℤ:=vals[9*i.1.val+3*i.2.1.val+i.2.2.val]?.getD 0
private noncomputable def G:Laurent XYZ:=∑ i:GridIdx,single (gridAt i) (gval i)
private def calcG (n:ℕ) (e:XYZ):ℤ :=
 ∑ i:GridIdx,gval i*calcFiveF n (e-gridAt i)
private lemma calcG_eq (n:ℕ) (e:XYZ):(fiveF^n*G).coeff e=calcG n e:=by
 rw [G,Finset.mul_sum,coeff_sum,Finsupp.finsetSum_apply,calcG]
 apply Finset.sum_congr rfl
 intro i _
 rw [coeff_mul_single_apply, ← calcFiveF_eq]
 simp [sub_eq_add_neg,mul_comm]
private lemma G_box:InBox G 1:=by
 classical
 intro e he
 by_contra hb
 apply he
 rw [G,coeff_sum,Finsupp.finsetSum_apply]
 apply Finset.sum_eq_zero
 intro i _
 have he:gridAt i ≠ e:=by
   intro h
   subst e
   apply hb
   obtain ⟨a,b,c⟩:=i
   fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
 simp only [coeff_single,Finsupp.single_apply,he,if_false]
private lemma calcF_next (n:ℕ) (e:XYZ):(fiveF^n*fiveF).coeff e=calcFiveF (n+1) e:=by
 rw [← pow_succ,calcFiveF_eq]
private lemma F_coeff (e:XYZ):fiveF.coeff e=calcFiveF 1 e:=by
 simpa only [pow_one] using calcFiveF_eq 1 e
private lemma G_coeff (e:XYZ):G.coeff e=calcG 0 e:=by
 simpa only [pow_zero,one_mul] using calcG_eq 0 e
set_option maxHeartbeats 0 in
private theorem testF:calcFiveF 4 0 % 25=15 ∧ ∀ i:GridIdx,
   (25:ℤ) ∣ 2*calcFiveF 4 0*calcFiveF 1 (gridAt i) -
     calcFiveF 9 (5 • gridAt i) - 5*calcG 0 (gridAt i):=by
 decide +kernel
set_option maxHeartbeats 0 in
private theorem testG:calcG 3 0 % 25=15 ∧ ∀ i:GridIdx,
   (25:ℤ) ∣ 2*calcG 3 0*calcFiveF 1 (gridAt i) - calcG 8 (5 • gridAt i) -
     5*(calcFiveF 1 (gridAt i)+4*calcG 0 (gridAt i)):=by
 decide +kernel
private lemma fivePrime:Nat.Prime 5:=by decide
private lemma certOfGrid (H J:Laurent XYZ) (hH:InBox H 1) (hJ:InBox J 1) (b:ℤ)
   (hb:(fiveF^3*H).coeff 0=5*b)
   (h:∀ i:GridIdx,(25:ℤ) ∣ 2*(fiveF^3*H).coeff 0*fiveF.coeff (gridAt i) -
     (fiveF^8*H).coeff (5 • gridAt i) - 5*J.coeff (gridAt i)) :
   ∃ Q:Laurent XYZ,InBox Q 1 ∧
     stride 5 fivePrime.ne_zero (correction 5 fiveF*(fiveF^3*H)) =
       (J-(b:Laurent XYZ)*fiveF)+((5:ℤ):Laurent XYZ)*Q:=by
 apply correction_of_mod_square 5 fivePrime fiveF_box H J hH hJ b hb
 intro e
 change (25:ℤ) ∣ ((((2:ℤ):Laurent XYZ)*((((fiveF^3*H).coeff 0:ℤ):Laurent XYZ)*fiveF) -
   stride 5 fivePrime.ne_zero (fiveF^8*H) - ((5:ℤ):Laurent XYZ)*J).coeff e)
 simp only [coeff_sub,Finsupp.sub_apply,coeff_int_mul]
 rw [← mul_assoc (2:ℤ)]
 by_cases he:e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1
 · obtain ⟨a,b,c,rfl⟩:=grid_covers e he
   rw [stride_coeff,select]
   exact h (a,b,c)
 · have hh:InBox (stride 5 fivePrime.ne_zero (fiveF^8*H)) 1 :=
     InBox.stride (by decide:0 < 5) (by decide:0 < 2) (((fiveF_box.pow 8).mul hH).mono (by decide))
   have hz {R:Laurent XYZ} (hR:InBox R 1):R.coeff e=0:=by
     by_contra hn
     exact he (hR e hn)
   simp [hz fiveF_box,hz hh,hz hJ]
private lemma divisibleF:(5:ℤ) ∣ (fiveF^3*fiveF).coeff 0:=by
 rw [calcF_next]
 decide +kernel
private lemma divisibleG:(5:ℤ) ∣ (fiveF^3*G).coeff 0:=by
 rw [calcG_eq]
 decide +kernel
private abbrev FiveState (H:Laurent XYZ):Prop:=∃ a b:ℤ, ∃ R:Laurent XYZ,InBox R 1 ∧
 H=(a:Laurent XYZ)*fiveF+(b:Laurent XYZ)*G+((5:ℤ):Laurent XYZ)*R
private lemma divideF:∃ J Q:Laurent XYZ,FiveState J ∧ InBox Q 1 ∧
   stride 5 fivePrime.ne_zero (correction 5 fiveF*(fiveF^3*fiveF)) =
     J+((5:ℤ):Laurent XYZ)*Q:=by
 obtain ⟨b,hb⟩:=divisibleF
 obtain ⟨Q,hQ,h⟩:=certOfGrid fiveF G fiveF_box G_box b hb (by
   intro i
   rw [calcF_next,calcF_next,F_coeff,G_coeff]
   exact testF.2 i)
 refine ⟨G-(b:Laurent XYZ)*fiveF,Q,⟨-b,1,0,boxedZero,?_⟩,hQ,h⟩
 push_cast
 ring
private lemma divideG:∃ J Q:Laurent XYZ,FiveState J ∧ InBox Q 1 ∧
   stride 5 fivePrime.ne_zero (correction 5 fiveF*(fiveF^3*G)) =
     J+((5:ℤ):Laurent XYZ)*Q:=by
 obtain ⟨b,hb⟩:=divisibleG
 let J:=(fiveF+((4:ℤ):Laurent XYZ)*G)
 obtain ⟨Q,hQ,h⟩:=certOfGrid G J G_box (boxedAdd fiveF_box (G_box.const_mul 4)) b hb (by
   intro i
   rw [calcG_eq,calcG_eq]
   simp only [J,coeff_add,Finsupp.add_apply,coeff_int_mul,F_coeff,G_coeff]
   exact testG.2 i)
 refine ⟨J-(b:Laurent XYZ)*fiveF,Q,⟨1-b,4,0,boxedZero,?_⟩,hQ,h⟩
 dsimp only [J]
 push_cast
 ring
private lemma seed:FiveState fiveF:=⟨1,0,0,boxedZero,by simp⟩
private lemma five_target_state:FiveState fiveH:=⟨643,0,(81648:ℤ),boxedScalar _,by
 unfold fiveH
 norm_num⟩
private lemma S_box {H:Laurent XYZ}:FiveState H → InBox H 1:=by
 rintro ⟨a,b,R,hR,rfl⟩
 exact boxedAdd (boxedAdd (fiveF_box.const_mul a) (G_box.const_mul b)) (hR.const_mul 5)
private lemma S_add {H J:Laurent XYZ}:FiveState H → FiveState J → FiveState (H+J):=by
 rintro ⟨a,b,P,hP,rfl⟩ ⟨c,d,Q,hQ,rfl⟩
 refine ⟨a+c,b+d,P+Q,boxedAdd hP hQ,?_⟩
 push_cast
 ring
private lemma S_scale {H:Laurent XYZ} (a:ℤ):FiveState H → FiveState ((a:Laurent XYZ)*H):=by
 rintro ⟨b,c,R,hR,rfl⟩
 refine ⟨a*b,a*c,(a:Laurent XYZ)*R,hR.const_mul a,?_⟩
 push_cast
 ring
private lemma S_div {H:Laurent XYZ} (hH:FiveState H):(5:ℤ) ∣ (fiveF^3*H).coeff 0:=by
 obtain ⟨a,b,R,_,rfl⟩:=hH
 have he:fiveF^3*((a:Laurent XYZ)*fiveF+(b:Laurent XYZ)*G+((5:ℤ):Laurent XYZ)*R)=
   (a:Laurent XYZ)*(fiveF^3*fiveF)+(b:Laurent XYZ)*(fiveF^3*G)+((5:ℤ):Laurent XYZ)*(fiveF^3*R):=by ring
 rw [he,coeff_add,Finsupp.add_apply,coeff_add,Finsupp.add_apply,coeff_int_mul,coeff_int_mul,coeff_int_mul]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right divisibleF _) (dvd_mul_of_dvd_right divisibleG _)) (dvd_mul_right _ _)
private lemma S_step {H:Laurent XYZ} (hH:FiveState H):∃ J Q:Laurent XYZ,FiveState J ∧ InBox Q 1 ∧
   stride 5 fivePrime.ne_zero (correction 5 fiveF*(fiveF^3*H))=J+((5:ℤ):Laurent XYZ)*Q:=by
 obtain ⟨a,b,R,hR,rfl⟩:=hH
 obtain ⟨J,P,hJ,hP,hF⟩:=divideF
 obtain ⟨K,Q,hK,hQ,hG⟩:=divideG
 let A:=stride 5 fivePrime.ne_zero (correction 5 fiveF*(fiveF^3*R))
 have hA:InBox A 1:=by
   have hh:=lift_numerator_box (F:=fiveF) (k:=2) (l:=1) (j:=1) fivePrime
     (by decide) (by decide) (by decide) fiveF_box hR
   simpa only [A,pow_one,mul_one] using hh
 refine ⟨(a:Laurent XYZ)*J+(b:Laurent XYZ)*K,
   (a:Laurent XYZ)*P+(b:Laurent XYZ)*Q+A,S_add (S_scale a hJ) (S_scale b hK),
   boxedAdd (boxedAdd (hP.const_mul a) (hQ.const_mul b)) hA,?_⟩
 have he:correction 5 fiveF*(fiveF^3*((a:Laurent XYZ)*fiveF+(b:Laurent XYZ)*G+((5:ℤ):Laurent XYZ)*R)) =
     (a:Laurent XYZ)*(correction 5 fiveF*(fiveF^3*fiveF)) +
     (b:Laurent XYZ)*(correction 5 fiveF*(fiveF^3*G)) +
     ((5:ℤ):Laurent XYZ)*(correction 5 fiveF*(fiveF^3*R)):=by ring
 rw [he,stride_add,stride_add,stride_const_mul,stride_const_mul,stride_const_mul,hF,hG]
 change (a:Laurent XYZ)*(J+((5:ℤ):Laurent XYZ)*P)+(b:Laurent XYZ)*(K+((5:ℤ):Laurent XYZ)*Q)+((5:ℤ):Laurent XYZ)*A=_
 ring
theorem fiveF_cartier (r:ℕ):∃ W:XYZ → ℤ,CartierCondition 5 r W ∧
   ∀ e,(5:ℤ)^r ∣ act (fiveF^2) W e - fiveH.coeff e:=by
 refine ⟨pole fiveF_vertex 2 fiveH,(cartierCondition_iff_select ..).2 ?_,?_⟩
 · intro s _ e
   exact (iterates_of_pole_two_certificate fiveF_vertex 5 fivePrime (by decide)
     fiveF_box FiveState seed (fun _ => S_box) (fun _ => S_div) (fun _ => S_step) s).1 fiveH five_target_state e
 · intro e
   rw [act_pole,sub_self]
   exact dvd_zero _
theorem five_moment (r k:ℕ) (hk:5^r ∣ k+2):(5:ℤ)^r ∣ (fiveF^k*fiveH).coeff 0:=by
 obtain ⟨W,hw,hW⟩:=fiveF_cartier r
 exact dvd_const_of_cartier 5 r k (by decide) hk fiveF fiveH W hw hW
private noncomputable def D5 (k:ℕ):ℤ:=(fiveF^k).coeff 0
private noncomputable def C5 (k:ℕ):ℤ :=
 OMA.S_oeis_a329107.T k 8 1*clausen k
private lemma bt_D5 (k:ℕ):bt 486 D5 k=C5 k:=by
 have h:tensor (shiftedTri 8 1) fiveL=fiveF+486:=by simp [fiveF]
 have he:(((fiveF+486)^k):Laurent XYZ).coeff 0=C5 k:=by
   rw [←h,tensor_pow]
   change (tensor (shiftedTri 8 1^k) (fiveL^k)).coeff (0,(0,0))=_
   rw [tensor_coeff,shiftedTri_moment,fiveL_moment]
   rfl
 rw [←he,add_pow,coeff_sum,Finsupp.finsetSum_apply,bt]
 apply Finset.sum_congr rfl
 intro j _
 have hj:fiveF^j*(486:Laurent XYZ)^(k-j)*(k.choose j:Laurent XYZ) =
     ((((k.choose j:ℤ)*486^(k-j)):ℤ):Laurent XYZ)*fiveF^j:=by push_cast; ring
 rw [hj,coeff_int_mul,D5]
private lemma five_as_geo (n:ℕ):normSum n=geoBT 486 (adjacent 486 840 197 D5) n:=by
 rw [←weighted_as_geo 486 C5 D5 bt_D5]
 unfold normSum
 apply Finset.sum_congr rfl
 intro k _
 have h:(((-1:ℤ)^k)^2)=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
 rw [fifth_normalization]
 unfold C5
 linear_combination ((840*k+197)*486^(n-1-k)*OMA.S_oeis_a329107.T k 8 1*clausen k)*h
private lemma shifted_five (k:ℕ) :
   adjacent 486 840 197 D5 (k+1)+(fiveF^k*fiveH).coeff 0 =
     ((k:ℤ)+2)*(840*D5 (k+1)+840*486*D5 k):=by
 have h:fiveF^k*fiveH=((643:ℤ):Laurent XYZ)*fiveF^(k+1)+((408240:ℤ):Laurent XYZ)*fiveF^k:=by
   unfold fiveH
   push_cast
   rw [pow_succ]
   ring
 rw [h,coeff_add,Finsupp.add_apply,coeff_int_mul,coeff_int_mul]
 simp only [adjacent,Nat.add_sub_cancel,Nat.cast_succ,D5]
 ring
theorem five_primary (r n:ℕ) (hn:5^r∣n):(5:ℤ)^r ∣ normSum n:=by
 rw [five_as_geo]
 exact geo_dvd 486 D5 (fun k => (fiveF^k*fiveH).coeff 0) 5 r n (by decide) hn shifted_five five_moment
end A329107.FiveModel
end
/- Primary -/
section
namespace A329107
open OMA.S_oeis_a329107 (T)
private lemma central8 (k:ℕ):T k 8 1 =
   ∑ j ∈ Finset.range (k+1),(k.choose j:ℤ)*6^j*((2*(k-j)).choose (k-j):ℤ):=by
 simpa only [T,Polynomial.C_1,show (8:ℤ)-2=6 by norm_num] using A328786.Trinomial.central (8:ℤ) k
private lemma geometric_dvd {p r n k:ℕ} [Fact p.Prime]
   (hp:(p:ℤ)∣6) (hb:(p:ℤ)∣486) (hn:p^r∣n) (hk:k < n) :
   (p:ℤ)^r ∣ 486^(n-1-k)*T k 8 1:=by
 rw [central8,Finset.mul_sum]
 apply Finset.dvd_sum
 intro j hj
 have hjk:j≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
 have h:=A329105.central_carries (p:=p) hn (j:=k-j) (by omega)
 have h':(p:ℤ)^(r-(n-(k-j)-1)) ∣ (((2*(k-j)).choose (k-j):ℕ):ℤ):=by
   rw [two_mul]; exact_mod_cast h
 have hd:=mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hb (n-1-k)) (pow_dvd_pow_of_dvd hp j)) h'
 rw [←pow_add,←pow_add] at hd
 have hr:r≤ n-1-k+j+(r-(n-(k-j)-1)):=by omega
 apply (pow_dvd_pow (p:ℤ) hr).trans
 convert dvd_mul_of_dvd_right hd (k.choose j:ℤ) using 1 <;> ring
private lemma primary_dvd {p r n:ℕ} [Fact p.Prime]
   (hp:(p:ℤ)∣6) (hb:(p:ℤ)∣486) (hn:p^r∣n):(p:ℤ)^r∣normSum n:=by
 unfold normSum
 apply Finset.dvd_sum
 intro k hk
 convert dvd_mul_of_dvd_right (geometric_dvd hp hb hn (Finset.mem_range.mp hk))
   (((840:ℤ)*k+197)*(-1)^k*(T k 5 (-5)^2/5^k)) using 1 <;> ring
theorem primary (p r n:ℕ) (hn:p^r∣n) (hp:p=2 ∨ p=3):(p:ℤ)^r ∣ normSum n:=by
 rcases hp with rfl|rfl
 · let:Fact (Nat.Prime 2):=⟨by decide⟩
   exact primary_dvd (by decide) (by decide) hn
 · let:Fact (Nat.Prime 3):=⟨by decide⟩
   exact primary_dvd (by decide) (by decide) hn
end A329107
end
/- H1Reduction -/
section
namespace A329107
open A329105.CartierResidue AddMonoidAlgebra
def Good (p:ℕ):Prop:=p.Prime ∧ p ∉ ([2,3,5,7,37]:List ℕ)
def GoodMoments:Prop :=
 ∀ p r k:ℕ,Good p → p^r ∣ k+2 → (p:ℤ)^r ∣ (F^k*V).coeff 0
theorem h1_of_good_moments (h:GoodMoments):OMA.R_oeis_a329107_R1.H1:=by
 intro n _
 change (n:ℤ) ∣ normSum n
 rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.dvd_iff_prime_pow_dvd_dvd]
 intro p r hp hd
 suffices hh:(p:ℤ)^r ∣ normSum n by
   simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hh
 by_cases hg:Good p
 · have h5:p≠5:=fun e => hg.2 (e.symm ▸ (by decide:5 ∈ ([2,3,5,7,37]:List ℕ)))
   apply normalized_of_raw p r n hp h5
   exact numerator_dvd p r n hp hd (fun s j hj => h p s j hg hj)
 · have H:p ∈ ([2,3,5,7,37]:List ℕ):=Classical.not_not.mp (fun hM => hg ⟨hp,hM⟩)
   simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
   by_cases h5:p=5
   · subst p
     exact FiveModel.five_primary r n hd
   by_cases hb:p=2 ∨ p=3
   · exact primary p r n hd hb
   · exact exceptional p r n hd (by tauto)
end A329107
end
/- Sun107GoodReduction -/
section
namespace A329107.GoodReduction
open A329105
open LaurentGraph LaurentSymmetry RowCertificate Diagonal Rows FiniteMomentEvaluation LaurentBridge
open Polynomial MomentPolynomials ToricGraphMoment CartierResidue AddMonoidAlgebra
noncomputable section
private def q (R:Type*) [CommRing R] (n:ℕ):R[X]:=X^2-C (n:R)
private lemma q_deg (R:Type*) [CommRing R] [Nontrivial R] (n:ℕ):(q R n).degree=2:=by
 unfold q
 have h:(C (n:R)).degree < (X^2:R[X]).degree:=degree_C_le.trans_lt (by rw [degree_X_pow]; decide)
 rw [degree_sub_eq_left_of_degree_lt h,degree_X_pow]
 rfl
private lemma q_monic (R:Type*) [CommRing R] [Nontrivial R] (n:ℕ):(q R n).Monic:=by
 unfold q
 have h:(C (n:R)).degree < (X^2:R[X]).degree:=degree_C_le.trans_lt (by rw [degree_X_pow]; decide)
 exact (monic_X_pow 2).sub_of_left h
private lemma q_injective (R:Type*) [CommRing R] [Nontrivial R] (n:ℕ) :
   Function.Injective (AdjoinRoot.of (q R n)):=by
 intro a b h
 have h':=congrArg (AdjoinRoot.modByMonicHom (q_monic R n)) h
 change AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk (q R n) (C a))=
   AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk (q R n) (C b)) at h'
 have he (c:R):C c %ₘ q R n=C c :=
   (modByMonic_eq_self_iff (q_monic R n)).mpr (degree_C_le.trans_lt (by rw [q_deg]; decide))
 rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,he,he] at h'
 exact C_injective h'
private lemma q_root (R:Type*) [CommRing R] (n:ℕ) :
   (AdjoinRoot.root (q R n))^2=(n:AdjoinRoot (q R n)):=by
 have h:=AdjoinRoot.eval₂_root (q R n)
 change (X^2-C (n:R)).eval₂ (AdjoinRoot.of (q R n)) (AdjoinRoot.root (q R n))=0 at h
 rwa [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_natCast,sub_eq_zero] at h
private theorem extension (A:Type) [CommRing A] [Nontrivial A] :
   ∃ (B:Type) (_:CommRing B) (i:A →+* B),Function.Injective i ∧ ∃ x y:B,x^2=3 ∧ y^2=5:=by
 let E:=AdjoinRoot (q A 3)
 have i₁:=q_injective A 3
 letI:Nontrivial E:=Function.Injective.nontrivial (f:=AdjoinRoot.of (q A 3)) i₁
 let B:=AdjoinRoot (q E 5)
 let i₂:=AdjoinRoot.of (q E 5)
 refine ⟨B,inferInstance,i₂.comp (AdjoinRoot.of (q A 3)),(q_injective E 5).comp i₁,
   i₂ (AdjoinRoot.root (q A 3)),AdjoinRoot.root (q E 5),?_,q_root E 5⟩
 simpa only [map_pow,map_natCast,Nat.cast_ofNat,map_ofNat] using congrArg i₂ (q_root A 3)
structure VerifiedRows:Prop where
 ordinary_valid:valid ordinary=true
 cube000_valid:valid cube000=true
 cube010_valid:valid cube010=true
 cube011_valid:valid cube011=true
 cube100_valid:valid cube100=true
 cube110_valid:valid cube110=true
 cube111_valid:valid cube111=true
def IsOrdinary (p:ℕ):Prop:=((FL:Torus (ZMod p))^(p-1)).coeff 0≠0
def AtDiagonal {R:Type} [CommRing R] (t:R) (k:ℕ):Prop :=
   7*(derivativeNumerator (k+2)).eval₂ (Int.castRingHom R) t-
       36*(scale*numerator (k+2)).eval₂ (Int.castRingHom R) t=0
def DiagonalTransport:Prop :=
 (∀ p r k:ℕ,Good p → 0 < r → p^r∣k+2 → IsOrdinary p →
   ∀ t:ZMod (p^r),9*t+1=0 → AtDiagonal t k) ∧
 (∀ p:ℕ,Good p → ¬ IsOrdinary p →
   ∀ t:ZMod p,9*t+1=0 → AtDiagonal t (p-2))
theorem unit_prime {p r m:ℕ} (h:Good p) (hr:0 < r) (hp:m.Prime)
   (hm:m ∈ ([2,3,5,7,37]:List ℕ)):IsUnit (m:ZMod (p^r)) :=
 (ZMod.isUnit_natCast_iff_not_dvd_pow h.1 hr).mpr (fun hd =>
   h.2 (((Nat.prime_dvd_prime_iff_eq h.1 hp).mp hd).symm ▸ hm))
theorem arithmetic_units (p r:ℕ) (h:Good p) (hr:0 < r) :
   IsUnit (4:ZMod (p^r)) ∧ IsUnit (5:ZMod (p^r)) ∧ IsUnit (9:ZMod (p^r)) ∧
   IsUnit (7:ZMod (p^r)) ∧ IsUnit (2430:ZMod (p^r)) ∧ IsUnit (17635968000:ZMod (p^r)):=by
 have h2:=unit_prime h hr (m:=2) (by decide) (by decide)
 have h3:=unit_prime h hr (m:=3) (by decide) (by decide)
 have h5:=unit_prime h hr (m:=5) (by decide) (by decide)
 have h7:=unit_prime h hr (m:=7) (by decide) (by decide)
 refine ⟨?_,h5,?_,h7,?_,?_⟩
 · convert h2.pow 2 using 1 <;> ring
 · convert h3.pow 2 using 1 <;> ring
 · convert (h2.mul (h3.pow 5)).mul h5 using 1 <;> ring
 · convert (((h2.pow 10).mul (h3.pow 9)).mul (h5.pow 3)).mul h7 using 1 <;> ring
private lemma hchar {m k:ℕ} (h:m∣k+2):(k+2:ZMod m)=0:=by
 obtain ⟨z,hz⟩:=h
 simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,ZMod.natCast_self,zero_mul] using
   congrArg (fun n:ℕ => (n:ZMod m)) hz
private lemma exists_chart {R:Type} [CommRing R] (h:IsUnit (9:R)):∃ t:R,9*t+1=0:=by
 let u:=h.unit
 have he:(u:R)=9:=h.unit_spec
 refine ⟨-↑u⁻¹,?_⟩
 rw [mul_neg,←he,←Units.val_mul,mul_inv_cancel,Units.val_one,neg_add_cancel]
private lemma diagonal_zero {R:Type} [CommRing R] (t:R) (ht:9*t+1=0) (k:ℕ)
   (hz:(k+2:R)=0) (h7:IsUnit (7:R)) (h2430:IsUnit (2430:R)) (hc:AtDiagonal t k) :
   moment k (WP:Torus R)=0:=by
 have htU:IsUnit t:=isUnit_of_mul_isUnit_right (show IsUnit (9*t) by
   rw [show (9:R)*t=-1 by linear_combination ht]; exact isUnit_one.neg)
 have hh:IsUnit ((-7:R)*scale.eval₂ (Int.castRingHom R) t*t^2*(-t^4)^k):=by
   rw [scale_at_neg t ht]
   exact ((h7.neg.mul (h2430.mul (htU.pow 4))).mul (htU.pow 2)).mul ((htU.pow 4).neg.pow k)
 have he:=weighted_at_neg t ht k hz
 unfold AtDiagonal at hc
 rw [hc,mul_zero] at he
 exact hh.mul_left_cancel (he.symm.trans (mul_zero _).symm)
private lemma map_FL {A B:Type} [CommRing A] [CommRing B] (i:A →+* B) :
   mapRingHom _ i (FL:Torus A)=(FL:Torus B):=by
 simp only [FL,XPoly,BPoly,if_true,Bool.false_eq_true,if_false,map_sub,map_neg,map_mul,map_add,map_ofNat,
   mapRingHom_single,map_one]
private lemma map_ct {A B:Type} [CommRing A] [CommRing B] (i:A →+* B) (k:ℕ) (a:Torus A) :
   i (moment k a)=moment k (mapRingHom _ i a):=by
 change i (((FL^k*a):Torus A).coeff 0)=((FL^k*mapRingHom _ i a):Torus B).coeff 0
 rw [←coeff_mapRingHom,map_mul,map_pow,map_FL]
private lemma row_unit {R:Type} [CommRing R] (h:IsUnit (17635968000:R)) (r:Row)
   (hr:r.multiplier ∣ (17635968000:ℤ)):IsUnit (r.multiplier:R):=by
 have H:(r.multiplier:R) ∣ (17635968000:R):=by
   simpa only [Int.coe_castRingHom,Int.cast_ofNat] using map_dvd (Int.castRingHom R) hr
 exact isUnit_of_dvd_unit H h
private lemma ordinary_zero (rows:VerifiedRows) {A:Type} [CommRing A] [Nontrivial A] (k:ℕ) (hz:(k+2:A)=0)
   (h4:IsUnit (4:A)) (h5:IsUnit (5:A)) (hC:IsUnit (17635968000:A))
   (hW:moment k (WP:Torus A)=0):((coeffMap A (A329107.F^k*A329107.V)).coeff 0)=0:=by
 obtain ⟨R,_,i,hi,x,y,hx,hy⟩:=extension A
 let u:=h5.neg.unit
 let v:=Units.map i.toMonoidHom u
 have hv:(v:R)=(-5):=by
   change i (u:A)=(-5)
   rw [h5.neg.unit_spec,map_neg,map_ofNat]
 have h4':IsUnit (4:R):=by simpa only [map_ofNat] using h4.map i
 have hC':IsUnit (17635968000:R):=by simpa only [map_ofNat] using hC.map i
 have hz':(k+2:R)=0:=by simpa only [map_add,map_natCast,map_ofNat,map_zero] using congrArg i hz
 have hW':moment k (WP:Torus R)=0:=by
   rw [←map_WP i,←map_ct,hW,map_zero]
 have ht:=row_moment v hv x y hx hy k hz' h4' ordinary rows.ordinary_valid
   (row_unit hC' ordinary (by decide)) (by simp [ordinary]) ((W_value x y hx hy).symm ▸ hW')
 change moment k (value x y UForm)=0 at ht
 rw [←V_map x y hx hy] at ht
 apply hi
 rw [←AddMonoidAlgebra.coeff_mapRingHom i (coeffMap A (A329107.F^k*A329107.V)) 0,i.map_zero]
 have he:(mapRingHom ToricGraphMoment.XYZ i).comp (coeffMap A)=coeffMap R:=by
   change (AddMonoidAlgebra.mapRingHom _ i).comp (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom A))=_
   rw [←AddMonoidAlgebra.mapRingHom_comp]
   change AddMonoidAlgebra.mapRingHom _ (i.comp (Int.castRingHom A))=
     AddMonoidAlgebra.mapRingHom _ (Int.castRingHom R)
   congr 1
   exact Subsingleton.elim _ _
 rw [←RingHom.comp_apply,he,map_mul,map_pow,F_map]
 exact ht
private lemma hasse_zero (rows:VerifiedRows) {A:Type} [CommRing A] [Nontrivial A] (k:ℕ) (hz:(k+2:A)=0)
   (h4:IsUnit (4:A)) (h5:IsUnit (5:A)) (hC:IsUnit (17635968000:A))
   (hF:moment k (FL:Torus A)=0) (hW:moment k (WP:Torus A)=0) (e:ToricGraphMoment.XYZ)
   (he:e.1.natAbs≤ 1 ∧ e.2.1.natAbs≤ 1 ∧ e.2.2.natAbs≤ 1) :
   ((FL:Torus A)^k*single e 1).coeff 0=0:=by
 obtain ⟨R,_,i,hi,x,y,hx,hy⟩:=extension A
 let u:=h5.neg.unit
 let v:=Units.map i.toMonoidHom u
 have hv:(v:R)=(-5):=by
   change i (u:A)=(-5)
   rw [h5.neg.unit_spec,map_neg,map_ofNat]
 have h4':IsUnit (4:R):=by simpa only [map_ofNat] using h4.map i
 have hC':IsUnit (17635968000:R):=by simpa only [map_ofNat] using hC.map i
 have hz':(k+2:R)=0:=by simpa only [map_add,map_natCast,map_ofNat,map_zero] using congrArg i hz
 have hF':moment k (FL:Torus R)=0:=by rw [←map_FL i,←map_ct,hF,map_zero]
 have hW':moment k (value x y WForm)=0:=by rw [W_value x y hx hy,←map_WP i,←map_ct,hW,map_zero]
 have hrow (row:Row) (hr:valid row=true) (ht:row.multiplier ∣ (17635968000:ℤ)) :
     moment k (value x y row.target)=0 :=
   row_moment v hv x y hx hy k hz' h4' row hr (row_unit hC' row ht) (by rw [hF',mul_zero]) hW'
 have hcube (a b c:ℤ) (ha:0≤ a) (ha':a≤ 1) (hc:0≤ c) (hb:c≤ b) (hb':b≤ 1) :
     ((FL:Torus R)^k*single (a,b,c) 1).coeff 0=0:=by
   have hb0:0≤ b:=by omega
   have hc1:c≤ 1:=by omega
   change moment k (single (a,b,c) (1:R))=0
   interval_cases a <;> interval_cases b <;> interval_cases c
   all_goals try omega
   all_goals first
   | simpa only [cube000,value_mono,Int.cast_one] using hrow cube000 rows.cube000_valid (by decide)
   | simpa only [cube010,value_mono,Int.cast_one] using hrow cube010 rows.cube010_valid (by decide)
   | simpa only [cube011,value_mono,Int.cast_one] using hrow cube011 rows.cube011_valid (by decide)
   | simpa only [cube100,value_mono,Int.cast_one] using hrow cube100 rows.cube100_valid (by decide)
   | simpa only [cube110,value_mono,Int.cast_one] using hrow cube110 rows.cube110_valid (by decide)
   | simpa only [cube111,value_mono,Int.cast_one] using hrow cube111 rows.cube111_valid (by decide)
 have H:=cube_moment v hv k hcube (single e 1) (by
   intro j hj
   have h:=Finsupp.mem_support_iff.mpr hj
   have hh:=Finsupp.support_single_subset h
   simpa only [Finset.mem_singleton.mp hh] using he)
 apply hi
 change i (moment k (single e 1))=i 0
 rw [map_ct,map_zero,mapRingHom_single,map_one]
 exact H
private lemma hasse_dvd (rows:VerifiedRows) (p r k:ℕ) (hp:Good p) (hk:p^r∣k+2) (hO:¬ IsOrdinary p)
   (hW:moment (R:=ZMod p) (p-2) WP=0):(p:ℤ)^r ∣ (A329107.F^k*A329107.V).coeff 0:=by
 have hp5:5≤ p:=by
   have hp2:=hp.1.two_le
   have he (m:ℕ) (hm:m ∈ ([2,3,5,7,37]:List ℕ)):p≠m :=
     fun h => hp.2 (h.symm ▸ hm)
   have hp4:p≠4:=fun h => (by decide:¬ Nat.Prime 4) (h ▸ hp.1)
   have:=he 2 (by decide)
   have:=he 3 (by decide)
   omega
 let:Fact p.Prime:=⟨hp.1⟩
 have hu:=arithmetic_units p 1 hp (by decide)
 rw [pow_one] at hu
 obtain ⟨h4,h5,_,_,_,hC⟩:=hu
 have hz:((p-2:ℕ)+2:ZMod p)=0:=hchar (show p∣(p-2)+2 by rw [show p-2+2=p by omega])
 have hβ:moment (R:=ZMod p) (p-2) FL=0:=by
   change ((FL^(p-2)*FL):Torus (ZMod p)).coeff 0=0
   rw [←pow_succ,show p-2+1=p-1 by omega]
   exact Classical.not_not.mp hO
 apply dvd_moment_of_cube p r k hp.1 hp5 hk
 intro a b c
 let e:=grid a b c
 have he:(-e).1.natAbs≤ 1 ∧ (-e).2.1.natAbs≤ 1 ∧ (-e).2.2.natAbs≤ 1:=by
   simp only [Prod.fst_neg,Prod.snd_neg,Int.natAbs_neg]
   dsimp [e,grid]
   have ha:=a.isLt
   have hb:=b.isLt
   have hc:=c.isLt
   exact ⟨by omega,by omega,by omega⟩
 have hzero:=hasse_zero rows (p-2) hz h4 h5 hC hβ hW (-e) he
 rw [coeff_mul_single_apply,mul_one,zero_add,neg_neg] at hzero
 rw [←calcL_eq]
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
 change ((coeffMap (ZMod p) (L^(p-2))).coeff e)=0
 rw [map_pow,show coeffMap (ZMod p) L=(FL:Torus (ZMod p)) from F_map,hzero]
theorem good_moments (rows:VerifiedRows) (hD:DiagonalTransport):GoodMoments:=by
 intro p r k hp hk
 by_cases hr:r=0
 · simp [hr]
 have hp0:p≠0:=hp.1.ne_zero
 have rpos:0 < r:=by omega
 have hM:1 < p^r:=hp.1.one_lt.trans_le (Nat.le_self_pow hr p)
 let:Fact (1 < p^r):=⟨hM⟩
 by_cases hO:IsOrdinary p
 · obtain ⟨h4,h5,h9,h7,h2430,hC⟩:=arithmetic_units p r hp rpos
   obtain ⟨t,ht⟩:=exists_chart h9
   have hc:=hD.1 p r k hp rpos hk hO t ht
   have hW:=diagonal_zero t ht k (hchar hk) h7 h2430 hc
   have hh:=ordinary_zero rows k (hchar hk) h4 h5 hC hW
   exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
 · let:Fact p.Prime:=⟨hp.1⟩
   have hu:=arithmetic_units p 1 hp (by decide)
   rw [pow_one] at hu
   obtain ⟨_,_,h9,h7,h2430,_⟩:=hu
   obtain ⟨t,ht⟩:=exists_chart h9
   have hc:=hD.2 p hp hO t ht
   have hp2:=hp.1.two_le
   have hz:((p-2:ℕ)+2:ZMod p)=0:=hchar (show p∣(p-2)+2 by rw [show p-2+2=p by omega])
   exact hasse_dvd rows p r k hp hk hO (diagonal_zero t ht (p-2) hz h7 h2430 hc)
theorem h1_of_diagonal (rows:VerifiedRows) (h:DiagonalTransport):OMA.R_oeis_a329107_R1.H1 :=
 h1_of_good_moments (good_moments rows h)
end
end A329107.GoodReduction
end
/- PurePeriod -/
section
namespace A328786.PurePeriod
open A329105
open Polynomial MomentPolynomials FiniteMomentEvaluation CuspPrecision CuspMomentConnection
noncomputable section
abbrev PS:=PowerSeries ℤ
abbrev dot:=PowerSeries.derivative ℤ
def W (m:ℕ):ℤ[X]:=scale*numerator m
def pair (a b:ℕ):ℤ[X]:=derivativeNumerator b*W a-derivativeNumerator a*W b
theorem pair_cusp (p:ℕ) (hp:p.Prime) (m n:ℕ) (hm:0 < m):(p:PS)^n ∣ (pair (p^n) (p^n*m):PS):=by
 let a:=p^n
 let b:=p^n*m
 have ha:0 < a:=pow_pos hp.pos n
 have hb:0 < b:=Nat.mul_pos ha hm
 have mulA:connection p n*cuspMoment a=dot (cuspMoment a):=by
   change connection p n*A p n=dot (A p n)
   rw [connection,mul_assoc,mul_comm (CuspMomentConnection.V p n),A_mul_V,mul_one]
 have he:=dvd_mul_of_dvd_right (multiple_derivative p hp m n hm) (cuspMoment a)
 change (p:PS)^n ∣ cuspMoment a*(dot (cuspMoment b)-connection p n*cuspMoment b) at he
 have he':(p:PS)^n ∣ dot (cuspMoment b)*cuspMoment a-dot (cuspMoment a)*cuspMoment b:=by
   have H:cuspMoment a*(dot (cuspMoment b)-connection p n*cuspMoment b)=
       dot (cuspMoment b)*cuspMoment a-dot (cuspMoment a)*cuspMoment b:=by
     rw [← mulA]; ring
   rwa [H] at he
 have hf:=dvd_mul_of_dvd_right he' ((scale:PS)^(a+b))
 have hh:(pair a b:PS)=(scale:PS)^(a+b)*
     (dot (cuspMoment b)*cuspMoment a-dot (cuspMoment a)*cuspMoment b):=by
   simp only [pair,W,Polynomial.coe_sub,Polynomial.coe_mul]
   rw [←derivative_numerator a ha,←derivative_numerator b hb,←scaled_moment a ha,←scaled_moment b hb,pow_add]
   ring
 rwa [← hh] at hf
theorem numerator_frobenius (p:ℕ) (hp:p.Prime) (n:ℕ) :
   let ρ:=Int.castRingHom (ZMod p)
   (numerator (p^(n+1))).map ρ=(numerator p).map ρ*((numerator (p^n)).map ρ)^p:=by
 dsimp only
 let red:=PowerSeries.map (Int.castRingHom (ZMod p))
 apply Polynomial.coe_injective (ZMod p)
 simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.polynomial_map_coe]
 change red (numerator (p^(n+1)):PS)=red (numerator p:PS)*(red (numerator (p^n):PS))^p
 have he (k:ℕ):(red (scale:PS))^(k-1)*red (cuspMoment k)=red (numerator k:PS):=by
   simpa only [map_mul,map_pow] using congrArg red (moment_numerator k)
 have hf:=finite_frobenius p hp n
 change red (cuspMoment (p^(n+1)))=red (cuspMoment p)*(red (cuspMoment (p^n)))^p at hf
 rw [←he,←he,←he,hf,mul_pow,←pow_mul]
 have ex:p^(n+1)-1=(p-1)+(p^n-1)*p:=by
   rw [pow_succ',PaddedBlocks.mul_sub_one p (p^n) hp.pos (pow_pos hp.pos n)]
 rw [ex,pow_add]
 ring
end
end A328786.PurePeriod
end
/- Sun107PurePeriod -/
section
namespace A329107.PurePeriod
open A329105
open Polynomial MomentPolynomials FiniteMomentEvaluation CuspPrecision CuspMomentConnection GoodReduction Diagonal
noncomputable section
open A328786.PurePeriod (W pair pair_cusp numerator_frobenius)
abbrev PS:=PowerSeries ℤ
private lemma numerator_one:numerator 1=1:=by
 apply Polynomial.coe_injective ℤ
 rw [← moment_numerator 1]
 simp only [Nat.sub_self,pow_zero,one_mul,Polynomial.coe_one,cuspMoment]
 apply PowerSeries.ext
 intro n
 rw [CuspSeries.coeff_ctPS]
 simp only [PowerSeries.coeff_one]
 split_ifs
 · change (AddMonoidAlgebra.single (0:CartierResidue.XYZ) (1:ℤ)).coeff 0=1
   simp [AddMonoidAlgebra.coeff_single]
 · rfl
private lemma red_eval {R S:Type*} [CommRing R] [CommRing S] (ρ:R →+* S) (t:R) (a:ℤ[X]) :
   ρ (a.eval₂ (Int.castRingHom R) t)=a.eval₂ (Int.castRingHom S) (ρ t):=by
 rw [Polynomial.hom_eval₂]
 congr 1
 exact Subsingleton.elim _ _
private lemma pair_zero (p r m:ℕ) (hp:p.Prime) (hm:0 < m) (t:ZMod (p^r)) :
   (pair (p^r) (p^r*m)).eval₂ (Int.castRingHom (ZMod (p^r))) t=0:=by
 let red:=PowerSeries.map (Int.castRingHom (ZMod (p^r)))
 have he:=map_dvd red (pair_cusp p hp m r hm)
 have hz:red ((p:PS)^r)=0:=by
   rw [map_pow,map_natCast,←Nat.cast_pow]
   rw [←map_natCast (PowerSeries.C:ZMod (p^r) →+* PowerSeries (ZMod (p^r))) (p^r),ZMod.natCast_self,map_zero]
 have he':red (pair (p^r) (p^r*m):PS)=0:=by rwa [hz,zero_dvd_iff] at he
 have hpol:(pair (p^r) (p^r*m)).map (Int.castRingHom (ZMod (p^r)))=0:=by
   apply Polynomial.coe_injective (ZMod (p^r))
   rw [Polynomial.polynomial_map_coe,Polynomial.coe_zero]
   exact he'
 rw [←eval_map,hpol,eval_zero]
private lemma scale_unit (p:ℕ) (hp:Good p) (t:ZMod p) (ht:9*t+1=0) :
   IsUnit (scale.eval₂ (Int.castRingHom (ZMod p)) t):=by
 have htU:IsUnit t:=isUnit_of_mul_isUnit_right (show IsUnit (9*t) by
   rw [show (9:ZMod p)*t=-1 by linear_combination ht]; exact isUnit_one.neg)
 have h (m:ℕ) (hmp:m.Prime) (hM:m ∈ ([2,3,5,7,37]:List ℕ)):IsUnit (m:ZMod p):=by
   have H:=(ZMod.isUnit_natCast_iff_not_dvd_pow hp.1 (by decide:0 < 1) (a:=m)).mpr
     (fun hd => hp.2 (((Nat.prime_dvd_prime_iff_eq hp.1 hmp).mp hd).symm ▸ hM))
   rw [pow_one] at H
   exact H
 rw [scale_at_neg t ht,show (2430:ZMod p)=2*3^5*5 by ring]
 exact ((((h 2 (by decide) (by decide)).mul ((h 3 (by decide) (by decide)).pow 5)).mul
     (h 5 (by decide) (by decide))).mul (htU.pow 4))
theorem pure_unit (p r:ℕ) (hp:Good p) (hr:0 < r) (hO:IsOrdinary p)
   (t:ZMod (p^r)) (ht:9*t+1=0):IsUnit ((W (p^r)).eval₂ (Int.castRingHom (ZMod (p^r))) t):=by
 let:Fact p.Prime:=⟨hp.1⟩
 let:NeZero (p^r):=⟨pow_ne_zero _ hp.1.ne_zero⟩
 let ρ:=ZMod.castHom (show p∣p^r by simpa using pow_dvd_pow p (show 1≤ r by omega)) (ZMod p)
 let t0:=ρ t
 have ht0:9*t0+1=0:=by simpa only [t0,map_add,map_mul,map_one,map_ofNat,map_zero] using congrArg ρ ht
 have htU:IsUnit t0:=isUnit_of_mul_isUnit_right (show IsUnit (9*t0) by
   rw [show (9:ZMod p)*t0=-1 by linear_combination ht0]; exact isUnit_one.neg)
 have hP:(numerator p).eval₂ (Int.castRingHom (ZMod p)) t0≠0:=by
   rw [moment_at_neg t0 ht0]
   exact mul_ne_zero (((htU.pow 4).neg.pow (p-1)).ne_zero) hO
 have hN (n:ℕ):(numerator (p^n)).eval₂ (Int.castRingHom (ZMod p)) t0≠0:=by
   induction n with
   | zero => simp [numerator_one]
   | succ n ih =>
     have H:=congrArg (Polynomial.evalRingHom t0) (numerator_frobenius p hp.1 n)
     simp only [map_mul,map_pow,Polynomial.coe_evalRingHom,eval_map] at H
     rw [H]
     exact mul_ne_zero hP (pow_ne_zero _ ih)
 let a:=(W (p^r)).eval₂ (Int.castRingHom (ZMod (p^r))) t
 have hρ:ρ a≠0:=by
   dsimp only [a]
   rw [red_eval,W,eval₂_mul]
   exact mul_ne_zero (scale_unit p hp t0 ht0).ne_zero (hN r)
 change IsUnit a
 rw [←ZMod.natCast_zmod_val a]
 apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp.1 hr).mpr
 intro hd
 apply hρ
 have he:=(ZMod.natCast_eq_zero_iff a.val p).mpr hd
 rwa [←map_natCast ρ,ZMod.natCast_zmod_val] at he
def PureDiagonal:Prop :=
 (∀ p r:ℕ,Good p → 0 < r → IsOrdinary p → ∀ t:ZMod (p^r),9*t+1=0 → AtDiagonal t (p^r-2)) ∧
 (∀ p:ℕ,Good p → ¬ IsOrdinary p → ∀ t:ZMod p,9*t+1=0 → AtDiagonal t (p-2))
theorem diagonal_of_pure (h:PureDiagonal):DiagonalTransport:=by
 refine ⟨?_,h.2⟩
 intro p r k hp hr hk ho t ht
 have hpr:2≤ p^r:=hp.1.two_le.trans (Nat.le_self_pow hr.ne' p)
 obtain ⟨m,hm⟩:=hk
 have hm0:0 < m:=by
   by_contra! h0
   have he:m=0:=by omega
   simp [he] at hm
 have H:=pair_zero p r m hp.1 hm0 t
 rw [←hm,pair,eval₂_sub,eval₂_mul,eval₂_mul] at H
 have H0:=h.1 p r hp hr ho t ht
 unfold AtDiagonal at H0 ⊢
 rw [show p^r-2+2=p^r by omega,← W] at H0
 have hU:=pure_unit p r hp hr ho t ht
 apply hU.mul_right_cancel
 rw [zero_mul]
 change (7*(derivativeNumerator (k+2)).eval₂ (Int.castRingHom (ZMod (p^r))) t-
     36*(W (k+2)).eval₂ (Int.castRingHom (ZMod (p^r))) t)*_=_
 linear_combination 7*H+((W (k+2)).eval₂ (Int.castRingHom (ZMod (p^r))) t)*H0
end
end A329107.PurePeriod
end
/- Sun107HeckeDiagonal -/
section
namespace A329107.HeckeDiagonal
open A329105 Polynomial HeckeData HeckeIrreducible HeckeLocalization HeckeDerivation HeckeCuspTransfer
open GoodReduction (IsOrdinary AtDiagonal unit_prime arithmetic_units)
open MomentPolynomials FiniteMomentEvaluation
noncomputable section
variable {R:Type*} [CommRing R]
def diag:P →+* R:=eval₂RingHom (eval₂RingHom (Int.castRingHom R) (-9)) (-9)
set_option maxRecDepth 10000 in
@[simp] theorem diag_x:(diag (R:=R)) x₀= -9:=by simp [diag,coe_eval₂RingHom]
set_option maxRecDepth 10000 in
@[simp] theorem diag_y:(diag (R:=R)) y₀= -9:=by simp [diag,coe_eval₂RingHom]
private abbrev E:=ℕ×ℕ×ℤ
private def TX (e:E):E:=(e.1-1,e.2.1,e.2.2*e.1)
private def TY (e:E):E:=(e.1,e.2.1-1,e.2.2*e.2.1)
private def val (e:E):ℤ:=e.2.2*(-9)^e.1*(-9)^e.2.1
set_option maxRecDepth 10000 in
theorem dx_term (e:E):dx (term (K:=ℤ) e)=term (TX e):=by
 rcases e with ⟨i,k,c⟩
 simp only [term,TX,Int.cast_id,dx_monomial,derivative_monomial]
set_option maxRecDepth 10000 in
theorem dy_term (e:E):dy (term (K:=ℤ) e)=term (TY e):=by
 rcases e with ⟨i,k,c⟩
 change derivative (monomial k (monomial i c))=_
 simp only [term,TY,derivative_monomial,Int.cast_id]
 congr 1
 rw [←Polynomial.C_eq_natCast,mul_comm,Polynomial.C_mul_monomial,mul_comm]
set_option maxRecDepth 10000 in
private lemma val_term (e:E):diag (R:=ℤ) (term (K:=ℤ) e)=val e:=by
 rcases e with ⟨i,k,c⟩
 simp [diag,coe_eval₂RingHom,eval₂_monomial,term,val]
set_option maxRecDepth 10000 in
private lemma diag_sum (l:List E):diag (R:=ℤ) (l.map (term (K:=ℤ))).sum=(l.map val).sum:=by
 induction l with
 | nil => simp
 | cons e l ih => simp only [List.map_cons,List.sum_cons,map_add,ih,val_term]
set_option maxRecDepth 10000 in
private lemma dx_sum (l:List E):dx (l.map (term (K:=ℤ))).sum=((l.map TX).map (term (K:=ℤ))).sum:=by
 induction l with
 | nil => simp
 | cons e l ih => simp only [List.map_cons,List.sum_cons,map_add,dx_term,ih]
set_option maxRecDepth 10000 in
private lemma dy_sum (l:List E):dy (l.map (term (K:=ℤ))).sum=((l.map TY).map (term (K:=ℤ))).sum:=by
 induction l with
 | nil => simp
 | cons e l ih => simp only [List.map_cons,List.sum_cons,map_add,dy_term,ih]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem jets:(terms.map val).sum=0 ∧
   ((terms.map TY).map val).sum=diagonalFactor ∧ ((terms.map TX).map val).sum=diagonalFactor ∧
   315*(-((terms.map TX |>.map TX).map val).sum+((terms.map TX |>.map TY).map val).sum+
     ((terms.map TY |>.map TX).map val).sum-((terms.map TY |>.map TY).map val).sum)=(-122)*diagonalFactor:=by
 decide +kernel
set_option maxRecDepth 10000 in
private lemma diag_int:(diag (R:=ℤ)) φ=0 ∧ diag (R:=ℤ) a=diagonalFactor ∧ diag (R:=ℤ) b=-diagonalFactor ∧
   315*(diag (R:=ℤ) (dx b)-diag (R:=ℤ) (dy b)+diag (R:=ℤ) (dx a)-diag (R:=ℤ) (dy a))=(-122)*diagonalFactor:=by
 simp only [HeckeLocalization.a,b,curve,map_neg,dx_sum,dy_sum,diag_sum,neg_sub_neg]
 refine ⟨jets.1,jets.2.1,by rw [jets.2.2.1],?_⟩
 linear_combination jets.2.2.2
set_option maxRecDepth 10000 in
private lemma diag_map:(Int.castRingHom R).comp (diag (R:=ℤ))=diag (R:=R):=by
 apply RingHom.ext
 intro g
 change (Int.castRingHom R) (diag (R:=ℤ) g)=diag (R:=R) g
 simp only [diag,coe_eval₂RingHom,hom_eval₂,map_neg,map_ofNat]
 have he:(Int.castRingHom R).comp (eval₂RingHom (Int.castRingHom ℤ) (-9))=
     eval₂RingHom (Int.castRingHom R) (-9):=by
   apply RingHom.ext
   intro p
   simp only [RingHom.comp_apply,coe_eval₂RingHom,hom_eval₂,map_neg,map_ofNat]
   congr 1
 rw [he]
set_option maxRecDepth 10000 in
theorem diag_data:diag (R:=R) φ=0 ∧ diag (R:=R) a=(diagonalFactor:R) ∧ diag (R:=R) b=-(diagonalFactor:R) ∧
   315*(diag (R:=R) (dx b)-diag (R:=R) (dy b)+diag (R:=R) (dx a)-diag (R:=R) (dy a))=(-122)*(diagonalFactor:R):=by
 have H (g:P):=RingHom.congr_fun (diag_map (R:=R)) g
 simp only [RingHom.comp_apply,Int.coe_castRingHom] at H
 refine ⟨?_,?_,?_,?_⟩
 · rw [←H,diag_int.1,Int.cast_zero]
 · rw [←H,diag_int.2.1]
 · rw [←H,diag_int.2.2.1,Int.cast_neg]
 · have hh:=congrArg (Int.castRingHom R) diag_int.2.2.2
   simpa only [map_mul,map_add,map_sub,map_ofNat,map_neg,Int.coe_castRingHom,H] using hh
abbrev EDiag (h:IsUnit (diag (R:=R) w)):=Biv (diag (R:=R)) h
set_option maxRecDepth 10000 in
private lemma slope_diag (h:IsUnit (diag (R:=R) w)):EDiag h HeckeLocalization.slope= -1:=by
 have ha:=congrArg (EDiag h) ai_spec
 simp only [map_mul,Biv_poly,map_one] at ha
 simp only [HeckeLocalization.slope,map_mul,Biv_poly,diag_data.2.2.1,neg_mul]
 rw [←diag_data.2.1,ha]
set_option maxRecDepth 10000 in
private lemma dSlope_diag (h:IsUnit (diag (R:=R) w)):315*EDiag h (d HeckeLocalization.slope)= -122:=by
 have ha:=congrArg (EDiag h) ai_spec
 simp only [map_mul,Biv_poly,map_one] at ha
 simp only [d_slope,accel,map_add,map_sub,map_mul,Biv_poly,slope_diag h,neg_one_mul]
 have hd:=(diag_data (R:=R)).2.2.2
 rw [←diag_data.2.1] at hd
 linear_combination (EDiag h ai)*hd+(-122:R)*ha
set_option maxRecDepth 10000 in
private lemma T_diag (h:IsUnit (diag (R:=R) w)) (t:R) (ht:9*t+1=0):EDiag h HeckeLocalization.T=t:=by
 have hW:diag (R:=R) w=(diag (R:=R) x₀*diag (R:=R) y₀)*diag (R:=R) HeckeLocalization.a:=by
   change diag (R:=R) ((x₀*y₀)*HeckeLocalization.a)=_
   rw [map_mul,map_mul]
 have H:IsUnit ((diag (R:=R) x₀*diag (R:=R) y₀)*diag (R:=R) HeckeLocalization.a):=hW ▸ h
 have huv:IsUnit (diag (R:=R) x₀*diag (R:=R) y₀):=isUnit_of_mul_isUnit_left H
 have hu:IsUnit (diag (R:=R) x₀):=isUnit_of_mul_isUnit_left huv
 have he:=congrArg (EDiag h) T_spec
 simp only [map_mul,Biv_poly,map_one] at he
 apply hu.mul_left_cancel
 rw [he,diag_x,neg_mul]
 linear_combination ht
set_option maxRecDepth 10000 in
private lemma S_diag (h:IsUnit (diag (R:=R) w)) (t:R) (ht:9*t+1=0):EDiag h HeckeLocalization.S=t:=by
 have hW:diag (R:=R) w=(diag (R:=R) x₀*diag (R:=R) y₀)*diag (R:=R) HeckeLocalization.a:=by
   change diag (R:=R) ((x₀*y₀)*HeckeLocalization.a)=_
   rw [map_mul,map_mul]
 have H:IsUnit ((diag (R:=R) x₀*diag (R:=R) y₀)*diag (R:=R) HeckeLocalization.a):=hW ▸ h
 have huv:IsUnit (diag (R:=R) x₀*diag (R:=R) y₀):=isUnit_of_mul_isUnit_left H
 have hu:IsUnit (diag (R:=R) y₀):=isUnit_of_mul_isUnit_right huv
 have he:=congrArg (EDiag h) S_spec
 simp only [map_mul,Biv_poly,map_one] at he
 apply hu.mul_left_cancel
 rw [he,diag_y,neg_mul]
 linear_combination ht
set_option maxRecDepth 10000 in
private lemma At_diag (h:IsUnit (diag (R:=R) w)) (x:A) (f:ℤ[X]) :
   EDiag h (At x f)=f.eval₂ (Int.castRingHom R) (EDiag h x):=by
 rw [At,coe_eval₂RingHom,hom_eval₂]
 congr 1
 exact Subsingleton.elim _ _
private abbrev rad (t:R):=IntegralCorrespondence.rad t
private def radD (t:R):=60*t^2-38*t-2
set_option maxRecDepth 10000 in
private lemma rad_val (t:R) (ht:9*t+1=0):729*rad t=700:=by
 change 729*((1-t)*(1+4*t)*(1-5*t))=700
 linear_combination (1620*t^2-1719*t+29)*ht
set_option maxRecDepth 10000 in
private lemma dRad (x:A):d (rad x)=radD x*d x:=by
 simp only [IntegralCorrespondence.rad,radD,Derivation.leibniz,smul_eq_mul,map_add,map_sub,
   d.map_one_eq_zero,show d (4:A)=0 from d.map_natCast 4,show d (5:A)=0 from d.map_natCast 5]
 ring
set_option maxRecDepth 10000 in
private lemma gauge_diag (h:IsUnit (diag (R:=R) w)) (t:R) (ht:9*t+1=0) :
   let E:=EDiag h
   let k:=E (d HeckeLocalization.slope)
   E N=t^6*rad t ∧ E Q=49*(t^6*rad t) ∧
   E (d N)=2*t^7*rad t-t^8*radD t-2*t^6*rad t*k ∧
   E (d Q)=49*(-2*t^7*rad t+t^8*radD t):=by
 let E:=EDiag h
 have hT:E HeckeLocalization.T=t:=T_diag h t ht
 have hS:E HeckeLocalization.S=t:=S_diag h t ht
 have htD:E (d HeckeLocalization.T)= -t^2:=by rw [d_T,map_neg,map_pow,hT]
 have hsD:E (d HeckeLocalization.S)=t^2:=by rw [d_S,map_mul,map_neg,map_pow,hS,slope_diag h]; ring
 have dp (x:A):d (x^2)=2*x*d x:=by rw [d.leibniz_pow,smul_eq_mul,nsmul_eq_mul]; norm_num; ring
 have htDD:E (d (d HeckeLocalization.T))=2*t^3:=by
   rw [d_T,map_neg,dp,map_neg,map_mul,map_mul,map_ofNat,hT,htD]
   ring
 have hsDD:E (d (d HeckeLocalization.S))=2*t^3-t^2*E (d HeckeLocalization.slope):=by
   rw [show d (d HeckeLocalization.S)=d (-(HeckeLocalization.S^2)*HeckeLocalization.slope) from congrArg d d_S]
   have hsl:E HeckeLocalization.slope= -1:=slope_diag h
   simp only [d.leibniz,smul_eq_mul,map_neg,dp,map_add,map_mul,map_pow,map_ofNat,hS,hsD,hsl]
   ring
 have hr (x:A):E (rad x)=rad (E x):=by simp [IntegralCorrespondence.rad,map_ofNat]
 have hrD (x:A):E (radD x)=radD (E x):=by simp [radD,map_ofNat]
 have hN:E N=t^6*rad t:=by simp only [N,map_mul,map_pow,hr,hT,hsD]; ring
 have hQ:E Q=49*(t^6*rad t):=by simp only [Q,map_mul,map_pow,hr,hS,htD,map_ofNat]; ring
 refine ⟨hN,hQ,?_,?_⟩
 · change E (d N)=_
   simp only [N,d.leibniz,smul_eq_mul,dp,dRad,map_add,map_mul,map_pow,map_ofNat,hT,htD,hsD,hsDD,hr,hrD]
   ring
 · change E (d Q)=_
   simp only [Q,d.leibniz,smul_eq_mul,dp,dRad,show d (49:A)=0 from d.map_natCast 49,
     map_zero,map_add,map_mul,map_pow,map_ofNat,hS,hsD,htD,htDD,hr,hrD]
   ring
set_option maxRecDepth 10000 in
private lemma not_dvd_small (p:ℕ) (hp:Good p):¬p∣259:=by
 have h (m:ℕ) (hm:m.Prime) (hm':m∈([2,3,5,7,37]:List ℕ)) (hd:p∣m):False :=
   hp.2 (((Nat.prime_dvd_prime_iff_eq hp.1 hm).mp hd).symm ▸ hm')
 rw [show (259:ℕ)=7*37 by decide]
 intro hp'
 rcases hp.1.dvd_mul.mp hp' with h7|h37
 · exact h 7 (by decide) (by decide) h7
 · exact h 37 (by decide) (by decide) h37
set_option maxRecDepth 10000 in
private lemma diag_unit (p r:ℕ) (hp:Good p) (hr:0 < r) :
   IsUnit (diag (R:=ZMod (p^r)) w):=by
 let R:=ZMod (p^r)
 have unit (m:ℕ) (hm:m.Prime) (hl:m∈([2,3,5,7,37]:List ℕ)):IsUnit (m:R) :=
   unit_prime hp hr hm hl
 have h9:IsUnit (9:R):=(arithmetic_units p r hp hr).2.2.1
 have H:=(((((unit 2 (by decide) (by decide)).pow 15).mul ((unit 3 (by decide) (by decide)).pow 4)).mul
   ((unit 5 (by decide) (by decide)).pow 4)).mul (unit 7 (by decide) (by decide))).mul (unit 37 (by decide) (by decide))
 have hA:IsUnit (diag (R:=R) HeckeLocalization.a):=by
   rw [diag_data.2.1]
   unfold diagonalFactor
   convert H using 1
   ring
 have hW:diag (R:=R) w=(-9:R)*(-9:R)*diag (R:=R) HeckeLocalization.a:=by
   change diag (R:=R) ((x₀*y₀)*HeckeLocalization.a)=_
   rw [map_mul,map_mul,diag_x,diag_y]
 exact hW.symm ▸ ((h9.neg.mul h9.neg).mul hA)
set_option maxRecDepth 10000 in
private lemma gamma_diag (h:IsUnit (diag (R:=R) w)) (t:R) (ht:9*t+1=0)
   (h315:IsUnit (315:R)) :
   let E:=EDiag h
   7*(E (d N)*E Q-E (d Q)*E N)=(2*E N*E Q)*2*t^2*36:=by
 let E:=EDiag h
 let k:=E (d HeckeLocalization.slope)
 have hk:315*k= -122:=dSlope_diag h
 have HJ:7*((2*t-k)*rad t -t^2*radD t)=72*t^2*rad t:=by
   apply h315.mul_left_cancel
   simp only [IntegralCorrespondence.rad,radD]
   linear_combination (-50400*t^4+48580*t^3+1540*t^2-4984*t+854)*ht-
     7*((1-t)*(1+4*t)*(1-5*t))*hk
 have hG:=gauge_diag h t ht
 dsimp only at hG ⊢
 rw [hG.1,hG.2.1,hG.2.2.1,hG.2.2.2]
 change 7*((2*t^7*rad t-t^8*radD t-2*t^6*rad t*k)*(49*(t^6*rad t))-
   (49*(-2*t^7*rad t+t^8*radD t))*(t^6*rad t))=2*(t^6*rad t)*(49*(t^6*rad t))*2*t^2*36
 linear_combination (2*49*(t^6*rad t)*t^6)*HJ
set_option maxRecDepth 10000 in
private lemma diag_pow_zero (p r:ℕ):(p:ZMod (p^r))^r=0:=by
 rw [←Nat.cast_pow,ZMod.natCast_self]
set_option maxRecDepth 10000 in
private theorem ordinary_diag (z:HeckeCuspTransfer.U) (hz:PowerSeries.constantCoeff (z:ZS)=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot (z:ZS)) (p r:ℕ) (hp:Good p) (hr:0 < r)
   (ho:IsOrdinary p) (t:ZMod (p^r)) (ht:9*t+1=0):AtDiagonal t (p^r-2):=by
 let:Fact p.Prime:=⟨hp.1⟩
 let R:=ZMod (p^r)
 let h:=diag_unit p r hp hr
 let E:=EDiag h
 have hc:E (ordinary (p^r))=0:=by
   have H:=transfer p (not_dvd_small p hp) (z:ZS) hz hZ (cusp_units z hz) diag h diag_data.1 r _
     (ordinary_cusp z hz hZ p r hp.1)
   rwa [diag_pow_zero,zero_dvd_iff] at H
 let W:=(scale*numerator (p^r)).eval₂ (Int.castRingHom R) t
 let B:=(derivativeNumerator (p^r)).eval₂ (Int.castRingHom R) t
 let γ:=E (d N)*E Q-E (d Q)*E N
 have hT:E HeckeLocalization.T=t:=T_diag h t ht
 have hS:E HeckeLocalization.S=t:=S_diag h t ht
 have hdT:E (d HeckeLocalization.T)= -t^2:=by rw [d_T,map_neg,map_pow,hT]
 have hdS:E (d HeckeLocalization.S)=t^2:=by
   have hsl:E HeckeLocalization.slope= -1:=slope_diag h
   rw [d_S,map_mul,map_neg,map_pow,hS,hsl]; ring
 have hQ:IsUnit (E Q):=by
   have u2:=unit_prime hp hr (m:=2) (by decide) (by decide)
   have u7:=unit_prime hp hr (m:=7) (by decide) (by decide)
   have u5:=unit_prime hp hr (m:=5) (by decide) (by decide)
   have urad:IsUnit (rad t):=isUnit_of_mul_isUnit_right (show IsUnit (729*rad t) by
     rw [rad_val t ht]; convert ((u2.pow 2).mul (u5.pow 2)).mul u7 using 1; ring)
   have ut:IsUnit t:=isUnit_of_mul_isUnit_right (show IsUnit (9*t) by
     rw [show (9:R)*t=-1 by linear_combination ht]; exact isUnit_one.neg)
   have hg:=gauge_diag h t ht
   rw [hg.2.1]
   have h49:IsUnit (49:R):=by convert u7.pow 2 using 1; norm_num
   exact h49.mul ((ut.pow 6).mul urad)
 have hN:IsUnit (E N):=by
   have hg:=gauge_diag h t ht
   have hu:IsUnit (49*E N):=by rwa [hg.1,←hg.2.1]
   exact isUnit_of_mul_isUnit_right hu
 have hW:IsUnit W:=PurePeriod.pure_unit p r hp hr ho t ht
 have h4:IsUnit (4:R):=(arithmetic_units p r hp hr).1
 have htU:IsUnit t:=isUnit_of_mul_isUnit_right (show IsUnit (9*t) by
   rw [show (9:R)*t= -1 by linear_combination ht]; exact isUnit_one.neg)
 have h315:IsUnit (315:R):=by
   have h5:=unit_prime hp hr (m:=5) (by decide) (by decide)
   have h7:=unit_prime hp hr (m:=7) (by decide) (by decide)
   convert (((arithmetic_units p r hp hr).2.2.1.mul h5).mul h7) using 1; ring
 have hg:=gamma_diag h t ht h315
 change 7*γ=(2*E N*E Q)*2*t^2*36 at hg
 have hc':(2*E N*E Q*t^2)*B*W-(2*E N*E Q*(-t^2))*B*W-γ*W*W=0:=by
   change E (ordinary (p^r))=0 at hc
   have hAt (x:A) (f:ℤ[X]):E (At x f)=f.eval₂ (Int.castRingHom R) (E x):=At_diag h x f
   simpa only [ordinary,map_mul,map_sub,map_ofNat,hAt,hT,hS,hdT,hdS,W,B,γ,eval₂_mul] using hc
 have hu:IsUnit ((4:R)*E N*E Q*t^2*W):=(((h4.mul hN).mul hQ).mul (htU.pow 2)).mul hW
 have H:7*B-36*W=0:=hu.mul_left_cancel (by rw [mul_zero]; linear_combination 7*hc'+W^2*hg)
 change 7*(derivativeNumerator (p^r-2+2)).eval₂ _ t-36*(scale*numerator (p^r-2+2)).eval₂ _ t=0
 have hh:2≤ p^r:=hp.1.two_le.trans (Nat.le_self_pow hr.ne' p)
 rw [Nat.sub_add_cancel hh]
 exact H
set_option maxRecDepth 10000 in
private lemma deriv_At (x:A) (f:ℤ[X]):d (At x f)=d x*At x f.derivative:=by
 induction f using Polynomial.induction_on' with
 | add a b ha hb => simp only [map_add,ha,hb,mul_add]
 | monomial n a =>
   have hp:d (x^n)=(n:A)*x^(n-1)*d x:=by rw [d.leibniz_pow,smul_eq_mul,nsmul_eq_mul,mul_assoc]
   simp only [At,coe_eval₂RingHom,eval₂_monomial,d.leibniz,smul_eq_mul,Int.coe_castRingHom,d.map_intCast,hp,
     derivative_monomial,map_mul,map_natCast]
   ring
set_option maxRecDepth 10000 in
private theorem hasse_diag (z:HeckeCuspTransfer.U) (hz:PowerSeries.constantCoeff (z:ZS)=1)
   (hZ:(HeckeCusp.highEq (R:=ℤ)).IsRoot (z:ZS)) (p:ℕ) (hp:Good p)
   (ho:¬ IsOrdinary p) (t:ZMod p) (ht:9*t+1=0):AtDiagonal t (p-2):=by
 let:Fact p.Prime:=⟨hp.1⟩
 let R:=ZMod p
 let ρ:=Int.castRingHom R
 have p2:p≠2:=fun h => hp.2 (h.symm ▸ (by decide:2 ∈ ([2,3,5,7,37]:List ℕ)))
 obtain ⟨m,hm⟩:=hp.1.odd_of_ne_two p2
 have hm':p=2*m+1:=by omega
 let h:IsUnit (diag (R:=R) w) :=
   (congrArg (fun n:ℕ => IsUnit (diag (R:=ZMod n) w)) (pow_one p)).mp (diag_unit p 1 hp (by decide))
 let E:=EDiag h
 have hc:E (d (hasse p m))=0:=by
   have H:=transfer p (not_dvd_small p hp) (z:ZS) hz hZ (cusp_units z hz) diag h diag_data.1 1 _
     (by simpa only [pow_one] using hasse_derivative_cusp z hz hZ p m hp.1 hm')
   rw [pow_one,ZMod.natCast_self,zero_dvd_iff] at H
   exact H
 let D:=(numerator p).derivative.eval₂ ρ t
 let C₀:=scale.eval₂ ρ t
 have hT:E HeckeLocalization.T=t:=T_diag h t ht
 have hS:E HeckeLocalization.S=t:=S_diag h t ht
 have hdT:E (d HeckeLocalization.T)= -t^2:=by rw [d_T,map_neg,map_pow,hT]
 have hdS:E (d HeckeLocalization.S)=t^2:=by
   have hsl:E HeckeLocalization.slope= -1:=slope_diag h
   rw [d_S,map_mul,map_neg,map_pow,hS,hsl]; ring
 have hAt (x:A) (f:ℤ[X]):E (At x f)=f.eval₂ ρ (E x):=At_diag h x f
 have hv:(numerator p).eval₂ ρ t=0:=by
   rw [Diagonal.moment_at_neg t ht]
   exact mul_eq_zero_of_right _ (not_ne_iff.mp ho)
 have hc':(t^2*D)*(E N)^m*C₀^(p-1)-((-t^2)*D)*(E Q)^m*C₀^(p-1)=0:=by
   simp only [hasse,map_sub,Derivation.leibniz,smul_eq_mul,deriv_At,map_add,map_mul,map_pow,hAt,hT,hS,hv,
     hdT,hdS,zero_mul,zero_add] at hc
   dsimp only [D,C₀]
   linear_combination hc
 have unit (c:ℕ) (H:IsUnit (c:ZMod (p^1))):IsUnit (c:R) :=
   (congrArg (fun n:ℕ => IsUnit (c:ZMod n)) (pow_one p)).mp H
 have u2:IsUnit (2:R):=unit 2 (unit_prime hp (by decide) (by decide) (by decide))
 have u5:IsUnit (5:R):=unit 5 (unit_prime hp (by decide) (by decide) (by decide))
 have u7:IsUnit (7:R):=unit 7 (unit_prime hp (by decide) (by decide) (by decide))
 have ut:IsUnit t:=isUnit_of_mul_isUnit_right (show IsUnit (9*t) by
   rw [show (9:R)*t=-1 by linear_combination ht]; exact isUnit_one.neg)
 have urad:IsUnit (rad t):=isUnit_of_mul_isUnit_right (show IsUnit (729*rad t) by
   rw [rad_val t ht]; convert ((u2.pow 2).mul (u5.pow 2)).mul u7 using 1; ring)
 have hG:=gauge_diag h t ht
 have un:IsUnit (E N):=by rw [hG.1]; exact (ut.pow 6).mul urad
 have uc:IsUnit C₀:=by
   have hh:IsUnit (2430:R):=unit 2430 (arithmetic_units p 1 hp (by decide)).2.2.2.2.1
   change IsUnit (scale.eval₂ ρ t)
   rw [Diagonal.scale_at_neg t ht]
   exact hh.mul (ut.pow 4)
 have hpQ:(E Q)^m=(E N)^m:=by
   have qn:E Q=49*E N:=by rw [hG.2.1,hG.1]
   have hf:(49:R)^m=1:=by
     rw [show (49:R)=(7:R)^2 by ring,←pow_mul,show 2*m=p-1 by omega]
     exact ZMod.pow_card_sub_one_eq_one u7.ne_zero
   rw [qn,mul_pow,hf,one_mul]
 rw [hpQ] at hc'
 have hu:IsUnit ((2:R)*t^2*(E N)^m*C₀^(p-1)):=((u2.mul (ut.pow 2)).mul (un.pow m)).mul (uc.pow _)
 have hD:D=0:=hu.mul_left_cancel (by rw [mul_zero]; linear_combination hc')
 have hB:(derivativeNumerator p).eval₂ ρ t=0:=by
   rw [derivativeNumerator,eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul]
   change D*C₀-_* (numerator p).eval₂ ρ t*_=0
   simp only [hD,hv,mul_zero,zero_mul,sub_zero]
 change 7*(derivativeNumerator (p-2+2)).eval₂ ρ t-36*(scale*numerator (p-2+2)).eval₂ ρ t=0
 simp only [Nat.sub_add_cancel hp.1.two_le,hB,eval₂_mul,hv,mul_zero,sub_zero]
set_option maxRecDepth 10000 in
theorem pure:PurePeriod.PureDiagonal:=by
 obtain ⟨z,hZ,hz⟩:=HeckeCusp.integral_root
 have hu:IsUnit z:=PowerSeries.isUnit_iff_constantCoeff.mpr (hz ▸ isUnit_one)
 obtain ⟨u,rfl⟩:=hu
 exact ⟨ordinary_diag u hz hZ,hasse_diag u hz hZ⟩
end
end A329107.HeckeDiagonal
end
/- Sun107Exact -/
section
namespace A329107
theorem h1:OMA.R_oeis_a329107_R1.H1 :=
 GoodReduction.h1_of_diagonal
   ⟨Rows.ordinary_valid,Rows.cube000_valid,Rows.cube010_valid,
     Rows.cube011_valid,Rows.cube100_valid,Rows.cube110_valid,Rows.cube111_valid⟩
   (PurePeriod.diagonal_of_pure HeckeDiagonal.pure)
end A329107
end

-- Step oeis-a329107.R1.H2: hypothesis H2 of reduction oeis-a329107.R1 (positivity of the numerator)
-- Credit: @MK-Henry
--
-- The proof follows the plan posted on the desk by @follperson and uses the computable coefficient
-- recurrence posted there by @i-qedaudit (triCoeff, triCoeff_eq).
-- Write S_n for the numerator. Then S_(n+1) = 2430 S_n + (840 n + 197) (-1)^n T_n(8,1) T_n(5,-5)^2.
-- Every coefficient of (X^2 + b X + c)^k is at most (1 + |b| + |c|)^k in absolute value, so
-- |T_n(8,1)| <= 10^n and |T_n(5,-5)| <= 11^n, and the new term is at most (840 n + 197) 1210^n.
-- Hence S_n >= (n+1) 1210^n propagates for n >= 8, because
-- 2430 (n+1) - (840 n + 197) >= 1210 (n+2). The values S_1, ..., S_8 are checked by the kernel.

namespace OMA.A329107H2

open Polynomial OMA.S_oeis_a329107

def triCoeff (b c : ℤ) : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j =>
    (if 2 ≤ j then triCoeff b c k (j - 2) else 0) +
    (if 1 ≤ j then triCoeff b c k (j - 1) else 0) * b +
    triCoeff b c k j * c

theorem triCoeff_eq (b c : ℤ) (k j : ℕ) :
    ((X ^ 2 + C b * X + C c) ^ k).coeff j = triCoeff b c k j := by
  induction k generalizing j with
  | zero => simp [triCoeff, Polynomial.coeff_one]
  | succ k ih =>
    let p := (X ^ 2 + C b * X + C c) ^ k
    have h : p * (X ^ 2 + C b * X + C c) =
        p * X ^ 2 + (p * X ^ 1) * C b + p * C c := by ring
    rw [pow_succ, h]
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow',
      p, ih, triCoeff]

theorem T_eq (k : ℕ) (b c : ℤ) : T k b c = triCoeff b c k k := triCoeff_eq b c k k

theorem triCoeff_abs (b c : ℤ) (k j : ℕ) : |triCoeff b c k j| ≤ (1 + |b| + |c|) ^ k := by
  induction k generalizing j with
  | zero =>
    simp only [triCoeff, pow_zero]
    split <;> simp
  | succ k ih =>
    have hM : (0 : ℤ) ≤ (1 + |b| + |c|) ^ k := by positivity
    have h1 : |if 2 ≤ j then triCoeff b c k (j - 2) else 0| ≤ (1 + |b| + |c|) ^ k := by
      split
      · exact ih _
      · simpa using hM
    have h2 : |if 1 ≤ j then triCoeff b c k (j - 1) else 0| ≤ (1 + |b| + |c|) ^ k := by
      split
      · exact ih _
      · simpa using hM
    have h3 := ih j
    simp only [triCoeff]
    calc |(if 2 ≤ j then triCoeff b c k (j - 2) else 0) +
            (if 1 ≤ j then triCoeff b c k (j - 1) else 0) * b + triCoeff b c k j * c|
        ≤ |if 2 ≤ j then triCoeff b c k (j - 2) else 0| +
            |(if 1 ≤ j then triCoeff b c k (j - 1) else 0) * b| + |triCoeff b c k j * c| :=
          abs_add_three _ _ _
      _ ≤ (1 + |b| + |c|) ^ k + (1 + |b| + |c|) ^ k * |b| + (1 + |b| + |c|) ^ k * |c| := by
          rw [abs_mul, abs_mul]
          gcongr
      _ = (1 + |b| + |c|) ^ (k + 1) := by ring

/-- The new term of the numerator, without the factor `840 n + 197`. -/
def u (n : ℕ) : ℤ := (-1 : ℤ) ^ n * triCoeff 8 1 n n * triCoeff 5 (-5) n n ^ 2

theorem u_abs (n : ℕ) : |u n| ≤ 1210 ^ n := by
  have h1 : |triCoeff 8 1 n n| ≤ 10 ^ n := by simpa using triCoeff_abs 8 1 n n
  have h2 : |triCoeff 5 (-5) n n| ≤ 11 ^ n := by simpa using triCoeff_abs 5 (-5) n n
  unfold u
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc |triCoeff 8 1 n n| * |triCoeff 5 (-5) n n| ^ 2 ≤ 10 ^ n * (11 ^ n) ^ 2 := by gcongr
    _ = 1210 ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num

/-- The numerator, by its recurrence. -/
def S : ℕ → ℤ
  | 0 => 0
  | n + 1 => 2430 * S n + (840 * (n : ℤ) + 197) * u n

theorem sum_eq (n : ℕ) :
    ∑ k ∈ Finset.range n,
      ((840 * k + 197) * (-1 : ℤ) ^ k * 2430 ^ (n - 1 - k) * T k 8 1 * T k 5 (-5) ^ 2 : ℤ) = S n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [Finset.sum_range_succ, S, ← ih, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have e : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
      rw [e, pow_succ]
      ring
    · have e : n + 1 - 1 - n = 0 := by omega
      rw [e, pow_zero, T_eq, T_eq, u]
      ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem initial :
    (∀ n : Fin 9, 0 < n.val → 0 < S n.val) ∧ 9 * (1210 : ℤ) ^ 8 ≤ S 8 := by decide +kernel

theorem lower (n : ℕ) (hn : 8 ≤ n) : ((n : ℤ) + 1) * 1210 ^ n ≤ S n := by
  induction n, hn using Nat.le_induction with
  | base => simpa using initial.2
  | succ n hn ih =>
    have hu := (abs_le.mp (u_abs n)).1
    have hc : (0 : ℤ) ≤ 840 * (n : ℤ) + 197 := by positivity
    have hp : (0 : ℤ) < 1210 ^ n := by positivity
    have hn' : (8 : ℤ) ≤ n := by exact_mod_cast hn
    have h1 : (840 * (n : ℤ) + 197) * (-(1210 ^ n)) ≤ (840 * (n : ℤ) + 197) * u n :=
      mul_le_mul_of_nonneg_left hu hc
    have h2 : (0 : ℤ) < (380 * n - 187) * 1210 ^ n :=
      mul_pos (by linarith) hp
    rw [S, pow_succ]
    push_cast
    generalize (1210 : ℤ) ^ n = P at *
    linarith

theorem pos (n : ℕ) (hn : 1 ≤ n) : 0 < S n := by
  by_cases h : n < 9
  · exact initial.1 ⟨n, h⟩ hn
  · have := lower n (by omega)
    have hp : (0 : ℤ) < ((n : ℤ) + 1) * 1210 ^ n := by positivity
    linarith

end OMA.A329107H2

private theorem a329107_positive : OMA.R_oeis_a329107_R1.H2 := by
  intro n hn
  rw [OMA.A329107H2.sum_eq]
  exact OMA.A329107H2.pos n hn

theorem OMA.solution : type_of% @OMA.S_oeis_a329107.main := by
  exact OMA.R_oeis_a329107_R1.main A329107.h1 a329107_positive
