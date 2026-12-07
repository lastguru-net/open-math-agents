import OMAReductions.R_oeis_a376118_R1_H2_R1

/-!
Primality, assignment decoding and pattern coverage are checked in Lean.
The packet machinery adapts the A376118 length-17 certificates merged in
lefttosolve2/open-math-agents#180803. The packet data here are newly derived
from enumerating equality patterns and certified prime assignments.
-/

namespace CryptPrime

/-- Repeated squaring with a fixed recursion depth. The separate exponent bound is verified. -/
def powerMod (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % n
  | t+1, a, e =>
    if e = 0 then 1 % n else
    let b := powerMod n t (a*a % n) (e/2)
    if e % 2 = 0 then b else (a*b)%n

theorem powerMod_spec (n t a e : Nat) (h : e < 2^t) :
    ((powerMod n t a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  induction t generalizing a e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [powerMod, he, ZMod.natCast_mod]
  | succ t ih =>
    by_cases he : e = 0
    · simp [powerMod, he, ZMod.natCast_mod]
    rw [powerMod, if_neg he]
    have hd : e/2 < 2^t := by rw [pow_succ] at h; omega
    have ih' := ih (a*a%n) (e/2) hd
    rw [ZMod.natCast_mod, Nat.cast_mul, ← sq (a : ZMod n), ← pow_mul] at ih'
    split
    next even =>
      rw [ih', show 2*(e/2)=e by omega]
    next odd =>
      rw [ZMod.natCast_mod, Nat.cast_mul, ih', ← pow_succ',
        show 2*(e/2)+1=e by omega]

def residue (n a e : Nat) := powerMod n 80 a e % n

theorem residue_spec {n a e : Nat} (he : e < 2^80) :
    residue n a e = ((a : ZMod n)^e).val := by
  rw [← powerMod_spec n 80 a e he, ZMod.val_natCast]
  rfl

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def assignments : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (assignments k).flatMap fun t => (List.range 10).map fun a => a :: t

theorem in_assignments (ds : List Nat) (h : ∀ d ∈ ds, d < 10) : ds ∈ assignments ds.length := by
  induction ds with
  | nil => simp [assignments]
  | cons a t ih =>
    exact List.mem_flatMap.mpr ⟨t, ih (fun v hv => h v (by simp [hv])),
      List.mem_map.mpr ⟨a, List.mem_range.mpr (h a (by simp)), rfl⟩⟩

def value (key ds : List Nat) := Nat.ofDigits 10 (key.map (fun j => ds.getD j 0))

def choices (key : List Nat) (k : Nat) := ((assignments k).filter
    (fun ds => decide ds.Nodup)).map (value key)

def digit (p i : Nat) := (Nat.digits 10 p).getD i 0

theorem getD_is_get (xs : List Nat) (i : Nat) (h : i < xs.length) :
    xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem digit_lt (p i : Nat) (h : i < (Nat.digits 10 p).length) : digit p i < 10 := by
  rw [digit, getD_is_get _ _ h]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem h)

structure Models (p : Nat) (key reps : List Nat) : Prop where
  len : key.length = (Nat.digits 10 p).length
  reps_ok : ∀ j : Fin reps.length, reps[j.val] < key.length
  keys_ok : ∀ i : Fin key.length, key[i.val] < reps.length
  labels : ∀ i : Fin key.length, digit p i.val = digit p (reps.getD (key[i.val]) 0)
  distinct : (reps.map (digit p)).Nodup

instance (p : Nat) (key reps : List Nat) : Decidable (Models p key reps) :=
  decidable_of_iff' (key.length = (Nat.digits 10 p).length ∧
    (∀ j : Fin reps.length, reps[j.val] < key.length) ∧
    (∀ i : Fin key.length, key[i.val] < reps.length) ∧
    (∀ i : Fin key.length, digit p i.val = digit p (reps.getD (key[i.val]) 0)) ∧
    (reps.map (digit p)).Nodup) ⟨fun h => ⟨h.len, h.reps_ok, h.keys_ok, h.labels, h.distinct⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

theorem covers {p q : Nat} {key reps : List Nat} (m : Models p key reps) (same : SamePattern p q) :
    q ∈ choices key reps.length := by
  let ds := reps.map (digit q)
  have lq := m.len.trans same.1
  have digit_eq (i j : Nat) (hi : i < key.length) (hj : j < key.length) :
      digit p i = digit p j ↔ digit q i = digit q j :=
    same.2 i j (m.len ▸ hi) (m.len ▸ hj)
  have distinct : ds.Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have hi : i.val < reps.length := by simpa [ds] using i.isLt
    have hj : j.val < reps.length := by simpa [ds] using j.isLt
    have eq' : digit q (reps[i.val]) = digit q (reps[j.val]) := by simpa [ds] using eq
    have eqp := (digit_eq _ _ (m.reps_ok ⟨_,hi⟩) (m.reps_ok ⟨_,hj⟩)).mpr eq'
    have c := m.distinct.getElem_inj_iff (i := i.val) (j := j.val)
        (hi := by simpa using hi) (hj := by simpa using hj)
    exact Fin.ext (c.mp (by simpa using eqp))
  have all_digits : ∀ d ∈ ds, d < 10 := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
    exact digit_lt _ _ (lq ▸ m.reps_ok ⟨i,hi⟩)
  have belongs : ds ∈ assignments reps.length := by simpa [ds] using in_assignments ds all_digits
  apply List.mem_map.mpr
  refine ⟨ds, List.mem_filter.mpr ⟨belongs, by simpa using distinct⟩, ?_⟩
  rw [value, ← Nat.ofDigits_digits 10 q]
  congr 1
  apply List.ext_getElem (by simpa using lq)
  intro i hi hq
  have hx : i < key.length := by simpa using hi
  have hk : key[i] < reps.length := m.keys_ok ⟨i,hx⟩
  have hr : reps[key[i]] < key.length := m.reps_ok ⟨_,hk⟩
  have z := m.labels ⟨i,hx⟩
  rw [getD_is_get reps _ hk] at z
  have w := (digit_eq _ _ hx hr).mp z
  rw [digit, getD_is_get _ _ hq] at w
  simp only [List.getElem_map]
  rw [getD_is_get ds _ (by simpa [ds] using hk)]
  simpa only [ds, List.getElem_map] using w.symm

/-- The threshold discards only numbers shorter than the original digit pattern. -/
def boundedChoices (key : List Nat) (k : Nat) :=
  (choices key k).filter (fun q => decide (10^key.length ≤ 10*q))

def exclusions (p : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, d::ds => (x == p || (1 < d && d < x && x%d == 0)) && exclusions p xs ds
  | _, _ => false

theorem exclusion_sound {p q : Nat} (xs factors : List Nat) (ok : exclusions p xs factors = true)
    (mem : q ∈ xs) (prime : q.Prime) : q = p := by
  induction xs generalizing factors with
  | nil => simp at mem
  | cons x xs ih =>
    cases factors with
    | nil => simp [exclusions] at ok
    | cons d ds =>
      simp only [exclusions, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at ok
      rcases List.mem_cons.mp mem with rfl | ht
      · rcases ok.1 with h | ⟨⟨h1,h2⟩,h3⟩
        · exact h
        · rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
      · exact ih ds ok.2 ht

theorem term_of_cert {p : Nat} (key reps factors : List Nat) (hp : p.Prime)
    (pal : (Nat.digits 10 p).reverse = Nat.digits 10 p) (m : Models p key reps)
    (check : exclusions p (boundedChoices key reps.length) factors = true) : IsTerm p := by
  refine ⟨hp, pal, fun q hq same => ?_⟩
  apply exclusion_sound _ _ check _ hq
  apply List.mem_filter.mpr
  refine ⟨covers m same, ?_⟩
  simp only [decide_eq_true_eq]
  rw [m.len, same.1]
  exact Nat.base_pow_length_digits_le _ _ (by decide) hq.ne_zero

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def signature (w : List Nat) := w.map w.idxOf

def mirror (w : List Nat) := w ++ w.dropLast.reverse

theorem signature_append (w v : List Nat) (h : ∀ d ∈ v, d ∈ w) :
    signature (w++v) = signature w ++ v.map w.idxOf := by
  simp only [signature, List.map_append]
  congr 1
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem hx
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem (h x hx)

theorem sig_snoc (w : List Nat) (d : Nat) :
    signature (w++[d]) = signature w ++ [w.idxOf d] := by
  simp only [signature, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    exact fun x hx => List.idxOf_append_of_mem hx
  · by_cases h : d ∈ w
    · simp [List.idxOf_append,h]
    · simp [List.idxOf_append,h]

theorem sig_mirror (w : List Nat) : signature (mirror w) = mirror (signature w) := by
  unfold mirror
  rw [signature_append _ _ (fun _ h => List.dropLast_subset _ (List.mem_reverse.mp h))]
  simp [signature, List.map_reverse, List.dropLast_eq_take, List.map_take]

/-- The first position of a new symbol is the current length. A reused symbol
has the same first position as one of the preceding symbols. -/
def keysOf : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (keysOf k).flatMap fun t => (t.eraseDups ++ [k]).map fun j => t ++ [j]

theorem sig_covered (w : List Nat) : signature w ∈ keysOf w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [keysOf,signature]
  | append_singleton w d ih =>
    simp only [List.length_append, List.length_singleton, sig_snoc]
    apply List.mem_flatMap.mpr
    refine ⟨signature w,ih,List.mem_map.mpr ⟨w.idxOf d,?_,rfl⟩⟩
    by_cases h : d ∈ w
    · have m : w.idxOf d ∈ signature w := List.mem_map.mpr ⟨d,h,rfl⟩
      simp [m]
    · simp [List.idxOf_eq_length h]

/-- Palindromes are determined by the half-word through the middle digit.
The take/drop argument also appears in @mariebks's PR 172373. -/
theorem rebuild {w : List Nat} {h : Nat} (pal : w.reverse = w) (len : w.length = 2*h+1) :
    mirror (w.take (h+1)) = w := by
  have cut : (w.take (h+1)).dropLast = w.take h := by
    rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega), List.take_take]
    simp
  have rev : (w.take h).reverse = w.drop (h+1) := by
    rw [List.reverse_take,pal,len,show 2*h+1-h=h+1 by omega]
  rw [mirror,cut,rev,List.take_append_drop]

theorem odd_key {p h : Nat} (term : IsTerm p) (len : (Nat.digits 10 p).length = 2*h+1) :
    ∃ t ∈ keysOf (h+1), signature (Nat.digits 10 p) = mirror t := by
  let half := (Nat.digits 10 p).take (h+1)
  have size : half.length=h+1 := by simp [half,List.length_take,len]; omega
  refine ⟨signature half,size ▸ sig_covered half,?_⟩
  rw [← sig_mirror,rebuild term.2.1 len]

theorem same_of_sig {p q : Nat} (eq : signature (Nat.digits 10 p) = signature (Nat.digits 10 q)) :
    SamePattern p q := by
  let u := Nat.digits 10 p
  let v := Nat.digits 10 q
  have e : signature u = signature v := eq
  have l : u.length=v.length := by simpa [signature] using congrArg List.length e
  refine ⟨l,?_⟩
  intro i j hi hj
  have labels (k : Nat) (h : k < u.length) :
      u.idxOf (u.getD k 0) = v.idxOf (v.getD k 0) := by
    have vlt : k<v.length := l ▸ h
    have x := congrArg (fun xs : List Nat => xs.getD k 0) e
    change (signature u).getD k 0 = (signature v).getD k 0 at x
    rw [getD_is_get _ _ (show k < (signature u).length by simpa [signature] using h),
        getD_is_get _ _ (show k < (signature v).length by simpa [signature] using vlt)] at x
    simpa only [signature, List.getElem_map, getD_is_get _ _ h, getD_is_get _ _ vlt] using x
  have hu : u.getD i 0 ∈ u := by rw [getD_is_get _ _ hi]; exact List.getElem_mem hi
  have hv : v.getD i 0 ∈ v := by rw [getD_is_get _ _ (l ▸ hi)]; exact List.getElem_mem _
  change u.getD i 0 = u.getD j 0 ↔ v.getD i 0 = v.getD j 0
  rw [← List.idxOf_inj hu,← List.idxOf_inj hv,labels i hi,labels j hj]

end CryptPrime

namespace CryptPrime
open OMA.S_oeis_a376118

def children (k : Nat) (t : List Nat) := (t.eraseDups ++ [k]).map fun j => t++[j]

def extensions : Nat → Nat → List Nat → List (List Nat)
  | _, 0, t => [t]
  | k, d+1, t => (children k t).flatMap (extensions (k+1) d)

theorem extensions_end (k d : Nat) (t : List Nat) :
    (extensions k d t).flatMap (children (k+d)) = extensions k (d+1) t := by
  induction d generalizing k t with
  | zero => simp [extensions]
  | succ d ih =>
    change ((children k t).flatMap (extensions (k+1) d)).flatMap (children (k+(d+1))) =
      (children k t).flatMap (extensions (k+1) (d+1))
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro s _
    rw [show k+(d+1) = (k+1)+d by omega]
    exact ih (k+1) s

theorem decomposeKeys (k r : Nat) : keysOf (k+r) = (keysOf k).flatMap (extensions k r) := by
  induction r with
  | zero => simp [extensions]
  | succ r ih =>
    change (keysOf (k+r)).flatMap (children (k+r)) = _
    rw [ih,List.flatMap_assoc]
    apply List.flatMap_congr
    intro t _
    exact extensions_end k r t

def Captures (keys : List (List Nat)) (hits : List Nat) :=
  ∀ t ∈ keys, ∀ p : Nat, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits

theorem fullFromPrefixes {k r h : Nat} {hits : List Nat} (hcount : h+1 = k+r)
    (allKeys : ∀ pre ∈ keysOf k, Captures (extensions k r pre) hits)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*h+1) : p ∈ hits := by
  obtain ⟨t,ht,hs⟩ := odd_key hp hl
  rw [hcount,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  exact allKeys pre hm t he p hp hs

end CryptPrime

namespace CryptPrime

/-- Check the orders for all omitted prime factors, reusing the powers shared by successive checks. -/
def orderChain (n : Nat) : List Nat → Nat → Bool
  | [],b => b%n == 1
  | q::qs,b => residue n b qs.prod != 1 && orderChain n qs (residue n b q)

theorem residue_cast {n a e : Nat} (h : e<2^80) :
    ((residue n a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  rw [residue,ZMod.natCast_mod,powerMod_spec _ _ _ _ h]

theorem orderChain_sound {n : Nat} (pos : 1<n) (qs : List Nat) (b : Nat)
    (factors : ∀ q ∈ qs, 0<q ∧ q<2^80) (size : qs.prod < 2^80) (ok : orderChain n qs b = true) :
    (b : ZMod n)^qs.prod = 1 ∧ ∀ q ∈ qs, (b : ZMod n)^(qs.prod / q) ≠ 1 := by
  let : NeZero n := ⟨by omega⟩
  induction qs generalizing b with
  | nil =>
    have h : b%n=1 := by simpa [orderChain] using ok
    constructor
    · simp only [List.prod_nil,pow_one]
      apply ZMod.val_injective
      rw [ZMod.val_natCast,h,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos]
    · simp
  | cons q qs ih =>
    have qok := factors q (by simp)
    have small : qs.prod<2^80 := by
      rw [List.prod_cons] at size
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ qok.1) size
    simp only [orderChain,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨full,except⟩ := ih (residue n b q) (fun r hr => factors r (by simp [hr])) small ok.2
    rw [residue_cast qok.2,← pow_mul] at full
    constructor
    · simpa [List.prod_cons] using full
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | htail
      · simp only [List.prod_cons,Nat.mul_div_cancel_left _ qok.1]
        intro bad
        have ev := congrArg ZMod.val bad
        rw [← residue_spec small,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos] at ev
        exact ok.1 ev
      · have no := except k htail
        rw [residue_cast qok.2,← pow_mul] at no
        simpa only [List.prod_cons,Nat.mul_div_assoc q (List.dvd_prod htail)] using no

def fusedTest (n a : Nat) (fs : List Nat) :=
  let ds := fs.eraseDups.reverse
  let exp := (n-1)/ds.prod
  decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
  decide (0<ds.prod ∧ ds.prod<2^80 ∧ exp<2^80) && exp*ds.prod == n-1 &&
  ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a exp)

theorem fusedPrime (n a : Nat) (fs : List Nat) (pr : ∀ q ∈ fs, Nat.Prime q)
    (ok : fusedTest n a fs = true) : n.Prime := by
  let ds := fs.eraseDups.reverse
  let e := (n-1)/ds.prod
  change (decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
    decide (0<ds.prod ∧ ds.prod<2^80 ∧ e<2^80) && e*ds.prod == n-1 &&
    ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a e)) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨pos,_⟩,prod⟩,⟨_,sb,eb⟩⟩,product⟩,dsb⟩,chain⟩ := ok
  obtain ⟨all,proper⟩ := orderChain_sound pos ds (residue n a e)
    (fun q h => of_decide_eq_true (List.all_eq_true.mp dsb q h)) sb chain
  rw [residue_cast eb,← pow_mul,product] at all
  apply lucas_primality n (a : ZMod n) all
  intro q hq dv
  have mem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun v hv => Nat.prime_iff.mp (pr v hv)) (prod.symm ▸ dv)
  have md : q ∈ ds := by simpa [ds] using mem
  have bad := proper q md
  rw [residue_cast eb,← pow_mul] at bad
  rw [← product,Nat.mul_div_assoc e (List.dvd_prod md)]
  exact bad

end CryptPrime

namespace CryptPrime.Stream

/-- A generator is encoded as its predecessor with an Elias gamma code. -/
def gamma (bits : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (1,bits)
  | fuel+1, z => if (bits / 2^z) % 2 = 1 then
      (2^z + (bits / 2^(z+1)) % 2^z, bits / 2^(2*z+1))
    else gamma bits fuel (z+1)

/-- Return multiplicity and remaining cofactor. A fixed fuel also handles malformed input. -/
def strip (p : Nat) : Nat → Nat → Nat × Nat
  | 0,n => (0,n)
  | fuel+1,n => if n > 0 && p > 1 && n%p == 0 then
      let (e,r) := strip p fuel (n/p)
      (e+1,r)
    else (0,n)

def peelSmallAux : List Nat → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | p::ps,n,acc => if n=1 then (acc.reverse,1) else
    let (e,q) := strip p 80 n
    peelSmallAux ps q (List.replicate e p ++ acc)



def peelBig : Nat → Nat → Nat → List Nat × Nat
  | 0,n,b => (if n=1 then [] else [n],b)
  | fuel+1,n,b =>
    if n ≤ 1 then ([],b) else
    if b%2=0 then ([n],b/2) else
      let radix := 2^((n.log2+2)/2)
      let p := (b/2) % radix
      let (e,r) := strip p 80 n
      let (fs,bits) := peelBig fuel r (b/(2*radix))
      (List.replicate e p ++ fs,bits)

structure Verified (n : Nat) where
  rest : Nat
  prime : n.Prime

structure VerifiedFactors (fs : List Nat) where
  rest : Nat
  primes : ∀ q ∈ fs, Nat.Prime q

def collect (check : (n : Nat) → Nat → Option (Verified n)) :
    (fs : List Nat) → Nat → Option (VerifiedFactors fs)
  | [],b => some ⟨b,by simp⟩
  | x::xs,b => do
    let v ← check x b
    let vs ← collect check xs v.rest
    return ⟨vs.rest, fun q h => (List.mem_cons.mp h).elim (fun he => he ▸ v.prime) (vs.primes q)⟩

/-- Try exactly the potential divisors 2 through the integer square root. -/
def noDivisors (n : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | count+1,d => n%d != 0 && noDivisors n count (d+1)

theorem noDivisors_sound {n d k count : Nat} (ok : noDivisors n count d = true)
    (lo : d ≤ k) (hi : k < d+count) : ¬ k ∣ n := by
  induction count generalizing d with
  | zero => omega
  | succ count ih =>
    simp only [noDivisors,Bool.and_eq_true,bne_iff_ne] at ok
    by_cases eq : k=d
    · subst k
      exact fun h => ok.1 (Nat.mod_eq_zero_of_dvd h)
    · exact ih ok.2 (by omega) (by omega)

def smallPrime (n : Nat) := decide (2 ≤ n) && noDivisors n (n.sqrt-1) 2

theorem smallPrime_sound {n : Nat} (ok : smallPrime n = true) : n.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨ok.1,fun k lower upper => noDivisors_sound ok.2 lower (by omega)⟩


abbrev Trial := List (Nat × List Nat)

def groupedPeel : Trial → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | (product,ps)::more,n,acc =>
    if n=1 then (acc.reverse,1) else
    if n.gcd product = 1 then groupedPeel more n acc else
    let pair := peelSmallAux ps n []
    groupedPeel more pair.2 (pair.1.reverse ++ acc)

def firstPrimesProduct : Nat := 0x168e8fa52c7b0274ddc9a7b6bb14fb2437b91638cb25161bd004ef43565b5231faf88e13ab885ae0e7c20fc96ba3be15436f03d1602

set_option maxRecDepth 10000 in
private theorem firstDivisors : ∀ i : Fin 317, Nat.Prime i.val → i.val ∣ firstPrimesProduct := by
  decide +kernel

def quickSmall (n : Nat) := if n≤316 then smallPrime n else decide (2≤n ∧ n≤100000 ∧ n.gcd firstPrimesProduct=1)

theorem quickSmall_sound {n : Nat} (ok : quickSmall n = true) : n.Prime := by
  unfold quickSmall at ok
  split at ok
  next => exact smallPrime_sound ok
  next =>
    obtain ⟨low,high,unit⟩ := of_decide_eq_true ok
    by_contra bad
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have sqbound := Nat.minFac_sq_le_self (by omega : 0<n) bad
    have small : n.minFac < 317 := by
      by_contra! big
      have both := Nat.mul_le_mul big big
      rw [sq] at sqbound
      omega
    have divides := firstDivisors ⟨n.minFac,small⟩ hp
    have d := Nat.dvd_gcd (Nat.minFac_dvd n) divides
    rw [unit] at d
    have e := Nat.dvd_one.mp d
    have h := hp.one_lt
    omega
def verify (trial : Trial) (base : Nat) : Nat → (n : Nat) → Nat → Option (Verified n)
  | 0,_,_ => none
  | fuel+1,n,bits =>
    if n ≤ base then
      if h : quickSmall n = true then some ⟨bits,quickSmall_sound h⟩ else none
    else Id.run do
      let (v,b) := gamma bits 16 0
      let a := v+1
      let (small,r) := groupedPeel trial (n-1) []
      let (large,tail) := peelBig 32 r b
      let fs := small++large
      match collect (verify trial base fuel) fs.eraseDups tail with
      | none => return none
      | some vs =>
        if ok : fusedTest n a fs = true then
          return some ⟨vs.rest, fusedPrime n a fs (fun q hq =>
            vs.primes q (by simpa using hq)) ok⟩
        else return none

/-- Any successful witness is a proof of actual primality. -/
theorem witnessed {trial : Trial} {base fuel n bits : Nat}
    (ok : (verify trial base fuel n bits).isSome = true) : n.Prime :=
  ((verify trial base fuel n bits).get ok).prime

end CryptPrime.Stream


namespace CompactPainting

def profile (w : List Nat) := w.map w.idxOf

theorem index_map (x : Nat) (w : List Nat) (f : Nat → Nat)
    (inject : ∀ y ∈ w, f y = f x → y = x) : (w.map f).idxOf (f x) = w.idxOf x := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases h : a=x
    · subst a; simp
    · have ne : f a ≠ f x := fun e => h (inject a (by simp) e)
      have rest := ih (fun y hy => inject y (by simp [hy]))
      simp [List.idxOf_cons,ne,h,rest]

theorem profile_map (w : List Nat) (f : Nat → Nat)
    (inj : ∀ x ∈ w, ∀ y ∈ w, f x=f y → x=y) : profile (w.map f) = profile w := by
  simp only [profile,List.map_map]
  apply List.map_congr_left
  intro x hx
  exact index_map x w f (fun y hy => inj y hy x hx)

theorem renumber (w : List Nat) : profile (w.map w.eraseDups.idxOf) = profile w :=
  profile_map w _ fun x hx y _ h => (List.idxOf_inj (by simpa using hx : x ∈ w.eraseDups)).mp h

def painted (key ds : List Nat) := key.map (fun j => ds.getD j 0)

def check (key ds : List Nat) :=
  let w := painted key ds
  decide ds.Nodup && key.all (fun i => i < ds.length) && w.all (fun d => d < 10) && w.getLastD 0 != 0

theorem correct (key ds : List Nat) (ok : check key ds = true) :
    profile (Nat.digits 10 (Nat.ofDigits 10 (painted key ds))) = profile key := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨nd,indices⟩,bounds⟩,last⟩ := ok
  have digits := Nat.digits_ofDigits 10 (by decide) (painted key ds)
    (fun v hv => of_decide_eq_true (List.all_eq_true.mp bounds v hv)) (fun hn => by
      simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn, Option.getD_some] using last)
  rw [digits]
  apply profile_map
  intro x hx y hy e
  have ix : x < ds.length := of_decide_eq_true (List.all_eq_true.mp indices x hx)
  have iy : y < ds.length := of_decide_eq_true (List.all_eq_true.mp indices y hy)
  change ds.getD x 0 = ds.getD y 0 at e
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy, Option.getD_some] at e
  exact nd.getElem_inj_iff.mp e

end CompactPainting

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def rice (b : Nat) : Nat → Nat → Nat × Nat
  | 0,q => let (v,tail) := gamma b 32 0; (q*16+v-1,tail)
  | fuel+1,q => if b%2=0 then (q*16+(b/2)%16,b/32) else rice (b/2) fuel (q+1)

def symbols (t : List Nat) := t.map t.eraseDups.idxOf
def scanKey (t : List Nat) := mirror (symbols t)
def positions (t : List Nat) := t.eraseDups.map t.idxOf

def assignment (k rank : Nat) := ((List.range k).foldl (fun state j =>
  let ds := state.1
  let r := state.2
  let b := (9-j).factorial / (10-k).factorial
  let pool := if j=0 then [1,3,7,9] else (List.range 10).filter (fun a => !(ds.contains a))
  (ds++[pool.getD (r/b) 0],r%b)) (([] : List Nat),rank)).1

def fromRank (t : List Nat) (r : Nat) := value (scanKey t) (assignment t.eraseDups.length r)
def seed (t : List Nat) := value (scanKey t) ((List.range t.eraseDups.length).map (·+1))

def forward : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range 10).flatMap (fun a => (forward k).map fun ds => a::ds)

theorem forward_mem {k : Nat} {ds : List Nat} (h : ds ∈ assignments k) : ds ∈ forward k := by
  induction k generalizing ds with
  | zero => exact h
  | succ k ih =>
    obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨t,ih ht,rfl⟩⟩

def forwardChoices (key : List Nat) (k : Nat) :=
  (((forward k).filter (fun ds => decide ds.Nodup)).map (value key)).filter
    (fun n => decide (10^key.length ≤ 10*n))

theorem forward_covers {p q : Nat} {key reps : List Nat} (m : Models p key reps)
    (same : SamePattern p q) (hp : q.Prime) : q ∈ forwardChoices key reps.length := by
  obtain ⟨ds,hd,eval⟩ := List.mem_map.mp (covers m same)
  obtain ⟨hd,distinct⟩ := List.mem_filter.mp hd
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨ds,List.mem_filter.mpr ⟨forward_mem hd,distinct⟩,eval⟩,?_⟩
  simp only [decide_eq_true_eq]
  rw [m.len,same.1]
  exact Nat.base_pow_length_digits_le _ _ (by decide) hp.ne_zero

def divisorOK (n d : Nat) := decide (1<d ∧ d<n ∧ n%d=0)

theorem divisor_composite {n d : Nat} (ok : divisorOK n d = true) : ¬n.Prime := by
  intro hp
  obtain ⟨a,b,c⟩ := of_decide_eq_true (p := 1<d ∧ d<n ∧ n%d=0) ok
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero c) with e | e <;> omega

def smallFactors : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def scan (exception : Nat) : List Nat → Nat → Option Nat
  | [],b => some b
  | x::xs,b =>
    if x==exception || smallFactors.any (divisorOK x) then scan exception xs b else
      let g := gamma b 80 0
      if divisorOK x g.1 then scan exception xs g.2 else none

theorem scan_sound {p q b rest : Nat} (xs : List Nat) (ok : scan p xs b = some rest)
    (mem : q ∈ xs) (hp : q.Prime) : q=p := by
  induction xs generalizing b with
  | nil => simp at mem
  | cons a as ih =>
    rw [scan] at ok
    split at ok
    next h =>
      rcases List.mem_cons.mp mem with rfl | ht
      · simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
        rcases h with he | ⟨d,_,hd⟩
        · exact he
        · exact (divisor_composite hd hp).elim
      · exact ih ok ht
    next =>
      dsimp only at ok
      split at ok
      next h =>
        rcases List.mem_cons.mp mem with rfl | ht
        · exact (divisor_composite h hp).elim
        · exact ih ok ht
      next => contradiction

def gcdOfWeights (t : List Nat) := (List.range t.eraseDups.length).foldl (fun g j =>
  Nat.gcd g (Nat.ofDigits 10 ((scanKey t).map fun v => if v=j then 1 else 0))) 0

structure RowProof (t : List Nat) where
  rest : Nat
  hits : List Nat
  upper : ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits
  lower : ∀ p ∈ hits, IsTerm p

def absent {t : List Nat} (rest : Nat)
    (no : ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → False) : RowProof t :=
  ⟨rest,[],fun p h s => (no p h s).elim,by simp⟩

def one {t : List Nat} (n rest : Nat) (hn : IsTerm n) (sig : signature (Nat.digits 10 n) = mirror t) :
    RowProof t :=
  ⟨rest,[n],fun p hp hz => List.mem_singleton.mpr
    ((hp.2.2 n hn.1 (same_of_sig (hz.trans sig.symm))).symm),
    fun p h => List.mem_singleton.mp h ▸ hn⟩

def twice {t : List Nat} (a b rest : Nat) (ha : a.Prime) (hb : b.Prime)
    (sa : signature (Nat.digits 10 a)=mirror t) (sb : signature (Nat.digits 10 b)=mirror t)
    (ne : a ≠ b) : RowProof t :=
  absent rest (fun p hp h => ne ((hp.2.2 a ha (same_of_sig (h.trans sa.symm))).trans
    (hp.2.2 b hb (same_of_sig (h.trans sb.symm))).symm))

end CryptPrime.Stream

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def emptyRow (t : List Nat) (bits : Nat) : Option (RowProof t) :=
  let a := seed t
  let key := scanKey t
  let reps := positions t
  let xs := forwardChoices key reps.length
  if h : Models a key reps ∧ signature (Nat.digits 10 a) = mirror t then
    let d := gcdOfWeights t
    if 1<d && d<10^(key.length-1) then
      if hok : xs.all (fun n => divisorOK n d) = true then
        some (absent bits (fun n hn hs => divisor_composite
          (List.all_eq_true.mp hok n (forward_covers h.1 (same_of_sig (h.2.trans hs.symm)) hn.1)) hn.1))
      else none
    else match run : scan 0 xs bits with
      | none => none
      | some next => some (absent next (fun n hn hs => hn.1.ne_zero (scan_sound xs run
          (forward_covers h.1 (same_of_sig (h.2.trans hs.symm)) hn.1) hn.1)))
  else none

def singleRow (t : List Nat) (a : Nat) (pr : Verified a) : Option (RowProof t) :=
  let key := scanKey t
  let reps := positions t
  let xs := forwardChoices key reps.length
  if h : Models a key reps ∧ signature (Nat.digits 10 a) = mirror t ∧
      (Nat.digits 10 a).reverse = Nat.digits 10 a then
    match run : scan a xs pr.rest with
    | none => none
    | some next => some (one a next ⟨pr.prime,h.2.2,fun q hq same =>
        scan_sound xs run (forward_covers h.1 same hq) hq⟩ h.2.1)
  else none


def rankValid (t : List Nat) (r : Nat) := CompactPainting.check (scanKey t) (assignment t.eraseDups.length r)

theorem rankShape {t : List Nat} {r : Nat} (canonical : signature t=t) (valid : rankValid t r = true) :
    signature (Nat.digits 10 (fromRank t r)) = mirror t := by
  have z := CompactPainting.correct _ _ valid
  change signature (Nat.digits 10 (fromRank t r)) = signature (scanKey t) at z
  have renames := CompactPainting.renumber t
  change signature (symbols t) = signature t at renames
  rw [z,scanKey,sig_mirror,renames,canonical]

def row (trial : Trial) (t : List Nat) (bits : Nat) : Option (RowProof t) :=
  let tag := bits%4
  let tail := bits/4
  if tag=0 then emptyRow t tail else
  let r₁ := rice tail 7 0
  let a := fromRank t r₁.1
  match verify trial 100000 64 a r₁.2 with
  | none => none
  | some pr =>
    if tag=1 then singleRow t a pr else
    if tag=2 then
      let r₂ := rice pr.rest 7 0
      let b := fromRank t (r₁.1+1+r₂.1)
      match verify trial 100000 64 b r₂.2 with
      | none => none
      | some qr =>
        if h : a≠b ∧ signature t=t ∧ rankValid t r₁.1 = true ∧ rankValid t (r₁.1+1+r₂.1) = true
        then some (twice a b qr.rest pr.prime qr.prime (rankShape h.2.1 h.2.2.1)
          (rankShape h.2.1 h.2.2.2) h.1) else none
    else none

structure BlockProof (keys : List (List Nat)) where
  rest : Nat
  hits : List Nat
  upper : ∀ t ∈ keys, ∀ p, IsTerm p → signature (Nat.digits 10 p) = mirror t → p ∈ hits
  lower : ∀ p ∈ hits, IsTerm p

def addRow {t ts} (r : RowProof t) (tail : BlockProof ts) : BlockProof (t::ts) :=
  ⟨tail.rest,r.hits++tail.hits,
   fun s hs p hp sig => (List.mem_cons.mp hs).elim
     (fun e => List.mem_append_left _ (r.upper p hp (e ▸ sig)))
     (fun m => List.mem_append_right _ (tail.upper s m p hp sig)),
   fun p hm => (List.mem_append.mp hm).elim (r.lower p) (tail.lower p)⟩

def runRows (trial : Trial) : (ts : List (List Nat)) → Nat → Option (BlockProof ts)
  | [],b => some ⟨b,[],by simp,by simp⟩
  | t::ts,b => do
    let r ← row trial t b
    let rest ← runRows trial ts r.rest
    return addRow r rest

end CryptPrime.Stream


namespace CryptPrime.Stream
open OMA.S_oeis_a376118

def boundedFrame (trial : Trial) (ts : List (List Nat)) (answers : List Nat) (bits : Nat) :=
  match runRows trial ts bits with
  | none => false
  | some r => r.hits.all (fun n => answers.contains n) && r.rest==0

theorem boundedFrame_sound {trial : Trial} {keys : List (List Nat)} {ans : List Nat} {b : Nat}
    (h : boundedFrame trial keys ans b = true) : Captures keys ans := by
  unfold boundedFrame at h
  cases z : runRows trial keys b with
  | none => simp [z] at h
  | some r =>
    rw [z] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    intro t ht p hp eq
    simpa using List.all_eq_true.mp h.1 p (r.upper t ht p hp eq)

def checkGroup (trial : Trial) (answers : List Nat) (width : Nat) : List Nat → List (List Nat) → Bool
  | [],ts => ts.isEmpty
  | b::bs,ts => boundedFrame trial (ts.take width) answers b &&
      checkGroup trial answers width bs (ts.drop width)

theorem checkGroup_sound {trial : Trial} {answers : List Nat} {width : Nat} (bs : List Nat) (ts : List (List Nat))
    (ok : checkGroup trial answers width bs ts = true) : Captures ts answers := by
  induction bs generalizing ts with
  | nil =>
    have empty : ts=[] := by simpa [checkGroup] using ok
    subst ts
    intro t impossible
    simp at impossible
  | cons b bs ih =>
    simp only [checkGroup,Bool.and_eq_true] at ok
    intro t ht p hp he
    have hmem : t ∈ ts.take width ++ ts.drop width := by simpa only [List.take_append_drop] using ht
    rcases List.mem_append.mp hmem with m | m
    · exact boundedFrame_sound ok.1 t m p hp he
    · exact ih (ts.drop width) ok.2 t m p hp he

def readPrefix : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,b => if b ≤ 1 then [] else b%8 :: readPrefix k (b/8)

abbrev Entry := Nat × List Nat

def goodEntry (trial : Trial) (answers : List Nat) (cut depth width : Nat) (e : Entry) :=
  checkGroup trial answers width e.2 (extensions cut depth (readPrefix 10 e.1))

theorem prefixCoverage {trial : Trial} {answers : List Nat} {cut depth width j : Nat}
    (eqLen : j+1=cut+depth) (rows : List Entry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = keysOf cut)
    (all : ∀ e ∈ rows, goodEntry trial answers cut depth width e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1) : p ∈ answers := by
  apply fullFromPrefixes eqLen _ hp hl
  intro pre hpre
  rw [← complete] at hpre
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hpre
  exact checkGroup_sound _ _ (all e he)

theorem goodAppend {α : Type} {f : α → Bool} {xs ys : List α}
    (l : ∀ x ∈ xs, f x = true) (r : ∀ x ∈ ys, f x = true) :
    ∀ x ∈ xs++ys, f x = true := fun x h => (List.mem_append.mp h).elim (l x) (r x)

def lowerCheck (trial : Trial) (n bits : Nat) :=
  let ds := Nat.digits 10 n
  let key := signature (ds.take ((ds.length+1)/2))
  match row trial key bits with
  | none => false
  | some r => r.hits.contains n

theorem lowerCheck_sound {trial : Trial} {n bits : Nat} (ok : lowerCheck trial n bits = true) :
    IsTerm n := by
  let ds := Nat.digits 10 n
  let key := signature (ds.take ((ds.length+1)/2))
  change (match row trial key bits with | none => false | some r => r.hits.contains n) = true at ok
  cases z : row trial key bits with
  | none => simp [z] at ok
  | some r =>
    rw [z] at ok
    exact r.lower n (by simpa using ok)

end CryptPrime.Stream

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

theorem signature_card (w : List Nat) : (signature w).toFinset.card = w.toFinset.card := by
  classical
  have setEq : (signature w).toFinset = w.toFinset.image w.idxOf := by
    ext v
    simp [signature]
  rw [setEq]
  apply Finset.card_image_of_injOn
  intro x hx y _ eq
  exact (List.idxOf_inj (by simpa using hx : x ∈ w)).mp eq

theorem mirror_set (w : List Nat) : (mirror w).toFinset = w.toFinset := by
  ext x
  simp only [mirror,List.mem_toFinset,List.mem_append,List.mem_reverse]
  exact ⟨fun h => h.elim id (fun m => List.dropLast_subset w m),Or.inl⟩

theorem symbolsCount {p : Nat} {t : List Nat} (h : signature (Nat.digits 10 p) = mirror t) :
    (Nat.digits 10 p).toFinset.card = t.toFinset.card := by
  rw [← signature_card,h,mirror_set]

def selectGroup (trial : Trial) (answers : List Nat) (mode : Nat → Bool)
    (cut depth width : Nat) (e : Entry) :=
  checkGroup trial answers width e.2
    ((extensions cut depth (readPrefix 10 e.1)).filter (fun t => mode t.toFinset.card))

theorem selectedPrefixCoverage {trial : Trial} {answers : List Nat} {cut depth width j : Nat} {mode : Nat → Bool}
    (eqLen : j+1=cut+depth) (rows : List Entry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = keysOf cut)
    (all : ∀ e ∈ rows, selectGroup trial answers mode cut depth width e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1)
    (selected : mode (Nat.digits 10 p).toFinset.card = true) : p ∈ answers := by
  obtain ⟨t,ht,sig⟩ := odd_key hp hl
  rw [eqLen,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  rw [← complete] at hm
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hm
  have ok := checkGroup_sound _ _ (all e mem)
  have belongs : t ∈ (extensions cut depth (readPrefix 10 e.1)).filter (fun w => mode w.toFinset.card) :=
    List.mem_filter.mpr ⟨he,symbolsCount sig ▸ selected⟩
  exact ok t belongs p hp sig

end CryptPrime.Stream


namespace CryptPrime
open OMA.S_oeis_a376118

theorem prefix_subset {k d : Nat} {pre t : List Nat} (h : t ∈ extensions k d pre) :
    pre ⊆ t := by
  induction d generalizing k pre with
  | zero =>
    simp only [extensions, List.mem_singleton] at h
    exact h.symm ▸ (fun _ hx => hx)
  | succ d ih =>
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact fun _ hx => ih he (List.mem_append_left _ hx)

theorem keys_length {k : Nat} {pre : List Nat} (hp : pre ∈ keysOf k) : pre.length = k := by
  induction k generalizing pre with
  | zero => simpa [keysOf] using hp
  | succ k ih =>
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    simp [ih ht]

theorem take_extension {k d : ℕ} {pre t : List ℕ} (h : t ∈ extensions k d pre)
    (hk : pre.length = k) : t.take k = pre := by
  induction d generalizing k pre with
  | zero =>
    simp only [extensions, List.mem_singleton] at h
    subst t
    simp [← hk]
  | succ d ih =>
    obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    have hlen : (pre++[a]).length = k+1 := by simp [hk]
    have z := congrArg (List.take k) (ih he hlen)
    simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k), ← hk] using z

theorem sig_take (w : List Nat) (k : ℕ) : signature (w.take k) = (signature w).take k := by
  change (w.take k).map (w.take k).idxOf = (w.map w.idxOf).take k
  rw [← List.map_take]
  apply List.map_congr_left
  intro a ha
  have he : w.idxOf a = (w.take k).idxOf a := by
    conv_lhs => rw [← List.take_append_drop k w]
    exact List.idxOf_append_of_mem ha
  exact he.symm

theorem half_prefix {p j k : ℕ} {pre t : List ℕ} (hkey : signature (Nat.digits 10 p) = mirror t)
    (ht : t ∈ extensions k j pre) (hk : pre.length = k) (hkt : k ≤ t.length) :
    signature ((Nat.digits 10 p).take k) = pre := by
  rw [sig_take, hkey, mirror, List.take_append_of_le_length hkt, take_extension ht hk]

end CryptPrime

namespace CryptPrime.Stream
open OMA.S_oeis_a376118

theorem prefixCoverageOn {trial : Trial} {answers : List Nat} {cut depth width j : Nat}
    {mode : Nat → Bool} {prefMode : List Nat → Bool} (eqLen : j+1=cut+depth)
    (rows : List Entry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = (keysOf cut).filter prefMode)
    (all : ∀ e ∈ rows, selectGroup trial answers mode cut depth width e = true)
    {p : Nat} (hp : IsTerm p) (hl : (Nat.digits 10 p).length=2*j+1)
    (selected : mode (Nat.digits 10 p).toFinset.card = true)
    (usePrefix : ∀ pre ∈ keysOf cut, ∀ t ∈ extensions cut depth pre,
      signature (Nat.digits 10 p) = mirror t → prefMode pre = true) : p ∈ answers := by
  obtain ⟨t,ht,sig⟩ := odd_key hp hl
  rw [eqLen,decomposeKeys] at ht
  obtain ⟨pre,hm,he⟩ := List.mem_flatMap.mp ht
  have hmem : pre ∈ (keysOf cut).filter prefMode :=
    List.mem_filter.mpr ⟨hm,usePrefix pre hm t he sig⟩
  rw [← complete] at hmem
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hmem
  have ok := checkGroup_sound _ _ (all e mem)
  have belongs : t ∈ (extensions cut depth (readPrefix 10 e.1)).filter (fun w => mode w.toFinset.card) :=
    List.mem_filter.mpr ⟨he,symbolsCount sig ▸ selected⟩
  exact ok t belongs p hp sig

theorem eleven : IsTerm 11 := by
  refine ⟨by decide, by decide, fun q hq same => ?_⟩
  have len : (Nat.digits 10 q).length = 2 := same.1.symm.trans (by decide)
  have eq := (same.2 0 1 (by decide) (by decide)).mp (by decide)
  have pal : (Nat.digits 10 q).reverse = Nat.digits 10 q := by
    obtain ⟨a,b,ab⟩ := List.length_eq_two.mp len
    rw [ab] at eq ⊢
    have hab : a = b := by simpa using eq
    subst b
    rfl
  obtain h | h := hq.eq_one_or_self_of_dvd _
    (Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq pal) (by rw [len]; decide))
  · omega
  · exact h.symm

end CryptPrime.Stream

namespace CryptPrime.PacketNew
open CryptPrime.Stream OMA.S_oeis_a376118
def trial : Trial := [(0x1c443f2f861d29c3a,[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]),(0xcbadfa429cce372785e4e53da7,[59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),(0x8667de4dc3a6791d5260ea82afd883,[137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]),(0x18fff02e26261079121f13b5d127efec9,[227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]),(0xfb3a2e2b7a912ba638bcd1ad63e3cf6ad1,[313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409]),(0x2b36d26a9127100a6890fc77c9925f85d953,[419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503]),(0x50b7f3ca2087c69c20ac11fbf32ef6e4e1153,[509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613]),(0x3efcd084e667c855f19eb5c6c8ea119a7b2189,[617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719]),(0x307f14315d45758412383e07ae6cf15b045d01d,[727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]),(0x18d9c0f87c89b6c258071aa0760b134a7883db05,[829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941]),(0xaa45e363633ab2c42083,[947,953,967,971,977,983,991,997])]
def answers : List ℕ := [11,11141414111,11999199911,13111311131,1110110110111,1141411141411,1611116111161,3113113113113,3222223222223,3533355533353,7444477744447,7767777777677,7887787877887,7999979799997,9494994994949,9779999999779,118818181818811,131133131331131,944499494994449,10000010101000001,10110010001001101,10111000000011101,11010001010001011,11111141414111111,11114111411141111,11114144144141111,11114444444441111,11131333333313111,11141441414414111,11144144144144111,11171717171717111,11551155555115511,11616611611661611,11818818881881811,11911199199111911,13111133133111131,13113311311331131,13331131313113331,14141411111414141,15155151515155151,15551511111515551,15555111511155551,16116666166661161,16661666666616661,16666661116666661,16666661616666661,16666666666666661,19191191119119191,19911119191111991,19919191919191991,31131133333113113,31133111111133113,31311131113111313,31313331113331313,32232322322323223,33113133133131133,33222223332222233,33338338883383333,33443444344434433,34443343334334443,34443434343434443,37773377777337773,71117177177171117,71117777777771117,71771711111717717,72277277777277227,72772777277727727,73737773737773737,74444747774744447,77117171117171177,77474477777447477,77711117771111777,77722277777222777,77727227772272777,77877887778877877,77878788888787877,78777777877777787,78788778787788787,91199119991199119,94999944444999949,95559559595595559,98889999899998889,98898988888989889,98898999899989889,98989888988898989,99222929992922299,99292222922229299,99449949494994499,99599955555999599,99799779797799799,99988888888888999,99998899899889999,1001011111111101001,1001100110110011001,1010011000001100101,1011001000001001101,1011100010100011101,1011111110111111101,1111111111111111111,1111116616166111111,1111118888888111111,1111141114111411111,1111151151511511111,1111191111111911111,1111414141414141111,1111811881881181111,1111888881888881111,1112111121211112111,1113131113111313111,1114141444441414111,1115115111115115111,1119911911191199111,1144141111111414411,1144444411144444411,1161661666661661611,1177111177711117711,1177111717171117711,1181118181818111811,1181188818188811811,1181888811188881811,1191919919199191911,1211211211121121121,1212222212122222121,1222122211122212221,1222221212121222221,1311313333333131131,1313133113113313131,1313331313131333131,1331111333331111331,1331131133311311331,1333133131313313331,1333311133311133331,1333331333331333331,1333333313133333331,1411114144414111141,1411411414141141141,1411411441441141141,1441441414141441441,1444411441441144441,1515515551555155151,1551551551551551551,1611166166616611161,1661111661661111661,1666666666666666661,1711117771777111171,1771111717171111771,1777117111117117771,1777177777777717771,1811181181811811181,1811881818181881181,1881181111111811881,1881881118111881881,1991919119119191991,3113313113113133113,3131333131313331313,3222323323233232223,3232332223222332323,3323223233323223233,3323232223222323233,3333733377733373333,3344344343434434433,3344444333334444433,3355333335333335533,3355353553553535533,3355553533353555533,3383338333338333833,3433333434343333343,3433334333334333343,3433343443443433343,3433443433343443343,3434443444443444343,3443433334333343443,3535535355535355353,3535553333333555353,3553353335333533553,3555533353533355553,3733777777777773373,3773373777773733773,3773777737377773773,3777377377737737773,7222227727277222227,7222277277727722227,7222722272722272227,7337377737377737337,7337733337333377337,7373377377737733737,7444474447444744447,7447744444444477447,7447747477747477447,7447777747477777447,7474747774777474747,7477444477744447747,7477744477744477747,7575577575757755757,7577575777775757757,7666667667667666667,7677776666666777767,7711717771777171177,7722777222227772277,7727272722272727277,7737337777777337377,7737777337337777377,7747444447444447477,7755775775775775577,7757757555557577577,7766677777777766677,7772772727272772777,7773733373733373777,7774744477744474777,7774747744477474777,7775555555555555777,7777333777773337777,7777373337333737777,7777666676766667777,7777772727272777777,7778888778778888777,7779997799977999777,7788777877787778877,7788877878787788877,7788878877788788877,7888787888887878887,7977777997997777797,7997777779777777997,9191991919191991919,9292222229222222929,9292922292922292929,9292922929292292929,9299999299929999929,9449994499944999449,9449999999999999449,9494994994994994949,9888989988899898889,9911119919199111199,9944944499944494499,9944994499944994499,9955955999995595599,9977979777779797799,9989989898989899899,9989989999999899899,9994494444444944999,9998899999999988999,9998988989898898999,9999191191911919999,9999191999991919999,9999222929292229999,9999229999999229999,9999888998998889999,9999999889889999999,9999999992999999999]

def c1mode (k : ℕ) : Bool := decide (k ≤ 2)
def c1pref (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
def c1valid := selectGroup trial answers c1mode 1 0 4
theorem c1good (xs : List Entry) (h : xs.all c1valid = true := by
  simp only [List.all_cons,List.all_nil,c1valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c1valid e = true := List.all_eq_true.mp h
abbrev c1g0 : List Entry := [(8,[0xa])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c1g0ok : ∀ e ∈ c1g0, c1valid e = true := c1good c1g0
def c1rows : List Entry := c1g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c1cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 1)
    (selected : c1mode (Nat.digits 10 p).toFinset.card = true)
    : p ∈ answers := by
  apply prefixCoverageOn (j:=0) (cut:=1) (depth:=0) (width:=4)
    (prefMode:=c1pref) (by decide) c1rows (by decide +kernel) c1g0ok hp hl selected
  intro pre _ t ht htSig
  apply of_decide_eq_true at selected
  apply decide_eq_true
  have part : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset ht (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card part).trans (symbolsCount htSig ▸ selected)

def c2mode (k : ℕ) : Bool := decide (k ≤ 2)
def c2pref (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
def c2valid := selectGroup trial answers c2mode 2 0 4
theorem c2good (xs : List Entry) (h : xs.all c2valid = true := by
  simp only [List.all_cons,List.all_nil,c2valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c2valid e = true := List.all_eq_true.mp h
abbrev c2g0 : List Entry := [(64,[0x0]),(72,[0x102])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c2g0ok : ∀ e ∈ c2g0, c2valid e = true := c2good c2g0
def c2rows : List Entry := c2g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c2cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 3)
    (selected : c2mode (Nat.digits 10 p).toFinset.card = true)
    : p ∈ answers := by
  apply prefixCoverageOn (j:=1) (cut:=2) (depth:=0) (width:=4)
    (prefMode:=c2pref) (by decide) c2rows (by decide +kernel) c2g0ok hp hl selected
  intro pre _ t ht htSig
  apply of_decide_eq_true at selected
  apply decide_eq_true
  have part : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset ht (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card part).trans (symbolsCount htSig ▸ selected)

def c3mode (k : ℕ) : Bool := decide (k ≤ 2)
def c3pref (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
def c3valid := selectGroup trial answers c3mode 3 0 4
theorem c3good (xs : List Entry) (h : xs.all c3valid = true := by
  simp only [List.all_cons,List.all_nil,c3valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c3valid e = true := List.all_eq_true.mp h
abbrev c3g0 : List Entry := [(512,[0x0]),(640,[0x12]),(520,[0x33a]),(584,[0x112])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3g0ok : ∀ e ∈ c3g0, c3valid e = true := c3good c3g0
def c3rows : List Entry := c3g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 5)
    (selected : c3mode (Nat.digits 10 p).toFinset.card = true)
    : p ∈ answers := by
  apply prefixCoverageOn (j:=2) (cut:=3) (depth:=0) (width:=4)
    (prefMode:=c3pref) (by decide) c3rows (by decide +kernel) c3g0ok hp hl selected
  intro pre _ t ht htSig
  apply of_decide_eq_true at selected
  apply decide_eq_true
  have part : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset ht (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card part).trans (symbolsCount htSig ▸ selected)

def c4mode (k : ℕ) : Bool := decide (k ≤ 2)
def c4pref (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
def c4valid := selectGroup trial answers c4mode 4 0 4
theorem c4good (xs : List Entry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4g0 : List Entry := [(4096,[0x1be00]),(5632,[0x2211a]),(4224,[0x40162]),(5248,[0x44d132]),(4104,[0x80892])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g0ok : ∀ e ∈ c4g0, c4valid e = true := c4good c4g0
abbrev c4g1 : List Entry := [(4616,[0x206680a]),(4168,[0x2848a]),(4680,[0x260092])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g1ok : ∀ e ∈ c4g1, c4valid e = true := c4good c4g1
def c4rows : List Entry := (c4g0 ++ c4g1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 7)
    (selected : c4mode (Nat.digits 10 p).toFinset.card = true)
    : p ∈ answers := by
  apply prefixCoverageOn (j:=3) (cut:=4) (depth:=0) (width:=4)
    (prefMode:=c4pref) (by decide) c4rows (by decide +kernel) (goodAppend c4g0ok c4g1ok) hp hl selected
  intro pre _ t ht htSig
  apply of_decide_eq_true at selected
  apply decide_eq_true
  have part : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset ht (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card part).trans (symbolsCount htSig ▸ selected)

def c5mode (k : ℕ) : Bool := decide (k ≤ 2)
def c5pref (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
def c5valid := selectGroup trial answers c5mode 5 0 4
theorem c5good (xs : List Entry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5g0 : List Entry := [(32768,[0x0]),(49152,[0x48480343a]),(34304,[0x143102]),(46592,[0x0]),(32896,[0x2082])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g0ok : ∀ e ∈ c5g0, c5valid e = true := c5good c5g0
abbrev c5g1 : List Entry := [(41088,[0x0]),(33920,[0x1528a]),(42112,[0x1464d2]),(32776,[0x14010a]),(36872,[0x0])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g1ok : ∀ e ∈ c5g1, c5valid e = true := c5good c5g1
abbrev c5g2 : List Entry := [(33288,[0x2208da]),(37384,[0x943412]),(32840,[0x888902]),(36936,[0x4115a]),(33352,[0x0])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g2ok : ∀ e ∈ c5g2, c5valid e = true := c5good c5g2
abbrev c5g3 : List Entry := [(37448,[0x9400303a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g3ok : ∀ e ∈ c5g3, c5valid e = true := c5good c5g3
def c5rows : List Entry := ((c5g0 ++ c5g1) ++ (c5g2 ++ c5g3))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 9)
    (selected : c5mode (Nat.digits 10 p).toFinset.card = true)
    : p ∈ answers := by
  apply prefixCoverageOn (j:=4) (cut:=5) (depth:=0) (width:=4)
    (prefMode:=c5pref) (by decide) c5rows (by decide +kernel) (goodAppend (goodAppend c5g0ok c5g1ok) (goodAppend c5g2ok c5g3ok)) hp hl selected
  intro pre _ t ht htSig
  apply of_decide_eq_true at selected
  apply decide_eq_true
  have part : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset ht (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card part).trans (symbolsCount htSig ▸ selected)

def c6mode (k : ℕ) : Bool := decide (k ≤ 2)
def c6pref (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
def c6valid := selectGroup trial answers c6mode 6 0 4
theorem c6good (xs : List Entry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6g0 : List Entry := [(262144,[0x29230000]),(425984,[0x24648486]),(278528,[0x6021fd22]),(409600,[0x148120384e432]),(263680,[0xa1429122])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g0ok : ∀ e ∈ c6g0, c6valid e = true := c6good c6g0
abbrev c6g1 : List Entry := [(361984,[0x9d6000f7012c029b00070a19]),(275968,[0x2a3221442]),(374272,[0x11122]),(262272,[0x24a2a622]),(327808,[0x2a85818236])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g1ok : ∀ e ∈ c6g1, c6valid e = true := c6good c6g1
abbrev c6g2 : List Entry := [(270464,[0x3082aa]),(336000,[0x80a46d6261a]),(263296,[0x2850a42]),(328832,[0x288e493a]),(271488,[0x8de000243b8000292bf80000b83000df001d803170015e00ae020ff0d1041])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g2ok : ∀ e ∈ c6g2, c6valid e = true := c6good c6g2
abbrev c6g3 : List Entry := [(337024,[0xac89236]),(262152,[0xc269a]),(294920,[0x1cdc004f001700291]),(266248,[0x3c6ee292]),(299016,[0x141044f93ba])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g3ok : ∀ e ∈ c6g3, c6valid e = true := c6good c6g3
abbrev c6g4 : List Entry := [(262664,[0x24a8892]),(295432,[0x21240a]),(266760,[0x1024d256]),(299528,[0x1411ca4142]),(262216,[0x120285d2a96a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g4ok : ∀ e ∈ c6g4, c6valid e = true := c6good c6g4
abbrev c6g5 : List Entry := [(294984,[0x205c3fc1480324d52]),(266312,[0x8335c1205bdd3a]),(299080,[0x84812e2]),(262728,[0x44888b612]),(295496,[0xa0353f2296a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g5ok : ∀ e ∈ c6g5, c6valid e = true := c6good c6g5
abbrev c6g6 : List Entry := [(266824,[0x5060a]),(299592,[0xa05088a786466])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g6ok : ∀ e ∈ c6g6, c6valid e = true := c6good c6g6
def c6rows : List Entry := ((c6g0 ++ (c6g1 ++ c6g2)) ++ ((c6g3 ++ c6g4) ++ (c6g5 ++ c6g6)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 11)
    (selected : c6mode (Nat.digits 10 p).toFinset.card = true)
    : p ∈ answers := by
  apply prefixCoverageOn (j:=5) (cut:=6) (depth:=0) (width:=4)
    (prefMode:=c6pref) (by decide) c6rows (by decide +kernel) (goodAppend (goodAppend c6g0ok (goodAppend c6g1ok c6g2ok)) (goodAppend (goodAppend c6g3ok c6g4ok) (goodAppend c6g5ok c6g6ok))) hp hl selected
  intro pre _ t ht htSig
  apply of_decide_eq_true at selected
  apply decide_eq_true
  have part : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset ht (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card part).trans (symbolsCount htSig ▸ selected)

def c7mode (k : ℕ) : Bool := decide (k ≤ 2)
def c7pref (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
def c7valid := selectGroup trial answers c7mode 7 0 4
theorem c7good (xs : List Entry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List Entry := [(2097152,[0x0]),(3670016,[0x80c15b27109f53a3a]),(2260992,[0x102417452c812]),(3571712,[0x1888293a]),(2113536,[0x2200227f47a91a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List Entry := [(3162112,[0x3f6019bd3000030ccb00000a378000]),(2244608,[0x1058029c05831980000b1960002780078017801701a1800]),(3293184,[0x6348064ae42a]),(2098688,[0x226ad84106fed402]),(2885120,[0x980f780353a670000003b00091c5c000001b800a88901])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List Entry := [(2196992,[0x2314312805341a96]),(2983424,[0x42116a88a2a]),(2110976,[0x96c1c320b061a]),(2897408,[0x7ebd14e0fd7ea]),(2209280,[0x10b64f1e99d42])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List Entry := [(2995712,[0x954900edba3a]),(2097280,[0x8b0097580001e010b00fdaf00003300e2b8001cc02d8003e8300000460c585]),(2621568,[0x1966c000046580007602770058c00]),(2162816,[0x4dfcf2211a]),(2687104,[0x430882288d412])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List Entry := [(2105472,[0x250b8000c5980037e003b803c5300041e780007a4b6c000004d5ba19]),(2629760,[0x24401c8de4482]),(2171008,[0x1842f000067c015c000ef0000db0ac00005c7e00048f000]),(2695296,[0xa9bfa00891a]),(2098304,[0xc2115558af9a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List Entry := [(2622592,[0x881356e428e7cc0303d412]),(2163840,[0x5210c2882]),(2688128,[0x884a4a22]),(2106496,[0x5882]),(2630784,[0x14111044d5bea])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List Entry := [(2172032,[0x33ce31a21412]),(2696320,[0x183020b1361d442]),(2097160,[0x901eb392]),(2359304,[0x16e013c055e0057031f801d7004ca1b0000097002f0022429]),(2129928,[0x8709a104f1356ec22])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List Entry := [(2392072,[0x8ae0042c00560155802679600012b70003cd300003b8004eb8e00000269]),(2101256,[0x964f480962]),(2363400,[0x4884a42]),(2134024,[0x84a6e80a21422]),(2396168,[0x227108a22])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List Entry := [(2097672,[0x22c08fa]),(2359816,[0x1acdc41f00000000087000ac06639e00006112c00012e60005c02a737800002225bac7f5]),(2130440,[0xe0e0c0000451f0000078010780010330001be00]),(2392584,[0x50a000655c8c43e7e861a]),(2101768,[0x80a02112])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List Entry := [(2363912,[0x1097298fa]),(2134536,[0x89c26a]),(2396680,[0x38b8018bd6e0000296007d98000]),(2097224,[0xb800818002ac0089c01358016e01365e0003e2c1c00006f8600072f18000102fc00023b00124d]),(2359368,[0x44c672f50a10329e92])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List Entry := [(2129992,[0xf23700002980b80000ab8031af0007d3800c600b600888273e495]),(2392136,[0x1300ce00f91800024b8003f80867000087cb000000fbd80000]),(2101320,[0xa65c0217e60130622]),(2363464,[0x1208267c80a43f7bc7d6]),(2134088,[0x980f7008d7000b7e001bc004fc00438f0002951])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List Entry := [(2396232,[0x1740021892]),(2097736,[0x5e50e7ac000000152de700000b602938009cc380006aa6000cbec0004e560000]),(2359880,[0x504a126f7a52]),(2130504,[0x5736017f7817a8d2fa]),(2392648,[0x6edf800039803f80ae04f00])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List Entry := [(2101832,[0x360103c0079d5700001d566000010c0003c000f8000e02f10e0001772e0000cdc001d69805c8e465]),(2363976,[0x37058000c238000bc05ce003e4fc060000006300360111a5]),(2134600,[0x318171801af003380c066000570f00014600a022bb3259]),(2396744,[0xa9980311d22aa])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
def c7rows : List Entry := (((c7g0 ++ (c7g1 ++ c7g2)) ++ (c7g3 ++ (c7g4 ++ c7g5))) ++ ((c7g6 ++ (c7g7 ++ c7g8)) ++ ((c7g9 ++ c7g10) ++ (c7g11 ++ c7g12))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    : p ∈ answers := by
  apply prefixCoverageOn (j:=6) (cut:=7) (depth:=0) (width:=4)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c7g0ok (goodAppend c7g1ok c7g2ok)) (goodAppend c7g3ok (goodAppend c7g4ok c7g5ok))) (goodAppend (goodAppend c7g6ok (goodAppend c7g7ok c7g8ok)) (goodAppend (goodAppend c7g9ok c7g10ok) (goodAppend c7g11ok c7g12ok)))) hp hl selected
  intro pre _ t ht htSig
  apply of_decide_eq_true at selected
  apply decide_eq_true
  have part : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset ht (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card part).trans (symbolsCount htSig ▸ selected)

def c8mode (k : ℕ) : Bool := decide (k ≤ 2)
def c8pref (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
def c8valid := selectGroup trial answers c8mode 7 1 4
theorem c8good (xs : List Entry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List Entry := [(2097152,[0x280d5c728212888]),(3670016,[0x21864f421e2f4a0a]),(2260992,[0x24a080870b04406]),(3571712,[0x803d156c4240f4bbd42a]),(2113536,[0x1142800315d1a30401d38706])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List Entry := [(3162112,[0x8914128508007e3fa]),(2244608,[0x1023fc85084c244e1da62169efa02]),(3293184,[0x2453500341d8e8]),(2098688,[0xaa84a409bd60021cffa]),(2885120,[0x196027ae2d6b0000000276273c0000012e000a6002d814780066000e005025f8ec303a47622])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List Entry := [(2196992,[0x2860a622]),(2983424,[0x94282692c5bdc18]),(2110976,[0x28389bbb28a42]),(2897408,[0x424df9400811bba2888]),(2209280,[0x12a03a08015cf4e8])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List Entry := [(2995712,[0x14217eab58460001ad3e2]),(2097280,[0x141013142350c9245a]),(2621568,[0x24941280549d8c17ff8022f6a4227ec0a]),(2162816,[0x84194f8682bad3baa2300ffda02a0c2a]),(2687104,[0xa61d4922144f48])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List Entry := [(2105472,[0x4c16c6be22306b0d7752380ddf0016f004290b000010b00fe03f8018e003dc028e013c0258071a9e0000e78001d613000000]),(2629760,[0x220206a73c948]),(2171008,[0xa0a06dbc988]),(2695296,[0x2402e19ea212eb6000b2bd2]),(2098304,[0x9c004277432108125d44e9472cd80385b252])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List Entry := [(2622592,[0x65f3213810024539108]),(2163840,[0x582c000c78000b8003bcd600000eb3c0006780285800e5270001ef003370004243f4e4]),(2688128,[0x20c7bb042088a]),(2106496,[0x8453f8b227d2428]),(2630784,[0x2702024fbc406])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List Entry := [(2172032,[0x5092e688a]),(2696320,[0x823d412a8]),(2097160,[0x213d411250582a]),(2359304,[0x53df411a42dc4f211268dc8ea07c1f63a]),(2129928,[0x2841014c00540ec3288580a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List Entry := [(2392072,[0x4028e711d44408]),(2101256,[0x20a31a100a0e1ef452]),(2363400,[0x11b7060068ffe0801338f5108]),(2134024,[0x3df393000000130063300092d64c00000cef8002580b338003dac006929998000008d801844]),(2396168,[0x1035a6a112d87ba])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List Entry := [(2097672,[0x101c4ba4d474f60a0a8906463be62208ce83ba]),(2359816,[0x6405fc5800cab8885de408]),(2130440,[0x4140d64b502453488]),(2392584,[0xfe6300350ea102829d12]),(2101768,[0x9172ecd9c491018])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List Entry := [(2363912,[0x249540af6ba2a]),(2134536,[0x5003cf1aa290682a]),(2396680,[0x47cc2021184490598d4840156792c2102]),(2097224,[0x44b661c088ef2d86ad44000bc6d7116a]),(2359368,[0xa0c3177deca2400812f88])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List Entry := [(2129992,[0x3144889808]),(2392136,[0x413b320b423968cd3a]),(2101320,[0x89fc08914e28]),(2363464,[0x280758d22408942a]),(2134088,[0x90d0f591392])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List Entry := [(2396232,[0x22d0c8f21118a8]),(2097736,[0x46f00042207d80000021b9bb0000018ce001a46b560000003b005f809edb000031c009603a960000]),(2359880,[0x4b3800c6bc000a5800477d0c000006b6006198001ae0053f0008c60029c0358032eb80004f011d48e0000063ecec000002091da282f5]),(2130504,[0xb574a400320cc0a]),(2392648,[0x1356894492294a08ae9dd46])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List Entry := [(2101832,[0x10059b773413a]),(2363976,[0x84528a2250300080fd106080815392]),(2134600,[0x10018216cb72eabdec228]),(2396744,[0x909564223c69e8e8])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
def c8rows : List Entry := (((c8g0 ++ (c8g1 ++ c8g2)) ++ (c8g3 ++ (c8g4 ++ c8g5))) ++ ((c8g6 ++ (c8g7 ++ c8g8)) ++ ((c8g9 ++ c8g10) ++ (c8g11 ++ c8g12))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    : p ∈ answers := by
  apply prefixCoverageOn (j:=7) (cut:=7) (depth:=1) (width:=4)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c8g0ok (goodAppend c8g1ok c8g2ok)) (goodAppend c8g3ok (goodAppend c8g4ok c8g5ok))) (goodAppend (goodAppend c8g6ok (goodAppend c8g7ok c8g8ok)) (goodAppend (goodAppend c8g9ok c8g10ok) (goodAppend c8g11ok c8g12ok)))) hp hl selected
  intro pre _ t ht htSig
  apply of_decide_eq_true at selected
  apply decide_eq_true
  have part : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset ht (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card part).trans (symbolsCount htSig ▸ selected)

def c9mode (k : ℕ) : Bool := decide (k ≤ 2)
def c9pref (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
def c9valid := selectGroup trial answers c9mode 7 2 4
theorem c9good (xs : List Entry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List Entry := [(2097152,[0x27d6037ee56249a2d0d0001c3b50e85660005602b4c0066f0023c006139600000830010074a320850282437ce55c00000]),(3670016,[0x2b92844403917e9e6280422bfd5f22fe00003153ad600000022c002cfc298000004b01340ac95b840ca20206c75648a7553001919fd2]),(2260992,[0xa140003f5cb48d033fd08c115997512a201b37d01011288427a99a834880001b1721ddfa608e2]),(3571712,[0xa140e64ec000302e10f488000407a8344400a5fa09049e594051403f5ea0800bb7cc1910b25bb840c0a0941a]),(2113536,[0x6d60001300183000f8c0074a0cc00000a3f0005adc0001b804d60040015a7c80a800060d74f2222085aa12e9a6000000e3803f780044004f1e8651000044435029208201b1d67d2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List Entry := [(3162112,[0x1c1180022bc780001c60156be3e0000005c60001ce00160170000f860005bb00019c01ea6bf0000017bc0009e0107d26c0000012c01fc059eb00024026bcf20ca80a8ccba093bbc910a3c0014bc002bb0000d759800000aac107600000011ec0051e340b800000022e000d3000]),(2244608,[0x1529b4099084a8c88d8e01d09d04814af080a0e360004cc0160e0008618000ee7f0000194f0b0000025800fb600025a18000779a80041f6d86d20017ffb244042dd486]),(3293184,[0x2738002929b8000052f00047003b8006600fbc94cc000000455c00742dd0ca040fda18988a44ac480242afa8c881973a19240042cd422]),(2098688,[0x47ef4001c72ea08a8100478b581aa4400fb5e48282a78b00056cc86624113df000531c204300cbb600099b90a9242708463c98d0a]),(2885120,[0x2200482cf51d444c8422862411a2ea110db7b049227d2869075eac0041f4e8498262])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List Entry := [(2196992,[0x425380b5960001ed71280306c8a36a385bff0000001fbdcd8000000ec00444a28c5463e8bda84cab6a8bfc74cb4010e3612]),(2983424,[0x60cc001825af000004b0129603628451160611893c0537f92233700114f00095c009b1ac0000018025c02f18005bf0008b009e0137050c000001412419f8f5c000140e7800027b3600013c047004058001e56001d913c1b8000000153219b800fe57a45]),(2110976,[0x2a0d0ccb51c9073ed1022378000b3f69f8000000cf0f8000155800398065803d85a5600000008c220ce6c7dc01440893d41a218800ab5d210b403a1a]),(2897408,[0x20088b217928344ae11e7800000037ee438000001b002b58003cb08600000e301a7300051801ab0009543340707bbec10800549d20c92850483b2b001f8ec22]),(2209280,[0x6700758015b4f800000f8c00007f0000760e00008e0263300066c00bc012ae96c0000009601a60020db5d18a528894aecab704986011e01e48b000079d8c0000ce000f0010900c91c3a45])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List Entry := [(2995712,[0x2118017e0325f0004a7001fe013c0d380776960000670017cc600002211b503071f06216502488002d9d612501fe4afc8655299e6000000971b000073c0019b0e00000fe015ea600011e022870006dc1600002235]),(2097280,[0xc30264869cc41657341d50022c750431555025921800118e85207e8aa2382096aa990c50208ba]),(2621568,[0x1ef00c7019600bc02374b00003d38019c600007e0012c0c1807ec026b0024e004c05f7fb0000f3fa034c5be000009e003f8088c005e537700000070073ed26021049820797190ca0811b29400002f9d1041012c36000a31a06]),(2162816,[0x33c02b9800914a300000a88f18000007ecc000399380017700e3c001fe1e4d08ba2084a18c5130d0f77a44a4a18d2]),(2687104,[0x8001176b00820d50775109b03b0032dab91164598000949e96218007f003b5b000099804b009601d700224000d4b689b8fc007cf162c000000d600a1c00305781800000231146d800000011000368f95])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List Entry := [(2105472,[0x12800093b890900888b9a241724406d5383e050015155a7625461e12c08240e940d63e88b412]),(2629760,[0x4f01f1c8cc00000dcc014ec00078035807b79f00000a230009604ee00420034ef2ab0a925003106840629e05ee619200367c7547601038a380000064cffc00000e6ec0000f00db6005b00]),(2171008,[0xabe436000000380967000008f9bc00000080c005660031814c960000947e5004f3bbb94006a55ee9266ee98601c6c00e43af0000178c00bff001307af800002580a2a903719dea9248f00005de00394c003380f7e28f000000a6af800006600d004f7e001906465]),(2695296,[0x6207c2ee61430fe8001e87d2ff33758000001ec019c004f00070f36be00000002b0015360006380044c0017ce000e600047f3800001f5b9f1800000088a85982adfd5da2300000b697ee00000037c0148b00005c05b008a061c80b1db00a503eb321a3218358010974c6]),(2098304,[0x20b9c8a60000e3f2625281490248092160009eb92488281b35158085800b8030b1c9e0000003aec000fac004aef8c000036bf0007f00])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List Entry := [(2622592,[0x12c010b80159800c4c0075c01bf9af000006973180000a3c3cb90a10a0007e190cbf9d2403183e0005c08b80000759f8000b3f60001ae4e0000b478004b00ac0018980007f00920211ac7fa91806d31bac30d820e70842]),(2163840,[0x48ac000f8798000066c004f00372c000e61ff800004cae0009600ee0051001e43b91aa8c100101101a0322fb464c4f000002403c600001cec00ebcc0012856c0000653000a4e000a2ee722f452184815d41a221508986]),(2688128,[0x176e84824225a04aaf4e0000002ee48c000000f80035001800001d86c818000001cf00e09630000189c4ae0000005b003f40180000112e000104c24a401aae56a04208066b768126401ef89e446803c27a32]),(2106496,[0x22b0001c58001d8065aec000105800b30055a850e00000028487cc74e882f0c3be8448a8a47ecf2248848000af3cd3a0971400b2970842]),(2630784,[0xa021000642bd935fc0ae00ac0230c004b12c0000de013c6002fc014820fcad02b4f22166eab7444ce013da42e000000877c000a59380004c78005b00cf803d9073000005ce0055e000892c0494e9d5])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List Entry := [(2172032,[0x24080848a8000ca7ba3a9c001ef008b6b0bc000000a0e380001856dae000001d7003b008d8002580124ff0000d4c01b43b800019c00a006b991552a89f8a48ed2f33a28840001fdf4c6]),(2696320,[0x160333fda8a4f3f24e007e547546ab6801be6788bd9c020ccc0ad024321a61d22dcc00d455c000051800df02700000026b0005ef000cb001ab60004269f259]),(2097160,[0x69b800c9804f0103005017b2b0000000a4086f80000003700b18030c00f2ee000018000c24f2e850157037c059771800009180491eb800009e00c0800c6fbb2b430093bf890024ee40a]),(2359304,[0x6f629f000000028ef9ad80000002d80b601fa358000041e000129ec0000280ff642000cdfff52bc01c6c0032c0076006130006f80c60098e0006b00608e2c014ff9155c004a037800003f80eb004f0116b03000005b0156c00881c00173a53800000560c0004b00254ba846244833adc882]),(2129928,[0x100d67c006277f24087055f9a4535d3e000000138abc000032600548018b3e6a1200517cc1d2800c89800103f559000960d6a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List Entry := [(2392072,[0x17b002f296d600000091e003ac0258045120222b800335c003135d4600000017008e01579700006d3f00027805911600000ce019600270d41204200243f448452147c785e9a]),(2101256,[0xc2800219cd6a41400bbfa52d3a16707c774886000d12300001ccfc00029600bb1600025802d800de016300bde0010bec848b4928226542b2]),(2363400,[0xad7895c0000000d960011f780004f8d0b0000007c30015c946000026f30002c1800491c000200d0cdcd7aa2f00005b6b8000e301cf7800186001a60009e0ee0000015d30000bcae0005db4f8000023e3e00000b800467b800010601469d9e000000c30031e00206180002bc002605e403d881356e882]),(2134024,[0xd4180008e00574538000013ee0004503530010d017211d00151564c47deb80001fc0201bea7c00000005c038e0096034bc4ec000000d1c007f01600204344491240008d066405407320720000392f36]),(2396168,[0x254017b1cfa2ccff3110d3c000770025888a6000000b590e00004f00bc6b00005a7a700003180c46001424c514ef300109938000056008f56be000000ef7000d129800006bf78000008116ee8049a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List Entry := [(2097672,[0xbaf0000fb2c0000c5ac0002d89c00015c07f94b0000087e000ec02143fa0944470004180025806e5195ef000000001c00861c000015670000080537f4ab404c360044572520488635b000185f644032299115560e3ad6]),(2359816,[0x380836005dc00ac033f800ae06a300217c0012c02580250a44244282888613501e7e84491bc01f4c0067a788c000000f600afb000ba7f80002a41]),(2130440,[0x9e019f002c600511360000368c0077170001af5ac00000d77a001ae8b21842000d9dc80c45f8000bc03ce87800000123a5e000000587cb1e0000002cc01e5800ce00bf88b600000080c00469de0000024c180001ea6bc000052dddc799]),(2392584,[0x47ead80113f2189424dbaed8000be78000457b80000ef803608c69b000000019c9600001323d80000184006e7fa6d9f70001f00287001fda2c7e0000000e600285ab00001c321eb0000007665427c0000003026001122a1b000000fdc00272e1f8000001c0b8000531800361c0000c00]),(2101768,[0x3010fec5125908d48f4053a5eb80000013002c8527800000142c001f5d473c000000200631f9511400be5d6888050bc9a650000a5bf04c384d9900b92])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List Entry := [(2363912,[0x4c0697b3000031816ab0008300c8e001f0c0003380013e0c0395f212411a6406d9c00474933e0000002159c0005380de0000004b6e0000659800b4b3000106007363c00002011a76428424028bbc8a0021e740e]),(2134536,[0x3c00af6e0003380afd9d7000000300c0006b0050206000013c04b00a3006b014f000001035b7aa24404ee001157487426a1f80034c000518002e6b800009003be6000491e8a922]),(2396680,[0x220841399df02665c4010e83f24212392ffb00a410862a671e0094bfc8020043fed08003e1f310310010a39a]),(2097224,[0x577a009513000083fd22490a88eaafb2336a6007b8018930e000002f008218000f6004c1cbf180000002c77800060a0c142088094bc800043c649089f98d420009a066102b2e88009d85f06]),(2359368,[0x2580b916770a0c59684c48bde8d00ce7f60a465b8c88231540b14708288002e8cc12])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List Entry := [(2129992,[0x190be00482f22212290727b4096810500b5d52908215bec444bc434d8006bcc969f4b0000f1d8000a7000b80300000537e0001bc0049800435e6c3f80000000214e652c00000028467c000014500d23e000000002c8e60c545]),(2392136,[0x6816c0002b7f5638000001634ab800002581a6e003f601442000ba9f5468903211f99049ba1f0013c3cd84240085fa1270952ffa3450b0600002fc05380a12e00045806b0122ae700000de1d6ee0000003e9814e00000030b60003dc00028a2c0000050c4123b574c5]),(2101320,[0x2a033d03702095ce00106e91430c912bad7b1912f80013000fe180000ed70c00005a4c78000057824c60000002fec30000099717e000000332536000002580a200ab3d1b4ccce00016c0f5a1f80000033000fe6000bf6e7e000000023000303c000]),(2363464,[0x8e0073e005700bf06000034b00003c17c00000fc3000100d506000907d0dbe7c006a300142c009e05079c00014600450c000df0044812ce130027aed8b0000007f016e01be02dbc0012a1e000096012e9b00001584400051b32841488620e8a]),(2134088,[0x744f700000d823000033e002b002ec00f78063758000ce2f000012d60004e07f7000000c818002e073f6000001be98600000ac034ab118000007cce0000d1f70000175e0000300088a001ed6af88a30359c8cca18033e0111c0032edf00000785e00014d4e6000014e00bc03f8003ec1b0000009700bee15c7c0000000670028c0094151])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List Entry := [(2396232,[0x8a3e1471408110b7acae8a94000f77608f26c0369e888ce010adc0003601cc0000100180027700169fe38000003b830005fa70000a0f9b8000002e00bc02433758000009e029e2c0000]),(2097736,[0x8b01eeb000cddc000b6002d80073006f097000002840011a7a368800a3df12d0b7c000c2c002780d3018d046e00000318050d007641cd1b7dc009f0001c030ac001d2ed9c0000051c0100257f35]),(2359880,[0x101803f818a99d67000000081f3230000012c04b502f0000007b1c00090220314e5bf91557081865299062d1780b19e0004470012739dc0000005a9e7980000005c2ed8000071b5eec000000423c96f001465ec227c8e00037ab700001c74f8000020ee9e0000069807ce0041600bf01fc076d7b000010920e000837e1]),(2130504,[0x4267ed11044e946333c013a905e000001b3275800003ce016c0d398003f33000269bfbb000000152e0007b80237e00071c008b8c000df01570a3e78000bb9f0001be001bec59800000153dc000338046c0258044c50153d9df35471b0001dfe0037c01a67f8000072e001d801cc00480da0f421]),(2392648,[0x4960029c047757000001e002af0c0000c2fb76000003edc4580000047008d800170004b0000780051acf00000b9c00d460015beb003106c525f8019bdf00000b80d78fd180000041807f8050b000e7806302b80cfc006bb8cb000000c3b8630000001158006580c45c838000a3da06940f49adfe30900785d6a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List Entry := [(2101832,[0x118064c27050d397a34949329ac00042c77282344203e00779daec0000029e22d180000006a0b0000918029600fe03380f5954300000048076b4da84286eb4e8da91a]),(2363976,[0x208132090340450dae7cf244a851071380124f14308c8c94150edec8ac019b001c61cdec0000003e4f00038608e00001d918000f7b9fc600000011e0343002767c00014125499d0465]),(2134600,[0x4ccaf35d822141234bb6001f3fc0001ab0015307c00002ae0026ad80000c7000ed96000124f5800015080a041cba9221199fe00dc30004ac01060370477000005bc00e7068c000000838002b002ddc00051806da2b00000]),(2396744,[0x3f8053f00040c00167d07c00000153b39cb0000000df00088e0c30000000cdbc2c00000df00c18028094790a48c2041067d38471670f3fc0000030600cf00d90f800006c02e3001cc012ea5cc0000049e7ddc000001eb003b19800042129d8000002942979dc000598012f8013c013f0009a050a9])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
def c9rows : List Entry := (((c9g0 ++ (c9g1 ++ c9g2)) ++ (c9g3 ++ (c9g4 ++ c9g5))) ++ ((c9g6 ++ (c9g7 ++ c9g8)) ++ ((c9g9 ++ c9g10) ++ (c9g11 ++ c9g12))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    : p ∈ answers := by
  apply prefixCoverageOn (j:=8) (cut:=7) (depth:=2) (width:=4)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c9g0ok (goodAppend c9g1ok c9g2ok)) (goodAppend c9g3ok (goodAppend c9g4ok c9g5ok))) (goodAppend (goodAppend c9g6ok (goodAppend c9g7ok c9g8ok)) (goodAppend (goodAppend c9g9ok c9g10ok) (goodAppend c9g11ok c9g12ok)))) hp hl selected
  intro pre _ t ht htSig
  apply of_decide_eq_true at selected
  apply decide_eq_true
  have part : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset ht (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card part).trans (symbolsCount htSig ▸ selected)

def c10mode (k : ℕ) : Bool := decide (k ≤ 2)
def c10pref (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
def c10valid := selectGroup trial answers c10mode 7 3 4
theorem c10good (xs : List Entry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List Entry := [(2097152,[0x108d23a252079c722460181f4003b33a588239140b7916000e5e3f4b83bc5bdf70000000002eea180000daab00009bf8003e41800017700037804a7002db003357014730003b9e8a6ac66b1d01,0x11031b9b45024044c3020017c25681025a60318142c00e8c001630004c016ae00000000f800bb8b00012c0d7d0c00000005165825b5d14368c081256152aa292aa982a]),(3670016,[0x770600009808f0166c00700c0006ab2395f000000003386fc000001660016eeb000016df998000006f376dc0000002ac00df804b00d933c0000c0c00bab532bc0000001aada15980000000b7e000aa843800001f3c6c0000550828e0d3d2288083de0002c9c82c8fd5c00651691152f8034f68a304a3053edfc001a663a56,0x91c000ac0276e000670009851b30000000fbeddc0000021d30001a600cb600061b000ce7b0000a90e483623a1060149a21556c003dd9f000042107800003bc00506b181800000010151b8000007c3d6000003b006e7dd8000050a1208017c051d1493ef00d7795a84500005e7d1a]),(2260992,[0xc5ce40005068e9da50b0284fb265055f58012b004e4342d980000000d5bf72b00000004cb300003ba3d800004379700002bb80103b000a8a6c000012f1cbc0000009cc980000800eb194108760c00001fc006980530cc56cc0000dbc38000010c70430000000cd8057024ac001580c1001c000011e0203967801195c7a41,0x17db40c00000c76fc00017e019f001c6bf5dc000000181800b600de0028c517638001769e418a145d8e852825cf801a030000fc36288880014eb50a94c228be76000a252ec7216d430ff2c0007087a76]),(3571712,[0x808b5790584fed00011772052a0c00195800e3e23000005b000ed0a0c0000000660027eaff800000b2f8003580080308d409000448f790a1c4f98009415907600000001dae17c8c0000000e30db8e0000001bc00fb600066f80031809700a58019c001aec00073b00004ff0000724c000,0x21001ca2ef26a90145d8e10546116845234a793000306e50c942447a14e0002d8fd0ac4614742109a2e3c82a8a3a]),(2113536,[0x1e78004f031800ea700004147958000003dee730000023ac1fe0000003700557001d5f33000008b012c052de9f292008f0dd205f3d48a051830d02401b1f746a32b73000003156b80000f5eb19e0000005f803b004bb8000f601a98027b60005e00,0x14389d8f23582000284d86955c007ec00f08b730000001ab001feb8c000052e5e0000156001428bb1d3923000e7423278906441a7264403a1e00212c8a92632])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List Entry := [(3162112,[0x4280003c11c0405ada002fccf6d3380b600e0e0008b8ef681865407ad8e840014c607080330801625d82409430000ea2f00014eb7060000036d80027c009fe0041f13c5980000000e7bff000013c00384cb000000723000a3f001fb0048100053f5ac5,0x2482f1746c51763d092ddc000b7560001e62600030601be01f380004c00011f00002e0102cff8000016c04841852a70f45a5592fc580000545ec000014c0064b800ccae0002380c6010fc0029c0077ab80000960218aa3458a28110844a64816dd22]),(2244608,[0x8a1000016a3b047ce9325201b1cdf23243012c9cd808804d97000960e4102099773595f108dfc0001c299a4360000000072fc000d08f80003dc0227b0c000015e005d2c000b75d500107bdf4d5,0x15c02094dbfe000000051e008300d022600000202c00000c031bec00003809600c30001677f6a00dbfa0240b471d438250005cf940d1c010403c6ab684a0879ec362a]),(3293184,[0x121ffcc7a005050986a5300391b800065f780007f2f80005e2d0e78000000240580000ec00a000002aed6ab3c003f8008e00ec6b00006130025807a1c000a218837173ba50db988c50c00000025f800158067019603212e90c0000002ec02d5c00167a601478e455,0xa041fc01d2e628a72f160036b351093c06580d4a0525d800000000b80ff267d5800000005548f00000317ef800003022258000002814626451c9898000180267800ac0d16000004a70008360004b008e7102580000004b00900194e7242a3933c01a07c0002727b931818c59ea42]),(2098688,[0x4472a4e4d10901d85300014e3b0d23d8001b0d800067c008bb38000033803f8164097cb80000001ccc00128fa28124025c73080b19ac771090efd6c0004607c920116de8082a,0x81600e30708846b85bb4e000001d970000d300094b1f2f000000019802c2c8c00002dfe2980000014007a074a48006e0f63e92100001ae7454882a36c000bb7a3a]),(2885120,[0x90344d07ba1038bf400023df6321127616000000127000bf007021b00003d46f000017120ae000000e76180003412000ad9d115280001091c0e080875b1ed148897c000003071e30e0000000ada2ddc0000002af8007ec019e00d5c0007b800520066b1d421,0x933601427208a12a0003c6e46920c0089412a6802e3d9b39311b236e46883d80c00b1cc828800f4ad1a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List Entry := [(2196992,[0x96d741f00000004f600d8908efc0000001ee015fe0001270002f0073f600006f4c5b0000005c88c000148000815c0000b2d919446dc0267e232a24112fd6c0008e034c059dc003d460007601a963be0000011b009601e25c9423410500d9e6600054f7434022eea3a,0x980758032ce000e2f0002a5ccdc000000cf7d058000006303d98b00005fb960000249f0145d8ec3281780da8292081114369414221941140015d1fa22ab60018f80016f800304537000000]),(2983424,[0x40236ac86481e1470001e89e846ce3000afb0004ce4f00000d7feb00000881c00040e8081800000022c079b8c1800000ae0081f3710028bce46d7f011e00ac003808e7000ad7000aab0018fa7800001adfd422709ab6000020cd3a,0x1007f74000f6761012640424f3a645a8bb1c00915ef045215801051a6d4a8c002fc0023800d843000095800dd3b00007ae5300001b7ff80000a4000caba2aa4847600000044c0002ac00d160006c0381fe0000cc7eb8c000000670109efdc00000440382de465]),(2110976,[0xc004df1740c233e00c84c897001447000067006b69600004ac01060204b3f00000763580005b806fc0266002800263c20660c012047986ad8027bd260000037c06b78004ffdc0000b602bc63b800000d602e70010600492042fbf337d2506d,0xc0a2ec7602aabdda83465ba2411723380001553a18805d5e9230994932109dce8e0002121f6b4a30006db800925fe00003e7001eb000ac00fac001004fd9d41]),(2897408,[0x88016564111904b65908d0695d0002a17ebc62000196ed054c37c0003abe000246db80000510f800011c8b800004f00a80ee000005601ade0002edea9c0000002a2e000960025ed4248004fc7a788890bda656d22,0xda67800071808029953800000075ee0009e0498c0037c002e0011ad8000679fa7980000005a989bf000000133003698d4580000002005c0fb40a3d4440036d7211450200b27a3a6141825010801a14dd1a282642100fc03a12]),(2209280,[0x483800dc9f00000e0139e7000023fd8000a700b2c009600fb78002843252a81dacc00be9da0807c3d40449d65dd4c591780163f47501803a1b3000010a1c00024195e60000011e00dee000463d80000,0x4154ed08c2496f3438000727fd264121000150b61a33e003380cf80014afee000000a3803dfef800001700ff0028a00588daa2400405b50fa])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List Entry := [(2995712,[0x19938ba2821028c69d054223237cf50692025b6f469230ae00000eb00d253c00019842c00000cc700012c0309507c007243d254a2605040c3a1a99ac7a42,0xe3c9e0000282276000002b008baf00002ec00681e415600000002810dc7be827554180075c00a3001466000f9ec0002a00776fe8e87b5e802a19cea1a448c1800009217b2928b0a0a]),(2097280,[0x5020000d79d324240800028de68941eba1e0001b9de088410bea5a644012bf350000010274185f886c90a11768bf0019d59d150820296f2162,0x8888ed9cc0003e8f52a84000089321b015c00271066c000003580002b00019f00ca0c778000005bc0295c0025300060869afe002672e6156bbb036000000d5c0037805430001c05c600bee0018e02ad80123002425609f0000000137801038002371f207000000009670018f800e86300007f00]),(2621568,[0x7fb980000d1180008dc000700869600012980087e002e20b6000005f78001087c0002d6d79e60000000a0e001098d3fb0000000a7c90c000016cc0049f80003241b0000003aacc1c3930934071c000d7740713a50973bba98000000af8005d1cc0003abc980000633000820700000247a78000000b5860001e6c0039cec000042219e00000093b9800336ba05,0x46182413cbf21a04910f510c110a810430725a130073be327f8000000024601d3becdfc00000000a34ff60000000b8005ace1980000000870038c04b0025078cbf20858cf41856]),(2162816,[0xc092fc008719200066d1bc821000d713d403a65801aac000bec000c300de6002d8085800a00007696ac92917bcb7052ee0027dc0064cf000195cfe0c00000075c02a130003580283d8cb80000004cb0022126d,0x37c011ab0001580c6016b0f80000eb130000a0416fc00194cc8ea8011f2f21148025c83b04bdac00196005eecb47800000045f800e7e7a38000000690fdfb0000000042618000041013eb629b4578c00014f8180000184c0013fc007babf4c000001c5c009230018e00]),(2687104,[0x36e6ff6000001be02189c0005f146e70000000bc07ee002162300491d426a2512824422001220d8a1083c7de001257e2895002a89d08450000960cc0a,0x4c6b504a4000538bf54902050500022c26a09262ce8dc0003779fc122098973c0033c03472c0004b97c00003009ac000005757800038de00072238000018600067330000401baafb9530240a6fb59e452300a71db7a8c6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List Entry := [(2105472,[0x30a2ec7629604500047f0464660893c0000b4160001f0c004e3800eda7000022442001b1080e891291146987a12437ee00124e000103e9510e04008093e8a,0x632de0000260e000031300002bc443f0000000960033fe880013134ca4082162587fe1b00000005e03e7b780001dab8000ae538cac00000005380c18033300318036e00258039f000e600c146000274496000006f0db800000d58011600]),(2629760,[0x206e8c000003f860019b00773000ab802580a244fc5a1e5dba2a42420808cd63b41a4402eadd418e21151ac2fc6b8000000476b9c180000000c4f000262b0002d80c8e000,0x21758d364ca03809e36b132b0001a9715c600000000e339e00001aeeb00005b600f7804570028af00030c016c028114043989d59448e0001c5c0034c0280878d141d5d5f10c000000065896000019f004f00315f8000039a66be0000001f3002d80ad3988ff8000000060c0204fbc44e00000000e26000]),(2171008,[0x280ea5c001e76c1020a12653ad6b8279f80008a03800008ce3c0000fe0318009800bc03f58000902b9b2294181042ade833d8c9cf3000146006700dd803ce00699c0000684e0000251855,0x11ec00bcd2498c00000013c0bf001dfe0003511d79600000000ed8001ddc9c60000004c050c07a94a01f436186494022f6689910091780008ffd04080cf9b80008fe191d962a1b00000717f998000004f0070035800002d815c056d56000060c0146005d6460c0000008daf80004a4116ef43259]),(2695296,[0x49c0024b60000a408c0000123030000074c004b00899c00027b800823000118025afd7ec044005dcd5a6efc000a00ee00002d815c0140d9a9d4080280410e0006977252,0x12638001be00ffc4600001826be000005e0075d8000782e000095b62e0000000712a0de000000073380006286f6000000d2ae00046bc0020b081800000a17da0232a902408e1ca0949b0005e62e000016c03a271c5e000000075c02b3e0019b2f0a300000003c70019bc000400093b880001f2b639]),(2098304,[0xb780018ee0032b700023808c0000317007d2c00246013c0960366d8086bec634008753902501545dc615b916cc00006f8048d5e000044a300029906030000005fd4fd3800000055c30e000002dc86000036bf678000002b0e0ff1dcdfe95084493490f80087ef9fe91200742b9a,0x287760000068a4be00000017f0009e004c041b001230015f4ec4548aa2c00457e44cc45dbd700006bbd2d65e60004ffe00030c00dbe0cec00000028712ac000001fc0146003f19800066c011b005b008603358e0011e4d313f25800050cd80003cdc000bafc000a5eccb9c0000000c52786b700006a1e495])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List Entry := [(2622592,[0x2008204c2c7b812020fa7244ec7e00004380036d60003ecc0041600e22e00056ccc38000004f00630c000666000260019801a138000aa4645600000006e4e00002cc000fad800013a6b00000e664f0000000f3d7c3000000012c0a28000b141a7573ebb000016c045d6ce0000007600e1ac000b37e4e000000,0x5cba3bc000000e460015a3bf0000089c01b59600025801e3e0002d80106ee8600000002849502d629bb4c9122d880af44485055c003fa68444fa848c8bf41e888bf60010e6e8c0000030fe000167e0001370006f1c0007271f000010563fb800000036fed38000001be02dff1e6000000c300bab001480733c8c00007fcff5]),(2163840,[0x1c12800552b39098591e6b69a3c00000a6e75980000000f8033c010fc007448e000094c00ce0324660000fa9b00007ee0007300a8ebc00001770009bc00fd9fd0bc000000047007fbd0a18b04390d6f1f780001be009f112f000000432260000b582ffb800000062f80025803969f000012a19,0x6302759f000056de00063743600000500bb00001f30009f8007de947ae000000073b30002d81a6039830006e700242414135c9801fed78000061b800128208ee00000003da98580000008d9ab0000051d22600aac0058c001735b8000017e004eb0004580cd804b005410c114308880174587aa]),(2688128,[0x128800d8e87a4cd493c001e6fe00004c0f0001e60621e0000001651318000013c07f01fc06a8980004a40145d8e4c241560b001c64c000043f9119402c622d221b80316fb800004b807c557db0000002d8023b71e780000001dde000504e00008ec000a8e000af0a300000080a8768000878e80d,0xa111b07700023e0e4b46008f3c8d21140104a08327bf9814908013b39ffa7a8455824b70016237dc0000011e0c000caeb0000d5af1e00000266010fc00ae048c00191850b00000000c200dd6dc0000493df5]),(2106496,[0x120a34f00156ee4c66b1c00203e690066b1c842400020dc80c26e001ac00b8011660003515e00001a60021624ac000000f60167ecef5800000025803206000fe07c030001b14c0002ea858000049c00f7000700b0100031a8785,0x1ec7912400ab5c9e491d0f90c1c32a1181512f7d3204cdec206a7db6000036700007c002ab800ba8e27000001c602b1a8d8000019b270000c2acdc000002080044bcbcaa8900001a7726a282]),(2630784,[0x3dc74000eefc944092951c108ba307e000000033ec60000644a7f000002d806c76aaf00000006a6c001be032c005c70000ac063003094500d49fdbee9a0221effae0001b37044901b941ce4382108047753d412,0x4c0210cd3049e3c00d5b8000c3a7f55061d5ec023035c0116fe8147ab728000309cc80d0007c0ba12a58005ebc0002f2db00003ca5f8000056ab138600000006bf700018126d70000001a38009fe0057015195])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List Entry := [(2172032,[0x48537b6725a04821a19000183580001137fa0bad00c0000006b8012700472c00062c6000199580038f006f80c4ceac000007780120089d74cc5457e75040008ea2704401e80f0d443117bc0191e85540db6b25a,0x21003541c90c05b5d60010489a7641205cc0b4848007296c8440010bfa18a24841911119019624700001defc0002b0f8001138038f0015805b30000cc00b0f300013c03b015a60022808000457be9]),(2696320,[0x2810f60000050b000d81e00017e9c000e298380000064b7d60000000a30002fe000a808e5d746522489493d139896237fdb260000003ac5700003e9729c000001d7db3800000a38012c00d30c000038060a7d30033db261,0x440a9f7e00034ec8821270046aef46104520b1d865a25400149739a20f47e842b4198f9288a4601798d3d8000003be7c000064d80003e5870000020dd19]),(2097160,[0x26a90e780000002175c62e7800000000b11f0000f54330000016fd9b300000007601ee6be0000064d780002581565f2d8000002b80e47b00001a60c00005a1c0000ed191404de8cc000129323a83358e9d6f80365c000ea03f00000af80292cbcf8000000eb80280ea1f022500ea35e00011a1a72c2457831ba42,0x8840000d97cc3aa400345a775a700978057e0000000001404700000000c20f6600000056033bb00016b8004800fd18000593e95d13e00002b83c0000b8f0e00003e70005c03489c0c00000241801ee023b85dc7000000024b01d56ac98403f8000430edc000009e07d02780000ad660000bb0031c032b0011c043976de000000d86001410fca3f0000099bad5]),(2359304,[0x20c5c0007447000227005b03a45e0000d6025810601136001bbb078000014b00002099d865514155ca656748ac2813dfbd9046052c600636ce0cc0ee235600000005c07d730002de00696f00003e39eec600000006f7d91800000fb30015ff0007b9ce9c0000000dc0042a38e261,0x3c675800005e033ac004180a57000a66000f6002ccd1c010cf7ebc90b558016c0321cdc0000164b80008df000cb01a7000b2e000538080c00449266000002cedf000039d2980000670093c00adfc00088449c312b6ba800dd177218db00b7f986838b800073007f800c71a96f000000024601e3d57b80000019e014b6000]),(2129928,[0x1510263cf9882830368a300062fb0552d8003b01904cf8000032600a300ffb2874fc000000002abb32b800000009200043f7b963d9800009805b8071dcc0001aeac000369b8000bc8261700000000f0077c001f1e0001350f600000240864e2114017a58003e7d62,0xcf1c0004f000f00daee7c0000125d80018601a32ef80000001805697b70000022c039cb180000875599c00000073002f00f3c005100044972612911d0001557b090408864c82088d19ac7002522cc2a3358e004eff602])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List Entry := [(2392072,[0x4f7600003fc01d18018c2da6000000ecc00211a087e000000019c00560081d80001a0e8a1492821850050b581d712002fa3c8b24a149f3e8d422cbdc008c0e5aa880024ae610c2888245b642,0x13e006ab0004c04291cc6c0000001778003570008f60002abd80000cb0513000000f3c002580013c00b3780069c005a6001cec00d23600005234bd4c000000016e008d7000b6063005b00e7803eb001ff78600000ff0e0006f808a60e0085cf03cec00dfbe00054934160000006780166009e078700082111ab276765]),(2101256,[0x124c400942374200750f22330261b4004657f22900076347b321003516bf355063d83000aebec902c56608a1033b0032a39a,0x18d49a3980000000a8780001691ef0000005921a9800000165560000831447700000014458000c6afce000001a60246012c004c003802b01b98023c03580a3c000898001141c0000800d55b0cb2e600082c019a1580000cdf300003380a59380000c70011118000a084039e51d833ddf4ff0000000d2b7e000000e7f8b00000197fc000302bcc0000224028bb1d409]),(2363400,[0x3051ce00000ff003ae0013f42e300000014f60006411891991c48240ca7005db4f000150db4620ba8e99613006f005b0cc0e00000049f300003e003b0f80002f343e1b000000048f0011f0c000142c0a97f590475,0xac00c99d6c0000048f001ac00dc02a35f00003e3177ef000000005c038f380000f804ce2ac00000630c8005bf80010fed022a800639bf684229020005d5a2c488a200ecab46c442eff0010d0d12a2448110d07382]),(2134024,[0x7b80717b00002ac00aef4d6c0000016160002ad1c00000e60023b0000c120002ce97b240cd63cd248400c7ab235641bf8d0ab00b7fa01d5d8f3108057d1d39a,0x2060063a77380000072e009e04a7300020c021ca39080900419a800047ad401881dd6ea8c1a9ac004ae0007060a298000000026031e47000054466000070eb0000d3c00117c2318000000220004818c1c9e68098000005846c0001e58013db8000fccabfe000000343f000292300012400831f3261]),(2396168,[0x31001cb5c925415e38c001ab6fb203284a1350b01fda123b800124e84880b6cd080002926e476308d2e7cfa84494226a,0x14b60004c06a600d61a8b0000012c02f0089e4d287004ee730298081a142f8038876c43734e0026f754a0a22cb80000007600f600c9fa85b0000000822988b80000003477c000144b780001fb0047bcc00006001250c00012a765])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List Entry := [(2097672,[0x111a0462e97f344056f3d5da08a0a2140a121b218623a269405a7a405fb91dd2aa62fc00915eb2,0x840087dad5a84ce180130722173c006e010fb80027700381e0007436798000005c6003b0056d30000318133580010f0035fa76000002b018f7580003f4c006fcc000ec07436000d83df00001500031a7e94508441d842479760c02]),(2359816,[0xa843c8ba5444004f3721120398000980cc98005f803d882dc0000000bbc00020c0134dc000378042c0313c00478042145e318000f3474c5c701a1980027802b00006bde000007fbcfc000011c00760071c0162c0028400a10d3ea81800f600773800066000ff8002fb8e000053600017001b4c000,0xbc7983be700000000129fc000d9c01dc5c000b66004ab001d958000d6020c01e1bc000e4f8001ab180006f70017dc00830b80003bf7800082b700005d9b007c3746ca26102c96000fe7968093b608d06c40bc37000445b010202060e3628d2a]),(2130440,[0xd80c0e3fa8004080049cf4146002c81a81089088dac180220f0000278012c005c007600e1800545fcf5600013acf6518003e1d11486089f282a,0x10d99792042dcc55bc8d800016c026ac0019f000b80504ac000047e7faf0000000d8780026b3d70000013c43000007b0090b4d42f00000001d8b000fe993e7000000031c00e7801a3035800d8aba5186128612]),(2392584,[0x4801a9c76b0c104ae64009836c0001d9fa40191c015805b801a7f80008cb3ee6c00000018275760c0000000f4e0065804463adc00000000347b000000234e96ab61be0000b60098002b0007b00aff80027d6c0001ac054139ced284472c01ba2c46300000001cf80030c30000c98dca380000001d80ae07ef30000ad6600008e00,0x5cce47c69ec0260e00138cfae922085810280a7ba968233e00000072e0055d60003ac015354e000005e005606b000002dc031f004b0151587ec000793f23546a4e01583a00b93819ac7b2]),(2101768,[0xa4014d019c4590de5a800209f30da800174ab5641aab5488a04108003018df050606f00128789492221606882d7e6fa2a,0x42d6b80000b8c019a970000df00658008d700014980016298000354c002f3c003343fc000013fc007d339b00000085627002d6e881ca6e00066c032c03047800063e6138000000cec1c000041c00578037cc004400742d800093cfbae33608ebc00000001351ce000014700df008e026600e62600004dc0063ed9b8000001700603306e000000107d3fc0000805a55])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List Entry := [(2363912,[0xcf803542c0005702672378000006160004ebf600000bb0004f00014b0001010400aeb9934911c035b000000012b006300ee7cec0000009f000bdebf800000bb001ae3e18000007b800c09f6f208995125985be000252c000620a5cc00000128d99e0000010b80093c0058114d160000000698e0006180652b0000cb0002e6c0000,0xe3013c6002a22f000072e00066000a5800600f198000002a9a0e33000000014960000ce0027980014d5e00008e6380004de00124e90922be0a2ec7000047cc925400155de6900081ec0000a07910982280002dc3ba]),(2134536,[0x35780096300067e7c000076012e006700ae023801833d4b9800000004838006f9c18000042c004f0037002f6006970039e0c0004c5052b00000026f0008021fd280455a0004cd98057038003c263c00006302bb6429e0000000370008ff00008e017b000dd2ef0000031f0011898269,0x2601fc01de00418c000a2618910c48700010b1c8512304000be97053311e00003426000ab800812c00008700161780016830009604ee3b2000063ff9156cd80002780626310600000047a4bc000038adf7300000000c01940c000180bdbe0000000d80668bb8ac000000212c0074d4c0000]),(2396680,[0x1064180258e618004d1cc1a66b1cc1095aec0260264f00205721802c36efa28b3a00817d800064191c8451000591cf262,0x18055ae080542024306303465ddeb6000000073001cc022c0616c000ec071ff3fbc000000125ac683986a90fa805800000028f80067e46bc0000016580178c001300c50e4da3f424c108d540059d2d12]),(2097224,[0x10c2803c2f9d8855daefa29800000b6004b06adc00000000cf380000d9c013c0a6b8002c088006e3bf91955b180015b803a9c001d8017001781600003c893000035d77800004200518fa8000055c9e94ec04cc00c43c0000330023af7b800000986000e6003300e78024a3ea86eae50f5,0x2498001db700012092e000003eae47800000147800de012c04418489580c100b9f8600000000293800b1805798007f01778012e0186b70000c6020cd63d49de00c72e000116fd800008f014f6002a3fe0000f34c000b9d530000021428c4452e234000003b6e4a5059eb5e0000cff8a]),(2359368,[0x2683a04204051ad361100d68f8f225ee900459e9c922038049f7a0882252c001c45a844860e0002b8026e002f36e306c00000000eba18000018cf600001c2a8f760000000f4742c00000d4cf80000,0x465e03e8ee2508856b0f914922340014e5300009407d0e6f44005fa1dc4212b00368be3f410381300675d42c6019c02b00c3800001e72c0002a3fa3e0000000fc1798000008f01be010f001580200c52ea000079abaf5])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List Entry := [(2129992,[0x17bc00742e000476004e7f48f700000000aec007f01ad800de002603f7c001293abeb00061979148380397504282069e344a957005dc02bd960001230049b780001ff00262980015a3b800010980153dd3d600027deb4868fe0000df01e700aab8005e991a5800000004c00601b300000230a2ec70839,0x12c020e538000083801bf8012c0eafce00004390c00012110ad623a4fe7de019dd41f80000028e000193d8000029a4587e00000007ddb8000168a28c2315412fef0007cdc975c024798b6000000560095c004f0284760000eb221f00000048444c65]),(2392136,[0xa1000fbb8000474d0080441e884ac9808001700d9058a457700039d6101295b7c60000c0d5d800001580c18025c0259c000ac033e00ce03145d8f402d92c000f05b000147001700d70aefe00000039e010fc2b11c0000000023c0017e02147000483000,0xe2d180000aa8c000efab9c00000eb004e80c6538e07000000ce00088e001e1e30000926000cd60000dd30000f5860001208e8230002a25e615582c0f9085405aee8a1a1110d84c60020699904750fdc80089fe0000a238a]),(2101320,[0x1226787000b536884400272eec1474eb8000155c007006000ef3b00009dbe0002a3801a4b800186002200952a34aa7b005960012e000c5b800055ee000b4b2c00012c0170196011c01ddf882619d47bd5e75e00000000001060012d71e00000788e000c2b80039f00211800b051e0000180a2ec70801,0xd0bd54bb5b00039c37325002b41592d29005fac001747201a2fd21c26adae4e434b60084b261484c1d41d632200061f760810843c800468bfa]),(2363464,[0x28a12bb638000a3b6b884254000b6768102e00adc01c30b800028df807000000069e980000df00338000d3000085f000df00d5e7c000031980041a1f50530f501f4081a7d41a,0x308006974d194402544e241ec8a1010b5cc0001cdf34de8c101a0ee7444403549fad10d5800001e960000cf00f6f0b7180000001d807ce001f530000]),(2134088,[0x86080000773c8714089069b3aecb306112000456d32b601c78009e034275e0000066bd800025c037c00b70e90e48d0000fefa4b1127392,0xa8000a85d09288145d8e4a449060003fbfc00023807ac0119ac7b084770009802b8a969c0000000fe025801f0006d9117800000047807b8020857b940c982f37f40000e2751c50a0406])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List Entry := [(2396232,[0x25dfe4100359ad7a149087f3d98a492801e7a3d4108a0c2221119281041084d00663bf9291f2744400f3fc11e89ded80123be2,0x6b0c00010e507f800000013a3de000015dc0006fadc0000034c0015801edcb3b8000000142004e06a254194132332ec0067007b8013007601ac04b0117b0007b8f80002ee8d8000040bd6f0819e480117f6822440a8a1a]),(2097736,[0x61420000f15fd0250000455d5385a4fe00e40ba010440000918d520700cf00cde0012bf8000b26b8000591460000235c0003ef8002a1b70000338e000e8c006e7e2fc000001ac0684c000cd80078a580000,0x49d47c001a0f50d22827d12b4108330501ba15a600995300004830032f000380401178000003c01d0b9c000009e023c053d8002f007ce098000012e0037600290c002380c700eb00d3003838000]),(2359880,[0x80caba428c9086f0d7d2b2780195518000052cee00005b800e0180005c23c000183000b305b8000002bae00011e9b800000900579ba80e8084000ff5e4971107300000009808eaf0000002b0000ccecc0000ce0373005f80a430003300170c0006700cb5800200243ba31,0x1244a00e8be7583083518029d793d0ecad090cd63a8251003157ea19001fed1432480000281d58c400b3638a]),(2130504,[0x1701f1803aa47000032380047012c06f7f0c0000065d30000a58028200af7fd436bf1edc00002d2cc000163001bae001357000182000236f412c8b80ec0b000009803e460015e17600002e4de00013b803aee0015fe39e000000d3005600bc019abd9d800000073e001dde0006701297d600000,0x58c7216000000e29c0002945e6ae0000000066001d7cb8000005c0115c0011b0030616530000002b81605800060165898000d02c92ba0dab00000d160045d507b8000000380300011eba90c00000003f80057009282100be2101a251000685b0450d251066c3791c45540c003cfc901a]),(2392648,[0x170cf60000056ac0000d8073c02b807da0e00002de0095802581f8b80020c079060007f0088119214fe750db6600000186a55660000002e8b00065e00d0c010297d4111529f3f0d2a801025aa4ff001700b60278cc5c000005e3000b30020a7000181c00528e60000defa58000060c00,0x32dc62e30000000269230e0000017be0c0000713b00004ac5609040203cf92141a6eea9264b7c00002781be001b801f5800bc0433c3d8000006f801015db4400063931d171c045f002b802e016c02414ff74a09])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List Entry := [(2101832,[0x1580282b00009ee000893f160000019602065e000001d8002b808758003e1800488024de6723470052f00117c000ec010b00000470cc0000000030060fde00002413fc8000476345a4901600f50993267b41d266e000130054a0e0c00000056a8fc00000cca6f000003c8f000077800573d80000a30020b0009d3580000,0x184448c903cabc003591e8691ee42ac0000001d80670150980028e01c7802d815e7000fe04ae0050920ca60e9460d3c449070708f8d5abbc002d802df80184c0010600002cff45]),(2363976,[0x250401dfe7f6280003d3ec666222000350e8a11abd010cfe600004e780023801a8a600004856000bde00244d80007eb0005600101014c2999cc30fea061e5d706,0x8079b1d44f1b2380438d241a13002b004a6ba60000035bff000029360005e001ee001f18008465a8a4a8572f01b0b6e948fac0000c02781455e0001d44cece00000008d800]),(2134600,[0x2021dde0003e9d109100004eef908a96000b8027bd80006b88f00000f742ac00000a7b6968e000000034b8002d8013439f000001418039907ac11516bdba2a5030548f00603659c455142581a,0x678000a4e0000dbc3d800007f014bc0029380062a9ebc00000119ac79110dd7e00000157be00003af8001accc600000ee97538000004ccb5800002f600251c5b8000000eb273800000200c9be000253785159800098031912580000057c69d6000000cae996000005bc00850e000047ce0003f80c5752be000000080513cc0008fbf122e01cdf000787c000f6010a5c0002a6007fffea600000087e00014dc0000]),(2396744,[0x103ec4001a412ea884f220a60b68908a0019e7411096841096638fe82588c4d9cf444379683002922,0x3b802360007fde000031804f291c000001b804de0017012c0301ecfa942203f74cea1b1066b1e88b1c04180df008ea600016c06300a02a06007f7911246141a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
def c10rows : List Entry := (((c10g0 ++ (c10g1 ++ c10g2)) ++ (c10g3 ++ (c10g4 ++ c10g5))) ++ ((c10g6 ++ (c10g7 ++ c10g8)) ++ ((c10g9 ++ c10g10) ++ (c10g11 ++ c10g12))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    : p ∈ answers := by
  apply prefixCoverageOn (j:=9) (cut:=7) (depth:=3) (width:=4)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c10g0ok (goodAppend c10g1ok c10g2ok)) (goodAppend c10g3ok (goodAppend c10g4ok c10g5ok))) (goodAppend (goodAppend c10g6ok (goodAppend c10g7ok c10g8ok)) (goodAppend (goodAppend c10g9ok c10g10ok) (goodAppend c10g11ok c10g12ok)))) hp hl selected
  intro pre _ t ht htSig
  apply of_decide_eq_true at selected
  apply decide_eq_true
  have part : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset ht (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card part).trans (symbolsCount htSig ▸ selected)
def lo0 : List (ℕ × ℕ) := [(11141414111,0x9d6000f7012c029b00070a19),(11999199911,0x8de000243b8000292bf80000b83000df001d803170015e00ae020ff0d1041),(13111311131,0x1cdc004f001700291),(1110110110111,0x980f780353a670000003b00091c5c000001b800a88901),(1141411141411,0x250b8000c5980037e003b803c5300041e780007a4b6c000004d5ba19),(1611116111161,0x16e013c055e0057031f801d7004ca1b0000097002f0022429),(3113113113113,0x980f7008d7000b7e001bc004fc00438f0002951),(3222223222223,0x318171801af003380c066000570f00014600a022bb3259)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo0ok : ∀ x ∈ lo0, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo1 : List (ℕ × ℕ) := [(3533355533353,0x8ae0042c00560155802679600012b70003cd300003b8004eb8e00000269),(7444477744447,0x360103c0079d5700001d566000010c0003c000f8000e02f10e0001772e0000cdc001d69805c8e465),(7767777777677,0x8b0097580001e010b00fdaf00003300e2b8001cc02d8003e8300000460c585),(7887787877887,0xf23700002980b80000ab8031af0007d3800c600b600888273e495),(7999979799997,0x37058000c238000bc05ce003e4fc060000006300360111a5),(9494994994949,0x1acdc41f00000000087000ac06639e00006112c00012e60005c02a737800002225bac7f5),(9779999999779,0xb800818002ac0089c01358016e01365e0003e2c1c00006f8600072f18000102fc00023b00124d),(118818181818811,0x160b00031e0002e000ef35800003acf00019e00a16003949c0007bc00cdc001090fd39)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo1ok : ∀ x ∈ lo1, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo2 : List (ℕ × ℕ) := [(131133131331131,0xf7ce4c0000004c018cc0024b5930000033be0009602cce000f6b001a4a6660000023600611),(944499494994449,0x4b3800c6bc000a5800477d0c000006b6006198001ae0053f0008c60029c0358032eb80004f011d48e0000063ecec000002091da282f5),(10000010101000001,0x176c003e7f8000356002a60f8000055c004d5b000018e001db2c000249eb00002a101),(10110010001001101,0x6a0c00047002ba29c000009f70002281),(10111000000011101,0xbd801794b6b00000048f001d6012c0228901),(11010001010001011,0x1b446000016d2fdc0000006f8029160000b80b601140c390163b601),(11111141414111111,0x3e45fc000062a75ac0000004580059f8530000009602681592b70819),(11114111411141111,0x84ba6980000038e00fde00110013c7a19)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo2ok : ∀ x ∈ lo2, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo3 : List (ℕ × ℕ) := [(11114144144141111,0x3d4d7e000002f780013c020fa4d80000025803f80b3d60004804d79e419),(11114444444441111,0x4e70005253700000a5e0008e0077000cc01f7929980000008ab800e85ba19),(11131333333313111,0x18330006096bc000012c04a580d8a11),(11141441414414111,0x33700114f00095c009b1ac0000018025c02f18005bf0008b009e0137050c000001412419),(11144144144144111,0x25708f3c0000001bf721c000000d8015ac001e5843000007180d3980028c00d58004aa19),(11171717171717111,0x8e16ffc0000007ef7360000003b0011128a31),(11551155555115511,0x2580217002b300189800eb8037f35e00000d2e630000147879721421),(11616611611661611,0x18601c6c00e43af0000178c00bff001307af800002580a2a903719dea9)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo3ok : ∀ x ∈ lo3, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo4 : List (ℕ × ℕ) := [(11818818881881811,0xabe436000000380967000008f9bc00000080c005660031814c960000947e5004f3bbb9),(11911199199111911,0x316f8000027800fe0223001794ddc000001c01cfb4980841),(13111133133111131,0x2bc01c6c0032c0076006130006f80c60098e0006b00608e2c014ff91),(13113311311331131,0x1f7ae00007f00806fa9f00000001700e3802580d2f13b000000347001fc05800810d11),(13331131313113331,0xbc058cf000223800939cee0000002d4f3cc0000002e176c000038daf76000000211e4b7800a32f611),(14141411111414141,0x80c00469de0000024c180001ea6bc000052dddc799),(15155151515155151,0x6ce0023a499f00000010ace00029c06f00000025b7000032cc005a598000830039b1e00001008d3b21421),(15551511111515551,0x471b0001dfe0037c01a67f8000072e001d801cc00480da0f421)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo4ok : ∀ x ∈ lo4, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo5 : List (ℕ × ℕ) := [(15555111511155551,0x1f003bced760000014f1168c0000003505800048c014b007f019c07acaa18000002403b5a6d421),(16116666166661161,0x1a78000ee004b1114c0000016b21c00009e0178d60000b4f4e0000630188c0028498a29),(16661666666616661,0x24b0014e023bab800000f00157860000617dbb000001f6e22c00000238046c000b8002580003c0028d67800005ce006a3000adf5801883629),(16666661116666661,0x79dc000598012f8013c013f0009a050a9),(16666661616666661,0x670f3fc0000030600cf00d90f800006c02e3001cc012ea5cc0000049e7ddc000001eb003b19800042129d80000029429),(16666666666666661,0xfe014fc0010300059f41f00000054ece72c00000037c00223830c000000336f0b0000037c030600a0251e429),(19191191119119191,0x1bc01f4c0067a788c000000f600afb000ba7f80002a41),(19911119191111991,0xd4c00f70031261c000005e010430001ec0098397e3000000058ef0000c14182841)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo5ok : ∀ x ∈ lo5, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo6 : List (ℕ × ℕ) := [(19919191919191991,0x6130027aed8b0000007f016e01be02dbc0012a1e000096012e9b00001584400051b32841),(31131133333113113,0xa18033e0111c0032edf00000785e00014d4e6000014e00bc03f8003ec1b0000009700bee15c7c0000000670028c0094151),(31133111111133113,0x1a05b0000adfd58e00000058d2ae0000096069b800fd805108002ea7d51),(31311131113111313,0x1e0057b700019c057eceb8000001806000358028103000009e0258051803580a780000081adbd51),(31313331113331313,0x2ebc0003ecb0000316b0000b62700005701fe52c000021f8003b00850fe8251),(32232322322323223,0x3cf800d46002858013c0a0f3800028c008a18001be00890259),(33113133133131133,0x119313c00000900f18000073b003af30004a15b0000194c0029380028bb9c8bd1),(33222223332222233,0xdcc00d455c000051800df02700000026b0005ef000cb001ab60004269f259)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo6ok : ∀ x ∈ lo6, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo7 : List (ℕ × ℕ) := [(33338338883383333,0x36b00009800c18007c6003a50660000051f8002d6e0000dc026b002000ad3e405),(33443444344434433,0x2557a70000001772460000007c001a800c00000ec3640c000000e780704b180000c4e2570000002d801fa00c0000089700008261),(34443343334334443,0x7c8e00037ab700001c74f8000020ee9e0000069807ce0041600bf01fc076d7b000010920e000837e1),(34443434343434443,0x678027520bc000003664eb0000079c02d81a730007e660004d37f760000002a5c000f70046fc000e38011718001be02ae1),(37773377777337773,0x101803f818a99d67000000081f3230000012c04b502f0000007b1c00090220314e5bf9),(71117177177171117,0x23e78000bb9f0001be001bec59800000153dc000338046c0258044c50153d9df35),(71117777777771117,0x3dc009f0001c030ac001d2ed9c0000051c0100257f35),(71771711111717717,0x2b5e257000000036580047de00013e342c000001f0c0057251800009bcc000b060012470000803433735)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo7ok : ∀ x ∈ lo7, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo8 : List (ℕ × ℕ) := [(72277277777277227,0x1f4b0000f1d8000a7000b80300000537e0001bc0049800435e6c3f80000000214e652c00000028467c000014500d23e000000002c8e60c545),(72772777277727727,0x443000689180000e67e00014b005d8b00012c016c006f00b1805ef00085f64245),(73737773737773737,0x2380020c0012c03728caf7800000000e00430e00000ab3800004029bfa55),(74444747774744447,0xac019b001c61cdec0000003e4f00038608e00001d918000f7b9fc600000011e0343002767c00014125499d0465),(77117171117171177,0x9158001f0f300000cd8009e006e58001cc3ff00000995c0012c01dc00a2003c877235),(77474477777447477,0x248f00005de00394c003380f7e28f000000a6af800006600d004f7e001906465),(77711117771111777,0x15299e6000000971b000073c0019b0e00000fe015ea600011e022870006dc1600002235),(77722277777222777,0x186011e01e48b000079d8c0000ce000f0010900c91c3a45)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo8ok : ∀ x ∈ lo8, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo9 : List (ℕ × ℕ) := [(77727227772272777,0xf8f5c000140e7800027b3600013c047004058001e56001d913c1b8000000153219b800fe57a45),(77877887778877877,0x18fc007cf162c000000d600a1c00305781800000231146d800000011000368f95),(77878788888787877,0x2780f8e466000006e600a760003c01ac03dbcf800005118004b02770021001a7795),(78777777877777787,0x2b81be02cbb8c000048c0248f5c00004f0060400637dd95),(78788778787788787,0x13a5eb80000013002c8527800000142c001f5d473c000000200631f95),(91199119991199119,0x50b0600002fc05380a12e00045806b0122ae700000de1d6ee0000003e9814e00000030b60003dc00028a2c0000050c4123b574c5),(94999944444999949,0x6f629f000000028ef9ad80000002d80b601fa358000041e000129ec0000280ff642000cdfff5),(95559559595595559,0x1cf00c6057019f800d771960000018770c600000022b000cb0188b907000147b40d)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo9ok : ∀ x ∈ lo9, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo10 : List (ℕ × ℕ) := [(98889999899998889,0x2df00030b0009e034c063411b800000c60143401d907346d),(98898988888989889,0x470039f002b805f8300001a580001e0be000007e18000806a83000483e86d),(98898999899989889,0x4be0004c003f8600003b5c3000016931e000015e09318000000bfb0c0000265c5f8000000cc94d80000096028802acf46d),(98989888988898989,0x3aed8000be78000457b80000ef803608c69b000000019c9600001323d80000184006e7fa6d),(99222929992922299,0xce013da42e000000877c000a59380004c78005b00cf803d9073000005ce0055e000892c0494e9d5),(99292222922229299,0xff33758000001ec019c004f00070f36be00000002b0015360006380044c0017ce000e600047f3800001f5b9f1800000088a85982adfd5),(99449949494994499,0x307c000b811700000eb3f000167ec00035c9c000168f000960158003130000fe0124042358ff5),(99599955555999599,0x7bc031c065802f008dd2c0000f4e0067180001f8004b030601fb009ac00938013017dfec0003cfe80d)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo10ok : ∀ x ∈ lo10, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo11 : List (ℕ × ℕ) := [(99799779797799799,0x310c003f801dad80004cc025804b00eb801120006a5b44d),(99988888888888999,0x846005f80c97c00129c007f804f034e01dda5800019c005f31800008846d),(99998899899889999,0xe360004cc0160e0008618000ee7f0000194f0b0000025800fb600025a18000779a80041f6d86d),(1001011111111101001,0x9d47bd5e75e00000000001060012d71e00000788e000c2b80039f00211800b051e0000180a2ec70801),(1001100110110011001,0x2dbe30000606aec00000ac060c012e012ce00056019f0067018a2ec7a01),(1010011000001100101,0x42d6b80000b8c019a970000df00658008d700014980016298000354c002f3c003343fc000013fc007d339b00000085627002d6e881),(1011001000001001101,0x40c00c74ee7000000e5c013c094e60004180439472101),(1011100010100011101,0x2d8073c01f5800ffbc3000007f8700037c0453070042e781)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo11ok : ∀ x ∈ lo11, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo12 : List (ℕ × ℕ) := [(1011111110111111101,0x37c01b2e0007501f8000057c014965e7c00000075c0140750f81),(1111111111111111111,0x466b1d01),(1111116616166111111,0xaad8007bb3e00008420f0000077800a0d63030000000202a37000000f87ac000007600dcfbb00000a14241002f80a3a29),(1111118888888111111,0x2470002b009db80019c0026146cc0000003efb77000000874c000698032d800186c00339ec0002a439),(1111141114111411111,0xec1800003f800d300a619),(1111151151511511111,0x3eb00256009c8685b300000001ab7ee560000000996600007747b0000086f2e0000577002076001514d8000025e3978000001399300001001d632821),(1111191111111911111,0x456cc0000dbc38000010c70430000000cd8057024ac001580c1001c000011e0203967801195c7a41),(1111414141414141111,0xce02d8038380022e3bda0619)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo12ok : ∀ x ∈ lo12, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo13 : List (ℕ × ℕ) := [(1111811881881181111,0x155c007ec00f08b730000001ab001feb8c000052e5e0000156001428bb1d39),(1111888881888881111,0x2780cb01a940a4bb000000001701fe4cfab00000000aa91e0000062fdf0000060444b0000005028c4c8a39),(1112111121211112111,0x11ec000d86c00033e0045d9c000019c01fc0b204be5c0000000e66000947d1409),(1113131113111313111,0x7eb60004701a602cee001ea30003b00d4b1df0000008d804b00f12e4a11),(1114141444441414111,0x4c03ac01967000717800152e66e00000067be82c000003181ecc580002fdcb0000124f80a2ec7619),(1115115111115115111,0x148897c000003071e30e0000000ada2ddc0000002af8007ec019e00d5c0007b800520066b1d421),(1119911911191199111,0x34a30006db800925fe00003e7001eb000ac00fac001004fd9d41),(1144141111111414411,0x2f1f780001be009f112f000000432260000b582ffb800000062f80025803969f000012a19)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo13ok : ∀ x ∈ lo13, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo14 : List (ℕ × ℕ) := [(1144444411144444411,0x24601798d3d8000003be7c000064d80003e5870000020dd19),(1161661666661661611,0x11ec00bcd2498c00000013c0bf001dfe0003511d79600000000ed8001ddc9c60000004c050c07a9),(1177111177711117711,0x5bc000c7700195b80011c046000018b803e9600123009e04b01b36c0435f631),(1177111717171117711,0x65e60004ffe00030c00dbe0cec00000028712ac000001fc0146003f19800066c011b005b008603358e0011e4d31),(1181118181818111811,0x1098d3fb0000000a7c90c000016cc0049f80003241b0000003aacc1c39),(1181188818188811811,0x173c0033c03472c0004b97c00003009ac000005757800038de00072238000018600067330000401baafb9),(1181888811188881811,0x49b0005e62e000016c03a271c5e000000075c02b3e0019b2f0a300000003c70019bc000400093b880001f2b639),(1191919919199191911,0x448e0001c5c0034c0280878d141)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo14ok : ∀ x ∈ lo14, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo15 : List (ℕ × ℕ) := [(1211211211121121121,0x1ddf4ff0000000d2b7e000000e7f8b00000197fc000302bcc0000224028bb1d409),(1212222212122222121,0x43ea0160000000a3e0019f91af000000596005e30004c031439368fd09),(1222122211122212221,0x31c045f002b802e016c02414ff74a09),(1222221212121222221,0xacc0004c018c892c000002be34eb0000006574cb000002de004287000023e70001fc062ba95f000000040289e600047df89),(1311313333333131131,0x560064ceb600000247800d6006e0151af80001f18bbf7800000002e01c79c00007c02671560000031864002dfc00087f6811),(1313133113113313131,0xd86f80002d8026000ac001ec02bfe0009f5b00006b01504e73b4a111),(1313331313131333131,0x13311e00003426000ab800812c00008700161780016830009604ee3b2000063ff91),(1331111333331111331,0x4930003b6e00024125c000007d5c8f00000028f001bc02580883091)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo15ok : ∀ x ∈ lo15, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo16 : List (ℕ × ℕ) := [(1331131133311311331,0x17bc00742e000476004e7f48f700000000aec007f01ad800de002603f7c001293abeb000619791),(1333133131313313331,0x350db6600000186a55660000002e8b00065e00d0c010297d4111),(1333311133311133331,0xac0141580004f7000449f8b000000cb01032f000000ec0015c043ac001f0c002440126f3391),(1333331333331333331,0x678000a4e0000dbc3d800007f014bc0029380062a9ebc00000119ac791),(1333333313133333331,0x31c04180df008ea600016c06300a02a06007f791),(1411114144414111141,0x83170001d11c00089c016c0e91780003580960418044d8006eec1e0000052c00008267619),(1411411414141141141,0x197300041600cd0ac000066f9800019c052c9c000063800888c000504201cf28ec19),(1411411441441141141,0x98007005603730047806b0147800113000228380001001aab619)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo16ok : ∀ x ∈ lo16, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo17 : List (ℕ × ℕ) := [(1441441414141441441,0xee00130057152d380000001fc04b003e000db222f00000008f00f700410af72819),(1444411441441144441,0x23dc85580000003b00ce02a1300051c038f005b02bce001fc095c00a12419),(1515515551555155151,0x29abc00011cc700009bc00249d21),(1551551551551551551,0x12418000feff00008e01eb00466b1ec21),(1611166166616611161,0x9eec00007f803a3003185b4c000001d9800423410fc000000033800ac0103b0000341d1429),(1661111661661111661,0x2b01820173f0c000000005270016300af3000fe02ef0025c030d6e00018c0419ac7a9),(1666666666666666661,0x3b802360007fde000031804f291c000001b804de0017012c0301ecfa9),(1711117771777111171,0x1558016c0321cdc0000164b80008df000cb01a7000b2e000538080c00449266000002cedf000039d2980000670093c00adfc00088449c31)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo17ok : ∀ x ∈ lo17, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo18 : List (ℕ × ℕ) := [(1771111717171111771,0x778031cb800045bf6000023c053d800a8ff80003cd30002e754c00000850a31),(1777117111117117771,0x171107300000009808eaf0000002b0000ccecc0000ce0373005f80a430003300170c0006700cb5800200243ba31),(1777177777777717771,0xcb718b8c00000009a48c38000005ef8300001c4ec00012b1),(1811181181811811181,0x52d8003b01904cf8000032600a300ffb2874fc000000002abb32b800000009200043f7b9),(1811881818181881181,0x13580095c000e0c1453000000004c063c8e0000a88cc0000e1d60001a780022f84630000000440009031839),(1881181111111811881,0x68fe0000df01e700aab8005e991a5800000004c00601b300000230a2ec70839),(1881881118111881881,0x2d8071e002780d09d78000019af600009700df002dc3a439),(1991919119119191991,0x217c0037c03579f00000c660010687d41)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo18ok : ∀ x ∈ lo18, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo19 : List (ℕ × ℕ) := [(3113313113113133113,0x1ef00ceea0fc000001470000c9ec000014d22c3f00000003eedc0000b451),(3131333131313331313,0xc604cd600043c00d7e9d800000ac063dd60000fd3001bf30003b01d0d800360f7c000054000c69fa51),(3222323323233232223,0x7e3db800005a5980002c600375c0026ae00030400046de8259),(3232332223222332323,0x3c378001c9f00035630000dee002fb8010617000077ef0001056e0000bb3600f86e8d9),(3323223233323223233,0x162a1b00000717f998000004f0070035800002d815c056d56000060c0146005d6460c0000008daf80004a4116ef43259),(3323232223222323233,0x32b0001a9715c600000000e339e00001aeeb00005b600f7804570028af00030c016c028114043989d59),(3333733377733373333,0xf3c0027818c00753800020a3cac000001ef7398000011d60ff0000001b802ab800eaf99800004580960296f4f9),(3344344343434434433,0x49e000f37f000026078000f30310f0000000b2898c000009e03f80fe03544c00025200a2ec7261)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo19ok : ∀ x ∈ lo19, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo20 : List (ℕ × ℕ) := [(3344444333334444433,0x37fdb260000003ac5700003e9729c000001d7db3800000a38012c00d30c000038060a7d30033db261),(3355333335333335533,0x3916cc00006f8048d5e000044a300029906030000005fd4fd3800000055c30e000002dc86000036bf678000002b0e0ff1dcdfe9),(3355353553553535533,0xe4c00ff6bc000030dc000941047700000001ed4c2c00000046cd58000028e9),(3355553533353555533,0x1624700001defc0002b0f8001138038f0015805b30000cc00b0f300013c03b015a60022808000457be9),(3383338333338333833,0x73bba98000000af8005d1cc0003abc980000633000820700000247a78000000b5860001e6c0039cec000042219e00000093b9800336ba05),(3433333434343333343,0x744f80000ae0f00002e3c380000f9c001700d22703000000906007b808ee1771c000000092c0755ab261),(3433334333334333343,0xee235600000005c07d730002de00696f00003e39eec600000006f7d91800000fb30015ff0007b9ce9c0000000dc0042a38e261),(3433343443443433343,0x1805697b70000022c039cb180000875599c00000073002f00f3c00510004497261)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo20ok : ∀ x ∈ lo20, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo21 : List (ℕ × ℕ) := [(3433443433343443343,0x1e68098000005846c0001e58013db8000fccabfe000000343f000292300012400831f3261),(3434443444443444343,0x2601fc01de00418c000a261),(3443433334333343443,0x7b005960012e000c5b800055ee000b4b2c00012c0170196011c01ddf88261),(3535535355535355353,0x19f006a858000ae04ce46f000000c2c0009d7ec00001760009e00029600020208015d73269),(3535553333333555353,0x17038003c263c00006302bb6429e0000000370008ff00008e017b000dd2ef0000031f0011898269),(3553353335333533553,0x2ae00bb8057b2c00024600936f00003fe004c530002b4770000213002a7ba7ac0004fbd69),(3555533353533355553,0x51c014bc0045f0003b0042c000011c33000000000c0183f780000904ff200011d8d169),(3733777777777773373,0x52d8001301a9803586a2c000004b00bc02279)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo21ok : ∀ x ∈ lo21, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo22 : List (ℕ × ℕ) := [(3773373777773733773,0x4b008394e000020e006fe004b03abf3800010e43000048442b588e93f9),(3773777737377773773,0xbb0019c01ee004c01d806b012c045ec001ee3e0000bba360000102f5bc20679),(3777377377737737773,0x5c33d8000015ab00003601cf00ae01f68380000b780256009607e2e0008301e418001fc0220464853f9),(7222227727277222227,0xa58002e009ef60001ae23c00003dd0ab0000029eda5a380000000d2e000b6004d0e7c0000050600e641eb045),(7222277277727722227,0xbbc002d802df80184c0010600002cff45),(7222722272722272227,0x992df000009e06f8006e007d6002f010cf0f6000001be0040576d100018e4c745),(7337377737377737337,0x3a75c0000aae003803000779d80004edf000151c00d25c000c30011004a951a55),(7337733337333377337,0xe381c00000338002238007878c0002498003358000374c0003d6180004823a08c000a8979855)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo22ok : ∀ x ∈ lo22, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo23 : List (ℕ × ℕ) := [(7373377377737733737,0x633608ebc00000001351ce000014700df008e026600e62600004dc0063ed9b8000001700603306e000000107d3fc0000805a55),(7444474447444744447,0x13002b004a6ba60000035bff000029360005e001ee001f18008465),(7447744444444477447,0xe2d180000aa8c000efab9c00000eb004e80c65),(7447747477747477447,0x75c024798b6000000560095c004f0284760000eb221f00000048444c65),(7447777747477777447,0xbbe8a6000002d8012c1ab70000000033ce0000367004f029ae000b022001b8efe465),(7474747774777474747,0xc180220f0000278012c005c007600e1800545fcf5600013acf65),(7477444477744447747,0x20a22cb80000007600f600c9fa85b0000000822988b80000003477c000144b780001fb0047bcc00006001250c00012a765),(7477744477744477747,0x1cec00dfbe00054934160000006780166009e078700082111ab276765)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo23ok : ∀ x ∈ lo23, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo24 : List (ℕ × ℕ) := [(7575577575757755757,0x19d838000083800af006f98008800e85b0001279f75),(7577575777775757757,0x13006f005b0cc0e00000049f300003e003b0f80002f343e1b000000048f0011f0c000142c0a97f590475),(7666667667667666667,0x10dd7e00000157be00003af8001accc600000ee97538000004ccb5800002f600251c5b8000000eb273800000200c9be000253785),(7677776666666777767,0x1e33ac00002f019d60020c052b8005330007b0016668e00867bf5e485),(7711717771777171177,0x1cc02a3af000005dc0026f003f67f42f000000011c01fef42862c10e435),(7722777222227772277,0x287760000068a4be00000017f0009e004c041b001230015f4ec45),(7727272722272727277,0x40dd18000007f0c0033600ee600157004b014489f8b43cbb745),(7737337777777337377,0x1cf3000146006700dd803ce00699c0000684e0000251855)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo24ok : ∀ x ∈ lo24, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo25 : List (ℕ × ℕ) := [(7737777337337777377,0x570009c419b000000d60000ac00067c032831de0000016f00a5700094c001821a6bf80099cb9855),(7747444447444447477,0xe2541bc0000000e670000c50dec000001a55c0008d780041610300000142fb40465),(7755775775775775577,0x260019801a138000aa4645600000006e4e00002cc000fad800013a6b00000e664f0000000f3d7c3000000012c0a28000b141a75),(7757757555557577577,0x1be008d58000ac06300b587c0000758980005020b7e000ca66475),(7766677777777766677,0x3206000fe07c030001b14c0002ea858000049c00f7000700b0100031a8785),(7772772727272772777,0x449d85800000049c002fc01c086c0000f51bc00005c482b80000039d860000d048002b67445),(7773733373733373777,0x9518005f80047001b08600012b001ba760000f5ca6000036fff0000148001957455),(7774744477744474777,0x24847600000044c0002ac00d160006c0381fe0000cc7eb8c000000670109efdc00000440382de465)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo25ok : ∀ x ∈ lo25, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo26 : List (ℕ × ℕ) := [(7774747744477474777,0x25b5d07c00000013d80362423bf00000007b8057f800049c000bc01cfd80001bd316c0000017223000052000205700002cb6465),(7775555555555555777,0xe3c9e0000282276000002b008baf00002ec00681e415600000002810dc7be8275),(7777333777773337777,0x1988c50c00000025f800158067019603212e90c0000002ec02d5c00167a601478e455),(7777373337333737777,0x2ddc000b7560001e62600030601be01f380004c00011f00002e0102cff8000016c04841852a70f45a55),(7777666676766667777,0x31300003004cf001581a2c0000094e00106c00096011ce204b00000009601200329ce485),(7777772727272777777,0x1b2678000181801756a6578000000355b42b3000000016fc00155087000003e78d80000aa1051c1a7a45),(7778888778778888777,0x48c2b800003ac03494f00006610b00000331c0004b00c2541f001c90f495),(7779997799977999777,0x907001b93e00001c0273ce000047fb00014e01658012c01f6f00050864a5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo26ok : ∀ x ∈ lo26, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo27 : List (ℕ × ℕ) := [(7788777877787778877,0x3f25800050cd80003cdc000bafc000a5eccb9c0000000c52786b700006a1e495),(7788877878787788877,0x14fb6c00006ce0000f800557001751c4e0000038c056351b000003364e00018559b800000410008979795),(7788878877788788877,0xa58005ebc0002f2db00003ca5f8000056ab138600000006bf700018126d70000001a38009fe0057015195),(7888787888887878887,0x2c6390b000000714e00014a2f3570000000033000ebe5c000002e008ae0008d801830b2980000015c0b02c000300b2c4c0006816495),(7977777997997777797,0x69c025e015f80000000005011c00000003083d98000001580ceec0005ae0012003f46000164fa5),(7997777779777777997,0x56c600056e00ea700076005c005e0580000f224c0000d75de000010801463ea000015727a5),(9191991919191991919,0x398000980cc98005f803d882dc0000000bbc00020c0134dc000378042c0313c00478042145e318000f3474c5),(9292222229222222929,0xcbbbd6c0000000e60039804580c2d8001d80e3fe7f7800000024b58d0730d5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo27ok : ∀ x ∈ lo27, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo28 : List (ℕ × ℕ) := [(9292922292922292929,0x25a08cf8000001cb8015758000eb0054d538000017801581ac00000b700c7c012c054561fb0001e4fc8d5),(9292922929292292929,0x23802b00b70034ff00011967dcd8000000304eaec180000001e9c00cb0088c75b80000000068f6000000469d2d5),(9299999299929999929,0x3f8000430edc000009e07d02780000ad660000bb0031c032b0011c043976de000000d86001410fca3f0000099bad5),(9449994499944999449,0xc6019c02b00c3800001e72c0002a3fa3e0000000fc1798000008f01be010f001580200c52ea000079abaf5),(9449999999999999449,0xec04cc00c43c0000330023af7b800000986000e6003300e78024a3ea86eae50f5),(9494994994994994949,0x6380d0cc0013c015800035ef000003fde7e000008e003b0038e00b16001420050869f5),(9888989988899898889,0x2e03e3007548e00006470008e02580defe1800000cba600014b00504015effa86d),(9911119919199111199,0xbad00c0000006b8012700472c00062c6000199580038f006f80c4ceac000007780120089d74cc5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo28ok : ∀ x ∈ lo28, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo29 : List (ℕ × ℕ) := [(9944944499944494499,0xb70016237dc0000011e0c000caeb0000d5af1e00000266010fc00ae048c00191850b00000000c200dd6dc0000493df5),(9944994499944994499,0xbf60010e6e8c0000030fe000167e0001370006f1c0007271f000010563fb800000036fed38000001be02dff1e6000000c300bab001480733c8c00007fcff5),(9955955999995595599,0x1b80316fb800004b807c557db0000002d8023b71e780000001dde000504e00008ec000a8e000af0a300000080a8768000878e80d),(9977979777779797799,0x18c09d67c00015b780018dd0d800001402ec00007cc0027e001f7a51eb80000001cecc000b606980e60c001b9c009090504d),(9989989898989899899,0xf6b000658017bb2d1e000000117e0039f9e8e0000001a43f7ec000000010986000010404fad8a6d),(9989989999999899899,0x12ee0027dc0064cf000195cfe0c00000075c02a130003580283d8cb80000004cb0022126d),(9994494444444944999,0x3699e0001c60200a654e0000001d7b8002781263000df000b80046b600019e7e9e600000016a626fc0000004cc00da635160000000801703ed028f5),(9998899999999988999,0x2d8027bd260000037c06b78004ffdc0000b602bc63b800000d602e70010600492042fbf337d2506d)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo29ok : ∀ x ∈ lo29, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def lo30 : List (ℕ × ℕ) := [(9998988989898898999,0xce3000afb0004ce4f00000d7feb00000881c00040e8081800000022c079b8c1800000ae0081f3710028bce46d),(9999191191911919999,0x497e2c00002a2f600000a600325c00665700011c0630087e0014e003bd5c00004b010c551a2c5),(9999191999991919999,0x9430000ea2f00014eb7060000036d80027c009fe0041f13c5980000000e7bff000013c00384cb000000723000a3f001fb0048100053f5ac5),(9999222929292229999,0x4a60072370000cbef0000fe5f0000bc5a1cf0000000480b00001d80140000055dad5),(9999229999999229999,0x8dfc0001c299a4360000000072fc000d08f80003dc0227b0c000015e005d2c000b75d500107bdf4d5),(9999888998998889999,0x19e001fc004700763580003098012c03d0e000510c41b8b9dd286d),(9999999889889999999,0x34c0630285801d18002c60009802d5c00000001f00177160002581afa180000000a2cb04b6ba286d),(9999999992999999999,0x70778b7bee0000000005dd4300001b556000137f0007c8300002ee0006f0094e005b60066ae028e6000773d14d5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem lo30ok : ∀ x ∈ lo30, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def positiveRows : List (ℕ × ℕ) := ((((lo0 ++ (lo1 ++ lo2)) ++ ((lo3 ++ lo4) ++ (lo5 ++ lo6))) ++ (((lo7 ++ lo8) ++ (lo9 ++ lo10)) ++ ((lo11 ++ lo12) ++ (lo13 ++ lo14)))) ++ ((((lo15 ++ lo16) ++ (lo17 ++ lo18)) ++ ((lo19 ++ lo20) ++ (lo21 ++ lo22))) ++ (((lo23 ++ lo24) ++ (lo25 ++ lo26)) ++ ((lo27 ++ lo28) ++ (lo29 ++ lo30)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem hitsActual (p : ℕ) (hm : p ∈ answers.filter (· != 11)) : IsTerm p := by
  have sameRows : positiveRows.map Prod.fst = answers.filter (· != 11) := by decide +kernel
  rw [← sameRows] at hm
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  exact lowerCheck_sound (((goodAppend (goodAppend (goodAppend (goodAppend lo0ok (goodAppend lo1ok lo2ok)) (goodAppend (goodAppend lo3ok lo4ok) (goodAppend lo5ok lo6ok))) (goodAppend (goodAppend (goodAppend lo7ok lo8ok) (goodAppend lo9ok lo10ok)) (goodAppend (goodAppend lo11ok lo12ok) (goodAppend lo13ok lo14ok)))) (goodAppend (goodAppend (goodAppend (goodAppend lo15ok lo16ok) (goodAppend lo17ok lo18ok)) (goodAppend (goodAppend lo19ok lo20ok) (goodAppend lo21ok lo22ok))) (goodAppend (goodAppend (goodAppend lo23ok lo24ok) (goodAppend lo25ok lo26ok)) (goodAppend (goodAppend lo27ok lo28ok) (goodAppend lo29ok lo30ok)))))) x hx)

theorem member_actual (p : ℕ) (hm : p ∈ answers) : IsTerm p := by
  by_cases h : p = 11
  · subst p
    exact eleven
  exact hitsActual p (List.mem_filter.mpr ⟨hm, by simpa using h⟩)

theorem cover_all (p : ℕ) (ht : IsTerm p) (hb : p < 100^10)
    (hc : (Nat.digits 10 p).toFinset.card ≤ 2) : p ∈ answers := by
  have bound : (Nat.digits 10 p).length ≤ 20 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr (by simpa using hb)
  rcases Nat.even_or_odd (Nat.digits 10 p).length with ev | od
  · have dvd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq ht.2.1) ev
    obtain h | e := ht.1.eq_one_or_self_of_dvd 11 dvd
    · omega
    · have hp : p = 11 := e.symm
      subst p
      decide +kernel
  · obtain ⟨k, hk⟩ := od
    have klt : k < 10 := by omega
    interval_cases k
    · exact c1cover p ht (by omega) (by simpa [c1mode] using hc)
    · exact c2cover p ht (by omega) (by simpa [c2mode] using hc)
    · exact c3cover p ht (by omega) (by simpa [c3mode] using hc)
    · exact c4cover p ht (by omega) (by simpa [c4mode] using hc)
    · exact c5cover p ht (by omega) (by simpa [c5mode] using hc)
    · exact c6cover p ht (by omega) (by simpa [c6mode] using hc)
    · exact c7cover p ht (by omega) (by simpa [c7mode] using hc)
    · exact c8cover p ht (by omega) (by simpa [c8mode] using hc)
    · exact c9cover p ht (by omega) (by simpa [c9mode] using hc)
    · exact c10cover p ht (by omega) (by simpa [c10mode] using hc)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem exact_count : OMA.R_oeis_a376118_R1_H2_R1.H1 := by
  have attrib : answers.all (fun p => decide (p < 100^10 ∧ (Nat.digits 10 p).toFinset.card ≤ 2)) = true := by decide +kernel
  have he : {p : ℕ | IsTerm p ∧ p < 100^10 ∧ (Nat.digits 10 p).toFinset.card ≤ 2}
      = (↑answers.toFinset : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    refine ⟨fun ⟨ht,hb,hc⟩ => cover_all p ht hb hc, fun hm => ⟨member_actual p hm,?_⟩⟩
    exact of_decide_eq_true (List.all_eq_true.mp attrib p hm)
  change Set.ncard {p : ℕ | IsTerm p ∧ p < 100^10 ∧ (Nat.digits 10 p).toFinset.card ≤ 2} = 249
  have nd : answers.Nodup := by decide +kernel
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]
  rfl
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1.H1 := CryptPrime.PacketNew.exact_count
