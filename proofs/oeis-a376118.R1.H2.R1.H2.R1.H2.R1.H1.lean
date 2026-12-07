import OMAReductions.R_oeis_a376118_R1_H2_R1_H2_R1_H2_R1

/-! Each finite row is certified by modular arithmetic, not just a probable-prime test.
The packet machinery is adapted from the length-17 certificates merged in #180803.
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
/-! Fast Pocklington certificates when a single prime factor suffices. -/
theorem residue_nat (n a e : Nat) (he : e < 2^80) : residue n a e = a^e % n := by
  rw [residue_spec he, ← Nat.cast_pow, ZMod.val_natCast]

def pockTest (n q b : Nat) := decide (1 < n ∧ n < q*q ∧ q < 2^80 ∧ 1 ≤ b) &&
  residue n b q == 1 && (b-1).gcd n == 1

theorem pock_sound {n q b : Nat} (hq : q.Prime) (ok : pockTest n q b = true) : n.Prime := by
  simp only [pockTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn,big,qlim,hb⟩,one⟩,cop⟩ := ok
  have hn0 : 0 < n := by omega
  by_contra bad
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hm : b^q ≡ 1 [MOD n] := by
    change b^q % n = 1 % n
    rw [← residue_nat n b q qlim, one, Nat.mod_eq_of_lt hn]
  have hz : (b : ZMod p)^q = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd hpn)
  have hnz : (b : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_pow hq.ne_zero] at hz
    exact zero_ne_one hz
  have hn1 : (b : ZMod p) ≠ 1 := by
    intro e
    have hmod : b ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa only [Nat.cast_one] using e)
    have hd : p ∣ b-1 := (Nat.modEq_iff_dvd' hb).mp hmod.symm
    have both := Nat.dvd_gcd hd hpn
    rw [cop] at both
    exact hp.not_dvd_one both
  have horder : orderOf (b : ZMod p) = q := by
    obtain h | h := (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hz)
    · exact (hn1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have qdvd : q ∣ p-1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have qle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) qdvd
  have pq : q ≤ p := by omega
  have sq : p*p ≤ n := by simpa [p,pow_two] using (Nat.minFac_sq_le_self hn0 bad)
  exact (not_le_of_gt big) ((Nat.mul_le_mul pq pq).trans sq)

def verify (trial : Trial) (base : Nat) : Nat → (n : Nat) → Nat → Option (Verified n)
  | 0,_,_ => none
  | fuel+1,n,bits =>
    if n ≤ base then
      if h : quickSmall n = true then some ⟨bits,quickSmall_sound h⟩ else none
    else if bits%2=1 then do
      let (a,args) := gamma (bits/2) 16 0
      let (small,r) := groupedPeel trial (n-1) []
      let (large,rest) := peelBig 32 r args
      let q := (small++large).foldl max 0
      let m := (n-1)/q
      let qb ← verify trial base fuel q rest
      let b := residue n (a+1) m
      if ok : pockTest n q b = true then
        pure ⟨qb.rest,pock_sound qb.prime ok⟩
      else none
    else Id.run do
      let (v,b) := gamma (bits/2) 16 0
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
namespace CryptPrime.Stream
open OMA.S_oeis_a376118

abbrev ExplicitFrame := Nat × Nat × Nat
abbrev ExplicitEntry := Nat × List ExplicitFrame

/-- Each suffix letter uses four bits, starting with the first letter. -/
def tailLetters (d b : Nat) : List Nat := (List.range d).map (fun j => (b/16^j)%16)

def frameKeys (pre : List Nat) (d : Nat) (row : ExplicitFrame) : List (List Nat) :=
  (List.range row.1).map (fun j => pre ++ tailLetters d (row.2.1 / 16^(d*j)))

/-- Compare the coverage once per prefix, rather than regenerate the list of
extensions at each primality subcheck. -/
def explicitValid (trial : Trial) (answers : List Nat) (mode : Nat → Bool)
    (cut depth : Nat) (e : ExplicitEntry) : Bool :=
  let pre := readPrefix 10 e.1
  decide (e.2.flatMap (frameKeys pre depth) = (extensions cut depth pre).filter
      (fun t => mode t.toFinset.card)) &&
    e.2.all (fun f => boundedFrame trial (frameKeys pre depth f) answers f.2.2)

theorem explicitValid_sound {trial : Trial} {answers : List Nat} {mode : Nat → Bool}
    {cut depth : Nat} {e : ExplicitEntry} (valid : explicitValid trial answers mode cut depth e = true) :
    Captures ((extensions cut depth (readPrefix 10 e.1)).filter (fun t => mode t.toFinset.card)) answers := by
  simp only [explicitValid,Bool.and_eq_true,decide_eq_true_eq] at valid
  intro t ht p hp sig
  rw [← valid.1] at ht
  obtain ⟨f,hf,ht⟩ := List.mem_flatMap.mp ht
  have ok := List.all_eq_true.mp valid.2 f hf
  exact boundedFrame_sound ok t ht p hp sig

theorem explicitCoverage {trial : Trial} {answers : List Nat} {cut depth j : Nat}
    {mode : Nat → Bool} {prefMode : List Nat → Bool} (eqLen : j+1=cut+depth)
    (rows : List ExplicitEntry)
    (complete : rows.map (fun e => readPrefix 10 e.1) = (keysOf cut).filter prefMode)
    (all : ∀ e ∈ rows, explicitValid trial answers mode cut depth e = true)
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
  exact explicitValid_sound (all e mem) t
    (List.mem_filter.mpr ⟨he,symbolsCount sig ▸ selected⟩) p hp sig

end CryptPrime.Stream

namespace CryptPrime.PacketNew
open CryptPrime.Stream OMA.S_oeis_a376118
def trial : Trial := [(0x1c443f2f861d29c3a,[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]),(0xcbadfa429cce372785e4e53da7,[59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),(0x8667de4dc3a6791d5260ea82afd883,[137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]),(0x18fff02e26261079121f13b5d127efec9,[227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]),(0xfb3a2e2b7a912ba638bcd1ad63e3cf6ad1,[313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409]),(0x2b36d26a9127100a6890fc77c9925f85d953,[419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503]),(0x50b7f3ca2087c69c20ac11fbf32ef6e4e1153,[509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613]),(0x3efcd084e667c855f19eb5c6c8ea119a7b2189,[617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719]),(0x307f14315d45758412383e07ae6cf15b045d01d,[727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]),(0x18d9c0f87c89b6c258071aa0760b134a7883db05,[829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941]),(0xaa45e363633ab2c42083,[947,953,967,971,977,983,991,997])]

def c1mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1000210))
def c1valid := explicitValid trial [] c1mode 1 0
theorem c1good (xs : List ExplicitEntry) (h : xs.all c1valid = true := by
  simp only [List.all_cons,List.all_nil,c1valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c1valid e = true := List.all_eq_true.mp h
abbrev c1empty : List ExplicitEntry := []
theorem c1emptyok : ∀ e ∈ c1empty, c1valid e = true := by simp
set_option maxRecDepth 50000 in
def c1rows : List ExplicitEntry := c1empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c1cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 1)
    (selected : c1mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1000210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=0) (cut:=1) (depth:=0)
    (prefMode:=c1pref) (by decide) c1rows (by decide +kernel) c1emptyok hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 1 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c2mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1000210))
def c2valid := explicitValid trial [] c2mode 2 0
theorem c2good (xs : List ExplicitEntry) (h : xs.all c2valid = true := by
  simp only [List.all_cons,List.all_nil,c2valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c2valid e = true := List.all_eq_true.mp h
abbrev c2g0 : List ExplicitEntry := [(72,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c2g0ok : ∀ e ∈ c2g0, c2valid e = true := c2good c2g0
set_option maxRecDepth 50000 in
def c2rows : List ExplicitEntry := c2g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c2cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 3)
    (selected : c2mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1000210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=1) (cut:=2) (depth:=0)
    (prefMode:=c2pref) (by decide) c2rows (by decide +kernel) c2g0ok hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 2 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c3mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1000210))
def c3valid := explicitValid trial [] c3mode 3 0
theorem c3good (xs : List ExplicitEntry) (h : xs.all c3valid = true := by
  simp only [List.all_cons,List.all_nil,c3valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c3valid e = true := List.all_eq_true.mp h
abbrev c3g0 : List ExplicitEntry := [(520,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3g0ok : ∀ e ∈ c3g0, c3valid e = true := c3good c3g0
set_option maxRecDepth 50000 in
def c3rows : List ExplicitEntry := c3g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 5)
    (selected : c3mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1000210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=2) (cut:=3) (depth:=0)
    (prefMode:=c3pref) (by decide) c3rows (by decide +kernel) c3g0ok hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 3 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c4mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1000210))
def c4valid := explicitValid trial [] c4mode 4 0
theorem c4good (xs : List ExplicitEntry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4g0 : List ExplicitEntry := [(5248,[]),(4104,[]),(5640,[(1,0x0,0xc945a)]),(4744,[(1,0x0,0x189d2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4g0ok : ∀ e ∈ c4g0, c4valid e = true := c4good c4g0
set_option maxRecDepth 50000 in
def c4rows : List ExplicitEntry := c4g0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 7)
    (selected : c4mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1000210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=3) (cut:=4) (depth:=0)
    (prefMode:=c4pref) (by decide) c4rows (by decide +kernel) c4g0ok hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 4 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c5mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1000210))
def c5valid := explicitValid trial [] c5mode 5 0
theorem c5good (xs : List ExplicitEntry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5g0 : List ExplicitEntry := [(49152,[]),(50688,[(1,0x0,0x3642802)]),(41088,[]),(33920,[]),(42624,[(1,0x0,0x140cd9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g0ok : ∀ e ∈ c5g0, c5valid e = true := c5good c5g0
abbrev c5g1 : List ExplicitEntry := [(32776,[]),(34312,[(1,0x0,0x109412)]),(46600,[(1,0x0,0xc4daa)]),(37448,[]),(49736,[(1,0x0,0xa0220a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g1ok : ∀ e ∈ c5g1, c5valid e = true := c5good c5g1
abbrev c5g2 : List ExplicitEntry := [(37000,[(1,0x0,0x300db2)]),(49288,[(1,0x0,0x2a1852)]),(33416,[(1,0x0,0x280262)]),(42120,[(1,0x0,0x2550a)]),(38536,[(1,0x0,0x900222)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g2ok : ∀ e ∈ c5g2, c5valid e = true := c5good c5g2
abbrev c5g3 : List ExplicitEntry := [(50824,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5g3ok : ∀ e ∈ c5g3, c5valid e = true := c5good c5g3
set_option maxRecDepth 50000 in
def c5rows : List ExplicitEntry := ((c5g0 ++ c5g1) ++ (c5g2 ++ c5g3))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 9)
    (selected : c5mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1000210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=4) (cut:=5) (depth:=0)
    (prefMode:=c5pref) (by decide) c5rows (by decide +kernel) (goodAppend (goodAppend c5g0ok c5g1ok) (goodAppend c5g2ok c5g3ok)) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 5 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c6mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1000210))
def c6valid := explicitValid trial [] c6mode 6 0
theorem c6good (xs : List ExplicitEntry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6g0 : List ExplicitEntry := [(278528,[]),(280064,[(1,0x0,0x1d2184066da2)]),(378368,[(1,0x0,0x9b05f75c812)]),(327808,[]),(426112,[(1,0x0,0x1b6cc8d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g0ok : ∀ e ∈ c6g0, c6valid e = true := c6good c6g0
abbrev c6g1 : List ExplicitEntry := [(270464,[]),(409728,[(1,0x0,0xa1939bc6)]),(263296,[]),(345216,[(1,0x0,0x4c4da2)]),(443520,[(1,0x0,0x10dcdaa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g1ok : ∀ e ∈ c6g1, c6valid e = true := c6good c6g1
abbrev c6g2 : List ExplicitEntry := [(329344,[(1,0x0,0x619965752)]),(427648,[(1,0x0,0xa00d82)]),(272000,[(1,0x0,0xdaad8545f8a)]),(370304,[(1,0x0,0x6e4d036)]),(341632,[(1,0x0,0xf53d0421e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g2ok : ∀ e ∈ c6g2, c6valid e = true := c6good c6g2
abbrev c6g3 : List ExplicitEntry := [(439936,[(1,0x0,0xdb20ff712)]),(411264,[(1,0x0,0x36e0880dea)]),(262152,[]),(430088,[(1,0x0,0x36691b86)]),(442376,[(1,0x0,0x30250dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g3ok : ∀ e ∈ c6g3, c6valid e = true := c6good c6g3
abbrev c6g4 : List ExplicitEntry := [(426504,[(1,0x0,0xa101c9f32)]),(299528,[]),(311816,[(1,0x0,0x17cf50f29e862)]),(410120,[(1,0x0,0x593f0102)]),(263688,[(1,0x0,0x6c8b022)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g4ok : ∀ e ∈ c6g4, c6valid e = true := c6good c6g4
abbrev c6g5 : List ExplicitEntry := [(361992,[(1,0x0,0x469e809202e)]),(431624,[(1,0x0,0xd915a)]),(275976,[(1,0x0,0x600727a852)]),(374280,[(1,0x0,0x6c50a)]),(443912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g5ok : ∀ e ∈ c6g5, c6valid e = true := c6good c6g5
abbrev c6g6 : List ExplicitEntry := [(426056,[(1,0x0,0x30c70172)]),(299080,[]),(311368,[(1,0x0,0x1830b00a)]),(409672,[(1,0x0,0x1189b26)]),(295496,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g6ok : ∀ e ∈ c6g6, c6valid e = true := c6good c6g6
abbrev c6g7 : List ExplicitEntry := [(266824,[]),(279112,[(1,0x0,0x13e12032)]),(427592,[(1,0x0,0x3662812)]),(300616,[(1,0x0,0x1432222)]),(439880,[(1,0x0,0xe804da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g7ok : ∀ e ∈ c6g7, c6valid e = true := c6good c6g7
abbrev c6g8 : List ExplicitEntry := [(312904,[(1,0x0,0x8498a)]),(411208,[(1,0x0,0x6d88c4a)]),(295048,[(1,0x0,0x6c890e6)]),(266376,[(1,0x0,0x6da0206dca)]),(336008,[(1,0x0,0x1289ca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g8ok : ∀ e ∈ c6g8, c6valid e = true := c6good c6g8
abbrev c6g9 : List ExplicitEntry := [(434312,[(1,0x0,0x1134316)]),(278664,[(1,0x0,0x8efc4482a)]),(262792,[(1,0x0,0x4220a)]),(332424,[(1,0x0,0x30f0d82)]),(430728,[(1,0x0,0x140475ef6a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g9ok : ∀ e ∈ c6g9, c6valid e = true := c6good c6g9
abbrev c6g10 : List ExplicitEntry := [(303752,[(1,0x0,0xbc466)]),(344712,[(1,0x0,0x4e8a182)]),(443016,[]),(328840,[(1,0x0,0x131f4291a)]),(427144,[(1,0x0,0xdcb4daa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g10ok : ∀ e ∈ c6g10, c6valid e = true := c6good c6g10
abbrev c6g11 : List ExplicitEntry := [(300168,[(1,0x0,0x36dc1b66)]),(271496,[(1,0x0,0x1b436dd2)]),(312456,[(1,0x0,0x132581a)]),(410760,[(1,0x0,0x5819402)]),(296584,[(1,0x0,0xdb62383a83a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g11ok : ∀ e ∈ c6g11, c6valid e = true := c6good c6g11
abbrev c6g12 : List ExplicitEntry := [(267912,[(1,0x0,0x43101f5a)]),(366216,[(1,0x0,0x1c4f8060dba)]),(337544,[(1,0x0,0x47cd3565ba22)]),(435848,[]),(308872,[(1,0x0,0x1b4212)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g12ok : ∀ e ∈ c6g12, c6valid e = true := c6good c6g12
abbrev c6g13 : List ExplicitEntry := [(280200,[]),(378504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6g13ok : ∀ e ∈ c6g13, c6valid e = true := c6good c6g13
set_option maxRecDepth 50000 in
def c6rows : List ExplicitEntry := (((c6g0 ++ (c6g1 ++ c6g2)) ++ ((c6g3 ++ c6g4) ++ (c6g5 ++ c6g6))) ++ ((c6g7 ++ (c6g8 ++ c6g9)) ++ ((c6g10 ++ c6g11) ++ (c6g12 ++ c6g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 11)
    (selected : c6mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1000210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=5) (cut:=6) (depth:=0)
    (prefMode:=c6pref) (by decide) c6rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c6g0ok (goodAppend c6g1ok c6g2ok)) (goodAppend (goodAppend c6g3ok c6g4ok) (goodAppend c6g5ok c6g6ok))) (goodAppend (goodAppend c6g7ok (goodAppend c6g8ok c6g9ok)) (goodAppend (goodAppend c6g10ok c6g11ok) (goodAppend c6g12ok c6g13ok)))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 6 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c7mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1000210))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2113536,[]),(2115072,[(1,0x0,0x1eb7e841001727b2)]),(2213376,[(1,0x0,0x23830653a5a)]),(2162816,[]),(2261120,[(1,0x0,0x4c09479aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2105472,[]),(2244736,[(1,0x0,0xf6bb0eec13ff2a)]),(2098304,[]),(2180224,[(1,0x0,0x1b6d90c1e2)]),(2278528,[(1,0x0,0x18a0dcfe1c1c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2164352,[(1,0x0,0x506363cc0a7a782)]),(2262656,[(1,0x0,0x181747b236da2)]),(2107008,[(1,0x0,0x12d26ad980a)]),(2205312,[(1,0x0,0x5804dab8c982)]),(2176640,[(1,0x0,0x48533a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2274944,[(1,0x0,0x48305879c76a)]),(2246272,[(1,0x0,0x378bbcdba6)]),(2097160,[]),(2265096,[(1,0x0,0x36c5d0a)]),(2277384,[(1,0x0,0x1a861a07d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2261512,[(1,0x0,0x193461b2)]),(2134536,[]),(2146824,[(1,0x0,0x64536db64e)]),(2245128,[(1,0x0,0x6dabea1eb301f27a2)]),(2098696,[(1,0x0,0x42616)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2197000,[(1,0x0,0x510912)]),(2266632,[(1,0x0,0x6d988dd2)]),(2110984,[(1,0x0,0x99b912)]),(2209288,[(1,0x0,0x1b0201847a2)]),(2278920,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2261064,[(1,0x0,0x1a06fcc100a)]),(2134088,[]),(2146376,[(1,0x0,0x26a98a)]),(2244680,[(1,0x0,0x2c10dd01a)]),(2130504,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2101832,[]),(2114120,[(1,0x0,0x3686dba)]),(2262600,[(1,0x0,0xca006d8a)]),(2135624,[(1,0x0,0x9ab6c583062)]),(2274888,[(1,0x0,0x8e20a3406)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2147912,[(1,0x0,0xdc11b2)]),(2246216,[(1,0x0,0xc0943a1118a)]),(2130056,[(1,0x0,0x6411b0f4f6)]),(2101384,[(1,0x0,0x4db451f2)]),(2171016,[(1,0x0,0x4620a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2269320,[(1,0x0,0x36dd884e)]),(2113672,[(1,0x0,0x37a330f3009eba4a)]),(2097800,[(1,0x0,0x60ae7c8099846)]),(2167432,[(1,0x0,0x613dfd83241b2)]),(2265736,[(1,0x0,0x1b6c4371f3a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2138760,[(1,0x0,0x124ea0652df46a)]),(2179720,[(1,0x0,0x9f91b36)]),(2278024,[]),(2163848,[(1,0x0,0x10560d82)]),(2262152,[(1,0x0,0x86dd61c2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2135176,[(1,0x0,0xf93c83ca0d92)]),(2106504,[(1,0x0,0x308fdd42894673a)]),(2147464,[(1,0x0,0x1b6440253f9a)]),(2245768,[(1,0x0,0x19073052146102a)]),(2131592,[(1,0x0,0x1b15861f742)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2102920,[(1,0x0,0x36dc1b6d8a)]),(2201224,[(1,0x0,0x1b6f9196744006)]),(2172552,[(1,0x0,0x2156036)]),(2270856,[]),(2143880,[(1,0x0,0x42a1b6ee)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2115208,[]),(2213512,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g13ok : ∀ e ∈ c7g13, c7valid e = true := c7good c7g13
set_option maxRecDepth 50000 in
def c7rows : List ExplicitEntry := (((c7g0 ++ (c7g1 ++ c7g2)) ++ ((c7g3 ++ c7g4) ++ (c7g5 ++ c7g6))) ++ ((c7g7 ++ (c7g8 ++ c7g9)) ++ ((c7g10 ++ c7g11) ++ (c7g12 ++ c7g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 13)
    (selected : c7mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1000210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=6) (cut:=7) (depth:=0)
    (prefMode:=c7pref) (by decide) c7rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c7g0ok (goodAppend c7g1ok c7g2ok)) (goodAppend (goodAppend c7g3ok c7g4ok) (goodAppend c7g5ok c7g6ok))) (goodAppend (goodAppend c7g7ok (goodAppend c7g8ok c7g9ok)) (goodAppend (goodAppend c7g10ok c7g11ok) (goodAppend c7g12ok c7g13ok)))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c8mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1000210))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2113536,[(1,0x7,0x8c00e04f3324a)]),(2115072,[(4,0x7430,0xf6b4f20115bfa4db0027f7a1b60c805573c55abe802ba6f2736c5880a7b26)]),(2213376,[(4,0x7430,0x86db892868168661b0af42224880687f62e473990dd1bdfb66)]),(2162816,[(1,0x7,0x1b602e0879290601a6cfaa)]),(2261120,[(4,0x7520,0x1ac2d437333669f63911b10022c7c93d03369cd4248069da3b3600020a799b603d8cf06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2105472,[(1,0x7,0x36db630308bfa2)]),(2244736,[(4,0x7420,0x182069b0c61500d425f272db54d877357136f13605cdded0e81574ff62)]),(2098304,[(1,0x7,0x18273bdf1b66e)]),(2180224,[(4,0x7420,0x4e3c02cce6341fa1403a7d30c26874867b3a43942801300702)]),(2278528,[(4,0x5420,0x21a91eba183405b7e528362843a236c0533f6610c01f4f92081b2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2164352,[(4,0x7320,0x36c0b9fa4400683eaa01bfb80da1c2937c0920c93628436d59d8f79e2)]),(2262656,[(4,0x5320,0x10182750e1c418636d98e3f47a4140d52c12f9da0010279a)]),(2107008,[(4,0x7320,0x180191fb6cb03293b5120f0113f9c9b60017478a200665800b0385b185a6db666c0d3fdfce)]),(2205312,[(4,0x7320,0x36dc0588d1c223adb0260433736052bd825b64983707db85b7ae)]),(2176640,[(4,0x7320,0x200d87ca3002c673046204dce7c84362d607452281b05b0d0e7d06d401d5ec4a8180a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2274944,[(4,0x5320,0x11b04db24d80419e4219a9b6f086db9ee66c39c0e1264e)]),(2246272,[(4,0x4320,0x656c2f60c54c936c4c0d3de25147a1d06ad06d1d0c8db2)]),(2097160,[(1,0x7,0xc113046937ea)]),(2265096,[(4,0x7510,0xe97b0cc7a040db932324430450cfa224e24db04971bd5619a)]),(2277384,[(4,0x5410,0x830fa64cc00300037bfc469fe228be6698150bc2200a2eff246c466c72a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2261512,[(4,0x7510,0x67f6a0e26ad8402c80989f40244fd0c59b00080fc161271a6a4d5d1a)]),(2134536,[(1,0x7,0x1a9e9b44020009fbfea)]),(2146824,[(4,0x7410,0x6d48010b79a1b028bbe0b67a291a42626f1720e6da2)]),(2245128,[(4,0x7410,0x86cc390665049b02b33e66537fe1646c1b11b5d8242010bc719b06c557f2)]),(2098696,[(4,0x7310,0x303e6d2846f530b84c01a5b3034836dfa6294bd01105bf11d8f6240d1f141b26)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2197000,[(4,0x7310,0x6d8db2c505e74c1483be56cfa24e829e5346d836c090669e9b23045aded92)]),(2266632,[(4,0x5310,0x189ab708c06f11ec1860db08c19b6260c25c096a9a2)]),(2110984,[(4,0x7310,0xdb62636c0515b0e9b6cddb6c51a3fc02f67c160305be08ccbc022b6a126d92)]),(2209288,[(4,0x7310,0x36d8aae7539b121cc66124c1dc3ff16143c4c22)]),(2278920,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2261064,[(4,0x7510,0x11201403ea3c93669a1f274d0530349b48000818a60797ff013ae8dca)]),(2134088,[(1,0x7,0x120ed6d9a)]),(2146376,[(4,0x7410,0x36ac86030c7c2082c022c0fa0111f9020d36c42)]),(2244680,[(4,0x7410,0x135140db05003f0df66d9a6db530a534c6a190965006)]),(2130504,[(1,0x7,0x1850e6dea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2101832,[(1,0x7,0x13202dca)]),(2114120,[(4,0x7410,0xc3917405a4018460407ff9941936040ae3314458032e762)]),(2262600,[(4,0x5310,0x59df9002633e68cc02041a074ca0ca1b6a903b3fda140a)]),(2135624,[(4,0x7310,0x36d10326d01236dba50c5c5f9dee4e0c1da3b9236e0df2)]),(2274888,[(4,0x5310,0x26c936c1c9b36dbe4db44c586c6224634632832)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2147912,[(4,0x4310,0xdb15823435b03c72f62b1ae5773cd918610b434c0b1ba1321aa)]),(2246216,[(4,0x4310,0x2edd887146b840ec41667f9b184b068290347fb0123bfa1b886502203e504a)]),(2130056,[(4,0x7210,0x26dc1bc480fe2f036dea68ab833987a6d1be4c90b60060dfe2)]),(2101384,[(4,0x7210,0x219998f454f57dd74706d924dc9b7cc4340212)]),(2171016,[(4,0x7210,0x31b10feddb6ca0890032b7e96c8b15660a86ecd82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2269320,[(4,0x5210,0x1068db484a0c94d908140c99eb9f62c4300509e088094079034293bec0a)]),(2113672,[(4,0x4210,0x801a89f2e62e74271095907e8565e00be7e0c0227f67c4706dca)]),(2097800,[(4,0x7210,0x2877081c42db0f11026c0fe981e9672169430302e5f6d1b1a6ee9021ea)]),(2167432,[(4,0x7210,0x1bd4da3236dcd8a6d04f0a380db00db3d122316002)]),(2265736,[(4,0x5210,0x6dfa3226f988d834c7a003b0fca4c920db00d8bdd1eadc811b16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2138760,[(4,0x7210,0x43704dd9826657b1585f20e9097b6c6d800737e8ce1aae9e710da2)]),(2179720,[(4,0x4210,0x6db11501fa6dc298601116101b41aa7b108b93d2cdb136c1e)]),(2278024,[]),(2163848,[(4,0x7210,0x46c5205ed9f354a00b19ee0e95cd8b0db00483f63051b92002)]),(2262152,[(4,0x5210,0x6c07647f12a79b7a60977eed9b6e507298263f64d52)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2135176,[(4,0x7210,0xc15e74111bd47193a181889ded19300529f4582660e9cdb73be6f3a)]),(2106504,[(4,0x7210,0x436de1b6c536db2503ee5436c0d3fdee6dc2)]),(2147464,[(4,0x4210,0x103606065dd827a05cfd0464541e8c5159bb0d4ce3f41536f09402)]),(2245768,[(4,0x4210,0xdb3ac63c2a00665ee91bb9b9b6a8a53455b62cdb6c0d432)]),(2131592,[(4,0x3210,0x606b5e9a6db14c160750b4d926cd6e114e3a332836)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2102920,[(4,0x3210,0x6b88db2d94192723a0d9b411924ffc421801f8f86)]),(2201224,[(4,0x3210,0x136221ba4d12a190208600230f93e34d39b980664fe2)]),(2172552,[(4,0x3210,0x8d8e8d45aefc81a62fdaf21e604e7f531418986d5301977a1d123b30b6)]),(2270856,[]),(2143880,[(4,0x3210,0x236ec21fc2045b6c846d8a9b0026af432733600665e02822)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2115208,[]),(2213512,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g13ok : ∀ e ∈ c8g13, c8valid e = true := c8good c8g13
set_option maxRecDepth 50000 in
def c8rows : List ExplicitEntry := (((c8g0 ++ (c8g1 ++ c8g2)) ++ ((c8g3 ++ c8g4) ++ (c8g5 ++ c8g6))) ++ ((c8g7 ++ (c8g8 ++ c8g9)) ++ ((c8g10 ++ c8g11) ++ (c8g12 ++ c8g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 15)
    (selected : c8mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1000210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=7) (cut:=7) (depth:=1)
    (prefMode:=c8pref) (by decide) c8rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c8g0ok (goodAppend c8g1ok c8g2ok)) (goodAppend (goodAppend c8g3ok c8g4ok) (goodAppend c8g5ok c8g6ok))) (goodAppend (goodAppend c8g7ok (goodAppend c8g8ok c8g9ok)) (goodAppend (goodAppend c8g10ok c8g11ok) (goodAppend c8g12ok c8g13ok)))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c9mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1000210))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2113536,[(4,0x47078480,0x236a6c19aa5e809b00331fd98b6cfd8008a83e126002073f8db6d9280173b7cad813b37b46),(2,0x8777,0x362f75735044c7853a3c53002bbf736cdd35ee8a6)]),(2115072,[(4,0x80403000,0x400680e000ed5c8408004523ed3201d748680f417df76928c300f377ff9e70ebf46a36fc8011e5bdc81ec80e3fce782),(4,0x83433303,0x11b01d600f436f908900d8e59a51b6daa218004fff26098c3a0d3a064a29a33280de214fba),(4,0x84443404,0xe00081fd8db6290001f0fe86c254951f093621004b7d6f24cd037300cc97da),(4,0x77473707,0x3113c0085bb060925f30709b00156bf4400758f6ace0db6eb281a4cd330666db0c2d73075006)]),(2213376,[(4,0x80403000,0x6dc80680350a660a2190d934147d600b1de8a886d8a86da36808387e41e400d001cdf422),(4,0x83433303,0xdb2a7e5fb00300891fe526d936c000d2be098084fa044324d8032e7b9200399ef66),(4,0x84443404,0x36d1640cbc46000773c80a1836c6dcb101cb0b507220583ed1a250c096887c9407496af16),(4,0x77473707,0xdb616b0d1ea597fd411403147690904f30664e920cd0019e47f9b0012c4fda)]),(2162816,[(4,0x27078280,0x186d9619c780001faf4726ac900001747b95f9d0013163c536fd364f1f8e697c56fa0e6c05e57b36),(2,0x8777,0x2041f70014dfa08a0d80f1bc001997f49b6d89b07758f446)]),(2261120,[(4,0x80502000,0x36db16c1dba3a09735f66a8079decc8db729072b780a69e01525c49b60479dbf2c203ec368e),(4,0x82522202,0x602cdbb063ab46d8336357a85d116c000727e4a6db989957c0018bfad9068af08094d8a),(4,0x85552505,0x1b60c79b7420c685cd53504a40c1d010082fdc29b6da0e02e00a07635b41b136da2),(4,0x77572707,0xdb6dcda1a91ce99b7a6db6daa4066b81f03d4873753050d91f02376)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2105472,[(4,0x27078280,0xeefb0c46dca6185f80db44d80a3ecfe03044456c1c8a80fbbf800101fe06db56),(2,0x8777,0x1b04a519f96401b49fb04db66200817f82)]),(2244736,[(4,0x80402000,0x20c81fc7b181ae7b14c054ab416827d4f6684309731a3dccbacbc83a4222c91f762d93e94b6182),(4,0x82422202,0xc00983dabd1b6dca10c53d43d6c23fc86446db166a1c60046d3d826),(4,0x84442404,0x60beaf7010c00565ee9362a02333d0ed30571fd648081003cf6399209b96),(4,0x77472707,0x35064321cf5b6000234f34d800de3c8c35af68c59a883a102649ca8a50e0000fd79240f5b180365b722)]),(2098304,[(4,0x27078280,0xd8210fca0a3e45e6ca881bfc5d0b6c984012b8cf81832cfb6f111a5805abcc108082b5800159702),(2,0x8777,0x4010631ff51b000649fc981f8ef3082780260eb6)]),(2180224,[(4,0x80402000,0x1805c89f46c045d1be29b60a30060535d0986c3c8641277803f2fdca6031f874371a07466e),(4,0x82422202,0x630cec005a7ce8e9af6d128005627ccc0c0b800a37a0dcc1b1684ec234db646c005267e2),(4,0x84442404,0x102b999b6e9b01cce7f04dea6d0f8ccc21c98320012f77e69904d2b7cd5481c03ebfa4a),(4,0x77472707,0x1ee0c01a7bd00b6d8a6444c77d8980920e8245e56d03861613e00159bec887fd800a48becdb572b2702)]),(2278528,[(4,0x50402000,0x61b3500fd1ec02abfff8a8209db432d3f61800167fe3e6d90031e14db248039899f6a400a7df4c6),(4,0x52422202,0x36004881fb58094def9c400929f2140d5a34e41ca6db6c21b6003513fd18300b9f6196d8a),(4,0x54442404,0x11bc10c9118bd80087779a6c00a3de26002aff4448d4dbb9f6086c00605f76),(4,0x55452505,0xd95d459a40441d8669b6030dda5007697b2362ae3980020574a20002303fd10c28975ec32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2164352,[(4,0x80302000,0x6022f6f92db54992606a30fa24d27804b57a560085dec530248fa07ab736ce),(4,0x82322202,0x381aba182272b859b6da886430d88fb02982808a00205ffcb30ecae41e18fb6e00a487402),(4,0x83332303,0x28042145fb185bde80007a3f04d800757ec58e56e8c9202250c00185f2020d9b9b66181b031525f446d82),(4,0x77372707,0x301af3000647c46a5350e04e1a372cd908980127792304021838cdd8004a5f32)]),(2262656,[(4,0x50302000,0x2863a58349460c907e39b644d8231b68db6641b64402cc7711b0047e1fd2),(4,0x52322202,0x609faddfb4c0c9887ba46086cfaf236d8b30631e903236f543bc3a38305ea8ec42),(4,0x53332303,0x1b0a9cf60ed6c0abcf8d30a48fb67b17b39dfcb36044ac8f930276d8002e5e84a0d4227ae075d3b8002c77e2e),(4,0x55352505,0x13fb800953d94c004c0bdd39b0639f7b936d92a18002497a26006482fa48d81dcbafa29b2)]),(2107008,[(4,0x80302000,0x1b62b60b3f9070ad33fb6000ac1c44d826d90665a001883f1322a140004307c2),(4,0x82322202,0x13057539c8a4010e49da9b6d90c374d35a29b78d4075ce6e1fcd002567ea0e4049f75016),(4,0x83332303,0x326d0005fcfe0900098f9e28a06c9b651f2f840d1403f33000482d0da04633e00129bfd9b69bd836193839b5da12),(4,0x77372707,0x3419a9ddb6c0028dbf64c05aa8bec9b00a09ef258334be37e20df6c004f5ff6c2f6)]),(2205312,[(4,0x80302000,0x1eb700ec380029d701206800d9b00040998620f17840c5b6dbb080e2a3605a301ec2f60cdb742019e39c2),(4,0x82322202,0x1c1b4302ce83db566093df096071b27d9b815800ba384c0294f78904334dca),(4,0x83332303,0x20030623e080dabcdd1206800e40f1108defd1d311b62fb7818f3bd689276049b06),(4,0x77372707,0x3036cda49b00116fec9b6e4437082007b5ed10db67c1dcf198383300188f40a)]),(2176640,[(4,0x80302000,0x1b61db7c803b779a3a4158fccb4816f1261b6eb608fce3e0c2001663bc8d9a),(4,0x82322202,0x1b60027bfd099a542e0065927a1b181e9bc091b6f96c798ce34d43a36c008a47d2),(4,0x83332303,0x2581546c03ccb1000012c79b11b669615ced23603fa780007ebc5460acb3d3d30461cd10db26),(4,0x77372707,0x285e6d800124bc1241814c46fccc1e01edd3048be002def9adb001e87ed2000b1fdca1ca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2274944,[(4,0x50302000,0x6c073bde46d9a2004db698207f99b1666d03000f05fe0808c40ef848d8042160004079850294c0267e46),(4,0x52322202,0x36db95b6c134117f4743136c17681d0d342d8258d865b6001667a29aa),(4,0x53332303,0x404f2a0f820649e038a62f07cc082af4344c057171a6187c60038c5d6d86db849b91866e),(4,0x55352505,0xd800a8bf461b6094706008139cd9ff695d1ca672c9f7c71207ed153603aa07e0db3d3a37218a)]),(2246272,[(4,0x40302000,0x11812425f7180008f5e4e6d990dc2a5e9c002264f24c00b22f448d9844807a94db1141a2),(4,0x42322202,0x2407d76d864860d5354f6646247ab8002887018001607cb1002425fe648df1a82567b126dda),(4,0x43332303,0x36006d9ec8c22d1c0035c7494d84a015c0014f7a0c0273a68cc081bb30dab88db2301a27d8a),(4,0x44342404,0x28140dc2404ef4741b40aec35ff1836ede300152f00069dd050c1c02ed15304bb3ed9b0366d19a)]),(2097160,[(4,0x17078180,0xe831d6f0008f9dc0a6c006fbecdd9001933c8a009f7c294004c907a85fba8334d11c85369484c1fec02),(2,0x8777,0x1395b6006d39e2cc200f3630cc396)]),(2265096,[(4,0x80501000,0x18041dfb5008c3c494b7a00271f810a6c08db34430a0a9ffc086dca),(4,0x81511101,0x4dbad43c424ecc1800142fb16b737e9828bf6daa44cd96f4423e1bc01223e87060005865f26),(4,0x85551505,0x3601f5bb84006bb800449c69b6c8db728800cbd7e0b601fbbee980f25ec7920c00030ff66),(4,0x77571707,0x30ce0ec41b6004b47c2400b1ef766dcb936220159f21926c04550fc82005e6f12)]),(2277384,[(4,0x50401000,0x4614fc9e236d598862b03659c498041e75336299451fbc36dd2),(4,0x51411101,0x1b0025d9ec4aae019afd354d8a7332f2203445983169b65028de8b4d8004a3f2db14676d2de),(4,0x54441404,0xc2f09f62940db60e906e4cc5a9b666c81c53d864d9082185d98bf02),(4,0x55451505,0x6d13000d71fa446df3311a8c01505dc9b256dcf8d303a67cacabcf0111971860dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2261512,[(4,0x80501000,0x360218ddee6ddb23426d8a2c0d90413d15d36d8d8a),(4,0x81511101,0x4836aa6dcb111058b28d8b26daa6db6c8c08b2fcc01f981000c7d4712),(4,0x85551505,0x313badf78b6d94dabc60d528601ca5ca808c3ba0b1337604242),(4,0x77571707,0x28001fdfc983f4b9b26606a7f000221fb3c25fbbc29b01befbc1183e6081b1b212)]),(2134536,[(4,0x17078180,0x6836a1cc1bfa68eda0992e003b6d40936cc9ed6f50d669b82d31200ebac00160763d087861c61f3a),(2,0x8777,0x847687b6ed0c66873d8a621f3600ac4fda)]),(2146824,[(4,0x80401000,0xc4a0569e300079ddacc0e2136f54db768443a3e6d85284e604986d80275f026a63dd2),(4,0x81411101,0x81c9c660c6d8014e1ffa040c0400da2f73301bf71a80f83e4326d040db50d2096843dad171a),(4,0x84441404,0x1ddbd87acc53aef9d2600eb3be8db00553bd911801657b43040a3507c8a0dfa6008291e86),(4,0x77471707,0x230da02f729d43b064991b039ee7e49803237d4c42d2f6e50800fbae8835852)]),(2245128,[(4,0x80401000,0x6c48bdd1c8437a981c7fc000f3b85306db39b6c5400babdbe5b03477d0c822a0e000101fc2),(4,0x81411101,0x685fc93b565789cc8ab2d4003765bfca0dbb4817cc5f9180c99c00101f47288f64c0023be96d18a),(4,0x84441404,0x220e40600761d08a41b74b003f5f2660fd9cd16235180133745a81fb7184326),(4,0x77471707,0x9333183262a4e02cae105db90c120870f60cd5f7284d768e5324c0b33800110fd2)]),(2098696,[(4,0x80301000,0xdb766db669b10c67800287f590a295800b5b50f5a2c830008d34f480088b9988db9b0016cffa),(4,0x81311101,0x32375c1b6c1224f9f2c81458f5e664db6ca30228e3f131017660ca0f761a2),(4,0x83331303,0x3c5e8c4dd3a3b543002ea67cc6b5746a23a305fdd353211b08a81722),(4,0x77371707,0x409c0db042e1ef04c3a577246e52141cae8dc0061fa53ca802c5ff2a407bdde36)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2197000,[(4,0x80301000,0x3fa1eb4d80419a2adb7203c92e1624ecc04db6deb34003d0f0b2180c9b30a6),(4,0x81311101,0x160e63c1180172e829b00118fb920dd3a18eb76fa3066000d3ef07b4086d0585a),(4,0x83331303,0x12b26346d5d6cdb321c1803b0e74db036d800467fe0cd84d3ed021b484a),(4,0x77371707,0x1b6f9200131e7b64c266f6e1649746503448d86634df4126dbe78c00bdd90d82)]),(2266632,[(4,0x50301000,0xd7103fcdfa6dda601e63f70c60c04333e855ed291788ec11b6d92),(4,0x51311101,0x64b5468ccda7663611ce4d80f6774b26c9300424fc26c0257dbe1430106702),(4,0x53331303,0x4f42406dda6c5b8769d9d1f39b010197d4c099ba253003ddf450089fc001957aa),(4,0x55351505,0x4034d7180c8dc28195bc630de269cd8017defcad801327fc4bdcdf2)]),(2110984,[(4,0x80301000,0x236c8610a690c1c13b0044303074fcc53606df5d004015a027d2),(4,0x81311101,0x43e14eb9ca6db3360303ffefd12f45e706265287d93cc8741df029aa),(4,0x83331303,0x6a03f887d66db6cd480dbef003f79a008dba4d58800b527b26c00babc56009f77a84a),(4,0x77371707,0xa0da2c1a9b77e90c25cc003071e4a00663c004ecd19f18c7206d9a6190d789d40a)]),(2209288,[(4,0x80301000,0x203ca06e59b363001ec0bc136071dd1826d811822e1b4a4c36078235fc7eedc8737744a),(4,0x81311101,0x184079a1069c9b78e58004b1edf2c30c7801b7fa426c000b5bc89b1e8813a9ed0024771ba1406e8e7432),(4,0x83331303,0x2d5f00179fdb6a00c390e0499adcfc80b7bb4169b623374712c800023d7b22180581fb6eb586a),(4,0x77371707,0x119191d3c4bd81126c310ae5ae609b00f0bee07f9e0124f12601d41980bb6049ccf12)]),(2278920,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2261064,[(4,0x80501000,0x1362628d7db0661674d184000629f831818642777ccd26c0c01337df2),(4,0x81511101,0x6c0164fa0e6c9a9b601510078143004417b06601d79eb18009fdef98fbab21ea643b53a356),(4,0x85551505,0x128b109ee7d1d261a5b3014b0b73601739bed5a18a657b7600146e9c18002687df2),(4,0x77571707,0x98a6e5069dc83f220fd0ed30ccdb1980b3502711b34dbb6)]),(2134088,[(4,0x17078180,0x21b6e900127eff910a1b2db7640494ec3171d6c3f4c01e37b166d95a7f3a6),(2,0x8777,0x28375016400649a8723055cdcd02a5dff4e6)]),(2146376,[(4,0x80401000,0xa1cd8019579261f9b637f07f6a47b1a3a202057fdd36dfa08000cbcff2),(4,0x81411101,0xd802fd7cadbc41f27b66ec2e8d7df26dbc20231f6a843138521d00a8bd1ba),(4,0x84441404,0xc000f0be010dab36c1370e7e4d00027ffe93603b6117926800062df34c00d3df76a000212f76),(4,0x77471707,0xa1ba48d9b089f470ef13395d884ca804b004fc7c8252c000d02f36dbb6)]),(2244680,[(4,0x80401000,0x144c042066d884db6291807f20f15b605a7a3f4611a37730410cda065d90c0b1f4482a),(4,0x81411101,0x6db258342c20b4db7461afb800fee4304808061fb20826902a1800428c001a8ec00c142),(4,0x84441404,0x600a13ec6c03fa7454db2201e87c809330412c18044574a41f474304c101a),(4,0x77471707,0x5836db766464c22b00f64f6c0bf7a2526dd2607faf212837de87e67f6d8015e74c6)]),(2130504,[(4,0x17078180,0x46d800917c5430201f416192b00833a11ec0537ea536493068c001b679384378b012271a22),(2,0x8777,0xd3758094db029b6c00470f210cca6e3a25e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2101832,[(4,0x17078180,0x9800094df22306923eb4a8d4260abee43376e243c1b417390765cef68016df2),(2,0x8777,0x2e7c20210db6c1360040f7abf60010a5b08e)]),(2114120,[(4,0x80401000,0xdb0280c5b6a08c40c1b1201dc5a3a6db05837e9322036f772),(4,0x81411101,0x6c044634f736d1b1d98ec4336c2af839ccd84456c36730c0c1489f4a),(4,0x84441404,0x2110db6ea63b09c3d06b092be0346b9fa4c8208dae548c242bd9414c9988531be80e),(4,0x77471707,0x81b624db26283c101cc148da11a06d4126352c6c12824a)]),(2262600,[(4,0x50301000,0x400859ec146cde60953ea1c67034c07cda59cc4c2dcdd8588c0222e67a0560e9ae),(4,0x51311101,0x6084ed1562a54b6099873bda3936c01881f8446f479fb00035cf7505bde41d6df2),(4,0x53331303,0x1870f9f4149804fafa261b284b21b261a9d71e0fe80fe2b4062009e6afdcc4307e),(4,0x55351505,0x86d1123b9826095af644c0898204302803a0a613f3801f2b6089c2)]),(2135624,[(4,0x80301000,0x2dbf4307a56007f749646db76d80411c001bee94cdb41ed27526dd2612ab84d016197e16),(4,0x81311101,0x5081afa5a2043e4d81139f0804c02e36a069820d10070276a60a07da9273807b5a0a),(4,0x83331303,0x1108d85b8cda2a6db051bd460db2765edfe0012c761ecc0bc0029bffb97717ba1e06),(4,0x77371707,0x212ad41b154ed053600fa7fc6c01d5f8bc9f00c02526385d06ede6055af70ec9841a6a)]),(2274888,[(4,0x50301000,0x8084fd89823874966706e6db6c136c016fea0d936031ffd10906de2),(4,0x51311101,0x477d8314186881fa352337a856909184f6de26f1d81cfb444c0595a802db64e),(4,0x53331303,0x1a6846d5360287a9f84c20a8fe429e5427a1b936c708fdc8021dc580212d604306713a32),(4,0x55351505,0x6099a6c196090d520da189035986da880122ffd610dc2da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2147912,[(4,0x40301000,0x36c565004db0301ba73605300610fcad82104f40262cc6f500141b31e106a),(4,0x41311101,0x640320b2aa6c3322735086c289ad82460da28001d2fea2084b40db96),(4,0x43331303,0x36d5a1b6c00f0be2f981237c848c2ba0041a7bb7604afd43508011fe481a6dd2),(4,0x44341404,0xc841000275f64c04ebf60a4f7361bb26c60712fbe66a296da2)]),(2246216,[(4,0x40301000,0x36c8db3437f7ccc21828013b188623a3a62bc7bf66db6cd821a6c1a),(4,0x41311101,0x602e5d14596d864e2fa2100983d2034c8e860dc29b0264b841e6da2),(4,0x43331303,0x2117e868d028e3db72f20a0736a160fd048c1b992506d14c038e3ea2c0ae),(4,0x44341404,0xdb684db21e9f61bb2c466a08902aef60d0db6e9b02d6bd92802d5e826)]),(2130056,[(4,0x80201000,0x460df5f91b30acc0608f609192604876a1464ecbc00fe67625186e09da),(4,0x81211101,0x18828c01a7bb4db72cdb0092bfe06e84839ce54800281fc4d26f2d4259797c9cdb16),(4,0x82221202,0x611a060024a7956d83202efd3850463c853cca16886f510c1a8ef00070bfe28635a49a02),(4,0x77271707,0x9a9803ac6c731f8736ecf03d07f9084c86822ef6e936058dcd10d800db3dfa)]),(2101384,[(4,0x80201000,0x6db85506a04e6db6ddb0615797ce9b00c9da42c044dd314dbe360011fbe0e),(4,0x81211101,0x18204b6828c0c613f402c445ed09cf3390c5b086d30008adce980194e7f1b6d8a4c121b086caba12),(4,0x82221202,0x181ab7800531f064d2fbd9a21391804a26f0a9b001b54df0b0db07c8004bf3dcc302b2d1b2),(4,0x77271707,0x1b3e09bb996a3de66156c001ed79a60cfec00815d8b0649e007e9f4436e72821404bbd1c2)]),(2171016,[(4,0x80201000,0x4007bbef0d8780abba1f26d87a0d73a8b1a6dd25fd41c1991854dba121c12b4a3118180449f72),(4,0x81211101,0x1436c07343acdb72a6056a47d840005ade4900fefb65b6e910c074b7a1065b80c23456),(4,0x82221202,0x210d60c0dc36f5a6d81b003fbcc1a943d5b609772f4b88df131ec316),(4,0x77271707,0x36db336e9f1206dcc82518601090af42815babec5f8923ca281a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2269320,[(4,0x50201000,0x2611eeed10c00e3beea60800fd12cc02cad8060dbf0083728096a301c016517ade9b73699c6b21b2),(4,0x51211101,0x6d9a02d835dedeb6646d45004355700641b14b0d5c3001599ea79b3009a1aaae66c7a),(4,0x52221202,0x30c1209ee236db97889bb1046a1e3ba0136d8142eea7c60c4d13b7a2a),(4,0x55251505,0x51bb0d4800aea7b26db12c0415300460f88887460070f7d3cd816674395a)]),(2113672,[(4,0x40201000,0x992b9cf0804c558bdb2407f7d8c58532e849893737b76938710db6c4db00b5bd92),(4,0x41211101,0x1868c062bf459b7088410aa3d8a218113ae24cf3992236e027ee62283c6),(4,0x42221202,0x6da16028c3002fbbf7235195f9f310d80a418fa5b6c005ccf242f9f0046ef6f59801faf66e),(4,0x44241404,0xdbe4001fefb5480def5e8ad87c473095370a63d89450644de2)]),(2097800,[(4,0x80201000,0x405b6769ba5318123bed1c20604a7f000bdffc66c047fe7b225ef60a845b494db68187f346),(4,0x81211101,0x182353c0ec1c9f6028c6d94000918f336db7c902aa7b43015c5ed1988f7600413d421b00841a12),(4,0x82221202,0x40cdb6e923036d800bfd7c26c0074fe6236e9f14437904aa2b857fb96f36),(4,0x77271707,0x340002a07ab94130872b0aa02f45b36fd36586bbf1b8cc63998400167f92)]),(2167432,[(4,0x80201000,0x61b02b6dc858c006572f34d80032af3428bf6003581ea8e2fcc00b67f033ff6c017a2c20163000204fb36de2),(4,0x81211101,0x2864281811fba1240163f380c1bc005cff2cc264603ba598626051b8a06a081ba),(4,0x82221202,0x64dedbd36db3327260532842c0cf7a1b4dc2a01592f1a),(4,0x77271707,0x8c16186bf56da94dc9a3b50d85b567f6264dfbed4b65a3c4a0120c7ba3113799a)]),(2265736,[(4,0x50201000,0x1860db6dbf4c161580150b61db1f197444c0665cec8052bc005add81a46db1763605a62),(4,0x51211101,0x4dc99824c071df621603344012ccbfcdb020e3a026096ff001f0ef869b76),(4,0x52221202,0x10000fefd9b4610014eb8086c02726e6c99c0eeadda001d2b4d6),(4,0x55251505,0x85a5fd4087aced540048f7f4c836cf36416b7000fc2f429b770ff6c110a73a200d6dfbd6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2138760,[(4,0x80201000,0x300de5a3136daa601d35c4ec167c00711643e4da762cc001d63495830b4a539c2540600e52f37360201f30f6),(4,0x81211101,0x661d1a96203c2700316e9e4600362f7520c00c5ff11117b600d0fe0cc07b8f618027f78a),(4,0x82221202,0xc045fc20a28600a65f64db6d4dbd79822d7d85581f4f4262d3e8005ccf2543a),(4,0x77271707,0x389f60400de8fd650e480a0f600084f4c41016adf001da398db60fcd46109df9036)]),(2179720,[(4,0x40201000,0x4d5a367e84287f8093c343543025fb3085b6f135860fefa3c4d81c2879d20008ebfc6),(4,0x41211101,0x3140c9889957df7d39101f462cd800860f64db6460081fc50955a3646daa),(4,0x42221202,0x506066ff90110c50507202cdb44c2dba28c40ea0e5a86c0012a790943428129b049b0005a7e4f6d800d47da2),(4,0x44241404,0x356d1fa218004e1eee6c01d5e8465fbdcf5c4666cf42c59404e6c0074be4231873673a)]),(2278024,[]),(2163848,[(4,0x80201000,0x30f4b3080c9fa4c8c025edf83230f50e0005f87c499b200142f202cdb6cd8547ed04a),(4,0x81211101,0x1e640cf60460031ef1446681623dbe5107193f9918ba17a6330210bc0006d3fc4812),(4,0x82221202,0xdb576db6c8c1b62b60fb93985246b2067441337360052f7a332d149d80a),(4,0x77271707,0xdb6ebce6e860012ef30d798c1ca4980d47a5cd8015a5f9580e6b7e510dc084dea)]),(2262152,[(4,0x50201000,0x9b22355d813b024c2c3df643fee8c003fbf69b241adb39aafc80210009b37ecdc38605b4b6),(4,0x51211101,0x361f59bb0f5212d1b29b6c6c00287fd3370f6f9361e8ab389f98306b21aa),(4,0x52221202,0xc0e60e000acba5378f30db64820948c083a3f236c0578f689b629000ae8f92),(4,0x55251505,0x6dab21ff35f6805314a6ba96c0085cf9b91b040d26d1d0e6f21f283076)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2135176,[(4,0x80201000,0x360785e15b0273a7b34a041d3c0058fd14602e82f7c886df94018dfa326db136c001607ba),(4,0x81211101,0x436eae00013fbf911c011410f03c80133e92a418017423e09e09610224d0db6db2),(4,0x82221202,0x8070b7b976a500c20f4f28f04e1042504a6d800321de0c63d80b9f406605f3edc26da2),(4,0x77271707,0x182b2d4143f5c86eb03f5c62001b4e4806cd80078bf9bd816b0fa02420df40d957dce6d9a)]),(2106504,[(4,0x80201000,0x36db83c65733b54d85c5bb899b60980fd722db0001fafc2409d7d0081e8ab486),(4,0x81211101,0x3cd802cc209d72009c927f110306ef47a619e0e3ec304c04c7fdfb0b2bdea183036066a7b86),(4,0x82221202,0x11c8bab21b94d8395e1c88db3a3d6c0af3800833a312362c414d8057df40a),(4,0x77271707,0x6db8234f75df4bd994e70025e1c26db94c01e4b63db203e46daa86dca)]),(2147464,[(4,0x40201000,0x200078bea92c2fd00b36d56dd31bd4ef31fe7cdd306f9f60283c6),(4,0x41211101,0x449e1b4e36f036113fff70f9ac0821b14dbc26162827702a428353282a),(4,0x42221202,0x2acdb000173f89b006d5f15242824bb7a8204378880f537db150c04acf6a),(4,0x44241404,0x140d405b1c6822880c20253068d1b004d53003eef8a8df26d801cf2fe3082139026)]),(2245768,[(4,0x40201000,0x206c5e000927d99600051bfd13600a97eecc04289f09c18005adefdec18af377304820e8585f9ea),(4,0x41211101,0x18203d688906db766c153300204e736cd0986e3586045dd0d518600a97eab6db2),(4,0x42221202,0xca0446c003423f14c08c08c698db74d1283f45a8004698404e60a4cf6810dbc6),(4,0x44241404,0x600fbbee879dcd1cc304c7f20a6400ac7f61d2c8dca0b36c00595e6cd2db00042dee146dba)]),(2131592,[(4,0x30201000,0x1436e1617c9e107268091f3a871b62c9b62d810d3dbb26c191ca),(4,0x31211101,0x62777d83854368d4360d039c5e84cd73801b7fb1b609b0688a3fb200109782),(4,0x32221202,0x1b6d800a75e4b600ed7f8a6b034f7d0b4c36d9059343008b1f76281086d92),(4,0x33231303,0xdb314090c66ccbe4e864d40217600bf74478f1c74a8df3ccc7880e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2102920,[(4,0x30201000,0x31545d420d5a6c018f6848612ba19a613f1ea36c3356fa094d9273ae00714fdc2),(4,0x31211101,0x1b6d8df221b62d836d5360915e63600b587aa6dbc300fa1a02),(4,0x32221202,0x1b6ec8027a2bd936d12030ff004a1d152836da985e57b04db62458f400216a7ba),(4,0x33231303,0x69eed02ae816b51eb48dab6522b3581136c349674f30248341408000e97d119c79da)]),(2201224,[(4,0x30201000,0x1a036ed449a2e001f0f7369044c374a9c1d0526e8d412),(4,0x31211101,0x300524e25b6d94dcb9471ed19913e3d2140dda619e4300281fea9752c016af3a),(4,0x32221202,0x105360192379308609c90f608d1ab1744d806c57fb30d200b38fd330ac8c00f4da19b017d5f82),(4,0x33231303,0x4bbc0841a11415a081bc4ca04c9a0e8d808d810a2da226d801dcfb9581ca8f3a)]),(2172552,[(4,0x30201000,0x12c14c24a1cf1e158f80207d60e36053db404c01c9ec304e1a374f9052c3d46180df412),(4,0x31211101,0x214e430140e03f1c802602e746946c306ded11280215fc8388dbb79845be50118551ed8a),(4,0x32221202,0xcb051802dc7a61606d839b25b9b90c53000a07dd31a52c01a45e53609b57bf7c809d9d0a4037fe5012),(4,0x33231303,0x4c03edf7c9b6418460131f9002c82cdb00f1cbcda143db13abf212980343fca)]),(2270856,[]),(2143880,[(4,0x30201000,0x9b527e9b000b03f49000e5dfeca0c0b90df736d829a169bcdcd8037f792),(4,0x31211101,0x4303c8cf098600110fbb18358094be2236af10dab11df99393722bb602d6d876),(4,0x32221202,0x36db0362a387446614997db210c02f7bf824004b57c88d838868918f983758305b79a0a),(4,0x33231303,0x118f00155f8346089afdc3340b601257f448c804d5286c16c18a1abd02e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2115208,[]),(2213512,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g13ok : ∀ e ∈ c9g13, c9valid e = true := c9good c9g13
set_option maxRecDepth 50000 in
def c9rows : List ExplicitEntry := (((c9g0 ++ (c9g1 ++ c9g2)) ++ ((c9g3 ++ c9g4) ++ (c9g5 ++ c9g6))) ++ ((c9g7 ++ (c9g8 ++ c9g9)) ++ ((c9g10 ++ c9g11) ++ (c9g12 ++ c9g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 17)
    (selected : c9mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1000210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=8) (cut:=7) (depth:=2)
    (prefMode:=c9pref) (by decide) c9rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c9g0ok (goodAppend c9g1ok c9g2ok)) (goodAppend (goodAppend c9g3ok c9g4ok) (goodAppend c9g5ok c9g6ok))) (goodAppend (goodAppend c9g7ok (goodAppend c9g8ok c9g9ok)) (goodAppend (goodAppend c9g10ok c9g11ok) (goodAppend c9g12ok c9g13ok)))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

def c10mode (k : ℕ) : Bool := decide (3 ≤ k ∧ k ≤ 4)
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ ((Nat.ofDigits 10 t) < 1000210))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2113536,[(4,0x480080940900,0xc525ee0017eb9070ffd80407d4000004ffeaf205973d8f26619a1446829050db148d82bc82fbd51b03de7fdfe2),(4,0x944904980880,0x1801ed7dda7a5ec00cbbd02f236e08cbc0628df68d042cf000ca2f6a6c6da34dc319b60009003c120c00140f92),(4,0x984884484084,0x70c7a0067eb3f37db0007f7af34db6d9988249ce536cf2a23800137bd06db6c017b91ea920f9b0dafefd0f6a02eeefa0a),(4,0x907707407007,0xdad45bc000db390d267c8000e40f76420988e6003e0dd1d204213ff7e002a0b98404c82a2948f7c6d0cdb856c3541045e7aba10db000142f82),(4,0x947747447047,0xd923e0d6e0e02181c12ed19c506df1b86deade78901f40002e6f91326218d24565008800c3d19f16),(4,0x977777477077,0x8c064117eed60db4668ab9800b2d27ecd8069af36446ddcc057df61fcb601e95f80003d9fdb46dba),(4,0x887787487087,0x361ef510f6c0fd700ec3200003b71fc93001102fa08db266db6e6010b3db32c18aca0d82)]),(2115072,[(4,0x900400300000,0x1810f3b0c20020cfb24623a02f4ead7d064ec86c0039c3d8b30d8039b645feca0000209fd3104666012d18000fef42a),(4,0x930430330030,0x1b601665ca093657d957f43a98001307e69811bb99b270767a16c90008f066ff6c1f3957b16c266e8e43b0c033fe000032e782),(4,0x940440340040,0x1b13cde68d5027ddc00174743c4db0436a9d1a421c26f1efb26c436058960017eea04b0d1a7b0000b65e6db0058e9be4e),(4,0x880480380080,0x3619a9ac001d0b688987e28e000eedea02c435f9b66611f5e00159ff94d838459f200400a8fd6024bcae00058af6a6014ce7a22),(4,0x903403303003,0x1b27f077e8c102a740002adbf44d82f7d7505360012f7ca27ae8c52406c1bc1e53cd2800103bfc750c3b929d06e),(4,0x933433333033,0xc01973d033600428e0001337b26d972aeae946d3548db46941730e065002400a437de986d8e8ef73d80a),(4,0x943443343043,0x4c21cae9620e7400048af8a6db6c8600f941800184b08013131ff32280000e6fde2218383a34769800a4479a),(4,0x883483383083,0x1360022cbfc0db6cd36d92c0722e000e3b841888c0afaefee166bffa00013fcbcd50cc129030050427d8a),(4,0x904404304004,0x438c86c4a0e862fccb60004bcba81a61bbf8026f7c80530613988b7cd6db0000e8bc0db542f2f0014f8fe66c00f5bdfa2),(4,0x934434334034,0xc1cd7c002c9f681f64e6dc2219c0cfff0174026dea20060763e4cc0963bc8039b72edb6002c9fdd2),(4,0x944444344044,0xda078e3a49a81aefafe6c58806607e0008e90fbbea0c159913dead0d09b001bc6967028bb1d824aedcc0d836da2),(4,0x884484384084,0x36017ffcfc06035703d80002537c26d8000d3ffd1841fe789b058dfa3369b62f1191b0128d3000189ba1a),(4,0x707407307007,0x1300006d3f8a18e9cffa0ccc789fd99c454eb000d92e814d800345beddb64aea0a74232808d96d088db63a17bd1e852),(4,0x737437337037,0x36dd2200398e7f6491865aab424db6dd303c97208cda0fedea6c01097b611d34006415b7a2),(4,0x747447347047,0x236002436f010d8f37ede8ed20011b7d44603323fc81a6181da36f946609cdb0006a7f52800134980001faf92),(4,0x777477377077,0x436c8d800576fb7236000eafe080219bf629b0dc2ba1920968f0062f2fdb843316b9600048bf4131a717800c64792)]),(2213376,[(4,0x900400300000,0x13000021a7b196c700212d88560c010b34a3600a82f00006aafbbb1ddc34666c020a80f866d8001d0fc8db6d82),(4,0x930430330030,0x1b10ed3a0b3b0afe7ccc302f6f800557e8046203bdd4152303af817e66c8204c0040e682e980d313a28d09281f03456),(4,0x940440340040,0x36c00035dff10c459e49df2ecd04f80101fcf9618e3e02e7a9b6c46917005bfc2fc814f9f00076e3de123be8c000465f66),(4,0x880480380080,0xf206354232720450cae245fa218c1900712860002feb70426004d8fdfc4a000c93daa524e8001472d7f3cd8007577991b6dea),(4,0x903403303003,0xc05236a1061b00d57d9facdb310c07b6edc1537201040a7366460003917d18c1b1b43670000ae5b10b00b03c0036af7a2),(4,0x933433333033,0x22f64002e9efbdd8a0db24c15953000544ba14db62d004c18bf26cd61fd0629844a77f7e9d84273e00346c7b26),(4,0x943443343043,0xdb6f846000d6bf271001f4ce82dbcf64000ad2fca200c775d0c8c08d136166230005ccd874c0b86807aa),(4,0x883483383083,0x59431ee606c0004fa3f926c1b60098fdb5788c008a75f66d80099fbe4a2e283002103d814407a000dc1fca),(4,0x904404304004,0x36d8c15e9e82111590001d17da0fef2000b4a4fc53609bfc4e419996d370051bf9e26db24800955a1b46c01279a02),(4,0x934434334034,0x320001097b930a941bc0000ba3c8019860aba53db1b60f2fd8e80750d81f9d41ec56c40caf80027bbbc54d8000260f67c0449fb26),(4,0x944444344044,0x36645c600a5a3d08db24a5104c863ba3b460fdecedf44e1c7002a887d8d8288efb02661c19c01086c0000fc6c1205215ec5e),(4,0x884484384084,0x100127d8002a2e105adb2467f6436e8db6dd880091d800172ea1446dba7060000b2700012c7d9b6db36),(4,0x707407307007,0x465e6ca0121e6c2bcdb6001051eab6c1eaef62802cd8309b906d08e1c8013648bde34d8201233cc0e6d0bfe86c12),(4,0x737437337037,0x98001463fccd81e0fdb60f98564fdb74b6db62c581c98072a97a332343062dd1e2),(4,0x747447347047,0x36000440cf650eb166d1bb241f888fc9f99180009ffc9980051be26d8072e65f8a),(4,0x777477377077,0xd85f4b000d9ba005000342e629b8e7ec16a16db6c9cd81946f0004920d4158b8bbe875435803d863a1d32264000a5fdb2)]),(2162816,[(4,0x280080920900,0x61b60030937c086b2f11f0000572e24db6ca57ea4e84b09b9f8b79b62ee790000b79bfb6db80c3e2e0000d8b8936c058bfdf8bd03a47481b2),(4,0x922902980880,0x101bdfb6dd602327dc9b4cf35b9a060c0f1c97b008403a14732486db6dbc4c03923e00005bfd8d400391bde8e),(4,0x982882282082,0x281b746c0051d7eb961ee0081f21f986fd91b6c01717a3d920c001e87f5155f30006c0f6a6c0325780013fffa),(4,0x907707207007,0x1b6c04360303923d928530221bd2cc1f0e8c96029c3ccd101f9b669b00637f3f9a),(4,0x927727227027,0xd80b23b60004a6330e36d800b0d9f34c0de5800b3fe809b00b6a600022ad8066db6cd36c5480002dff06d8a291ee7ae),(4,0x977777277077,0x11800bebbcc4000579f7ee4689adf3664657bfb8003835b83388600ad99afa36c01ba677d9c76dcd801b017b10049074a),(4,0x887787287087,0x86c00419ef9350fa1da243b00b89d828e3074729b6edb603bad760136dbb511a3634e781f0a)]),(2261120,[(4,0x900500200000,0x131279df5181e9f21c3ea1b145721b6a63df4d41c39001a00dfa08000e27f4646f1c7c0092d39a980671e005bdf1a),(4,0x920520220020,0x86d8263d10f00096c660cb3477c011abc000067dff7e506002f27f09139f9b3180e4bfb0000fc8f166de05cc9f0000783d438db6014d567f66),(4,0x950550250050,0xdb6ab6db64db6d919300640001c53fc48db336002335ef9348221f613350a36dba),(4,0x880580280080,0x86032fa680841995dbc00520b455008bbdbd1e27e868b600f9bc000ecabe53ac701083ad36002f9fc2c00038d7f2),(4,0x902502202002,0x1c1cb11d04c06babde310c02b62bd83430663d88536f461be7500741b8005999a1360084f98a),(4,0x922522222022,0xc36ee6003cb3d04d49a5ed9a20088f3a02c198fdb66964f36e30db298aa5ef0007e27e936001788f56),(4,0x952552252052,0x36dbc36003fdc4941b03569fc66dba4a1d11404dc9f9c39c0a2ec74124180788ae816),(4,0x882582282082,0x21802fef3d5b6d30249ee0f1340acdb1d83873a60e0049069ce2018a52f6c6c07f5b7f64d805468b7c18284160005ab90d92),(4,0x905505205005,0x36c000d46fe1608357ce886c0210077c0c10967d04cd8194f800594ff6c5e39e0086531f360603329268015c4f62),(4,0x925525225025,0x2184346fb2280151638000a36ec2a2e39a0001114ff8884e4de83ef648cf9b84d80204b00013eb50473600b298002aaf0bb680638c30000815ee6),(4,0x955555255055,0x8c3af4750136c1cd8a397002d768db2c06353c0000690fb7c8db242746000604f236c0215adf2a030bdf080190013ebedba),(4,0x885585285085,0x1a23cdb030a7fef59b06527bcc461a481ba3688a2320003fe41faa836c200330d2de6000529f4483d00933a3deae),(4,0x707507207007,0x6d8a7f81e60f9598300012c793374046bb6fb53788c36dd246c00071af3533026dd2),(4,0x727527227027,0xda72d6d1b46db7090c0844b39f900099fcd186f0ca52f98ac60d9ba1b6002f011e8e),(4,0x757557257057,0x50d9980188e00050ba6a983aebdc25004253800678e266db0091ef910da3f37e8b61e800035ffd1b7028bb1c0001c26d002),(4,0x777577277077,0x40c60c860e87c8c00bfbc9f450db4500c47c0014a78981d87b609b6d91b60203b6fba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2105472,[(4,0x280080920900,0x5000871bc8d870a6274848014eb000213d2ce2c9a8b9402f9b6a07cb5823700732008dd53b057118004a3fea86d8201a520bfd866),(4,0x922902980880,0x42eb5b7bf304e2fb68c704e0912f1c7c2d843039feed886cbf8e4661cb6dfa60688f80026b7b62d8087d7ba6),(4,0x982882282082,0x6d8032ed80004c7fc30041be001aa39f04dc3b93700089ccc01271f4001b4e7ca6e1f66dc8126da1119f40a6d39460fb47e000253f3a),(4,0x907707207007,0x8609d1746c3cf180248e0003e7e60985b25a00017fff06c4b0d3f1fe937c6c00c8af6460019238521d066e3fc000641985a),(4,0x927727227027,0x41139a0000ed87fcdb60e2072309ef62234fdf6f00010fdd488001847b45b00224d40d9b6635cdfd82141bc00028c7a2),(4,0x977777277077,0x3079dc00005dcf53601c0547bba827d2fa1829b4c330bfa1de6802b1a78000154744a6c0409e75a6db85b0478538fa2),(4,0x887787287087,0x167cf204410d0019c7dbaa1b723001dc1fd5a6002000fd0c362880dd983ec0b2de800afcbdea)]),(2244736,[(4,0x900400200000,0x10e3d400105f3e4469a36d839b166fd34626c0127df7acda16f5a984b80001b66a0adb173e9f3e68020d3c0001de7d3b01e9ff68e),(4,0x920420220020,0x400a19f8002340f55b00c61e0008fabe888c119bedc06c0665ec0016a4f76393e03e0ae47badb01947d80001f3f7336d808f2ae0000515d106535ce0031739ba),(4,0x940440240040,0x36213a3d0e16db6624bba34487c300393c000511c49b6002842f891b0027f30000985e69940001797c560e59801c7ec22),(4,0x880480280080,0xc00a5029f0f385bb000ba321c22023b8c001f4e00005e7b0eb0518fa2266e784db25361075a7809aa),(4,0x902402202002,0xa04b1df33600303f628c6cd18a06a34c0032b972248003bd00bd0c68c3fdb066c0cd63a08e8af52),(4,0x922422222022,0x4001fa5f631812a1fc00016bb914c013d75faac1aef3d49811a0997da8051c737a9359e86e540029271a),(4,0x942442242042,0x4db130de240048d7d4c609eddb30ca076602e4f8001d37fc20001729fb26c01d6f240964015978003fbf42),(4,0x882482282082,0xcc4132199b60266a67ba73609cfe6a4c00d70f7fd12fc68fd410f53021d31001895b7a2),(4,0x904404204004,0x36022ae605777c04dc0cf9a2cd3200b5a70ffc80212f0f6e9b0013f3fc6c07d47b708dbfc86000253ef407fb9b06),(4,0x924424224024,0xd82f352be860b9346c13508fd1c000449fb3192b800203fa0b7ba374e4005b8f00009b6f95b0ffa7d47c2),(4,0x944444244044,0x305cfe001086f5105300c7b00099f9913ced86029a4bff44aa3b802923cdc801bfbd098ff4f4000106cbd0db01935fc00009835056),(4,0x884484284084,0x26e615cfc01cb47d826db34ec47985184560b6700002ca7b35503a32f9b84241c3c60dba465e6a000e385fc6),(4,0x707407207007,0x53274b9a1816afb68e6607ac0001013af412b3021069a9b64411dd06db07e3df80002e6f0a156ba1fa801abb8f06),(4,0x727427227027,0x6db00f8e7811d87c019a0d7f328301847800a6883e4c123ed87e930072b70000ffbd00b6d9220038be00083fd460fef20da2),(4,0x747447247047,0x1b601352aef5337077a6d11d77351dad8049de0004d07c988616fe1743608c1b60a78676ce841053801027c1e0e),(4,0x777477277077,0x1b00b57f6cf6c3e340c0005cf39550c04e6503e84309a98c002289d1190c092e53605339c000da73a1e30ccc3c5b8011b79c2)]),(2098304,[(4,0x280080920900,0x13030bd90f00032afe560160d9b7926068d300152fd865900017375f493002c573fa9bb6d80c7cfa40cdb6d80041497b2),(4,0x922902980880,0xd81e73fbd200c7ac00123b464cd800b4fdba157730008e9cc9c81938f39236f137b60ac490f0183b2b744a),(4,0x982882282082,0x6db810005f90f930d426480c8412dfbd8265034ea0568f4db6698bfb9936c03558de2c86d8a),(4,0x907707207007,0x10d9d0005e8be846c00e8b4673600028dfb4d800128fc340c5fc002a8f34c00a81e000c828f079c2e6e5cdd36dda),(4,0x927727227027,0x4db7e2025a773b64d800117792db7a9b6dae6d350226c00051c78adb6c9db6154c5f6f06),(4,0x977777277077,0x81a76008bb21fa270d1c260810d0c90000c3efa4c3002defb74db03e927913412a1dbb1cc0150adfea),(4,0x887787287087,0x1b03e4737f6d83a5bec13037df98342004317f86200242779be401eefda9903068b26000982b95b3d887992)]),(2180224,[(4,0x900400200000,0x2002581ec1001aee00103f726c04545de66075b6fbb4e6f45004ba0be88360e575f6a4002f2b0000993ff3603a0de000236f62),(4,0x920420220020,0x180e84c000fc34c28033cd41926c40ef0567ceb0947db247f7800fdc79e66c103de0040f2bd1d36dd24047ee0094da802),(4,0x940440240040,0x1b6c4f1cb65c006d8bea4db6d8d809d4f3d536c000927de80b6746cca55761b9b6d9a),(4,0x880480280080,0xd07c83f4d5b6db709b6317d2c00146de85b0033798000203f826c802002bf3ed1f36d80448e3ecc1657804bbbfca),(4,0x902402202002,0x4003137c05deed00001de78a6c00a0b7e66d926db6dd28e08419721aa6c965bd90cd9180c43380004b1a1a),(4,0x922422222022,0x2085417b4285072b37000a4fef4d80f2c03ed56d251c590f5a6c00081ff08c8638c7780073456c2a619378040bfdf2a0c27a1377da),(4,0x942442242042,0x21b6d83533e0002c0f058c21d1b336023c2b0000655a43cdbb6d00001127eb36d89c0f6f5c0006bcee6),(4,0x882482282082,0x26c00214bf32308effaffa32a64181128b0002357a0531ee6e0036073268099fc0023e7b24e0c8fcdb6e5e),(4,0x904404204004,0x20568d8006626f46d803749f666d84e51b000208f21ab6d1bc3b000ebf5e94c09e0768f6a90828bb1c0002926600a41b21b0a81e43b74600172e0001387aa),(4,0x924424224024,0x2868ab856641a78db6c447f9f0000263e34c0148de0000540fd686c85757001765ed4099b005419a6363029fc3f1784362601112c0006c0e826),(4,0x944444244044,0x62fa7e003c4ad0160630dec536db000113fc1810a5f3eedcd801607f620146a5b0e13018d1ec0002e83e8102154fbc001207402),(4,0x884484284084,0x1b21641d000008f5fe6e22bf0db7126c6bfef20c0c410d5f62ce145d8e00024ee210d9bd3b7f62400542f6f546da2),(4,0x707407207007,0x6c0002753f24c006e9cf779850da600090fe73603483ddf3501e5dbc00069e3c8db6d5230037f7ed0dc0a422f000324e16),(4,0x727427227027,0x10c00043d3fdb6d1900c57db18ee67c89b40c1f060011dddd6b20e76030001fad8248d91b60021078a),(4,0x747447247047,0x30c000041beab7450700278015b5574330146f8008e2fd8834fec00038ff04e80b998e8021b600ace08f062003ff737c2800c9bd8a),(4,0x777477277077,0x2800007887d04db6c00e5a9ff6c9b764000441f2488e739b2269b6c4a9b162a9762c49a0f89e)]),(2278528,[(4,0x500400200000,0x63da3686c729f68d54c31bec86cc43fccd7028934a4db60a505bce9261b6b7ef43b30c000351fd586565975c842),(4,0x520420220020,0x230022dfa7a3a180156bd19b09b226f6094009d7e86088c0005c4fe36001b73ea9ab64003e4b7e4dae47a7681da),(4,0x540440240040,0x280c2ffa5dee09fba00000dd5f6f9b60034a4f7cb6db07c513de8c256bb45030277ac47933107ff022adf5e0400055fef06),(4,0x550450250050,0x98258c80052200793400ff660d53c0dc13be975f948dfa2047bbc00aa0e00008bfe05000a75c2918013ff8001011bc8804ae693ece),(4,0x502402202002,0x21b19d9ba00001cebf960338e86e3000d1db0000823c04061730008b970b5aac7d8009f4b912005a13d09567ac0218890ffe6d5ea6c003d4f1be),(4,0x522422222022,0x2300023e7ab6174ec003b6d11236c0ac895a72329d1ba5800581f000275d82280100769f4e6db65cc9f119f32),(4,0x542442242042,0x121fc0019960001097a91ac9c2b0001f6b8d9b6c4206b80029c7d096db94c0f7fb0dc982b907b009b600005f4f72601684e0001acf9862),(4,0x552452252052,0x6cbe52e000f4dc08da3e43f44300745e002fcdefe6c0c206dca9e967ff52a001fae3490301ba863c4d80495c00135732),(4,0x504404204004,0xdb6d1981b66236000e8fe6450d8b2300d9be3f74d3000127793178da381607cd9a),(4,0x524424224024,0x26dad7cb6d2c987fb709b0899531a7c0002fa7d04006ac1800080fd1ed36dab6c01d3cfecc4024ad7bd0c80bb67e4376),(4,0x544444244044,0x8d83f3530006d74e12d65940002d530000441f879b7c6db6ee781b9800d5f2f436022e8f7bcc60d9e604866ff46),(4,0x554454254054,0x10ab7ac001ec5cc30c007adf14d8097c02f3641b0000584fe26e405a258600006adc064e93e66f286898a6e1e002219f42),(4,0x505405205005,0x1b601d83742149f384c479b64306c06f30f00002bbe35436907a9b0001447ba6d9a4de2),(4,0x525425225025,0x9a000168fff20079abeca6db1304e7daf6d511b6dcadb6794f75c2925168d04300004c37b2),(4,0x545445245045,0x9b74661133b61c0840c1d4007cdedda600c7bc002e03f4b297c01c2dcf14c2594fc00098438950db3e),(4,0x555455255055,0x6d9a1a0fd66c0907c8374dc06a1f760537ee6cf980fd37476a0954b800c11c48103036001013f76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2164352,[(4,0x900300200000,0x1b00026107fadb00278b1f88420df1f5c3ef29b61d946f00003aae849b341b1a7f40ad863947efd0c000cf6c000227e8480189d800155f40a),(4,0x920320220020,0xc1973506e584277811ab70fe1c22145d8e000213e4314ca2ec7001b529d068fc70043a627bb9180db940bd5c500404998fb1b60000be7f9e),(4,0x930330230030,0x839e86dea4012cef6fd35003abbb800051373a220a97a77224c370cc600017b3b400c44de000b61f14436e5219daabc006053a1a),(4,0x880380280080,0x218746cb490c5c0a60afda2f8260574bdbe49b604db0004e35e08436d0e0739960005ccf72),(4,0x902302202002,0x130012bfc0001c8be2500005604fe710d80b2453fd91b36ea3b434db6622d56b99c8dd11802fdbe00002edf236c0093778a),(4,0x922322222022,0x1b264e868ca30092e7fe3d040253a13a09f5300474e8665118284d0002f03f036dc21001adf5e66d64346fc81c2),(4,0x932332232032,0x605d60c000dfce84a6e523605cf980029d70201287b0e78e8c680010e0f51787280059ab8de8f3836c8da619973e6),(4,0x882382282082,0x3021cf000d4700004a9a017c4f20000559fea6d29b03b7f7c4cc320d360021fe820c0928be86da02026c7720005fe63eae),(4,0x903303203003,0xf63aa1ec00146de966020f02d9e4901c4cc002cdf081880a88f7493626d81753a7f24461fa687000058ad8022ad1e2),(4,0x923323223023,0x1b603fbe000033c7b1b1874568783127737288682c81d904fe6db9115b9d308b1e80002c12fc3b06f3c0084f99a),(4,0x933333233033,0x2600f95c49be81790d0c870ca00f9b26fe04836c14e067b7f7466603b215c699023bc560004d33c05af740046c5a7e9e),(4,0x883383283083,0x6d051773bcc0ab2dea4da095de8d4601277e0021e5a0b302a1aea48db24d8032f9c2cc3000644f6ce),(4,0x707307207007,0x361c8e1c000bf7660a10dba6dea6c5bcfae3443000221f64d36f14c001ab9f26db60001b17a2),(4,0x727327227027,0x180e5e0a278260157c8fc5428000495f936c0009cff14db0548ebfd88166fc29b6000042de4b60a585a1a),(4,0x737337237037,0x42a1bf60007ebec55064551d1ba6db0064adfe046c000fdbe590077ef8000d03da4c57cc580023aaec6a6c0cae3dca8d8a),(4,0x777377277077,0x20106db7fdcdb2467fec01fd3e0001293edcc08a5a1288b21800833a981d89cfd9187218066984bddb02d585df8a)]),(2262656,[(4,0x500300200000,0x1b003a03fdc3fa36c1920f9000004f7f9302fd36a00c5c6c200006fef16c0b27e8d59b000378fb200b13ef8a),(4,0x520320220020,0x34d130163707c50862807ee91ef41580ba5fb242f76437422824c4dc0009c7b0e82060ba8f088c1284c65f0e),(4,0x530330230030,0x6d1d90d8003310709843c6fb47440008c3e000028df97b601e2dc000461e66460008e7cf2502d50c0055e3851a52e706068fe41aa),(4,0x550350250050,0xd821e16000515d0e9b0044f9e288c0168ee0000c9dee61b6c0014791e6f10da26d81c48def511b336c017242fca),(4,0x502302202002,0x613ffa03337b1997b1204879800967f2a28001f8f70cd18b2bd975a1cd864db1a6bd346c2fbe722),(4,0x522322222022,0xa13a32c50e068e6c0545f9d3610aaec000581d8a6db00002bc7eac8003cecf646d126c282aed1046c05d521a83a),(4,0x532332232032,0x40161ce666db448d8001937d1b00234ffde230007bbf8081b11168761db18005a369fd099b081b66e),(4,0x552352252052,0x6190268a6c05162c0003ac68ee4c060dd1de4607f878009bae3c1301387cd1c20df00276c3d19009ed5af44d8b058f73a),(4,0x503303203003,0x203d6f80087fa56d839b60003d9fa08002e93fa9b65abcfa83410c0000cf7eee661f1b69ba95e36),(4,0x523323223023,0x460be35e8b3638843c00082c74026c029a2f68910995ee000511a2b0408991f77dc6f2e19e0040877260357d800109f388c00ea1ffa),(4,0x533333233033,0x40c5fa3643be73000138f7ba2324d9878000284cc20c2633f8001c2fff5610674000012a7f1b082d3e43d7c5cb70058cee1846005103d8a),(4,0x553353253053,0x36c5799c779b6c035d36e06986cafed9218d0600221ef4d00000a13d56c00517ed9a194f80779730158aa4c00f3f99a),(4,0x505305205005,0x1181c7083ea465dfe79b34db63603ba0f6e92008c2742bd013d7c0063075223726d8a),(4,0x525325225025,0x4c000463e014000b8b6f14db000bb980003e1f236017a969288e9746e723f015e5512d1f00268f7adb6000ff0fb6),(4,0x535335235035,0x401221e7d198304b0bf3d9a602f22b3d1436dd26db3360031bfc99b608193f0000439ff330000921782),(4,0x555355255055,0x136d16d86038b800150376aa1b00f8cfbc300428f7a8b03c022ed8666db00069aafd29b626c02975b0ce)]),(2107008,[(4,0x900300200000,0x306c000aa3e861b72e30005b14f85b6dbe4de067d75c83a63c000103fb2db6000327cfa36000947fa6),(4,0x920320220020,0x6d8860d9b43358e602866b1c00267e8443001f46fd18487e0058dc870ea1b64603f673a),(4,0x930330230030,0x64990dbe36db564000ec3fab01c3df0001c45dc997239801111682601db6102b26da1a600018b0f46),(4,0x880380280080,0x56db0124de0000163fd1b6373ea0f55430a5fef80002a7f2186012af34f06229732724d790dcb18001db8bd98c300002627a2),(4,0x902302202002,0x308b77000d55b048801ff03e782306100ef60002231ee2018d0b7ba4317380271e43d51334600cb700267ca017460004cb7ca),(4,0x922322222022,0x281c86c16d844ad6b7014db62a204819c9d844d40006e9cf511b6e919a3c0002619f10800145f82),(4,0x932332232032,0x286217077000052bcc2cc187fa3d4db001c20f536db72b0f17468411e96d037491809737b15a000027679a),(4,0x882382282082,0xc0008aa3e010c031157fd362e108e0004531d66c0012fdf0cdb00b9794da86408017f7a40409e00ac8e9fe980025ddf16),(4,0x903303203003,0x6c0ac1e0011aadfc4d80003c5fe120015d78000248fb960e3b8c000460643d660143f9d9144e009c36252e83a000e213f52301b4a38000610f22),(4,0x923323223023,0x1101316876044144dccd9795a0000d47c9b1e756007a3e00006fba813981b23fb236247af7a5411c3a000022ef41830a4aed18be),(4,0x933333233033,0x510e0044e7dfb428f6d92610ebfb336069c16880ae2281ca7b983608401c7c3a19b0171d31e08280dedc2),(4,0x883383283083,0x4813dd600311d41a36084fd8000102be110d8945c3c000190696401fee4f548dbf141800b9be09b6c02304fe9306d84c60e9f86),(4,0x707307207007,0x3600181fb34c0185f8000805e881030003b2be536d822340c02a83a210072674a6c019a7bdd180a1dc00163f52),(4,0x727327227027,0xd8058303e467c9dd1a39362e8cdae46db84406fc0bf62b6c50213e857cdb000e04c0000b2bcdc540d1c2),(4,0x737337237037,0x77379b966228badf426c002feb0000258f33600af6a9f36179f9b72ee700713f70cc5e9fee89b00bb5bdf2),(4,0x777377277077,0xa0c35276ea5b900946f7ccf36c80168e40862db6d9cb526574884218238001bdf2b9839c9c001c97308142721da)]),(2205312,[(4,0x900300200000,0x360261dfca60fd3e0e80d3ffb540e1ff00210b0000678e76e135000094a2fb26c08c1d870615f7e039a397f26414700e5ac9ff04001de60002bbf66),(4,0x920320220020,0xc4f37991b67248d800164f3a40a4c3cf5b600f50c000696e74c30402ddd4ed8004c1f2c4d5f2001e0aebc8d8fd43f2036),(4,0x930330230030,0x17c321b11800392fb6cd8801058ffd6c6a22fea4db6dc436007953ff564deb08bb21b6ae),(4,0x880380280080,0x1360011e73f47bc0b0c0019e3a9f1180107fd54609b2a30000b7be44c0ee7002a8e550c010877e5f0a4fdb736dbc6),(4,0x902302202002,0x204d9ac008a77cc6c01535c000389ec01100255f464db6d111b6da1b0424f1e14d80027f60000445ea6c064b9bfaa),(4,0x922322222022,0x6cc3b5b0621d7430b57c0018a3bf16d802249fe536c00a16e0000acbc08db2a26a6ee57e6db6d5f44d9689b6e82e),(4,0x932332232032,0xdb6a70f786e87ae20315d00062fbeeb602589f6d9884657e693a32064c7b6d9f90124dd3080068bfea),(4,0x882382282082,0x7326b958e036000d687f391abb80081f845000049c7b04d8007321efcc303a8f0003a43dd902f76c5bb421ebc6f986a),(4,0x903303203003,0x6c6e3fbd2b60139c87ba12938003e9fd9cb6601865c0002f2f1a281fcc0001f6be4a180013caf16236db0118006457da),(4,0x923323223023,0x286f4a002d72c0003f4bb1b6d800098fcd4362253c36192477c2074237c9b194fbe000d8338d36d8a),(4,0x933333233033,0xdb44985cdca2abe6d8372356360007eddaf4c01d23ffc25086016070002ccdc2110da8acdffa2ca1d2),(4,0x883383283083,0x360720d84079cf3b1000f17edc3c727c048a6c355b00e75e0003993ed300bcd5c6db601ad67b44081b000048a7c0f1b98017077ba),(4,0x707307207007,0x1cf5f6c00019a3ec4ca1efde6cd303ede4179321ba643b4db7260d01c0e60258f00055af6adb60770ff3096),(4,0x727327227027,0x304607f19b609635e87cd8f6f9be4208c00b67cc01fb5c6e6008c5ad29fb600dbfdb04c21f5801a35d1a988a00e86ee),(4,0x737337237037,0xd805d2d6000044ffc6c2ac14c0004143bde608527b766b00def9dc894021a640000e23fe88c01e86fb24c0e2f3ecd36c47abcf12),(4,0x777377277077,0x26e5d2a0f800c09d0550d860da39ccb0b75f70cc50000427e250d9a4614b479db60001ca0fa6)]),(2176640,[(4,0x900300200000,0x60c2fe000c1bf06000b147e5cdb6c0d9c7983269ee6db176dd236c0007b5f1101ccae60e),(4,0x920320220020,0xda801539bf611ff01913e60ae6d8019ac7ccc0a5ef6a9953f6007a8736ca346584df4bb12437f170019e0fa9e0344f02),(4,0x930330230030,0x18be4003c03f26824cc00ec43811bc580362d24db600249bf9450303afbc000213f65b02d3fc00385df8a49029521a018a61ea0000419fd6),(4,0x880380280080,0xc198f0015df0181567cf1a826380bac880f1bae00024e799e506c001e2fe9004845f349ba50f871800813466e),(4,0x902302202002,0xa080002eb1fa6c087db00015771b23000b9300009d7d9a1a14c863d4cf34f300c91b1ccd80181f419b00fa8bdf2),(4,0x922322222022,0x6db174000d96af64db80915ee000091dca6db269a6720e436c1053c07eab8f664c02b3fb0e4000757f6e),(4,0x932332232032,0x1805753ad4c08af6dee898fa0020175792f69c6dd800110e616e6c01f0fb7ab6d8009bbf83980232fb7c12879aa),(4,0x882382282082,0x31081b2b67406c5d0009dce0000c25ea810060de1b21a078be23a1307bfded80001797ed2a1737e98076deed60175684e),(4,0x903303203003,0x6c01aa37c8830d829b684ca4d1801cbd73a40005d180002e7f536d86dd6347ee6c033b087c8db96),(4,0x923323223023,0x6d81cb0fb601cd811ebc016f8efc4c36005957ba4b1c000133fb330c0608d1f936f1100b01667127047f3cba1a),(4,0x933333233033,0x3603c5e6d143000294f44c099fc15c484df28883d80233fcc2d936373164c094cb5b0ccc219ce130a8bc00b93d0ce),(4,0x883383283083,0x2002e3711b6c0001b91f4f4cb896e002436e308004c7ec136c10a21ae84200adf9ee150db1ee7277226c32859eff2),(4,0x707307207007,0xd80127d8000794f158310073a8344db1b69773b36db76604f6700806f1311c34609864ee0001f77df93001cb55fc2),(4,0x727327227027,0x19987432418177081826c04acc0022973a869980273fb08666ef9802417b089b95b135ef001cc8e1368021b39a2a),(4,0x737337237037,0x286c16039bd8a74003f5ec0001357cbca18001febf91076a7db68c825f980179bc861b27e689b661c8faf029ba),(4,0x777377277077,0xc3640d0c8eaf80159fa05142fc004a13bf1264041b52ad876250e100014d083d5ec360004fdee9d2006f85d045000360bfd2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2274944,[(4,0x500300200000,0xc1b00deb47f1b01c97db07c89398b6c0017c9e89b600d2707d4c064ed862e984114e00168b7a1351e6c171d0ff12),(4,0x520320220020,0x186047e13808dd338a2ec700028ae0303ab7e0005aed39e60c000b665781b6c000768f54d81053db80861417be36),(4,0x530330230030,0x8004ffedb198d4502011ce7e433586c936c019d46f911b66982a83db1b6d8a),(4,0x550350250050,0x24ed00014e7e86c001dcfdb0c1b1086d536d80001027a328017f5edf3cd802e0aff10000fefb2),(4,0x502302202002,0xb00ce5ad8a1967d1b6c1202f2faf6621b001ca7ff53603fefd3d0db7aa60000578fb483000533ff6),(4,0x522322222022,0x800985c06c00dc61e098b9bbd800149b7a3b669b65073ec000c1c6618b0db6003c71ecde2300de46f91a0da2),(4,0x532332232032,0xc309b72e0003d9f0960e7c2d1d3cc0cf7ed8ab060012affed3000663f67960701ca6fa536d91803feba02),(4,0x552352252052,0x619b5e6c84084c40fff4a6d80cdd79072292680004e9ef76800ba2fc0db00953db971b0346c4c203d742),(4,0x503303203003,0xa0c006d7f761d62e2df36ed435739b1100077cf84503465a09d2cdb70880318600213e66db001187da2),(4,0x523323223023,0x36d80f0b3e011b74f2360075bf6430c0000b7becf12ddea0d8438f67ee7851fd6e00dcee7099d9d17a02),(4,0x533333233033,0x4339299b709168e0115ec0005b6f6b918d9111c2007a108023fdd1d6306d1b6c2bfb791f69b6d8310673bc60d82),(4,0x553353253053,0x8001493e8b86700d967726c0afcde00007dbd0d0004327bc4db0546d9de6271ff3553066e626b2697b852),(4,0x505305205005,0x6c80fa0e8d2372e00b3f9c49b0a1dd60004abf7b900a8a8ec493c50176b7c002b163e537a006c9c60004369b0a91a),(4,0x525325225025,0x26db15b6c00007ebf136a063dbe7600f0d446fa19b666c00045c3e99801517f44fae36),(4,0x535335235035,0x140c03d373236c01e857c531366e0097bf847d8dcdabb60db3b8001a69d0d32a392f0a6d8048cdb0000dfda0a821a2),(4,0x555355255055,0x1a6c5595aaec79b41057060006e8b30b5080000aa0f35025fb21b46114b506a6c006658000aaf811005967df9b6de2)]),(2246272,[(4,0x400300200000,0x8db04206d2d1917d0294301294bb5a31e8010c1fb8460110f781436c90d2b80254d000022d3d8da2894785752),(4,0x420320220020,0x6d816ba91fe36c00257fab36c066a7dfd0c1806c0024ae8e9b6c8878f28193360ed06c00076dc24d9830ea2f5f3a),(4,0x430330230030,0x10198c749b0001931f653028838e2300297e24a39d09b001f05c7d3f08064883ff130c4a82b0001f8e86),(4,0x440340240040,0x140c002c5fdfa601b4fed136db000100fe06c003febe289000b7a76fd6c06d3a839420042c8fe6829f2bdb26),(4,0x402302202002,0xdb701c94cc0000079fece2003358fd319ac700184b90c4d8003c6fb2305d50a1eacde0f6cde000248f9cd80273fd9a),(4,0x422322222022,0x20038ec7eeb05f9cf6c1101cd570020f2f01b010967e14db6d992c1abb6e41831818b4d801ca6fd2),(4,0x432332232032,0x14304712c000b7f9d9c132010adcd9e0986e4e86d0c05086000823c8d32bde7e7d4203687e6094001bc6606f4840e13f77a),(4,0x442342242042,0x11b90c1fa611f5e001277b097bb002445fefc3cdb6c12001247c00014cfc926860e09e004ef8fd6),(4,0x403303203003,0x7b586f479c0851b00000de3d5360fa31e836b3f871c882cc05a003095e08088c7624028d760c8d92),(4,0x423323223023,0xdb01957879120c14be7b5014c1a626000815cc20147df40a6b1b6c00591d418b6d9269923c5f00b6f767a2),(4,0x433333233033,0x1b6000436bdcc43689b6004d3bfb0746003b71e09b00f9e67f14a06008de73fa688b14e0004c657d1ba00b138fa9e),(4,0x443343243043,0xd83588fa59806aae000530e04d98d738004bda3536038ab4049a3e00abbadb29386002df398a6c0e36e53c16da3d079d02e),(4,0x404304204004,0xd00a42b00204dccc8bba00026d8f17205384e00047fc0c0382610316444b80537cc0c801073edabe61fa76a0da2800e38f78a),(4,0x424324224024,0x1b60049af64d7379845109c888d835055ffd8c07d3edb72f64f086000d3b44236007c9eedc23605abd7e600a802c358006bef42),(4,0x434334234034,0x8dba6906d80000aefcd321176be166db3240005857898603d8d0ef14de120d803c2f1f06),(4,0x444344244044,0xb5b400016c07ab27d7370e6c08e9800a1750c54dfc876a41b0007e180002c7f15b600535df04c19143000afe6c2185d4ba1ba)]),(2097160,[(4,0x180080910900,0x1b68034ad36299b5149b66746eec22e145d8f610b406c9b8018d1dea1b6c9b1a7d18002a938c941bbe4798a),(4,0x911901980880,0x6c01e6af9380f9b466a6d8d430537eb6ccec0c7605307d8da12d366),(4,0x981881181081,0x180c5cfb6aed808a7f0a230000221f7300eb7800376f6b5118e6ae87c98026c3a5a64f60f8001da5f468061d8600010b7705a),(4,0x907707107007,0x6446fe006fdbe239e467b8000959c49b001489bc960369f0004457c34609d41390d81e577126e11f06b800023d719b6047f7f00028ae16),(4,0x917717117017,0x1a46422235d7372a6dbe30878f308628368901675db1ac7e7760003eb60001337d5403662a7a2),(4,0x977777177077,0x100009fff8a01a167b6e96a9700981b4643c2f0000f3fed3619b5e008cc6f05402ec3d6cdb6443032f000d01a4a),(4,0x887787187087,0x10ff22c0196ec0230001f8f7680d4324072c24530067f90c1436d8791f5dd093740b1e56998488600491a7a2)]),(2265096,[(4,0x900500100000,0x188fb06172bbf251ae01e2e40000939ff58e157b08368ff8c0114b4f4db6d1238498000f753c9d0db62e),(4,0x910510110010,0x8c0f93ccc3094bb8000db7ea9b6dd164fc007310f74806c17e8b48dbe003f1ecdac84ca600213ee8416000c0e47aa),(4,0x950550150050,0x1a0c00d92c0002d3ef36c536d800109fbf360981d4f4e720005a29f89803d2b446600985b4084dba),(4,0x880580180080,0x186c37f8d8656bd941ed00bb0f62d80595ee24c4109800db385100089fb19b13d292f280cc10b2f6a),(4,0x901501101001,0x572f600b9b4fc083bcbc0007daf64930006fe7d0d0002303f126ce84efae832f5de6ccdb000f38f5303e1d1ba),(4,0x911511111011,0x436dbf21418a200175de06d8f9c47c08963a1b0365cc1790e5183638d8f800a2c5d00b2bbbf000fbb9802),(4,0x951551151051,0x36005a5f99b60900e39d875a8d4c016bbd8181d87bc4db00a61d18b675ff3d41f2),(4,0x881581181081,0xa81840f0802b4fc0c4c17d800222bdca1b749c1b62a86c534000087fc8d95d863e16),(4,0x905505105005,0x303b0e6a6c0152b8000f29c4960be86dea7eba8721b93cc3132c091cd211c2f2000a9dfea60541702),(4,0x915515115015,0x18469e004407ed1eff46c9008acb8001a1c76260b5dedba2501e9382bd03581f47500000191f8316df0800aa52bf69c1353d732),(4,0x955555155055,0x640987c9f50e204d801b8cf6282190360cdb086f0f50949b136055e9e668c6c2f2a5686306dda),(4,0x885585185085,0xda9810e0008c0d439257390d8b90c33084b01026400010f2f964002ba3e64c000735f6446002683ea6982),(4,0x707507107007,0x360035dee1c273749b01b9ff7e63f5cd81f448fca9436e946e92061bf9b93463b003800118f0a),(4,0x717517117017,0x1406d11c003a3f29b6dea363ba326dd804cbe70e464a9a8362c43649a002633b0d804befdca),(4,0x757557157057,0x6ce42dcc39c143ae0536c877d3ad113600028c7c3ca0cc10b9e73e11014a97bb621b6c0430f8be7402),(4,0x777577177077,0x4fac800041bf22000734fe936006c17f9ab98084f283d31604e3186cdad078000fb5a2b0d81a368a62b2152eb6)]),(2277384,[(4,0x500400100000,0x3152ce0037eee3669f5f223b33a1db36de330b183001701d28d807c938f17cd80c0bf30b4425f81427cf0a),(4,0x510410110010,0x1d00113f401b6e92dd380a58c00065ba83069279b6e5f9180bcdc000fb770765082a3bbc74b10e0185b4f441e1b7d9d8e),(4,0x540440140040,0x1a0014d83c0d933600018f7898147bb14d98960d48026395328000436bd0d8017260005999832),(4,0x550450150050,0xc1be7d9980ba3df22e361036d028001fd8fec536c1040001247f9cdb6844fcdaa),(4,0x501401101001,0x28017a3bc46d800166df2510390693a09a1b63ffae170b1ecf460a1a6fb4081822881a5941b617e9c56c5a),(4,0x511411111011,0x36016e2c000491e33465e301d1c2d85f8fb000e25d41e1012a01ac0ec8d82c11c7a19436d13604518b61920099adc0e),(4,0x541441141041,0x1b6de1851bc004fe57e1302300f60ef114c2f53040d82ff84361cc2ac7b21c33049dc042306),(4,0x551451151051,0x80491e750037afdd393600709e7dad1527800b1fbd9215084f90100049f52661b1a80cb00188fa802),(4,0x504404104004,0x36d9186db76f2090f004679e842ee8c4141b9d10dbf26000bfbf49b6fc323746d92),(4,0x514414114014,0x1aef3726d8a465cc3facdb03a908e45b6020693a11d00167ffa64dbe360d051bd82),(4,0x544444144044,0x1b040434df0340002aadf441d3e8e94801a46bdd26222b801817b8db6cc688b800669ff00860bea5575a),(4,0x554454154054,0x2bb7200050ff786c0019d1f062040c805385f7847ae000583fd22350f779a24d00810a68046c00f66bdc3e),(4,0x505405105005,0x21b0006e47a221800b978534d8d87c17bf6ed36db9c223e8f3a5834f73b46d5728de26),(4,0x515415115015,0x1b07bb3cc6c80495638531452761b009037ee509c38015780fd16fe041ba39480fa746e9824fbc0003397fa),(4,0x545445145045,0x216084c9ed1b39b6c48f53002252f686c16399dca6875b2738a002db3982),(4,0x555455155055,0x26db1b6391ddc000966ea44007c9ee8903a68bd6902bce8c0005fff81b00607ec5f280159fee366afdf982)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2261512,[(4,0x900500100000,0x4e0707bdd820c1c29a0712fe00075790d8678e0dfaadee99b6499b58410460010ff829ba0809b29d8841575f0020994f86),(4,0x910510110010,0x331e4000920fe4c001357b2201083db7200ca17a118c3519779b2e9f93730448000c6de060577cdc2),(4,0x950550150050,0x2300282f7e2db04d0e8e14d84eeffb64c0c937a022003771f11021bb66141bf000f7d788db0000eb8f36),(4,0x880580180080,0x3604c7cdb23006c5f7288d3acc2eef6192236e0227d1ba41421c7eb800222fe48001e817aa),(4,0x901501101001,0x2a3f9cc118b58000acbb58d387000503e66c0087fdbb200202c7e84000d79f8c37ee00930fffcd8043abe7e2),(4,0x911511111011,0x501789ec5328313621dd88407b0d9a60928acc19a20000a73f6c601241e00081bfc530607983630db76e),(4,0x951551151051,0x61a12e7c04bdc00fe05e69b606db62a27a180c0761f5c6c452e876c166afa5a),(4,0x881581181081,0xf1111876086c0020fa3cdf1830003325f4906d1300191f518852c0162300012c73b8b57d18001965fd736daa),(4,0x905505105005,0x9b02836da2401a40e40998312309c000977ccc8c0599700045fd42d506c0dd5707ddcd40052531c80b6c00d547b2),(4,0x915515115015,0x236e09026c004479f436410075b07530cf39b9c28bb1e42510c14d5ec1b60004607d2),(4,0x955555155055,0x1b0014d1f90100068d1c8e6464506c136fcdb6df331377f00a6aabe16d3c03f00011effea),(4,0x885585185085,0x6029058002bceb00136dd3d2031f570ac3000594dfc936c8db002e377e5e4d396d20b5730473a),(4,0x707507107007,0xc160deba804a81ced230d896efc007d3f29b6dc10802c5f0bb9ccf03445001907b36),(4,0x717517117017,0x1360720ff4751b62e0d8bdb0006993d0d8022bffd4db7c9804513dc86bb8061fd810fbba3e6),(4,0x757557157057,0x800008bde808180007b5ec9a0007597e66c9f60777a604566c3e50d1b151838ec326d821c4ae91400567cfdca),(4,0x777577177077,0x4311faed83186d5ca4b2688a6605ec0bd174579b009c0dbe526014e7fb47369a9028dfdca)]),(2134536,[(4,0x180080910900,0x13009e3ed0436c008c74fd23c2f43f586256f600142f704a19ff3626dbf723600264bea400af70faa),(4,0x911901980880,0x1619a71b50f1b80057df1a6c00996c0001d2ff2c091bc00299f226428ce002b6b9cd80debe248c01a649f9230506e4316),(4,0x981881181081,0x804b5e666db68000638d8afe70007027810121730009017a84ad80d8323f8a637e0207f682136dca9d234000588f06),(4,0x907707107007,0xdb5722eb03c66788be0028bbc48a06d944fc95f497a6c00817fec91b02cbb3e6068209edcd411c8db6360b84e3fe2),(4,0x917717117017,0x36028d1f64c5a93706e108000d730000b67e9db72fe6c0145d8f908d1c414c9080782db2254f702),(4,0x977777177077,0x10d83f155e1030b29b00a877a21e63965f6d82c2fd61035536c1409cd8247ee027bf616be6e86da2),(4,0x887787187087,0x63ef16005207219346816a1b00df79d4464203d664394400cedc000ca7405b0091fdfd6)]),(2146824,[(4,0x900400100000,0x20026f77b1809f5c0018bf45b08021a7ec10460053e9f490012cfc000497e90647a836730362473311aa),(4,0x910410110010,0x180d623001253a8388f1c8266f00529b00000306f236d4d9cd70336d8001797e8c351d183918266abe5100111702),(4,0x940440140040,0x600e1be9e46d8224c5804cdf1341d033c384e24db600e03ff81b2891ce8e5340c280414bdb9b6db16),(4,0x880480180080,0x18a06f1b6db94c864da00017c3c4d90df679b33663cc29c1e7c9b6c000554f6230045c77fa),(4,0x901401101001,0x1ba27598293f6db94527c029de47ba086df330b4ff00119b90ecd8018e71e8ccde610316db6daa),(4,0x911411111011,0x26c02319eb20166cf22236c000405bf84004b1ee93066a8e553301a6877b36001a4ef44db36),(4,0x941441141041,0x9b0007d03f4d20003121ef19018f66000887a0d90682de9db8d8c36a480127e5d7eb36c009f6f90c000368f8a),(4,0x881481181081,0x33eb9f20dcc0ecae64d155ce4d04a1260274dcf5cda05cd7f80006f3d25b6c0f0551f8be46c86fa9b46278e380e000ddd762),(4,0x904404104004,0x141e06104300006a3a0b401107b99983d6734368c90f6b3cac9bde6dc986c0019d7d9b187e421eb06a),(4,0x914414114014,0x26001aabe2b6001a51f09083ddc76000298f2a9b24509edb126feb3c450dbe443007a69fc50000949fb26),(4,0x944444144044,0x141bb360302ee000191f2b30c0bd6b5ed9b084cd80033db00000abb20dfcc00eedec0db696cc474b536001279789b0e19eae36),(4,0x884484184084,0x3941cc000637fa8de8f20005281e09b019ec5ce20112e23e4c9a1b667a87378d36d8cbb091e444aff6000374f92),(4,0x707407107007,0x6cc2ff1d418840022ed8000751d49a6a6db0a320bf422100e461c9e2a808477e0012a2fe1c7e3800025dff101bfb9b2),(4,0x717417117017,0x201bb74d36c6029b6009463ee6c687e3800137bc88d3c6103926011abc9ca86cbe400029e9fc98a),(4,0x747447147047,0xd80001ed782690d18a2360005febed9c060000babc92608a00145d8ffa68001f7ef8a80d8dcdd2),(4,0x777477177077,0x30cd1ff6ab0079368490024235f04000e39f24306db36c0680cc0130887dbf2002b3fb56)]),(2245128,[(4,0x900400100000,0xd82db4321eb46e5a41a336c0d139d35200e64da0609b00e679470a2002c8ecffd9a06570b3e000164f0a),(4,0x910410110010,0x4800396b8d6ca05bd747f3a4687aae0025e5e6217c380008f9f2fe403358e80e9933003a7d8a4c320fe001583425b6000c26f96),(4,0x940440140040,0x224e60018b7d09b24dc0472b5c8628f65a38450003a5600059fb1e61de8f62852f90e8081fa),(4,0x880480180080,0x2802bafc00361fd36c0030d1e48bece60c96dbd4c32085a23cc0d829343e41924021dac0004c2e044a3ec042ea6c3a),(4,0x901401101001,0x7b3a9d157d8f5912cefe6c7b36db2304afd606aa260be00293ed4d90400bb8d20b4977dfa893d419a),(4,0x911411111011,0x21828f01f29850439b219c780270ddff48c00f9bdbc4906f46e2e36600215fc4cd940d2f64f62414b29a9efde),(4,0x941441141041,0x2673f1bb06c80c39dec54c07b5c003277a00db6d9336c01391ed5441b292600043eb4b48c00420f7c5001062d19e),(4,0x881481181081,0x182e83dba36db64d80313ba5e30463de16790d1e506dba6c1a53f44ad00085ebf712d1e021736c12),(4,0x904404104004,0x618001c38f736f110018dbdba8c002eaf65b4c0c1b80e0016b8c86ecd8005f0c000191fd97b9d0001747b6ae),(4,0x914414114014,0x609839b7a4d83370e93bdc000179f8994c3c016cf362cdb00000905fab6004a33fde0d0bc010ade0236c001937b06),(4,0x944444144044,0x6c259b46c4218012db7ba6d8001c4f92b5b2086db285e749b1f18d8002c9d1c18a146003e7e76fcd800285c000117799b600fbc3e2e),(4,0x884484184084,0x266ff801f65bdcdec6305f21bbe4139fb10820da7384db60877c23d59b00019efe9e678c055da0000f6bf86db06),(4,0x707407107007,0x36db6d9b0afd58005c271a6c1033780011a1a40527ec15f35c3018a6db1d88b6f4a6036abdb669b446db0040f0fc2),(4,0x717417117017,0x367a72fe71330bd0002c507a24009401fa43356106221b2662684f30c49b1f7af7747336db3e),(4,0x747447147047,0x8d81f8e72f8c019dcd058b0390000159fd186cbfb0002d6f617132193edb00016bde04d9a659fe8c1e),(4,0x777477177077,0x188608206f936c3277c371943162a2e0660cc97800421bd1b66119b6c003bafdb910001067da)]),(2098696,[(4,0x900300100000,0x200039bf230568d8003a438940232fb0000407f568db018904fe48a08c575a3ef60158306bb13000146fa626c1c8e3001033b4c22ddd1ca),(4,0x910310110010,0xc2f7ec00245ca017a1b01cb5800326e41fb8803358f68e52b00258d3d1fafa30300254f000ab5dff6d8785f0054171f230db46),(4,0x930330130030,0x8030683d546d936dea106d9dfe7c007e27d43d50d80022c27c0848e0008f9fe4c554d8000b697e4617cc1efb1e7f1e),(4,0x880380180080,0x104cf30001fd3e45afbcdf2a19fbd8c00217788db0003263c513568c985c7590d93300277741650002cfaf66),(4,0x901301101001,0x3ad5a3136c2e81f277b36db64d91c3214082004c7fecd283002a111f036c005feb7c3e),(4,0x911311111011,0x2d9698074cee94b6000709faa6c00f07c0800bd5e00009d7dde6db815956ec7a4360001231e0c898adb02e237d852),(4,0x931331131031,0x60048afb96da374c00678f701b17403d0df5ee99000a6ac000103ffa9800a10bee9b6c323681ca0728000241f82),(4,0x881381181081,0x1405aaf6000e71cc21b689b07d390d8240299ce94ce10d8ce8d8304093ae43356bacf50a36db56),(4,0x903303103003,0x873f20644075bcfdaa46c1a5ab4d419cc665c377634306fda325a6036d1a1980331e0005fba42),(4,0x913313113013,0x1b60005d27ed300827d09b600d582fee26c0b8d0f81a03c9743b196e8d93347db4db0000905b1a941e2),(4,0x933333133033,0x2600345b3e4cc051edf6aea1b62e1b10f4b6d806cf8e961d2f803455ec8800d163c92372d0c034430001bf712),(4,0x883383183083,0x3600b702f330176fb709b601d003d9a46e5141b626dba4c5a3b9be60403d3dda),(4,0x707307107007,0x301f87800eb37f29a3a6c0ca698001115d154026f165023c60db326698517b9e099f493b5b85d415e),(4,0x717317117017,0x44df8e001bb7a5db18662fc69900f0f6c00049ae8972055f7db6edca1b2543669b00805c2d86d80065478a),(4,0x737337137037,0x1a870b06078be00191ec422bbdcc688c0e3f4a61701f0004f1d3c615682a60097d9ec2180f86300012f71a),(4,0x777377177077,0x10db262e600a2b182950ee005d573618db6dbd4c103dd859c2c29ec86d92980009f5fd3012a762)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2197000,[(4,0x900300100000,0x10c11b1ff1572a4d4e605b70f6d99501809a407d1cdb0000a6af53061fb001087cace3bcab0011a9ed3838e6b000b5c73a),(4,0x910310110010,0x34336aafa08d816bed37ebc61b014109d83502d25b4d4dbc7840c0221c7dd30c8eb000983a28218a),(4,0x930330130030,0x1b6da186fff01d0f17ba4436c56d8c8b4ffa9f9b0044b7411b41b40d350c4db00139af16c0ec6e000c6be16),(4,0x880380180080,0x1b002a67001000068bfeb25bd90d0c64f9800f7fa5b8879e0000cb7fc21d26d806a1d066426bc62712),(4,0x901301101001,0x628b01145b8688008a778a9b7c4dba30618b3f98130062cf50b440151630ff1b6ca0ae),(4,0x911311111011,0x1b00213bc5614e3cdeadcd6478fa800001207b26db0000b67f7736c0001697ee6ce0e1361d941600017ee94b6c010bfdd2),(4,0x931331131031,0xd0200fe3d4a01fd0f35498e7ab8388c2bc68891b6d07c15a32906149e55d2d1cd0300273b9818101b60002dfea6),(4,0x881381181081,0x180ac8b800465eb3cbb43f85360b1edf746c007295eee534f00d43c20f26dcbe68430e3c0004c7e161953f72e),(4,0x903303103003,0xd8020cd28c2b3198304c1194d08d8011fa5ea84354db2b2fbd419149fe624c9a94f0003b9d866),(4,0x913313113013,0xdc41efb731b6c93e24762503014ac260000d21e6e6c11890b90d800df5fc936130337990406dc2),(4,0x933333133033,0x91b6dd3105ef8012b11e2b6002b6600023d78a5aeca06c946c9f93d4daa),(4,0x883383183083,0x366ce5ee076099288d3ce7689855968d9086db6236dfb92038599f09400d307d92),(4,0x707307107007,0x605feb000463cf9b6f9320ed631cc9b42e604c7980241807439ec5301933b80d8d677e86ae),(4,0x717317117017,0x2833402f2e94db6c1c88c5c2e2def4d85b4aaf426958a3db0c1f6818d1df0037de536000893df2),(4,0x737337137037,0x23000017bbf8db7e9b60a3ea2fc89922006edc00110780c22d5f026d8004b8f63a195e4bf0a),(4,0x777377177077,0x11806b1f000106740ba0002e4f847f78145ef000abb3a93000593e49182f79f00015cb94c131f8003f5fcd9b0065e70000e974752c7360025679a)]),(2266632,[(4,0x500300100000,0x2860005fbe6b0541bd8f66db60a006e6f72941b6004277b77303341edbb08034b0fbf2e218275f2ec5a),(4,0x510310110010,0x184d9a51fa2c2000006b9f08a0dea460127690c436ca824a0db730369f000bcf9ca),(4,0x530330130030,0xd80ec7b90d6600927b3014daac1b57ca0001a7fd8c05171c6b206db606ca09ec00e26781e),(4,0x550350150050,0x4c02aa35f3100006f7f4930009e3e6b828bb1ea71a0398ad82efbb763d32ac07b68a6dda),(4,0x501301101001,0xa1a156b74ddc61b1b470e6c00463e6540e03485c0023d8d15f302ee7e0002aef230d17c00d3da0a2180332cff1131320002e4f86),(4,0x511311111011,0x606323916d87ddf4680c3487799c701b4e8c94c037df0f0301126a0c878bf6db2260a02770a),(4,0x531331131031,0xa1b7e10db609b23388db169003217ec9a0d96fd6131f46e9b00efd3903362d860f4a),(4,0x551351151051,0x80b99380306ed5810348fbf41a80dc8ba1cd803438ed10023fe15b60088afea4a4e400b2e0ef93e),(4,0x503303103003,0xa1ec1836bfa19f26f4c448ba302d175ca84d19bef9040e42232580192afa7a40006ae3d516c38065b986b1c1b2),(4,0x513313113013,0x11800b5bd08d81c33a0a9b436c01a8b3fd36087c58003badde61d58f0006bcd870a0b5e6f7e218001ae792),(4,0x533333133033,0x10bf460070ed00c29edd000009adf0f312c0c00fefcd0903046d8e000203d4113601f60a5ec980aec5ccf4072b79846000103fea),(4,0x553353153053,0x1b6d98aacf8123851763d8317fa336b06e4db54c4f0be64213c86e5e),(4,0x505305105005,0x18302b401e236c9360097df619e40600e56ec7246d0a0db001cbbd5a86db66c24f0c00379f42),(4,0x515315115015,0x11b6898268ef591824600ca7db74c204f60005ae3f936c19d87e43068c590d90ef0d000249f9481ed2fb06ce),(4,0x535335135035,0x6c09e1f0009337f07c3f40dba68116557f3200cffc0014d07a26c2777800fe9e83113f46480dc8b9d1b17bdbd9852),(4,0x555355155055,0x8cedd1c007d4318048c03ea18000fd1d898b3334351b01290cfd5f986d80819fff0db043ab7fb249802cede4660c0060887aa)]),(2110984,[(4,0x900300100000,0x62693f4375081105afa3f4db6f4405f5cf1a3b59c25fa68d9a212cc0001242f2360cdcf422),(4,0x910310110010,0x260f0c2cc34a01553464886d9181d25d1834d800761f6cc40000649eec578e6cc803d28ec32),(4,0x930330130030,0x1b47e085e8f343ee2239db36c1bbcf804302287a7a62f41c446028aa702181b6ddb6db0006bffba),(4,0x880380180080,0x1008249b069040c8d0661893666613e6003146d01236c04c1d0c04b13ba58c002a0ba19a4032c0f72),(4,0x901301101001,0x813c004b8fe301e8fc8c376f3000051ef66c0a557a29d8a5be002bf2fd09b7e89f5f00533c00041ba10c0192ba1ba),(4,0x911311111011,0x6c22a48e75839dddecc1ddb002f77337b6c5420c1d41536c04b52d3c1918027167e59811a738005e17b0c36d1d90239802),(4,0x931331131031,0x2836068a93c0062fd893050aa57ea0c506063c97314e1516d3c4b04cf180050ee829b7e6049bcbdfa),(4,0x881381181081,0xaa0e4000903ec455c002263e4ed8066b6fd01fef6ed40fb873067a6dc007cdcaa60b9790d39925396f1a),(4,0x903303103003,0xd809fbfbc323688c18321e0dc04c1cc7f8998224d18886c0056d3c1189956c795e4349320bb3f91e),(4,0x913313113013,0x1b637d43718eefcd9b918051f590499af0d460001356645be60066f2f94803e29800a75e8a9b0caf373d4c1691f7dd2),(4,0x933333133033,0xdb05c5df22c394ba11306fec00a078079fc83a6327700007157d1b047a5c0006a1cf530b29d10b601500f60000725f56),(4,0x883383183083,0x1180edb7706a708bef768ad1016c7bbd8a4c20a2ec7814065b8018bf421b340db2222d21cc61de7462577d1aa),(4,0x707307107007,0x24004b1c7bf3663530300003513c51567ef591808ff9edcbc8ec6e00b61bed591d2257f42),(4,0x717317117017,0x100908c3f824f5e236dd4c00ff3d4392000d40fe952860149e00084ba1839760123bbc2cfd19a),(4,0x737337137037,0x9a1ed8fcc0c30c700017d2f76200118f1b9b07769e8d936216ab709300d8decd300678cf644a3e401f031730a6),(4,0x777377177077,0xc260fb06fd6d8bca9bb5a0047f7f3480a7079bd550dbadb1bd6841d21e680ea90f6056d9144651d08e)]),(2209288,[(4,0x900300100000,0x136d46fec8004c053c134a71fd0000180bf92d2b95bb80004c7b40ce6da7bfdc864ac1c3080001d5fb36060d676e70000311e56),(4,0x910310110010,0x1822acc104001a07f13019ac700062fb12e58af50003358fba6c0d34f0000f17c49435708b7fc29b620ed3cd16dbc6),(4,0x930330130030,0xacfa344db74cd9ac194e8d1202d7dc000c478991c3fd003365d1e41a9b6db649820a16001de9f12),(4,0x880380180080,0x182c9b6000743e930e25e94d3324180c7025fc96e3e007183efd6d962da6f62d3600923e41846000c5be2e),(4,0x901301101001,0x9b6e16db6cd0880a2ec74b6db3236c07960ff9adb9661172c00923b80a430000b3aff6),(4,0x911311111011,0x43005aa5f0580490600080ff689b41157e211847b2b893182ff9031b6d83a0649ce4c36000248f8a),(4,0x931331131031,0x362293a5ba01060dbbc97b46d19c05447de827202dc0008c3e66db26a0c02e176d1835638060c52fb2),(4,0x881381181081,0x2300138781b11b37d8878803109ec94391a484aca044db001d25bd4d83dcfd1cf36c0a000544bdb2),(4,0x903303103003,0x11800b84f4483000124bf1366027da8408dcb9600093a7e06013fffb44d8000a93fc6d08506f12),(4,0x913313113013,0x24ae43726d826d8bd01788c0a53c0032c87c9e6c023819fab13eef000751dec8007647e0c16f9801253d0ae),(4,0x933333133033,0xd9f2c30ee36d821ddba00187853f1a300f6af44210d8bcd373d8b0fb721be79b69790e8000c17bfc42872),(4,0x883383183083,0x130ac870741f823eb64800538fd681eb7468a8625e4f118028e70bc80067be94506de2),(4,0x707307107007,0x60dd950059e5ceb482ee46001d568d16c88e7ec354db001180fa0a00517a8fcb260e43db00005aba226e1e),(4,0x717317117017,0x41fecb46ca185c2fedd3da0c4c0c57850860003e97d9403d03984a20022af0002027fa616eb8011fe000221e56),(4,0x737337137037,0x36016c87b06a1b05b6001187dc26002497ab61169d0d5662d9807d9e43002defea),(4,0x777377177077,0x803b2380011d385c1e77b13c4edfa222836845046653ef3074db6802ac483a120007d3ed54c05f67b5876b5801ca8f02)]),(2278920,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2261064,[(4,0x900500100000,0x118e8c064381e4ca07d6e074726c013ebec8d8038ff749b6d1b6d9b04b44e6ac80ece780029effc8b67d182),(4,0x910510110010,0x140067fc8d37ac50001607f048301a7dea00883be01ad321f2c8747ed8b26008d03d56d92),(4,0x950550150050,0x50002caf664000f6ef44d88434fded0c02aafb64d82edf7e283744eab9b3b600755a0a),(4,0x880580180080,0xd80c0bd10124e84a162bc010a5b046c19dbce84a86d809f1ebd4c2335801253a63236d43f41a82a),(4,0x901501101001,0x50db66b60809361089e6f0d802c73000156b30b4906df8351f6c000214f8b08002203ee930037d57aa),(4,0x911511111011,0x608000d03f06e64fc3efe814806413d8d3602007424db744db14d800e5dfc6f062be741a),(4,0x951551151051,0x3012c6100bd002abf00185e1002231ec98c004030760e6db066713a22400ef30002edcc1db6c82a6c9300e39c001837985a),(4,0x881581181081,0x4a9cc00e3fa154883b0266265b9b3760164ec1398035dd1502b3e431662794e82a1b6db26),(4,0x905505105005,0x96086154d7a11a6d8000084fe96d800d9df62cd835f290faa80271278000109fc261baec00c756438104396),(4,0x915515115015,0x1b6052fedc218a801fa5a19b6c04a76e5e8d3219961db5034990035638c7eb803533b0ae),(4,0x955555155055,0x134cca19267085b1d114f4a6c155e600081394dc38d49ba5d4295c1e000413f40bf9c02e1f5096),(4,0x885585185085,0x11b87600cb59a0126c0440a1ea164fc00131fb7ac6002ef3fe36db0442d90c94c149441a72),(4,0x707507107007,0x8095321909f47b6c16c15151b0469926d8c197fd0669d26d8086d34236d8a),(4,0x717517117017,0x4d8c941800409a82acb460e66cf6badcfed20d842b5a8221009ab6a0d921bb5b6023547f036daa),(4,0x757557157057,0x136fc436dba64020c7d2d5a0886db164d91003f67b36604547de286002df5f66),(4,0x777577177077,0x555e004e07b0040c8621b7dac90119b048d36a0a90e541ec7ce8690301340da09758302228e7d130001117a2)]),(2134088,[(4,0x180080910900,0x436dcc2267ed13018011ede9b6c0008bdfacdb6d82c17ccd8f36236dc360463eda2),(4,0x911901980880,0x6d800506fa2606a8df20a98013af7990d1f021d1130245d875b02232f42443613a37c000577d16c4000694782),(4,0x981881181081,0xc26c05136a04b60024b6f05436aa60e60183bdc9362322f0e240bf5a3728c362b418088600055d7446),(4,0x907707107007,0x64dd7a00a0da2546db26c0a37e40c98032e68288d800d863da1b6dca),(4,0x917717117017,0x2830e1e0ed02b179f841098a3df401b0027c0f76cd8174487ee373b5072acb562fb06a6d0289237a02),(4,0x977777177077,0xdb4000cfa726e528000777f5141908a7d68ccdb0ea8d5e84d010ed6000727a0260f6be00101fc25000427a12),(4,0x887787187087,0x36c09d4c9e8a1f220009a3e0b6906498085dd066400f36cb01f6884073ad8a036dd06e)]),(2146376,[(4,0x900400100000,0x11b66587262fa3336c028df9c9b34db698b841ad82107de60002b69e0c4ebf8000cabc56c03daac000220ec52),(4,0x910410110010,0x30d3fe837e4c93cbb877131af97414128e8c88c8891806dea6faa6d9a),(4,0x940440140040,0x6dbd236da262784e6661b14a0c0327abfd15df600f03c00019577a6c0b61e4360463b76a),(4,0x880480180080,0x236ea186eb7cc1e2602a01a42a0db44db012a1ec28681e68986d4482f22a),(4,0x901401101001,0x6dbc3601737d0936c16c7e7413640e8ee88930f605c0009ff9c4308a9a7b16c099be6a55ad000b045fe2),(4,0x911411111011,0x6cbe7036586c51188f3479402c81b7ac40272873d46818000be7c9108d1dc00e92f395b00015dfba),(4,0x941441141041,0xc2c15360220f8001096929b6c010740bfc444b80131f39736db736dd2d80263fc0001b57f1368e),(4,0x881481181081,0x286c03c85df46db7ce61800209fe982d1dd129873ebc0027f3413340084021a96c0a9bf6),(4,0x904404104004,0x9b7a92dfa368a6cbd4f98003c79f3b61387800b11fa91576207ccf20b6506de26d803f030f0720029ef336),(4,0x914414114014,0x1b000dfde66c1d4c23605c4008a6a4f47e9b004a33080d236ccdb6c940e17f4046c500a),(4,0x944444144044,0x36e1edbe67a392d8012c960000176e40188ca790f5f8b9be007e3944024af0000aa9f09c517638003d76ec38051763c80a),(4,0x884484184084,0xdb076c0f686a95f00c2c3d19986a6c1a37674131d5e436421842c7304801ae68833579d2),(4,0x707407107007,0xc04d67040611ba9815593a12c1f3720fd0fd18046dd42098000d5bc936c09845384026dba),(4,0x717417117017,0x4601f8ae100992806646c07399ffe284a4800fb87704a2e7e769828df001c4f31118a),(4,0x747447147047,0xd81881e973284390bb13d19a64f5e5c81a635e02c139b15b3feacfb9f18616f526e47460685cfb57e),(4,0x777477177077,0xdb0005b97f98164ec2a4001c3bd16c09736000a6784089187e7da202890003d397c1a0026db609b6d9a)]),(2244680,[(4,0x900400100000,0x1e21601019e88621d2236d0400f437a0536c0000ea3e061807dd600053de7641669801fdc866cdb36),(4,0x910410110010,0x8d828006e77f2382d36da260665ba81a43007e4f5fc73605e86c00070bec045cce43b6),(4,0x940440140040,0xc1fad41980a2b9034d83dc13c0001fa7e540d09bd80025a3d1db6000135798751d002ea71ef661087c003d38fed65e73a6),(4,0x880480180080,0x26da1b66f30852f648c5721b5641e740003ba5fb74f54c0c001a8793cd89c75bd80a),(4,0x901401101001,0x21d98167fd8003977a2605dbc00303d4293901a82a8215bc84dbe710d80002c57a05dbf600045aef66),(4,0x911411111011,0x100024bff8c27fee42d07f780463a3136deb36c012d73edb9b000073e7b332083619ac7446),(4,0x941441141041,0x7b17323436d40d3198872789d00d30126ce6e45d9809b600f70d3b12200c82731b001bebfa2),(4,0x881481181081,0x11954cbcc1d98891f003afdb0eda0c02fad1e0ec02c0e000617a8326db011b6f9843057729746854cf6dba),(4,0x904404104004,0x8db23310068c9b6c946d5cd80361fb6050d940a13906e511334082e64e),(4,0x914414114014,0x8c3a289316e1e88109300103fecc4076858006d7798b3602e268db9b4b7859a2bcc068ef80032d0d34c5e8765012),(4,0x944444144044,0x302c818001a86d00213d9e7e980959800841cc4500468b8001f3f21cd36db11836d824a14c57479f2),(4,0x884484184084,0x2000ea6d7fd61313dba7a6c3c077282c82cd3f4361000417cf84db5443003097b5308050d49c86a),(4,0x707407107007,0xc3603e6e68a414f4f76e6c29e8be818db0018b778a602be2f59b452e875e807a6cabccbcc066d0ec7e0016e1a1a),(4,0x717417117017,0x1b6d88100022bf424db6f88d801adef349b721eddf0021b5e290216f00a7b1ec288d1aa),(4,0x747447147047,0x1886003981bd8db6c000117bede41d0ad40146006b1bcd32839450f6c00761d0e1e606fbf00042ddce86dd2),(4,0x777477177077,0x6dbf4cbcc87ece4062b003468d843070ae8dd943000af37dbedb6ac417077b6c7145d8e500a)]),(2130504,[(4,0x180080910900,0xc2b0736446003aa9e4fa86db2ad1fd04a0500264142e0d192980b65dec0d3606248c000a8bd0d1b06b9a12),(4,0x911901980880,0x6c3355378002f77d03630188ab30a4a012ec4f7c6c92378f8de3cee86c6c5395b14919140bfd058da78077e61f06),(4,0x981881181081,0x827d4c00257e84b483210d92d83c91bbffa6db6c465fd9f0007cfa3c5a343673d0f16cc32),(4,0x907707107007,0x281d0021218da0c00813b0d86cf95e86810580c3d74c000394b9d3a0709b004ab1e04182139c2),(4,0x917717117017,0x413f25801be0399b41e547b0ecd8028c690b601fbe05c84b30043a9ee8d804aae41919f79800126ff150d80002bc7f2),(4,0x977777177077,0x3084e7904440006c2f54db601e68fb9200150d792408c992de6417b84000357bec996062a19bb20da2a),(4,0x887787187087,0xd8a084ba6350248af720c906c05f0d60c4d8018ae8e4e5301bd42cdb12022)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2101832,[(4,0x180080910900,0x36c143f721984fed1b4620074574c086cd9b5660388aad1d2003979bcd583a),(4,0x911901980880,0x9b00362f606daa6c0e78d3f93601df1d80001756c2342740648166db5728300407c0004a3a3d5b0077ae7d9e),(4,0x981881181081,0x9b6285032250c08a3bce81486193a53f67724705e675d80bc8ddb0c9236c00e8997c110dda),(4,0x907707107007,0x1a853503abe9f2128b672003966806c01bb0d113604c1ed82cb987444506ddb6001115fc6),(4,0x917717117017,0x26c1812a8bc118f314d0362b10246989b007c9e000b2f7edb00963741a661b9b01ae75a),(4,0x977777177077,0x4111736ef60b1f4044bf6c1800c25b68446002ccf68f9b04449a9f9b200ae23d0a9851d38003f5e6e6d8a),(4,0x887787187087,0x800371ffa860045ff866c01e8cf728a07cc804a3d81984eb0d40918186d8db026d636c4a)]),(2114120,[(4,0x900400100000,0xdb6fdd36726ee502a614e6600179f20620219cf6a937ef304618875ed5b902d549c370236db26),(4,0x910410110010,0x3beb4f6c5ae2fec9cdb6db2086d10ca2c0238b882000cc0c0003e1e466db643b45985a),(4,0x940440140040,0x24ae8cdb6f11ed68004fa5ee20011effbb231038ee686db6000338fd2400259bfcc17fce56),(4,0x880480180080,0x1036ccdb01744b4d4d806d80bfdd9f40f334c2bbf812be07a084d4d1d3f8b0524026b798a6),(4,0x901401101001,0x14002090e944037c01999a126db1586447e87ccd80104efe9e8ebf60016afd86b10db6d48de2),(4,0x911411111011,0xbe721d8d079a254df335ba01cdb75c873306906e8065802253e8e1210dec021167dd2),(4,0x941441141041,0x460060c7a933a091faf36d1d8047eec624c001727c56d9d77ae78da0e99e0034ff431b6000c9bfde),(4,0x881481181081,0x8ee7a3d483280a420d180fa40e641cd1145dd191b6c1e40032a361c637da80a),(4,0x904404104004,0x6212bea1a80cdce9a88d99b00020d3f18b7f506e3007887218aa1b97b6805c2130000407e36),(4,0x914414114014,0x36011f350b36cd11c3c2a2a35ec461b00006d9f2988bdb800a8bd2946c1308034e53d00c0565ed8a),(4,0x944444144044,0x50da8857470fa36d933646b2639076ec2012408c004acfec5b9b3a129dca267d4001722703d8fe4bcda9b02f5cb0000b4fb086),(4,0x884484184084,0x6e81a986a67a3066dbf50c1343e969505d83326cd05fac02edf21098e79b16),(4,0x707407107007,0x60d3ae779c286ee35d1eb42c6746c98065b800317d290d43db1204169419415b41c2),(4,0x717417117017,0x2180209bf83506930c212dd18c4eb800bab4140820cb03332192876),(4,0x747447147047,0x2862830c8ca80378d109bc4430049f68a9b84db66b6dca),(4,0x777477177077,0x186001fdfa160653648cf780859a2b4ccae4e8c883988fd0098208bb4530d92)]),(2262600,[(4,0x500300100000,0x11802343a3db048de00492d1ba2005b8bdaac1b133d04680ca0015cfd8bb0d80072bf74c818001730ffbd0c40fe6000b33476),(4,0x510310110010,0x1b6086c5ed511d3180142869490443fe000baef221759e8e10c14336da8244047ccfa02499a),(4,0x530330130030,0x86cb069360006d1f84c3211887f8fa3b309a3e502b6c0070dfd52300d96df236486),(4,0x550350150050,0x87c6db62cd801a89a0280ae8fb6e1cd996e8cd88259dd40002a87f1202598f606d82),(4,0x501301101001,0x36c01ab8610507a9e001c4bee136a1e436e59001463f5300641e8b4d14c1ce930513fdfa),(4,0x511311111011,0xdb64b6497623c980115bb01400777ec1d300a757a3cdb002be7fe8869f32e003445c46d95a3fb5815e),(4,0x531331131031,0x309817be100032af149fb38020fec2369ab0f26c0364b680824d6500a93d7a6dba),(4,0x551351151051,0x346b0c53da2940005789fe9880ceb01983c5f6cdb696bca0f43768080c9d1ccd0600964f42129f200560fa02),(4,0x503303103003,0x36d81fc9dd05430080fd2524d6804889ec1ac8fd3606defdb8540f319800a31c0f843004c57fd066db06),(4,0x513313113013,0x8d3400ef9d0e6c010a3b0c9b055fec01b0496cba1d36e56d85e681f432434656c1b482a),(4,0x533333133033,0x360002d65e0640c00e7180013ebb1e8049da879800cabe5300809168f90566c0c666000ccb43761c97dbdaa),(4,0x553353153053,0x4c01fff841884374850830dba280234f3403034ae4804980ff73b6c506a),(4,0x505305105005,0x36d80308947e2c0101f42731377c00e5dcd5edb3418cc7c67424ff720db01cb43a812983457d861051b6daabe7f402),(4,0x515315115015,0x402005924e30013eb08011674f6005c66f044e4c6b05a218c473f3c5812afa3a50cc8b78b440f11ba6),(4,0x535335135035,0x4df1b6a253600801ed7250c367a3e98c343e100b30ba830007e3908543003857e821074da3d06e),(4,0x555355155055,0x6c5196dd1690025c6888c30022acf993d7902d46a0a64190e401087eb6d8a)]),(2135624,[(4,0x900300100000,0x8d84489b47a39002ffdf6a9818d98f6c2b2d1c33601d7bd026003593a0914000e52c0002a4ffa167fe0063af42),(4,0x910310110010,0x286db036c00d1fa3a681869fe857986ab3d1f336f1b7843ccde789a1eb8fa388c043fde4306),(4,0x930330130030,0xb48f03901700757c8120ea3c005aef64900b67c0091dd04984e2f001ce39065809df761936dc29b26),(4,0x880380180080,0x30306f921b5472fb61b2db6e536c003757b1846c8d8649b0004c67c181de1800ac1ca0d6),(4,0x901301101001,0x6d83f91e3b0a6d836435f768c5fc002a01e0a03259a384c3f3b46f4c81e54ce8d64070531ee0db088dbe00047f3486),(4,0x911311111011,0x6001e7f97f54c0b37d6c43d6829960066b1e4619ac7480150c1d327d7e438360cc0f3f21ba2000bf0fa2),(4,0x931331131031,0x362811040da2803e6f6d508e0e006a7d41d3281a0f13fe04436ecdb2256126c618c38d279ba),(4,0x881381181081,0x1b13cef1eb0118f00f00266f4547fba14a2f2003489fc106ade02518e944b27a000f43a3a607b5e4046d8030bcd876),(4,0x903303103003,0x3088b28356dfa524e600062b79275190d9260c8ae64201a23800e136293052bf0002337f19b000384f06),(4,0x913313113013,0x4473f76d8036db964004c7fe580758fbb588286006d1d86c5026a39f769b60658951e06c904c74a),(4,0x933333133033,0x1b6dcc2c9f008f23e09293a1ca0c6c760ed8b19c00c3f5805436c000eafd16370be6c0c05aec001f8e896),(4,0x883383183083,0x36981c800cf36119b016c39a32d8050fe8a4222d1910a049b000fcefb213b21f2),(4,0x707307107007,0xdb094542680d1a0bdb3274226d8ada874c0db3c0023a7b2601bcf0003cfd0936c23e1ae8a621f2),(4,0x717317117017,0x4098ec04506004505fec389744040617a36aa0acfedb922e4600f83f73da0dc015a6ff47ac2a73801ab1a52),(4,0x737337137037,0x9069950f624da6084db6f170ec2779819c8c4d920266c036adf40440032df86),(4,0x777377177077,0x360eb9600106ec1bb6d8221b65ce525c81186c168c130880e4802a002e6690b6007211f21192)]),(2274888,[(4,0x500300100000,0x8c048846616642e50eeec13db6c0f6da3a3a50768428e0117bc81cc9a558007cdb40693624069dac18e),(4,0x510310110010,0x840300c1b98220088969250c1cc204f6e502d112ec32784e40009abdcb026),(4,0x530330130030,0xd8000f4dec94604c5ad9f6f0b51c001fc8f84ee798367cdec1d183684194ff4724f8c022e5a802),(4,0x550350150050,0x36005e45fe4c436c001499f0e18e5cc11d53b400c9a051d066926da39b16600584f8a),(4,0x501301101001,0xe27cfd506daa501617d1d1b600098ffd447c21b629180ae1742208267db16),(4,0x511311111011,0x10d6bb05f95e9e91b09bde1e405a20f80939d014c702c7d146d413260000449e43e4e836),(4,0x531331131031,0x205b018002f86103903abf000ae0f64882f6d99f76f62567474f400b27a10d822965b90a4d8001443e87eb20002cffe6),(4,0x551351151051,0x23436dbf4c024ef6ecdb00926b9414b0ec4ec1cc42978f7098df273c05f3a306),(4,0x503303103003,0x86d93db601ea6f53f9b606dfaa1b000140f88c8f4600cd170809362ec2bed1b90033b59a12),(4,0x513313113013,0x910fb9d2016a1e26089cd15031eb41530025fbd0c6cc8c0092e7494409a370600155fa2),(4,0x533333133033,0xf03884f40580879e8545070d832ce43d7309e6fc2024db00cb5ef53784fbd741582b59742a),(4,0x553353153053,0x4c00ce3ed43f1d010cf3b629e205ff9d28db00588ec11500f07e001a8e480eea1fa6d8016cea02508b3def316),(4,0x505305105005,0x36612f300041ba31b72852fea0d9808d5c001db6c3b502ea0d41a04300ad65a1a9a04f921a21b000149fd2),(4,0x515315115015,0x130792c20436f5236c1ec26afa09cdb01793e7c820021e5a53100fd7b706d82),(4,0x535335135035,0x4380b4897611620e9fb7ec85dd38018c34244038d49b10982c062836c999626370766df2),(4,0x555355155055,0xdb000cabdcdb6a9004152bd1e600bef7dea720ce8b3463480005f03f536032d64301607432)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2147912,[(4,0x400300100000,0x4024d7b0004bbf549072886044151f910115f6c024837261fa7a1bb4db55000e737b2),(4,0x410310110010,0x1b63a11f420a530110e9e9b6c449f506ea6e0a0cebb6c422303e201e43842872),(4,0x430330130030,0x266b6daa605b2eea04b70f3b8ba3130e447a59b60347f283130010b7e88da2),(4,0x440340140040,0xa004e2ba018251f68c989fb72f403601421c82250030cb800118f036859a11a387a86f41000725c2026),(4,0x401301101001,0x68638f3476d59b805fbd0898a06487ec8040a9b6401fdb2347236dbb72001794ff76db2),(4,0x411311111011,0xca0e4f1cdb7a500055dac08c400320f74c1036c14c037ff6064d8a),(4,0x431331131031,0x8c19ae682602f3fd93a86e5208c9918dd82189ef72815200d9eb42047fcd92),(4,0x441341141041,0x5fde86c0eaf0320d864d80483c900c9a8043cf7a1342b774000fc37936db00b43fdf0f84001451fbf2321a1fa77456),(4,0x403303103003,0xd826c6c00169e8250d826db50c1b000eefea886d988e1e981136c49ba),(4,0x413313113013,0xdb000312ff37351ad3d92e5d0f434d9a602ee7a718792e4152be7a36e829ccd15e),(4,0x433333133033,0x1b6c4d6029b68ba002fd688b13f9e00176f9bf299f80df3b44004f2cc63c3000db16),(4,0x443343143043,0x428876d800445e288dbb36563fc00c85f3013e6048c72a0270af143fc4300c2f4f686c524c9c81a),(4,0x404304104004,0x618a373d870bfae8c4344fb6c506db7688d91a8071836db9360db7a72),(4,0x414314114014,0x181618fa529b2920a6db05f02fa226db15186497e0004d5a4261956d41146003c97d2),(4,0x434334134034,0x191ba7da924e889858f8ec10405823e85537c481be876100174c6104080098fdb26),(4,0x444344144044,0x141e06538e843d4e06f2d41540f7700617d1284db3802773d0ecb68fa3779c2a360009cd9fef9430000d10f426a1e)]),(2246216,[(4,0x400300100000,0xdb4cc2c6fd8372baf80094de4280012f678213af40001e7fa2747c207a8800e13d8986de2),(4,0x410310110010,0x41c059e311e865b0042ba7ba36000140ea02606c2f0005b3e488a5cc004e47d18b3e180043f941c980221f6c437a321b36),(4,0x430330130030,0x281f9c064eb002b66a0897a3b61ab980bfe8ec01a8008b4c0018bf443d98c2b3a8123b8980856f60eb60603c34a6),(4,0x440340140040,0x6db96860006b4fc498075fb800072cea3600041cf8be2057bfc87e30db366db11596d030075b6faa),(4,0x401301101001,0x12ef800f0da09b096cdbe425509b836c00475bdd2007d6d00a000240f348a0021c31a84a6d82),(4,0x411311111011,0x61094ea0c1640522e8b48290800cd63c0a019ac7000792e17cc84827d6c356527aa03b6db6daa),(4,0x431331131031,0xd8031a1fa12fdcc1c1b4f444d80e56d80003f5e974c00101fb37236c54260d4c30b2b3fda86eaca066),(4,0x441341141041,0x360b5360021a68e6096ba81a3bdce874d4526db606cf8d5d01490120487747a),(4,0x403303103003,0x6de88404d8095933fd700e52e6c992db6c7a6a3d621f18010ff40984043a5a),(4,0x413313113013,0x61b6cc51dbc2025436e9d417a19ccc431400384e8950811964d15a1b1eba1d1b0061fa81a),(4,0x433333133033,0x130badb472619d06ad824db04061d2012db66c8d90bcf902819b6026bae60660dd77def9e),(4,0x443343143043,0x6dc2c38e576799b36cd83778001752d8d7b6c0031ffe28e000598ef336d9b91b176d80cace000bc3a42),(4,0x404304104004,0xc0fd73646407e439d0c843706c11d46000757c8f9b7c2d770a004c1916fd88fb9f000d92f96),(4,0x414314114014,0x1b6812f6680ad4360013d5e89905230c02ae90342301981bd8247d0304244e7429198d6),(4,0x434334134034,0x61b62ca186e404d8006c5f6918043eb080536dda6053df72d36dc2282020907d2d28d7db2),(4,0x444344144044,0x6234f0040fa20b427a1824db2d802af53f53601135bfb122f36c19b64b26a)]),(2130056,[(4,0x900200100000,0x10e3808123908c1a873321e74c208643609b7a8c5f40001fdf84020a7b2473cf001737dda9b600d22f303a),(4,0x910210110010,0x187a5600b6ce646001d57b863001beaf604c6f30bdb182910db284dc8ea0ed6cc0c10eaea00cc36e9c7b579aa),(4,0x920220120020,0x6db6c8663d8769189fcd6000c5b746a7b56cd53a941083989b0052dfdd4da6bb837625300110f9a),(4,0x880280180080,0x31ca0f9bc36c9c60c000b5bccdb6d534eeff7b76007f18e8c972f0097bb4136d92),(4,0x901201101001,0x3685614cfd8000b2bcd983037efcd86863fa09186dd9b84c00b9a24c00a3a5e23833c00a7fefaa),(4,0x911211111011,0xdb02d8e4ca011000214bc9a3233e005a7e0001655a0bedb348486419a012d55c0e6d8002477b441438f1a),(4,0x921221121021,0xc4328e60ad10e665b90049b62f300010978000203f1536d89b600103fe8c9803779c00012d79d46d9a),(4,0x881281181081,0xc775dd0cccd0b50307c5f7d0b600297f652d1a004d4c7da23cf681828043f1ee14c0252bf62b07fb982),(4,0x902202102002,0x48004f7cec5ba01bf1380039bfea79b4359b9b8587f878012f7742bc8db75b1f208c000e9f3084d3c9190d93602b3b7462),(4,0x912212112012,0x6dc2b627d96012c04451800084fb5e6c0193b000413e681c6b9fa60ccbf6a61ecbb400930001751fb43a03c0007e98f16),(4,0x922222122022,0x1b057d7461836a0436e9a8450cf9767e812c191975746e923770035a600013369edb6c5365060480a086),(4,0x882282182082,0xa000f87d89b6a998920a56398a604bded9226780871ec6bb6d80c927fd8d20104f6182),(4,0x707207107007,0x300122ada8008d855924f614b0fb590db6ce86024ed09309a4e036db30b5ee6d898cd63a87a),(4,0x717217117017,0xdba01677bea106ca7826002051ce88c0cbadb70f50c078f744298005b3bc1db3f50fa9a80839e103b300f0bd886),(4,0x727227127027,0x4d904831794b000963dd00f36db6dd430b6ce280a90000ff7ba8dbd4d83bfb3b4166d03febc680e),(4,0x777277177077,0x60149f2180f7fb108801f2fbff9986d94cfb03c9010db74b40150b081dd8659f21ca)]),(2101384,[(4,0x900200100000,0x203560d2824d7b6898601cbcf7e226da10605f4c4db608a53d80022af94db626609881700251ff486),(4,0x910210110010,0x802f0e001907202e86c52661fd8053019715fd8c00fbb98626d800de3db56201b74c8668c53d1934739c022d5ec52),(4,0x920220120020,0x601f8f606c0195740a201f5cc00315ed6600008ee3c19a33ad0dcd884dbb51373fa19bb0e58f000aa3a1d2),(4,0x880280180080,0x16041abecd1b0384cc37a5b41b6db845da3e50b085d30c300a3dbd2a88b70e001181b14506dd3e),(4,0x901201101001,0x8d800f1f7fc7506ed175bc87281f9dc004b5d41111801b667fc1300227fcf466d80009d6bf8db53d7f8002af70a),(4,0x911211111011,0xc6acb9b9805cfa837439d7000ee09eec4465d0daa1a9f9bb5b000469f0a8105ab80992),(4,0x921221121021,0xdb036c014e8bc1e9b6c1cc46f07080926f8cd018d6cdfa9260001369e29a5b2182),(4,0x881281181081,0x36d380dae8ee6d28003bf6a6c1d1fb4d06c07e00121fda9b000defbc961261791fa1532c80005fa3d1bd880bcde2),(4,0x902202102002,0x50600097e3cc5000c19d3f69836ab0021cf0000709d1048006a7b8000e6bf1b3610fbb98ac1c8d800c73a124a6308180a0de2),(4,0x912212112012,0x69b13c644e85ec088dd0757cd040596f6033210d1998443da46868daa),(4,0x922222122022,0xd8188f21694278508dbec1200cff21c9b601f21e7cb423856438139e600843e400003b21eccc2d4600a99c0f01eb3a1ea),(4,0x882282182082,0xcf1814ffa180007a1f22034b4bdc2600cb1ef1688b69bd06287cfcd5983b1fbcc9306e54c011eff714630179f42),(4,0x707207107007,0x2819fbe4f852021d26c31f76788db6acd4ef7802816f4b10d7862f9d9c00e3b8009479021b46),(4,0x717217117017,0x1016af2814dbe4d8041efd00b6c0464a6d3d3600ac173e922c01dca90e84da1e46d0d11402),(4,0x727227127027,0x901b1100288e844c1607db7260245c206a983a3fbd8ad8422b61072602ecaec3c800034ffda),(4,0x777277177077,0x36d928017bad09c47c6c040a3c8033600f689fe1181a129802627efcc73170046dd8b6)]),(2171016,[(4,0x900200100000,0x9b6e96a0c9a97fe10029a1b8b0e7694a36d1c39f300452d4245400c028a3da334d1a98ae806),(4,0x910210110010,0x103001cecfd4db6c94307452d1c868aab80ccb61bb36112b7ec4a0dbb620044dc0009ab631506d811b8fb90e6),(4,0x920220120020,0x23601a8e00128f202e7cfb0000294f169800581fe2010a5e0002c0d116c6e7b9edd600493edba616d0d8167d9c0743e816),(4,0x880280180080,0x11b708628defa2a318fd8000572fb36db67361ee3b1b16a180672c000ff684e2cdb46dbb76c120c57496),(4,0x901201101001,0x201e0bedd286468b3cdbd4c01ccaf6184b31801848d8766c05b97a09418478b00106e8094c2d801271cd0c2665cdb47e),(4,0x911211111011,0x6c295a7da903bf00369c0004fda2a6c6b07f6fc9aaa00b03c01f295f86c006ef3fa8436e8b060001d578a),(4,0x921221121021,0xc3008177fd0db66a6d808053db000f59a4ac818005e7ec1402127000493dc91e14424e822410114406c0a),(4,0x881281181081,0x36000fefe8c85a7006d5b9df4c0312a4f8b40c6a6003be610226078d98328175db0c9200544e3cc89f46c253db76a),(4,0x902202102002,0x300bd00f55c03763b9016601440f6a27f64000164fe0c88b986653b07618b4f526ac86c000234f6c3095ec00ae8fe2),(4,0x912212112012,0xdb6c360ef48b75080047fcfb736247a3ade06d8092c6e968206c0047fee46c7fba10e5663358f4019ac7406),(4,0x922222122022,0x4600d35ffe36d8011225fe920dc3b02727001c4f4b4436eb6c0741c68c98ba4e014f9d424801347000163ec0a),(4,0x882282182082,0x236e0c0409680c1036c114a0e1012c559600ffdd14c9c3e6d83d8bf4bc001f0ec1268024a18020ab80002d9d01e22fe80145d8fd2),(4,0x707207107007,0x302aaae8222ad1b14436000999791190329c74039b029b36c38aaf807ae74348d80005e1f96226ee00007adf56),(4,0x717217117017,0xe0da731d74700c34600e0cc80000a26fb79002390fe2b0024ddac029b6dc3d0c0ee044f148db0a0c007c9e4e),(4,0x727227127027,0x36d9a460a6888cef8ed1136041ba3940003dc7d9886d9180554ca036),(4,0x777277177077,0x621a2db6e8600049d43ccda8548ef817ee9a9b0045d7fe44008a47b318004a9d832)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2269320,[(4,0x500200100000,0x180e04c00120701b00263e874436c56ed9cd82360e1060014c39d4c009677a9b60140a5ff136cfd4236926db86),(4,0x510210110010,0x209dde001a868c9ccd31a62804bbf666d812a2fdb144017c39e892fea024eeafb10cd9300b6000f17d08db6d82),(4,0x520220120020,0x54041cf99821eca4567958cebc02b661ed49b287c039d49b020dd0c819c7d6a6a8873de82a00c7febfb3e),(4,0x550250150050,0xdb4f8975e873732760ee00033cd887100cb580133e612680850076a6dbe21ece8c9810365941bc6),(4,0x501201101001,0xc0fe634e44005fdf60990505ce52f81803e5747a61262e7ae600b9fe84985d590000604fc26e01111bd182),(4,0x511211111011,0x1206db68b6df246db14d20c860d8ac3939416383098e7760d10f14b2fd24a00188c6f76),(4,0x521221121021,0xe9f50021aba3f4a800c0599fb79b2c14d8183861db3c00123dfb0572e648565a40e1602307dca),(4,0x551251151051,0x4db182a881a396df982ca16ed864c5735e84400110f8a18300010a3e0841c8f603a0936dbb8da7c021cfdc2),(4,0x502202102002,0x136db210d802b6fb1e940009efecf6dbe4e821886cd11b210d9de469a0a),(4,0x512212112012,0x1b43664d87a476f36d90c366d83bb60047fd080807ea7a3b6d800043fe6d8458f801ec8f16),(4,0x522222122022,0x10c02218bd1d913030011169e88c00103efd5b661536fffa054900db9d1c4b50cd3010ebc00083fa028023098002db75006),(4,0x552252152052,0x1c9f0004d3fc498f80056d7f330c9180389d826604a6b800255741230c045a1bfc988456b970000c0fa51094d8704e004ff986a),(4,0x505205105005,0x8d802db746186d99b7e46dea6091d90cc5018369192a6501a606cbe0014af4f32187a99e762),(4,0x515215115015,0x6d8bee2bcef4001085e08503f36042b362136719e3a3436d187342c3a1a28376140c175befc822),(4,0x525225125025,0x260051ba7b9b4a9c6cb8c8b95cd80460f09b1e508bf50466bd1bc014d06a14b6db6a8a71c8000025efc68d80d0bdda),(4,0x555255155055,0x506c01918de8a30106397f2a80020c3fe261fc5780007daf166016edecd50608c65df8a610b780b43c7e01836dd2)]),(2113672,[(4,0x400200100000,0x43075808c7d9a62d629fbf705e9bc0045317da60aa81d06982c18af804157becd000e27fce),(4,0x410210110010,0x50db37a5f4e005bfda84a3ea89bd41f3e0109f20e5230001787f9241b14a0f3ba026dea),(4,0x420220120020,0xcb3e4376c012e2bed1836868b8a398000d47283930106ec4ad80099bc998136ded8bb600a03b407e),(4,0x440240140040,0x1b019760fd4db006d9ec19002ac47bb6800155e909334feb99adbb736884014c574a),(4,0x401201101001,0x1b181b05e0c7e82145534053003a0f7913000530f729b01e83f4120c3c05feea16fcc2ca43ee53000dabe0e),(4,0x411211111011,0xc01be7181544093270ca03623626db68a6d926c006cef83f941803857a298441600935cdca),(4,0x421221121021,0x761eddae8660ef5f3b205fb90ccdb366db62e60db600023d5f8f080010ffc18525cc004061a1a),(4,0x441241141041,0x4b498077e60003187211872e69e854cc000460f9286de26c001307a1b0001faf17c476a04fff800ee7982),(4,0x402202102002,0x360a8653daac02d61983a506c136f4e964c005dcbf64d82dc49e846db62937660d5b9d2),(4,0x412212112012,0xb83600a53445b002a87ed07cae276091c1d1090daf4226c9236d4db10cfab2474a),(4,0x422222122022,0x80182ffb62a180298fbc421801193feab09a2d86d5a41b0003e87c9333600e988f11bff218022f7f4e),(4,0x442242142042,0x602069e000694b8da30283f800748743236d5e60013c38001b7f526024e79f3e09cc1a3149a1f00982e9461028ec346),(4,0x404204104004,0x1b01eebfb055a7f9db36db136dc7c1bb06421b0230be97bd4cd80a9efb0dbc6),(4,0x414214114014,0xa0004b1d46d80173d7fe98773edb1486dea4dba36da2603ec59809023310cf46),(4,0x424224124024,0x82a07b6c16d074c8013caf434c07d1d41130124bdc8b4fd8000b57ce1fe30d99818c1a83a6),(4,0x444244144044,0x33f20e7305b2c016535062e6c73ad70b6daa6c01f9dc00065a3a05ec065a1c6f360000a37ed36daa)]),(2097800,[(4,0x900200100000,0x1400611c83f51b6d1360927b4669a797960008a3e894c06e95a83e722eae6a420defb80b136da80b906000a48fea),(4,0x910210110010,0x185e9b9460f20453950708151002a4fec16a6ed994009809ddc00262730300953c005c433c1a6c9889ce0000c3ff86),(4,0x920220120020,0x1b01814e000130763460427a206b30db36c19cbdbd66c000a5dde8db0913c68dab3825ad1b721c6db66),(4,0x880280180080,0xdb6e02186c19ee21e8098146bede21030c32160001dce848c1b646d63e6c28f694582700117bdaa),(4,0x901201101001,0xc306bdb1b6c886646d536d81847ad19a633a4ea0d0db001387a2),(4,0x911211111011,0x24075d1748248c079fefd11b78a1be62117a4f6ac4001655f8a62ef790646168c1a802),(4,0x921221121021,0xd3bd83ecafd308043bbfa004db01c5c8000128cf64db62b41b082082afc11b64dba5284ced836192),(4,0x881281181081,0x1b74a3529b6c1180118a7db308879b61a0007497631cdb600cc4de26c0300fdba),(4,0x902202102002,0x42c7934871424f3689860139da853181dd26d1b462f8643520110dcc051186d67ec0a4301a618c00007eb5006),(4,0x912212112012,0x6581cc36007aa57e9140010cbfc4c00a63a7a66b1d4316c019ac7ed9918a7001f6b3056ce0000d514fb6),(4,0x922222122022,0x1475cd046c9300f9b44c0fa3fed5cda45e0d2d4156d8006341e69b62b207c67f000bd4fb08e),(4,0x882282182082,0x858092abd431c8db736011c77ef5c6187bcf750f879b049a0e1780ddbc862),(4,0x707207107007,0x9b0206714fd6183b72836e8d800d340f94325751b60303bdea602567b236dd2),(4,0x717217117017,0x40fa360e6c5c80469ed4c0bb7c001577bb18ede60810e30022ae8f45030c10900aeb26d002),(4,0x727227127027,0x4d8611a1d18f60324e666dd9b600552630426d518aec19881b7001fb761c9e6b2de003d6fa5191c2),(4,0x777277177077,0x28216b593b094480001457d28a17d801c8da4006dbb66c007d6f24d8a40d246007bf6a12db6da2)]),(2167432,[(4,0x900200100000,0x4083a5fb663a2e6f936f4506ea6001bc7be8db381bc980003637ba800813db2),(4,0x910210110010,0x360f0bd1a87df9d0d31a00e4500e18980004bdcab613fbfda9b043fbc0019d6e6ce6ce68dd8686d800379f92),(4,0x920220120020,0x21b4c015178000ae7b16f3266b3800539f422c0e629da8d5fd180013fbcd086806ee6bd21b63ba7b001ac9e8e511a157b21e2),(4,0x880280180080,0x360b409d2916cea0c99941b0e6be160ba3eed30603ee644d9b236a6c0b67aaf46),(4,0x901201101001,0x436dd440dd8566003eede8e2e0ec866908c82666846d800a49bf933035bb6000ccc341686d8174cd72a),(4,0x911211111011,0xb1818f610632836c9e49ad002b6ebfc236029143f3666db1283058c72e80c21b22300b3fec1a),(4,0x921221121021,0xcb382e8136d8a9b78a47b68b3a1bce051763a819b00a2ec7d198383ce0016a570984f47d8d6),(4,0x881281181081,0x1860ae1afda900b5860011c1ea44122adcc4a04ce7801967605cd8007b93c1da95208ffcd19b402c81a832),(4,0x902202102002,0x2620575b9da36dca600611ed08002d9ff1d046378002877c96d8030e16d29364258e6d8a),(4,0x912212112012,0x4600410ff34c00ca94f8391b704c008dafbe44011a170001656828e739780028d27f2183646a25a7a3c220f236880e3ba22),(4,0x922222122022,0x16539a04cc6ab6ba18e0003cff729761c04707000124f3a2300172b7ea6d8000d56fd4da45553b001f93da7a0645780253e2fc2),(4,0x882282182082,0x6db72b07394900801bc47d39684f1afa0936c0fe00579189ec6d1cbcc2d2fc003f23e0c0defdfa),(4,0x707207107007,0x112b6013cae6ab61bd2fb016607be7f64f6ca0417b50f46003f497f15b6db6cb6c936d8a),(4,0x717217117017,0x680bf9e00a16e50718030a9a13203e0074419201ae19775940dca64608732640028bea53036db2523bb00002f3f92),(4,0x727227127027,0x6d8005cbea1053506c14002e9de440c4c86e530ae2f01fd701f29b032572b4d995bb6000b3a363537ce),(4,0x777277177077,0x6db15b2016cfed3d8bbdd18007621e8b01aa7800250ec03a6d7c1b5f41b7c983cfe0000bf5e69b64e)]),(2265736,[(4,0x500200100000,0x1b06e9f001509f04dbc4c0773e0004463ccdb0006f9f64662cc01440c20b2003ba7c87350e484d2dea02e),(4,0x510210110010,0x8013053c4d940d2029632201e9b6000c857ed4c6c957416403ce3dbb4db602d094789b6ce),(4,0x520220120020,0x306f4c07fbd92581b64a300d47992081b6cc200898ddf360d9b9b95a028850d8a6),(4,0x550250150050,0x808bc0fbe36e9cc011d3000329e439da86c51836011a60f0815b828bb1d421184b21899182),(4,0x501201101001,0x36c0cd00a80a7fd62200002abf946001053df243545861b18922ba8000141ef4364818a),(4,0x511211111011,0x96346dd2369c86dd9ec10892f31b000b93cd1000ae7d690027d78006771f04431ee8c0300fd8a),(4,0x521221121021,0x9a9b6de3cc1f58e000cc0e4016d81dcdbf6240004d0fb398b9fe7d41536065cda07303f0f0009d4f82),(4,0x551251151051,0x43000f54bd1d18012ab5f04d809c30839400655d1e9039cd91b6d849a837d804c6971c8741002b871f76),(4,0x502202102002,0x130005cbde00d5b9826c00ba8fd24080210fce95311eeb4f6d0d81c4e005dbd8930000ac1e4306c0384fd8be),(4,0x512212112012,0x1b6c96188ce2ba729b00a75cc4d941ba37f1cc0830513414d80596f6dc80601eafaa),(4,0x522222122022,0xc6046c00b65cc0c8a0dda8605fa643579b666ff9e6e021b64c04146005b7d3cdb26),(4,0x552252152052,0x1830019e7dec3000013afaa61886f904a7c86d53600eedd0d11b066c851ff634926dea),(4,0x505205105005,0x1b6000a5fc1180cb0011efd0876668dc99f373001eeec03203e9e8741b31cc0053ba3e5f0f44f40241d2f1bec05f51e102a),(4,0x515215115015,0xc029336044818060738408982112bd83008d8f60540f3fc003d03eecc000431fe8fc801cfde424d8009637ba),(4,0x525225125025,0x8efc011c1c00048bb1640260f000907f2e230148f7fda86002c207d9e61b0005117f89006827b1e380b802f2f03e656157cd886),(4,0x555255155055,0x1b6405e16c874a00652686887f9e10003aaf548003fcde221401cf9446a00fcdb1364014975e82e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2138760,[(4,0x900200100000,0x101013cc1d506d8260314f6094dea6cbb1be002275dca1afce6600062e688880330d31f3360ace780037f7a86a),(4,0x910210110010,0x11b7e6d36d77602c3487321001091ed53070ef00047e7ccc802f59ff0b9b188e6e82d40232470003602eb6),(4,0x920220120020,0x50db530100dc000bb74242a7b21b11b0000cffcd11b0110774f2dca0a440054bffea600693792),(4,0x880280180080,0xc4cb68ccc05103f64c685a000ca73c990e0b0588f42906c000612f92300cf55ef140e91b000a63f2001f3ec0a),(4,0x901201101001,0xca7d864fdd18e882000953db22357010afd8330c0000cabed414a1a385307d049670abc98ac1c800008bbc562bbbd1b56),(4,0x911211111011,0x30dc068e13c818d9a98030fdd486c59836ed7032d13ce9b606c12407a7aa1808a93d410436dfa),(4,0x921221121021,0x1b601de600106e92b0350cfb6cf309a9c460f7fb000679a12866b1c0063bc303d0eac5803358f4228300881300004a9a7243003b99fb56),(4,0x881281181081,0x21b4368e5322cc3550c0097efe209f6e68983d2dce9b604040bfabe800bcd3c586c2f6d82),(4,0x902202102002,0x36022c11f3362f7ec00533e566db00000bb9f30fe98f47ab60ecaf000623ea56cc16afb0280bb7db2),(4,0x912212112012,0x186c1897b3dc084800686c7e11575e035ba9ff3484d94da4cf9c2c2d46009adb0f4d06709b227db1cedb0e69b5d25e809ab7346),(4,0x922222122022,0xb21e0062390d5b232421b7863ae0268b0005dce6024c1757bf34c5981674e4192d800ae43fe2),(4,0x882282182082,0x36dc9bc4f6ebc81127af6db14c0925ee5200a60e0012a5e804e8292b8f98a6da2),(4,0x707207107007,0xc03f4600094db416fd94fc747e986d82882dc7ad1507e3081b2c3108f96909b600710d607086dd2),(4,0x717217117017,0x6db10f37440c1df0257127f11400a60fb76b6cd254e00b5cbdb18435f00151750f7a601dcf08c5ab300002107da),(4,0x727227127027,0x144d27c16e811860ba060d610a6884273804e3da07ea6c129ab74220683e0254687f110d808ba3fd1d00f1780007c3fb2),(4,0x777277177077,0x8bb9e1d29fe0002417208000783f278d9be62710c1568c1a60096363c0add5ce926e9e6c002f45fea)]),(2179720,[(4,0x400200100000,0x18c19a8d8001511e68e5d900002caf536c505087e84ea0d933deb6ddb930333dcf6200dfbde2),(4,0x410210110010,0x48005f65c8791b609b001a05ee4481335e6f132c0c00125fd0e92074a1d9a21b6c002ec9fe2),(4,0x420220120020,0x26db2db6027ce3ff0f3019a5f7d9d9ce00336bed21fd0003563c1a36b3916d8372013e37a29043c7f000356fb6),(4,0x440240140040,0x918bb5d4d84098fa111004826ea1e9fb361da1af7f002eb7e46017cbef110243ab50d33812),(4,0x401201101001,0x36d812008d8b7fc110d9671c3ed4a10d00065a5fecdd81b7b8f905d5cc0208ad193014430801081a14edcd8a),(4,0x411211111011,0x11a2db6d5f3604205800140f5391822b8b400aab7445b6dd2481b000a63ecca1b2),(4,0x421221121021,0xa1c0c401dd8d1001b3a79d621b15400acb502723304937fce8136c433a2708119b6655f26b001b6d9a),(4,0x441241141041,0x6db287fe4345721b613efca72b9b080a5d518000a13476c60531f6cd3502941a4e00206ce9a0ca03000115698600531fdd2),(4,0x402202102002,0x30c032913a104e80446f4ed7960c07659ef15b6000d85e28401345d103060212851e4fd36002147b11b6ba50cd866),(4,0x412212112012,0x8285f5809b0a1878000ec3f89844edf2146c5a4ce001ebdcc293605ac6c000bcae8b70038a93cdf0a17c0241e5002d810bbdfa),(4,0x422222122022,0xc1d2b0028f68c94104fe00491e8fd992db6c33412a4fdfa6067fedbc14be80163e3ade6c0b7e79158de6872),(4,0x442242142042,0x36928339ca4b37436cd4c3c0cbce237cc800d03ed0d9871dbf600fe61036fb6e114dfdfa),(4,0x404204104004,0x6db0c20df3c80ce031e53d8f4d8d841b7800a40f3469b6d5463fe9fa0260659f6ccd8025260003fb986a),(4,0x414214114014,0xdb78237e986d98a06002c0b7d937075d123b08860000a437e126df194000017278a),(4,0x424224124024,0x6c1e2f800c5bccb3ce600b93d9a6d8021936295082fa20d3d3031076164600a9b37a3820161bf61b6dbb6),(4,0x444244144044,0x10013228ff141b24c1fdf8006dc1e41a0df0094bdfd26d82235574a10db74c6eff9b1b6d825837f901a)]),(2278024,[]),(2163848,[(4,0x900200100000,0xa181e42c0030d7a62c186c6e7ea4dbb2c0d80001a0fc218010d0c0010fe9c92044c072cd4054032f3da2),(4,0x910210110010,0xd808c2fb210018faf83060dd0000de8f120d01934369e8f88dba66d80e0b6e94edba6),(4,0x920220120020,0x13edd4a14b1836008aecf02000a61ecde4603c2bb00028ae37d83b6d1dbc430089fedb640492c00449a8387e),(4,0x880280180080,0x607d2605c5b00209e869b6f940cd8c009f5941c9b096bd5cfd4040ffb64c8db78db4befcd1ba),(4,0x901201101001,0x3004747b1118107b4d84630c73f76d8000953d124000058df22368137175e866cd82281aec00d4368e),(4,0x911211111011,0x1031a9ee8d8ba31568a985da70020d300003e1e536c0120bc0001f8fd42b1fc01359f6a3406e5a600550e0001997aad84b13bd82),(4,0x921221121021,0x283c45f958014df4742567814575bd89eb1d3fb001a77a39b728804560f6cc903506004efbece),(4,0x881281181081,0x9f5f8011dcf3c8200004cdfb788060db0c481347a05a6cb305e5ed36f5e60ff87d91b6d9a),(4,0x902202102002,0xdb7a91b966d906d9c3604c5d78d1cb360d885c7eeb6c91b56c0155f431230216300089f416),(4,0x912212112012,0x21b6290988f957b1260077d60000da7c12010e04cfe2236812d77a3279403fd8bd09481144a7b8f484700019e7b36),(4,0x922222122022,0x3011ebd83400a1380085f940acdb6cedb84c80f479f4118691df2024204dc04c83801e3772),(4,0x882282182082,0x1842b360cdb000fefbb36803fce9d6b07e340002c8fca46000110bf4e6c0160fbfd3001fb7b46430005c9fb6),(4,0x707207107007,0x2033b7db9a9520df8e0c1101035f00058cf433400535c7b3cc0777ea32872),(4,0x717217117017,0x4015273306a6d8001dcfe3c9b0002485ea900078dd0c683d0c9300030a3e8b619a3c006c6d83236dd2),(4,0x727227127027,0x9017000ec3f8e43a00a259b0080fa83430634fa2260bb9f800073ef75b28eeb2d2130c021a68ca1876),(4,0x777277177077,0x1042ef451b60100e4bc50acb0122ed0315b6f136d928d82fcff4066102a35fc000a3790724673996f41a)]),(2262152,[(4,0x500200100000,0x28027e4bd99b0315f6fd366e10da1118001b4f8223a2d3c89006a3b07629ba024a80688b46b9b56),(4,0x510210110010,0x30259f80055075a89a2838380005d5da8442430bbc050027d0e84e9844e2f582d6c02622be92836d5b001d87be6),(4,0x520220120020,0x8d813f304f14cd57bc00284d8609b6dd44571e8e6aa86c13e16f639bd64c0077c3cd40077dcbcde),(4,0x550250150050,0x4021474794003d0cbcd4dbf116a409b6f6460c47a19a6db0002def8a8d80fd6d012),(4,0x501201101001,0x1b6d8009afef54e106013a6c2064d9db309d006ce776f3149b6e5009066001fdf5b1a8f30004a4ff2003491f82),(4,0x511211111011,0x616b8f66f6db148da9b14a13ed93d9f6655d6d96746009edb9d36da981993edba),(4,0x521221121021,0x436c04086d1f9b01387b6f046d936007f4e81086cd900314f00028dd40946dca),(4,0x551251151051,0xc360b2a039801b6db3180118f6c18351f00786b4766d801cb8be210000234f049b024000cd07fa),(4,0x502202102002,0x2181773d24706c9b6000f1ef756df400c83c81a2001a69ecce09c356eb4c0444b856dba),(4,0x512212112012,0x11b6c0005d6fc16d826779f43d3600293f036598d87dfa60155300308cc0491f601d63a1d2317600ae3682240e0016b97e2),(4,0x522222122022,0x241b001e95e6604296a0084c7e016af60cd802fefb54c182dd1923728860113e8a6db06),(4,0x552252152052,0x802d5f800023d7b3b00493a226d80231d81541b70936e56c034efe84446db9a0afcb17402),(4,0x505205105005,0xd8001bf78388001357d3cdb60031cbc86000342f754320190753c81a64dce4c8d92),(4,0x515215115015,0x315d41b15a96608037d29980cee3a23207e5c6d8001713dba641360039e47fa),(4,0x525225125025,0x1044d7d0a4c6f5767d08329e6c2000491fc78400182f7d4c2b2ef0000b93c5328a87dc9b628a1019852),(4,0x555255155055,0x22df610db000fbbe8e6db6c14c00129fc536c4db201a3c772b36d8a4687326)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2135176,[(4,0x900200100000,0x18612baaad40cc203f50b6401289c000777d835825f2d11400c0ec000885d1d6db017c59c83230c007ddff936d9a),(4,0x910210110010,0x1b3031d463083846c10a4fe00156f8f6cedbf4c199f6000f17b408682a80afc20166c07067000281e6e6d0a),(4,0x920220120020,0x4002e4ec051580419d08e5dcc08673e7cd9b001185f57260587ffe74100037a3a11400212c001f8d602360b8be8f8a),(4,0x880280180080,0x2402357fd9a986bbc6f2bf88606f3f786c0ed28b9d100016b33e164983721ecd8073c3fb35b68194ee03ba82a),(4,0x901201101001,0x36428b6002307406c3ae39fb368585920d156dbe72051c014dfa14d4013a14e8edcd831a4db0c6dba),(4,0x911211111011,0x2180201f61d6deb30807106f49504bcb8015f9e74c19126001105a00c01aa270004243841acc08afb9a2d0d4d87218a),(4,0x921221121021,0x3061138002edf2346004bd9f2d40cb5bc006aa3e6b01242e14460033ade6d8065d53e13626b998001ae6d029846df900000b12f06),(4,0x881281181081,0x20057d750432527e002239fad180964e749801533d9a6c07bbed1621fa234ed86c8d85cdbf41d2),(4,0x902202102002,0x40042b700007e3e8c1438b000338f20298eaeaf626c02b79e34c0098f9db6c09018fa91fdc89348d3de40536051eff43a),(4,0x912212112012,0x4002693c4db6d80004d1f145032a6778019ac78540815f600cd63f2c40007f7f45b0135739632ad805c4b9bb21b02f294e9ee),(4,0x922222122022,0x2000ff7b68c84471f8001a43a18c36f540844e005ccc000477e8d4436004ae27ea60a0721ba263fcd4db0190cf4fa6),(4,0x882282182082,0xd8012a2ff8c6c67a334980c17e67d9b68578e33ec63918450d1c64012917f16528660f161445e002ad782),(4,0x707207107007,0x8a0c3cee6c18aab7007193615b5288db23600dfdb4029a0001b57f05036cdd0b246c22),(4,0x717217117017,0x6044f90c4d801914f679b6a6d9332e216c36ae0f9f618b36083f07d8236d92),(4,0x727227127027,0xdb6c8cb07221b32828081246580a88daadb542f6f432c4c078019f7956d9a),(4,0x777277177077,0xc0655a3950009ecfa4c10c242093ed30dd26010c027b236c06790af9298140245b18e6dba)]),(2106504,[(4,0x900200100000,0x1b64c800366dec99b6d82da1410c004be9906fc450661f1bcc0893030006ffdf2b13cc9800610ec22),(4,0x910210110010,0x4001002bcc801247a01a8828bb1e6086dbc4d805fac001d3ec62c5febdb366db66407d9c2096),(4,0x920220120020,0x201b80f43adb0cf8b5db61d103e4343600e73de0cc146e8c8d80029c7db276f61bef90038411bba12),(4,0x880280180080,0xcac390f0c0094fa63528bb1ca0a305fcf2b8914e002febc5436d2b53bbb04e4003b9f23618b1d80014e7a22),(4,0x901201101001,0x62965e430186de220008007f250c0027a2bf136d9185f0f600931df6090349960012b5a870a0000680fd2),(4,0x911211111011,0x2447f019cd3a6047ee5000074b7c9982252c00385746cf32ee8cd9b67e62c390f30340fb6f13600315c000449f41a6c045af80007ebdd2),(4,0x921221121021,0x8d801e87d0d48d90fd08200b29273ac36db70b206000232f93d360e6e1864f68ea4004ae7dba),(4,0x881281181081,0x6c00131fb336db6f9e40089b3fc200524d1ba39ae8d9a86cbc63b5ec50d8d6006ffd0cdb0006ab7e2),(4,0x902202102002,0x36d0d0005177d19b4ef1ae0003b6ea00983000a53c530d4370d20001529e298dcae9ef0d80264fb026),(4,0x912212112012,0x4c497d5a813b6dc338636d6b8160d5ce74a6ed504d93115ba00d21ecc05201f21da),(4,0x922222122022,0xc36c04600d1fb0c9b0b705cc408c1f000b77faa60527cd4508776ee0007fb40480bc9f80001faf5040d80801fd35e),(4,0x882282182082,0x1b2d51ae926c01e7f4221010c43683880077c67d14d8002aaff119fed0323600034ba7a1851c66100a),(4,0x707207107007,0xc0469ec0086c002d5f44db4536aca017d2c00f63d08403b33e809b220231856),(4,0x717217117017,0x2607292d3840031befe791040d9fef0e4f468c4006f057f14600187ffcd36c01001d95a12),(4,0x727227127027,0x389044b800230ba5086c15151c85336c034a5c2c81b07c6176c4a607a43468edb0c5c9c00279bb0e9b6f0d80859edb2),(4,0x777277177077,0x18693d45980927731f3f25cecd8708db00edb7e9b88f95600181ae929d1bcc0001f279260ef0c00567d806db018e17724046)]),(2147464,[(4,0x400200100000,0xd80b89c660ce8f42a60b03e01ce077f08dabcd812579fa8c01b6f0002aaf532301545c000a67ee598c10316cba32),(4,0x410210110010,0x360eab3d19101ebe68288237761b0428611ea983b560049ae4089b78c848bde7c6215c438d1aa),(4,0x420220120020,0x100e72fa22c5945d2f3604e47516f7a0536dc886db244000529f060227fb16),(4,0x440240140040,0xd304db74c14af0019e7460da0e6c536dc2e1ac976c5a63857b000045b7d8554f638df5b7422),(4,0x401201101001,0x802cd8c00655b3035b00f7f4f9a58fcc7a552ef3600680c00049dcad60d8022aef484ba550c000aa0ff640e009b7f7a0a),(4,0x411211111011,0x360049bbd1c437ac6a27b7ac1036dd36c0c483d8b6dd3980385fda6dd2),(4,0x421221121021,0x809837900361842a0a348113804b59a3133dc3bc0012cfff44021fe1764d67c012abf455b877005a5181ce346da2),(4,0x441241141041,0x1b6d80006fde0404115a6350277af2964e43569bb3071ff08393008ff99a6f7081801e0b8000595986a),(4,0x402202102002,0x800e6573102cb1e9ef26000588f1123ef00fea5fd110d8000b03e630daa2b13801ae61036c46d82),(4,0x412212112012,0x6d027bee3c2013134380216e608c360001d6af97207f2001cdc5f0f42191b01649c000e5dda9b0040a9f8113f376),(4,0x422222122022,0x460267bc86d926410dc5b0002f0ec387a6c03edd3d9b4464f68f9e6c0039bbf2d44811694348203bbf52),(4,0x442242142042,0x28002efde86a04b4600537d8d4d8b969700020e74a088051763a81b30407c86d08d80035cf84a1b42305585800351d2006),(4,0x404204104004,0x100393ca0710c0c5f9837421b7300981b0801328608052878000d9bc5a44057437a740f4ebd18a),(4,0x414214114014,0x86dd1b001445e2f882128600610f826d810525741450000e3fd9283ac7c05ca5cf2378eade3406),(4,0x424224124024,0x2034b7801d7f7ee9805aa9a534c059d3a2c600aa3c00649e2a0e45c20836d803dccbf84908019f81b0e25e56),(4,0x444244144044,0x9b6dc8dd9000231bd9240063dd2ec0bd61a0a4018b9c00062ba4ac8fd886c00264fc074590006dfc82a)]),(2245768,[(4,0x400200100000,0x36002e7fe6ac0f00de39b2617a5e91f3fb6c9795d79e0001cd7f588acc017268e54c017adec3a6d82),(4,0x410210110010,0xc0b1578146c00d98f85023b9e60ced84d5e00b57c803297d0050119f8b6ac70000959f34ca0da82cfd1c2),(4,0x420220120020,0x356b6660f8c309ee0030c9e96166fa41b6525f54e94a000b12f64c00837df26d80078bea10d82),(4,0x440240140040,0x4d80a27e009d79d11ab281b6d111b000b1e5e86c031bfd8b7cdb5500533c001bc6c5a),(4,0x401201101001,0x42345800fc61011b273738418cdb6c04305f057a0dd4c0a23001fde65b000b54f3446071d6b4c1c6ed860001927a2),(4,0x411211111011,0x1b6d8ac36dd228344b5dc830736da3489a1b9c2db6c0014ac792c923f003e039c4360002af7f2),(4,0x421221121021,0x80196e86947a6c008197d1b6c91ab734450749b6db40f93992),(4,0x441241141041,0x30c687c000d18bd025ef0053fd837e46c081bfdb9b001d2bdd98b8534059820faab4266247289770e3f601729fcfca),(4,0x402202102002,0xc0d43d1e2240c03f5a36e50dd3cd4c2a29e666c023fe7614b22a6db0013915e840144dc81a),(4,0x412212112012,0x324d86c421b22a60cd6380012f772c66b1c004afe8a9b0101fc0941b849b6c6d202491e9742a),(4,0x422222122022,0xc9ad4e8336c1283033d8732686cd236d826009ffdba69ba312b9d1ba),(4,0x442242142042,0x400405dfecd8022af68cc207bc2000007e8f276244bc005eee748800062b7b18e4a64305a02f51c8360400163faa),(4,0x404204104004,0xd86d4f3e875b6d91836c8afae00f9b280d36816c0155c3fb26c031653d9448372e),(4,0x414214114014,0x9886d1df3b6dda50d836c163f8282109f08429c0402f200200502750e63001733da2438c8cb6976a),(4,0x424224124024,0x1091ceda0e10d826d40c6aff8e136dd26c00949b0e400039af8280013b9f95b60012a6000128fe2),(4,0x444244144044,0x1336c0e8feed30828ee100149f626d80010b3dcb67fa3007edb04f36d803fdb0c1d81f3001a07f64e)]),(2131592,[(4,0x300200100000,0x3604014c3c8c0184698f91b60008c7dcdb634094f681935a406daa4be510a0029ee8df2),(4,0x310210110010,0x8db0bdff972046df2a228bf076c33b6273256c4b36ce49689f39b0009c3c9186dd506c05630d866),(4,0x320220120020,0xc3009b11f888c008bfedd36d803dd28fa2aaf0033457aad2f4f940d061833eff9036a1b001eddec9a841e766f40a),(4,0x330230130030,0xd83d77fd815e31e77906e1140c000871f8b4012f8fbe73041bfca681b2fb1c1f46cf88d926d8a),(4,0x301201101001,0xc1bff00518d1bbc0124b4071ca6e000081fc923768c049ed1f629aa0d0005abe491b01bd194104d8a1eb4ec4a),(4,0x311211111011,0x1b19209b9a360ae6c005bde401364116fd0ec57d2e00031efe620049cedf2cc006dc2f74e52eaaf3130453bc00337f7ba),(4,0x321221121021,0x1b6da09e3b0f918164fbe0003c5fed00ac93d04ca1ab800491f95b6c536c00b4fdb9c098c5742a),(4,0x331231131031,0x100d0bdf8800285f6f1086e56035cc00595a3a14260212c001feec1021b72db6c0cb831c0021fc864e),(4,0x302202102002,0x302e0b6a066d80543b08053704fe95c81342629323211889f00022ee866d0a5580be748a5ed82),(4,0x312212112012,0x1b6d9143f410300b877f2086cd11fbe00ad3f40293ba1800957ef84a000b65840a992ed1ba),(4,0x322222122022,0x240012b3deac0654dec1f36db6c940bfcf00360ba1348398651a503a14db6e500cade86),(4,0x332232132032,0x6003b6d6027b8d9b6b63130db4a825b3c06db709804cf3840a08017de791d3889e3f73571400e0033ce6cfe),(4,0x303203103003,0x60d3bdb3362ba6f800142e80c55ae0187ec58617cc1360003a7f330338e00254e6a9902d91af94c81b2),(4,0x313213113013,0x3c4b1e300075f6a0cdb00ca762520006c6f7291b76281b600240b7c021b04db6660b34d1f2),(4,0x323223123023,0x16c4e6eedb29117a43302d960037bdc2c9800058fe69828de68acc000c7bed4c0bdbbd0a9b6099c3b9852),(4,0x333233133033,0x8069808fb52600213f373303495bd743b1872f10155ddd06b685c488f4b30048ba08881b635a0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2102920,[(4,0x300200100000,0x40524cc249ab8022ef0002077e29430c02616b0288625b9b94008401f566c4086c00474f1424d7335a34f77f00356df406),(4,0x310210110010,0x458426050a50f82c7e8326d81e84b339498ee0146fb404a41b336c07863b3066),(4,0x320220120020,0x405be643d50dd26c59df0037af464060de009c35f0e6db666c0113a079310d1f5cba38d80b9fd82),(4,0x330230130030,0x6e4035639d043837c9b6d5c86fd2401c5580128e8e5000bf5ef536cc2182),(4,0x301201101001,0x58273000ed3de6b06dc264655d874288f600048df8a30c0005adee8db24d8014cdf26c048bf000140f43a),(4,0x311211111011,0x1b6683c2f98524008a0b631e6d984d1747ad801e9bdc250e9b6db2172f80b03e000231e76a100a5166c02),(4,0x321221121021,0x1b643f5d1826c00379efc30ed5e01e34b2c0c660072ef649efdd0d8b502129aa0fd1461424f3a),(4,0x331231131031,0x66e0c01013e86e208e430018afc3118006f53fc6004f674a6043272ac3888fd8a21c26daa),(4,0x302202102002,0x14367bb97003b74730471d1f4000c7bc530db1f9e65e400d231f800abb4e5406653c00266fb022efb70011df7c38430c9a170000c9398c303278c000963b0c6),(4,0x312212112012,0x34ccc05bf3d04cc04ae6003f0e86461b34ca0d8b43607810dc8e631af00920e66f21b005f382012),(4,0x322222122022,0x2501e7a432189b333e7000e279f3c8162bd886c10b60126e8d8001657b3661bff9b82600063979a),(4,0x332232132032,0x6380b8027a7c42fa64300106aff0941401451ff9809b6d1c6fbf001cab3e66ce9f894f83ed8b4c34028fc000f9ba0c60040fe1022),(4,0x303203103003,0x17c9cc4db62cc6f26c00384e84402876f000624fc18a0c14210efc1b6db14436c001297ea6c1a327ca036),(4,0x313213113013,0xdb601725f48300f31fb650009fff1a001b9bdd2300194ffb30227f002681ef140179a6c511a02c51e742),(4,0x323223123023,0x6db00ef64bc8c145f000021ff3536dbc36c528c74370237098013d5ea9b22b59f6a),(4,0x333233133033,0x6d2275bef19b509a0b886f0003e57a6941b6db879b1071ac8dcc1cd8005b3e6c40131f800f24f16865d8f59852)]),(2201224,[(4,0x300200100000,0xd82b964302002585ff4c4167660e5b601737db3101dd997ba658f600f87462ca001bc61ea61dd77402),(4,0x310210110010,0xc060a2c0064dfa16dbb4368e5033101337b002a31bcda60025d6fc9c8114adf4147735cd8b6db0096787c2),(4,0x320220120020,0x1a9153001d2b4e4b01b789c5669e70c0f4db6dbe4c00c83b059b6800576bfca506c0013afc0fd7d000141c7aa),(4,0x330230130030,0x182ad790462437e00122e829b0dcbec000e79e82fee80ef767b6f9f92807391ea0cca0e99418564fa1d84a9ba),(4,0x301201101001,0x260540e785500125f080d414c39b536063ffd06ce740eed99ea0c2f3d418007b2bfd3cd800534be061773005c4c00042dc82a),(4,0x311211111011,0x68348b69a5a236c004f82f6af9b70066d08f462362b2f46600518c86f53003e1b4c7a418079a30001d47421b61663e73a),(4,0x321221121021,0x21b6661fbd7507291ba141b7ad027c1800a6ad29141e3219be4c44037efdb06),(4,0x331231131031,0x40eebb9ea46c319cc7d108c180c368c0009835801308f147602901f4000190ef6440002ea0fb7c460246470000737caa02ac25ed9e),(4,0x302202102002,0x6c5590d88d838bc03a026c07d3a3e3208f1bc4e84db021a19bb024438a6cf5e404db6017e92792),(4,0x312212112012,0x20c32313ebc812906d9198035a932809301a353edda8c0c4cb41662063d14a384d5be5a22),(4,0x322222122022,0x102730193f5e3278e450c8325174a58ae855471742a6e9300154368c201e78c872cb036d56c4b11e00084b5006),(4,0x332232132032,0x8600added76db0394355f2e6c01b98fd8c095ce000ab5cacd8004e77f1b00c97c7fe9a6cb60503a80a),(4,0x303203103003,0xc70b64368db600329e40d0c002b8f3d8311d1c3c3a5c8002e13000089bf8db43e0737ba25d43686dc2),(4,0x313213113013,0xc36001a70f410c0a876a0a91007c79f30014181578d7bb4c716380226be8d40b3fa536c011061f136409dd0f460e),(4,0x323223123023,0x60dcd82d8007e7bdda012b1f486c16bbdb62986e040b7dc7800081cf46218013b34800a1aa),(4,0x333233133033,0x13000ae7ec6db091e14f464d88993cd10d80fb7b406200914cc1c9a0f00470fd00842822e8269980886dc2)]),(2172552,[(4,0x300200100000,0x1360117bf09b0002297a33297ff88d8041723d54db07c99ba09610b38000b24fea483217e4ebb4c301e5cf4a),(4,0x310210110010,0x194107b163a2f6d9f3705e1143c248374d80aa27e804036c9d11f360ce27000e3571ac15a6e000c41d832),(4,0x320220120020,0x136d16db669a6fcda44f14e7446001953bc4c11f2e901a506c155baf210980064ce9ce),(4,0x330230130030,0x9865cc11a6ac2b700413d4159941d221808c10e9536d82485a403b8bdba0800a1e4fa2),(4,0x301201101001,0x81b94f63e0647eac00e4efa5e6db18595e00db4be19b4b9d31d0e20147bdc26c68b1e799ac281be00318bf66),(4,0x311211111011,0x280004c1e02507ec000281fd710c0625c33a0982585c00168fa09941b68184736488c065142ff1c408760ae),(4,0x321221121021,0x46cc280d8062773544003742bc0d99ed39a0bcc8000bcf404935c00e79f62f360607380016ae1001b001387a2),(4,0x331231131031,0x198067a8782069b5f4e94eb001f08f4266000dcdfa9549f0007c3ec16d40b3605b793c202141ca),(4,0x302202102002,0xcd0643312225996c2326746ee43136d8332801d1b626d43250db020b7ec236848aa3b006),(4,0x312212112012,0x6059e00c019ac762d42f11c6104128347d00b40be278003b3fa1161b6c5140142fb80c2acdc000285f66e),(4,0x322222122022,0x6c39ebae4804ed800d4ffacd800941ff26db33690a36dbb21b01e1b0aafc012cda3d6),(4,0x332232132032,0x13644ff8ae50e98fb0013efc9a80d0b618a4600226fa2218003fde8945f36aa15a5d018bab7001ae6900a),(4,0x303203103003,0x4027770006bcd434a0daa236c560adad05c3000269bee89018b9b6f4907264ae75a),(4,0x313213113013,0x3621bd5a3914998043f90000aa27922000a39ee081a0671385d154088f67b624c51083a315b008dbc6b13f6f3d6),(4,0x323223123023,0x5b7f8314cd6a0d590048ffc002a9cf76e23185b53ef212e0000f0df09b098fe4304c018b750546b39a29b600533b7ba),(4,0x333233133033,0x47c98362cdb028b1742183e4a0db436dbb312166003dae8a48182c4d1a12)]),(2270856,[]),(2143880,[(4,0x300200100000,0x141451b04ccbdd26db1b649ad2d19a6c02843d926d8b13b9c8688501a),(4,0x310210110010,0x61ca7f000a5be25b029cf001345a1206000e6fdb476db443745c2403cacfb653600848dfa36daa),(4,0x320220120020,0x9be5b589b6c20034e0e766c347d20bc2d8c0c2f063d60f4c184e6000a37a09002ac5ed92),(4,0x330230130030,0x6cbbb2700121378cdc28bb1d401cdb000ac80f43640c021bec6bea0364fbb0036f1ca0001f3f8998589a32),(4,0x301201101001,0x6c206b5e6035b6003167e130594da4b0949d0c9180a0c0b93d8031cc7e59883306dbb6c84947d1a02),(4,0x311211111011,0x9b22225a36e54c0074fec6144d8011ff5aa1b236dbb4c8a6300278f388d5d4000553c7aa),(4,0x321221121021,0x207ed600dc9c0ec36dcb9b53c03e40800565a1a6c0750cbf36db349625f6350bf79a0963a000983dca),(4,0x331231131031,0x360ebbbfee5b076b3000e09d4f9b622360a86d9b436dc21b7ea0e48dca),(4,0x302202102002,0x36b023be8d350f360384f68a019e3da1401226c000f93445306079c809b6177dddf426408f7f8c60080fb4f16),(4,0x312212112012,0x12439879b8f000149f46b9b0466fb6ef60727d82a44812f2a0e8b4e4b5d00c8c179aee4096101b741a),(4,0x322222122022,0x36cd805c003f668c506c1ac9fb560fd720ecd801351ef54c1d35801c2bd829004e1f5a50da150381cd983a),(4,0x332232132032,0x81c9ad5376ec357144e7660802c7e0a6846d80153decdc40238761bb1c85ec3f6),(4,0x303203103003,0x20000179fb941b076e346e881a4f30005dba394110877a5e6db6c56d1504e866cc1558ec4886d8a),(4,0x313213113013,0x106fb187511a4086587cb800257fa9230008fff9201cf960024a2ec4d0e0e91b16d8485bb0e91400205fa84080072d7d2),(4,0x323223123023,0x90359ce870a8362802af120ea4db0153a711860b872ba190000449e6a2d3200007d9f162103f5f990ccc844750f9c2),(4,0x333233133033,0x3185ac5cbf802cccd35c7def433264880088ede66d8002aefc4d801549d0797936d1a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2115208,[]),(2213512,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g13ok : ∀ e ∈ c10g13, c10valid e = true := c10good c10g13
set_option maxRecDepth 50000 in
def c10rows : List ExplicitEntry := (((c10g0 ++ (c10g1 ++ c10g2)) ++ ((c10g3 ++ c10g4) ++ (c10g5 ++ c10g6))) ++ ((c10g7 ++ (c10g8 ++ c10g9)) ++ ((c10g10 ++ c10g11) ++ (c10g12 ++ c10g13))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 19)
    (selected : c10mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1)
    (hrange : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1000210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=9) (cut:=7) (depth:=3)
    (prefMode:=c10pref) (by decide) c10rows (by decide +kernel) (goodAppend (goodAppend (goodAppend c10g0ok (goodAppend c10g1ok c10g2ok)) (goodAppend (goodAppend c10g3ok c10g4ok) (goodAppend c10g5ok c10g6ok))) (goodAppend (goodAppend c10g7ok (goodAppend c10g8ok c10g9ok)) (goodAppend (goodAppend c10g10ok c10g11ok) (goodAppend c10g12ok c10g13ok)))) hp hl selected
  intro pre hm t ht htSig
  apply decide_eq_true
  have size := keys_length hm
  have long : 7 ≤ t.length := by
    have hs := congrArg List.length htSig
    simp only [signature,List.length_map,mirror,List.length_append,List.length_reverse,List.length_dropLast,hl] at hs
    omega
  rw [← half_prefix htSig ht size long]
  exact ⟨hmod,hrange⟩

set_option maxRecDepth 50000 in
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p ht hb hlo hhi w t hmod hrange
  have bound : (Nat.digits 10 p).length ≤ 20 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr (by simpa using hb)
  rcases Nat.even_or_odd (Nat.digits 10 p).length with ev | od
  · have dvd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq ht.2.1) ev
    obtain h | e := ht.1.eq_one_or_self_of_dvd 11 dvd
    · omega
    · have hp : p = 11 := e.symm
      subst p
      norm_num [show (Nat.digits 10 11).toFinset.card = 1 by decide] at hlo
  · obtain ⟨k,hk⟩ := od
    have klt : k < 10 := by omega
    interval_cases k
    · have len : (Nat.digits 10 p).length = 1 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 1)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 1000210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 1000210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 1000210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 1000210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 1000210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 1000210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1000210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1000210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1000210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 1000210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H2_R1.H1 := CryptPrime.PacketNew.excluded
