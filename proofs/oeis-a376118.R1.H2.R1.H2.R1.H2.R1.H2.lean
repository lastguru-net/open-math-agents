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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1000210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2203210))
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
    (hrange : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 2203210) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1000210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2203210))
def c2valid := explicitValid trial [] c2mode 2 0
theorem c2good (xs : List ExplicitEntry) (h : xs.all c2valid = true := by
  simp only [List.all_cons,List.all_nil,c2valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c2valid e = true := List.all_eq_true.mp h
abbrev c2empty : List ExplicitEntry := []
theorem c2emptyok : ∀ e ∈ c2empty, c2valid e = true := by simp
set_option maxRecDepth 50000 in
def c2rows : List ExplicitEntry := c2empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c2cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 3)
    (selected : c2mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1)
    (hrange : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 2203210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=1) (cut:=2) (depth:=0)
    (prefMode:=c2pref) (by decide) c2rows (by decide +kernel) c2emptyok hp hl selected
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1000210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2203210))
def c3valid := explicitValid trial [] c3mode 3 0
theorem c3good (xs : List ExplicitEntry) (h : xs.all c3valid = true := by
  simp only [List.all_cons,List.all_nil,c3valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c3valid e = true := List.all_eq_true.mp h
abbrev c3empty : List ExplicitEntry := []
theorem c3emptyok : ∀ e ∈ c3empty, c3valid e = true := by simp
set_option maxRecDepth 50000 in
def c3rows : List ExplicitEntry := c3empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c3cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 5)
    (selected : c3mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1)
    (hrange : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 2203210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=2) (cut:=3) (depth:=0)
    (prefMode:=c3pref) (by decide) c3rows (by decide +kernel) c3emptyok hp hl selected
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1000210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2203210))
def c4valid := explicitValid trial [] c4mode 4 0
theorem c4good (xs : List ExplicitEntry) (h : xs.all c4valid = true := by
  simp only [List.all_cons,List.all_nil,c4valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c4valid e = true := List.all_eq_true.mp h
abbrev c4empty : List ExplicitEntry := []
theorem c4emptyok : ∀ e ∈ c4empty, c4valid e = true := by simp
set_option maxRecDepth 50000 in
def c4rows : List ExplicitEntry := c4empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c4cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 7)
    (selected : c4mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1)
    (hrange : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 2203210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=3) (cut:=4) (depth:=0)
    (prefMode:=c4pref) (by decide) c4rows (by decide +kernel) c4emptyok hp hl selected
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1000210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2203210))
def c5valid := explicitValid trial [] c5mode 5 0
theorem c5good (xs : List ExplicitEntry) (h : xs.all c5valid = true := by
  simp only [List.all_cons,List.all_nil,c5valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c5valid e = true := List.all_eq_true.mp h
abbrev c5empty : List ExplicitEntry := []
theorem c5emptyok : ∀ e ∈ c5empty, c5valid e = true := by simp
set_option maxRecDepth 50000 in
def c5rows : List ExplicitEntry := c5empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c5cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 9)
    (selected : c5mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1)
    (hrange : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 2203210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=4) (cut:=5) (depth:=0)
    (prefMode:=c5pref) (by decide) c5rows (by decide +kernel) c5emptyok hp hl selected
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1000210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2203210))
def c6valid := explicitValid trial [] c6mode 6 0
theorem c6good (xs : List ExplicitEntry) (h : xs.all c6valid = true := by
  simp only [List.all_cons,List.all_nil,c6valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c6valid e = true := List.all_eq_true.mp h
abbrev c6empty : List ExplicitEntry := []
theorem c6emptyok : ∀ e ∈ c6empty, c6valid e = true := by simp
set_option maxRecDepth 50000 in
def c6rows : List ExplicitEntry := c6empty
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c6cover (p : ℕ) (hp : IsTerm p) (hl : (Nat.digits 10 p).length = 11)
    (selected : c6mode (Nat.digits 10 p).toFinset.card = true)
    (hmod : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1)
    (hrange : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 2203210) : p ∈ ([] : List Nat) := by
  apply explicitCoverage (j:=5) (cut:=6) (depth:=0)
    (prefMode:=c6pref) (by decide) c6rows (by decide +kernel) c6emptyok hp hl selected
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1000210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2203210))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2621568,[]),(2638976,[(1,0x0,0x6dc1b6dfa)]),(2623104,[(1,0x0,0x44609ab7d2)]),(2635392,[(1,0x0,0x306b4f6e6c050cfda)]),(2523144,[(1,0x0,0x23076da2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2396168,[]),(2408456,[(1,0x0,0x357d9f08bfb9802)]),(2506760,[(1,0x0,0x31b3465b1b93b456)]),(2392584,[]),(2363912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(2376200,[(1,0x0,0x21111a)]),(2524680,[(1,0x0,0x1b68a032d1c0e)]),(2397704,[(1,0x0,0x86e112f7b36)]),(2536968,[(1,0x0,0x1b64cd8a)]),(2409992,[(1,0x0,0x26ac1d171a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(2508296,[(1,0x0,0x61a31e353a6)]),(2392136,[]),(2363464,[]),(2375752,[(1,0x0,0xc109e96602b3ff2)]),(2359880,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2527816,[(1,0x0,0x1a400d8a)]),(2540104,[(1,0x0,0x1300b11a52)]),(2393672,[(1,0x0,0x118dc826ada32)]),(2365000,[(1,0x0,0x183f6f40cc0224f06)]),(2463304,[(1,0x0,0x11da80b71684e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2405960,[(1,0x0,0x9caa1b2)]),(2377288,[(1,0x0,0x50024a)]),(2475592,[(1,0x0,0xc36046f1e)]),(2359432,[(1,0x0,0x1823376ff0a)]),(2687112,[(1,0x0,0x1bc41002)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(2658440,[(1,0x0,0xd80320e76)]),(2429064,[(1,0x0,0x8227d1d0dbf21ca)]),(2527368,[(1,0x0,0x6d99a00e27a62)]),(2629768,[(1,0x0,0xc83c9e79c3210dcfd866)]),(2400392,[(1,0x0,0xa4dbe6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(2670728,[(1,0x0,0x8ecd82)]),(2441352,[(1,0x0,0x11385aba812)]),(2539656,[]),(2654856,[(1,0x0,0x3002802)]),(2425480,[(1,0x0,0x1b330dba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2523784,[(1,0x0,0x62b7204edd2)]),(2626184,[(1,0x0,0x3026d8a)]),(2396808,[(1,0x0,0x4c8c2d3fd8a)]),(2368136,[(1,0x0,0x608f5ec48db26)]),(2638472,[(1,0x0,0x581a9811279a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(2409096,[(1,0x0,0x11429ef6a)]),(2507400,[(1,0x0,0x605826a06da56)]),(2622600,[(1,0x0,0x1018683a12)]),(2393224,[(1,0x0,0x6ac992)]),(2364552,[(1,0x0,0x316887404dc2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2663560,[(1,0x0,0x28d36ae)]),(2434184,[(1,0x0,0x6c0da2)]),(2532488,[(1,0x0,0x1b35bb6)]),(2376840,[(1,0x0,0x36dd17bb416)]),(2360968,[(1,0x0,0x6de1c13a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2459272,[(1,0x0,0x28910436)]),(2659976,[(1,0x0,0x142c2376)]),(2430600,[(1,0x0,0xa207003eb7ea)]),(2528904,[]),(2631304,[(1,0x0,0x5078081b06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2401928,[(1,0x0,0x6c4dc2)]),(2373256,[(1,0x0,0x1409b06)]),(2471560,[(1,0x0,0x1b662872)]),(2672264,[]),(2442888,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2541192,[])]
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
    (hrange : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2203210) : p ∈ ([] : List Nat) := by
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1000210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2203210))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2621568,[(1,0x7,0xd87d24f31801657a2)]),(2638976,[(4,0x7420,0xc40ef3051fed00d863e50500084fd1b1c8e27c950d0c426824df2)]),(2623104,[(4,0x7320,0x436cb669e71ca94003b0f6eb044736010a2793483d4d9202627b36)]),(2635392,[(4,0x7320,0x1118fdc4b6c94d8980c97d7e1326acb5a364d8062fe4b6c338bf0a)]),(2523144,[(4,0x7510,0x4424c96dd0581f6c9330ecd8023e7926de086db2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2396168,[(1,0x7,0x106a70d8b283010adf26)]),(2408456,[(4,0x7410,0x2b66430614b6f3a3271b608803887e2da2)]),(2506760,[(4,0x7410,0x30ce3a803998070e25d8836cd1dab399826af00338f9b98e14fc26daa)]),(2392584,[(1,0x7,0x1201b9b5203d8d7b2)]),(2363912,[(1,0x7,0x6c27873d4c504a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(2376200,[(4,0x7410,0x286da0fdb21b20555f003027cda64cd912607a050118f7e2)]),(2524680,[(4,0x5310,0x3605cbb1ee81360d363c51dc423a300977d298154719b6e9b04b74f89184d1de)]),(2397704,[(4,0x7310,0x231c800d667fb6dda6c174b5e4236c8887460d933cb434c0f17de2418a8967472)]),(2536968,[(4,0x5310,0x190c85f6ab42f13f73036d920185f6180d9bf4460a314db2)]),(2409992,[(4,0x4310,0x36ed6cd300207fe83a5ec62383060304d8453bb56db76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(2508296,[(4,0x4310,0x101b55b00a1be72c53044e1f152866a8266820a0bf4d8069effa)]),(2392136,[(1,0x7,0x6db43093ce8e6)]),(2363464,[(1,0x7,0x85dcc404ebe5012)]),(2375752,[(4,0x7410,0x100bcfdb08e1810da91b789c00b29ec93001307e2)]),(2359880,[(1,0x7,0xc1003b00605a7c812)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2527816,[(4,0x7510,0x8c288f12dbec1b41261be40a41779322108c96d1461ca)]),(2540104,[(4,0x5410,0x21a218b941b60d3266dd1b7e96006084fd0a6)]),(2393672,[(4,0x7310,0x2c1f185789a32200207f330d969898050bf7a6db74a1bf6)]),(2365000,[(4,0x7310,0x50ba838a0052c6a0491803ba7ec26261e9f70936d92150d6a0410e5e)]),(2463304,[(4,0x7310,0x13379f1b60c580de85c9b6f099b9bc5436f07a0700428e56)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2405960,[(4,0x7310,0x190c10304a0585161030c1804977f99b6d8a4022ed05541bbe478143364c5e26)]),(2377288,[(4,0x4310,0x6c82612bf444d865e7414c0f47a2a46dda6c128d64812)]),(2475592,[(4,0x4310,0xdb15b03886a10c9d9b5443649fa3027df63f3481a6dc2)]),(2359432,[(4,0x7210,0xa070400d01f89b7498011ff8a40198fe8234d86c19b606db16)]),(2687112,[(4,0x7210,0x21bd6c062de8b48d80e15c874c36c0dfa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(2658440,[(4,0x7210,0xdba2616a1acc5a5f21b3759fa98400a17da996045600bc3ec4de2)]),(2429064,[(4,0x7210,0x14f750c5b6a90270048f7eea34402481f626c01117bb141898f9a9a22)]),(2527368,[(4,0x5210,0x83977e0622b7d09b2286af18512045b68308e)]),(2629768,[(4,0x7210,0x6c80b07a6fd39340dc8002aef361b78909ac01a9f426)]),(2400392,[(4,0x7210,0x19032bd08a837090378be11d5e9ccdb6cb6e88666d82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(2670728,[(4,0x4210,0x7bf74791be4d8aa00124fba60acfa7900b03b14d218690e6)]),(2441352,[(4,0x4210,0x1b005abf2d163a387366213248fd01b418a208755d802)]),(2539656,[]),(2654856,[(4,0x7210,0x32218353bee591b43502c227f6db20cade76a06c6ba56212d5a4a)]),(2425480,[(4,0x7210,0xdd1b6d5860db6e144fe60960dcdb6c936d80a625f06db66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2523784,[(4,0x5210,0xc28bbed03060a6625658dd87a83e087906ada844db2040dc2)]),(2626184,[(4,0x7210,0x21356d8236a918649a14db429bfa324c3233541bc6)]),(2396808,[(4,0x7210,0xdbe20062fe48802faefb51b842c6e029fe8cb604eaff4b6e06da300332d816)]),(2368136,[(4,0x7210,0x10637dc4823c3e766c01ffbd8470c21068ab6c94b0f115b219a)]),(2638472,[(4,0x4210,0x136e19bb5a01923f5000801e1b42661547b25e32a27502475dbca0236029abdea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(2409096,[(4,0x4210,0x16064d1e9b310404db248d5f18686d9a)]),(2507400,[(4,0x4210,0x46c6d8a14be8d934c0807fc10515d0d504c93a83a604fda0adfa)]),(2622600,[(4,0x7210,0xdb836d8b9b426086db00c1f2)]),(2393224,[(4,0x7210,0x8410a07a9b6001a0fd321ca1400e282fb08f9237048306)]),(2364552,[(4,0x7210,0x183a2d3123146190b04e42518336e198bf0e4200497fca)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2663560,[(4,0x7210,0x8e10b52b2805936e5060478bcd32813618dbbb0244acd38a02192)]),(2434184,[(4,0x7210,0x6db2308d1bdd22c09983a1836e85036c880f62d09a8220028c694072a)]),(2532488,[(4,0x5210,0x26e0db336dc91268c1c9c140187fb64c0222fd7436dc2)]),(2376840,[(4,0x4210,0x300599ea115b61d22c0c8d90136eb0871d049979a73a081b06)]),(2360968,[(4,0x3210,0x6dbc54086c2dfe05b6894133d9a6937498ad82)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2459272,[(4,0x3210,0xc28f7b71ba2e8e4dbc2b4d809e6f898e1db615f3cf61c7451b0314f9016)]),(2659976,[(4,0x3210,0xc302369d9870df3066cefc5d691c321ab42805304141097432)]),(2430600,[(4,0x3210,0x1b649ac01142d2854c124b60d6d8407e849b6d933a3a02)]),(2528904,[]),(2631304,[(4,0x3210,0x36c160351e87a0317f74228fa5302767b950d9281bc7ba2876)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2401928,[(4,0x3210,0x28370251fb136e4036b3c94c5010b417c511a2a10de13fec62)]),(2373256,[(4,0x3210,0x26a332f4052023cf5804db689b686dc26db06602edc2046)]),(2471560,[(4,0x3210,0x8f5387bf46211d7c83111c21e8fa08a000a70fd3e40e8bde940124f41a)]),(2672264,[]),(2442888,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2541192,[])]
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
    (hrange : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2203210) : p ∈ ([] : List Nat) := by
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1000210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2203210))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2621568,[(4,0x27078280,0x23081704f726c0070cbcd4de1b3010823172a5898d0cc0c96780250ffe2983955e60eb6145286f56),(2,0x8777,0x86de9b6c136000400fc2c10a7476)]),(2638976,[(4,0x80402000,0x6275c0088ae06d97cda4f4c646a18187cc7da24d99b000509e4e21ba36008a7f92),(4,0x82422202,0x6d80813db8a84e01931d0e9cd1850af3771023c2b90079816ffb710c0011b7d5236d08da6192f0a),(4,0x84442404,0x1805d07b6c4600f5df60e0db340000df7d0d8a490fb53400149fbc0800186779221498129fdaa),(4,0x77472707,0x26c03b5712402b01fb04481c2be00013379843600524be8820020a07f861820b9fc8cc74e7a3d30155b4fea)]),(2623104,[(4,0x80302000,0x3061fe00084fc0db6a980373677dcdeb90169f8004acf9bf6126ce7e9b62a7fdc0e00316fba),(4,0x82322202,0xfd68d93601d755eac436dc4000a07dd236dda41cfb6491816f9a131a65700228f436),(4,0x83332303,0xdb510017057dd918036f7d281931fb27f236ed6c191bb30a532436c020a762),(4,0x77372707,0x1b002e97e247cc07eba032c260021a7b4454a78119d53e9506c92860051a8ff1002007db2)]),(2635392,[(4,0x80302000,0x81b8114bc027e3eeb37127db66698a08189cc39de8ec477f0043c73b44331c0d9b800407ff2),(4,0x82322202,0x26004437ec9b35432418d9e00a35e544009a1e0301f52fc94c1728f000294d8d11b46),(4,0x83332303,0x36002557b9193b0120745a2805c1bd933065070f001509e34400d0bdcade26c0ceb37e0a800ac1eda2),(4,0x77372707,0x8001837e4c430662df60936c4d80d24702306dba30094dd69b6005b87b1309ece74e)]),(2523144,[(4,0x80501000,0xdb4edbee94982dba01e9bbc0b0d597b088442fb93187320169fec4c6a9f12),(4,0x81511101,0xf298043fd122092cfc004607127a6825a2820ce6c520133f8002a53e14ed90feb019b6aa5ca9a52),(4,0x85551505,0x3605c518c10603167b19b6a2000a19f8a2837c84e57c001a1722406e76a0da23ed78205a),(4,0x77571707,0x988e5afb04843f190ed1382e00557a226013f74b980c8a7088c02495fd8ff50de1b62baafee6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2396168,[(4,0x17078180,0x8a00436c00815fa959c720cb00267f62c18e70085dc46d126d808db2),(2,0x8777,0x506d80b57f6c7831397300645066015de14052)]),(2408456,[(4,0x80401000,0x6db665002703fc53635a6874e5b6df230042dce562d26e44c04f7f0222a),(4,0x81411101,0x50d8db62db81b9e6795301672f6feb36fc4669900d21fb423782818fa4a),(4,0x84441404,0x3607daf2408646cf2600aaf3d536deb9b6805915fc8636060c5dbe5f23626daa),(4,0x77471707,0x1b0286a5980adb25201773f60b6149fe001459f09a68b05cf9edb26db600167fe4c3f474396)]),(2506760,[(4,0x80401000,0x10255816f7800572d05260031fe7b38012b5f884300019e7d9b00b520f74c46650dda),(4,0x81411101,0x45b7481119fb404f0246f1107384fb009b7489ebb0e1a6db336dea),(4,0x84441404,0x196aa600893e6109aa6c0fef3136f136da36c0b04da0d4db6000b03c4809ae1792),(4,0x77471707,0x4a3c8360611a8e0446d4d97c5ed834db2360ad70f7c9311befc0389f42a)]),(2392584,[(4,0x17078180,0x88069a0739b4875f98b30df84b47b04a0caa89e9046db609b6c88d9a),(2,0x8777,0x36c068e07dca0126cc0016ff0a4d8df853d35db4e4286)]),(2363912,[(4,0x17078180,0x503646c005103ed36d8da34c336bce28001a147d59825f1d40c6dc79d2),(2,0x8777,0x1368304ec00de385230196bbeea0bdf6006dbec6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(2376200,[(4,0x80401000,0xe80ffc333025aa5011a780081fd0db7088d89b00270f64a6013caf74dda),(4,0x81411101,0x4f7e8c010337c06073801aab50e6d3636c1cc06f178008c6c8b76db6e5c4bbc0413d8636dc2),(4,0x84441404,0x206c98d180001de7e1327b006123999b02c0f621603609053800224fe5406a1e0011aba52),(4,0x77471707,0x182a23dbac1690dfc19b006e4ffd2481eb4c381321a1860213f6c913fed5b04bbb980a)]),(2524680,[(4,0x50301000,0x6d6b36001307ba6dd1b688e8b912001aeafd1202c5dfc046dba),(4,0x51311101,0x1c8033b59a7b36cd4a8d815703ea98353dec3608c29cba5d32cd6df3a6d8252cb980a),(4,0x53331303,0x6d99b6c19b03004ebd049372b63040bd814db6d908dd2),(4,0x55351505,0x6c0b43f4830466b000d85c48e27a8345b68886db92014afdb729b6dd4019afeb6)]),(2397704,[(4,0x80301000,0x20351780140dea4709a3143e9f606229753d01b2f941c850bce1a36dd24d48377d660e9e),(4,0x81311101,0x6e4d607247b398eb3cc211c043543df0a1036820b615302573c6b01d0f000959a4a6c00573f7140dc2),(4,0x83331303,0xf8474120ce46fdc06a1cecbb7ce89b07240e44006816c1a),(4,0x77371707,0x2803f7dca0434aa41a8033733c86f41a107a274a50dca8dccc2b635ec0cb794d22)]),(2536968,[(4,0x50301000,0x802c81f644db043aa761c1b6c19253eb4db9483003d1fb749b6ac9e330078af7a),(4,0x51311101,0x426db95b001623d0369e147f7e006fdc6686f623a53069c390dbe6),(4,0x53331303,0xc0377f60121b012253e6e9805dced3018ebc2a0087f618c208e8c9c400130bda1b4ee),(4,0x55351505,0x42ec01f8ea2003f77fd1757a751079b6480026cfc12441ec00234ff4191e602d326)]),(2409992,[(4,0x40301000,0x183e9f43d36007e3c53c8379350b480067980062bdca8601675f021b24ccae430165b9b2),(4,0x41311101,0x50006a3bf188068e1a2a66016c00a97e090c2f999862130018d1d2a6022af7e56d3b046),(4,0x43331303,0x6500040dba7b17ac39068a36dd27e8020579dd36dd00fbff402),(4,0x44341404,0x1f3f80509ec983079800ba0e344360e4a4ec433227b6dda6d898233feb421b9b3ded7081a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(2508296,[(4,0x40301000,0x1b0346bb88c1187899b64e1d89e003947e59beab00428f69033b8e8c5319f6b46e6d80029d782),(4,0x41311101,0x6080fdfa10300487ff2407c9a58680d41ea1421ce6c00509fc843741761ed6),(4,0x43331303,0x21bf34141b83c8936dc9b6db213c721b7303d8f306a8804734d08c03c17cae),(4,0x44341404,0x6c0a1b7fd3031ef6d536c0b22e4306779981240284f686c51c4ce684327cc9e)]),(2392136,[(4,0x17078180,0x73cb982c28db800dbd8416cdb02002a8f341faf014ba7b02761293a0910968dba235a7fde1032),(2,0x8777,0x3232502258eb003109e8eb03b866c62)]),(2363464,[(4,0x17078180,0x8090ee8f50cbc0230f42a1836e8595601079c80a603695f224192621a991da),(2,0x8777,0xc101fdb1b37992f4470a9fec5a03833c0051cff6)]),(2375752,[(4,0x80401000,0x85064d9230cc9a1ca06e9b6c6650fb141000ad2f8a6307c50d92),(4,0x81411101,0x480c01c73f4b2e72f6008a0000dc7e250db66f1073c014f79b7221d1be6d001db7000c23457d0037dfa02),(4,0x84441404,0xd002633de1b649b4c6c05818601a823af4e30346d8024199414cdb706dca),(4,0x77471707,0xc1c13d80c14111cd7619136db550334bd8c65004db70b60476d7b2)]),(2359880,[(4,0x17078180,0x2002dc3c8d8010e0f7c981553fc85ac081df424d116e5e0069ec2027304c7f0055777c88dba),(2,0x8777,0x6ada094287437453b9e001c7f81197684e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2527816,[(4,0x80501000,0xdb20a2b0815237e2314c0b57608ce069b00f4fc80acb903a3a),(4,0x81511101,0x9a8f305cfa2a146e8023260b6fed5ed4129b23021899fe6),(4,0x85551505,0x4580c8deb61bab00549d21b0251e85460415291e4018449f436ec433e1270030fbb161d21a3f6),(4,0x77571707,0x2a174f228166dfa14029822f7b21850a981f62d20036db16)]),(2540104,[(4,0x50401000,0x8d44b280a169aee1051b7a85011b6d8a0ba3008c7a15a800493a22),(4,0x51411101,0xa31c83f61ddf08099868b6a14dac21230178748212588500020356),(4,0x54441404,0x27092049b68b0623ea168863f66bd06c4270c18b6d43a),(4,0x55451505,0x4ace666c806a694a61044e40cb03c4db6446f188042c69690d82)]),(2393672,[(4,0x80301000,0x98048b8605a600f1b43141803d9bbe18463e01beae42d64248c31afd1904d5cd9a),(4,0x81311101,0x4c62381d01975bd18393608c1ba081b001b37f9b0bb0d7464db038337d92603671cf26),(4,0x83331303,0x6dbc36dba4940b36dbd1cc20434d61083db06d0789b04afec3281a),(4,0x77371707,0x81cbb462a0870c359bd83247e9c86e8a06ca006f3d874db336da2)]),(2365000,[(4,0x80301000,0xff9c01026d00b0e17f43340c71e0021a6c79bf4c6cb0f939d0632e7b00b94301660af13003d9f42),(4,0x81311101,0x4836ed36f958345ab8d0d46468f2f2044c8feffb97d364d805243fcad831fbdd0ce),(4,0x83331303,0x1a374c7eb16c53980285f20868e6db5204043c4c201b66f6c6c0034afd2),(4,0x77371707,0x9884366985c9a80204157494db7c61725fb0141004625b10cc0d4b6c6a)]),(2463304,[(4,0x80301000,0x19420db01c2fe8e48db21000a46f94d85f813487802aed093098fa83736df2),(4,0x81311101,0x46dd6dba48c9a365d1096049b057e5e9e6db36d0284ba00c3b5a02),(4,0x83331303,0x6e4c013af8220144e6f89832b8e46621f13d9ca062980419ff04436de2),(4,0x77371707,0x3036cd438db6c90221e702d9d112378f884f9d336ed30702aca3a42)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2405960,[(4,0x80301000,0x436c170df5f6a06cc0075ef91b0381cec44e1cecd87478e80cdaa300ba3d9a),(4,0x81311101,0x6dcadb766c81a7b798c214fd0988ef7a1903dc9d81ac9b35800d4750f36dfa),(4,0x83331303,0x2f86c34236c9330c0d8008e9e6ca009a3cd08db44d80d5c7e648179d2),(4,0x77371707,0xa0db05bc54360249d40030bd11149f36206e0fa0d4db436d8a)]),(2377288,[(4,0x40301000,0x944a8601b7e9e9268209557d115818541366e904a60b6fedc991ca),(4,0x41311101,0x6d96d82605c3f4a2681d20521d2b4d2f81d1c9a860d8050ba0a),(4,0x43331303,0x2c182171d4356054a9684cc203f0061fbf8db35600542d24c2803a82b280387de9eb6012f8faa),(4,0x44341404,0x130bb076d6015cda3345029d2ec889b0b6dd00d8125fc8530737ed818c188e6016)]),(2475592,[(4,0x40301000,0x4d80047fec32dcc20b4d937476826db74d86e75e884da26d93602fa116dc2),(4,0x41311101,0x341c800493e8a68f354402beba8424282330659f72500058cfdad00345f505680a016),(4,0x43331303,0x40db31d1f9b345037679b7f96948437050004ebd089b036826906df2),(4,0x44341404,0x1957680e980c61e41c9b00c347f973cf00251ec31406cd7400ef301b6650022003257a1c198c6)]),(2359432,[(4,0x80201000,0x671e2e8c6c2fc3a82a6080cd96fe66100242784e6c9db6ed90213be0c00208f4036c0378bf76),(4,0x81211101,0x4d52180332f629870b68e4db64d301388ff4248f2192db6d4d80040afaa),(4,0x82221202,0x82c16c00a85a3b4d1280039ae000203fa76db74d292f743a038b07f46a99f91eff47a86012a1fb2),(4,0x77271707,0xa39a839b6f14db62555d1b285d4ae000b1fa08db60204cbf48200051bf86dba)]),(2687112,[(4,0x80201000,0x402915fb260445ef5c410f6108326f99b4f9e6d8010a7d48d82236f8c0683bc87a),(4,0x81211101,0xddff000573f9164fb16c96f1bc425c2621b380146f20c589039b258027ff7491807632be4db56),(4,0x82221202,0x3001e7eb0226ed241c1040cb18f37a6815b72d05b0d4cce60ef98041bd850dd2),(4,0x77271707,0x1ea798d77b380099f50e7e30a00d9a630d970a401336c3a601653db198049a2a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(2658440,[(4,0x80201000,0x1e8f904580b3679590324e85101ceab5004cb1bad1b9360278799c801088fd92065a6a),(4,0x81211101,0x302e103000ed3f05940d85062484bd18619cc74226db6c9ec0004c4f24c362ec07acc001d873a),(4,0x82221202,0x1192d3d69800169fa99c11f6091401c80e419886dc330387cc20e2075a7a12),(4,0x77271707,0xc0006c5f43600296fdfa115bc00f05f15004ae750d6c8c8750706da26db7c6d9a)]),(2429064,[(4,0x80201000,0xdb1462e70030bec4dbf301e49d8731831453fbda9a64880fca7a0180c9770a),(4,0x81211101,0x190446004c7a222ba57a931077d14c869b6e6830006c0f84989b013d5a22),(4,0x82221202,0x6199b0013f7f336021fda04100149fa2609834164c5e3c179801a05ec56c8fb6f1a),(4,0x77271707,0xc56c2e103901dce88c4ad6c41a95025671aa810bbee100a60fd1d0640a8ba12)]),(2527368,[(4,0x50201000,0x10daac140136012c7bf10d827575981b9b6dd6005a7f08695cc10a0417c56b426),(4,0x51211101,0x40849c00eab41207017424d4363013f600207e8f4280d4061013103dba800c5fe0681863e3406),(4,0x52221202,0x6252023da88050fd425360c474bd96db76a1b010969ab6c51e81e606c00ce87aa),(4,0x55251505,0x100893f6d16db7ecdb600113fb1b1805fd8a5033fd088d9a21b2526b21ba)]),(2629768,[(4,0x80201000,0x26df2c005d8b7db849da0002567994190c22b7bb9d36cc81229ce88600b94fc04040e20fb6),(4,0x81211101,0x42304a1b3a829a86730dbd4e8039c8f954d8242ac0013f712c0248fdfb681421d0410ca0d846),(4,0x82221202,0x6065934d1103936c10e5bf90c36e987f4f49316a180cfc7b81039c822),(4,0x77271707,0x136004b7be48085cdfb7d02054f21eb6dba7a02f0f42c362906e42330c3bfc81a)]),(2400392,[(4,0x80201000,0x36d6f734e610137ee92037f4ba94040efd884030f27783d362106f0005087aa),(4,0x81211101,0x360527ed9d00213f3660560f20043dd643641037491aa81ec00131f9d8c314901b7d3ad18a),(4,0x82221202,0x1001ed760cb602a2fec56d80a4168a317e01567b0e880150b00067fb04ca0140c98122f1a4108b38013a7b9006),(4,0x77271707,0x37a6d35f8e9e9b6d800284f776c346d46869b6eb6a91146108d25a190d3ce806)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(2670728,[(4,0x40201000,0x9ba04f87d81b30c4ecab00777d152830022c7fc76d802f05e8cc1aa2adf2338f008e9b1ee),(4,0x41211101,0x7f9f802c2bd1906f1614f7dc886e5900eb4d1d0566b800425cecc381a07ae),(4,0x42221202,0x40c27cc8682a7e8dd36dd26467c00ce5a4ac9a7fa30b3fd800599ee8d9a5c24dc2),(4,0x44241404,0xc1b45802ccea4081e98d5cf404db64c4308f71b4f502c0af6a133721b2)]),(2441352,[(4,0x40201000,0x103b39e408200747d43d300acdea36000b67e99b05cb4bca8c7b404db60cc0487e82e),(4,0x41211101,0x1b6015a7f823e79b1d8d7ba0d8078bdf3536f83d9da00074dfd4a1ba0800145f82),(4,0x42221202,0x4c29f7d60b1002e4f6c89f7cd4db6fd305e82e8a703228dd8525062281a76),(4,0x44241404,0x46089b2e74dfa21b009cdfba281214dfa182402633ec53cdb1340af81a80a126c3a)]),(2539656,[]),(2654856,[(4,0x80201000,0x10db68db653e78ec022181e839beaedb009123fb66d81b0245cfe123600093bdc9bf6),(4,0x81211101,0x9a980fb743186dda225bf5b84c036af5b4d81819193b4113405002),(4,0x82221202,0x8d492bd36f1109247fcc94301f0f0a10c013c2ff13015e3da2),(4,0x77271707,0x6db53141ad401b6f4136cd2db7e9edb205364f6107ba0081c7f8cb274003fefba6d82)]),(2425480,[(4,0x80201000,0x131221ef21846d9261be4d82200097bc120033a4fe3a8318045c0968c9b6d994003397c2),(4,0x81211101,0x40097ebf24c0191e614a00ee7d4001beac02bebd8a801a8bd35b6c02e672088806173b0436d8a),(4,0x82221202,0x12000c91a841816b6480c9b6d933bc3852005efbc0a1bf736d8d52),(4,0x77271707,0x1b213798406e803828bc99b033b9a0a539801a8fe3020600241fba81a36e5710c05cbc49a006)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2523784,[(4,0x50201000,0x1a7e6db453607d87dc04356210000fef988dba6db72b0c23d9a),(4,0x51211101,0x183805f314301c3b5fae1fd39822abc5a36a912f600c07a3d4a0db0660dabe00340f8ac173ec0a),(4,0x52221202,0x4d4db64f1e760653a312835031390449b3635dfc20a65b25cc136dd2),(4,0x55251505,0x204811ea632f9a8726d99667436d13038fc0063da809809a7d05f1b8fdc88dd2)]),(2626184,[(4,0x80201000,0x18122fb42303356f2b36005f85f336c02e67deb943e4db6536c0004c1e2d8d9704593406),(4,0x81211101,0x6e4db5a9b6d92436d1a6c00defd91b626ce07a87a3037153ec943c226a0e8c6),(4,0x82221202,0x14180c5769059b62ca0077af61136c928323a0da1ad821eaf28112063bb6f928010afa3a),(4,0x77271707,0x110f42336e537847e17435b7a88d8d9435026981547402d803f2fd92)]),(2396808,[(4,0x80201000,0x601f6ec3143e54360069ff5040ca8c6d1190038417f89064e6dc260daa),(4,0x81211101,0x80177ba61b00395fab406effb110c0d64f0002d77da46d910e54e8ec86dba604407b005b016cfa6a),(4,0x82221202,0x6c0017ef92c0713c8026d87760bf5ac1c3d8010f1cd1302cd11f01db643609b62302625c016d3a32),(4,0x77271707,0xdba09086dba446d44397200780017cf91b76851ee236db56)]),(2368136,[(4,0x80201000,0x1146b6c12850e7473cd02c876a6c000a07c8da5681d53800d0748301af3da2),(4,0x81211101,0x24ac8db1498a0d8260ce8bad613a4c88c00992fd2),(4,0x82221202,0xdb930bdfd6004db6a40813c0151578aa1808a4fee238710c8c98ec193a),(4,0x77271707,0xdb0cfe93a28e6b90f136db15b6088f8dbd48087efb1586d82)]),(2638472,[(4,0x40201000,0x141b55940198204ca0c6dbe74daa408115503b014c13ffedb9b6dbd6),(4,0x41211101,0x120cd3f4d800124f914364d81c25e876db7750577f600227e846c001d1792),(4,0x42221202,0x109b6e9236db6e42bf0002c0f15367b600fd7206913fc025ee05b6dd2),(4,0x44241404,0xc258d42136da2659e8d6dbd79816cf43452c643f49e9e0106680706fde)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(2409096,[(4,0x40201000,0x6db40f5b983753010b4ef226e536d4550ec1ac3e1b003cfda0030f29e009f06c22),(4,0x41211101,0x220221b789b6c4999b6f0b0001091e28801574fe8dfa),(4,0x42221202,0x3600ca7fe2d8315b3a153011dd7d1f491c9b1d771f604b002d71a40cb611b4e0013f759b6d82),(4,0x44241404,0x4b1a001597e18946742484920d9040012a7b320019578a236c001f3f98afbd1a2)]),(2507400,[(4,0x40201000,0x6d89b6c1a6db6860092be2d402dff7215cd80410e609b6861b6ee),(4,0x41211101,0x877afa4c2d9fdbe66db75b6ac47e69b1498970df901b479b2),(4,0x42221202,0x1941d6110f33536720e3eb04b4b37003701f24600806600f9bf93610e1fc81043b6),(4,0x44241404,0x613e2c86cb05c7fd92c81b60b004e1e88b028030419ecd88416a30d8a3076da82a)]),(2622600,[(4,0x80201000,0x30685ec51b1adf9bdd24dc1b00a6b8f1421823b04f91400c26d1135640c05fdf2),(4,0x81211101,0x4ca51af3aa2190d839b69489be136f1314e53000a138d605ffbd1e886dbb50da2),(4,0x82221202,0x1b40c883e80f92335d1daa1bc30149c9fe460c005307c53036ed9918350dc2),(4,0x77271707,0xd80f04742a808bffac0af8a0c23844424e11d86a824ed84101002)]),(2393224,[(4,0x80201000,0x612ded2054064da3769b6db91c1b34d01554ed056c020d5fa66d801604f5632d0d1ca),(4,0x81211101,0x26db68b6cd9b0022b3e13925b1e886db60c85268f1360158fd82b6dea),(4,0x82221202,0x1403d3fb686db749826e57602981137afd33606fa3df0cdb6acd036db16),(4,0x77271707,0xc1ba7d99b61c443fa528000947f2201e35d21901e89da239680ba63846207db66)]),(2364552,[(4,0x80201000,0xc1b30d69a40a98fff004ebfa146c0043fee9305738f40ca0043de7926073a3d00610a),(4,0x81211101,0xc61b2019899e8966de2db628882b2f7d0e6c3606c0001447839916bed03ac045da22),(4,0x82221202,0x436dfadb26602ceb0005a8d8b26c53601279ec8c7243800a37a0136677ce000ea3818d9672182),(4,0x77271707,0x3727310786c20f66db74d80815ec350872c801a87d488db836dea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2663560,[(4,0x80201000,0x4d800b67fd604ef3d1bb48f12fa3f2143f41b0e9414098085c7ffa100007edf810dc2),(4,0x81211101,0xc16f76088093dbf44d84ecff6cc46cd1ff7400013ffe2009fdb10a6024327f4d8011a79a),(4,0x82221202,0x1807cfce6dfb986f422fe4324db7c4a4e6dba6db23601503d82),(4,0x77271707,0xa9780eab956cda17b3ba008c79b002e4f47086c2f7f00a3741493a306cd47dda)]),(2434184,[(4,0x80201000,0xc153f7b7363a00dd4cd80a1c76288db366c02e7e405300204f07303a13bd4d8a),(4,0x81211101,0x6c0f8e7d40956064941811a9ef786c01ff3e68820788a66004e9ccd6d9840c81877a85a),(4,0x82221202,0x2275983636099d0750f66db218052f9f0a80856f43e790db4456d39908dca),(4,0x77271707,0x36c8a01f15758018757a005507e1642daf86a168c3d500071fe49b60b184a)]),(2532488,[(4,0x50201000,0x1061f7005526a0046d12362acffd3cdb206e3da7a47ef3c400c9de0920d0d833ab7d2e),(4,0x51211101,0x2c00058df0304a43062f600bb761eadb6439d3f204da6014503008007f9415276818a),(4,0x52221202,0x1973b521b84d80389f010db049bd32324db030c20cc8ec3a),(4,0x55251505,0x180bf5cc04cc15cb6259b6c9b6d823c43b606989513a093621da6c2b032d876)]),(2376840,[(4,0x40201000,0x21801807e671faf1ba539b05385cfb4c019e350b66ca05865ef41323c4c64ef0032e7089ffe64e),(4,0x41211101,0x1b06dda650136132834c53630bf1cd4359b968c09966b002),(4,0x42221202,0x30c5bd0c920c2f3a3e80421e1b08091aa73748044fef01907b34dba36832),(4,0x44241404,0xa0c5f437a0ac82cb9025b0813ce2660b014d6306c1a62a25e003bb7b90665ce1e6600da826)]),(2360968,[(4,0x30201000,0x132600bc47bc4d83a1b0051d7a2679a36c000757ecdb60e61b74236dfa),(4,0x31211101,0xc035e7bd15e7625a1befc6c85fa367187ec80050bfba6c9a595ac04e),(4,0x32221202,0xc806d91a92cd8141036c5b6dd4c01abbf41881e78c6dec042dd0d9982267c82a),(4,0x33231303,0x2059fc2085b6c9b6d96c0101fdaa60317ec49001ae7f24d3ec5ac6026e80e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2459272,[(4,0x30201000,0x134297746635df41511a185c47ed13600254f45b7c98265b1838c85cdc0018475a),(4,0x31211101,0x18083f36246bbc001f3f9a7002987b46d80ed175064db002a89e84ddaa1b7c21808b1c00118f452),(4,0x32221202,0xdb001c43c0a1538012c763cdb6df3f25f4ea4b06dd304681b02cc3b57356c4449c2026),(4,0x33231303,0x128e9039071e74c2bbc03fda8019401da86305e7d2998179ea0091d364000103fe2)]),(2659976,[(4,0x30201000,0xc0e4f4b36e136001df3cc60c16bb4839650628a1ac801f5d7e06ead1be6),(4,0x31211101,0x1b6044194bb7a82a60eab50a536aa0a69e0042c68820150eed4a1b075259cacc1a8066c02),(4,0x32221202,0x861c0e219005e0edf4984ccabeeb4b001337b94c1344a1d29a2),(4,0x33231303,0x60f87dbc2800f5efab4c001f6f9286d130124ec3e2005717cb36c21023e8636dc2)]),(2430600,[(4,0x30201000,0x219f599b0800c03c5f6a281b64b6596e3a1330a321a21b1011ba3d50c24636f626c0527edda),(4,0x31211101,0x30827ce9cd9aa1b24149ee2a3f903552cba9086dd015953240e4da0438bfa21b0709dec1a),(4,0x32221202,0x4cd304941dc053638513080c3cfc86e9360636d31fb600a3deed340002a3fdc80151878a),(4,0x33231303,0x31593ca0a3669a6d08dab50db00ae7803abcc315837aa23a)]),(2528904,[]),(2631304,[(4,0x30201000,0x36084abe226dc3cc336bcc6d04615c823286d8b97b445b006dfe040fe812),(4,0x31211101,0x628a3e6adb6da26d91b43379d2d600455ed4890274003fffd8ca010680f6076),(4,0x32221202,0x182670d09113e6004d6d834db6c6dab4c21853b88d8264bb0c9403f601641c07e67ec42),(4,0x33231303,0x1751e781e7f000cebe6843626c0537f50366d89b6d9981b1de06b03f20c6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2401928,[(4,0x30201000,0x686ab168221099200a19d1e41a5b90180fa009b4421b740d8d600188ec42),(4,0x31211101,0x36dba23f7012c68ed040df2c0f7f800f1b4e4c397dd044c4d41eb36069efb41600450f5016),(4,0x32221202,0x1b0065d3ccc0a51e809b6d5b0cce5c8026151730436da336ac89bcdf2),(4,0x33231303,0x34a07aa40e4db6a661d3043f90e8c3d1f413260f016df21c264dca009648742)]),(2373256,[(4,0x30201000,0x1401d9be9850d839b20d59211ee04a86db032304308f7431378003407ea),(4,0x31211101,0x463981ef23e6074f90d930fe9eeda010a9fa0d15c5a3236c06743434db6de207b1ec3a),(4,0x32221202,0x23e201a579024db6490017ee000fd68691885f85f6a382660d5f1231e007d6f94800413f26),(4,0x33231303,0x330e0c173750241fae6086c67ebcec1150dd3b012d5e94d43976dd2)]),(2471560,[(4,0x30201000,0x40a4cf62901a0fb609884b081e400db648c7b3005e5d30d62906c0208af14830398769072),(4,0x31211101,0x360020cfe3634979a126d9595d5cccd23c3f5d1a1bc4db01430d866),(4,0x32221202,0x862b00605f048db60230128eef94c36db336e5320704bbd004301ba7ff4e),(4,0x33231303,0xdb85b6dba6d986004417a0246e0d80e615a03e12f7b0174bd309ba)]),(2672264,[]),(2442888,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2541192,[])]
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
    (hrange : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2203210) : p ∈ ([] : List Nat) := by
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (1000210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 2203210))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2621568,[(4,0x280080920900,0x10bf400183ef95407d2e8d9b088721ba100032670000294f3421b7ee200067db7b2200f71f76b6c775077481ea),(4,0x922902980880,0x86d991b566db0182363c8c00066b1f04d80024efa4646e01247b066901247c00c321fc6d107b37000210be5e),(4,0x982882282082,0x1b6003c43e86c4979ec3048c1931fda9606d9a7a56c1cc6e0c1d2d8000601f02442eb641800033c74432001885fca),(4,0x907707207007,0x40dfa60192b4668800968c0005e7ed16db67183626c006dffe26c57bd321b0a0d800069efa2),(4,0x927727227027,0x3006dbf000fd7f7360073cb1ea8e60740186e11c18000324fa4206c9e4c673978302f300231217d0773b80000438fc6),(4,0x977777277077,0x6d9854a2f80057e7dbb8941e8001bc47b1362e0c7001a5275a6db0028c1eeb4a981484f00087c790af4dbe6),(4,0x887787287087,0x1b6d82d859e962793843649eb0ad9804bdcf9460710f000121fe68a06c32f0f000457f110587bec00032778a)]),(2638976,[(4,0x900400200000,0x6091d900001a03f2607faf0000115bcd0d9b9b6360119bed5362945385f1742feac01640e0000527c69c3b4010798fe941b0026f5800040f7ca),(4,0x920420220020,0x262101f85ec9b6d5900236fb6cea2fa1801c6bfa66d808322de44d126dc0802ccfe002c39a81a),(4,0x940440240040,0x36db56cc722c0045fcc0d28202428c8e4356c2231459e8c4364db6275007e81680240da08320f4b001b73752),(4,0x880480280080,0x30a3de00cd93e2502fb3f43746180100fc7fc21c29b0234ab4e87fc3046006dfca863239da9b0002aa7aa),(4,0x902402202002,0xdb60249eea2830042dcf19b6da84007a9f8001258ea0ec9b6810dc29b2b60b9ce344307a8b8fece),(4,0x922422222022,0x60278f01838bfb7c920005772f64436f13028a4f00001fdff16064d31734af204a600989f9a),(4,0x942442242042,0x8d0d1b6cb60c2f4c0002eae666e822f50c000853b06db6fd3002f73daac343e36c7e76a8604769e000358f841ecc001b37a2),(4,0x882482282082,0x6c04c0dc0b60031ef64a079398003a7ea3600738f6ef360867300062bb0c948183a52f219bcd817a168d8c20dc86ae),(4,0x904404204004,0x1014461038370589fec0000d5b854c8741bcc34836818026a0e5221e60019d0f86c04951e0000defa1360a8a2be6026832b9a9800014bf02),(4,0x924424224024,0x236cdedb273cda81057ece87c2080996be000306d0d36a6c2346e8cf3a000655bd9101af7d2be9f31200580f92),(4,0x944444244044,0x98afecc0031fb84da32d9e712201185a4ff5d410c9eea67466989c23c0080ffe95b602c13bdcc630e6cc27ecf888963a000204fb6),(4,0x884484284084,0xd9201747da2f1b801cd477923f66024be600001003e4a72b206c0035437b9844cf0017139c336deac1a9f98a),(4,0x707407207007,0x436c492f80dbf906f96c04d6465fafb0d07743d0d3642ab0f3e04c00224d05941b6b3a0e41c42d3d182),(4,0x727427227027,0x1028d5ac0dcd405dac65330b66d80ddcb97da00566fb94c087f80005551f4b601c04fa15c98000e757c84609b0efd0e),(4,0x747447247047,0x3851763d06edb364219a6b960019b3684a8304b4eb8d30032deb360b60271a98034f279360afe9d816),(4,0x777477277077,0x1b06dd3c00d884fe964cf6600871dcc11180153b3d1b64c399b0e9a0002204f2360d0c277f6c8d2e136d82)]),(2623104,[(4,0x900300200000,0xacbd1c9a05fe06732605507434801dcc700006cddcc444308f43984b400095b5f24c300062ffa68bc0158000aa39a2),(4,0x920320220020,0x260193bc1ee6d2078bd84179aa6c061cb1bed6c003e09ed940222d430a0d8003c753d98be79805ac317cc906de2),(4,0x930330230030,0x2001800f6c6078ba2bcc8e16dea2301d607ff9b04643a3766c029b44fd38256caf42),(4,0x880380280080,0x13030077fede4cd32652b61e8479b6c2e8d7a2451664002351d4c7c3601bcb000465d8449e6ec626d9a41584d356d82205f74e),(4,0x902302202002,0x1b6d8a8a980854fcf93605a8f000509ee28002c9fdb26607521ec1461fcdda6c3d3d5f5086db26),(4,0x922322222022,0xd800b75f684600007dbf8a1274f00121d8404b11e2600192702200168efa36001bd1fe980104fa00c32ffd816),(4,0x932332232032,0x2308885347ef400ea3c00305c3cd360bffdd7dcc141b3000d65bb0766c14b3380013c78cc4269d84c688e99079917ec2120007f86fd6),(4,0x882382282082,0x36d82bd6e7443cd16fe000babb131998600589682227cc1b7660e91d014c00397deee5455cd8ac1e53002b674a),(4,0x903303203003,0x10b70000507fd1da800e447e000040fb0a88600cc31bd82fd70000e8c7a240472fcc54db243aae000e96faad8065e762),(4,0x923323223023,0x360002a8f0369bb3600a07c0013b07b9b607d09ffc520549d180005a8f448001763e6c268f11b60132d800110f5a),(4,0x933333233033,0x80b54d86e466af7f00136a3a352202bde01a1bc5916cc1b76f11b811804c57f800024973a306c04439e3e06de2),(4,0x883383283083,0x4370a300b8a17c241bbaf000fb7d5367280aeaea4db11bdbff7c9b60008d3db06981a0f11b0000665f82),(4,0x707307207007,0x1823aefc00058b5eeca8190c000215ffafc506d4c9df001862ff91265e00a5dedfaa2180f111e804d80041c7e520048ae000407a42),(4,0x727327227027,0x3603aa9ffb25060955dd688f9840011375df171d879b353207a357cc6158addafc436c006764f958047e180010e2ec12),(4,0x737337237037,0x323f6dc11b6de23060a072b74981493db064307e001e2fef9290180d476c121830000e17fe23513416),(4,0x777377277077,0xadb6fc98001f19faa6db0d75dcec0183cf2b97b2480164719e09b0040f692936d998139d8004fac0000c0f9de)]),(2635392,[(4,0x900300200000,0x6c8b111a84086c000680fa4c0431fd0af4c50deccc1bd30c006731e2ac00ee979c1b006529fba),(4,0x920320220020,0x40a1a53883f9a3603dae8d91bdf20040d43ff230044d97ba41accf6dbf207de1fa07a91b00002087b886c00d9b1819a),(4,0x930330230030,0x2032e98005fae71836c001169eacc0b7c18001b05d62d5e000cb2fdbe6c0152bed9b660114c0e542abf00572e3200de58001bef4a),(4,0x880380280080,0x98ac01f4d6d81b80937ed236c007aca7c88f590dcb366c11f000e7ef4798204fb0006ccbd0cb036c1d376),(4,0x902302202002,0x2800350fbcdb64c1529a33590c76f7b0c5260b660ef4a2dc09cdb04779d72066d8002ac47ea),(4,0x922322222022,0xc0ee747060170ff004b320fe3cc168720bf884195df8c0001607024dcc262c780074a47cd30095ab57ccd8142921fa2),(4,0x932332232032,0x60c000c23d82e804ea66f5a4c0002e25e06c2a89fa153067cd800187e8028376d069c3c0022bfa090011aafa02),(4,0x882382282082,0x30230f4b300010fc79b35803a728732db0080f3faa6d8001c6af6761a35cddadb00629fb786d205339d2),(4,0x903303203003,0xdb65c0eae41b12e7cc1b049b0157f804a7e7421808840d458000f7761130d17b000ec35066803e4d1d2),(4,0x923323223023,0x9b201afbbc0003353639b0b22fc000eebfed361550af6c8cfc03400779ec7da236cca00746b8002c73a518600032af7386992e140326),(4,0x933333233033,0x1b05560e0004cdf436c009dffc2140dab0206ed8d3b500005d5ed02000b309ec136c001fb6fd8a0c038826782),(4,0x883383283083,0xa020002fce7ab60123cec79b002a83e66d8006a1e89067360cc03fa5bf3736044d743f32b47e400037f7b16),(4,0x707307207007,0x4164db6188e1dc89a99ff002f75d102849c0001571fd66db0258149f3e00103e703e6db33233ce00019a6f9a),(4,0x727327227027,0x6d80295f124000054dfcb31112e60000429f12d6e8669b60002f2f8adb570938000419ee843fb0dabc461c039be00087407ca),(4,0x737337237037,0x1b600224fc920c0aefddcf36023cfc0040f0fcad8f63a6f6bf2006178005b3cab6c0042cf8480af3a354c051d4ec6),(4,0x777377277077,0x10db236c0001fbbfcc800920f6a3dff30000245f64a00363acf991b00095cf9250d4145e80653847f46)]),(2523144,[(4,0x900500100000,0x4daadb0009e13d9362b16ff6c1c8dca2362fd1de8234c9086c56d877d9c00270f476),(4,0x910510110010,0x1a37539a980e4fa1c2642c3d191150114d80802c7f7869ee6dda4058412f8986007ddbf06),(4,0x950550150050,0x180fd7ec0a9d9d8314c032ae43c80083fb14930b225e000284d30c078dce9b075b1bd89b60006397ea),(4,0x880580180080,0x6db258727a3d4dc447cbbbbcc378985e31800d0df2843a498f60015ad5f02921d192),(4,0x901501101001,0xc0a4adecc4d81b04db632864bb02a00a2a9e2cda5013b01e036dda813aaba21c430002f0fd2),(4,0x911511111011,0x1b6e53ac7006d1c0017bb9521cf218000176f8a8603d9b5d8cd83e8f45b8833d000a0bcfd1110f30728c0e874d1923426702),(4,0x951551151051,0x61f32e66b6c00cf607f2d82021a8930007087c863698df0000b1ef5627ab9a936e1e96001bff3c0001445914ed961cd9746a),(4,0x881581181081,0x141b6de22d879fb28303633f6f09b448140039a9400a6c9b049828697bd746c005b4f92),(4,0x905505105005,0x60072ef6d9b0977fa324e33fdf3ca2207936720ed30bb9a2984fef6c9145fb601f80de2991a2),(4,0x915515115015,0x1332c00b4ff85cd8022dfbc46c940c998f606c02a8307d993200adf3f411b7ce),(4,0x955555155055,0x11b7c6c0044fe09b600c52e0001bef410755cc004843fa28400f40000557eca625660600017734f72302a834030c0003d0fc2),(4,0x885585185085,0xd3f241801183df8477ff018e3e51001c4e8ecd02a11b0751b6d93900e4f88a14a),(4,0x707507107007,0x400017bbd5906c5303b4b000a49a1b24d5736d520f86300138729b6c0003f5f8c79dec085bc2f53601043b792),(4,0x717517117017,0x60000fa3f2600554f943060005cfecdb6fd3600ce07427a181451f0b3023c8f0b0b7f9ba),(4,0x757557157057,0x2002943db0203089380bcceb4136c90dab90ec6d66600003c7be927ff0131f366f46c0034a7ff6),(4,0x777577177077,0x1386c01ba57b87186003607b543ddd1b166c00dcdec060db961000b7f84775ec72)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2396168,[(4,0x180080910900,0x36db730b5d90dc31114e01081600011f342582b2f810c3ed20a0d8127df6ec21800b1fd9b0db64e),(4,0x911901980880,0x32b41b21a3841fd1f24c9306dfa500cec3f649866f9b6d90c57580015bb980a),(4,0x981881181081,0x3743342881cc28a0d13bdcc01360848d8ed5b00815987b50c02343600011c34710c149f5be425323a1836db16),(4,0x907707107007,0x35e73d36de3102a9ae0020efa5ba02229f74cc36dc1344d80394b00019d76196049d8f44a),(4,0x917717117017,0x9b00118fc1b6c1740c06847b978ba3c0345ed2917efb078ad7c87ab6c00445edb346eeb00b75e248d9a),(4,0x977777177077,0x80fc878203263800033c7933c2697780060ac721eb6c97c6f80027b6d419c40aa0f000141beed59609ffa0001b83ed9986db230a29b80029fec4a),(4,0x887787187087,0x4fcf43b5b46794b3dc9b02fcaf948db24c01ecffd4d8010f1e69437898180e75d0e)]),(2408456,[(4,0x900400100000,0x5fac09f7a6a32d6c3748c008d2f6c6db1a17afa337400084fdc9300257f8d27c5ccd4012eef22),(4,0x910410110010,0x1b664023d2f6a6044fe003a4b8000191f82db6d130584f3d5b62e19bb7126c00474fc8860e1d182),(4,0x940440140040,0x7dbc86c06c5e4536d16db5768f802226bcc1588d2d41b04555be001337601103ef4f89e08b93804c4d1aa),(4,0x880480180080,0x4019f0600018af00e5ac05fcf3a4672d80003e05ece40113f0017ef222372621938a0db00b045c46d8ab52c732),(4,0x901401101001,0xb00a46e6a4db689902b39f2f2c9fb800207e166d80304ec000194e9861800172fb54a1b6c561359c860e),(4,0x911411111011,0x6c17c801083a1e0108e4afbb9085b6db6e09c33602892c00051bdc82dd3cc96d998d8e7002f9700008c0d836),(4,0x941441141041,0x1b609373600010fe88672d9c0000fefbbc7633b0c5c81808398dfe4d804ffec121b0000fb7e9217f001c817df28071dd1e2),(4,0x881481181081,0x10004cfed90e3f009639b330d02ca0040ee0f8001c9f20af9804a3a53631ed98431f8c800bfab30c4db66),(4,0x904404104004,0x286007a9c000285e8458c9e36f0000a4cff7368f400026b3f06c02c578000fefc53600011c5ead8023ff6e51a16c0004220fb3618749ec12),(4,0x914414114014,0x30db03d06b81e91ca9b6050d8004097f244018fa600040798714361b803eb5835c805fdd08c409b9aa),(4,0x944444144044,0x20027e7e5719afb8005cde54db53620267800254fc0980607d22a0700c3862fbb9b001623c8c23ebd8a),(4,0x884484184084,0x30421f80054f74591029e17e44c3008c1d42d2303219334000207f130498afbf66de23a6ea0dfa),(4,0x707407107007,0x136e12010c13000231ba96d618e1488e86f59b00ae14fcadba794ee7000959e862d77c00533e16),(4,0x717417117017,0x8d83cdd8004bbe409c818174660c921e08cf113023b487b37a868bf661a10c378960611e55f6fce25c6d8012dc1a32),(4,0x747447147047,0xc07dbb00b6d8f05e144ae7993380859e24c303cf5ed03b36a007254be41130aefdb622103756b3f12),(4,0x777477177077,0x8706099bdb24de28033ff6291b030b367c000b22f04081800d8ba880364bcf36)]),(2506760,[(4,0x900400100000,0x1b07971f0000a538d3635f074e608901ed7b6d8d5be8dea6c0029fff7a6c345099cb91306631940861e4d80173f3a),(4,0x910410110010,0xd1c39b837817b1ae57922f303a3a83e86647e513cd7cc09361a9163000044fac0222f70007f63ed9b9b60001bdfdb4db26),(4,0x940440140040,0xb5ee6a6c017f3f6c9b6e135061b233ea0c9b035f1ea7b3649e598376e6c1b2be434501c85ec4a),(4,0x880480180080,0x183abe000267be85000529d81210016a77b550441ae0004a3d2cd93537e003033bd0c5751600067fb109b6000665e446000bac78a),(4,0x901401101001,0x36c88703ff082443004a7d401e723445c009399e23c16c3370aa02b1f8dc0ab19d2d60db6c00301fbc301784f2a),(4,0x911411111011,0xdb000a207918b54b8003a8e174db606c007e1edaa100524ed3fe76063bf6c9286040656e215ebe0099a722),(4,0x941441141041,0x579e7e1b4741791a1f7f3bf0305a7a0000469e49024ef008a44fc88002fdf6ee6d871078e0302030c00157f980a),(4,0x881481181081,0xc000c3ff644417c004f6079b9b6c4d82614a0f549201d1b004dd17fc9818cfe62db37ef5ed1cbf6a),(4,0x904404104004,0xe2003ac001e89b029803ea30001b4ec7b3084ef6cd60156ec000c0b9412e61faef3b6500014c7db2a02a30c86ecd801a957dc2),(4,0x914414114014,0x3462f2beec0bb601089e379183014b9eed860a8e7bfb3230052e0f04860dceabd2d30a7f7c003713fe8c2b55edaa),(4,0x944444144044,0x60aa0fc0009ecfe5b00328bc16e35bc74688c18002e27fac3f4e9ca13d1b66b6e817247c1cab00b1fda2),(4,0x884484184084,0x2fe2643d30638dc000debd29e6da32b3034f9831836c760006c2d41d2033cdb636db24d80f2bb000457b908c056d06c02),(4,0x707407107007,0x23e301eef80043f73a404dee439307dbe003bb8fd4e80ee9ce9c2800207b3034de528ef621b07f4f6d9a),(4,0x717417117017,0x6c00f3fa094040a9d0c988097e7360156eec5436dc400051d7b261c5bf7ce097e39ca),(4,0x747447147047,0x1b9830d5d69a4019c7c000122fd3cc1c863dd086c00923fdcb360800e7b1060a60f20a980a5fd800046a7c9941fbe),(4,0x777477177077,0x136edd41911b46d09fa6de2a0643c5ef502a0df49812f4c7bc4e000b5eeb1860a9b5f2a)]),(2392584,[(4,0x180080910900,0x1b6c0db6000a75e29b426020fe000acb859b1b81496a1adb629ee5cdc01f197a01e2e017ef326),(4,0x911901980880,0x181caf00181e8c5e6d925004a84c000fdd7896c0566fb144301946ea29339b6d1300c5af9148db34e00522671a),(4,0x981881181081,0x319176c3b041c37dbb446000cdbbeacbc46c3e4d8000378f231ce4e8dfa600593a4886c0039f782),(4,0x907707107007,0xdb60054d57b15b600337af266db22823a690d8001b679a625a9e0030939061b8610d8001e2bf0c2020afe0034f6),(4,0x917717117017,0xd80b7e3e236e110c02307450401445d0e5308ab506a140c16800248d3da360c00386e7cde),(4,0x977777177077,0x9a646d3bb3c2024d800710c000103f9100ebaf4f849980927343580927db566c0110cfc04045c63d8a),(4,0x887787187087,0x300773fb000d0f8045dcc92833404f057066c2a601df5c06c09f2b4fc26c04ed7af15814c798a)]),(2363912,[(4,0x180080910900,0x330d4b932001616fb76460017742fb4c0bc03d128864d5ff69c6c0a3e78000d219418984e05cc0cd36d8a),(4,0x911901980880,0x1a489f002337981820cf00170e9fae3106400e4ee3798a02a02f43d4d81788e2146f8053ac001187bd7419e4f9ccd98270e2ef96),(4,0x981881181081,0x1b0003ee7e06c0596fdb2a18038d7b23451d47ed8b64009377f1364320f05afd0c9fda0c19a18400cd9e1a02),(4,0x907707107007,0x136002087faac1801da7b12d831ec87eb6d63c0f4130829e34eb9e9f29002ad7802cfecf9326c7e1e98d408d8074447ca),(4,0x917717117017,0x99f4600133df01183d3605403de0000c8f9523cf478cc309f468fa990c43c4c120de00204d9e2a6dd2),(4,0x977777177077,0x118023f57d16c14a42e41a3942e820609c77c2035b40005f4fc4c30c73c186002892fc71bbaca07cb6d8a),(4,0x887787187087,0x598cd7e62608d3db04d8001f3791b62e4b71e7646ca9434dd86ca0d55836ab6d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(2376200,[(4,0x900400100000,0xdb000f6bc8c288f20b67761b0a8206000201dfea184910c001c4e081c886002b57de6226f1e1000b93478627f3460000411f06),(4,0x910410110010,0x6c4531e7b9280050fe2635568004fd9e4d0c23086db8303abf000697df948c5c0efb18b6c0004a7f36),(4,0x940440140040,0xc361b6d007a04022ea600033c70a1d87918ec56d73d4d808951cc18b0c9ed12b28213600188f91cc3c4fae66e),(4,0x880480180080,0x12a68007cf47c4c07d3d492000baf2f9204005e04c70f7809301dee6cdfb74d35e46c03a93762941449b005103d866),(4,0x901401101001,0x1b60fd5807dc7dbc89384bc6b80007e34e36deb30068ff769139cdb688b1f580003ff6f651a),(4,0x911411111011,0x6028c7588600221f70c700028be7484837ec50506a14bc00a5f61b39ecb894f0003257394857adf000205782),(4,0x941441141041,0x30567ce4304e00e04db0006478000203f82cd38047129ecca0c009c9df42d5e10004f9b2fdb186c1a70efc86118a),(4,0x881481181081,0x141b609801d41c836421800607ec56daa2001fc97d12e6f4001025ed988db66d80547fb96),(4,0x904404104004,0x8e0c36350b734d48081fdb644605559f4744b1cc0004b8ff3600b8de60e9b038fc0050ba813c8036cb001967426),(4,0x914414114014,0xdb0000dbde6661527ddc800080fe0427ec124d7db243b0d860003a97db88df3e62756f4136dba),(4,0x944444144044,0x4709b6dca6c0de1b474c12b3ed9aa016e1f80029707c23000c73e0fb502183f000284f439819d7d82),(4,0x884484184084,0x9b230445e000533f66402affc003db2fd9b021e3c00123ee8480018aff90d3b1801583b12847cf000d13f6404723800527f46a),(4,0x707407107007,0x6c04f28e55b0ff1d8006a67bd10875f0f4436c51b0302a673328600089b7d136db432282e4192),(4,0x717417117017,0x1b001d37d921b06400e46f66612ef5835fc5fb8106f00649cd93798a13c00f3b0e8224106c830f02),(4,0x747447147047,0x1021ff000518ff303d1827a07a00101defe24257ab9e26db66306300d1800345f61da5032b80d11124e8000b2bda2),(4,0x777477177077,0x6c00d3bda9b82e17473094db6db430eadf8008c72f95a23bb7a37236eb6db72601a8f8002ccffe6)]),(2524680,[(4,0x500300100000,0xc66ebd0000234fc4db01720378a70904f3da0801eee8e910db228326772c00084fa112011fddc89000413e7a2),(4,0x510310110010,0x36dab6013e0d1e24006d857e936dea6c2f20c1fe35008a5a366e0f5bb066a19a),(4,0x530330130030,0x936100b587b669b6db6a623cfdba662c3a700002e5f6360278aefc7ac1b6f5a36c5b1053702),(4,0x550350150050,0x6c233c2bdea8c073b5e24d0300c96722806e3b80015b5c2c8db029302ec7aaa0e60ba1e3631c401386103e1180014bfa2),(4,0x501301101001,0x10494321a085029e4b9c6e606a8381e835807e5b86868c00f3fdbc6c2a06012e395483600b04e636d92),(4,0x511311111011,0x1b30451d2a260c9b74036ffda26db4bda96bc6405dcf000164f839b2ce6c0006aafa2eef460091b0bdde),(4,0x531331131031,0x113f00004acf17602d0fe469b001f86f0084ba00028dfe683dabc8d9832aa0e5ee4d8018efbcc46b30049c73a),(4,0x551351151051,0x1b00146df748c0185e79a6cc3951986acd8004cd6f5587657366f5085d083001946e510d82),(4,0x503303103003,0x86e946c1316f2600288e036d857585f9136db6dc92b66db88016267fb2),(4,0x513313113013,0x1e9a6007daec583001835ed536dfae06c007a57c225fb00ed58000b3384805cde8f66db41000b47a23e),(4,0x533333133033,0x19f8e80009fb3c9db02f9f6fe4fcda2979f0a841da9401cca6c000878f336003771f709b811f2c74536c01f91fb2),(4,0x553353153053,0x1b6d7235b494c395f73014980084bdd2c0227f629400a97ec8db94d966afacc1fa4002de73da2),(4,0x505305105005,0x26c9a38af41b6004e1c0cc01a0fb626c01463f0260704f7aa542740a6064980172f39b006d77dfa),(4,0x515315115015,0x30c1c4fdb323449b22e85800267e0360231bfb1433968c0408095ce93008425fbc3601a93bfea),(4,0x535335135035,0xdb03ac1f20d501722702812cd980880067fedca64345d8713600d87d6c46e5b6003215e8e),(4,0x555355155055,0xdb0122877e04001bcfcd020002357cd230000320fa7918177b58000595d02886a0001d88f64c1474b9cdb68b13fa22)]),(2397704,[(4,0x900300100000,0x350e02f420fe0a005adb0893763066a5ba1cd136011578000680fca40a75dd099b60042eda0350284173a6),(4,0x910310110010,0x4db72edb6ec2180042def5b668362ea04e6d411b460cfc238412e281c3cd6773053634bf4ec0a),(4,0x930330130030,0x4c2088b90db224defe602cd8115bda88cf7998b4c660bd2d8d7236000ba83c12002bc6a1c4d816583e56),(4,0x880380180080,0x6f7d405b3e6719b9a1d223de894f66066065398384c3af700326c000527b04b00b8538d3830733877b93800065cf96),(4,0x901301101001,0x1b601fa3db606d8042b5d088c0000d8be48d807a9af7e9436d4d8ccf43a5a20001b6789b001ec5ece),(4,0x911311111011,0x668ebc00567e16d80a43fb066930009d7f0240010a27b39b00119af566ec3c00b5ed814c13dc58001ea7f1a078de00386a2f06),(4,0x931331131031,0x1eb52de90d008e0e608cd8013947dabb610e7e0018497cd4c2e4ffc202341b7689d7d866612ded182),(4,0x881381181081,0x8f22f28eb5055c07a868ed437ecd83118062aa9e8aedbf66087170008e9d03347a1aa),(4,0x903303103003,0xdb6c18144b46762acc7ef130427e00ada3f74bcf21384db013bc2af65b6000389f24d3d6db13fd79e76),(4,0x913313113013,0x26dc1b1715ed389428aeea1c2aff9a34c03c0f4365767760ee6c0be8cd8d68d8001f6ffa),(4,0x933333133033,0x180a8c3da2dc6cefe7ad11b7682518e0008adcd1316e400088bd4db629b457dfe1790d800295f8a),(4,0x883383183083,0x1b600061dfe286dfa50db7e46001172f079b0c4f1b0a9809cec0023074f66c011897cb21b0147de5002),(4,0x707307107007,0x1b60b6d8a618008c17ee801d0fe14db6ccc1036a83f5e006e37d0a0005c6fd6),(4,0x717317117017,0x32335b00059b7d2a0806b2560003f4f31b00291bdd36c54300c8de1423f720003fb6f9665f4c00f7be66e),(4,0x737337137037,0x36360bff2a446d333007c9940f136dba71b56d8266c001bc7928c0018af82),(4,0x777377177077,0xc4e07e00158fc4c224f60006a77fd920d80015b7f94e89e01c53e648d801e6d4f43640e3de8d5f36c001553dd4da2)]),(2536968,[(4,0x500300100000,0xe15be9600041ef2bb6dba4db12764bd06c0231f66e9b001e9bf40cde600834d1536c984023c98016cf02),(4,0x510310110010,0x59ff6c110ca3ab56d8261000419f429ff00005bdf164000a6af02666b309e34d801583281d360014a7ea),(4,0x530330130030,0x36c00427789b6e1e61adff000fa87e1400607ed99b00126ff42301838f7288c001e89f9a86c0188acf16),(4,0x550350150050,0x8db862759e709ac000022ef436db6cc98241b0030d1e49b6c4dd807c8f79812),(4,0x501301101001,0x1b3067102fd44db26085a7c0008ddfc500067abe498659fdb626dca6832512a63800b5798a),(4,0x511311111011,0x1b013a2f6983b2b08193360482f0008bfa3186d82368fa1b42211463f95202e39eeda6ce),(4,0x531331131031,0x6d87741740940c6269908c1e864984d58049db10a1b6ca60220b60d16bba0005d2d79a),(4,0x551351151051,0x81f845800b747d9241120d800474ee300cd37ad3600f014f75501b001981fcf90045cbb8a19a),(4,0x503303103003,0x1b6c5a860052187f6f3011116001fb3b9002f3ec233012c68c10da2600abb98320099fd82),(4,0x513313113013,0xc1b2000c7b3052157739131575e76627d7c003fbe288609003b043601e966849b661083982),(4,0x533333133033,0x3031c5bfddd0f260cc1a2a01a07bc000164f98636f206cd2726c13263435301f3f804a0c3f2a36dd2),(4,0x553353153053,0x26012d91e06c7a6a60016dbca9b05e2384db6802e158e8420000f3bd8d04830239d9b60dcb89ca706c328d99f02),(4,0x505305105005,0xc253d800e4bccb635a23000b7be04d80098ffd3a000bf760d3654e296d03b536fd360334180028e384d801d237f2),(4,0x515315115015,0x3500aae3f1b436d8b299e436e0db6d51ec2d86c8d84d97893600a9971a23fd00007daf26),(4,0x535335135035,0x2300c5abdc9b00683b00f323e36066fa60004ffc28a002513cc9ea00b999d81650bcf5a604226f446),(4,0x555355155055,0x43786db40bbc79136c0001b67f181837b0003fd3ec9800e8b30a6436ed360014cbe06d0eae6002758742)]),(2409992,[(4,0x400300100000,0x236c00f44bf66c61dd6000a13a119b6c001014ff58eedf5b11ba100275fcacdb76b6d92),(4,0x410310110010,0xdb987a5097a80bdb6c001bcbc145078a0081ef6a9114601c70d19280a7f8029272009b6de0b69e864e),(4,0x430330130030,0x6c07b71a413001a22f069a14db179b0093b1f331f9ce001bf68cd41835b00009207f8d809f77d8e),(4,0x440340140040,0xc0266f41b000833d926684ce6e59915a70180408ccc39402adf7d8a6c590eb0002dfe47a0031ff7fce),(4,0x401301101001,0x483a200f1bdab9b61d4c3f98a41e9d7058602b6c0e150c16f7dbd049a02e8f7a42a0c012c9cd1e2),(4,0x411311111011,0x8c0903db7e9b72a0df7f474be78000146f926012cef79b087ef76cd43600102fbed36c02bd6fd8a),(4,0x431331131031,0x83455be00054cbd04300aa3de2280116b6a0ecc12cfc002cce409c8d7e1c98000aa3bcd82511b795c251e8002ce45f4c2438fe0000fdbd5e),(4,0x441341141041,0x42c46b000e4cee0925cdd4016a1f72b2574368988453001a93c0ec0ec3954705bd41b2db5b5689b18e),(4,0x403303103003,0x1b00d24d7d1602f75e000469e6cdb5230915c01181cd1e60949ac0cddb6ed314c99fbb68800408a7fa),(4,0x413313113013,0x1804e7f19b6e9727400062fe4a1805a3f6d992ef801cd2f7a2de398a3002e1c39d9b6de104a63d82),(4,0x433333133033,0x6d49180623ed822813b48000d8dfa9805a9395a020002bbbfa4db969b26),(4,0x443343143043,0x61ab830003cfc6076db749ced700196e8c147fa30536c4f6a8a000673fee6d98267e566c2010f2e210003458f86),(4,0x404304104004,0xc825fe211800084ef24d0bb2e79a84370910746000196ff0a0db44c5784d01c815d13fd92),(4,0x414314114014,0x36c0084b3005b0074fb00cc4b3f46021b2ee9ed804cae05b0890c054f037c2684b8c86503c66c0058cfaa),(4,0x434334134034,0x36291a0e61446ec02163ab9d20c3bf003047b9280038d7b86500008acf258626f0005e57e6c8dc919401a0b43e86),(4,0x444344144044,0x268cecfbffc26d8065e7d9a2a5e0378d000032af64c09d95e04218148dd0daa40630f0028af3f0b6c018a7a3a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(2508296,[(4,0x400300100000,0xc86d1b0e928365d1d21f614e47f34000a8bec8d8f0eaf466a6d9018586eb2729ac1b18049d380026a722),(4,0x410310110010,0x400afbd18b341380593f2a61b6f9fb6c522119b9c9c24c52b6f00014be88c4287e4dd2),(4,0x430330130030,0x4600e6f43dddb6c0001547c26d82ab8763cdb6e14db6c8436c2e929ef5983c390db4a3a73f2a),(4,0x440340140040,0x8019939ee820016bdfe090145e8dfa411e3d02b8ba1f260181f980012efb054d0386c3000949e6108200001befb2),(4,0x401301101001,0x28180bbcc6c03d661f9240037f1ee62e6eb625880807f000c47896d8b2339c2991b1b00a0fe00064cf72),(4,0x411311111011,0xc7832191b000e13f3628011bd5b106506899e1b39a081a03804d0f33cdb6ccd87d8cec4a),(4,0x431331131031,0x10c0007ddf536c00224f4630006990f266407439cfa13218f519bd0d060c0105ae7f3e61bbdb000b027429b6d9a),(4,0x441341141041,0xdb6000350f43002e4f6c1230027c1e62edf625b785b0e9430bdd3c9ccdb037a9ecd081ed41b050126170001bf6c72),(4,0x403303103003,0x3e6e6ccc00555f74c5d2721a32022bb7e962002355be6db6c002777e4c8dd8bc1b00604f6a),(4,0x413313113013,0x2098a9f00039f791b002fc3c9843718001f86f86c221d8002d057d0dbb44001637d888da2),(4,0x433333133033,0x6d8023d7593729297c000b3fc4db0d4718d3984f1c0209e4314b579b7ccdb000293f21800214f412),(4,0x443343143043,0x6814fd87e00403b82e44a0d9980fe57c49cd0c203d8536dd300368fb05803257462),(4,0x404304104004,0xdb7ab094afdb07260063ffdc8e0019f4d3dcbd36db8101347fbf5480971ed81b6d82),(4,0x414314114014,0x906e56c002e6b7b26db136dca6c00810dfa14005e3278a4d8006a3ef9b6c4bdb7a6a),(4,0x434334134034,0x1862b4000034078b31e0870018fdc6a1b0d883f85309efe84303ea7713cd829f12e236daa),(4,0x444344144044,0x360d4cd38c60790db05a0d018ac4384800181faa081b6c96c0107fc0002a7fca602629fb6c0a86062447a0a)]),(2392136,[(4,0x180080910900,0x191b331b9bf0026f0d2530a7f7000515d1c6025fbb064d800f47f883cfd1bb140009e57bf4e0aeb379f2),(4,0x911901980880,0x3a051dfb9d2c1863c000f93c99b618e9f998004cacfceb6d93fd34dc2f0c1bb35d1c67ec3ee89722160fc463b04000368fb2),(4,0x981881181081,0xd905b698d8f21c3986305a8345b3034e2e0bb918047017ed8c3d6e00b93a126c001981ec52b1cec18a),(4,0x907707107007,0x6db2315528f64f340d809bdefc5300387df9261b0001da3ec401da099bd5f880101b6000184b50450093de000620e16),(4,0x917717117017,0x6db343000527f4026c00968f44c10b68adc06ce8770bf0c015cb42584d9e600003bd1f29b60002c59e0e87305ec0dd816),(4,0x977777177077,0x6c08123a114373ea7d1826087fc08d87ef7360dcc5b90fd980fc43800072cef3005cce902a9b00378b888dc2),(4,0x887787187087,0x8c1c5c7b126e13bd975054219940025677c51e0bc003e6d2c98016f7a219b6022f2ef54d809cec001116500a)]),(2363464,[(4,0x180080910900,0x260449cc5b8362920382ffa81b4c00a7bec95002090e000176fa0cd80238bc0001fef8427f744a86d8a),(4,0x911901980880,0x60d8bfa819b603f23dcb5003b1d67f2b141298057b6c000ab5c4f03d77001faeb04a4ddbd86444198e56),(4,0x981881181081,0x1b0065a3a39b52417314d800be5fe30429f000120bdea20245c0179132147adaffc7d169b0014a97a09c5ed00a),(4,0x907707107007,0x3150f7cd4db20776db62306228083000065ce7668002a8bf8840c000617e4843a10d80ef91680e),(4,0x917717117017,0xc2e1f800acba094ce5c01debe76918c01890da82aa0db9480f9f0041ba20878e80461b7360134a682e),(4,0x977777177077,0xc49f68f120dbf43e09e018335fd36e0387ecf41a30a00d5b13609028df000572fd99a06c0008ffc846dca),(4,0x887787187087,0x401081f21c419d000ff610326062430007edc0fe010878f45436ccc009c3000222d42d08003ae7d24300298ea10e)]),(2375752,[(4,0x900400100000,0x14300240d34743c864cc81d6ee660ec5411cc536c16af3c864c0cba61036ec34b6430008a77fce86c018bfde2),(4,0x910410110010,0x284085e00d837985a80776c004fbd1a3888033bc3000078bee302366e888c30049dccca0db001fb0bdc26db0000281f22836dc2),(4,0x940440140040,0x1886ca6da2400fd0df8b661d37807177600006f1d0236e9b6000256af636c00b00e7d2),(4,0x880480180080,0x860001f27c398057feda006cddbf800ae5d0e52376e1001cdfe40121a8a849a1b1c81a00040af76c2f93a192),(4,0x901401101001,0x1f50fa0248c5b6737a113601611c000407e20745c0e4c897f46981e170f401ba2660e12800326c00097bb56dc05f9daec7a),(4,0x911411111011,0x8c088218001349ceec301e757a3ba6c0521c0f236f19a800040f7f88db6630de08b7e0039d87b2),(4,0x941441141041,0xa1b6dd21b00023e7fb1006f660009175006c100247ccc1b2edf3c0e32d024dedb330a420007aa9df23004255f5a),(4,0x881481181081,0x122ea0c121827d4bd029b0030bf41a975b62d36dc9b0145f4bd436c0009d9e09a519fa1a),(4,0x904404104004,0x1b1dd414cc334e604e19e600031dec79896aec3a58374b1e03b3060004fa9fa986db4d232f5ccf04d27800b8caf36),(4,0x914414114014,0x288780393d094361e23af404db7541b60a50241c4f9d30032a3d909abd8001657a26c00da0c0005bb7ca),(4,0x944444144044,0x6d9034a88e35199025750571000c587c8a0c04042c9e6d232d6007d1a480000a75fda6e164165920036c04e06b01a),(4,0x884484184084,0x801ffed00c0b67002cfd41aa6d800d73cc407656c001a7f5074d804fbf64617e07f6289012b7db508360f406688e),(4,0x707407107007,0x190da4bec1d3036238004f0e98a41b000e0cf6ae55dc00093cf166c29ed800b47940440310bc8211d5ec41b1ece5e1032),(4,0x717417117017,0x241a9430199f6f8b26001f67e8428c07fb9b1711838fd5d08419a00452d20b684e77411b0ba27dd2),(4,0x747447147047,0xd80f13e000655a18437682bf370005fad2c4a6e669b6004b3bdc402ca60020dd83474b90c10aa270800481e2),(4,0x777477177077,0x4001a8ff1b6005b4beac61b00012c7f181c673d8391800e18ffcd8016cafdd4060d9800379688a6d9a)]),(2359880,[(4,0x180080910900,0x180c5be00016dfd4dc0442e6d8761f37000833fe55e3464c433d3f7a12db6c88c0000565e4b6d92),(4,0x911901980880,0x30403ec36541a0ed5cd8cc392167360600713d00933e40018be907889094c65e1d41898a06e00841a2a),(4,0x981881181081,0x460dcb9d109048c8344650db55b0ec6b600030c74a3f6d08185db635839b600ab5b14cc147d72066d82),(4,0x907707107007,0x2059c3d41aa86e5cdb0309437338e3c9cecdb6a25a398a236db39d37218019fef16),(4,0x917717117017,0x530d6036220f90da3918000b6fed94cf87425a85b286dfadec132bdf4248da9b13b227a80a),(4,0x977777177077,0xb3f46db7ac213bb0473081efc000b453e08ff8014dfd923a8e56487602e8c001fee41528300185f81b6dda),(4,0x887787187087,0x33c1cf8a05846c006f9e4218647d0cc87cced421c9432070be6d9e6c165ba00c189ba4a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2527816,[(4,0x900500100000,0x650951911a868000046df050d80da9fc843360001176f6203dfe3df25000288f31a3f80443a1a),(4,0x910510110010,0x1f87208a208082f4066d06dcdb36a0c04fc30f129034d80165f3c96dba),(4,0x950550150050,0x8d9028206db84d8016747f3be8f334db088c943e62c0dbc4e002c41eccc0b65a81a),(4,0x880580180080,0x8a8057f41a711b004cfdfc3e6c89a9b080c0406e51276800b57d259b144670518d1edb64e),(4,0x901501101001,0x18501b281c80631ea0aea1b066ff618db280a283689b76a408c0dc00686bc883469edfa),(4,0x911511111011,0x40b269b1a236dd3004d0f80002caf662dd1d1800315efcda2835762ad8056674143064699a),(4,0x951551151051,0x4d911b65004460641420008ffddac82a86ccc22bffdd2),(4,0x881581181081,0x4064f5d3c40205764e2ba801b6cd2362690a7303edca002c192),(4,0x905505105005,0x10a022426d801787d821826c1795f7b66f604729e0002dbf0350cff6359402db0babfa0a),(4,0x915515115015,0x10350e6dba4a00baae97d1b00655e0003139f4ccc024363c964ba11e539d2805dba812),(4,0x955555155055,0x3009d9b408b00d45ea18cd814274327886e980469eec80c8dc003e1e3628002a73c0a8214795935062e),(4,0x885585185085,0x4fad1926c536446602c0e9aa6c0107f000224ed260000943faf2800126bf4c0d9b486),(4,0x707507107007,0x180515e6031b000de3c1104465e0054d1d6f283548079d800e4f6156125fa3942dbe4370306c3bea9a72),(4,0x717517117017,0x1871c7506c0b976319b6c1a1ecd04cd05a20e79ba4c14c43302983c9fd82),(4,0x757557157057,0x1604750118f200b65021869024256736c96db34c1607c810400792740a),(4,0x777577177077,0xd952a83a4da08449e00108c381fce2742241b744608c9df4029b606341d14464cd41da)]),(2540104,[(4,0x500400100000,0x143646c503e4802d89a821b600549df69b7e110e8d9210c0f01b005a1a),(4,0x510410110010,0x21badb049ab906dba8e47746a4005c4d0990159174710c01a7baa02a),(4,0x540440140040,0x36c00edbd80c362c9b251a14e0a30831cb00b68bd08c10f9e82cdb2542a),(4,0x550450150050,0x36817929fa7086db6ccc03f47c80a46da26dca2000c234348c08527b24c006937e2),(4,0x501401101001,0xa1b1186c52835f3a6b4801060b300102b60910db01c81ccd26dd10daa),(4,0x511411111011,0x400156bc41ddb9062e50cd980431068c96279be001fb792230081d1f1360751c832),(4,0x541441141041,0x9808d24fc4d801b4f80017ddfdbd06fef003727428a9d7005e369c90c9d0c0002a3fe9edb34c2e89d1b46db76),(4,0x551451151051,0x181177d07b80e71efd260e6d98481cd9a2500f417348360c8ddee53241068e8fd1cdca),(4,0x504404104004,0x86ccc0eebc2084d940d36091c1a024d9912790daa937360013ffb2),(4,0x514414114014,0x36191b4fb036c000eabe5236c0d8011acf066df101473582d31bc3690357900ce079076),(4,0x544444144044,0x6029ee43d1269559bda4242dd804c9781b417d10694e783b49b4b3005778402a86db9187a1a2),(4,0x554454154054,0x8d92db642482d098c0210f002d5d1433c601096a0d1cc0c2ae425854c9c0040ad0520c1dbe2013605deec32),(4,0x505405105005,0x3600976bc8db368d00914468c536209ff78590d8005e7f7cf683a0e301fe1a12),(4,0x515415115015,0x180a9b731205fc0093cfcd8e1965036425b180316e8c88c046d7483020eef467d43300a04c70000e35c2edb00dc75a7a),(4,0x545445145045,0x2c1b54db54a00d18e9e62be8c00fd9e9a8a0da1404577ce1f740c5361343119a),(4,0x555455155055,0x9b14113687f3a58685ec12db609b60343b3f54768f63c274cdc4f99779f9bac10e7a812)]),(2393672,[(4,0x900300100000,0x2edc20b5840a1c00167e8a94adb006c96826c016dbec911ab6c0956dd1d36c00312de840405af62),(4,0x910310110010,0x8d5260d822a8e14029b605bdfc3e562c776002017202e32ae042e2bbf08f69b801f4bd29b606eb7c002425719b00b3057b2),(4,0x930330130030,0x1887bdc00176f4124005873d02cd000774bc8d8dc4b600153b34c64dd1838e8d2d9b83a8a3d061b68e),(4,0x880380180080,0x350c53605805dd822c172f4098e01d940a89d78024adfe862419c81a98002aaf9080da3b7b86),(4,0x901301101001,0x6d807071ec11db0756fb0e6404df63f743098f893b4adc9021982c0e4432b00915e62e60e8794040801010f3a6),(4,0x911311111011,0x8003a7d1df6df336000a53d498f75fbe4012c0000fd7a86b990d80001fdfbb4de87d3d18a),(4,0x931331131031,0x184e468db8fe54f6013ae969008f9980017e1e89308ad90c536db760c393462f4c030858000e04d4186d07300020acfe6),(4,0x881381181081,0x8ce5cf7495002c0fd1a9824974326d8008abcd40b3350030879d18ba809f5802556946c1012),(4,0x903303103003,0x1b0103f80030474226c001083c5e402c801d74e3e0d8c059804cdd00c1a157a0930265bc000517ecca0c807f44bd896),(4,0x913313113013,0x1756800a9fec4db6000b27ed36dbf30878c00893434c624f8001f3d3c846ed1002861c8293af807e32182),(4,0x933333133033,0x914a15d25b611d0c7f41e9b02c8d569029a7d4340003f8cf37886d0d802cff628860093ee8610bf9801acb782),(4,0x883383183083,0x6dba3013f19d18cd8369d193602357e90cd850c9b7be5ba03babf28099391885f3e6),(4,0x707307107007,0xdb13a2617e06c030299b67c261d1a4c04793426604b1d06601c81e101a4c002135e0b0078bb02e),(4,0x717317117017,0x1b6e0324f6001c6bfc43c1700b23b849b0d1f18d806100d2838003077b14360182f700003f5fcf0c00024f3e1b6007e17ea),(4,0x737337137037,0x1b6da241b74d81cd3d0cd80117720ec4600496decb0224f6000813d5e110ea0c1524d192),(4,0x777377177077,0x61d2b46683047364585fa354384a6432668b34466024db11fea1a43551d1fa754f0037987d2)]),(2365000,[(4,0x900300100000,0x128166b7590e5c3bcf6d14c9e332e60004397f15b6dea11d3600021e7c8c2afed41ca),(4,0x910310110010,0x139fe052cb6f76db6db379b40d6a630002af1d2570643674c08ff982d963defa126c0118ec7350d8a),(4,0x930330130030,0x36da1bc428aed31b283000f5fbf89517e005a7cf9c41198c0276dd8364db01577ce8862b1fa1b46),(4,0x880380180080,0xc2af6006dfa00cf7a722106683e65003172f68888c3d52fa04804553b0a835cf600326bf650dd2),(4,0x901301101001,0x26c087277a5221a26d8000967791b6c0002933e11f49a00002273f1b60690f6a9b15d8ff8d6c29c380254fa3a6),(4,0x911311111011,0x80146af789b04d37b40536d81b6d130cb9ccc80212674066db0174bd00052f78a),(4,0x931331131031,0x321138028df0c03360023a7fa800ae8f90401bf08af27c773f9c1ba0539761d29b624b33800118f70e0d80064847c2),(4,0x881381181081,0x18005874bc530095831f0f8432520ee1cdf8019069c506dbadb612f681e668d8309e4721ae),(4,0x903303103003,0x476d84c58f210900dabfba6c1e32c00442f72a016758006fda3c50ada0c001457336d8003bd17cab6fcc0032a31f6e),(4,0x913313113013,0x50d818ce0f4723f6e6f531e96d86d8db7a88d99206dd36db708600145fa2),(4,0x933333133033,0x1017ebb00502b3c745230626849e0001e378b6db15a34bc8226c197d7e103986c9e68000fc3dd61b6f21a2),(4,0x883383183083,0x1d002048d04d0365fa34b43738949fed05b6b32e9d1a26e0db171d04654b803b9fa3b1cdf36c096632183e),(4,0x707307107007,0x500e46d28d42a2c7e001a3ffb19871e00aa269cc481aa6dbf4db20812022),(4,0x717317117017,0x182567a2920021d7e49a0c8241f334c146f33330124f27306b26db0004ad6fa5b0005c9e4e),(4,0x737337137037,0x2001337b336dea4028636a006dca50da1b6000c4efc4c3233f428e0d82),(4,0x777377177077,0x619e760e8809395d14860b0b10008e1a80b3038e1f6dc6191a40dda64ea3bdd086cb499a7422)]),(2463304,[(4,0x900300100000,0x30efdf0004c7d8711b54e63d4d2e00013d730336001465fb84a182697af7a017ebd926d834c08a3b7496),(4,0x910310110010,0x2033df8003fbfbb586009f5c8226db0022b079310c8446ee41d36c0680f00013ebfd463b080f220e0003b8bbd11805e97d026db0005c9f8a),(4,0x930330130030,0x6cdce56c007adf141fdcc0025fb0f95b00c38f76e9801a9d5fe608c1ec1136032758002867a108d8002fdef36),(4,0x880380180080,0x42459e00582f9023129e3800414e8e650dc9a0fed7be421c60db899f21ab109e0a58f2802),(4,0x901301101001,0x30c008ab492480336dd346dd3218868d1360024d7b1745afee8ccd8049c7402),(4,0x911311111011,0x980c17b80011caee69070f20f750644c991b44c01e8ffe161d71800ec33078da7b03800fc2e4316),(4,0x931331131031,0x182178743a2db3c02b23bf29b002777d8a6dd2606d3a80000275f86b000b93472cd9427e68af6d5462f00052bb90d6),(4,0x881381181081,0x420e419143a7109d2db7e9803462c00029d68ab6debcc013ea7bbb6dda),(4,0x903303103003,0x9b37ae21d0850d43334f84f0e00ec3b014402b374136db56202127c0061bffa22bfc8000cd8f16),(4,0x913313113013,0x201169ce1431ce6db62a85fdb5ee439cdb12e793c00007fb62843cb00ad9cdd502ae6bec021b96),(4,0x933333133033,0x350447433360015f5f5423d600e2750a6c8a71e000f25a0a8433445ec2d84308bdc00065af549b000043ebf13805fe9237a3e),(4,0x883383183083,0xdb6d10380b4a4c02666ec226de981bff4d4d85eaf400020cf904300d63f7a398112da08804056),(4,0x707307107007,0x180997c7d9ec01e360009fbb0b4da0892279410680f138f58111102eef9a24d49b1bed996c6a),(4,0x717317117017,0x1b7650c13eea1a731830974803fc1400688fbe7f846de843608cddecd9b6e9188e13ba02),(4,0x737337137037,0x414a23001cf3a51b76a811a479d363dcfd8304812d19a81100bd2e00126b4f4db6ad8051b39006),(4,0x777377177077,0x34ef6003fba32813c0bf0f76c8a31b622166f422460018c3f4db749b0034879010326)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2405960,[(4,0x900300100000,0x1823fe816f00e223da046a1e0d9b1e0001cbb503450000c443c984360e0511cd52002193d9b25013ad3075a),(4,0x910310110010,0x1b00d8bfb0e0206f9640c00096bec617b3a83a2800b0c6fea6c03899b1c920c000a8ff942b13fa1e2),(4,0x930330130030,0x360d9c0600215fcc90ba50346f1f201703f76931fb00ae827aa0c00f4f8033af20810002e5d0ddb6df1ba151593be8f6),(4,0x880380180080,0xcc1a340c20340577ee5207cb6c20950c112579f845007e049d04b1025985bb6dbb6),(4,0x901301101001,0x1536e6f060dea99a96bdee33fe41ea6e400ddc468046db459095d800b03a00c180a99c802),(4,0x911311111011,0x9805f507e0e0da29b00005d7791b0a5a7f0835083fcf5a0c0000953d5c918d8af0b9dd90000a307b36),(4,0x931331131031,0x109e8db91c8037711a326c0013ffb9b000747f053615d95eb200295dff9900df40004df9fc9800bfb7f2),(4,0x881381181081,0x186ea0204f6ccd81b1bf7646c1645800ccb50b4c26b73536c922ad83414b6d8a),(4,0x903303103003,0x1b2041837c004cb3e91221087b0000d738d6d8000d73c50678f00156bc07ebfa806919e2371900000270ff210a001ec22),(4,0x913313113013,0x46a5fd074326dd36c094cb3420800c718df49b6d96c0b99c001836c2a452d1198167e0056590dca),(4,0x933333133033,0x8085da4212ece847101091ba8011b0007cafe99b6e9506d8000ba3d12001518fd99192),(4,0x883383183083,0x136db9301a41b4b48c14a23b0536d924500787a74a303577e0004037d5f3004cfa11b6dc2),(4,0x707307107007,0x28be606583588c0089cf9360013d7d92326a97a841b60c130fa0b3004b59f646769f684e),(4,0x717317117017,0x61a9dd1a9e5e3eb4278400294677abb6db688577a3686307a87e3d8005e4fc590d8a),(4,0x737337137037,0x947900a428f4f36c73ceba2a6dcb36cd36d0d807faf212db001999e046c001f8f96),(4,0x777377177077,0x306c1b6c00ab8fdb1000f1ba3043600f6b4a4c36e1d183ec5c7cc00231d19ca85c08cba12d80106afe2)]),(2377288,[(4,0x400300100000,0x4cb5ba1d896af46d855c6df6bc4302460596c007c3a82280038efbb200181df6c520828e6fd4c004135e8e),(4,0x410310110010,0x36d540beb5a8029385849e8e00e5679414f210c5f47ac804eee002b3e101a602c47b626dd2),(4,0x430330130030,0x1437a46c0016afb34e149d3746a60116fb02cc976ba1561319955d42536c6f3bf410fc7412),(4,0x440340140040,0x8002a6fdbba06508680759b440efcd0950085add208103deed982f7d7442c1da),(4,0x401301101001,0x4c2ed038000e79d837047feda341ee86001f7bc4cc378cc07a56502a86d9180385e436e109f9a006),(4,0x411311111011,0x36149f169246dda374f200a007e47b6610d9101040c06c55d851802f3f47a),(4,0x431331131031,0x6d43b46dea405747a0c9bc48ace646652ac008d0d409141b230a8a7b006),(4,0x441341141041,0xca0ccdb45657001bafec3be4292f7240f44003be6c5a690920173f80072dfb844028e7204608238c6e9022),(4,0x403303103003,0x330eb6000963c130c1add7a83ad606a829a67b410103a62787a28c0a37d6026),(4,0x413313113013,0x1b60052c7ec6d82074c35f87bb02b28344db64584700aa34c48db14515ed82),(4,0x433333133033,0x15d7803fdd046c08d8fe82d30b8efc000a6fb40af33383436118fe2f800e2748360005dbe09585f3f4030019a00a),(4,0x443343143043,0xda169b8011b57a0e8a00012fde89001e2f2126079c696a418001c2efc3b076df430622b601f8d803046996002),(4,0x404304104004,0x6c957ebb1a6c0293d43d860dbd460daa6db6f520103be40136c0492d1a26146e9a1a),(4,0x414314114014,0x20063e0f7a6abe1c00f6ef0819c1a178013534036a059a9de8236055b59e8244412d768686ed80010978a),(4,0x434334134034,0x755b1830c4a959a633600d10d8436c001047d9886d8f65b5171350db07cd461b62e),(4,0x444344144044,0x98014507d0a179da2c59802eae8b5394c2e9ccfbb6c11b4543605a30ba32c13b3dda)]),(2475592,[(4,0x400300100000,0x1b60f19ad107e39b04c02e7f2063703f99ed15907b940aa80925b0c941a1b0003187ba),(4,0x410310110010,0x1894c600565b0e8c0a7ffb084d918bdd841e68185ae35cf536d9bf5f3a08c32cbcfdd1763ba8288d92),(4,0x430330130030,0x1b6db76db8461b6e6db969b6000ee2f331bb57005c63d3136203ab23e2c914e866),(4,0x440340140040,0x8000a35f0763af3edca4800332f64a8401f402745246dc0c2a6c0370763ca001133f36),(4,0x401301101001,0x3058dc00b4f280d3686adf708254dbb4851d6001e53621880060b7d5e9b02ef527ff7e4800dc7ee44a9ec1002),(4,0x411311111011,0x5feb009adb126c8000815e2a01df32815042e26a0a92001c26df40d8bc02354f7af4d8001197e96dc2),(4,0x431331131031,0x1b82d7bda01b50172a6fb0c9400c000258f5669b66bb1fc02544d8979b03b2c3a69412047599a5a),(4,0x441341141041,0x808eeef6e4db04e13fa6d85323749f2240f6d1fca0cc71caf605232),(4,0x403303103003,0x1214b648c1abb6c510023c72f95836cd283661f08d41ea),(4,0x413313113013,0x8d801607e26c05fa340446dd181733dab28331fa13992c035a1eed364eb0b69000438e00033afc2),(4,0x433333133033,0x182b8fd00c40f9600151740736db0b57e8669a6023001532f369be2836002537fa),(4,0x443343143043,0xc1c3dfdb248000d79f098260dd1181b6600c234e4d80c3e3a184fdc82b36fcc057afa2a),(4,0x404304104004,0x62309c878b61e256000f934774db253669b2bd7580058e68a6d8a0e44e2e8001db7d0430081a6f8a),(4,0x414314114014,0x1b0078bc0c4ecf58038c064df901186780641e43d26d1a016cb50571860239a696b607e2fa02),(4,0x434334134034,0xdb6301846e869b6dd90055da2218323022e8461609d83a306a95b3a190013fbcde),(4,0x444344144044,0x102321d0c9b729b019b3e8766c913e9e8f480078be8682e2299d029559e8c4c3f166000e35d12e)]),(2359432,[(4,0x900200100000,0x984b9ad987980927db728725e8643095525b61da6c000503f621b0130860003cdbb14c486de00061fa491814471a),(4,0x910210110010,0xa1b607c7fd78b0f44e0005e0bd9306bb80f6c4d936192efd779b00e4d97d26ca02334126462434d86f9e),(4,0x920220120020,0xdb6d918000a9efed140d91786dba24d80028ede6c42404b7219a0100df70015973709b18d98c20b36001b9df4e),(4,0x880280180080,0xa18001f5bf56db6298b467a34598f66de180a8be0002edf14c5fcd6c69822af01004efaa),(4,0x901201101001,0x1b6004d20fb0646e199886f0028e39a10a3af90e9986c015607f0918540eeafea6db6de3c90ee004ce7edca),(4,0x911211111011,0xf67a2f000d359fd66de2827f64335c1f83ba3748db01d3cfb10a808e8e6f16b06c88d9a),(4,0x921221121021,0x36d8a991717f280285f6fd878dc00766af839b00132cf15b6000010b7c3f6c59f3b8002282e90e12299000e8fdf0789a9806bbcd9a),(4,0x881281181081,0x128165d53281b763b6f00c2f8406cc0773800cff9d90144db06f26038aaf7280d880051abe9e81dfac87482c7761002),(4,0x902202102002,0x1b6c15f59f8c85990c1c2188bdb7fb1143f9b228000231f64e80d3479ab2360b0ed6b9ea),(4,0x912212112012,0x26e0cd01a402af83816d9fbb78f444d879968e686c07b84d4059b074f574036d92),(4,0x922222122022,0x60615bc85b4300addd0d50d436cded0a23000049af72439d4e8d936c89fd69d74111ebc01025a6a),(4,0x882282182082,0x860037c9e846014d56f248c000113fb28db166c01524cf25b6c15009178000465f15b421702c7a72),(4,0x707207107007,0xd81bb44fe026dbdb64c1945800985d0a3e7d400018378b92633421b470284e8c9d0e68af0008bdf5991da),(4,0x717217117017,0xc3602e1a8d28562740034c0bd1918183efe15b202661d18e8a2003be7f44db605d8dce4001d87b01c1b3a2a),(4,0x727227127027,0xdb6c56c03a8f6e8a0d8d15c4dd054a3b0d8a6c0083957b7646d84dfeaec5b4db006a86f91802233f4a),(4,0x777277177077,0xc78cb81a36a9000917e0c3d9f304e088d0b7a245496011268e93096a9fb544ace80027f78a)]),(2687112,[(4,0x900200100000,0x4800d62da08804b2fdb221b000b95bf936020f7c001105e89980142b6d0510c00713fe6604f09a0387f7c0124ebda2),(4,0x910210110010,0x133f0010f53d1d180270d804d8059b19f166c0003ddf44d80755edd93e64843e00838ec0b12ef9f2),(4,0x920220120020,0x8dba0e197b44429e00055af35b76d36c003639fe5a3b5b002f09a539b003edefa79b62e),(4,0x880280180080,0x624cb8019738d87381b0a9b6dd3349c85d0e6db6e4d8014f7dea4001bbfea6d80004fe7bbe),(4,0x901201101001,0x5e5d000474f64123180107f30c4d84693f43230594c00a7bc68e97801656c52d802309a0270da357000149f491b96),(4,0x911211111011,0x10181dc005506a02213248000f59e0b600a43cf55065a30019cf941820c00c16fb7e2a18eed0c00281b94000c479f2),(4,0x921221121021,0x464838b800133e9a6c153f00407e668ab5d20036589c26a932e2db219986ed226e078ba3a68d8a),(4,0x881281181081,0xd805f62682c801e77337d00653ed9d5b31291811e1dbe66db78936ca4090559a12),(4,0x902202102002,0xc01b17b530db00034ef44c288b850e6b8069ee34ca02d0379d4b085f746a314061224769b6de2),(4,0x912212112012,0x236c8a0db0a051dd401200c8f0005cba4164044b3fbc43cfd0000cb7d0c0d5b9829e4178354006a0d84ef3ab486),(4,0x922222122022,0x504acfd01d90736c88d918600270f00004c4f5661b0013293d561a3c70006e6d0150c00a09bf936724a700098570a),(4,0x882282182082,0x1001b4f418e84e8c5186e5a0002dff7421b0010617d4c8e3bd41a336097de8fcc1d99f99a),(4,0x707207107007,0xd817f4c5f536d8fb279ba68d897277f43500c75e8a79b6c02252dc2cc18e75085b60b2876503b50d92),(4,0x717217117017,0x193190db220730105300059fa13f481093ba60082b3d4354787b78b00018bf4326c96db6cdc5c0746e10dbc6),(4,0x727227127027,0x1b6d4a0c08234a79336da1b50468c300127de94d92452fa2187dd5b02f36c671c33a21b02b63bdea),(4,0x777277177077,0x6c0587b841610da2410c8db6c5a6db3a6000700bf14db70a222)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(2658440,[(4,0x900200100000,0x24074625fb0d30939c005dba6b3611e92fd9ba06c730afc4db0005a3fd200a7becd1004599fde2c0cf1e02c7a79f6e),(4,0x910210110010,0x2901f8a00048bbbf13851763d863903601207d0026c01e9b47300d03d1aa6032af4fe24a9900250bffc5e),(4,0x920220120020,0x6180b24e826c2ae0bec7261503800469c7de1c80187c9c2e960c1390ce001008ff4c400010177c848ae009fb9c2),(4,0x880280180080,0xdb642015d1e8098465d8336c41b55d86310da41d2608371a3cd91800843f210c00021ff96),(4,0x901201101001,0x2a1dd8376698b8542f60c0018d7e2600725ec25360126bbbe1586e024775b4d8003be791b6de2),(4,0x911211111011,0x293346c2362842020a29c46c000191fb674c2001cfdfd819a32abaa1ce9b00032df33201c42e6c22),(4,0x921221121021,0x1360002d6fe6120bd2076e236e85001c4d3de0cdb686008f9ede336c0011bb0000275fa3142b77daa),(4,0x881281181081,0x63737f0002c17ee8a00737fec5cd812a5bc030daba86c0671fec8ca049b70aa18c9ef9a12),(4,0x902202102002,0x301823c00410f4536de384001156d060862bdc6f7004600036edf065da3802a5fced36cda5f1c02e93c802),(4,0x912212112012,0x407f881ebf9841a688a4c300989f1a4653db001658bf9310dc0fb13f7118cdfe0077d74226c096630003637321f63680017233fee),(4,0x922222122022,0x1802e1f84d8039bc00113f1b9b01b8fcfcd30007fd7e1e435abe0020ce70986dbe72876313721b86),(4,0x882282182082,0x2026b8ba88c01549ac1c90706e3dd1a27d4238601336db186070a70009abc86e9b7c6dc2),(4,0x707207107007,0xda8d4d856684d824c63aa1f7a77d58027f741a21b6d995468008e1a026d8bbbabdca1bdf80f47e000a1473a),(4,0x717217117017,0x62000042bfd08e8069315e74d8024519f1214ec36db3732490643251a798df0001727b136076b957e4c8055e66e),(4,0x727227127027,0x200001e2f81b000e8ff2f51b16773f2815a801678fb6d1100a14600214f12400127af7288600815f6edb68e),(4,0x777277177077,0x402e8342140810b60ec54360907bcbe78000176f9be9be2300605ea4c0503a812c1d002)]),(2429064,[(4,0x900200100000,0x6db605d1bbc2ec1c5f99a6da26030075455a226c00c07a85ad81ba4f6f536c002991fa36001127b66),(4,0x910210110010,0x1300457af508e1c860002087c320096efe86c044160fb73641ce6df2b3004a36fb4d83d0c38fc8c54c83fdfa),(4,0x920220120020,0x8dbe5400966d8b4c388731186cdcc227f801125f010003363e90551b0000683e22007dbdc822),(4,0x880280180080,0xd8c7abfdfd47f4db3489cea0c420006657d510c1fafcdb080e87c0009b27a32ce3cdc9b56),(4,0x901201101001,0xc46df726c0b546bea9b6e4c015834869b536c84c5f00047d6809b21c71d04480dba),(4,0x911211111011,0x892690d5e17b6003f1e0000fb7e1200100df5300971ed828b9ebc004bbd8b10c2b552afe52ead40166af3f03200024ab7c2),(4,0x921221121021,0x906c042779fc0d80449ef5e6db709cc2312e9e84a8145d8f50d47a051763c69b46676c002a74cc31981b3c5a8fba12),(4,0x881281181081,0xc0209fb368c58f7fa8353283749b6007e9cc2c55073729b6c003663f2540e561fc842),(4,0x902202102002,0x46dc06726ee832860054ebe89b6a46aee510f3000c487f488001ec5ee2300050beed9b6374b21d0460ab5c812),(4,0x912212112012,0x11b26c50d2e62c95db80aa8c07c48e680a1b6bb126db64d9193b6c00028df551ab5b1e846),(4,0x922222122022,0x50c71d42a68ad400617f3e9232eaaf5a811b67f8630022fe5dc988e86c006123614449fae443008459cf1440bcbb437b06),(4,0x882282182082,0xc18d9ce82e5d864943686d80321deecd8d1ca8fd1a81139d40d36db6a709046579022),(4,0x707207107007,0x1025af3366fd20bd41d0af21b00239b7dd18002837f8c0207f629b00c0ecc01a1b3aa29682e),(4,0x717217117017,0xc0158ce000837992db04c4c5d6f1ef7a69b071e8d4113662e29b996c04b6def523000311f211a56),(4,0x727227127027,0xa0c023af6a166c24ee7ee6141bd4ec1f04c86f110008617e941801039e4b41b6ca11b27376),(4,0x777277177077,0x23000d77000099bc5201a7fd9391c3801181ee4400724b4868436b61a918638c2ea00f90438ed410d8042173d8a)]),(2527368,[(4,0x500200100000,0x20023f7b03179e8e9341d473c85060d360a527c00098abcdb03556002cfe9665ed990df2200203e56),(4,0x510210110010,0x10c02d6b61db20fb600209e84cc0cb7c01a1fd7f5b0212f66cd91c8d83d80d7999b60000cfbecb6c00043ffee),(4,0x520220120020,0x21c8a7000e95cddb06f30d1926db14515a0000963c136e4db0063feff11826e6da2),(4,0x550250150050,0x10f97190c5b6db24b939000f77f64ed6e3a73749802aa37c8802e6d4f789181c0980035dc8702024957dd2),(4,0x501201101001,0x200024ef47062fd40d24c33137b6986c4acd5d0a8a00008d8f81b6c05a8f648c180164fb64d3a),(4,0x511211111011,0x36c09143dbb61b6693736bdb2746ea6d8004da7d287d700620e609812e3dda80e9fe6d92),(4,0x521221121021,0x14039c2e2086e936db64d3281880ef8fad9b0213a3ef1ed977eb7c80a86003bff3edd264f800176fea),(4,0x551251151051,0x1a66656c8e001cd76010f93d81fc40df950db84d8072263dcb37e00396f639cdb6000b69f6c560133fb56),(4,0x502202102002,0x11806c0d0d6dc2302d0ec126db0005a93fcc8c92601b738001fb779b00d44c609539a792135ca0f58112780041b7eae),(4,0x512212112012,0x3017d29bf2db62f91809991d14986dba98003121e02004e6fb14db0000aaffcdb02fe34e8e6),(4,0x522222122022,0x1b724000b03f9b20197fa1e8641d71de0006c0d1128000afbf9140000f5d7ca10dc186dea),(4,0x552252152052,0x136da1b6c9173f001e7e8846d8003c97e6a004f75e0a31aeb5007cd80004c2f6668044e260022fec0a),(4,0x505205105005,0x1b7c918ea93e864d4f90d8adb81214dc000249d393238624e799a4dfb185cd1aa),(4,0x515215115015,0x505038b2346c617bb21ca501a111d43c80531169cc46de981549fb25418001114fca41808ce99e4e),(4,0x525225125025,0x408285a86ba1b4690d414711b600c841f93280142e60ed234b9da5600e7ccea3600ebdc000773a0a),(4,0x555255155055,0x1b00cd1e9af201fff91e084e1e02972ec20803fa7da33027e7db9b6dc3118019d1fc4d04511ba3c6)]),(2629768,[(4,0x900200100000,0x9b626c1643e6ec4360001361fc694c1773e4d8018173091868a6000dbfda930000545f72e),(4,0x910210110010,0x208e0203e55b0cddee8c930b47ec005702d41165307600713ce3736db1314064a29a026db03001d2fca),(4,0x920220120020,0xba34000d7bfc3846dc018374b30a497001ebae837c7024a1911b6c9e6d8000220f936c397858000a9fa5a),(4,0x880280180080,0x1b00185ffc48115e36055a2c08e8510c4a3cf00047ab4a720041eec0b736c6ecb0dd834db1362192),(4,0x901201101001,0x36db8500922180013df405436e20862810300dcb0df09830146dd2dcc300561f1fec87431a8d11f62),(4,0x911211111011,0x140061f6c2a2015aa7000263cc1d88002a570000607e86db176c01b57b0576dbc536098a0afe336dd2),(4,0x921221121021,0x6d90ccb2001241eda26db6c1a1801ba7ed5c2004da1fe2601ef7c6c518e636d80538e303a),(4,0x881281181081,0x28002056c7d8249cc1b72fc8db60e436dfa23e3c05f158fe462285cdf3c21b06d92),(4,0x902202102002,0x183095a821400851f0000d77c91836000d4b1e4732ca5812f4b930261a572b40fc2ffef1193de000443ec0d83e33d842),(4,0x912212112012,0x9b0000947c9c5b3a6310c1211e8c9634047dfb0eab46f550682c84e849b165f9e8036823ff5ff1a),(4,0x922222122022,0x1300813dd886003363d9aa01f47f42301086da076988209a78835a9661c9b002b770000d3dcced935b6c001206a04e),(4,0x882282182082,0x6007ebd82d3e736c005aad7d961b74e62f66e0018369261678e003dc790748c036e7dd2d9e096),(4,0x707207107007,0x4dbc5a079298e241fe23745007e1ced11a340a0148d39b021770fea2065802a061012),(4,0x717217117017,0x20ddfc8666008c7dd3cdb6d47dba000e5c5f060c0c8c181ee30ff5c01e36c3a201042bd991bb6),(4,0x727227127027,0x26e96c03093a21e6c062970003407234029ee004818404999ddb46e0c050708f26230003ae3c0c127dc00487f46a),(4,0x777277177077,0x23c25ae3d16a020ce688a0d89b6c18d58f9d36dd149f36d598302e4310c1805035cfdbe)]),(2400392,[(4,0x900200100000,0x4156a0c9ecea0c5180fc000638ff9e9b6c0400680300017d5a4a6c13b2be0000daafe2264e629806607d260be4c6036),(4,0x910210110010,0x10300308d20689e6e19b0a026743130d0a414fcc1e94143f10002dff3d9c8f5cc8818033c000ea1fbe6),(4,0x920220120020,0x6d92c15719a1b30ecb6c13b6d80cde96969817578004c117eada0d520d252800a074a5b00032e7d2),(4,0x880280180080,0x601599f78600e08686981d370016b722db68ffcdfa0136db2860088ede89b6c004283f440909da3a),(4,0x901201101001,0x11b000a415ff6c1031c00169ec4221b766b161ed7c008d3f410005bfed54c32f0cea022004520fb6),(4,0x911211111011,0x364b301f32c00c4261035791f361616e60f19bc092b8da41b6e91b60008e53c040e70d1b2),(4,0x921221121021,0xd800266f13600871bc51af360401174be628bb8023bf7281c7e00b57407230028bb1f16220b810c2b4f95b6db36),(4,0x881281181081,0x64173c0068d78a60606516001c2745241368b8c430022d7f266369ee0018af4018c2b9fb72e6c00483f60606f1a812),(4,0x902202102002,0x11e1b6c988d946987ce94344ea0c00036b3f924cd84b3ba00008227f221b2080553b98a),(4,0x912212112012,0x6d8143b4fecd8092bccc8d8003077dc1b6dda60c11e002930f418669b600c0f7fd187aa5edb2),(4,0x922222122022,0x30527e0020bf7aa1d3e0103e90126db036f0478fed20949ba501e4001d847f64d80c7147e4b337d783daa),(4,0x882282182082,0xa0d97c0573b0a11b26db0131013f510c0009c9f14db646c1189ddaa00a5eb3f630009d7479a),(4,0x707207107007,0xd801fd3e0a00f257d82281b74b00805940c8c004a171e2ac0d911b66c1b002c1f792),(4,0x717217117017,0x3732d4b9cba2590dda621bc31200f00201da8526d18458d19bc22ed19240089ffc9b6000287fc2),(4,0x727227127027,0x21b01eeab2805436c111dadb1d26e2ed4d0001df5f2236dca37cf3000449fe6d895e23d876),(4,0x777277177077,0x31eb33a20c82e10c00ea979182e4f648a0d80011a5ea300145e001097526005b0ffaa18005003fce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(2670728,[(4,0x400200100000,0xdafa0cb4e3600cd8c000c60ed5200725e424c38f0085dc866e80619e74ad02f27ce804d0608cc0bd82a41b16c994ec32),(4,0x410210110010,0x860012fde26c65634361dccb28b80084167d32002357dca4278e009e277dce1abcd800ac5bb06cc2803800a5f63cc80003607a2),(4,0x420220120020,0xd80a978006a38000350e336001053e5e5348c015bde76c1032b84028400056ffe86db266c000128fd26c501a),(4,0x440240140040,0x300d5ef0086c0013e17da2200008a2f210010f46fc6601237d829242d400080c0f958611b06d1b6d92),(4,0x401201101001,0xcd9e01f49c22a2f80e5fffb466d80519b7f36c07936000f47d14f98be8dbf301f8d60444350e21b606bf07d8a),(4,0x411211111011,0xf9f906f48c1b78de86c8d913153eb3fd0e8840bd3a53a450281261c43005abe7e6d82),(4,0x421221121021,0x906c000bb1f26c29b360042f5d8d4568380468b30a36db671d2cdbc2667f87ad25303abbf669b04b70fa02),(4,0x441241141041,0x1000184b78bb645d04334f447e80a63a83a66db666c58a3e6102266571e0035f7e4c1002),(4,0x402202102002,0x382bed38004c9ed107b5cc000eb7f2f260017bbe8db62e9b6c0d8875634150382bd00407eef3b6),(4,0x412212112012,0xd805fa3d8a808317314d802630f90d47650122876d40005fc4f736013e9742350d800defc1e21a2),(4,0x422222122022,0x2606593261b1cb6db3447421b64a1c677000ba321b676c001b7bc536d8606b08f79b6dabe),(4,0x442242142042,0x1407cf4f41b343a6d74649b600e5dca67489b0fd3600925f4166db66a040fb9f9180a3b6c02),(4,0x404204104004,0x6d800ae2f10b01e2506de11b0881a6a0c9866cbc0035f741304c1b940fd88c00121afd18ca098007b3e96),(4,0x414214114014,0x807ade36810345a31450481086dfbcc00647a8121327c80a6c2d5a7c48947db70e),(4,0x424224124024,0x36d8025a30001a2763040316700193b9034c0f4010d8003b13c536002d2fcc20001a45fdbd36310dca),(4,0x444244144044,0x36db86c030c7b60cd80324dff88db75306dffbf7706db26455d0e160498ee001127a81a)]),(2441352,[(4,0x400200100000,0x905c649b9d918004ef6fc4cc08f2e684f6d17d83bb029827ef6000e9fd564723cac43070016cbe48005fd78a),(4,0x410210110010,0x5000010bbeeb30c130101fc000110fa36daa80088b90b6800120fe10eede8dfa6039ab600163f52),(4,0x420220120020,0x12ef2141a5050f26027c034c32ac07364d80080fcdd0001044684cd93a4ca977be6119f6f432),(4,0x440240140040,0x86c1bacfedb98a0160800bfd7128d8036fbd05a6c1e926ffa1b615c3cf9bad81e27b000196ec68a5f800fcef56),(4,0x401201101001,0x10c16c9956c21f6df3370bb9d0dabb6d9240111c07d36c7a068fa328616ad1b9a61c653bf2026),(4,0x411211111011,0xd809460af77b028e7b609ee804adcc005e6ec618439ff4b34251caf0000d734f4860515e37e5110ec00208e000351ec20dba01b94fe84e),(4,0x421221121021,0x36d8196780063bffb5b064b968c880034da7bb8437cb0d80ca9834366c06b03451fed1da),(4,0x441241141041,0x36db90093ee98810213f8b0e75b6c67fb14f5ad06d80cfa15f0b6c520018a7bfe3ced1bc6),(4,0x402202102002,0x130b00f87475600444b80011173bf2803b9f0152afbc8400b34cc250def6345da780005f4f066002f2e806c99ef3f432),(4,0x412212112012,0x602e40f2089800aef7b26db3fbc17fa50c1a36b6eb74a601f6721a9b4304fe834e63dbd8001a8e8c160b11ed8a),(4,0x422222122022,0x300c77edb88600dd3d152c1b250d8df041e74d812479831736d8a4566d4091567e03ca7d78a),(4,0x442242142042,0x8673983218001df3e911801fcf7cb6c2161ea00c436e813bf9efa3908ebec010200065af62e635ec98004a634d6),(4,0x404204104004,0x30c078028ad0913c798000cd5fb48c0358bbf94dba36fd0004113c8c145f35420c6a9aa),(4,0x414214114014,0x604b8f6dc302e0122f32482922cc302aecc1823a5e6e9ba187d130008f45b08f9b60000fd7d4d8002147d2),(4,0x424224124024,0x30ad57355a4011836e10037cf8000665ea9987aa30004087e4cc3001091edcdc7865b5743a),(4,0x444244144044,0x50372200b019bdea60a234763a5601e2f3a4d809c89d3936c005a09f47b41a836cbe2959f62)]),(2539656,[]),(2654856,[(4,0x900200100000,0x9b1314eae60f59819eafb266d8bd8944002cda1f448db14d8026d8fbd360033b27b36),(4,0x910210110010,0x3720b0dc001083d004c00b7bd0a97979a8c36f19b78080fd800a61ef9a6004ce7ee61c0915ef3a),(4,0x920220120020,0x1a70e62804d9fa0d8a237a40a37506a9b0029485e4b6db7acc2c0d436d8a),(4,0x880280180080,0x180593ef0dc2a63ee889a7cd500a4db2805c40f0b3000cd1c2034c006edf06a1b070c9dec1ddb2d2f4fd1ea),(4,0x901201101001,0x14005d6fdd3300114bcd238720006d5bc560069a7fa55f74005b9ac000230780c3093491d099b45deb5d1ea8600331fca),(4,0x911211111011,0x183d7ba49b6d526da9b5003ece26c1b8873f001c7fb030939da6c0acc067a1b019c175016),(4,0x921221121021,0x1018db992e8059c7fd014e81a0a91a87a800213f24d8b1bf001eeec28c3066d0af4979eadd0255d37c2016),(4,0x881281181081,0x1b606e1ca6884bd9002727ad4836e200107fa39100057e5f46500b51cfe83de6d8e0ee5f50d2031ce0028ae806),(4,0x902202102002,0x23731905aeb50a5b6ae36ce6001294bd9314fd0000a1fe493240b5dc000618bf0984087ac12b6da2),(4,0x912212112012,0x1b0034ffb136e5a860003e33f81d1f28000657d1e4cc04e7ec69a6d8b301f06fb72c07a7f000e3578a),(4,0x922222122022,0x9c790002782fc1bc5f6ab9b54833a00ebeb3026c0774fdda3003b5047c16291bf8d200545f6045035c0013fdbe8e),(4,0x882282182082,0x96fc06f9e421607dd8e8547e190033f50f819e720db7891ba483c2a47fd0c9856cd0004ad6f04db76),(4,0x707207107007,0x417f7c058a87f476d8230002767b458fe339829810deb946083d868c000518e371dc0e78180793967b76),(4,0x717217117017,0x1b6db96a00907c839420020870886e594378e41f8ff660c0036c47a3f236c888ec3d146d9a),(4,0x727227127027,0x4d99b6c1941b7eedb64cdb6002a2a7826d8009c2bfa986c5c017bb000167f39b6d82),(4,0x777277177077,0x36c071cfc0002a8e45364c8c1cb2e9a60b963d498065e60005e7d871b002a176089c26551fc1d00da5d4af3c6)]),(2425480,[(4,0x900200100000,0x46462c359829433410000419f866d814ba6730a4db649692b08194dbb1efbe4316),(4,0x910210110010,0x10d801abbf05b680fc15e36014db626c02a3fd9a4c0b4778026874c7368c129bce8a8063da4a),(4,0x920220120020,0xdb1f14fcc198713e815081edc002def9d184300e80b6c1607e60b58942c0c5becea241b56),(4,0x880280180080,0x483c86d5886c17ceafa226db25b6c0932f4b4d2020ce87ee6db6c8600c7ee96),(4,0x901201101001,0x6d82d814e3d0a90a768e0db6002540fc4d80ef6bc809b00ddbb16a6c32e918000a23630306d8a),(4,0x911211111011,0x675c8000429f4303c0afba4362e42073100731b6087443b10d30013607ea0014c3c19b50b61c002949d414a1ca),(4,0x921221121021,0x2600c024fc2a18669bf0001b0bad4001fef2196f01515cafa326db9210b982dffbe8d5b077d64368e436d8a),(4,0x881281181081,0x26c8cc0b8000e87d00f5d1d800808d98626d2ad5dd10611dd7a90da7b0029d74314c561a6001026d19181855e0008d47d2),(4,0x902202102002,0x4d91b88abdb448c59bdbe9aed8d0567366cb0321d368bd4c01ed5b62510c2fce73188600022b78a),(4,0x912212112012,0x219b45d53a31d0db629b60ad49db14b3049b6c02207372e104a21801d2de000047fe4900106dec02),(4,0x922222122022,0x401fbb800949a80a208f3042005fbc4603227b045c9e800f821e8c4027dbc0010669a9b00069dfedcf64d174f426),(4,0x882282182082,0x97c700a75e61c9b19d1f9f90648bb20002185ec9e60002c9f164a0240cd80017d5b0a402cb7f00008a5a0bf302a38d34db666ccc4f40a),(4,0x707207107007,0x9894d7fc00061dfc936d007fcec53e30601999800117741189fb7000edb4f4db64600c516c72339643418600115ff92),(4,0x717217117017,0xd89e4bc6030e59cdd30612c800009fbdd10d67460c21c9b270a27a7a10dd2cc42),(4,0x727227127027,0x8c009d27e4601ec18001b37422a019fe8ccd806f9e9711b669b4751ce41911970ac7c86c00251f16),(4,0x777277177077,0x109f95800c079829823a8f6e9b3861db00006989f8c926e9cdb60358fdc43ce4e6a92026b49a3d3227fe40004748f97e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2523784,[(4,0x500200100000,0xef4700053af3230011a7b94c14dfa1c9b6fd3766cb534af7ca438aec08ff68c3d63f6b01a),(4,0x510210110010,0x1a8666db981de75740661f90e0db9440d82d8536db949b196e347449b6dca),(4,0x520220120020,0x1b02b9e360c46c918600482fe95002d3fe40d3600d71efc4db14a0db51433804a3a3a),(4,0x550250150050,0x26db545387c0123df4350d8cff0ee70c1b64c1db74300c142317f360d5b8990dd2),(4,0x501201101001,0x8602a4075002364307c3462a7cd00d103800097b9d36000acebcdd063d086c4d8850b73a),(4,0x511211111011,0x6dba5b42f42b404c04b598000e09ccedbc4c7a45e72a6d9a65000195bfb10c01603f8a),(4,0x521221121021,0x36c279efc84be6007ddf6dd30de053560085ba56db25b600041dbd16da181385fc832),(4,0x551251151051,0x1b8e6db1974a921ac1d2b0098fd26db34db6c5b6003e8fb84c0cf61941ae6306b0f5064e),(4,0x502202102002,0x21b60001003eaa00503cc1afd217f4760012cee631aeff30421800bc1dedd480004d1fe48c05a1ad3cdb6dfa),(4,0x512212112012,0x2372d82868e442bb71de98001a9fcd930002e27eaa1a26db24d2c5f90da118e101a81a),(4,0x522222122022,0x4d84313adb1446c526001747b8a0db74c361e9efad3cdb6f126db6360460380027a7a52),(4,0x552252152052,0x6001e42f02074f3a530aabfce96090174313d9cd0278700529841c92000533d1c60c0294f6e9e),(4,0x505205105005,0xb54e000374fc410370cf33ce6e85b6c30f7d84028a0c017568e8a207cdfbf3383b26db2),(4,0x515215115015,0x310701534b5fcaa0dc8329d327e1791f08c11457000c0b5f26db67e70ca94f372b9ec3a),(4,0x525225125025,0x1b029a3c0006d3c801b009217fe89b00912f94db00418e3f9f1757007c360003e6e24c01053000e9f00004a3a03f11c18151dbc81a),(4,0x555255155055,0x34f950be8d9a8210cd0e434a1b46d000dd1cf2583bb7462fe408f7c00b2d80003fbc46d827008f4a)]),(2626184,[(4,0x900200100000,0x364430407e8f9236c0eb8b3d80183e2fd8a04c99cc14600490bfdd430234f3000069ddacd0b0e3e98e),(4,0x910210110010,0x100b46db9b602de857b350c01b57c0005aa1f6681b6cd9815719b0eb06c6f0092de7f95836d993dd7472),(4,0x920220120020,0x1b011013c0003bcd41d200792f0f87204dec06b0ce8d086e8ae62f3a09702f0690cc000e2af68e61e1acd018db0358cb3426),(4,0x880280180080,0x186974d116c0c8009857b866dba200118730c4db0222cf62cd0120b0363de6c00c349e29349a356),(4,0x901201101001,0x26d877f219400964fa1a71ae8dcd99b384ea368cc806ae5ff60ad5e65555cfa021a574000607ec1f6f0008ffd92),(4,0x911211111011,0x363b10c004cfa858c36c58b4f98a0e0c1646b982b318008b1ee7360002904f24a00b01dbf7ccc15cddc81020b981a22),(4,0x921221121021,0x50d051e73ed854800ecb7b70900de70b6c4e807d411236c4755a00042778a6db68b6ce6fc97e36),(4,0x881281181081,0xd80420d802c0d80c3e3b189b2579a682804bc3df384fbd8000a2bde9b6dcbb18ecfa3d43503e3fcdd19a),(4,0x902202102002,0x36c1bc47903bcc113ee001e2fc84b11b0000c56f6ef2f4fc00869a7298026887e6615327dba788c002627a1851bf0010272a),(4,0x912212112012,0x8d19b654101d6aae00018361009b60a8c9f95a415ff1f3bb0b93a37088647300288f78e),(4,0x922222122022,0x286004707d0db648d16f95b162002db8fba49b15884ef001279ec90025073c987307a1ca),(4,0x882282182082,0x28620875e003ca6a0688de8260e6ee581b001e90be4c08fdc0037264394db3360742d80017e9a32),(4,0x707207107007,0x11801f7b7f0641a753e6a9b00483de4d80e5374028113f002cfd2928c6c334da531cb8e005e53416),(4,0x717217117017,0x18301281c3e8d056dcb0006d5f48710002f4bedc34b6a0c001a347b24d16c0058fe4e98000d77fdba11b20c011147a81a),(4,0x727227127027,0xdb66788548740348133818013b472b9b60017a5e2cd376291b400139d3c12883d980ba1521b4b47f4e66),(4,0x777277177077,0x1b608567fe776db62c5ed9edb348048ae8d99b0d9cd81f3980d4361838fee8002443f46db6c9e)]),(2396808,[(4,0x900200100000,0xc00c3f240d6400413be093676c016b6c6b30078d74c50c025aa6a06c40a4218009a2d108d80c6147f76),(4,0x910210110010,0x10828b4c680b0615bb14c7cdcd806a40f22c1a4092862103f300020df6ccc0b3fde30e25e0004dfcf86),(4,0x920220120020,0x3050e3db5bd8010f4d435936d99b600482fc71e2fd8000ab6fc8d8014ac3dca588ed00076b47f3e40097ef00010a7436),(4,0x880280180080,0x5f5601675cd503215d01e6c19aebd1a246c0016f7c593007dde8100f45b5044c94688834bec42),(4,0x901201101001,0xc091f1b086d93f74969c86b9a3624fff30282c2fa02d00545e00043fb841b23b4d9d679d860000679ec60b15ac06e),(4,0x911211111011,0x303ac6c523591c00599daf12d798a039bc874e6c08972f6033ae01ab74370933708181caafbc436daa),(4,0x921221121021,0x6c0906d841ca62605d1cf126009ccbf03606e3dd25364e4ca7bc0404d89600016ff44a60020572181851ed826),(4,0x881281181081,0x143000f07e0607e79ef5e184dcfd4021fde00027be84e6c2348f38130bdde04640effaf100542fc001702763940cc62),(4,0x902202102002,0x1b0007463c1e131fdb24800badbd9220002c8bc118301acdce232a6c6001faec126f4003e7035090f0ba0005307dbb6),(4,0x912212112012,0x1d57002dbe866cee99eec4c80bb001faf12db60919b6002949c860c185f366b6266348d401114ee73358e0036ce836),(4,0x922222122022,0x1c5dfe1660c4836c1236cd81edc71a130b200025dfe11b6d9e689244a399182f49f000501dc0e),(4,0x882282182082,0x2600196ffb304009a41e9b6daa30d8a00b03c0009c7d0090045cf2fc4c000474f66),(4,0x707207107007,0x6d543a9f20843bfc02669a12db105df7ec34a65d000851f3462530026b1fe368360b10d4e92600557a22),(4,0x717217117017,0x362000199cfbb76db6db7444fe0b713ec16d811c19d0d501273ee5300259bc534c8db6d9a),(4,0x727227127027,0x360001b4f81b28a00e00020de4052002fdcc08241e8dbb32307d360917b4016987d29400cab762),(4,0x777277177077,0x8d43136c33287c80b583680677af989a336db232326401ee6a78a6c04c07bed1e)]),(2368136,[(4,0x900200100000,0x308e60040fd2c80323cc1d26d809d9edb6c5002f93f7aa6067ccdf030283da84a6d80028277ab2346e),(4,0x910210110010,0x8c07ab688b0c001c77f19b60118e600016b76adb003daff68a00147060002b669c400af8bdd22405d0d9d0218a),(4,0x920220120020,0xc05ada80a6001c97f19e2826180042fb0818900007969f498601200d7e2b6006b43f84806b081e06d82),(4,0x880280180080,0x1a41809539b46900474f6c5602f9ffb8461800e35bd9a78f330000129bc44fd90d92),(4,0x901201101001,0x2809a3e002e5ee0e320260cccf6de1d018108e7688600295f7f236f0655c380006d571b300685ed998234b001ed772),(4,0x911211111011,0x362ba3fc864b602d5f000ed1da980c32790d0cef5e000ea3b9173e045db0edb6c94023d81440078b91f844316),(4,0x921221121021,0xdb6ce8035de7641ee4002a3b7e0494004db08d3850f9ad08db6da3ca180040cdf930af73a),(4,0x881281181081,0x360531f6e480ca4d1bb88003097c9b609b12000f779b16601b4bfb0050832b439aa),(4,0x902202102002,0x18059fe75a1b4a86000542d40534001b19fb566daa58360016babcdc103052ead1fa4408e9e103330656958002d7b476),(4,0x912212112012,0x8c0c2fa3348db04506d898de8f9ed628dd180009fff430bcf00b979819675e0c0064dd126d869a84ec32),(4,0x922222122022,0x61b64b6005effb2660252bec34db1480c8539ef50b2b0085b9ba201f0f44a4012fd70006bbfa42),(4,0x882282182082,0x50c00cb9ed4db06bc916501b2007f097dcd87098dee894d8118dd66dba50f17c00b9330208023f0e66),(4,0x707207107007,0x1114365e8f0c1f8f6d9200ce1bf60100036ff6a981a87b6d8c2b55cdd9b6d8c1a0f802c99feae),(4,0x717217117017,0x6c0c6bf5054db2f2a42fa5368cc8fa6e8f3006cd80028dd0d3640862260009db6105bc907a001eee82cdb220b5c860e),(4,0x727227127027,0xdbfc8aa8cdec4456f906cd18636b417494dba6342c86fd236c945afc6008eb3c20c7c4b07a1a),(4,0x777277177077,0x61a0dcc09044fc0149f3a4920e261b01607e8094db047477fe190005d3df69b6112fe002029a53940db06b28b9a22)]),(2638472,[(4,0x400200100000,0x26d80ce5b0c0c6863a52313504860cd021b400019e3f1edb475fe57acd47a),(4,0x410210110010,0xd3b21b14113ac00c2ad0d2d0bc015cda356f0aa02ed01a817d5d868baed3de81341cc0d31863de000298faa),(4,0x420220120020,0x68fe00085cfbe5300c25e7c3d852fc86997483219a6c03011e758a25e8c5f2aec802547c000f67ac006d63e5d774a),(4,0x440240140040,0x1a13b79c86d1e0117f4688436d1a01ccf9be5362da5eab4236000dfc7d83e6d80078be4b487d9a872),(4,0x401201101001,0x10001b57ccd30536003f23ed300cab68a843686c19e87f7da85efb46810dd2),(4,0x411211111011,0x63297c86d5b6f5304fde00b4ddea2165e62b14cbc0003d5bd9e430035b13c9e608799c20736c004fffb2),(4,0x421221121021,0x366e68c9a13d606c90048bfda8c3f803407e8891b330c25c0001427e5301bf78007d2f9b6db6d9a),(4,0x441241141041,0xd92ad42e886d841027bf5b6d0466a000213be107b44c0026cba0b306110ec1148364e),(4,0x402202102002,0x6a398311006b39ef5f9b2514f3d1c1036d9985b3e00d17e4356b9f0000a23d59b00710e6286d9a),(4,0x412212112012,0xe0ca356608aad6a0098e8bb00175746b688a8f3001c7f747420026d308213b6fe6c910dbf09ad90dda),(4,0x422222122022,0x131046032405320b5610368860c03ecf402db3d1cba61fd6f00582640070bfbe0f147bc8e7054365e56),(4,0x442242142042,0x100f6c0f64480afe2e6dd4007edfe050fd36c8c2ede7e9300220fc9839e7d92),(4,0x404204104004,0xc0b29a5187e6680cc864cef772186c1ef0c7b353808ae3ad2084db2534db6bc000e59a83b6675e86ee),(4,0x414214114014,0xd5ce006d1e84b6480518604a5cdd01bc0d278e824db0013afa0823542f7601493a0109d760002ffcf8a),(4,0x424224124024,0x305551a514180c89800311d15362f3dfec10db7cb6c00591f630201ff6ecc5031b032b0b000cd9ec3a),(4,0x444244144044,0xdb6c0018d7e6e6c20ec6ae844506e5b00dfbe629400b10bea48c001418fb53a05e563c6826dbb6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(2409096,[(4,0x400200100000,0xc9167d4d0f1ea0cd9befcd014bfb00098fe1c406283a3886dd583580371d60686a41f376e),(4,0x410210110010,0x36c520c046c868c9901b03ad362d9ec8cee00218399b06a7fa0e4c0abff6f08c6e416000b57436),(4,0x420220120020,0x89f42543001727d5f30430fefcd80591f6e88a5a3736a9014630015474135234e901a),(4,0x440240140040,0x85bc0785f41d217780155f4ad818eba2ae0d801712ff4817d2c00649d086e378c4f43053036dc8003727aa),(4,0x401201101001,0x11ff00a62cea798004767f9650db233e1bca0649fff007d1e4114009dafdf3c82b4ffb642306),(4,0x411211111011,0x500405eed64360004c1f689eba8305021b0f5b2836c11183fdc62f7d80372300007d3a1bf18c0bd9ff444d802491ffa),(4,0x421221121021,0x1b6000c25eac4003e87982b0d43009d7466370fe80016353f5211e2b800afcb9b29cbe71bfeef3418001489fda),(4,0x441241141041,0x141b05bda0d6003603214e80c9b0007bdfc98a68600a9edd00936033563dd947321bc7b289e600c06fad5051dfb000e99ec5a),(4,0x402202102002,0x10023be0003fbde46c001a2df0e61b6c643e10000704f37100089be250d80019e7d39b0028d5df8b027ed1aa),(4,0x412212112012,0xd9d785bb4c0be79ca6db6e6c00593d688603186e45b6a91b6d1b081f80002d5fb2),(4,0x422222122022,0xb000aa66fe0414faf61562531eda1300f272f34d87a90d8048005954f84db68a3619816ef21aa),(4,0x442242142042,0x1d01b011b6a98470ef20cd32810ad81798a427c6d800ba83d936dfb50c002008f82),(4,0x404204104004,0xc1c1b6dba4c6e93002def19b05170dba22401042e8e40815f73cd300b4e5c260539f376),(4,0x414214114014,0x18725ad852600187dfe9400861fb0f59036ec3261debe706ce218f7238572c86418d9d0c000bd07a2),(4,0x424224124024,0x118b4c02c9cff91a03ac00005f3f246a9a026d5cdb604d6d0e3769e4d4182),(4,0x444244144044,0x11ecb9b6daac30c5d86ea6db432374d802b37a08de31acf90000e6be456e1c01343ed012)]),(2507400,[(4,0x400200100000,0x618d69ee0db6000c6ffe131cb5c0039a47c02182b74be90222324a1b336db0727975e4040008d63daa),(4,0x410210110010,0xd82e85ffb05033a3f8001bdfb29b00428ec4a9b6b2625e795cdb64bd91e417ba099b010f77fc56d90399f18000963426),(4,0x420220120020,0xdb13ae8e60db65d8e439db6cc23067620db6aa41801ba70834450b002dfe579418feff3812003c17db2),(4,0x440240140040,0x6004ccb0008d8e906c0497c00251e854d814714fcc8db3e6cffb5300708f98c0b7f21823320e972012d0da42),(4,0x401201101001,0x36001b56f536dbd42baf00907d08ca0db22302fbf130000665c0c80abef4323029edb126c0696ba12),(4,0x411211111011,0x30c99e411900261ba1534d4d13ce9f00066d74a6c5ee6bd1c042316c35d8966d8aed651a80a800647ffe2),(4,0x421221121021,0x2063ffc20d708fdda067410c2f000492f930f00d1b266d800306f53233446001043d0802891f92),(4,0x441241141041,0x6c00b423fd9b6c841fd269acd81953b8080eb8f0002217dd50c90205f4206e9fb6c1cc08ff540036daa),(4,0x402202102002,0xdb153749204535abcf4418176a7604a040d7e536c14e507d06b36c35301ed43cc429d80185f635e),(4,0x412212112012,0x1c7fc05652b6216c0006defd7367baf68f16c0743fdba906dd0c00aa0c0039d6c0a63358e9063358f4a),(4,0x422222122022,0x62047b000b206829ec7bb6f00013f69e88659adbe95010263b148300320f6066e82d2b8e862001a0cff1006fba7f92),(4,0x442242142042,0x805eaf444cc0a4fe4ed0133603840661a8c1b74c18c1cd1661c220642b618a80b6dee56),(4,0x404204104004,0x1001079ec4081b0000595eca640ffb989b000779ec9b72db86a851c000d27743e6c0269f4050d87463e001928f3a),(4,0x414214114014,0x5eeec192688e013ffd494307d0bf29b0063f5f8313f3cc00608f6463c01d800001727c3c9801c3b6308e9c80d0f31c832),(4,0x424224124024,0x1007fb27dd36384662d0d9364b0084b417360011613dd28370f900833b0d80143af86),(4,0x444244144044,0x43742f05d02c4360842cfd1acd800245f5726d91802f29e0004457bb7991723800017278be8480e184762)]),(2622600,[(4,0x900200100000,0x10f96db230c001183e42bce8e5236cb08eef50136dda3ad3012479c18183be0027dfb56),(4,0x910210110010,0x6c187f82016e3e84db39b0236e00230f0990d74b825e60773c8052c69a1b21b6c000341be4cdb41f496000368384dc809ff3b000e334e07e),(4,0x920220120020,0x36011e477b9945d9ed11cf99830495fb0d927b3bd826000c6e388db29f3f37950860101c77e4d06dca),(4,0x880280180080,0x1372510145e9d0d1848db6c3d1fdfa0111b336ca009b6001643f0489ce00f29cc14e),(4,0x901201101001,0x460065dd8543391c7fbd621b6f0c21f0e86421b230c007cafc908000131f939000c07c6e),(4,0x911211111011,0x140d8ad5b5f8d200058b1faa6004437cd6c000f3fdd221b6d99b00012fcf948d80169dfe44001eb7da2),(4,0x921221121021,0x83fa0116af456c169cb414d8da82771b6ed2600183ec00002f3f366e6e6d1cc25d9c003d0f41975f98006df980a),(4,0x881281181081,0x200578f6dba801080afcbf1cb5a00575cf9b4302367c0011a7b00d36d0da0671b9d36d834679fb1a4c14ccbda12),(4,0x902202102002,0x41788b9c96560455dc1ea02214f00018a578a98dd14b853009d570136da260a53d804b00b0fc7b6016a99d816),(4,0x912212112012,0x43a3c00b2b21c2db60c9fab62d30c48cb85e41472ec0565cc10c46e6d83c6de000455cd5e280de8519ac75006),(4,0x922222122022,0x8db6010278812322cfa329b06a23bf4317a6b9b24db0003c3dbc1ec812fe3e8acd8f8c6d1c436de2),(4,0x882282182082,0x180049f6000620ec0dedb6004faf664016486c4905417ea049b6c09b70a6c2465b4f9191a2),(4,0x707207107007,0x1889b8025ed0960c008bbd92615616c391b669d0566b2743ae12296746505ae39b0a0602dc4f62),(4,0x717217117017,0x100c2fc00093efb265dd79800b2c6fc3cdb45e47d61840d19182740a7db91b148c0014b6fb04002cfe56),(4,0x727227127027,0x11b7c6d8001d5782400821800281d844ab2f00294e8366c01e4efe4d360e4dcf5dd006d0e96003b1ce),(4,0x777277177077,0x9a8202064b6d9402c7798e40851d6800e69f926c002337d1634f2c00923d89b01a36d00db600093bd9a)]),(2393224,[(4,0x900200100000,0x6ca0830075d7c000179fea250170ee330d60df7d8005eef54906c56db72900c03d866b40000ecaf16),(4,0x910210110010,0x1860536357d7a090e87c000463e42b3fd0dda62619c00abfe6a603d673b6241b206f43976d92),(4,0x920220120020,0x1b644dcb4c006b4f532a23e4366c81cd86f8d097a1dcdb2d9dafa25a41346b9e1022),(4,0x880280180080,0x4dc135736067d33490860e6dba1fbee0000e3fd1c76dc06c3d2846c0001b67e2),(4,0x901201101001,0x5000968f6d54007bcb7f117d5c86c9006c3c0010a7a191a17e005b2e014093731b3617000098fbd2346),(4,0x911211111011,0x30e803c450d3cc3dc1d0c19b6c0032d6ff48d9a9b6d9b6dbc4db7064dfa1d2),(4,0x921221121021,0x9f7c0006ef9fea03089f6f9a6d834cebb5464394404a6dd000e32015dc936d89a00025378a),(4,0x881281181081,0x6dcc4deaabc4630672300340e0002aed8350d8086bede4e8c1ba027ff98a80fb3800e4f50c36d8ac877a832),(4,0x902202102002,0x136c30810fbd8c2320340943d87bb0b61d4000064de6db5648bc0004aff81b00ffefd89b0259b50136dba),(4,0x912212112012,0x16a6c01c27a228dc10bc17ad2039cfc001999b1460402f6d13241b6901bb98526c28b217c87141839d9e000455a12),(4,0x922222122022,0x2002e04d15299f38669e0ac004f7ca0b36dbc5436df26846c30011975f0e9b002ae3f4e6db06),(4,0x882282182082,0xd940161b04c2638e00103fcee41b6db148cc498594b940c9105a83d76126174d6),(4,0x707207107007,0xd80bf387b73095fd503d20033eec52db620c0b741336de16f7c00b5ef78a5063e063c000511c0d0002ccf96),(4,0x717217117017,0x30db2196860138672189b000e3be8989cc0168fb162a1780007b1f99ec0c3edfffa1508605670c000b5ae93603de061002),(4,0x727227127027,0x6c36c9f9d328721000016dfc8d28e1a0a62d207a1913eb21b74a82340d1ebb6c00a65f26),(4,0x777277177077,0x1b6c14a3a30001277a260c06fc0003a8ff3600ef0c00045dd6cc0645731802ec278a6d824a0b9cdb60ca7b7436)]),(2364552,[(4,0x900200100000,0x1b008bfb601186c021899d2c402dc3ef6a90d823a89ce984c4c01107614403347db365060027cdfba360bd98c0020d1bb1e),(4,0x910210110010,0x136d17205ebce869827b3a00004affa101574f85cd8031699e462f7f21b3788647ea7c004bf63e9284195e6bc83a),(4,0x920220120020,0x2180c1b0001b47d136db2a0001ed7d930b29a008388be86db749a0609563000b67d8833e4470a),(4,0x880280180080,0x4c263f8001607c3d90000f9fe99b046f057b566d1fae7ec79b72906c12c05e844c0d09bd0936daa),(4,0x901201101001,0x2a6db088757806cd90d8b8400d59780001fb7c0600124b5f34db18cb9a0b26c150c2301be406db605ac3c000f71e56),(4,0x911211111011,0x40004e47a9a3736c0016cbdaa10c5236db2790600080fff4d8401e5a03810986c3db2),(4,0x921221121021,0x4601069d06441a10c761ea8653735d0d544a960f37c9b6c136c4dc018164fb34db000c2c77d9b6000b1dfba),(4,0x881281181081,0x6288190dd16008523000c4674730edba3e604747b6f10905c0032b27f11b74880862f800106732c051be1072),(4,0x902202102002,0x6db7360642b00092bc80a609cb4c000b07d19289f80213f2024a2e47c85c6b2f65def56db706d801157b46),(4,0x912212112012,0x18712cfb068d800df3f6e2186d763618d808c1f6e8802a9d9402662b7c20042f4b281b466e03f8bff0a),(4,0x922222122022,0xe8bc00240f336c6325a362926c91b2506db25a177f63930461f009d38bfab4ad8f6017ec8bfd7e),(4,0x882282182082,0xc0b7d7a146c0351ca024d845f5dbdda40e68c0005c6f964db966c025b1800097bb02736c010631f34ccb982),(4,0x707207107007,0x60ded836545f605141818eba9f442180557e9846c01a133c1d20d9240245321826c0c50f449b6c0000da7ede),(4,0x717217117017,0x1b00064af45b6e9b0188a05ea6db2003074643081ada5c0002f2e82fd81808e9ec1030007e3d9a6c03d4a07d2),(4,0x727227127027,0xd80482e5686f52860011c3e880f8357f1620048cbbec6080d2012f6ebf820001a8782),(4,0x777277177077,0x30004346f98303f6d54c00503ef086d603d830003327404985684eb630c34ddc86c5f4c0092bec8a182d6c5d806)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2663560,[(4,0x900200100000,0x183a5f6db55831f7d0c89f5e0020767ea6c01cbb462f26dd19817245ae84db836db6a5a69c7a6a),(4,0x910210110010,0x6d202179f4046f21fe08222f6c4c301f72a84178e97b07b18eaf4764807507e8f6dcdb6dc2),(4,0x920220120020,0x8609bbde00004fff0a0008aabf5e6c0a0de43e20b579a3263580879f43ddb649b60273443c0d829bfd04a),(4,0x880280180080,0x9e5700141ff366db2240d9a86a0026251a4a1b679400d087b0300042274c6466e8002f123c11a2dc8356),(4,0x901201101001,0xd8156e3d8adb6c8e57ec00130d7c4329c800015cbfc4c7b1ac00e831cda90369f60001133f371000573e508000131f92),(4,0x911211111011,0x8eb60063da83ae809bdf0e8f6601995c000fd2e476d808f80be9cc35af00212ec3264a6a00d430631de82941b6000131df26),(4,0x921221121021,0x4001a3b7bb028acc2523000883ec181f86889b6c00043cbd96063de0051763e6f3600cd63f63358ec32),(4,0x881281181081,0x40d81287e7c45eec87e84011b6b00012b3450841edb7628314a44c002b83e06999d2190d510b3d800d91f45b6db46),(4,0x902202102002,0x1a18b6dd26c02813d1a4dbb590073801a355b131463d11b1357b0d9a010a3da2),(4,0x912212112012,0x108016cb6c0000ee70835c8f9f2d8672a7b06b01b30c000ddba4a666cbec11d8b6a737087dee01e01a36a4c8f60a7a8336),(4,0x922222122022,0x21a8ad6bf3065380b338001591fcb2c8cb306c046dd3125ce006c9b4651b8664000bb5bf4c11ff811bb497ea),(4,0x882282182082,0x26760bf661c284fc8000a8bfc2306015856d021b2691a747aa180769be658994e003a2e67119accc9c8b6df2),(4,0x707207107007,0x4301a2834459274f002f9395900a5ec0011f3ad300fc2f7c9860011d6f83404b3b97635102fd6b98d90125399e),(4,0x717217117017,0x10c02cbefd1c128f81e7227f74a1badb68ec6699d6f36d9a0531f0002aeff48004aff99b6d92),(4,0x727227127027,0xd8174287e66d8001fb3c921651ff404b6012c5fc52301af1d7e892d68001002bd52b2d183b202),(4,0x777277177077,0xc3726db6d150db94c0458fd1ec800639c000203fd5808bef081191a31db513c0846390db2)]),(2434184,[(4,0x900200100000,0x602307dbadb60003237c52014d8e0001ab641b60527eda3cc2a1e30001f8d0198002fef9bcd800590af87db6d8a),(4,0x910210110010,0x600009d9ef0dad545d864d8028dd3946c5a6d8001bd7edf140032df769b113ae629800aa2fc2),(4,0x920220120020,0x1b6d0411a8c7dfa7b42e29e43683037cf9521e63fa5cdb002021f1320fcf668a90ddf00610f36c46c590dba),(4,0x880280180080,0x6c0012b5ed4c3669180b5973327fd1b332027fbff288cd201999cf5227361b6da2),(4,0x901201101001,0x10c01226d10322bc2197cdfda6468608eb600128e902210a7c15c3857f14180ee7c00061dfd3a610c71f6db11b63c7ac09a4a),(4,0x911211111011,0x400f6def786db4690019a9300025e5d435017f7db689b6d81b147d9ec3b1083db7317d0de0004bbf26),(4,0x921221121021,0x2088fd800773c84980ab93a05d436cfbfab80012e34610065b9ec9128046a66ea06b0002693d8b3612f358000f7721d181e7e005d5a32),(4,0x881281181081,0x3601cd700062fd0d4db84db70a18800004c7ec9b600019ff98800008dbf4fa03129c0015d1d148c009bdfa6),(4,0x902202102002,0x4dd9418022069e6e21b000073efe486006965fa210c05db370000384e8c0cade68e6a050793424a0c746e6b982),(4,0x912212112012,0xd80c85e1011b6db689b000486c7fa600ed71f0788db4701eebe84e4d8dfcba74a2d460593a36d82),(4,0x922222122022,0xdb00488f4190013ff62527f400005103ed2b96a0f13606324bf64f6c000533f24d81e90f60ac000142fd2),(4,0x882282182082,0x612f9b9b1b6da2413ace00480bc87080ae67e40a941895133d10dec1e8cdb680136000595e00400493dedc2),(4,0x707207107007,0x4004fdbe26c48bc1d193600ac1800284f451b60008c3ec8b24f437580010cbf176db6dc436030807792),(4,0x717217117017,0x667d8017bb60d43455555ed399c802583ffa38d83c27db0736c4a13450ecdb6eb09a61800270e56),(4,0x727227127027,0x680581ec3c800b69fa66210751d1d04600456c000515920126db175991bd6c885963b0cc9b0007acf23a09120600093bb016),(4,0x777277177077,0x30d804c7c000f9bacc07a3f629a6c5c4006bcfbb6419b0024ed004504299f000a66e100a4c7f014e7d62099b9c0038ef3002)]),(2532488,[(4,0x500200100000,0xd801f3e94576e6cdf1003d9ddc8167fb754481e3a9a4b401cb23ea8c30022a03cd21366),(4,0x510210110010,0xed66016dfac8db13269dd0c308983d3ed1d24300fc439d2cc9de8e418bb66d056fa94db746083518002921a32),(4,0x520220120020,0x2c0c02a2abfd30a9fee6e8c004475f07d061f409c300d301a9f9bb319cfcdea6db16af381beea0d8a),(4,0x550250150050,0xd8067c2be0f63635f436c59004c7da0710ccf3d33e803d0981cca76289b768620e0014ed7c94350db2),(4,0x501201101001,0x13b21b46c3c4218019ffb14db244255400086d1fa98361fb6ae1e2fb01c6a3fea),(4,0x511211111011,0x20c4a3001c33a22db62820ce7cec126fe40d3308529d807673619361553e43a76004289f8e),(4,0x521221121021,0x1b98c1aa52e8aed800b1d3f2ea1b6ec70b78051c1a1a2a978033fb9cdb6dfac413c86c4d92),(4,0x551251151051,0x10c039ba7c88405fa984d09ce0da3b6c285030661723a3236d826c07191fa19a000b1be0002147da),(4,0x502202102002,0x46c002d5f110c001d17b158607600350e7069ba2000509f43025fd3da26c000d77dfbb6d8a),(4,0x512212112012,0xc31b2e1c00080f818a0143a1ed02336db0017cfbc4436000227fb336dc1901ba006c6d1d400210600065bd83a),(4,0x522222122022,0x4db022e0cc20444d07c00f5cf200ac0003eefd860010013f47e6043bba88c000610f92348602abe5366dce5e816),(4,0x552252152052,0x34e1ae010f3fc8798837b9a22180f50c6f730eb1eda3cdc915577409b74e237c5ac398a),(4,0x505205105005,0x8002d77808d5348e3796e849a807b9e5e9eb4664186a0089e3a0001cdff1867ee7dea),(4,0x515215115015,0xa1803d6e966c00639f7eb32c0d9884d72009b00498cfa38b2686d86c9b0007e8fb446c8bbcd74a),(4,0x525225125025,0x11b0008d29e0db1ae73c0016e5a81250d91b60a860040d3d89b6d5e236dba31f5cc00d13a0a),(4,0x555255155055,0x4003fba40640af435070cd80b831fd1401067b848c0007897916031b44d193206096ba4a6c071e9effde)]),(2376840,[(4,0x400200100000,0x1b6d851ce1c2014db669058846d06114344906c00059d789803b0ea009a536002f6ef8a),(4,0x410210110010,0x603407bd2836070970008bdcccd8052bbc60050cfb00329d41d363af975085c6b50e0017eec364c0bfb800b6785043073a),(4,0x420220120020,0x36db18a7a000db9f62fe906d888db261077c008cbc82aebd00fc400560f66196e800b762f9a),(4,0x440240140040,0x6c638000798f34400521fa82251008437694cdb6ca802a55ee041293f005c75d2980ffc7126000becfa2),(4,0x401201101001,0x330e9a069e008c0d114032becc1846443b70006fbec23040d800b28be8618003b39eccc01b303f96d80008c0fc6),(4,0x411211111011,0x4028d43a194008d3f6dd36db7810d864a7c5a5b9821e9b0e49d26c1102fb711b36),(4,0x421221121021,0x8ecc2c477b6416fe8db7c6030c5e8a6a049d3a3a36db34dbf360001027da),(4,0x441241141041,0x563fb0252dfc0a0a68da223266801a05fac1adb642bb4f380e2790d8a4c2011ad3025ee864e),(4,0x402202102002,0x50bedbb36c18a34c00028dec79b004bb9f99a80f90bafa1123603b22ffb310d83980cb590e8406),(4,0x412212112012,0x20534fdb13045eec0918009ad9860800325dfa9b32d578e6303d83a0136fd886db2),(4,0x422222122022,0xd98a155719301c45fa2a48300010c1fcb6dba827d79802d9c0249e8d4c0456f000336bc9f300bf8dd812),(4,0x442242142042,0x8002abf521279832224727cdc80002a2fda14f7800085dea107f8004f57933600a6fd02200713f42a),(4,0x404204104004,0x2c10f907e9e6c4b803cc1920e8db002337de2e314dd1d26ddb88d933000c2ffd2),(4,0x414214114014,0x26016fa78db63da18bd29001d69faadb03d77000d43a189001b678003f75fd28600364bf47cd9ad8e7a1ac1bab462e),(4,0x424224124024,0x21853fa1b0e0f93200000953dd6c078e5941c886cc90014d58004c372b8d006903789b00771ba02),(4,0x444244144044,0x1031013de340695d3d0960cc00344607f1a36d271980015e34f7236d8982412b000209f422e0d805343a5320f3a20376a)]),(2360968,[(4,0x300200100000,0xd80294d8379c0b1a95d0536c0659ad08c1b7fb60cd800d64fc4300007169e30ff1000a16fba1607316),(4,0x310210110010,0x26000a85fcb05f8c7522837a9864078c00023dfe4306006b33e9a80207f6c10dfa),(4,0x320220120020,0x8d80e2c2d8742836c11000661dece332e6c5211bb0d1b64d800550791430006e0fc2),(4,0x330230130030,0x187ab0ebb1cdd980b4ff90d360e17e0014c3b0253136af806d573a2000653f06581abdb06),(4,0x301201101001,0x1091c01c2ef605de2d6d78001923481188004638001126966c0dbf002dfe62cc03a43db1330c3f6e9cc14bae8a60070ae00017475a),(4,0x311211111011,0x2c358020ff602f2836003c983ddcc05d8e00923d1d91136000443f4cc084539b7ccc027457a1b075f6004def40a),(4,0x321221121021,0x187ec30232516590d9250c22ddfe8a5016439a2a6c0053ffa36464a00733de00010ffb74c0012b30000ff7a2),(4,0x331231131031,0x683e018235ec0c0cf3dbf6618009c3f431253cd13c5ba47ac0cb6e5941838a27b4cd01380171fd01e),(4,0x302202102002,0x131f005539d29d2f20000c5cf04c19daf9e9b6daa4dbc5812cdc81b14001a207fc36c9b353c80a),(4,0x312212112012,0x36db40647fe89149e0449c0005a7e898cd63a83360c38c0064dc8024fe680001fb7b91916103c66db48ded60004accc09640c00048eff6),(4,0x322222122022,0x4102cb058e426c8284723d05f6c0617300048f34120097347f906dfeb0253d4300273ba9984555cc42603d41b16),(4,0x332232132032,0x1836d4d8150b21b248374983002fdf6f14d80033979984def801594bf5730f8160051abe814c04fb7a42),(4,0x303203103003,0x21800e35fe886db36906001169e4d801d1fdb34db8291fd69460573d4090a06319dcd1e2),(4,0x313213113013,0x2000a2ef8a306002e6fbf4db6c61a2580b801d02fa0b860001cb3e9673b3d100136de981267bd83e),(4,0x323223123023,0x43815088f449b0011b1fba3ac68dbd36006127cbf30da1c07801d46ba3d4d5c5cbca2920c002c6fc2),(4,0x333233133033,0x200263fed48187f80138bccc8474fbf6814d5cf9e26cad30f130e1e50126c057b5d00d115f013f69a0a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2459272,[(4,0x300200100000,0x2106e9ffa7430179fa9890150a2d8a1220d400025eff864dfa21802b683ea4c43d48a0241cf7a0a),(4,0x310210110010,0xf8268016b1fe8b6c0013d7cd3003046000497d81306a1edb9540d04f208a01f5b080d41a6980167e8c04600b0fefea),(4,0x320220120020,0x303761800668ea1e580dc00b03c80520008abe8d9660318400cd81b0632f46823cde24500b6dfa),(4,0x330230130030,0x1b606d956a08983663c001f47a59c6774590c061b2175baee87e81a93a8009f594001058e814c985b991b0027c3f76),(4,0x301201101001,0x6c063f5d69b6d3d604bd008103651bdd42e74d0010d6af432374f36c4623d0d8204ec35067e),(4,0x311211111011,0x4d80027d1ee376fba00ce4c7c81b10c096be7d8a00aafe84d8012cbfe4d9bde39b87cc1509d1a3304465f422),(4,0x321221121021,0x8a5cf5b6614b6e6888e4f46e8306c1309a3a3c4db07cdb6e18001242fb6),(4,0x331231131031,0x30d8ab3ff9015b07d20db036cd4c065bd6fb09f9c2062fdb6d9a7452c019dce846),(4,0x302202102002,0x8002ae7beca0c0273cf609b00c6ffa087a938022972009448017f28e52836c90d9bc860c82812),(4,0x312212112012,0x98023c77b1b0be757905389031d07b84497d00210efb67ea18618bd16102736c93080bc5e68e962f4660009ff4d6),(4,0x322222122022,0x1431de9ef7d2b03dc190000ac1f94981b63774a80017ebcdc80038ff2362b574ec18aa002bbf00007fbe8c1069a3d6),(4,0x332232132032,0x3624142ae936d8190aef21ee480015c5f26d40438379a126e0fd478f118245f68e10dba2edd1b2),(4,0x303203103003,0x1f2beeb80332aba89b70c432c0d0a095ba70002263a4bce28462ee3585999801131d1aa6db6d9180f7d7000f65e66),(4,0x313213113013,0x647cdab2368cd09a610133506b217e06bc2014d83fbf3400861aa52c73336e0d81f0f3a),(4,0x323223123023,0x8d02db60012abbe120249bee1986d839801d2bd89a11fe4c003fcdd68384f7eb0d40a),(4,0x333233133033,0x140059abec19b409591de8a947b79d982304f6199b606e7d79498a9be140c00db47d2)]),(2659976,[(4,0x300200100000,0x60fada3136c000fc7b3986f1a36e40234f5edd10c0029ef9304d5ec530db35b00089be2e),(4,0x310210110010,0xf0eebbe4094309bf51d18c50482bb61cea001f3e000221e405236d816bddeb4d8919afa4b0ab5e0044fec11ab760c000ca7daa),(4,0x320220120020,0x6c01abbf2486d921c73001849e26dbd73602d3f50e23609b60832dbc62012e300297ca026),(4,0x330230130030,0x236e562397f00033afe3919d6f3a2892db61ba4cbca5e4686709dfe849b633d35ee611800560fc6),(4,0x301201101001,0x8821a1df4b50a1b74f1083ee86a02ce4f4336c02247e857418fd9079a3b36f1281b2),(4,0x311211111011,0x141bc36c14083380205741a80eebfc00150bed300425ef920810893c203449ae8000dd17badb33fb760003c1f5a),(4,0x321221121021,0x62892b0010b6f48580ff1bdaa602f2974c76dea671e00b6574666ddac125fda080a174fb56),(4,0x331231131031,0x11b6c13187dd824da4b0bc780cf2ff801235c2046306d80bd2ff31b000e4fd918000469f4460241bdda),(4,0x302202102002,0x1a06c85001657b6a980302fb0640021c7e298fc8f002af71043780e485e8e9b63382c6b816106746d9e),(4,0x312212112012,0x50d91b024d600213e86631657360ed8562cda2a600de300064da80a86a11100063dca6c00ce5c812),(4,0x322222122022,0x1b0d342b0000b47a39001911afcbcca7a1b0004ddfe1c2e5f6f52c01432ffbd49fb4000963d130e879d06f6de2),(4,0x332232132032,0x16bb00be746291a3b643d8226d800680f0543636a28f4149b604dea46c2e92780007f7457227f048be60005136606e),(4,0x303203103003,0x18580003b6df911a643d66d855e3464d900b384bd0986d898906f6016df3fed3047ad1a0a3dec0002147bc6),(4,0x313213113013,0x18828302d438001de6c126180f0f4fc0f302086b0226c3f904fb33089f8037ee8266d1832286da809b6db310db91a1a),(4,0x323223123023,0x10ae0f53f6381e530cee7e000209ffbe9b011984fdcd81477e000b99d0c98118fb6850d828088f2d00433dd0d73e6),(4,0x333233133033,0xd9877580074e6c59b609071d016db6f5086db96cc105a86d1e2690436df2)]),(2430600,[(4,0x300200100000,0x3817d6d68a86478041bd2c6295a36ea3000983c998267ba3d51b04c8cf0c0053ffb1410c374e73a812),(4,0x310210110010,0x1827f300101f6084ea7db756008b5cf74cc1ea438201b168073b7980df84f0bc706cc75190003a57b2),(4,0x320220120020,0x60b2ba1561331df7898e95fe001421fd8db6db54d3e8f90ed436d8b9802f9f60f204dbe6),(4,0x330230130030,0x4db6cb6ccb5f1584048c1b46d08dea4c001a18fc9403a7f005f00fbd7918d5c6fce85b640bbf52),(4,0x301201101001,0x34084c0d9bd8000ab5f57360090aef1286dd30b95dd86c9f6c2d413000378e824d80118dec944d82),(4,0x311211111011,0x801b23a4aa1b2647b3e96506db34409d2816a1cd430dcc79809046ae50364c40376edd024c07acbec3a),(4,0x321221121021,0x23118000c1bf936d8392b260270dafd11b60977ccf41337145d8ea0eec3828bb1c20c6),(4,0x331231131031,0x2159c869300398f3c9360d90be80d58e000d3ff8d9036a9b6001aabf520c3d0002cdbe4b60503ef42a),(4,0x302202102002,0xae5ec0c4c4ea006d8a6cebea49d18ed80b526a04936a1cb3706c9872d68db0c1b60e),(4,0x312212112012,0xa0001fb79058ce88a10c7fdb7361ca6e849802573b075869d9819c9f33236001843fa2),(4,0x322222122022,0x604cdf000ed9f210c060b9f70b41b602300035e7e1a0c25900004ebeced83736436fd3602a6f2800dc03d705a2a),(4,0x332232132032,0x3060033ce65b6c01f44bc9920c2165c7604427be6009b6c0006e6d01a37e88c00c494f0115a),(4,0x303203103003,0x2003b71a4162e8e005fd6000441682e98061fedbad21c98354f0013f72241b00009fdfcc695c02b2d14e1d879e76),(4,0x313213113013,0x1b0040f9f4ec90026c022bfa052bc049ad4319b6061f700067fdc78c58ce92d061fe60df14002af6000779d14e),(4,0x323223123023,0x1c805297f00017f74d07e30818a83ba73edb093bdb3268e6385e887d25d8d1cd800f93b136dbf6c02d53456),(4,0x333233133033,0x36db72a0184ebb04e200c72f6e6db84881721ab6c0085bbdd3040331afd8611b66)]),(2528904,[]),(2631304,[(4,0x300200100000,0x4db2d2973800dd3ced013d7db88c990980580081f4d30e84d3d360023a3f16db602d8fbd812),(4,0x310210110010,0x4876a0029c8a3c8436f1e6dbbb40772f139d400345fc54d52bbc20b36d9a),(4,0x320220120020,0x1400c8fd88ce3c0371f4311b5730378bad31028e13a819b002b96849b24c4e9e75b84f8ab76a),(4,0x330230130030,0x300de77ec8db001af30000d9bed30461e0001d99f8f12b380085f8000ba3e1300cd63d1a6dca46c06730f4136d800020cf26),(4,0x301201101001,0xa0d82a1b06b39e74bc690bde7401fcf1fd28864b23f00072be21182355af2109b6c821800f98f82),(4,0x311211111011,0x13fe8c0018dbd8c19132809301833c000c31c6f3007accf94d822bd6000833d184c2a9bf800084b9badb000c0fdca6001b6a07d2),(4,0x321221121021,0x9b040e6c002edf04c0404f00020cd409db6d8b10db6a46769679bc4a1b067dabc81941402085c75a),(4,0x331231131031,0xd8648fcbd294d800515ec8a75d8694002497b6ab70773ccf20a2787008dbc80246db958055cdfc1e),(4,0x302202102002,0x36ed6d8f67b15d3d4c00773ec6c0006d5f0621e76104300085ff8986d17311f29b369459d419a),(4,0x312212112012,0x1b0d67075070b040d92481cabfed8230c00297f6e991f11b180254f6c136c2b375ef4a1847fc76b012),(4,0x322222122022,0x800710d8323008e1e749001ecbed3004b4661a8c4702c7c00557d802c14279a3236070847c819986760049d9852),(4,0x332232132032,0x100425ec5a0739b44a1b258373b00194f606a9819759ca6cc97a79aadb6001ef77ccd80145c783e),(4,0x303203103003,0x608f13910c00004fde4c85066b6c1341cb85e6c00b12d42d24e700b23a822300007e679980ff75a),(4,0x313213113013,0x10c01ab27cad05fac7ac0cdb6db8916acd57447c975b4d364309349d5a81336d8004cdf84dca),(4,0x323223123023,0xa0003e9cf21749f6cd9b03166f3431e02f5839cd80062dbc9942fcd83302c0ff90e201489e0003fef6a),(4,0x333233133033,0x4db746db4521b93794046e01630f746b36db1b6d136d08046025375a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2401928,[(4,0x300200100000,0x11b766dcb236ec8f5a3000121ff09b7463109a344c10d3e101aa32f9ca),(4,0x310210110010,0x696ff78008909f453657fde85a82bfa2d12f000fdb435b0096b9408aa1968d66ed00086da2413ec1e9326),(4,0x320220120020,0xd80507b30408649b00834ff83600b6fa8233158047b6e6d8018b7fd93002f3d40cdb22223ba02),(4,0x330230130030,0x1b70db601b174170c19bc836ed086db24d8b106e890c5300ea0fda2),(4,0x301201101001,0x3600044f9e66db679cd062adc697c0d099c505cddb443601e2b800241b9d88236e6d801cb67d2),(4,0x311211111011,0xd8001085ec70558cbd12c54fe87e213986cf5a85044fedb6a9b6c4d3a),(4,0x321221121021,0x6db141b0025d3fe29b57e68dc145d8e50036d81d2eda51852c4428bb1e42498069b5a22),(4,0x331231131031,0xc0441f7e6db250005dd7ddb6db4646d0c0d647611346493d870000709c0db898565e86),(4,0x302202102002,0x6c9c5d6001e13c861b6fd38d25b798a002d5c20542180044ebf1200618a7c336249d1e00019e7d9d805f76da7a),(4,0x312212112012,0x10095bd47fa611ccd36d134080b5d806a00c7fa78018a7f82999f57568ccd8003b9f664dba),(4,0x322222122022,0x303cfc864481008be673f48c0507bd91b6000eeb3cd0c99c86ccc30bcc00008f5f2cd804135a1ac06cb3000465e66),(4,0x332232132032,0x1032e32086d3611989cdfb7c20030c7b66899f46e8579b01250d19a6d8a492bb013600c52ff92),(4,0x303203103003,0x20780c721f73ed8b7adcea6481acadcaa370491bb9d019b016b8d830803b598002def2b4d800947f430928b21a2),(4,0x313213113013,0x602fdf6c8c0bb7e0002dd7f530e23ec3a79b6a91b5487f800edba0a147346d842311bff42),(4,0x323223123023,0x40fa83626dbb8200b04cc2561136f80005e5f14d8001df3c88028f86081c9400362f6019cb9bf6),(4,0x333233133033,0x6c0761b7de88f948000bbbf330cd4f001c1d7ca6db168c242dd1cb4dbc4869016)]),(2373256,[(4,0x300200100000,0x100c83c001503d0d80254f6e104e1c000338fc1808278003c6d0116efc01d17202edb001d17bd4d804950be8284d41b2),(4,0x310210110010,0x186e093ce6d82d003300ec34258d1da5818182ef6a86d9986c00351fc3651d0f742a),(4,0x320220120020,0x48fb90d8c6b615a322368f478cd81159b700200777d41536005f3ecdc13b3c0061fe4e),(4,0x330230130030,0x136c56c026bafdd36c4d2189a0bd0c01f0f463cc86b6c110a02acca1ec232ef78c6a),(4,0x301201101001,0x128957ee8000bb7d19b001117bb7d801d22bedf36c540862b6027bfbf825a3e418009881fae),(4,0x311211111011,0x8615e20f7f1f9802f77b96d8010afec95061130b4780204e350051b3a09c810f530004c7c879b6dca),(4,0x321221121021,0xbd280040a6bf8e6db8864b89b80020a3486236c8c300167fb2461910805c4d6),(4,0x331231131031,0x566761fb50d93085000fae0e8336d9a62dd86d08e136d204360321ca9e2ec23e),(4,0x302202102002,0x709a00160730a6da0fe5664316a1833b9e000b47742a0c38be9037c9b3b9afc0050b86926c02f107b11fe1f6ec2356b7336),(4,0x312212112012,0x66066df873f360095fa2261804f73fc18304660f5f30883e0047e7c00004fdf0a634493a3b7e4c005dbf374dba),(4,0x322222122022,0x58484ece0261c23ee9b6dbd3037f68a90177639d2011fec3145cbd801f4f0000d5b98619a),(4,0x332232132032,0xc169f9861b017f5d48402cf9d1aa79b7edec1246c122039a8084005cd7feb11b04b2cf42a),(4,0x303203103003,0x21811e2ff726db7ace82cd920671e9a6c2952b5a0be6c0353f20660adaf78f36c005539e6a6d8a),(4,0x313213113013,0x14001f3fb074354c02bc77b61fa58012d79a26da9b609b604a3f409b3a79f46ee),(4,0x323223123023,0x286c4fbcf7038c002d101e89b0fca26a06e20427121b073be6d80391c79198f52310d9ce100286c00be9c802),(4,0x333233133033,0x604cdb18d901e1d47a069b6d80018eff088b8824dee5ea0688db6360013d0fe52878b6055dedd2)]),(2471560,[(4,0x300200100000,0x140ec30002e98f8746c009a3a3ede60c57736a6c00b677b87a81819b6d9b45269e0049b5c628356),(4,0x310210110010,0xc75c04c9ec3f5a2132bcaea1c3300153fd1cdb016f10df0640086f5a5b9849bde001211f01b04a76f73a),(4,0x320220120020,0x108ade00618c0003e4ec2b66a0000925f2edeb333f902a4413766bd49b2801b6c5c906c0281812ef57422),(4,0x330230130030,0x4686d89a52d344440c4cb46a6c00266f6ea6ca6db89719b62e6d80e4ceff9040db06),(4,0x301201101001,0x202051800a26e563d6f6a661d364541bf41b36c001b0fdd2d8907b9cbe402a16e1a6db26),(4,0x311211111011,0x20471de0010e7a4331418cc89cd8180dc7d2c8026e76f051b0000aedf2f88c03f4b6216c1ce1740a),(4,0x321221121021,0xc8dc886c1330cd2003c5f6241c6573686d93e2302ce380511a02),(4,0x331231131031,0x40db2f687d4dd693004437a1f36268760e82cc39cd80125dec660135e7edf36c537fcef4611b00087cfd1e),(4,0x302202102002,0x2008a3ed2007af5f4cc4423ce8c014475a46d95c277b85303f5e00b88fd1c8d89bb036ab1a366),(4,0x312212112012,0x6db5400b0b7c9980cd63d04401283f6f1236c41bee8dca218c103cb90836db2),(4,0x322222122022,0x46f49b4660194e0010fe000085b802000e52fc79820ce6240146fbbc99b61e5597ca500c53c01087a03e),(4,0x332232132032,0x1400c145d166d9bcc3c00157b4276c01af871ac907a6d048b660446db847fb80227fd6acce01088f3a),(4,0x303203103003,0x50c0b577a88c00fe9fb45000db8e000573e0360a7d974a22c20ca0dba40055f97b320d03f00079c9e8e),(4,0x313213113013,0x118008adedda8600090d7e123000062fec45be434736c67daba10205691813f720c1816a760026cbd802),(4,0x323223123023,0x46dbf0cf7a374d3b7ec002f0f8b1b368007fedec987e804c64c000517a81a0aef9834463f041c0005abcee),(4,0x333233133033,0xdb54e0a95d75323601c9ec598603be681ecc0d966868801565ee5280095fed0d8bc07f416)]),(2672264,[]),(2442888,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2541192,[])]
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
    (hrange : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2203210) : p ∈ ([] : List Nat) := by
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
      have hb₁ : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 2203210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 2203210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 2203210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 2203210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 2203210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 2203210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2203210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2203210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2203210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 1000210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 2203210 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H2_R1.H2 := CryptPrime.PacketNew.excluded
