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
def c1pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (2203210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540000))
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
    (hrange : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 4540000) : p ∈ ([] : List Nat) := by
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
def c2pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (2203210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540000))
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
    (hrange : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 4540000) : p ∈ ([] : List Nat) := by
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
def c3pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (2203210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540000))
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
    (hrange : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 4540000) : p ∈ ([] : List Nat) := by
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
def c4pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (2203210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540000))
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
    (hrange : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 4540000) : p ∈ ([] : List Nat) := by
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
def c5pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (2203210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540000))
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
    (hrange : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 4540000) : p ∈ ([] : List Nat) := by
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
def c6pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (2203210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540000))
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
    (hrange : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 4540000) : p ∈ ([] : List Nat) := by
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
def c7pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (2203210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540000))
def c7valid := explicitValid trial [] c7mode 7 0
theorem c7good (xs : List ExplicitEntry) (h : xs.all c7valid = true := by
  simp only [List.all_cons,List.all_nil,c7valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c7valid e = true := List.all_eq_true.mp h
abbrev c7g0 : List ExplicitEntry := [(2901504,[(1,0x0,0x421acf411b01f4fa2)]),(2999808,[(1,0x0,0xc0ff6c324812)]),(3162240,[(1,0x0,0x1b600d07f03d4f3a)]),(2703488,[(1,0x0,0x86e27671a)]),(2801792,[(1,0x0,0x26440133782)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g0ok : ∀ e ∈ c7g0, c7valid e = true := c7good c7g0
abbrev c7g1 : List ExplicitEntry := [(2696320,[]),(2794624,[(1,0x0,0x8187d9f49b2)]),(3294336,[(1,0x0,0x94dba)]),(2950784,[(1,0x0,0x13726df2)]),(2721408,[(1,0x0,0x424e8c99a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g1ok : ∀ e ∈ c7g1, c7valid e = true := c7good c7g1
abbrev c7g2 : List ExplicitEntry := [(3049088,[(1,0x0,0xd9ef2990f53a)]),(2893440,[(1,0x0,0x6da9be6)]),(2991744,[(1,0x0,0x6366019e71111171a)]),(2963072,[(1,0x0,0x6b9983141ec5b02e)]),(2733696,[(1,0x0,0xd90921c7412)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g2ok : ∀ e ∈ c7g2, c7valid e = true := c7good c7g2
abbrev c7g3 : List ExplicitEntry := [(3061376,[(1,0x0,0x6c0122f888dba)]),(3163776,[(1,0x0,0x241b54c0118ffa)]),(2705024,[(1,0x0,0x4d998281e76)]),(3262080,[(1,0x0,0x36c54003a7f16)]),(3032704,[(1,0x0,0x3cfd10d8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g3ok : ∀ e ∈ c7g3, c7valid e = true := c7good c7g3
abbrev c7g4 : List ExplicitEntry := [(2803328,[]),(3194888,[(1,0x0,0xc01b0d81f46a)]),(3293192,[(1,0x0,0x1b6041871ec72)]),(3162632,[(1,0x0,0x4e9436ee)]),(2885128,[(1,0x0,0x40f68e0c9ce)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g4ok : ∀ e ∈ c7g4, c7valid e = true := c7good c7g4
abbrev c7g5 : List ExplicitEntry := [(2983432,[(1,0x0,0x1b62be8eb042)]),(3053064,[(1,0x0,0x237032e6c02)]),(2897416,[(1,0x0,0x10dc308182)]),(2995720,[(1,0x0,0x31fe3b3040e279fa)]),(3196424,[(1,0x0,0x206099a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g5ok : ∀ e ∈ c7g5, c7valid e = true := c7good c7g5
abbrev c7g6 : List ExplicitEntry := [(3294728,[(1,0x0,0x94da2)]),(3065352,[]),(3162184,[(1,0x0,0x680d42)]),(3049032,[(1,0x0,0xd41a2192)]),(2922056,[(1,0x0,0x3646d9a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g6ok : ∀ e ∈ c7g6, c7valid e = true := c7good c7g6
abbrev c7g7 : List ExplicitEntry := [(3061320,[(1,0x0,0xc40c22)]),(3163720,[(1,0x0,0x740ea18a)]),(2934344,[(1,0x0,0x2243d46d82)]),(3262024,[(1,0x0,0xc155e82242)]),(3032648,[(1,0x0,0x9b1b66)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g7ok : ∀ e ∈ c7g7, c7valid e = true := c7good c7g7
abbrev c7g8 : List ExplicitEntry := [(2785416,[(1,0x0,0x3285a067fe6012)]),(3227784,[(1,0x0,0x4d8936e5e)]),(2769032,[(1,0x0,0xc817b9030917b5e)]),(2695816,[(1,0x0,0x203a51e64b035006)]),(2794120,[(1,0x0,0x11a684414287452)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g8ok : ∀ e ∈ c7g8, c7valid e = true := c7good c7g8
abbrev c7g9 : List ExplicitEntry := [(3195528,[(1,0x0,0xde1b26)]),(3293832,[(1,0x0,0xe8088482a)]),(2692232,[(1,0x0,0x600bb76312806)]),(2790536,[(1,0x0,0xa043ac7412)]),(3163272,[(1,0x0,0x1095cec089f5a72)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g9ok : ∀ e ∈ c7g9, c7valid e = true := c7good c7g9
abbrev c7g10 : List ExplicitEntry := [(2704520,[(1,0x0,0x316cfd801b04087ea)]),(2802824,[]),(2918024,[(1,0x0,0x50e212)]),(2688648,[(1,0x0,0xa0d8a)]),(2786952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g10ok : ∀ e ∈ c7g10, c7valid e = true := c7good c7g10
abbrev c7g11 : List ExplicitEntry := [(2889352,[(1,0x0,0x1b62222)]),(2987656,[(1,0x0,0x94dfa)]),(2958984,[(1,0x0,0x18d1a39843015778a)]),(2729608,[(1,0x0,0x40dbc6dfa)]),(3057288,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g11ok : ∀ e ∈ c7g11, c7valid e = true := c7good c7g11
abbrev c7g12 : List ExplicitEntry := [(2930312,[(1,0x0,0x630c0a)]),(2700936,[(1,0x0,0x101540146f4a)]),(2799240,[]),(2901640,[]),(3229320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c7g12ok : ∀ e ∈ c7g12, c7valid e = true := c7good c7g12
abbrev c7g13 : List ExplicitEntry := [(2999944,[]),(2770568,[])]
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
    (hrange : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540000) : p ∈ ([] : List Nat) := by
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
def c8pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (2203210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540000))
def c8valid := explicitValid trial [] c8mode 7 1
theorem c8good (xs : List ExplicitEntry) (h : xs.all c8valid = true := by
  simp only [List.all_cons,List.all_nil,c8valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c8valid e = true := List.all_eq_true.mp h
abbrev c8g0 : List ExplicitEntry := [(2901504,[(4,0x7430,0x8dba418032dfa710c004faf35800517fc900b57e4156025cf8034fb2829308e51d0a381a)]),(2999808,[(4,0x7430,0xca00d14aec3312034d380171b90036c3a01f33736c90bcfd8a)]),(3162240,[(4,0x7420,0x3a46c0146bcec86c9887a7b73609f45f54a1a3b00798fdd3600b4fde29090117d8d856)]),(2703488,[(4,0x7420,0xdbd583003047820542d8d36c11b94f7726026adeed889cf42)]),(2801792,[(4,0x5420,0xc3f61bd26c90dfb0191e8e603a43c98a12600b8da41061b669b64d8a16f00159762)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g0ok : ∀ e ∈ c8g0, c8valid e = true := c8good c8g0
abbrev c8g1 : List ExplicitEntry := [(2696320,[(1,0x7,0x136cc981406fba)]),(2794624,[(4,0x7520,0x13621c1321c2921918240a0577c8219b311d4758a13cd8a)]),(3294336,[(4,0x7420,0x1ae7ff90c6783e8584c7f6cb041db8926e280284e0094fcc12923cdb74df2)]),(2950784,[(4,0x7320,0x1c18982dc3a11a6cc9b2498f47a5005a7ccd36d8b601bd1a0a)]),(2721408,[(4,0x7320,0x36d81820f34b4c0b33425b6cd36c00527e446c9822ad2c60026af76)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g1ok : ∀ e ∈ c8g1, c8valid e = true := c8good c8g1
abbrev c8g2 : List ExplicitEntry := [(3049088,[(4,0x5320,0x28300163fc18155fcc99063730336db24685c260fa7619980545f729b4a80df12)]),(2893440,[(4,0x7320,0x8db0864ba9a04d5ed5b6d593636daa4600ab2f468222)]),(2991744,[(4,0x7320,0x8fc400418bd936a16f79d36c8d41a819079836d8a)]),(2963072,[(4,0x7320,0x40843fdaa2ede001a1fe110db7ab035c47ba493a0274a5f0402bcea0ecdb220398a71a)]),(2733696,[(4,0x7320,0x122f424c7f76943053749b60b20a6031b3e4c254d1a2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g2ok : ∀ e ∈ c8g2, c8valid e = true := c8good c8g2
abbrev c8g3 : List ExplicitEntry := [(3061376,[(4,0x5320,0xdb7450daa69921b252c5e849143511d26df89279c2)]),(3163776,[(4,0x4320,0xda036ddb36da919e19c71290280655bad26a40713f6a)]),(2705024,[(4,0x4320,0x1b000fefaa86d9152f9070cf9367b3ade7330c91b040ebaec0a)]),(3262080,[(4,0x4320,0x36d9ad28e47197746e92012d1c6cdb130de1bad301adef4360049f7f2)]),(3032704,[(4,0x4320,0x1408c53027c1bd5548bc473a237ef9437480cd2bda2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g3ok : ∀ e ∈ c8g3, c8valid e = true := c8good c8g3
abbrev c8g4 : List ExplicitEntry := [(2803328,[]),(3194888,[(4,0x7410,0x11b6a644aded5cc39601f01a29b6693136c59a8345c2e702da2)]),(3293192,[(4,0x7410,0xdb7ce4c7e7a1111bb36dfa261a03ed4daa)]),(3162632,[(4,0x7410,0x1312a7ee8608807d1d94326db132322e1621b60ba1f0a)]),(2885128,[(4,0x7310,0x1b6d423fea4a18b16968e3fa6435421a978d98304db6d99b6dbb6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g4ok : ∀ e ∈ c8g4, c8valid e = true := c8good c8g4
abbrev c8g5 : List ExplicitEntry := [(2983432,[(4,0x7310,0x1b14dcaa31959db0664d436712bcec30169f2a)]),(3053064,[(4,0x5310,0xa06134b7e8b0914ef48cdb234f7629b00ebae14db666c0304792)]),(2897416,[(4,0x7310,0x6dc19361036d83300ba3d5b6dbc4301221f834dc2)]),(2995720,[(4,0x7310,0x101547619074360e6db8236aa4e6128790f48c0487fb662872)]),(3196424,[(4,0x4310,0x80801e86362417d8c574b9910c536dd18235e79a6da940a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g5ok : ∀ e ∈ c8g5, c8valid e = true := c8good c8g5
abbrev c8g6 : List ExplicitEntry := [(3294728,[(4,0x4310,0x610673e8a34c9960f7b0100271ec0a6cc39b00e21eaa600436bf7621f2)]),(3065352,[]),(3162184,[(4,0x7410,0x8b4c20726d9336dd9304c826d1b305e56c41422)]),(3049032,[(4,0x5310,0x19130c0210e122ea7453141936490da26dd8a00407a12)]),(2922056,[(4,0x7310,0x2805e57d14818ae829b68414048a01872d0c3a7f609b60165b081aa)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g6ok : ∀ e ∈ c8g6, c8valid e = true := c8good c8g6
abbrev c8g7 : List ExplicitEntry := [(3061320,[(4,0x5310,0xa190470a69b64d9f4eda2b10c1920358b1cd8b410360e)]),(3163720,[(4,0x4310,0x215ed6d049b443a8d41814022813a3250437286d51203a)]),(2934344,[(4,0x4310,0x35c0004009b6f498a21bc2eae80442118edbba1a)]),(3262024,[(4,0x4310,0x8009ebe66c1ceb5064ca166daa6db66428397d0a040b3f2182)]),(3032648,[(4,0x4310,0x1b410c11189832ae41d10c2db750d53669b6ccc75ee1814e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g7ok : ∀ e ∈ c8g7, c8valid e = true := c8good c8g7
abbrev c8g8 : List ExplicitEntry := [(2785416,[(4,0x5210,0x184352e40cd200c42460226f19b62c61e88c12376daa)]),(3227784,[(4,0x4210,0x614111b60f9b007edf0a0de23464d222830179fea8cebac025802dac7422)]),(2769032,[(4,0x4210,0xcf1afa108de29b6851bb00cdb22c87a126423061b06)]),(2695816,[(4,0x7210,0x506033393d85243f019e395e26ada11817e878255b7b066dba662c698020074a4c356)]),(2794120,[(4,0x5210,0x187cfc0db78a0acc6c21b7a8436c1202fcce814f3ea83b5a2806)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g8ok : ∀ e ∈ c8g8, c8valid e = true := c8good c8g8
abbrev c8g9 : List ExplicitEntry := [(3195528,[(4,0x4210,0x18b54ca004d8a400c21f2119286c900a7a733f8e9fc872d86dba)]),(3293832,[(4,0x4210,0x8d891ba656e43a10db14466900392fbd660402f626db46)]),(2692232,[(4,0x7210,0x1fafb72db7a9a0dd1825ee34c38cae78a56c6c4b30ae0e60641b03a1ca)]),(2790536,[(4,0x5210,0xddfd002abf4b4c822a01aa783ebb0a615df5a48c21ba)]),(3163272,[(4,0x4210,0x483130400f91bd50db04999b6298275f90120237df8a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g9ok : ∀ e ∈ c8g9, c8valid e = true := c8good c8g9
abbrev c8g10 : List ExplicitEntry := [(2704520,[(4,0x4210,0x2020de3294d1b74218991930429e8249c3a25f30db07b10a1bd9a)]),(2802824,[]),(2918024,[(4,0x3210,0x9b6846c511985034480159fc107e8d1d24d826dca)]),(2688648,[(4,0x3210,0x81414100058ff0acdf58ec126d8a237edb35302567464c29cfbf52)]),(2786952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g10ok : ∀ e ∈ c8g10, c8valid e = true := c8good c8g10
abbrev c8g11 : List ExplicitEntry := [(2889352,[(4,0x3210,0x3cd5ec20db6e9e3bda78dd9814081b786f53606d8a)]),(2987656,[(4,0x3210,0x11bb35aa218efcc860941810d3890501b407f10cdb2a0e3cce)]),(2958984,[(4,0x3210,0x6c4403a2d43d4470310cd89c0c71191ba4fed1d320d8a)]),(2729608,[(4,0x3210,0x61c261049b30a8ed119bd36f584c9f01b080f2e53a9e6d4584326)]),(3057288,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g11ok : ∀ e ∈ c8g11, c8valid e = true := c8good c8g11
abbrev c8g12 : List ExplicitEntry := [(2930312,[(4,0x3210,0x187fbfd434200474f44b165b046414da5581d5720cde60de3f813a6)]),(2700936,[(4,0x3210,0x80530c134c88205c90010f0dd0d0688f60490116ef90901b06)]),(2799240,[]),(2901640,[]),(3229320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c8g12ok : ∀ e ∈ c8g12, c8valid e = true := c8good c8g12
abbrev c8g13 : List ExplicitEntry := [(2999944,[]),(2770568,[])]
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
    (hrange : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540000) : p ∈ ([] : List Nat) := by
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
def c9pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (2203210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540000))
def c9valid := explicitValid trial [] c9mode 7 2
theorem c9good (xs : List ExplicitEntry) (h : xs.all c9valid = true := by
  simp only [List.all_cons,List.all_nil,c9valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c9valid e = true := List.all_eq_true.mp h
abbrev c9g0 : List ExplicitEntry := [(2901504,[(4,0x80403000,0x6dbd340eefd3d815885c57e006ae1a090266f90d8210c002bbf6168f9bf5301777800172e946dc120f47456),(4,0x83433303,0x14000911f5300de3414d88e11c004b2fa0c61ca081b72600bcfe89b6d8a463df52d896),(4,0x84443404,0x1902dda41a812c58660088790a4da45bf7ed29314ce76b802eb8e8eb706bcab63526dbe420112d8020ff41a),(4,0x77473707,0x18497c00ef330622800034b793d053ad8c26ae0007387d29c0d556d044045ed1fa6c0369ff36401d3fb84a)]),(2999808,[(4,0x80403000,0x6c1619f47cc400896c0016fec639b8f3c88f901867b68001607e8b60f437202a6ed204faf7e6c01095bf6e),(4,0x83433303,0xd9883bcc8400a99a2beda6cb6eda6ca417c7a822d36621b6a10d094aa47422),(4,0x84443404,0xdb252b4c860b003cee874db6e0824a367e491b6421826db004e4fc181356c22),(4,0x77473707,0xd800198fc0d80751800389d013001187cca002cac003fba81b108461db3a326051c60010b3624906da2)]),(3162240,[(4,0x80402000,0x6db6e87fc38015578911a0c005d8f226dfa41abc58fed8a8927b422302faa7402),(4,0x82422202,0x64ef009f0be948bc01de6001d86c1b36c00afabeacc9935fc86a8800cb8bfcdb608830d0dbd6),(4,0x84442404,0x9c0c05cdee0b9bd8cc8d4c58ab80182aeb44601d6fdb653000495fc0d806397b86),(4,0x77472707,0x1800e40d8c47cacc11302823c000fdb84c8ad30d08c006fbc83b21a0323054d794e81da)]),(2703488,[(4,0x80402000,0x6c35605d040320e14db001733ec9800859ee88c49fd79f2db7ca009d67d820193bc0043bb466),(4,0x82422202,0x143009997b4236db9690095fe89236002ee7db34b17c01e2fe946c0016b5ece4600248cf9301ed7a11e),(4,0x84442404,0x8b4c0b1590c4c0254bec8a97a3f2365b6002949f21a84e6daa23612445ec59b0211eb446),(4,0x77472707,0x36d1e86c99b00c7307911b6aa6072e15f1541b64a867de03dab6d8a)]),(2801792,[(4,0x50402000,0x59f9000059ff7580bcaed4d800dbff74c04d83ef58801d95c4429cc002846fbb040db64db68e),(4,0x52422202,0xd85d442751b0839b6faa461881e9485b200f50d1fec8c01f5b30123729b838e3dd2b2366),(4,0x54442404,0x20b2e666c13077000207e07cdb236e111800d2bf460c830f66e65975b0de1b6db76),(4,0x55452505,0x204b57fbf07323472e62fd9c005f3a8300a07098f47fec000755f081a8ee8e46009eaf1e0c675b21ea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g0ok : ∀ e ∈ c9g0, c9valid e = true := c9good c9g0
abbrev c9g1 : List ExplicitEntry := [(2696320,[(4,0x27078280,0x50dc812300545e40d9187c14f8cd8adc1eb19e236024a7b0448d84b286926ca17fbb1e),(2,0x8777,0x13602dd49f8283650b1a6d1536c03aab7ab8b1670a)]),(2794624,[(4,0x80502000,0x607b939536c000dcde2900a907e291da6d9330c00a99e091880bcb80287f4a),(4,0x82522202,0x69da3000f3fc11d7bf005c1dc46295678d480bd9c00d778483663f6d1416f7472e8e1dc87ee),(4,0x85552505,0x1000125fe4218aa180010bbf0ac1b0640263bbf1186e19816dbc832141a2),(4,0x77572707,0x1a45b60008c0f74500f00b70e130cc9cef0b30c9f3a1c848ec80000f9bcd07fa6db558322ba1ea)]),(3294336,[(4,0x80402000,0x28374c9198324460038b4f0084bc06139f6981d3e0063dc82ac097d3dec603e056e067d1014b2ffa6),(4,0x82422202,0x6c961906476f800109f1a3187801f3fd184087bc4d80810b7ccdb6000455e4860df181d56c4a),(4,0x84442404,0x184b4600678ec4c04293956c2bd5f60dd10038cefba6c0d7dedfe36c0008c6f166c31b78031fe7e2a18001757da),(4,0x77472707,0x1b2df2a6604de4bb65983261b320087cf455b6002057dd6dab50016edeecdb3a10b752)]),(2950784,[(4,0x80302000,0x191c4b001d39b126db0004b379b36dcbd011a5a84a6dd2dbb5922f7a394c0af2a),(4,0x82322202,0x186c03f5bff240984887807e9dce94c09d7af74b0a23800e455ec937a405c5df4a),(4,0x83332303,0xca0d1384c804228b7a2a1b75117021c77ba64d818abc7ba4400ea3dd911b2),(4,0x77372707,0x4001746000419fe600dcebd9980a2fdf904faf800a1381c8d3804f211ea62195e00122f837203406508719b006a9f8a)]),(2721408,[(4,0x80302000,0xd8020d07c18404f00101f0aa01c5f9b1b6c001645f08cd9b9e9b38717ae35a0621a106f4371a),(4,0x82322202,0x1b1b10dc001557b021a3183001727bac431641367b87b6246f50609942cdb6ee),(4,0x83332303,0x1401903bb8a0d8a6d80015c1e6901926fa54dbf76367bbbd20033cd04c094d800c57406),(4,0x77372707,0x118169fce9836d9a906d49b348d82c055bd71b2808f205791404357bf16)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g1ok : ∀ e ∈ c9g1, c9valid e = true := c9good c9g1
abbrev c9g2 : List ExplicitEntry := [(3049088,[(4,0x50302000,0x1803bb7b606d8a6c00270f2581817959b6d5b601dc58001607523fa737620436000725f36),(4,0x52322202,0x6d08fbd1a2d82af417d150c00236be0b6dd320147db3086c000815fed312721800965f324360b81d6d052),(4,0x53332303,0x61aa4e00227fa4991f3c402869bf2108300b2b99b8923e0752ffc48031c3fcc62a5cd807e380006a3eee),(4,0x55352505,0xdbd049a10072b30456600376ec02633adc007ebb0e6da29bc36c00135bf19838ee8ec992)]),(2893440,[(4,0x80302000,0x1fdf691db7ecc3043378002b675284637c00a9bdc099b115123d4481be7383c9b27500328326),(4,0x82322202,0x36d800be7e4db6ccdc18c9b800379f1020635ec60014471223030034ffaa4ffae6268528b35026),(4,0x83332303,0x4836ec8c00043ff2ca0d2055394e6502b840d989197d391800608f6d1606803615db7a340f22),(4,0x77372707,0x46ab6d800251fd591802b95be820e0ea6c32c7b474ae4d19b36fcdb6d8a)]),(2991744,[(4,0x80302000,0x6dbb2003aad8749928c01427cd36053a69781b0039eff0db6db049ab80c993da2),(4,0x82322202,0x30242e690d360b080e4cef90c00dea1e4a23a5d2f8000d01e0c4303d7e4f25430022ebfca),(4,0x83332303,0x23a06e83fc4b0c136c081f0ff76cc033400073e7a1b0bb8a8fc1c8018b7c0c4c53722),(4,0x77372707,0x58309ac3c06d862417b048c1d2021f48c7ad60788c1b62115780593f7269d9b072a5d7d2)]),(2963072,[(4,0x80302000,0x180d3b4f30150b6094c0993f6fd90a0eaf5d1d094b7cc1b340543a7b862001ebf3c47bf3d878e),(4,0x82322202,0x13005ae6fd9009c391891be86f4c3611d5dba936a9b6db64a60fdede0018ffd408db1d22bfe806),(4,0x83332303,0x20b83bc001047958533d884d800a58fd51b6c11000f17dd05eee60cd80048ef3062be019c9fda),(4,0x77372707,0x361389a8fa51800e27ee9b616da8eb2628f6ed189b003dd3fba10c117733016)]),(2733696,[(4,0x80302000,0x1015a4bd8402d50df366c103938f9683a2a211806e0e84ed002e79b82b40181af0a),(4,0x82322202,0x20601659f744000a3af16230c9a87c85180f5bf43113e986db6893609a64e4af02),(4,0x83332303,0x119753b6c3036635cf139b018ad800187ec4270660101f3d7102bc4e6c6cd7ee5a3c4b6ce00afbd7b301d86c1be),(4,0x77372707,0x4ab6daa10db2141b26906e936c916f7d800511ec8d80026279a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g2ok : ∀ e ∈ c9g2, c9valid e = true := c9good c9g2
abbrev c9g3 : List ExplicitEntry := [(3061376,[(4,0x50302000,0x2aebe00794e88135e609306ea5b00e8fef10400d55edf2db6ed360382e5e8b6dfa),(4,0x52322202,0x412a2f9c1334d805ddfd26d8a9b000ca8f6e41c0cf324d0effe737cc8d8a),(4,0x53332303,0x2068ab000e5dd89b002666f04db6c8c4304c0513cf051b06929b600a75ff2),(4,0x55352505,0x2850c4cacf794db64db6e4db7a8c109a01170e2736db0027afba306dba)]),(3163776,[(4,0x40302000,0x18076793c5b68b2720c9086e6db069b6e201e2fef926c8108029f19405777ec7a),(4,0x42322202,0x13000477f851b18c60771a2a535062c815b80741b1926a001b975fa207daf669b6017faf6edb732e952b6c42),(4,0x43332303,0x1b6dd8fd6c304306c9b62b6247bec1a9b69d85ef024df169790dbe6),(4,0x44342404,0x46d0d806cde000445a5a60ece7490803612efb7b60243f8520003573dd9b603341a32610cdf22)]),(2705024,[(4,0x40302000,0x43150162af226c002b2fd5b6014d3f14982c8c9da6c0007ebee9b007bc0f576db86),(4,0x42322202,0x4db2486f19800ed5fea1801f61fc110002d07e44c01247ed110077e978a9ba6),(4,0x43332303,0xb2b60000623ec6c0564bf2861008361eceff314460087fbf4085dc0149ec7a6c1c175f74db64e),(4,0x44342404,0x8065bd1e6d8019f67c110d80036b3d16c025a3d8a0803d73cc606e4e6c985137b6e6c001d5fca)]),(3262080,[(4,0x40302000,0x36d4dfb8024aea02cc03cc76a6c136db0263c901842287dc147f88d1202d03742),(4,0x42322202,0x30099b9a34e9b9a212e321b35a089bc6c32602eef00037ee9180704f66c98fa21b88c0b43dfa2),(4,0x43332303,0x74022f9dcab6c3d6f6dda919127273b04ed2e81500906732db5f1cbd193600b61f21ed68d9a),(4,0x44342404,0x12864040d882f1ec12308665ab28148d8009467b230e0d810ae37f1980d8bc0fb01411f792)]),(3032704,[(4,0x40302000,0xdba366055974466c000dfdee6c0179fbaa1b6c0209dfa20213be82cdb7cc5be8e96),(4,0x42322202,0x186c8d0df4b5ef64b3b81b602349fc99b000b37f136d83f8e92e025b1c44abf70a),(4,0x43332303,0x36df199e0f004f5ed013646bcdfef930001dabcd90563e0074bd26d818aee1560099afd0c560e980421b992),(4,0x44342404,0xa19bf36833043606917ca88028f7800419fa58172738d2813483e4c04bdee0a0c00e87fe2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g3ok : ∀ e ∈ c9g3, c9valid e = true := c9good c9g3
abbrev c9g4 : List ExplicitEntry := [(2803328,[]),(3194888,[(4,0x80401000,0x44574186dcaa1a6ef3037dfcc1121f5a36c000565eab2111e6c5c430dd89b08262),(4,0x81411101,0x844e8c09dfe809b00744fdd33466f3c4c400d5bf91a2793686db26),(4,0x84441404,0x2800104ef9986c536c35cd16c08a02304db62ba147c0d1b849ca36f6c02),(4,0x77471707,0x6c1886c1360073bbcd2184cc8d210f17410ccb9bf79b401a7f1b0e50601836c6a)]),(3293192,[(4,0x80401000,0xc00d81ec281b7c886f8d91110815f7b39c80045df8b2d50c0085dc46d940eae86),(4,0x81411101,0x3600f4d3f502aee6c5a9801c6bf93680baeafa319a80cb9d7341006f99fa681fafd12741c5666c3a),(4,0x84441404,0xc05b7f706dbf69b62c59a600e57cfda6dba440007f7e5d36f880135722),(4,0x77471707,0x46da8d82e8d79b6260ca9b30758575321b3ed802a078be6d90400317fca)]),(3162632,[(4,0x80401000,0x4c4d8003277e387db80a17478a01373fbe421800266fa9b7c9b001a57d9234ee00311ff5e),(4,0x81411101,0x3068d6002fab856d81349f326d800409e6b0101f2a823c5a736db729819ff400c3a),(4,0x84441404,0x5286c69b877fe6ec3b6398bee5463d4531964311830dfa3a4350d19ba3814283982),(4,0x77471707,0x1005fcf9860d82603d80fd8a432c971219cb2189bb7e6dbc11a2)]),(2885128,[(4,0x80301000,0x21b6c86d5f00364bc920022f1f70a076c5d47800fee96e866adc0060dcd1200cf4e000529cc6d84e7f5c817e),(4,0x81311101,0x44fe936d80593fe26d8002f37c8c234c8a7d303606a1ab6ed36c008249fa940d92),(4,0x83331303,0xda40d7cccd902ddec4a040db9233fcbe6828200848e00016dfd84086a1e93606d801ff5f96),(4,0x77371707,0xdb60204334db2193c297d8139036ddca00bb5b3032000389fa63dafc6a102)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g4ok : ∀ e ∈ c9g4, c9valid e = true := c9good c9g4
abbrev c9g5 : List ExplicitEntry := [(2983432,[(4,0x80301000,0xa23a899a46410def4128093eec37488c004ebec536c0020c5e02d77400028afc6),(4,0x81311101,0x79678023e6c0a8d8b28a3c498258a7a1460de1df9ce87726000d8be225de8c000cabe9124fb36fe35b046d8a),(4,0x83331303,0xfd7e6e46c0e4bb069b416273bd38db24df9b50c4db72b60008f7f1788e0800475fba),(4,0x77371707,0x800671fc323e794510015c6f466c6f6abd8736dc2680a00df38013f72a)]),(3053064,[(4,0x50301000,0x48410a5ae648003fbee19b66edb24d9bc2747311b6893032e31e09805588e16),(4,0x51311101,0x11800338f9086f93600376f804000f2179a506d8803a6fb64a6d9244fcd92),(4,0x53331303,0x6c00ef3c4400a4fd9a6dd39b149b93066414bb03988d0181b3eb6),(4,0x55351505,0xa060380bbe0dbc4a49700356cc28db74c810e7800e9bd46c25d0ec726cda3ad1eadb006ec4f96)]),(2897416,[(4,0x80301000,0x3206246d82400fad7f84437a90c3adb0060e1f60c3277411b3dc55a842),(4,0x81311101,0x605e7cc1488b400bcae544e7f3706d824ac3cc8600a756004c9f02c32d0d3d9825a3b0414bb7a81a),(4,0x83331303,0x184d6d1e280bb081bb4da3400540dd025186250017338d88015def97db7ee),(4,0x77371707,0x6115475033024423f5e30d11001dc0f34846ed6c007c1ffdf33046dba)]),(2995720,[(4,0x80301000,0x18043ebdde804b9c26d80bc2ebf846e936926cec000093bfce04d000604fdb8ae9b62cc4c0bc00449e4e),(4,0x81311101,0x7035801aabfaedb6d88d82300078be6a1b3929d06ce196f3cfcca0dba),(4,0x83331303,0x36da243000e04f16401407fd0400160fee9b1d690f501301533dd34ac89ee),(4,0x77371707,0x1b6c96db54d8001c4fb26dd27a6d800130be9e5003fda13a306149e06)]),(3196424,[(4,0x40301000,0x6d99b0092ff85364610e7ed8adb6e96001ea7e5e6dd36dbbe),(4,0x41311101,0xc14b1800c8f94a0084fd9a630a0abba113206fc28c6019e7307c1036e4c4f4a6),(4,0x43331303,0x800bf7e5fb6d1086fd36d51217f6c5d821b6e1e982173cc6d3a),(4,0x44341404,0x1b7e013871901ea7dbe49b2080f800641f04a1b6c0a0dcbcdb6d891be6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g5ok : ∀ e ∈ c9g5, c9valid e = true := c9good c9g5
abbrev c9g6 : List ExplicitEntry := [(3294728,[(4,0x40301000,0xc69e5b0cd82ef747e9b838045e801400445d0e5f301657b0270d00051ef67cc0ee788d810c7f0a),(4,0x41311101,0x9b6444cd2c187d527c060aabda9b009527f0d820c58004aad11f2136dfa),(4,0x43331303,0x4d91b11a556c6a6c07a273c06001b33fc1209e9346c962bf00226ff3d36060c779802),(4,0x44341404,0x802d1f2086c532f673605c1d69edca2f9d86d8006b9f46d817e17447c559f3d19e3dba6)]),(3065352,[]),(3162184,[(4,0x80401000,0x4709b60c2189b6d59b98d556e0007d3a31b00b1ce81711a900496af26),(4,0x81411101,0x2287450ee01087a13303e1f60984fe86fe9580bbd3d1ab3004b77d19302b83da273ac802039f20ae),(4,0x84441404,0xd802843dbf593ab721aba6d45e8f50811922c06dc4db4136da0268e5983ae39b35b6d8a),(4,0x77471707,0x18eb87206a6c99b6c8e0c926e609ada4244f10218a)]),(3049032,[(4,0x50301000,0x89161a19b09f0b50263060b40d83a40e789a342303fe7dba402e9da8381012),(4,0x51311101,0x32b746500b3768b6721891844dd60a49d1b6de2280268b08109da),(4,0x53331303,0x308b6f2006e8ba0526c42d5e8a633e0c8706c643b0d314d2083d1f21ea),(4,0x55351505,0x160000fefe9b071fcdd9a29eb906302e27b648dc0eb2f21b5640bdce0cf20fa6a)]),(2922056,[(4,0x80301000,0x6db6f513d085fa3512939a26d99008cbec19b64b6eabc2805183df2),(4,0x81311101,0x67bc0524d4354a90d05203cef53e6fc6181a1e3a2261bfb5072b6d8336003e4f2200696fa0c6),(4,0x83331303,0x1b106d73610db550210ce7ab6ca8e30d0536d80804cda6c02600a71c0058ac86c4dca),(4,0x77371707,0xd9425b0dbcdc81a62bd0d605760594f201680b4f00167e8c9ec1804a7e41936e09cbfc83a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g6ok : ∀ e ∈ c9g6, c9valid e = true := c9good c9g6
abbrev c9g7 : List ExplicitEntry := [(3061320,[(4,0x50301000,0x86c9433d00fba0026261b9e0829edba49aa8db24424043ed7b76),(4,0x51311101,0xdb608889b60b64d54326600bc2f9a9b6340d8a),(4,0x53331303,0x512b66998f9084db476d826c2cce7a61ca7fd6c0a45a10001517ede),(4,0x55351505,0x1b76e4843415e6f6c6db04d921401aab46446d8ac79ebd18a)]),(3163720,[(4,0x40301000,0x400d02d0cd8074b7f2e40d327b23a0b460d90801302f3490236d92),(4,0x41311101,0xdb3309aec00827a1326e4c43e736db14d801977cd91804d0fb726d872887a52),(4,0x43331303,0x6db2236e88c0e368536d06a2b230804d80f87940e47d6c068fc0021c7426c42e51d25e),(4,0x44341404,0xc1876230018db9b1366f10280cda56d17206880538fb044648fac05eed00db01e4fa4a)]),(2934344,[(4,0x40301000,0x26db9b6d1f286c56db629b0152ba618119ba6310c1981b6969072),(4,0x41311101,0x403463a3880612c8629e73600c6dd0a6d606ef480930491f840642c6849b140840469eb062),(4,0x43331303,0x28180a105ee6d9a6d429b60c9d18032e7822a16c5a7b3c072ec20a6),(4,0x44341404,0x2351cb690664602bbf7e167ea08d36a84037c9d069003373ed8330005f878be)]),(3262024,[(4,0x40301000,0x1302633e8d102df8d1136187e5f3cc9eb000b237cd201237ec9b083fa7a20a006a01e),(4,0x41311101,0x36c506980c6fc20a4434101fa1d9b342b7bd16e611979d24b6),(4,0x43331303,0x11b05807295a7aa1b7601625fca578d000181ff3e4001137d19b6d3105d983632018e86f9e),(4,0x44341404,0x19410b070f674d5057dae9e0c57c00297fc5436eb6003c2fba4142b5a436db06)]),(3032648,[(4,0x40301000,0x100871feed436c5241dadb6e1cc81ca3acef36c4f571b1af18373236da2),(4,0x41311101,0x157dc03a6f61a4048f390066db236c5902a87a105044c3846c901c6182),(4,0x43331303,0x86dd5d5a6b2703a73507514167b84a392f3a449068ed00d77dba),(4,0x44341404,0xccb17a40a374fdb260441be67b6df221a37a45b082348322840fd9fa32)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g7ok : ∀ e ∈ c9g7, c9valid e = true := c9good c9g7
abbrev c9g8 : List ExplicitEntry := [(2785416,[(4,0x50201000,0x3285be8f450708206db2302a0b621348bcceb893005c50792615616c0260030bf86),(4,0x51211101,0x60cf1ee43818b36c56dba726d99086980c8f4220089fd8a),(4,0x52221202,0x234492abe626f65fdd6753c8276dcd0c0b7f0805ce4e10ee736c530378d051182),(4,0x55251505,0x36d16c0087fe531176e710db166268fcc06e359bed824004e1e0200285f36)]),(3227784,[(4,0x40201000,0x186c1a1374d4018cdfa79808f4f44010daa600539fd08212),(4,0x41211101,0x136d03247bf498590dcdba41b4e0113f53b00809df8446d1376e),(4,0x42221202,0x1b029a2e734549b347ecc21fbda880dab8027be60ed3102f5ef8c1393a4261b6dcc12ddf50c6),(4,0x44241404,0x1fdfc035013e0dbb7a6c0015dff9b692dedb61d30df803fdcd59036dd3600963c0db09988f402)]),(2769032,[(4,0x40201000,0xd809c427b3b05b3e00470e9c86adcc8d82a174a10001177b830cea5b06886f5b600fb8792),(4,0x41211101,0x401a21940cb6e9cc05897b4356d324aec3d81b00469fd2db746dba),(4,0x42221202,0x812e6cf6c59c002a4bc9086e86f1fb04886e4c1ce074239b6c90a5d7c003827ba),(4,0x44241404,0x50155dd25b00101fab50c47c790c1bbfd112603d2e7c15833726dd63f3daa002)]),(2695816,[(4,0x80201000,0xc007dbec9357cfafa1a628ed802531a4101008d875013fb85c1ff3a32dbb7d80106f8a),(4,0x81211101,0xacde6655739aa30044f6f81b403583d1516030d9bf2e83301306c5a201ebcd24a0d9a),(4,0x82221202,0xc224d181364822e8f31236a98581f80085df6a023a3d822cce8001298f42862e),(4,0x77271707,0x46da2729b6d188d19a7418013d1fb055b6e8d944491ea6)]),(2794120,[(4,0x50201000,0xdb604b85d0a1f20da004cc118222e362908efccc281b06236ab60044578be),(4,0x51211101,0x4dbd2e4d606dd20011ebdf1439788000ad9eeb6d83cdb746d8a),(4,0x52221202,0x46d8c208f4a614e9b814da310db6ef2800becf7c26052c2e4092fa81a),(4,0x55251505,0x1983124dfd126d8a6c00b67e08c007fbe91008957c840685bc0e91573000a95f26d8179fc82a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g8ok : ∀ e ∈ c9g8, c9valid e = true := c9good c9g8
abbrev c9g9 : List ExplicitEntry := [(3195528,[(4,0x40201000,0xea5e76c1d3f8010d7f64817d6b4828d813333a1318600b05fbb76c0c7836808c3766d3fb96),(4,0x41211101,0x1841639e2c0a61a82a4e80a5707c808143365000aafdb880158c3e524002683fb08d8a),(4,0x42221202,0x26c01337f46c048a7ba4c1414db728301b01697fc483062e0b27462a02a41fb26),(4,0x44241404,0x6db671703e8d598e51c0107f4d460ed30df143466a00a8cc743b340d1c1b446)]),(3293832,[(4,0x40201000,0x21928c030fea52026f5c40c7bd9b36009d7fe3500341d0508001fdfe0a0e830f42),(4,0x41211101,0x18a6949b18850600461d01900e8fd023c66c01c47f46600cccf16),(4,0x42221202,0x25af803bd9f9317ee1a226c0403fb476d82244bda93506a1805d5d08986d93506db2),(4,0x44241404,0x136c06b7fd9a46e536c0064aff086ed349a4735a6adb27230300ff643c45585a42)]),(2692232,[(4,0x80201000,0x1000b49bc99937f30d4d036f896a180143bd089005e30fb1b60750a7fd26e16c1a7ded012),(4,0x81211101,0x4fad191314c38e3a0118018aefa536de03fbf008d67bad002e07a13402545f52),(4,0x82221202,0x4000ab8fdb21b36a3dd8c4db05656ef1540ed287f3a3006396c10b81368014cc22de1032503585a),(4,0x77271707,0x400b3e7cd8191e61298179fb1120f01de730222182337686b4b68000813f930a191f62cdfdec2a)]),(2790536,[(4,0x50201000,0x6db706d822803dff208db5484210c007d93e510098d7084000c7ef46),(4,0x51211101,0x8002567dcdb6a9802353e42fde0099fb5304442e608601bc53d19968c5cc808005b3a22),(4,0x52221202,0x36f143464002033f2517b40c94c50680990671f706caad16a00e4fec86c78808fb21c2),(4,0x55251505,0x186c1c019bce814db0b2bb4c303bb7b04db686c4dfead605590000fd780cc5321a2)]),(3163272,[(4,0x40201000,0x6dc09e3c00c73e08436d4d8f39f5d1c886deb400157bc98aabe0834f0f6769da),(4,0x41211101,0xdb1236484f7e8e962870e8e930411e0f47aa6d859a2e6a90d8a),(4,0x42221202,0x9386d5b3613523da2a0c163d800bc3d4cc79b3ea5b749840cb4e8dcc20407d8b99a),(4,0x44241404,0x64d59cc885903f40a24bea00010bfd01cbb478e23e36c56317a8034ca1046dea)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g9ok : ∀ e ∈ c9g9, c9valid e = true := c9good c9g9
abbrev c9g10 : List ExplicitEntry := [(2704520,[(4,0x40201000,0x80f4008ade06db57d03c974187eb80f6b21bd4c3d1f3430153dd06db635b600176ed009816afdbe6),(4,0x41211101,0xc0df7c003277083f1d0dda60142df6e602ce1800fa4e279b6c88da368312c9bed741432),(4,0x42221202,0x6044ff00050398498862a6d402c2723c0018379b236fc500ab27fb03936ccdb86),(4,0x44241404,0xc11b0dc2803d4df56500d4cf09c8f5eb081536005dbe2c11b6ba936c9c8fde)]),(2802824,[]),(2918024,[(4,0x30201000,0x6ae72ec1000aefe1320f4338e310c05764ffb236001f85e4618c6b4942000bf7c821bd6),(4,0x31211101,0x192f8e002a8e2301f0e8c8c0cb609b005f87a2a1a461861e9c918452c86d146d92),(4,0x32221202,0x1941922867218a408329ecd310d96be79c009e1d096c035c7c562a3f46d4db6db2),(4,0x33231303,0x9b6c4c44b23d1950d88d55d1eb843929fee0050bd4f480c17cf4a)]),(2688648,[(4,0x30201000,0x1b6694f61019854f9b6d16d136013637bb60db24801027bf283642335016),(4,0x31211101,0xd4126c599207e4d8a60c3bf49b004c6bc931a3466a2819bf01a1a),(4,0x32221202,0xdb6660252f424c3face946c00c56f349b7c300158399898ff4706b0e6),(4,0x33231303,0x6d927b6b9005354415161ac1ca300c52bf20344a6321e0470d41b2)]),(2786952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g10ok : ∀ e ∈ c9g10, c9valid e = true := c9good c9g10
abbrev c9g11 : List ExplicitEntry := [(2889352,[(4,0x30201000,0x1382f03255cf00128744681107f6498083e7c914be43001973ec21a259ffce194f802b97ea),(4,0x31211101,0x118a78ff108e93008a47a1b7e94002c9ffa46d8320c486a0a6dba),(4,0x32221202,0x21942dc3614436e980d88ea02d580774ae742610c2f6ddaa97c0034f2f8788c85fd6101a),(4,0x33231303,0x18228b21c986db24db72480d01a698c39f600de5b0088045ef60281a8063b0a742)]),(2987656,[(4,0x30201000,0x1b7480463a1a0d736191b600463ec84002d33f1309f7a1a4c0465f76b1b0abdbe6),(4,0x31211101,0x2003204f035088eedd0041917a100222f649b00ddc7fcc36fd36c0982),(4,0x32221202,0xc1f7be0009a9e8b033b9a1b202522e01401d8d78a0da086d8246d98a08fcc006),(4,0x33231303,0x8011ce7c5edbc48db86da8669bff9d080359ba82a604d65b0a601f2bdb2)]),(2958984,[(4,0x30201000,0x3c03005dbd39ce46d40d4f0e7aed0cdbb79b05d4fed82c8359ea02cc413590f02000cadf9a),(4,0x31211101,0x6c06993a0801aeabfaa6c00cd07992000bedbeaf1841b6baf5005b649806845f4a0035a7a2),(4,0x32221202,0x26dd88dbb450250076dec188c4506fd93626c644ab5027e),(4,0x33231303,0x1400c1e7bd5b7ecd872953c06db74d80612f686d81278ba2aa00135bc884f6000c467bbe)]),(2729608,[(4,0x30201000,0x416b8e60679b1cf9b63e711d8523051cf6c0b10cc1c18bacdb6ee6dba40d7ff6d92),(4,0x31211101,0x6d80069ef60d8bdbb0c1c1b6db264c0338ed03060f968007eb91d004541a2a),(4,0x32221202,0x2c0db916af004417aaa180c52e82db789b60cf83b0f303be74a401f67b0c90c0460f78a),(4,0x33231303,0x6c0a398008c3c06d803cef6c8636d08e3de1b470a6375d1a08b2b70007e1ef1360019c7c4c245cf621e)]),(3057288,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g11ok : ∀ e ∈ c9g11, c9valid e = true := c9good c9g11
abbrev c9g12 : List ExplicitEntry := [(2930312,[(4,0x30201000,0x474b606c72b2054ec10c2ce3d2865bcd9b0c00302faa400638fc09b97e),(4,0x31211101,0xa02585d435b280a203f46c27260474f0005dbf020bc579d3009f7a800bcfc021a7412),(4,0x32221202,0x9d7d90436c983cdfa133601655d49a01800e60454b64304d869429712869f00ae7a32),(4,0x33231303,0xebdc8666d839b6da137ac8106df30c689fc09e1ed4db666daa)]),(2700936,[(4,0x30201000,0x89cd801019fd480201ff7646fde6c1eeb1d8498df9b30a4c8261ea),(4,0x31211101,0x261b10fa088685e3b4ea0288c9200963f414d80bf7d9b4d1d86d936dd2d81473001837422),(4,0x32221202,0xdb6090001feff42c001237a2a41874c4ebd600087fa0c0685ec536d89e1ed31a1be),(4,0x33231303,0x27a6c8453ba6809b6c4d805da9e09b6c478afacd80cf78004ffa0a448000210783614b4762de)]),(2799240,[]),(2901640,[]),(3229320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c9g12ok : ∀ e ∈ c9g12, c9valid e = true := c9good c9g12
abbrev c9g13 : List ExplicitEntry := [(2999944,[]),(2770568,[])]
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
    (hrange : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540000) : p ∈ ([] : List Nat) := by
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
def c10pref (t : List ℕ) : Bool := decide (t.sum % 3 = 1 ∧ (2203210 ≤ (Nat.ofDigits 10 t) ∧ (Nat.ofDigits 10 t) < 4540000))
def c10valid := explicitValid trial [] c10mode 7 3
theorem c10good (xs : List ExplicitEntry) (h : xs.all c10valid = true := by
  simp only [List.all_cons,List.all_nil,c10valid,explicitValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, c10valid e = true := List.all_eq_true.mp h
abbrev c10g0 : List ExplicitEntry := [(2901504,[(4,0x900400300000,0x4080fdaac02d2de862f26030fadf136014f15fa9b6d90803095800226e10124d800295f9a634f29cc1d2),(4,0x930430330030,0xc000f209ed4681b00072a3eaa65252580015274c378f4cfe0007a7e86440116fa3731fd7b21dfa8601019c000410e414db10508e000ba29c84a),(4,0x940440340040,0x306103b6d182335310f20a9e69cde0051f3d18db0092a67c3a6c0000e8bc84300b29ed1934de6d9a043ddf0000c7ffa2),(4,0x880480380080,0xca148bcf306d8a40449d0a6d07a94064539b136c00017b9f6ca8960150b00041fd149847848f472),(4,0x903403303003,0x1b001967d0dabbdbe000028afd4d843124a7b98018dbd8260000c3c3c531dcf747c98d26e0001468fead36da2),(4,0x933433333033,0x4017de9f64a8000491fe26c19f8b0004516507324c7ecd2ba0998240cc0041e7b0810db8693c6db00025dbfda),(4,0x943443343043,0x3602b52ffd2c348556d1c20a4413d1b726c0eeddf6e1c50ee80011ebe8db27babd18ab01e99fe405b6dda),(4,0x883483383083,0x6865266a066c000a37e16d8c44e000584fa98bf0e004f5d1130a57d0461420e003dbb841aa6c0018f7b736de2),(4,0x904404304004,0x10d800635cf00bcfa804a7fbe889797906000268bc5646f9c9b220219b13d9298100c74098416765022),(4,0x934434334034,0x6f7c9095093bf30789841df306e30600118fd3c8008317c9b600207ffd128e8480251b8cd05401c5f000463c802),(4,0x944444344044,0xd800b76bf74cb90c3fa0acc020df7c2002177000179ec027685d046d842c960012fdf4226c6dd672182db66e),(4,0x884484384084,0x283000fa9bc9b6734f3001f4f74666dba3606667b6dda409a61d192c06ca7d40999825780001bbfeaa300093bfde),(4,0x707407307007,0x260035f0f1237698a7d5c8626900027c6fcd30101087e696da2509c74325001e7fb000561cf66d8a22c9d192),(4,0x737437337037,0x230071fa2117b3d060000a5fdfa6da085022e48e00016afc9a14cdd0000a9a3d8f29dcdb109a81d3118003b0d08c08000f6b3f86),(4,0x747447347047,0x1b24a3d90000052bf86db0077bcfbb4802d68fba20cf002567615200567fa3964dfb801426e12f9014b4adecc2033b2e23e0e),(4,0x777477377077,0x304aae82664d847b21fa2306506f8000371f411b011c1fc000e1be989b0062ce1078c02ac0600022ed40926000bc8bf5b0ba2ba862)]),(2999808,[(4,0x900400300000,0xddb905009c93cd434db013b61c803a6c6daa6000b3f50d1d6301c139b969b68ccd820ae80260319d5800012f6d063305b8600299ec40f29a30223b4c78a),(4,0x930430330030,0xa06d986b9ed8bcd9f32be4373600b63278b36000cbcf55b008ade0002cce7e8a001231b0ca1804d675f66),(4,0x940440340040,0x15e34003285fb0c0000947c126001e1aaf2081fa0000935e289479a9802bebcdd882036c0169f8000463c6e081b56),(4,0x880480380080,0x1b000c177ed6124b2000016c3ee94368b6dbd54300bf5d02201b30f00040afdbc8000470f905031e2d3b982),(4,0x903403303003,0x6cc37e6db822924d4093141c4001b30dfac94bd1aa84d45d1e31ae68035cffb25b00cab600091ae9062),(4,0x933433333033,0x818139122bd49000120f0000c3fe52300151afdc60001077fb621b9818101e8b4d5b09f538005cd7b0c98728e002d6d2d60ba3d800029bf8a),(4,0x943443343043,0x306d1e000115efd30c0027ef0796001577b6e80e2740430000f87c0d86d91f66f36c01203e3f904167c00388f90c5e),(4,0x883483383083,0x36c003368f676d8017cade09b01114f4402010df26c1721173036dba65936f00044df711d2),(4,0x904404304004,0x60584e8a98fadeb280188d851f338e8f5b627296df615c660f989b00396743b186099049a3b2001747b66),(4,0x934434334034,0x6d803d37b6a8d0380b3f800149f41262f1bf000f50e895b6db330c1957e969b0d835e8d94d84e6a9b819b606617462),(4,0x944444344044,0x600010aff0607b2f0009366a0a9b015f2380002af75b3b0670aee62d439d31803fc2f800a07d7228088a30004a7e76f36c0ba2d46a0d88c02ad36c22),(4,0x884484384084,0x100ddffb909c5f6001517e8980403e0006c5f746db6e9b6c0dbf5b6001aa6bf4c15e30028de896),(4,0x707407307007,0x26c00ca9fc22109fabf9e26c103636502723680601bf0000755a5360d43c00623a5aa1b001fb4f9930377dd6c3a),(4,0x737437337037,0x200952f38410003ed78000830ea08ce800014c7000030bf241034484865d8780566ab9e488008bea1ff4da4e9059c862),(4,0x747447347047,0x18192347a2000557e2a08e638002e8d18d410f7b7c00002cff54a021d180eb4fa006113f36eb0a1db000935a2a),(4,0x777477377077,0xc0163e96a60001d5df2fd436c756c881c8608c005cfcf852009abd80a41743d025c68000c6c5f74d800ab3c0001d63c8a37e0003fa7aa)]),(3162240,[(4,0x900400200000,0x5830159f85ec11a7b079b74eb4c36df9b0029d67f926d80006353edc095f8010a762d9b00b183618d86e388740a),(4,0x920420220020,0x36d80009cdff1b6ddba06234e38008a5bd1e6db629886a6d83297b464e4603ac9bd8260039af82),(4,0x940440240040,0x40ab5cdc9b6002b93f8a21b5200fd3ede298004c77d10532f800f447ed31a31e606db2443906c22),(4,0x880480280080,0x9b6000319ff4a001e71ef1883cc80013f88fb880021ff144000a7a7b151b08f8950fa7e2274c049cfb06),(4,0x902402202002,0x28020ce00393d00a00208f6a07f70819b300e477a01330002d331e630c7300007bbe4e400ecce66506100190aa702),(4,0x922422222022,0xc07a9f6ad005ebd7f19b0077c7d9318001aa0abd150d847eda1d029367a800217afb44c27f68e8c27bf3b6),(4,0x942442242042,0x61b323241f66743e7236d91c145d8e9acc2c2fe001279dc398776311829f12e8c3033fde001c7f7a),(4,0x882482282082,0x16af0230e103e6e33c9360006e9e1520c096aff3b821e990000053af06236a6f6cbf3aae1b04ac8db876026cbd556002813987a),(4,0x904404204004,0x21033cdd805f9f85360642bc000f4bf95906c095c6ec426c01e4b4b236c136041bab4f24d8a),(4,0x924424224024,0x4c0ece5bf43605b67b048c037ddef553002c51f84800aef95d838acc001b8f580d9b0024b2fb80c1b011a6a0d5e),(4,0x944444244044,0x619ef400041fff65b6001105fad329080780005abe10714366095be00019b5b08a013f7f609a44db74b6db2),(4,0x884484284084,0x11800b768ffd60f1a7f6dca46c01026618d846f3abfda604f3bda88ed119596a5de8a60340be60e),(4,0x707407207007,0x2000419fc9040d64ac005125cd5c60c00293fc8db966da2444981f8f000224f78410c00048c7da),(4,0x727427227027,0x1b0ca283a880bbe38136db5736c00020878a306d1a1b600913c7b32400027dbc1ec0fe4bf70e),(4,0x747447247047,0x10d86483e3843ddf8012b03fe2a6db0000410f20c09c01e4b4345058173b8c00ac76d056db60908db748118a),(4,0x777477277077,0x36c03bca3f1340cd93e72e5f4ad8d7f1c000fc39aa4cf90c000cffdf8603cc281ecd300def281e180de8f6000194fca)]),(2703488,[(4,0x900400200000,0x18c1dcc0019ef42186017381f9250236323473100001f3fa9b0534bec5483000c8fc0db0071db0f8a),(4,0x920420220020,0x2005d069cb604025f2a6dd00212a19808aedb9db30209f40c360001c29f14d803c5e920009ddf92),(4,0x940440240040,0x180675c206ef086c9311fee80120cf6498245c86446c002802bf48685a384c1b36),(4,0x880480280080,0xd80001d5fd1e631bb000920ee621b181b4813770fa16db75b6f93240c68c8d8ca57c60084b5712),(4,0x902402202002,0x2005117bb403fbf001bfa1faa4180544bad6d80002f67c926000318ff0c04881c000656f621c88c8413dd14db00675f7792),(4,0x922422222022,0x10dbd5d03000700bf04c06c3c0024eec5a0d9e41e14ba0f1040db6e19014568dbd3180000ce87f2),(4,0x942442242042,0x441e64da4de58025533505622ef6db70cd80207d0d9a12704c000c5f94a0f3796000771da81b4c0755d3ffc76009258001d5f62),(4,0x882482282082,0x180d21800577b1a682d187cacc18ef00245e68b8944f1c000345f9136c0025da7e40dd3c002d59fcbc800aa9dcdb6dea),(4,0x904404204004,0x205873801a9dd834c98b274a61fafa376b6c21246d1b85b010da6966f6cf3026dd86645dcc003f17f6dd6c045589e2e),(4,0x924424224024,0x4b3162ff00088b9ca300eee3b77e9b37f338008a57b91749c025fb46f4440980432ba0d4d80d6ac0014568c19b001382ffa),(4,0x944444244044,0x1b6d8e604cb5037d00fdbdb07c6785e0013f78ae8128c1e62c85c878014e398310c9d737ec8da702181381edc2),(4,0x884484284084,0x4d80a2afcf93de1edf9ca9b600059fec2300185ffa7505176380007d0e31e29e0a00b1c79a46000cbcf911801184c0001d4792),(4,0x707407207007,0x1a77325003d4e378bcc182c9ec96c75cef4f70bcfa0175dcabe8cdb60000f9fdd9401a25efb508001fff800057dfaa),(4,0x727427227027,0x3583e8c00022e1f66c06bee001a6bc89970ffa00003e37c4c3a03a033800096389360935f80001c3bf4db000c77e68a00de9de0027b5df1440007afb7ba),(4,0x747447247047,0x1259470011a6c19b60030e30000636f04d9a7a9b00005209ea8800dfd580004d272a6db331712f44936cf20dfe6d433efc14f6fd74a),(4,0x777477277077,0xc8a83a083a3f80815f800040fde9b50082199f43369b74f491f1a61a07f66af4b500f7a7470db0375ed1ea)]),(2801792,[(4,0x500400200000,0x6db7c822039000005c9ee986db660e9e40c5ef0da9776a281a23d1b00069d3c8c8303178dc8860c001ec7ec2fa5801ed76a),(4,0x520420220020,0x4db6aad1f0025d98000481e4c191e80005e5fd36506c99b6c330608d18a21c0fe0cc7f366db01bfc2ffad836d9a),(4,0x540440240040,0x136c86739e1f7a1a11fec006a68979ac7ce5cc96818fdfd6f4db666d86fb31ba72c3ecfdb9b000f2ffc2),(4,0x550450250050,0x4c96c018be0007e34a66101073cf000291b8c4600259fedaa21b150db00862e7f4b6d2200873942f0001387da),(4,0x502402202002,0x6906be000b58783640a6cf9b02e10db7585e60003a1fef51863814ad4ffcddb0773573749b01842d29a800003bcf26),(4,0x522422222022,0x50dbb6c03423db666c079083a13a0001212ffd737027d63dc4db62e6c014b97914186ec3001e899822),(4,0x542442242042,0x906c04c98c00038e760d180020b3bd91e4f8059fc000ca7a4700b3070940041ff000e0a2ff730d9b4d80472083d4b63c7e5800743cec4a),(4,0x552452252052,0x860191953ec6c00edbdaa470b6c0001f8f84db01d497bd8008000266f066c490e7b89cc1800038d7ea),(4,0x504404204004,0x100a7cfb66100811de879b0215e7fb4160300f2177a2a6200746041af6e00241f126122f002e89b3cca0d80bdfe8c6),(4,0x524424224024,0x18913db0208182a227a0d41b1cfb706db0000761e0f3068b7191b5c03cdb46ed2264b2018d0003c9bd92),(4,0x544444244044,0xdb6c0d81637efbf7c4f838006842f110da26db10a57f5c29b02c6406f67407dbcd98c01e836fdca),(4,0x554454254054,0x9860c5c000c9b4510003b5fecd4db0072e93c160648f60001181e6985e2300204388d8000cebe09b760ee7b00007fec00009abe9e),(4,0x505405205005,0xa7fa0046de80007faf8a200061ce7a2db6006db89f8b41b8d0308f01a7b67db0096e0ff75b40ddb4c006301f02),(4,0x525425225025,0x20088eda362b01517d921207a0009fc23f0601d639bbcdb0004f1f110c22acfd3d1f40abb8da0122f4326),(4,0x545445245045,0x11b60000dfff46db00025b2ff26e4229e73078cd80022ecf7643fc1885b0006aae55038f86000a6fa7be6c3bf41d7d13703c13b600004cd982a),(4,0x555455255055,0x136f8d800048bf89003a00060b03fcc36b3cedda066f9b600005fbe64609833cf7cf33593d1b81182)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g0ok : ∀ e ∈ c10g0, c10valid e = true := c10good c10g0
abbrev c10g1 : List ExplicitEntry := [(2696320,[(4,0x280080920900,0x241b00001a8788c006478004cdd6e2bbd8020dc00081fa0d40bca6c0083b2ef6300026af6c4d802f2b00019ef90171306800f4ce000113f21620425204f9a),(4,0x922902980880,0x50c279c3bfc0c0038acc000269389360346b8128600063efc96181da000107be0db073dc9f02840000f56f74c1b0036ee37da),(4,0x982882282082,0x8c13a2f5df2ec08000253ef2538051763d629eda362d91911a2e6ae4d9310daa),(4,0x907707207007,0xa5939076c480b0040e600012bf99a300006fbf89b6c9e62f1b40007e39f76830ad300032de64a01da966fe8db6002733fd6),(4,0x927727227027,0x1322099ea33a8d8000c507c14c0d19a5c003dde8f2001667f84c5f7bcdd1b281fc4db74609c5664b000659e03780d84370a),(4,0x977777277077,0xd824e7001d0f504301b039aa10c0176f2106035d1600010275bc103611c72c86c6dda2501985468c5a1b00001b4f8a),(4,0x887787287087,0x1005d1e0003cb4f55a080001cf3e0981ad7ed90436e9703f6042dd83048a0dc40fe77c1fa6)]),(2794624,[(4,0x900500200000,0x6fda30009cbfdd80031bef5592deb8005b7c0000bcfa30a0c036190fee8400f5b03fa3060712869f448d80231ec000115be59bba86c007913e86),(4,0x920520220020,0x19a05fb6dd383f2d6dd098013918001f277b6886bc014a23a14107958000a5f43100ceba3b4a0c026bbdb35b6c1e),(4,0x950550250050,0x6c06bcf6cc8c005735f34d80114ff23368573d620016cf80001ba7e0fca0dbb62008207e0001d43fa6c0c424578a),(4,0x880580280080,0x1e4b3064b60037d57a268be8c00682f3f0b1dd2dd01d2600bcca35f91003e9f6c001575f4736db5486dbb6),(4,0x902502202002,0x6d8620e07ba360da2af426c03125d2dc3c2e00641d0d1966b0013d7416db044000b8ded99b09b7de47b2),(4,0x922522222022,0x4c19db3c2540d6066cec1940a0da1981ec5c68492f004b071140ca4b8020d4f0a9807f20f6e140daa),(4,0x952552252052,0x200ef4ded4a014d4fb1e49b01acf63fe88604d5edd9181514124f8e400000917c1f36c0029a29e4900554f00047b278a),(4,0x882582282082,0x1829c3f3a4e000059fe09b6007708bc93fba0026f65fc9b6d1a18229a7a0530f73e002d5f308c00c731fd6),(4,0x905505205005,0x4d8002c8f98c2666d9d3bbbb076e24ef00bb7800350f7693eb802703db980fa79b9665de6c8d82d200ec12),(4,0x925525225025,0x2861b7d56748d03629b00097bdf9b62cd313c4909721b4743316736c8647c436),(4,0x955555255055,0x3600f12f0000b57e6941826c0ccb57b75813a6f6edc801e9660000fef8ce3f7007c07304991eb0479861b000050ffe6),(4,0x885585285085,0x36004fc7d188058ddbdbf53500f42d7dc4604e53c29419a245b0e4d8001127fa6038abee0a92f68c000659fa6),(4,0x707507207007,0x8db60985648fc000166698e3afd804f8390629b029de3cac460d169dbc56db64953ae006c5cd83306da2),(4,0x727527227027,0x14803bccf9d4c52727e141fee687879456000f36e24c3119d2b095dec000a7fc6936c474fa00266f72),(4,0x757557257057,0xd843876c498d591c0002107ba61755e3c0000923fa499ccc36260009535e4d3347489f6ab9f982),(4,0x777577277077,0x1b7400d47be65b6e59b6c4db60f236000ca8f72b30000b97e1e687df81a83617568002f9ffbd6)]),(3294336,[(4,0x900400200000,0x1003fead8f1305fc022db98232836002b3f8b6c0316891e29005d1e0012321f05b6d8a1d53806e6c00067fa83270130ceea6),(4,0x920420220020,0xc24e7c0520e47f927be41b24c12b9edb8a5ee76986822072dd04b6db6f930468bd81b0022ed806),(4,0x940440240040,0x86001d5fb1140d150d016b6000e9ba32306c6b9839b204b600d2846000134ff097030069464f928709e200f72),(4,0x880480280080,0x187e5fb643011a36618f22f6e007e1a346600bc5de9651db0160f8001eb3a08f97007a1d1e250c1180025947daa),(4,0x902402202002,0x136001c94df210c960b1f46c8db62837903a1223600021e7f11000b038000f93ad3a011df01c4cc1b0003bb7ba),(4,0x922422222022,0x1b20523e30002f2e6140832dc73cca418000887c96097bd800210fdda07f13a49b616f9834149b1360002bc782),(4,0x942442242042,0x36c0327e3ec046d5c8009287e24c005029f890102b71f010002c2af0793a66d92),(4,0x882482282082,0x24ba7f61b6acc1c27809babf988003abb00015f7da8accf40000275fe074cf00f07c2c61bc26d82),(4,0x904404204004,0xd81c8ed419184a9e01f36c7e2c1fac876d801e88ff83cd8056c87ecb6d80000887d520002a73e6604b27a1ea),(4,0x924424224024,0xe0dc88e1c860000837c18800a0c747a4014d847aa17f746e65f8e60056d3b59b1780139cd801e25fa2),(4,0x944444244044,0x315b4b00141ee140739bdb766db6c88c192cecf9a10db236c00771d3e49b6dbb6d8d1d2f980de),(4,0x884484284084,0x132123ca390c026af0005ae3c5180160ae966008f5dea601607b6c6035efe00007a1f04d0f26cc00582f80db000fd7fff2),(4,0x707407207007,0x140d8008fb2be84b8c0649a8372f201c866000324d814804584c868f3237360016daf266ccb97c00ec6fb06da002527b86),(4,0x727427227027,0x8368fd92db6dca21806eb943dd19e69405be9cce7623013614378aa005fa696d01813a503e4d8001c818000201782),(4,0x747447247047,0x6180007d3e488600141ef766c00365d3dcdb64980e487000149f588140d9986008537fa5b001fdfdbd6),(4,0x777477277077,0x403249dc1da055fdcc588339b73681b8866000187fb0a84000ae3fe56241f8037887da336db04c00d3efde2)]),(2950784,[(4,0x900300200000,0x263f60006564f03600403bdb066c0d636661cc4374e6c07380bdca6b9c0011a1e29a07b618cc52),(4,0x920320220020,0x3ad3507ea836d80006527c33c70a0e0033d5d8a1200eed580064ae44e0a2ec74036d832c0fa004f2efea6009b03c0003e735066),(4,0x930330230030,0x1b001e018000494f8a43001a7fdb210dc64ad208187fb30f4c234f400008c27a9b0567f9826f61a514cd41cc02aeea6),(4,0x880380280080,0x2301dcc27c48db60000ddbeca860005307c4db608e9c7426db836f3eeffd493387362acce1926c7b6d8a),(4,0x902302202002,0x237de43d7a0a4c5ce936c8fdbe000557d166d8003c42f4464c6a0e59d5736eb2383082a1c0014c34d6),(4,0x922322222022,0x64c5580177ba40c9a00048c7b072c099ac27bf506493746018d7d836534469bcc6d8a),(4,0x932332232032,0x1dfbec3f6d8298eff728d0768000953fea306d511801381ed9c824cd7b0f13608439d885b6dba),(4,0x882382282082,0x36802e300045dc28630580290cef7d201c1ac00968dc344005b8f3e126f560599e000366f14d800617c0000e9fc4db2a64d9e56),(4,0x903303203003,0x1bc1616ae850d80a21730c530000babc9b8b7339e753820ef26d8869060424d3f14db15421df840cb0d81133a4b4e6),(4,0x923323223023,0x6d8003f1f23bcdc1c2c240e7e6c0276b80009fb454a62b21e1b09f01e000262690cc1c45800e6bcc4db33109fa83a),(4,0x933333233033,0x23aae6000011efea3d3e8c14a32ffd83360002225e090c00acbdd26c9ea318001bd7a10600028f7829b8584567336),(4,0x883383283083,0xd12da034fe30019edc2f9b6ca3478df000e52cc2530197780c03f8175a674dcc00c13b2182c8237fc72a),(4,0x707307207007,0x9b073908b94c04acd1536de9b601bf197f5fce86433c860e726cc5d80f5dacdb6e4cdf83b476),(4,0x727327227027,0x1436660ac9fb24c394dd1d1360001fdf04db00009ade22240c07000ed5c8860007aac7a1b00423377fa),(4,0x737337237037,0x827df0000573f24836d5fcdb6d56c00c507c54c00363a7e9b639f22f1b982bf3c800000927d8c502b24af80007e7712),(4,0x777377277077,0x340dbc76c001d89e681048059736772d80235180009d998426d872467b0f04398c1ffc7f12601a77bd3dcd2e7412)]),(2721408,[(4,0x900300200000,0x50db3c39be722db650e8c003bf87953601773c00043fb852600181380001357b34d0a33763d18c40300db12a6d6c4f8b61060410b90de2),(4,0x920320220020,0x1b6d4da30a694ff3035042e6fb6a98362983d4f00004acf3301229ee136002af60001ae7b1b80947771a),(4,0x930330230030,0x2061cb00400e0001b7e6146c000315f54db6db52804613c004735c69b0109b77a930033aede4d405b7f021e753e6a8b4742),(4,0x880380280080,0x8a18983b1ba3220279290f2302d1fe00009cffa52020000276df4200110b1e0f98047e700025c69a5005dbc0003b81f36),(4,0x902302202002,0x36020ab8001e2fb16c8d9b3603fb4b6f51206c0045fef4660d8de001d2ec2930006e3f14dbb5b00c9d7b16),(4,0x922322222022,0x188000020dfb3600d11c00043fd06a400356e6f83b0e951ed98800ef3df88c01cc1cf3726e1000f121e4e),(4,0x932332232032,0x1306e4000014c3d16c017f5bedfc47cd41c600122bef24c303b801871c202021a05b13d0f36deb000251fa6),(4,0x882382282082,0x306000641ec0d80a55c9ec110007fdf34e3598ce86840030c8be019ffb000188ffb6db0b0922711180a404792),(4,0x903303203003,0x1b6c0182ff8000176fd4500111e5a4a604d48e8706d8031fb23f99b626d803e7f5e6881588c0bd99b02b07e96),(4,0x923323223023,0x30004758bf19b6c54d33874d857224e7000267bea88600713f60001904f8643e5f7cc765b00ea9e803024d712),(4,0x933333233033,0x6dc814ba58c0000d43a0cc4377049e3520d8abcb98000725ef20377e687c217c354000091087a1b00b88fdb26011d77421b379731f6a0ae),(4,0x883383283083,0x46dc80000b67d86eae001349fdbc46d4462e6db0000b57eab600dd7f000055af9640185f000603e874836db06),(4,0x707307207007,0x231ab19bdd1cf460a2cf60e6db06e1ed70a40424ce000e3c5c2fa0085ce600611a7800671f57172736d044ee),(4,0x727327227027,0xdb003c877cb36c0d470ee26c29d7800ae5fd901128bad9b539c3002d19f5080d7fd4000079ffe0984a6300236e000122e8046db16),(4,0x737337237037,0x61b0030dc1fb26dfbcdaa869e9ce946000659af6630fc84ee40040ffb24c050bb000302f31336),(4,0x777377277077,0x4214bf6d01036db1536c0048ef6e9800e127f466126b00469cc6da709b6554bb1cab604f00600027e3c0e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g1ok : ∀ e ∈ c10g1, c10valid e = true := c10good c10g1
abbrev c10g2 : List ExplicitEntry := [(3049088,[(4,0x500300200000,0x6d147f6a0c0a00156ef6e910c0336330230709e00301f3a4da0bea6cc864a04449f6c9840063db899801875bd82),(4,0x520320220020,0x186b93c0023df8c98046e7bbe1200ffbf7d1e6001e17d54175da322360b2e09ec32361282967b86),(4,0x530330230030,0x243f8000d3fdee8e3f2000385fe6c82800031d7f46193c2d5f36e83be78009f17d24025e9719b6d8a),(4,0x550350250050,0x1067b01a477c00007e3848039a6fe69b686959f326db249f3e248db6e84609a3e57f5e1026c00000a17d16da041529ca071fe),(4,0x502302202002,0x18185fb4802edc004bdd683fdeda9847cd0930557ef355043844022ddc00182aed6d81780b77ca),(4,0x522322222022,0x9ec1fdf1fa1a2a000853d02a648cbd5f985bc830079f3eaa886b3a4b99b6db62b6c09a2e33701df7580006d570a),(4,0x532332232032,0x460a2e4d8426000227f62f9b0004f5f6f9080089b2e94980134fee9b0001525e6f2340f2e1390781ae3c000e6fc1e),(4,0x552352252052,0xc08dbd0c5990c85c0017d3b1260449030000410ee11b842145f4071f6ff4336006e9fb666db666dda),(4,0x503303203003,0x800405b00004e3fb1fd84ebf37a9b6ecc06d1f6ccc0c6fea3602130e86c88026a760003ced18c1a37b4c6),(4,0x523323223023,0x324d00008dde49b054e8cdc8fcc7016cc10a024b17b6ee6c01aefb07c43369753f7225c9b0da9b2006408702),(4,0x533333233033,0xcab71cdd1b1cbbeb0001eadcc82c9c8003c140f91b6e10800f6ef628c5c7bc00258d19305dd7e0022895ecb681e),(4,0x553353253053,0x618af43726dab3609ff58001a5b8045001f81980003ced156807f6dc00156aef441d4e3000419b40ae637f8c01042f3f23683d44a6c5a),(4,0x505305205005,0x18c08db005515afea604b5c00427d46c038cac0003a3e602cc039be86d99b60017efca6db5303adf3e6),(4,0x525325225025,0x61b6c1a019603fb74d881976000b21f29360006cc8f166db0009cebfaa8657b020db5b82a606b9fc2f3600203f76),(4,0x535335235035,0xc1b6f968050501d2cc024e3da1b6c636b75f305660db373624cba14fe0000805dc9b025706ee236f05ebf19f9a),(4,0x555355255055,0x6c30a02ed86405097c0003f6d80421b6d43f4e8ad430cc4f907aa6da3a8641b1c049cc2300f63f7c2)]),(2893440,[(4,0x900300200000,0xdb1f511801d369c0f400c2fc018d9bd9cc0d60b50758090ff0000537fd6a1b14de320062bddde8f4c002e8378a30eb7000060dfb2),(4,0x920320220020,0x6621c1ba7ecd11b6d0db6acd80160fe2989bcf9b10ed81067c0066b1fe2066b1c000da7a11e),(4,0x930330230030,0x13051c49ff08eab50000452e79a615ac3e0000b93f8d8117fbe819e4c02771700002abe438d8003173d92305b6dda),(4,0x880380280080,0xf61392bf53433b5d5cc12601a137b30050d8014db3f0e081b621b8fc019e5c000629f326c0215980010a0ec1f3781b24bdba),(4,0x902302202002,0xa00018d9df034e51fed1b5720c088e6000aaf9bb3015ce3a1cc34d35078a6c337ec7e3615a43070db75036),(4,0x922322222022,0xdb00e583d34db64da0db62cc856a92a6d014c8fd8e002fadf5ad8001b23f923cf190de85737001ac3fb06),(4,0x932332232032,0x1b416ffa30001bfbe1118015eedfd9cc1753dd0c40fe2f526db17b01f65fdfaa039c3002e373240171bdc2),(4,0x882382282082,0x1b034d4c7e4a360002a57cd36002c0feb66a2fc0096c742a21b28da19d4605ddfb6ce316f400a01c97d550db16),(4,0x903303203003,0x6c0067bf6a3831736db236cb116dc884cfec4508fbd1cc800578efab4d9d3cae036c01107e8d6),(4,0x923323223023,0x6051ef84c36ef36dba1005201fbe6a218509956e00886e51000384f4300f77ffda),(4,0x933333233033,0x4c043eecc1c61b34a0002cdfd09b7ccc36d90e0d822018cc21bccdb86),(4,0x883383283083,0xc000d3bdb2203095d6f301fef02b26ccfb5300011c3c166354c00659d39b601ab2f0000823ca8ce3e800af05fa2300654de6e),(4,0x707307207007,0x389e1cbcd103e72e41926c3266321d18267ec001a8f227200af1d720d0c3003d4fb67d43056473961fae001959f66),(4,0x727327227027,0x807c01a8e80006651f74c5a4180aefdb33066eb7b6dba6db6009c03fd1366db005784f536a1ba),(4,0x737337237037,0x81b648dbbf30509d4ed1caec00f2af814c18d567026d9f20007cdf6c8db86),(4,0x777377277077,0x7f6d8034f70000d17e64800accf226d81b00004eefbb30e4be02cce07c060d801aa3fcde63675e6d130db00009e57c2)]),(2991744,[(4,0x900300200000,0x1b1619f00080fa116d82d09d8000bfb76b36da7c83398a0043747b6648180234d2ca02080035e7b066d8715c7d0221800afbf6ae),(4,0x920320220020,0x8cbce840792680000ccbdd10c318e60bf6d06001db7e48a0c0a801afe2617ce00fd73c4c2860640aee75f1a),(4,0x930330230030,0xcb5c003591f7210dbf421b6f8c36705dc0bb90b11cc04004df98000474d421241f3004a5fb536599ecf9872),(4,0x880380280080,0x8005c8df236db07c41085531ca6c2047721b3446646203a329fade1c2735520daa),(4,0x902302202002,0x208c8406fea7b24580032dc004d5a802811e4c0065dd091ab9c002d3d8f250c0131e7eb36c4446bc00049e76adc8363965a79802),(4,0x922322222022,0x5069599e886462a600d64380001307a18624fa00003d3fa26c001655f64800b8d37d948301a8895fa131e43a6),(4,0x932332232032,0x6d826e84f59b6298c7f4269b004e9afca293e00903b3094db6ed00805edb06601cf7f6e160cb7a18a),(4,0x882382282082,0x595ec00eff3dbd6db6d136dfb740799bdf3965b7c87060bbcfa6a21b0068d74b44da9b5a2e26),(4,0x903303203003,0x1b30002d29df441656e689b6d80a0db3730885c008d381d0c0011abf099c1c29b088c1fea6),(4,0x923323223023,0x200fcabdbbe801a0fb0621b0439fe8a230d74cc3f1520d8160127e6986d8fd783da5a410c4611cc02088c0002aa686e),(4,0x933333233033,0x46f5643750db16d80070cfa26c01176902401d34ba3a46168c8c0010af7505520d8a),(4,0x883383283083,0xc0eeb7b686098efb62989882fdbb32c5b3a05b6ddac2ead71a6df0918e6daa),(4,0x707307207007,0x6db000ae5ec397781050389f36f0d8000e8c7e24c0051c7bb2374d36e1a36d92),(4,0x727327227027,0x2360717c3dfa6c0009edbd9e608a5e0081312fe20ae4ac0018e7631f30400e001fae6023002d518f27388351580055c0f5980a93ccde),(4,0x737337237037,0x280d45e97f8260095603f54a180157f27f26c000179f926c55d1346f8c5736c3689b20449553e81d860c04e2d07ea),(4,0x777377277077,0x11800ffc7a82000a75ec5cc0315f6000131fd260083c9f9e492808f3443d802820d553f1a2002db3a056c04b1e0006f47fa)]),(2963072,[(4,0x900300200000,0x8c0109f45985e5d41b343882e709f0f806ada36090c2d41b7091804bd1cfb61f27b000495f758253fb00004ae7c2),(4,0x920320220020,0x608c0b93d0c8a00276dfec1c9800041be86c004d1c00033cf6520d801bf6bdd6d805f5ddac9b6094182),(4,0x930330230030,0x4502ba1473ef280d2124fb6c9265a6407ce120f3400058d3c5cdb6ad0c0001087f694496fdd5daa030950dfd6),(4,0x880380280080,0xd812c3d47d1602357de3c8dd81a0ec324d9b8db78400003a8f7ad41b6a89447007dffa901cb1effd6),(4,0x902302202002,0x30002f2bec9804a9a5f77868b601517d1ab00f277800340f2a4c5238bf0800c23e67000740750272000ffbe430080623fe9b812),(4,0x922322222022,0x101006371598530281e60a603853e000089fd5cdb4430be4000ecdfe1e706d515bba006105bd82db004c2d8000385f92),(4,0x932332232032,0x30cc195833b97621980da0c000c47b59b384301ed81b600204bbfca0266f0043cdfb74fc0f1b7cc5147b280001067b51fd84686fd92),(4,0x882382282082,0x1181b00fef2815186e7033e4b899b06a3674315a211751d8cd806e3c0011d39d2db5c8a760004f0f41a),(4,0x903303203003,0x20012798000250feac01653000441e14d8005f51fa2d03709b6185e9980001447906071938000263f54775f3f118a),(4,0x923323223023,0xdb2c1f5f3a2000fd07c3e4df9b620949e7500d43da0c28121bbf8000d10eb4db17f85180001e76a04a3c08b43f0a),(4,0x933333233033,0x6c00d55fa1d1bc016283dbb20584e8c9b60035e59fd446c2bf5580034c86b06906d74e689b6c3d1609f69c18025c57b06),(4,0x883383283083,0x61881f000f1b3d9a0c06e552f8260f0d90c5950bdb0001427c13058573448985cf3992c9cf8e0000bb4fa2),(4,0x707307207007,0x4d85bef9d87625ec872f9b6e0d8bcbb30008189a3b0bd9c870b0d99484e76054db266c772e3bc2e),(4,0x727327227027,0x361451f80035e79f18140fb54b000aaeea0c8428d001dbc70a6db810000038d7b25050c161181d1b2),(4,0x737337237037,0xd805da91eab6d204ae7fa530712f00003857c1db011eaed79b6c00128a5f24da603fb5f63150c4d7d68f4cc395802485a12),(4,0x777377277077,0xe6d1e51ae8300618c0008ffb1118001ba07f3a80015a91e89362404488a7a25455a38086c004fcafb6)]),(2733696,[(4,0x900300200000,0x12005617ee8db506323216f52239750c005a87fd460278d34762049e1cc58e1c68000d0bbf590d8036827e2),(4,0x920320220020,0x4003d75800048dff9356c8ac00093b951170e0264e71e0a1b0072f65f572385ac0559e0010a35096081b10a37462e),(4,0x930330230030,0x143688af3a000027e7dda600871fb75a807faa7c83a450600ba0dfcb41b5e1b0ddcdc20bdf3c430c7f3041702),(4,0x880380280080,0x1b0081ef000097b84d83754bbd8f4224bb000852729b61300176010419ec0034daf4587b2b90db67c40005969f536c439c5dd0e),(4,0x902302202002,0x18328b46d0c3358e001f86e076d80badda79b002d4f3fb3cdb001212bc5a0110f4350d905a048bf40001387da),(4,0x922322222022,0x204e49e0003f5d2d46c08dff4f8a28370f36218b9b1edbd800424e809925af500646db0000a97e2b4088b6f9066),(4,0x932332232032,0x118038f51f230e1286dd181a7b940d99043726dfb8860003e9f344b8d0002aebfe2),(4,0x882382282082,0x6dbc3602303a5a200f59e0005abea460062fedba4d80239a7b11069a0000a7beeb6d0772d6e6e6c28d13f702),(4,0x903303203003,0x361579f70106000af1c08a0d80be7a18000128fdb36ce02bba682fb600b3fdce6c14831a3536005fd7b66),(4,0x923323223023,0x30db14803ddb979b6db02394e466095c006c3cc21cdb109f86000f80bc82a90609b4055b79f47b30cf94746a),(4,0x933333233033,0xd0301b8891ec6c05d3ef03a606c26f0000bac7a9b6005b198000149fea46031bd67dad8096c6000607c291b6140c0f474d7e2),(4,0x883383283083,0x30000fdb000071ff491b6d944297c0009793f412d7c00b1bec188020aec9f2428c86004327ea4e3e000794f8363b817e81aa),(4,0x707307207007,0x1b0374fedcd8000425fafcbaed013ad539eca6dd886274fc7db6489fe00c59c0004aada0c69800a2e9fb191b2),(4,0x727327227027,0x37dd008032f3a0b2360038e4fd5b6001d69cf7646080cce8c990d82f2bc0005e7ed99b6c0104f625a0b9b9da),(4,0x737337237037,0x2e670057779f158aef5940d134e09b608d1b6802615bf92649c07c12fbb736c00066c7ca601996e00056ffd8e),(4,0x777377277077,0x6d806efc57e88db6a98a8fe1660068bde291b21f8e02940e8484fd9a73b6c00374fba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g2ok : ∀ e ∈ c10g2, c10valid e = true := c10good c10g2
abbrev c10g3 : List ExplicitEntry := [(3061376,[(4,0x500300200000,0xd322aee41b240ecb7b604004ae7c9301e8fd0246c0044c9ef1cdb626dba),(4,0x520320220020,0x50db6261884e0e0006bba337c9b4c86db510db6e53600a1fbdf268c078afb66c82335fef96d803358f82),(4,0x530330230030,0x182a8e426eedb608014813ed13467cdd76c30683c80000d36be1200012bfe99b899be4d732),(4,0x550350250050,0x36d74396c00038d721b72936c6c3209900000f1bd589a2c8000408cf13830d7760020cfd035646c01c8a7c0e64cc37a802),(4,0x502302202002,0x500058de428015effd8be9b6c6a18b9009d7db13308c67f6d0d9436c8300c7e7597ca),(4,0x522322222022,0xc800daa7dfe43f70001c6bc14d8a319f0005347a5ac668fe62cd80381efa36d8ba271f2a500f25801fdf788d5a),(4,0x532332232032,0x10da361021dbb0f21e2100004cfe221479060000356f87200051bed804002f2b00012876310cfec00df79c8c0443fc000293f78e),(4,0x552352252052,0x13000132df2647a00078bec860cc00438c34136016f9fefc7f303fbe00107fd130178b9f078d93601b1dc0006b3e906de2),(4,0x503303203003,0x1e86f36630dd8801885e0008911f2551cd8001c4fcdc72f321f1b0410b8003a2d41d36002f9d08c167fb0001207b66e),(4,0x523323223023,0x21b6c840079368e88086f5ef4d812b98007edd88a00acb5e0430000270fdba6c01e257e9b6d830f8380007b5982a),(4,0x533333233033,0x9bd3537360025ed8f4e0f344e000b0bb90c1647200000ec3cdcc09b9300052c64321085cf18401c3bf7bc4ca0dc2),(4,0x553353253053,0x4433932f119014652e74a1c154c5600021e74b36c004c1c688c017c27e98187fed1f9b09bfac00354d77b4c3f420c0003ac722),(4,0x505305205005,0x2443805cf983636dbb4e1a15ce0006b7b89a3075151ef562302bce9e76801b0f81895f808ad8002cfe247ebf5a),(4,0x525325225025,0x36c0dfa0799f781ccb8e469b777343b38f61c26c28c06751434ebc99f3064d800815ee140b8371a),(4,0x535335235035,0x6da071dc0029abb0c33fd80297e609b6c06fc2fa3cd80123bda340429f006db32f750352d8009ff8923aec00fd77330dd09e26),(4,0x555355255055,0x186415cee95e335019734c00286ad4118a0db68c7db9000326fff46305036127f6060db6ec47a632286a0d8a)]),(3163776,[(4,0x400300200000,0x20129cfa092026c6c00dea7331b6f424897f600008f5f49a0e7642b6096db5637af60960573d41d2),(4,0x420320220020,0x1b6d81b31398f8dc281075fdf7354800f6b983a60ad5fd0c043042cf011e26bc5201f0e5036c061c2),(4,0x430330230030,0x6c260acc18c01b668c8801057bdb9b000515e2cd817017e98f6c02fb6e61888d801430fd021b6dfa),(4,0x440340240040,0xa1b043679e43603c3743765016061cc0400a9790e9260e35b47c464cdc1a3203f5cc0014af702200ce3f6ee),(4,0x402302202002,0x1e06007f9fbb641b6f53105e300093bbc808f768a9182a56f9cc0402cc3520f777e3fa36c02aaab79a),(4,0x422322222022,0x80671e8d9b189ce862c8d8009fc1ec22ac878c6bff36cda0db70b6d86c6681f0b301369da),(4,0x432332232032,0x201069e0026eedea4102f6433485f9a36a6800097b1f2c9b9f9c8c0fc798003b6ef6262aecd191080a8f0df12),(4,0x442342242042,0x509ff9aad5cd6f718249f006bf59e29e2eb8dc001281384581b000882793e1fee6c11f45e0000a7bc6a6ddbcd8495bedf92c32a36a00e),(4,0x403303203003,0x4000eafdc4c75b4b9833805bae7433007cfb1ac8d80087f0001027a84300019edf4a23750c1e0e980023fbec02),(4,0x423323223023,0x1b602201b8000179f41b600cbba3b91b236022dc5df6cc19787618c2955b00025c73f4db76804714afc2),(4,0x433333233033,0x6156be0052158000176f92d89807bfad3600e1f330210ff36c96ca041e14c4ae8e99f888d827406e45f1a),(4,0x443343243043,0xb659d0e3a1db0c1b397b304643ce03f5e8f20b6bbc005b138d85eff0003fbe0000607e06c00edefab100006539faa6005cdc000709c6e),(4,0x404304204004,0x400717f688802e4a9de490c345b6d14d8000a61e49b74cc00652833cda606a036000101f0a),(4,0x424324224024,0x186481f4be001b9ff67cdb00b3edef4c04e10e0000685d4f140d8280807682984627801107ec31601913fb56),(4,0x434334234034,0x309a9803a8d881935c8002ac1e7c3100266e2fcdb6c57daa7304c35f7e0360037dfd8a81ae690a27be),(4,0x444344244044,0x230dd37a77726db1300e527a998019b79982a383762198729b600755ee13076f1e0002e7f66)]),(2705024,[(4,0x400300200000,0x30807c86450d5c01e1adcf8536d800681ef76b01163e000194fa26db0017886f63986fec6bc0e10f1c06db67e),(4,0x420320220020,0x635c86004601a83c76db331da7ea0f4d80d12acfe634aec0026efc0613938016078de46000491faba300b5bd8a),(4,0x430330230030,0x3618c5bc86c05b4e000a2361826db008c6ed30c1546e000a75c2c46d5609c3c0071de894cc3936d01d90ff50d6),(4,0x440340240040,0x60623e0104e0fb1b70c48b7ecbdd0c1d0db6ea6c0efb5c7a9814d5e000baf3c150c4c463c00059bf124621182c0010c9f12),(4,0x402302202002,0xa532800116d2fc760152edf64cd80d08b8c700b8000389fe4db000081fdc4007ab97824d4188eeb57ec6140afdb86),(4,0x422322222022,0xd093cc89c49c84700585dcaa000aefd0d952ebfb5825c603990e72685136fe76cdb0741ab46ea00687f0000353fd2),(4,0x432332232032,0x61b9328395b600c05ffb08603197e826463cdfe60002723403123ce6c58557ec01f08e821f04f001cb580000fc76a),(4,0x442342242042,0x14bf0000fcc3c95012e6d000026c9e6a41b60688bed30648c008f5982310d81e126fde312d746ac7ebd83c584b8001016ff6),(4,0x403303203003,0x306c00e3fbe8b6002aacaf14315d1b44a0d98a61a0000dbfdc3036db6480e4fc0033dfa18068380041ba6a),(4,0x423323223023,0x1b606db78843000281fe888ace8066d8132a0f09b74c306d8b2000672d782),(4,0x433333233033,0x6df086c3d81746d93144dc8315000937e0000b5bd530401fc0015178460399ec00a7d39d24dce00576e68ed829cab80008e8ec31e),(4,0x443343243043,0xc09ffc002219f8a6005585f548a045c2f0006e4e891c430800097ec7c246c4d80577e001575f84db6e14810c454d09e76),(4,0x404304204004,0x11b6024051763ce9a2bc039c391db30cd8c1b6e5b6007d0e0710c021641e4d42180985a6a),(4,0x424324224024,0x1b6cdb602260def11418096fefb04011613dea679e0c80017d77f65918010b5cfed50dc07dd00006d1f82a18a),(4,0x434334234034,0x6c0411e6e904524c87ed0b3fe43c36db288673f3330c1ce6ee00006fdced9103361d3c7496e7cec04e0bd832),(4,0x444344244044,0x4223190d990c327e9e00007bbc6fe7078a84b4573007b1692e62860af25fa191b483423adc60c0a38c0031edc0cdb0006a9fda)]),(3262080,[(4,0x400300200000,0x180a1d7b62f469a30000685fae6dc1606c0013893dca673c9840005ad45f661800db5fe7b6d8000fbaf36c084ab0002bbe816),(4,0x420320220020,0xdb40d976c0022f7986a280c0058af609b0c21da7f51e7e8021573a126f921bc79843435000001927e158302cae0002bb792),(4,0x430330230030,0xdb0015e7c00014b7f6ba0454025d25310c1a6d583fbe0169f1cc60de346db17e9985e1e000cc9d2cc034fe000c4799a),(4,0x440340240040,0x213fc0cb7360000fd7b536db74c9e21e780818031a7bf2cc074274111b0001e01eef9b6ca73ca3982db6df2),(4,0x402302202002,0x6d1b1452005d04c0091cf7fc9b6d5db0002264f3690dd43d41b9b01486dbf0cdb6cdb6d8a),(4,0x422322222022,0x26e8db689b654086c0005b2e10abee004ae0fe6c43666dd2642cdaec002cdfbd0abfd1b36),(4,0x432332232032,0x4a36c00b2b21b141b00003bb7e210c042fa3ff6ca000960c6014c1131d8001b6df0250600783c7bd48ab21b604001aef92),(4,0x442342242042,0x1b00e1ffb005b00bbfbefc22800014a791e20221800184713cdb6de886c00ce46f3623707840f14cc1ea),(4,0x403303203003,0x58180438f8ff4c463ff7bf683a2973a309720c002320740b0ee7500039497ba8234de00332fa0998077a3989b6e1e),(4,0x423323223023,0x3d9e8816f29a732536d9c49abcf84004563ff4cb000000a53c8da047eb000171b9fa62c74ec3d36d94a055ec02),(4,0x433333233033,0x18c00c30836fccd161ba28400836fdbb2020dee7ab4805d9ec00315e54d81671e076e2260d8002d1f0a),(4,0x443343243043,0x6a1cd009efb980008d46c0180751982bcc2483200003ca7e66125fe00c638fc18c40f801b8f8cd801cd7bd10883a0001b91fe989b75e0006b8f32),(4,0x404304204004,0x43600193bdb72201fe5b8001295f44a3e4e000b7fc4bb0680001f6f9221b6e68211c1cf9306cb38004b7f018fb7db842),(4,0x424324224024,0x26007b5f64940db6dea8074fa1e8a3c286938003a686c02982cd980f31837091802961f6c6c001e7fb66),(4,0x434334234034,0xc9baf0041cf81d01136e0091be666c00bb7dbac5a96d1ba24630089fc8090001cbbd94c219a145f2db60002b678a),(4,0x444344244044,0x1e7e045dcc0d92c00da3800171b89c2f3fb0010b4fd9b6298b0d7b00009dafb9979abc00124f80000bb7c5100377de76000181f82)]),(3032704,[(4,0x400300200000,0xdb000a2bd0c02e6fb6c98e1bf80042cc000149fd2864e7c4e473601a5e7f8ad06dbe79b4613a36ded08020f3f000036379a),(4,0x420320220020,0x18537c01a87365860003e7f771302196bd11ba0003be12f9a6c204be0022bdc2b600229de69933e3001e9f70130073860013aec5a),(4,0x430330230030,0x284875600577bad44ccc1643a730232676004650fe13dcdb6d825000191017ab320c51cf00024ed34218a),(4,0x440340240040,0x4641afe5f3ee6279460024ee048db001560fdc1b677004f83a9a801827bedb02926042cc800011578b200157de66c04ebe000fbbc862),(4,0x402302202002,0x13611be5cee0a4db662000813ec50600e3791e6c4347757000ccb4150c102103e103042d7b4116efd816),(4,0x422322222022,0x30db78a60cc180012f7b548012ed18000145fdac07b29e24c1b67b6ccdb6e5ea000477f6ef6d80169ed7b2),(4,0x432332232032,0x23a321b82006223de8c4001067c49b470cb7d80054ffa31511f4641d568d81301f037a4a),(4,0x442342242042,0x8825d398009ce9982b9c13400719f0001597da8a85e60013b9ff56400058d3dd86002047ee560880f4214a7d09a9e786926cc33a38000fefb02e),(4,0x403303203003,0x63905e600004f67c0cd1f80e596e0000971cec7b5d00023ee789003977b05b00c2fdc0860080e4f67236c000258f330e7fbcee),(4,0x423323223023,0x1b603f46bb0cbe8bc0983520e82b0905f0a7a0d0dd068eb606d5f0005f3d48c1c08b047e64602aec101b2),(4,0x433333233033,0x1b0735adcf88b65746291b3f8d41f424000578c0002617a326d160201d011800530e87cdb0d76af4ff9800122227d2),(4,0x443343243043,0x1060adc6b6d8261c7860015178d60c3a4c08bfccc46c521c6a0dcb2003104e06),(4,0x404304204004,0xdb0017efb36d8014e70f7502c73db736db16740df9871980452ec18210c0000f3bc1362e),(4,0x424324224024,0xd0045479bf590ec5a3442003f1ce0001837ccfc2007c9de17f18364e0fb000751c4230012e17f241892300109dde661da),(4,0x434334234034,0x6c031a7d09b6d8a61625800df798db6c0344f3fa88789ce2600171f3462013b3000fef460a6c079591e26c003c5f76),(4,0x444344244044,0x202e6689f15b7c88821c4ff43936c00275b1f6c60d8008bafed4a18000264fd9f360c7b21be9fb611a2c00ca4e886)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g3ok : ∀ e ∈ c10g3, c10valid e = true := c10good c10g3
abbrev c10g4 : List ExplicitEntry := [(2803328,[]),(3194888,[(4,0x900400100000,0x2338276e240b787ee4581b411b979233704011e0b072a4600641f84d43321400199fdfa2),(4,0x910410110010,0x48095db281d6c6cc373a60eb8c009bdd5011500750afbf590260001e8fe061568c13410dc2a68401bbe60120304f8b5a53e),(4,0x940440140040,0x6c2309c002b9f39b649a4a7b049b0000b29e82e7e00212afc1f30198a742b10de315274607d07ceb6cdc85cc0020e3ff2),(4,0x880480180080,0x36dbb230018afbd4c0925a0000221f4230068fd6000131f6b4d80127cbccdb1fff7c00200dd25e46dbe4de2),(4,0x901401101001,0x30b0af6e4db60000b4ff54db74b0316ae248002cb78b9b291d86445fc8009c0ec00009ffcdb60fc42df46a),(4,0x911411111011,0x18e7be8d810360c60b30a64c0db03a4d23e1323736aa36e43b74d919ec1983b62fdb7000a6fa62),(4,0x941441141041,0x4c3e77801491d0cc7562c002b2d8159b8f7a0cd0000871bc59831b743602faba003c33779b8c18f46ada0726d92),(4,0x881481181081,0x32c21e003b3f609ba01ce4780010c1c4a87201428f30800437b0ff7e3e66f8400035cf936039670a60c75600232f62227ec1d2),(4,0x904404104004,0x5800059ffc19568c00162afcbd48356eb780194d2ec0de2796b000df3cc59b6da8730aefbc5060483278d4c00bbdf04c0008fbfd2),(4,0x914414114014,0x1b0297e47642df68c936da2ca213b0c136d910ea7396b0886f7029b4b1d6d702),(4,0x944444144044,0xc438bc0039c736c19b1a362887f4600333ffc4db1d70de00043ce90981085a2943561042647dbe43d0860daa87e86),(4,0x884484184084,0x2000c21c000308f61005a77631e61c9ec0076dcc29a0385f602a610111c82891c014eb8936006a77ec6e7f9b36),(4,0x707407107007,0x1b6001727c104f83db96106f0004ebf934011e7b0a980c3ee1040c02a38f6c9b600010b7a20d798029d740a),(4,0x717417117017,0x40115b000427c06d80090f78a46c1904575c2e8783c00629f123f2347446c001d3f9b6d8013ba792400b6760007e974a),(4,0x747447147047,0x61488c007f9ec40a22d00298237abe6e28bb1c0018f5b044da2605427dc1233d1bc6461966f9802c285fc004eecfaa),(4,0x777477177077,0x236f9206d74c0016af91901dcff0000e17e0d0c0171bd8358e4e3001f4f4a1efc66049852fe01d8b7be0a2b80002627fa)]),(3293192,[(4,0x900400100000,0x1005cfa2fd321b000d28f148db35214db854234c2c0e43d584607db36),(4,0x910410110010,0x23051600266ec32d81956f66980be7c00110fd987bcbc73dd982e4f00697eef628356e40dc8915e466012578c481a34641ea6),(4,0x940440140040,0xd8002b31ec6c80cc2fed530007fbdd097b46deb4c0bfd1cbc8db6ddcc3007fbbd8ad14df13d0e5e),(4,0x880480180080,0x30e845baefcea002f8bbd9a4d8000db3f046df21ca38031cec3936091f6c3c736003fe1f6e6db6c0001747a2),(4,0x901401101001,0x118020e700013b380d8a223f3948c04307336de26db3501a00e00043fc49b05effda83a80607e0010ebff6),(4,0x911411111011,0x627f34602baf6000a85e29b0000421f936ca8e838000907a3e623025cde61e3fa5e789b6c254776905246232cf7ec0a),(4,0x941441141041,0x1830accc360a800325af890028de1f9449eb21b20ea3db7e982dc78003f0c0000f9fa09e6df2),(4,0x881481181081,0x5001d9fb026cebd07457d303460bdf868b7362c1000297e266ca783cf344c28eff62103e8df2),(4,0x904404104004,0x1b606f265ce660c55c0b68a955f4232cf504e1080898b97ea8f87980be4b71adb0cad0b7bd8833d0620100ff442),(4,0x914414114014,0x5a16b260005819414cd80b8d800655cedcc1bc680006acbd9adb000b69f84417bebce46059d395e466a35f610d803a8e16),(4,0x944444144044,0x6dbf26d198cf57fef786025143dbb5b00166793b60637f8000fc7f26c2d5f8005c9ed8c8df2),(4,0x884484184084,0x8611f0b0bd5236fd36106376148a92c3ec3844626c003aaf6e8545f6db520550f02),(4,0x707407107007,0x1b6c843000b7fe530d8e70018ead8836c01e0d7d59b00ec1bc0d00616d3e88c1b008fd83f810a2de),(4,0x717417117017,0x6d0c3ded1a026c317a5d696f30127df6aa1b00bbf9980b36c246f6000eb1e9440066ff9136d82b001f6f99872),(4,0x747447147047,0x1b0204dc01f8660000f7fe6e10d0d8002b9fa21337a36000402f832009d5c6a14f30647cc6c00756a7e2),(4,0x777477177077,0x64646c394c2361de6d9a5ebe6e496179b166352c6004e6f88db6ceeb008f2a9a04767580007eba32a0888b8399e)]),(3162632,[(4,0x900400100000,0x46c01e4d3c14c012483c910c00f65f78b6c295b78001025c084d1e80012b103c1b6070daf78fe4c11004e8763edd182),(4,0x910410110010,0xdb70264f99a30d988fdcdb62608bbc00ef0dc293601de994f774c00234f16),(4,0x940440140040,0x10196ea02b61241cd0d36000cd5bf01d7ba6a412095ce22ef09f45c86dd9b001db25feb67455fea6),(4,0x880480180080,0x2828012353c0002d5e5118a6d93b1d0e8360042c63d14db35b6f5f33030dcb000cbbb1c46d82),(4,0x901401101001,0x38a8c01883a18a00cb9eed8c3056e92d8464b80208c9cab4100019abf8227e606a0d3df60008a2f647556cc1d2),(4,0x911411111011,0x8000228bec4304db64a549b6d0db78ed06db00016578ad81737e70e),(4,0x941441141041,0xa03e377008003d8fed10c00840bc9b405a2c9a8526d800fefbe302007a15d0385bdbc1b319606a),(4,0x881481181081,0x8d8001553f4db001964f04db2855307adcc01867d09b121426b079b6016f7cecc09c0d41a186112f7422),(4,0x904404104004,0x6d8021a6c3186bff2b400a9138000145f82c374f0014471a21b0004517bb6cb02a3c09b60b1592bb4db6dea),(4,0x914414114014,0x4c626edd2416f2dcc5101764c23c4db4024d04e431c2189a63dc8cd8369598000675d251604c01e76a0a2360221e39812),(4,0x944444144044,0x680054c58000babb066212f0149f8003daf3a3fd7e86ab6c029b31faf12f6a166d801b9dbf164603b5380021236019be6f982),(4,0x884484184084,0x298ec00bb7000145ec5940006fff6e5e6da9b07740e066046eea58428f314a5d3800f879b626c6d00008a17aa),(4,0x707407107007,0x2300284bfaa406fb940c1383088c6cfe84e11c9ed8000510f242d5c01f8e6ed483000aae9e827ab0818a),(4,0x717417117017,0xd80f222ea0c1bd812521d85736c001a2bf430b839840f10cebcdb436da26d8001027c9356),(4,0x747447147047,0x1a80924630003209d062830001af7f0a07f981631f42402a89800994f42401d57ba36e10f9bbda18099fdca),(4,0x777477177077,0x19bd4e00966e32201f5e5ec7a6d880c4e79910001ab78241ea43611e20000275f24e0cb1278d8b36db76)]),(2885128,[(4,0x900300100000,0x260c9dec0025272b3250518e80001716f727c18072bd2d2303813000b3f940c22e5803c371a4600667f7f06db6c000221f56),(4,0x910310110010,0x18c1b10517a0063bf7ac8295dcdd2d8495a07b366a05f723e0002d5f9161b6c930cd63a60c02),(4,0x930330130030,0x6c2edaec00021fec48d8000833d99b001bfbed409392c000f1b90b5b6c3eb5f431ceec80013e9be4e6c006c5c000251f0241b96),(4,0x880380180080,0x59c9c860b604421ec5a6db120644362498fa56dc982cccc1536c198bae7204457c021245fea),(4,0x901301101001,0x6c01e07ef9b094ade469b6ef88f71801599d814db60a182717ef910db6fc408ad8c0014c3b036),(4,0x911311111011,0x1cd07c7d7600306d9141b310118dfdbc4e834c37cc16e8316c004f57b74d83bbf7dda),(4,0x931331131031,0x7eba3610d1c6660460fc3c0060dec1b10000a13e536489ef000743eb660acd7604db60007d9f76156bd8330d6aed200467a7da),(4,0x881381181081,0x26dbb36c000857fca6c03d0de710c01505984236037446d95ccde350b4de045811c89b76e),(4,0x903303103003,0x781f094cc096ddb1877c02b664336b787c86acdb4fb77004c6674023600007d3e6cc303dbbc00087f42686db56),(4,0x913313113013,0x50f4db6aa4030366c59b708a0503985daf9cdb6accb07d800887403af700d8b000581a5a),(4,0x933333133033,0x20fe410fbc030ca05736008a2e8d6661b0000567f65b626bd7bec23118003227d2e3cc7b00190e7403231bc3d762cdb66),(4,0x883383183083,0x131631e40001c94fb28017995d694372606c5c69802ed9ddeca30008d93d908007e960002c0e812ef9e2),(4,0x707307107007,0xe81b326d8be69c1b0275c47d26db66d1b14a032abc007cfcc699a),(4,0x717317117017,0x6816a11836c8d800fbbf08861c430072bf7c1655ebc00dd77388503e6867f02),(4,0x737337137037,0x1b6d545036c03002409e895b0002a2fdcc00ae7d08860002ec7dd48310804e7d0d430000a23c98221bed92),(4,0x777377177077,0x3400015cbe5e10b3b0b43fbc048b09faac297f629a76d8a6c0920e60d5808d3bdb3e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g4ok : ∀ e ∈ c10g4, c10valid e = true := c10good c10g4
abbrev c10g5 : List ExplicitEntry := [(2983432,[(4,0x900300100000,0xd34360054c2f62cc1250c002d5f20ccd804fbe56986e0a3f60b1304ba3166d20dcb3013dfd82),(4,0x910310110010,0x1b02938b631237ecdd01111b2503ec00432a78b900cd7e80002b37dd36002d2ffcda0c04d721ca),(4,0x930330130030,0x1b20361d5c04c0439fb166c14ff4e214187359b3c0cc81b4283003bafb0a6db7aa2ee03ca7e000ede5e2e),(4,0x880380180080,0xdb0dc0760d880713e0002a57c54d801b47fd96c240bf8000b57b90d92d400001fdfb2dbb480002f87c8a0c0011c17c2),(4,0x901301101001,0x4d990022c7fa5364b2837e00642b60d30538b701840b8b1b5068cc00737d04b93b59e60e),(4,0x911311111011,0x28615bf575e04230ff001a4dd14f88c0098a9fa10003e6fb4385e436eded815834a4db308608fd0af1a),(4,0x931331131031,0xb7fc025807e2b61003b13d80006f7c8c218008fac000153fc1b314d323753e443004e3fbd9250165163a6a),(4,0x881381181081,0x8683eb17395b60d3af407ca185b9cfc0a36034af3b91190c39602065f400fca032c027747a8a0db16),(4,0x903303103003,0x6c15a5c004bbe2204bf96000bfad84610c130c270985753e72c9ba4907ec10074b91230025ef0000555f33604121e16),(4,0x913313113013,0x2aebe00384d8021009cecf9d171be0071fa1a60913ced2d10d3800888be9900346bd9a1001e5b7fad60da2),(4,0x933333133033,0xdb60003f77ecdb609b60029abf090603373a33520dc2c001a7ba8c0ab8f32428990de26db6d8a),(4,0x883383183083,0x1b6012ccc7d28e0f4028bb1e0461b07437c9b0c782c00139fb02808db58000d4fca8527a30002c27c4c06d32bc0001e77e2),(4,0x707307107007,0x262532ba28c1ab9246808c18026ae8335abe004e6b8988aba0053e8e837436141eff9926c0df307608e439479ca),(4,0x717317117017,0x5b6b20062b6279100469ec9f6c19816fb220d3800a31ec9b6d1ad31e43789b00366e036406),(4,0x737337137037,0x6032a5d4204e2f9bc7b0a5bf6000222bed98014dfc934ab6d5086dc48bc6e),(4,0x777377177077,0x4006320f25b221de581b08f203121ec0c15f7800ed5c85be6d80b8b6000b6dec0bdda836d522b489bb80a)]),(3053064,[(4,0x500300100000,0x1842a994712c86f2759a526d8000fc3de2d800ab5f69b64d5cb800f1f7cd9b4b6efa1a9b600199cfca),(4,0x510310110010,0x43fe9955954f628c0aaff6688002abcf136d938b22ddce6c70c538f3310c032433f35431f4fd60003eef4a),(4,0x530330130030,0x80f60004c0ff46d8144d70006aa3a73cdb00165bd89c33212d0c9c863d73c726c0007b17b060df2),(4,0x550350150050,0x1001133e7304b923ec1c8db055d38b8cce789c0004cdf78a6041474020600d1cb7d9860c6064d8a),(4,0x501301101001,0x1b6c002d1deac179ab61b3e506d187984c8e426c111800274b7b8fec098f00240c80000fe9f09b6c48d8001df1f76),(4,0x511311111011,0x90004cdffd88600114bf1286c010a03ea46008d39f666db0116fd0e4374f21b54581b00b0247e72a),(4,0x531331131031,0x1200127d9822db13c2cf615280c6b3ce4d8012bff4a86db78706d9a623e0e8db636d9a),(4,0x551351151051,0x1919bbc0192d5f236d93086c1dbc2b17ee5482435d60230d0a4000a39ec8db12cf9dcfde),(4,0x503303103003,0xc0bdda0246d1f9b6e8446881bf8c86866000bdebfbb11b61860020d9782),(4,0x513313113013,0x1c3acc1cc04d35481e00e6d5e86db54613bc2b21aad865f11d0cc36049015a02c1a439fdb16),(4,0x533333133033,0x6da880f8080f70b7c99b0496bdb6ac9b600022c7cdf61b68936d846c000a807f2),(4,0x553353153053,0x8000c537e9b0c8fb9d305fc4cc20c1c13b0a4d82dd8776026c5dc0fad186d83602a17462),(4,0x505305105005,0x602b3ec08481a0000babdd18002dd7b022506b604f3fcf4db23d8b79b2401738b7ba61d2),(4,0x515315115015,0x1b60179edd89807c4a2664600460ec39b600c99ec094018f5800185f6b43677a7dfa2b3657af18001c4fa9281b66),(4,0x535335135035,0x4360010193d8d890a1e952000b93db530c7bdb7acc212f6c00048c7f16028e7e003b0cc0d21fe00857ea580a413081fa),(4,0x555355155055,0x3603388b503323966cb44380091dccd6d8002fa7b44dbc119d5d60d4fee88d4005d5800409a3260ba3982)]),(2897416,[(4,0x900300100000,0x286db2141fa4600b4eec225002eb3cc1e2800bb7ec08dba711b18c182),(4,0x910310110010,0x1b4094ed80e851418002f99ff49f9b601231980a46c05a86ff060c3fc14b19cf27cd846326614f6db228556c42),(4,0x930330130030,0x60db6c4cd9836d9264069600213b2190e000c31d0c98a0000228bdf0c475060120b9f149000aa3dbb66d9a),(4,0x880380180080,0x1b00024efc4329f90000faebe14db930a8b90d936c001ea7ec8c0b2bb3014d06ecc9d060255712),(4,0x901301101001,0x8c0008ddec04093d6c337360646259e4e332f21881187ae74c36deb6d8df14fe24dbd307741a6a),(4,0x911311111011,0xa18001baef86793e436c536d8001e37b943000dac3f5407f1767ee8c00e9d93fe11418a57aeb4036c000c52bc5e),(4,0x931331131031,0x26d97f28bb7214fe20044d7bdfa60c8af6246f980764748793e18080d7c49e2ebebc295cfdb64f238b980a),(4,0x881381181081,0xd80e16f7a247601cde84f98e19f00101e8491b76e6e028031e33021a1801eff9c26c80508b38136c1e),(4,0x903303103003,0xd877a3a190655a36e8430913cf20c005f2fb04c1ce3804f4f91360058dc00058fb1440f45b00157b00004a4e56),(4,0x913313113013,0x43646146fb0006defe1362e60dc0009856c698156de00122e6c6a408065e6474411a04b15a1c80240baab080d90505a),(4,0x933333133033,0x1b644c9374f3001c92f95a0e807142168a88adf0000906f30595e021ad5fb242cc800560d0846daa),(4,0x883383183083,0xc7e5e008ab999930d1f0004367b9283563af001b7df5ac0983db5621814e3caa3600a5a7e2cc4158e66b06c00dcfff2),(4,0x707307107007,0x1865402b7a6ac05f67bd826d212db600c5d3db260b0ad1f9218e81875a6d81d185b086d80050cf92),(4,0x717317117017,0x21c20063da03e6d801a5547b3a86ea86001197cc281f6d8a6db16c0a14300039f702),(4,0x737337137037,0x120783385bc000245f470655cc9323836057e07783102043ec054c0088c007ddff1a8f01345e001f8bfea),(4,0x777377177077,0x10db24005def926c025afb21836d1cc0fffc00524e13011f2e000392f44a6c0221d42d6dbe6)]),(2995720,[(4,0x900300100000,0x28006ed77d11b0053379dcd378400bb7a8362cc269bedb9b0030d7fa9b200f4dddca6db66),(4,0x910310110010,0x36df2c304362a74b30b569cd8bb6032d517f260312180024a794c06c2c86c1419ac7614ccd63980a),(4,0x930330130030,0x62032791fd0886c0001757b21427c17afe7a196f0187ab800025c72b204d0174ffdb9345b5a0e000875b912f9b01e81f666025ae0009fbdda),(4,0x880380180080,0x243f9800125fe9d004cf2d804a002619c20e7097c38008a16c3778812b9c000169f829b54d800bc47cb61cb39a2),(4,0x901301101001,0x60b2970003f1b16995aafe000c1c76336c0b0e7000745760060d8000188fe2584f463cf5c270e6e1360ceb68d92db6003fbd7b06),(4,0x911311111011,0x14135c9c000c9ae96840deb1b11fa0000adaf51d2bdb148db6f19b6dea62000c12bee6c06775f3f6),(4,0x931331131031,0x81d80cf33c1cc6dc260573f6cc89f90ed067e8cd6e69f31fb04a36f9501484e003e81c23ce300d87980a),(4,0x881381181081,0xc85ffcfa0d80159b8000577e6981ccafb1789f7c01216de8c60d80229ded4a0007067cbc402297202d300027d7aa),(4,0x903303103003,0x907de970821e364b9da6c4bf95dc605cf300054cca09421b99c2968db26c81e56000f7785605455edba),(4,0x913313113013,0x2c1800fc7bf10c09c7d089b02ea0c20030420a14f505736001053cc1eb70065b800110ec42600419edaa823940008fbef96),(4,0x933333133033,0x30475bb5b40ca5e7180d360bc91682b6db6e5838ff418bc8dd3200065bdfb606c031505f66),(4,0x883383183083,0x366127273b6018d1dc8430016a9f04c0037bcfe440ac09983624d5210c000f93c56d82),(4,0x707307107007,0x36c530003c72f37f36d99b6c008267d5100c0649354c00db300179e00011274087d60160980013bba02),(4,0x717317117017,0x437c30dda10c0a66b7428d9a4c0f37a7956048c7305153274000452f9286dea),(4,0x737337137037,0x1b6c160c1c7b4640199600234d806c1072fb1442250a018e74d8001a1fde280d43f6863b47e003de9ee6),(4,0x777377177077,0x2c0076560008c76088c01bd4f6e9b616472fe61e8740086d30000eab914db2302717080936d982addedc3e)]),(3196424,[(4,0x400300100000,0x410c652ddc0002c7ed53000d070000a13d1580230f8001e38f236db749b60805acbda26d80f39b3f8ac00887a00003617ca),(4,0x410310110010,0xd8cd25ce9418046de7d936c65377780c1ab7b6da29a292d90e9c43014637ec66c712ce0007ebd0eb600150df92),(4,0x430330130030,0x142e30b003cece135088800140fb0302285ec136c001607e0a000099bdd2c2034ca173ad80407fb16),(4,0x440340140040,0x4012aba39b6dd9b02c7bdb336007ed4ff79876de847db0ac6b660ae1830076fe5fe65caa6c3a),(4,0x401301101001,0x201c0687b7098f21ba64325397e00083be82e00df59bed4c04547000249e630967e002a8e85305344fec3a9d2),(4,0x411311111011,0x172f3000df85f8c5e9fe0062fbe89b15066f62046db26da2a539001c801fb84d9800cd0873a602328bf26),(4,0x431331131031,0x25668de2d83761800aa0ec134db03ca7fbe8b09c0c00ef9ced50a4407e86dd29b3bb73761d4020b5c002a7f0a),(4,0x441341141041,0x4d802179ef72418230005cfb066d8008dbee9913eba56db64801703e0001d47336dea),(4,0x403303103003,0x61669edf26c01374bf8c8015e5af207f74608f44c0284f3e3005c1dd29b6e0218a),(4,0x413313113013,0x6c00fa7aca0c00c020fca206fe3009f06e04e4600aa425da8a00028dfe230964000410f844c1f2636de2),(4,0x433333133033,0x301470f50f6d80c6d8002aecc09c46000084bfd6ce2ef600100fb08b29ae346c10004f7bf2e2000fd7d81b6daa),(4,0x443343143043,0xc6b0fc4464a68000f50ff0aefd9a30471b18980f4bf80081800abefa4103604f5d7c2807db800abb61ba),(4,0x404304104004,0x6506e59c4ba80bf36db020a3b78026a84f37c40000903c0db007164fa736db64d9a3dadf0a),(4,0x414314114014,0x300aa4c3dca66c63330061fa3036001ad3c536045ef807e3980c41e91d0cc00c4df6e6d801053dc2),(4,0x434334134034,0x28c6006f0001e370245da004daaf0b317e006c5e9300c5fa1826c085dd246c07b5ce9be360004c17d1e),(4,0x444344144044,0x11820b3e000425a01350c136d41036dd10106980098fb8c4bb3800b9f21b323fd002377b12410054101c4e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g5ok : ∀ e ∈ c10g5, c10valid e = true := c10good c10g5
abbrev c10g6 : List ExplicitEntry := [(3294728,[(4,0x400300100000,0x450245dbec101ce4ef7e844df6d8605f6cd25300b738f048028a57b3360063db7fa6c05c357b836d61789d772),(4,0x410310110010,0x1b300d5960e74200655c831500a1ddc1c506003a79fc3c51af37c6d694f1e4503b6fffb16000be75e4fe),(4,0x430330130030,0x5ffe01b578c77a38000dc7ee111891817e9b8936c08db6c59b6fc46002a4c7ea),(4,0x440340140040,0x8c000573fc1199c2d80300bf1a2201a309d880a1fe001757aa419a61bdb3d8f340c01c31cfc4c347e00e3f305286da2),(4,0x401301101001,0x13000601fa9801937b95900110bedf8a60334ffb978b4f21801607f0db60b144ad019b6cd64b5c01e0af6a),(4,0x411311111011,0x1b41bb98fa78e8c1882915f00034ed85581016272a140002f67d96227cf00067df04e53ddd800e7cb4276c07c00af06),(4,0x431331131031,0x29639d9813ea5f7088c01775f6dd61b6c9b001ceaf98887a00013878be167f40001f37b35b6c007e47aa),(4,0x441341141041,0x1b6c002926fba84025068e14802104e8aa022a0e652003cfcc38a00a0f7b44db6002a6ef992052ada722),(4,0x403303103003,0xd800b47f0880097d9ecd36583b1772825d20daa608f577136c14836d928d835e2f0000feec62),(4,0x413313113013,0x4c025fba0c005c6c0003f6f16461d4184c55e18c066c000ec3dd4197a384c1b51b000494f6a62f88f6d800044ff6dc544e7600012a75a),(4,0x433333133033,0x61f67cc4db6dea172640066c9ffa6d861a6fb1ac55ff4303004c9ec4234a7cc000018379b503cc01d54e7c2),(4,0x443343143043,0x10c00bfabd92c3951eb4200a2fdfb4d8b7281d1ba618bf00617d0f0ec0b72a0722689d5c01335f9ab016b63002),(4,0x404304104004,0x6f6b122b878830d9644425ef46d9680003107f20ffdd684000fc7be36daa608e388f82868000016ffe2),(4,0x414314114014,0x8db076757c823d736db762537b24d940caf1aafa819b6040361d88c35020665554ad6047e),(4,0x434334134034,0x31ab2643d236000e35ecf361678e43f36dca980e89fdea6db00821f5e8920d811c555b146d82),(4,0x444344144044,0x1b6d80f1b8008923e69822ef0002bc7ebb6047dd72261b6e98c63d000c3acf82d00b78fe740118f52)]),(3065352,[]),(3162184,[(4,0x900400100000,0x2780d201ba08db62904dbb68002a06013d7434c01cb5f8adb729804c80bd48619a),(4,0x910410110010,0x1003a2a6000c6da4a0125f800169f41a41be1d05f9236861eab21eb8a0003a830000c5fb0c61b14c329f80115bd348e1c0419c001f6f6a),(4,0x940440140040,0x1c91802e66a19be273b3000074bec9b000d8bd9360011e4f337a07b1c004a9f60536db436001a87d2),(4,0x880480180080,0x64c9ec00409b0a6c002303f8e4600edbdd860d8b10335ba8323650042837a1be667839bf6),(4,0x901401101001,0x2001b66c61b600b5ede0980b543481d57360000fa7f29b6dabb05c5ee9446d9a6dea),(4,0x911411111011,0x2601a663f733011e5cc000b5b4f66bd98d8f5821c7a12401617f30676c0041e6000093bd9d3b013918569e60028f772),(4,0x941441141041,0x1b001657da8a182ba62b50766c0818e000cff4836d05683b89b0499887980ec3ffde2418005213fae),(4,0x881481181081,0x364065e863635c03c4b40452eb999b6ed9905ade6ef304da7be7cdb0156b9ca),(4,0x904404104004,0x6351780283db41246cd063212e404c373d034a0d36071b3b8f079885cd1030003864ff6c62c4b9bb6),(4,0x914414114014,0x1b640dcb19f90098af4fa632d77c024f5c871b0005ccf64cd8003993c96087f95fcd44060dfa),(4,0x944444144044,0x4d8adb6c490037a226c01678f99202f7df9410c80af1e001a87ea281bf530bb97a51b6db16),(4,0x884484184084,0xc1083c0042efe7a16b3d0e9e6c06859d802c00a5fdda0fa7d0890c04245d4150fa3a000419e6b00fc780055f7b2),(4,0x707407107007,0xa1b626d9240027ec20610a5806ffc00115b414c37aba839260298a4c761cc8421affc85a8db06),(4,0x717417117017,0x5e7b0004f7df730a37ae40dc809da5a85936c8400049de0b0bcbe074537fe6400a37ea0cb45b9b26),(4,0x747447147047,0xa1808de3e46081b78f236c191b4e8280ff7fd1cc8187e43145004038cbde909417d5ad8746db46),(4,0x777477177077,0x61943536d8b3cc5d3d0860e5100de66c836c91ae737a615ebba1aa)]),(3049032,[(4,0x500300100000,0x36d8180340e502b100aabb06607d9f00020df964edb6139243b1acc8ca809f03002c279016),(4,0x510310110010,0x2049c23de1848d368491b6e1d8269570008957ed3618fd1d1c9b335c468fc9bf6),(4,0x530330130030,0x36d9129f98066083f27c8ccce17da2180893c000985e6e62ce8f70a022b7a0a601fef722187d0980049da4a),(4,0x550350150050,0x43005273e28f38c02c4b90c53352df8003ac68ed800ba0f94d80c98e8246c004a87dba6df186daa),(4,0x501301101001,0x181737c002b7bf2280027be4351fe3000095afd5886e9b035a818fc7b05fb8d0d6378bcc1f9b40b88f3d846),(4,0x511311111011,0x61749d007e1b009ee69c9378d1b5088493d0ddb6c052b1a0a31a34604b5c7d604304dcfc00fa0741a),(4,0x531331131031,0xa0c56ee06b05180c2fa2536016dc7c5a62550dbd1d19e60529b02608dab50862027ffc009ccf44422c861042),(4,0x551351151051,0x90810496655cc0031afd8da35648bd80001fae27f08cdca0d59d1b74553000e84fa0800b29ef5e),(4,0x503303103003,0x131102cb3a80000176f93e6d833a13a19a61b6d8db6e9859c7600e03df5ba87a),(4,0x513313113013,0x302e67dba140c88216a0dd5837460865e8284368a1b6686cd7a7b4c82b6dda),(4,0x533333133033,0x236e56db31fb68d866e849d8db6007c3800173e98820000a17791803933494d80a6ffa708dc2),(4,0x553353153053,0x300dd17420103c4c36c80624d98600a6dc2c307800d4342610738032461063384d000be7d82),(4,0x505305105005,0x6d818ff4ec326db744d0fb08a861008d60604601366f412204b991b6dd2),(4,0x515315115015,0x1b05ec8fd83401349fb96600c9de828812f001d2bf936ecdb7a98255634003600833d82),(4,0x535335135035,0x36dba58662735800102680cd9cc038003a2e85b001d4680e6a0123865801edac00241ea1cb61dfdaec02),(4,0x555355155055,0x823c028788f25306599370a76c00b64bfcd802e25a3251b30221b8404b6f5302627a2a6c4e1336b00a)]),(2922056,[(4,0x900300100000,0x6054de001ce360546c1300709800378d0124f39b948db72301c0227f56600b93d82324601446500a),(4,0x910310110010,0xd817c7cec1d4617462981343edd1b004cde8c91b011a59d10db04bc86e46607e2fa29b002d22f8a),(4,0x930330130030,0x600d5bb0e8180089cf17c1003f4780203cdfe31169c4c4cdcccbb1c900016f7dc2611378f606d86bbde0006e49f56),(4,0x880380180080,0x36d078530040fa85223722f3c08bb4946005fd7e000123b9da821983579b6e99182),(4,0x901301101001,0x402b17c7c28daf61c8c3f46dc8e1346693d360966f689b622316),(4,0x911311111011,0x860b40826c64f983150c051dbd846db6000610ff0904314802ad7000c5f474c0cd63d0c85c99852),(4,0x931331131031,0xcb0000421fcb302733f001565a4311830134eff9181345800834e8366c000a1df768043434811cb98001a1fa2443013649987a),(4,0x881381181081,0xa039fba3f36c000493f2960f4c171cc00231e411cde3385ba09808bdd0687f7cc01277cfd36c17468e0000a2b447e),(4,0x903303103003,0x8c366ed740ac0d9b68ecd12507f9d8929fa0078aabd26daa828b8d0c76b5d4192),(4,0x913313113013,0xc0e52b0044f9a490042dee92311f0bfa38141800036afcb3408d4c254b7460980785f6e59e1d62ec001c58f6a),(4,0x933333133033,0x60c01424f738cf983ba12613bba8391a3f39700016f795b6c00882ff494053419f2049304a6faa002),(4,0x883383183083,0x6db036c0fef7ba0a4f8c2ea27a0d36e8150d3b6c084a0db00020cfd4dda),(4,0x707307107007,0x9b6a4671990da0b4dba7b6c1367c313ec110d17c90358529ec41d4e1a198a0e6),(4,0x717317117017,0xdb1c9eef9094435608105d4b2d6051100f577fa85a23786024760010b6a00f236d140d8cf000ff6c32),(4,0x737337137037,0xd80481ed48010f4d35110c01021d1a8dc0e8f9a1b7a980d26f60a86dca),(4,0x777377177077,0x34fcdb6cd32819b0365f456236ecdab5efce9040dc998f6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g6ok : ∀ e ∈ c10g6, c10valid e = true := c10good c10g6
abbrev c10g7 : List ExplicitEntry := [(3061320,[(4,0x500300100000,0x6d81f8bf005abec00867efe9e400e3b7d96c200f508b60136df243600a2bdab3601a211fb4301b0001457e2),(4,0x510310110010,0x605063999a87ec980019cbc0c4b9b0024ee7888640c60ea5c00be5d43d36c61cd8006d9a432092d6d182),(4,0x530330130030,0x816f4003512f805036af1499805dbc862317e8002583dd2364c254e0005ccf26251e8022a4c20632481c009fb496),(4,0x550350150050,0x21802e0efcdb66a6dc1419119180da7c002b3e806057aed4199b30bd474a401559f44a),(4,0x501301101001,0x6c76485e811000a04f8a329c86001f7ff246050a064b0009179005302496866db6758ebf446),(4,0x511311111011,0x801cdfb01003c11eed157701ba57bd8d998e9aa01a800a07ad3f7080042b6f85336),(4,0x531331131031,0xf7780107dbe096356d07a6db31e99ee0766c902003d33e8726022546a1020401b0d7f41a),(4,0x551351151051,0xa86dc04d800427bfa7e6db370e87f414506cc8da3360003fdea21b000124f92),(4,0x503303103003,0xa2b9914f74048c0017e1fa0818140eb908662740750c3120208c83625e63428e000ea3a0040026bb406),(4,0x513313113013,0x86003b45f14e6f9be4d40009017b08003107b230edbd9ade95ac0aa024e5e8adb0007e67ba),(4,0x533333133033,0x3686e8366e0ef21800c0bed99b6a40686f001933a7250d98860135b6092008423a848f9b9800ec3db2),(4,0x553353153053,0x1b3007c7130800c367741451b321aa0e22b0014739fa6c06ad8007f74a4436dd98901c46d9a),(4,0x505305105005,0x44f0c3f80062be08f0d601b30d21d000e46f60d90097419436c9875cc01f3e826dfa),(4,0x515315115015,0x6c2ccd5d00d2000a7e7dda6c00df67f0661b04db7890db04db6ac0a557dda),(4,0x535335135035,0x5b2d0000fd9fa9836f1cc32ecb5b41670428eb404db0027d7b84dbfe0052dbe89b6ec8d402),(4,0x555355155055,0x30e0eb497403013ddbd8724c1cfa1744a6dea6c0e96d1d0cdb0d1e697343fcda008608e906c1cd5f83e1e)]),(3163720,[(4,0x400300100000,0x6818022c7db3263418b0009f5a222184cf64e8b203396103a218027a5792c6cbe8f136dd2a0dca),(4,0x410310110010,0xd816fa5c861811d3509530138bd41ddb280a681b004fffb74ca6600c57c8195836dd187ebb0d9a),(4,0x430330130030,0xd8e23236099891cb001eb360d36007d9f6e3d6fb6cd11b645001b5750248d83cd997491866e),(4,0x440340140040,0x1b283a48ed0aa3e082f2f770480db17cca0e9805cdf639403310682a180187fa12),(4,0x401301101001,0x26d8a1802e13d8221b2140c4a6c64186900265361300083dd3d36dd2d0c6461a812),(4,0x411311111011,0x9be36012c25e893d5a025a6048a61071629b466e1d9fa391b04c654ec52),(4,0x431331131031,0xc08724e86306bb80216d1bbc80079fedca18a0264c001c43f8a03146e9400a6c001f9dfa9b00cf7db06e),(4,0x441341141041,0xa19b73cc4c761942aa7f000e59ee2e7e41f3361beee8d818354dec32d849857d89b0040177da),(4,0x403303103003,0x194ae9b141000ccfff8421b6e500983c00665a7a4febec33086db66fa6000549f211b16),(4,0x413313113013,0xc009fde26c135ccd1d938cf989824836399825b2d2cc18be43854361d891800103f61a506002f9f76),(4,0x433333133033,0x180ff9b4168081ec9029230077e2f31e4ba6354e8bec0dc8238188f20c5008a3f6ca06cdd0da2c9036dea),(4,0x443343143043,0xcb9838203986dd31000050be81182896ce8081000174600058fa22db0793d1684cd803046d00ac1b56),(4,0x404304104004,0xd80560fb1500341c00224e4199b6cc20a600cff464f980c9b50236c98ea7ba181fdd182),(4,0x414314114014,0x36486041b860126c0239ae8754120493a8426d898986b8010da6a1685aa69c40097bbf16),(4,0x434334134034,0x36db93601f02d8b4c5a696846db248db26436c5c420119eb1b126c140e0f412),(4,0x444344144044,0x1b6c8d138b2818db038b58d1120157b505319e9e6d58860356e69661845fdfb32113e8f4886ea11a85a)]),(2934344,[(4,0x400300100000,0x8d89975b73f49c800d7b4e805401992c2074a02d54e41cc048bc822240600f6bdcb0cb3c852),(4,0x410310110010,0x86d81b62cc05b3a11b6c103f67486107bedd9c9928dd0508b7d1ea6db26),(4,0x430330130030,0x2c1451907ee89a8726c08f9edce6ca56c3a800620f666c80d2501aaa1e8cd016933a02),(4,0x440340140040,0x41013455d2c8d81b36bcc1a88046cfb0a6db6091b6d35ff46236000b7fd15002756ec33c03b8bdd2),(4,0x401301101001,0x281cc0c15b465a11001ff4e817364c6aba85343001463d130db7202dbf3166c2171d10403947d82),(4,0x411311111011,0x42460131e9227ee6d992b72337531e86cd8040f87f941b60cd36c101f396),(4,0x431331131031,0x4db126020388f94d8047957f8f20016d0fe408209f5f3a413047e17464c13afb25b048a600384e876),(4,0x441341141041,0xd4353c8206b9bbe60a4134d2c08433ba318c284230027b3f1420144d94184dba),(4,0x403303103003,0x30d92db27c7df432200456f6499c11260083b57a2a9b2d043da8be8311a2),(4,0x413313113013,0x6c01034d2d6c04717ec19b021f9cf7021d8322d15fa6b0b3f9b662043e64010f73f26c00b34f26),(4,0x433333133033,0x20610f32300217ee169b00cc59f86416611c3fd00a28169c4e8ce2a4fc0004ebe0200413bb12e),(4,0x443343143043,0x5062b87b21da026d8000362fd360089fdebc8507ca60206ff601303e4f6d97a6497800738703e),(4,0x404304104004,0x141800320f13418000887dd446ed81c4bef504002705da0110c8392836db12ccb6f2809907dd660016af629e),(4,0x414314114014,0x9b426ed3181649f68140007f7dea174658160c102c07a29b68886829591a00b11a32),(4,0x434334134034,0x20137b801073840a90012effb310806d82128f437e3f5e6d8b6c01b67315b6df2),(4,0x444344144044,0x69de8000251f7614009103c8fb7d08a000332f94db646c8e7f8f4639b18a2d7e88485016)]),(3262024,[(4,0x400300100000,0x60207b605a28c4db630db749b4086c00912fc92686d800285fe6),(4,0x410310110010,0xc954ba36894094d802abc7edb0bbafa290eaf0173ec19b1d9d5da014c0837639b6d82),(4,0x430330130030,0x600f29d0cb400dfc8d435a04bbd414c06a1f3366c033fe8c34b1df304e0db64241b40184d4f86),(4,0x440340140040,0x401db7db702836c541cd9f6d56df3309d9ac1868d671a7d068c481d000c9db04812b5e00051cfe6),(4,0x401301101001,0x8dba3022968c56db976db64a126ba3250c8db6c1f30917e923e09a20336),(4,0x411311111011,0x18070984148a1799b230b99bea046026ada094c4ddd103d84370f24001f9d9fe463871eda812),(4,0x431331131031,0xdb902000587be0985bb1a3f11b246a010bc0c0007a7e03604b65edc3c8db826e8049bf5ec2a),(4,0x441341141041,0x70d74ee81640113ed04a98da11b360563a52f357368c530746df3c43002d5e88340d8a),(4,0x403303103003,0x1b31e6c135dec59b6a1d73b819b6db14062fd06df3cdb2bc38d6889cd3ffcdc82a),(4,0x413313113013,0x4304d142d0846112c9686b701c6776b04a6d8b934486c123608fac79ba),(4,0x433333133033,0x265052862ec73fd1e942291c47431ae3a304c1063b683c8ade849c2b2aed806402d3fd82),(4,0x443343143043,0xffbd83b0a53c017370829a60f3b350936dea681b00a7d34b020006f9bee8a0854b7b80d804149fe9e),(4,0x404304104004,0x9b000288f54d84cd6e694c16cf80f9a99202ac82bc4979c260dcd801787619e43769b6d8db6d8a),(4,0x414314114014,0x18216c20636065f65ea009b00f67a02012c96c4a84a4fe835b027ab000a53a0d040c86e51d7c004a3a8386),(4,0x434334134034,0x2630911cdc8052df283122c0441410f0005c9e09b6c076e8f61d054f6889360064283fa446c07e40071ac1f83e),(4,0x444344144044,0x6d800704f0272c5a7e8c920052fa404880144fd30a183775b68a8c000d13e26db3e7223e8ce)]),(3032648,[(4,0x400300100000,0x850210030e43c530122a3608285f003e6ec39100cf7e002ed6f104a3cd88ff314028d072),(4,0x410310110010,0xdb6d081b20e8e88c032b7c87ba6490018e3c0001f8e86360d097ccfb1fe140de9b6da2),(4,0x430330130030,0x6c2d0f6c126db64db930131f801066d01b244d1db509286c583f190db2200f70dfba),(4,0x440340140040,0x26d8da28ae37a2920655b0c8925cc90481a362c0d820746819a600563fa2),(4,0x401301101001,0x63481e001547baa008f3d429c506e9edb6d824d0c4d6269688601bc580012a751b09c197dabe),(4,0x411311111011,0x360bc574a1011c3464cd9fbfcd8d50c202af43a401293da84300134fec9c203dd00c1fec68016),(4,0x431331131031,0x1b6ecd80491d4051405288c018fd6864c0e85be804620f609d469d106c031b36292349d9f81db2c92818400e),(4,0x441341141041,0x6c55bf7d0e872ce78c254e6f0cac979ba0402982875530028c6a1c4c006a7f86),(4,0x403303103003,0x5007a5b6084c4c901910110e1b402d8a044c2682d1da6dda306c00361fab0db7a02),(4,0x413313113013,0x1900a1730d208db44db7698669b0908d650089ee60156bb00930836b9d820a004bbe826),(4,0x433333133033,0x80b69d400c11764314d449849434729a0f973bca0e092746050f5da126c9062823a),(4,0x443343143043,0xedb4706d807c053f1520164dcd10596d183ee096506b9352017c2b484200ab5f0002298f2660739f8000aefb1e),(4,0x404304104004,0x89e140dcb1674e708dae690334c28af6810db848840becf428db63761ba80a),(4,0x414314114014,0x36db01030463da0066adf91b6f5086065d5b7901a64850fb236d8a),(4,0x434334134034,0x30d313b0630c6558001a8743a183336c54c0d00740320d1930de241b000fefe5e),(4,0x444344144044,0x1b0153d3fb986ddb9030478002cafa082180557a72081e463af46a41f21fbd921f43609012cda02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g7ok : ∀ e ∈ c10g7, c10valid e = true := c10good c10g7
abbrev c10g8 : List ExplicitEntry := [(2785416,[(4,0x500200100000,0x6b4d00072b3e08ec39ea6c04047e0581187a916d0e0051857a11b600074dfa490203a7ee721adb00509e866),(4,0x510210110010,0x141b126dd2981d2e800026afd610ddc40164f800203cc0d81b2e2c7ab937481e364396),(4,0x520220120020,0x132ae61e667061d0718002d2f68047f8808bd9ce9f69bb4581819023f20010084abd0136000c68f86d92),(4,0x550250150050,0xd8000a17dcd873fdbdb41c91917f0e6c4601693d8f36001657b336db041fa3006a7e6f4d801606c32),(4,0x501201101001,0x400445d66c1678e000aa350b50cbe7000edb600c8939801b23d4930013c77e84f56c42221adad79838d801d933f06),(4,0x511211111011,0x40d9298d69002980bb7efd0d66e800014c3ed132780968e0086c8cfb7d0cd91d26496),(4,0x521221121021,0xd8d302c86610db27d074a8c005753505686da593f97681b26db820a024c1b123002307a35f0aa32192),(4,0x551251151051,0x460623f903921f303d29b00c7d389602d89800b5dd069b002e13de2db84db24c047b361052),(4,0x502202102002,0x619c8f000491f204fd1a5d83a6a1b61e5a8f20f6693fc00653d6d430070a7fd1db0c7eadd1936002ec1e4801c4ec22),(4,0x512212112012,0x10034af80191ce7b9619c2dd0dc3ca54380125f0000fd7a54dcb1000085df26006c2ec0dd36db66183b6),(4,0x522222122022,0x200a4da7e2a0524b80053fd866404f802c5157dde86001fb3c96d43355cc0dd25210b2b9f30974c04c67800073ef5202e66d00a),(4,0x552252152052,0x1b6c0226cf42a815b3003fbced6135bdb62b669b3d4879bd3034f79ba20ce000f9cfb300b67426),(4,0x505205105005,0x6c00471dfb98aa768a84001cd7c0008cbbf19b0b0165600106f6a60e471c002567e0db349b000992fda87b3800a4fa1ca),(4,0x515215115015,0x21cc26ec77ef4b03449c801cb00c20a13d9a3373006c3f7008004ca5e8c98c9de0036fe52336),(4,0x525225125025,0xc5e23003baf9cd03026c0d053609f128eb30e13083d6c204b611a00fd7bd708015369f211a0d5b7fed886),(4,0x555255155055,0x6c68dc7b6ecdbc4db9300414f62c980013078b6c13d3c002fdec3930a7fedba300719f436)]),(3227784,[(4,0x400200100000,0x1804fedf8100738bd0df1dd7b0d835cf004a6d15302ad61071b00139bf7a95f780fada3e44346),(4,0x410210110010,0x86c0263e4304a181b6d82140dd1c5a8fac2007100dc022b7305336),(4,0x420220120020,0x1b6db78a36ed19c4f000aa0fea6b4e0004bc3cd040c002921ed0c1d6300347e9c88df9b6dc2),(4,0x440240140040,0x18fcc36198804cfa3669b60022677d5c4374cd800495f8365026105015b006475efde),(4,0x401201101001,0x2118db6e5307b5a3130531e68c3e6d1801f01e6b6dd415df801aef5136ee),(4,0x411211111011,0x1b646452de001b817f6f6c12b3400038e3eaed8004fbf06608dafb6044f4432fdeaec7608f33d8a),(4,0x421221121021,0x1e364008b59d08c1aee100000aefc926001837a8517a364e6c02b773a354300c8217e59835cd1b1ec14e7ff9072),(4,0x441241141041,0x7a6581800443c4b085b21922191b4f80002107bb3d0dec004fdbec93600199e5ea6c0058b3d8bf36db626d92),(4,0x402202102002,0x478d6d2682283649b000ae6fd5004eab0001cfb426a001bc369250b98008c9e849b6c9d85e749b6d9a),(4,0x412212112012,0x236dd98600f25d04e1306b061001677f5610d8000baef0627ff00cd5c0008e9a22618118e60004d6eb5c1b01e0f3dea),(4,0x422222122022,0x70af9b63074c7000e139abe2362c438ea4c4352e43080b11982bc9b109d980409a12),(4,0x442242142042,0x480e69ec109c9d1b14da1015c001357a33a86dd3da113b9070cd821d8b0c9009982108d8a),(4,0x404204104004,0x4d095b09f77ac049b000857f33105ee0048ae9e8551ed835eed3c81086df26240ce001505df8518017638000745cae),(4,0x414214114014,0x36db8627600a1fb0dab10093ce75049cce0014a684986d07438366216c173d5ec1886dca),(4,0x424224124024,0x9820860074fcc89c326d1a9fb9d80180531ee94d95f08f89bdc58bc80a10005f57da9a9c0002f3f9a),(4,0x444244144044,0x1b8f21b6d91826cf0018c347ef87a6dc192c000e89fbf66db11f1fda3a36c53035718418f6df2)]),(2769032,[(4,0x400200100000,0x3603515e410db846180021f3f64980356350979b04e95d7216a601089f60cd872dbf000109f471180377fa82a),(4,0x410210110010,0x4003c697b898f802dd7b15836d885fbec406520c000e9be2b9031b61c000586fc2108610f9f3960000302f92),(4,0x420220120020,0xd86d7160080e1b12fecafbcc0044dd11236db8ddfc01386c02608bbdb50c9bc84a045c3001c2ba83261f3e),(4,0x440240140040,0x182def61e400269fe9980c8f9d0098159ee68cc306ce60c1cdfc00cc968ca40a0c0809daf000a596c62),(4,0x401201101001,0x8c292f4f398bed9900002d5f0446d1db003ddd050800f80f648893c01527de2165bd87b599ad08db0232ae1072),(4,0x411211111011,0x40012c2f98400c3fc0030e3959b6c9010da3000477f683de46c2fb2f000252f62090001400fda201659f6ab2802),(4,0x421221121021,0x879a3d8288c00356f0443001757b34d831004a537eccdbf7e6c02db70004b8e825b46c438003fa762),(4,0x441241141041,0x6d1c45c002cfe666088207300a61b6c0db000366fc512843d0a76b60971e004767ff908000c93fcd7585a3a6),(4,0x402202102002,0x1b6dd4a1307e9d860f6d824c00d8d7fa60003b0f75b0194fb001af17e6cc258074f8002a8e8d6),(4,0x412212112012,0xc1ddb002b2d1b086c164d2fd3191190b8138406c436dea4066b1d11086024bebdb87b068b67dba),(4,0x422222122022,0x2000527eab0b8cf360981b7e80000fd3fc10002422fbd7a86003bcf74413e8019e17bb4d8205fa402b6ced13aec0be),(4,0x442242142042,0x30d0190fd218a3d4f000255fad340c07a3f646c00eaba358821ffb509ce1607c00a6fd06920d89b6da2),(4,0x404204104004,0x50064eff749566f6d930079366126d9897060005f2682c6b39cc5b843e1b959b03367c879b6213798002cb7a872),(4,0x414214114014,0x26ed3183be4218557d34daab3a7d08c61900d02dfbe140b0a2e60ca10ccf38eb040d8a),(4,0x424224124024,0x1b6d820d7534e040c1878f000cdeb407e69834600a5978b20751fc8226073d76314c1325c003d7762821b76),(4,0x444244144044,0x801a4ec00051b98036dda50041297ff46d809b5763c980d1ae7d104bbd4090803036b7c07af5801da3426)]),(2695816,[(4,0x900200100000,0x62084d193d36f91180028bbf66c0138780011977b398100003347fd707890800016ffa8600c8bbd8a),(4,0x910210110010,0xdc332e25c46c0d513ee1360043cfe200361f46aa1801343e26c087eec0a6d800dcbafb4400fc7b66e),(4,0x920220120020,0x8db8918c0298e8ddcd808aef6189b048d800bdcc0001bf7f1b28b59c002fb1e545d6dcd824002735e4e),(4,0x880280180080,0x1b1094fbb118002dc3c54c00771dec0de790dd26db0035ae7f94edc6806aee7bdde4000d47ed06af721be6),(4,0x901201101001,0x100110c9eacdb6aa01d5ee146c03abd60b4c0ae6f0000abff8313f380131f436c52619d1f5a2204b0be94e),(4,0x911211111011,0x36db636f507a6e000712fb3506d9a2137440545f6c558109c98013a2f431b3011e7a5a),(4,0x921221121021,0x11802e3af25300947dd24db02f9d000d9c87c2400e5af8000545fc14d932fbbc01340d20353d6),(4,0x881281181081,0x1e78c017b3c299ce8bce510d800140f8ad802780ff69b61e919e6c29b6806e5a3b054d9c9d3800ec678191b66),(4,0x902202102002,0x6d95f86c00c40dd0946c004a1f1661f75cd98905dc1af1a4058df0008d73f98bcfa83000107ffd7489859e00120719a07ee21a22),(4,0x912212112012,0x1b000be7fc6167c00851d8b632ad0007db7e2b6c0066b1f379b60000b27c9e2296c000ac1c0001207f331705b001f5cc837edb6daa),(4,0x922222122022,0x1b30c6028df000938ed5044f98004cfa6a805cfed8240111246fb040088b281eb4da308180324bfe2),(4,0x882282182082,0xd803cff6a60f50c004ebd02a610a1600153398db6c1a07a2d800245cb011ac023393c0007e5f63cd8048a7204b6dca),(4,0x707207107007,0x803e86c36c4c00033af82461951eda947b80ac93d08c80794f00040e6a14b600502df74db6db2c3004369fda),(4,0x717217117017,0xd8073869ea05037c9b051aac003ac5e464bd9408949f306c29fdc88e1360a384fb348637fcdd1c2),(4,0x727227127027,0x62b05e341036cd3603aa5a509c361aa61723bc0004147d29b749b013af11b4c328e846),(4,0x777277177077,0x3181e68c443037caf4129b001f0fe0bb4f01107434db74d00076ce0001206c126dbe36c00092bfe2)]),(2794120,[(4,0x500200100000,0x36d8007d76f2312e9fccf81fe6db6fd2005f4ca01421b68cdaa210231886c31b6c002ee47ba),(4,0x510210110010,0x6078bf19919a6d800ca7d05c9e0031a3da260fc30043fd8091b0008c6fe736db636018cd2f26),(4,0x520220120020,0x300a17db66b6c2c2a0d824706c10526e8e9800d5a1f72f2117e86a6db062330d4114c008c6fe58895bdaa),(4,0x550250150050,0xfa79b1100628da81a6db31576d0000b5de6c8db648001607829b624091a7a),(4,0x501201101001,0x1b6c10c9406707000751d0ec421b132000378ffd641812c150ed864849dcdb008012ccba02),(4,0x511211111011,0x3400030bfe1b02c57d4938692c6e64e9b6d098001079e2889cc01faec0162eade96),(4,0x521221121021,0xa03b01c00212e7e6b530f38e64e8602cad8000d07a113006a1eccd800225ef142a6760002ff57c1bd87e74f00018bf62),(4,0x551251151051,0x8002dd7f101257d8b36d16c00b8d8000d4730965062b809346e4002f27e49b007c5f3020c57a1aa),(4,0x502202102002,0x143ba281c7db28d213aae87ce21800595ec4db6d51b570198f50a64003517f3ac9d79e72582a),(4,0x512212112012,0xdb6c218032e67f14c1f167c000329f80c00160a7ed4d98dfec00556fd189b377943740b2002526c0a805ebf7432),(4,0x522222122022,0x1804bbc0011074954008acc205451bcc000a97eec40408befb87294f6e94cede525d08e6ce01545d876681894180038c5a02),(4,0x552252152052,0x206c8d820451bdaa28340c9e74dcd059b00444e7c94db000099bc520400050ebdd36d9086db36),(4,0x505205105005,0x118000b6cf36d816d97178bf313fdb80073cb446c0189cd150fdb8198a92f636eded9d56790d4d80fb7df2),(4,0x515215115015,0x9b6e9b035b7a029843cb00152f61b4286c000a2fc5141aa21b0053a1fcbe6d8c8a04e5010a0008c7218a),(4,0x525225125025,0x4c27a998000947a446000107fc523000c8fd5cfa3fcc936db6298005aa1d4f214fcf3226c01bcfdda),(4,0x555255155055,0x506db1b6db748db451c3e1e7000a576a009b6e16c04fefc00081b728247f90192b90000f225f036c09470e00015e3a1e)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g8ok : ∀ e ∈ c10g8, c10valid e = true := c10good c10g8
abbrev c10g9 : List ExplicitEntry := [(3195528,[(4,0x400200100000,0x235ef45d0ccdb00058bdf68c9580bcf90a304541a1b1883218000c38f9210ba0008bb7bb30cc0e6e4da3cbd83406),(4,0x410210110010,0x1b06fc2d425386232243d10cbc874db00808fe0c59d300abef006001357b96),(4,0x420220120020,0xe5ba67a1b8086d136c004517c94006a4fbb44005d95c89b0013efdab25f9a0005ff3ccc224f003fbe86),(4,0x440240140040,0x3a2e005d807e4c048c6000d1fa1a8187f304900035abe910c26ddcc904000851ed9a6c0442f4210a7a1da),(4,0x401201101001,0x207f7840e0db14654740005fe7e8c004d27fa88d14b3c0070ce437360f029c002d6ef5be9c1c5a479d61280f7ee),(4,0x411211111011,0x36b3d2f90436fd2022df98a60246f280d9b6d99b40d01f000084f21cbc8c0040bf7818c191b9a802),(4,0x421221121021,0xb74f43456001e90b4549a039db4b4c018b5fb1660d47c01b2bffb32010c1fa6db015eb66c5ad81da5b1c82a),(4,0x441241141041,0xd800641ec1836daaa18fa6700204b9a99081ea0d1310c000128fa1b603f10b7d8f30d8097ccfb26527402),(4,0x402202102002,0x2004674fb500655e40a8410812d1e8e96003e6f74880003c0fc0509e40009897d93c800e87c621009665feb032),(4,0x412212112012,0x2769003b560016af506441990e4d07a9b6d56da0069fc6a04cc0899f6129b60e),(4,0x422222122022,0x30a6fe90db64cd9086473911826cd4688840325ae68021836c128366f8a68d0e4071e1f406),(4,0x442242142042,0xa098375d2f30c16d9e94c3081d51a11b60eb2cfa52023eb000b3348442cf604827b906503fcf5005864ab8007eda0a),(4,0x404204104004,0x1b6d93735fd2d9076ba74260a230050b840480224f62c8c00b1cf354324a1b13602f9ec1c2),(4,0x414214114014,0xdb64b6dca743963321b82800004a9fd108014cf61140008bb3e93600fe6ffe8b9799a),(4,0x424224124024,0xca6c18015f4f29b600042bfc532499fa8db605aa99a73209e984fe2ba7250001927b14c0281e1383871b5046),(4,0x444244144044,0x807e321fb4075b9edd26d9191183a02509e00087baff7a00e56dcecd8152079f373003d43e0e)]),(3293832,[(4,0x400200100000,0x618036b9fd085831664c1b6005fead00db09f41bdf17e46c26263d226bb8086c36fe480586fb6a30d92),(4,0x410210110010,0xe3f40baa055fb760051ee6027e6d92a0b884faa0121801d9d3db036a07db6fec0a40bf4000125fe262f307000745a3a),(4,0x420220120020,0x3020997609156e3002c6e88c21b540177bec13070ce00287785b6db66c8c01b6712c44eb5819a),(4,0x440240140040,0x1836dbb43300b60a88300157de82836d823ecfe4305806f7d0291b7ab03e65c82a),(4,0x401201101001,0x26009e5bc59433940c19a40c681bd668000fa43ea18010f151f4c60da5019fc7f5076d2001aabdba),(4,0x411211111011,0x408643750d823a437454da6b8f6e67ec334c6000d2db1cca00641c001b3686a836c01d159fa860d8010a0f1280603d846),(4,0x421221121021,0x182aebb0e4258e70cdb10c0f97639b744001b17040149a29006e0f80015f7f49b00308e806),(4,0x441241141041,0x1b027ffe01001069ce983cd1fb36cc99b20147bf767308674dfa0549b746dca),(4,0x402202102002,0x6125cbef935029b004787fad1300b9b30ac8d833c253a726c0008bdf01923c0340f7ea),(4,0x412212112012,0x59164365b00f0efdd210d8067a0cf365730e41ca6c3f3cb0003e03635480013d5e8986da26053ab800138f456),(4,0x422222122022,0xc58af30a7b112a9f66cdb6a46c04638ef34685cdb1b7e94362b6c0106e8e1e),(4,0x442242142042,0x60dd95fbb4e1aa4f79014685a356db64e80b29d04a00a0c2da539181cc73d91400104578a),(4,0x404204104004,0x8c020ce8cb0416ac000ddfd0d32058997d84b280028bf6c941b02054478a6ac93ad1a3f302939f280c5007a1bc00643f7a2),(4,0x414214114014,0x86da9000c6cfdd28600016a3ec6c0f20002f3af148c9e60003353d962e795800145e94f102fa4f606b1e94dedda),(4,0x424224124024,0x402183fa0136d826dd953630027df42adb6b3612d1df6dd00d3ab7d807c8c1c31300047bf59b6d82),(4,0x444244144044,0x228124e2fa84050edd0c9e6c016f7a540f15f0047aa7e09b612c896f443082c901e8f987685a404140000617f6e)]),(2692232,[(4,0x900200100000,0x6d80033b7f1606bdb8001533ad0d79a30006ef4f326f02ec68742252f4606d80363bf7ec9c8b6721ba),(4,0x910210110010,0x60464ff3008c0fa7e005d60bf1e6265f78001097be36c06fe7dc204002f2f800117bf36db516886d8246db46),(4,0x920220120020,0x20001e1af43404f5180001b5cf52640b649d089e35663a3a76db743060071f5e6b6dca),(4,0x880280180080,0x36001f56788a7bb0c001298f84dcc38657c40eafdb74438223315c695cb01276a0cd4d20010007627a2),(4,0x901201101001,0x47c9b6c8402116790db003f2fdba2a000176fb6c237a9004219ed0c041b67b06),(4,0x911211111011,0x1b6c26b217d85187d3e6000188fa221bdb49443e7f437b017b7c000c575066741e32fed76c0003edff6e813b28356e),(4,0x921221121021,0x1034ed89486c0005def8a081806ab17a1a324e6ca1a22719eebdc839b03276d3eccb04e9a302225a2a820d2a8d836),(4,0x881281181081,0x583608fa05ec839c6801b5337dd34da200620f629b0027d7c1b78317e721d3cde126d97ade11ff374e),(4,0x902202102002,0xc03406000a85941660dbf424d88afdf461b11141d604436d1a000074879320229d795386c78b456c33d56b219a),(4,0x912212112012,0xa11a1b002ae27b7543002a3f0000d3b4730c08bcb6fc9d436d9b6441dbd8210e017460106f52),(4,0x922222122022,0x30c449bc9edda180f17daa6c44aa7619201312e0007fde3660798e400002065e4b010a0e000434d09086c0e3ac96f62),(4,0x882282182082,0xa002ccba12db6de239dec8646d800428fa3f36dca8080136dbc30d40a),(4,0x707207107007,0x3266468c4d887546a0e1301967daa871c007eebe6cdb6aaa596f4e5856cc86d94c000d69fcae636004a9a72),(4,0x717217117017,0x204f40041b7c4230090af7c228013e1f44bb602b0e5a32500008f9ed4db709818cb9ef00800031fe7c2),(4,0x727227127027,0x1a03add1ec63400a68ba2d227286264d82f42a506f3601faf20dd221b6411bf81a518081fc0087d79a),(4,0x777277177077,0x30bc93000da7907a604483d2c61b000101ff4db62d25fae82c54e761c2101e421ea029b000c3fd4c38265032)]),(2790536,[(4,0x500200100000,0x21fbd8100bcc000268f0a804e9d28fc79b61e7a6ba12609b280d783e718e23f43366136c78002b4dfb6d82),(4,0x510210110010,0x6c03bcf629b61e00bd6034981ec3bca6db44d801ce3a1ca0c0be721b3736df9804d9f6a),(4,0x520220120020,0x1372fb7000e1dcf9db2c20cd762936342dbc0004f5d094301228dd0ca86c01c5f8fe304a9e0bc8bfbdd26c028000fd6d07a),(4,0x550250150050,0x40dfa0ce7c00e71d008d7361b05ccf0e210c0039a7f0880ddb80510d8b6db66a6c6a5bf8000f9b4035063ddb9b5006),(4,0x501201101001,0xdb6432a346c59930bd3d743dd89360007b93dd36cde099ea4611c000c8df6098008bbdb186ebb219a),(4,0x511211111011,0x60a35580031af463538b600395f3a42151b00dd15d69b730379cdd0db613b12686a466739700055ff43980572fda2),(4,0x521221121021,0x1c21cbb780db266ce37429b6351d1a0043acf0000c0fa911b3201365c87484360a78ef74808a01ab6c3c6),(4,0x551251151051,0x236c0263fa1246c9c46efa05100a22f800450f4176da60cd8003df9fbb8f4cf80080ff37411381800341994129f8c86012effdaa),(4,0x502202102002,0x189d7c017ce92d6ce4009daec026c2309ed88a078900c38f6048c0064cfa21446a188c04f33cf412),(4,0x512212112012,0xdb6d0c1fef6f59a7a2c0214a13a3c805314b4b800482e73639d86001a11da9b6db34d003d8ebedb2),(4,0x522222122022,0x2400229e713a0600a1f800176f529b018fb0d8b2679e6c9360fabf67728c01a04efa66d80004a9f246da2),(4,0x552252152052,0x340000c77e06e4104bba22300018b7ed0020fcf866c0163cbf56a0c423686d894984f4a5d4420a),(4,0x505205105005,0xa180f4025f2304bbb8003a7d41936013aedf018011166000554e6750196bdb05716e6d1987d0c7f729b6d82),(4,0x515215115015,0x67a7bcdc136efe0018443e148360c61b2401101687e4368a86c012edff8c0fa3800dbda02a1d02004bed042c063673a),(4,0x525225125025,0x8c06cd940440414ed8018ef4d6d167fe741255ae000ba97b9941e398451fb66c017fc3d8a),(4,0x555255155055,0x6c60a3ed14c815f5fe94d81e3665003600274df6e9130680149ce7c18c00000fd7ca3cd1c020ded8068d8100c68e9e)]),(3163272,[(4,0x400200100000,0x10007f4f7303f7de80620247fa3336c0004d77aa6472d4110fb7b50b57306d81008bb0022aea6),(4,0x410210110010,0x6c0d957a3346c0089acf4437f73836a013602ae9a7ea80f7be56611fcc0077ce636db60e),(4,0x420220120020,0xf8798003b53e22001bd1eac0c070d0db03c9306d00b30c00768bc8880c00336bf19b00dc697e821b142711aa01a),(4,0x440240140040,0x1b6db236c00024d78246603787400f44f00565f40a6d9116fd00d000055079a540d004dfbec0cc72),(4,0x401201101001,0x1001ed7b05440d87b70bcc4334e002870f288db370c00342d1aa6c17ac5ef40260a0db24a0002b70f8a),(4,0x411211111011,0x208e5ec0051bf0140008efedca280025ddfdd084d6003a2e409a41804a4fbdcd8b41c7ae84d821ba6000402d096d65b431b7d17a22),(4,0x421221121021,0xdb6487f67b81b4f9158400241ba0046c00087ff52504a4c90e836db7490024b5a3a025af3a),(4,0x441241141041,0x9c9860243cd3d64f9dd895842eea0e59a6d56d90d507b1a840040bf0001bff6251fdf81ee59742a),(4,0x402202102002,0x4db024f3e629bc540bf8cdb20aad91ccd140d80f4a6d811a00028c7be450006d2ffd50d8a),(4,0x412212112012,0xc39f321b0312cbe78980b75c013dfa0ba24131adfa2a40152ba84a86e9110d531b9b08daa),(4,0x422222122022,0x403b5769c1b000a7ffa9e2c5d580017573f0863b0d8ca0274ca129b423cff666906a23f36c16fccec12),(4,0x442242142042,0x106992fb336313af002b696c3b9b4319ae1d08b0db6e88e1402db3d812180072dbcf030992e001e7f5a),(4,0x404204104004,0x30c0641c0019268c1b003358fba62dbc001b05ee6c0059bfb60cc8bb00e107200a73a601dcd6809b6cd020a1802536c5a),(4,0x414214114014,0x9800c570000a4fe04482d2ea0ac2060c3c4a9fef36800006fbf08c3600b97c00dc9edba7989cba87b4610592efd002),(4,0x424224124024,0x223af3736c022e48f474cb4cefd06db378a06cc800d8b625214190db2db76),(4,0x444244144044,0x9b55b0ceb078ec6a23a067615a438006989d29b007cde000157ff0b6fda6dcc3024b9eb6)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g9ok : ∀ e ∈ c10g9, c10valid e = true := c10good c10g9
abbrev c10g10 : List ExplicitEntry := [(2704520,[(4,0x400200100000,0x145736236369a17c86ce607e1f2001b6d8388001032f42608a0010d23bc8c5326fb96),(4,0x410210110010,0x306db00033ffa360f2e4e808c016cec002f67406a1bb9b600665e4066c00911fa4544680ec006d14fe6),(4,0x420220120020,0x4db00016afe180f0bf0000abbd5e46c0017c3cd43010948be7677c7306a980a65f6fd36cc0ac40fc6b59a832),(4,0x440240140040,0x36d56c0fef80081f21826c03bb74641b0ba193401eb7a09100027dbc99b690e5326),(4,0x401201101001,0x141b62b609455fef19190271d439591826c0005d87e4db00099ff1f301493d83a0c80a304fa812),(4,0x411211111011,0xd2be00551b16d000902fba6d826db001e2fa24410000428f841fdd41933004d03da3e08180e6e1d844cdab4c00342d8b6),(4,0x421221121021,0x46ed181cb4316002a7b280110004e6bec7e9b80101f5a6d8064c743080452c0062f80002f9ea79805326f9accd6380253ed836),(4,0x441241141041,0x26dc943073041b240c001d3e8eb68d0340e836100086c9f710a5a36cf904879b2646d82),(4,0x402202102002,0x103e9ec3b5b006c9cfc4c0727b0c23302cffeb464c1ebac006ae66046cf765df526d828e0db046d92),(4,0x412212112012,0x186001760fb41012d80071c9d18a1bb7f001f40d0c43005247a3d365d38cd0c4c4c20e44000cb3fe2055d7d19a),(4,0x422222122022,0x30224f00047fe0c9ff40080f4249b6863042f6682060037bcf1302237f709b6d5d941a2),(4,0x442242142042,0x180a9cfb368600a833424da3690dc73ca0c180006d5f44d1b1554ecd86086dd36e0962),(4,0x404204104004,0x300755ec8adbe8000971ee18436d9440a4c6f41a2000267f35991c79f330efad800188e9e6a7d8600a2efe3e),(4,0x414214114014,0x20011779a98001d37c1a60141e3f98407edb95364f97873a6aa6c10191b96002),(4,0x424224124024,0xc54c5d60a4db70a8600b1ba3a51804d2fa13b6c016983c921b364000455e26d400e2291a1a),(4,0x444244144044,0x46c8c00efffbf4a001105dfc9806fd5f649300011ffb903f90e92360d762682b0eb7e006157402)]),(2802824,[]),(2918024,[(4,0x300200100000,0x21b511823d09ba14db636c0ba94ba35cdb6cc73ee2c029a3543a1d2400cd63a81a),(4,0x310210110010,0x380cf40f0b200308f649b007a10f62c193318d6e8700020a7409802f5c1f729112f51c0044c9b0e6db458fe67412),(4,0x320220120020,0x143009883bc8c36f60153391d01597600040994184751a364c36df1b609ec6ca016c43e5868c3ef926500a),(4,0x330230130030,0x601fc2ef41999cfd6c009abf13025f2c001df1d11f20575e8c8d00294e7e94568da1b658369a396),(4,0x301201101001,0x40309769c98004d1eb45646505a9b2191de849b600146f8000220fb3b6002629f9a6c00d018000b67b076506363c47fd02a),(4,0x311211111011,0xdb00e5aff88c36c1987c73e00028bfc5b02e98c001e9fd0530479e001f3ea04558b9926c0bfe6608db6607444aa762),(4,0x321221121021,0x348397d02f05f8f62e40895b476db6536d936c36703a2a6c8c9fe8d090bb9efd1ca),(4,0x331231131031,0x10839ea1a301c5f0194ec2b38844d175a866d4a6008ea9e94a000cf3614800c41ed5236cfe1a79d8c360c91980016f75006),(4,0x302202102002,0x11b6dcd3f4f2148dcf1618d67000dabe82cdb642000581fe3c8db03261f7e000179f8a),(4,0x312212112012,0x9b6c980042efd61d2e80005dbf784b5ec1ab9a05b00875f98089805dbf0000222f71a35c0025c60000e27f5e),(4,0x322222122022,0x22812e1d8d0c2121eb6cbc8b7ca9ac0e628fb1600be72820db6002fd6000118fc2a1b6ecc00c9bf62),(4,0x332232132032,0x26c004eabc96114b005a7a3166db64887ecc003647a9130b402617a5ec53ab0130d80009d7a53016fa7bcc36019f187aa),(4,0x303203103003,0x2390182b868ed9bb5990d8a6db626000cee7e2f91b3f875e806da010a26e9c9002777dc61f672fede2),(4,0x313213113013,0x6c057cc3fa36001653cd2836f143602a007fba409ed9d41d404a70c001ecbd84261a173f360009067fa),(4,0x323223123023,0xc32dfe75c46326f3dc27098d37421b6c140c94741363f4add69c9814f2b80db04af8e0003dff42),(4,0x333233133033,0x6de9a277439b6c96d80032fff13600172faa602d6f60705780245d8d4250e8e89b56)]),(2688648,[(4,0x300200100000,0x8d2fbce001ea1d0d430018933c136f4214e43a66c0bb7dc3f30700bc000aef4a440227c7da9303e3c2742),(4,0x310210110010,0x1d040e0a6cc189867afc87cfa1edaf6d80860022f79b36089fc0024b4f21539d87ccc609da40023010c9a72),(4,0x320220120020,0x6c19777801b4a36313583243a83d193b6d81e17fe8376c4a27a183a836ac500029d7b45b2193ee0001beec1a),(4,0x330230130030,0x31417b000e4ce53082ae001a8f41b26d8ac06c9fd829e36f01e355d091b0027d97feec075cc0028be6046),(4,0x301201101001,0x36003197fa232616c753c50180dbef43506600a13dc2649eec008a3c00012c660cf3603a430004a9a038206c96d72f73e846),(4,0x311211111011,0x4c0032cf99b6dca6c2a7be883601139ee526c1141679d06fcbec950dbc5a41c2),(4,0x321221121021,0x31fcbf002eebe4760bdecc000529a226d8004025e621b2383b682f0ba4e434141208a86d8a6c000253fea),(4,0x331231131031,0x1b6d80064cffbbe41b02757e74da0924c8e14c0001d47da844eaf3426e1100262ff218d89199800cb4752),(4,0x302202102002,0x30135643746d844c273a11425abb00a3161c30016cfa2264135900008087e4600aa1b90f66db7c6f255e3a3a),(4,0x312212112012,0x8d321e0c0335300457f42230084bdb6314a958004326500b36c1794fc2082815ad9fdcb3604a7c00529c690d800e3e8f06),(4,0x322222122022,0x36d91b0075fbdca60350bfb22400b435b40298488f800295fa2db6dd9b6db9ae6401390db04e),(4,0x332232132032,0x1b001b9bc8288680941b0015e47eec86001583dd986c00149fb36d9a37973040080fda2),(4,0x303203103003,0x1b41654f43b6dd012605d67801e14e318360003b0fc24475da06a88709006917dbb30f95cd8a),(4,0x313213113013,0xa4cb800f1760048de430000c8ffd128fc0000fd7e11973fb056b06d400600777c000b7fa05981951d0d9118fcece66e),(4,0x323223123023,0x10472460254f0f64e30c241f4f136db57118044df6e258d1800085bc9121c40fbde6db46),(4,0x333233133033,0x80742b000acb9830b5e7cd1982f99e846c071af78b3d52d8925f9cc12000cb7d80c1b3ee74ee56)]),(2786952,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g10ok : ∀ e ∈ c10g10, c10valid e = true := c10good c10g10
abbrev c10g11 : List ExplicitEntry := [(2889352,[(4,0x300200100000,0x30c1c08bf416646d5a834650db010db789bc8afeb9829b0c031ec59b085cc72830d5a),(4,0x310210110010,0xdb0000b0dfe7481bb544c8a2ba8500004b1f8981684e00104869eb0c52b414db05899a3b0c31159802cfe102a),(4,0x320220120020,0x10d909c886000ba3d4400f7d3db25b4e4312876e6d803acc7a11378c52),(4,0x330230130030,0x6c91d9801013d40080589af4024c0011a5e269cbe61861f221b6c043202),(4,0x301201101001,0x1a21c0241a7480531a3460002d5f0514c978012567bdc683c0010f3fef9b60001d87c8c44e5682c8db4ec017f08099adfd00004cdf26),(4,0x311211111011,0x317e1d18330da28493ad0046cd3468ea7fb43147bd80184688049b02738d7e983d8300145ec4a),(4,0x321221121021,0x1b6e89b44981acfe761b400d2b4e666c071ae429b630a48005f0fe0f95cd8a),(4,0x331231131031,0x4717f9eec6a78b900118180010d34044012c4ef223fd1ba4351d8636db34da81a5fe68cb6dba),(4,0x302202102002,0x20b7e436360084fda2236d0e8290814e94db736d80001fdf9536c0a001206c6a),(4,0x312212112012,0x120c30f3bbdc6db749b600165bd09be433fd18000b03cca0027d5afe3db6494386),(4,0x322222122022,0x28000a75ec24803ab151d4cdb646818005097fb4db606800d5bf90021004906001eb362536fde),(4,0x332232132032,0x806ac60026bb416c80a0344d118a0db183f54600049ad8048c285f60006cdcdba40482f6f53085fa8136c395d3762),(4,0x303203103003,0x8c593b7a08d426d842a81f3a6dbe79b42bc04346f5200199720a886d402c69ff4338d4c9c004cf3a02),(4,0x313213113013,0x4082790dc9801e71d1c9b6ccb289e6290007b1789b6c136c1d44e5e3770890375016),(4,0x323223123023,0x2600c5f9022ee6c04002e127d6986c14c003afda032098c9801343d1288bbf071c2e60cb60025a3fd08806438b416c30474a),(4,0x333233133033,0x30d69edcdb04db62619e300acfa334d9bf13b6099b004735fed02c0f352008d4f442)]),(2987656,[(4,0x300200100000,0x31e9bd41f041008fa66000122f4a6c00e9fc0005af7a1bc0e63cc000af9f6bce0be7abb03232ec32c001293639e6db0015107fa0a1878001277ca),(4,0x310210110010,0x1200b76c00a2ce6e46cf8066cf00015499843e510e6c0c5b3b466cd40233fee1042f3730f8003ddd15113fb70b6c003477f06),(4,0x320220120020,0x82c054c2d773000673e61493afd81253b1a9b026f33b006836e91b6c87d63940d8a),(4,0x330230130030,0x186c8d8025f5fdd9b03aa51a809b00129fdbb9839030019068f0db649b52000a26bdea),(4,0x301201101001,0x6c3200e001ebad24482c03f59836ccdb941b62d231d69c83d13ede30118359b5007e88c8c01447b6ce),(4,0x311211111011,0x1a404db6f50d1fcdb536c05e31ccdb05eef6db766075068dd3e6dbe113e80114bdb2),(4,0x321221121021,0xcc71003fe770270e8dc01a0e90204007901d889067000bf6fbb0678c0155f3c7a606b37a25fcc00326f76),(4,0x331231131031,0xd8087b1fc5fd5bede000f47ee89eb01337d8226d803c4f8001758e136c1091fc0002526a10f6c001bf7e360a38d1b2),(4,0x302202102002,0x1457b0588335ec9cd80f25fb210a023671a1a64336de2da404699399a),(4,0x312212112012,0x302bdf30801a794600efff6a28ae0021393d0653a0021939fb4db6c8d335b6c4d80c6bf6ce),(4,0x322222122022,0x1004d16c0a80745c47d198a188813f000227380de2056bc000939cc294831af15f80d56c04d16d03a4d8090323dcc300be27783e),(4,0x332232132032,0x8dd8a2fc18b760013afd80722830d62bf9053600e08cfda20012c1ed16c01d676c4210e56d8a),(4,0x303203103003,0xd80213f6a46014046f64d90038c434930c95a8394c256c7b2211b66240000d3bddb69016),(4,0x313213113013,0x36db11012e80f7ca9004d930013ef4c6c01e4decd32e97e00386721b207a57c001343cedb06837000907a0943644f17b140c6),(4,0x323223123023,0x8db050db6c000821eecd80173cfc4436d926030bf0000df3f69b6736c51c819000631c78a),(4,0x333233133033,0x8a2b3800b65a316da053c73d4d8022b37bb7202f1ba318cf3619186c4fac67fa0170206ccc26bd87984d58741a)]),(2958984,[(4,0x300200100000,0x362717cea1cc836d926008f7c0008d2e630146bec12003869bea8cff9da6d80567be03605744cfd2),(4,0x310210110010,0xc356e7be160740011ff4023e29a3148c930902f0000ad9e2b2000031ef262180839c0016b72984627a7a),(4,0x320220120020,0x46000d5bc0d801c10f608a0c96e163466e84c8c4c00b1fdc26db6e905190d8a),(4,0x330230130030,0x8491e00cf7d061746800024ef2650608699ec4c00ddbda8dcd987937484303433cbe600079b762),(4,0x301201101001,0x3400023e79b6df270989e70001e3684b206e9e450dd2602e213feaa10e173f2088275af90c6),(4,0x311211111011,0x25ed003514e7bb67c19836e1480ab6321f37026436cdb6d12385de83600097be98ca74001003e8d326),(4,0x321221121021,0x18507a1d1a85aa0db7c9b72b1220ec1538172e2f4126d130871e00270d813025ae001c9f4a),(4,0x331231131031,0x184aaf004343cc4012f76fca6db036000db7e8b06df90da1b6d8a983c858013f1d8b5d036d83e),(4,0x302202102002,0x1002b54f71863673748a06c06c8fcc14836d0d8006b9fc900e13df918fb008351ee5e),(4,0x312212112012,0x1b649b9b0042207bdb609be3790124601073800173f0b40232fb74c4338040ebc22167b4151488e6319ac7416),(4,0x322222122022,0x21b415072fa7bb6d838a0c155f3d41cc02a4eb03a9b1d1760034f7bcd800addf664d81b02077f412),(4,0x332232132032,0xdb6c000ea0f640073ed8246c2b90000673f81b6db84db6dba026afdca50de28cd8adc005cdf416),(4,0x303203103003,0xc00001a87814304b19bc76c0140012ecfd26388f80124e60615773643f6d1ba0fef4000268faa),(4,0x313213113013,0x6d803fdb0cd80a8d7d48807ef797db9192024c16078007cdec8428e00f9b99210c00217f99400002b97b3e),(4,0x323223123023,0x490aa8f3858aefb618a6db6e0d901230546a73012c27030027f6a0c19438500d82c00b57a72),(4,0x333233133033,0xc294f00b4ef504ece86098d95f46d54c0001b4faa7060ffd2d0440561213ed310d829801a7bdda)]),(2729608,[(4,0x300200100000,0x140012f9793907e7344449e0207b0003eb6902086804c940d43d300b2da811b6c5236dea4008ab21da),(4,0x310210110010,0x4c0d804e7e000827ce98001a879a981a0dea6c0f02b80009efc2e601f1becd36010653a50a3fd8012166c02),(4,0x320220120020,0x6d800155fa84300c62f434800c12bfce86db000349bfd203119800264f6288005c8e79a30fd61a70d18a),(4,0x330230130030,0x1b000837d0d8466fb501640888bc000441d24db001593be12010e2f70a7fc00142ff49b6002b68fc08006d67ca),(4,0x301201101001,0x801f0fb636db03deef08191aeec12d800d08bcd886da1b07a37c000b9fda3e4ddb60e95ed92),(4,0x311211111011,0x65802eb10009c362d2542600c4874a4348f1dedcf11820000110fc08000e70fb7e60d9eb98ac0ab48c002333a72),(4,0x321221121021,0x26ad41b6a6d92d84b9dd36d936db344606012f736c4dd3cc058ef435b6d5df42f402),(4,0x331231131031,0x300742dfa21964ffe502a6c868ae3c34326dba46dd0503610ff183000885f7241b6d9be),(4,0x302202102002,0x6da1445841ad43206c6d405436005223c536db036c33e070003797522002db7db91806cb300016af62),(4,0x312212112012,0x1004cdea1e10db4480a603ef55820f3e6c9283001868f7660959366df694ca063527504609afe1ec22),(4,0x322222122022,0xdb15b3ac31c0014afb0647a6ec11b6ee6d80013bbe66d402604a3e001a117ea29874a),(4,0x332232132032,0x360807ec000493a798103dda986309afef0d03001d3f5e684004679fcb478b3060c25ee6e5cd82),(4,0x303203103003,0xdb61bff27dc3546d82306000b57e0981bf2f3a62a0b00515b0223a4db000e97c8db02e3770001055c20d1fe),(4,0x313213113013,0x36db226c0038d7e27060227dd15353aacad88632ae632e8e750930c1392fa21fe6dc182d6b281bbe),(4,0x323223123023,0x306cdb0011f39c5062c9d01cf4d8f14868d8b36003fbec0d4a1d6f4c0232802),(4,0x333233133033,0x1c3ebbdb1220873689b2b055800659f635980054e7908536049bb00091dcaa6c536d9fa42f32be9600fc7412)]),(3057288,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g11ok : ∀ e ∈ c10g11, c10valid e = true := c10good c10g11
abbrev c10g12 : List ExplicitEntry := [(2930312,[(4,0x300200100000,0x204e401dd97c0107bcdb26c0b69c00362e90603dc5ed79181387bf214bbfada603a6ee8048dea),(4,0x310210110010,0x1b2c1fead40860c229b2f453986c9001536f149b36a0ff59b6dca6980511a62),(4,0x320220120020,0x36c00009abc1b6a5cd8027f3494c0158bfea6c2b0cef21f3400493d0f1414fb6a61373e502a),(4,0x330230130030,0x8db2649c63dde96400093ef350c1447c3a862646c14c00011ffe2201d5f800184bcc8005b3a0a),(4,0x301201101001,0x89c9c600ec4240538e8d5e60a7ce0015cbaca082c1e6e53607716000903443601f9df608482c0288c2063123e9800cd15a52),(4,0x311211111011,0x36dc8d80005d5f4c61b62b6002dc3e91e00d156dcadb02affa8c11979f2),(4,0x321221121021,0x6c10cb7840c618413b239d337f0f20f56c2cbe736e8c00bd2f3196bdb0027ef840a8206916029d6c22),(4,0x331231131031,0x36008cbcc0030c19864b3b3470c04fb744b10c001da2fa9b004e7fbd668625a7e87c6c01187db2),(4,0x302202102002,0x70c0fe760dcf930180f9022836a9b60011acf1640da83fe8e511cc5b96009a1d8a6),(4,0x312212112012,0x1138cd940d505447b068b0b72189b030b9d2918258ef4010c7b61bf9c005eed11ed84e07472),(4,0x322222122022,0x1b003e377bb437ac4060bbd006d800205fe69b37e59800240d34c8088035eeafa1b6df3e),(4,0x332232132032,0x1b001250f6313a4fa0d10c04fa3944341cc442869bbc221ba02521df30b4e0ca72f3a36c7cd4c5a32),(4,0x303203103003,0x2005f265042db000c9bdd304c9742141b649b6db6dbc22326db00011ff91188c5dd812),(4,0x313213113013,0xdc1c02536b039222700695f9d4836e30000334df8798470f003da33f8db8117bd686d00ae8df682fd1cdb2),(4,0x323223123023,0x136d81001ba7ac009b0b967610598dd1790d5200352f7d16cc1c9dba7c80194473306432f239046276593a1a),(4,0x333233133033,0xc219f7bc4dbb2866a4cde6a9139ce537202e688ee806cec07e81450c34002b37000971a0a)]),(2700936,[(4,0x300200100000,0x36d82851526c3066da0612772843000164fb2202c23692a606d8336c2d13ae130db2),(4,0x310210110010,0xc0ad70e8236d81cf3d3680d36db7aae21600768e70fe6db00f1c99fe941939b16838350b1099a),(4,0x320220120020,0xc41ef0000f0bf26c002563f9a6162ba1eb6c18de30003b6f6a601c8b80019374708d9b360061d2b91cd80180fd92),(4,0x330230130030,0x36c0037ed7d8ac8d41bd7c4746801cdd3df2100ae001e7682d20d71b6ed6c1031686b26700002cff06),(4,0x301201101001,0x1b6e06f27d40d360027f60000fd7e24000179fc536c5c5b83457a6c91b817106eb108629ace26c4a),(4,0x311211111011,0x10da08c004b59e8e60768f000b107e18066cddcf360063b9f9360a6cf8003d5b40498bd0cb3c334f6),(4,0x321221121021,0x46c0c4aeb74233ae64000421fe9b6d59b1f3507204324c260ff00069aec1936000f7cfa2),(4,0x331231131031,0x18469ba05182b3ac00131e82d36db2141b6dc326d9a8c0163727934c04645a3736d8be),(4,0x302202102002,0x44c82e008b73e6e10004ebedc398e1c180069ed8a36e59b6c8d87cbbf3a4610c8c13c20f6),(4,0x312212112012,0x30600b898f176c04cfee160df3cccc5a3bc001207bd47ebc298044e9af54808b5f00079dde6d3a),(4,0x322222122022,0x29300967f5a100098fed56d8d187ec0530824080dcf0025987a5acb4c6e7ec4005eee8a45d1cdaa),(4,0x332232132032,0x3682ace901209bdd1cb4da4f666d7846181c967e56236c00045ff3762456768019eca579a3a34982),(4,0x303203103003,0x61807cddac889a68468455b000fb5ea18cc331e0087f611200249ee8548c006e6f33620466002e674e6),(4,0x313213113013,0x8603cff709b00099fc5901c2bd0d6db132ccee9530121b7d06c03dd9d0d113e80292ebf04c3600fde60001b03b5e),(4,0x323223123023,0x1b041e405f898bf9bb9b0959c00b9f9cdb60982291e4146dc26146fee8619a),(4,0x333233133033,0x1e1058eb451003178b7d269b8640c1f36dd9940536000ad3fe1b659306c874e)]),(2799240,[]),(2901640,[]),(3229320,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem c10g12ok : ∀ e ∈ c10g12, c10valid e = true := c10good c10g12
abbrev c10g13 : List ExplicitEntry := [(2999944,[]),(2770568,[])]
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
    (hrange : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540000) : p ∈ ([] : List Nat) := by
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
theorem excluded : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
      have hb₁ : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 1))) < 4540000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c1cover p ht len (by simpa [c1mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 3 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 2)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 2))) < 4540000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c2cover p ht len (by simpa [c2mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 5 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 3)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 3))) < 4540000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c3cover p ht len (by simpa [c3mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 7 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 4)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 4))) < 4540000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c4cover p ht len (by simpa [c4mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 9 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 5)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 5))) < 4540000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c5cover p ht len (by simpa [c5mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 11 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 6)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 6))) < 4540000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c6cover p ht len (by simpa [c6mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 13 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c7cover p ht len (by simpa [c7mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 15 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c8cover p ht len (by simpa [c8mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 17 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c9cover p ht len (by simpa [c9mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
    · have len : (Nat.digits 10 p).length = 19 := by omega
      have hb₀ : (signature ((Nat.digits 10 p).take 7)).sum % 3 = 1 := by
        simpa [t,w,signature,len] using hmod
      have hb₁ : 2203210 ≤ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) ∧ (Nat.ofDigits 10 (signature ((Nat.digits 10 p).take 7))) < 4540000 := by
        simpa [t,w,signature,len] using hrange
      have hit := c10cover p ht len (by simpa [c10mode] using ⟨hlo,hhi⟩) hb₀ hb₁
      simpa using hit
end CryptPrime.PacketNew

theorem OMA.solution : OMA.R_oeis_a376118_R1_H2_R1_H2_R1_H2_R1.H3 := CryptPrime.PacketNew.excluded
